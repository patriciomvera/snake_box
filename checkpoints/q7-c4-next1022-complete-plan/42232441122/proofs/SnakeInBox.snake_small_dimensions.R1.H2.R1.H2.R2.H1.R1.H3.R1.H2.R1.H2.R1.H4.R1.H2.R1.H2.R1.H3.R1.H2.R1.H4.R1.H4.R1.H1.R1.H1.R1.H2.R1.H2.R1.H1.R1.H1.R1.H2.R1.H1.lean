import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3342685) (lf 286739) (lf 286739)) (lf 1450033) (lf 120410416455883) (lf 130307900137643)) (node (node (lf 10330428900450345598996) (lf 116559507521576) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524816023607) (lf 1080987069898670284) (lf 1657386792661942320)) (node (node (lf 12819095707) (lf 123159664394326) (lf 12819095707) (lf 12819095707)) (lf 106115557187765) (lf 122610379350219) (lf 141304358904001)) (node (lf 10920724719606218145828) (lf 9445602264933595545776) (lf 53332555735073) (lf 3424553))) (node (node (node (lf 1679533) (lf 3539301) (lf 1679533) (lf 1679533)) (lf 132504104607917) (lf 14027432139) (lf 13429734148749316948012)) (node (node (lf 101715631349897) (lf 136351522422836) (lf 101715631349897) (lf 101715631349897)) (lf 101717107974297) (lf 121510330671253) (lf 9445818463007429755056)) (node (node (lf 123705863954585) (lf 139653010145376) (lf 123705863954585) (lf 123705863954585)) (lf 69823350956091) (lf 12839366271999406604316) (lf 3326211)) (node (lf 1400875) (lf 5704851525) (lf 123709622460577) (lf 3408183))) (node (node (node (lf 46731190542357) (lf 3441009) (lf 46731190542357) (lf 46731190542357)) (lf 11363464596172608667668) (lf 6375989319) (lf 69826438324327)) (node (node (lf 120409073901723) (lf 128655343566906) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184537) (lf 999917878962176150) (lf 140754200363224)) (node (lf 3557072931) (lf 106115691372703) (lf 53332690001999) (lf 3326221)) (node (lf 7315234853) (lf 13893181639) (lf 196819964190790) (lf 3506497))) (node (node (node (lf 30238650327059) (lf 3383707) (lf 30238650327059) (lf 30238650327059)) (lf 11437260579666835849238) (lf 53331750395977) (lf 140203773485287)) (node (node (lf 14832378013) (lf 123158724870216) (lf 14832378013) (lf 14832378013)) (lf 102816351084699) (lf 123709622493337) (lf 69826438225983)) (node (lf 56628003266595) (lf 35738356162593) (lf 140202833862871) (lf 3162395)) (node (lf 7449485359) (lf 1477224663142154248) (lf 136904835915945) (lf 3178833)))) (node (node (node (node (lf 145138219417609) (lf 3375457) (lf 145138219417609) (lf 145138219417609)) (lf 62125695672361) (lf 14698537163) (lf 1071986469458690250)) (node (node (lf 88520954929301) (lf 1376296) (lf 88520954929301) (lf 88520954929301)) (lf 35737953542185) (lf 1745107) (lf 132507192074417)) (node (node (lf 14966841503) (lf 136353804124246) (lf 14966841503) (lf 14966841503)) (lf 103916399665309) (lf 122610245001371) (lf 141303956119745)) (node (lf 97318121824421) (lf 9445602263833815416992) (lf 1585320401457250336) (lf 3162411))) (node (node (node (lf 1695903) (lf 3457383) (lf 1695903) (lf 1695903)) (lf 1080969475564880044) (lf 14027432133) (lf 131957302050988)) (node (node (lf 7969822186296669536392) (lf 116560447045686) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136902151184567) (lf 972894631594852500) (lf 15168323762)) (node (node (lf 123708011454617) (lf 1884262) (lf 123708011454617) (lf 123708011454617)) (lf 69823350956079) (lf 123709890977949) (lf 3482023)) (node (lf 129204361732267) (lf 14295834821) (lf 9445746397716005126304) (lf 3522871))) (node (node (node (lf 117108525703317) (lf 3375481) (lf 117108525703317) (lf 117108525703317)) (lf 103916265447573) (lf 14966989007) (lf 69826438291503)) (node (node (lf 2214830101) (lf 109964048269376) (lf 2214830101) (lf 2214830101)) (lf 9150449853405433594008) (lf 123709622509781) (lf 1153058409375531192)) (node (lf 3557138469) (lf 105015911309487) (lf 69825498701855) (lf 3260687)) (node (lf 12684992683) (lf 127007486189767) (lf 131407277777123) (lf 3342661))) (node (node (node (lf 10256632915856673923090) (lf 92369177608216) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 855785096552530086) (lf 12396644407632502292552) (lf 140203773485231)) (node (node (lf 1302559) (lf 136352864600136) (lf 1302559) (lf 1302559)) (lf 855787295844155546) (lf 136904298930377) (lf 141304358756543)) (node (lf 10847144907794660253730) (lf 11806208974138999439392) (lf 122610245099727) (lf 3359011)) (node (lf 7449600047) (lf 119310502125705) (lf 132506789159081) (lf 3391829)))) (node (node (node (node (lf 11275534473) (lf 3490145) (lf 11275534473) (lf 11275534473)) (lf 97318524526761) (lf 1679437) (lf 1071985919098699946)) (node (node (lf 88520954929289) (lf 105565196386356) (lf 88520954929289) (lf 88520954929289)) (lf 66524279119913) (lf 1744981) (lf 141303419347121)) (node (node (lf 53330676293663) (lf 136354072559706) (lf 53330676293663) (lf 53330676293663)) (lf 864795044787683484) (lf 990912328639266970) (lf 1157564758318907584)) (node (lf 128104447402121) (lf 1663175) (lf 141302345490649) (lf 3309873))) (node (node (node (lf 1234000593027235859) (lf 3441003) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12550856883) (lf 15906480325) (lf 62129856929895)) (node (node (lf 32437539397651) (lf 136351656640566) (lf 32437539397651) (lf 32437539397651)) (lf 106115288703145) (lf 52232641372183) (lf 25233924152)) (node (node (lf 1008911880453062808) (lf 1917034) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 69823216672815) (lf 1008927827197264028) (lf 3178761)) (node (lf 128654538801323) (lf 1630279) (lf 1892579) (lf 3211583))) (node (node (node (lf 116558702772373) (lf 3473785) (lf 116558702772373) (lf 116558702772373)) (lf 828761849185206420) (lf 16040714443) (lf 140203907735787)) (node (node (lf 6241361941) (lf 126456722931776) (lf 6241361941) (lf 6241361941)) (lf 11584834534455803985946) (lf 123709622509769) (lf 876635)) (node (lf 12080971941) (lf 140200551866527) (lf 69825364418591) (lf 3391763)) (node (lf 15906250925) (lf 15503909063) (lf 1071984270166999206) (lf 3375433))) (node (node (node (lf 118209782210711) (lf 128653061865496) (lf 118209782210711) (lf 118209782210711)) (lf 855784546461073558) (lf 123709085573321) (lf 9372026984762097385646)) (node (node (lf 4228112407) (lf 119860995244116) (lf 4228112407) (lf 4228112407)) (lf 35738222026805) (lf 9150593986187843240136) (lf 140754602934462)) (node (lf 127005875364007) (lf 106115691389089) (lf 140202699612319) (lf 3227941)) (node (lf 16040468655) (lf 8560262142083443769540) (lf 1080992019110232232) (lf 3539285)))) (node (node (node (node (lf 630829) (lf 3391845) (lf 630829) (lf 630829)) (lf 132503030849705) (lf 7315529805) (lf 7315742797)) (node (node (lf 88520954912905) (lf 123157382692916) (lf 88520954912905) (lf 88520954912905)) (lf 66524816023577) (lf 186922681532436) (lf 9445818464107210014896)) (node (node (lf 53330676293657) (lf 128657893703776) (lf 53330676293657) (lf 53330676293657)) (lf 1564735) (lf 53332555817037) (lf 3195139)) (node (lf 8560081976655523119240) (lf 1859787) (lf 141302345474265) (lf 3473717))) (node (node (node (lf 29139004465171) (lf 3285391) (lf 29139004465171) (lf 29139004465171)) (lf 1387141674337476644) (lf 5436465223) (lf 62129856897103)) (node (node (lf 10404369013426501156891) (lf 116560715481146) (lf 10404369013426501156891) (lf 10404369013426501156891)) (lf 136901614280873) (lf 1540282755446259734) (lf 141303956185305)) (node (node (lf 1351717) (lf 139654083887216) (lf 1351717) (lf 1351717)) (lf 106115691405487) (lf 53332690034775) (lf 3195149)) (node (lf 3288703013) (lf 56630687948871) (lf 23891640356) (lf 3375425))) (node (node (node (lf 47830433718291) (lf 3219847) (lf 47830433718291) (lf 47830433718291)) (lf 34638307581975) (lf 8781650092566125297862) (lf 132507192058063)) (node (node (lf 12684861595) (lf 1572928) (lf 12684861595) (lf 12684861595)) (lf 103916399583387) (lf 119311441666201) (lf 2089087)) (node (lf 56627600613411) (lf 9371810785588483047582) (lf 123710025195727) (lf 3424537)) (node (lf 8707709976289488486564) (lf 44535120453701) (lf 136905372803303) (lf 3490121))) (node (node (node (lf 963870386419859607) (lf 98967321215016) (lf 963870386419859607) (lf 963870386419859607)) (lf 31339772813337) (lf 132505178579145) (lf 62129856716849)) (node (node (lf 10805829783) (lf 131955623329876) (lf 10805829783) (lf 10805829783)) (lf 35738221977645) (lf 9150593986187708924056) (lf 141304358969585)) (node (lf 126456052433063) (lf 106115557105825) (lf 9371954918371161129118) (lf 3227943)) (node (lf 12819226791) (lf 8560262142083443769480) (lf 7449976939) (lf 3473751))))) (node (node (node (node (node (lf 17314365458) (lf 3211615) (lf 17314365458) (lf 17314365458)) (lf 62125695688745) (lf 14698520779) (lf 131407411962059)) (node (node (lf 10330428896601853558792) (lf 117659019165736) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339772715033) (lf 1080987069898670280) (lf 1657386792527724592)) (node (node (lf 14966579355) (lf 126458199326806) (lf 14966579355) (lf 14966579355)) (lf 106115557187757) (lf 122610379350171) (lf 141304358772929)) (node (lf 10920724715757726105608) (lf 9445602264933595545760) (lf 1585320401457348688) (lf 3457321))) (node (node (node (lf 13691617436) (lf 3359079) (lf 13691617436) (lf 13691617436)) (lf 132504104607913) (lf 13758980293) (lf 132507057873101)) (node (node (lf 6789122479188201341064) (lf 1474612) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297269) (lf 990910679573217476) (lf 1859795)) (node (node (lf 123708011454623) (lf 128658296356966) (lf 123708011454623) (lf 123708011454623)) (lf 35738356211759) (lf 12839352759550854397980) (lf 3350935)) (node (lf 25841543503907) (lf 5704884293) (lf 9445746397716005191888) (lf 3424567))) (node (node (node (lf 46732801155093) (lf 3457393) (lf 46732801155093) (lf 46732801155093)) (lf 101716973740181) (lf 7449731143) (lf 61030076833871)) (node (node (lf 102265185861787) (lf 131953878499386) (lf 102265185861787) (lf 102265185861787)) (lf 136901614182553) (lf 972895731106496662) (lf 140754200363192)) (node (lf 29140078370853) (lf 140200686117047) (lf 69825498701911) (lf 3162383)) (node (lf 7315365933) (lf 14430052551) (lf 196819964190758) (lf 3522881))) (node (node (node (lf 47830836371475) (lf 3408255) (lf 47830836371475) (lf 47830836371475)) (lf 105015777091763) (lf 62127843418185) (lf 131407411994831)) (node (node (lf 12684861589) (lf 126457259802696) (lf 12684861589) (lf 12684861589)) (lf 7010609527555859234970) (lf 136903762026697) (lf 1720444884026638398)) (node (lf 56628540137507) (lf 11806208975238779568176) (lf 123710025162911) (lf 3277083)) (node (lf 3154468903) (lf 1477224663142137864) (lf 128108608430249) (lf 3211601)))) (node (node (node (node (lf 145140366901257) (lf 3408225) (lf 145140366901257) (lf 145140366901257)) (lf 62126769446957) (lf 15772278987) (lf 1071986469458690218)) (node (node (lf 84122774184073) (lf 139649252048936) (lf 84122774184073) (lf 84122774184073)) (lf 35737953542169) (lf 14698602707) (lf 141303419363537)) (node (node (lf 8191210140627843104918) (lf 1753174) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557138605) (lf 999920078253867210) (lf 141303419248833)) (node (lf 128104447402149) (lf 1630405) (lf 1585320401323032608) (lf 3195179))) (node (node (node (lf 1695919) (lf 3506535) (lf 1695919) (lf 1695919)) (lf 1080969475564880040) (lf 14832771277) (lf 130307833036972)) (node (node (lf 7969822190145161576584) (lf 123157516910646) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107875993) (lf 990909030104334484) (lf 2039929)) (node (node (lf 864779649745649816) (lf 139653412798566) (lf 864779649745649816) (lf 864779649745649816)) (lf 69823350956063) (lf 121510733455565) (lf 3514795)) (node (lf 129205167038635) (lf 14295867589) (lf 9445746397715736690848) (lf 3391803))) (node (node (node (lf 117110136316053) (lf 3408249) (lf 117110136316053) (lf 117110136316053)) (lf 103915996881045) (lf 16040730831) (lf 110621361578709332567638062)) (node (node (lf 4093911069) (lf 116561118134336) (lf 4093911069) (lf 4093911069)) (lf 9150449853405433495704) (lf 119311441764553) (lf 1040491)) (node (lf 10773132750418941878306) (lf 105015911309471) (lf 69825364451415) (lf 3293455)) (node (lf 15906218155) (lf 127008023060679) (lf 131407277777095) (lf 3162439))) (node (node (node (lf 100615985504407) (lf 98966247473176) (lf 100615985504407) (lf 100615985504407)) (lf 855785096552530070) (lf 12396716465226540220488) (lf 140203773452495)) (node (node (lf 2214846487) (lf 1638472) (lf 2214846487) (lf 2214846487)) (lf 846779546229620890) (lf 123709622395033) (lf 140203773386943)) (node (lf 100617059377319) (lf 106115691421857) (lf 140202699612375) (lf 3391779)) (node (lf 11879702699) (lf 128107132035269) (lf 136904835670185) (lf 3424597)))) (node (node (node (node (lf 13423018121) (lf 3514795) (lf 13423018121) (lf 13423018121)) (lf 106114751783085) (lf 5167996997) (lf 1941613)) (node (node (lf 101715631349911) (lf 109963242962996) (lf 101715631349911) (lf 101715631349911)) (lf 66524279119897) (lf 51132995510293) (lf 141303419314385)) (node (node (lf 35736342732825) (lf 1785946) (lf 35736342732825) (lf 35736342732825)) (lf 864795044787617948) (lf 999919527894007962) (lf 1157561459784024256)) (node (lf 128104984289445) (lf 1728711) (lf 141302345490641) (lf 3375413))) (node (node (node (lf 1220629) (lf 3178861) (lf 1220629) (lf 1220629)) (lf 102266796671155) (lf 15906611405) (lf 69826572574827)) (node (node (lf 50029725442067) (lf 1490998) (lf 50029725442067) (lf 50029725442067)) (lf 106115288703129) (lf 188022797295686) (lf 25233924152)) (node (node (lf 2617548835) (lf 139653681234026) (lf 2617548835) (lf 2617548835)) (lf 96114251527134608856825886) (lf 995415378645057692) (lf 3211529)) (node (lf 128655344124075) (lf 47834058006599) (lf 1925347) (lf 3277119))) (node (node (node (lf 116560313417877) (lf 3506553) (lf 116560313417877) (lf 116560313417877)) (lf 846776247694688404) (lf 14966972615) (lf 132507192090831)) (node (node (lf 6241624093) (lf 128655746220096) (lf 6241624093) (lf 6241624093)) (lf 105016045559987) (lf 136904298930391) (lf 876603)) (node (lf 12081004709) (lf 140200551833775) (lf 105785658228184424664121374) (lf 3522835)) (node (lf 12684992677) (lf 127008023109831) (lf 1044962122311188646) (lf 3408201))) (node (node (node (lf 100066162573463) (lf 131951596797976) (lf 100066162573463) (lf 100066162573463)) (lf 1515577) (lf 132505178595529) (lf 9372022478413690945710)) (node (node (lf 6375596055) (lf 123159530176596) (lf 6375596055) (lf 6375596055)) (lf 35738222026797) (lf 8265118743802991411352) (lf 1153061708313116862)) (node (lf 100067236446375) (lf 141300197744825) (lf 140202699579599) (lf 3326245)) (node (lf 11745452199) (lf 7969930299079227113608) (lf 1117020816129196200) (lf 3359063)))) (node (node (node (node (lf 147339658756124) (lf 3424613) (lf 147339658756124) (lf 147339658756124)) (lf 132504104607919) (lf 6241755205) (lf 7315742765)) (node (node (lf 119307817394325) (lf 126455917625396) (lf 119307817394325) (lf 119307817394325)) (lf 66524279021593) (lf 1531274456545656852) (lf 8892402629997261095088)) (node (node (lf 10625612834976808796184) (lf 131956428636256) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 35738356244535) (lf 53332555816989) (lf 3219847)) (node (lf 8560118005452542083208) (lf 1017928978064261316) (lf 123709890961569) (lf 3506485))) (node (node (node (lf 46731190509587) (lf 3342703) (lf 46731190509587) (lf 46731190509587)) (lf 1387141674337476628) (lf 6376005711) (lf 62129856897071)) (node (node (lf 102815008792731) (lf 117660227125306) (lf 102815008792731) (lf 102815008792731)) (lf 136901614280857) (lf 122609976533143) (lf 141303956185273)) (node (node (lf 29139809902627) (lf 2031736) (lf 29139809902627) (lf 29139809902627)) (lf 106115691405471) (lf 53332690034767) (lf 3244301)) (node (lf 4094042157) (lf 1468220762757857351) (lf 23891312676) (lf 3408193))) (node (node (node (lf 30238650343447) (lf 3309947) (lf 30238650343447) (lf 30238650343447)) (lf 1396149973103861798) (lf 1712209) (lf 132507192058031)) (node (node (lf 14832345243) (lf 139650862661696) (lf 14832345243) (lf 14832345243)) (lf 105015911276715) (lf 136903762043033) (lf 8523735135)) (node (lf 30239724216359) (lf 9371806279240076607646) (lf 140202833862875) (lf 3473689)) (node (lf 1433647) (lf 40136939708425) (lf 132506789404873) (lf 3162443))) (node (node (node (lf 117659959279767) (lf 100066832859176) (lf 117659959279767) (lf 117659959279767)) (lf 66524279136309) (lf 132506252353741) (lf 1657386792662171728)) (node (node (lf 12819112095) (lf 136353669906516) (lf 12819112095) (lf 12819112095)) (lf 35738221977629) (lf 1794139) (lf 141304358969569)) (node (lf 1384489) (lf 141300197728417) (lf 9371954918370892693662) (lf 3309863)) (node (lf 16040452263) (lf 8560262142083443753096) (lf 13355938164705535279146) (lf 3490135))))) (node (node (node (node (node (lf 1122313) (lf 3318163) (lf 1122313) (lf 1122313)) (lf 62126769446959) (lf 15772262603) (lf 131407411962027)) (node (node (lf 10330428900450345598984) (lf 123156577386536) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279136297) (lf 14430150867) (lf 141303419363561)) (node (node (lf 12819095703) (lf 128657222615126) (lf 12819095703) (lf 12819095703)) (lf 106115557187741) (lf 121510733439131) (lf 141303956250849)) (node (lf 10920724719606218145800) (lf 9445602264933595480224) (lf 1585320401457348640) (lf 3506473))) (node (node (node (lf 148439304618014) (lf 3408231) (lf 148439304618014) (lf 148439304618014)) (lf 864788446912544936) (lf 14832738507) (lf 132507057873069)) (node (node (lf 7969714099905612644488) (lf 102266795671606) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 106115288719529) (lf 8117540287063797563540) (lf 1859763)) (node (node (lf 106113677893785) (lf 131956831289446) (lf 106113677893785) (lf 106113677893785)) (lf 35738356211743) (lf 123709890978005) (lf 3416479)) (node (lf 10994520702001000833058) (lf 1459212463857270853) (lf 8302034753247350751392) (lf 3473719))) (node (node (node (lf 46732801187861) (lf 3482023) (lf 46732801187861) (lf 46732801187861)) (lf 103915996995733) (lf 7449862223) (lf 61030076833839)) (node (node (lf 119857371906203) (lf 136351925076026) (lf 119857371906203) (lf 119857371906203)) (lf 7084382990303170461848) (lf 999917878962077846) (lf 140754200232120)) (node (lf 3020234789) (lf 140200686117039) (lf 53332690001951) (lf 3211535)) (node (lf 11879686315) (lf 15503794375) (lf 1612349146650951718) (lf 3547567))) (node (node (node (lf 47832446984211) (lf 3441023) (lf 47832446984211) (lf 47832446984211)) (lf 101717107957927) (lf 62128917192781) (lf 131407411994799)) (node (node (lf 14832345237) (lf 128656283091016) (lf 14832345237) (lf 14832345237)) (lf 855787295844221098) (lf 119311307448473) (lf 141304358887647)) (node (lf 56628540203047) (lf 11806208975238779568160) (lf 140202833862863) (lf 3178785)) (node (lf 4228243495) (lf 119311039013063) (lf 136905372803273) (lf 3342673)))) (node (node (node (node (lf 145140367032329) (lf 3440993) (lf 145140367032329) (lf 145140367032329)) (lf 62126769446953) (lf 129207314800843) (lf 1071986469458493610)) (node (node (lf 101715094462613) (lf 100067638165556) (lf 101715094462613) (lf 101715094462613)) (lf 66524816023605) (lf 1761491) (lf 141303419363505)) (node (node (lf 1318945) (lf 139652339056726) (lf 1318945) (lf 1318945)) (lf 106115557138589) (lf 999920078253867162) (lf 1157564758855909600)) (node (lf 128104984289447) (lf 1663173) (lf 141302345490653) (lf 3309867))) (node (node (node (lf 13825851550) (lf 3539303) (lf 13825851550) (lf 13825851550)) (lf 12282405043) (lf 15906513101) (lf 131957301805228)) (node (node (lf 7969822190145161560200) (lf 128655075131446) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297257) (lf 990910679573102740) (lf 3080313)) (node (node (lf 1008894837821505688) (lf 131957099724906) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 34638576148511) (lf 121510733455517) (lf 3547567)) (node (lf 129205167055019) (lf 117111747322053) (lf 9445746396616225063072) (lf 3178813))) (node (node (node (lf 117110136348821) (lf 3424633) (lf 117110136348821) (lf 117110136348821)) (lf 846777897163571364) (lf 13893198023) (lf 110621361574202983892762670)) (node (node (lf 6241394717) (lf 117660629778496) (lf 6241394717) (lf 6241394717)) (lf 1531963) (lf 136903762043093) (lf 1040475)) (node (lf 99517413531813) (lf 140200551866551) (lf 52232909938719) (lf 3326223)) (node (lf 11879686309) (lf 14430101703) (lf 128108608413863) (lf 3227975))) (node (node (node (lf 118208171548823) (lf 100065759117336) (lf 118208171548823) (lf 118208171548823)) (lf 828762948696850582) (lf 114912858317001) (lf 140203773452463)) (node (node (lf 4228128799) (lf 139651399532616) (lf 4228128799) (lf 4228128799)) (lf 855786745484361882) (lf 136904298930329) (lf 140754603065566)) (node (lf 127005338443943) (lf 141300197744829) (lf 122610245099679) (lf 3178789)) (node (lf 11879702695) (lf 128107668906181) (lf 1117024664621465800) (lf 3473749)))) (node (node (node (node (lf 13423149193) (lf 3539297) (lf 13423149193) (lf 13423149193)) (lf 132503030849709) (lf 5436448837) (lf 7584194667)) (node (node (lf 101715094462601) (lf 116560312827956) (lf 101715094462601) (lf 101715094462601)) (lf 35737953443865) (lf 186923151433796) (lf 141303419314353)) (node (node (lf 53328528777241) (lf 139652607492186) (lf 53328528777241) (lf 53328528777241)) (lf 851282596235411612) (lf 1810525) (lf 3162371)) (node (lf 6789194545579406164104) (lf 1859783) (lf 123710025113761) (lf 3391797))) (node (node (node (lf 29138736029715) (lf 3309933) (lf 29138736029715) (lf 29138736029715)) (lf 1482805) (lf 8707854109071898132676) (lf 62129856929871)) (node (node (lf 50029859659795) (lf 105565599039546) (lf 50029859659795) (lf 50029859659795)) (lf 136902151184565) (lf 188022797295638) (lf 25233924152)) (node (node (lf 2886000675) (lf 136355548954736) (lf 2886000675) (lf 2886000675)) (lf 96114251522628260181950494) (lf 1008927826794610844) (lf 3227913)) (node (lf 1417261) (lf 56630151028807) (lf 7315431461) (lf 3309887))) (node (node (node (lf 1237015) (lf 3539321) (lf 1237015) (lf 1237015)) (lf 846777897163456660) (lf 16040714439) (lf 132507192090799)) (node (node (lf 10805813403) (lf 131954281152576) (lf 10805813403) (lf 10805813403)) (lf 103916399648939) (lf 123709622509721) (lf 745531)) (node (lf 1368103) (lf 140200551833759) (lf 105785658223678075989245982) (lf 3277079)) (node (lf 15906218149) (lf 1035945575865450695) (lf 1071984270166769830) (lf 3424585))) (node (node (node (lf 117658348617879) (lf 1245208) (lf 117658348617879) (lf 117658348617879)) (lf 35737953558581) (lf 132506252353743) (lf 1974385)) (node (node (lf 6375858207) (lf 126458065109076) (lf 6375858207) (lf 6375858207)) (lf 33539064504365) (lf 9150593986187843240088) (lf 1153061708313116862)) (node (lf 126455515512999) (lf 141300197744817) (lf 140202699579551) (lf 3162407)) (node (lf 12819226795) (lf 8560226109437932765320) (lf 1117024664621220008) (lf 3408215)))) (node (node (node (node (lf 1417373) (lf 3457381) (lf 1417373) (lf 1417373)) (lf 106114751766697) (lf 7315497029) (lf 7584194637)) (node (node (lf 101715094446217) (lf 128654940913716) (lf 101715094446217) (lf 101715094446217)) (lf 106115288719541) (lf 121510599237829) (lf 9445818464107209818288)) (node (node (lf 10625756950164884652056) (lf 136354475212896) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 35738356244527) (lf 53332555767885) (lf 3227907)) (node (lf 8560118009301034123400) (lf 1613893) (lf 141302345474257) (lf 3522869))) (node (node (node (lf 46732801122323) (lf 3375473) (lf 46732801122323) (lf 46732801122323)) (lf 1387139475112755220) (lf 5302214727) (lf 69826572574799)) (node (node (lf 120407194837147) (lf 123157785346106) (lf 120407194837147) (lf 120407194837147)) (lf 106115288604825) (lf 999917878962176198) (lf 141303956054201)) (node (node (lf 2751766563) (lf 2080894) (lf 2751766563) (lf 2751766563)) (lf 140200686117051) (lf 69825498701915) (lf 3260685)) (node (lf 7315267629) (lf 1468229558850879559) (lf 1892455) (lf 3440961))) (node (node (node (lf 47830836387863) (lf 3416479) (lf 47830836387863) (lf 47830836387863)) (lf 1396149973103861782) (lf 53331750412361) (lf 140203907735759)) (node (node (lf 10805813397) (lf 116561655005256) (lf 10805813397) (lf 10805813397)) (lf 105015911276699) (lf 123709622493385) (lf 8523735103)) (node (lf 56628003282983) (lf 1581121) (lf 123710025195679) (lf 3490073)) (node (lf 3288719399) (lf 1477224663142154308) (lf 132506789404841) (lf 3195211))) (node (node (node (lf 1253401) (lf 102265856147496) (lf 1253401) (lf 1253401)) (lf 35737953558569) (lf 132506252353737) (lf 1657386792662171696)) (node (node (lf 14966595743) (lf 1736788) (lf 14966595743) (lf 14966595743)) (lf 11658630518499585654812) (lf 6376104027) (lf 141304358969537)) (node (lf 26940786663461) (lf 141300197630113) (lf 1843297) (lf 3375401)) (node (lf 16040583343) (lf 1663051) (lf 131407546245323) (lf 3539287))))) (node (node (node (node (node (lf 40134926082057) (lf 3342687) (lf 40134926082057) (lf 40134926082057)) (lf 35737416605737) (lf 129207314784459) (lf 131407411765419)) (node (node (lf 10330428900450345582600) (lf 131952670539816) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279136281) (lf 14698586323) (lf 132507192074449)) (node (node (lf 14966579351) (lf 131955757547606) (lf 14966579351) (lf 14966579351)) (lf 103916399665325) (lf 121510733373595) (lf 141303956250817)) (node (lf 10920724719606218129416) (lf 9445602264933327044768) (lf 12986944728738600452128) (lf 3522857))) (node (node (node (lf 1433759) (lf 3424615) (lf 1433759) (lf 1433759)) (lf 1080961229026328744) (lf 15906480331) (lf 131957302051020)) (node (node (lf 7969822190145161576596) (lf 105565330604086) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719513) (lf 990910679573217428) (lf 1728691)) (node (node (lf 123708011454621) (lf 136354877866086) (lf 123708011454621) (lf 123708011454621)) (lf 69823350956087) (lf 123709890977997) (lf 3449251)) (node (lf 102816082665643) (lf 13758963909) (lf 9445746397716005191840) (lf 3506487))) (node (node (node (lf 99516339658901) (lf 3252619) (lf 99516339658901) (lf 99516339658901)) (lf 99517816152213) (lf 14027448523) (lf 69826438291535)) (node (node (lf 1286173) (lf 1523770) (lf 1286173) (lf 1286173)) (lf 9150449853405433594024) (lf 999917328870719638) (lf 136904768684216)) (node (lf 3557105701) (lf 140200686117023) (lf 69825498701903) (lf 3244303)) (node (lf 11611234469) (lf 118211393167559) (lf 196819494158374) (lf 3178821))) (node (node (node (lf 47832447049751) (lf 3473791) (lf 47832447049751) (lf 47832447049751)) (lf 105015642742935) (lf 62128917192777) (lf 140203773485263)) (node (node (lf 14832607389) (lf 131954818023496) (lf 14832607389) (lf 14832607389)) (lf 855787295844221082) (lf 136903762026649) (lf 141304358887615)) (node (lf 10846928735012546469922) (lf 11806208975238511067168) (lf 140202833862815) (lf 3277089)) (node (lf 7449468967) (lf 114912455614601) (lf 136905372803241) (lf 3375445)))) (node (node (node (node (lf 110512261243017) (lf 3473761) (lf 110512261243017) (lf 110512261243017)) (lf 11215908654132681343016) (lf 15772377291) (lf 1062978719843958954)) (node (node (lf 119307280507029) (lf 102266661453876) (lf 119307280507029) (lf 119307280507029)) (lf 31339638497305) (lf 1794259) (lf 141303419347177)) (node (node (lf 53328528793625) (lf 123159932829786) (lf 53328528793625) (lf 53328528793625)) (lf 864795044787683500) (lf 999920078253801626) (lf 1157564758855909568)) (node (lf 128105521160359) (lf 1859781) (lf 123710025179345) (lf 3211569))) (node (node (node (lf 1543675923) (lf 3391851) (lf 1543675923) (lf 1543675923)) (lf 12550840499) (lf 14832738501) (lf 1957999)) (node (node (lf 1269787) (lf 131953610063926) (lf 1269787) (lf 1269787)) (lf 136901614297241) (lf 1761367) (lf 25233924152)) (node (node (lf 1008911880453079196) (lf 136355146301546) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 69823216705591) (lf 123709890928797) (lf 3383707)) (node (lf 102266259734699) (lf 116561924391109) (lf 15772475619) (lf 3277117))) (node (node (node (lf 98966516727957) (lf 3449251) (lf 98966516727957) (lf 98966516727957)) (lf 846777897163571348) (lf 14966972619) (lf 132507192090855)) (node (node (lf 4093878293) (lf 123158187999296) (lf 4093878293) (lf 4093878293)) (lf 4094124075) (lf 119311441764505) (lf 1040443)) (node (lf 11544101029) (lf 140200551866543) (lf 69825364418639) (lf 3358995)) (node (lf 12685025453) (lf 15503843527) (lf 1071984270166999238) (lf 3342663))) (node (node (node (lf 118209782161559) (lf 105563317338136) (lf 118209782161559) (lf 118209782161559)) (lf 855785096552431766) (lf 132505178595533) (lf 8855513644349823500462)) (node (node (lf 6375612447) (lf 117661971955796) (lf 6375612447) (lf 6375612447)) (lf 1548349) (lf 136903761928345) (lf 140754603065534)) (node (lf 127005875314855) (lf 106115691389105) (lf 140202699612367) (lf 3195173)) (node (lf 12819243183) (lf 128107668971721) (lf 1117024664621465768) (lf 3490133)))) (node (node (node (node (lf 368669) (lf 3375461) (lf 368669) (lf 368669)) (lf 106114751783081) (lf 6241787981) (lf 62129722712141)) (node (node (lf 119309428007063) (lf 117659824472116) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023593) (lf 186923151433748) (lf 9445818464107210014928)) (node (node (lf 53330676293661) (lf 126458870415456) (lf 53330676293661) (lf 53330676293661)) (lf 864795044384964764) (lf 53332555817045) (lf 3187075)) (node (lf 8560118009301034123428) (lf 1728715) (lf 123709890961617) (lf 3424565))) (node (node (node (lf 46730922074131) (lf 3342701) (lf 46730922074131) (lf 46730922074131)) (lf 33538661720085) (lf 1695823) (lf 69826572574823)) (node (node (lf 10404368998033204142098) (lf 109963645616186) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973658265) (lf 188022327394326) (lf 25233924152)) (node (node (lf 1306066984232058915) (lf 1966192) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 106115691405495) (lf 1826911) (lf 3178765)) (node (lf 3288703019) (lf 56630687899719) (lf 23891640388) (lf 3350935))) (node (node (node (lf 30238247673875) (lf 3187075) (lf 30238247673875) (lf 30238247673875)) (lf 1499191) (lf 16040845519) (lf 140203907735783)) (node (node (lf 10537361557) (lf 136352327729216) (lf 10537361557) (lf 10537361557)) (lf 103916399648923) (lf 136903762043081) (lf 1702429935492874298)) (node (lf 30239321546787) (lf 7084410014100092207262) (lf 123710025195735) (lf 3375385)) (node (lf 15906349229) (lf 1646665) (lf 1071983720075411622) (lf 3457353))) (node (node (node (lf 117659959230615) (lf 139648178307096) (lf 117659959230615) (lf 117659959230615)) (lf 31339772813353) (lf 123709085556937) (lf 62129856946257)) (node (node (lf 10805829787) (lf 128657088397396) (lf 10805829787) (lf 10805829787)) (lf 33539064504349) (lf 9150593986187843141784) (lf 140203706269886)) (node (lf 126456052383911) (lf 141300197728441) (lf 8265145767599913156766) (lf 3211559)) (node (lf 16040452267) (lf 8560262138234951729288) (lf 1925227) (lf 3424599)))) (node (node (node (node (lf 1679517) (lf 3506533) (lf 1679517) (lf 1679517)) (lf 132503030833321) (lf 7315628109) (lf 7584194605)) (node (node (lf 119309428007061) (lf 131953475846196) (lf 119309428007061) (lf 119309428007061)) (lf 101717107974313) (lf 121510599237781) (lf 9445818464106941382832)) (node (node (lf 106113677910169) (lf 1835104) (lf 106113677910169) (lf 106113677910169)) (lf 35738356244511) (lf 53332555767837) (lf 3260675)) (node (lf 8560118009301034107016) (lf 5167980613) (lf 141302345474209) (lf 3359031))) (node (node (node (lf 29139004497941) (lf 3408241) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674136010772) (lf 6375989323) (lf 69826572574767)) (node (node (lf 120409073885339) (lf 126456320278586) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184553) (lf 8191327264458147414166) (lf 136904835801273)) (node (lf 3020202019) (lf 106115691372719) (lf 53332690034719) (lf 3293453)) (node (lf 4094009381) (lf 1468229559387799623) (lf 61029808136231) (lf 3473729))) (node (node (node (lf 47832447000599) (lf 3359103) (lf 47832447000599) (lf 47832447000599)) (lf 1396146674501730326) (lf 62128917192783) (lf 140203907735727)) (node (node (lf 12684894365) (lf 117661166649416) (lf 12684894365) (lf 12684894365)) (lf 105015911211163) (lf 136904298930389) (lf 8523604031)) (node (lf 56628540153895) (lf 35738356260913) (lf 123710025162959) (lf 3522841)) (node (lf 4228259887) (lf 1477220814650114056) (lf 136904835915977) (lf 3342667))) (node (node (node (lf 31337759301653) (lf 105564391079976) (lf 31337759301653) (lf 31337759301653)) (lf 35737953558553) (lf 1008921229322191048) (lf 13577312605488510795824)) (node (node (lf 10671579287) (lf 119861129461846) (lf 10671579287) (lf 10671579287)) (lf 11658617006051033448476) (lf 6376087579) (lf 141304358904033)) (node (lf 31339370061863) (lf 7121298999747529801888) (lf 53332690051105) (lf 3408169)) (node (lf 8781505959783715651750) (lf 1486237360290627659) (lf 131407546245291) (lf 3277149))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24fe13d82811121 0x24fc453828d1119 0x250e14688a69283 0x12a235ac2810d69) (w 0x1bc26149458096 0xe3c1c68608928f 0x252e3a280249293 0x9438c88590e89)) (q (w 0x58c0b2894d8006 0x2546204839a929f 0xf2c25e49538782 0x8bc18082e692ab) (w 0x10342b7850a92af 0x256e41185c092b3 0x1ab24aec8570fc1 0x1fcc4afc72f1092))) (q (q (w 0x1d0a4b1c4b312c3 0x21843cf495d92ba 0x96c4b3c84912cb 0x1cda4b5c6b312d3) (w 0x6c38a896d90ae 0x1144b8c00312df 0x16cc207860e92e7 0x1c5638a800292eb)) (q (w 0x1ce24bbc6310b85 0x1ce600d871b8e36 0x199c01647458e8a 0x12a24bdc66912f3) (w 0x109c011497d89ca 0x25fe305861103ae 0x25be001814912dd 0x1f9a4adc72f12b5)))) (q (q (q (w 0xf424b49818e5e 0x26162d786a89307 0x261e39287950475 0x15c44c4c56f0059) (w 0x263621986089317 0x125c4c0c9810fe5 0x263e02f8043096a 0x12524c8c15f04b5)) (q (w 0x17c12e49938742 0x265e394881c932b 0x1bda4ccc33b05cd 0x20a24cdc3510aea) (w 0x267e3d2899d908a 0x19c4d0c065129d 0x269642e884a9347 0xd3c01649a79032))) (q (q (w 0xba24d5c3511353 0xb5c28649ad834e 0x21843be49af8d4e 0x170c4d8c1811046) (w 0x9d4106815f028e 0x109c0e580229367 0x26de37c86ec936b 0x11544dcc1fd0059)) (q (w 0x121426684c09377 0x26fe1858022937b 0x208a4e0c3a10b75 0x171c3c989c390c2) (w 0x271613b815f047a 0x271e11682a304d9 0x1acc4d2c9a50f29 0x121426584c29393))))) (q (q (q (q (w 0x1f3642387cc9397 0x1c1c36149cd8e8e 0x11142e049cf856a 0x1f624e8c3b90966) (w 0x20642dd47d98e56 0x27563ec878493a7 0x1b124ebc3cb1395 0x212435b49d98552)) (q (w 0x277615486c293b7 0x274a3bcc8470ef1 0x1acc4e9c84b0e4a 0x27862b584c693bf) (w 0x278e426884f1081 0x17044f2c9c31091 0x217e430885e93cf 0x1b1a4f4c9970f31))) (q (q (w 0x21743f449eb8572 0x1e6a4f7c7d313db 0x8f43f789f19026 0x207442287ec93e7) (w 0x1fba4fac499103b 0x212c35849f78e56 0x27ee3f4872513f3 0x14323cec72d0f39)) (q (w 0x103c28949fd8a4a 0x28064e4823893ff 0x13024fec48713f9 0x280e24284c90ac2) (w 0x2816116829d04d5 0x1e4a503c33d12ad 0x1df40c14a0992ca 0x1302505c79f0e5e)))) (q (q (q (w 0x7e40ba4a0d891a 0x284626686c6941f 0x284e26987090d81 0x1b0a50ac6570ddd) (w 0x28662f08a17857e 0x286e2b4840d0a25 0x9aa3c1c7290f05 0x170a50ec22d0546)) (q (w 0x28864288a1f933a 0xb9a511c23104d5 0x2896118826b06ee 0xd624eac9d507c5) (w 0x17ac4f54a278212 0x213442787bc9453 0x1d8642b87609457 0x28b63cf88610f71))) (q (q (w 0x1b02517c3cb0989 0x204c3ae4a318bca 0x96c4b2877c8ebb 0x28d642e88189467) (w 0x1e5251bc5570981 0x214c3584a3990ba 0xad4362472b8e56 0x1eb63d682fc9477)) (q (w 0x1b1251eca390f75 0xec42e04a3f8546 0x290e2ec86c09483 0x162c393c7271019) (w 0x7e40164a458fd6 0x29261e585ce948f 0x15cc525c66b0dd9 0x8c41a682e6949b)))))) (q (q (q (q (q (w 0x29460b785d0949f 0x170a511c3371445 0x18dc2e04a538c6e 0x295e1a18a0494ab) (w 0x1e0252cc9f51381 0x1cb43c34781909e 0x1cbc41185c68f0f 0xa8c3634a5b93b6)) (q (w 0x16062c083e294bb 0x202a52fc7270fa9 0x126a530c7e910ba 0x9cc3624a45948a) (w 0x28de2458a3694c7 0x182a532c5b30d51 0x21843e84a678d4a 0x1c8c3a64a699046))) (q (q (w 0x1d364038723804a 0x29ae11783010499 0x94a536c21706fd 0xedc2e04a6f8942) (w 0x1d2441c87b294e3 0x29d64e1881694e7 0x1fda53bc8610fe5 0x21743bf47f7909e)) (q (w 0x29ee32889b694f3 0x12ca53ec4db0d8d 0x1b0a53fc72f0fe6 0xaec3624a818576) (w 0x2a164f6884a9507 0x1312543c5390b09 0x2a2e2af8a89878e 0x1ab23ebc8450fad)))) (q (q (q (w 0x12643f487251096 0x2a3e4d386ac951b 0x1e52548c28d0d61 0x4a4055479594f2) (w 0xd0c3784a79857a 0xd1432f86f49527 0xa3c00380868deb 0x2a5e32d869e952b)) (q (w 0x173c2e9865b02e5 0x2a6e15282689533 0x143254ec16f0339 0x741874a9f890e) (w 0x215c3ed430f8622 0x1f6e4f485b88623 0x12524f4c48b1435 0x20761d085b7103a))) (q (q (w 0x12ca50dc0430475 0x1c5c38a4aa1876e 0x1c5e4fa85b68e2b 0x16da551ca8f0b6d) (w 0x10c24b4aa58742 0x2aa614986b0954f 0x6a555c1471381 0x185455247378e6e)) (q (w 0xa341788238955b 0x2ac60aa85c2955f 0x170c4afc95f1045 0x2ad601f823a9567) (w 0xd9a559c1551565 0x171255bc111064a 0x19c12e4ab98c5e 0x256c41e4abb864a))))) (q (q (q (q (w 0x6e41b44abd8cf6 0x17c25b4abf837e 0x6c4b687749583 0x1d163a2802492db) (w 0x20238cc8590e31 0x16da01fc113007e 0x21843ab4ac38c2a 0xe8c2db479f8f3e)) (q (w 0x259c12e4ac58c32 0x57c2e349678d66 0x14541ce84aa958f 0x17c18d825c9593) (w 0x2b3614e83889597 0x19ea567c4670d05 0x8b41264ad188ce 0x1cb43e14ad38546))) (q (q (w 0x1f0e14c86b28e5b 0x212c39288190b71 0x2a3c2dc48198d62 0x43e087858895ab) (w 0x270256bc2b90d85 0xab41364ad9951e 0x2b7631786ec95b7 0x170256fca770f25)) (q (w 0x14e42c14ae18c5e 0x19f2572c46715c7 0x2b7c11d4ae7841a 0x2b7e02f8043096a) (w 0x2ba639787f30969 0x1cae25a872b0ff5 0x125a575c05f0969 0x29dc4244aed93f6)))) (q (q (q (w 0x2bc608c858495df 0x1612579c1470479 0x1cbe3f9872f1012 0x1fce02f8119096a) (w 0x61257ac3b107e5 0x1c9c4264af7841a 0x46435885850e4f 0xe3c1fa484d8532)) (q (w 0x260424a4af9872a 0xedc1d089818966 0x1fec40987a695f7 0x2bfe0b185c295fb) (w 0x1822580c0c90b09 0x213c4134b038b5e 0x1e8a582c865104f 0x119c2c147a3909e))) (q (q (w 0x2c260af85c2960f 0x1b1a585c0430479 0x135c1fc4b0d89ae 0x1ab2587c3cb0bbe) (w 0x92393cb070e4e 0x184c2db49cd939a 0x1c943f489929623 0x1fa6583880b0e4b)) (q (w 0x96a589c4db1505 0x1ca641487290f4a 0x12a258ac1470b71 0x12c1654b17873a) (w 0x18bc3774b19858e 0x2c5e0198b169637 0x1bba570c3b115c1 0x18c42e04b1d8632))))))) (q (q (q (q (q (q (w 0x2c861e585ee963f 0x1c42591c1470471 0x2c9636086c70552 0xb9a593c04b0159) (w 0x19c43044b29845e 0x20f6430883c9657 0x1aa2404ca771011 0xb842894b2d890e)) (q (w 0x2cbe353840f12ea 0x16da598c6150b71 0x12144aa4b33873a 0x2046409881092ab) (w 0x170259ac2870d6d 0x12cc3fc88451052 0x1ab259bc3b71053 0xedc25b49e793ce))) (q (q (w 0x1d1e3a380249673 0x2cee12e89a304b5 0x1c9635687251095 0x97259ec9650fcd) (w 0x9fc575832715fa 0x27ec24a4b3f80be 0x1fbc4f8823a93f7 0x27c624284bc8fdf)) (q (w 0x2a163568a850929 0x2d061db846707b9 0x1a04421c8451085 0x2d0e42187be908b) (w 0x9725a2c99d0ff1 0xe841ee4b478632 0xaf41bf4b4988ce 0x2d361d0849a9697)))) (q (q (q (w 0x131a5a7c6610dd9 0x9725a8c3d100e6 0x1f143d44b538502 0x255626589548f53) (w 0x28ea3eac84f0fa9 0x1bf43624b558e0e 0x1d66427875896af 0x1aa240dc84f1035)) (q (w 0x213c3f54b598462 0x2d6e11882708fd7 0x16e25aec20d0d05 0x27bc24a4b5f8c3e) (w 0xedc4f7c3a107ba 0x20e43aa4b6188ce 0x1a601280690e92 0x1d560a182f90471))) (q (q (w 0x1bdc376833d0e25 0x2d96207860896c7 0x2d9e2e08a750b6d 0x215c3a14b69876e) (w 0x14341cb850e8e87 0x2db62ba86f096d7 0x26ac5b64b6f86aa 0x13342534b6d805a)) (q (w 0xd543784b71890a 0x2dd626b8a3096e7 0x197c5bbc34f0ddd 0x57c39485c096f3) (w 0x2274369888e8e53 0xf661ec858296f7 0x96a5bec5e715ad 0x2e0613e8b7f8636))))) (q (q (q (q (w 0x1425c1c42d08fd 0x2e16128824d01c6 0x9a25c3c6f90d81 0x12ca1b6c37706da) (w 0x15042c483778872 0x1ab457784b89713 0x5bc1344b8b876e 0x1f2e42b87ca971b)) (q (w 0x189e31380210c51 0x18a601287430e61 0x12d25c7cae91091 0x17ac3644b918a86) (w 0x208e41e88229727 0x116c1f9483d8cf6 0x48c060810a972b 0x3dc06a812c972f))) (q (q (w 0x2e561d88b949733 0x122c3544b9b873a 0x2e7e2b586f6973b 0x1b1a5d0c3c30979) (w 0x8bc1724ba38bd6 0x2e9e1e184c2974b 0x925d4c4570059 0x1b224aec46b12ba)) (q (w 0xcca5d5c5eb09ae 0x18e431d802514e6 0x2eb60aa825e94e7 0x1bda5d7cb8f0d59) (w 0x13bc3634bb18c5e 0x3c27780aa9767 0x2ede00780a2976b 0x2eca5dcc0d700a5)))) (q (q (q (w 0x13bc3644bbb8bd6 0x268c25a4bbd8bd6 0x2f062f586c2977f 0x2f0e0ef81dd04b5) (w 0x1e3a533ca6705c9 0x1c6e107801b0e36 0x12f238cc7190005 0x2bf425c4bc58aae)) (q (w 0x2f1e02f827904be 0x1a7a5e4c0fd070d 0xb9a5e5c699085a 0x201439f4bcd8d4e) (w 0x79c12d473f8036 0x158437841e983d2 0x2f460e581b0979f 0x8a3a1c7430049))) (q (q (w 0xb9a5e9c6230c4a 0x3541c14bd58206 0x20be42e882e97af 0x14423cbc84f0f2d) (w 0x3c056484f8c02 0x2f6e13c899497b3 0x11625eec48b0979 0x198c3044bdf881a)) (q (w 0x1a825f0c40d0b5e 0x1a7a5f1c6990896 0xfca5f2c4570892 0x17c4b34be788da) (w 0x2fa600780aa92cf 0x14d45f5c021062d 0xa2c1b24bed81ce 0x7141144bef8232)))))) (q (q (q (q (q (w 0x2fce0a681b097e3 0x54a5fac2b514d5 0x1c0437a4bf7838e 0x2ed61618bb48deb) (w 0x28925dec2c31779 0x18c45384a25869a 0xfe145803e97f3 0x259a539c63714e5)) (q (w 0x1c740014967850e 0x1c7e38f80028e3b 0x6a001c7210005 0x1cec00d47218e7a) (w 0x6e3a0801a8e77 0x9239ec7490049 0x1d3c01840258e96 0x1d263a980308e83))) (q (q (w 0x4da018c7510061 0x1dac09b474b8ed2 0x1b5e42d86d6826f 0x1d7a3a7c8130ff5) (w 0x1f143a447518f8a 0x1d0643087408e93 0x1eaa3a5c8610e95 0x2174018475390ba)) (q (w 0x4de42e81368063 0x1e223afc8570ee9 0x21643b7476990ae 0x1dbe42c878a8ed7) (w 0x1cd23bac8590fb9 0x211c3b84735908e 0x1c76423871c8ee3 0x1c8238fc8390e3d)))) (q (q (q (w 0x20e439e47219072 0x9640280248e7b 0xa3b9c7b70ee5 0x1edc00d40038f6e) (w 0x1e260f58bf08037 0x16e23c5c48d16a1 0x2bac00547ab828a 0x1ede13e815f030a)) (q (w 0x57c12d8a2d06c5 0xda23e2c31b04fa 0x18423eec119052a 0xe6a3fdc6090396) (w 0xa245914805881e 0x20e62ef86c69027 0x94412781d3029d 0x14b43fd8022908f))) (q (q (w 0x1fec31648578a02 0xe341d588598c12 0x215e295885690b7 0x217625480e50945) (w 0x218614a827d10d9 0x218443d827f10d1 0x2c8e0a7825490c3 0x1ea5a8c5b10b9d)) (q (w 0xea41f94bf1820e 0x2ff657e825e97f7 0x41c03a4bff896a 0x300e2448a649803) (w 0x3016342868f0c11 0x19c4603c0270af5 0x1c1f04c0988ae 0x40c0614c0b88ce))))) (q (q (q (q (w 0x120e2248482981b 0x303e229844f0735 0x6ba608c5db0b9d 0x113c609c6110ff6) (w 0x2f4c3044c158056 0x306607e812c982f 0x93a60dc05f0971 0x22b260ec04d061a)) (q (w 0x21c625a887100be 0x307e232845f0e89 0x3086224845307f1 0x308e2b985750059) (w 0x12a4612c38b0985 0x30a60d4860c984f 0x248448685391229 0x14f42a188fe921b))) (q (q (w 0x243c2a589008a7b 0x204a29ec90d0a7a 0x9ec43d454b85e2 0xa44446481390f2) (w 0x204e3578813050a 0x21ee43f82911121 0x21ec14b828d10f1 0x23fe0af8a1e90f7)) (q (w 0x243628e83a30929 0x1d9a3e7c0030f9d 0x186c3d5490f8e42 0x287e15786c2922b) (w 0x1f12615c2c10d89 0x13bc36247c5841a 0x30be2ef86c0985b 0x1b12615c4e71855)))) (q (q (q (w 0x17643614c31855e 0x30d6352826a9867 0xd8a101c2030d01 0x1d1261bc20d0512) (w 0x29fc424445d88ba 0x24b423388e494ff 0x30ee10687dc9873 0x8e261ec7cb0f8d)) (q (w 0xd8a17ac2f50286 0x11842c14c3f841a 0xbc411d4c418a32 0x5740ac894c9887) (w 0x311e03784c0988b 0x28e42dd8b170479 0x31260a38b17946a 0x1aba625c4cd0d81))) (q (q (w 0x6c41b4c4d90f6 0x1544de48378c42 0x2826504854a989f 0x1ce2628c29105e9) (w 0x1b12629c51f0a3a 0x193c2e74c5589b6 0x1874232867a98af 0x316e00383e298b3)) (q (w 0xd9262ec0450475 0x31861788c5f8222 0x10c5f78a3d0475 0x31561608c5498c7) (w 0x126a632c4d7185d 0x252c39b8c530746 0x79c0c0449b8e86 0x1fbc24b4c6783c2)))))))) (q (q (q (q (q (q (q (w 0x31a61788c628fdf 0x2a52635c00b0305 0x1c1d089930b02 0x27dc3cc87d70086) (w 0x2a9a2c0c79b0eba 0x1b3c49e49f798a6 0x1cdc01d8718952b 0x314c57684950746)) (q (w 0x12ca636c7431296 0x4ec4b84c6f8886 0x174217ac23905ea 0xbc25a4c718d4a) (w 0x1ffe39087fe98e7 0x25aa63ac42108fd 0x18fc101496b82be 0xbde17b8ab48407))) (q (q (w 0xf8255acc531295 0x13a1dfc007077e 0x5c42eb4c7781ae 0x162420b858498f3) (w 0x1d9e39e876698f7 0x40c2884c7d8236 0x320663b851098ff 0x19ea1efc00707bd)) (q (w 0x1622641c4630c2e 0x32162338b07019a 0xc845f7c2f117dd 0x46c232890e990f) (w 0x243e2c2858301d6 0x147c644c045092d 0x31fe63f850a9917 0x30da646c61f0cf9)))) (q (q (q (w 0x13bc41c4c3785e2 0x323e52a89289073 0x1f42634c28b18d1 0x121c29e4c9194ee) (w 0x1d9c08e4c93890a 0x121426584a2823b 0x325601984aa8ecf 0x325e08b80d10b09)) (q (w 0x32662c180ef0b15 0x1cea648cc9107b9 0x31dc2554c9b8e6a 0x327e0ac85c2993b) (w 0x311e24584d9188d 0x328614a811906cd 0x307c39c861d0d05 0x17643634ca39296))) (q (q (w 0x329e1788c3e994b 0x2a654c01b0fc9 0x32b63a18cab8e62 0xb2657c8430cf5) (w 0x2cc2658c5630abe 0x14942534b31828e 0xa2c50d4cb3890e 0x276638489d89437)) (q (w 0x32d604287510ff9 0x1c7265bc7091855 0x269411d4cb9807a 0x1a724d2c0431552) (w 0x8841c24cbb8442 0x32fe32785d0997b 0x304a660c6af1275 0x3c1fb4c138d4a))))) (q (q (q (q (w 0x331660e89be9987 0x66a663c0350475 0x97a664c16f055a 0x252a665c25d03ca) (w 0x1ca666c44101ea 0x19ac37b4ccf81fe 0x1ce46664cd18ae6 0x334e1518268999b)) (q (w 0x1d262bc5af18ad 0x5044b74cd586aa 0x335e1a682e492df 0x144266cc0fd0255) (w 0x149463b8cdb881e 0x1d0a66ec4871966 0x337e12e8ccb064a 0x2b9c670ca35107d))) (q (q (w 0x78c09a81a499c7 0x19ec4f186ae826b 0xb9c0e482ec83c7 0x261e4c387a099cb) (w 0x2a9a673c0bf0a21 0xee44a64ce98a2e 0x33b62f283fa99d7 0x614042836104c1)) (q (w 0x1ff43c187510f52 0xedc0038ac10ff2 0xf820c2c15f00be 0x2d142e3426194d2) (w 0x7c00e862a9583 0x33c6025824e99df 0x4ba679c1490b71 0x1bf43784cf581fa)))) (q (q (q (w 0x1bba67cc33d19ef 0x29842c24cfb8cc2 0x33fe08c8aa719fb 0x2b405480f9025d) (w 0x16a435c85a49a03 0x341610681809a07 0x8f2683c2c30d89 0x1f022c0c1470b02)) (q (w 0x1c2451d4d098fb2 0x42408182e89477 0x34360a388189a17 0x182a687c32704b5) (w 0xcfc1374d11835a 0x156c3784d1382d6 0x8140f4867c9a2b 0x346626c84c09a2f))) (q (q (w 0x346e06980cf092d 0xd9406680c9092d 0x105c24a4d1d9a36 0x32c1b14d1f882a) (w 0x153c37140cb86ce 0xa4c4d2463d8c7a 0x318618f8c60934b 0xb92690c1f1044d)) (q (w 0x28843574d238602 0x34960af82851443 0xd1c38185670de1 0x34a62b886f09a4f) (w 0x1702695c0670969 0x1ea412f4d2d8772 0x34c639087ae9a5f 0x121c25542fd85fa)))))) (q (q (q (q (q (w 0x34d657784b69a67 0x174269bc1730bad 0x17943644d3982e6 0x1e7c12f4d3b8e0e) (w 0x10c2c0479f8106 0x34f629c8aea8b03 0x1ea69fc5e10d8d 0x28ac1b24d4181f2)) (q (w 0x1bfc3764a2b8d62 0x317617d8c5c9a87 0xd6255dc2751575 0x6b43084d4583fa) (w 0x35260f9860a9a8f 0xbb26a5cc9b0011 0xbe411d4d4d835a 0x35462ee85d09a9f))) (q (q (w 0x1c4a6a9c6510e25 0x355637886f70cae 0x17526abc03d0e91 0xd3c1724d5982da) (w 0x357623386809ab7 0x1c145214d5f841a 0x358e37c8a429ac3 0xd8a6b2c29f04d1)) (q (w 0x25b40b34d6783ba 0x35a6099823892db 0x1bba0f2c1e51acd 0x9c26b3c7010686) (w 0x7ec0ba4d6b82ea 0x9c415380749adb 0x35be1a686f6854f 0x35c603784d5146d)))) (q (q (q (w 0x35ce37b86850de1 0x35d6333856f0ded 0x142c6bbc4570c11 0x33262f08cc89af3) (w 0x35ee20686530c11 0x1b126bec5390969 0x2026bfc4df0df6 0x7ec6a44d818232)) (q (w 0xc643784d4982ea 0x81c0a281809b07 0x350e2ad8d42840f 0x153602e854d0969) (w 0x12ca6c2c56d0981 0x36261db8d878a72 0x27d61d089f51555 0x1d2555c5dd14a1))) (q (q (w 0x19946884d8b81fe 0x10c4fa4d8d8b5e 0x30be2748c2e93eb 0x9ba6c7c05f0101) (w 0x50411e4d91854a 0x51409e89709b27 0x2026cbc5b91b2b 0x17602e84b501de)) (q (w 0x319e0ae8c670b85 0x252c0c081bd0e71 0x110425a4d99988a 0x319c6cc4441896e) (w 0x25ba25bcd951b2e 0x150c2c1496f8746 0x154419586e29b33 0x2cfe2a18b3e9b37))))) (q (q (q (q (w 0x36762d786610bad 0x4b2500c27b1401 0x3741c24d9f81c2 0x368e0e381ae9b43) (w 0x2926d2c1cf0451 0x28d42db4da789ca 0x36ae272804e9b53 0x2fe2657ccaf10a1)) (q (w 0x36c174495f92be 0x1ccc0064dad81ce 0x4646a7808713ee 0xbbc1b449f78086) (w 0x36be1168c029a9f 0x9c26d8c20b0e89 0x22726d9c6f11802 0x38c0274db58c62))) (q (q (w 0x45c28f85849b6f 0x119428e8d989b73 0x36ee13a825a9b33 0x1146dc8a61092d) (w 0x1abc4d38ac294c3 0x36f61e285ce934f 0x36fe23e870b0b59 0x18b26e0c4050c1d)) (q (w 0x2dfc4594dc38bba 0x1ca6e2c8d9118e 0x25544eb8dc7820e 0x372637e8a1893af) (w 0x19b46e5c3450ddd 0x373e1a386f09b9b 0x5b42e84dd18aea 0x168a6eac5dd1ba7)))) (q (q (q (w 0x3126ebc47d09ba 0x8bc6784dd981aa 0x10cc07380229bb7 0x121426684a29bbb) (w 0x1abc4f1867c9bbf 0xaec00849e3841a 0x1c8c41d4de18572 0x378e0eb80229077)) (q (w 0x379618383090045 0x94412680e31bc5 0x9b4507826a9bc7 0x37a636f85529bcf) (w 0x1d0c09e873118d5 0x170c1db81e919d6 0x3c4428899d0f06 0x97c032805f04b6))) (q (q (w 0x1b0a635c84912ca 0x37b62f38deb855a 0x1f6e0a387db0a95 0x3540a7818906fd) (w 0xa7412a826905ce 0x255a6f7c01d066e 0x37be19b8def01ae 0x37c61fc838b07f5)) (q (w 0x1ac26f9c04b094d 0x1ec0554a7f94fe 0xcc431f86e29beb 0x19ec67085b68c7f) (w 0x6626fbc4670742 0x32a42354df982f2 0x1a94152826a9953 0x274e4e986ac9bf7))))))) (q (q (q (q (q (q (w 0x37f6138818f04d5 0x2b526ffc1bd06c5 0x8341b44e018c2a 0x3816207850a9c07) (w 0x19ea703c3271329 0x37a221dc43b088a 0x1114637474d8e9a 0x1c8c4038552888b)) (q (w 0x201e24786a88aa7 0x36c2637c17504dd 0xabc3634db1840a 0x382626784c09bd3) (w 0x170c41687a91a1d 0x1cda705c27d02be 0x8c45ce4e0d8c3e 0x383e14b86ae973b))) (q (q (w 0x2a12708c22d19a5 0xe2c1fc4e138746 0x139c6524ced99da 0x316c2da8ace9c2b) (w 0x1e043ea8843030e 0x119c2c4880d101e 0x1c14a8119041a 0x386611686a89c2f)) (q (w 0x19f2505ca0b04bd 0xd0c54d4e1b8c2a 0x193641d864c9537 0x1bba70ec1330b71) (w 0x38863808e1f867a 0x8bc3544e238ca2 0x1ccc62984949c4b 0x12c5ec4e278012)))) (q (q (q (w 0x35f2714c2b709ca 0x1b5a577c6ad15de 0x27b424a46d78e7e 0x278624589e09c57) (w 0x30aa698cd3105fd 0x34bc4164e2d8dfa 0x38be1938dba9a5f 0x2ad2718c22d1709)) (q (w 0xd341344ab58c76 0xa540c34e338462 0x12143544e35800e 0xc9c0af8dba9c6f) (w 0x38ee13a82389c73 0x1fc2197c32f04b5 0x38fe0408e3d8ea2 0x390649e8b911215))) (q (q (w 0x335a721c1f3035d 0xa946894cd78462 0x375632d8dd49a27 0x1d5260ac4571829) (w 0x122461347558512 0x216e1c7885a984f 0x343256fc27915bd 0x9f40c24d0d8522)) (q (w 0x391606b8022830b 0x381a723c61b19e5 0xa3c2c04e0784fe 0x39260fd802c8b03) (w 0x26ea725c00f033d 0x7bc0ce4e4d820a 0x261e4c389949c9f 0x19ba728c6d3118d))))) (q (q (q (q (w 0x1b444894e5383fa 0x119c6488aa08da3 0x244a648c3b70742 0x19a43774e558daa) (w 0x396633386ec9caf 0xd4c72b4e5b8ae6 0x152c51e8ca69cbb 0x397e1568174994f)) (q (w 0x3602730c0e3062d 0x9a26c0c0430516 0x10bc29a4e6382d6 0xe34289850b01b6) (w 0x111c21084809ccb 0x399e2158534888f 0x36d644f8db51135 0x39a63788e4d0dd9))) (q (q (w 0x30a735c01d0a69 0x39b6289850b01b6 0x2da2737c14710f9 0x446764e718742) (w 0x13a469d82c1057e 0x170a676c5e508fa 0x21e40af8aeb168a 0xb0415f888d10d6)) (q (w 0x5c42e84e738552 0x39de1d08b669ceb 0x307a73cc4d30979 0x2f4c34e4e7b8222) (w 0x8922cac595024e 0x1bb273ec699038a 0x4a42d54e7f8cba 0x118c1cf83dc9d03)))) (q (q (q (w 0x57c0b1814a88c7 0x3a161e384bc9d07 0x30a743c0bf05d5 0x19b437b4e8981fe) (w 0xec05887489d17 0x1742746c7390e32 0x102c0d84e8f8bc2 0x2fe45a284b89d23)) (q (w 0x150c55044b9876e 0x93a5a2c82b0e9e 0x7d40d74e9381ca 0x2cea74bc6ef1d2b) (w 0x3a6e18d8e998502 0x323274ece950c19 0x349443e4c8d8416 0x18240fb81ae9d3f))) (q (q (w 0x1b3448941af8c1e 0x123c751c93d1d43 0x3a9e19386e29d4b 0x2c163718b050b85) (w 0x170c221863b1945 0x1e94421899d0b8e 0xd8c065825b05e6 0x28cc0c04ca3956e)) (q (w 0x231c117824d0272 0xd8c177815f1946 0x83465088750576 0x2d440fd81729467) (w 0x1eb2651c6a50ba6 0x6ec1af80cf0e86 0x8e411e844301e2 0x96c12f8c670302)))))) (q (q (q (q (q (w 0x1e1c3ce85c30b8e 0x205c41089c312ca 0x9dc0af81470b76 0xd7e0848bd48377) (w 0xd3c17281f70ded 0x130424280508f3b 0x36c74447ad80e6 0x144c4f0850b1043)) (q (w 0x3a262288bd58916 0x9b42e98e4d0ba1 0x131c26c80729c9b 0x325c6544ea9897a) (w 0x75412a4eab8b06 0x39c1894ead83ae 0x1bbc72482709d5f 0x3ace0ea82529d63))) (q (q (w 0x129a75ac1d302a5 0x37c0708cf10d4e 0x133c2544eb78096 0x14ac0114eb9890a) (w 0xf242ea4ebb8a5a 0x3afe2ed86591d7b 0x5242dc81c30471 0x33c20e873a9d83)) (q (w 0x3b0e11c823d0b76 0x3b1648e85171221 0x343a74ac2df1d29 0x37fa0abc27d02ae) (w 0xcdc1344dff8386 0x93458c82529d8f 0xc1418180229633 0x3b2e33686ee9d93)))) (q (q (q (w 0x42a650c20d1941 0x3b36090835500d6 0x2e1a767c3531d15 0x168a768c4e30bca) (w 0x229a66cc5ad19b2 0x21b2769c299050e 0x3b4e769886f0502 0x17ac27182ad0d8d)) (q (w 0x3b5e26689f09dab 0x3b6615782ad0021 0x3b6e1b18a3d0471 0x2a0454184ef0be1) (w 0x2fc20380229503 0x121c54f8edd8a16 0x3b7676e850c9dbf 0x377c07184310045))) (q (q (w 0xc344df4ee196e2 0x1a5434781d8861b 0x3b8e023824e937f 0x2de4377865d0059) (w 0x34d669a86ac9dcb 0x1aca773c1ed044d 0x52417e4ee984f6 0x2b7c28f851d1b02)) (q (w 0x2b7e4c7805f1616 0x308c775c48d098d 0x3bbe00a80aa9ddb 0x3bc600a84f10151) (w 0xb2779c7130dd9 0x3bde3358ef58cda 0x3be60b8835304d1 0x53a77dc1cd044d))))) (q (q (q (q (w 0x2e165c28051003a 0x3bf6116829f1cc5 0x8a277fc6670ded 0x3c060ce819b039a) (w 0x2e32781c7130de1 0x6ba782c22d053e 0x1dc439d4f07881e 0x1a5c0e882248ee3)) (q (w 0x198c0164f098d3e 0x16c42eb4f0b8cca 0xd0419f802c9e1b 0x42422b89b89e1f) (w 0x3c4e0f7869c9e23 0xb9a60ccc190709 0xf442eb4f15866e 0x3c663e6873a9e2f))) (q (q (w 0x9ba6a8c6571aa1 0x3af278dc35500d6 0xf347764ebd8cd6 0x178c75e4f1d805a) (w 0x16442c684a29d7b 0x12ac04784a28b1b 0x16460b5826e811f 0x3c7e254885d009d)) (q (w 0xd4c790c3550059 0x3c960a087149e47 0x3a12793c16b04e1 0x145464a4e858996) (w 0x24dc605891e992b 0x3cae4448f2990ea 0x3cb6598861519c5 0x3cbe1aa85670ded)))) (q (q (q (w 0x5ca798c38d07e9 0xa5c61f4f3383f2 0x39ee73d8366987f 0xcd275cc04b1d71) (w 0x4646a543358f6a 0x53412a47b5822e 0x3cd635282509a97 0x3b8a79bc6610ded)) (q (w 0xe6a771c023061a 0x3ce61d383f50842 0xcc4e4c9c90475 0xe342884f3b8956) (w 0x3c44e64f3d890e 0x97c12d81e90776 0x110c424896518d6 0x57c428899d0b86))) (q (q (w 0x57432285c2939b 0x38162478e0498d7 0x3a0279fc9e50d5d 0xa240c14e818e16) (w 0x3fc03d4f41828e 0x3d160fc83589e87 0x3d1e08280ff05d9 0x2f4c743cde51d0d)) (q (w 0x3d26117860b0c46 0x3d2e0118407182d 0x24f47a6c6cb1261 0x94c15b80509e9f) (w 0x38044984f51849a 0x24941db88e69ea7 0x24a45a28bf89eab 0x24f44858931123e))))))))) (q (q (q (q (q (q (q (q (w 0x242c2a1891e9eaf 0x6ec4514f59927a 0x6ee49488891166 0x24da7adc2b90499) (w 0x33c27abc8eb1eae 0x2a844824cf18566 0x3d7e1a18ef29ebb 0x2a405580dd00a5)) (q (w 0x24dc56189309ec3 0x3d961f684a69ec7 0x30a7b3ca95118d 0x4042874f6981ae) (w 0x1b4c4984f6b8212 0x7d43054f6d918e 0x1b3c4634f6f83fa 0x3dce1a78f4e9ee3))) (q (q (w 0x24da7baced30d5d 0x269a7bbc9310c2a 0x1c443624f7984f6 0x4240808a9e9ef7) (w 0x242c4af89369efb 0x257e47589311252 0x21d4459805f0971 0x24c4494890b126e)) (q (w 0x8418944b991d6 0x10a41d74f7f803e 0x152c4444f8187d6 0x3e0e46388a311b2) (w 0x3e162b7848f0a15 0x235a4a1c93f1285 0x250e4a188b104ea 0x3db27c3cc5d106d)))) (q (q (q (w 0x57c4bb4f739ee6 0x3dac7c2802c9f13 0x178469b4f8b871a 0x3dcc7c58f4e9a6f) (w 0x3d767ae89229ee7 0x5440ec4f8b91ca 0xfac214847e9f1b 0x224470b886a9f1f)) (q (w 0x227c44988791132 0x3e461c6850a9127 0x9427c9c5690059 0xac1ab4f95845a) (w 0x23445fc88d49f2f 0x23aa464c8cd1192 0xf345ee48d19e56 0x12f426d8cce9e57))) (q (q (w 0x33141264f99898e 0x3a72662c22d053a 0x305274ec1fd1852 0xb4247850b071e) (w 0x3dcc1c68f6b1d3a 0x3e762438f909f37 0x143c35182df0c1d 0xb7c2884f9f8a16)) (q (w 0x3e86304860d0d46 0x3dcc1c68f9f1e22 0x37941294f739f36 0x36c08080c29f37) (w 0x23f4542893a9f3f 0x4041c685129f47 0x3e7e7cf85129f4b 0x24a449b87c51111))))) (q (q (q (q (w 0x1f1646388b311b2 0x32ea7d3c02b06b5 0x7f47894fa98e0e 0x3eae186824e9e27) (w 0x24a449d896b1111 0x218446b4fad9166 0x123c7cf486190f6 0xbc43e24faf871a)) (q (w 0x231c46c88a31f63 0x3ebe7d78f729f67 0x3a747b381091311 0x3db47b98faf0a02) (w 0xdc41b985aa9d3b 0x3dce061851286e3 0x24da7d7c1fd0dd9 0x23ac485892917f2))) (q (q (w 0xa7c7ca4fb59262 0x3e9e0148fa69f2b 0x94c12682a100a1 0x3ee629480229f6f) (w 0x3e7e247840f1f3d 0x3eee28086eb0c11 0x140430484570ce1 0xb6c16981d89f7b)) (q (w 0xb6e082802c85a7 0x2f727cdc22f1f35 0x199c5ef4fbf8ad6 0x2f6c43a4bdf8ade) (w 0x3f0648588a31166 0x15ac7df89bb0dd9 0x3f160d58f8c9f87 0x3e927e3c5af1e9d)))) (q (q (q (w 0x6ac3074fa58212 0x144c16e86a89f93 0x3f2e1a7898885bb 0x123c16e4fcd9e9e) (w 0x4245d442dd9f9a 0x3dbc4a482df0a26 0xe3c1c6848f0c1e 0x7d40f781d89753)) (q (w 0x3f2c37384589edf 0x3f3e11781509f9b 0xcf411582d30d51 0x3e4c76b42d3869e) (w 0x3f462ac84589f27 0x3e941c7838d05b9 0xb7674e8ba9091e 0x190649286411259))) (q (q (w 0x190431b86331245 0xedc7698a5a8c83 0x23ac494893b1216 0xa1418d8fac9753) (w 0x24ec44488b311b2 0x15c40164e9d918e 0x3eb610d869c9f4b 0x23627e9c1471145)) (q (w 0x168a190c8c70642 0x2a21f6c3ed07d6 0x22326a0c0ad1a82 0x9c249fc93f1286) (w 0x40c7b44fd582e2 0x24a455088ea9faf 0x212453b8fd99216 0x3f5c2884fdb8d5a)))))) (q (q (q (q (q (w 0x17c4594fd78a16 0x24ea7eec875096a 0x155c4f84fdf9546 0x3f8e0a6824c9fc3) (w 0x3f7e7bb839d1fbd 0x3f96336816d0bad 0x9a413882ab00e9 0x3fa60168fe782d6)) (q (w 0x367430581f30059 0x2f8467d85710dca 0x30a27f5cf370b5e 0x1b3c4614fed8cd2) (w 0x9ec149886c9fdf 0x18240fb860e9fe3 0x2314369892e9fe7 0x2a340688a84918b))) (q (q (w 0x1dc63b8814a9feb 0x36827fbc0431519 0x3645eb4da181c6 0x3fe632886f297af) (w 0x3fee34081bd0cf5 0x3ff645e86d31231 0x3ffe00982c90329 0x142a800ce4904dd)) (q (w 0x30a801c40d0ab2 0xa7c126500581b2 0x10346bb5007845a 0x402610981d89aef) (w 0x143a6bcc40d1af1 0x3fc263500b81fe 0x403e3eb8c5aa01b 0x94a805c1072015)))) (q (q (q (w 0xac412650118066 0x13846f95013861a 0x9a4046827089c3 0x4056078894a811b) (w 0x405e24585570a15 0x24dc48f8b4111d5 0x2e025a0c9291216 0x1bec68a4b8182be)) (q (w 0x144463f80c29a2b 0xaec02850198d4e 0x236280dc253049a 0xa8c4234fb19f62) (w 0x1ef4519501d845a 0x407e18d827d0f46 0x1aa2810c8b31702 0x35e459546038c06))) (q (q (w 0x5c41344b2b9fe6 0x22cc31b8e0aa047 0x24a449b888911b2 0x121c7eb84a69c17) (w 0x301e0158c06a04b 0x19c2813d00b00e9 0x3d2a338c6091fe6 0x15742874f4b8ca2)) (q (w 0x274c49d50298182 0x23643188ae6a057 0x222449489371262 0x3ddc2db8a35107e) (w 0x8bc1808cf0a05b 0x38fe02f8e3ea05f 0x40c64448d0d1145 0x7fa7e9cfd31111))))) (q (q (q (q (w 0x29a47da418b8316 0x115c2eb50339682 0x3f4c4e9503588a6 0x108c05f8022a06f) (w 0x3eb2211c50b0a1a 0x1aa27d6c65f0e02 0x2de2170c60f05c2 0x2d1453850398df2)) (q (w 0x35e47f9802ca077 0x7626bcc48f18fe 0x3d720c5c1a70316 0x7fa472c8e512c2) (w 0x69c8044f5d82d6 0x40f67e782e4a013 0x3d3a81fcde505c9 0x41061c6838f1af2))) (q (q (w 0x8540ec82d70d51 0x24ea821c023034e 0x4e482183a71fb6 0x14dc1c7839d2056) (w 0x40f681e89bea057 0x8bc821d0371275 0xe7481585dd0d52 0x15ac63f856f005a)) (q (w 0x144405f838f2082 0x35e47ef848f071a 0x175a7efc38d071e 0x7dc2eb502b83da) (w 0x18cc6fb504583e6 0xe3c6bc8f6c8c67 0x142c1c68fdf208f 0x3d3a7efc38d091e)))) (q (q (q (w 0x34547a750499fe6 0xb2825c2dd1fbe 0x413e2b7904da072 0x35e42478c7f1e9e) (w 0x41467ef838d071e 0x1bbc829c65f0059 0x3db282ac56f0ae2 0xe341c78d7920a2)) (q (w 0x3b248048022a0a3 0xb940f58380a013 0x7640f8902aa0af 0x17c435482d71f9e) (w 0x35e48254fcf834e 0x415a815c38d071e 0x412e1178301056a 0x23ac47e8633123d))) (q (q (w 0xe9c80446339262 0x40ca804c1510be2 0x412c76590090bd6 0x15bc2b586fd005a) (w 0x3f7c16e839d2082 0x31fc828838f1af2 0xe342478511017e 0x23244695009a056)) (q (w 0x40ce2f090329193 0xea41d580231f9e 0x41661c7838b073a 0x222448f858110e9) (w 0x224c2c0c8eb11fa 0x1aa40b88df5045e 0x3b2c2eb86b90d76 0x224e2f880150cda))))))) (q (q (q (q (q (q (w 0xe7444985df2059 0x40ca449c38f0716 0xb482c88930bd6 0x33d4820856f0ad6) (w 0x3f7c16e839d2012 0x414429b838f1af2 0x123c28880bf18fe 0xb2449d02b071a)) (q (w 0x3e4a7efc5590aba 0x15b401650098ada 0x18cc49b502b8ad2 0x14442346339eee) (w 0x224c1c69046a067 0xe1469086ee9127 0x2b9c4444d218dfa 0x16062c088a2a083))) (q (q (w 0x123c1c688930a15 0x3aec0d58f669127 0xb42b8904792ea 0x14041c78ff31aee) (w 0x14547d150519126 0x4146449839d20a2 0x2b45d450599e9e 0x410c2ee818f0322)) (q (w 0x69c67a81ff02aa 0x3e3c32f8fad042a 0xe7482c856f1316 0x1284296849d0752) (w 0x3394118822f0a4a 0xb7444985031d76 0x2ea47df8f4e9753 0x224c24e90510716)))) (q (q (q (w 0x3e3e7f2898a9753 0x2ea42f685f51e9e 0xea4828838f0716 0x3e8a5d4d0511eda) (w 0x224c7d6c515073a 0xb25d4cba92087 0x41462b785711d96 0x10bc2f29047075d)) (q (w 0x411e7a788931752 0xb7482386f920a9 0x41247ef50479752 0x41564498501071e) (w 0x411c60489491ead 0xdfa4a4d0550752 0x24da604c3850d76 0x416648f88eb160e))) (q (q (w 0x236c4458e1710ed 0x3dc449c892111da 0x41c07e80a51812 0x6ac0e481c50af6) (w 0x14dc16e89751aee 0xe3c250849d208e 0x2ea44a485e1002a 0x41544498ebb0752)) (q (w 0x3ef47a748779e9e 0x21dc1c783af0bbe 0x224c2179055180e 0x29a43bd0471752) (w 0x3b2467a84b90586 0x17c401681a705d2 0x33941188bf10a6e 0x33943528fc90752))))) (q (q (q (q (w 0xb47f68f6c91b7 0x140c280842f11b6 0x15c42b782dd1a2a 0x1284296849d1752) (w 0x411c43b88931d76 0x207c408905891b7 0x177c7f58f770b6e 0x14dc28a839d11b6)) (q (w 0x2ea468a90471126 0x236e43b838b05ba 0xb46908ff32059 0xe3c1d785eb0bbe) (w 0x14d400e80e101ce 0x1404217839d11b6 0x2ea468a90471126 0x21dc2b8856f05ba))) (q (q (w 0x834422880e90ef 0x220c4668b0708ce 0x2116483890111be 0x23aa441cec905d1) (w 0x412480448db88ce 0x15ac280838b071e 0x237e4498ba910ee 0xeba476c99f1701)) (q (w 0x237c4498921885e 0x25263388f4e91bf 0x15a446f85df071e 0x140482388770ad6) (w 0x183a43bcba91126 0x17941d748df8392 0x30262ef83ae9753 0x5441108ec903b1)))) (q (q (q (w 0x3f247b34d218356 0x3aec7a7838f071a 0x3f247a74feb9126 0x40b61d485eca013) (w 0x3fac16e88771ae5 0x71c81f502da05a 0x25d281fcf9b045e 0xa44a450478356)) (q (w 0x29a45a049498186 0x242c475892914e2 0x18bc1c58ed70752 0x40b47f58d730dee) (w 0x224c16e839d0a4a 0x11d47e84feb90ee 0x3794117901a9fa3 0x2f3c2cc8fbea05b))) (q (q (w 0x32f665e8022a093 0xe34804c38f2011 0x21dc73285290046 0x224c2178feb091e) (w 0x224c7f58faca0ab 0x144c29489489f5b 0xe3c1c688771cca 0x10bc7d68ba9091e)) (q (w 0x252682a8feb1126 0x3eb44a48d151cc9 0x3fac247887705ba 0x224c8048eba9293) (w 0x3eb67b3838d2086 0x123c01680c10a25 0x19ac7458f6d1fd7 0x3eb479b86f7071a)))))) (q (q (q (q (q (w 0x3eb616e894910ee 0x34dc7f5866b1e9d 0x17641708b591f9e 0x144c75d838b0bc2) (w 0x177c1c7838d10ee 0x224c2178c09090e 0x3d9c170c9491f5a 0x224c79b8f6c9127)) (q (w 0x252443b82dd05c2 0x69c1e68fea85bb 0x21de0e9831685c3 0x2364459829712d5) (w 0x224e49488891276 0x2ca417581f50361 0x39ae0108e6a9a6f 0x1d2a7d6c4090059))) (q (q (w 0x3aea09dc13b02b2 0x12c27b4fcf99ca 0x21d2804c4a30956 0x149425150438536) (w 0x41661c884c6a0ab 0x34427dcc5271f71 0x1a9c1764d118caa 0x3b8e1598ee2a0b7)) (q (w 0x3ee42d483ef0b4d 0x12ac6d584a287df 0x24da82ec4871d76 0x8a82fc931163e) (w 0x143428580bf0806 0xe6a831c48f20c3 0x3aec25550658786 0x182422a8670a0cf)))) (q (q (q (w 0x123c338c40f0736 0x23ac1db890aa0d3 0xb9c2818d72a0d7 0x41be2b78e7ea0db) (w 0xb2838c4091f09 0xc1c7db507386a2 0x3aec54f4fb7803a 0x3c561188f14a0eb)) (q (w 0xb9283bc99d12ed 0x18dc75350798396 0x24dc49488b311b2 0x228c13d88b2a0f7) (w 0x1a9c30082eaa0fb 0x1442300cedd0a1e 0x3c5283fc40f1d4a 0x14942704f159d92))) (q (q (w 0x3d462244e1890e 0x121c026906681eb 0x41d475d8c9c988b 0x419e1078680993b) (w 0x2512840c0db0a25 0x420e2728945890e 0x122c2ab84d1097d 0x421e2ae8b6aa10b)) (q (w 0x24b448c8c390cf5 0x42262658bdc9873 0x155c65d8fb90b45 0x422e385847d09a2) (w 0x4aa6ebc5251bad 0x8f2846c0f701aa 0x1d5465ccec31972 0x267451c8d0d193e))))) (q (q (q (q (w 0x1abc4258a3510a2 0x1882761c1470522 0xa443a188331d82 0xcac6ff8f869067) (w 0x28e476186471066 0x1e0c63388550e5a 0x343420e8851133a 0x1abc4258a350b76)) (q (w 0x32e2761c1470522 0x28e46868c9f1d82 0x212c51a8851133a 0x32e60a382910d5e) (w 0x20d439f80450479 0xffa310c2910c42 0x45c2c5443f887e 0x171a7c3cc53106b))) (q (q (w 0x31b20acc1590776 0x1f740054c6d8a92 0x6f40e18735030e 0x31b43a387ab028a) (w 0x151c3708329193e 0x1eaa370c2970a92 0x71c0a747359bfe 0x34c462f894a9bff)) (q (w 0x2c444a44c5f8e72 0x137482a4949873a 0x18947dc5055890e 0x11f4268908b0b46) (w 0x1f340ac508b8e16 0x1c5405c8d5682b3 0x101c21a40b98ec2 0x20cc2a8890a8ec3)))) (q (q (q (w 0x191c46c841d2116 0x343463385bb0c5e 0x3f4c1488cb91d86 0x17dc33a88a311fa) (w 0x28d43c18a390a6e 0x1f36428899d1096 0x101c633c5270869 0x6ac011508b8c46)) (q (w 0xcdc6f782e5211f 0xfba848c30d045a 0x32ea093c023024e 0x11f438581270c4a) (w 0xfbe20f85b6824f 0x3e8e47e83a31f46 0x1cb44258a350e69 0x34743a2473590aa))) (q (q (w 0x23f44858fa30aa2 0xec436d85c0a127 0x425629b84d117ba 0x4254485854f2125) (w 0x215439689ed0e6a 0x21444ce884b146a 0x53c72282528a9f 0x379417282e70356)) (q (w 0xc8618c8321045e 0x5760ae86490b85 0xb445981231599 0x1a2432986551612) (w 0x1c2c18681270c5e 0xc8414b854e8247 0x422c0ae812311b2 0x28d44ce89490f9a)))))))) (q (q (q (q (q (q (q (w 0x14dc7a7884b10a2 0x153e35685f308fa 0x1b6c39a8c9f18d9 0x23f448f85470dc2) (w 0x1cb43c189ed07ae 0x5744258a3510aa 0x1d1a344c851133a 0x151c2a48c6d02b2)) (q (w 0x57442589ed0a86 0x2f720acc851133a 0x16cc40245438786 0x1f3602a80808dc3) (w 0xa7424b826d0afe 0x22cc4518037045a 0x5540af8833096e 0x1cc40c381810016))) (q (q (w 0x643d58145037a 0x15240ac8743002e 0x23f446c891f0a8e 0x17dc1eb86750d12) (w 0x1d743c18a3913da 0x5744258a3510a6 0x21d200bc851133a 0xa6c7ac88b3188e)) (q (w 0x3d3c2f98017050a 0x5e356854f0a6e 0x22220acc4d10a85 0xb748454017802e) (w 0x5c49441bd8c46 0xc8476188a2802f 0xd94075894a8537 0x12d468e8d310e72)))) (q (q (q (w 0x191c0ac890b1f46 0x3b0c45183210dc6 0x11f40de85f70cea 0x21543968a7713da) (w 0x26740ae884b146a 0x217c367835d10a2 0x1cd20acc6af1092 0x17dc33a81590536)) (q (w 0xd74357847d037a 0x2fc847415991fa 0x12de173829b85ca 0x49c451862f1971) (w 0x11f40de88d90246 0x23f43578851133a 0x3d3c2f9801702b2 0x25ac1a488b2824f))) (q (q (w 0x3794117832105ca 0x3b0c01688a3035a 0x23f41ae85f71ee2 0x16541c241598cea) (w 0x3b2432a821b0672 0x3dc446c802d0e16 0x8bc14d89568a87 0x5642a1429b861a)) (q (w 0x6f4093855d0ab2 0x49e7a785f308fa 0x6f446c81231145 0x1ab4428899d08fa) (w 0x15742ac85428247 0x49c14b82910246 0x3d3c2f9847d037a 0x1cd43238c5e8247))))) (q (q (q (q (w 0x1b3c42a872d0dc6 0x2572093c84910be 0x10d428a85830872 0x1704311840708f2) (w 0x49c19586dd0642 0x3b0c4518db9121a 0x17dc1eb8675123e 0x20444f6829706ba)) (q (w 0x26740ae884b10a6 0x252447e8e0f10a2 0x17cc707884b146a 0x5e09180171e9e) (w 0x424418c896b1165 0x3b0431041598536 0x150e4518fd3162a 0x22cc2a7c9cd158d))) (q (q (w 0x2bb40198255053a 0x11e421a8515029e 0x5640108623080e 0xf5c33a85430602) (w 0x212c51c8a350bee 0x29aa2a1c851133a 0x228c8488021029e 0x9cc14282911166)) (q (w 0x27b44a4890d0a86 0x1ab446c884b146a 0x3d3c2f98f71123e 0x222447e80170246) (w 0x48e28382ea802f 0x20da2a1c4390b81 0x1d542dd82fb083a 0x212c51a8a390472)))) (q (q (q (w 0x165668682971c1e 0x381200bc0171251 0x48c30646218a4a 0x8bc7028ebb0356) (w 0x3d62091c5371bca 0x3aea344c5372112 0x8847e246dd9a42 0x14dc09186dd1dbe)) (q (w 0x267452041239d92 0x1b7670788510d12 0x30414d8d2120e9 0x194c32a802d0676) (w 0x222436e88d90246 0x14dc3108f710db6 0x48e2f98f4f002e 0x391454789491a65))) (q (q (w 0x48c3128ebb20ea 0x48e7a780170a6e 0x11e41d6852b0869 0x24a214dc623080e) (w 0x3d3c00b829b0246 0x41542f941238be6 0x379425b46db85ba 0x34c09346dd845e)) (q (w 0x213408c8c7b06ca 0x8d4190908310ea 0x1cb44298811052e 0x222446c8e0f10aa) (w 0x228c7e9859481a7 0x21444ce815d01a6 0x247c44488d91c1e 0x410c0ac40d38bee)))))) (q (q (q (q (q (w 0x33c17e4127a106 0x3b0411e8239083a 0x212c51a8a390b76 0x3f4c1488d0d0d5e) (w 0x1b3c44481271146 0x19d4069835d1ee2 0xb7409185f30536 0x24a47a780170db6)) (q (w 0x31140268f64819f 0x41fa069cebb090e 0x343443e4123817e 0x3aec3098123111e) (w 0x2f4c2f980d3152a 0x3d3c00b80cf0c4a 0x16cc2079064802f 0x48e75d8ede819f))) (q (q (w 0x252c23581110b0d 0x252c235810e824f 0x5663238d2c821f 0x6c39c87e5021d) (w 0x5762d98b64821f 0xbf60608ce520e9 0x3aaa00bc0171275 0x1f8c09343218926)) (q (w 0x49e2c187390872 0x87c0d5814d03b1 0x1c9447e4587860e 0x3a1c011459591d6) (w 0x2fc28946db845e 0x35ec6888fea8e4b 0x16a239ac5b3081e 0x2fc7dc860101be)))) (q (q (q (w 0x23ac55288fc8f57 0x16cc20787fa8fc7 0xe6c5708c16900b 0x3c1a419c5b3081e) (w 0x5347a8488f8b66 0x257600e822f060e 0x9324b5ca8f0fc5 0x2a3e183814d045e)) (q (w 0x20da2c3c6250b0d 0x27b44c98ff5083e 0x2b6435681c11096 0x23ac47e896b0742) (w 0x17dc00b85e90cea 0x6f623d81bc802f 0x12da00bc0171275 0x14b4288496b9d92))) (q (q (w 0x121c2078833017e 0x214451a899d1292 0x5c49486ad1096 0xc6413740179ee2) (w 0x103c75d8ce69067 0x121c0ae862517a6 0x3d3c00b893a9327 0x2b661468f3a802f)) (q (w 0x2d96158814d0329 0x311e76483390709 0x30a65e986551851 0xb92636ca351291) (w 0x30c2874cb9834e 0x34460fa82e699cf 0x1832690c4e51be5 0x24f263ac69d18ea))))) (q (q (q (q (w 0x122c0674017802e 0x149c23b85a29a5b 0x5347dc90609a63 0x37940a690109c8b) (w 0x14542938fb9092e 0x38147a74e87845e 0x27b447e8e871d57 0x24ec2f786ad1096)) (q (w 0x972743cf71002e 0xec45ee46df8dbe 0x21444ce893714aa 0x3b0e49d86ad09a2) (w 0x1cdc38a81610e85 0x228c6cd8983008a 0x24dc31b8a5311b2 0x267442f849702b2))) (q (q (w 0x214442483a313da 0x242c3568a851096 0x14547dc81b51d86 0x38147a64ec39276) (w 0x5c2f688fd1d86 0x9ba743c9291d0e 0x294c01681550692 0xa7c02a89371ee2)) (q (w 0x217c53b907b096a 0x1ab44288849133a 0x1d12761c93b1216 0xa340ed8ec118ba) (w 0x3e8c451802d1b36 0x56449b863711b2 0x28d451c899d10be 0x1ab442588511092)))) (q (q (q (w 0x24a476188fd1216 0x14dc2ab85590aba 0x5c49d85ef1d0e 0x14941f690549d0f) (w 0x1341f58cd887db 0x121c2708cb30946 0x3fa2659c4dd0a4a 0x41ec1a48cd98462)) (q (w 0x2a447b8884910be 0x32cc46c88a3005a 0x14dc2ab85590aba 0x17b42f78e8707da) (w 0xfb600b870f1276 0xc641938d651165 0x32ce0678f4c8e1f 0xa7c4194d658916))) (q (q (w 0x3d6402a907b0dc6 0x294c0aa8d651c82 0x267442f8a771292 0x212c4288849146a) (w 0x24dc356891f0c6e 0xca43a148339252 0x242c37181591b36 0x3b0439b8d2d1eb2)) (q (w 0x228c1468f4d18ba 0x247c31b8c5911b2 0x267442f8949126e 0x212451a8a391086) (w 0x23f4356884b10a2 0x24ec1f688331252 0x20ce00b85ef0bda 0x41ec7ac84cb097d))))))) (q (q (q (q (q (q (w 0xa7c175810100e6 0x2a3c18381ab0dba 0x8bc24381230042 0x14dc38786e2853f) (w 0x5541178f4d053e 0x294c7b890830762 0x267442f894914aa 0x212c4288849146a)) (q (w 0x1ab449b863711b2 0x33e24380ce853f 0x325c08b808710e9 0x1cc439b82ab001a) (w 0x56402a874304de 0xca4067890b175e 0x41ec37183190656 0xec47a68ec10d12))) (q (q (w 0x20444a48c5914aa 0x210c4ce885f0eba 0x214c0aa8a351472 0x288442588511092) (w 0xa7c451828d1522 0x24dc46c891f0c6e 0x20cc49483d702f6 0x24ec2f685ef07da)) (q (w 0x9ec12e40cf802e 0x231c7228a6a82b3 0xa7e158848b0d9e 0x1a04011820116c9) (w 0xfcc023845b08ee 0xac4094800f015a 0xfb614386de8657 0x22cc1168ec71ee1)))) (q (q (q (w 0xcaa25fc2b102aa 0xfb425f432b89d6 0x242c258832b10ea 0x24dc31b893b053e) (w 0xa7e0aa83b10a6e 0xcae29b84d117b9 0x6c1f6c8010a41 0x125c0638ffb097f)) (q (w 0xfcc019805308b6 0x4a4275800f015a 0x1cc2029c57d057a 0x33400686cf0172) (w 0x2a9c04080831b26 0x14c43a80430526 0x242c7d185510962 0xec414f88a30656))) (q (q (w 0x1d744a48a5514a6 0x28e4421899d12ca 0x214c42a8a3513da 0x13ec42588511092) (w 0x17b41eb85ef02f6 0x24dc31b80cf1276 0x24ec356801711fa 0x28d44a4905480a7)) (q (w 0x17b402986ad1096 0x12f2029c0171276 0x206245855709a2 0x15412c8d911165) (w 0x12d405cc31902aa 0x1b8c1d880811216 0x217c53b8a5514a6 0x18dc4288849133a))))) (q (q (q (q (w 0x17bc02986ad126e 0x33c00b893b0bda 0xea475c40539252 0x28d44a48cb28103) (w 0x33624586ad1096 0x24ea14fca8f1d75 0x33600b85ed019a 0x2e3c05cc0b90dc5)) (q (w 0x3d64485863714a6 0x217c428899d1252 0x33449b86ad1092 0x33c00b893b0bde) (w 0x1e44833401780a6 0x3aea029c025183e 0x1fec09140cd9d5a 0x5e00b893c819f))) (q (q (w 0x48e05f884f0db5 0x20fc2e08b950cf5 0x16e440b8a351386 0x1394251432b8c6e) (w 0x154643286e28a43 0x25bc00d83ed1305 0x20642db81490746 0x1abc42589ed146a)) (q (w 0x16e44b785b68747 0x1a267eb8d3287db 0x59a36fc03d12dd 0x1c3e3af87431576) (w 0x18ec33b8c991295 0x1e460b085c28ebf 0x200611e85b50931 0x18ec2e181dd0cf9)))) (q (q (q (w 0x350a419c99d1086 0x3a54289484f8ca2 0x1a4c3774b958dd2 0x8c20387611f42) (w 0x5723b0c2dd0ca2 0xb20aec0170ca2 0x123c3704bdd868a 0xd1c2b886f28dc3)) (q (w 0x94c02382ca9933 0x2fc527814f1bc6 0x18945e9822f0612 0x15ac3764cb38c46) (w 0x359674b86109a87 0x189465985b3081e 0x5c328815d0d1e 0xd447e586ec9967))) (q (q (w 0x364e2078fd69b23 0x184c65985e90fc5 0x574356884b146a 0x1bbc8378bdc9967) (w 0x1a3c65986511932 0x3e7a0aec01702ba 0x215a659c0170dd2 0x32cc6b98e458b66)) (q (w 0x12aa659c0170ca2 0x3a1e2438d939b26 0x1bbc37685b31f75 0x19448238e871966) (w 0x32ce00b815d05ba 0x32cc069c0d30045 0xa6e0ae85f30536 0x4c0ca82431805)))))) (q (q (q (q (q (w 0x103c6094cb38096 0x6a40bc8cb304a6 0x94e0a6900703b2 0x194412981c912e9) (w 0x94e011821f0b0e 0x101c29587610d11 0x121c00b82530042 0x3112129c5e905ba)) (q (w 0xa6c1298587803a 0x3592129c15d05ba 0x161c091838f071a 0x2f4c31286230a5a) (w 0x57424382530d1e 0x3812091c0170ca2 0x5444df81a91316 0x213c7359047061e))) (q (q (w 0x3dbc016415d802e 0x41bc37686ef0ae2 0x19440a8830f02ba 0x144a0aec017208e) (w 0x35cc4d5840d091e 0x1a946024253802e 0x94c3748501096e 0xa6e00b8023017e)) (q (w 0x1a8c3528b9520d9 0x7c2038f4b0c1a 0xa6e00b86510536 0x41bc427c9ab0ddd) (w 0x19447dc8bed0536 0x6b4016429b802e 0x182c35282ec937f 0x194437489bf172b)))) (q (q (q (w 0x5c12985710ade 0x2fc129856f109e 0x5c328829b0ec2 0x574447812302ba) (w 0x388c00b415d8246 0xa6e5ee86ee84a7 0x1c0464c8cbb08e6 0x574129888f0ca2)) (q (w 0x1cd20aec0170be6 0x262c6b942538dd2 0x2fb4533884f835a 0x213c5ca49bf8ca2) (w 0x94c4df8761017e 0x94e32886ff208e 0x94c37786511b21 0x388c09180170ca2))) (q (q (w 0x3e7c7024123802e 0x5c374812304a7 0x16cc2078d788247 0x213e55089288ec3) (w 0x35cc29b856b1216 0x212453b88eb0246 0x5742f480170d5a 0x26fe32886ec8247)) (q (w 0x23ac4df8537109d 0x1ab44248a771216 0x48c6a1815d0bd2 0x1d82091c0170ca2) (w 0x3e7c09190471d76 0x34ca0aec0171ae6 0x574702484f9ed2 0x14047f6802c82bb))))) (q (q (q (q (w 0x1d842b8856f1d76 0x48e00b812302ba 0x372a0aec2190059 0x397401649bf8e02) (w 0x15c47ed85e91d3a 0x350c83786ed0a6e 0x48c00b86510d1e 0x19444c586ec94cf)) (q (w 0x48c3478a6716f2 0x15bc14d4a67802e 0x299c00b8c990dda 0x5c32881230d1e) (w 0xa6e08c8d8e8247 0x171c0f38ff50e89 0x29c41d0861b0a8a 0x23ac3f18fd9076e))) (q (q (w 0x24a447e89d1158a 0x1f8e0918f6c83cf 0x41408090590a25 0xb45cac56b14cf) (w 0x350c8378d730cbe 0x3c725eec48b0ad6 0x5c459825d00aa 0x24fc357884912ca)) (q (w 0x3e6c24f87ac988b 0xd3c6228eb9029a 0x266c5cf8d6f0632 0x3aec29685f3002e) (w 0x10dc59d47ad8a56 0x24a401688b31216 0x24fc18c834f06a2 0x31163428d6f1ae6)))) (q (q (q (w 0x212453b89a31671 0xedc2e38a710c86 0x242c59cc851133a 0x32ce49488eb1166) (w 0x311642489651889 0x22cc485829b10e9 0xcc14dc8d9123e 0x401c13982b71977)) (q (w 0x5346f28a8f1f36 0x1ab4429875d188a 0x1f8c75d852b0f5a 0xb7434280170dfe) (w 0x14542ca85f30d1e 0x1eb659c88b28b2b 0x24c459cccb30d5d 0xd3c838802c988b))) (q (q (w 0x2ce46b2c99b173e 0x35bc091893f1262 0x165400b87e30d0a 0x121c6b29008927f) (w 0x100436d4b39802e 0x142c1a782df005a 0x122c4cd8b9f0a1a 0x242c0f3891e8db7)) (q (w 0x29dc36d893103cf 0x21444248a35133a 0x2ce4356895d1096 0x48c2f98595127e) (w 0x1a1434782dd0dfe 0x153a2cac0170fc6 0x236445988890502 0xf5c3428d6f1252)))))))))) (q (q (q (q (q (q (w 0x5c428899d0bd2 0x153e3f185950d5a 0x32cc4248a771f15 0x9022cac5f319b2) (w 0x1f2400d82fb192e 0x34344e98619074a 0x228c4448fd31c8e 0x21ec29b88d9123e)) (q (w 0x17a449883d70922 0x28d451c88110b2a 0x48c356884b10a6 0x15bc29b86ff0fc6) (w 0x153c374856b0ae2 0x27441904241802e 0x222481b8af31c8e 0x247c451890b1f46))) (q (q (w 0x24c449488d911fa 0x3f6c1eb85e910f6 0x28e44ce8a771022 0x21444248853146a) (w 0x19d412086ad1096 0x15ac29b86ff0246 0x3f3a120c0170a9e 0x69c81e43218a06)) (q (w 0x10d42f480d31bca 0xe6401683212012 0x1a4c37f84870d52 0x15c42b7868f05ba) (w 0x8bc00b86e90ad6 0x28d40f388e481a7 0x29dc428899d1096 0x317a0f3c6ad1092)))) (q (q (q (w 0x274448a8739202a 0x36e425a829718d6 0x247c4858fa31112 0x24c449488d911fa) (w 0x204439681e70bd2 0x215451a899d14ee 0x212c428884910a6 0x90411a80d30d5a)) (q (w 0x1bfc2a785370ad6 0x1f8c1668123002e 0x48e1188eb081a7 0x1f8c0f3cb790059) (w 0x41bc82986ec8483 0x34c3f18d7306a2 0x15bc120454f802e 0x5c069854f0ae2))) (q (q (w 0x15c42b781e681a7 0x153e1a68ee48483 0x23ac4858b1b14e1 0x26743f1833d1252) (w 0x2f742f486ad10a2 0x165600b80d30e02 0x22cc2f9c62f1611 0x26741208a930de6)) (q (w 0x24a444486ad10a2 0x1f8c19e85950e02 0x22ea069c0d3002e 0x2f4c6bd42418da6) (w 0x18662a2894e8b2b 0x33a069c0d31275 0x42044ac40cf881a 0x264a342c40d0b2a))))) (q (q (q (q (w 0x3062349c98b0cbe 0x2a7a36dc301205e 0x4047b447e3909e 0x154a427ca9f1a66) (w 0x36418948e581e6 0x2e044cf8ac6922b 0x14b4061493f876e 0xa424389590a26)) (q (w 0x228a4aec40d002e 0x18224c9c8fd154e 0x103400b86670b66 0x7c2198ce6933f) (w 0x11c41e08bde953f 0x5c06985ed0e26 0x2ce43818e6a9673 0x216431686a312b2))) (q (q (w 0x10344ae899f153e 0xa406980170cce 0x25767a9893692b3 0x3db24cfc00f15e9) (w 0xd1c016495992b2 0x1c4c57ac345153f 0x1f8e7ce87e29673 0x274a5efc21d06fd)) (q (w 0x1d041d280390296 0x1d0c058876d0f8e 0x5944d1894f00a6 0x31642e1884915fe) (w 0x26742e083b91086 0x242c48f86ad10a2 0x2c608086f680a7 0x2ce600b8b390ded)))) (q (q (q (w 0x2ce24c6c4071319 0x3eaa59cc0d312b2 0xec43704c198562 0x325e0dc867c98d7) (w 0x32ce746861f15aa 0x24a42e0894918d5 0x212c4288a35133a 0x3db459c862f0d5a)) (q (w 0x3cbc1a9802c9673 0x3ec08280aa99b3 0x1ac1168dfc9a1b 0x2d4c4594d65805a) (w 0xc645ca802d06a6 0x1542e0862f0dee 0x13447df84c10762 0x21444ce89290916))) (q (q (w 0x22ca5a9c84912ca 0x1bdc18c8cd91d32 0xec43708f6c99b3 0x236466c862f0b82) (w 0x242c4e889290e06 0x259453b894916a6 0x21444248a35133a 0x34c4ac85ed1096)) (q (w 0x5c59c870311b2 0xb24acc6ad1252 0x122c5ca89bb1d12 0x199c7b64b3983fa) (w 0x3366206885896a7 0x35e64ac86ed002d 0x3c826c8c4cb1f7d 0x16da6e5c6f103fa)))))) (q (q (w 0x1d0c30f87c7074a 0x420c43a405380a6 0x2cec0ac82871146 0x268c0b28053065a) (w 0x364448583b91d36 0x31642e185c10762 0x210c4ce89651292 0x212c4288849146a)) (q (w 0x1244494891f07ae 0x2d4c6e588b30d5a 0x17b400b8d790c5e 0x24dc4ac85ef02f6) (w 0x29c8c701a6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,27447803922),(11,1144050660432199899),(13,224855228514332),(18,222656339492894),(24,1878015339741216787),(31,10330469444392132485142),(41,5030614531285421021452748830752889),(46,103373488145576027773673492),(52,23576045938027306682605586),(64,968391031363379353),(70,7010587004609114611861),(71,8117526774614708134039),(88,1148548761762652315),(92,945844526920398450426563059735),(101,11806208975238511067165),(102,71637009259452786955165844),(103,589330491430671611160809824443),(105,1117025214377279707),(122,31133345087766114366447634),(135,479136183784248833237107495046275626401817),(142,29017097570010325697396760),(145,633902376736029478472394195094),(147,3925083617560566476540705699522339165423632412),(154,1342104577746755623),(155,1878024136908111907),(157,15237474504785585840163),(171,11437553318590417281059),(172,11437526295343385714710),(174,1085480771773603998),(194,31133049917344037327937561),(197,39549320100205198233345256197312585897),(215,8707921672961711882412),(221,8486322028005896519738),(222,8892389117548641870029),(241,4464621033075992297528),(242,11806208974138999431207),(243,9445881516149247008926),(244,1396176911138742319),(257,13577375657530682105897),(259,10920765256401179451430),(288,117660227297366),(297,1058467972921155770),(304,1616836251590639624),(333,693314129741782627919195471892),(335,66801232166982084002750633),(339,529896674495535178072458576030),(361,42374010728325080449711114990290010276),(365,113262516879511),(366,129758010237125),(368,549711574064342531236320092331),(378,6247170342946750130628392353234962),(379,11363460092572981239833),(382,67103463621887390765170847),(390,112163139592373),(391,105565801365684),(392,3187019),(400,67405768890801585246396594),(405,4381498185526936781967276615983140),(407,11437553315291949621286),(410,122106156644342787438133278),(431,1004406083547447455),(438,9482495752530923241638),(440,68010268680583499793031353),(443,1540282755446349903),(465,299614134046371854365005094940),(479,6653437517734143567478510691098649),(492,106389051217826614434390085),(495,12101392913613734617113),(502,13134568215973757943826),(503,195719311499332),(529,67103500542408131735937196),(541,1657386792527847503),(543,1486240109875003467),(544,188022327468054),(546,188023938146383),(547,131956429430987),(558,240184851173444856839588266012),(561,1477242805352472646),(577,1080987070838218952),(589,6896259451301740873991538648252436),(603,71032472495102539003814066),(604,594281949503896141948328804446),(607,3542193746400703250460),(624,1013430326977274009),(656,8117526774615044030617),(670,1144037465285902431),(673,1612349146651041871),(677,1387144423317872681),(678,1540281106178498585),(679,9445881516147971907742),(680,1891581669866717246),(681,38084705520614419095470110),(704,8265096218106125418648),(707,986405429537317021),(710,9482639886412710297796),(712,7010591510958125162646),(714,8892389113699948421276),(761,1612420065150820393),(768,4807512974987410561600737579991194),(769,1076489517652336818),(780,255044968049187221443747045394),(784,1058469622390153429),(787,16108069098),(788,145690525548574),(793,8855491120852920500351),(798,14093884491595019575358),(799,14093884491595489140783),(800,1080992568865448047),(806,38085258972482823352860702),(824,5152326321881675633144492010913988),(834,631422266487163371826093637839),(836,66499000712091072300875962),(841,77077913389544660568547515),(858,206716306726967),(872,1785963),(875,38085074432970197226061852),(877,42539839677054165849569870919394263196),(878,8670956115124821647541),(879,3136257270044453732373),(880,129207314727108),(890,1148550411030372527),(903,64639999057443809625233140709329264674),(906,26105626642),(907,59379332710420),(908,26374062098),(909,22971951976621062603735068),(910,26642497554),(911,26910933010),(912,220457182003228),(913,224855362748446),(914,8191340772507713495197),(915,4464621025928227291209),(916,33249260383967549006995497),(917,544987237797265430),(918,3547457),(919,1544788004811014176),(922,8892393622247579541691),(923,213310356422684),(924,216059135492124),(925,217708402933788),(926,220457316237342),(927,222656205258780),(928,1860000941231734803),(929,213860246470686),(930,2878034374362090684444),(931,217708537167902),(932,1950072933779144723),(933,1860009738398629923),(934,29017724957491956652818462),(935,3514711),(936,3547417),(937,3416379),(938,1387144422915153961),(940,3449113),(942,3514649),(943,7951576108575361786147479936008270),(944,129758144463067),(947,990910129817329860),(948,3186987),(949,3219749),(951,3219755),(952,22971509232241996432949276),(953,3350821),(954,3219787),(956,3252519),(960,3449129),(961,3481897),(963,3547433),(964,131954281685163),(965,8523395679380804190360),(968,1612349146650763299),(970,2531625),(971,3449141),(974,9408839380075791401135),(975,16926990787603447708549128),(977,3449143),(980,3547447),(981,42540103378093202111635124928386531485),(982,13909664745539968360521),(986,29319255323512129057988617),(987,465555464738499039330294502794114902655017),(993,206716306726937),(994,72544035543945052127821884),(997,3187015),(998,10330856755609555116052),(999,21944877074),(1002,3449161),(1003,3481929),(1004,3514697),(1005,486424497843773481),(1006,96717644530287597978984473),(1009,8191345281055881379998),(1012,4169401061505434820681),(1013,3449173),(1015,3394583748519991353364),(1017,29319919527919613718749209),(1019,3449175),(1021,1071985919098699949),(1023,191869879681052),(1024,102770058352531977319915540),(1026,130857656082605),(1027,15168397490),(1028,2892119),(1032,3514721),(1033,1693453527530406009),(1036,66527701696548),(1037,3449189),(1038,59379802611785),(1040,121508518387863),(1041,3023207),(1043,3449191),(1044,495452590168531014),(1047,3416427),(1049,1914091971288031279),(1050,12986944727638283395101),(1051,4132561623149539852316),(1052,1121523314298650777),(1053,201765618565150),(1054,1616854396015837264),(1057,3481969),(1058,39881383663197484350719054629573460054),(1059,828761849185239188),(1062,4464548966684787482649),(1063,67103500542409780936302778),(1067,71939757254721205549359317),(1068,8855509141299683492042),(1069,1080994768224952517),(1070,972894631594852509),(1071,3383679),(1072,74960485185585412803067961),(1080,103371791473015992686985303),(1083,864795044384907420),(1085,864790095776915513),(1089,7527140881267734954138),(1095,1062978719374065836),(1097,9150620994039564271678),(1122,136355146842232),(1124,886437612311621326649788203072),(1128,99140772654471251879985222),(1133,109958746873937),(1135,8707921672961711906989),(1138,38084705520614419095470103),(1142,13245226151423164997673),(1151,1914090321684652073),(1158,186923486978125),(1159,58488323967010291819139297937610440727),(1162,864795044787617947),(1168,121510263587013),(1183,31133049917344037596487721),(1184,864791196093849657),(1185,9150449851756030926901),(1186,8080646798915438813337),(1187,7969961829224420925593),(1188,1603409575885365445),(1189,215509513912350),(1190,351306061984284690),(1191,3800380590194289786898),(1192,8338914725097725542596),(1193,8338914725097725567172),(1194,1040453574143418569),(1195,869299194237984922),(1196,636376142190720256630416949369),(1197,227056533954630),(1198,131957099798564),(1199,8855491124151589601401),(1200,2809977),(1201,66526762426438),(1202,3383607),(1203,544983387828838425),(1204,1697891148137685030),(1205,71032472495104188405473458),(1206,188183208167241234436258545692),(1207,3136257270044453732370),(1208,342297763217899538),(1209,25692477810625045602672658),(1210,129758144454826),(1211,1612350796187099174),(1212,1148549312391004318),(1213,140203773485214),(1214,7859258841836089974932),(1215,8781708649255677542556),(1216,3468402264857574424644),(1217,1531274456545533971),(1218,129208120131762),(1219,215420307399721715249061240852),(1220,1148540515224240286),(1221,140202699612334),(1222,8781708649257825427661),(1223,28413151353713248679927833),(1224,11437445230550160171049),(1225,1531340433618862105),(1226,11437373172956122243097),(1227,3481957),(1228,7121289991998116454554),(1229,1148548761293119647),(1230,3481959),(1231,65289669010055927191248967),(1232,31133049939856536832819223),(1233,3800421135236393656343),(1234,544982288182976537),(1235,544997684500004920),(1236,1148531167496462494),(1237,140201558532283),(1238,7010609527555657932954),(1239,8191345281054270775475),(1240,13245014472893621649444),(1241,34156213151715989725290537),(1242,130305752391836),(1243,1148554810352320734),(1244,131405465510046),(1245,131404995747998),(1246,1121518367436087446),(1247,1148550412104114351),(1248,195718774595620),(1249,3383655),(1250,31132422646974139901181972),(1251,1121496924677259414),(1252,544968544019193876),(1253,968391031363518614),(1254,113945058852256193475698729),(1255,1121528813937238197),(1256,1612476689999913039),(1257,8120729636),(1258,1337613074693652488),(1259,8523364153085176234136),(1260,1121520016770474167),(1261,27649843256),(1262,1153058409375342775),(1263,66525017341988),(1264,1148538315932745878),(1265,36574175502958527894716457),(1266,3088743),(1267,66527836299334),(1268,1058466323385409690),(1269,1121523865061073065),(1270,3416405),(1271,414377900331573318),(1272,999917878962200774),(1273,1535758262815981588),(1274,382846104058011673),(1275,462835199969628904653715635879836150726681),(1276,27918278712),(1277,544986138151518264),(1278,1013431976647631002),(1279,1058467972921311386),(1280,544968543952085028),(1281,1148541614467752086),(1282,869299193969549462),(1283,1148524020402397338),(1284,1400655222199984169),(1285,16926990801121394355781640),(1286,122060287959190),(1287,126456656363687),(1288,1121523864994226360),(1289,1121523865665331393),(1290,1153061708514517182),(1291,1153058409375342761),(1292,1153058409308233897),(1293,11363577191111565156377),(1294,1121500773102297238),(1295,1153058409375260825),(1296,544996034964029478),(1297,869297544769233046),(1298,77682892619015061048082582),(1299,9371950397727291392174),(1300,1121515067961417897),(1301,4464404833902378024992),(1302,2629943),(1303,8523395679932774949014),(1304,1153058409979510985),(1305,435602805551565982582913287379059521019945),(1306,3416421),(1307,1013430327178879126),(1308,3416373),(1309,1121520016770474165),(1310,2629941),(1311,1153058408301519029),(1312,196825936937063),(1313,1153058409979633880),(1314,29319845709414273399390228),(1315,113262516822174),(1316,8781695141208057897161),(1317,1153061707843354831),(1318,1153061707843297487),(1319,1148521271623344282),(1320,8781695141208057634985),(1321,1612358493171146790),(1322,1612358493171146822),(1323,1148524020133961878),(1324,382846105064603668),(1325,544992184458739750),(1326,1121523865061089461),(1327,2892105),(1328,29319919527918514207105053),(1329,140754200231993),(1330,15772303538),(1331,8191340775257029468319),(1332,2941257),(1333,869297544769216676),(1334,58337681405931764070031520),(1335,66801010733996155004666020),(1336,1612349146651091017),(1337,34156250045203587925491742),(1338,2941285),(1339,3383639),(1340,68010047216050380687458440),(1341,1148554810352296158),(1342,1121523864993988761),(1343,544987237797380152),(1344,77380440014875341092094105),(1345,1153058408301502617),(1346,66526628192324),(1347,12986944727639021772832),(1348,8191327264457946112150),(1349,8302007728900203421846),(1350,66526158290964),(1351,842274297536159913),(1352,206716306726965),(1353,1153061707239137463),(1354,2080827),(1355,77380144830941916288123055),(1356,72846340961487381033566376),(1357,9408708772937214533798),(1358,70126220762173494508462216),(1359,1148531167630713006),(1360,1540287703718486089),(1361,8121057348),(1362,195720318197833),(1363,1531274456545533977),(1364,206716306628633),(1365,8892402627248079167657),(1366,1603343596932210761),(1367,11363739320698083385380),(1368,196823789453415),(1369,91817341993063),(1370,2292187139034779054635567727083550),(1371,96717644530285399425548319),(1372,1612420065150943270),(1373,11437373174605322559519),(1374,4169459615997910188102),(1375,11806208971939237896224),(1376,188573156950054),(1377,195720653922372),(1378,195720251088973),(1379,1612345296145539113),(1380,959382179283705925),(1381,93694961046369001632358425),(1382,77378373745326066475860128),(1383,13577312604388260913200),(1384,13577312605488510935113),(1385,1121499673590669476),(1386,8121057316),(1387,1153058409375244457),(1388,544758000333977082968960106549),(1389,9187302805307043135638),(1390,140754602934383),(1391,419274400994075149621299616567896236793881),(1392,196828622020711),(1393,12986944727639021772880),(1394,106389641527147773230243913),(1395,13577312605488510672937),(1396,227055460081686),(1397,1540282755446136857),(1398,544986138151419924),(1399,544988887333396502),(1400,12986944728738600329241),(1401,1387139475112796180),(1402,140201558548671),(1403,89464679908407982143356936),(1404,1044959922079998088),(1405,3800452668132514504777),(1406,2810167),(1407,1612349146650828835),(1408,12986944728738600034325),(1409,1071986469458731210),(1410,4685968447312394436646),(1411,12987016787982040137801),(1412,1612349146650828841),(1413,11363577186163292930073),(1414,1121523864994128056),(1415,9187518998432739565704),(1416,23892697156),(1417,1153058408234393753),(1418,195720317935657),(1419,126038486647647107098779684),(1420,5030565002197725974164590453653668),(1421,140754602672239),(1422,140754603065407),(1423,1612350796187099206),(1424,74962256302719313584382120),(1425,6936804533563573993620),(1426,76775977105069128902443191),(1427,65289853400927223680278664),(1428,855787295844245658),(1429,42207857228854686786719679103767298250),(1430,124259512524978),(1431,8707921670763829485747),(1432,1603343596931948585),(1433,23892369516),(1434,206716306645017),(1435,495452590168531017),(1436,77077839544019371282653370),(1437,93695551441268997903286327),(1438,2793783),(1439,4685909891719199383577),(1440,99140772681506046871142468),(1441,3023169),(1442,13245334258707493216329),(1443,1396220891603853334),(1444,12101573072443377524806),(1445,58337681405927365620793497),(1446,1531274456545697812),(1447,1153061708111864030),(1448,130857454854342),(1449,140203773255866),(1450,1121528812863496373),(1451,1148554808674230456),(1452,124258908332215),(1453,855786745819873430),(1454,13577312604387119996969),(1455,195720653414436),(1456,34155954870292205582065737),(1457,77078171666487937311948987),(1458,58337349310489194053025928),(1459,495455339551440964),(1460,4058770141606545268804),(1461,122060556427418),(1462,9445881501855595847854),(1463,1153061706769293471),(1464,1121517267924459668),(1465,1153061707239055519),(1466,1153058409979502793),(1467,1153061708312830127),(1468,1153061708514156719),(1469,128655344173108),(1470,1153058409979224233),(1471,11437274092115052650534),(1472,11437445232199628939305),(1473,1067476271016558792),(1474,64079857656643871738888341),(1475,1148554810352271576),(1476,12988048112296238112800),(1477,4464575988282216226838),(1478,8523251547150365376681),(1479,207264250781718),(1480,1540300898059345942),(1481,9445854480807251869865),(1482,9408825884121859874975),(1483,557140121141952939102823506070),(1484,123156108107928),(1485,7969898738139854856261),(1486,1017933926738911415),(1487,1148548761561784510),(1488,999917878962176201),(1489,1121515067961442473),(1490,855787295844245674),(1491,972895731106521238),(1492,9187564044324886380741),(1493,9445854480257496055977),(1494,1396207697464320022),(1495,66526762426390),(1496,140202632265839),(1497,1121523864054464665),(1498,9187383865151929393302),(1499,60755311598650549368701076),(1500,116560313409685),(1501,1121506820483260569),(1502,1153058407294771353),(1503,103366958029716177568587815),(1504,1153058407294894249),(1505,1396146674501820463),(1506,8302021240249378291910),(1507,28412966809694825110355993),(1508,77379480572492335677833375),(1509,9445818464106941358256),(1510,950363987597811866),(1511,1153061707440644286),(1512,130307832791211),(1513,132507057873052),(1514,77077212341207866380173498),(1515,9445602264933326889115),(1516,65289410679062857581273236),(1517,11437373172956055117849),(1518,9445881516151059210455),(1519,58337681405931763935813792),(1520,1062978720179642575),(1521,9445818463007429746864),(1522,9445818460807802511536),(1523,65289632134584929007206536),(1524,65289410679062857581273238),(1525,923343489412268188),(1526,8265136757100646998196),(1527,96717644530288698228908057),(1528,122609909285015),(1529,8633891473697612832933),(1530,1121502422638174372),(1531,12080996517),(1532,13208377722364716834889),(1533,7969952820925856006280),(1534,1544765462204956694),(1535,3468379729814993813526),(1536,122609909039255),(1537,15772328114),(1538,9482711950605160300746),(1539,1144037465621446831),(1540,9187528014428355788997),(1541,99136086609449551411879961),(1542,122608030023835),(1543,1017936125426786500),(1544,8892402627248079315142),(1545,8781708636061336756398),(1546,1058470172212977850),(1547,8892402629447102578844),(1548,7527140876319328641172),(1549,12617996332615760011289),(1550,7859182271295569412253),(1551,34155733437280435375947804),(1552,8560293671679284551816),(1553,140202699579566),(1554,972895731106488470),(1555,972895731307430036),(1556,8892389100502855819420),(1557,1153058408100274329),(1558,1153058407294894233),(1559,1153058409308496073),(1560,1153058408301519001),(1561,1153058409979633848),(1562,1022421581367271574),(1563,96718234826099056934559785),(1564,911196413097301902847384584298),(1565,96718234970215894344867865),(1566,2679109),(1567,96718530190178667869995049),(1568,12986944728738533318729),(1569,11363487115820214427668),(1570,70730646913609996748922936),(1571,77378779596215884910551200),(1572,126038486647647107098779689),(1573,1153058409375523029),(1574,1693459025088544889),(1575,1121518367436087319),(1576,11363739317399145783337),(1577,1769967986112372780),(1578,1153058408234492057),(1579,1085496718383702214),(1580,1657386792662081613),(1581,12101424440460393652249),(1582,11363577191111296720925),(1583,3568251274284779609753291598113765404778528796),(1584,96717644530287048760139807),(1585,240186059693386569948638650393),(1586,1153058409308414153),(1587,71334925378498971968291012),(1588,29319587364915352709799961),(1589,129207314710599),(1590,1878129153154965701),(1591,69520245219352135603650710),(1592,1071984270166614182),(1593,1540282755445858323),(1594,42540184515162581979670905412962877610),(1595,98966449619093),(1596,8781690634857772146863),(1597,1585320401457225760),(1598,23576414872910430543773720),(1599,990912328639266975),(1600,66499000698575873895497877),(1601,13577312605488443662409),(1602,12987016787982039982109),(1603,96718751479049958145302553),(1604,1531274456545533981),(1605,1531277205324603421),(1606,1657386792661819437),(1607,1612415118959583302),(1608,34155954870293305093693513),(1609,1144037464950333535),(1610,959382182504931349),(1611,13577312605488510509093),(1612,9445881514500852031647),(1613,145690391314460),(1614,549711573990591582088763637912),(1615,1612349146650714147),(1616,96718234970215894479085593),(1617,8560329690579020964008),(1618,1121528813870317752),(1619,34154552760098472675680297),(1620,33852911673072115048087580),(1621,213310087823369),(1622,2878016359962641629193),(1623,1697919189308506192),(1624,123710025162926),(1625,589434365296584702500356068290016890339350),(1626,12654718653737749102600),(1627,1121520016569147545),(1628,7010609527555859275949),(1629,693314129741782627919196233784),(1630,633898145421887363423929630876),(1631,8892389116999288766630),(1632,25234964536),(1633,70125667436420724566597785),(1634,7859231815839407055012),(1635,11363464596172608577555),(1636,9187518980837935972488),(1637,1396146674501804054),(1638,28714792440736857998065692),(1639,100065961246871),(1640,1148544913002586302),(1641,9187334333254019203238),(1642,9408803352927771230359),(1643,1148521271623344298),(1644,72544330885527008173482188),(1645,1058466873409683610),(1646,71032693923599713257816216),(1647,117579473290164895983525910),(1648,3023205),(1649,13171484235866900537385),(1650,855786745484386458),(1651,67103500542403732950991004),(1652,12544222869319833788441),(1653,31133049908326391303356434),(1654,1121528813467541697),(1655,15906717853),(1656,7859182273494592667801),(1657,195720317935661),(1658,1008928924963709084),(1659,1148554809076883646),(1660,1148554809076883643),(1661,1153061708111863998),(1662,1535780805556273184),(1663,29319919527918514207105049),(1664,554662426678488025538321612936),(1665,75264229467180991491211424),(1666,89464679908407982143356964),(1667,1153058408301404313),(1668,2695489),(1669,1004406083547381919),(1670,7969853728537095381128),(1671,11437553318590484504614),(1672,6936818042713390014618),(1673,869295345141883030),(1674,1148554809278423230),(1675,911217564834510601242796285999),(1676,8191322758109136625814),(1677,186922681475101),(1678,102770500966292360578662429),(1679,186922681638989),(1680,8117526774615043907737),(1681,7121298999197572677802),(1682,544996034964021289),(1683,140202833617055),(1684,1153061707037786271),(1685,1540282755446136863),(1686,1058466323385360580),(1687,1616823056242884630),(1688,77379554490088964776108233),(1689,990912328840544404),(1690,66526292525078),(1691,70729097265500169579102362),(1692,71939646596776408078729384),(1693,9187564034978299257016),(1694,12618009845614806229017),(1695,1121523315305283753),(1696,65289890294415920385392776),(1697,1153061708313092311),(1698,9372022455321329320094),(1699,8781708649256550097071),(1700,8707921675162345603239),(1701,6936804533563641110676),(1702,8670825501388973662362),(1703,11806767423241572450336),(1704,9408924972110828609702),(1705,77682892866741631346016448),(1706,77078171625947843949756606),(1707,15975263202939601338387),(1708,8781695141206178521257),(1709,9408686257138100986026),(1710,13577312605487772540976),(1711,111225344864155832655814697),(1712,1121528813870391512),(1713,1148554810352263384),(1714,576942324997284367764408311961),(1715,1148550412104114359),(1716,11363464596172608692259),(1717,69520245214845787197210774),(1718,131407075934375),(1719,1148548761762881719),(1720,1013430327111508121),(1721,1148550411768807614),(1722,1148547112294277310),(1723,8707921672963121438927),(1725,8892393622247847977167),(1726,1540284404982276118),(1727,1148554809278374072),(1728,84628386424216047893815318),(1729,140754602934335),(1730,8080646800015889784982),(1731,1540284404982276166),(1732,12618036870511374032969),(1733,117658147291287),(1734,1062978720179380399),(1735,84628017358724685541613588),(1737,71032509456157326693662906),(1738,342296114151784466),(1739,13134568211025150312466),(1740,106390158108042179646234701),(1741,14093884489945752018975),(1742,1148547113099509926),(1743,1008927823371681944),(1744,9445602264932790018197),(1745,102266259726501),(1746,1080969476370210990),(1747,64382716206256697879199880),(1748,27985281092),(1749,8006846305223574782101),(1750,995399983804268701),(1751,129206911951029),(1752,34155032438498081972142108),(1753,633902377031177381452388286616),(1754,8855491124149307170868),(1755,103915929665685),(1756,12986944728738130567197),(1757,11437274093764252966950),(1758,1071984270166999241),(1759,72846082657525255842046112),(1760,1062978719843983530),(1761,8744806156658789417129),(1762,11437846119095172792358),(1763,122607761555607),(1764,1148554809680863401),(1765,9445881515050809278647),(1766,1153061707843117231),(1767,1153061707239137439),(1768,1153061706769375391),(1769,8781695141208057569449),(1770,1085494518957334697),(1771,77380144799411771832705225),(1772,119857573249179),(1773,7859159754946901352601),(1774,130306960498860),(1775,1121517267924459716),(1776,136901614280841),(1777,8744675526429528965284),(1778,112162871140533),(1779,8486331036855090610326),(1780,1121523865061089433),(1781,1153058409375260841),(1782,1153058409979240617),(1783,58337607614451320251367581),(1784,1044953874766045320),(1785,8117540287063797440665),(1786,534854781291855223646099546248),(1787,4169459615997507575881),(1788,574473698178451860764287598728),(1789,8375691108658105884822),(1790,8597038522895112151190),(1791,11476992165),(1792,66528037658660),(1793,96718234826097957221507104),(1794,129207516233947),(1795,11437553330685716389913),(1796,8191322759759008047254),(1797,8855473088860211445887),(1798,1747458785142210588),(1799,206716306726953),(1800,1121500773102297254),(1801,66526628192333),(1802,9187564043225441697945),(1803,34155733495842075348115481),(1804,124258908299445),(1805,1657386792662163504),(1806,195720317820963),(1807,1153061708312879291),(1808,1148550412104114363),(1809,1148550411902787771),(1810,124258908332213),(1811,841828546301437003186116427785),(1812,7859218298442515480729),(1813,229254349103172),(1814,1148554808472903833),(1815,11437553318590417379366),(1816,7822248250201748045976),(1817,1148520721666203814),(1818,89463204168877687332700185),(1819,124259244089522),(1820,93696436957034982704324649),(1821,11363487116369903132708),(1822,2793753),(1823,103064136107847780455882772),(1824,1540370724899528726),(1825,102266125508775),(1826,8781708647608557986005),(1827,195720250826797),(1828,131405465313438),(1829,70125113957525223174865049),(1830,574474002033287802400930152614),(1831,70124745022643199228035208),(1832,1523819),(1833,8855513644349823500479),(1834,1785915),(1835,1153061708111528111),(1836,1153061708111790287),(1837,1153061708111732943),(1838,1153061708111470767),(1839,9187514478338759835815),(1840,864795044384964757),(1841,7010591510958326538409),(1842,8265141264549907415237),(1843,1008927826794651804),(1844,1153061707239186583),(1845,123160135106733),(1846,8191340772507713487006),(1847,837761893560393765),(1848,4058770141606545367113),(1849,5050797892083890572844701569441844),(1850,8781695141208057634991),(1851,4058770141606411051078),(1852,9187491980683735875782),(1853,435580206971835992657732743745641375957020),(1854,5192893617573557357036902855041192),(1855,1153061708514443471),(1856,72846082666532455566549145),(1857,88255385108873683681992741),(1858,8191322759759008489673),(1859,8670960626972329803962),(1860,631421661544606689548570247354),(1861,1148544913472209071),(1862,1072174854119205253919906480150),(1863,9187550532427431878822),(1864,932356734974263467),(1865,8154307658476785385629),(1868,767559398163400248207056814135),(1869,767559398163400248207056789559),(1871,56221249263085057997226039),(1872,1785983),(1873,2080986),(1874,2080979),(1875,14093884489946221781047),(1876,67103316034430050258829470),(1877,139652876697819),(1878,1067454278904684692),(1879,995401083450245292),(1880,633902376736029476273035395222),(1881,8744603467186022228116),(1882,12685050021),(1883,65289853400927223747420313),(1884,968391031027835033),(1885,121510733455532),(1886,9408879922918737649830),(1887,1085494517682479270),(1888,1603450795893104685),(1890,9150593986731289845845),(1892,112163139592379),(1893,1153061707843092655),(1894,77077323035165512447508633),(1895,1148544913472151727),(1896,1148554810352115913),(1897,864791194214801465),(1898,1121513418693992617),(1899,1121518367436087494),(1900,136901614297225),(1901,19647332235249631598346276),(1902,71032583247640519694049452),(1904,75264377018611734270156972),(1905,7527140876319328665753),(1907,1080961228892078247),(1908,206716306645045),(1909,122060220711062),(1910,1148536115768443030),(1911,65289373785574160406356118),(1912,41210611658986027296301700240565780628),(1913,77078171666487937311948992),(1914,1148549312122831006),(1915,140203773452446),(1916,9408879910273146044591),(1917,1080961229026295973),(1918,855784546662473897),(1919,1148547112495603902),(1920,594281343638898662748470952072),(1921,77078171666480240596091070),(1922,1040435979809628329),(1924,633898146676441610717519790248),(1925,131407411994782),(1926,130857387475110),(1927,113262651236535),(1928,16040845503),(1929,9445818463005819003055),(1930,918840439406518426),(1931,1071983720075550886),(1932,179775251775516),(1933,9408668240539762811033),(1934,1148536114157699222),(1935,7969952822025031942296),(1936,1148531167496429742),(1937,140201558532279),(1938,213858568675346),(1939,7010587004609718722710),(1940,99140772654444857224904745),(1941,999919528296767695),(1942,4169459615445604016169),(1943,1148548761964175519),(1944,8560226110537645736072),(1945,105015575642279),(1946,1022418282630906004),(1947,1148547113099706558),(1948,70126036411838444030443656),(1950,990912328840552602),(1951,24093073464),(1952,10920765254751643549704),(1953,117659959255191),(1954,9371810785588482990238),(1955,842270998262964375),(1956,596759038692808011505621967018),(1958,1917055),(1959,2081002),(1962,8855473093253559672903),(1963,76775645036653104854646984),(1964,139653010866271),(1965,9187325324955051434148),(1966,71938096854073946102120617),(1967,631424382291869182459486134455),(1968,65289816507438526035574920),(1969,195729177788484),(1971,2080954),(1973,990912328102305951),(1974,1917114),(1976,1523839),(1977,67103463608383188885553308),(1978,1693459025222631545),(1979,16108044397),(1980,4464621031424040296501),(1981,76775977105064730318864568),(1982,990912328840503455),(1983,112712828297402),(1984,128107333427397),(1985,1387214250830102696),(1986,1148538865957069002),(1987,973127259929486183690892836893),(1988,13208377722364716572713),(1989,103371791689222865969561694),(1990,71333560143779537660231848),(1991,77077544414130789731057833),(1992,999920078253867205),(1993,75263712913305982071062686),(1994,824258248953856148),(1995,7637816842660053696670),(1996,75263823593768775060996251),(1997,918837140468826260),(1999,8670969635271498784954),(2002,1148540515224502446),(2003,1144028117624897718),(2004,75264524673640661775818925),(2006,120410147766430),(2007,1153061707239121071),(2008,594280739175997867031116865589),(2009,72544035543945052127920296),(2010,13208949749344905117896),(2011,64079968346117163189641380),(2012,123709890977964),(2014,42207857228854686786719680753169031342),(2015,1148538315999994054),(2016,11437945196087818256446),(2017,77380661281220939132428446),(2019,17047544035),(2020,8707921672961711890605),(2021,9408843900718117511326),(2022,42706621921319962580471311988438818974),(2024,72846562295390820097409222),(2025,12080971813),(2026,8523251546600273993878),(2027,8117553796212875280533),(2028,1540357530760839262),(2029,1035945575462150238),(2030,1540331138320154711),(2031,123710025195694),(2032,8302021240249378316486),(2033,6936804533563976687785),(2034,9408879933363896836265),(2035,64684541936387270565503134),(2036,64685132263725575643144350),(2037,8191340770308690239662),(2039,131953878622320),(2040,819738703185780789),(2041,1062978719843958959),(2042,66526158290973),(2043,544982288719847449),(2044,9445881516151193452734),(2045,1657386792661942317),(2046,128657894359136),(2047,41210124826677110246101892497390469272),(2048,72240918636317558076326038),(2049,8670983145520625238223),(2050,103916332368027),(2051,846777347407683748),(2052,5030592245342030360152408197726389),(2053,990912328102043799),(2054,8191322758108935348379),(2055,15680092790760046665753),(2057,7527140876319328641188),(2059,1013430877136019658),(2060,8117553791813754970268),(2061,75263454537274166670033052),(2062,1121496924677275796),(2063,51678789104298364001248999207747379241),(2064,5050770656191628579629649661222953),(2065,8523251547150365376687),(2066,8117553799512148492474),(2067,8117553798411898257559),(2068,8302025745497400500383),(2069,122610245099694),(2070,75263454609335059444170908),(2071,959372836052836505),(2072,98967321780332),(2073,64079857656643871738921112),(2074,1040455773703495846),(2076,1148554810351902895),(2077,4685968447312595968073),(2079,7527127368819182772372),(2080,13577560305117418061889),(2082,1040455772025512107),(2083,1062978719374074029),(2084,77077323030681707787894974),(2085,77380439803184168775884975),(2086,9408961006404063682718),(2087,77078208564471437685383326),(2088,9445881510652829982910),(2089,1148550412171329694),(2090,1013430326977437892),(2091,633883637795520634162293129391),(2093,950363987530563738),(2094,66196547842207636906147996),(2095,1612420623698288710),(2097,999920078253678764),(2100,628946084214071732561583497412),(2101,117661166788679),(2103,1153061708514418895),(2104,140202498285775),(2105,1148531167496462510),(2106,999919528095088794),(2107,1914091971220922406),(2108,8744612478234171687085),(2109,115461271246285946395549790),(2110,100067638714425),(2113,8080633281519486935193),(2114,8302021239698682855574),(2115,1013430877135560858),(2118,105563922063512)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1846902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x252a196cb390de1 0x268c25a85451966 0x594196890b0772 0x2d4c6e588b315fe) (w 0x18bc62c85c30b82 0x210c4ce8a770dda 0x1ab4428884910aa 0x231c48f805311fa)) (q (w 0x34c00b89371252 0x3a42a9405392b2 0x3db425a8669005a 0x372c45981651346) (w 0x29dc4e885c316a6 0x242c4288849133a 0x1bb4317832d0d5a 0x2564029857d1252))) (q (q (w 0x14e00b86d909f6 0x1fea196cf5f0ded 0x11547444959881a 0x2d4e26a80729673) (w 0x32ce01480270cdd 0x35e622a84510735 0xfba6c8c2a100e9 0x36401143ef8836)) (q (w 0x386c44f40d983a6 0x10247b941d39b6a 0xd4c37b4e1b8052 0x3a560148f969d13) (w 0x3a5e4818631120d 0x1bc274ece011185 0x2abc4694ec39ca6 0x263442c4aaf913a)))) (q (q (q (w 0x14e029893a9d8f 0x1b7a3b9c7730295 0x3b7e24b86df808a 0x208628588210a25) (w 0x3262772cb391ca5 0x34425f4c999966 0x1bb477286f081a3 0x236449f88b2897f)) (q (w 0x24fe46388eb1112 0x7c293840119cd 0xe444104ce78052 0x34424c4ee5897a) (w 0x2992068c9ed092a 0x3b942604499845a 0x4e452c4ee58916 0xe84127824d0066))) (q (q (w 0x3c1e247849894b3 0x3b9279dc4ed1861 0x139c6a04f4b899a 0x2e026a0c04b0576) (w 0x29ec7b34f51945a 0x3d7e0298f539eda 0x25e27b2c6fd1525 0x1bc43768345068e)) (q (w 0x3c1c81049798dfa 0x22247b3897911b2 0x3d7c49b88c700a6 0x70455a4f07923e) (w 0x270c4e085b714e2 0x15143e987d1146a 0x32445a089ef0a82 0x23ac1d083b708ce))))) (q (q (q (q (w 0x27be48f890b126e 0x27bc2f58f071ed9 0x2ad67af805311fa 0x208e57388231611) (w 0x209430f861d01a1 0x3461d08a7116d2 0x22cc476c8ed1611 0x222451d8a3f11b2)) (q (w 0x34447585eb09d2 0x3d9c37d86ed0c5e 0x231c49b88fd1216 0x14c27d8ab50afa) (w 0x396c4dc4a3b9ebe 0x1bc425f86ed172a 0x3d7c4dccee50d72 0x28ec7b3848b00a6))) (q (q (w 0x98613085c09477 0x14c77286b9097d 0x2ad62438498897f 0x3aec388814d1989) (w 0x13346ef8a3f0a56 0x149426f84a296d3 0x2da47ab4b95890e 0x189c16e8b950be2)) (q (w 0x5d46694b69956a 0x331611680270682 0x331403a83c31dad 0x420c51f87111bce) (w 0x2e545b484e31daa 0xa8c55a862705ba 0x208450e4b69845a 0x1aa470d83991e46)))) (q (q (q (w 0x334e2c38cc5845a 0x2da455a862705ba 0x14c51d84871ebe 0x2e641bf871096d3) (w 0x91428981d10d8a 0x3e7c20790690486 0x3aec5ca85b31806 0x420c24384a90946)) (q (w 0x3d7c02985f109c6 0x9167af85f10752 0x24ce32086311265 0x91651d82451ed9) (w 0x22cc141831b0e51 0x231c444887511b2 0x1bdc1d8862f19ee 0x420c2518f9f0dc2))) (q (q (w 0x1ca61d4848709c6 0x3db267bc2b516ad 0x3d7c2f882450e52 0x9165b48a3b00a6) (w 0x1ca63708e1b07a9 0x17ac7a584870b0e 0x12847564b6980a6 0xb7428583ab0c5a)) (q (w 0x121c7af8b69071a 0x28ec7b680530572 0x3f4c1954245848a 0x27bc47e432b927a) (w 0x28ee219862c8943 0x242a5b4c99310e9 0x24dc47e88eb01a2 0x24dc31b893c9e0f)))))) (q (q (q (q (q (w 0x18ce319893c9eaf 0x23ac4858f5701a1 0x20744734f69926e 0x3fbc49c48e791f2) (w 0x142c1c88f989273 0x32b27b7c48b0a1a 0xc740c389d10fba 0x267453b87bb063e)) (q (w 0x1e4c51c8edb0f06 0xa2410682f10f32 0x228c7e988d90a96 0x24dc444891f1216) (w 0x12841eb85eb118e 0x397472d8f208943 0x12fc77286b90de2 0x18bc78344bf80a6))) (q (q (w 0x1f6c3338f76995b 0x222445188d91b96 0x1bb465685eb118e 0x12fc250857d0df6) (w 0x9147af84fb1eca 0x34225fcf6700a6 0x27bc2be86fb15ba 0x24dc47e88eb1216)) (q (w 0x3d9c0298f5f09f6 0x23645048dc495bb 0x9dc0af8f6d12f2 0x231c44488b31146) (w 0x3d9c0298add0bd6 0x14a25fc245097e 0x231a4dcc48b1372 0x26e425f4a099f62)))) (q (q (q (w 0x31fa25fcf5f1ece 0x14945ca87e3071a 0x25245ca4add890e 0x20945a28a35123e) (w 0x24f448583b714aa 0x12fc7af893711d6 0x1ea459d4b4580a6 0x3df43f14cad905a)) (q (w 0x18c437b89311f3e 0x24dc25f8b450c5e 0x32542c54f079ebe 0x3fec2da87b5047e) (w 0x25245a084630cf6 0x28e43ec88111082 0x20944158827146a 0xbc47838a7104c2))) (q (q (w 0x5ec2438f6511b2 0x91445183b70be2 0x247c233890b118e 0x14c25f8b4515ba) (w 0x8fe4758f5f126e 0xc6421b82791959 0x1bb47298fb510ea 0x1bf44bc8e2d0de2)) (q (w 0x16d433d42619216 0x1f644208e3b1682 0x209441588271472 0x23641788f0714e2) (w 0x119c11f88b304c2 0x23ac48588a3123e 0x2d1456e88c7126e 0x12fc1228f5f00a6))))) (q (q (q (q (w 0x27f407b87e2847f 0x149482a83eb1a06 0x21d478d802c84c3 0x1f7435d866902aa) (w 0x35d437886f70302 0x3ddc18c87830f76 0xbc476d87991472 0x152c14487db041a)) (q (w 0x247c49b8f6511b2 0x24c44128f8888c7 0x282413b8979162e 0x228c7e984631166) (w 0x3d9c46389371112 0x8fc27185eb04c2 0x12fc24382451ebe 0x26e47b3405380a6))) (q (q (w 0x1f72029cf5f00a6 0x247c43a8f291a12 0x24a211fc937041a 0x13bc618405380a6) (w 0x98630a889c848b 0x21d2231cf591fb1 0x12fe7ac88d919fe 0x1422dac2c30d8d)) (q (w 0x53448a47dd81ae 0x1f7479a824f203a 0x2456116850d0d52 0x1b1c26d848b1ede) (w 0x3dfc06c49b980a6 0x3663ee824f04a2 0xb256eca7b1ed9 0x14d2533c48b14ce)))) (q (q (q (w 0x39ac2128eaf1d26 0x123c48a80d90a26 0x31ac33740d9845a 0x5ac7328d790b8a) (w 0x222435286a702aa 0x154106826b04de 0x1d743dd8d8106d2 0x1e6c51c862f133a)) (q (w 0x8ec37b88b30f32 0x46414583190636 0x247c47e8c690086 0x228c1788929126e) (w 0x13bc4f74915918e 0x326a5a0c92909b6 0xd9468e800d05e6 0x1ef448680851466))) (q (q (w 0x1e9c3d189ed0eba 0x265402f83d70f42 0x46449b890b13de 0x9fc18d8929123e) (w 0x95409c89c0968b 0x291440680331036 0x119c1d08eaf0b16 0x26e447585151cd6)) (q (w 0x247c08c8937161a 0x23f45a08875122a 0x3d4c46c80530d8e 0x36445949b99ece) (w 0x21d448a89b9168a 0x3d4c02986c71682 0x236447e8f67118e 0x1eec701888881b3))))))) (q (q (q (q (q (q (w 0x8ec4598a39055a 0x46463480430636 0x1f1248ac2f104e6 0x245443a82c3055e) (w 0x236448f88c705e2 0x3d446504915926e 0x22cc44488750636 0x228c15182b90576)) (q (w 0x236449b80d9122a 0x231c49488fd123e 0x25e47b640d99ea6 0x21ba06ccf6701b2) (w 0x2b2a4dcc27504f2 0x16746f84acb84fe 0x30c615186c28b3b 0x1c2427682c10d91))) (q (q (w 0x39e437d8e68992b 0x32b624584d30982 0x23ac0688add126d 0x1bb431786c109d2) (w 0x15f402984fb0df6 0x3d9c49488fd01b2 0x32b47b340d19216 0x22247e989c495bb)) (q (w 0x2b7406849c59166 0x28b456540d181b2 0x3fcc6d1860e81b3 0x252c1058c5295bb) (w 0x20443dd8b8906d2 0x1e4c3cd8a3914ee 0x286c3f7831f063a 0x464021828b18d2)))) (q (q (q (w 0x9fc435479385e2 0xb0c36447ef9372 0x31a62768de89437 0x342627682bb0d91) (w 0x261a50dc4ed1435 0x1b0a4c3c04304f2 0x197c5334d798dfa 0x299e37686f120de)) (q (w 0x245647e89151145 0x28b65f78a2d17b5 0x93a5edc6151bed 0x2fbe151822d00a2) (w 0x24944918bdb11c5 0x24ea6c0c8f5122e 0x170a4d2c2f1134a 0x19163228da382ca))) (q (q (w 0xca619486490dc5 0x2434760814112e1 0x18541f64649807a 0x18e44a54e03926a) (w 0x18ec0f285c29cd3 0x1e4631d879083cb 0x3a4e2a281110b09 0x1c52725c2bd1c95)) (q (w 0x1ce439b894b0f22 0x37760eb8ddc8f23 0x40126ecc0f71bb1 0x104c1ff4eaf85ae) (w 0x3a460158e909e0f 0x10fa4a1c2351285 0x155c65644138826 0x1fbe1ae87ee887f))))) (q (q (q (q (w 0x3a12656c22d1bdd 0x75c7704def890a 0x3b362b38ecc9dc3 0x3f8278dc1091f95) (w 0x16f44994f298992 0x2d9610e8b649267 0x2e82614c01d1851 0x15ac5ea4ba18d4e)) (q (w 0x2b8e28b8ae297ab 0x254a79ac021207d 0xce48254953891e 0x1a162b786849ea3) (w 0x3f9a530c51f14c1 0x8bc69b4f53804e 0x3d7e19c90569a6f 0x1eaa2cec5990b39))) (q (q (w 0xa2c63147ab803a 0x3df61a88fcc98c7 0x1eda739c2b51ce5 0x9e456f47b79542) (w 0x27de14589f695bf 0xb40fa83910c21 0x4247c4ca470bae 0x1bb42d785650dde)) (q (w 0x3e227cbc6610df6 0x33ec52686ed0aea 0x32b2526c6610b5e 0x37747704cad8612) (w 0x24ce33a89329dc3 0x35924f1c29713c5 0x10247be4d659dfa 0x28ce13e8a329efb)))) (q (q (q (w 0x33ca7c4c0d11275 0x314c6444cf38c3e 0x24346798c898e72 0x13ac09085a69f3b) (w 0x260c0da89729f3f 0x25ce28a8fb9092e 0x2e1a7d0c5e70d31 0x2c727d1c5e509de)) (q (w 0xb41788c630cbe 0x15bc48f88d910ea 0x31d27d5c6f90ae2 0x7d47b68a351622) (w 0x2a8437787f503de 0xb4475865f0742 0x14dc7d58fa31216 0x1be42b8856f11fa))) (q (q (w 0x31d64638a951f12 0x2af27d5c5eb1bd5 0x21d255ec6310c2a 0x236448589370f26) (w 0xa2c4364793923e 0x31d43c988fc9f63 0x2d045d188ea8f27 0x24dc48a87c51922)) (q (w 0x1f161788235123e 0xabc2508b410d8d 0x128646c82350f8a 0x242a3e2c63117b5) (w 0x23f429b87930942 0x2ed2250cf8918ea 0x30842bd810701fa 0x1e4e277800f0bd6)))))) (q (q (q (q (q (w 0x1bba250c4a1118d 0xd1448ac6f90cbe 0xb042778d3a97b7 0x1bbc3348f6c98eb) (w 0x15bc37e802d15ea 0xd1472b4d3b8ae2 0x231c69d8a949caf 0x12864948f890942)) (q (w 0x2e0e34f8b830d31 0x2f942bd81091791 0x2f2638382bf0446 0x2a527d0c2191f41) (w 0x3e242508fb58ab6 0x3e262f586c08943 0x2e4a250c4a1118d 0x128449d4b93857e))) (q (q (w 0x3eee15585908943 0x2ffa7e2c16319d5 0x22cc43a815f00be 0x1b0c139890b1112) (w 0x3f2e37c8fa30bca 0x3f2c49fc93f1215 0x3f361a989149f97 0x184c34c4fcf805a)) (q (w 0x2df47e78fca9fc3 0x15c42b785371146 0x3f2e54a86f901a2 0x28a42778b4510e9) (w 0x1edc55b8628968b 0x26743a787bd13a2 0x1e943d387a30f06 0x2e061068b8104fa)))) (q (q (q (w 0x18e400481110c51 0x20a41f085891596 0x119c3eb87a9101a 0x1fe43fe87f7076e) (w 0x22245a28fd911d6 0x24dc45981db1702 0x247c46c88a3005a 0x126449840099216)) (q (w 0x12d43fc899d12ee 0x2874247815500aa 0xb449b83531c22 0x14dc004890b1146) (w 0x3442b8856f1f96 0x2bac57e8aca8013 0x2d164d189768c53 0x2a525c0c2b91781))) (q (q (w 0x2625088fd0012 0x12862b785711f9d 0x2f063fc899d14a5 0x264948009118d) (w 0x231c54a8d3b01a1 0x5e2004c93b0012 0x34ee0cf819b03da 0x1c04378906f15e9)) (q (w 0x231c7da80d09f97 0xe240f783829f6b 0x3f9e83986f09f9f 0x16527f6c6f92072) (w 0x413a392c40d0e4a 0x1be48378fed0ae2 0x3fbe35580091fdb 0x201a5d9c5e51765))))) (q (q (q (q (w 0x2ecc47548078b66 0x242c25f8afb055e 0x3f125d9cf59123e 0x2aec6dd84b302ca) (w 0x1fac3d187f71306 0x1f9c4b28b3a9307 0x1d0c3f0846b1a3e 0x3a4c19486e30c8e)) (q (w 0x260c40688650b06 0x260e13a832715f6 0x19d44c185151c09 0x2cee118880695f7) (w 0x3d647a68afb1166 0x247c49488fd11b2 0x1aac004890b127a 0x9c257dc8a31fde))) (q (q (w 0x397e118826b1cbe 0x1454752840f18fd 0x23644598f4d1306 0x24f448f892911fa) (w 0x397c29b86751216 0x301c2bd81070212 0x1aac0048fef15f6 0x260c4594afb9146)) (q (w 0x24f448586751766 0x260e7ac88d9123e 0x2ece05f85b30b29 0x3a944c185150a22) (w 0x24a447e8f4d081a 0x3fbc3558009127a 0x28ea4c1c8a315f6 0x323439b4afb9cd6)))) (q (q (q (w 0x36641948d9b0e86 0xee4406884110ca 0x31641d24c079052 0x1c3c3e34c8d94e2) (w 0x17042e18c8d0772 0x28ec16f860c8e1f 0x123c7c285131cd6 0x15bc6ba840d0cce)) (q (w 0x3f1620786109b37 0x3fbe33481ad0b66 0x15c4802c40f1fd5 0x3fbc0165011804e) (w 0x366c810d011202b 0x16d62f585b4a06f 0x2d04661503989de 0x27dc1d885eb10ea))) (q (q (w 0x2cc458f839d1112 0x24dc48f89311ec6 0x1fac40d83d71252 0x40f641387970eb2) (w 0x25da81fd0110059 0x1f9c2fd89c3026a 0x298464587170826 0x307c3b78775008a)) (q (w 0x11622f86311296 0x42e18a7507d9 0xffc2fd81a5026a 0x1cfc00d878d0fbe) (w 0x117c022854514c2 0x19f433d820b040a 0x18c4418884118b2 0x40dc4988f77207a)))))))) (q (q (q (q (q (q (q (w 0x23f446c893713de 0x13ec485891f1252 0x260c3558009059a 0x3f4c1398b0a808b) (w 0x9147d5826d10ea 0x268c0aa88b30462 0x209c7208a5300aa 0x301c1dc87970fee)) (q (w 0x3d6453089ef1052 0x23647ab8937127a 0x1c44485892911fa 0x1aac0048045123e) (w 0x27da022c8a31306 0x4d63f587590f2e 0x11042e180370c31 0x1fdc4138d8f15d6))) (q (q (w 0x125a122c05f0eb2 0x3a4c60f80411c7e 0xc9460f426d8232 0x119c41e8bf887db) (w 0x338c58a43ff8c62 0x46463d810e8827 0x1dbe1188ada8c33 0x1dd651a89ed1f39)) (q (w 0x1a023f3c8350e71 0x16221b0c6e306c2 0xd842c448318222 0xd864328841101a) (w 0x151c4a58f871b61 0x1a0410283610a92 0x16121b0c80d1082 0x34a40164115822a)))) (q (q (q (w 0x20d683785499356 0x20f633e8b4306d1 0x260e2b883510de1 0x27de1568ab11c65) (w 0x61a558c3b71815 0x1cc439b800b0286 0x24f47ac8ea68287 0x2c2e118826895b7)) (q (w 0x2d0e191820506cd 0x40fa603cce50361 0x307a605cfef1aea 0x2fc69b4ce385f2) (w 0x24c2694cde50046 0x363e49b88eb07fe 0x3ef47324e3f9252 0x103c59586711fe6))) (q (q (w 0x382c49e4671891e 0x3a9e11788069657 0x3e1e3558009008a 0x2b6e46c8adb1165) (w 0x3d2632a81ad1e91 0x24da7cec24b05d5 0x3d3a7d5c8d92082 0x39c448b4fbd9f0e)) (q (w 0x40e447388eb1bee 0x41c46b785150c5e 0x3d1c7f48d8b0ade 0x28747bb822f05da) (w 0x239e3558009069a 0x239c0d881c71f6d 0x24117834d1dfa 0xfb433d48e78d56))))) (q (q (q (q (w 0x82c3de884106ca 0x46441e8245040a 0x2364459887504fe 0x28a4277891f0a3e) (w 0x24c43188e7111d6 0x162a1b2c929126e 0x814105880d04da 0x9fc08c883d048a)) (q (w 0x81646c88b310ea 0x13bc10286311261 0x24dc4948d8f1452 0x3e1c7bb82ef06ca) (w 0x23aa102c91f008a 0x4bc5da824594b2 0x7c0608f430fba 0x93c0a68d291a6e))) (q (q (w 0x8bc47382051eb6 0x3e1c35580091f7a 0x81647e80450572 0x12d43fc90771261) (w 0x35bc29b89371252 0x8147c3817503f6 0x1541518e3302aa 0x247de834d143a)) (q (w 0x2222022c0450d56 0x24c431888d91046 0x24a449b8f771166 0x8147c3804504db) (w 0x81637c8b7c808b 0x1aac0048fed1f79 0x1cda022c90b008a 0x18fc3a181430412)))) (q (q (q (w 0x1e1c4338c8b1b32 0x26741dc89ed1022 0x19c412882b105a 0x170c59b882900be) (w 0x50e13b815f17fe 0x38ca104c0bf0a69 0x123c28843658552 0x2f0472043ed881a)) (q (w 0x288c585805502aa 0x18fe49e83370552 0x1ff451c875115bd 0x2222411caeb0fea) (w 0x21d416081431776 0x23ac31f88b31046 0x3d6449b8f571922 0xb3449488a3127a))) (q (q (w 0x247c02286ab0012 0x2481b814391fa 0x2d04096463f8d56 0x2d5c1c08387060a) (w 0x21d241ec6fd067a 0x39cc411c8b31046 0x18bc166883d0582 0x24a437e833d0dde)) (q (w 0x1bf419e86f10a6e 0xd940f888fd123e 0x1bbc2b78e490cde 0x1bf419e86f11932) (w 0x1aac004863f0286 0x1fdc2a84143808a 0x21d44ab8aeb0632 0xc6458243658fba)))))) (q (q (q (q (q (w 0x37fc44482e502be 0x3d5c4f783651776 0x2fd449e8f591166 0x241178301049e) (w 0x50c47e82b50d56 0x2eec6ff4365808a 0x3a9c5f782e50c66 0x24a41b28cad066e)) (q (w 0x24117830117ea 0x50c02282b50d56 0xe040c98efa86cb 0x1bf419e8d791ea2) (w 0x2fd418082b506ca 0x11435580090286 0x1aac59d80088287 0x18bc7f085b68327))) (q (q (w 0x2cdc51a82230bce 0x118c1d087f50376 0x3d644118c7511d6 0x285a1b2c7071146) (w 0xd92231c7070bce 0x1143558009059a 0x23f448f81430326 0x247f68f4f1252)) (q (w 0x411a0c9c1430d56 0x2fd4231814f0c4a 0x15465f98dfe86cb 0xbac3ee8c750489) (w 0x3d445fa83650aa2 0xc0412781430e0e 0xad43558009045e 0x11647e8193008a)))) (q (q (q (w 0x242a0a1cdff05c9 0xe542614045808a 0x136c245806f173a 0x1f5471383e28327) (w 0x187430f83610fd6 0x247c1d084671bee 0x24dc5d58f5711d6 0x1c4446c8929127a)) (q (w 0x9160bd807d0586 0xd843f587971001 0x119c6fb861d0c3e 0x23ac26b8f8886c3) (w 0x3d5c021828b06c2 0x228c49e893710ea 0x247c38888d91252 0x379a122c045048a))) (q (q (w 0xd86118806f055e 0x104c30985b30ce1 0x228c49b88891eae 0x91612288d91252) (w 0xc5a1b2c431075d 0x7c40ce455183ae 0x12f41c8850a8c67 0x91447e463f8916)) (q (w 0x333c28942459d4e 0x12f426083910ce3 0x210c3d244c18916 0x8c41a48e628f2f) (w 0x20f61c783f69003 0x236449b8f2d1111 0x3d3a433c9311146 0x6c41744245848a))))) (q (q (q (q (w 0x27be1568ba291cf 0x285e4e38a471439 0x2462122c2451ecd 0x238648d88e1155a) (w 0x120252cc2c314f9 0x29f61fc83f70852 0x2b7e15688012055 0x291a582cb3b1e9d)) (q (w 0x131c135834b079a 0xab4118848b0ede 0x20dc2db476f95be 0x118417c82fb132e) (w 0x2d345228c630fda 0x10c1d08119064e 0x228c46c88b311d6 0x20dc38b4a4590ea))) (q (q (w 0x147428f8c6305f2 0x291402183270742 0x228c46c88b311d6 0x247c2fb867510ea) (w 0x23f402285e714b2 0x1c5e58282451e9e 0x29162458f990a25 0x1c5c56fcea71e9d)) (q (w 0x191c30c4717927a 0x130429b83290dc6 0x203443282f905f6 0x22cc193813518c6) (w 0x24a443a88a311b2 0x2e9a09ac67511fa 0x4d448f432980e6 0xf5c0bd8a591676)))) (q (q (q (w 0x179c38b84d713d6 0x24f47a78045048a 0x23ac1d081ba826b 0xb341b0861991fa) (w 0x4d42c08045026a 0x37fc3ee8f9c826b 0xd841518e31203a 0x3a9c09a4361845e)) (q (w 0xe641ca8a44826b 0x4d609a8f4e8c8f 0x1c5e2458e651a59 0x103c81586551a8d) (w 0x91438b8a458b66 0x22ca09ac045026a 0x228c46c88891c72 0x344417542459252))) (q (q (w 0x3d9c09a8f4e8e2f 0x2c2e0b5819c826b 0x2fc4ff4b418432 0x191c8344b4d8a6a) (w 0x39945828f6f15f6 0x2e8a5bec0450916 0x10944414b9d89ae 0x9c0608feb0362)) (q (w 0x5e40ce4ba78052 0x24dc6fb88ea9757 0x1844309862f176b 0x6b42d9840f12ea) (w 0x23f45ddc91f005a 0x15b42b482bf173a 0x2df4022813508c6 0x4d609a84631e9e))))))) (q (q (q (q (q (q (w 0x1142458b4d1edd 0x15a42b68bba969b 0x2df602288fd16fa 0x29145a686230e69) (w 0x1cd6582804516fa 0x34b4117839d0375 0x1cd458282cd100e 0x4d67a78045026a)) (q (w 0x18b239ac4db0979 0x3d9a403c01f003a 0x2e144234135826a 0x2d361e68fbe948b) (w 0x4e42dc8a7513ed 0x39ac35c8229033e 0x3ddc6c090711e56 0x2cec4008071005a))) (q (q (w 0xd3437882ad0ede 0x64c0098d6f0c5e 0x11409a856b01a2 0x8a41b085808453) (w 0x4d42b580d10326 0x40446594193808a 0x23f2114c0291336 0x3ddc317891f176a)) (q (w 0xb41a78fef173e 0x4d42b580d10452 0x1cc78e4361808a 0x27822c0c02b14b2) (w 0x1ae40398d4308aa 0x64c1148b4d09b6 0x4d42b580d106c2 0xb3430c476f808a)))) (q (q (q (w 0x8a41b0876f0b02 0x4d42b580d10326 0x191c3544361808a 0x122c0c98361045e) (w 0x11409a856b01a2 0xd8619e86f08327 0x33e40c986f914cd 0x11409a856b01a2)) (q (w 0x135c1e18fbe8327 0x11602281350326 0x33940c9cfb920c5 0x160606082310696) (w 0x1dbe01380292009 0x21d444481851165 0x616485892911d6 0x3b724fbcf691251))) (q (q (w 0x27dc47e4a679f72 0x27de02284fb0afa 0x2f3253ac1a720c5 0x4234095850d01be) (w 0x166c8434b4d8b52 0x37b403b810b0d82 0x30438285e71436 0x228c4c388748b37)) (q (w 0x261e459890b11fa 0x2df62f387050d81 0x3ee25c2c597210d 0x16a434b869f03a2) (w 0x1dbc3398b7d170a 0xa4060859b01f6 0x27dc2f380450e0a 0x2f8c0ea8df88b37))))) (q (q (q (q (w 0x11d45a68fb9043e 0x37b42cd8359005a 0x1c142f38a1b0026 0x21da2cdc04513ee) (w 0xbb41728199017e 0x9c01581f71c92 0x165c4d782e88b53 0x3e8435081f70b52)) (q (w 0x165e10c85e70e0a 0x16a653a905b0a19 0x16a47dc8ddd1359 0x19547a745978b2e) (w 0x1143828fa10b53 0x21dc5e98f4e90ef 0x4c3608597017e 0x11438285e71436))) (q (q (w 0x261a2cbc9f70b36 0x18ac05f860105de 0x6640ea8fb90046 0x35147a28fa11796) (w 0x4c6f685970632 0x11438285e71436 0x27dc2cd8219004e 0x67c0a681928b2f)) (q (w 0x166c10c85970572 0x1c142f38a1b0026 0x54a2cbc04513ee 0x1a84724819903aa) (w 0x1c14360858f0d3e 0x8642ae85590bce 0x15642ae802d0026 0x1c142f38a1b0b2e)))) (q (q (q (w 0x1a7a2cdc9f7008a 0x1b240ce858f03f6 0xb410c859b0572 0x4c2cb85590aba) (w 0x11438285e71436 0x1dbc339459793ee 0xb92339c0290b37 0x1a8611281c5039e)) (q (w 0x11438284ed0d81 0x39c447546c993ee 0x21de48588fd1252 0x228c44489f510e9) (w 0x1b244c3c8fd11d6 0x75480d46c98b2e 0x379436e862b19de 0x26b61178bcb0d32))) (q (q (w 0x33bc7dc80511e69 0x11d45f18653169a 0x1a844d68673005a 0x1b24684822f0b2e) (w 0x14602289f70e0a 0x72c7dc86010c55 0x11ec6f282eb1cfa 0x3042cd822f1e12)) (q (w 0x30c402883590052 0x27dc02287050d92 0x1d46b540518b2e 0x1c141188f3b0b02) (w 0x1eac5e941cb808a 0x2d3427685a28b37 0xb340e586188c03 0x1144fb85971fbe)))))) (q (q (q (q (q (w 0x1b261ca8b588397 0x340c28385051fa2 0x1544282c12b05d6 0x8c42cd8cef17a2) (w 0x11d42c087051e76 0x740e285048f57 0x1eac34e8225039e 0x3cec2c0802d08ea)) (q (w 0x73e02287050462 0x1862282c0c1210d 0x3f7c02882cd039e 0x73e02289f70b2e) (w 0x165c3828f3b130d 0xd622c0c04513ee 0x72c0e785810ce6 0x29120e5c0451fbe))) (q (q (w 0x8bc0228f3b0546 0x3ee44da9028839f 0x3394176869d0612 0x30411786a11652) (w 0x13b435f90328613 0x3ec68185ab0a52 0x3ee11787050612 0x14a47dc81d52059)) (q (w 0x1a84300869d0a4e 0x8bc38280fb06b2 0x14a46ff901a81f7 0x8bc060850505d6) (w 0x11ec23a802d1bca 0x73c7ef805101f6 0x27dc38285970396 0x50c81640fb808a)))) (q (q (q (w 0x180429385291bca 0x3ec343867306b2 0x1440e5822f039e 0x27dc02287051fbe) (w 0x2fc2a840518b2e 0x7b417282ed0d32 0xd2403a827103e6 0x9c38282311e76)) (q (w 0x27dc02282cd0c32 0x5da07dc0510b2e 0x7fc6ee82e50462 0x3ee40d382150d3a) (w 0x50e01387050c02 0x50c7c086e11e9d 0xf542cb89f7008a 0x3ee07d80510056))) (q (q (w 0x3ec0a1c3490c31 0x3ee0288597059a 0x5de31183af0dc1 0x72e35286a70735) (w 0x1544213843105ca 0x8540bb8cef0c56 0x5de34f869703d6 0x3d3c0de8ba90dc1)) (q (w 0x1143828177039f 0x14401583d513ee 0x163c0e786c082ef 0x27dc022870502ee) (w 0x3ec028802b07aa 0x1442cb82cd0286 0x3ee02889f70b52 0x1447a785b31e91))))) (q (q (q (q (w 0x64a028c9f701f6 0xb423a869f0442 0x27747ef8077172e 0x3ee0228705192a) (w 0x1a9c7ef87252009 0x50e0de896b0d4a 0x5de23a8fa90325 0x14407d81431e9d)) (q (w 0x3d3a07dc9f7008a 0x3f7c339802d0ca6 0x3ee4fb804501f6 0x1a7c62385a10d81) (w 0x73c10d87051796 0x3ec022802b07aa 0x3ec2d489f700a2 0x166c0bb40fb93ee))) (q (q (w 0x3f7c23a8f4f0ca6 0x3ec19d8339005a 0x1444fb80450e0a 0x1dba028c0451f6a) (w 0x13a42da40fb8aba 0x2c140288b2b008a 0x2da459e8e068287 0x381428a88d910ea)) (q (w 0x50c58288b31216 0x1fdc575887482ef 0x5dc29b907b10ca 0x50c459893d1216) (w 0x50e49e8f4d160a 0x236445184131111 0x23fc3d24177926e 0x22cc12288891eae)))) (q (q (q (w 0x50a0dec929127a 0x1c14518414395be 0x11402884e90286 0x6ec1ce832a8287) (w 0x73e0088929126e 0x1b1459782c10c26 0x2e4c1668d3112d6 0x50c27489d90e12)) (q (w 0x73a184c04500a2 0x276416686c50582 0x6b44ba8613039f 0x3ec1848559005a) (w 0x1c2402884e91726 0x73a07dc143008a 0x1c245c980fb1eee 0x50c022805109d2))) (q (q (w 0x11c41b886c481f7 0xcec19c802d0ab2 0x1c2402884e901f6 0xbaa07dc0450286) (w 0x93c6ff81290fba 0xad47a88efb0712 0x3ec1178bf50602 0x1c2402884e91726)) (q (w 0x50c67680450286 0x1147da804500a2 0x23ac73b892880a3 0x25d430886130c5e) (w 0x23f41d88b3b0c8e 0x134c31f8fb905c2 0x3442458e790722 0x3d3c02280510aae))))))))) (q (q (q (q (q (q (q (q (w 0x155c2458e790786 0x3b72028c04500a2 0x200207dc0210a4e 0x3ec20a1c02d055a) (w 0x3ddc43b41cf8fde 0x1bb431789ab0cce 0x1bec68a843f0ab6 0x114028855b01a2)) (q (w 0x1442ad80d11fda 0x2841f942e1808a 0x189c29482dd0256 0x11c433385a30b56) (w 0x1b0436285e51356 0x26ec67c82e109d2 0x34541a886fb0dda 0x144022855b01a2))) (q (q (w 0x114422685ce808b 0x174c72485ce80a3 0x346332802c8143 0x1dbc095cd8d0059) (w 0x123c7d6850a85c3 0x2f82184c02b0052 0x4aa195cf4f15f6 0x3aac022876f15f6)) (q (w 0xf3c4a8412b9e9e 0x3aac195812a86b3 0x2fb4174412b808a 0x6c40608e250657) (w 0x173c32d8e49091e 0x39ac02285d90ba6 0xdc624789fe8363 0xb861708bd3017e)))) (q (q (q (w 0x304209c3910141 0x1a6a21fc50b0a1a 0x14d40f684330856 0x144c32d80bf0ba2) (w 0x10fc0d883911fd6 0x1142ec82e1091e 0x1dc098810a8363 0x86c32d8b828263)) (q (w 0x2e9c050802d078a 0xb84247843f1cd6 0x6c438380450bb2 0xb861e785ce8363) (w 0x17642d881b10cb2 0x17420d8c12b008a 0x11d60508a471376 0x11d223dc2c11071))) (q (q (w 0x1c92274c0450ede 0x1142ec84e9091e 0x4ae09581b11e9e 0x23642598afd1b75) (w 0x242c7ac88b31146 0x13a600f8bea8363 0x4aa276cbed16d5 0x2162095c0450b62)) (q (w 0x1dbc0688505881e 0x3a94022812b01f6 0x189430540d19e9e 0x193c0c980fb8356) (w 0x114068812b1e9e 0x123c7dc850a81a3 0x3d3c206866312b2 0x3f1c095804501a2))))) (q (q (q (q (w 0x2d640b940d1808a 0x173c2f0848f0257 0xac81a845308ae 0x17420c9c0d1008a) (w 0x1b02294c1f303ee 0x17422c0c58f0b26 0x3f120f6c1f103da 0x3d3c2c7c665035a)) (q (w 0x164e02280d11fbe 0x228a2cbcc0705d9 0xebc3c9891f097e 0x31fc28a842f11fa) (w 0x328c2b6840f0dc2 0x219456d43af808a 0xb0c42284b30fee 0xebc1d883c509e6))) (q (q (w 0x31fc28a856d0a6e 0x1c4436086c3081e 0xb9c3178231008a 0x31fc57d8bed0c12) (w 0x3440608109081e 0xebe7a785931c4a 0x12fe2bd83d10141 0x64c0688045075e)) (q (w 0x172c37043af8b26 0x31fc57d860905ba 0x3d3c2c7802d081e 0x1140c983af0b26) (w 0x10c460441939d4a 0x10c62598906875f 0x13ce22984570b9d 0x22ca2c9c58f0059)))) (q (q (q (w 0x6c42cdc8d9064e 0x2fb41af8231127a 0x15742b6840f18fe 0x17441d881550b26) (w 0x38947a7864f18ae 0x64c2ec84f3091e 0x220a0c9c04501a2 0x3f7a0d8c5090806)) (q (w 0x12fa2c9c0450b1e 0x4ac81a44bf89e6 0x163c016858f0bc2 0x3447a78593097e) (w 0x242a095c48f008a 0xb3448f88a31046 0x10bc78a847b11fa 0x15b429b83c50736))) (q (q (w 0x42463f80c112ae 0x4ac2ae80450326 0x11ee7a7840f01a2 0x247c5a48a5f160d) (w 0x12fe47e893711d6 0x103c1cd892118fd 0x163e095847b1e9e 0xe4463f8515097d)) (q (w 0x14dc23d858f0762 0x123c068812b0aba 0x3d3c3278d3888f7 0x15b45e4802716b2) (w 0x11423d85d90326 0x123c068812b0aba 0x1a6a068c0451f8e 0x1c1c4ee412b9bba)))))) (q (q (q (q (q (w 0x1bec52589a88327 0x34468a80450ab6 0xb8633582e088f7 0xb8423a8e8b0059) (w 0x163e2158480897f 0x34402285b1097d 0x16867b089868b27 0x2fc5dc812f0149)) (q (w 0x168e35e80a2814b 0x2364444823f11d5 0x16a655688ea847f 0xd622d5c34f1d15) (w 0xb4022848f1cca 0x11ec02280d10b56 0x2d42300c0450b62 0xb430cc66d078a))) (q (q (w 0x344300856f008a 0x29467a85a28c57 0x1442052c0bf1772 0x2944c3432b8656) (w 0x38940b680150656 0x16c41c885d10a52 0xd3c2478b510dde 0x15bc022802d0cda)) (q (w 0x18042b5862b00f6 0x20e2052c47b01a2 0x38942d0432b8576 0x3b2c2d886b90d76) (w 0x15bc016834f091e 0x2942ef85e1002a 0x18042b5807b008a 0x385c43a40a581a2)))) (q (q (q (w 0x236444488eb123e 0xcf48288cf888f7 0x168606880450dfa 0x5c42d1c5b10ba1) (w 0x164c2b7802d0cda 0x168405280d1008a 0x3be435d8eca8b27 0x164c300856f005a)) (q (w 0x2941a68231008a 0x239a052c0d10b42 0x8bc28684ed1cd6 0x15c40138597091e) (w 0x3454276c0c106a2 0x15c41a88cf91e6e 0x29602280d1014a 0x144c28580db1c35))) (q (q (w 0x36e332861081a3 0x164e247840f1cd9 0x16861e887350f15 0xebe02283af05b9) (w 0x2e32028c0510825 0x104e0b782ad1c9a 0x373a300c6651ba5 0x2b1a315c6fd0ae2)) (q (w 0x57c141805f1a5e 0xaa46374647876e 0x2f6c01646598686 0x196e31586fd20de) (w 0xea42718cf71e3d 0x14dc2b584b91c5a 0x1bf401683450de2 0x121c32d862b1c5a))))) (q (q (q (q (w 0x1bbc60090008cb7 0x3d941a182a90ad6 0xb2339c62b0dfa 0x1bf4339865b1cae) (w 0x39b232dc62b1c5a 0x196c2b7840919f2 0xb7232dc62b090e 0x114473646738c4e)) (q (w 0x1a5e2b78a4a8d0f 0x18ac32d8dcd005a 0x138c7c4462b8dfa 0x1a7629b84b88cb7) (w 0xb741f9858f0945 0x189c34e84e314fa 0x163e1ca84870022 0x12e629b856b0971))) (q (q (w 0x1bc42b586a51b66 0x196c01381fd1c92 0x15ac3528db30b1e 0x9c0fe8e490de2) (w 0x1a766db82e88b1f 0x3db225cc4b90de1 0x1aa40fe84b90462 0x12a225cc4870b1e)) (q (w 0x189c16e8f1f0486 0x12e427186c10d8a 0x12e6243858f0d52 0x1b0424386730951) (w 0x2a0c68388668b1f 0x18ac31784b909ce 0x1bbc1a78f6c8973 0x156c7c844b98972)))) (q (q (q (w 0x1a862438525172a 0x3db239ac93f1251 0x12e635084b916f2 0x12e625c85491ed9) (w 0x2a3a350cbdd1895 0x38fc48547938572 0x31dc2c784e3123e 0x1eae2738d068b1f)) (q (w 0x3ddc13687930b1e 0x3aec2928f6d069a 0x11447c9850b0a26 0x41bc37886ed1376) (w 0x12e4014802b0ade 0x184225cc62b090e 0x1cd22c7c38d071e 0x128476886a10c56))) (q (q (w 0x12867f684b914f6 0x12842f3815d1705 0x194453d85710ab6 0x57625c906f1da2) (w 0xd5c0fa858f0dc1 0x128631585710dd6 0x3a541ea84b904a6 0x75453746a18c56)) (q (w 0x1a941ca83f31bba 0x140442b84810c1a 0x128a39acebb0a56 0xd5c0fa873510b6) (w 0x1b0402985710dd6 0x18ac74a86a109c6 0x1cd624384b902ba 0x15c43c9c6690059))))))) (q (q (q (q (q (q (w 0x1f7637886ef1aea 0x42400c56b1e95 0x1cd43508de1185a 0x1a8640084b90fba) (w 0x18ac350815d1f65 0x156c02986c082bb 0x26aa0aec15d09be 0x8bc60146a18cce)) (q (w 0x3c6c35086ec8e6b 0x302c25c815d0d43 0x26220aec4b902ba 0x180c73647dd86aa) (w 0x1bb402986c304c6 0x98e72e83550fba 0x98c3788d751f49 0x121c25c815d1cba))) (q (q (w 0x180e6ba802c84c7 0x39741318983069a 0x1bba0aec4b902ba 0xf5425082638f26) (w 0x2b5c029856f0ae2 0x20040ae84b91702 0x228c516890a87ab 0x236448f88b310ea)) (q (w 0xf5440084a1918e 0x1eac18c862b0ab6 0x15bc2b8826302ba 0x137c25042638972) (w 0x1bc402983190d82 0x18ac40083d504c6 0x1622131c15d0f56 0x1a8425c43d59012)))) (q (q (q (w 0x14a350c4b91816 0x397415686c31316 0x12e40ae86a104c6 0x98e2718a2882bb) (w 0x22cc43a86291215 0x14dc31588d9118e 0xb7436344b98ad6 0x33427382bb128a)) (q (w 0x121c6f9804b0576 0x8440ff40cd89ce 0x6446fa41a98352 0x14b475d8cf50352) (w 0x2af4498840f204a 0x1b1c4758467076e 0xb450482c30b6a 0x24a449b891f1216))) (q (q (w 0x12e406684e71146 0x15bc2b886e90dca 0x1be437d862b0ad6 0x291c727419182ba) (w 0x3c02108ce9506ae 0x8441abc02702f2 0x18ca108c0530572 0x14c343802d1c92)) (q (w 0x14c15c83570dee 0x28cc00288890422 0x1e8c3ae87bd010a 0x2b2c02f84a10f4e) (w 0x242c18d811904fe 0x236448f88b310ea 0x121c4638929126e 0x57437c86fb0c56))))) (q (q (q (q (w 0x8460c88f4b0322 0x18ac37c80cd1f65 0x139c36382c302ba 0x646108819100a6) (w 0x129a108c0292021 0xd5e09780dd01c2 0x15bc33385b3019d 0x8447f7802d0943)) (q (w 0x242c7bb8d8e8423 0x1bec48f86f91252 0xd44a744b982ba 0x1d742e18abb0536) (w 0x207c1dc89c312ca 0xe747b18b67102e 0x228c0e78f1f10ea 0x3ddc13682630b6a))) (q (q (w 0x24c431888b311b2 0x138c48589371252 0x1bec31584870972 0x5740c882110df2) (w 0x21047bb867a839f 0x23ac2338b1f104e 0x24dc49489310c62 0x13042da826c8c53)) (q (w 0x133476b83b10c52 0x247c10881cf0ad6 0x1be437d862b0322 0x3354134419182ba) (w 0x73e151822d138e 0x283c6f38c010ded 0x142a136c17503f6 0x161c4c58cc5053e)))) (q (q (q (w 0xe64136816b071e 0x8b415186a9039e 0x9ba0e7c191090e 0x1ba4016816b1802) (w 0x3272136c56f0ae2 0xa24434429f890e 0x18a61a68c0a8b6b 0x40940b581a91d75)) (q (w 0x1ba4372840f005a 0x17c4029856f0ae2 0x1be427382af0d8e 0x6a60ae81910c52) (w 0x18ce2f8826d00a5 0x6a414f801d0e51 0x1a1e0c884870c52 0x1a1a350c49d1c09))) (q (q (w 0x18cc36386a11b5e 0x1be40c886290352 0x121c78f463382ba 0x8fc17888a28d0f) (w 0x18ca350c8d90932 0x6a435082ad04da 0x64437c862b090e 0x242c4758929076e)) (q (w 0x12e410888c70df6 0x35b471941a982ba 0xc8225cc0531ade 0x73c78f46338462) (w 0x73e0d484e3090e 0x12e437486331ed9 0x121c36382dd0946 0x6440d48ed509c6)))))) (q (q (q (q (q (w 0x1a860ae86f90c4e 0x228a394cd8b04e1 0x236444488c70fb6 0xabc1d481ce8f27) (w 0x73e0c881a90d42 0xea42438e450945 0x1eae40d89488d43 0x1b1c25c86e50d41)) (q (w 0x6a476a81cf09c6 0x3c7a25cc15d0322 0x121c0e7849909c6 0x64425c82af0352) (w 0x1f6e1c58a7c8d43 0x22244638ca71145 0xc6449b87dd91b2 0x3b6435087db1aea))) (q (q (w 0x126425c82730d76 0x138c76a81cf0c52 0x1bec31584870352 0x5760c8815d0df2) (w 0x64424386c91e95 0x5760ae856b1dae 0x8c419085c90ded 0x574243834d16b2)) (q (w 0x189c16e84a30f26 0x329469f86c71eee 0x18ac24384e7019a 0x362c2cb419182ba) (w 0xd34118826b1df2 0x21746628f1e8353 0x3c8c37841cf890e 0x57435c84b98d2e)))) (q (q (q (w 0x18a60b78f008b93 0x3c7a0d9c1b31f19 0x15bc2b88c01142e 0xa7a0e7c487039e) (w 0x8ac669830f0366 0x1b0c37c86270c52 0x5743158ecf0b92 0xd4c76541b3890e)) (q (w 0xc3e35c898b0457 0xb40b88c712045 0xc3c36186e90dca 0x73c0d9856f0ae2) (w 0x5740c881a90026 0x6ce33986c68353 0x1ba461a41cf994a 0xc3c1c586c30142))) (q (q (w 0x142c63f8f851b16 0xe340e7849d1e7a 0x121c0ae81910352 0x262c25c815c8323) (w 0x57434386bd0456 0x2d620d4c2a3055e 0x121c0ae81cf8b62 0x99435d85d28457)) (q (w 0x34479186a90de2 0x9961c6838b0b62 0xe3c4c5866d18f1 0x6a411582650716) (w 0x6460c8815d090e 0x3f3475d885b0d11 0x2d642078c130ff6 0x6442d78661130a))))) (q (q (q (q (w 0x37d20c8c15d090e 0x18bc43341a986ae 0x540d48d0d0dee 0x139c0668ca51a7e) (w 0x6440ae862b090e 0x16c471241a99afe 0x4c606081308457 0x16c425f826586a2)) (q (w 0xb84296843e861f 0x121c2f0830f0b62 0xc3e0ae8d7f0c56 0xb21abc6970a91) (w 0x16ac37b866b0262 0x4c42d882d28263 0x4c6313801d02a2 0x15c400a8cf51be9))) (q (q (w 0x139c0d48d3f10ba 0x6440ae862b090e 0x4c414f41a99afe 0x121c0ae81910c56) (w 0x121c0ae8d7f0456 0x4c60c881a9061e 0x4c414fc657136d 0x16c4747413182ba)) (q (w 0x1b0c372802d02da 0x8bc78f42d38bc2 0x1b1425186e90642 0xbbc11f430f890e) (w 0x7663138ebb03b2 0xec40ec8c810955 0x1445a8852903da 0xd3c76586b90b62)))) (q (q (q (w 0x15c4315898b0cda 0x8ac243815d02a2 0x15c416984871afe 0x4c4187815d0ade) (w 0x15bc2b8904d0352 0x1be461941318262 0x36606c8ca082a3 0x2d42098c1311ed9)) (q (w 0x1e5c33d41a98722 0x231c43a84671596 0x247c459890b11d6 0x11ec49b41d991b2) (w 0x15bc0a882d30a6e 0x139c24e8c7f0a16 0x18ac243838d0366 0x4c40ae81511afe))) (q (q (w 0x6ce5bb802c8263 0x8fe0d9866d1315 0x15c42b7815d0d7a 0xc1c38b898a85a7) (w 0x3c7a187c2c50486 0x18ac187849d8572 0x128c2818ebb0952 0x2c5c405430f890e)) (q (w 0x23ac4518fd3160e 0x9cc243891f126e 0xb0c28a85370262 0xb4c251830f019a) (w 0x121c5ca81310322 0x4c435e835685a7 0xb12187c15d0b56 0x6440ae849d0456)))))))) (q (q (q (q (q (q (w 0xb4c187862b0262 0x2c5c41f4357890e 0x228c7e9846716ba 0x236448f88eb1112) (w 0xd5c06682c3126e 0x18ac169830f1eee 0x121c5ca813104e6 0x195c4c181b285a7)) (q (w 0x57416986f920de 0x15c42d8847485a7 0xc3e34b86ed0dde 0x24dc187862f03b1) (w 0x139c35e86bf1eee 0x4c40c8815d0c56 0x1aa20ecc2d3172a 0x121c12183578b62))) (q (q (w 0x12a4098815d1e3e 0xd5a0ecc48703b2 0x121c0ec80cd0466 0x766169819102ba) (w 0x1be42ec8657061d 0x7660ae81d905a7 0x1a5c4c18ef50365 0xc3e0ae81310d7a)) (q (w 0x12761c585b10141 0x574255c56f0ae2 0x3faa25cc1d90ce6 0x16ac25fc5b105c2) (w 0xe340ae86730972 0x5741878d6303b2 0x328c15c8232861f 0x19cc1c585b10d52)))) (q (q (q (w 0x4c40c8815d090e 0x574169830f03b2 0x16bc42b8d928263 0x8440ae84870cc2) (w 0x94c79b41918262 0xe2c822858e83b3 0x15bc2b88191005a 0x16bc330821103b2)) (q (w 0x3b5a098c15d0262 0x574098856b07a2 0x12041e283f08263 0xea424384a30a56) (w 0x19ac1e48b508323 0x1b0437d8ed10322 0x4c4271815d0bbe 0x231c06c88748263))) (q (q (w 0x247c459890b1112 0x16bc3308dbc81b3 0x156c389823e82bb 0x646098856f0ae2) (w 0x140c44181a71315 0x8ce19e8ebb0a56 0x7b42888eaf06fd 0x262c2d880510d52)) (q (w 0x128c27b809f0136 0x156c24385711a66 0x644119833d0262 0x11fc09582e88323) (w 0x14ac28181a7042a 0x3f4c11e412b9d76 0x204c4258a391146 0x3754119c93b1282))))) (q (q (q (q (w 0x402469980330b62 0x5c4046423f890e 0x128c11f84f70462 0x1c04374812b1a66) (w 0x64432b81b3005a 0x121c2b785710ab6 0x1c4c2a4408d8262 0x4c45b1866b0b56)) (q (w 0x64608f8b4a8257 0x6ce0c884f71e3d 0x33940e283911946 0xb406088830a26) (w 0x16ac75d852b0606 0x2340988b630cd6 0xb211fc33d090e 0x8fc28682d38182))) (q (q (w 0x121c5b1866b0b56 0x8fe04681310256 0xcf411f82d312ad 0x16ac5b1866b0256) (w 0x3eb211fc131011a 0x27f428583038182 0x16ac243830f8a4a 0x19ac17e802c8973)) (q (w 0x16ac6b7834d0462 0xbf425c823e85fb 0x16c4170423f811a 0x195c37b8351005a) (w 0x23604685ab047e 0xe3425f423f8956 0x23411f82e18b56 0x69c4418712811b)))) (q (q (q (w 0x8fe75d852b0a06 0x3b2410b818b0045 0x2fc3138713086a 0x16c47f283910a22) (w 0x2342fa866d0906 0x121c1a78ecb047e 0x62e4c581310ab6 0x62c1c5838f1f1d)) (q (w 0x62e04681310bea 0x1c4c764821d0365 0x3042cb9075045e 0xb4201898306a2) (w 0x121c2d883591fd6 0x17d40c585ab0262 0x121c187808d0262 0x234339818b0b56))) (q (q (w 0x34cc01982328317 0x121c80485b116b2 0x2854380868f05ba 0x2342ee81311e36) (w 0xe6a0d9c18b0ab6 0x1a3c0ff82dd0b9a 0x262c50a81a7042a 0x140432b85b11e36)) (q (w 0x62c24381b31d76 0xd6401641b3811a 0x1a3c16e82338b62 0x16ac6b986ed06a2) (w 0x2340c586570366 0x3db4046c211090e 0x185465786ac8317 0x19b40b685a28367)))))) (q (q (q (q (w 0xc3e51c8f828423 0x11721acc7011b99 0x160c749811708c2 0x247c48588d90b0a) (w 0x1176429881111d6 0xb1c27b80d50145 0x12940618f432012 0x3f5c288838b02e2)) (q (w 0x16c40288b510ba2 0x1bda028c015090e 0xd1438940c3909e 0x3563368e8b0dda) (w 0x242c46c8acb1165 0xc3c43d89f888c3 0x7c606430f9276 0x121c20785050a22))) (q (q (w 0x16bc3308857011a 0x7d467d44838316 0x103c2d780db180a 0xd646ea8051094b) (w 0x15c44c588570906 0x19842d7808d0262 0x2a7c38940518316 0x4c475d895901aa)) (q (w 0x19843768f370b5e 0x23402881d88907 0x156c70240518316 0x62c028808d8a4a) (w 0x142c2d5830280a3 0x62e243856b0a1a 0x1f8a061c56b0185 0x62c06185cb201a)))) (q (q (w 0x121c285850d071a 0x30e2061c0510ad6 0x20bc42181a10bf6 0x212c428888307fa) (w 0x30435687130a26 0x24ec016898306a2 0x121c5b1862f0cd6 0x15ac06a8f770a56)) (w 0x3db409880c300a2 0x187 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,27447803922),(4,69521499755592179791642744),(11,1144050660432199899),(13,224855228514332),(18,222656339492894),(24,1878015339741216787),(31,10330469444392132485142),(34,136904634491092),(40,9408879929516680192200),(41,1049465171914481850),(46,103373488145576027773673492),(52,23576045938027306682605586),(64,968391031363379353),(70,1148547112697028821),(71,8117526774614708134039),(80,8560329705973794521246),(82,136903896236219),(88,1148548761762652315),(92,945844526920398450426563059735),(97,5172608730880790611287329952407752),(101,11806208975238511067165),(102,1121516718034165913),(103,589330491430671611160809824443),(104,8191340772508049162426),(105,1117025214377279707),(106,77078171666484089021251759),(108,4543789645776554301333235879649342),(109,8671010170415783207082),(122,31133345087766114366447634),(125,8892402629447102455981),(135,479136183784248833237107495046275626401817),(138,12986944728738600034329),(142,29017097570010325697396760),(145,633902376736029478472394195094),(147,3925083617560566476540705699522339165423632412),(149,5172608729973764164647885471219899),(152,140204444442837),(154,9372067512210538848468),(155,1878024136908111907),(157,15237474504785585840163),(161,9187406393047214530718),(168,1148554810352263352),(171,11437553318590417281059),(172,11437526295343385714710),(174,1148547113166889161),(187,8855301945476361601132),(194,69521130735124717541457985),(200,58337681405927365620785305),(201,1121528813937238199),(212,130857454854347),(215,8707921672961711882412),(216,67405695031756701253984426),(217,544997684701651024),(221,8486322028005896519738),(222,76775645018617812805386408),(229,111063963566259),(231,127007687401655),(233,911196413097328913449830744112),(236,9408897950512796360890),(241,4464621033075992297528),(242,886461786363329514319882158127),(243,9445881516149247008926),(244,1396176911138742319),(246,1044962122311016623),(257,13577375657530682105897),(258,1148554810351853737),(259,10920765256401179451430),(260,67708000345704693723783323),(264,1148545463831879849),(276,77077876473536315720687775),(277,127007687401653),(281,8523382165834082664606),(287,349851484130927042252178757370806774751407),(288,117660227297366),(290,93700237387198863527706751),(297,1058467972921155770),(304,1053941276435390516),(305,1121513418693976233),(306,347125237146476424809576978234948889837720),(310,5213210684964209924185991016685720),(333,693314129741782627919195471892),(335,1148554810352263390),(339,529896674495535178072458576030),(361,986401580642582683),(365,113262516879511),(366,129758010237125),(368,77077581330136385531191483),(378,6247170342946750130628392353234962),(379,11363460092572981239833),(382,77077544396114191795577015),(385,986399931375141019),(388,122060556427471),(390,112163139592373),(391,1116998273187872936),(392,3187019),(400,67405768890801585246396594),(404,65289927305008105422831768),(405,1121523314298626201),(406,77078171666487937311948983),(407,11437553315291949621286),(410,122106156644342787438133278),(427,15503868082),(428,1148550411634352303),(431,1004406083547447455),(432,1153061707239137467),(434,130306356609221),(438,9482495752530923241638),(440,129207516225690),(443,1540282755446349903),(465,299614134046371854365005094940),(471,1121524415018467525),(479,6653437517734143567478510691098649),(490,1544788004810915872),(492,106389051217826614434390085),(495,12101392913613734617113),(502,1058466873409659034),(503,23891517517),(511,34156139382774986936344649),(521,75264192600716638376313001),(529,67103500542408131735937196),(536,12618653927983163359302),(541,1657386792527847503),(543,4706091024657837537550369744863419),(544,188022327468054),(546,188023938146383),(547,131956429430987),(558,7647023082399190511946224885940268),(560,11437945201585509851161),(561,136905372475561),(570,8560329705973794463902),(573,67707225460832215237533790),(577,5172608731182948247688395638923477),(588,129206710624437),(589,6896259451301740873991538648252436),(590,1044962120969003166),(592,9408897943915122516155),(594,77077913389550158932041903),(603,71032472495102539003814066),(608,8191340775807120752792),(624,1013430326977274009),(628,112712828297396),(630,631420150461119145906665906335),(633,1044962122311393487),(642,8855509141299683614924),(656,8117526774615044030617),(660,1044962122311000235),(670,1144037465285902431),(673,1612349146651041871),(676,9445881504054619103406),(677,1387144423317872681),(678,1540281106178498585),(679,9445881516147971907742),(680,1067458677488124060),(681,38084705520614419095470110),(704,1121523865665396945),(707,986405429537317021),(710,9482639886412710297796),(712,7010591510958125162646),(713,1058467972921114782),(714,8892389113699948421276),(715,8633932013241554550938),(717,105565331120191),(718,9482671412710150316168),(720,75264155666690048808894622),(724,1603391426090852437),(725,1148544913472184495),(730,6198790591647723200536),(761,1612420065150820393),(768,8671014676765800259753),(769,9408897943913578741918),(780,1148545463832092847),(784,1058469622390153429),(787,16108069098),(793,67405768890801585246396599),(798,14093884491595019575358),(799,999920078253916375),(800,1080992568865448047),(802,1612347497383387183),(803,3800421132487614603289),(804,59157542594294381699282183592557641749),(806,38085258972482823352860702),(812,631424684154186520116147323030),(813,1153058408100339881),(824,67103463608383188617068695),(825,1080992569067528389),(834,77077913389546309835964623),(835,8080646798915438805144),(841,77077913389544660568547515),(843,1153061707843330255),(846,57430876324719854921908373),(858,206716306726967),(872,1785963),(875,38085074432970197226061852),(877,42539839677054165849569870919394263196),(878,8670956115124821647541),(879,382843905034723349),(880,129207314727108),(890,1148550411030372527),(903,2256101351876558969816100130252056310843849409019896987682),(906,26105626642),(908,26374062098),(909,22971951976621062603735068),(910,26642497554),(911,26910933010),(912,220457182003228),(913,224855362748446),(914,596758131666383892810003243195),(915,4464621025928227291209),(916,64684541936387269961408664),(917,544987237797265430),(918,3547457),(919,1544788004811014176),(922,129206911983797),(923,213310356422684),(924,216059135492124),(925,217708402933788),(926,220457316237342),(927,222656205258780),(928,1860000941231734803),(929,213860246470686),(930,2878034374362090684444),(931,217708537167902),(932,1950072933779144723),(933,1860009738398629923),(934,29017724957491956652818462),(935,3514711),(936,3547417),(937,3416379),(938,1387144422915153961),(940,3449113),(942,3514649),(943,7951576108575361786147479936008270),(944,129758144463067),(947,990910129817329860),(948,3186987),(949,3219749),(951,1058467972921122975),(952,22971509232241996432949276),(953,15089670863666976956450),(954,15386354534256239878197),(956,3252519),(960,3449129),(961,3481897),(963,3547433),(964,131954281685163),(965,8523395679380804190360),(968,7261382443688894397165206050668562),(970,2531625),(974,9408839380075791401135),(975,16926990787603447708549128),(977,3449143),(980,3547447),(981,1896143551664447685),(982,13909664745539968360521),(986,29319255323512129057988617),(987,56830501066711308511998836824147886121),(993,206716306726937),(994,4169446102449846394953),(997,3187015),(998,10330856755609555116052),(999,21944877074),(1002,3449161),(1003,3481929),(1004,3514697),(1006,58035302341037919826329656),(1011,973127259929517708889022799916),(1012,4169401061505434820681),(1013,3449173),(1015,810731500172943415),(1017,29319919527919613718749209),(1019,3449175),(1021,1071985919098699949),(1023,191869879681052),(1026,130857656082605),(1027,16108069021),(1028,2892119),(1032,3514721),(1036,66527701696548),(1038,59379802611785),(1040,8191340772507713486999),(1043,3449191),(1044,495452590168531014),(1047,3416427),(1048,12986944728737795022879),(1049,1914091971288031279),(1050,9445881516150119424174),(1051,4132561623149539852316),(1052,1121523314298650777),(1053,201765618565150),(1054,8560311686077391356040),(1057,3481969),(1059,828761849185239188),(1062,4464548966684787482649),(1063,67103500542409780936302778),(1067,71939757254721205549359317),(1069,1080994768224952517),(1070,972894631594852509),(1071,3383679),(1072,74960485185585412803067961),(1080,103371791473015992686985303),(1085,864790095776915513),(1089,7527140881267734954138),(1095,1062978719374065836),(1097,9150620994039564271678),(1122,136355146842232),(1124,886437612311621326649788203072),(1128,99140772654471251879985222),(1133,109958746873937),(1135,8707921672961711906989),(1136,107603253436822848663191637),(1138,38084705520614419095470103),(1142,4058747602715808292905),(1158,186923486978125),(1159,58488323967010291819139297937610440727),(1162,1148554810351927471),(1177,1144042955796766823),(1180,139654084378736),(1184,864791196093849657),(1185,1116998272918429749),(1187,7969961829224420925593),(1188,1603409575885365445),(1189,215509513912350),(1190,351306061984284690),(1191,3800380590194289786898),(1193,1017933926202155204),(1194,1040453574143418569),(1195,869299194237984922),(1196,8781708649257691111597),(1197,227056533954630),(1198,131957099798564),(1199,8855491124151589601401),(1200,2809977),(1201,66526762426438),(1202,3383607),(1203,544983387828838425),(1204,1697891148137685030),(1206,188183208167241234436258545692),(1207,3136257270044453732370),(1208,342297763217899538),(1209,841867236945859125454842535970),(1210,129758144454826),(1211,1612350796187099174),(1212,1148554809949536449),(1213,140203773485214),(1214,7859258841836089974932),(1215,8781708649255677542556),(1216,3468402264857574424644),(1217,1153061707037761695),(1218,129208120131762),(1219,954873084246294680),(1221,140202699612334),(1222,8781708649257825427661),(1223,28413151353713248679927833),(1224,11437445230550160171049),(1225,1531340433618862105),(1226,11437373172956122243097),(1227,3481957),(1228,7121289991998116454554),(1229,1148548761293119647),(1230,3481959),(1231,65289669010055927191248967),(1232,31133049939856536832819223),(1233,3800421135236393656343),(1234,9149967902266351853593),(1235,544997684500004920),(1236,1148531167496462494),(1237,140201558532283),(1240,13245014472893621649444),(1241,34156213151715989725290537),(1243,1148554810352320734),(1244,864774695164502069),(1245,131404995747998),(1246,1121518367436087446),(1247,1148550412104114351),(1248,195718774595620),(1249,3383655),(1250,55012766376993529832841236),(1252,544968544019193876),(1253,968391031363518614),(1254,113945058852256193475698729),(1255,1121528813937238197),(1256,1612476689999913039),(1257,8120729636),(1258,1337613074693652488),(1259,8523364153085176234136),(1261,27649843256),(1262,1153058409375342775),(1263,66525017341988),(1264,1148538315932745878),(1265,4464621033075992174633),(1266,3088743),(1267,66527836299334),(1268,1058466323385409690),(1269,1121523865061073065),(1270,3416405),(1271,1121515067961434281),(1272,999917878962200774),(1273,1535758262815981588),(1277,544986138151518264),(1280,544968543952085028),(1281,1148541614467752086),(1282,869299193969549462),(1283,1148524020402397338),(1284,72544035543945052127821877),(1285,16926990801121394355781640),(1286,122060287959190),(1288,1121523864994226360),(1289,1121523865665331393),(1290,1153061708514517182),(1292,1153058409308233897),(1294,1121500773102297238),(1295,1153058409375260825),(1296,544996034964029478),(1297,869297544769233046),(1298,77682892619015061048082582),(1299,9371950397727291392174),(1301,4464404833902378024992),(1303,8523395679932774949014),(1304,1153058409979510985),(1305,53174170599556394358265782150764093481),(1306,3416421),(1307,1013430327178879126),(1308,3416373),(1309,131957301944492),(1310,2629941),(1311,1153058408301519029),(1312,196825936937063),(1313,1153058409979633880),(1315,113262516822174),(1316,8781695141208057897161),(1317,1153061707843354831),(1318,1153061708111864023),(1319,1148521271623344282),(1320,8781695141208057634985),(1321,1612358493171146790),(1322,1612358493171146822),(1323,1148524020133961878),(1324,1121523864993865881),(1325,544992184458739750),(1326,1121523865061089461),(1328,3579091735398232530973),(1329,140754200231993),(1330,15772303538),(1331,71032693937112161206100140),(1332,2941257),(1333,869297544769216676),(1334,58337681405931764070031520),(1336,1612349146651091017),(1337,34156250045203587925491742),(1338,8191345281054136459435),(1339,3383639),(1340,68010047216050380687458440),(1341,1148554810352296158),(1342,594281344819634416248291901576),(1343,544987237797380152),(1344,77380440014875341092094105),(1346,66526628192324),(1347,12986944727639021772832),(1348,8191327264457946112150),(1349,8302007728900203421846),(1350,66526158290964),(1351,842274297536159913),(1352,206716306726965),(1353,1153061707239137463),(1354,2080827),(1355,77380144830941916288123055),(1356,72846340961487381033566376),(1357,9408708772937214533798),(1358,70126220762173494508462216),(1360,1540287703718486089),(1361,8121057348),(1362,195720318197833),(1363,1531274456545533977),(1364,206716306628633),(1365,8892402627248079167657),(1366,1603343596932210761),(1367,762641793444602143909542846500),(1368,812122821726079749789688602649),(1369,91817341993063),(1370,1058466323250995381),(1371,96717644530285399425548319),(1372,1612420065150943270),(1373,11437373174605322559519),(1375,11806208971939237896224),(1376,188573156950054),(1377,195720653922372),(1378,195720251088973),(1379,1612345296145539113),(1380,959382179283705925),(1382,77378373745326066475860128),(1383,13577312604388260913200),(1384,13577312605488510935113),(1385,1121499673590669476),(1386,8121057316),(1387,1153058409375244457),(1388,544758000333977082968960106549),(1390,8707921672961711882405),(1392,196828622020711),(1393,12986944727088997507152),(1394,106389641527147773230243913),(1395,13577312605488510672937),(1396,227055460081686),(1397,1540282755446136857),(1398,544986138151419924),(1399,544988887333396502),(1400,12986944728738600329241),(1401,1387139475112796180),(1402,140201558548671),(1403,89464679908407982143356936),(1404,1044959922079998088),(1405,1080994217731006676),(1407,1612349146650828835),(1408,12986944728738600034325),(1409,1071986469458731210),(1411,12987016787982040137801),(1412,1612349146650828841),(1413,70124486763723117825433736),(1414,1121523864994128056),(1415,9187518998432739565704),(1416,23892697156),(1417,1153058408234393753),(1418,195720317935657),(1419,126038486647647107098779684),(1420,5030565002197725974164590453653668),(1421,140754602672239),(1422,140754603065407),(1423,1612350796187099206),(1424,74962256302719313584382120),(1425,6936804533563573993620),(1426,76775977105069128902443191),(1427,65289853400927223680278664),(1428,855787295844245658),(1430,124259512524978),(1432,1603343596931948585),(1433,23892369516),(1434,206716306645017),(1435,495452590168531017),(1436,77077839544019371282784442),(1437,129207314636983),(1439,4685909891719199383577),(1440,72846340749794557503545480),(1441,96718234826095758131191840),(1442,886399224230803540471412350999),(1443,1396220891603853334),(1444,12101573072443377524806),(1447,1153061708111864030),(1448,130857454854342),(1449,8302012232498152718487),(1450,1121528812863496373),(1451,1148554808674230456),(1452,124258908332215),(1453,855786745819873430),(1454,13577312604387119996969),(1455,195720653414436),(1456,34155954870292205582065737),(1457,77078171666487937311948987),(1458,7121258459103539544200),(1459,495455339551440964),(1462,9445881501855595847854),(1463,1153061706769293471),(1464,1121517267924459668),(1465,1153061707239055519),(1466,1153058409979502793),(1468,1153061708514156719),(1469,128655344173108),(1471,11437274092115052650534),(1473,633898146676441619514552549552),(1475,1148554810352271576),(1476,12988048112296238112800),(1477,4464575988282216226838),(1479,207264250781718),(1480,1540300898059345942),(1482,1121520016971964612),(1484,123156108107928),(1485,7969898738139854856261),(1486,1121514518205628585),(1487,1148548761561784510),(1488,999917878962102451),(1489,1121515067961442473),(1490,855787295844245674),(1491,4746633559433165664957452936118431),(1493,574473698252265859756737241224),(1494,1396207697464320022),(1495,66526762426390),(1496,140202632265839),(1497,8892389109850852253851),(1499,60755311598650549368701076),(1502,1153058407294771353),(1503,103366958029716177568587815),(1505,1396146674501820463),(1506,8302021240249378291910),(1507,28412966809694825110355993),(1509,9445818464106941358256),(1511,1153061707440644286),(1513,132507057873052),(1514,9408825884121323061434),(1515,9445602264933326889115),(1516,65289410679062857581273236),(1519,58337681405931763935813792),(1522,9445818460807802511536),(1523,65289632134584929007206536),(1524,65289410679062857581273238),(1528,122609909285015),(1531,12080996517),(1532,13208377722364716834889),(1533,7969952820925856006280),(1534,1544765462204956694),(1535,3468379729814993813526),(1536,122609909039255),(1537,15772328114),(1543,1017936125426786500),(1544,8892402627248079315142),(1546,1058470172212977850),(1547,8892402629447102578844),(1548,7527140876319328641172),(1549,12617996332615760011289),(1550,7859182271295569412253),(1551,34155733437280435375947804),(1552,8560293671679284551816),(1553,140202699579566),(1554,972895731106488470),(1555,972895731307430036),(1556,1085496716369977517),(1557,1153058408100274329),(1559,1153058409308496073),(1560,1153058409375260853),(1562,1022421581367271574),(1563,96718234826099056934559785),(1565,96718234970215894344867865),(1566,2679109),(1567,96718530190178667869995049),(1568,12986944728738533318729),(1569,11363487115820214427668),(1570,70730646913609996748922936),(1572,126038486647647107098779689),(1573,1153058409375523029),(1574,1693459025088544889),(1575,1121518367436087319),(1576,11363739317399145783337),(1577,1769967986112372780),(1578,1153058408234492057),(1579,1085496718383702214),(1580,1657386792662081613),(1581,12101424440460393652249),(1582,11363577191111296720925),(1583,3568251274284779609753291598113765404778528796),(1584,96717644530287048760139807),(1586,1153058409308414153),(1587,71334925378498971968291012),(1588,1121523865665069209),(1589,129207314710599),(1590,1878129153154965701),(1593,1540282755445858323),(1595,98966449619093),(1597,1585320401457225760),(1598,23576414872910430543773720),(1599,990912328639266975),(1601,13577312605488443662409),(1602,12987016787982039982109),(1603,96718751479049958145302553),(1604,118789506000003337109807148),(1605,1531277205324603421),(1606,61151749710963539121665049607547813957),(1607,1612415118959583302),(1609,1144037464950333535),(1611,13577312605488510509093),(1613,145690391314460),(1615,1612349146650714147),(1616,96718234970215894479085593),(1618,1121528813870317752),(1620,33852911673072115048087580),(1621,213310087823369),(1622,869297544702107805),(1624,123710025162926),(1625,1080995317913796767),(1626,12654718653737749102600),(1627,1121520016569147545),(1628,7010609527555859275949),(1629,693314129741782627919196233784),(1630,633898145421887363423929630876),(1631,8892389116999288766630),(1632,25234964536),(1633,70125667436420724566597785),(1635,11363464596172608577555),(1636,9187518980837935972488),(1637,1396146674501804054),(1638,28714792440736857998065692),(1639,100065961246871),(1640,1148544913002586302),(1643,1148521271623344298),(1644,72544330885527008173482188),(1645,1058466873409683610),(1646,71032693923599713257816216),(1647,117579473290164895983525910),(1648,3023205),(1649,2292152470063406320353910269919260),(1650,855786745484386458),(1651,8302034752696990933178),(1652,12544222869319833788441),(1653,31133049908326391303356434),(1656,7859182273494592667801),(1657,195720653479981),(1658,1008928924963709084),(1659,1148554808674230453),(1661,1153061708111863998),(1662,1535780805556273184),(1663,29319919527918514207105049),(1664,554662426678488025538321612936),(1666,89464679908407982143356964),(1667,1153058408301404313),(1669,1004406083547381919),(1671,11437553318590484504614),(1673,869295345141883030),(1675,911217564834510601242796285999),(1676,8191322758109136625814),(1677,186922681475101),(1678,102770500966292360578662429),(1679,186922681638989),(1680,8117526774615043907737),(1681,7121298999197572677802),(1682,544996034964021289),(1683,140202833617055),(1684,8634062626977201168556),(1685,1540282755446136863),(1689,990912328840544404),(1690,66526292525078),(1693,70126183868684796863742088),(1694,12618009845614806229017),(1695,1121523315305283753),(1696,75263528436841002149552264),(1698,9372022455321329320094),(1700,8707921675162345603239),(1701,6936804533563641110676),(1702,8670825501388973662362),(1703,11806767423241572450336),(1704,9408924972110828609702),(1705,77682892866741631346016448),(1706,77078171625947843949756606),(1707,15975263202939601338387),(1708,8781695141206178521257),(1709,9408686257138100986026),(1710,13577312605487772540976),(1711,111225344864155832655814697),(1712,1121528813870391512),(1714,70427529906895064424325273),(1715,1148550412104114359),(1716,11363464596172608692259),(1719,1148548761762881719),(1720,1013430327111508121),(1722,1148547112294277310),(1723,8707921672963121438927),(1724,1148554809747972280),(1725,8892393622247847977167),(1726,1540284404982276118),(1727,1148554809278374072),(1729,140754602934335),(1730,8080646800015889784982),(1731,1540284404982276166),(1732,12618036870511374032969),(1734,1062978720179380399),(1736,7896039730096213573783),(1738,342296114151784466),(1739,13134568211025150312466),(1741,631421964255699459319807991995),(1742,1148547113099509926),(1743,1008927823371681944),(1744,9445602264932790018197),(1745,1612349146650828847),(1746,1080969476370210990),(1747,64382716206256697879199880),(1748,27985281092),(1749,8006846305223574782101),(1750,995399983804268701),(1751,129206911951029),(1752,34155032438498081972142108),(1754,8855491124149307170868),(1755,103915929665685),(1756,12986944728738130567197),(1757,11437274093764252966950),(1759,72846082657525255842046112),(1760,1062978719843983530),(1761,8744806156658789417129),(1762,11437846119095172792358),(1763,122607761555607),(1764,1148554809680863401),(1765,9445881515050809278647),(1766,1153061707843117231),(1768,1153061706769375391),(1770,1085494518957334697),(1771,77380144799411771832705225),(1772,14631051419),(1773,7859159754946901352601),(1774,15906611389),(1775,1121517267924459716),(1777,8744675526429528965284),(1778,112162871140533),(1779,8486331036855090610326),(1780,1121523865061089433),(1781,1153058409375260841),(1782,1153058409979240617),(1783,999917329072120009),(1784,1044953874766045320),(1785,8117540287063797440665),(1786,534854781291855223646099546248),(1788,574473698178451860764287598728),(1789,8375691108658105884822),(1790,8597038522895112151190),(1791,11476992165),(1792,66528037658660),(1793,7221151909699457096928905128017938),(1794,129207516233947),(1796,8191322759759008047254),(1797,8855473088860211445887),(1798,1747458785142210588),(1799,206716306726953),(1800,1121500773102297254),(1801,66526628192333),(1802,9187564043225441697945),(1803,34155733495842075348115481),(1804,124258908299445),(1805,8191340772508049031324),(1806,195720317820963),(1807,1153061708312879291),(1808,1148550412104114363),(1809,1148550411902787771),(1810,124258908332213),(1812,7859218298442515480729),(1813,229254349103172),(1814,1148554808472903833),(1815,11437553318590417379366),(1817,1148520721666203814),(1818,89463204168877687332700185),(1819,124259244089522),(1821,11363487116369903132708),(1822,2793753),(1824,1540370724899528726),(1825,102266125508775),(1826,8781708647608557986005),(1827,195720250826797),(1828,131405465313438),(1829,70125113998057619821199513),(1832,1523819),(1833,8855513644349823500479),(1834,1785915),(1835,1153061708111552687),(1836,1153061708111790287),(1837,1153061708111732943),(1838,1153061708111470767),(1839,75264118629071318339141782),(1840,864795044384964757),(1842,8265141264549907415237),(1843,1008927826794651804),(1844,14462756321575989264414),(1845,123160135106733),(1846,8191340772507713487006),(1847,837761893560393765),(1850,8781695141208057634991),(1852,9187491980683735875782),(1853,435580206971835992657732743745641375957020),(1855,1153061708514443471),(1856,72846082666532455566549145),(1857,88255385108873683681992741),(1858,8191322759759008489673),(1859,8670960626972329803962),(1860,1148548761762848943),(1861,1148544913472209071),(1862,1072174854119205253919906480150),(1864,113813077983403),(1866,932350688801276086),(1867,8855473100950074122326),(1868,767559398163400248207056814135),(1869,767559398163400248207056789559),(1870,8855274891438910292004),(1871,56221249263085057997226039),(1872,1785983),(1873,2080986),(1876,67103316034430050258829470),(1878,1067454278904684692),(1880,633902376736029476273035395222),(1881,8744603467186022228116),(1882,12685050021),(1883,65289853400927223747420313),(1884,968391031027835033),(1885,121510733455532),(1886,9408879922918737649830),(1887,1085494517682479270),(1888,1603450795893104685),(1889,633902377990628777708062752974),(1890,9150593986731289845845),(1891,72544330885527008307798218),(1892,112163139592379),(1894,9408852888124015198361),(1896,1148554810352115913),(1897,864791194214801465),(1898,1121513418693992617),(1899,1121518367436087494),(1900,136901614297225),(1901,19647332235249631598346276),(1903,12544200348022088310821),(1904,1121526613773295805),(1905,7527140876319328665753),(1906,999919528296767674),(1907,1080961228892078247),(1908,206716306645045),(1909,122060220711062),(1910,1148536115768443030),(1911,65289373785574160406356118),(1912,41210611658986027296301700240565780628),(1913,77078171666487937311948992),(1915,140203773452446),(1916,9408879910273146044591),(1917,1080961229026295973),(1918,855784546662473897),(1919,1148547112495603902),(1921,77078171666480240596091070),(1922,1040435979809628329),(1923,1486237360290619461),(1924,633898146676441610717519790248),(1925,131407411994782),(1926,130857387475110),(1927,113262651236535),(1928,16040845503),(1929,9445818463005819003055),(1930,918840439406518426),(1931,1071983720075550886),(1932,179775251775516),(1934,1148536114157699222),(1935,7969952822025031942296),(1936,1148531167496429742),(1938,213858568675346),(1939,7010587004609718722710),(1940,1013430327111753926),(1941,999919528296767695),(1942,4169459615445604016169),(1943,1148548761964175519),(1944,8560226110537645736072),(1945,105015575642279),(1946,855786745685713044),(1947,1148547113099706558),(1948,70126036411838444030443656),(1950,990912328840552602),(1951,24093073464),(1952,10920765254751643549704),(1953,117659959255191),(1955,842270998262964375),(1958,1917055),(1959,2081002),(1961,7896062248094149238953),(1962,8855473093253559672903),(1963,139654083764327),(1964,139653010866271),(1966,71938096854073946102120617),(1967,77378373745328265700458671),(1969,195729177788484),(1971,2080954),(1973,990912328102305951),(1974,1917114),(1976,1523839),(1977,67103463608383188885553308),(1978,1693459025222631545),(1979,16108044397),(1980,4464621031424040296501),(1981,76775977105064730318864568),(1982,636378257294296660728056635579),(1983,112712828297402),(1989,103371791689222865969561694),(1992,999920078253867205),(1993,75263712913305982071062686),(1994,824258248953856148),(1995,1148554809949610209),(1997,918837140468826260),(1999,77379554490089513524912281),(2001,1148554810352017561),(2003,1144028117624897718),(2005,13577884607725190365292),(2006,120410147766430),(2007,1153061707239121071),(2012,123709890977964),(2013,7010587002960048496790),(2016,11437945196087818256446),(2017,77380661281220939132428446),(2018,1071985919098839210),(2019,17047544035),(2020,8707921672961711890605),(2021,1148550411030585537),(2022,1148554810351870127),(2023,9445602263833815408800),(2025,12080971813),(2026,8523251546600273993878),(2028,1540357530760839262),(2029,1035945575462150238),(2030,1540331138320154711),(2031,123710025195694),(2033,6936804533563976687785),(2035,9445881505703886545070),(2039,1148547112294113455),(2040,819738703185780789),(2041,1062978719843958959),(2042,66526158290973),(2043,544982288719847449),(2044,9445881516151193452734),(2045,1657386792661942317),(2046,128657894359136),(2047,41210124826677110246101892497390469272),(2049,8670983145520625238223),(2051,846777347407683748),(2052,5030592245342030360152408197726389),(2053,990912328102043799),(2055,15680092790760046665753),(2056,9408897943914652590239),(2057,7527140876319328641188),(2058,9408897943914652590238),(2059,1013430877136019658),(2060,8117553791813754970268),(2063,51678789104298364001248999207747379241),(2064,1148547112294269115),(2065,8523251547150365376687),(2067,8117553798411898257559),(2069,122610245099694),(2071,959372836052836505),(2072,98967321780332),(2074,1040455773703495846),(2076,136902687924377),(2077,4685968447312595968073),(2079,9408897943914652590254),(2082,1040455772025512107),(2084,77077323030681707787894974),(2089,1148550412171329694),(2090,1013430326977437892),(2094,66196547842207636906147996),(2095,1612420623698288710),(2097,999920078253678764),(2100,628946084214071732561583497412),(2101,117661166788679),(2104,140202498285775),(2105,1148531167496462510),(2108,8744612478234171687085),(2110,100067638714425),(2113,8080633281519486935193),(2114,8302021239698682855574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1846902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d8a0c5c3d11e51 0x12e62b584ab8262 0x21244b2825f1165 0x5541bf82730d62) (w 0x131c2e9805501f2 0x3b2444183d1038a 0x260c1a880c10e26 0x3aec295893b0466)) (q (w 0x12e433585b1087e 0x121c2d582fd05c2 0x62c061856b0262 0x1e2a061cf6d00a2) (w 0xb41e984bd099e 0x121c2d582fd1336 0x30c02886570ad6 0x266c01640c39eda))) (q (q (w 0x16bc2b585ab019e 0x15ac79b82530cc2 0x256a028c0c300a2 0x249a061c8490c62) (w 0x24bc48e893507fe 0x3ddc4af88e91212 0x1442b5855b019f 0xbc456c418b8262)) (q (w 0x9bc4d188b285c3 0x256c52d864302aa 0x2e2c1a7828d1092 0xb445186ad076e) (w 0x242c475893111b2 0x75434d42fd9252 0xbf21ffc21f033e 0x128c27b808f013e)))) (q (q (q (w 0x15c42b785371a66 0x4c4243900900a2 0x41e2047c55b0ad6 0x2e0c34d86e90aa2) (w 0x2c4434d409f842a 0x11fc011898b042a 0x212c51a90530756 0x15c42b789410d62)) (q (w 0x14409880d30ab6 0x8a17ec39d0316 0x1b941d5847f013e 0xbf4118854f005a) (w 0x34c2ad85710ade 0x2fc0c580510262 0x8bc1c786a8813f 0x23c79e8487013e))) (q (q (w 0x23c38081e6811f 0x23e0c585710ade 0x197c380821b1705 0x4c4047893a813f) (w 0x1174356408f9eda 0x15ac29b898b03b6 0x23c75d81b50a2a 0x27c016408f8ab6)) (q (w 0x156c2b78571011e 0x62c028813101a6 0x36c2047c1311276 0x16241f786350222) (w 0x1c9c64281b30d06 0x245c49284670c2a 0x212c51a88e31246 0x214442988111086))))) (q (q (q (q (w 0xd3c378409f8d5a 0x1c4c76186ec8317 0xac04780510262 0x197c1a786f683cf) (w 0x79c0478f6d05fb 0x10fe028895e83cf 0x117604781e70dea 0x3db4118836d19ad)) (q (w 0x1bc46678e4903ee 0x18fc26384cf173e 0x9c0f3834508ba 0x142c1c8850d0056) (w 0x14320f3c487011e 0x142c0f3845d8606 0x231a0f3c487011e 0xb8646c88a305c2))) (q (q (w 0x12e64858a7111d5 0x1bc20f3c1e71ed9 0x1eb449844bf8e02 0x13de494890b11d6) (w 0xb4a2a8c9411889 0x35bc672865f0cba 0x37e458c458f8462 0x69c0e381c50026)) (q (w 0x379479a82e50096 0x23c2c78551045e 0x168e028813101a6 0x4a2a8c0510aa1) (w 0x3f8c0a68199056e 0x296c4448155043e 0x22cc1db8281158e 0x24a448588eb11b2)))) (q (q (q (w 0x376a15bc851133a 0xadc3588f7504e6 0xd342a88de5045e 0x14421f80d30b46) (w 0x4c40f3852b1d76 0x10fe19e84be856f 0x14404782b712be 0x5340cf42b79eda)) (q (w 0x133c338419f843e 0x26ec7e18451098e 0x8a4378834d1ca6 0x4c4243871316c6) (w 0x3ffc04b81968453 0x55444484c7097a 0x17042e18b090762 0x2e7c378862f0d1a))) (q (q (w 0x1444948131090e 0x38247ff40979166 0x56410f815500aa 0x25c18c88931b76) (w 0x236409880d3090e 0x25e45980511146 0xf6466f80f30aa9 0x200c2fc85c1076a)) (q (w 0xbec1cf87390e6e 0x4e471d85bb15aa 0x1b6427d88b3012e 0x28e451a84af036a) (w 0x2594428899d1096 0x1acc42988111092 0xa3447580511252 0x163a04bc8d91146)))))) (q (q (q (q (q (w 0x25c49840f3869a 0x8a40798515123e 0x79c75d8051056e 0x6ca04bcf6d011e) (w 0x23ac498893708ce 0x10fc5cf862f123e 0x25c15b808f067a 0xed4077894a843f)) (q (w 0x25dc2c5873903ba 0x1c9c6418d5d163e 0x24da077c4670c62 0x204417b80ef1f96) (w 0x214c51c8843133a 0x2aa4149884b10a2 0x24c445188c710ea 0x133c494891f11d6))) (q (q (w 0x14404b821f1dca 0x3aec0da8515011e 0xb2a04bc2b703ce 0x127c7cd824f029a) (w 0x3cc1c78eb90982 0x23c02881310452 0x79c2958de51d76 0xadc04b822f1c6e)) (q (w 0x19bc24f8f2a81df 0xcf421f8b9f1e6a 0x8bc6f2879d01de 0x14ac75d808f00a2) (w 0x3db404b82b703ce 0x3be098893a812f 0x35bc27b4097812e 0x21444ce8a710c5e)))) (q (q (q (w 0x24a4475890b0d5a 0x24ec7b6808f00a2 0x1bd418141b58262 0xe4479481b483cf) (w 0x121c04b85250a16 0x14dc7ed408f811e 0x24ec028856b012f 0x19a477941b58262)) (q (w 0x87e09881b5011e 0x19a410f83450ded 0x12aa10fc1b5011e 0x199c81f4229836a) (w 0x8a610f808f0452 0x4c438982530de1 0xade11481b5011e 0x121c068c40d01a1))) (q (q (w 0x1bda165c1b5011e 0x6d410f802d068e 0xb2e11482cb056e 0x12e2181c0511251) (w 0xc0c3568851133a 0x2342165c2cb0c5e 0x1f5c1d88179033a 0x1ab4206885117aa)) (q (w 0xd1c1ba8373005a 0x4c41968b9f0dda 0xadc029821f011e 0x6d477284cf0026) (w 0x14e16580510452 0x77439b83b50e85 0x35745108c590b82 0xbdc0eec4671ff6))))) (q (q (q (q (w 0x24dc46388750526 0x3a4451891f11d6 0x143463b8d328527 0x267414942b7890e) (w 0x212c4288a391086 0x199c01689290d5a 0x3b9426780530c5e 0x23c02882290596)) (q (w 0x23a029c21f036a 0x34401642939b5e 0xbde04781b5090e 0x2d945cf85f31111) (w 0x162c08c88d915ea 0x145475d88b302f2 0xbdc0148e050526 0x247c475893708ce))) (q (q (w 0x3b94267801310ea 0x204404781b500a2 0x1ab44288853133a 0x14c11482cb0606) (w 0x26ac37b4051843e 0x23c0da86510942 0x6d412986f680a7 0x144029808f0ca2)) (q (w 0x23c0da862080a3 0x146098893b00a2 0x25dc33e81b91d05 0x7cc0d840538c62) (w 0xf142d885d70736 0x1bbc38984870752 0x23e1a780510262 0x121c2518dab1a65)))) (q (q (q (w 0xd3c38986ee8363 0x417210fc131036b 0x1441d68021003e 0x17ec7ee8e968453) (w 0xa4c43889048527 0xff40d0882f14ee 0x3c54441884b1092 0x139405f86ad0a22)) (q (w 0x14dc24384a30362 0xea47bb834f0ad6 0x87c047822900a2 0x3ac4769829a811f) (w 0x1ab4429875d0e26 0x24a431881b2843f 0xa4e4988229926e 0x255c284843508b6))) (q (q (w 0x30040198357043e 0x15c42b783ad1a66 0x34841178627069e 0x4c42b5848700a2) (w 0xb940d38d288597 0x23c11782cb1bca 0xfd2047c98b069e 0x3db2165c5ef0022)) (q (w 0x3c94451408f811e 0x3c2f742f792ba 0xe6a181c3f107e6 0x178c30c439f878a) (w 0x106c20a8582876b 0xd3c11f86ee87b3 0x16c41cf423f8262 0x23c11f8f6c882b))))))) (q (q (q (q (q (q (w 0x31dc34e408f9316 0x121c2518d3309ca 0x7dc02886eb047f 0x10f4783441b811e) (w 0xea420d8f6c886b 0x1704494441b80a2 0xec4250c99d087b 0x2504357839b10a2)) (q (w 0xc8431988830d4a 0x1404281852b090e 0x18bc20d83a91eda 0x19b40fb80510dd6) (w 0x1b6c10f441b811e 0xcc6008f6d045e 0x7c4375856f1a66 0x1b942b885872106))) (q (q (w 0x15ac0988051011e 0x8bc19041f18836 0x1bac0f88f6d043f 0x1441d4841b011e) (w 0x18ca047c0ef1316 0x213446c40ef869a 0x1441c681b083e3 0x23c28680bf0a16)) (q (w 0x16ac016441b890e 0x2740e2837e8957 0x2fec4418ec9023e 0x260c28987130722) (w 0x120425583510182 0x4c42438b630cd6 0x144272852b1d76 0x24a44cf905e813b)))) (q (q (q (w 0x21444ce8f772062 0x139401584810d5a 0x274028841b0a56 0x2d8a240c08f0836) (w 0x12ae098808f0cde 0x2d8c22a844b0605 0x14404784e50956 0x12a404e84810262)) (q (w 0x23c028848709ca 0x6842fd409d8836 0x144c417888307fa 0xd44060884b0256) (w 0x121c498802d0d5a 0x18bc2d58f770a56 0x4c420d8b630cd6 0xd402e412b811e))) (q (q (w 0x1f2c17b87430776 0x1d7482f83a50f8e 0x117c232899d14ee 0x2144424885302ca) (w 0x2aa451081e3134e 0x24a445986311fe2 0x24dc48f88a310ea 0xf5c2488f771262)) (q (w 0x17604e812b00a2 0x1e741388dfb02e9 0x1c4c2658ec900ea 0x1bc465986a90d0e) (w 0x1741968231069a 0x4c4243809d0256 0x106c295808f00a2 0x228c7bc88b280bb))))) (q (q (q (q (w 0x2a8a04ec931126e 0x3ddc02e812b873a 0xd440608ce480bb 0x4c402e893a85ef) (w 0x8bc243835680bb 0x3eb453a8d5a8607 0x14340609063060e 0x17411784870a16)) (q (w 0xd3c65c441b811e 0x401c1398cba8903 0x53454790131f36 0x214c225875d0596) (w 0x254c1ca86ad16c6 0x420c243802d1d0a 0x4c4047830300a2 0xc1c24082f70a56))) (q (q (w 0x174117841b1d76 0x23e1d4805080bb 0x176098893b00ba 0xade2438521056d) (w 0x2c2181c2bd17d1 0x1747b640b19966 0xc1e028905500bb 0xc1a20dc00f02e5)) (q (w 0x14942ad850b071a 0x405402ec48700ba 0x172183c5710ade 0x3c9a183c3071d0e) (w 0x7c282449186a6 0x250c4a088a0803f 0x262c3348e448957 0x142183c30700ba)))) (q (q (q (w 0x381402e42b7856e 0xb240cb44b9860e 0x1ab42508850899f 0x201475d44a19276) (w 0x141625c805d09ef 0x14143178c6b0941 0x17418381310906 0x9c2c943078972)) (q (w 0x12866ee8eb28907 0xc1a230c461118d 0x17602e808d011e 0x236429875d0535) (w 0x2184047c93b1eea 0x304416480d3032e 0x1bbc0f581f30e02 0x4c41a7823f149e))) (q (q (w 0x128c272805d0cbe 0x121c699803300a2 0x86610c8f5c847f 0x368214dc2e11275) (w 0xa6c380821b068a 0xe641c88153047e 0x746db80d70a22 0x128c0d88d3309ca)) (q (w 0x15ac0288131090e 0x296c49441b180ba 0x3c7c05582731276 0xec434d83e507ce) (w 0xe6c6ee815501a6 0xba40ff86a5082a 0x3bc0d3832117e2 0x1440988487069e)))))) (q (q (q (q (q (w 0x1404281865f0ad6 0x1740d88ebb042a 0xaac0078b408157 0x33d40558f6c81df) (w 0x197c4df81b10a5a 0x1441d4898b00ba 0x3dd4769808c8157 0x7cc172408d9276)) (q (w 0x23413582710492 0x3db4019834f045e 0x420c2b58c010262 0x2360558d3300a2) (w 0xd141c382490709 0x34cc04687010436 0x144841812d00ba 0x23605585870ae2))) (q (q (w 0x247a0d8c34f043d 0x7c6462887503e2 0x1c041a2830b0709 0x3aec10a81b103e2) (w 0x14dc02e808d0a2a 0x144841812d0262 0x262c05585870ae2 0x34a046c0510752)) (q (w 0x3c0cc40ab8bb6 0x7c604682b68363 0x85602e808d05f9 0x21d210fc4e51985) (w 0x3dd4424896508c2 0x1cc4f0823f9276 0x3a2437a830f043e 0x121c10a8e6d0722)))) (q (q (q (w 0x2ac32f8027011a 0x856098805100ba 0x87e02884cb0981 0x1174285423f847e) (w 0x27144944249890e 0x1ec053429b9146 0xa6c74282c70066 0xfc400783b10792)) (q (w 0x4bc016847307f6 0xd4437b429b89ca 0x14b4243829a856f 0x8541248ebb01e6) (w 0x17402881310156 0x1a2c1f84249811a 0xadc28986f10722 0x139412480c106a2))) (q (q (w 0x14402e80ab090e 0x1162124c08d0262 0x11cc1ff83e91f5a 0x441e083f48537) (w 0xb8414d8f1e85c3 0x2ac243802d08e6 0x85415b82c91d76 0x7c475d80f30492)) (q (w 0x4c4028805d011a 0x1974132802c8537 0x3aec079821f0536 0x17412481f10a5a) (w 0x17421f8215011a 0x144a0f8cf6d011a 0x1c0437642158722 0x1441d481f08493))))) (q (q (q (q (w 0x9960078da683e3 0x143406089a90ded 0x9cc047429b890e 0x3794047c0111fc6) (w 0x100422683f50046 0x174055829b08e6 0x161c690850b0262 0xcc24380510ece)) (q (w 0x35bc0f8822f1a66 0x3db214dcf6d011a 0xa6c32f865d05a6 0x121c046850d00ba) (w 0xa6e243808d1f22 0xcc24f808f07f5 0x12840e6869a811f 0xb4239808f1f36))) (q (q (w 0x19741178de50902 0xbdc240821f005a 0x2ac1178de501e6 0x3aec046813100ba) (w 0x7c4841829b0a56 0x23411f408f80a2 0x23c02881f12106 0x121c70d40f38262)) (q (w 0x1bdc1aa802d0a5a 0x5347ca421f9d12 0xfc41fa849f0022 0xd54378868b072a) (w 0x87c32f865d005a 0x2ac24380f31c32 0x3aec046813100ba 0x1440f890830536)))) (q (q (q (w 0x23e02883a9011e 0x32f2079c1e700b9 0x3cc4278403061a 0x121c285850d1732) (w 0x1440f890830b0e 0x23402e808f0e02 0xbdc6cf8384811b 0x3db4185822f067a)) (q (w 0x420c0468ebb0442 0x23c38081f100a2 0x23602883a900ba 0x23e0aa82731441) (w 0x3a1c02e86930119 0x30a44c540f3811a 0x2340798ebb0a02 0x3ce02883a900ba))) (q (q (w 0xac79b85af08e9 0x38140464131804e 0x23432884f701e6 0x1bfc6eb408d80ba) (w 0x14402e808d0ab6 0x17647088f280a3 0x23e446e8bf911e9 0x10d42db408d91de)) (q (w 0x19b406740f38bf6 0x33e7b6856b036a 0x246444c8b311109 0x2cc41da888083cf) (w 0x212c51a88f7112a 0xec42ea41f18d5a 0x79c2f1816d0966 0x29dc4258a351202)))))))) (q (q (q (q (q (q (q (w 0x124c4e941e79092 0x356210fc14715e6 0x19b40da42218bc6 0x38043698e6e836b) (w 0xec42598240847f 0x8fc2f1816d0baa 0x8fe356884914ee 0x1cdc4e4803d0e29)) (q (w 0xbc40a08149121a 0x23045578c8b051a 0x28e44f6823f11a6 0x79c5bd86ad1096) (w 0x14dc356866d03e2 0x7c636988c283cf 0x15ac0f3823f925a 0x23140da80cf00a2))) (q (q (w 0x50438741e7836a 0x2c5470089a70c62 0x232c47a828d0c2a 0x3ca14dc8f311de) (w 0xc4424d81a50c6a 0x25bc39b80630ed2 0x12d436f891f1916 0x29dc41789ed0966)) (q (w 0x391c56182cd1092 0x212c51a8615158a 0xade70081410d5a 0x117c39b87cb0775) (w 0x233458f81b31b72 0xadc48189011d2e 0x212c51a8e47158a 0x214c4088851133a)))) (q (q (q (w 0x212c51a829b0d5a 0x2594428899d1086 0x1b5a15bc6ad1092 0x24646458cf3121a) (w 0x28d436c82b711ee 0xb34356884b13da 0x1cdc0318714856f 0x12d41058db11c3a)) (q (w 0x31644ad8db90772 0x226c44b81d30b86 0x22646da82611122 0x28d415b8895113a) (w 0x21444ce88431096 0x214c408884914ee 0x2aec45741d38d5a 0x21cc3a188871f76))) (q (q (w 0x43c02a8737043e 0x27441468e47024e 0x10c4645890d096a 0x24b446a889f124a) (w 0x74c47c891b120e 0x27b451a81db069e 0x21444ce884b1472 0x20444248a7712ca)) (q (w 0x25da093c6ad10a6 0x22fc3bb806502ce 0x322c3698c5312de 0x29dc25a8edf1ffa) (w 0xa3462141d38282 0x74c45d88cd0dbe 0x38045618b311c8e 0x28e44f68a351092))))) (q (q (q (q (w 0x1ab4428899d1096 0x210c4258a350536 0x21244b28851133a 0x19244e441d38d5a) (w 0x2abc645828d05e2 0x23dc48c88d31182 0x28e44f68a3503a6 0x8fc5bd86ad1096)) (q (w 0x22ca093c1db024e 0x49a091c7130246 0xf5c028853709f6 0x33e2b581e7019e) (w 0x1f7c3c681a501e5 0x2b14000801b0e7e 0x28d44178e031c8e 0x24d430a89270c62))) (q (q (w 0x268c5ad88b08003 0x12d44bb805502aa 0x20a41dc87f5104a 0x13ec41480010c62) (w 0x15ac4848a6103b6 0x18c402888fb0a6e 0xd3c1668935124e 0x247445088d70012)) (q (w 0x15ac0f380cf125e 0x82c3ff400180a2 0x1c9c6428acf0a46 0x96c70e8002819f) (w 0xe140831b00ca 0xc454822d1fa9 0xd4c45440f380aa 0x1f245c7800301e6)))) (q (q (q (w 0x2b0c1ec80cf074a 0x210c4258a350c2a 0x2044424896510a2 0x232c45c86ad10a6) (w 0x15ac27d88f311de 0x22f2001c0510a6e 0x18c60f40cf8da6 0x21f46ca8b5d028a)) (q (w 0x2ab456288b70442 0x1b4c0ed8e9d0c2a 0x28d433680cf1b72 0x214c40888511086) (w 0x12d425983b11096 0x14dc356884914ee 0xe00081b50006 0x6d400186d31169))) (q (q (w 0x7c40da856b0482 0x2312001c931036a 0x25b2001c003036a 0x19f470e89a30416) (w 0x1854318897715ce 0x36e456289d11eaa 0x3e2c04684b3096a 0x28d402e88c9013e)) (q (w 0x21444ce88431096 0x214c408884914ee 0x82c3b940638d5a 0x2b9c33e8e1d0f92) (w 0x2b0c3188977191a 0x23e447a86151c02 0x28d447988f71196 0x21444ce88431096)))))) (q (q (q (q (q (w 0x27445a2408d8d5a 0x1544948123013f 0xc2b8856f069e 0x22fc04f88a4819f) (w 0x441fb40f38da6 0x124415085ef09ea 0x3cc116835304d6 0x28d4561839d019e)) (q (w 0x76c0318851133a 0x15425983b11096 0x29dc29b8001096a 0x1442b586ad1092) (w 0x2b52067c9370006 0x33ac30f80f3827e 0x48e03380650f22 0x17bc27a801114f9))) (q (q (w 0xd4c1358efd0542 0x243409188ad045a 0x234c4918db913a2 0x154067892d1232) (w 0x23425984b50762 0x8d40ed856f00c6 0x267442589ed0002 0x20444248a7710a2)) (q (w 0xc2b586ad10a6 0x3c62000c0510a6e 0x117c33e83bb0416 0x2c7c0d98c590c2a) (w 0x3a5c46687c51b72 0x23bc4808905120e 0x267440880011206 0x1ab442888531086)))) (q (q (q (w 0x15ac00180510a6e 0x338456740019276 0x1440528f6c8007 0x842000c00100c7) (w 0x2fc477840cf8bba 0x13c46fa812f01ba 0x73c1638987002a 0x15c424780cf061e)) (q (w 0x33e028856b0002 0x406780ab0c31 0x7cc28482ec819f 0x123c2d885d70736) (w 0x29dc25983b101bb 0x8bc29b86ad1092 0x1a3c16e81279276 0x41a78b790cbe))) (q (q (w 0x1274093412f819e 0xd3c2b8865f025e 0x242c067856f0002 0x242a067cf6d0ad6) (w 0x212453b81278966 0x15ac0678096825f 0x11ac41840979276 0x6c39c87e51296)) (q (w 0x29841dc8ac51c8e 0x24c445188d91252 0x28d404b83d703b6 0x12cc4298811123e) (w 0x23f4425884914ee 0x402885370cea 0x3bc136401b819e 0x1ac413989410a9e))))) (q (q (q (q (w 0x34c2b8801b189a 0x404b856b019e 0x1ce430d80f28037 0x194033894b19d6) (w 0x43c43a40ef8772 0x9cc1508155040e 0x124413582711112 0xee456280ef1166)) (q (w 0x2364494891f1b72 0x12d402a81db1262 0x1e0c53b88110966 0x21444248853146a) (w 0xd3c11788fd1096 0x19d429b801b0d5a 0x404b83d7019e 0x24ec2b5890b00a2))) (q (q (w 0xf9454b401b9eda 0x7bc52185d51706 0x245437c85d903f2 0x432f801b008a) (w 0x23f2000c56f00a2 0x16a449b401b80a2 0x25e498884b146a 0xb74818822f01b9)) (q (w 0xec411086271eee 0x14dc4248a770966 0xd641a280970c32 0x1ab400d80010cda) (w 0x15ac4858f6d1276 0x147c5808496812f 0x24a404f88b2819f 0x27c0aa8b5a813f)))) (q (q (q (w 0x3db402a892912ee 0x21244ce8a77096a 0x24dc49886ad10a2 0x25c00083450a6e) (w 0x19c28f8c7c81bb 0xee42c1858915d6 0x3be494891f1166 0x29dc40884b50966)) (q (w 0xd74079c84910a6 0x75c06f8314821f 0xe041c38ec9061a 0x9cc08786b081bf) (w 0x1a7c22d88fd01be 0x34c6b38bcb0d32 0x37432f87010436 0x41a281db0a6e))) (q (q (w 0x15ac485809700a2 0x1bf46e640979276 0x1440008097008a 0x25e356893a8003) (w 0x7e46ce83b1025e 0x15ac29b871319f6 0x129462b40dd8002 0x14dc09786ac821f)) (q (w 0x408783b10ad6 0x3a6a06ec0dd1276 0x43e48b88ab0772 0x31cc546839d0dc1) (w 0x4fe356884914ee 0x696139859110f5 0x23644638e9b1165 0x4bc4b2890b0772))))))) (q (q (q (q (q (q (w 0x6d649486ad1092 0x1a20e7c7131cba 0x228c0d289a518c2 0x1a602a825703b6) (w 0x243410388371b2d 0x2224138829702aa 0x17dc0348efd045a 0x4fc48f8db900aa)) (q (w 0xec41dc84b506a6 0x1e0c53b88110e5a 0x21540978a3513da 0x212c428884910a6) (w 0x6c49488c70cea 0x37400481cf036a 0x14dc2b580011fde 0x3fbc00486ad00a2))) (q (q (w 0x1442b580dd0002 0x1a646c856b1216 0xec46ce81f31f89 0x14dc4248a770966) (w 0x1ab400085af0cd2 0x4be1d8896281bb 0x24ec2b580dd1215 0x274409184b481bb)) (q (w 0x29dc2598851133a 0x119406786ad1092 0x204425984b501de 0x212442989ed14ee) (w 0x24a445986ad1096 0xd740ed80cf926e 0x9cc07986ae81df 0x1a6434f80df08b6)))) (q (q (q (w 0x1c0410d80d31796 0x76c29b891f01de 0x1a41a2835d0cd2 0x15ac02880dd0012) (w 0x242c00d80011fde 0x264c48740d38ad6 0x25c4167813a81bf 0x314406f851d05ea)) (q (w 0x228c4448c8b0522 0x15452b8d13027e 0x204425984b50762 0x214c4f68a3914ee) (w 0x231c356884b1092 0x359c1ae89371252 0x6c069891f0cd2 0x1a406e8fef0012))) (q (q (w 0x14dc00080510ad6 0x3f12004c56b1216 0x1142d7866903ea 0x1784300406980a2) (w 0xebc37040d38b5e 0x16bc2b8856f0142 0x3bba06ec051008a 0x174419582bb0d72)) (q (w 0x55402a88a3021a 0x96c12e8c3706ce 0x12cc3fe87a90e5a 0x83406c80dd0762) (w 0x22cc444831b04fa 0x24dc48588d9118e 0x19a47f7856b0a6e 0x33ec37e89150b5e))))) (q (q (q (q (w 0x14402280d300d2 0x4062069c0010012 0x201400f8ff31476 0x174435d8ef9081e) (w 0x16bc3348fef02e2 0x1140348cfb122a 0x400480d300a2 0xe4473640019316)) (q (w 0x262d885d7091e 0xbcc1b181b705a1 0x1a61dc8bbe803f 0x210c4ce89650e1d) (w 0x212479681411546 0x234700861510a2 0x23ec1ae88f30d5a 0x23d447b88f90c62))) (q (q (w 0x34e2238f30811b 0x8b41348d9104e1 0x34d44e888e481b3 0x245c45e810f0966) (w 0x29dc4b28851133a 0x52a06ec6ad1092 0x1c6c3c78c8b0ed6 0x19f40be81b9041e)) (q (w 0x380430a8ac50266 0x210c42589ed146a 0x18c44bb86ad10a2 0x37e3568851133a) (w 0x12c4032894f0b8d 0x129409840ef8a8a 0x406a85ab1eda 0x3ce2a28d2a81ab)))) (q (q (q (w 0x24da087c34f1e05 0x43c1ae893101be 0x3540ed8929123e 0x35600d80011fde) (w 0x1cdc0e181bf15a9 0x1ab442589ed1a36 0x2b147238c8881bf 0x432f86f6821f)) (q (w 0x3aa206ac0d5069e 0xc6c46741238786 0x3db2098c8bd1156 0x4241413b81aa) (w 0x35649d80d50276 0x29474581f90011 0x14406a80450cda 0xb2004c001004e))) (q (q (w 0x77c60f40d58cd6 0x18540d98e470cfa 0x4fe2a084b28277 0x1d0c38a80650881) (w 0x2343188da28297 0x19d447a88cb1152 0x19ec68f8db0811b 0x1dd402941a58cfa)) (q (w 0x252c3b586151c02 0x25dc42580f302ca 0x212453b899d13a2 0x14e35688511086) (w 0x39ea09fc3b9027d 0x242a441b38196 0x6d638980011496 0x23da0dbc6751eda)))))) (q (q (q (q (q (w 0x14c459408d811a 0x234494893100a7 0x1ab4428899d123e 0x2364858051036e) (w 0x259c1fa841b10e9 0x2ac75f83c908e6 0xc641ce83a111d6 0xbfa0dbc02d1166)) (q (w 0x1ebc5e18363046e 0x70462987211296 0x2a144e985b7151a 0x2b1421b8d1d036e) (w 0x22cc016828101e6 0x29dc4b28a350632 0x27b442a872d1092 0x2448f86ad1096))) (q (q (w 0x195c37b8351059a 0x24c446c801b0002 0x6d67b6890b036a 0x1440dbc4ed0059) (w 0x186c56a41bf8012 0x34741b18c5f0372 0x6fc32e86f70632 0x252c3a1810f01be)) (q (w 0x4fc0798ac50c8a 0x24dc000891f1262 0x267451a8929059a 0x27b442a872d10a2) (w 0x1ac44248a771096 0x6c46c88b30502 0xb9a046c1b5011a 0x242a06fc0c106a2)))) (q (q (q (w 0x6da046cf6d011a 0xd3437887130cba 0x14400480011ade 0x23649d8f6d011a) (w 0x562087c6570491 0x25744b7813b00ca 0x22cc49b8931013a 0x43c5b1862f1146)) (q (w 0x21444218a350002 0x212c4f68c8b12ca 0x1ac44248a7701e6 0x247c45988a304f6) (w 0x37c016409d9eda 0x2d8c180822f0cd6 0x37e000810f0012 0x1c740a580651995))) (q (q (w 0x3db209dc73b0e6e 0x242c046809d01be 0x3042cb409d8036 0xb47b683430462) (w 0x2404e832d0cd6 0x276000808d021e 0x24a402984bf126d 0xcf4000891f1262)) (q (w 0x144046809d11fa 0x38ca029cf6d1216 0x37e1188343054e 0x21444ce85c31251) (w 0x554317810f8d5a 0xd0c37b8cb301be 0x2740008a930e02 0x24ec7b6808d00a6))))) (q (q (q (q (w 0x1dbc004860280a7 0xb2046c00100a6 0x23604683510012 0x2d8c24785b30d09) (w 0x14c000808d0cce 0x1d8c05b801e811b 0x974032871f0276 0xa040b2825a803f)) (q (w 0x245c467813101ba 0x276356884912ca 0x1b8428a839d1509 0x3c8479b40b79c0a) (w 0x14c00081d881bb 0x27445540df811a 0x2dfc4d0825c813b 0x22cc09f80f30636))) (q (q (w 0x1ac4424896514ee 0x4c414088b28263 0x24a404e88d9118e 0x1c047fc409d9216) (w 0x52e31d8da28263 0x3a3430f8c970b71 0x252c0778bb115fe 0x3cc486814b019e)) (q (w 0x215400089371166 0x21444ce8843146a 0x231c4248a77027e 0x212c4f68929123e) (w 0x6c1ae808d0d5a 0x1b64046809d0262 0x37c000805309f6 0x37c04e8af51216)))) (q (q (q (w 0x6e04686d909f6 0x27637b8d530de1 0x14c04680cf84a6 0xec405b40df8002) (w 0x21444ce843d016f 0x1bdc31788fd0d5a 0x6c06e80df0686 0x14c02880090002)) (q (w 0x6c1298d748037 0x24ec04680530002 0x14347358ba68037 0x1446aa802d0182) (w 0x4004848b20e6 0x1c040db40538036 0x2e7c37880530cde 0x24000805120e6))) (q (q (w 0x8544f040538036 0x122c046c1050202 0x17446d867a81bf 0x212c4288a351086) (w 0x17649b8f770d5a 0x3462029c0531ed9 0x404406740ef80da 0x14c0008009005a)) (q (w 0x39ac51d888e819f 0x4c480880511c0a 0x2401680cf068e 0x2e7a004c0530002) (w 0x6a029cb391d2a 0x822067c009079a 0x10247be851308de 0x2d8c376805120e2))))))))) (q (q (q (q (q (q (q (q (w 0x122c0678009173e 0x172080c01b0002 0x3aa4080862f0cba 0x33c004802900a2) (w 0x17600d80010916 0x2fc16f8bd312e9 0x1744f48d751b36 0x176004801b00a2)) (q (w 0xb2c08781551535 0x10bc6b7862f0462 0x2fc037853509f2 0x142c28989e1097a) (w 0x114422a844b0e26 0x35bc3788cd10cba 0x122c000805d069a 0x17602880090036))) (q (q (w 0x2424580d11ed9 0x2602e80010036 0x24ea00dc82f0bf5 0x76403180098012) (w 0x240528001008a 0x15c45b9400180a2 0x4fc07987448013 0x29dc7608c8b121a)) (q (w 0x212451a89ed1472 0x17613d8ee91096 0x42ad85ab1ed9 0x11a466f87e080c7) (w 0x27441408ac5013e 0x236449b8229155a 0x267451a89311252 0x212453b896510a2)))) (q (q (q (w 0x23f445986ad1096 0x14438186ff0afa 0x24ec485800100c6 0x12d407a8c3e813f) (w 0x1cb46ab83b90b86 0x21544f3899d14ee 0x222435888511092 0x24a446c89371146)) (q (w 0x24ec02888fd1216 0x9cc02a80af1ea6 0x9c417680d905de 0x9c1188cd71c66) (w 0xd4c03187030dfe 0x3a240fd81f70c5e 0x3db4000855b013e 0x27845a984bc80c7))) (q (q (w 0x27e24580010ab6 0x236449b80c30d69 0xec449888b31252 0x9c03180c3813e) (w 0x1bfc381855b0b56 0x279435a40cf8002 0x33c7b640d18b82 0x12f426885a8819f)) (q (w 0x212c4f38a350762 0x24c449b89290d5e 0x122c2ad805111fa 0x38cc13980f58002) (w 0x7ec3178e8b0dfe 0x18c000855b1d12 0x3d2031c0cf06a6 0x35c446c88750532))))) (q (q (q (q (w 0x18c7b640cf8002 0x8542cc84bc80c7 0x122c000855b0a1a 0x18e031893a81eb) (w 0x18c000855b0315 0x3ebc5e740639eda 0x56c08e83668203 0x3af42d4410f841a)) (q (w 0x19c0aa810f1112 0x10dc12e825b132a 0xc641a88d1d005a 0x18c2ad857d0dee) (w 0x28d437f89371262 0x21244b2884b13da 0xa0435888550e5a 0x242c38188d91166))) (q (q (w 0x476028800111fa 0x17ea098cc5d0745 0x37940d08c6707fa 0x228c1178b2905da) (w 0x78c1ce845b0262 0x3047bb86271ec6 0x18bc373866b005a 0x28d451c882f023a)) (q (w 0x22cc14086b11096 0x2364031857d09f6 0x1bfc49b89310e06 0x476028800111fa) (w 0x3ddc1fe801b1095 0x21d40d0850f0f86 0xbdc76682ed1f72 0x18bc335802d0182)))) (q (q (q (w 0x156c1a68d6f0462 0x24c438188d90dfe 0xf4c04f401b8002 0x47407a80c1005a) (w 0x6e7b680630036 0x1a474c83250e99 0x27e2e183b90c8a 0x169464f861712e5)) (q (w 0x13ac04988891f56 0x36403a88a30556 0x19bc65982710896 0xd346b782311c66) (w 0x15f427d809f1166 0x279c4af80010ab6 0x212c4f6890b11fa 0x210c4248a7712ca))) (q (q (w 0x26742e1815511b2 0x18c402886ad10a2 0x394449b89311252 0x412480b40759262) (w 0xd346b7845108aa 0x42ad80b10186 0x24c06780528127 0x1d407a80b1005a)) (q (w 0x24dc00d89290c62 0x156c37f87031262 0x3db200dc0630002 0x1a5c378802d06a2) (w 0x1d2029c0010ab6 0x14c000855b06c2 0x3db4031801b106a 0x13541a68cce80a7)))))) (q (q (q (q (q (w 0x3f0c59c89e10a26 0x37c01689bb08a2 0x14c2458bcf0dda 0x18c000855b0036) (w 0x14e1a686f08037 0x24ea004c0090059 0x156c0ec401b8036 0x18e00d80012042)) (q (w 0x7c20e841f13f5 0x33ac25985530876 0x5940b1806700ca 0x1cb468e8dc504ba) (w 0x1d4c421896514ee 0x2144424885513da 0x1ab418d82811096 0x242c46c88fd118e))) (q (q (w 0x15f436c88b31252 0x28dc2cc8e04803f 0x208203ac0010ab6 0x122c000855b081e) (w 0x408427d801f00ea 0x24dc02880010e06 0x437f801b00c6 0x3cdc1a980dc80c7)) (q (w 0x24e3348e8880eb 0x23f42ad80b713cd 0x4797862f00a2 0x24c03a8929005a) (w 0x6c03180010ab6 0x123c4028a6680c7 0x1d633380010ab6 0x1bfc66c86a31cd9)))) (q (q (q (w 0x339c20686670052 0x18c000855b00ea 0x23401640638036 0x156c2458bcf0202) (w 0x397400440758002 0x395c693802c8013 0x408403a8009003e 0x144000855b169e)) (q (w 0x2600d806309f6 0x24dc32882530de5 0x6c03190210012 0x18c72c80010ab6) (w 0x24ec00d80010ab6 0x2947cb8f6c8013 0x40048051008a 0x26645896e8003))) (q (q (w 0x97200dc0011e9d 0x22fa00fc0ed01d6 0x14632086cf1d3e 0x222c49589331a49) (w 0x1b9c085405180a2 0x1ed42c540638dca 0x27b43eb880b07c6 0x26c458440758fda)) (q (w 0x2b2046c27d02be 0x13415d84e71d6e 0x2b608f8bb6813f 0x2c649d8d351215) (w 0x2de0bc802700f5 0x8a061c3c10059 0x10a4067c30d1a96 0x2f641fc83f7024a))))) (q (q (q (q (w 0xdfa06cc2bd001e 0x9c10b819d148e 0x99c0bc40dd8056 0x37e06e819d06fe) (w 0x3902075c5171225 0x24ec356884914ee 0x13ac2778055123e 0x35f448940ed89b2)) (q (w 0x29dc485891f01eb 0x13bc02a80971092 0x3b400084d909d6 0x4061808f7081db) (w 0x67208ec46d07e9 0x8a098c16d042e 0x10a409fc30d17be 0xf1402383f907ee))) (q (q (w 0x3b4082811f17b2 0x5662f182bd001e 0x20f45288a4900f5 0xb41e483f90896) (w 0x3c2f1813102b2 0x37a0acc0ed057a 0xe9c1868023043a 0x1ec10b8b0a81bf)) (q (w 0xfdc1e083c3005a 0x3c023808901be 0x5b60ac80ed057a 0x6740b583c3016d) (w 0x56415e800f042e 0x36406180ed01b2 0x3db205bc0ed02da 0x8c21682e715ba)))) (q (q (q (w 0x53412583950722 0x37c69d83f7048e 0x3c6f880ff020a 0x2f64023815900d6) (w 0x3b415e80b7023e 0x35f44048ae2816f 0x30e47d89111212 0x23c206cc0eb092d)) (q (w 0x29dc06c88ef1afa 0x1ab4425884913da 0x402c061c91f0186 0x116c23b842b0842) (w 0x17ac02a83a707e6 0x37e082813f0066 0x2c2075c0d911f9 0x11c06f80b18762))) (q (q (w 0xaf4007811f17b2 0x2dc2f580ed00aa 0x5e000801681bf 0x24ec485853d175d) (w 0x212453b80f4820b 0x35f207ac90b0d5a 0x242476285390e5e 0x3d648f80f51222)) (q (w 0x23bc47d8aef11e1 0x434094891f01ea 0x3c06f8df501eb 0x5c0768055057a) (w 0x37e0ac80b70bd6 0x37c714811f00f5 0x30642178d2080f7 0x3b402584890952))))))) (q (q (q (q (q (q (w 0xaf407a8bd881bf 0x17ac00b80ed00aa 0x8b406f8159016e 0xf041f940f580f6) (w 0x116c6b2813f074e 0x3c08280c30686 0x5c0768055057a 0x37c0ac80b70bd6)) (q (w 0x11c019807b045a 0xfca061c0f50112 0x2dc2f580550162 0x4fa058c00f01da) (w 0x11c423b802d067e 0x23f4546893a820b 0x414058816d873a 0xcc02380890186))) (q (q (w 0x1ac11680df01ea 0x2dc2f582bd00f6 0x11c1d3813e80f7 0x2c607682bd17b2) (w 0x22409283a7019d 0x4fa058c2bd0162 0x30e15e80470112 0x30c5ec8125019d)) (q (w 0x24ea061c0ed057a 0x10841cd85b30526 0x12341f9845b0186 0x3b400780b10786) (w 0x17ac0ac807b0bd2 0x11dc77140b1816e 0x291c1a28b650af2 0x48c1f98449005a)))) (q (q (q (w 0x3b400786a5071e 0x56405b85eb002e 0x12341e1806d00de 0x4945ec40c380f6) (w 0x12f206fc2bd008e 0xcf47b640f58ae6 0x17ac0ac80171d46 0x3d2082c0b1016e)) (q (w 0xd1401683c7091a 0x8c1d38be6827f 0xc0411782eb0356 0x62e016835b078e) (w 0x10141e180c30735 0x7e45b28023074e 0x3c09f848d0316 0x3b406f80c500de))) (q (q (w 0x56405b85eb002e 0x2c4082807b00da 0x15dc000857a80f7 0x2c424684c28163) (w 0x1ec181811f14f2 0x29e405883c3001e 0x1ec181811f001e 0x212c4f680ea816f)) (q (w 0x3b648f80970187 0x30842f185eb002e 0x12c0198a79016e 0x1ec00782bd0152) (w 0x36429c8cfc816f 0x23ec48889091d8a 0x41406186ac820b 0xcc53c80c3923e))))) (q (q (q (q (w 0x3c15e80a90096 0x41603d8303021a 0x27bc5de837d1755 0xaf400781050bd6) (w 0x416015807b0606 0x4fe0a6821d1c95 0xf241fc846d0046 0x56606f800f0bc6)) (q (w 0xf0441e8f390045 0x37c725814d091e 0x12c0008135002e 0x3c53c82bd0152) (w 0xfea0c5c15900f6 0x874011846d02da 0x409a80170316 0xcc06f8a79020a))) (q (q (w 0xaf403d80a90096 0x1ec5448159001e 0xf0c2624105816e 0x142c7338df082b3) (w 0x5b60008135002e 0xb8c216860d1ed9 0x291c72481f30046 0x6740a6824b048e)) (q (w 0x344c10b8df11a76 0xe440b68dd9005a 0x41408f83c50726 0x29e406f804b016e) (w 0xc0c00782bd0152 0x17ac061418b80f6 0xe440b6818b036b 0x37c53c83c50726)))) (q (q (q (w 0x564086804b0066 0xaf405480b70606 0x8a0b6c07b001e 0xfdc53e8429033e) (w 0x6d60da818b9be2 0xaf42f181310059 0x1ec181811f001e 0x5c0c541b7820a)) (q (w 0x6dc0da8001026a 0x2dc082815902da 0xc0c019804b021a 0x3c0548a7901be) (w 0xfd2054c07b057a 0x2de0078479074e 0xe9c285842b07e9 0x5c05b80d3091e))) (q (q (w 0x136405884ef001e 0x26c06780c309d6 0x136427284eb09de 0x8a06fc2bd0152) (w 0xaf4007819f016e 0x13ac27780c2816f 0x41605484d909ca 0x85c06e824b1c95)) (q (w 0x1ec00782bd0146 0x37c0828017005a 0x30a06ec0a909de 0x3c5d540df802e) (w 0x3d5c3404105857a 0xe741fa893708b6 0x24a44288a8d1086 0x447e893b0d5a)))))) (q (q (q (q (q (w 0x37c10082230186 0x92c1a08190826b 0x37c09a8e4b020a 0x136427284eb09de) (w 0x47c05180270152 0x28e03d800f057a 0xaf40238125176d 0xdac127415980f6)) (q (w 0x4d40828a05045a 0xaf40078bb701be 0x139427584ef00f6 0x37401580a909b2) (w 0x2b320b6c1590146 0x295c12580b70e1a 0x37c09a81051c96 0x13ac277807b001e))) (q (q (w 0x37401584d909ca 0x5b404d81590146 0x3d6425940a38152 0x242c356884914ee) (w 0x30c00080dd9276 0x13ac27780a30762 0x28e05484d909ca 0x29dc24b857f0965)) (q (w 0x1ab4425884913da 0x23f449d890b123e 0x136427284eb09de 0x3b2061c0a30152) (w 0x139427584ef0002 0x17a405b40df8152 0x2e452940ed82b2 0x15fc49e8f571c82)))) (q (q (q (w 0x217c53b8497126e 0x214442489ed133a 0x247c35689291096 0x37c07688fd1276) (w 0x136427580c30762 0x28c05484e509de 0x9541bc8e4a8147 0x2e603d82bd176e)) (q (w 0x7ec05886f31ecd 0xdec50281050056 0x1364275830106d6 0xaf45db811f0152) (w 0xcc05c818900f6 0x2c437b40c38146 0x41401581fb03f2 0x1364275807b14ae))) (q (q (w 0x188c7a740df8152 0x1c340fd84790d36 0x33c5028381020a 0x62406180df02b2) (w 0xcc5db811f0172 0x13ac03d82bd0146 0x47205cc0a909de 0x2e452380c38782)) (q (w 0x564067800f074e 0x28c0198bb7023e 0xb205cc07b057a 0x85c061c3a70186) (w 0x33c00780b9033a 0xcc5db811f02b2 0x2e603d82bd0146 0x242c4898517150d))))) (q (q (q (q (w 0x214c40880cf91fa 0x5c48f893b0d5a 0x13bc26c84eb0172 0x2edc08680a909ca) (w 0x1ec15e80a30066 0x28c2f1813e8147 0x21043f580ea8173 0x6bc7bb89370cfe)) (q (w 0x178c7258a6b0402 0x247c05c80a3057a 0x37e05484e509d6 0xdfc1c483470e19) (w 0x18bc06f824b0312 0xe7c2478b510ba6 0x4c427785b10186 0x116c27580d3057a))) (q (q (w 0x28c2f183f5085a 0x56405c8023001e 0x2b4054809b0066 0x178c098807b0186) (w 0x8c05182bd001e 0xe9c1e281590172 0x56405c80230146 0x3c1e280b6801f)) (q (w 0x3e0ac80a30bc6 0x6740cd821d02a5 0x26e08380b080f7 0x244c48f851711f9) (w 0x6e40be87708147 0x2a62dc867d1c3a 0x28c2056c51b0229 0x29dc6c440b78e0e)))) (q (q (q (w 0x187470640b98fa2 0x34e2438ea28187 0x37e3708ae11009 0x3b5a075c4851e3d) (w 0x3092076c1070716 0x8a082c4cd090a 0x145466d41159fc6 0x4642c28ea31e9e)) (q (w 0x476242891f10ea 0x204463b813191b2 0x204408e41358f82 0x6640aa8d0f0f4e) (w 0x8f41b381390402 0x21d44598119064e 0x228c63b8013123e 0xafc0198135127a))) (q (q (w 0x236426686c704e6 0x47626686c7057e 0x4743cd88110261 0x31dc26686c7057e) (w 0x3b5c1c58f1e823b 0x1334242811d0a6e 0x1cc08384bc823b 0x474254838b184e)) (q (w 0xb9a08ec4cd090a 0x2a6a098cce51cc2 0x179c4f5413582d6 0x56671e8086827f) (w 0x5b638284d30d81 0x23aa0bec1ed152d 0x160437941898742 0x17440b981f902fa)))))))) (q (q (q (q (w 0x3d3c38285d90cae 0x1c146188ad70b62 0x14a4308417d8bb2 0x5f432785d102e6) (w 0x2b5c2d88a990722 0x5f62ec87051862 0x2967b380a51d45 0x55c1df80570f9d)) (q (w 0x1d643d187d5010a 0x32d202bc0070232 0x46469e800700be 0x22cc48988eb1216) (w 0x21d4444891f11b2 0x62e66f873682af 0x104a0c8cb3f1279 0x17640a8822d1f8e))) (q (q (w 0x409c7b58a1c8337 0x67e3278f4e833b 0x6a62ec81a902a2 0x8b40ce849f108d) (w 0x676266802702e6 0x2c4596822f1ee5 0xe2c1e78587033a 0x13342d88b510ba2)) (q (w 0x644459419d890e 0x67c0ce419191b2 0x17640a8817d0352 0x5447518ca51c2a) (w 0x64443a419b8336 0x5444e781919216 0x32942668e150bb2 0x66e0be891f0336)))) (w 0x66e0cd81510149 0x2baa0cec01d0a61 0xcfc80d0fee 0x0))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089179),(1,13171484234766650777648),(4,102762273718437684537761810),(7,905329640121639065),(11,136355080093915),(13,1917147),(15,1396146674501689375),(18,222656339492894),(24,1878015339741216787),(31,10330469444392132485142),(34,136904634491092),(40,5152326321277028057706164309073975),(41,1153061707239088311),(43,38457178068440814067481049774049625806663452008473),(46,299612622925977313427006595118),(49,77682892826165798889537686),(52,103366958029716177098825767),(58,56660310941868741843692061357165084712),(61,70124818809622242845311112),(64,968391031363379353),(70,33249260361445702042460196),(71,833257748405534823),(73,1148547112495407279),(75,3080440),(77,1008928926440472727),(78,77078171643962242459238590),(79,9187437914944326279304),(80,8560329705973794521246),(81,123159933780061),(82,17047691476),(84,7464808181607999081008351624355868),(85,1117025214377189577),(86,12986944728738532925465),(88,1008928926440472734),(91,1121528812863561921),(92,12138421524594925690953),(97,213312839983132),(101,11806208975238511067165),(102,1121516718034165913),(103,12987489730272263151648),(104,4464607518426269229111),(105,17047396563),(106,1148549312122568862),(108,1531343726583652372),(109,8671010170415783207082),(110,1144050659828088902),(111,13208927223098149019751),(117,7969961830873554124952),(118,9187446939738451468439),(119,8191322758109136674969),(121,1540284404713578527),(122,9408812373322977894598),(125,8892402629447102455981),(128,106115557138559),(130,1121514519011041430),(135,29231292869403165533390612051325492230782999298072),(138,61662153604879651886669980),(142,345768261719115974557742138946056357224600),(145,8191322758109136863390),(147,188030850416710),(149,13221437548),(151,109409527906391),(152,58035449946522308326932629),(154,9408708772937214582953),(155,1878024136908111907),(157,56830784582206824076981079688163344412),(159,1121528812863398057),(161,9187406393047214530718),(165,1612350795918270511),(168,1148554810352263352),(171,4543799557760013512567380262453304),(172,12580931677442910879752),(174,1148547113166889161),(182,1121528813937500375),(187,8855301945476361601132),(190,1121528813870391477),(194,69521130735124717541457985),(196,13422469189),(197,6287740118750135252385887378702358),(200,9371909865330040832097),(201,1121528813937238199),(205,1121528813870055605),(206,1008927827197264045),(207,1589822351347212313),(210,61151384105179070044934180042745036828),(216,70125113921492577663877273),(217,53171411983866698322477141570512863276),(221,8486322028005896519738),(222,76775645018617812805386408),(229,111063963566259),(238,500955129514884162943390990316041220112412),(241,4464621033075992297528),(242,886461786363329514319882158127),(244,1396176911138742319),(257,13577375657530682105897),(258,1148554810351853737),(259,10920765256401179451430),(268,72846562137745039782396073),(277,127007687401653),(281,8523382165834082664606),(290,93700237387198863527706751),(305,1121513418693976233),(306,64382716246792943017574548),(335,1148554810352263390),(365,113262516879511),(366,129758010237125),(388,122060556427471),(390,112163139592373),(404,65289927305008105422831768),(405,1121523314298626201),(407,11437553315291949621286),(410,122106156644342787438133278),(427,15503868082),(431,1004406083547447455),(432,1153061707239137467),(434,130306356609221),(438,9482495752530923241638),(440,129207516225690),(443,1540282755446349903),(463,8523413691031877132484),(490,1544788004810915872),(492,1585320401457225797),(495,12101392913613734617113),(502,1058466873409659034),(503,23891517517),(529,67103500542408131735937196),(541,1657386792527847503),(542,196828017311814),(546,188023938146383),(561,136905372475561),(573,67707225460832215237533790),(588,129206710624437),(597,1116998272919437369),(603,71032472495102539003814066),(608,8191340775807120752792),(615,41210773863784427099555458809431621784),(624,1013430326977274009),(628,112712828297396),(633,1044962122311393487),(673,1612349146651041871),(677,1387144423317872681),(678,1540281106178498585),(679,9445881516147971907742),(704,1121523865665396945),(710,9482639886412710297796),(714,8892389113699948421276),(717,105565331120191),(718,9482671412710150316168),(720,75264155666690048808894622),(730,6198790591647723200536),(787,16108069098),(798,14093884491595019575358),(799,999920078253916375),(803,3800421132487614603289),(806,38085258972482823352860702),(812,631424684154186520116147323030),(813,1153058408100339881),(825,1080992569067528389),(858,206716306726967),(872,1785963),(878,8670956115124821647541),(880,129207314727108),(890,1148550411030372527),(906,26105626642),(908,26374062098),(909,22971951976621062603735068),(913,224855362748446),(914,596758131666383892810003243195),(915,4464621025928227291209),(916,64684541936387269961408664),(917,544987237797265430),(918,3547457),(922,129206911983797),(923,213310356422684),(924,216059135492124),(926,220457316237342),(928,1860000941231734803),(929,213860246470686),(931,217708537167902),(932,1950072933779144723),(933,1860009738398629923),(935,3514711),(936,3547417),(938,1387144422915153961),(942,3514649),(943,7951576108575361786147479936008270),(944,129758144463067),(951,1058467972921122975),(952,22971509232241996432949276),(956,3252519),(960,3449129),(961,3481897),(963,3547433),(964,131954281685163),(968,7261382443688894397165206050668562),(970,2531625),(975,16926990787603447708549128),(977,3449143),(980,3547447),(981,1896143551664447685),(987,56830501066711308511998836824147886121),(997,3187015),(998,10330856755609555116052),(1002,3449161),(1003,3481929),(1004,3514697),(1006,58035302341037919826329656),(1011,973127259929517708889022799916),(1012,4169401061505434820681),(1013,3449173),(1015,810731500172943415),(1017,29319919527919613718749209),(1019,3449175),(1021,1071985919098699949),(1026,130857656082605),(1027,16108069021),(1032,3514721),(1036,66527701696548),(1038,59379802611785),(1043,3449191),(1044,495452590168531014),(1049,1914091971288031279),(1052,1121523314298650777),(1053,201765618565150),(1057,3481969),(1059,828761849185239188),(1062,4464548966684787482649),(1067,71939757254721205549359317),(1069,1080994768224952517),(1070,972894631594852509),(1071,3383679),(1089,7527140881267734954138),(1135,8707921672961711906989),(1142,4058747602715808292905),(1158,186923486978125),(1180,139654084378736),(1187,7969961829224420925593),(1188,1603409575885365445),(1189,215509513912350),(1190,351306061984284690),(1191,3800380590194289786898),(1194,1040453574143418569),(1195,869299194237984922),(1196,8781708649257691111597),(1200,2809977),(1202,3383607),(1204,1697891148137685030),(1212,1148554809949536449),(1213,140203773485214),(1214,7859258841836089974932),(1215,8781708649255677542556),(1216,3468402264857574424644),(1218,129208120131762),(1222,8781708649257825427661),(1223,28413151353713248679927833),(1224,11437445230550160171049),(1227,3481957),(1228,7121289991998116454554),(1229,1148548761293119647),(1230,3481959),(1233,3800421135236393656343),(1241,34156213151715989725290537),(1243,1148554810352320734),(1244,864774695164502069),(1246,1121518367436087446),(1248,195718774595620),(1249,3383655),(1252,544968544019193876),(1253,968391031363518614),(1254,113945058852256193475698729),(1255,1121528813937238197),(1256,1612476689999913039),(1258,1337613074693652488),(1259,8523364153085176234136),(1261,27649843256),(1262,1153058409375342775),(1263,66525017341988),(1265,4464621033075992174633),(1269,1121523865061073065),(1270,3416405),(1271,1121515067961434281),(1272,999917878962200774),(1273,1535758262815981588),(1277,544986138151518264),(1280,544968543952085028),(1281,1148541614467752086),(1283,1148524020402397338),(1284,72544035543945052127821877),(1285,16926990801121394355781640),(1286,122060287959190),(1288,1121523864994226360),(1289,1121523865665331393),(1290,1153061708514517182),(1292,1153058409308233897),(1295,1153058409375260825),(1296,544996034964029478),(1297,869297544769233046),(1298,77682892619015061048082582),(1299,9371950397727291392174),(1301,4464404833902378024992),(1303,8523395679932774949014),(1305,53174170599556394358265782150764093481),(1306,3416421),(1308,3416373),(1309,131957301944492),(1310,2629941),(1311,1153058408301519029),(1312,196825936937063),(1318,1153061708111864023),(1319,1148521271623344282),(1320,8781695141208057634985),(1321,1612358493171146790),(1322,1612358493171146822),(1324,1121523864993865881),(1325,544992184458739750),(1326,1121523865061089461),(1329,140754200231993),(1330,15772303538),(1332,2941257),(1334,58337681405931764070031520),(1336,1612349146651091017),(1337,34156250045203587925491742),(1339,3383639),(1341,1148554810352296158),(1342,594281344819634416248291901576),(1343,544987237797380152),(1344,77380440014875341092094105),(1346,66526628192324),(1349,8302007728900203421846),(1350,66526158290964),(1352,206716306726965),(1353,1153061707239137463),(1354,2080827),(1358,70126220762173494508462216),(1360,1540287703718486089),(1361,8121057348),(1362,195720318197833),(1363,1531274456545533977),(1365,8892402627248079167657),(1366,1603343596932210761),(1368,812122821726079749789688602649),(1369,91817341993063),(1370,1058466323250995381),(1371,96717644530285399425548319),(1372,1612420065150943270),(1375,11806208971939237896224),(1376,188573156950054),(1379,1612345296145539113),(1380,959382179283705925),(1383,13577312604388260913200),(1384,13577312605488510935113),(1385,1121499673590669476),(1386,8121057316),(1390,8707921672961711882405),(1394,106389641527147773230243913),(1396,227055460081686),(1397,1540282755446136857),(1398,544986138151419924),(1400,12986944728738600329241),(1402,140201558548671),(1403,89464679908407982143356936),(1404,1044959922079998088),(1405,1080994217731006676),(1407,1612349146650828835),(1409,1071986469458731210),(1411,12987016787982040137801),(1412,1612349146650828841),(1414,1121523864994128056),(1415,9187518998432739565704),(1417,1153058408234393753),(1418,195720317935657),(1419,126038486647647107098779684),(1420,5030565002197725974164590453653668),(1421,140754602672239),(1422,140754603065407),(1424,74962256302719313584382120),(1425,6936804533563573993620),(1426,76775977105069128902443191),(1427,65289853400927223680278664),(1432,1603343596931948585),(1433,23892369516),(1434,206716306645017),(1435,495452590168531017),(1437,129207314636983),(1441,96718234826095758131191840),(1443,1396220891603853334),(1444,12101573072443377524806),(1447,1153061708111864030),(1448,130857454854342),(1450,1121528812863496373),(1451,1148554808674230456),(1452,124258908332215),(1454,13577312604387119996969),(1455,195720653414436),(1456,34155954870292205582065737),(1459,495455339551440964),(1462,9445881501855595847854),(1463,1153061706769293471),(1464,1121517267924459668),(1466,1153058409979502793),(1468,1153061708514156719),(1473,633898146676441619514552549552),(1475,1148554810352271576),(1476,12988048112296238112800),(1480,1540300898059345942),(1482,1121520016971964612),(1485,7969898738139854856261),(1486,1121514518205628585),(1488,999917878962102451),(1489,1121515067961442473),(1490,855787295844245674),(1494,1396207697464320022),(1496,140202632265839),(1497,8892389109850852253851),(1499,60755311598650549368701076),(1506,8302021240249378291910),(1507,28412966809694825110355993),(1513,132507057873052),(1515,9445602264933326889115),(1522,9445818460807802511536),(1531,12080996517),(1534,1544765462204956694),(1535,3468379729814993813526),(1537,15772328114),(1543,1017936125426786500),(1546,1058470172212977850),(1547,8892402629447102578844),(1549,12617996332615760011289),(1550,7859182271295569412253),(1551,34155733437280435375947804),(1552,8560293671679284551816),(1553,140202699579566),(1557,1153058408100274329),(1559,1153058409308496073),(1560,1153058409375260853),(1562,1022421581367271574),(1565,96718234970215894344867865),(1566,2679109),(1567,96718530190178667869995049),(1568,12986944728738533318729),(1572,126038486647647107098779689),(1573,1153058409375523029),(1575,1121518367436087319),(1578,1153058408234492057),(1579,1085496718383702214),(1580,1657386792662081613),(1581,12101424440460393652249),(1586,1153058409308414153),(1588,1121523865665069209),(1589,129207314710599),(1590,1878129153154965701),(1597,1585320401457225760),(1598,23576414872910430543773720),(1599,990912328639266975),(1602,12987016787982039982109),(1603,96718751479049958145302553),(1607,1612415118959583302),(1609,1144037464950333535),(1613,145690391314460),(1616,96718234970215894479085593),(1620,33852911673072115048087580),(1621,213310087823369),(1622,869297544702107805),(1624,123710025162926),(1625,1080995317913796767),(1627,1121520016569147545),(1631,8892389116999288766630),(1632,25234964536),(1635,11363464596172608577555),(1636,9187518980837935972488),(1638,28714792440736857998065692),(1643,1148521271623344298),(1645,1058466873409683610),(1646,71032693923599713257816216),(1649,2292152470063406320353910269919260),(1650,855786745484386458),(1652,12544222869319833788441),(1653,31133049908326391303356434),(1656,7859182273494592667801),(1657,195720653479981),(1659,1148554808674230453),(1661,1153061708111863998),(1663,29319919527918514207105049),(1664,554662426678488025538321612936),(1666,89464679908407982143356964),(1667,1153058408301404313),(1669,1004406083547381919),(1675,911217564834510601242796285999),(1680,8117526774615043907737),(1681,7121298999197572677802),(1682,544996034964021289),(1683,140202833617055),(1684,8634062626977201168556),(1694,12618009845614806229017),(1695,1121523315305283753),(1696,75263528436841002149552264),(1698,9372022455321329320094),(1700,8707921675162345603239),(1702,8670825501388973662362),(1703,11806767423241572450336),(1704,9408924972110828609702),(1707,15975263202939601338387),(1710,13577312605487772540976),(1711,111225344864155832655814697),(1712,1121528813870391512),(1715,1148550412104114359),(1716,11363464596172608692259),(1719,1148548761762881719),(1723,8707921672963121438927),(1724,1148554809747972280),(1725,8892393622247847977167),(1726,1540284404982276118),(1727,1148554809278374072),(1729,140754602934335),(1730,8080646800015889784982),(1731,1540284404982276166),(1732,12618036870511374032969),(1734,1062978720179380399),(1742,1148547113099509926),(1746,1080969476370210990),(1748,27985281092),(1750,995399983804268701),(1752,34155032438498081972142108),(1759,72846082657525255842046112),(1760,1062978719843983530),(1761,8744806156658789417129),(1762,11437846119095172792358),(1763,122607761555607),(1764,1148554809680863401),(1765,9445881515050809278647),(1766,1153061707843117231),(1768,1153061706769375391),(1770,1085494518957334697),(1774,15906611389),(1775,1121517267924459716),(1777,8744675526429528965284),(1778,112162871140533),(1779,8486331036855090610326),(1780,1121523865061089433),(1781,1153058409375260841),(1782,1153058409979240617),(1783,999917329072120009),(1785,8117540287063797440665),(1790,8597038522895112151190),(1791,11476992165),(1794,129207516233947),(1797,8855473088860211445887),(1799,206716306726953),(1800,1121500773102297254),(1801,66526628192333),(1803,34155733495842075348115481),(1806,195720317820963),(1807,1153061708312879291),(1808,1148550412104114363),(1809,1148550411902787771),(1810,124258908332213),(1813,229254349103172),(1814,1148554808472903833),(1815,11437553318590417379366),(1817,1148520721666203814),(1818,89463204168877687332700185),(1819,124259244089522),(1821,11363487116369903132708),(1825,102266125508775),(1834,1785915),(1835,1153061708111552687),(1836,1153061708111790287),(1837,1153061708111732943),(1838,1153061708111470767),(1839,75264118629071318339141782),(1842,8265141264549907415237),(1844,14462756321575989264414),(1845,123160135106733),(1850,8781695141208057634991),(1852,9187491980683735875782),(1855,1153061708514443471),(1856,72846082666532455566549145),(1857,88255385108873683681992741),(1864,113813077983403),(1868,767559398163400248207056814135),(1872,1785983),(1873,2080986),(1878,1067454278904684692),(1882,12685050021),(1884,968391031027835033),(1885,121510733455532),(1891,72544330885527008307798218),(1892,112163139592379),(1896,1148554810352115913),(1898,1121513418693992617),(1899,1121518367436087494),(1900,136901614297225),(1901,19647332235249631598346276),(1904,1121526613773295805),(1905,7527140876319328665753),(1907,1080961228892078247),(1909,122060220711062),(1910,1148536115768443030),(1915,140203773452446),(1917,1080961229026295973),(1918,855784546662473897),(1919,1148547112495603902),(1922,1040435979809628329),(1924,633898146676441610717519790248),(1925,131407411994782),(1926,130857387475110),(1927,113262651236535),(1928,16040845503),(1929,9445818463005819003055),(1931,1071983720075550886),(1934,1148536114157699222),(1935,7969952822025031942296),(1940,1013430327111753926),(1945,105015575642279),(1947,1148547113099706558),(1948,70126036411838444030443656),(1951,24093073464),(1952,10920765254751643549704),(1953,117659959255191),(1955,842270998262964375),(1958,1917055),(1959,2081002),(1963,139654083764327),(1964,139653010866271),(1967,77378373745328265700458671),(1971,2080954),(1976,1523839),(1979,16108044397),(1981,76775977105064730318864568),(1983,112712828297402),(1993,75263712913305982071062686),(1999,77379554490089513524912281),(2001,1148554810352017561),(2003,1144028117624897718),(2012,123709890977964),(2016,11437945196087818256446),(2018,1071985919098839210),(2020,8707921672961711890605),(2022,1148554810351870127),(2023,9445602263833815408800),(2025,12080971813),(2028,1540357530760839262),(2031,123710025195694),(2035,9445881505703886545070),(2041,1062978719843958959),(2042,66526158290973),(2043,544982288719847449),(2045,1657386792661942317),(2047,41210124826677110246101892497390469272),(2049,8670983145520625238223),(2055,15680092790760046665753),(2059,1013430877136019658),(2063,51678789104298364001248999207747379241),(2065,8523251547150365376687),(2069,122610245099694),(2071,959372836052836505),(2072,98967321780332),(2074,1040455773703495846),(2076,136902687924377),(2077,4685968447312595968073),(2082,1040455772025512107),(2100,628946084214071732561583497412),(2101,117661166788679),(2110,100067638714425),(2114,8302021239698682855574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1846902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6a623f80210449 0x3ae46f9842f0a61 0x1214273809f019a 0xf842df8d5c835f) (w 0x1e043ea884315ee 0x4642c5880d101e 0x6d61068467000e 0x8a05cc0b91561)) (q (w 0x16cc217838d11be 0x2820dbcddd01ce 0x3c220dfc4bb020e 0x12520d4cb830352) (w 0x134451741c38312 0x16bc32780fa839f 0x3ee7518f4f1d76 0x29dc2e983b11835))) (q (q (w 0x20c3cf875702aa 0x17c4758f59000e 0x1b0448584e309be 0x21d416287071896) (w 0x20e459888904e6 0x90c48f8e370321 0xcc041817d139e 0x14e45e388a28107)) (q (w 0x247c1d88155056a 0x173c2e8890b02ae 0x195c48984cd09be 0x20c0008ed1170e) (w 0x9cc43a88b30b62 0x2e1c4eb811c8107 0x20c15c84cd02da 0x3ec7b340838bb2)))) (q (q (q (w 0x13340418b87094e 0x64426686c7090a 0x1cd47b84083923e 0x3d0207dc93d1e9e) (w 0x17943c188eb000e 0x9140de86c70f4a 0x57c07d88a3058a 0x22cc46c893d1112)) (q (w 0x247c0c884cd10ea 0x1cc08240fb9252 0x1dba08ec4851e3e 0x3a8c7a7811d0ada) (w 0x47648f81911ece 0x55e36385e70e21 0x47608e82c31a0e 0x47415c813f1ef5))) (q (q (w 0x119c2a38056823b 0x31943de88eb08f6 0x247c49b87111942 0x21d413f893d064e) (w 0x16f444484af11b2 0x15c2ec808280af 0x644459811d01f6 0x66a02bc0a5123e)) (q (w 0x55c36240838572 0x2d0c671836881f7 0x3c2c7e2411d956e 0x128c280839a827f) (w 0x5b626884c482af 0xd9a0bec33d05cd 0x2da0e9c7a30f7a 0x14e43f940b789c6))))) (q (q (q (q (w 0x5f6353817c83b3 0xb20edc1190b15 0x1bf472b8e5b1ba2 0x79e28b87e883bf) (w 0x25540f6cc2114f9 0x7c626683cb0bbe 0x7ce01685651cb1 0x34820face430c21)) (q (w 0x71411341f79d76 0x6c60d884ce838b 0x27720fcc7031b99 0x16bc65f41fb8dfa) (w 0x8260b785dd0403 0x45205ec0bd0a21 0x4561588c1d061a 0xb2107c7eb0385))) (q (q (w 0x72c12642118676 0x8760ea862c842b 0x16bc33081f51b39 0x87e0ea814e83eb) (w 0x88601681732069 0x136026852f094d 0x12f207cc0f90b49 0x12f42af84c3037e)) (q (w 0x76a0dfc5b107a2 0x1bec75141db88ce 0x33cc30f80a8844b 0x8a61a48d4c8153) (w 0x299211bc2a51445 0x906117823f891a 0x2832121c48d0d51 0x150c33d424589ae)))) (q (q (q (w 0x195401642478c72 0x159c01642498ca6 0xe240f782268497 0x115c05842278706) (w 0x1bc43778cb304a7 0x92e2b2824a84c3 0x2c2133cd4904e1 0x2dbc01642698212)) (q (w 0xb2136ce5b1cba 0x13ac2d642918aca 0x349c14842938252 0x1c2c1c442919526) (w 0x1bf470f42978252 0xa9e15c824e8537 0xb4058865f136d 0x152c51e8c868563))) (q (q (w 0x3d041ed85ba856f 0x28d40af8ac7028e 0x1e944ce87830f42 0xb1e02189f2857b) (w 0xb2e1db8ac11541 0x2c2167c3b307b9 0x33ec5a78109182a 0x26e444842d18b5e)) (q (w 0x41c19442d38fde 0xf0c15684bd0986 0xb7e2468b9d09ae 0x21d448f81db11d5) (w 0x23f2170c93711b2 0x39fa171c875154e 0xa5443c42f38ae6 0xa2c43f42f59122)))))) (q (q (q (q (q (w 0x21aa17ac2f5051e 0xbd617a886f0b6a 0x264217bc3271db5 0x1df437789650632) (w 0x51c4d981810c5e 0x606106815f04ea 0x2cc217ec6d11261 0xe10686150006)) (q (w 0x2ffa0cfc19f0b11 0x6c17e42ff82aa 0xc1e1e88b508607 0x332454e81cd02a5) (w 0x136c0368d8482a7 0xb0c69f430f8916 0xa2c453431189ce 0xb4e169886d111a))) (q (q (w 0x54a0c8c191123d 0x3c120a9c5e1055a 0x1c4218aca9d06ea 0x312c18dc6c7057e) (w 0x12c6804321899a 0x136c1e88946864f 0x4fc3134329891a 0x3e4c0ab904505ba)) (q (w 0xca418783d10b42 0x136c16086c70b62 0x6bc2cf8b26827f 0x6be15d84db1be6) (w 0x81a196c33d0705 0xcee14487550f2a 0x2c4a19fc2771891 0x546a08485035e)))) (q (q (q (w 0x12429684a6835f 0xd063178a708093 0xef21a9c1ef1df5 0x46c21c87650f96) (w 0x46e25985850b06 0xcc619881e90dc5 0x7d62d787fb03e9 0x23aa1aac4d11515)) (q (w 0x18dc48f890b2076 0xe241a9838286b3 0x1bbc334824a86a7 0x7ca1adc6fb0de2) (w 0x1bec1ad8351069e 0x6160c288d883e7 0x247c46c811910e9 0xd8e0d681fe86b7))) (q (q (w 0x24f21b5cc230979 0x14e448543758b36 0xa421bcc913123e 0x24a148c7031cba) (w 0x24e01580270162 0x2c0a0dac2950369 0x8c4114437d8cc2 0x8ce24782328453)) (q (w 0x6fa0fbc48703ed 0x121c02441bf891a 0x48e24681228093 0xdaa0fac66103e9) (w 0x4834436b891a 0x55e2478156870b 0x24f213ac27505ed 0x19d402842f786b2))))) (q (q (q (q (w 0x6600c80a880a3 0x24da054c27d021d 0x125a087c91f08ce 0x1334058415982b2) (w 0x41c78543599afe 0x1d0c0618b5c8713 0x83455b80cb0366 0x6ce01e8a8c8197)) (q (w 0x73e2b1806d039d 0x82c715883f159d 0x3ca105c3a10c3e 0xfbc709438f94ee) (w 0xe5627386c68727 0x3ea1ccc51716c1 0x1be46f640fb855a 0xf2c2458bc48747))) (q (q (w 0xd5e1168356875f 0x6ba1d9c29515ed 0x137c6b0432b8656 0x9a62278268876b) (w 0x1d7a168ca4d05a1 0xede31c86770fce 0x255c1ddc0ff0189 0x32b414e83371446)) (q (w 0x1c0432b8e1e853b 0xefe12586f2866f 0x66a1e0c9ed01b1 0x5bc2ea419b8546) (w 0x92c376416f8bba 0x2d521e2c6ff16f2 0xcfc3d043c9899a 0xf362f08a508797)))) (q (q (q (w 0xc0c36a81f3118d 0xb6a0f9c0011226 0x23b444442db83fa 0xf3e46c88b31252) (w 0x39a21e9c6510605 0x31417443db8c76 0x18fc292804487c7 0x24f40df8e0a87cb)) (q (w 0x7cc5098a5918d2 0x155c75143e789a6 0xf9c2f883d1097a 0xfa60f984d3091a) (w 0x7cc751855707c9 0xfa42f083e589a6 0x2e5411243e787ce 0xeac01142258716))) (q (q (w 0x3bf40f78195029a 0xb6c2eb414d82d6 0x17c40b890230b62 0xa8c1168a5d029a) (w 0x158c2c6802d00e6 0x89473c84c30abe 0x121402683e70026 0x158c039404d89a6)) (q (w 0x12142698e790986 0x28fc15c85f107a2 0x134c0268c4b0d8a 0xf9c075404d87ce) (w 0x1361c584d3009a 0x13479481f31d45 0x5361258fe6809b 0x1bb4377834f1845))))))) (q (q (q (q (q (q (w 0x6e40f0871a82d7 0x379a0cac67b0d06 0x24a2037c23100de 0x47b341b99eae) (w 0x139c04f832683c3 0xad46bc409f8576 0x896160839483df 0x316c0ed80331591)) (q (w 0x1d743ec8811010e 0xa54003811908ce 0x17c13f818a810f 0x62e19f88248233) (w 0x130a0edc3a91729 0x133476b82db9b8e 0xf240754327890a 0x8c460143c9899a))) (q (q (w 0x1e14649808687d3 0xfbe1ce8c6a810f 0xfd602f828317fd 0x2f21fcc709185d) (w 0x2f624780e7081e 0xef61de8c3d0749 0x26621fdc5dd002d 0x39ac18443fd8182)) (q (w 0xffe60183028613 0x13e1d4804f0951 0x37a200c4e31745 0x742994403873a) (w 0x377478944098042 0x1c2c0948297070e 0x199c04d421b8436 0x92a14bc6ef0cb2)))) (q (q (q (w 0xe1e37786ed068a 0x103c3b08fc91f71 0xe2426144138b66 0x16bc1e885d7097a) (w 0x10561d484a88713 0xf145bc865d0299 0x326c006414d8dfe 0xc1e33083068837)) (q (w 0x22cc43a81d91215 0x107648f891311b2 0x22cc02f827f17fd 0x21d448588d906f2) (w 0x17440aa83070002 0x19846e485af079a 0x26021e6c1f30bc2 0x242c1bc88fd0312))) (q (q (w 0x173c1d8841f8146 0x20e400085af0cc2 0xb0c183831103e6 0x3522183c3cd0bc2) (w 0xf36138826b0556 0x6ac05d84050045 0x10ae72a88c68853 0x308a216c5631f3d)) (q (w 0xc0411783611ebe 0x10d637a802c8863 0x32c221fc00f1111 0x86e23e8e810436) (w 0x11dc016830d1f9d 0x169c21682930abe 0x89a149c1290566 0x12c20a44098812))))) (q (q (q (q (w 0xa1445944158d4e 0x149c2d24285887e 0x1054678442d88ee 0x2e940f5837e887f) (w 0x6b45d244418672 0x1b3c46383010672 0x1574016801b127a 0x11047b3401b8ab2)) (q (w 0x13ac216830d088f 0x112e00d82b30252 0xc347b3822f07f9 0x37fc7a182ea889b) (w 0x29e1178255014e 0x29c0198aed11f9 0x11c42d285150566 0x10b4186844d005a))) (q (q (w 0x112c007828509c2 0x3d9c094801b09d6 0x32408d401b9d46 0x161453f838f139a) (w 0x2bb47ac88891216 0x20444248a77123e 0x29e1ae86b110a6 0x2e24016810d0881)) (q (w 0x32611783fd086e 0x16240a28b5f08d5 0x1d0c63e87e10e6e 0x147c1c783310192) (w 0x3dc47ac88890a3a 0x28d4053890b123e 0x29dc4b2885f1096 0x1ac442988111092)))) (q (q (q (w 0x40447e83d706ba 0x3c159807d127a 0x3a8c00d88b3050a 0x7dc185843e8037) (w 0x6e751801b09ca 0x37742128add05f9 0xeb425484ad0d46 0x1054128843f061a)) (q (w 0xacc272804b205e 0xc0419640a78002 0x4a4381842b0193 0xde2080c0010566) (w 0x7ac0e2411b8002 0x4342c2891e838b 0xcf417281c506fe 0x46c4638301045e))) (q (q (w 0x204400080a31caa 0x31208dc6b110a6 0xcf40648bd7023e 0x1c0400082b3140e) (w 0xacc080811b0856 0x6c0538001001e 0x14449c401b850a 0x15e40aa8c15206a)) (q (w 0x154036896504be 0xf0c35784c31092 0x1a94353822f1742 0xc047af405189b2) (w 0xc041178f5e814f 0x1aac38682b303c2 0x32600d902b0002 0x40624584d90979)))))) (q (q (q (q (q (w 0xf1c0f080a70059 0x1c340648ba10202 0x426c82b30d56 0x3ce2053c11f0036) (w 0x2c8c23c809915f2 0x2e940d381ad1a52 0xc0400782b30672 0x26481581008133)) (q (w 0x93a04cc48b0786 0x13645d084c50112 0x2ac04c81e08193 0x266053801b0d56) (w 0x40ac1f8842f0845 0x78418084410786 0xacc35580ab08f2 0x8400d848b09b2))) (q (q (w 0x89c1808f66814f 0xacc01080a70e1a 0x2643558001001e 0x2ae1e1801a814f) (w 0x406036856d0989 0x15a45d083091dc5 0xb208dc4d90102 0x404159811b088e)) (q (w 0x264053830d0156 0x26600d84d90002 0x29e1c1869506fd 0x84c7738f0d0bdd) (w 0xe0c1bf80a70dca 0x1aac7518c23068a 0x2d1c1bf40a78566 0x1541268ee3039a)))) (q (q (q (w 0x25940538ba1098a 0x3c15986af1092 0x6c26c88b3050a 0x29e00d83c30132) (w 0x22612a80890985 0x3a8a064cb210191 0x2eb40ff41018132 0x22426181c700aa)) (q (w 0x2c8410982b309b2 0x1b94357884912ca 0x84c1a283810e02 0x3c15986ab1846) (w 0x10d2044c1250046 0x22425e80c9078e 0x1aac053811f0202 0x22cc142800f0566))) (q (q (w 0x48a044c01b09b2 0x11c59140a781de 0xacc1bf82130046 0x11e6118345001e) (w 0x1364261809103d9 0x84c1c087010786 0xd1402381250046 0x11e15980a71846)) (q (w 0x4e41fb839d13bd 0x1314127824d0116 0x136414282b31742 0x29e055801b0112) (w 0x1a6c02882eb1f4d 0x3ab40e383bb06fe 0xa14007801d039a 0x95404c801b1166))))) (q (q (q (q (w 0x22c12a814f0566 0x15e4610844908ae 0x136400782b300da 0x6c04c8089008e) (w 0x6c26c84c3014e 0x244261401d8156 0x7408f85791842 0x22402380ab014e)) (q (w 0x123404c801b09b2 0x123400d401d8036 0x84007814e808f 0x108410a4051803a) (w 0x130c04583a707e6 0x11c00e801b09b2 0xf0c159805104aa 0xc04215401d8036))) (q (q (w 0xa4a00ec099003a 0x20400782b30812 0x3a8a023c12909b2 0x36fa023c0470e06) (w 0x14609484d90436 0x1442158301008d 0x11e159801b003a 0xfdc2ce838d202d)) (q (w 0x93c126808b06a6 0x2e8418680ab210a 0x11c2ab8017085a 0x4a426c800f0d56) (w 0xacc00d801d00a2 0x11c1d78ea2808f 0x14600d801d09b2 0x15843818ef70dd9)))) (q (q (q (w 0x7402381cf00a2 0x135c2f8401b8036 0x94a00ec6c30d8a 0x1bbc17680478206) (w 0x2061248c1680a3 0x242c475864710e9 0x22e74185ba8113 0x1dc2044c0891111)) (q (w 0xe844e085b70382 0x2664b289908123 0x1702053d06b083d 0x8a055caff19d6) (w 0xb9c6728407017a 0x6ac44140c98182 0x3f240eb8d0a81df 0x16cc63f8ebb0356))) (q (q (w 0x3d3c243876f081e 0x3c3c53641018002 0x247a08dc02b054a 0xf7a08fc90b0992) (w 0x242c8358a7114d2 0x2e1c02b412391d6 0x34f2092c6c10e0a 0x4a094c05f17fa)) (q (w 0x293a0a7c1531daa 0x6720d3c34d0e52 0x15cc6f7419d8042 0x6a42248f08838b) (w 0x4120d4c6f9136e 0x2dc46ef80330f9a 0x7361c58326838f 0x59a076c0ed0209)))))))) (q (q (q (q (q (q (q (w 0x7d2082c7470ef2 0x2c20e7c44f08a6 0x348a0f0c02b004e 0xf5455041eb845e) (w 0x7cc1a1829683ef 0x1822109c1df1cae 0x397a10ac6ef04d2 0xd347e6854f020e)) (q (w 0x328404c87b88437 0xc1c181409984fe 0x377c42e8530844f 0xf6a126c485099a) (w 0xb0c1ca424f8e72 0x9a60e68dde84ab 0x38d2142c85b1bbd 0x8342be8e17010e))) (q (q (w 0x10c4023829a810f 0x1bf40f98a0706c2 0x113c0fa4047856a 0xd1c0e7835883eb) (w 0x11c27185f119f6 0x1bf40f782b519ee 0x2ad4022404792f2 0x22cc5a18742808b)) (q (w 0x3439682ad0e62 0x14fc0ac87f1173a 0x10c67483790a76 0x244c05188fd19fe) (w 0xf5c0f9891f0002 0x403a021c28b02f6 0x71c6ef875b073a 0x2e428a80a31216)))) (q (q (q (w 0x44898929036a 0x247c4758937021e 0x203205cc29503e6 0x3ccc79b4159841e) (w 0xf7449883b11b3a 0x1fb44cb87d7155a 0x14dc19481c30312 0x56457285831216)) (q (w 0x24dc087891302f6 0x247c47e80010146 0x22220acc8eb03e6 0x49a0acc159044e) (w 0x175c1d88f1706f2 0x1e043fb8d0502aa 0x24c42d782891082 0x49e49b891f0006))) (q (q (w 0x21720dac4890945 0x421285310912 0x184c1be81b503e6 0x198442d812716ba) (w 0x228c7e980031262 0x139c4448015013e 0x43c00081590622 0x247c49b835d11d6)) (q (w 0x33cc127400383e6 0x27c4518929087a 0x20341f08c41000a 0x1fdc51a87d7133a) (w 0x45c08887f50ff2 0x242c83581f71b12 0x43c000891306f2 0x24a40f9891f06ba))))) (q (q (q (q (w 0x1647589370006 0x308c016806d1379 0x28ec3048ff30cce 0x9346ef8021084a) (w 0x25ea00ac1f30002 0x16cc00a885b01da 0x1d2002c303000a 0x1fb430e88431abe)) (q (w 0x70c0c4881d0416 0x28c087801591d6 0x24dc000800511fa 0x8647581f3123e) (w 0x27b430e880b076d 0x840e1881d0416 0x24a400280a311fa 0x7cc48f80010006))) (q (q (w 0x242a001c93711d6 0x1bf449b8c550732 0x23f447581f3123e 0x244c00188d91c5a) (w 0x7d457a40058002 0x25e43308cfb0536 0x2ab45a489310762 0x70c3f689970fae)) (q (w 0x28c47e80051252 0xc46c86fd1c5a 0x23ac0f9891f0002 0xc1c4444003926e) (w 0x1f5c5568c5b1262 0x70c0c487ed132e 0x43c00080a311fa 0x23ac00181f310ea)))) (q (q (q (w 0xa3c0c14005926e 0x8644488a31fa6 0x8402383b311b1 0xf841d88d9d02aa) (w 0x7cc08787830fae 0xc1c4448007126e 0x1bf414d82d0808f 0x1984023880f05c2)) (q (w 0xc43a88eb03e6 0x11e4948303000a 0x11ec42d8ddf06f1 0x7cc00083070cc2) (w 0x24a40028003126e 0x198414d80470a2a 0x449482fd0856 0x242c58d8b36800b))) (q (q (w 0x1bf40ef833d06f2 0x421582fd03e6 0xde40fb890a808f 0x50c0394075923e) (w 0x3b5c07a84c30aea 0x121441385c10762 0x162447e880d099a 0x4215891303ce)) (q (w 0x209c5208ed6813f 0xb8400a880d11fa 0x244c04f853709fa 0x16f446c80b91112) (w 0x24dc023835b00ea 0x247c0018875000a 0x40f988eb021e 0x97462788fc802b)))))) (q (q (q (q (q (w 0x9fc3f587a30386 0xb8418c88b3101a 0x14dc27e8bb11ade 0x1d446c842b1226) (w 0x21d4002804706b6 0x7cc475810f0006 0x27e00a862f0002 0x22cc02a827f04b9)) (q (w 0x2ec46b789bd0632 0x109429840b98c5e 0x1ba40d68dad0c1a 0x67451d80b91846) (w 0x23f440682850f46 0x5ac04f81e70b12 0xd6c03a80150c5e 0xbf4215804711b2))) (q (q (w 0x21d408780011226 0x24dc47581f3123e 0x10aa001c003000a 0xc37c800102d6) (w 0x10aa002c00307a6 0x18bc45989b70436 0x41ac165882902be 0x179c2ec88891252)) (q (w 0x41bc80030df2 0x7cc47580051216 0xa7c0f081a8802b 0x22ca023c1f30cae) (w 0x22248358a1f158e 0x1d600280030df2 0x6147e683410351 0x3f643fc899d00ea)))) (q (q (q (w 0xde400180471252 0x23ac002890b0002 0x22ca023c01503e6 0x1b0c0c982c10112) (w 0x1400186f91252 0x2bd41b78be480eb 0x1d414f8a1502a2 0x5400186f9008e)) (q (w 0x3f0203ac227008f 0xb0c3d4862f163a 0x1b0c1d187fd1052 0x1d44948fd920d6) (w 0x1be400a8047040a 0x242c00083790006 0x3952001c1f3000a 0x26c13340058002))) (q (q (w 0x14422b85ff0c0a 0x8c402986ef04c2 0x7cc00288c7069a 0xc2ef85e50bd6) (w 0x141368302800b 0x17145cd8680800b 0x28d44e188410b76 0x34143bf877d0f02)) (q (w 0x1bc719801102aa 0x45c60f4015841a 0x210c3dd868106d2 0xc7c18e87991472) (w 0x231c3ee82f10a96 0x247c0bb861f002a 0x8342ef892903e6 0x1aec35c85e5126e))))) (q (q (q (q (w 0x228c1448fd3000a 0x236400185eb1112 0x61c61d8caa802b 0xc7c3c187bb0e86) (w 0x152c3ee87991472 0x3f4c10682cd05e2 0x236444488a30512 0x231c118823e808f)) (q (w 0x5431c863b008e 0x17ac1eb81f3123e 0x179449b85df1252 0x123424c40158006) (w 0x183a00ac303002a 0xc4c6f181c9072e 0x2b4c12880e31efe 0x872028c6a3045a))) (q (q (w 0x1b9c308860b084e 0x1a8c6ff81751c22 0x5d471940538932 0x1264029805100df) (w 0x7cc049806e80a3 0x1435d85eb0856 0xc2ef80150002 0x7cc13040058606)) (q (w 0x25e200ac3430dfa 0xaa400e80150426 0x17942f580050dfa 0x21d2002c0030bbe) (w 0x22cc0af84ef07ea 0x22242ef8929000a 0x21d200ac0030bd6 0x2d5c53182c10252)))) (q (q (q (w 0x77c1bc890b002a 0x247c00089130dfa 0x14459815f03e6 0x17ac44485df1252) (w 0x81c08c40158006 0x1ff422f87830f52 0x67c28d84170ff2 0x21d41ad841d1a7a)) (q (w 0x9f40af891f003b 0xde444488b311b2 0x60445140539216 0x244c0f980530576) (w 0x177c49489370002 0x22cc00a88d90bca 0xc2f58889000a 0x18bc0b5406f8d76))) (q (q (w 0x228c7e98a09011a 0x236410688b31252 0x371203ac889126e 0x1bbc0b5831903a6) (w 0x308c6c1408991b2 0xd6c04486690132 0x1bc03a8a8110ea 0x57c0f9891f0d76)) (q (w 0x24dc10685df1252 0x5446c827d0bca 0x17ac44480051166 0x9047e9406f8006) (w 0x24a41e7808d118e 0x222446c820d1166 0xbec017879080eb 0x8f412f8ab70c3a))))))) (q (q (q (q (q (q (w 0x25943df8b151c76 0x1e0c51a8a391386 0xcec31c877f0efa 0x228c7e9808d1a0a) (w 0x834494815f123e 0x22cc46c827d126e 0x407c6e2402f9112 0x236413e815f118e)) (q (w 0x23612080899166 0x24a40f9891f005e 0x24dc00a80050bbe 0xc2f588890bca) (w 0xc8c22f87428133 0x28cc55b86810e62 0x1e1c39688410f6e 0x20ac41688270e9e))) (q (q (w 0x27e13e820d1612 0x2bdc47e83c10efd 0x211c00580330096 0xf5c55b87430e62) (w 0x1bc13e820d02be 0x18e4044822f00fa 0x242c017809f0c76 0x2364000809906f2)) (q (w 0x222400288b3002a 0x24dc0f9891f0bd6 0xc2ef89290bca 0x18405a87408017) (w 0x94438c87430066 0x4e409e87310e66 0x1e043fb8d050f6e 0x18ec00587bd0f72)))) (q (q (q (w 0x224117809f0c72 0x24a40af891f005e 0x179449b820d0bbe 0x22cc00a88d904fa) (w 0xc2f58889000a 0x242c0f9837900de 0x7400089130132 0x9f404c83791216)) (q (w 0x4489801511b2 0x179449b81f3123e 0x24a400288b302be 0xc2f588890bbe) (w 0x7bc45140058606 0x244c0ec898f11b2 0x140f9891f0002 0x140ae83028017))) (q (q (w 0x1040d240158006 0x1fdc42180d90a9a 0x2bc4406880f0fd6 0x28c47e88750772) (w 0x244c27184ef1052 0x41bc8003123e 0x54494890b03e6 0x27bc52e8176803b)) (q (w 0x12e00281fb0006 0xc02584d70039 0x140fd88d9126e 0x7141e18a7c803b) (w 0x2c3476c84d703e6 0x23f416382e28097 0x228c7e9804b0146 0xabc15682a310ea))))) (q (q (q (q (w 0x7cc0008b0d04e6 0x37a2025c0050006 0xdc3c8406189de 0x209c06c854d0082) (w 0x2bc440687eb0fee 0x28c47e88290772 0xde4858379123e 0x3bfc18c834d0fb9)) (q (w 0xbd41d88a7d03da 0x3b544148a5d0022 0x18443a803709c6 0x187402583791216) (w 0x7ec46c801d0c3e 0xc0f980011226 0x24a449b8303000a 0x106c042401d802a))) (q (q (w 0x228c169835b19e6 0x7cc32d82630dfa 0x222403e800307ae 0x28c00588fc806f) (w 0x2c2405680370097 0x26743a8880d18b2 0x1ff43fb8a351086 0x34f402f87f50ff2)) (q (w 0x448983791216 0x5449481f3123e 0x15d4039406f9166 0x135c03e89f11396) (w 0x16c63d803680e7 0x244c0568589183e 0x22cc0f9891f0002 0x15401f8738806f)))) (q (q (q (w 0x14ec29f82451296 0x2d0c01b8c590a6e 0x2044396884119e6 0x20b44138a350eba) (w 0xec421e88251056 0x22cc000891300e6 0x228c021817b04e6 0x23640028b0d0572)) (q (w 0x54001891f00ea 0x7cc18181df06b6 0x24dc00e806f00fa 0x1bf415d802e806f) (w 0x13bc81c86c10d8e 0x7401b8875005f 0x54002800303e6 0xc0f9802e803b))) (q (q (w 0xb12017c015000a 0x244c4448053011a 0xc0c0f9891f0002 0x1b1c0178929126e) (w 0x5400286c10dfa 0x19e4396811c806f 0x34f428d819f0ffa 0x247c1bc890b083a)) (q (w 0xd6c46c88751166 0xdc4f588a305be 0x1b0436386fd04e6 0xc000891303e6) (w 0xbc49b801d000a 0xde4025890a806f 0x21d401b84d709c6 0x7cc00088b3005e)))))) (q (q (q (q (q (w 0x353c153402f8006 0xcc0208db100fe 0x243425a854d00a2 0x30c4151822d01b2) (w 0x228c3f587f70e5a 0x33c67f880d102a 0x7431c80a311fa 0x7ec1ad88d9126e)) (q (w 0x244c181809306f2 0x21d448589290002 0x1400a802f00c2 0xde0f9891f0006) (w 0x297402383e9118d 0x247c01b84e31daa 0x18e418183d703e6 0x24a449b801d0c76))) (q (q (w 0x1400a802f03f6 0xf0c0f640378006 0xa8c02388c71ade 0x2c3426b82ad1db2) (w 0x18ec01781fb006e 0x24dc00e862f0c72 0xc1eb81f3123e 0x5600a8929000a)) (q (w 0x11cc0fd83a31e11 0x42400582b11166 0x23f41bc890b03c2 0x194437788750146) (w 0x3e8c7688b7514f6 0x418180150df2 0xe002800303e6 0x282002c2f7126d)))) (q (q (q (w 0x121c08090030716 0x3a8c2d78b950a4a 0x1f743888f4f037a 0x2e00183750cea) (w 0x8045e98d8d02e5 0x1b3448980490606 0x2c49b8a95118e 0x24f4360822504e6)) (q (w 0xe5415d84e70006 0x24a41e589908017 0x1b3448984870016 0x8941ba8889127a) (w 0x228c27382730006 0x2e45983950576 0x242c31e80cb0151 0x5540ad801f0712))) (q (q (w 0x20fc4318d0506ce 0x2c5c3bf87a10f76 0x83413a82f905f6 0x1f446c83751e9e) (w 0x3f4c001893d09ce 0x9dc00585d9126e 0x22cc19588a31112 0x31f41ce82ce802b)) (q (w 0x162428a801f0946 0x242c7ac8c85160e 0x4fc751401d923e 0x202c41f8203003a) (w 0x139c03e87a10fa6 0x228c4448277126e 0x177c475810f06ba 0x5400585d9196e))))) (q (q (q (q (w 0xcac001893d1166 0x9dc7e984e7162e 0x22cc19588a31112 0x23aa00ac00301a6) (w 0x6f471785e5057a 0x57c001893d1146 0x236444488b31252 0x6bc2f28e0a803b)) (q (w 0x2c001893d003a 0xcfc451400b802a 0x20947518487019a 0x30ac383893714a6) (w 0x54494815f0016 0x139c001893d1166 0x2cec489400b9112 0xc49e86cd1e9e))) (q (q (w 0x2c00ac0031ece 0x760018f668017 0x29c45ca8c6d1049 0x23ac1f3890b1d46) (w 0x9542f381b92072 0x2c18889290006 0x2b443098384803f 0x209c51a88411292)) (q (w 0x72a017c937104a 0x184c56888410f56 0xec47c9840f1fe6 0xc0c187802f0b82) (w 0x247c35281b9126e 0x7c0018929000a 0x179c81c88eb0622 0xc751800b04aa)))) (q (q (q (w 0x14dc260400b87fe 0x295441588110b06 0x9a428a83270762 0x2c49b8467127a) (w 0x24a42be8005099a 0x45200fc00307ae 0x377c075852b045a 0x46c7c9402f899a)) (q (w 0xe2c7708807025a 0x3ec01782dd01da 0x2c92017c4cd0642 0x133400f802f0be2) (w 0x2c001857d000a 0x3372002c3d71252 0x184c7bb82dd13d6 0x22245b38b9509be))) (q (q (w 0x2e54835839d0246 0xf5c002891f009a 0xc0dc800b10ea 0x76c47540059252) (w 0xc7a7401f800a 0xcbc39a88c6805f 0x57c584882d0f52 0xbc02288b30506)) (q (w 0x24a40dc800b10ea 0xbe4448003127a 0xc0a01bc18b1611 0x3d9c01b88b31676) (w 0x6e4444802f1146 0x23ac27184871252 0xc6a017c003000a 0x7c017865b0bd6))))))))) (q (q (q (q (q (q (q (q (w 0xc00288eb09c6 0x2d62002c0031d46 0x1b2c4988f710b5e 0x24f40028ea3090e) (w 0x3634119401f8006 0x16ec2dc839d0c26 0x8ac3fa8fd3146a 0x24c4463810115d6)) (q (w 0x24f400286cb0d9e 0x5ec00588750006 0x3a8c243801f1166 0xc4858f590006) (w 0x1c446f58190803f 0x54a017c00b0006 0xde15f85e1062a 0x228c03d827905fd))) (q (q (w 0x22cc02f801d0456 0x10040098489006e 0x17840178a19057e 0x21d47ac801f1112) (w 0xc48580050016 0x3374712801c8027 0x16bc3668913090e 0x24f4002800b1e9e)) (q (w 0x4e00984df0006 0x27c200ec3f903e1 0x13341e8848505b6 0x7e00980050016) (w 0x82017c48506ad 0x303c0aa839d13aa 0x16c44448007206a 0x55c1c486728043)))) (q (q (q (w 0x84016857902e2 0x27c426181070b62 0x23ac026810f090a 0x133443a8011003a) (w 0x7c01782a91422 0xc00580050026 0x76009800507a2 0x1c440438a3f1fa5)) (q (w 0xc475804d123e 0x2224266800b10ea 0x160200fc8d9126e 0x7c44aa8b0f0bbe) (w 0x13400f80568043 0xc008801d0042 0x4c26680050016 0x17840df83208023))) (q (q (w 0x1400984cd0022 0x80418140058006 0x1c02f8a0b02aa 0x2dc62588eb1216) (w 0xa0c00285d90e0e 0x1e0a3800b10ea 0xc09284cd0321 0x141da85d90016)) (q (w 0x273c00388a28023 0x142ec82570022 0x3a842438984800f 0xadc46382310606) (w 0x247c2ec819311b2 0x228c0058875076a 0x1c45980050336 0x42003c003127a))))) (q (q (q (q (w 0x2c2318083029e 0x1c4444011800a 0x137c0c840078022 0xc23185e7024a) (w 0x4600a80050016 0x242c00886471111 0x1c494800b10ea 0xf22008c0151166)) (q (w 0x17940924013839a 0x1400584e3016e 0x4c02b401d802a 0x23ac00884cd07ca) (w 0x140038015003a 0xc05280030016 0x163348c228007 0x1e1798b7916d9))) (q (q (w 0x24ec4598b3510e9 0x4601283348017 0x78a009c10701f1 0x210c222843b06ee) (w 0x564248a7710a2 0x19f40e084190e71 0x10e44a5401d8d02 0x7600e86810b82)) (q (w 0x33aa00fc24b0e25 0x3541c3402180ca 0xbe38181f91a4e 0xb201bc3390421) (w 0x6b40d584291d22 0x35bc0d68c22807f 0x52c02e404199ae 0x10e3568851133a)))) (q (q (q (w 0x220a00ec71b0039 0x36c40380c5084e 0x1162d781ad1b1a 0xc5a023c33d1e6d) (w 0x1a944ac404981ce 0x3b240d58f1105d6 0x10342958ebb0a26 0x12e243803707da)) (q (w 0x3f22026c97b1a89 0xeac01186a5071a 0x14e031897a80a3 0x15e000814d0855) (w 0x1d2a02dc65702dd 0x1d0c38a81610346 0x32a42358abf0fc2 0xec402d89291542))) (q (q (w 0x2e246c3858900b2 0x2044396854d096a 0x215428d851914ee 0x1ac4426884910a6) (w 0x15c48f835b06f2 0xa6448580011226 0x24ec33a887511b2 0xd2410c40578006)) (q (w 0x2ae43044059835a 0x9bc61a899d02aa 0x29fc25982730ff2 0x2f4c011842f18d6) (w 0x32405e890b18fe 0x14dc083902b091e 0x3043b782e719ca 0x8c449d80270696)))))) (q (q (q (q (q (w 0x16e00182091252 0x1c9202ec00301b9 0x17e247902b0b66 0x35ec3098b3318d5) (w 0x1ab44258a350b66 0xb402f893b00ba 0x3a8c02d824900b2 0x144a02ec0031ece)) (q (w 0x123c5d9805d0ab2 0x92402c802d081a 0x16e7518f6700b6 0xdcc1438bb710e9) (w 0xe741b28be513f6 0x12dc5138c0f0446 0x144c28a8f671276 0xfec015848f081a))) (q (q (w 0x39c6bd805b1166 0xfb42ca80e101ca 0x23f4751893d1e9a 0x4ac0e5405d8006) (w 0x23aa030c0031276 0x28d44518aa5001e 0x2e4439587f504f6 0x174513805500f2)) (q (w 0x184c47e8061096e 0x35ec4c6885701ce 0x14dc48583ed0b2a 0x156448f84530052) (w 0x17c247840d0a26 0x3a8c49d8f670056 0x24f47a6805b1166 0x24f47a685b30006)))) (q (q (q (w 0xe4c0a28ca8801f 0x184c47e8ad5154a 0x16546bd8857018e 0x28d440885830b66) (w 0x247c356884b10a6 0x145444485370ab2 0x10341f6800f0a26 0x19d449d84370ca6)) (q (w 0x3a8c247893d1e9a 0x31ac259400f8006 0x123c66d405b8a6e 0x156457d8d7680bb) (w 0xdc42d98001001e 0x6dc4b0805a801f 0xdc4007803705ce 0x242c0008f671276))) (q (q (w 0x27ea02dc00300ba 0x9ec29b8a7f07de 0x8c445188b306e2 0x17e001893b045e) (w 0x16c17681ad2055 0x174007803706e2 0x220a02dc0011ece 0x1860d68ff30866)) (q (w 0x184815805f1215 0xdc4007803700b6 0x47b385b3081e 0xde02e851511fa) (w 0x3aec025852b01dd 0x47b3805d006e 0xec41e88c8e806f 0x8c3098fc88097))))) (q (q (q (q (w 0x1b841ce842f0b6e 0x214451a899d0096 0x24f449d86ad1096 0x420785b31ece) (w 0x3040408003126e 0x16cc0008f67017e 0x134174404b881e 0x8a47f986111bba)) (q (w 0xdc42b6902b035a 0x47b3804b006e 0xba201bc40f0b66 0x104c0d581d703fa) (w 0x12e1298fb91fbe 0x215c7dc800f0161 0x47b3804b100a 0xe6a007c3710b66))) (q (q (w 0x17c17381b7025e 0x3c080810911fa 0x3d9c49d83710a6e 0x103c2d985150002) (w 0xc01b890b091e 0x1b841d48e64801f 0x1c9c25988eb0762 0x242c247891f1eb2)) (q (w 0x1ab44248a77126e 0x12e00180011276 0x62406f839f1251 0x149447e8a85073a) (w 0x21444ce804b1f72 0x16cc28a893b0d5a 0x140c01b848f081e 0x3040408003001e)))) (q (q (q (w 0x16cc207800f017e 0x2222007c0011ece 0x554139817f032e 0x20fc2e186af0cfa) (w 0x265c51a89c310a2 0x75430985b7102e 0x10bc0118fc903a2 0x24a400b86e1073a)) (q (w 0x141c05f866308aa 0x92449b862f0b66 0x47b3893b0182 0x100c2db40178006) (w 0x212c4288a35133a 0x1abc118907c806f 0x377425b86dd0097 0x184c219862d006e))) (q (q (w 0x19940fe8ff31252 0x24ec1248017005a 0x3d9c2d985070182 0x3b1a00bc0030002) (w 0x141c2d98017182e 0x5e0008f67017e 0x103c247800f0a21 0xde0018096801f)) (q (w 0x29540d680db1251 0xe6c60783b1005a 0x28d44ce85b7073a 0x24dc01b884b10a2) (w 0x38143b0861317a6 0x16cc06080bf002e 0x3d9c007848f081e 0x6000893d0002))))))) (q (q (q (q (q (q (w 0x3e14089690d69 0x3a8c0aa8e2311b2 0x4459893b0856 0x27444d140178006) (w 0xd8c611404d9216 0x1e00386f70d22 0x42158ea3009a 0x19c032894c80b7)) (q (w 0xb421b8f1d1216 0x15402d834f06a2 0x26744b28a7704ba 0x2144424816502c6) (w 0x236414086b5001e 0x10ac75180171c42 0x449d89291166 0x35f448540178006))) (q (q (w 0x55412c800700b7 0xc640a6891f1226 0x1e000842b1d46 0x2884221883b0c95) (w 0x212453b800714b6 0xa0435a8323064a 0x3a842fb8e2111b2 0x24ec33a842b1d46)) (q (w 0x24a400b80030002 0x176c0ae40079166 0x28d447e85b70312 0x212c1178de51632) (w 0x5ec7079031043e 0x236431186131276 0x42158ea3066e 0x308c79b40178006)))) (q (q (q (w 0x96c6c383191216 0x244c751896514ee 0xec44ed81550002 0x35446e18dd518ae) (w 0x236414080171112 0x53419b85af123e 0x10ac75188b3000e 0x189431180011276)) (q (w 0x37941af40078006 0x2aac2799031005a 0x8c449d85af1cea 0x4751842b1ade) (w 0xa840d340178006 0x35c0d68b2302ea 0x37945278cd70082 0xc118893b2062))) (q (q (w 0x29dc02a805a8083 0x1ab4155884904d6 0x10402c8c2300ae 0x1bbc48f868f002e) (w 0xd346b78d67078a 0x10ac75180070462 0x448986131276 0xc312862317a6)) (q (w 0x21244b28e98800f 0x5e001893b0d6a 0xd54020c18911f9 0x3a8c0b587131406) (w 0x5a202cc0030856 0x94326877b13c6 0x1644858067002e 0x16dc68b825d00aa))))) (q (q (q (q (w 0x4cc51a884312ca 0x3c42588511092 0x10dc14086b51032 0xd4419e802d11b2) (w 0x3a842fb8319069e 0x24ec49b842b1d46 0x1bda007c0030002 0x5e00186ef003e)) (q (w 0x1c459800f1d46 0x4015801f8c26 0x6c0a088a280b3 0x24ec0a5906b0042) (w 0x176001890b1166 0x23ac0878c850329 0x173c110817b0bc6 0x17449485af008e))) (q (q (w 0x35f41ec88750762 0x204469e8d8701e6 0x214c421899d14ee 0xde435688511092) (w 0x24dc2158ea3123e 0xac01488b31276 0xd7400089131216 0x1c0c1df40298006)) (q (w 0x3c75180590052 0x184c00380011166 0x6c02040298056 0x23644518875205e) (w 0x1abc140827b050e 0xa42dc899710a2 0x4459893b0856 0x24ec55180030c26)))) (q (q (q (w 0x1bda014c0030c26 0x3a8c01580291846 0x1c00088b3001e 0x3c453940298c26) (w 0x2594510825f04b6 0x1abc0ff884902aa 0x40c4494827b042e 0x7ac1ae80451146)) (q (w 0xb42b081ad0e26 0x3a8c0b5899b0dee 0x244c49d86d50856 0xc00789370002) (w 0xf8c2d9897e8057 0x201c2158027035a 0x184c00388b3001e 0x400f40418002))) (q (q (w 0x13412e401f8082 0x1cf43d9833304b6 0x1b547508833048e 0x2674421835d1226) (w 0xef4642813a808b 0x228c00481410292 0xf6400a8a0700ca 0xde40818d871afa)) (q (w 0x24a40178047123e 0x242c2158ea3008a 0x25944f6885101d2 0x214c408884914ee) (w 0x4489893b0b72 0xc4258a350b6e 0x26001893b0d5e 0x228c50381030ded)))))) (q (q (q (q (q (w 0xb400f800904f6 0x3c014802b0082 0x184c2158ea31166 0x449d8007126e) (w 0x258402d40098006 0x4d411b8c2300aa 0xa4414e891f2062 0x10ac11889131276)) (q (w 0x3e00180011d46 0x5c01380c50451 0x241a68d6f001e 0x10ac7518007100e) (w 0x3302003c6130002 0x102c01640098006 0x182c0d68ea306a2 0x400386090856))) (q (q (w 0x3c37b8ea2801f 0x281c451400f8002 0x56140827b11b2 0x1822007c5b3001d) (w 0x10ac2d9860b007e 0x5d200fc001000e 0x9c41e6871300ae 0x9e0018231144a)) (q (w 0x7a46758141026d 0x1aa411788a304f6 0x22cc03289a30b86 0x7c2de89d1004e) (w 0x3a404d83970342 0x182422780b106a2 0x2594428899d1096 0x29dc25a891f1b0e)))) (q (q (q (w 0x244c49d890b1092 0x308c12582150a6e 0x10ac2d9860b035a 0x3c00380011d46) (w 0xdfc00b401f8006 0x5cc0c785dd031a 0x8e200bc23105aa 0x228c14685dd1fa6)) (q (w 0xc146f288d90e26 0x367400b835f05de 0x85400f89290b9e 0x101401183911276) (w 0x2c407e83510356 0x308c1258609089e 0x1c2d9860b035a 0x3c0008ea30856))) (q (q (w 0x1ab4001884b1472 0x131a003c0031276 0xb248358095000a 0x198449482310362) (w 0x3e00181970332 0xee40d882570209 0x3d1c776890b20d6 0x7947e98147001e)) (q (w 0x1cb411c8d69087a 0x21540aa8a39133a 0x2a44510884b10a2 0x36944518eb5051a) (w 0xbbc7648de511b2 0x3a4334862f0856 0x24ec328893712f6 0x475186611252))))) (q (q (q (q (w 0x10141cb80070c0e 0x25f443a400f8006 0x1d2401a88fd0066 0x2ac83580211aae) (w 0x58c0b2899d087a 0x24510885110aa 0x131c451890b04f6 0x8bc05780ff1166)) (q (w 0xb941748cd71a16 0x181c1c68397001e 0x25ec1a880e90c5e 0x1984494893b0856) (w 0xc0008ea3000e 0x349c3c481b0801f 0xea447e8043123e 0x25ec49d890b20d6))) (q (q (w 0x228c32889371252 0x19a40bc88b317ee 0x244c36a839d0376 0x475180070cc2) (w 0x31c0ee40178006 0x132c08f805111d6 0x214447e8843133a 0x1b443a800b1fee)) (q (w 0x12bc0028eed097a 0x25ec07486690c5e 0x19844948651126e 0xe743538ea3000e) (w 0x22cc11788a304f6 0x449d842b0462 0x3cfc21e400b8006 0x22cc13d800b002e)))) (q (q (q (w 0x8bc11881cb1146 0x198449d862f0856 0x3c0008ea3000e 0x214400440178006) (w 0x1984317843d133a 0x7e0008ea3000e 0x21544d18d57129d 0x122447e80091442)) (q (w 0x41ac1dc83a70736 0x18bc49d827b003e 0x1984494897b01d2 0x44858ea3000e) (w 0x23c13840278006 0xc317893b04d6 0xec00c8ccc8053 0x29dc25a825d0e92))) (q (q (w 0x253c51a884312ca 0x212442a81651346 0x24510884b10a2 0xe9c1cd848911fa) (w 0x24ec00f906b0772 0x24a44bd80e90c5e 0x1c32889370cc2 0x1044000890b1d46)) (q (w 0x1c0c05340198006 0x21d41c18cf10036 0x9cc140828711b2 0x22cc01388a30032) (w 0x3dc77680230052 0xb9c05780ff0176 0x25ec1a886691276 0x1c33089290856)))))))) (q (q (q (q (w 0x6e00180011d46 0x5600180151275 0x544598ab31c65 0x24ec215862f04e6) (w 0x3a8c00386611252 0x387200ac0030002 0x30fc0b381130186 0x94008877b1456)) (q (w 0x274446c81e50e86 0x267453b872d06da 0x212442a8155146a 0x24510884b10a2) (w 0x1c46e588751216 0x1b54750810700d6 0x25ec07486670c5e 0x24a449d8651126e))) (q (q (w 0x22cc17780070cc2 0xc0008ea31226 0x25ec1a888b30052 0x1c33089290856) (w 0x2ba2004c0011d46 0x288442483b91346 0x18bc29b86b71052 0x1c33089291276)) (q (w 0xc000890b1d46 0x7e09088748023 0x341ae8085013a 0x1d0c3d987310666) (w 0x1941dc825d0e7a 0x1d74055843d14e2 0x214c0b2899d12ca 0x1abc51088511092)))) (q (q (q (w 0x18bc36a8ea11a4a 0x10ac4bd835101d2 0x1c33089291276 0x4489890b1d46) (w 0x42c001810d0022 0xd443348eed0022 0x3a8c215800712f6 0x3fd4048400d8002)) (q (w 0xeac1d388fd11d6 0xc208893b073a 0x6427f8068804b 0x941cd848d1216) (w 0x58c69284e9046a 0x29dc4258a351442 0x21444ce843d1092 0x24a449d862f0d5e))) (q (q (w 0x1c4bd8d270cc2 0xc00089131d46 0x66404a8ffe804b 0x37945fb81b1032e) (w 0x5e46938da5004a 0x3494444866904ae 0x1944215897b001e 0x1c33089290c5e)) (w 0xc000893b1d46 0x4f 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1925339),(1,249),(2,1148549312391405783),(3,1949931),(4,1058449828226727990),(5,8707921666914129584307),(6,8670861512042170744887),(7,129208187183302),(8,1058468522340319287),(9,8302025743848535482519),(10,15771844665),(11,8707921676259978272939),(12,4766925870440994965800720357842970),(13,71032730740516769729233068),(14,33618529645827212922709689531346907352610048819228),(15,123705863954456),(16,255041944849050336551080542231),(18,4766925873765540969740959513772087),(19,39050778454826858094194822840448385079),(20,8818399451779626614887),(24,1878015339741216787),(27,376),(36,995401083450196140),(37,1693456276309565561),(38,108211479392282677266931735),(39,65289853518031810450391192),(41,77682892826207030642688150),(45,1540348726815186966),(69,881501563356358177856818610215),(78,77078171643962242459238590),(85,886398317388792801721483247634),(97,213312839983132),(104,4464607518426269229111),(152,58035449946522308326932629),(165,1612350795918270511),(182,8302034750497564967062),(190,9408789843228736577690),(217,544982288719847443),(229,111063963566259),(245,869299194237984938),(289,15168364722),(306,64382716246792943017574548),(385,234),(437,1148536666665304238),(533,1786042),(542,196828017311814),(597,1116998272919437369),(908,26374062098),(913,224855362748446),(929,213860246470686),(1027,16108069021),(1057,3481969),(1202,3383607),(1213,140203773485214),(1230,3481959),(1252,544968544019193876),(1280,544968543952085028),(1296,544996034964029478),(1306,3416421),(1308,3416373),(1339,3383639),(1635,11363464596172608577555),(1683,140202833617055),(1707,15975263202939601338387),(1748,27985281092),(1760,1062978719843983530),(1778,112162871140533),(1790,8597038522895112151190),(1872,1785983),(1873,2080986),(1892,112163139592379),(1909,122060220711062),(1910,1148536115768443030),(1955,842270998262964375),(2020,8707921672961711890605),(2045,1657386792661942317)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1846902 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x9c48f824300b5 0x154357884914ee 0xb6400a8009001a 0x183c7e480170036) (w 0x244c49d842b001e 0x2aa006c0030002 0x21444ce800f8296 0x3a4317890b0d6e)) (q (w 0x24ec328893712f6 0x3a8c00386611252 0x228a00bc0030002 0xa0413d88d90602) (w 0x26744288036804f 0x198431783b1087a 0xae0008ea3000e 0x24ec215822f0095))) (q (q (w 0x24ea016c0030002 0x52013c003004e 0x22cc1188dfd01fe 0x10ac4bd8351004e) (w 0x1c32886610bde 0x5600180011d46 0x10ac45982310011 0x12a447e40098002)) (q (w 0x1dc00784eb007a 0xbe01982571216 0xbc01ac4d106d5 0x19a43178107013a) (w 0x10ac4bd835101d2 0x194449b86611252 0xac0008ea3000e 0x331c00f402f8006)))) (q (q (q (w 0x44007810b013a 0x8ec0178eed1216 0x101451c899d1d92 0x183c4258851071a) (w 0xb5416b802d1146 0x19a431786a7045e 0x10ac4bd835101d2 0x19842f68929126e)) (q (w 0x475180070ca2 0x3400a800905de 0x99200fc0030056 0xf443a88fd0242) (w 0x242a017c033198e 0x27401780ab1dd6 0x17bc2f6802b01d2 0x243178a2102ca))) (q (q (w 0x21444ce884b1472 0x10ac4bd83510d5e 0x194400a88a31392 0x1c33089291276) (w 0xc17780011d46 0x1c0028010805f 0xc2002c0011d46 0x22c05983a50076)) (q (w 0x11a433d8ffb0186 0x1d0c3e487e50eda 0x3c01083b90e46 0x4651a816502c6) (w 0x1044008816d1215 0xbc2be82351bca 0x210c4ce8005013a 0x2884068884b10a2))))) (q (q (q (q (w 0x3a431788d90d5e 0x24dc215897b06a2 0xac48989291276 0x194433085ed07ae) (w 0x240008ea3000e 0x3702008c003002a 0x1bc41bd805305b2 0xd440088ec9000a)) (q (w 0x3a8c003842b12f6 0x3400a80090002 0x267400e40118056 0x59401c81491086) (w 0x28844e48a0110a2 0x9404e401d8d5e 0x24015842b06a2 0x3a8c003897b020e))) (q (q (w 0x12b2012c0030002 0xf400988fd07d6 0x25ec03b801709d6 0x1c32886610bda) (w 0xc12b80011d46 0x4c44e4809d006a 0x946f288a30092 0x2417785ed0cd2)) (q (w 0x3d1c30381ab01fe 0x25ec1a8802b020e 0x24ec32880150856 0x475180070cc2) (w 0x7438c40138006 0xccc20888a30f62 0x4c1ae8ec90602 0x58c0b2896504ba)))) (q (q (q (w 0x1543578a211092 0x54004801f0022 0x18bc36a8ea105de 0x24dc215897b01d2) (w 0x5ec48989291276 0x1984015800d0bde 0x475180070ca2 0x29dc02d40098006)) (q (w 0x349c424800b123e 0x5f4303802d0736 0x15407f82e905ce 0x10ac4bd83511226) (w 0x475180070056 0x13451040118012 0x9ec4ce8a7700b6 0x22cc4288849123e))) (q (q (w 0x10ac118802d1a4e 0x24a449d897b0c5e 0x244c75180070cc2 0x6a009c0030002) (w 0xb9400ac1ab0c0e 0x19a477680130037 0xac215897b06a2 0x240008ea3000e)) (q (w 0x540f540118022 0xac00888a3045e 0x1c4bd83510012 0x46000842b1d46) (w 0x25ec1a8802b0035 0x42158ea3000e 0x5c0d988fc8027 0x72c1ce800b0752)))))) (q (q (q (w 0xac00685ed1276 0x3a8c00386510cc2 0x4411784ab1146 0x2400982311166) (w 0x2e00180010856 0xcc26e8265009d 0x3c6ab803111fa 0x3dc776890b0042)) (q (w 0xba405780ff0176 0x1404e800b0c0e 0x3444ce816302ca 0x212c42888551442) (w 0xb445184ab1166 0x4c353822f0462 0x17bc004801111b2 0x19a4317800d0bda))) (q (q (w 0x10ac4bd835101d2 0x24a449d8651126e 0x475180070cc2 0x36a2001c0030056) (w 0xb40e5884b073a 0x1c2fe86130056 0x19a47768018800b 0x8c05785fd0056)) (q (w 0x9c328880703ae 0x3d1c17680291166 0x1417286611252 0x25ec1a880030bfe) (w 0x42158ea3000e 0x3030b66 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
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
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z956 := (m.upC 19 0 [18, 23, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1475 := (m.lowC 28 1 [29, 30, 24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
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
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2292 := (m.upC 44 0 [46, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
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
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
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
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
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
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h52 h58 h59 h61 h62 h64 h81 h97 h114 h122 h123 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u97 (R u65 Z23 65) 97)
  have u67 := (R u97 (R u65 Z27 65) 97)
  have u73 := (R u97 (R u65 Z32 65) 97)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u33 := (R u97 Z1640 97)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3749,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1163,Z1880,Z2736⟩,⟨⟨(R Z550 u44 44),Z4037,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1382,(R Z2061 u72 72),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4124,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1508,Z2304,Z3299⟩,⟨(R Z973 u52 52),Z1635,Z2450,Z3510⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3783,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1204,(R u70 Z1935 70),(R Z2777 u62 62)⟩,⟨⟨Z570,Z4060,Z570,Z570⟩,Z1404,Z2161,Z2911⟩,⟨⟨Z772,Z4146,Z772,Z772⟩,Z1538,(R Z2353 u62 62),Z3327⟩,⟨Z1004,(R u50 Z1707 50),Z2479,Z3574⟩⟩,⟨⟨⟨Z434,Z3828,Z434,Z434⟩,(R Z1295 u58 58),(R u7 Z1976 7),Z2817⟩,⟨⟨Z622,Z4085,Z622,Z622⟩,Z1420,(R Z2219 u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨(R u50 Z854 50),Z1566,Z2387,Z3380⟩,⟨(R u6 Z1076 6),(R u97 Z1773 97),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3618⟩⟩,⟨⟨⟨Z486,Z3881,Z486,Z486⟩,(R Z1347 u59 59),Z2022,Z2843⟩,⟨⟨(R u70 Z674 70),Z4105,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1471,Z2262,Z3231⟩,⟨Z911,Z1595,Z2414,Z3441⟩,⟨(R u7 Z1120 7),(R (R Z1824 u44 44) u52 52),Z2682,Z3689⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3758,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1176,(R u97 Z1889 97),(R Z2747 u125 125)⟩,⟨⟨Z554,(R (R Z4046 u62 62) u126 126),Z554,Z554⟩,Z1386,(R u121 (R u97 Z2098 97) 121),Z2892⟩,⟨⟨(R u71 Z732 71),Z4129,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1513,Z2317,Z3309⟩,⟨Z978,Z1639,(R (R Z2460 u44 44) u64 64),Z3517⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3789,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1213 u72 72),(R u70 Z1944 70),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨Z577,Z4066,Z577,Z577⟩,Z1408,(R Z2167 u122 122),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨Z784,(R (R Z4156 u62 62) u126 126),Z784,Z784⟩,Z1543,Z2359,Z3335⟩,⟨Z1034,(R u97 Z1721 97),Z2485,Z3579⟩⟩,⟨⟨⟨Z460,Z3858,Z460,Z460⟩,Z1307,(R u71 Z1993 71),Z2824⟩,⟨⟨(R u6 Z644 6),Z4090,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1424,Z2250,(R Z3103 u123 123)⟩,⟨(R u50 Z863 50),Z1571,Z2392,Z3386⟩,⟨(R u70 Z1091 70),Z1778,Z2621,Z3641⟩⟩,⟨⟨⟨(R Z495 u3 3),Z4015,(R Z495 u3 3),(R Z495 u3 3)⟩,(R Z1370 u123 123),(R Z2033 u8 8),Z2847⟩,⟨⟨Z686,Z4110,Z686,Z686⟩,(R Z1478 u125 125),Z2266,Z3247⟩,⟨(R Z921 u3 3),(R Z1613 u64 64),Z2419,Z3477⟩,⟨(R u7 Z1130 7),Z1834,Z2692,Z3708⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3762,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1190,Z1905,(R Z2752 u125 125)⟩,⟨⟨Z558,Z4050,Z558,Z558⟩,Z1390,Z2117,Z2900⟩,⟨⟨Z749,Z4137,Z749,Z749⟩,(R Z1530 u126 126),(R Z2327 u125 125),(R Z3314 u126 126)⟩,⟨Z987,(R u97 (R u65 Z1679 65) 97),Z2467,Z3550⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z3805,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u121 Z1255 121),(R u70 Z1950 70),Z2807⟩,⟨⟨Z586,Z4074,Z586,Z586⟩,Z1412,Z2188,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z791 u72 72),(R (R Z4160 u62 62) u126 126),(R Z791 u72 72),(R Z791 u72 72)⟩,Z1552,(R Z2379 u126 126),Z3351⟩,⟨(R (R Z1053 u69 69) u81 81),Z1746,(R u121 (R u97 Z2528 97) 121),Z3608⟩⟩,⟨⟨⟨(R (R Z469 u66 66) u73 73),Z3862,(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,(R Z1319 u122 122),(R u71 Z2000 71),Z2834⟩,⟨⟨(R u6 Z651 6),Z4096,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1449 u25 25),Z2254,(R u61 (R u57 Z3122 57) 61)⟩,⟨(R (R (R Z895 u66 66) u81 81) u114 114),Z1576,Z2401,Z3403⟩,⟨(R u70 Z1099 70),(R u97 Z1786 97),(R Z2642 u123 123),Z3652⟩⟩,⟨⟨⟨Z519,Z4027,Z519,Z519⟩,(R Z1374 u123 123),Z2042,Z2857⟩,⟨⟨(R u7 Z703 7),Z4114,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1482,Z2270,(R (R Z3260 u123 123) u125 125)⟩,⟨Z942,Z1619,Z2424,Z3491⟩,⟨(R u71 Z1146 71),Z1846,(R Z2696 u114 114),Z3715⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3776,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1196,(R u6 Z1921 6),(R u50 Z2759 50)⟩,⟨⟨Z564,Z4055,Z564,Z564⟩,Z1394,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2907⟩,⟨⟨Z758,Z4142,Z758,Z758⟩,Z1534,Z2331,Z3319⟩,⟨Z1000,(R u97 (R u65 Z1685 65) 97),Z2473,Z3568⟩⟩,⟨⟨⟨Z427,Z3823,Z427,Z427⟩,(R (R Z1291 u25 25) u58 58),(R u7 Z1965 7),Z2812⟩,⟨⟨(R Z604 u5 5),Z4079,(R Z604 u5 5),(R Z604 u5 5)⟩,Z1416,(R (R Z2195 u44 44) u59 59),Z3095⟩,⟨⟨Z845,Z4164,Z845,Z845⟩,Z1562,Z2383,Z3373⟩,⟨(R u6 Z1069 6),Z1763,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3614⟩⟩,⟨⟨⟨Z478,Z3868,Z478,Z478⟩,Z1339,Z2005,Z2838⟩,⟨⟨(R u70 Z667 70),(R (R Z4100 u62 62) u126 126),(R u70 Z667 70),(R u70 Z667 70)⟩,Z1462,Z2258,Z3211⟩,⟨Z902,Z1585,Z2410,Z3434⟩,⟨Z1105,Z1800,Z2678,Z3658⟩⟩,⟨⟨⟨(R Z525 u67 67),Z4032,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1378,Z2049,Z2869⟩,⟨⟨(R u71 Z717 71),Z4119,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1492,Z2275,Z3295⟩,⟨(R (R Z950 u67 67) u81 81),Z1627,Z2432,Z3501⟩,⟨(R u71 Z1153 71),Z1850,(R u61 Z2702 61),Z3721⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),Z3752,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u33 33)⟩,Z1170,(R u97 Z1883 97),Z2738⟩,⟨⟨(R Z551 u44 44),Z4038,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1383,(R Z2062 u72 72),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4126,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1509,Z2306,Z3300⟩,⟨(R Z975 u52 52),Z1636,(R (R Z2456 u44 44) u64 64),Z3512⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3784,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1207,(R u70 Z1938 70),Z2782⟩,⟨⟨Z574,(R (R Z4061 u62 62) u126 126),Z574,Z574⟩,Z1405,(R Z2164 u122 122),(R u121 Z2942 121)⟩,⟨⟨Z775,Z4153,Z775,Z775⟩,Z1539,(R Z2354 u62 62),Z3328⟩,⟨Z1005,(R u50 Z1710 50),Z2482,Z3575⟩⟩,⟨⟨⟨Z437,Z3829,Z437,Z437⟩,Z1298,(R u7 Z1977 7),Z2818⟩,⟨⟨(R (R Z627 u69 69) u73 73),Z4086,(R (R Z627 u69 69) u73 73),(R (R Z627 u69 69) u73 73)⟩,Z1421,(R Z2220 u123 123),(R (R Z3100 u122 122) u123 123)⟩,⟨Z856,Z1567,Z2388,Z3382⟩,⟨(R u6 Z1077 6),(R u97 Z1774 97),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3619⟩⟩,⟨⟨⟨Z487,Z3882,Z487,Z487⟩,Z1349,Z2023,Z2844⟩,⟨⟨(R u70 Z676 70),Z4107,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1475,Z2263,(R (R Z3236 u59 59) u64 64)⟩,⟨Z913,(R Z1609 u64 64),Z2415,Z3446⟩,⟨(R u7 Z1122 7),(R (R Z1825 u44 44) u52 52),Z2683,Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3759,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1178,(R u97 Z1890 97),(R Z2748 u125 125)⟩,⟨⟨Z555,Z4047,Z555,Z555⟩,Z1387,(R u121 Z2102 121),Z2893⟩,⟨⟨Z735,(R (R Z4130 u62 62) u126 126),Z735,Z735⟩,Z1518,(R Z2323 u125 125),Z3310⟩,⟨Z981,(R u97 (R u65 Z1670 65) 97),(R (R Z2461 u44 44) u64 64),Z3519⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3791,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1214 u72 72),(R u70 Z1946 70),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨Z578,Z4069,Z578,Z578⟩,Z1409,(R Z2168 u122 122),Z3052⟩,⟨⟨(R Z786 u72 72),Z4157,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1544,Z2360,Z3337⟩,⟨Z1039,(R u97 Z1724 97),Z2486,Z3591⟩⟩,⟨⟨⟨Z463,Z3859,Z463,Z463⟩,Z1312,(R u71 Z1994 71),Z2830⟩,⟨⟨(R u6 Z647 6),Z4091,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1426,Z2251,(R u61 (R u57 Z3116 57) 61)⟩,⟨(R Z866 u2 2),Z1572,Z2394,Z3388⟩,⟨(R u70 Z1093 70),Z1780,Z2626,Z3642⟩⟩,⟨⟨⟨Z506,Z4016,Z506,Z506⟩,(R Z1371 u123 123),(R Z2034 u8 8),Z2849⟩,⟨⟨(R u7 Z691 7),(R (R Z4111 u62 62) u126 126),(R u7 Z691 7),(R u7 Z691 7)⟩,(R Z1479 u125 125),Z2267,Z3257⟩,⟨Z929,Z1616,Z2420,Z3479⟩,⟨(R u71 Z1139 71),Z1837,Z2693,Z3710⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3763,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1191,(R u6 Z1912 6),Z2753⟩,⟨⟨Z559,Z4051,Z559,Z559⟩,Z1391,Z2135,Z2902⟩,⟨⟨Z751,(R (R Z4138 u62 62) u126 126),Z751,Z751⟩,(R Z1531 u126 126),(R Z2328 u125 125),(R Z3316 u126 126)⟩,⟨Z990,(R u97 (R u65 Z1681 65) 97),Z2469,Z3563⟩⟩,⟨⟨⟨Z421,Z3810,Z421,Z421⟩,(R (R Z1263 u73 73) u81 81),(R u70 Z1951 70),Z2808⟩,⟨⟨Z587,(R (R Z4075 u62 62) u126 126),Z587,Z587⟩,Z1413,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u1 Z795 1),Z4161,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1558,(R Z2380 u126 126),Z3352⟩,⟨(R (R Z1056 u69 69) u81 81),Z1751,(R u121 (R u97 Z2531 97) 121),Z3610⟩⟩,⟨⟨⟨(R (R Z472 u66 66) u73 73),Z3863,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,(R Z1320 u122 122),(R u71 Z2002 71),Z2835⟩,⟨⟨(R u6 Z653 6),Z4097,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1455,Z2255,(R u61 (R u57 Z3123 57) 61)⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),Z1578,Z2406,Z3410⟩,⟨(R u70 Z1100 70),Z1789,(R Z2644 u123 123),Z3653⟩⟩,⟨⟨⟨(R (R Z521 u67 67) u73 73),Z4028,(R (R Z521 u67 67) u73 73),(R (R Z521 u67 67) u73 73)⟩,Z1375,Z2043,Z2858⟩,⟨⟨(R u7 Z704 7),Z4115,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1483,Z2271,(R Z3261 u125 125)⟩,⟨(R (R Z945 u67 67) u81 81),Z1620,Z2425,Z3496⟩,⟨(R u71 Z1148 71),Z1847,(R Z2697 u114 114),Z3716⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3778,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1198,(R u6 Z1923 6),(R u50 Z2760 50)⟩,⟨⟨Z566,Z4057,Z566,Z566⟩,Z1395,(R (R Z2143 u44 44) u58 58),Z2908⟩,⟨⟨(R Z760 u8 8),Z4143,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1535,Z2333,Z3320⟩,⟨Z1001,(R u97 Z1687 97),Z2474,Z3569⟩⟩,⟨⟨⟨Z428,Z3825,Z428,Z428⟩,(R (R Z1292 u25 25) u58 58),(R u7 Z1967 7),Z2813⟩,⟨⟨Z609,Z4080,Z609,Z609⟩,Z1417,Z2214,Z3096⟩,⟨⟨Z847,(R (R Z4165 u62 62) u126 126),Z847,Z847⟩,Z1563,Z2384,Z3375⟩,⟨(R u6 Z1071 6),(R (R Z1768 u3 3) u33 33),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3615⟩⟩,⟨⟨⟨Z480,Z3871,Z480,Z480⟩,(R (R Z1344 u25 25) u59 59),Z2011,Z2839⟩,⟨⟨(R u70 Z668 70),Z4101,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1465,Z2259,(R u61 Z3225 61)⟩,⟨Z903,Z1586,Z2411,Z3436⟩,⟨Z1110,Z1803,Z2679,Z3661⟩⟩,⟨⟨⟨(R (R Z526 u67 67) u73 73),Z4033,(R (R Z526 u67 67) u73 73),(R (R Z526 u67 67) u73 73)⟩,Z1379,Z2051,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u71 Z720 71),Z4120,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1493,Z2276,Z3296⟩,⟨Z951,Z1629,Z2433,Z3505⟩,⟨(R u71 Z1155 71),Z1851,(R Z2723 u49 49),Z3722⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3756,Z141,Z141⟩,Z1172,(R u97 Z1884 97),Z2739⟩,⟨⟨(R Z552 u44 44),Z4040,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1384,(R u121 Z2093 121),Z2890⟩,⟨⟨(R u71 Z729 71),Z4127,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1510,Z2309,Z3307⟩,⟨(R Z976 u52 52),Z1637,(R (R Z2458 u44 44) u64 64),Z3514⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3786,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R Z1210 u72 72),(R u70 Z1940 70),Z2783⟩,⟨⟨Z575,Z4063,Z575,Z575⟩,Z1406,Z2165,(R u121 Z2943 121)⟩,⟨⟨Z777,Z4154,Z777,Z777⟩,Z1540,Z2356,Z3331⟩,⟨(R Z1025 u5 5),(R (R Z1715 u2 2) u33 33),Z2483,Z3577⟩⟩,⟨⟨⟨Z440,Z3830,Z440,Z440⟩,Z1301,(R u7 Z1978 7),Z2819⟩,⟨⟨(R (R Z628 u69 69) u73 73),Z4087,(R (R Z628 u69 69) u73 73),(R (R Z628 u69 69) u73 73)⟩,Z1422,(R Z2221 u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨(R u50 Z858 50),Z1569,Z2389,Z3384⟩,⟨(R u70 Z1086 70),(R u97 Z1775 97),(R (R Z2617 u49 49) u52 52),Z3620⟩⟩,⟨⟨⟨Z490,Z3883,Z490,Z490⟩,Z1350,Z2025,Z2845⟩,⟨⟨(R u70 Z677 70),Z4108,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1476 u125 125),Z2264,Z3245⟩,⟨Z916,(R Z1610 u64 64),Z2416,Z3469⟩,⟨(R u7 Z1127 7),Z1830,Z2690,Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3760,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1181,Z1892,(R Z2750 u125 125)⟩,⟨⟨Z556,Z4048,Z556,Z556⟩,Z1388,(R u121 (R u97 Z2104 97) 121),Z2894⟩,⟨⟨Z739,Z4131,Z739,Z739⟩,Z1519,(R Z2325 u125 125),(R Z3311 u126 126)⟩,⟨Z984,(R u97 (R u65 Z1673 65) 97),Z2464,Z3524⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3792,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u121 Z1246 121),(R u70 Z1947 70),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z579,Z4072,Z579,Z579⟩,Z1410,(R Z2169 u122 122),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z787 u72 72),Z4158,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1546,Z2362,Z3339⟩,⟨Z1045,Z1730,Z2487,Z3598⟩⟩,⟨⟨⟨Z466,Z3860,Z466,Z466⟩,(R Z1317 u122 122),(R u71 Z1997 71),Z2832⟩,⟨⟨(R u6 Z648 6),Z4092,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1428,Z2252,(R u61 (R u57 Z3117 57) 61)⟩,⟨Z882,Z1573,Z2395,Z3390⟩,⟨(R u70 Z1095 70),(R u97 Z1783 97),Z2630,Z3645⟩⟩,⟨⟨⟨Z507,Z4017,Z507,Z507⟩,(R Z1372 u123 123),Z2038,Z2850⟩,⟨⟨(R u7 Z694 7),Z4112,(R u7 Z694 7),(R u7 Z694 7)⟩,(R Z1480 u125 125),Z2268,(R (R Z3258 u123 123) u125 125)⟩,⟨Z931,Z1617,Z2421,Z3488⟩,⟨(R u71 Z1142 71),Z1839,(R Z2694 u114 114),Z3712⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3764,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1193,(R u6 Z1918 6),(R u50 Z2754 50)⟩,⟨⟨Z561,Z4052,Z561,Z561⟩,Z1392,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2903⟩,⟨⟨Z752,Z4139,Z752,Z752⟩,(R Z1532 u126 126),Z2329,Z3317⟩,⟨Z998,(R u97 (R u65 Z1682 65) 97),Z2470,Z3564⟩⟩,⟨⟨⟨Z424,Z3816,Z424,Z424⟩,Z1269,Z1952,Z2809⟩,⟨⟨Z593,Z4077,Z593,Z593⟩,Z1414,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u1 Z804 1),Z4162,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1560,(R Z2381 u126 126),Z3353⟩,⟨Z1057,Z1752,(R u50 Z2560 50),Z3611⟩⟩,⟨⟨⟨Z474,Z3864,Z474,Z474⟩,(R Z1321 u122 122),(R u71 Z2003 71),Z2836⟩,⟨⟨(R u70 Z661 70),Z4098,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1459,Z2256,(R u61 (R u57 Z3124 57) 61)⟩,⟨Z898,Z1579,Z2408,Z3427⟩,⟨(R u70 Z1102 70),(R Z1797 u67 67),(R Z2645 u123 123),Z3654⟩⟩,⟨⟨⟨(R (R Z522 u67 67) u73 73),(R (R Z4030 u62 62) u126 126),(R (R Z522 u67 67) u73 73),(R (R Z522 u67 67) u73 73)⟩,Z1376,Z2045,Z2859⟩,⟨⟨(R u7 Z706 7),Z4117,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1486,Z2272,(R Z3262 u123 123)⟩,⟨(R (R Z947 u67 67) u81 81),Z1622,Z2427,Z3498⟩,⟨(R u71 Z1150 71),Z1848,(R Z2699 u114 114),Z3718⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3780,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1200,(R u6 Z1924 6),(R u50 Z2765 50)⟩,⟨⟨Z567,Z4058,Z567,Z567⟩,Z1402,Z2154,Z2909⟩,⟨⟨(R Z761 u8 8),Z4144,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1536,Z2340,Z3321⟩,⟨Z1002,Z1693,Z2475,Z3570⟩⟩,⟨⟨⟨Z431,Z3826,Z431,Z431⟩,(R (R Z1293 u25 25) u58 58),(R u7 Z1971 7),Z2814⟩,⟨⟨Z610,Z4082,Z610,Z610⟩,Z1418,(R Z2217 u123 123),Z3097⟩,⟨⟨(R u50 Z849 50),(R (R Z4167 u62 62) u126 126),(R u50 Z849 50),(R u50 Z849 50)⟩,Z1564,Z2385,Z3376⟩,⟨(R u6 Z1073 6),(R (R Z1769 u3 3) u33 33),Z2594,Z3616⟩⟩,⟨⟨⟨Z481,Z3875,Z481,Z481⟩,(R (R Z1345 u25 25) u59 59),Z2016,Z2840⟩,⟨⟨(R u70 Z670 70),Z4102,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1466,Z2260,(R u61 Z3226 61)⟩,⟨Z905,Z1587,Z2412,Z3437⟩,⟨(R u7 Z1116 7),(R (R Z1820 u44 44) u52 52),Z2680,Z3663⟩⟩,⟨⟨⟨Z527,Z4034,Z527,Z527⟩,Z1380,Z2054,(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u71 Z721 71),(R (R Z4121 u62 62) u126 126),(R u71 Z721 71),(R u71 Z721 71)⟩,(R Z1505 u62 62),(R u61 Z2279 61),Z3297⟩,⟨Z952,Z1633,Z2435,Z3508⟩,⟨(R u71 Z1156 71),Z1852,Z2729,Z3724⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z3757,Z161,Z161⟩,Z1174,Z1886,Z2742⟩,⟨⟨(R Z553 u44 44),Z4044,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1385,(R u121 Z2096 121),Z2891⟩,⟨⟨(R u71 Z730 71),Z4128,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1512,Z2311,Z3308⟩,⟨(R Z977 u52 52),Z1638,(R Z2459 u64 64),Z3515⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3787,(R u71 Z311 71),(R u71 Z311 71)⟩,(R Z1212 u72 72),(R u70 Z1941 70),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z576,Z4064,Z576,Z576⟩,Z1407,(R Z2166 u122 122),(R u121 Z2944 121)⟩,⟨⟨Z781,Z4155,Z781,Z781⟩,Z1541,Z2357,Z3333⟩,⟨Z1032,(R u97 Z1720 97),Z2484,Z3578⟩⟩,⟨⟨⟨Z459,Z3854,Z459,Z459⟩,Z1303,(R u71 Z1988 71),Z2823⟩,⟨⟨Z633,(R (R Z4088 u62 62) u126 126),Z633,Z633⟩,Z1423,(R Z2222 u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨(R u50 Z860 50),Z1570,Z2390,Z3385⟩,⟨(R u70 Z1089 70),Z1777,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3632⟩⟩,⟨⟨⟨Z493,Z3884,Z493,Z493⟩,Z1365,Z2028,Z2846⟩,⟨⟨(R u70 Z679 70),Z4109,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1477 u125 125),Z2265,Z3246⟩,⟨(R Z919 u3 3),(R Z1612 u64 64),Z2418,Z3472⟩,⟨(R u7 Z1129 7),Z1832,Z2691,Z3707⟩⟩⟩,⟨⟨⟨⟨Z187,Z3761,Z187,Z187⟩,(R Z1184 u8 8),(R u97 Z1895 97),(R Z2751 u125 125)⟩,⟨⟨Z557,Z4049,Z557,Z557⟩,Z1389,(R u121 (R u97 Z2107 97) 121),Z2896⟩,⟨⟨Z746,Z4132,Z746,Z746⟩,(R Z1529 u126 126),(R Z2326 u125 125),(R Z3312 u126 126)⟩,⟨Z986,(R u97 (R u65 Z1676 65) 97),Z2466,Z3546⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3803,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1249 121),(R u70 Z1949 70),Z2806⟩,⟨⟨Z580,Z4073,Z580,Z580⟩,Z1411,Z2170,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R Z789 u72 72),Z4159,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1547,Z2368,Z3341⟩,⟨(R (R Z1051 u69 69) u81 81),(R (R Z1745 u66 66) u114 114),(R u121 Z2525 121),Z3602⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u73 73),Z3861,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,(R Z1318 u122 122),(R u71 Z1999 71),Z2833⟩,⟨⟨(R u6 Z650 6),Z4094,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u61 Z1437 61),Z2253,(R u61 (R u57 Z3118 57) 61)⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),Z1575,Z2399,Z3401⟩,⟨(R u70 Z1097 70),(R u97 Z1784 97),(R Z2641 u123 123),Z3651⟩⟩,⟨⟨⟨Z510,Z4019,Z510,Z510⟩,(R Z1373 u123 123),Z2040,Z2855⟩,⟨⟨(R u7 Z695 7),Z4113,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1481,Z2269,(R (R Z3259 u123 123) u125 125)⟩,⟨Z933,Z1618,Z2422,Z3489⟩,⟨(R u71 Z1144 71),Z1842,(R Z2695 u114 114),Z3713⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3775,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1194,(R u6 Z1920 6),Z2756⟩,⟨⟨Z563,Z4053,Z563,Z563⟩,Z1393,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2906⟩,⟨⟨Z755,Z4141,Z755,Z755⟩,(R Z1533 u126 126),Z2330,Z3318⟩,⟨Z999,(R u97 (R u65 Z1684 65) 97),Z2472,Z3566⟩⟩,⟨⟨⟨Z425,Z3817,Z425,Z425⟩,Z1286,Z1958,Z2811⟩,⟨⟨(R Z602 u5 5),Z4078,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1415,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R (R Z814 u25 25) u49 49),(R (R Z4163 u62 62) u126 126),(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1561,Z2382,Z3372⟩,⟨(R u6 Z1060 6),Z1754,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3613⟩⟩,⟨⟨⟨Z477,Z3866,Z477,Z477⟩,Z1322,(R u71 Z2004 71),Z2837⟩,⟨⟨(R u70 Z664 70),Z4099,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1460,Z2257,(R (R u61 Z3129 61) u62 62)⟩,⟨Z900,Z1581,Z2409,Z3432⟩,⟨(R u70 Z1103 70),Z1799,(R Z2646 u123 123),Z3656⟩⟩,⟨⟨⟨(R (R Z524 u67 67) u73 73),Z4031,(R (R Z524 u67 67) u73 73),(R (R Z524 u67 67) u73 73)⟩,Z1377,Z2048,Z2862⟩,⟨⟨(R u71 Z714 71),Z4118,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1487,Z2274,(R (R Z3263 u123 123) u125 125)⟩,⟨(R (R Z948 u67 67) u81 81),Z1626,Z2430,Z3500⟩,⟨(R u71 Z1152 71),Z1849,Z2700,Z3719⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3782,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1202,(R u6 Z1925 6),(R u50 Z2766 50)⟩,⟨⟨Z569,Z4059,Z569,Z569⟩,Z1403,Z2156,Z2910⟩,⟨⟨Z771,(R (R Z4145 u62 62) u126 126),Z771,Z771⟩,Z1537,Z2342,Z3323⟩,⟨Z1003,(R u50 Z1705 50),Z2477,Z3572⟩⟩,⟨⟨⟨Z433,Z3827,Z433,Z433⟩,(R (R Z1294 u25 25) u58 58),(R u7 Z1973 7),Z2815⟩,⟨⟨Z616,Z4084,Z616,Z616⟩,Z1419,Z2218,Z3098⟩,⟨(R u50 Z852 50),Z1565,Z2386,Z3378⟩,⟨(R u6 Z1074 6),(R (R Z1772 u3 3) u33 33),Z2613,Z3617⟩⟩,⟨⟨⟨Z484,Z3880,Z484,Z484⟩,(R (R Z1346 u25 25) u59 59),Z2019,Z2841⟩,⟨⟨(R u70 Z673 70),Z4103,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1468,Z2261,(R u61 Z3227 61)⟩,⟨Z907,Z1589,Z2413,Z3439⟩,⟨(R u7 Z1118 7),(R (R Z1823 u44 44) u52 52),Z2681,Z3670⟩⟩,⟨⟨⟨Z530,Z4035,Z530,Z530⟩,Z1381,(R Z2059 u72 72),(R Z2883 u64 64)⟩,⟨⟨(R u71 Z723 71),Z4123,(R u71 Z723 71),(R u71 Z723 71)⟩,(R Z1506 u62 62),(R u61 Z2292 61),Z3298⟩,⟨Z956,Z1634,Z2439,Z3509⟩,⟨Z1158,(R (R Z1874 u5 5) u33 33),Z2730,Z3746⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
