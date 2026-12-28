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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 14631206964) (lf 286725) (lf 286725)) (lf 106114751783081) (lf 5436465223) (lf 1153058409375531192)) (node (node (lf 116558702772373) (lf 15705309280) (lf 116558702772373) (lf 116558702772373)) (lf 35737953443865) (lf 119311441764553) (lf 3162407)) (node (lf 6375612447) (lf 35738356211759) (lf 123709890961617) (lf 3408225)) (node (lf 10920724719606218145828) (lf 14295867589) (lf 131957302050988) (lf 10200743943))) (node (node (node (lf 110512261243017) (lf 12886425664) (lf 110512261243017) (lf 110512261243017)) (lf 33538930286629) (lf 53331750395977) (lf 141304358904001)) (node (lf 117659959230615) (lf 136902151184565) (lf 123709622395033) (lf 3506485)) (node (lf 53330676293661) (lf 140200551866543) (lf 23891312676) (lf 3539303)) (node (lf 8560118009301034107016) (lf 15503909063) (lf 140203907735727) (lf 12885426193))) (node (node (node (lf 1695889) (lf 126456722931776) (lf 1695889) (lf 1695889)) (lf 1499191) (lf 14430150867) (lf 3449251)) (node (lf 101715631349897) (lf 105015911276715) (lf 53332555767885) (lf 3522881)) (node (lf 3020234789) (lf 106115691421873) (lf 136904835915945) (lf 3473785)) (node (lf 12685025453) (lf 128107668906181) (lf 1657386792661942320) (lf 16644186232))) (node (node (node (lf 1220629) (lf 131955623329876) (lf 1220629) (lf 1220629)) (lf 35737953558581) (lf 8117540287063797563540) (lf 3260687)) (node (lf 4093878293) (lf 4094074925) (lf 1008927827197329564) (lf 3424597)) (node (lf 88858040197222780681601030) (lf 1630405) (lf 1071986469458690250) (lf 11274616837)) (node (lf 11745452199) (lf 6241787981) (lf 15168323762) (lf 100066832859176)))) (node (node (node (node (lf 172037) (lf 131953475846196) (lf 172037) (lf 172037)) (lf 132503030833321) (lf 7449731143) (lf 208914457788476)) (node (node (lf 47830433718291) (lf 131956831289446) (lf 47830433718291) (lf 47830433718291)) (lf 106115288719541) (lf 136904298930391) (lf 3408169)) (node (lf 10805829787) (lf 106115691405495) (lf 123709622460577) (lf 3514795)) (node (lf 10920724719606218129416) (lf 56630151028807) (lf 62129856897103) (lf 14362001415))) (node (node (node (lf 9887797121271134814212) (lf 1786042) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1387141674337476628) (lf 101553901283135817486237712) (lf 141303956119745)) (node (lf 31338296188951) (lf 106115288604825) (lf 8265118743802991411352) (lf 3424567)) (node (lf 123708011454623) (lf 7084410014100092207262) (lf 196819964190790) (lf 3342703)) (node (lf 102266259734699) (lf 44535120453701) (lf 140203773485263) (lf 14228267092))) (node (node (node (lf 113261375897744) (lf 116561655005256) (lf 113261375897744) (lf 113261375897744)) (lf 1396149973103861782) (lf 1761491) (lf 3383707)) (node (lf 7969822186296669536392) (lf 7010609527555859234970) (lf 6510321693) (lf 3342661)) (node (lf 99517413531813) (lf 141300197744801) (lf 132506789159081) (lf 3219847)) (node (lf 15906349229) (lf 8560226109437932765320) (lf 141303419363537) (lf 98966247473176))) (node (node (node (lf 46732801122323) (lf 123159664394326) (lf 46732801122323) (lf 46732801122323)) (lf 35737953558569) (lf 990910679573102740) (lf 3227925)) (node (lf 10537361557) (lf 106115557187757) (lf 53332690001999) (lf 3359063)) (node (lf 100617059377319) (lf 1728711) (lf 1071985919098699946) (lf 12885426181)) (node (lf 16040452263) (lf 7315628109) (lf 25233924152) (lf 14631108648)))) (node (node (node (node (lf 188423) (lf 109963377180726) (lf 188423) (lf 188423)) (lf 8855234388183685070992) (lf 13893198023) (lf 17181958334)) (node (node (lf 47832446984211) (lf 2081002) (lf 47832446984211) (lf 47832446984211)) (lf 106115288719529) (lf 136903762043033) (lf 3178801)) (node (lf 12819095707) (lf 106115691372719) (lf 1153045214430625952) (lf 3457381)) (node (lf 128104984289445) (lf 13893181639) (lf 132507192090855) (lf 2080775))) (node (node (node (lf 1417373) (lf 16107651184) (lf 1417373) (lf 1417373)) (lf 103915996995733) (lf 132505178595529) (lf 1157564758318907584)) (node (lf 10330428900450345582600) (lf 7084382990303170461848) (lf 121510733439131) (lf 3277117)) (node (lf 8264866511433774596240) (lf 35738356260913) (lf 1071984270166999238) (lf 3457393)) (node (lf 3288703013) (lf 12101424440460528091144) (lf 8855513644349823500462) (lf 1786001))) (node (node (node (lf 401425) (lf 126457259802696) (lf 401425) (lf 401425)) (lf 101717107859607) (lf 186923151433796) (lf 3178765)) (node (lf 120409073885339) (lf 846779546229620890) (lf 123709890978005) (lf 3424585)) (node (lf 1368103) (lf 141300197728417) (lf 1080992019110232232) (lf 3473789)) (node (lf 4228259887) (lf 120410416455883) (lf 9445818464107210014896) (lf 109961363914776))) (node (node (node (lf 46732801187861) (lf 17047404630) (lf 46732801187861) (lf 46732801187861)) (lf 66524279136297) (lf 188022797295638) (lf 3424537)) (node (lf 12684894365) (lf 106115557138605) (lf 1843297) (lf 3539287)) (node (lf 100067236446375) (lf 1017928978064261316) (lf 7584194605) (lf 1785861)) (node (lf 35737416622121) (lf 14027432133) (lf 141303956185305) (lf 131952670539816)))) (node (node (node (node (lf 40134926082057) (lf 15704965174) (lf 40134926082057) (lf 40134926082057)) (lf 12550840499) (lf 1712209) (lf 141304358969585)) (node (lf 118209782161559) (lf 136901614297257) (lf 136903762026697) (lf 3375413)) (node (lf 53328528793625) (lf 140200686117023) (lf 1925347) (lf 3408231)) (node (lf 8560118009301034123428) (lf 127007486189767) (lf 140203907735783) (lf 12080783412))) (node (node (node (lf 647215) (lf 116561118134336) (lf 647215) (lf 647215)) (lf 846777897163571348) (lf 132506252353741) (lf 3195139)) (node (lf 119307817394327) (lf 9150449853405299277976) (lf 120960977551514) (lf 3375425)) (node (lf 1351717) (lf 11806208975238779568176) (lf 136905372803303) (lf 3375481)) (node (lf 11611234469) (lf 128106595147973) (lf 62129856716849) (lf 15436226662))) (node (node (node (lf 1450129) (lf 117661971955796) (lf 1450129) (lf 1450129)) (lf 828762948696850582) (lf 121510599237829) (lf 3326221)) (node (lf 1286173) (lf 35738221977629) (lf 121510733455517) (lf 3211601)) (node (lf 56628540153895) (lf 9445602264933595545760) (lf 131407546245291) (lf 57349)) (node (lf 7449600047) (lf 14698537163) (lf 9445818463007429755056) (lf 15704719384))) (node (node (node (lf 117108525703317) (lf 16107913328) (lf 117108525703317) (lf 117108525703317)) (lf 66524816023605) (lf 118761685926038) (lf 3277089)) (node (lf 14832607389) (lf 864795044787617948) (lf 1585320401457348640) (lf 3211615)) (node (lf 1384489) (lf 5704884293) (lf 892973) (lf 16107044869)) (node (lf 91880723694654925561987088) (lf 15906480325) (lf 140754200363224) (lf 105565196386356))))) (node (node (node (node (node (lf 286739) (lf 123157382692916) (lf 286739) (lf 286739)) (lf 132503030849705) (lf 6376005711) (lf 893021)) (node (node (lf 116560313417877) (lf 131956428636256) (lf 116560313417877) (lf 116560313417877)) (lf 66524816023593) (lf 136903762043093) (lf 3227943)) (node (lf 4228112407) (lf 35738356211743) (lf 141302345474265) (lf 3440993)) (node (lf 10920688686960707141640) (lf 117111747322053) (lf 130307833036972) (lf 1523719))) (node (node (node (lf 92369178460297) (lf 13423296584) (lf 92369178460297) (lf 92369178460297)) (lf 31339638464533) (lf 62128917192781) (lf 141304358772929)) (node (lf 117659959279767) (lf 101716973658265) (lf 136904298930329) (lf 3522869)) (node (lf 53330676293657) (lf 140200551866527) (lf 195720318058532) (lf 3162479)) (node (lf 102816082665643) (lf 127008023109831) (lf 140203773485287) (lf 12886089792))) (node (node (node (lf 1433759) (lf 15705047104) (lf 1433759) (lf 1433759)) (lf 31339772698647) (lf 14698586323) (lf 3482023)) (node (lf 6789122479188201341064) (lf 105015911276699) (lf 6510321749) (lf 3547567)) (node (lf 3557105701) (lf 106115691421857) (lf 128108608430249) (lf 3506553)) (node (lf 15906250925) (lf 128107668971721) (lf 1657386792527724592) (lf 2080785))) (node (node (node (lf 29138736029715) (lf 136353669906516) (lf 29138736029715) (lf 29138736029715)) (lf 31339772813353) (lf 990910679573217428) (lf 3293455)) (node (lf 6241361941) (lf 4094074909) (lf 1008927827197264028) (lf 3473749)) (node (lf 88859811084653856798556166) (lf 1663173) (lf 1071986469458690218) (lf 12080021509)) (node (lf 12819226795) (lf 7315529805) (lf 2039929) (lf 12483625000)))) (node (node (node (node (lf 303109) (lf 17047126068) (lf 303109) (lf 303109)) (lf 132504104607917) (lf 7449862223) (lf 141304358887615)) (node (node (lf 30238650343447) (lf 17047535718) (lf 30238650343447) (lf 30238650343447)) (lf 101717107974313) (lf 123709622509721) (lf 3424553)) (node (lf 10805829783) (lf 106115691405487) (lf 1153045214430691536) (lf 3375461)) (node (lf 97318121824421) (lf 56630687899719) (lf 62129856897071) (lf 1785863))) (node (node (node (lf 1286289) (lf 15033909344) (lf 1286289) (lf 1286289)) (lf 1387139475112755220) (lf 114912858317001) (lf 141303419248833)) (node (lf 10330428900450345598996) (lf 136902151184553) (lf 9150562459341049888920) (lf 3473719)) (node (lf 106113677893785) (lf 9371810785588483047582) (lf 196819964190758) (lf 3375473)) (node (lf 128654538801323) (lf 40136939708425) (lf 140203773485231) (lf 14362001425))) (node (node (node (lf 1187857) (lf 117661166649416) (lf 1187857) (lf 1187857)) (lf 1396146674501730326) (lf 1794259) (lf 3178761)) (node (lf 7969822190145161576584) (lf 855787295844221098) (lf 6241820749) (lf 3227975)) (node (lf 11544101029) (lf 141300197728441) (lf 136904835670185) (lf 3391869)) (node (lf 8707709976289488486564) (lf 8560262138234951729288) (lf 141303419347177) (lf 100065759117336))) (node (node (node (lf 29139004497941) (lf 126458199326806) (lf 29139004497941) (lf 29139004497941)) (lf 35737953558553) (lf 1761367) (lf 3277077)) (node (lf 12684861595) (lf 106115557187741) (lf 53332690001951) (lf 3408215)) (node (lf 127005338443943) (lf 1859783) (lf 1941613) (lf 13422362629)) (node (lf 16040583343) (lf 14027432139) (lf 25233924152) (lf 123156577386536)))) (node (node (node (node (lf 319495) (lf 14631223350) (lf 319495) (lf 319495)) (lf 8855301943827497320592) (lf 16040714443) (lf 140754603065534)) (node (node (lf 47832447049751) (lf 17047617648) (lf 47832447049751) (lf 47832447049751)) (lf 106115288719513) (lf 123709622493385) (lf 3211569)) (node (lf 12819095703) (lf 106115691372703) (lf 1153045214162190496) (lf 3506533)) (node (lf 128104447385737) (lf 14430052551) (lf 140203907735787) (lf 10200743953))) (node (node (node (lf 1679517) (lf 16644522104) (lf 1679517) (lf 1679517)) (lf 99517816152213) (lf 132506252353743) (lf 1157561459784024256)) (node (lf 88520954929301) (lf 9150449853405433594024) (lf 121510733373595) (lf 3244351)) (node (lf 8265006124671624773776) (lf 35738356162593) (lf 1071984270166999206) (lf 3482023)) (node (lf 4094009381) (lf 1477220814650114056) (lf 9372026984762097385646) (lf 15033171985))) (node (node (node (lf 663569) (lf 15705112648) (lf 663569) (lf 663569)) (lf 105015642742935) (lf 186923151433748) (lf 3195149)) (node (lf 120409073901723) (lf 855786745484361882) (lf 123709890977997) (lf 3457353)) (node (lf 30239321546787) (lf 141300197630113) (lf 1117020816129196200) (lf 3506557)) (node (lf 7449485359) (lf 129206509478091) (lf 8892402629997261095088) (lf 117657945423896))) (node (node (node (lf 83417800140907063963435012) (lf 15034171488) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 66524279136281) (lf 188022327394326) (lf 3473689)) (node (lf 14832378013) (lf 106115557138589) (lf 53332689952801) (lf 3195229)) (node (lf 126455515512999) (lf 1613893) (lf 7584194637) (lf 15033171973)) (node (lf 62126769446959) (lf 14832771277) (lf 141303956185273) (lf 17047027752)))) (node (node (node (node (lf 79790579942186610048679940) (lf 131953610063926) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 12550856883) (lf 53331750412361) (lf 141304358969569)) (node (lf 118209782210711) (lf 136901614297241) (lf 119311307448473) (lf 3391797)) (node (lf 53330676293663) (lf 105015911309487) (lf 7315431461) (lf 3424615)) (node (lf 8560081976655523119240) (lf 127008023060679) (lf 132507192058063) (lf 12215001142))) (node (node (node (lf 9961593105864873607174) (lf 117660629778496) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 828761849185206420) (lf 132506252353737) (lf 3219847)) (node (lf 119309428007063) (lf 105016045559987) (lf 990912328639266970) (lf 3408193)) (node (lf 2751766563) (lf 11806208975238779568160) (lf 132506789404873) (lf 3408249)) (node (lf 12684992683) (lf 128107132035271) (lf 1657386792662171728) (lf 1916945))) (node (node (node (lf 1712273) (lf 14631469140) (lf 1712273) (lf 1712273)) (lf 855785096552431766) (lf 121510599237781) (lf 3162383)) (node (lf 2214830101) (lf 4362575925) (lf 123709890928845) (lf 3342673)) (node (lf 56628003266595) (lf 9445602264933595480224) (lf 130307900137643) (lf 139269)) (node (lf 11879702699) (lf 129207314800843) (lf 1859795) (lf 131951596797976))) (node (node (node (lf 117110136316053) (lf 16644784248) (lf 117110136316053) (lf 117110136316053)) (lf 31339638497305) (lf 972895731106496662) (lf 3178789)) (node (lf 1302559) (lf 851282596235411612) (lf 12986944728738600452128) (lf 3318163)) (node (lf 22542605918217) (lf 11953868503918762827780) (lf 132507057873101) (lf 16643981317)) (node (lf 91882494582086001678942224) (lf 15906611405) (lf 140754200363192) (lf 109963242962996))))) (node (node (node (node (node (lf 1161947396767268868) (lf 126455917625396) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 132504104607919) (lf 7449747535) (lf 892989)) (node (node (lf 1237015) (lf 17047486560) (lf 1237015) (lf 1237015)) (lf 66524816023577) (lf 119311441764505) (lf 3326247)) (node (lf 6375596055) (lf 1432179870104141854) (lf 123709890961569) (lf 3473761)) (node (lf 10920724715757726105608) (lf 116561924391109) (lf 131957301805228) (lf 12885426183))) (node (node (node (lf 109961364504713) (lf 14228602964) (lf 109961364504713) (lf 109961364504713)) (lf 33538661720085) (lf 62128917192777) (lf 141303956250849)) (node (lf 1253401) (lf 136901614280873) (lf 136903761928345) (lf 3359031)) (node (lf 87045020344130017658339344) (lf 140200551833775) (lf 1892455) (lf 3211631)) (node (lf 129205167038635) (lf 1035945575865450695) (lf 131407411994831) (lf 13422362641))) (node (node (node (lf 1695903) (lf 136352327729216) (lf 1695903) (lf 1695903)) (lf 34638307581975) (lf 1745107) (lf 3514795)) (node (lf 7969714099905612644488) (lf 105015911211163) (lf 53332555767837) (lf 3195205)) (node (lf 3557138469) (lf 106115691389105) (lf 136905372803273) (lf 3539321)) (node (lf 12684992677) (lf 8560262142083443769540) (lf 141303419363561) (lf 2080913))) (node (node (node (lf 46730922074131) (lf 17047388244) (lf 46730922074131) (lf 46730922074131)) (lf 31339772813337) (lf 972894631594852500) (lf 3326223)) (node (lf 6241624093) (lf 11658630518499183001628) (lf 995415378645057692) (lf 3490133)) (node (lf 88859811120685952419553286) (lf 1859781) (lf 1071986469458493610) (lf 12214255621)) (node (lf 16040452267) (lf 6241755205) (lf 3080313) (lf 109962437656616)))) (node (node (node (node (lf 565253) (lf 12483739702) (lf 565253) (lf 565253)) (lf 132504104607913) (lf 14027448523) (lf 17181958382)) (node (node (lf 47830836387863) (lf 16108044400) (lf 47830836387863) (lf 47830836387863)) (lf 101717107974297) (lf 136903762043081) (lf 3457321)) (node (lf 12819112095) (lf 106115691405471) (lf 1013430876934635680) (lf 3391845)) (node (lf 128105521160359) (lf 56630687948871) (lf 1648379043718479918) (lf 15033171975))) (node (node (node (lf 1417361) (lf 15436562534) (lf 1417361) (lf 1417361)) (lf 11363464596172608667668) (lf 132505178595533) (lf 1157564758855909600)) (node (lf 10330428896601853558792) (lf 136902151184537) (lf 9150593986187843141784) (lf 3506487)) (node (lf 123708011454617) (lf 9371806279240076607646) (lf 196819494158374) (lf 3408241)) (node (lf 128655344124075) (lf 44535120437257) (lf 140203773452495) (lf 14362484822))) (node (node (node (lf 139273) (lf 14631370824) (lf 139273) (lf 139273)) (lf 11437260579666835849238) (lf 1744981) (lf 3211529)) (node (lf 7969822190145161560200) (lf 855787295844221082) (lf 6241820701) (lf 3375433)) (node (lf 12080971941) (lf 106115557105825) (lf 1117024664621465800) (lf 3416479)) (node (lf 1433647) (lf 8560262142083443769480) (lf 141303419314385) (lf 12483493912))) (node (node (node (lf 46731190542357) (lf 15705227350) (lf 46731190542357) (lf 46731190542357)) (lf 66524816023607) (lf 52232641372183) (lf 3375385)) (node (lf 14832345243) (lf 103916399665325) (lf 1576312652513787934) (lf 3424599)) (node (lf 127005875314855) (lf 1728715) (lf 925805) (lf 14227767301)) (node (lf 8781505959783715651750) (lf 14832738507) (lf 25233924152) (lf 126455112319016)))) (node (node (node (node (lf 581639) (lf 123157516910646) (lf 581639) (lf 581639)) (lf 8855301943827497287824) (lf 16040714439) (lf 140754603065534)) (node (node (lf 100615985504407) (lf 17047683192) (lf 100615985504407) (lf 100615985504407)) (lf 136902151184567) (lf 136904298930389) (lf 3309873)) (node (lf 855771900802187414) (lf 140200686117047) (lf 15772475619) (lf 3539301)) (node (lf 101716705222793) (lf 15503794375) (lf 132507192090831) (lf 10201735192))) (node (node (node (lf 1679533) (lf 2080954) (lf 1679533) (lf 1679533)) (lf 103915996881045) (lf 123709085556937) (lf 3162371)) (node (lf 101715094462613) (lf 9150449853405433594008) (lf 120960977617098) (lf 3277119)) (node (lf 8265006124671490523280) (lf 35738222010417) (lf 1044962122311188646) (lf 3506545)) (node (lf 7315365933) (lf 1477224663142154248) (lf 9372022478413690945710) (lf 15033573472))) (node (node (node (lf 1187977) (lf 131954818023496) (lf 1187977) (lf 1187977)) (lf 855785096552530086) (lf 186922681532436) (lf 3244301)) (node (lf 102265185861787) (lf 1548349) (lf 123709890977949) (lf 3490121)) (node (lf 56627600613411) (lf 7121298999747529801888) (lf 1117024664621220008) (lf 3539325)) (node (lf 4228243495) (lf 14698520779) (lf 9445818464107209818288) (lf 14630977560))) (node (node (node (lf 83418980732527781374738436) (lf 15436824678) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 35737953542185) (lf 1540282755446259734) (lf 3490073)) (node (lf 12684861589) (lf 864795044787683500) (lf 53332555735073) (lf 3277149)) (node (lf 126456052383911) (lf 5167980613) (lf 7584194605) (lf 15435874309)) (node (lf 62126769446957) (lf 15906513101) (lf 141303956054201) (lf 100067638165556)))) (node (node (node (node (lf 79791760533807327459983364) (lf 136351656640566) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 102266796671155) (lf 62127843434569) (lf 141304358969537)) (node (lf 100066162573463) (lf 106115288703145) (lf 136903762026649) (lf 3424565)) (node (lf 35736342732825) (lf 105015911309471) (lf 23891640388) (lf 3457383)) (node (lf 8560118005452542083208) (lf 14430101703) (lf 132507192058031) (lf 1523729))) (node (node (node (lf 1302673) (lf 14631305280) (lf 1302673) (lf 1302673)) (lf 846776247694688404) (lf 8265082710607389065360) (lf 3350935)) (node (lf 119307817394325) (lf 105016045559963) (lf 120410617757850) (lf 3440961)) (node (lf 3020202019) (lf 11806208975238511067168) (lf 132506789404841) (lf 3424633)) (node (lf 15906218155) (lf 119310502125705) (lf 1657386792662171696) (lf 1917073))) (node (node (node (lf 1543675923) (lf 126458065109076) (lf 1543675923) (lf 1543675923)) (lf 855784546461073558) (lf 121510330671253) (lf 3211535)) (node (lf 4093911069) (lf 4362575917) (lf 123709890928797) (lf 3375445)) (node (lf 56628540137507) (lf 9445602264933327044768) (lf 131407411962027) (lf 1187845)) (node (lf 11879702695) (lf 15772377291) (lf 1859763) (lf 17046896664))) (node (node (node (lf 117110136348821) (lf 2080986) (lf 117110136348821) (lf 117110136348821)) (lf 66524279119913) (lf 118211594469526) (lf 3195173)) (node (lf 2214846487) (lf 864795044384964764) (lf 1585320401457250336) (lf 3342687)) (node (lf 26940786647049) (lf 13758963909) (lf 132507057873069) (lf 2080773)) (node (lf 106114751783085) (lf 8707854109071898132676) (lf 140754200232120) (lf 116560312827956))))) (node (node (node (node (node (lf 73733) (lf 15704948788) (lf 73733) (lf 73733)) (lf 106114751766697) (lf 6375989319) (lf 761917)) (node (node (lf 30238247673875) (lf 15705358438) (lf 30238247673875) (lf 30238247673875)) (lf 66524279021593) (lf 123709622509769) (lf 3375401)) (node (lf 6375858207) (lf 1432179319744348190) (lf 141302345474209) (lf 3490145)) (node (lf 10920724719606218145800) (lf 1630279) (lf 1957999) (lf 13422362631))) (node (node (node (lf 109962438246537) (lf 14362820694) (lf 109962438246537) (lf 109962438246537)) (lf 1387141674337476644) (lf 101553310987325458780586000) (lf 141303956250817)) (node (lf 18143619768329) (lf 136901614280857) (lf 9150593986187843240136) (lf 3408183)) (node (lf 106113677910169) (lf 140200551833759) (lf 61029808136231) (lf 3285391)) (node (lf 129205167055019) (lf 1646665) (lf 131407411994799) (lf 13422960712))) (node (node (node (lf 1695919) (lf 17047224384) (lf 1695919) (lf 1695919)) (lf 1396149973103861798) (lf 14698602707) (lf 3547567)) (node (lf 7969822190145161576596) (lf 102816351084699) (lf 6510321741) (lf 3227973)) (node (lf 88253503491431971867082756) (lf 141300197744825) (lf 136905372803241) (lf 3187075)) (node (lf 15906218149) (lf 7969930299079227113608) (lf 132507192074449) (lf 92369177608216))) (node (node (node (lf 46731190509587) (lf 14631485526) (lf 46731190509587) (lf 46731190509587)) (lf 66524279136309) (lf 990909030104334484) (lf 3522835)) (node (lf 10805813403) (lf 106115557187765) (lf 1008927826794610844) (lf 3539285)) (node (lf 88859811120685952352403462) (lf 1663175) (lf 1062978719843958954) (lf 1523717)) (node (lf 12819226791) (lf 7315497029) (lf 25233924152) (lf 117659019165736)))) (node (node (node (node (lf 73735) (lf 105565330604086) (lf 73735) (lf 73735)) (lf 7084346957107568115856) (lf 16040730831) (lf 140754603065534)) (node (node (lf 47832447000599) (lf 16644915320) (lf 47832447000599) (lf 47832447000599)) (lf 136901614297269) (lf 119311441666201) (lf 3506473)) (node (lf 10671579287) (lf 140200686117051) (lf 1153045214430691488) (lf 3424613)) (node (lf 128104447402121) (lf 12027664488512367419398) (lf 1648378493358686254) (lf 1916935))) (node (node (node (lf 1679505) (lf 1917114) (lf 1679505) (lf 1679505)) (lf 101716973740181) (lf 123709085573321) (lf 1157564758855909568)) (node (lf 10330428900450345598984) (lf 136901614182553) (lf 9150593986187708924056) (lf 3522871)) (node (lf 7084274890716363292816) (lf 1581121) (lf 131407277777123) (lf 3441009)) (node (lf 1417261) (lf 1477224663142154308) (lf 140203773452463) (lf 1785873))) (node (node (node (lf 270353) (lf 123158724870216) (lf 270353) (lf 270353)) (lf 101717107957927) (lf 51132995510293) (lf 3227913)) (node (lf 1269787) (lf 855787295844155546) (lf 12839366271999003951132) (lf 3408201)) (node (lf 12081004709) (lf 141300197728433) (lf 1117024664621465768) (lf 3441021)) (node (lf 3288719399) (lf 8560262142083443753096) (lf 9445818464107210014928) (lf 105563317338136))) (node (node (node (lf 46732801155093) (lf 131955757547606) (lf 46732801155093) (lf 46732801155093)) (lf 31339772715033) (lf 188022797295686) (lf 3408153)) (node (lf 10805813397) (lf 103916399665309) (lf 1576312102153994270) (lf 3473751)) (node (lf 127005875364007) (lf 1859787) (lf 7584194637) (lf 14362001413)) (node (lf 1450033) (lf 15906480331) (lf 25233924152) (lf 15704850472)))) (node (node (node (node (lf 1122313) (lf 126456051843126) (lf 1122313) (lf 1122313)) (lf 12282405043) (lf 1071971074416656582) (lf 17114710206)) (node (lf 118208171548823) (lf 101717107875993) (lf 123709622493337) (lf 3326257)) (node (lf 1318945) (lf 140200686117039) (lf 1892579) (lf 3359079)) (node (lf 6789194545579406164104) (lf 118211393167559) (lf 132507192090799) (lf 11275477032))) (node (node (node (lf 112161730035856) (lf 109964048269376) (lf 112161730035856) (lf 112161730035856)) (lf 846777897163571364) (lf 132505178579145) (lf 3187075)) (node (lf 119307280507029) (lf 9150449853405433495704) (lf 120960977617050) (lf 3350935)) (node (lf 2617548835) (lf 35738221944865) (lf 1071983720075411622) (lf 3252619)) (node (lf 11879686315) (lf 1477224663142137864) (lf 1974385) (lf 15435874321))) (node (node (node (lf 1319057) (lf 17047289928) (lf 1319057) (lf 1319057)) (lf 855785096552530070) (lf 1531274456545656852) (lf 3260685)) (node (lf 119857371906203) (lf 35738221977645) (lf 121510733455565) (lf 3178833)) (node (lf 30239724216359) (lf 9445602264933595545776) (lf 131407546245323) (lf 3383707)) (node (lf 7449468967) (lf 129207314784459) (lf 9445818464106941382832) (lf 126454038577176))) (node (node (node (lf 99516339658901) (lf 1917146) (lf 99516339658901) (lf 99516339658901)) (lf 35737953542169) (lf 118761685926086) (lf 3522841)) (node (lf 14832345237) (lf 864795044787683484) (lf 1585320401457348688) (lf 3162463)) (node (lf 126456052433063) (lf 5704851525) (lf 893005) (lf 1916933)) (node (lf 62126769446953) (lf 14832738501) (lf 136904835801273) (lf 12483723316)))) (node (node (node (node (lf 79791760605864921497911300) (lf 17047142454) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 1482805) (lf 62128917192783) (lf 141304358904033)) (node (lf 117658348617879) (lf 106115288703129) (lf 136904298930377) (lf 3473717)) (node (lf 53328528777241) (lf 140200551866551) (lf 23891640356) (lf 3506535)) (node (lf 8560118009301034123400) (lf 15503843527) (lf 140203907735759) (lf 1523857))) (node (node (node (lf 1433745) (lf 123158187999296) (lf 1433745) (lf 1433745)) (lf 846777897163456660) (lf 8855446076609906966672) (lf 3416479)) (node (lf 101715094446217) (lf 103916399648923) (lf 1810525) (lf 3473729)) (node (lf 3557072931) (lf 11806208974138999439392) (lf 136904835915977) (lf 3449251)) (node (lf 11879686309) (lf 128107132035269) (lf 13577312605488510795824) (lf 16107315312))) (node (node (node (lf 1234000593027235859) (lf 15705210964) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 1515577) (lf 990910679573217476) (lf 3244303)) (node (lf 6241394717) (lf 4362575901) (lf 1008927827197329612) (lf 3391829)) (node (lf 56628540203047) (lf 9445602263833815416992) (lf 131407411765419) (lf 10200743941)) (node (lf 12819243183) (lf 5436448837) (lf 1728691) (lf 98967321215016))) (node (node (node (lf 98966516727957) (lf 126458870415456) (lf 98966516727957) (lf 98966516727957)) (lf 66524279119897) (lf 123709622509781) (lf 3227941)) (node (lf 4228128799) (lf 1564735) (lf 1585320401323032608) (lf 3375457)) (node (lf 89462576903014139050622984) (lf 14295834821) (lf 131957302051020) (lf 1187847)) (node (lf 132503030849709) (lf 1695823) (lf 136904768684216) (lf 117659824472116))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1fe6133826d0ff1 0x1fe440782790fe9 0x226613c880e912f 0x17b244dc07b0475) (w 0x1ec23245ed84da 0x227e0b68534913b 0x1d3a450c09908f5 0x197401d48a38c82)) (q (w 0x18e43a4865c914b 0x57c453c0050076 0xf641b848a982ba 0x227a456c3911157) (w 0xb9c166489f8bba 0xf6c25a48af8432 0x22ce38b85289163 0x1a9245ac1390a3d))) (q (q (w 0x1d1c32848b78eae 0x1445cc0290c6a 0x14641ee85669177 0x18d631a8004917b) (w 0xa431dc63b0ca5 0x12232ec65d117f 0x2214460c5ab0b52 0x1ed406983dd0ad2)) (q (w 0xda461c51910e6 0x158c2b481c907de 0x231e1ee8872918b 0x231c464c4bd10e5) (w 0x230c19182d30bbe 0x231c2b448cb910a 0x1ed444288cb1182 0x1241ed88729197)))) (q (q (q (w 0x1ed444283230642 0x230c46585dd05a6 0x232c2ed88c8919b 0x22e2461c8cd1186) (w 0x22ca45cc005028a 0x192436e48b38c92 0x233603484529197 0x233e31f86df08a5)) (q (w 0x1582468c5150bc1 0xdc25a88d387f6 0x34c06888c10a32 0x230c0d287b510e6) (w 0x1ba2460c8851192 0x11c422988c39196 0x91a464c08f00de 0xddc22848cb82b2))) (q (q (w 0x235e047824891ab 0x21ca46cc6430e21 0xb32460c8c10896 0x231c46048db861a) (w 0x231e19186169183 0x1c7246ec06108a5 0x24445448df8e66 0x1d3439d48e18126)) (q (w 0xb3a472c70d11c7 0xafc25b48e78346 0x230444048e98bbe 0xfbc0de80369183) (w 0x23b630c860c91d7 0x15a2477c1eb0091 0x105402448f18b22 0x105447748f38b5e))))) (q (q (q (q (w 0x1104241847891df 0x23de1bb852091eb 0x11ea47cc7570e2d 0x14fc24685350bb6) (w 0x10041db48fb8736 0xa3c12c48fd8766 0x1c47e48ff842e 0x238c34d48fd801a)) (q (w 0xeca480c5eb11c7 0x1b2a481c76b0716 0x14a2365c65f0e6e 0x24161c6846f0816) (w 0x1b4c32187410bdd 0x1b5632286d4920f 0x8ac3b149098766 0x1c34290490b8542))) (q (q (w 0x243e14a85fc921b 0x244600580090455 0x1d8a489c7390bdd 0x242c2fd49119222) (w 0x245e14a85fa922b 0x197c341c7370d05 0x43ac803b02ce 0x186c3be40018eb6)) (q (w 0x1d6631f890c82cf 0x1cfc397475b8e76 0x17aa48cc73d121b 0x23e439c491b91ca) (w 0x1a7a48fc529123b 0x248e290892191b2 0xa942ff49258456 0x24a63a686de924f)))) (q (q (q (w 0x1c24350492b8d9e 0x24be11586e5125b 0x1b8a498c61d0ef9 0x1154499c7110e66) (w 0x24de32286e4926b 0x24e610b828b04b1 0x18fc49dc73b0bd1 0x191c351493d8dbe)) (q (w 0x24fe26884b68d47 0x89a4a0c3dd0979 0x110c49f49439202 0x2516106835e927f) (w 0x251e220847f08f1 0x252610b828904ad 0x1a224a5c30f115d 0x2422a494d8eb2))) (q (q (w 0x112423c494f801a 0x17f24a9c48912a3 0x79c0b949558906 0x256647f894912af) (w 0x1d2a4adc4830bfd 0x257e39d895d8e9a 0x17ea4b0c5990c1d 0x25962a089638556)) (q (w 0x1d9a4b3c1850ec1 0xf6c25e4969861e 0x25b6321868c92d7 0x25be10b828f04ad) (w 0x14aa4b8c4550ed9 0x95a4b9c74111be 0xc7c3be49758436 0x8341ae49778ece)))))) (q (q (q (q (q (w 0x25ee2a3877892f3 0x1de24bec56d0a3d 0x6243ba81f70a72 0x25fe005800702b2) (w 0x1d824c0c54b124d 0x1dd42a5898382b2 0x151c4c18774930b 0x190439e49838a72)) (q (w 0x54447d8984930f 0x1a943ab86b891f7 0x26262a285f8930b 0x1d0c33ac7090ce9) (w 0x26363a6870c9317 0x23ec2fc498f8d9e 0x242c2fe48fb891a 0xedc21287789217))) (q (q (w 0x260e00680071306 0x245600580091229 0x242a4c8c74d0d35 0x17f2485c00b0012) (w 0x152c4b349938542 0x17f24b3c00b000e 0xe1c2944995851e 0x266629c85f8932f)) (q (w 0x13fc4cdc6410e05 0x267622b84250dc2 0x14c24cfc1e70091 0x16b430649a18736) (w 0x26964c686889347 0x1de40fb894d0311 0xa542a287610ed2 0x1c2fe85f90532)))) (q (q (q (w 0xb324a6c00d0016 0x14ca4d3c21b063e 0xc244ba49a982da 0x152c481877492eb) (w 0x240e006800712ca 0x1dac4d5c38b0a59 0x5440b6854b0eea 0x26be45186e0935b)) (q (w 0x26b41c589090e3d 0x228e451869c8e3f 0x1482484c3151291 0x1c344d6c00d0016) (w 0x179439d89b18c7e 0x26d649a88f69367 0x14b2345c73f0d15 0x244e48986490e2e))) (q (q (w 0x1d924dbc9a51359 0x1dac4a6896711f6 0x1c34686d30766 0x110423d8387001a) (w 0x1a7c48548fb8bf2 0x1152485c8fb0c86 0x8ac35086450dca 0x2c004890b0eda)) (q (w 0x242e4c98763001a 0x25ea4dcc4f5076d 0x6141db8761084a 0x3400580071306) (w 0x24544bdc6cf0d12 0x1d944b78910922b 0x18fc32286a1122a 0x24464a786df0dca))))) (q (q (q (q (w 0x18643bc84c31339 0x17f248ac00d0012 0x263c1db498384be 0x1de421289ad133b) (w 0x1d842fd89bb8a8e 0x97c00680070502 0x12343b584890ee6 0x9bc3b249bd9306)) (q (w 0x151c29c876112b2 0x1b3c1db84250ef2 0x130c22b86df0c7e 0x1dcc0068009000e) (w 0x1dac241876d0912 0x26f43b48983091a 0x1d824acc25f0bf6 0x25643b1827b1376))) (q (q (w 0x97c00680070bf6 0x12343b584890ee6 0x26c433749599306 0x2400381230162) (w 0x26c60b387729307 0x260e49887691306 0x190c36f88fb12e1 0x2433786730c7e)) (q (w 0x242c3b448fb801a 0x1c47d80b10246 0x1df247dc9830012 0x48c3b4891112d2) (w 0x1b7c31f866f0162 0x12343b6876b08aa 0x2400388fb0906 0x11e247dc983001a)))) (q (q (q (w 0x254c3b9490b888e 0x14642f048fb91f6 0x1dac48a877c9223 0x120c24687730eda) (w 0x2a44ac89510912 0x2a6042876f11f6 0x6240f8838b0001 0x1d8447e83b3030a)) (q (w 0x17f44a682990ed6 0x1a343b2800d0016 0x2c433986430da6 0x1da2000c0070012) (w 0x1d9400081f1921e 0x190c38889ac8003 0xcdc116869f0ce7 0x8b219bc00b0012))) (q (q (w 0x1a2431f869b05b6 0xa643b083370312 0x2c00480070bfa 0x40f889950ec6) (w 0x1c7c3ba40018eca 0x1c4c085410ed6 0x1d6436741f1801a 0x3400585fb1206)) (q (w 0xcde4bb896e845b 0x19bc05881231361 0x9dc115869b0c7e 0x24c43b483370ec6) (w 0x1a360058009000e 0x1da414a89750ecd 0x1db424a87730246 0x19bc37280b1129e))))))) (q (q (q (q (q (q (w 0x1a6c350863f0c8a 0x24003822b0002 0xcdc3b1868d0016 0x8b43b040018eca) (w 0x97c13b827b0ed2 0x1a3419b87630002 0x2a4047808d0eca 0x18f43324001810a)) (q (w 0x8b637e80a98076 0xcde10c82e7046d 0x251231ec7470ded 0xa744bc4665853a) (w 0x1a361c585288cdf 0x1ad633087270d69 0x600089b30ef5 0x1c2a37bc9b712cd))) (q (q (w 0x71411d471f91f2 0x23ee4bf81848eb3 0x56447ec8ff0ec9 0x1bdc3b0877502a2) (w 0x25ea37bc9810a7e 0x26043b589ad131a 0x1b844cd84f69207 0x1dac4a784c3084a)) (q (w 0x245624e84a50eda 0x1b8a4a2c7570dd1 0x25364a786738ce6 0xce2376c73f0dd9) (w 0x7dc0bf824505b6 0x2c00386190ef2 0x2c00388fa82ff 0x23ee2c988ec848b)))) (q (q (q (w 0x324077810d0265 0x14b24a8c0270196 0x1dac1c589ad0e3e 0x1d842a089810eea) (w 0x17fa121c24304d2 0x1ba423747758922 0x25343b649538c92 0x5fc3be4959893a)) (q (w 0x1a6c31f86890d76 0x1d8c3b287610456 0x24153829b055e 0x1da4000875f0016) (w 0xec20bfc77b1262 0x1de448a842508da 0x12943b580070c32 0x12443b784a30ee6))) (q (q (w 0x115436f863f0d9e 0x1d7c3bd849d0eda 0x1df400680090002 0x24563bd83b18bfe) (w 0x24524b3c49d12e1 0x21447a417f82fe 0x1c4429048f58ef6 0x25c2321c6e30c86)) (q (w 0x19cc006800911ea 0x240c0c788fc91eb 0x1db403d80c9004e 0x3400486f708aa) (w 0x43af80850eba 0x17cc2f881670ee6 0x5fe3bd817f0ce6 0x240bf89250ec5))))) (q (q (q (q (w 0x17ea0bfc00d0016 0x1b944b3418f854e 0x8ac35086450bf2 0x2c004818f0ec6) (w 0xa9c2fe4673801a 0x1da412287608def 0xa6c15682af0eca 0x1a6c31f85fd0d12)) (q (w 0x256437b87630456 0x5fc00580090ce6 0x5fe3bd80010ebe 0x1a2447f81510305) (w 0x9a40fb863f0eca 0x26b43b087790e1a 0x2c00389810a8a 0x23fc0f889508307))) (q (q (w 0x1dbc121876512de 0x24542f8818311ea 0x43af80850eba 0x24c43b4817f04be) (w 0xec20c1c77b02ce 0x7c63bd817f04be 0x1de429084251339 0x7c42a585470ed6)) (q (w 0x60c3b182750ec2 0x5fc006800b000e 0x59c3b989310ed2 0x25642fe41678ef6) (w 0x1dec0bf825f02ce 0x1cea0b3c0010ebe 0x1d042f2417f9252 0x7c639986d28307)))) (q (q (q (w 0x90e31f873b0bc9 0x59a122c4550dbe 0x23942f241679366 0x19ce13c85e88763) (w 0x144a34dc3990a61 0x4b406546d38942 0xc5430847618552 0x167c21885d68ec7)) (q (w 0x18562d086148ecb 0x120c4324769862e 0x64058476b90e2 0x160c2ec476d84f6) (w 0x1dbe016802f00b6 0x1834308831911dd 0x1de614882548ee7 0x12da3bdc16d033d))) (q (q (w 0xc417a48e58886 0x248428f42f585ee 0x23d6223896a85ef 0xddc28e893308a1) (w 0x90e121874a91fb 0x1d2e3cd831506b9 0x18d2481c38b08dd 0x24d428e46358c6e)) (q (w 0x24561d8851c8c6f 0x114a492c3770a39 0x24943d3493180de 0x2546187835a9267) (w 0x23da4acc27f0bd1 0x194401449678286 0xddc2a187a68ca3 0x25ae0a8852a92d3)))))) (q (q (q (q (q (w 0x1bc22a49718b0e 0x99c3a587a292ef 0x25e602c805704f2 0x25ee08d83030679) (w 0x25fe18180930491 0x10942dd88b30e55 0x6c419f49838716 0x160c2e9499d8366)) (q (w 0x164017802d0b32 0x23c23949ad80b6 0x197632e803a9363 0x1d2431c49b38242) (w 0x47403580aa8c73 0x1e9c1bb87a8936f 0x19c24ddc48d0906 0x1b445d490d921a))) (q (q (w 0x1dfc3ae804b00ca 0xac040823e937b 0x27060ac852c937f 0x270e25f837308cd) (w 0x14720bdc17b0159 0x14ac3dc49c586ea 0x27262c3852a938f 0x65a4e5c28906bd)) (q (w 0x273602c805502da 0x16402a82990341 0x274621285c2939f 0x1ed44e9c4250b75) (w 0x1904387851e93ab 0x191e32386c093af 0x147a360c2850bd5 0x17a439d863f0e1a)))) (q (q (q (w 0x276e1d8851e93b3 0x17ea4eec68d0f71 0xec447b49df854a 0x278614c82588763) (w 0x1a624f1c5870c19 0xa643bd49e5928a 0x14a23bdc05900aa 0x7dc2de49e78b0e)) (q (w 0x11c44f2822893d3 0x11c24f2c08f00de 0xac06b49eb811e 0x24f422949ed807a) (w 0x27c646b879a93df 0x1e9a4f9c9450e71 0x48c27c49f586ee 0x192437f84f893ef))) (q (q (w 0x23c09184710dd2 0x1ba60fb81868c93 0x13e44cdc99b0e79 0x27e614281230bd2) (w 0x15c12f82730e95 0x230c228474b80b2 0x230e1c5837708de 0x19164e886450e69)) (q (w 0x32a4fdc15d0a55 0x97c13f87950132 0x27ba4fec05700aa 0x248447b49ff80de) (w 0x1c6a47bc143044e 0x1cfc354471b8e7e 0x280621284f68d53 0x1e5c501c1590a55))))) (q (q (q (q (w 0x12342ff4a058a96 0x28044cd85e4940f 0x1b2e365803a9337 0x2352504c56b0a39) (w 0x175a31fc63f0dbe 0x124437b4a0b8a72 0x283e0a1851e941b 0xada508c37308c9)) (q (w 0x183a509c2b300f6 0x19143834a158b0e 0x28460308a108c8b 0x91a50bc38713cd) (w 0x15043cb4a1985fe 0x17fc14a86309437 0x287e4ae8700943b 0x1214510c07b0199))) (q (q (w 0x99c13987990f2a 0x288e02b805504be 0x1efa512c2190599 0x1d5c3954a278ada) (w 0x28ae2c987bc9453 0x15ac3de85930ba9 0x28be187879e945b 0x1dba518c9450dfd)) (q (w 0x214238476f80b2 0x28d622185e09467 0xd7251bc4d10f61 0x16402b8315052a) (w 0x15b430442958c3a 0x28ee51586169473 0x16c251ec2e70c66 0x10401f85170a32)))) (q (q (q (w 0x290630b8a3f8bc2 0x138c2218a3d0c32 0x28f6017802b09ce 0x1392521c56d0a39) (w 0x28fc017802b0896 0x28f430f8617146e 0x138c2218a4089cb 0xbf4310862309ce)) (q (w 0xbc016802b09ca 0x28f61ee87bc89cb 0x188c2718a41897a 0x177c10c82bf05fa) (w 0xbc016802b09ca 0xb1c2c288bc857f 0x138c3de83dd097a 0x177c017802d0056))) (q (q (w 0x22f416384bc89cb 0x1822522c5df07ba 0x15ac2f3895f92be 0x1e6c13384bf148a) (w 0x1ef410c87990436 0x188c3d182db0f62 0x1f0410c879909ca 0x27b42588a3e89cb)) (q (w 0xafc30b84e5059a 0x18434e822889cb 0x28ec27246418c82 0x156452285e089cb) (w 0x161452245598aba 0xbc01685590596 0x138c27387bd0886 0x139430c861b0c2e)))))))) (q (q (q (q (q (q (q (w 0xafe017802b057e 0x1ef2272c3c70f4d 0xb0c52045598a32 0xafc2ac844b0bc2) (w 0x1c24383455d8f62 0x1c2615f86108e0f 0x1bbc399871d0a51 0x12844fa49ed88de)) (q (w 0x1d2e3a587a293eb 0xea51dc38b08e5 0x2384123465f8cbe 0x18fc39d4a3f8492) (w 0x168c3de4a418bca 0x11424eec9dd148f 0x24b4114493d927a 0x110423b46e58dca))) (q (q (w 0x17940bf8450925b 0xe2c21283ae82ff 0x292e39987309493 0x15ac2e985910f79) (w 0x1bba526c05b00b2 0xbfc1244a4f91be 0x294e48587b094a3 0x247a52ac2a906a9)) (q (w 0x188c289491f870e 0x288c13684e70f46 0x16c02b802b005e 0x2946528861694af) (w 0x247c3ab85870d4a 0x1f1452b85e70e72 0x2143d8844708ee 0x294248fc79b14a6)))) (q (q (q (w 0x2143cd87c50b46 0xddc22b4a518f7a 0x1e54066806114af 0x97c51182730f52) (w 0x1d5c36f86a514a2 0x15439d87390e9a 0xe6c3d3879b00ae 0x1ee42f2844708ee)) (q (w 0x1ec425f8a53123e 0x1a961d084768737 0x158248fc7b1088e 0x14641ee858513ce) (w 0x1d04399871d0f7a 0xb401789fd0bce 0x111c23b83870b6e 0x279e48887bc8e3b))) (q (q (w 0x1ee438e8799042e 0x1ec4223839b123e 0x1c762b689248737 0x1cec386c74d0e1a) (w 0x18324fec5e5123f 0x27423e4a238b46 0x27f43d34a518742 0xbc273848713fb)) (q (w 0x294e3d4839b0056 0x296601e802b01a9 0x161c52dc56d0b75 0x1e8c3e28a2f0c2e) (w 0x1cc438184ff0246 0x1d0439e87330e7e 0x12143ca84bf0bca 0xe6c24087a7084a))))) (q (q (q (q (w 0x1ec452984d10f6a 0x15762ae879e8737 0x1efc51587318c1a 0x9b4124439b8736) (w 0x1abe36186ae8e7b 0xe6e3d6839b0f89 0x1f12368c73f0da1 0x189c4cc4a538c36)) (q (w 0x1eb422389e694bb 0x1c243e24a5f8f62 0x11dc1b384bd0586 0x1e7c3d887ad088e) (w 0x1224273470994be 0x1eb4015802f0906 0xe6e384839b0f82 0x1c3a338c73f0ce1))) (q (q (w 0x86c2f047098e7e 0x298630d8a2294bf 0x1f12370c73f0dc1 0x1612531c7bd14c2) (w 0x29641638a4511e2 0xb401783dd097a 0x139c22185e10a2a 0x14543d8802b005e)) (q (w 0x1472478ca630f7a 0x1c3e39f83730e1e 0x1efc3cb85470bad 0xecc38e85870032) (w 0x1c5c36787110a52 0x1b8c3ab874d0e66 0xddc22886dd0dbe 0x1e9c1c5805b00b2)))) (q (q (q (w 0x144c251849f0f2a 0x12fc3d484e714a6 0x16c02b802b005e 0x1b7e1cd88f10f72) (w 0x15642f082c31281 0x1f143cf87bd0c22 0x1b7e3d886df0886 0x1541c3838b09c9)) (q (w 0x157436f44e580b6 0x7dc2e1455d8f8a 0xebc49584508dbf 0x1c46212838b06ee) (w 0x1c8a321c64308a1 0x166439847238e8e 0x18ca398c7b90f8a 0x1cce30b860d061e))) (q (q (w 0x168c3a6c3dd0ac1 0x1cc42c287bd0ab2 0x1f143d8802d005e 0x1c7c28e47318f72) (w 0x126442647578a52 0xe2c3ab48f190f6 0x298e4908226948b 0x12e232dc7470cb5)) (q (w 0x283a1b6c4b706da 0x118a531c14314c6 0x1842532c4410906 0xddc3214a67864e) (w 0xc843074a698286 0x263c1d94a6b8b42 0x14741bb884c931f 0x29be2a389de94db)))))) (q (q (q (q (q (w 0x95a21ec3f50879 0x202538c313012a 0x29ce11d823701ea 0x11ba53ac6190bf1) (w 0x29de27484fd0802 0x160253cc16d04a9 0xd522bfc57f006a 0x3ac462458185ce)) (q (w 0x185a53dc2d30596 0x152c3004a7d9392 0x1c5e514871694ff 0x10641e34a298b76) (w 0x34c08a4a8186e6 0x39c09841298252 0x111c2f04a838212 0x2a1e09c8198950b))) (q (q (w 0xc12544c54b0bfd 0x16242c5803b0d6a 0x2a2e2c38616860b 0xdea546c4a50bfd) (w 0xa432a87370d8e 0x8425280ca951f 0x2a4e01080c29523 0x2a3254ac0e90105)) (q (w 0x12943004a978a96 0x1d243624a998a96 0x7440e782468d8b 0x1d2434981f91537) (w 0x1b1a329c0290ca6 0x18ec34946c78e6e 0x1231dc1f90052 0x1ad401d40058c72)))) (q (q (q (w 0x544042824a8c73 0x17441fa85d68d6b 0x2a7e2ef82cc953b 0x2a8603582e30451) (w 0x2a8e0ec81d7048d 0xea552c1bd0355 0x15f401b465b8cb6 0x1cfc34e4aa78af6)) (q (w 0x33239fc2270d3b 0x99446b4aa98042 0x2ab622384769557 0x14da557c3db082d) (w 0x16942b04ab18a2a 0x1762559c3db0a2a 0x14da55ac5d1081e 0x840654ab78746))) (q (q (w 0x139c01a82fc9573 0x9dc19d4abb81f2 0x5240d54abd8246 0x2a0e02b8a82957f) (w 0x84a099c0570265 0x15c098421380b2 0x4d602b81348263 0x852097c057025d)) (q (w 0x164107421580b2 0x84602c8210841f 0x1dea21fc05b087d 0x16c21e477b8a82) (w 0x2b061508336887b 0x7a039c00900e5 0x14c214401f800e 0x6e003801a8853))))) (q (q (q (q (w 0x109a00ec0070039 0x341bd442780a6 0xe3e00a838e86f7 0x5820b2c01302c9) (w 0x4c0b141618026 0x51e005814682c7 0x1d20fcc05103f1 0x13c09240758012)) (q (w 0x7ee02881fa824b 0x1da24bcc25f12f1 0xa4c53847698c42 0x2a461578a9094e3) (w 0x26da54cc2af1531 0x9fc4ff49b784ee 0x22a600988a893ff 0xa2470c01111c1))) (q (q (w 0x195401446578cae 0xa632c80288cab 0xea32cc6610075 0x199c02f403b8cc6) (w 0x1986361867680bf 0x1a0202fc6c300bd 0x1d2433e46638e8e 0x19de3a486f28ccf)) (q (w 0x19a2327c7370c9d 0x1cdc33f46698e6e 0x195e39386568cfb 0xea32cc7270cb1) (w 0x1adc342403b8df6 0x1a0635b86968cff 0x7a014c6b70051 0x3c00d401f801e)))) (q (q (q (w 0x76007801c8037 0x6a00fc04d003d 0x13400e401b809a 0x1a162248a50803b) (w 0xcfa34bc1410a3d 0x15a235bc1230502 0xdc2361c561037a 0x14fc2ff46f387ba)) (q (w 0x52a393c4990df7 0x1cde11d8239038a 0x1d1e2b086c30b09 0x117a3a4c3630702) (w 0x204a528c46501ee 0x1f2a561c7d5011e 0x1f1a562c28104d2 0x2b1656287e104d6))) (q (q (w 0x14c2013c055004d 0xdfc1e34ac78a2e 0x2b2e22289109593 0x2b362e285cb0ac1) (w 0x1fcc44589c1103d 0x109400c83b4959f 0x2b4e2b6888c95a3 0x6a256ac53b0a61)) (q (w 0x158256bc5690d86 0x23c23a4ad9954e 0x1f4179823888eb 0x108c20f865c95b7) (w 0x2b7e1bc845095bb 0xab42fe4ae18982 0x1ec63d8804895c7 0x2b96029804f09f9))))))) (q (q (q (q (q (q (w 0x2b8a573c53f0bf1 0xa6c2fe4ae3893a 0x2bae29c85fa95d3 0x2802576c1f713a1) (w 0x214a500c46f1462 0x1ada518c88d084a 0x26423c4aef83ee 0x1484508822a95e3)) (q (w 0x50c508c98d1322 0x2bd624185f895e7 0x24be037892f1261 0x130626284c1117d) (w 0x14c257bc4910bf9 0x108c2dd4af98b22 0x641db456f8ade 0x2bf6038822895f7))) (q (q (w 0x2bda57fc48d079d 0x1b942294af7855a 0x2c0e00e81849603 0xddc46a89b90ed9) (w 0x1a7c0f8806f0032 0x1db63508675126e 0x124dcc4c11261 0x229426089ef00ca)) (q (w 0x1c00080ac8983 0x106c27e40018012 0x133c32b86f4960b 0x2c1e261885a8deb) (w 0x1a5a584c7990091 0x3a403f4b0b8af2 0x2c3e0a18184961b 0x2c4627e83e109f1)))) (q (q (q (w 0x49609286590cf1 0x1966262807108a5 0xdc233cc66900e9 0x129437d4b13870e) (w 0x2b760298adc8df7 0x8a258ac44310f9 0x121423148a39146 0x1104240845e962f)) (q (w 0x2c6e03084669633 0x2c7609080e309f1 0xf9e21183e70b75 0x119a58fc64f0ca9) (w 0x1a5c45f4b21961a 0x5560aa852a8d2f 0x2c8e14081230679 0x2c960e981d7030d))) (q (q (w 0x1b6a593c5390bfd 0x2ca621386db8052 0x2cae00a801108e5 0x2cb602b805b0a25) (w 0x15c02d839b0a21 0x14c02885c0965f 0x2cce314890e9663 0x1bc4ac88e30451)) (q (w 0x256610585d491c7 0x117a59ac20b06b5 0x12544874b3786e6 0x2cee2c885329673) (w 0x1cfa56bc5dd15ad 0x8a239fc2db04ee 0xa640ce406380c6 0x7541254b3d82da))))) (q (q (q (q (w 0x41c4524b3f8492 0x43c04e4b41880e 0x2d1626189ee9687 0x16b430b4b4780ca) (w 0x1dce3b984769693 0x2d0600a88bf1681 0x2be25a5c28f04a9 0xc9c04f4af98a2a)) (q (w 0x22e609f88b8969b 0xb2a5a7c8c11055 0xc0c32d4b51863e 0xcfa5a9c249167e) (w 0x1cb208ec2df023a 0x2d5e4f48b55931a 0x2cde2ed8b370a39 0x179a5acc14313ad))) (q (q (w 0x2d762dd8b5b9232 0x92c12381030609 0xb6c47c88b70a56 0x283c53181590e16) (w 0xb340dd82d296bf 0x248e491822696c3 0x26c25b1c4e908e9 0x1b9422a4b658716)) (q (w 0x34425d445580de 0x2da61c688a696cf 0x9325b5c545079d 0x1abc0c380af0666) (w 0x1bbc378896d0cc2 0x23c1c580191362 0x293c296433382b2 0xc42c1466188e6)))) (q (q (q (w 0x1ec11c46ef8066 0x293e0a2851e8de3 0x2db62bc82dd0c11 0x1c45b7c3791175) (w 0x11444668145027e 0x2dce30e861096e3 0x287c3044b75861e 0x183a50fc2db09fe)) (q (w 0x42c0994b778b46 0xce25bcc0cd0192 0x50c0fb89d70d7a 0x14442f8850c96f7) (w 0x2dfe16d88f696fb 0x6023b9c5df0ee5 0xabc2fe418183ee 0x50c3b6822a9703))) (q (q (w 0x264e31489928edb 0x158a5c1c14313b1 0xc4412d4b85834e 0x2a8c2de4b8782d2) (w 0x3842294b8983e6 0x114a5c6c0e51717 0x2e3419d80df01b6 0xf7c1f0845081b7)) (q (w 0x2e3e13f88e287c3 0x179a5c8c2ff0c2d 0x564138897392e6 0xc6431186109727) (w 0x195c35882e4972b 0x2e6645b824a972f 0x92a5cdc09308e1 0x110c23346af8d5e)))))) (q (q (q (q (q (w 0x27ce4f98472973b 0x5c42994b9f8bd2 0x189c2a286009743 0x1db6037876c9747) (w 0x1b9603786e51261 0x2c02582c4e91609 0x2e9616d806f0986 0x17fa471c2db11c5)) (q (w 0x42c0514ba78a82 0xb6616c8afc9753 0xcaa4bfc26112fd 0x69c1694afd83d6) (w 0x2eb62c986329757 0x184430b85990c65 0x2ec6034805e975f 0xb5c11381b10671))) (q (q (w 0x2ece19082ca85af 0x26625dac6251331 0x100c21449998c32 0x48c4fc8bb789fe) (w 0x2eee0e783389773 0x2eea5dec137044d 0xc543074bbb83aa 0x5cc12e4bbf8c42)) (q (w 0x2f0e0f481729783 0xa4e12e8293013d 0x242a5e2c31f0c2d 0x18425e3c0990916) (w 0x185a5e4c6170b8a 0x150459e4bcb8b52 0xf6c2ca8560967b 0x2f3e2618450979b)))) (q (q (q (w 0x17f25e8c38b0cc1 0x5fa5e9c4950c36 0x5440ce4bd58c06 0x18e631c830697af) (w 0x259a5ecc2db1285 0x27a49ac377126a 0xb844a14967821e 0x14542d38b8497b7)) (q (w 0x2ce63148b3897bb 0x24d25efc5470c01 0x127c573493580de 0x2f8e24f85f897c3) (w 0x23c0554be58a8a 0xc54148825a97cf 0x2fa609f822a84b7 0x2fae0a0813b1175))) (q (q (w 0x23423881010155 0x11cc203847097db 0x22e61bc88b8880f 0x14da5f7c2db0c11) (w 0x250a5f8c5150b46 0x3cc0984bf384ce 0x2fde0dc81a897eb 0xf9a5fcc49b00fd)) (q (w 0x2e7c1258b410a4e 0x2a844f58249167e 0x2d7a5fdc267011e 0x2b8c03f4b5f84c6) (w 0xb3a5fec5df08ce 0x14425ffc0f901da 0x1ec2600c05b00ae 0xf40208c038886))))) (q (q (q (q (w 0x28f425a4c05807e 0x301e10b8aca947b 0xf40208a3d0f61 0x5145ed4a3d807e) (w 0x30260fa865c97b7 0x1540cd85f7032d 0x2f4c4ea4c0b80b2 0x1cbc28e83770f52)) (q (w 0x275638c871b131a 0x13e2606c3690795 0x91a607c121098a 0x1e540244c1184c2) (w 0x305603e80d69827 0x250c5ea82d91171 0x9e416d8bef119a 0xb664c8895d1252))) (q (q (w 0x148a5eac3950a61 0x1612006c00d0016 0x14c429b81710a7a 0x86456b83ef06ce) (w 0x25921f7c515042e 0x1a540fc45238c3a 0x259618c86108d2b 0x271260bc3950a69)) (q (w 0x5ac29949c58aee 0x10ec249850a9833 0x307607380d69837 0xda60fc2190de1) (w 0x117a610c3fb01f2 0x16f2611c4410906 0x30960fb85e71232 0x309e15282a70045)))) (q (q (q (w 0xda054c0a90e51 0x8dc614c2ed05de 0x255c12b4c2b8432 0x130c5b8425984b2) (w 0x192c5814b719252 0x2a8c5b4865b0276 0x237c4b6852b0716 0x23c12381030e82)) (q (w 0x1ce445b824b0122 0x151c14c85fa9607 0x52c0c58354985b 0x8fc12a82cd01ce) (w 0x30be01883090512 0xc2461780e9115d 0x16402b8580985f 0xf341b083ce8b03))) (q (q (w 0x30ce03d84629863 0x32a61ac4b50f61 0xa5c0cf4c378146 0x30e602c805502da) (w 0x30da61dc38715f1 0x30f602b8055007a 0x1840cd86b50189 0x1545f982290272)) (q (w 0x1cec4c8805900ae 0xb6c2f38739116e 0xa8c1548b090f46 0x97c01f803d0082) (w 0x1ad62358241187a 0x31261fc5250e61 0xf403d8c418146 0x3102621c05700aa))))))))) (q (q (q (q (q (q (q (q (w 0xf426189ef00c2 0x30f412f805700aa 0x310c3da87a908d6 0x30fc2864c4188d6) (w 0xacc620805b00ae 0x90461e86b5065e 0xbea159c5e308d6 0x2cb235ac35d061e)) (q (w 0x1c5c5024c3f8912 0x1e5c2a8879b13d2 0xa84152828f0f46 0x2542502c7b90b6e) (w 0x117a4a8c05900ae 0x1645164c4186ca 0x130c47e4a2d80b6 0x16ec5aa851c9887))) (q (q (w 0x66a5aac42506ee 0x17c40d04c4582ee 0x15b448a4c478bea 0x1b6e36d84289893) (w 0x95a625c2db0451 0x1792626c5dd0522 0x464057475b8eb6 0x7dc19f4c4f8116)) (q (w 0x314e00f80b098a3 0x16ea62ac3dd0969 0x8f2201c4030816 0x86452c4c578432) (w 0x29662ac84b70bc2 0x1efc243856d1265 0x1cec30f898d0a1a 0x16c02b85e90f8a)))) (q (q (q (w 0x121e597839b0f5a 0x1e8c3e28623165d 0x121e3ca8487050a 0x121c3e08a53187d) (w 0xc7c4f844878f5a 0x153c1e449f185fe 0xe2c12a87a70516 0x14ac2948151070e)) (q (w 0x185c2c385a30f72 0x13b2529c05b00aa 0x101c083822d845a 0x23c4f58b3f11ae) (w 0x27c4529879b165f 0x251410c845106e6 0x1e6449488df116e 0x238c39d87410e72))) (q (q (w 0x1e8c3e082850d82 0x1ef430f86230c36 0x1dfc02587c50f3e 0x238e243879509e2) (w 0x294e3bf804b165d 0x16f42dd81f51651 0x161c2d187b9120a 0x22dc4a289f10c2e)) (q (w 0x1d0439c8a4b11be 0x12ac14286c1074e 0x1efc28687a30f82 0x1ef430f86230c36) (w 0x1d7430187c50f3e 0x13c402d80570096 0x121c3ca846b089a 0x238c26584cd097e))))) (q (q (q (q (w 0x238e5ac874e8957 0x1b32594c44b0bc1 0x1e7a4a9c38b12a6 0x2cfe3088b2f863e) (w 0x13c43e0827314a5 0x1e5439c8945116e 0x1f1459f879b090e 0x15c288855d0956)) (q (w 0x3002243c4ab00b6 0x17a2529c4ab0aba 0x294c3e086c10e96 0x1f142558795090e) (w 0x1642cc8a0a890f 0x12fc28844ab80b6 0x1e9a3a5c05b00ae 0x128c3e084a11482))) (q (q (w 0x1d2e3a58487165a 0x11cc03080850189 0x15c02a84e508a6 0x1ce44a2873b1252) (w 0x15c1cd850c89cb 0x13942f2439b80b6 0x186c0bf87c089cb 0x122c1cd4a0b8e96)) (q (w 0x27d45054a418f5a 0x6340b849f5890e 0x168c23983871562 0x18406287bd010a) (w 0x30f439c89ef128a 0x9042f6826d0566 0x11ac02b8055007e 0x11cc1c38ab0831b)))) (q (q (q (w 0x291c04282510f7a 0x1844a280c5019a 0xa0c2f289ef0e72 0x6343cd805700aa) (w 0x1e5c4b48c38818b 0x3160c6879b018a 0x27d406284e50f71 0x188c3d18a0b06e6)) (q (w 0x121c520861b0f82 0x12844fe40c58e96 0x31425f805b0a1a 0x1f0430f87bf00ae) (w 0x3163a584870c36 0x6362ba81f50b79 0x17fa128c1f31811 0x3143e242b38536))) (q (q (w 0x121e1848580818b 0x13960628a370f51 0x188c3e245759802 0x8a23a5c5750f46) (w 0x1fe416d87491636 0x86c10c879b1612 0xfc01e80410bbe 0x139406287a90ab2)) (q (w 0x41c4544969865e 0x1eb423f839a93eb 0x25a21cdc0c50f52 0x17944f3873b1322) (w 0x15d43e2861b0f82 0x1ea42c384450e96 0x187c3e24969818a 0x25a63de89690aea)))))) (q (q (q (q (q (w 0x1e543cc84971441 0x15412f828504f2 0x279e06287a900ae 0x139402d80570a19) (w 0x27c44ee861693fb 0x22dc3a088df12d2 0x279c1cd85e50e72 0x1d2c3e2861b0f82)) (q (w 0x27f424b87950aea 0x1e621cdc0c50f52 0x15d6030822900f6 0x1e7a3a5c0df0675) (w 0x124c286439b8736 0x3143d4839b0f4e 0x31602b84e500b6 0xe6e2a08177032d))) (q (q (w 0x2932272c21b1509 0x14362b687bf0a72 0x297a4b4c2171695 0x9dc5d249dd8ab2) (w 0x39607288be93cf 0x27c61f483e309fd 0xf324fec37902fd 0x2c9a505cb6b06c2)) (q (w 0x146c4e84a37893a 0x1b44525818915f6 0x13f438187050d16 0xa0409181f7084a) (w 0x85c2f041898032 0x294e22284629483 0x121a542c13913b5 0x17943e044878512)))) (q (q (q (w 0xa4418483549637 0x1f02596c05900ae 0x9cc3d187970a46 0x14da291c26b04de) (w 0xe542ac87c5148e 0x85c53c4b4b82a2 0x1e5c3d18799062a 0x97c143828504fe)) (q (w 0x18416a823896d7 0x19d432380ab0676 0x17a409187430e8a 0x95417f83150f46) (w 0x54449c828b010a 0x1f145b580c50f6a 0x27c22389dc9273 0x1e7c16a82cd01ae))) (q (q (w 0x29401e802b0676 0x2cbc06287b50246 0x51429049dd8f8a 0x13f458883ad0caa) (w 0x3143da804b0eba 0x2c4408383069623 0x7540b286830d66 0x21405789b713ba)) (q (w 0x1c1c3238b2f04ba 0x1d0c3a2898d0cea 0x149409185ef0e76 0x90406287b502a2) (w 0x1f145b58b4b0f4e 0xf43cb89391612 0x1de20b2c041007e 0x5943d18307862a))))) (q (q (q (q (w 0x5963cb81510f8a 0x594359c21b0f3d 0x1acc597825c82cb 0x1d0c33a80af010a) (w 0x1ed40a881230bde 0x643e28b6b018a 0x24e65a587a702ca 0xb3406b84e5013d)) (q (w 0x9742ac803d0056 0x147a4eec7c5062a 0x27741a58961144e 0x50c052898d0f3e) (w 0xc5412a82891612 0x24e43d181510f8a 0x594020803f007a 0xd2e3e28b6b1276))) (q (q (w 0x119c52383610a6d 0x2c2403f876d0f52 0x5941a585df042e 0xf4015804116d6) (w 0x3143da8559007e 0x149439887c5014a 0x5965a587a702a2 0x1b44397856d0dbd)) (q (w 0x14e43df8425076a 0x156429b8533070e 0x1e8c06287b502a2 0x1e5c00c87c5052a) (w 0x1e9c0b287c10ef6 0x5963e28a471696 0x1f021a5ca470f89 0xed42f480191436)))) (q (q (q (w 0x1e6c29186d1130e 0x14dc1c3853302ca 0x5442ac87c50696 0x1ed45a587a7084a) (w 0x1874306476d818a 0x1e9c21286df0f46 0x15043cb80c50f6a 0x1f140a885590a66)) (q (w 0x1cbc5a5834b0a1a 0xcea286c7bf0eda 0x163c17f872501ca 0x13f427f84030c2e) (w 0x12c3ae812303ea 0x1f1429280c50f6a 0x2a42c740e58b86 0x29c27e84030e4b))) (q (q (w 0x1ed43bf804b0116 0x22d40cb40a7818a 0x1543068617068e 0x2634299855500b2) (w 0xdd407287a30e76 0x2d740eb86bd075e 0x148c2f4874103e2 0x1f141a58537070e)) (q (w 0x14343e081510ab2 0x10943b687030e5e 0x1e9c0b2879b0f7e 0x39606287b51696) (w 0x75e3bf804b0e49 0x1eb209bc1370a3d 0xd9c2b0450d8742 0xd2c29b80e50ad6))))))) (q (q (q (q (q (q (w 0x3963de81510ab2 0x23c23a84f3015d 0x47c34b88a488eb 0x1dfc025875d0232) (w 0x1ed42f5873b131a 0x21c45344f3818a 0x1dfc025875d0116 0x15ac31085d48d2f)) (q (w 0x2bc09184f30f46 0xed420d84210d2e 0x1d043a181f10cea 0x54c0ab80190bd6) (w 0x14f429c87970f82 0x14dc299838701ca 0x156402d80590696 0x1ed45a587a702a2))) (q (q (w 0x5943cd8523018a 0x186425540e58f8a 0x55e46887bc82a7 0x19d41da84750a19) (w 0x1ce43a181f1128a 0x3143da85eb0e82 0x5961c38019050e 0x30140a18a410f31)) (q (w 0x17ac3a0896d030a 0xd2e1bb87a90ab2 0x1e6c1a589070765 0xa1c072838702ca) (w 0x11140ab41658032 0x50c3d48799042e 0x17542b5851f124a 0x16642eb853d0f2e)))) (q (q (q (w 0x5c402c805b0f8a 0xa1c0b285371236 0xfc2eb853d0f2e 0x16642ac805b00b2) (w 0x55e3e281530f82 0x1ed40b2c4c311a9 0x1114468434b818a 0x1ea43cf87bd0432)) (q (w 0x6140a187990696 0x1cec49480e50032 0xa142f7874112da 0x54c3e086210f46) (w 0x147a1a5c1570f8a 0x3014468441b933a 0x10840b287a88843 0x4e40d082b507de))) (q (q (w 0x26b44d48a4d0a3e 0xd2c3cb853d0ba6 0x17bc39d898d1252 0x55c31087a3050a) (w 0xb42cc81530f82 0x16c02c8055007e 0x1ed43e280a50ab2 0x313c0eb4153818a)) (q (w 0x3143da83b50812 0x55c053824a82af 0x7c445b86750e0e 0x17a43a087390e86) (w 0x39429287c50a46 0x15b406287b5084a 0x185a053c1530f7e 0x29a0abc5a3062a))))) (q (q (q (q (w 0x292c5ae85c303a6 0x1e6c29185e90e82 0x1ed421287c502ae 0x54c3df856d018a) (w 0x278c2dd40a78f7a 0xa142f787411496 0x15b405387a30c66 0x1efc2f184250f8a)) (q (w 0x29e06287b502a6 0x1ef20abca2f0f89 0x55c3e2861d16ee 0x2d020abc0a70f82) (w 0x3841ba81b503b2 0x1adc59185c30b82 0x1cbc0588afb076a 0x1a2c33a86d50d7e))) (q (q (w 0x6240c3868f12da 0x1d74140801903ee 0x1ed409184250096 0xd9c2984165818a) (w 0x1ef42ac85a30ac2 0x5943cb85410b0a 0x29c3e081570f46 0xb401781530f7e)) (q (w 0x5c2017c0e50f8a 0x2ac403f8543042e 0xe5456584670a62 0xfc015844506fe) (w 0x149439880a50ab2 0x1f142d1802f0f4e 0x15645ea40a78f7a 0xbc3d3853f01cb)))) (q (q (q (w 0x3920a9c7c5148e 0xbc3d387c5148e 0x27bc0368bea81cb 0x2f3c1bc89db168e) (w 0x12c3ae84c30ada 0x24a405387a90efe 0x14ec3df85e90e76 0x3942a18797050e)) (q (w 0x54c3e0802f0f4e 0x30d2017c0c50f6a 0xf4020836906ce 0x46462940a7807e) (w 0x5144dc84c10c9a 0x12c3ae8a0f0a3e 0x1d0c33a89290efe 0x1cec4c8806f17d2))) (q (q (w 0x39606287b50bca 0x16ec2de841f039e 0x237c2958a4b124a 0x3143da85e50e82) (w 0x5da0a9c02f0f72 0x294a0abc02f007e 0x1e9c1bb87a900fe 0xac0cd8c0b0a96)) (q (w 0x55a0c4c05900aa 0x2b043cf41578532 0x278c4ea41d78272 0x1e9c3d6838b0a5a) (w 0x17f40a8854b1376 0x15415281970bf6 0x28e20ecc7c500b2 0xb544de8453135e)))))) (q (q (q (q (q (w 0x1ea44df83790986 0x17ec2fe85510932 0xbc05280c50f6a 0xe1c330434b8b6e) (w 0x17dc3d683c9011e 0x1ee402d80551376 0x2c8a1f7c373005e 0x183c39082ff0c8e)) (q (w 0x28141c385870a5a 0x1e9c1f783cf078e 0xa3c3cd815902ca 0x7dc585813b0696) (w 0x75c3d181d90f2e 0x3143da805b00aa 0x14741b9897d0272 0x1f1401787b90ada))) (q (q (w 0x18c55088ba82cb 0x12c3ae827705b6 0x2ff43d141d78efe 0x264460281d70bc2) (w 0x27141c5852d0e32 0x26ec3d384a90f5a 0x55c2fd85fd0a96 0x4fc3cb818902a2)) (q (w 0x5945848a0f028a 0xf401580410aba 0x3140528559007e 0x14741b9897d0272) (w 0x55e01787b90ada 0x1a4c0b2c58b03f1 0x10944e888bf16ba 0x1ed4025875d138a)))) (q (q (q (w 0xdea0ecc56d018a 0x14742c5858901ca 0x12c5ed80290d92 0x264413f8aa10eba) (w 0xbc3dc85e50e76 0x54c1bd40e58ada 0x1d7401486c901ca 0x2f6c2b6851d0096)) (q (w 0x1cec4c8827f1542 0xb544a840e58bca 0xf940a9c6090f3e 0x1f143d181d901ca) (w 0x2f6c3a08a4b0a3a 0x9fc550856d141e 0x179439d895d1322 0xf4584802f0f72))) (q (q (w 0x75a072c041007e 0x4fc0728bef098e 0x104584827f17b6 0x15b44be803f007a) (w 0x179439d899112ba 0x28f2072c0c50f6a 0x130c3d487b10886 0xfc01e8041097e)) (q (w 0x2d4a0ecc0c50f6a 0x2b742118651020a 0xb7c59f879b1712 0x27e451c84ff0806) (w 0x48c142899d03b2 0x1f143bf804b0eba 0x1cec4ae856d12fa 0x1ce445b87411496))))) (q (q (q (q (w 0x1d1432387430e0e 0x1f0406287b50bca 0x54c3e241d982ae 0x110c52c41538ada) (w 0x12fc26187a90f62 0x3940ec87a302a6 0x1f042f2873b12ba 0xfc01e804102ae)) (q (w 0x1fa072c0c50f6a 0x110c233802b14b2 0x12fc26187a90f62 0x29401f803d0082) (w 0x14741b980c50f6a 0x2fec3cd41538ada 0x10414e8b2d1612 0x12c01f803d0eba))) (q (q (w 0x1e6a0abc0c50f6a 0x1e9c243838b1362 0x153c0a183c90f32 0x1eb405381570f2e) (w 0xdcc2db805b00aa 0x1d04525873b1322 0x179439c8945116e 0xd5401787b90f82)) (q (w 0x15c02c87c5061e 0x55c2238c5482af 0x1ec43cf830f057e 0x18243de82d50366) (w 0x179439d895d02a6 0xf4020861d0f82 0x14744be87c5007e 0xf1a0a9c0e50ada)))) (q (q (q (w 0x1ea462187a70726 0x16c02a89bb1846 0x15741b980c50f6a 0x7666028a7282af) (w 0xccc3d342bf8bbe 0x17cc14783c90f36 0x16c02a8281057e 0xa940ec42bf814a)) (q (w 0x177c05282bf0f2e 0xddc60287a883b3 0x2f4215fc54b0f4e 0xf243cd87a7011e) (w 0x6240a882bf139e 0x7645848a0f0f2e 0x15401f803d0082 0xdcc09c80a500b6))) (q (q (w 0x55c3d6855d0f46 0x3942db81530c66 0x1ee42b6897d0a3a 0x55e1b480c5005e) (w 0x1e640c4c2190f3d 0x15462341d98286 0x152c1e742bf80b2 0x117c3d48c430f4e)) (q (w 0x17840ec8797057e 0x54c319855d02ae 0x156402d805501ca 0x4e406287b50b6e) (w 0x15b428e837312fa 0x1ac45dc82e481cb 0x1b445f86570db2 0xde40d984531262)))))))) (q (q (q (q (q (q (q (w 0x310c28f851d0c12 0x130c072804b0eba 0x1c1c39d895d1252 0x3143da85e50e86) (w 0x55e03689ee82a7 0x23545dc41d9850a 0x1e8c0ec88bf0db2 0x15e42bb8a2d0c42)) (q (w 0x1d0c494870702a6 0x1d743e085e50e76 0x3943df87c50096 0x1ea406287b50986) (w 0x175c2c9876e82a7 0xb963e2805b00b2 0x28b417285451265 0x1efc3e281530c32))) (q (q (w 0x183a0a9c7a901ca 0xd2e2c98621061e 0x22fc0e8869303f5 0x7ea1f7c33b067e) (w 0x7ee19d833f03a2 0x50c16d8aa107dd 0x15e4091804b0eba 0x1cec4c882850aee)) (q (w 0x1ed42f287450c8e 0x28b430c87c1018a 0x108607287bf0f8a 0x1e6456582190351) (w 0xb42b585630842 0x164c0a98559007e 0x3943df87c50f7a 0x191c5c8833a8843)))) (q (q (q (w 0x164c5f784758eaa 0x1a740eb448785b6 0x22fc34981fb0d7a 0xb6c24384c70992) (w 0x50c0a2813f04ee 0x10842f081891612 0xfc01e875d0082 0x1ed409185590096)) (q (w 0x54c3de8c05018a 0x75e3e280e50f7e 0x2542210c38d16c5 0x1884243c79f05ce) (w 0x75c3d180e50f7e 0xb5403144a98f8a 0x19443cf863512a2 0x271439d89911542))) (q (q (w 0x1f043d385e504fe 0x4fc3cb85470a92 0x12a45848143028a 0x75c3d1862105ca) (w 0xfc01e875d0082 0x1efc3e2877f0096 0x28b428f41d781ca 0xa145ec42e58f8a)) (q (w 0x8642f044a98f46 0x12a43cc8c050957 0x188430c87c10ab2 0x75c07287bf05ca) (w 0x158c0d481530f8a 0x276c2b587bd0b26 0x75c17286190f82 0xfc01680e50f7e))))) (q (q (q (q (w 0x1ea2072c7c50ab2 0xf402084c31806 0x54e06287b5007e 0x75e2f0844b0f61) (w 0xfc01e80410312 0xafc23142e58ab2 0x1e5c3d4813900c2 0x2e940a982270452)) (q (w 0x9dc16d8bef14c6 0x1e8c2b682e51612 0x157430c861d0f7e 0xf402085e50f82) (w 0x1f1406287b5007e 0x1d443a087150d46 0x2d7a15fc0e511b2 0x1efc3cb82e58ada))) (q (q (w 0xd7430785930556 0xa5418787bd0f36 0xb401582fd05f6 0x1dfc02c80570096) (w 0x1d042f287c1057e 0xbc3dc80e511b2 0xfc01e8b090f8a 0x2da445942958082)) (q (w 0x299430787ad0b0e 0x744181813f00c2 0x89c11487a905fe 0x2e9455e833f00c6) (w 0x25443d1812305b6 0x1c2c3bf804b0eba 0xafc38a86470d46 0x1d042f287c10aba)))) (q (q (q (w 0xbc3dc80e511b2 0xa543e280c50f6a 0x10401f803d1612 0x15b451687be805f) (w 0x99401742958f8a 0x86410d8b090f36 0x18240a9879f0bc2 0x156401f803d0082)) (q (w 0xa5407288d90ea2 0x112c52c402f857e 0x25443d182db0f32 0xf402087b10f3e) (w 0x17943e0855d007e 0x1f1407288d90e82 0xbe01782d5057e 0x2aa2072c57508cd))) (q (q (w 0xafe151849b00f6 0x283a17dc92908a1 0xd7a1aec98d052a 0x15c016802b0d6a) (w 0xd7449d402b80b2 0x1e5401582a90f2e 0xf45848979005e 0xd763e28041007e)) (q (w 0x1e6c3dc82971399 0x101c2398b530716 0x174242837b0f5a 0xdcc030807508c2) (w 0x8a43d486c90cd6 0x194401486570a3a 0x130c26384c902a6 0x2fbc09c8145097e)))))) (q (q (q (q (q (w 0x264445b89450a3e 0x1cec39c898d12ba 0xb6c5c187970bca 0x2c244bc835d0f46) (w 0xfc01e875d0082 0x1e543e2877f0096 0x3143da8295005e 0x1ee44e4860e8053)) (q (w 0x5443e289cd063e 0xd7602a8059032e 0x18403d8b450f51 0x1e6c12580850186) (w 0x4e40cb815106ba 0x16402b80550a3e 0xa8c06287b5052a 0x22dc3cf802f0f2a))) (q (q (w 0x1d0439c898d11be 0xd72254c5ef0e76 0x1d0446f879f150a 0x12a4136879b0bca) (w 0xa5401787950546 0x5442c389c686bb 0xc7c12a860f16ee 0xbfc30944a98f8a)) (q (w 0x56429582470b0e 0x12a43cd8a230f72 0xd743cb82830f7a 0x1ce445b874111be) (w 0x12a63cf82190f8a 0x214260c44708f9 0x2c0c12587b10f5a 0xfc01e875d0082)))) (q (q (q (w 0x1ce445b877f0096 0x1d0446f852b0812 0x564489838702b2 0x1ee451187bc89e7) (w 0x12a4146879b09e6 0x1e5c141802f0f2a 0xa0c2f787c506ba 0x121c3d1835d0f2e)) (q (w 0xa63e087c50052 0x15415188b50341 0x2634017879500b2 0x1ee42cc8ba086bb) (w 0x1e641ae879709e6 0x1cec2ac803f05b6 0x1f0413682410bca 0x1f1401486210f46))) (q (q (w 0x1ea41b980e4890f 0x12fc26181530a3a 0x1ed413684870c12 0x26340178795018a) (w 0x179439d899112ba 0x1f1401486210f46 0x53c0d040e58f82 0x154016835d052e)) (q (w 0x54e017879500b2 0x1eb40b98c3b08e5 0x95404280990f7a 0x2e0c3cc828d04ae) (w 0xc7c0a987970506 0x1e7c072879b0436 0x1cec0178795007e 0x1e8c2f28739128a))))) (q (q (q (q (w 0x1f043e280290c42 0x15ac51585d281cb 0x3943e2805b00b2 0x1ec41ee8acc81cb) (w 0xfc01e80410f7a 0x39601480e50ab2 0x1efa0a9cb830f2d 0x18411f40e581ca)) (q (w 0xd761bb813908ae 0xa7c3cf830f0b01 0x18cc01787950f8a 0xa406280e50b6e) (w 0x8a402e807488af 0xf1a243c2670496 0x27342a680a70936 0x65c0a884870f36))) (q (q (w 0x1e5c1b9866b0342 0x51428e87a90cae 0x131c26481390286 0x182428f84bf0986) (w 0x26344ae8991116e 0xb5458d873b0e72 0x1d743cf830f06aa 0x16402b80550096)) (q (w 0x1e543e287b500b6 0x18cc2b687c1005e 0xa406280e50b6e 0xfc01e84571612) (w 0xaa40a9404b8082 0x115c584804b04be 0x3942db856d0c66 0x31401f803d0082)))) (q (q (q (w 0xa43e0802f0f2a 0xabc1cd81a08053 0x1e5402c8055007e 0x1e5a025c029005e) (w 0xb6c0a7804b14c6 0x1acc3cd802d04c2 0x10401f803d1612 0x1e8c156802a805b)) (q (w 0x1e543e28295005a 0xb2015c029005e 0x18743df87a30ada 0xa43e2802b0c32) (w 0x238c5f740298312 0xf402081d68057 0xa60148559007e 0x8ea016c6af0e41))) (q (q (w 0xf603d802f8546 0xfe03782650451 0x952020c21714e5 0x2f62025c21b063e) (w 0x11042f0405584f2 0x16608d89b280af 0xb6c02dc261044d 0x316261893c814f)) (q (w 0x122072c029133d 0x54e34d80498052 0x2e1a0c4c21b16a1 0xd943a441d78522) (w 0x4960278124852b 0x2e0a1cdc26513c9 0x545b4445784fa 0xcce1348332890f))))))) (q (q (q (q (q (q (w 0x2faa254c00b1171 0x9d45bd400b8016 0x14360048b7089e7 0x137e26f803309c1) (w 0x138601480e9006d 0x67a291c1e90091 0x840d045598042 0x15d609c897c8abb)) (q (w 0x23ba2c0c61b0c19 0x77c0cf45c18226 0x1a2e0f585b08bd7 0x1832347c5ab0c1d) (w 0xc9434746978b52 0x3d607a82fc8d37 0x139a357c16904a9 0x12f425a80ed07ee))) (q (q (w 0xfac21f46b186c6 0xfcc273440d881a 0x12f425a80ed0d67 0x7bc0cc46b5881a) (w 0x21ca35fc13902a2 0x170430646c9960e 0x20c22e0c0290c22 0xc427347218ada)) (q (w 0x12d407680d48e63 0x50c3f14749897a 0x20343c182e48ebb 0x20c43f1882d0f3a) (w 0x1dbe1bb8a448edb 0xab415580231415 0x151421d849f1746 0xddc3ab477b8052)))) (q (q (q (w 0x1dfe24484768eaf 0x1e562e881b7041d 0x8a3cbc2af1551 0x6565058029032a) (w 0x18323ccc5490bb1 0x4b4289479b8b3e 0x19445c4865a8f3f 0xb7c3a586088f47)) (q (w 0x1d14323873b12ba 0xb740fa83388e97 0x5640ae81468f4f 0x1eb62c584868f53) (w 0x11da2acc5490ab1 0x34416847b5872e 0x1ef609c81ca8f73 0x185a3dfc10f01a9))) (q (q (w 0x189c5ef47c18b5e 0x3dc11c47c58556 0x22e60f181a89167 0x6a245dc26d147d) (w 0x6a62b3856103ca 0xda471c44b10f9 0x136e01484db09ba 0x14d456381e902e1)) (q (w 0x185a483c5dd09bb 0x246e19082cb03ca 0x27423c84410101 0x24ce07687be924b) (w 0x111c25e84c1096a 0x123c04e49398826 0x1b6a49dc47708fa 0x8fa36dc4f7163a))))) (q (q (q (q (w 0xbe249ec1c9038e 0xa4614495181f2 0x25e60e3823c92c3 0x118a4cfc27700c5) (w 0x3c407986f10bbe 0x121423249ad80f6 0x135c01b49af8882 0x23124d9c02909b2)) (q (w 0xa401b48c58052 0x23be01488ee806f 0x8a012c0290049 0xa447540238052) (w 0x23ce01488f291d7 0x29ea4dcc029154d 0xa456c49bb8052 0x1dce0148772937b))) (q (q (w 0x309a4dfc0291855 0xa461049c78052 0x272616288b88053 0x8f24e6c30904a9) (w 0x219a4e7c2371426 0xda4eac4410886 0x2b724eec2eb05d2 0xc943e049e592f6)) (q (w 0x227c47989a8940b 0x96c3bc80950bba 0x29d212dc16d062a 0x203a44fc4990a8a) (w 0x1f2a407c28504e6 0x203e40787cf04da 0x152c24c82990bfd 0x284e241892c91e7)))) (q (q (q (w 0x63c37b84a50aa1 0x3441eb8036831f 0x110c4728a1b896a 0x286e50d84b6944f) (w 0x28ae17982f1006d 0x3224f9c9f30bc9 0x1832516c027094e 0x16bc0244a2f8c66)) (q (w 0xc9412a4a3d8b5a 0x136c231416f82de 0x6fc10844db892e 0x17bc4c580ac9483) (w 0x52a4c5c2870032 0x291e53980810062 0x293610b828b0d5d 0x67c0ce81bf0425))) (q (q (w 0x2966319861094a7 0x6a2179c2f30261 0x19f432a4a7387ba 0x173c0e1820e8cfb) (w 0xc440244a758bae 0x7ac0244a7b8626 0x2a9e18482cc950b 0x1fa558c2db0675)) (q (w 0x12203fc46514a2 0x2c2e1928ad9864e 0x185a3dac4810f69 0xd8c1e44b11864e) (w 0x2c765ad89d09637 0x7e2596c07b135d 0x52411f4b2f8d22 0xa0c0fb8b1c967f)))))) (q (q (q (w 0x2d062ee823a963b 0x1b4a5a2c5a30c2d 0xfac1b846d38876 0x8a25a3c37d0792) (w 0xd8c25d49019202 0x40c3654b4b8886 0x92c1238aa3071e 0x102439c88b71606)) (q (w 0x5643a088df0a56 0x1b2e2b689da871f 0x46427c8105015d 0x2c0e2258c548233) (w 0xcaa5a8c10f0145 0x43c1694b5b83ce 0x25843dc4b5f8226 0x158c2bd89b90f73))) (q (w 0x22a41234b638432 0x2dae2f2889496d3 0x2dc64428bcf10c9 0x222c40582e5103d) (w 0x2dee3e187910fe6 0x1bc25c1c2a5046d 0xd142ea4b87853e 0x345868e)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,153935386189829),(2,1769933346462285828),(5,22971103372340579086237702),(6,23891640325),(13,145138219417609),(14,145140366901257),(15,145140367032329),(17,11275534473),(18,13423018121),(19,13423149193),(20,130306960498860),(21,486439341653401641),(22,1616823056242884630),(23,6678523088336269287572),(27,13691617436),(29,14942214005766452543494),(30,7859128224800700661913),(31,11363577188362450542617),(32,7822248250201748045976),(36,13825851550),(37,1148520721666203814),(42,66524815990820),(43,124259244089522),(44,16118471665027722502496899308154044420),(45,11363487116369903132708),(47,1950072933779144723),(49,11363464596172608577555),(57,10182836931263069331474),(58,10182981046451145187346),(63,7969952822025031942296),(83,1387144423049437220),(84,13540261456164526620678),(98,544988886930587704),(109,102770500966292360578662429),(114,113262516822174),(122,864795044384964757),(140,871594416043363449824990142472),(142,11806208971939439157273),(146,193137990638882247014594314246),(148,68010157896526370098634902),(151,864779649745649816),(152,1008894837821505688),(153,1008911880453079196),(154,1008911880453062808),(155,195720317820963),(163,10773132750418941878306),(169,71939646596776409353797790),(170,1612349146650714147),(171,4464526443736432091161),(176,10846928735012546469922),(177,10847144907794660253730),(178,752701700135556410725653381160),(179,188421),(183,9408879910273146044591),(189,693263348474096233524249149460),(191,66526628192324),(192,89464679908407982143356964),(193,3473529),(196,1148521271623344298),(198,1657386792661819437),(199,77380440014875341092094105),(202,5050916748533868956802937435594904),(212,8707921672961711882412),(235,869295345141883030),(236,4464526443737036070937),(248,3481929),(252,11215908654132681343016),(253,6491123774564741343056225133461536),(263,864788446912544936),(264,1080961229026328744),(265,1080969475564880044),(266,1080969475564880040),(278,29017724903431166723489798),(289,3121273),(290,66526158290964),(296,18776927656597554358921924727409786884),(300,8486331036855090610326),(301,77077581330120440196440217),(329,529896674495535178072458576030),(330,1080994768224952517),(345,1121523865061089433),(351,7859218298442515480729),(363,96725429056287803458363437),(364,8458064414020683719204644927356932),(370,34155954681119577668190214),(377,67706967192911531851628696),(378,105565801365684),(379,20737523748),(381,229254349103172),(386,279808000370307792283749187590),(387,9408708772937214533798),(409,31133049917344037327937561),(411,869297544769216676),(418,72846562344924367744917689),(421,1148550411902787771),(430,841856053016797495743524446245),(438,14765744282),(445,1459212463857270853),(455,62641958567838162789321550311955939332),(461,28412966877251568434323481),(472,66526158331940),(496,186922681638989),(499,13577312605487772573765),(503,3568271690894264748228015965825468779053842436),(513,1657386792527847503),(515,188022327468054),(518,131956429430987),(525,107606204348333668304265248),(528,103366958043226976517808153),(531,12396644407632502292552),(532,12396716465226540220488),(542,1067476271016558792),(543,1080987069898670284),(554,3136252770294392332313),(555,66527701671977),(570,115159593229663470231158816),(579,2089303612203088261587729672962052),(596,210470662604424519479910858758),(597,124258908332213),(608,120410953269398),(621,8301994215350193037460),(622,8560329705973257519272),(623,123160135155924),(624,112161730027669),(626,1017933926738911415),(633,34156139193601260115107881),(646,1032471312351318007676605169670),(657,131405465313438),(684,72845197051658138817970329),(686,70125113957525223174865049),(695,1657386792662081613),(698,23892107377),(703,16108069098),(704,140204444598497),(736,140754602746007),(757,70124745022643199228035208),(758,206716306726967),(778,1153061708514181295),(794,1751918947952803844),(795,59379332710420),(796,23576378015458226969116678),(797,1541621601013594069809542570573828),(798,3187039),(799,229254349103177),(800,1896097360766238773),(801,50583239688228),(802,13023910282176974364720),(803,3547457),(804,29319919527919613718749209),(807,3252489),(808,14315015698961427202052),(809,421962763946136531938021967906628434001924),(810,14610163604140780027908),(811,14794631044877875544068),(812,1531277205324603421),(813,14351918195407746891782),(814,1582216129875072045039775274549252),(815,14610172612439680614406),(816,463918595072901142),(817,3186983),(818,77380144655277889508679840),(819,3219749),(820,3252501),(823,77380144655278989020307616),(824,3449113),(825,206716306726965),(826,3514649),(827,3219805),(828,14647093112288856678418),(830,10810134324956612395012),(831,3350823),(832,3350833),(833,3252519),(834,1040449723637678232),(837,8855513644349823500479),(838,1612349146651091017),(839,1153061708111528111),(842,14905257468874591666216),(843,140754603040975),(845,1153061708111470767),(846,3449141),(849,3547445),(850,127008090284242),(852,3449143),(855,7010591510958326538409),(856,1008926727283032261),(857,1008927826794651804),(858,8855446082107867807953),(859,96717644530287597978984473),(863,8560118005444689322021),(864,206716306726937),(865,1071985919098699949),(866,3219781),(867,3252549),(868,123159933780061),(869,8121098276),(872,3449161),(873,9445818456958035034265),(874,3514697),(877,32154284995056160575826414059606857065925531795460),(879,13577312604387119996969),(880,3449173),(882,3394583748519991353369),(884,89464679908407982143356936),(886,3449175),(887,15906717853),(888,7859159753297432559769),(889,8670987648569892716740),(890,237712598167494355054963589124),(891,1153058408301502617),(893,1121523314298650777),(899,3514721),(900,3449189),(902,229255758389321),(903,28254445676),(904,34155954870292205582065737),(907,3023207),(909,3449191),(910,195720653742153),(911,2941285),(912,16107651181),(913,3187055),(914,33551454981403058062360582),(915,1121523315104096440),(920,1008927826794610861),(921,9408956502256828285115),(923,828761849185239188),(926,11437526296993122934806),(927,1896051180807946265),(931,8855509141299683492042),(932,986403780672569502),(933,13909331456075047043101),(934,1071986469458690267),(939,4058770141606411051078),(940,6973698021711395790996),(941,8120729636),(942,102265856106533),(944,68010047216050380687458440),(945,140754602696887),(946,77380661380308926490812592),(948,140203907358895),(949,1144051209113092180),(950,8855473085561676562485),(951,4058770141606545367113),(953,9445881502405955690675),(954,1121523864993988761),(956,7121298996998348021926),(957,1121528813467541697),(959,1121520016703504582),(970,5192893617573557357036902855041192),(971,75263602169766953224446100),(972,77380144848943669944123561),(973,140754603090127),(975,9445746394416664813721),(977,2256065416017525220485614090073118354050607751473861279748),(979,11806425149670295011373),(980,88255385108873683681992741),(982,18777597042969886889139085033091497988),(984,119860593279134),(986,968391031967572169),(988,66196215737755668879589533),(990,8707709976289488486437),(991,102265051635863),(992,140203236245679),(994,1121528812863496361),(1020,864790092622274615),(1031,864791194214801465),(1099,864791196093849657),(1100,7084369445960928378933),(1101,7859141737249454194841),(1102,7969952822025031950489),(1103,1148554810352115913),(1104,7969961829224420925593),(1105,1715904447135522836),(1106,14462598659850004201478),(1107,193132550029958606017521565700),(1108,255039224175588326885526994948),(1109,8338914725097725542596),(1110,8338914725097725567172),(1111,869299194237984922),(1112,1058466873409683663),(1113,8154307658476785385629),(1114,23892107372),(1115,3383607),(1116,105015844110507),(1117,421970241644703555866571731599844341497860),(1118,129758144454826),(1119,14499483139698522718212),(1120,15033917536),(1121,3800452668132514504777),(1122,8781708649255677542556),(1123,140203705983135),(1124,28413151353713248679927833),(1125,11437445230550160171049),(1126,1531274456545533971),(1127,229254349103124),(1128,129208120131762),(1129,8781708649257825312970),(1130,186923151433801),(1131,11437373172956122243097),(1132,3481957),(1133,7121289991998116454554),(1134,186926976696405),(1135,3481959),(1136,255041945107304749733985255428),(1137,2080979),(1138,120960977641626),(1139,7010609527555657932954),(1140,990912327229857971),(1141,130305752391836),(1142,140204444623086),(1143,131404995747998),(1144,981904030073552968),(1145,1121513418693992617),(1146,1058466323385409690),(1147,3136275288292529184809),(1148,3383655),(1149,140204444623083),(1150,59379802611785),(1151,1121496924677259414),(1152,544968544019193876),(1153,1540287703718486089),(1154,1612476689999913039),(1155,8560329690579020964008),(1156,1148524020133961878),(1157,120411020517526),(1158,3023129),(1159,1153058408301600951),(1160,15772303538),(1161,544992184458739750),(1162,8121057348),(1163,1153058409375342775),(1164,3088753),(1165,1148521271623303343),(1166,3088743),(1167,207265525833801),(1168,2924853),(1169,306277763768557604),(1170,65289927178883674611581077),(1171,1121523865061073065),(1172,3416405),(1173,2793801),(1174,118761685950662),(1175,3394583746320766631961),(1176,1531274456545533977),(1177,121508518387863),(1178,382846104058011673),(1179,3514709),(1180,8818530073762952954042),(1181,7933045818131062636702),(1182,1067454278904684692),(1183,123709756711066),(1184,129207314825370),(1185,544968544019193892),(1186,3383639),(1187,123709488275606),(1188,869299193969549462),(1189,1148524020402397338),(1190,696325),(1191,22817710085),(1192,995401083450245292),(1193,1481740908562669641),(1194,1153058408234655928),(1195,126456656363687),(1196,77380144857966262831554733),(1197,1121523864994226360),(1198,3416445),(1199,207265190346812),(1200,112162871140533),(1201,1153058409375342761),(1202,140754602696863),(1203,117658147291287),(1204,1121500773102297254),(1205,196823789453415),(1206,3481897),(1207,1121500773102297238),(1208,196828621758567),(1209,544996034964029478),(1210,869297544769233046),(1211,1531270607113986073),(1212,8744603467186022228116),(1213,96717644530285399425548319),(1214,23891681316),(1215,11437373174605322559519),(1216,1121515067961417897),(1217,34156213174254881401921609),(1218,2629943),(1219,3449209),(1220,1153058409979510985),(1221,4464440851152175808532),(1222,3416421),(1223,1607825203843858440),(1224,3416373),(1225,1121520016770474165),(1226,1153058408301519029),(1227,196825936937063),(1228,1148554810352263384),(1229,4464621025928227291209),(1230,11806208971939237896224),(1231,11363487116369768685587),(1232,8781695141208057897161),(1233,140754603008207),(1234,2924841),(1235,1148521271623344282),(1236,8781695141208057634985),(1237,1612345297286537254),(1238,65289853400927223747420313),(1239,968391031027605652),(1240,1540278906014588953),(1241,121510733455532),(1242,382846105064603668),(1243,10330469444392132485142),(1244,132507057873052),(1245,71939757254703061325463722),(1246,8892402629447102578844),(1247,918837140670292132),(1248,1612345296145539113),(1249,959382179283705925),(1250,23891386441),(1251,136901614280841),(1252,105014904578203),(1253,77378373745326066475860128),(1254,7121285486749557342374),(1255,5030565002197725974164590453653668),(1256,13577312604388260913200),(1257,13577312605488510935113),(1258,14295916630),(1259,28253716516),(1260,66527701696548),(1261,8121057316),(1262,112163139592379),(1263,1153058409375244457),(1264,9187302805307043135638),(1265,17181958255),(1266,29231292870764793461557929665670218224916441907204),(1267,436895897461628953),(1268,13577312605488510672937),(1269,1540282755446136857),(1270,495452590168531014),(1271,544986138151419924),(1272,1585326998728319008),(1273,66526292525078),(1274,2089323421359964295876775216545796),(1275,12986944728738600329241),(1276,4464548966684787482649),(1277,1612349146650828835),(1278,66526628192333),(1279,544986138151395353),(1280,34155733495852522185236550),(1281,1612349146650828841),(1282,140203236188335),(1283,1121523864994128056),(1284,23892697156),(1285,75264524646608068895383688),(1286,1153058408234393753),(1287,195720317935657),(1288,126038486647647107098779684),(1289,136903627808966),(1290,140754602672239),(1291,196828622020711),(1292,1396220891603853350),(1293,8670960626972128403628),(1294,636377956169790530427052294327),(1295,32644576212320437915787296),(1296,65289853400927223680278664),(1297,140754603040999),(1298,855787295844245658),(1299,8670960626972329730220),(1300,1616854396015837264),(1301,112163139592373),(1302,41210611658986027296301700240565780628),(1303,9408956502256828285120),(1304,1080992566851936337),(1305,188026622558295),(1306,124259512524978),(1307,9187564043225441697945),(1308,208914793332796),(1309,1540287703248609302),(1310,140203773452446),(1311,51509674140279809373863340210860900356),(1312,1080961229026295973),(1313,23891681348),(1314,4058770141606545268804),(1315,64079857656643871738888341),(1316,99136086636484344456749124),(1317,3481969),(1318,855784546662473897),(1319,195720317935661),(1320,972894631594852509),(1321,594281343638898662748470952072),(1322,58337681405927365620793497),(1323,1531274456545697812),(1324,9408956502255888498878),(1325,202317723713616),(1326,1121528813870317761),(1327,124258908332215),(1328,1148554809949610209),(1329,486421748863377449),(1330,1121517267924459668),(1331,140754602614943),(1332,414377899861647401),(1333,1153061708514156719),(1334,1603401327533981781),(1335,1153058409979224233),(1336,869295345343127705),(1337,8707921672962852733100),(1338,633898146676441610717519790248),(1339,12988048112296238112800),(1340,8523251547150365376681),(1341,113262651236535),(1342,1612428867082706982),(1343,9445854480807251869865),(1344,7969898772228406386757),(1345,123156108107928),(1346,131405465510046),(1347,8560118009301034123301),(1348,1121515067961442473),(1349,17114316911),(1350,1121523864054464665),(1351,207996898847158483316971274244),(1352,9187383865151929393302),(1353,60755311598650549368701076),(1354,116560313409685),(1355,1121506820483260569),(1356,1153058407294771353),(1357,1396146674501820463),(1358,9445818464106941358256),(1359,950363987597811866),(1360,1387139475112697881),(1361,1396176911138742319),(1362,130307832791211),(1363,7121289991998452154522),(1364,65289410679062857581273236),(1365,11437373172956055117849),(1366,120411020517574),(1367,8781708645408662216902),(1368,11806208975238511108128),(1369,1062978720179642575),(1370,9445818463007429746864),(1371,8781690634858913194150),(1372,65289410679062857581273238),(1373,8265136757100646998196),(1374,96717644530288698296016921),(1375,8633891473697612832933),(1376,1121502422638174372),(1377,981884784526155799),(1378,819747501359243321),(1379,130857454854342),(1380,7969952820925856006280),(1381,15772328114),(1382,9482711950605160300746),(1383,13209012797537443446854),(1384,99136086609449551411879961),(1385,16108044397),(1386,8892402627248079315142),(1387,8781708636061336756398),(1388,1148531167496429742),(1389,7859182271295569412253),(1390,2292152470062705267505270049783812),(1391,186923151433805),(1392,186923486978125),(1393,1153058408100274329),(1394,193520556818449),(1395,1153058409308422345),(1396,1153058408301519001),(1397,1153058409979633848),(1398,111225344855148633401073705),(1399,96718234970215894344867865),(1400,972895731106373785),(1401,126038486647647107098779689),(1402,1153058409375523029),(1403,1153058408234492057),(1404,1085496718383702214),(1405,12101424440460393652249),(1406,9372022455321329320094),(1407,75264192528649149941842056),(1408,3394583748519991353364),(1409,15772385499),(1410,12986944724889437282336),(1411,119860995301469),(1412,927840490963058740),(1413,140201558532279),(1414,98966449619093),(1415,10920724722354997215240),(1416,140203705950367),(1417,1017928978064244807),(1418,17047396563),(1419,8117535783464169840788),(1420,990910129817329860),(1421,8560226110537645736072),(1422,36574175493945281862967337),(1423,9777116656828877504516),(1424,66498779337643690846019736),(1425,96717644530288697490612249),(1426,10920972421984172711944),(1427,1121528813870317752),(1428,15168397490),(1429,22951944199),(1430,968391031027835033),(1431,14314961658515886014504),(1432,202317723713553),(1433,1121520016770474167),(1434,77380144655278989490102432),(1435,13135104218557390168172),(1436,1121520016569147575),(1437,8892389116999288766630),(1438,9187518980837935972488),(1439,6936804533563641110676),(1440,1022418282630906004),(1441,100065961246871),(1442,140203505017022),(1443,70126036411838444030443656),(1444,140203236384958),(1445,990912328840552602),(1446,9408803352927771230359),(1447,1835104),(1448,117659959255191),(1449,7890624882221308542132586534797318),(1450,4169459615997507575881),(1451,13171484235866900537385),(1452,231454445838377),(1453,9371810785588482990238),(1454,4464621033075992297528),(1455,842270998262964375),(1456,855786745484386458),(1457,596759038692808011505621967018),(1458,12618036865012607672345),(1459,8117553796212875288733),(1460,51509674117992052742082590518074802180),(1461,25235013880),(1462,208913383825453),(1463,1724175665335251888982071854546948),(1464,1531363526316818500),(1465,140204444229822),(1466,140204444229819),(1467,1153061708111863998),(1468,554662426678488025538321612936),(1469,9371981917426386534513),(1470,9187528011130357809312),(1471,3136275291041308254249),(1472,1153058408301404313),(1473,9187325324955051434148),(1474,8781713157805590405295),(1475,7859182273494592667801),(1476,911217564834510601242796285999),(1477,1531274456545599517),(1478,186922681475101),(1479,544982288182976537),(1480,17114710079),(1481,544996034964021289),(1482,140202833617055),(1483,188186231035228624215785734148),(1484,1860017436120891414),(1485,1540282755446136863),(1486,990912328840544404),(1487,544983388365717526),(1489,9187564034978299257016),(1491,1121523315305283753),(1492,117659959304343),(1493,8670825501388973662362),(1494,77682892866741631346016448),(1495,9408956497308086173886),(1496,15975263202939601338387),(1497,9408686257138100986026),(1498,1121528813870391512),(1499,7140240110045289810226628444880928),(1501,11806208974138999431207),(1502,11363464596172608692259),(1503,1148550412104114359),(1504,69520245214845787197210774),(1505,131407075934375),(1506,140203705983159),(1507,1013430327111508121),(1508,140203907686590),(1509,140203504820414),(1510,8892393622247847977167),(1511,186923486978116),(1513,1148554809278374072),(1515,8560118005452407636007),(1517,66524212011053),(1518,1062978720179380399),(1520,1153058409308496073),(1521,1153058409375604937),(1522,1153058409979584713),(1523,84628017358724685541613588),(1526,103373488145576027773673492),(1527,1711427238203236405),(1528,1148547113099509926),(1529,544968543952085028),(1530,1008927823371681944),(1531,102266259726501),(1532,8006846305223574782101),(1535,995399983804268701),(1539,129206911951029),(1542,8560262143732711194760),(1543,12986944728738130567197),(1544,11437274093764252966950),(1545,927837191354384408),(1546,8043739782374401204373),(1547,1044962122311213222),(1548,8781695141208057569449),(1549,9445818456959310536905),(1550,119857573249179),(1551,7859159754946901352601),(1553,1121517267924459716),(1554,36574175502958527894716457),(1558,1153058409979240617),(1559,58337607614451320251367581),(1560,1044953874766045320),(1561,8117540287063797440665),(1563,534854781291855223646099546248),(1568,1022438076189417682),(1569,59380138156105),(1570,574473698178451860764287598728),(1572,8121098308),(1573,1387144423116546068),(1574,8375691108658105884822),(1576,96718234826097957221507104),(1579,846779546430898324)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1846902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xee61e083b908ed 0x28ba5d0c289046d 0x26ac42b4ba5862a 0x3524d5c8711116) (w 0x203c2f34bb981d2 0x2f4608888e4901f 0xbe25eac2db14c5 0xe125ecc033006a)) (q (w 0x12d25efc3bf07e2 0x1fe444c4be98896 0x207413088449133 0xd8c5f4481d9132) (w 0x22660a681ca908b 0x12d2279c2db09e5 0x189c4874beb86c6 0x207c133880a921f))) (q (q (w 0x1d763ae87f697f7 0xca25fec2170475 0x43af4c01808e 0x1d7e1ce8aac8003) (w 0x11f423b84911685 0x22545fd85e69807 0x30262218bea980b 0x8f2605cb7b1125)) (q (w 0x44406a4c2192c2 0x218a614c0ed184f 0x24dc3a085e508a2 0x12f2431c71311b2) (w 0x189c4ac49379852 0x30a6515823892b3 0x110c26c8c270979 0x309e1fb838506c6)))) (q (q (q (w 0x30ae1b1844b126d 0x1fda61ac5a90091 0x30ac422476d8eda 0x1e7e311879e9857) (w 0x12f261cc17f1049 0x7ac3064c3b81aa 0x2ff61458bfc987b 0x8f411b828d0101)) (q (w 0x311e26a8036987f 0x24de22583dd126d 0xaee16082bb0395 0x2aba160c2191841) (w 0x23bc3064aaf8b52 0x14544484c21955a 0x290e5218892989f 0x1782629c1a50acd))) (q (q (w 0x1472161c4bd0586 0xb0a431cad310c6 0x182c20b42c38896 0x85415d85e098ab) (w 0xb0a15dc321061e 0xb0e615836506c6 0x2ea60668ba90191 0x1fe63fc881d0fe9)) (q (w 0x27a40ec149046d 0x95414bc25d052e 0x31660248c2b82d2 0x1f2a62dc7210c11) (w 0x159a62ec26704fe 0x51a62fc56103ca 0xe2c4e0467d8cfa 0x318e2c9861298c3))))) (q (q (q (q (w 0xe2c5e7892b075d 0x27ac3ec492b884a 0xad40cb4c6590da 0x57c01d4c67804a) (w 0xee595852b120a 0x31a610b828b046d 0x31ae4058279108d 0x12e20fec1fd0395)) (q (w 0x130c4124c6d821e 0x1b5439a4c6f9056 0x31ce030823c98e3 0xa7411b4c7585aa) (w 0x2f3c42f4c779456 0x37c19f4c799102 0x31ee24b8c3281bf 0x12263ec4470969))) (q (q (w 0x186c3084c7f812a 0x8dc15380809903 0x130c4414c83847a 0x20c44958826990b) (w 0x208c415882d104a 0x85c14787369257 0x158462f85b2990f 0x322606984b88b67)) (q (w 0x2304645c4c310bd 0x147446c87510c12 0xb9c5c34c8d95a6 0x31443f74c8f8432) (w 0x2182628c88d1086 0x50c5f94c85990a 0x223c40387ef1032 0x159c16385e09923)))) (q (q (q (w 0x324e30c8a6a858f 0xb2a0fec1a303f9 0x16840244c9592c2 0x27740fe8036992f) (w 0xb2c0ed835683fb 0x326610c82e70542 0x1cda645cc8b1101 0x12746194c9b8102)) (q (w 0x327e4ee82ce993b 0x20d2650c5450709 0x22441b2836318a6 0x2242651c8451366) (w 0xdfc2a64ca598a6 0x328c1618bc8994f 0x184c2e684169953 0x32a465345cd8b3e))) (q (q (w 0x8640dc8c94994f 0x69445e4c958582 0x1142d988909953 0x29144364cab81aa) (w 0xb1c5698853110e 0xdcc1b18365097a 0x161c5e4844306fe 0x284c65182c30c2e)) (q (w 0x316a163cca706c2 0x26344ae851d0c0a 0x544416852b0e32 0x940db81b9032e) (w 0x4242d880c7117a 0x1efc06a80450086 0xd8c1bf84bd0aa2 0x185c2f98587058e)))))) (q (q (q (q (q (w 0x329c65186111792 0x116426c845d1366 0x12fc16183730886 0x10cc20b4197908a) (w 0x258410c8c82858f 0x18442818aac8f7f 0x177c2588b609947 0x2cd659a8036994f)) (q (w 0xd8c652c3651949 0x112c35884d5006e 0x21141fb8197195b 0x32c661c888e995f) (w 0x144c6588acd0b65 0x32bc06a80450212 0x2f7c1b284bf06e6 0xd8c25e83850782))) (q (q (w 0x65c22586b109aa 0x1221e0c84507ee 0x218c2e6861f0c2a 0x12fc1b980d318a6) (w 0xdc1b184bd06ca 0x1ac41b083c109aa 0x21141fb81970896 0x30e441943c18586)) (q (w 0x211425f83730782 0x135465543c1832e 0xd941b186b1097a 0xfdc1e08ca10896) (w 0x17366578197108a 0xf042e68c810d61 0x65e0cb844b0586 0xf0642283f71959)))) (q (q (q (w 0xf044228ca51365 0x12f21e0c83506c6 0x1736225804901a6 0xd8c2d687c1105e) (w 0x65c1e08b450c2e 0x2d1441742c38586 0x68c1ce85cc8783 0x21160e282fc8c2b)) (q (w 0x289416881e30355 0x1cc601a8730959b 0xb0261cc3d90091 0x1ec2564ca589ae) (w 0x117a655c45f08ce 0xd9c23e4cad89a2 0x311e2698c46995f 0xb4a5c2c5971709))) (q (q (w 0xf0c2874cb18bbe 0xda1e1cc470a22 0x12dc25a80d107aa 0xe4c1b8450f8896) (w 0x32d64d984669967 0xdc42b084150b65 0x17522d9c44b07ba 0xf645f44cb7885a)) (q (w 0x32ee19180489973 0x130c4274cbd8642 0xbb461f48499092 0x26cc472484f8062) (w 0x2a9e10d8aa6987f 0x32fe17481bd0595 0x12e42ef855b05a1 0x238c25d455b9436))))) (q (q (q (q (w 0x27745534cc187ba 0x110c2688c7a9987 0x41408080ae998b 0x110c03e8cb4998f) (w 0x30fc4d98b20996b 0x332607684bc9643 0x126c44ec4431139 0x220451885ba9997)) (q (w 0x274c43f4ccd911a 0x117a667c8511112 0x134460d4cd188fe 0x39e073812e9837) (w 0x15dc28e4cd38212 0x6e40a54cd586f2 0xdcc504819699af 0x110c2498cac832f))) (q (q (w 0x54009852c9413 0xf5c26983fc995b 0x69401b4cd98af6 0xc2461782cb19b7) (w 0x147266eca2b042e 0x146437943e987d2 0x10a621484fe8de7 0x336266fccd5117d)) (q (w 0x1472670c57b0586 0x48c4f884ff07be 0x1d0c383873b131a 0xb2c0688cda93e3) (w 0xe3c4e04cdb859a 0x3396200852899c7 0x336a673c4d11605 0xcf44b0821905fe)))) (q (q (q (w 0xe0c26b83fc99d3 0x33ae2bd83d7086e 0x33b610c896119b5 0x32ca660c0d11981) (w 0x289a659c51907ba 0x14643a64a279366 0x34c5b08c3e8e9b 0x336621c8cd899df)) (q (w 0x1ee610c87b9006d 0x1732678c0d10979 0x14641ee8bcd170a 0x156c0788510970b) (w 0x1b0a679c0d1188e 0x26f267ac51907ba 0x14641ee8371142e 0x1996315866499ef))) (q (q (w 0x8da539c51914e5 0xbb40a48cf98432 0x338621c8ce099f7 0xc2466dc9dd19b5) (w 0xe2c1da4cfd8436 0x136029804d0f56 0x33dc06884d90975 0x2d9a029c44307ba)) (q (w 0x15f44dc83dd1366 0x2774185835a8977 0x2d9e0d182ca8f57 0x16a67bc0d50971) (w 0x2e12490c5211242 0x340626a8cff9372 0x276c405813918ad 0x21942f2873b05b2))))))) (q (q (q (q (q (q (w 0x15f44dc8a2701ee 0x1df43e18b850ad6 0x224441a84bf0f22 0x224207bc847112a) (w 0x3de07b8c579606 0x315c44880f919fd 0x340e2be8b8499ff 0x3de07b8cff1069)) (q (w 0x196c36c811b0851 0x2242214c651117e 0xe3c5674cff9a02 0x52c11f8289103e) (w 0x1df43e1845300c2 0x237c49482e70f22 0x1cec3f984bf0e82 0x2e121c7c88b0bca))) (q (q (w 0xe3a66eccdd07f6 0x3dc44a8553074e 0x215c1bb80c4871f 0x31644a838f0a92) (w 0x152442b835d0761 0x31412f82710fe6 0x24a44488cdd103e 0x221439885e50e76)) (q (w 0xb9c44a84bf19fe 0x31662b886501ee 0x237c0cb80531121 0x179439d8741131a) (w 0x14e44a80c51116 0x115c0a186051285 0x18fc42b85490fe6 0x22542f2873b1016)))) (q (q (q (w 0x152446a8856818b 0x1cec13e89290fe6 0x202c44a85e5018a 0x2242029c4bf00a6) (w 0x21944d980c59a06 0x30ca029cc5700a6 0x14c41a40f78936 0xd762238cb280a7)) (q (w 0xe3e26984350a15 0x8e21d8c35d1121 0x142a31fc0ef01e2 0x1344221845f077e) (w 0x99c12443bf8926 0x337667d89b29287 0x15344c681970761 0xcdc41a4cff80a6))) (q (q (w 0x1bd2682c29d1a03 0x24041f280e3089e 0x211c63582db17de 0x341e405877d0f86) (w 0xf7c2dd81650b85 0x1be437e88bf0d02 0x2e3c30389fe82cb 0x1be667f873a8d03)) (q (w 0x1284151838f137d 0x13b400f8cc6871f 0x194445f863d0c9a 0x76626681d88dfb) (w 0x6bc4ce81170785 0xf0e27883a70dfa 0x1b642c5842716b9 0x1b6632888bf0cb6))))) (q (q (q (q (w 0x1b640c6813d0f59 0x11c4237808d0112 0x1f7414281d90786 0x219466a8905071e) (w 0x211c31783bf106a 0x15341d3854f02f2 0x1e443be87c3112a 0x237c52584f10ada)) (q (w 0x19d439c89450e82 0x4e43a286470e86 0x224c39d898d12fa 0x1be4438888b00a6) (w 0x25f409c854f1a0a 0x14c449873b131a 0x24046618bfa8113 0x2a5404186070066))) (q (q (w 0x184405844d08a6 0x20c50488648107 0x4b42508021019a 0x27ac40f40838552) (w 0x2fb416a84ed154e 0x11840308b0d1202 0x219422184d10926 0x2a84340890502ca)) (q (w 0xcbc04187dd04fe 0x202c0a288351a0e 0x65c37c88710112 0x251433a8a4312fa) (w 0x25744c88a4b11be 0x1ce43a1898d1252 0x5e42a6873b0e82 0x1df43e188950a9e)))) (q (q (q (w 0x14c449856d1116 0x20e44a85e509e2 0xb54044c8dd047d 0x23643284c31472) (w 0x2320b2c93d1365 0x24a44ae81971996 0x1b2c39d8139131a 0x15342a782a30bca)) (q (w 0x22140298893112a 0x7c08c408d8106 0x18f432784ef0233 0x27e432886550806) (w 0x15b426181d919aa 0xb7c58f438f850a 0x2c451c89f1003e 0x119458c8061097e))) (q (q (w 0x111c1c788650902 0x1df43e183a708d6 0x1c1c33a87411496 0x1d14323841b0e86) (w 0x2574091856d050a 0xe3e2f2873b131a 0x8fc3d1828b103d 0x27e403082d509d6)) (q (w 0x335422989051472 0x1df43e184c303b2 0x24a436581390f22 0x22dc3a088df1496) (w 0x191c20d8739128a 0x48c2b682850e8a 0x179439d898d12ba 0xb540f9833e83b3)))))) (q (q (q (q (q (w 0x207c3258c690cb6 0x2c45f38bed003e 0x7e3c887c302f2 0x7c0308ca51739) (w 0x21c40ec8865120a 0x191c0cb8835071e 0x263446f89450cea 0x1ce43a187450272)) (q (w 0xa14365873b0e82 0x2343ee81230bca 0x15341d3854f02f2 0x14c449888b112a) (w 0xdea00fc083110a 0x1324547408d8d8e 0x290c5f784c3098e 0x1cec0a2898d12ba))) (q (q (w 0x202c635867313b2 0x15341d38847003e 0x15b43be87c3112a 0x20c44280531126) (w 0x1b2c09c8d00803f 0x7664498895053a 0x257422982250c11 0x1794365873b1252)) (q (w 0x289a1c7c56d0986 0x14a42c383bf8d86 0x14641ee8371070e 0x22a412543c38886) (w 0x20d41e1889088d7 0x1d044c688df032e 0x202c1c788650e76 0x22142a7801f03b2)))) (q (q (q (w 0x2254449888b0106 0x7e44a85e500a6 0x28fa029c49b08bd 0x1472041c26d0606) (w 0x12a20ecc51f0952 0x56c295406980d2 0x14ac0e785bc82b7 0x73e46f8a4b0b16)) (q (w 0xda1e1c9c90979 0x164c3a644939952 0x112c37944a9803e 0x13be2c9860c89db) (w 0xa8c0668193047d 0x12a42e5860c8c5f 0x32d2254c01f0b26 0x112c25e463d8062))) (q (q (w 0x183e65e860e8d8f 0x2c0a36cc9371605 0x2e72379cca91366 0x48c5f346f99772) (w 0x210c44087d91032 0x1eb6254882e8e9b 0x44c0888caf0979 0x16844cec04911bb)) (q (w 0x111c306879b1792 0x217c46a8852937f 0x30440af80589393 0x214c40c8ab1138a) (w 0x1e3c3bb88431102 0x16644388070f76 0x1d144c688b70c8e 0x1fe42f3873b0e72))))) (q (q (q (q (w 0x27c602483ff035e 0x524160845b1249 0xbfc19089f1165a 0x7c4638617178a) (w 0x135c4d984d90aa6 0x21b44828058924b 0x2f243fc82ff110e 0x237c30f85c5178a)) (q (w 0x22dc3a0873b131a 0x1d143238739128a 0x1d363a6886c80b3 0x97c15187f980c2) (w 0x258467d82c118d2 0x1d0c33a80590292 0x135c0d789250bca 0x187c3d684a91366))) (q (q (w 0x172c16185c5003e 0x24a44e440598aa6 0x12fc02c85e50e76 0x32e402440598952) (w 0x7c46386170642 0x1663d685c500b2 0x154e42182db1921 0x1fbc40c826d19c5)) (q (w 0x1eec3c787771086 0x17943a088df110e 0x2f1402c83a70a92 0x7c2e287ad0952) (w 0x1e6c64b860c80b3 0x1643d68bc90646 0x1343d24059803e 0x161c501404d8f6e)))) (q (q (q (w 0x17163b186131032 0x1a343f7854910a5 0x17943a088df0b8a 0x184c2c3888710da) (w 0x12a43d6830f0c42 0x7c02c8621137e 0x12a64dc8bcc80b3 0x223a2e2cc271811)) (q (w 0x1643d685cb170a 0xefe1ed83be80b3 0xf6c2548cc91161 0x12402c879a8f6f) (w 0x7c3d683210646 0x239202cc01f1792 0x4445dc46f98df2 0xbe23d6c8e5173a))) (q (q (w 0x136406a492581d6 0x110c45884bd01ab 0x15824dfc3db008a 0x7c2d489c98a32) (w 0xfec67b49f187b6 0xe4455749ff8066 0x1642a68633085e 0x188c3984a3f803e)) (q (w 0x16142ed88b1147e 0x26fc4f889ff0e8e 0x16400f85a907b6 0x32ca4f8c82f008a) (w 0x27fe22183b98772 0xc5c51fc3190091 0x1be2553c633152b 0x4244a046f99812)))))))) (q (q (q (q (q (q (q (w 0xdc2557c29106aa 0x237c2c38519132e 0x25f441849978e82 0x265c2af81cb0272) (w 0x26cc10384430586 0x257462d82d5131a 0x1a522afc4bf0e76 0x20340af85bd0076)) (q (w 0x14ac418879d104e 0xb54557855f0ad6 0x292c46f894518b6 0x1cec3a0873912ba) (w 0xcbc22181790bca 0x6bc25f80fb0b0e 0x16ac02489b3040e 0xee4ff8b030c2e))) (q (q (w 0x20b22afc20706a9 0x27c43198aa70076 0x7c02c854f0a9a 0x1a5626886f88077) (w 0x1a5634a81110c2d 0x12d42ab82c31411 0x24fc34a844309a2 0x1642a6801f0076)) (q (w 0x2a9c30b403b905e 0xf5c4694557803e 0x234e0708b968d2b 0x155e02c89f10aad) (w 0x2e5a4cbc29d1851 0x15bc1c789ff8366 0x1e74415882512fa 0x2e2c2c387671062)))) (q (q (q (w 0xcbc4128c6f18b6 0x2574494898d0c66 0x17943a08a4b0e76 0xee02c803b0aae) (w 0x65c2abc38709d9 0x1cf440641978a52 0x1cf639c88b71042 0x1642a684470771)) (q (w 0x2c4419280488773 0x209c48288bb101a 0x32b43b3879d1042 0x22dc3a088df05fe) (w 0x153630b8739128a 0x32e08681130195 0x27c41dc854d0bc9 0xee00f803b0c46))) (q (q (w 0x6ee46281bb05f1 0x65a17cc5570a51 0x1d044c688df0b0e 0x20bc01d85e50e76) (w 0x24e4024403b905a 0x7ac22388dd11de 0xee62d4882e832f 0x209c406838d11c1)) (q (w 0x20b429585290f3a 0x1d0439e88df02ce 0x12418c83270bca 0x7ac2c382ff0772) (w 0xec308860d032e 0xf6c3a3403b803e 0x65e5d2861682cf 0x2e5a0f5c3db0d85))))) (q (q (q (q (w 0x105449c43b98f3a 0x276245809c8a9b 0x1cf602280430b61 0x22ee20a841306e1) (w 0x27a462c4130b61 0xf941f448e1851a 0x714075803687d3 0x1141ec8c3a81d7)) (q (w 0x27c619286169273 0x2092553c0451801 0x9b440c4aaf88a6 0x1a2c3084b1f9086) (w 0x220409187d896bb 0x21b446b87d89717 0x2e965dc84bc971f 0x20c43f189e91041))) (q (q (w 0xee01d88329773 0x114c034c07100d1 0x2fb647c86b8979b 0x3006047826f0495) (w 0x24ce25a89330979 0x11922a6c54d0d15 0x15343084ba5974a 0xf4467b454d8c1a)) (q (w 0x3026022803309a6 0x242c23b83671265 0x30ee2448c29888e 0x26d2635c2171221) (w 0x8e411b80610272 0x112c63549b586ee 0x2ba62518ae89923 0x30a2508ca110e31)))) (q (q (q (w 0x12745d44ca58906 0x20d25d4c07b054e 0xec47dc82f11f6 0x32ce30e8762995f) (w 0x183418b83191869 0x2b7265ac61d0c22 0x28e45b6858b05be 0x1d3c4bd89e90dbe)) (q (w 0x9a40fb86bd0e5e 0x330e50c861692f7 0x1aa438d8a030b0e 0x32d4410826912f6) (w 0x31bc648880d02b2 0x20d43c187211056 0xec3b388310fc6 0x15b46214c91995e))) (q (q (w 0x21a44258859198f 0xddc495485990de 0x32442a588251046 0x32464178caf0076) (w 0x1c5e4f487171405 0x1c843f18821101a 0x265430685871062 0x127c41a861b1326)) (q (w 0x3244657803b0aa2 0x209c3b788229327 0x161c418856d104a 0x20d430d860d1407) (w 0xec65789930a96 0xddc42b49939922 0x1a5c5424c9190ca 0x18442a6860d11ba)))))) (q (q (q (q (q (w 0x32bc46ecc290be2 0x264c41a84470076 0x2a163978bb89327 0xec61485f10a99) (w 0x134424a845e8a9b 0x24cc4b74bb98886 0x178449c836f1616 0x338e31e8cc9842e)) (q (w 0x17f454183550c61 0x8bc11884bd0386 0x2b2c49b83dd0b66 0x117c4d98bb90a32) (w 0x1264665844308ca 0xdfc657803b0aa2 0x264c4178caf0aa2 0x15b438d8a84845f))) (q (q (w 0x161c5b988310a52 0x24dc2768617070e 0xdfc221849908be 0x32bc2a8822f105e) (w 0xe92117c9930076 0x18f449bc4ed1272 0xec2a58ca50886 0x161422e893c950b)) (q (w 0xd8c16184b50702 0xa942218caf150a 0x8bc4c9882f0076 0xe061fd8584845f) (w 0x215222ec1e702ed 0x300a2c2c86111fa 0x111c25b84b506ce 0x1d5e3ab8856927b)))) (q (q (q (w 0x15b44158c431045 0x1fda4c9c8251062 0x31bc3f188210056 0x264c2a588310ada) (w 0x1a6c34b8ad88057 0x153461485f10c22 0x13cc3fb454d8076 0x20c42b687e31042)) (q (w 0xbfc3068a030a96 0x15340158c810c36 0xec1178caf1966 0x161c2c0402b906a) (w 0x208c1bb892b148a 0x20c42b68827104a 0x13ce41a803b195e 0x13cc01d854b0ed9))) (q (q (w 0xae117802b195e 0x13ce22388dd0075 0xae65788350056 0x110c2688beb1771) (w 0x160665788308a9b 0x1242e283db1749 0x20bc2f88325064e 0x110c2c3860d0c2e)) (q (w 0x2376514868c8b8b 0x208c41584250b8a 0x20d4413856d0a9a 0x17162c0803b0056) (w 0x1be2495ccb5105d 0x19043a746f997a2 0x12fc6138a3908ca 0x183430b85f10df2))))) (q (q (q (q (w 0x2372320c2db0886 0x208413086410b0e 0x1fdc41584251256 0x15b42a6880d1046) (w 0x20d411785c5104e 0xae2c0803b0056 0x1fdc410827517a9 0x20c42b68cb30fc6)) (q (w 0x8bc015854b106a 0x152c3b6803b195e 0x32bc117803b0056 0xac27988348057) (w 0x31c41da402b995e 0xae015882c8077 0x202c42b8a690fe5 0x1ff447e87fa845f))) (q (q (w 0x153615785fe89e7 0x2492074c0e90101 0x2d0411c8c870292 0x85c25b85e101d2) (w 0x8ec5ec80ea8b03 0x2672075c0e90472 0x2a343e645c5888e 0x1fdc62189e71046)) (q (w 0xac41287211042 0x208a320cb4f11f6 0x1f3237cc831198e 0x1ff641087f713ce) (w 0x1ff4157829b0ed9 0x23ec3208b4f104a 0x1ff603289f48c83 0x92c1248a7713d6)))) (q (q (q (w 0x1aa43768707155e 0x1d9c3a787530dc2 0x1d4e413808f0f3a 0x9244f584070ff9) (w 0x1aa43768aaf0496 0x23c3ce87670dc2 0x73c3554407904e 0x13ac3288add16a6)) (q (w 0x13fc27c841f0846 0x2db416f84070e06 0x23c135875318b6 0x1e0c3ce87670986) (w 0x208409188310e42 0x22cc2734407904e 0x12f439883ed12a2 0x85c225858101d6))) (q (q (w 0x208c5038407101a 0x23ec39087cd1886 0x20b441286410056 0x20c4388882281d7) (w 0x209441684c310b2 0x23ec0758491094a 0x3ae5a7802b0bfe 0x20943e684071019)) (q (w 0x1ad457f86f8880f 0xac20384470d62 0xa3c41282a7138e 0x20ac47d864101d6) (w 0x3ae41a892b105a 0x101e13082650f9d 0x1cfc296813917ad 0x18942fd45818e36))))))) (q (q (q (q (q (q (w 0x16d2320c0eb0056 0x6542ec85d70afa 0x311c09780450086 0x10ec289850b01e6) (w 0x30450541958c4a 0x1aae312843b0da6 0xa9449489770fed 0xccc4d887e30dd6)) (q (w 0x325a199c3770716 0x3204476879b021a 0x127c21d81950a26 0xac3e683331046) (w 0x2084413882d0c4a 0x1f8c5bf8822832b 0xa9c15786ab0fee 0x208440681950946))) (q (q (w 0x1904412825f0056 0x2f8c411419581d6 0x1fdc3f187cd126a 0x65414782990536) (w 0x190441286250056 0x6560758c3b01d6 0x1f8c3e689351045 0xa8415582ad0fee)) (q (w 0x190441281950ef6 0xa3c2fd419581d6 0x20d430d85f88667 0x161c3b78823093e) (w 0x20d4413861b0c1a 0x3ac015882d0e42 0x18020cac825032a 0x190631484a3055a)))) (q (q (q (w 0x11e43bf861b0b81 0x6522e0c4470912 0x159a075c0eb1876 0x1f220cacc5f17ee) (w 0x1802203c40704d6 0x39c25c4567855e 0x128c15940e78a22 0x128c15386008567)) (q (w 0x159e25185668973 0x17ea300c4a50f2d 0x16842e246ab8c3a 0x171630686110f36) (w 0x222c442871110ad 0x1ad6432889310e2 0x95c2d0859f18fd 0x143402a46d38c2e))) (q (q (w 0x1be60af852a8dd7 0x56a3a9c5891149 0x46c27c415b8b16 0x1314580479789d6) (w 0x14419f407180e2 0xaa42ae404f809e 0x22940ad863480a3 0xa20adc8bf0ca2)) (q (w 0x42460e40298392 0x101e19784068213 0x30ba262c6230ee5 0x11fc496455d842e) (w 0x1dce01a8c9488ff 0x32623e7c44b1159 0x10c61547fd8616 0x22ce10c8acc915b))))) (q (q (q (q (w 0x33ca1dcc7670771 0x15e420d48fb8062 0x15e657286da8837 0x2da2006c00d0f45) (w 0x1b6e12480930122 0x30922aec2ef0ab9 0xf6462a47a38506 0x24ae2b6897a924b)) (q (w 0x20ca004c0090af1 0x15c4527457981d6 0x24b62a385d08ae3 0x2e8a4bbc2770f95) (w 0x1a3a4bdc2ad094a 0x10f42e8468f862e 0x80c496443d8bae 0x264e2b68892925b))) (q (q (w 0x29fa4e3c54b0bf1 0x7740bb49eb8556 0x18424fac1a1033a 0x280e30c8c931976) (w 0x1cc416883dd0355 0x34c25b84bd1576 0x33c42544a078086 0x1e6c50144a987b6)) (q (w 0x15e4505c6191407 0x1a41134a298bc6 0x1e44370869d16e2 0x22142618b010f86) (w 0x10044f64a4590ca 0x13dc1f18009080a 0x143411343e39186 0xc0460886a71322)))) (q (q (q (w 0x1944274865b02be 0x18245b683e30aee 0x2914381874f0f2e 0x21c41308b0100e2) (w 0x130c3e187910efa 0x1c6432888505b6 0x6721f1c5451519 0x26ac1d98151002e)) (q (w 0x4e42a388f903e2 0x190c11786dd0dc6 0x215c1c5837711aa 0x1c440f829b07c6) (w 0x211c26189e70fba 0x222c4328871110a 0x146459440718b6e 0x1c6514807087c7))) (q (q (w 0x202a2bbc21b07c5 0xe02038ca2900e2 0x191c02746438e62 0x25f40ec87550446) (w 0x13e16d856d1472 0x1b845218bcd12f9 0x15b4304874f0e12 0x211c44984c305b6)) (q (w 0x221443287910f86 0x88e2c382f883b3 0x178c2bc8cbd0c2e 0xb142b242f990ba) (w 0x2fa425e87310702 0x2f2c1ed85a90896 0x14741b982f88dbb 0x217c2b687090e36)))))) (q (q (q (q (q (w 0x14641ee856885f3 0x2c0a42ec5ab034e 0x1d3c51c88c3897e 0xb6c42f86dd05f2) (w 0x178c2bc883910c2 0x21861ee85cc85f3 0x217402449ed8086 0x290e36e8a2993da)) (q (w 0x2cac0274a45911a 0x1c242298659119a 0x13e26186ed0dc2 0x12942a6c54b0a99) (w 0x21643f387d3149f 0x1c2450789e7009e 0x2f32027c8c10ada 0x20fc3c287a10986))) (q (q (w 0x1b844be851d009e 0x210a027c56d0e12 0x2d3c2618bef1486 0x29142b6804f0e9e) (w 0x1c417c85e30af2 0x2c22027c07103b2 0x201c42e86dd13da 0x178c2bc804f1016)) (q (w 0x4c330404f80e2 0x16f2009c0150022 0x2d5c507407183e6 0xbe610d89e083b3) (w 0x9423c2ccbd0c21 0x13f23d0c4c9098e 0xc8c308483f89d6 0xa644b5804a90b3)))) (q (q (q (w 0x27861c58ad092d7 0x279e18081f30679 0x6aa507c2db15dd 0x2f2c4304a4596c2) (w 0xf0a53bc85d14d3 0x7ac1ed85690896 0x217430b83231612 0x2a6054858c8787)) (q (w 0x258401b80d11165 0x29fe26186488b1b 0xf8a542c695006d 0x15e402783e38432) (w 0x69c5b14a8d8bc6 0x8d41684aaf8b2e 0x2b465468890959b 0x214c5aa876f10fd))) (q (q (w 0x12fc2c38a4f0b0a 0x31644b38cb9178a 0x2b4c10c82d316be 0x178c2bc831f12de) (w 0x6ac0dc884e95cb 0x86418f8a4d15ca 0x214a427c5e30af2 0x1afc2de4ae591fa)) (q (w 0x1c6c525897d0a56 0x18243a787510e12 0x182413584748d7f 0x210c3ec8b8b1032) (w 0x260425286bf0b0e 0x221c1528ae50a96 0x2b4c16a8c8b111a 0x11d60278a8d15a2))))) (q (q (q (q (w 0x25f235fc9b51091 0x212622986e311b2 0x1afe11c80610d7e 0x2a4435f8c850b09) (w 0x34c5a880e90266 0x5242c688b30066 0x11d45c182390272 0x2b445698219109e)) (q (w 0xa9454685e30af2 0x2a3442f4475809e 0x7a45e2447588ea 0xa3c025847502e6) (w 0x13c2f1857915a2 0x1b843a786088b1b 0x314235fcc8b08a6 0x1d5432388431716))) (q (q (w 0x1afc646844f0c12 0x337c452444f95a6 0x13a4275858b0e12 0xb7c32487171256) (w 0x1eec3f7881905ba 0x130c00988430fb2 0x1c2445a4013929a 0x1824030874f0476)) (q (w 0x18442446498d7e 0xb5411b82390272 0x113a324c4c30c92 0x192412f82a70026) (w 0x22044468ad30432 0x15e4027858d110e 0x217c23a8a8d0bc6 0x18645374013951a)))) (q (q (q (w 0x15e45058ad0809f 0x290a009c0130bc6 0x4c568886d1416 0x139a009c5e30af2) (w 0x73c32e444f81a2 0x1b8c1bc82e305c2 0x18dc58084e909d6 0x1bc13288c91262)) (q (w 0x15b41558a970fba 0x1f0c44986b5103e 0x222c605877d0f22 0x178c2bc85771016) (w 0x4c44288650986 0x22442f185791486 0x1636187861088eb 0x178c2bc8b7508e9))) (q (q (w 0x25f444944758026 0x114c37188d90c6f 0x18456081390986 0x15e410c82e70472) (w 0x219444282a10bc6 0x2242324c01308ea 0x64452043e387c6 0xc3c35587fd06ae)) (q (w 0xb9c15086490c3a 0x178c2bc84751582 0x15dc2bc41918026 0x151c4b144758bc6) (w 0x25ec3ee46498c4e 0x50c131822f125e 0x192440587f3103e 0x64423a80130986))))))))) (q (q (q (q (q (q (q (q (w 0x21942f185791182 0x178c2bc8a0b1122 0x340c0a544758322 0x335a35acac10c92) (w 0x26d442b46bf957e 0x1afc16880e912f6 0x189c3fe8ac10d6a 0x86417382390322)) (q (w 0x4c15085e30af2 0xb2a35ac86508ea 0xc3c02786bf99ae 0x86456082e70d6a) (w 0x178c2bc819108ea 0x11d643881918026 0x11d41878a7710d9 0x178c2bc80130322))) (q (q (w 0x13941b5847a8027 0x64624884470132 0x86c04c829b04b1 0x7260e482fc84b3) (w 0x111c23b83670969 0x11d65a184bc85fb 0x111c23b847906ce 0x98413487de88f7)) (q (w 0x86c18d86ae89cb 0x1abe1b283ca8af3 0x201c44681d90fdd 0x1ad60d582ce83b3) (w 0x1dd2424c2991511 0x213e2a58775855e 0xf341e583f1087d 0x22d62bb88909167)))) (q (q (q (w 0x95c18e839d01c9 0x86c22382f908fa 0x300c25e42f98532 0x3a456648c9888e) (w 0xa3c0208c8719ae 0x2322020c21904b2 0x67a12cc36f06d6 0x3444a0492f82d2)) (q (w 0x9642d9493189ce 0x1ac445a893d0c86 0x327a2d9c013088e 0x34c2e681ab07da) (w 0x67a4a6c0450086 0x24c449e496382ee 0x2e12498c013088e 0x22d42d989310af6))) (q (q (w 0x1eec32e45b39122 0x11da498c7770f1e 0x16cc41a49b58922 0x1cde52387368b67) (w 0x4e428f871f12d5 0x1cc42f882130342 0x2b4c4438cb90ebe 0x15dc2bc809b0092)) (q (w 0xc7c308829905f2 0x6440128bc50b0e 0x64600985b301d6 0xdac02585f51559) (w 0xc7c3088bc50a46 0x2b4c0ec88428427 0x10450382130dba 0x2f1452f85870322))))) (q (q (q (q (w 0x16cc07584470436 0x27b439e40418026 0x33320c8c045118e 0xe1c294871b0e5e) (w 0x2ffc27383ed1192 0x2b4c2c381e5110e 0x124190885d0c2e 0x3ac0c88041127a)) (q (w 0x2202020c0130b66 0x2b4c42f88531886 0x16cc07580410dba 0x10430c85c48083) (w 0x4c2d980eb16ea 0x12341c98aac8083 0x143a009c0130082 0xc745b08041988e))) (q (q (w 0x21820ecc0d30436 0xe92109c043008a 0xe143a384ed1176 0x14641ee8b0309a6) (w 0xe162b688fc85f3 0x4c448844b05f1 0x17166238a1a85f3 0x128c5c085510bf1)) (q (w 0x22ee0d1850e8e3f 0x4bc25b80f1153d 0xdb2078c51119a6 0x28408a85f90a0a) (w 0x18942a38567185a 0x18942fc450581a6 0x14041b648c98a8e 0x175c0e18c4691fb)))) (q (q (q (w 0x232447e85110b9e 0x141408682130b6a 0x4c312804501a6 0x31120e1c2f90a8e) (w 0x311c1048ab5038e 0xcac024843301e2 0x159c0128c2d0386 0x4c17c86250a8e)) (q (w 0x66c06888448387 0x79429182d30596 0xb3a282c043008e 0x794282850111d2) (w 0x151c312892d0bb2 0x32c425b45018406 0xa447345059176 0x14062808505188e))) (q (q (w 0x24b4282c5971121 0x2242288c0130c4a 0x140406885111372 0x151c2b380250bf2) (w 0xbe40e180130c4a 0x202c1bb89208a03 0x219442b8847103e 0x160c068855b05aa)) (q (w 0x4e40e38c47006e 0x2d6c4968a9d0336 0x94616850115fa 0x4c31285470ace) (w 0xbe40e182030086 0x6840a480408a03 0x70c1018501054a 0x18942a38567004a)))))) (q (q (q (q (q (w 0x16d20e1c01305f2 0x140602282038426 0x83c0db81c10595 0x189425185f88a23) (w 0x20da2b3c2f90026 0x20e4420883b0ede 0x173e2ca88908b6b 0x764024843314ea)) (q (w 0xbe400981c30c4a 0x176415885fa8bb3 0xbe400986250ace 0x71c64145678386) (w 0x258467685830dde 0x176610c8a9d0ba2 0x1bbc62380810ee5 0x10cc55a859501e2))) (q (q (w 0x14442ec85010092 0x159c25c82190386 0x20600982f90c4a 0x6f4623855b0b05) (w 0x10e44b082d10f2a 0x34c101821914ea 0xccc040832b008a 0xbe400986250ace)) (q (w 0x27c5e040818386 0x189410d8ae903b2 0x23ec4dc41bd8026 0x3c4251850a8407) (w 0xb6c27288f681e3 0x211c40f880b0fe6 0x6f4199c86510ae 0x297a0dec2f90386)))) (q (q (q (w 0x12c416384b986d6 0x4bc1688b7d0966 0x1bbc55281c9058f 0x1894574821b0406) (w 0xb1a258c43303b2 0x83c0e08031036e 0x12421984b10baa 0x189410d8ae903b2)) (q (w 0x34c1b641c18026 0x2040e08332841f 0x21920e0c2f90386 0x104c07384bf045e) (w 0x189457481d90092 0x70c04081c10b8e 0xcaa0ecc01305f2 0x6f40e081d90a02))) (q (q (w 0x2ba41478736837b 0x32220e0c2190026 0x17541778c4711d6 0x14445128b6105a6) (w 0x326a0ecc0d30432 0x144c26a84a30bee 0x18940ec810d16fa 0x71c3df410d8432)) (q (w 0x175426984d5188e 0x434195851101e2 0x320a086c2190c4a 0x83c16884d519ae) (w 0x1244b0821901a6 0x20408684390866 0x18940e181bd0382 0x1efa086c01305f2))))) (q (q (q (q (w 0x134c26a89610d7e 0x171c280832b01e2 0x6f410c81c1021a 0xbe400986250102) (w 0x3440e440818386 0x77416582d30ba2 0xc6c04f825d03c2 0x10c312821b15d2)) (q (w 0x70c17c80130666 0x86c0ba410d8102 0x17540f680290596 0x3c462381a303fe) (w 0x2242078c0430c4a 0x4c0788bdf09da 0x11c1d281c305f2 0xcca078c10d0102))) (q (q (w 0x2040e180f10636 0x17742ef837081e3 0x338465084ec821b 0x141407841759122) (w 0x2aba078c08105f2 0x3c404088910a32 0x82c020408185f2 0x4a402484330bae)) (q (w 0x189432089170142 0x12a443040f18026 0x338466d85dd0bbe 0x10cc4ac80408253) (w 0x3c40948890837b 0x3c617c80130102 0x3c428085cf0091 0x14242fc40f185f2)))) (q (q (q (w 0x189454e85d70f56 0x11c1d28175040a 0xbe404080f10026 0x3c617c80f10a0a) (w 0x22442ca82030379 0xc3418580490866 0xbe4009862501e2 0x1532040c0eb0102)) (q (w 0x2046058013093e 0x100c37e40f1916a 0x236452586750ae2 0xde4266869f0d42) (w 0x1154372803f0736 0x1f74203856d05b6 0x1f0c44988471016 0x13c40bc88710efa))) (q (q (w 0x3c440f8865074e 0x302c45a80130102 0x2622078c3e3116a 0x20424f80f10c4a) (w 0x27ac60540f18026 0x3c424f8b330c52 0xb2a094c0130102 0x3a4168417583b6)) (q (w 0xd7c11c8cd7025a 0xb9c15087fd1482 0x27ac09482191582 0x3c43148081093e) (w 0x204078877b0026 0x222a040c0eb0026 0x15a42b585870eae 0xe1c2bb8259117a))))))) (q (q (q (q (q (q (w 0xbf4623861510ca 0x111c3bf83670912 0x2244009808101d6 0x204223877f0726) (w 0x134c50d40818026 0x101c4bb40f1806a 0x114c03787d88253 0x2fbc3a786e110be)) (q (w 0x39c2da84bf09e6 0x16a4209840f15a6 0x18342c38323197a 0x7061908048837b) (w 0x275c39789e90fdd 0x16143df81390292 0x12fc26984d5188e 0x103c56980e70b6a))) (q (q (w 0x6f465e85a90826 0xc8c5ba85c10e3e 0x186c30685871902 0x282c009808101d6) (w 0xf1a073c08101d6 0x1354161812f0182 0x16a428585130afe 0x17f42a28cbd085e)) (q (w 0x2dd4073849f0bf2 0xc8c30d860d11de 0x20400980eb1902 0x14d429185308027) (w 0x3061ca89068103 0x122073c5a70091 0x4be10980eb97ba 0x202c3f989350fb9)))) (q (q (q (w 0x2aca0dec86510ae 0x3aa0e1c8910c86 0x315c00982130c86 0xe7c45540eb9122) (w 0x315c0e180ea8393 0x2aec16740eb8026 0x112c0d580d30956 0x14d4298859d0a46)) (q (w 0x6ae39880130a72 0x3440e1c44b1281 0x202097c12f1372 0x12d425b80d306ce) (w 0xfec1f985d283b3 0x34429984e703ba 0xd9c2e684bd0b3a 0x4bc22581d90356))) (q (q (w 0x4520d5c0130a72 0x10f2050c0a1026a 0x1241ca82050b3a 0x764398894d0102) (w 0x4c29c812f0896 0x14c208ac1ab0c4e 0x4542cd812f873e 0x3ac00985390a2e)) (q (w 0x3944778532822b 0x4c10980818102 0x4d422584a8826b 0x45444880130a72) (w 0x2aec1b640eb81d6 0x4c28b80ea822b 0x39c1ee874681d7 0x4c07580f10426))))) (q (q (q (q (w 0x158a073c89111c6 0x104078c1a50afa 0x39c07588910b22 0x311c25a40418026) (w 0xf6c2d281eb0896 0x3ac00980411122 0x39e6538c468083 0x1060098c4f0081)) (q (w 0x702075ca4505a5 0x3204009861b1346 0x16b409741358082 0x2043e08048825f) (w 0xfcc21f4081825e 0x6ae19087c0834b 0x4c22586b10391 0x4c02081ab0092))) (q (q (w 0x4d60098517026a 0x14ca0edc2a70df5 0x1cc435a41dd8a2e 0x112c10c84b7022a) (w 0x34c191804301d6 0x2dd45a28c81022b 0x4c02081350646 0x12d40768938826b)) (q (w 0xf743a440ed897a 0x26d434241ed8896 0x169c60c41ff8742 0x81630e89648407) (w 0x9bc047802d1381 0x1842016c38b02b2 0x814024861d062e 0xf645ba8748845f)))) (q (q (q (w 0x8161028443045e 0x271a117c57f0585 0x261455842598932 0x1e14417426f8492) (w 0xb4601687f0858f 0x215440887170fc9 0x22044c1888c85df 0x2b4c421886d05de)) (q (w 0x126456442ef910e 0x5340c7802305de 0x63e2bf82150396 0x1ef20e5c2a519f5) (w 0x206419c805b03de 0x1d3c3aa869d0c8e 0x201c16d812917de 0x12745c0405b9086))) (q (q (w 0x63c0e5805b05df 0xaf41628ad30afe 0x26cc268882f063e 0x284c25a84bd097e) (w 0x23bc2c3840f0826 0x1e6c308860d05fe 0x110c1638045008e 0xd942b4405b840a)) (q (w 0x2fbc3fb418f86c6 0x208c01687cc857b 0x20b4413880d0fc6 0x48c047826e858f) (w 0xcae36c805a85f3 0x1842199c5ab0091 0x16a465e432b8656 0xe7e10c8aca8737)))))) (q (q (q (q (q (w 0xcac1cdc39b0c19 0x16c1958a7700b6 0xcae5e5804880b7 0x17fa1d2c4991301) (w 0x1274153889d0586 0x30cc03d82a702ca 0x17aa0b2c49d0886 0xca6553832901ca)) (q (w 0xca4021817714a5 0x1fda1f1c02b054a 0x209c40687cd05f2 0xbfc194825f05f3) (w 0xb6c55e87cc8653 0xaf43aa86470fee 0xca408884b7097e 0xac22182ff07c6))) (q (q (w 0x87456541118e42 0x20b44c18822857b 0x44430b8587104e 0x941028721058e) (w 0x20ac02d86191062 0x814410805b0c36 0x10fc5538bca8223 0x30c420684b509ae)) (q (w 0x8142218023105e 0xac02d86190c36 0xd8c03f42c78932 0xaf4221873d0e92) (w 0xe9417c82ff0c2e 0x12642ff825f058e 0x16c30c802b0222 0x208402d861b169e)))) (q (q (q (w 0x1db2088cca5040a 0xabc02d861902ca 0x444015849d0bfe 0x21bc16888548223) (w 0xaf644487db1036 0x21b4429802d0fdd 0x2ba163c7d91032 0x6404789d1121a)) (q (w 0x214440b812303ee 0x1f5c3f6887f10d6 0x2b1430d8ad3058e 0x2b2c02d8619057a) (w 0x221a168c1110432 0x1cbc36f42c7858e 0x1f84212856d16b2 0xbe640a88110fea))) (q (q (w 0x22dc12382ff14ed 0x56400c81870d0e 0x1e0417287c8830f 0xb943fd43298f26) (w 0xca40c387870f4a 0xbfc545418783ee 0x23c2b6826f1306 0x1f9c3f287df0246)) (q (w 0x1faa0c3c1870f8e 0x1e343d9880305ca 0x61e02d861b030e 0x48c04782ff04dd) (w 0x21ac4028a770653 0xbe40c387d710fe 0x2b1415e82d1058e 0x44402d86190c36))))) (q (q (q (q (w 0x72c4d9850e830f 0x9ba15ec1870222 0x260c04785871722 0x214c3ec886d0246) (w 0x101c403888d1102 0x2b4c30d8819057a 0x1e8215ec05b0c32 0x13f427f89d109d6)) (q (w 0x1094380872d160a 0xaf615e8886858f 0x26cc52985f11881 0x8640e582a50bc2) (w 0xbfc53442d18886 0x9ac17cc08f04de 0x220c43788090246 0xf8e42e87db1036))) (q (q (w 0x287c25f88b110c1 0x48c212856d07f7 0x21743e588110fea 0x161c28c83c28867) (w 0x21741fd842511ba 0xf0e2b68123084a 0x287c02484bf1161 0x29dc3ff83230ada)) (q (w 0x109442e81230786 0xfee4e2800c8787 0x263445b872f0ae2 0xed436786cd0da2) (w 0x48432f864f0036 0x10e62b684250236 0x12fc45889ed1825 0x16242c58439143e)))) (q (q (q (w 0x1f4c1c5856d11ba 0xf0c3c987810f92 0x10cc203885d084a 0x1fec09182f88787) (w 0x101c1e187d11096 0xbe6460885d0866 0x205c53b81290651 0x20143eb887f10d6)) (q (w 0x5dc16883e305f2 0x61c0bc82bd10ba 0x186c1028443004a 0x4a6088805b0c32) (w 0x61e5698a630fdd 0x12fc03088a317dd 0x17fc161845f08ca 0x12742218187055e))) (q (q (w 0x98416d857f15a6 0x61e0b288071032 0xaf64e081431421 0x4cc07780f308c5) (w 0x3ce28c83be81df 0xb4602481338b52 0xca610982f990ba 0x4a430c81870222)) (q (w 0x3cc65e412980b6 0x4a44218a770c16 0x3ce088805b040a 0x263449584bf166d) (w 0x23c12586a70d52 0x1ddc3c787d910da 0x12643f781591102 0x22344438ac51032)))))))) (q (q (q (q (q (q (w 0x110c10c83a50bc2 0x12fc231412995a6 0x2f9c5f7818780c2 0x1f644368b8b100e) (w 0x1c4c46c86750ea2 0x1fc1b988190a3a 0xb0c2ff825f15a6 0x15fc24c812900fe)) (q (w 0x2f543f841298886 0x201a1dfc4e51012 0x1e3c3dd87ef05ca 0x15344438819077e) (w 0x1264569812902ca 0xb4610982d08253 0x186430d83290251 0x3ce079811100b6))) (q (q (w 0x81407983291085 0x98445140f38222 0x201c094c2db17de 0x18456988431032) (w 0x12fc5098361135e 0x81423d82fd02ca 0x18640c882f90906 0x3ce08880f300b6)) (q (w 0x85c47f8b4d04a9 0x255c30b4111851e 0x12d217cc17303d2 0xd9431e8cc919ba) (w 0x1784088836f05f2 0x3cc2218217051e 0x1fbc13b8a628223 0xbe616d8ad30fb2)))) (q (q (q (w 0x86c39e809f04ad 0xa644178bc5063e 0x3cc088880705f2 0x81402d86191086) (w 0x5442958cce85f3 0xac5e2804b0b0e 0x1d3c3a8871b1496 0xb0c22f84bf17de)) (q (w 0x59414d85ff100e 0x2b4c2bf82f9093a 0x186442180f30886 0xbe6102805b0c36) (w 0x29da1dfc4431641 0xac2ff43c3863e 0x3cc1e1849d0536 0xefc018893687c7))) (q (q (w 0x10ce22c8b02880f 0x17fc2198c6b080d 0xbe41e183e30056 0x1fa1f1c0f30886) (w 0x1d7411344078886 0xb6c62d874f0d3a 0x2c0c25f87f71042 0x186412f83c3040a)) (q (w 0x16c079828f0532 0x12a02dc2f907c6 0xbe60158bc51786 0x1264221811100fd) (w 0xbe42ff411180b6 0x3cc02d88f30932 0xa6c1bf811085f3 0x16e079805b05f2))))) (q (q (q (q (w 0x3cc22184b91949 0x185a02dc05b1426 0x110c18f8a5f0a5e 0x12742ff882f00b6) (w 0x5bc4b380ea81e7 0x44618f821b04ae 0x110c5288cc900fd 0x268c585861082df)) (q (w 0xf8e02d85f105f3 0x2262219c16d14a5 0x338c17a83bf035a 0x18642bf8433042a) (w 0x81450283e30bf6 0x940b7844300b6 0x3ce02d80f30222 0x2c9c088c22f0bfd))) (q (q (w 0x5bc22c84b482df 0x110c02d80f306c6 0x17d417c805a81e7 0x5be147829b080e) (w 0x110c02d851714bd 0x93c2f98534835b 0x3b458585e10c22 0x6b41b183610a2e)) (q (w 0x3cc02d844302de 0x5be4d984b481e7 0x14542d183dd0d86 0x3ce02d844301e6) (w 0x201a077c0ef186d 0x3334396895d17de 0x185c2c38843035b 0x9c25f80ef0196)))) (q (q (q (w 0x2c9c5d3845f15a6 0x814221849d02ca 0x32e5e980f300b6 0x282077c5170955) (w 0x85619180a181a6 0x762040c5170102 0x20428b812f09b2 0x2f4c10284430a82)) (q (w 0x268c3c2408180b6 0x122127c05b03b3 0x6ac30b85ad0142 0x28428b82ba8143) (w 0xefc2bf8031029a 0x110c02d80f3040a 0x110c02d8bd301de 0x20607980cb0102))) (q (q (w 0x204050c59911d9 0x1864575408180b6 0x206040882e8197 0x32c088845917d5) (w 0x206221808100b6 0x762065c2a500fd 0x44602d80810bea 0x16c06580ef0561)) (q (w 0x444102808101e6 0x161c0ee40cb8886 0x5c42f98843035a 0x32c0b282af049e) (w 0x44422f8ad3097e 0x20407982050356 0x32e221805b1772 0x18643cd85990c1d)))))) (q (q (q (q (q (w 0x32e417805b0196 0x1732077c5170bc1 0x6ac0a6c517025e 0x32c1b1805b045e) (w 0x44602d81111332 0x178448382a50439 0x110c11783610a2e 0x32c04080f300b6)) (q (w 0x20602d80a10222 0xca4065c6d91689 0x20602d808101e7 0x16c04083a11425) (w 0x10fc1ca83c48103 0xdfc221845f09ae 0x16b41cc8ac68223 0x17e430d889f0222))) (q (q (w 0x20424c805b0a7e 0x20616d890080b7 0x1ccc2d686330f09 0x29520b8c05b0223) (w 0x12b403f41ad824e 0xd9c48381ad835a 0x327c25e8b61036e 0x135c174804901a6)) (q (w 0x1ccc2d681ab1366 0x766187844300b6 0x12dc0eec0d30091 0x1ccc2d681ab03b2) (w 0x76602d81710886 0xc3c0ec81dd115d 0x6ac39985ad02e2 0x34c61c417180b6)))) (q (q (q (w 0x134449f84b503b3 0x8760d58443040b 0x86c2d68cef0091 0x93e0d58bc5063e) (w 0x5c6127821d02e1 0xc8c0248517025d 0x5c42cc8617025f 0xd8c0a641718356)) (q (w 0x6b20a6c1710356 0x86431989dd040e 0xc8c06980eb187e 0x173402483d510b2) (w 0x16c22185170392 0x53402d85550356 0x8bc0d58443040a 0x72402440eb829a))) (q (q (w 0x154c40341718a2e 0x172c1618170835b 0x6ac5e4860d0646 0x110c0a680eb0b32) (w 0x53641780eb8652 0x72630683170c65 0x18ca102c5af0f82 0x26cc0f58205147e)) (q (w 0x18345a2851500b6 0x3ac06541eb8b46 0x292c66640eb829a 0x223c0a6c5e50e82) (w 0x16c56987330b0e 0xe8423f4205905e 0x8be02d8732843b 0x816075821d0409))))) (q (q (q (q (w 0xe8c23b84850d09 0x6ac12788c70092 0x81407585990886 0x231c02440eb905e) (w 0x3ae07980ea840b 0x21b44298c610fdd 0x71c2e940f3910e 0x184210ec2090342)) (q (w 0x2d7430642b18642 0x11c075805b0c66 0xb0e19086168577 0xaec41782f58b42) (w 0x1ccc2c38ccc8577 0x2b4c2f287411496 0x20bc02d82bb0ed2 0xbe60ec84b68577))) (q (q (w 0x20bc22184b50576 0xe8e31086108577 0x2234049890507f5 0x221c3c7886d10a6) (w 0x2514026874b0492 0x292c0f888df116e 0x1d0439c826d131a 0x2b4c2f288190e76)) (q (w 0x210c30882ff063e 0x26cc0d780eb0c66 0x214a1dfc05b0576 0x237c443886d0d1a) (w 0x2a8c05443e38e82 0x201c40c897f120a 0x1ce44a288b710da 0x17a43a088df195a)))) (q (q (w 0x221c0268843112e 0x1d040f885b707c6 0x772026c8970bd2 0x2f145b085a10b3e) (w 0x31144e740a98436 0x68c0dc81b7004a 0x25843b982cb00f6 0x164054804d0432)) (w 0x1f1c0eb00b6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,153941828894725),(2,1769933346462285828),(4,479136183784248837468421668702466146140181),(5,22971103372340579086237702),(6,2256099855298882340245098690839372538149239665133755695110),(9,136904634491092),(13,145138219417609),(14,145140366901257),(15,1144050660432199899),(17,11275534473),(18,13423018121),(19,13423149193),(20,15906611389),(21,128108541468858),(22,3800421132487614603289),(23,6678523088336269287572),(27,13691617436),(29,1661872247864344584),(30,7859128224800700661913),(31,11363577188362450542617),(32,1144051209248342203),(36,13825851550),(37,1148520721666203814),(38,4888640139939568865270156389417081),(39,1148554810351853737),(40,70125113998057619821199513),(41,8117526774615044030617),(42,66524815990820),(43,124259244089522),(44,1117025214377279707),(45,140204444442837),(47,1950072933779144723),(49,11363464596172608577555),(52,25692219556204164505796614),(56,13577312605488510672943),(57,10182836931263069331474),(58,10182981046451145187346),(63,7969952822025031942296),(64,544971292798263316),(65,421970241644703555866571700061452810371076),(68,102765631471777042886525013),(70,1787975236655317061),(78,8302012232498152718487),(80,140204444623079),(83,1387144423049437220),(84,77077913317468922441031853),(96,8560329692228288405672),(98,1144046811201626285),(101,1148547113099681978),(106,8154447286008487854235),(109,102770500966292360578662429),(111,96717496956335008839499805),(114,113262516822174),(115,8302030249097631875259),(116,116558635663509),(117,1148544913271070920),(118,986403781008244922),(119,15503868082),(120,8892402629447102455981),(121,108207494967681382668894263),(122,864795044384964757),(123,8117526774615043907737),(132,14631051419),(134,111063963566259),(136,77078171666484089021006011),(138,631420150461119145906665906335),(140,58491711542886981463817855311657820185),(142,11806208971939439157273),(146,193137990638882247014594314246),(148,3984911086824800559124),(151,9408884439711833612462),(152,1008894837821505688),(153,9408897943915122516155),(154,136903896236219),(155,195720317820963),(163,10773132750418941878306),(166,72544183262020522367369324),(169,71939646596776409353797790),(170,1612349146650714147),(171,4464526443736432091161),(173,3991987215282222468380440972380517469918380036),(176,10846928735012546469922),(177,10847144907794660253730),(178,1121516718034165913),(179,72544330885527008173482188),(183,986405430477013164),(184,8523382165834082664606),(186,7010609527555859292335),(189,693263348474096233524249149460),(191,66526628192324),(192,89464679908407982143356964),(193,3473529),(195,972894631594008597),(196,1148521271623344298),(198,1657386792661819437),(199,130857655902378),(200,9408920467960975810719),(202,8707921672961711882405),(203,9408956502256828285111),(210,1080987070704001230),(212,8707921672961711882412),(213,140203236221103),(214,9150639008438073852072),(221,71939757254704160971374748),(222,9371900862528698515608),(224,1148531167496462494),(225,15772377242),(228,77078171666487937311695023),(229,1121499123700572329),(231,1914091971288031279),(235,869295345141883030),(236,986399931375141019),(237,1121523314298626201),(238,986401580642582683),(245,631421964255730987266582733013),(246,129207314628766),(248,3481929),(252,11215908654132681343016),(253,6491123774564741343056225133461536),(254,71334150498142738969821340),(255,9187518998432873627806),(257,8671014676765800259753),(258,1148548760689139886),(263,120960977428639),(264,1080961229026328744),(265,129207314636959),(266,42373686167677833245721754798403059864),(270,596759038582046463027678879880),(273,13208945246294295216231),(278,29017724903431166723489798),(279,77077876509567861787369659),(289,3121273),(290,66526158290964),(295,9408879929516612870327),(296,18776927656597554358921924727409786884),(300,1153058408100339881),(301,77077581330120440196440217),(311,19647332217234683332919318),(329,529896674495535178072458576030),(330,1080994768224952517),(331,529895767616694016414844240030),(344,140754602647727),(345,1121523865665069209),(349,631420150461123653355993366649),(350,4381527900317902257899693077340201),(351,7859218298442515480729),(352,918837140468826260),(353,140203705983151),(355,566248636092622488998591976605337516032004),(360,9408897943915122352302),(363,96725429056287803458363437),(364,8458064414020683719204644927356932),(370,34155954681119577668190214),(375,1153058408100077721),(377,67706967192911531851628696),(378,140203907309743),(379,20737523748),(380,8117553796212942397614),(381,229254349103172),(382,120960977666263),(386,279808000370307792283749187590),(387,9408708772937214533798),(404,1148547112294326459),(405,1148547110347849886),(409,1148549312391266462),(411,869297544769216676),(418,72846562344924367744917689),(421,1148550411902787771),(430,1058466323385360580),(438,14765744282),(445,1459212463857270853),(448,131957301944492),(450,62128581681225),(455,544997683829055541),(461,1153061708111536315),(463,129206911983797),(465,140203907358910),(466,1121513418693976233),(472,1144034716305400004),(476,56217854805443375222063132),(479,347127895845869290797504733100203276984441),(480,140203236245690),(481,1148547112294113463),(496,186922681638989),(497,23295369903298375594305875249996394520723259236473),(499,13577312605487772573765),(500,23891517517),(503,3568271690894264748228015965825468779053842436),(513,1657386792527847503),(515,8080646798915438805144),(518,131956429430987),(525,13135522968099845677088),(528,103366958043226976517808153),(531,12396644407632502292552),(532,263407902679497342852045049120144949721053499408564228),(543,1080987069898670284),(551,67708000345704693723783323),(555,66527701671977),(558,126456656478375),(565,51509674117990239316347086038162866180),(570,8080619771269420875927),(573,986407080079835288),(575,123709488275654),(579,2089303612203088261587729672962052),(585,8707921669113555411100),(605,72846525446938669354729659),(608,120410953269398),(610,9408852906269715472563),(621,8301994215350193037460),(622,8560329705973257519272),(623,123160135155924),(624,112161730027669),(630,129207314727108),(631,140754603090155),(646,1032471312351318007676605169670),(647,120960977428652),(657,131405465313438),(678,1121515067961319577),(683,129207314710599),(684,72845197051658138817970329),(686,869297544702107805),(687,58337681405931763935813792),(695,1657386792662081613),(696,195720653479981),(698,23892107377),(699,129207314636983),(700,842274297670394025),(703,16108069098),(704,69955329252822261589978158852947222553),(710,140754602696891),(729,9372067512210538848468),(738,8670983144970265256108),(742,986401581649322158),(758,206716306726967),(768,9187383865151929393300),(791,576945347238037414245242708116),(794,1751918947952803844),(795,195730117361700),(796,23576378015458226969116678),(797,1541621601013594069809542570573828),(798,986405429537317021),(799,828761849185181853),(802,13023910282176974364720),(803,3547457),(804,136905372475561),(807,3252489),(808,14315015698961427202052),(809,421962763946136531938021967906628434001924),(810,14610163604140780027908),(811,14794631044877875544068),(812,1531277205324603421),(813,14351918195407746891782),(814,1582216129875072045039775274549252),(815,14610172612439680614406),(816,463918595072901142),(817,3186983),(818,72846082535912671397879968),(819,3219749),(820,3252501),(823,77380144655278989020307616),(824,3449113),(825,206716306726965),(826,3514649),(827,3219805),(828,14647093112288856678418),(830,1541591888941272553707278082113540),(831,3350823),(832,66526158168089),(833,3252519),(837,8855513644349823500479),(838,1612349146651091017),(839,1153061708111552687),(842,8781708649257825427661),(843,140754603040975),(845,1153061708111470767),(846,3449141),(849,3547445),(850,127008090284242),(852,3449143),(853,1148554809747972280),(855,8560311686077391356040),(857,1008927826794651804),(859,96717644530287597978984473),(863,7010609527555859218597),(864,206716306726937),(866,3219781),(867,14698496154),(868,123159933780061),(869,8121098276),(873,77077913186861234443927705),(874,3514697),(876,129207314669754),(877,6287802019077125167707927271833604),(878,631421964255699459319807991995),(879,13577312604387119996969),(880,3449173),(884,89464679908407982143356936),(885,8458064415531840993722931731365894),(886,3449175),(888,7859159753297432559769),(889,1062978719374287035),(890,237712598167494355054963589124),(891,1153058408301502617),(892,1612349146650828847),(899,3514721),(900,3449189),(902,229255758389321),(903,28254445676),(904,34155954870292205582065737),(907,34156213174254879254175785),(909,3449191),(910,195720653742153),(912,16107651181),(913,3187055),(914,33551454981403058062360582),(915,1121523315104096440),(920,123160135106733),(921,9408956502256828285115),(923,7822248249102035124376),(926,1080995317913796767),(927,1896051180807946265),(931,8855509141299683492042),(932,986403780672569502),(934,5679654112668595246347858836127764),(937,970579147049783329211019296774),(940,6973698021711395790996),(941,8120729636),(943,120411020517583),(944,68010047216050380687458440),(945,140754602696887),(946,77380661380308926490812592),(948,140203907358895),(949,1144051209113092180),(953,855786745685713044),(954,1121523864993865881),(956,7121298996998348021926),(959,1121520016703504582),(971,12986944727638753157151),(972,77380144848943669944123561),(973,140754603090127),(975,9408852906269245710489),(977,4464621033075992174633),(979,11806425149670295011373),(980,88255385108873683681992741),(982,8117553797861740110010),(984,119860593279134),(986,968391031967572169),(987,8892389113699948445903),(988,8080592741425252499626),(992,140203236245679),(994,1121528812863496361),(999,1017933926202155204),(1020,5679654112668595246347858836889656),(1031,1693459025222631545),(1038,6936804533563976687785),(1055,12986944724889504055327),(1060,1121515067961434281),(1063,1121514518205505689),(1068,140754602647711),(1070,1148547112294113455),(1072,1058466322781266094),(1073,9150666053127594803268),(1099,864791196093849657),(1101,7859141737249454194841),(1104,7969961829224420925593),(1106,14462598659850004201478),(1107,193132550029958606017521565700),(1108,255039224175588326885526994948),(1110,7896062248094149238953),(1111,869299194237984922),(1112,1058466873409683663),(1113,594281344819634416248291901576),(1115,3383607),(1116,105015844110507),(1117,990912327095541931),(1118,129758144454826),(1119,14499483139698522718212),(1120,15033917536),(1121,15772377181),(1122,8855513644349823475886),(1123,140203705983135),(1125,11437445230550160171049),(1126,1531274456545533971),(1127,229254349103124),(1128,129208120131762),(1129,188186231035228624215315972100),(1130,186923151433801),(1131,11437373172956122243097),(1132,3481957),(1133,7121289991998116454554),(1134,34156213174254880730775625),(1135,3481959),(1136,7896039730096213573783),(1137,2080979),(1138,120960977641626),(1143,131404995747998),(1144,981904030073552968),(1145,1121513418693992617),(1146,1058466323385409690),(1148,3383655),(1151,1121496924677259414),(1152,544968544019193876),(1153,1540287703718486089),(1154,1612476689999913039),(1156,1148524020133961878),(1157,120411020517526),(1159,1121528812863496375),(1160,15772303538),(1161,544992184458739750),(1162,8121057348),(1164,3088753),(1165,1148521271623303343),(1166,3088743),(1167,207265525833801),(1168,2509049960989318357028),(1169,306277763768557604),(1170,77682892736120197842780351),(1171,1121523865061073065),(1172,3416405),(1173,69786761946038263904615441868477480964),(1175,70124486763723117825433736),(1176,70725038481830168810995740),(1177,986403780672569495),(1181,7933045818131062636702),(1183,123709756711066),(1185,11437526295343385714710),(1186,3383639),(1187,123709488275606),(1188,869299193969549462),(1189,1148524020402397338),(1190,579422739617634880393714172063),(1191,22817710085),(1192,995401083450245292),(1193,1481740908562669641),(1194,1153058408234655928),(1197,1121523864994226360),(1198,3416445),(1199,207265190346812),(1200,112162871140533),(1201,574473698252265859756737241224),(1203,117658147291287),(1204,1121500773102297254),(1206,3481897),(1207,1121500773102297238),(1208,196828621758567),(1209,544996034964029478),(1210,869297544769233046),(1212,8744603467186022228116),(1213,1121528811856863385),(1214,23891681316),(1215,11437373174605322559519),(1216,1121515067961417897),(1217,34156213174254881401921609),(1219,3449209),(1220,1153058409979510985),(1221,4464440851152175808532),(1222,3416421),(1223,1607825203843858440),(1224,3416373),(1225,17047617645),(1226,1153058408301519029),(1227,7527140876319328641172),(1229,4464621025928227291209),(1230,8080642293667215171758),(1231,11363487116369768685587),(1232,8781695141208057897161),(1233,140754603008207),(1234,2924841),(1235,1148521271623344282),(1236,8781695141208057634985),(1237,13209012797539591192614),(1238,65289853400927223747420313),(1240,1540278906014588953),(1241,121510733455532),(1243,10330469444392132485142),(1244,132507057873052),(1245,71939757254703061325463722),(1246,8892402629447102578844),(1247,1058466323251191994),(1249,959382179283705925),(1250,23891386441),(1252,130857723322570),(1253,77378373745326066475860128),(1254,7121285486749557342374),(1255,5030565002197725974164590453653668),(1256,13577312604388260913200),(1257,13577312605488510935113),(1258,14295916630),(1260,66527701696548),(1261,8121057316),(1262,112163139592379),(1263,1153058409375244457),(1264,812122821726079749789688602649),(1265,17181958255),(1266,29231292870764793461557929665670218224916441907204),(1267,96718234826095758131191840),(1268,13577312605488510672937),(1270,1058466322781266079),(1271,544986138151419924),(1272,140203705950383),(1273,66526292525078),(1274,70126183868684796863742088),(1275,12986944728738600329241),(1276,4464548966684787482649),(1277,1612349146650828835),(1278,66526628192333),(1279,188186231035228620367495036932),(1280,34155733495852522185236550),(1281,1153061709051470011),(1284,1013430326977437892),(1286,1153058408234393753),(1287,96718234970215893875105817),(1289,136903627808966),(1290,140754602672239),(1291,196828622020711),(1292,1396220891603853350),(1294,636377956169790530427052294327),(1295,32644576212320437915787296),(1296,65289853400927223680278664),(1297,140754603040999),(1298,855787295844245658),(1299,1058466323251028140),(1300,1148547112294269115),(1301,112163139592373),(1302,41210611658986027296301700240565780628),(1303,9408956502256828285120),(1304,1080992566851936337),(1305,188026622558295),(1306,124259512524978),(1307,9187564043225441697945),(1308,208914793332796),(1309,1540287703248609302),(1310,140203773452446),(1316,99136086636484344456749124),(1317,3481969),(1318,855784546662473897),(1319,136902687924377),(1320,972894631594852509),(1323,1531274456545697812),(1324,9408956502255888498878),(1325,202317723713616),(1326,1121528813870317761),(1327,124258908332215),(1328,1148554809949610209),(1330,1121517267924459668),(1331,140754602614943),(1332,9408897943913578848430),(1333,1153061708514156719),(1334,1603401327533981781),(1335,1153058409979224233),(1336,869295345343127705),(1337,1062978719374065836),(1340,8523251547150365376681),(1341,113262651236535),(1342,1612428867082706982),(1343,29319919505400516070268953),(1344,7969898772228406386757),(1345,123156108107928),(1346,71939757254720105903128732),(1347,8560118009301034123301),(1348,1121515067961442473),(1351,207996898847158483316971274244),(1353,60755311598650549368701076),(1354,140201558548671),(1356,1153058407294771353),(1357,1396146674501820463),(1358,9445818464106941358256),(1360,1387139475112697881),(1364,65289410679062857581273236),(1365,11437373172956055117849),(1368,11806208975238511108128),(1371,8781690634858913194150),(1372,65289410679062857581273238),(1374,96717644530288698296016921),(1376,1121502422638174372),(1377,981884784526155799),(1379,130857454854342),(1380,7969952820925856006280),(1381,15772328114),(1383,13209012797537443446854),(1385,16108044397),(1386,8892402627248079315142),(1387,8781708636061336756398),(1388,1148531167496429742),(1389,7859182271295569412253),(1390,2292152470062705267505270049783812),(1391,186923151433805),(1392,186923486978125),(1393,1153058408100274329),(1395,1153058409308422345),(1396,1153058408905498777),(1398,111225344855148633401073705),(1400,972895731106373785),(1401,126038486647647107098779689),(1402,1153058409375523029),(1403,1153058408234492057),(1404,1085496718383702214),(1405,12101424440460393652249),(1409,15772385499),(1410,12986944724889437282336),(1411,119860995301469),(1414,98966449619093),(1415,10920724722354997215240),(1416,140203705950367),(1417,1017928978064244807),(1418,17047396563),(1419,8117535783464169840788),(1420,990910129817329860),(1421,8560226110537645736072),(1422,36574175493945281862967337),(1423,1053947878135767097),(1425,96717644530288697490612249),(1426,10920972421984172711944),(1429,22951944199),(1430,968391031027835033),(1431,14314961658515886014504),(1432,202317723713553),(1434,633898145421887363423929630876),(1436,1121520016569147575),(1437,8892389116999288766630),(1438,9187518980837935972488),(1439,6936804533563641110676),(1440,1022418282630906004),(1442,140203505017022),(1443,70126036411838444030443656),(1444,140203236384958),(1445,990912328840552602),(1447,1835104),(1448,117659959255191),(1449,7890624882221308542132586534797318),(1452,231454445838377),(1456,855786745484386458),(1458,12618036865012607672345),(1459,7010609527555859275949),(1461,25235013880),(1462,208913383825453),(1463,1724175665335251888982071854546948),(1467,1153061708111863998),(1468,554662426678488025538321612936),(1469,9371981917426386534513),(1475,7859182273494592667801),(1476,911217564834510601242796285999),(1478,186922681475101),(1479,93700385060214144412090423),(1481,544996034964021289),(1482,140202833617055),(1483,188186231035228624215785734148),(1484,1860017436120891414),(1485,1540282755446136863),(1486,990912328840544404),(1487,544983388365717526),(1488,7121289989799294681252),(1491,1121523315305283753),(1492,75263528436841002149552264),(1493,8670825501388973662362),(1494,77682892866741631346016448),(1495,9408956497308086173886),(1496,15975263202939601338387),(1497,9408686257138100986026),(1498,1121528813870391512),(1499,7140240110045289810226628444880928),(1500,1121520016971964612),(1501,11806208974138999431207),(1502,11363464596172608692259),(1503,1148550412104114359),(1506,140203705983159),(1507,1013430327111508121),(1509,140203504820414),(1510,841827035144166993446876348422),(1511,186923486978116),(1514,486424497642446889),(1517,66524212011053),(1520,1153058409308496073),(1522,1153058409979584713),(1523,84628017358724685541613588),(1525,120960977617093),(1526,2941249),(1527,1711427238203236405),(1528,1148547113099509926),(1529,544968543952085028),(1530,1008927823371681944),(1532,8006846305223574782101),(1533,1144014372990820409),(1534,824258248953856148),(1536,11437373169106824773657),(1538,1693493114512523444),(1539,129206911951029),(1540,1013430326574817466),(1541,9372026979811073622184),(1542,8560262143732711194760),(1543,12986944728738130567197),(1544,11437274093764252966950),(1546,8043739782374401204373),(1547,1044962122311213222),(1549,9445818456959243428041),(1551,7859159754946901352601),(1552,77380661281220939132428446),(1553,1121517267924459716),(1558,1153058409979240617),(1560,1044953874766045320),(1561,8117540287063797440665),(1562,1148549312391004318),(1563,534854781291855223646099546248),(1564,120410147766430),(1566,140754602680495),(1569,59380138156105),(1571,123709890977964),(1572,8121098308),(1573,1387144423116546068),(1574,8375691108658105884822),(1576,792354169325761263673450889248),(1577,8707921672961711890605),(1580,64685132263725575643144350),(1581,1711499812279124028),(1582,819738703185780789),(1585,1153061708514549950),(1586,12618626906388083490871),(1587,41210124826677110246101892497390469272),(1588,846777347407683748),(1589,129206710624437),(1590,990912328102043799),(1591,123159530913885),(1593,846776247694688277),(1594,815249400095285269),(1595,7527140876319328641188),(1596,1531352531200540740),(1597,8302025742199402438809),(1598,120960977658058),(1600,140204444491966),(1604,990912328102273183),(1605,128657894572125),(1607,959372836052836505),(1608,139652205445189),(1614,9187469457737460916377),(1615,7527140881267734954138),(1617,77077323030681707787894974),(1620,1062978719374074029),(1621,5030592245342030360152408197726389),(1622,24025817095),(1626,140204444573889),(1627,77380144857966262764544176),(1628,14765744335),(1629,1148531167496462510),(1630,140201558532283),(1631,8744625990132565426349),(1632,9372004456317861716125),(1633,11438129874450543730726),(1634,1013430326977274009),(1637,8080633281519486935193),(1640,8302025743299115630788),(1642,23891451981),(1643,11476992165),(1644,8892389113150192591044),(1650,1612349146651041871),(1651,129207717552341),(1652,53173886739932892382396287346805178400),(1653,8892389109851255054537),(1654,8670956115124821647541),(1658,130857656082605),(1660,846779546632364196),(1661,842274297536159913),(1662,8670956115125022974135)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1846902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x92026c0eb0099 0x20740a4819b0546 0x3cc48981510412 0x214c58f88190716) (w 0x1d0446f888710da 0x203c12f8c1e8337 0x258410c819b0bd2 0x1641f1831f009a)) (q (w 0x135c4d980eb077e 0x492026c05b0576 0x26c40e784ff0126 0x28c451d89050716) (w 0xb8c4368853111a 0x221c3048cad1182 0x237c4a28707100e 0x1d0439c874312ba))) (q (q (w 0x206456985e50e76 0xc3c1d1419b865e 0x536569814c8547 0x66c0cb83a38b0e) (w 0xaec02682a3097e 0x20620cdc05b01d6 0x17943a088df01e6 0x259c0dc890918ee)) (q (w 0x86464788af0596 0x13418782e90336 0xaec26b89b301d6 0x5240d0404d905e) (w 0x121423a40f38412 0x23bc610841308fa 0x644308831f0d16 0x16c22186330e66)))) (q (q (q (w 0x319c05d81988323 0x2a205dc47d08ee 0x54405d40a9863e 0x2ee294852b070e) (w 0x10646088527075d 0x161c30b85d305fe 0x66409c80ba8333 0x154104856b0a36)) (q (w 0x210c40c81ad17de 0x110c4438853100e 0x2574075805b00b2 0x1d0446f81f10e76) (w 0x225c2f48739116e 0x12fc07581910152 0x20bc15d804d1366 0xa8c1d1861680ab))) (q (q (w 0x1564178055061e 0xb0411c8149056d 0xd94596847b08b6 0x3ac02d81910152) (w 0xaec26b89611366 0x13402a821900ae 0x16c422d875e80af 0xc3c15186170ee6)) (q (w 0x8644b0891b00ae 0xaec26b89b301d6 0x1364178055009a 0x136026805b111d) (w 0xae405a849708c1 0x148c12a8c5904ba 0x2f1418f841306c6 0xd8c23040558436))))) (q (q (q (q (w 0x11aa02bc4d10886 0x1a34047899f0b12 0x25fc02b84970fb2 0x264446f88b700c2) (w 0x1cec3a087391202 0x201c421867305b6 0x1eec4368853111a 0x3ac40c88870eee)) (q (w 0x12d40698055112e 0x16c02684d1127e 0x29ac61c40558886 0x110c26884b50c3e) (w 0x231202bc93f01a6 0x143a05acbc51236 0x206205dc04d09a2 0x2ec1768b65016a))) (q (q (w 0x1f642f28739128a 0x134425a888710da 0x15466282190886 0x214c075804d00ae) (w 0x15602d888f105e 0x15441786230b19 0x1da40ec4055809a 0xd9c23f805480af)) (q (w 0x110c02684d1096a 0x1561468256809b 0x16c02685ab145d 0x2d418b8616816b) (w 0x218205ac04d0b56 0x2d4026822f0b52 0x18cc36c86108177 0x64605d804d00b6)))) (q (q (q (w 0x132076c3db01d9 0xc6430b4199937e 0x6640c880b50092 0x2ec41641918176) (w 0x1a3443440eb81d6 0x292c2128a5a8333 0x21ba0cdc5e50e82 0x237c0cc819b0d1a)) (q (w 0x208c2c385e50e82 0x3ae05d819101d6 0x20c421287210b75 0x2c345ce41919056) (w 0x6420ccc443096e 0x1d0452588230b0e 0x35447a41918bca 0x13422180491162))) (q (q (w 0x183418c863281ab 0x3ac06a81910c2e 0x2d602d80b50176 0x164c0998cbd0c2d) (w 0x1b6430b40bb809a 0x2d405d804d0b26 0x2d4673804c816b 0x2ee4a28b64816b)) (q (w 0x2d441983290099 0x2fe45ce404d80b6 0xf2205ac44308be 0x153a06ac54f0046) (w 0x3ae1e283c70042 0x13da099c39506e1 0x2f9a0c8c3e507be 0x2d20cdc12304d6)))))) (q (q (q (q (q (w 0x34425a804d06c6 0x12205ac443096e 0x6dc1aa41b98356 0x327c4ee8127017e) (w 0x12f431983671592 0x6e419180d310b2 0x110c39985ad087e 0x126c26b89b300b6)) (q (w 0x4e40fe40bf809a 0x2fbc44688430d96 0x179439d895d100e 0x136426b8ad30afe) (w 0x1cca0dcc0b5097e 0x3aa0ecc05b0b62 0x7643998415081e 0x6e402d804d0936))) (q (q (w 0x110c24d8465017e 0x194a05fc0b5009a 0x20642de856f08ae 0x230400087bb111a) (w 0x201c5f782e318ba 0x292c45b86750c12 0x1d0439c874312ba 0x161c000c5e50e76)) (q (w 0x12fc02d824f0e66 0x2d456989b3035e 0x3194083830481d7 0x1eec4468819171e) (w 0x31744438bef195a 0x257446f88b7128a 0x1cec3a08739100e 0x1fc24085e50002)))) (q (q (q (w 0x6bc25f804d0886 0x3ac05a8ad31366 0x31340b94001817e 0x277404f891b04ba) (w 0x178420386330902 0x86c18f86110e7a 0x2fc0758001032e 0x135c026805b0886)) (q (w 0xdcc48a4001816a 0x2d82000cad30002 0x223a05ac32301a6 0x3ba000c05b0002) (w 0x2eca05fc2190886 0x143c1768c391176 0x110c25a84b701a6 0x2d9a075c0010432))) (q (q (w 0x97c3fc40ef8642 0x33ec63b82c118d2 0x103c33a80d50292 0xdac2f287330e86) (w 0x110c02487b50f9e 0x16c05f804d1996 0xbb407780b509ae 0x410c80eb1366)) (q (w 0x3ae1bf804c8003 0x602d888f0002 0x14e22180530331 0x20ba083c2a91571) (w 0x13450480018002 0x426884b506c6 0x14c02640018886 0x5ce581800080a7))))) (q (q (q (q (w 0x16c2d581c90c2d 0x14a441641978002 0x20cc2f2874111be 0x40cb82d08333) (w 0x6e667a89b2832f 0x6620e4c1730002 0x7ac0e485870aae 0x5cc000819700b6)) (q (w 0x65e02181ec82e7 0x5ca0ccc02912f1 0x60008ce701d6 0x203c3a186750e99) (w 0x14ec02c40eb911e 0x20bc17a800080b3 0x134240847a82e7 0x110c17c84b48393))) (q (q (w 0xf3c01081ac83b3 0x2a424d80490862 0x1640b981d91366 0x6b6000804d00b6) (w 0x18441b385c90789 0x34c19188c7097a 0x164221849b035a 0x6b602d804d0002)) (q (w 0x8741de8c39082d 0xe441e441d98862 0x76403f41eb8046 0x110c024843103d6) (w 0x231c15a89b300b2 0x26cc05481ad02e6 0x16c026800100a6 0x167c10a804883b3)))) (q (q (q (w 0x26cc05481c903b2 0x40d6805309b2 0x20bc00082a302e6 0x5ce1b384bc80a7) (w 0x14a0d6c6210c19 0x185a029c04d06fe 0x110c25b80d30382 0x207412f80ea8383)) (q (w 0xdc4b080eb8046 0x10c41e884110792 0x16c00080590382 0x2c6431e80f7096a) (w 0x2e740308443009a 0x20bc5e280530432 0x167c0ee882e8383 0x12dc00081c10b42))) (q (q (w 0x7062218beb0886 0x18422d80eb079d 0x6640df85d281d7 0x12421880eb0582) (w 0x167c10c896101de 0x2d407781c90092 0x16410c89610152 0x135c4d9805b0002)) (q (w 0x1340298ccb0382 0x166026837f105e 0x2cd202bc0570001 0x15c3d683d51456) (w 0x110c25a84b71506 0x1340298ccb0c7a 0x15e00080590c42 0xc3c05a8bf506b5))))))) (q (q (q (q (q (q (w 0x82c41782f10432 0x13466580571366 0x402c862100a6 0x2c0c029c04d06fe) (w 0x402985930372 0x15e28a815280a7 0x4029861f1835 0x4d44174001809a)) (q (w 0x442f404d8002 0x166000882480a7 0x16e28a85410405 0x14dc22583670e91) (w 0x103458d40a98a2e 0x954470825c81d7 0x199c0a340ef842e 0x244454852c82a7))) (q (q (w 0x2e6a0ccc4eb08da 0x217402941b989d6 0x322c51c888c837f 0x7261908a588383) (w 0x276c1c78b8d13fd 0x322c44683790c12 0x72419787bb18f2 0x24a44ae894f1182)) (q (w 0x456985e50e76 0x276a0dfc1bf10ba 0x2e3432881b50366 0x179439d8929129e) (w 0x6fe17a81be836b 0x25f41c781b30771 0x66423541c999aa 0x10a4136806780ce)))) (q (q (q (w 0x25745b6879d101a 0x1c1c45b874111be 0x13ac274894f0e86 0x114c39c89451656) (w 0x2f3c1bc83770986 0x20842f2873b1252 0xe4c49d4199969e 0x65c0df882e83b3)) (q (w 0x16843194197837e 0x20ca0dfc6110c2e 0x6fe0cb81bf0642 0xc5c30b85ab111d) (w 0x2a20cbc197037e 0x16bc09a87c103ce 0x10c00081970026 0x444f987888153))) (q (q (w 0x13a42374197802a 0x442398788837f 0x25402a4011802a 0xf841284015842e) (w 0x2cc44a785bd0b76 0x7ae128833880ab 0x57e0af8301048d 0x12a0dfc38d037d)) (q (w 0x44441741ed82a2 0x73c49841fd8b6e 0x1e5c16f82dd19aa 0x241464588430382) (w 0x2b4c460885f110e 0x1cec4ae898d0b6e 0x1ce44a2874111be 0x7f42f287430e0e))))) (q (q (q (q (w 0x706417886d0002 0x92446b809100e5 0x2b845b686570cd6 0x7f606d895d1252) (w 0x206458f845305b2 0x1eec4408c8b1086 0x24a445b8647129e 0x65c39d87390e8a)) (q (w 0x166430b82ff0bca 0x21b4000811100a6 0x4540244111905e 0xc040338930822b) (w 0x6e445b874111be 0x1eec4f78739128a 0x25742618b6d15c2 0x9b42f4873b1252))) (q (q (w 0x2db41bb800903fa 0x27bc3dd82d915c2 0x241446084c3179e 0x22dc3a088df12ba) (w 0x1d0c3838739128a 0x24a44a787450c8e 0x4413685e90e76 0x9b42f48739128a)) (q (w 0x14c4218819110e 0xb32004c1110382 0x21b2008c0d30646 0x452004c82f0012) (w 0xc7c30886330b3e 0x2400080a9178a 0xc9c00a4009905e 0x26004888e802b)))) (q (q (q (w 0x122033c5990359 0xe3c40340118022 0x44603388c1111a 0x44417382190021) (w 0x19c05487330b5a 0x4641780530012 0x25f41bc81b31261 0x206407081b9039e)) (q (w 0x114c4438609037e 0x2634494895d128a 0x218c39d87410e72 0x130c2db8ad30bca) (w 0x4008885f1182 0x14c151888c80a7 0x14e417886d0012 0x86c18a82930095))) (q (q (w 0x237c295888680cf 0x161c088c5e50e82 0x185c39e806702a2 0x443b18621062a) (w 0x223c417800900a6 0x84c054832a8013 0x2a402440118012 0x1eda008c0110646)) (q (w 0x16a4399844b0a32 0x29a2008c0090022 0x146434a4053863e 0x6b656c8b4480cf) (w 0x24a445b864703f9 0x1cec39c874513de 0x31bc40685ed04da 0x6e641587670f3a)))))) (q (q (q (q (q (w 0x70600880cb0011 0x6d46078a390331 0xc04452865b117e 0x2db40df86eb0372) (w 0x25744a2870706f2 0x1cec39c874302fe 0x9b42f680fb13de 0x1e74637880d0092)) (q (w 0x209441587670f06 0x666413882d1042 0x316c41880e10391 0x179439d895d131a) (w 0x6fe3108c628373 0x6e663781b908a5 0x2d3a0e4c58b0df1 0x7f619781b98372))) (q (q (w 0x179439d892900b2 0x2a40088199037e 0x2a540e080010012 0x4405481c10332) (w 0x2eb430840598002 0x70636c81998c2e 0x7f2101c0090022 0x179439d88251252)) (q (w 0x1641018315037e 0x16600880090002 0x2402c86d91795 0x2600888330022) (w 0x34c25b87311299 0x32ec0008baf0092 0x4600480a9088e 0x442d886210229)))) (q (q (q (w 0x465d86170c22 0x702008c82f0152 0x44054804913da 0x1cc41c08a7280b3) (w 0x6fc4f680011606 0x2a402480590632 0xe7400440118022 0x10b422740598022)) (q (w 0x32e41ec8925097a 0x185c399860d0002 0x2422380590022 0x161c2cf814c822b) (w 0x44022893b022a 0x166004844700b2 0x34416289b91179 0x45647a8bcb0dba))) (q (q (w 0x44004800100b2 0x4440a8830680b3 0x2f142c3821b01aa 0x26427384af07ee) (w 0x12f4260847701a2 0x10542078633096a 0x18445a4859f0826 0x164029831f178a)) (q (w 0x4400484470152 0x3b441740538002 0x14c0048011088e 0x2182029c88f0023) (w 0x2a40008053022a 0x2600888330012 0x15044ef4011809a 0x4c0658010809b))))) (q (q (q (q (w 0x260008009026a 0x2402008c1ab105d 0x276c28e82db00d2 0x225c3dd8843100e) (w 0x20c00640538432 0x2c7c443818d120a 0x132c3dd888d1086 0x246c16a8609099a)) (q (w 0x25744c68ad300a6 0x22dc3a088df1496 0x24a44a78739128a 0x65c40c85e50e76) (w 0x4311861f10be 0xb0c2c380090022 0x14e447882f10da 0x1fbc0808155090d))) (q (q (w 0x11c45d887bb18a2 0x191c4a78807110e 0x1d1449488df128a 0x2e7c39d87410e72) (w 0x442f81cd0bd2 0x33c456888f10da 0x3bc16a825f010a 0x624025825d05a6)) (q (w 0x188c30f80430436 0x7942c383250022 0x2402989f103d2 0x27423b4011905e) (w 0x14e22380090982 0x221c294891d0bd9 0x14c1c388191086 0xc840d586170b0e)))) (q (q (q (w 0x4400486230086 0x2b4c4f44059905e 0x1a044038a4d0fde 0x1f642f387411496) (w 0x2f1c311885f1086 0x161c0f4804b04be 0x4402c832513e2 0x2234004861f0002)) (q (w 0x4641780090c3e 0x12dc0b9850308ed 0x223a02cc4470012 0x4641782b10022) (w 0x31f2041cc3d0c21 0x2f1420984151946 0x864403409d863e 0x12fc6238bef016a))) (q (q (w 0x210c30f8ad3041e 0x1cec4ae80090c46 0x12440c88430bda 0x2a600486230022) (w 0x2a452f80e706d9 0x24191851701a6 0x812054c0110092 0x187c00880a90b62)) (q (w 0x24c49840a98012 0x2b4c1bc82491712 0x32e425f8451111a 0x22dc32380db0f4e) (w 0x1ce43a289291496 0x2c7c2f6873b0e82 0x223440c886d1086 0x188c30f800110be)))))))) (q (q (q (q (q (q (q (w 0x185c17f8bc507fe 0x2d605485ad0012 0x1944498809316a5 0x24e3dd878f0eee) (w 0xf842e183310db5 0x182416f82dd0126 0x24e5c487bb0eee 0xffc04984bf1971)) (q (w 0x292c39d895d1252 0x179439c88b70e82 0x12a049c00110be 0x27a40a887ef052e) (w 0x2f1410d85870a56 0x1140498819063e 0x17943a088df1496 0x188c4218ad310da))) (q (q (w 0x356004861f111a 0x2c7c02589711789 0x1d0446f80d504be 0x2a405a88870bca) (w 0x2032025c0090c46 0x1243fb87cd002a 0x12e025882e802b 0x214a04ec09d0011)) (q (w 0x2c7c1cb85e7123e 0x34c024809d00a6 0x442f80590c46 0x20bc004861f111a) (w 0x1842025c0110096 0x2b4c0494053863e 0x21b4443888d04da 0x268c02988190f36)))) (q (q (q (w 0x12c00888590092 0x1642c6884280b3 0x122c23a40598096 0x23bc61084130982) (w 0x111c308860d0092 0x2442c805300b2 0x122008c04b0022 0x44417404b94ce)) (q (w 0x1cb42e14011911e 0x4451480ca80b3 0x4f426686508127 0x25f466a81b51472) (w 0x11c42378091090e 0xc0c180865b045a 0x1cec4ae898d09e2 0x1e743b38783120a))) (q (q (w 0x237c4138739128a 0x209413685e70e82 0x20b448286db105a 0x237c3b3879d104e) (w 0x1ce44a288b70e82 0x2034410826d0bce 0x242c2818b028123 0xf74499409d8012)) (q (w 0x28a4048809d088e 0x20c400080090c46 0x187c0088a290126 0xc940d640938012) (w 0x75431c40a9968a 0x12407d89050a56 0xbfc30b85870b56 0x1d0446f879d0f06))))) (q (q (q (q (w 0x2d62f28739128a 0x7aa065c5ab13e1 0x241402a85730c0a 0x1e743c1876701b6) (w 0x1cec494804901f6 0x1d143238739128a 0x17943a088df1496 0x9e4142801480ab)) (q (w 0x2d4588858700aa 0x2094413882d0092 0x406580a90482 0x5600880930786) (w 0x32c04e809b0091 0x188c00a882080ab 0x24c02a80090786 0x24c1e188310022))) (q (q (w 0x56004861f0022 0x242258cf50b89 0x176c3a440558b52 0x16a4022861f02ce) (w 0x2402a8c0907b6 0x267200ac011002a 0x20e22386110106 0x122025c69b0095)) (q (w 0x12c048868f172a 0x245118a290106 0x12e00880150002 0x12c51484ef1061) (w 0x5434b8011002a 0x28a400840158022 0x20ca025c0151066 0x4400a804b00aa)))) (q (q (q (w 0x4d4530882e8023 0x2400880010026 0x3fc07e82488003 0x21f405f80408013) (w 0x21f402088348023 0x12744d680cc802b 0x2b6a020c07d054e 0x103c289404b8542)) (q (w 0x20e0938a9280ab 0x24628b88e30bc1 0x30c1aa81130659 0x5240c580370256) (w 0x8645a38a2b047e 0x24415480210bbe 0x14c429a81e902da 0x2462a18517072a))) (q (q (w 0x24e44a89f310e1 0x24a04dc08513be 0x21404d83530c02 0x10c051409b870e) (w 0x2a610b809d82ee 0x5a405ac3910091 0x67c054809d14e2 0xe4c15480210136)) (q (w 0x28ac59f80368137 0xf2c09583f10153 0xaa40108aa9079a 0x67c0728354817f) (w 0x30e02380430402 0x67c1aa825302ed 0x263431b40c38186 0x32e44a85e50e76)))))) (q (q (q (q (q (w 0x152421b809b0791 0x12941be80cb0042 0x30c5158139016e 0x84106854900a2) (w 0x32a04dc0b90552 0x26e252809b0272 0x26c11f82e71069 0x316a04dc2a9016e)) (q (w 0x1cec065c95d0d92 0x3562f2887a819b 0x42a480cd819a 0x19bc18c80e481b7) (w 0x83431087650ab2 0xb5417380db019a 0x2e424d84a1094a 0x33604d80010552))) (q (q (w 0x26c06dc0011051 0x43c0c580ee81cf 0xc3c512835516a2 0x26c066823f01ce) (w 0x2e424780b70552 0x33628b8c168137 0x62c1aa83190145 0xaa405c848f019a)) (q (w 0x2e604d854304b6 0x15e51e8057105d 0x5ac02b83190781 0x33202bc543033e) (w 0x2e417380570316 0x26c2a182a90042 0xd3c5bb882e80af 0x8fc02882e70682)))) (q (q (q (w 0x150c05b82a900ae 0x10ac1e440578136 0x5ac100819e8173 0x26c02b8090819b) (w 0x157c01b4057816e 0xf2c1f880919456 0x2aa41ca8077079a 0x8402b8113024e)) (q (w 0x28a04dc5430552 0x103c35789a91342 0x26c0248399079a 0xaa40108543019a) (w 0x81c061409b80ae 0x2de1be8a2b006e 0x1240518201125d 0x2dc1e583910726))) (q (q (w 0xaa401080770166 0x272061c09b00ae 0x8040cf81690726 0x2fc04d82a90042) (w 0x30c05f80b500ae 0x654417409d80ae 0xd9c01b83f5059a 0x8cc0a4823506d6)) (q (w 0x44c05b89f50796 0x2540108c31021e 0x49c55480770136 0x27602b82a9013a) (w 0x216c05ac6c908a5 0x21ec2f2873b1252 0xfcc1f58c6d016f 0x152c1be83c7086a))))) (q (q (q (q (w 0x2fe089809100c2 0x2d4463688af1051 0xac26f40c38226 0x39c2e684de81cf) (w 0x24e3cf809281cf 0xeec1b380c301ce 0x2aa403b80bf070e 0x840228043024e)) (q (w 0x26c02b80850552 0x7a021c09d0a96 0x2a0427f401f8002 0x27cc1c386c9179e) (w 0x1d0c383873b1252 0x2d3c43d88670bca 0x11608b812d10b6 0xaa40108043186e))) (q (q (w 0x152c00f8057010a 0x28a021c09b013a 0x10e02182bf024e 0x11944cb83f701ed) (w 0x2fe02b807b088a 0xaa401080451551 0x152c00f8057010a 0x85c05f809b013a)) (q (w 0x7c05b40458086 0x2fc04d809d0a96 0x1140308043042e 0xf1c1c380928137) (w 0x27404d854b010a 0x242049c02100ae 0x10bc21a80490622 0x219412288948123)))) (q (q (q (w 0x24c1b9879f0187 0x1dc059809b0122 0x85c05f804500c2 0x15c1548043012a) (w 0x762021c09d0a96 0x10c04c80970892 0x1dc0958aa88087 0x1d8405b40458552)) (q (w 0xaa4064807b00c2 0x258a02bc0430042 0x152c4248a9906a6 0x41c154802100ae) (w 0x14202bc0470086 0xdc048c149040e 0x150c1cc83cd0856 0xda049c0450042))) (q (q (w 0x112c1c886af168e 0x7c02280510292 0x32403d80010b66 0x10c01087610552) (w 0xdcc06140958126 0x81c01b842b079e 0x42d9801f012a 0x184022876100ae)) (q (w 0xaa402180c900f6 0x30c202bc0930042 0x16cc00f84b50d66 0x159441740938002) (w 0x78401b82c907ea 0x8d411980e50a46 0x30c44fa819f0292 0x42402481d70402))))))) (q (q (q (q (q (q (w 0xe541b483670126 0x11403d8057024e 0x8415480c90ec2 0x2da04ac043020e) (w 0x24c04a80998a96 0x1d841ca836906ce 0x32403d8061008a 0x24e02180210552)) (q (w 0x22cc1f880f3006d 0x26404acc310796 0x150c06680488133 0x41c09380210552) (w 0x25204dc0570086 0x26400085b3003e 0x1ec02b80930136 0x3243b0804500c2))) (q (q (w 0x11602182a90042 0x8421b837d0791 0xaa401080f3006e 0xaa4010896280af) (w 0x24a426184528127 0x225444285e50e76 0x129405b800110ca 0x256022849b0942)) (q (w 0xaa403b812b1525 0xd3402840778086 0x10c1548a93047e 0x1cec49481b88133) (w 0x184c43288950bca 0x252404981e9153a 0xcbc173834306a2 0x11424d84a50942)))) (q (q (q (w 0xaa454980770152 0x18404c818b0086 0x79c30b409b812a 0x10c484809303d2) (w 0x174c2bd8890813b 0x24c31681e9086e 0x1dc054894906ae 0x2640c5809b013a)) (q (w 0x10c154809500c2 0x26602284a50942 0x39404dc3910171 0x2a4010837d0132) (w 0x184549812700ee 0x26602182a9012a 0x26e1be809b0091 0x8404c819f0402))) (q (q (w 0x2a4c09380770152 0x10c154809500c2 0x21f44a588288133 0x129404c801f0212) (w 0x2540308a93008a 0x24200fc0430552 0x1cb2048c01f0a86 0x2b4c44685bf0196)) (q (w 0x8dc0f781a905aa 0xaa42a18051066e 0x126c2508091003e 0xc643164051808a) (w 0x8d40c5835506be 0x2b1c29a858700a2 0x26c099810d0896 0xaa406684a50a2e))))) (q (q (q (q (w 0xfd420c84a101d6 0x8400f85430792 0x2f403b8091006e 0x10c04d8083008a) (w 0xaa40108543019a 0x1dc0488037003e 0xdc00f837d072a 0x15a021c0770122)) (q (w 0x7c2a18043072a 0x15042fd401f80ee 0x11631389888087 0x2d92028cc0d08c9) (w 0x285c67a40578dda 0x110403f407789da 0x20e1b08a1280ff 0x2465b080f50599))) (q (q (w 0x249a04ac169060d 0x2b0c43340998a8e 0x27609a887c8137 0x20d2054c44508cd) (w 0x28605080118022 0x138a059c03109c5 0x5945968c3307ee 0x2de220849d0082)) (q (w 0x2e63d780010f85 0x21e443b8593177d 0x2f60008813107a 0x222c3f9838b0579) (w 0x28dc3e2887110ae 0x12741568af712f6 0x275423140bf8c4e 0x3264af85e48187)))) (q (q (q (w 0x3c2065c4c310c9 0x22444d985150b22 0x151c31840cd90fa 0x52072c5fd0bfe) (w 0x26342ba40e78002 0x13fa075c5e50e76 0x114c42d40ed8246 0x3c6147823881df)) (q (w 0x26f207ac9b301ed 0x145459d40f78a2a 0x4061cc8ad481ff 0x41e0b6853d01fd) (w 0x1584084c3dd10f9 0x1b1a086c5150b22 0x26e443e80d10212 0x122084c835021a))) (q (q (w 0x43645c81e3061a 0x4c2088c1c70295 0x109407641158c7e 0x2214423889301db) (w 0x49e46a884c822f 0x21f2095c1a51861 0x37409241318c36 0x1e407c846281bb)) (q (w 0x49618d8baa80f3 0x602099cac308e5 0x24420a5c97d134a 0x3a20a6c2190892) (w 0x169455b40e99596 0x162467285ba82ab 0x16542cb804882cf 0x17f42a2863082d3)))))) (q (q (q (q (q (w 0x189c616416b8bfe 0x9dc44a881f108e 0xfba0b6c27f04ca 0x1cfc35e814f035e) (w 0xb6c0bc821f0272 0x2fb4296414f8246 0x7bc0a8838b067e 0x2cf40d0819d1116)) (q (w 0xa643e1877d029e 0x5b42db812305b6 0x17fc3b588f310ae 0x211c22685470532) (w 0x221426484c70c4e 0x22420a7cc2d0c4a 0x1a440fd4173820e 0x1e5c5b681d10cb6))) (q (q (w 0x1d3c55e833f160a 0x53c2c086bd0e06 0x48c0b9888b0716 0x211c442876b05b6) (w 0x189442b80250bfe 0x30b447982990c4e 0x5e422687c30f22 0x151c0b685b7014a)) (q (w 0x5b632280ec829f 0x8420bbc0010fe5 0xb2a0bac21b02ea 0x86c1aa8175036e) (w 0x6062d4833282eb 0x62e43b80011121 0x22143f98aed10ad 0x25c23c4197908e)))) (q (q (q (w 0x2e9a04bc4470922 0x2620cec49d055e 0x12640b540998906 0x67e03d8b7882d7) (w 0x118c5a5838309c1 0x69622189b308be 0x112424883a11141 0x6a404b81fe8353)) (q (w 0x2dc2838a20812f 0x2de15384911866 0xd620d4c00110f1 0x6a444941ad861e) (w 0x5641318b0e8353 0x6de1318af2836b 0x2de22080b71419 0x22120dcc0271752))) (q (q (w 0xe6c64040cb8196 0x188c3b141bf8c36 0x49610d81248383 0x3d20b8c44b02e1) (w 0x112435240f58886 0x3de2c880f683ab 0x322066c0cd1069 0x113405a41d78986)) (q (w 0x56e656815a816b 0x120ecc4450bc1 0x55a0f0c51f027e 0xa441ab4157899a) (w 0x42c17941e3862a 0xc5448481e30cde 0x62a085c20d0c42 0x4744f241e398d6))))) (q (q (q (q (w 0x74c32d411d8dbe 0xfa44fe41e58816 0x36e06d883483cf 0x30b20f4c49d0bfd) (w 0x126457341eb8c32 0x23fc089809e83f7 0x27e147821704aa 0x2b9a089c4951769)) (q (w 0x35a0fec53f143a 0xc244ba88af021e 0x1cda06bc55d0512 0x82c4e581151672) (w 0x43e313821705e2 0x4565158341196d 0x1e620efc1df0091 0x7fe315820d0876))) (q (q (w 0x25bc0a880850cc1 0x80e438888b12d2 0x6fe06d81bf0315 0x4a102c58b0ea5) (w 0x2dea104c2fd09a2 0xacc0d4877503aa 0x15420eac1bf0912 0x122422481d50d4a)) (q (w 0x83e0df88348417 0x12240df820910f9 0x75410585410413 0x122409886f683ab) (w 0x82e107813503aa 0x75410580831659 0xd845dc813083ab 0x1dfa098c4410efe)))) (q (q (q (w 0xa942a883a10882 0x12240988af50bfa 0x4c40ea807e8263 0x75623f83610912) (w 0x3c2105c61910f9 0x135c58140f1842e 0x28d409a420f99da 0x6c40e9863a8423)) (q (w 0x233a0d8c5bb0b86 0x45c42b421580c2 0x1274020819e822f 0x300440f4041854e) (w 0xa6c0f4419f90e2 0x3b403089c2843b 0x1b5438380b115f6 0x6409184250cea))) (q (q (w 0x2212116c7350502 0x2f92117c89313a6 0x84443e42338c4a 0x15b417b80a6846b) (w 0x211c44987f30286 0x8cc40f8be10c52 0x36c10c82348467 0x8cc0c585151016)) (q (w 0x21f410d82108467 0x62c28a8233106a 0x224c2b68bd48467 0x8d63f9884704ea) (w 0x21f4009837f1771 0x1a3444542338466 0x69c0c785870b4e 0x3224385804911f2))))))))) (q (q (q (q (q (q (q (q (w 0xdcc1b188710a3a 0x13444588bb903aa 0x20d443e81350886 0x16dc2b6818b10ae) (w 0xb440f41358466 0xb43ee418f90e2 0xb640f885715c6 0x224c00a81130411)) (q (w 0x263c29041d5826a 0xdcc5dc887c848b 0xe2c0a18019048a 0x224c089888b10e2) (w 0x1c644c880a6848b 0x207c0168acf108e 0xe2c12287dd15d2 0x202c0a181d510e2))) (q (q (w 0x54089888b0c4a 0x215c3f981351126 0x8240c7402d8466 0xb44ca81b90fba) (w 0x5408984951116 0x215c09a88930c4a 0x2242016c7f30466 0x1fa089c835029a)) (q (w 0x284c089848306c2 0x113400a4113802a 0xb6c1d58920826b 0x1c6442381b5159e) (w 0x50c0db80bf0d12 0x215c4458b7b0352 0x207c13184410922 0x219405b880b0fe6)))) (q (q (q (w 0x9e0138113026a 0x1104013809710f9 0x2bc4089813510ca 0x124409a88650882) (w 0x86c56540278226 0x2de0c58835012f 0x5205fc01310f9 0x2fac22f40b7816e)) (q (w 0x169c2e641138886 0x44c26b87470b4a 0x302c28a887d07ba 0x540dc849d106a) (w 0x17f2089c18b016e 0x4d624e82ad0c4e 0x33444581591355 0x2484221837308be))) (q (q (w 0x29c34f88df10fa 0x50c09a884705b6 0x12740dc880b0226 0x1fcc05b881f002a) (w 0x63c44540b7804e 0x65a066ca5d121e 0x22143f98847045a 0x1c4c28f411390ae)) (q (w 0x155a09ac56d0286 0x1b541db83b506e6 0x224c212887d026a 0x20d209ac019110a) (w 0x22dc0cf81b78436 0x3fc0a881850d0e 0x9c28a85390bc2 0x1f7413d88570032))))) (q (q (q (q (w 0x3fe3f98143016e 0x222c0c785771069 0xb409a844301fe 0x1fcc05b87dd004e) (w 0x6f40c5887d10ae 0x78a07fc0b7043e 0x222c0c7887d0886 0x1fcc05b87dd10ae)) (q (w 0x9c07f880b002a 0x15b458a8112826b 0x5409a80a11126 0x3fc40580b70fba) (w 0xf4c1fe40a1805a 0x43c078803708b6 0xc4c4dc8595022a 0x334101818b14f6))) (q (q (w 0x224c20c83730c4e 0x644f083b50766 0x2fc02588710716 0x63c10b88850542) (w 0x2843ee80111116 0x215c0168027016e 0x6607f880b0fe6 0x23e44d58151013d)) (q (w 0x222c0c780190d9a 0x1f7407f880b0022 0x1fcc42b8027016e 0x2b040888ca88023) (w 0x62c43e802b144e 0x2fc24c82a10bfe 0x5ac00a40198022 0x64008802d051e)))) (q (q (q (w 0x5042c5811c804f 0x52c38b872b0d72 0x5640fb856d1732 0x30c2015c08f04d2) (w 0x12e2a280130932 0xb340d281a303b9 0x61c27f409f8596 0x1ab433a87070336)) (q (w 0x258404f82ff049a 0x12c20c84370862 0x110c41a802b1126 0x23c43e80130932) (w 0x1e4401187dd0246 0x4401688850efa 0x207c134888b02b2 0x6442387f3004e))) (q (q (w 0x1d64378401990e2 0xa9c00980f500f6 0x66008801910fa 0x20d400c814d0315) (w 0x6410c88348033 0x9e10b80c08033 0x9c28a82111069 0x62c008887d0a7e)) (q (w 0xe5426e40198032 0x4429f802d03fa 0x27424c818b0a2a 0x2be2013c01101b6) (w 0x4429f8027072a 0x15dc5bd40278316 0x224c013887d01b6 0x5424c80450316)))))) (q (q (q (q (q (w 0x202a015c0110032 0xb60158019046a 0x2b3c00b83870795 0xdcc4b688df036a) (w 0x207c05389210d3e 0xb6c44587f30286 0x49418e8048802f 0xf3c58684310122)) (q (w 0x248a022c21b00a2 0x9d40a1804506e6 0x202c42382db0932 0x62c41a8545043a) (w 0x151400b821d0046 0x12640158847005a 0x644058027002a 0x2392008c0110fe6))) (q (q (w 0x45a00bc4d101a6 0x86401e87dd1186 0x6609c83a71016 0x102423884eb04a1) (w 0x6c24283b510e2 0x193c031805d0fba 0x194432a84690c6a 0x4fc25f84c900c2)) (q (w 0x9e416d8bef0102 0x10943e1877d0f22 0x8e0fa856d163a 0x1b2c01180191121) (w 0x31241b98c9106ea 0x27441178197106a 0xe9c423856d10fa 0x292c39d899112ba)))) (q (q (q (w 0x1ce44a2874103e2 0x224c2f287430e0e 0x225200cc895110a 0x106c5474023922a) (w 0x332c3ee82850246 0xdcc42b87c30efa 0x9e26384c90986 0x9c4058571151d)) (q (w 0x32c26184c9098e 0x263444287c30efa 0x17943a286470e76 0x9446744027908e) (w 0xf7c5138105006a 0x18427f84030156 0x8f412f812313f2 0x1e4466582370fba))) (q (q (w 0x8641b987c30efa 0x219463984528057 0xb5416f82190056 0x182444881391016) (w 0x8c01389db17de 0x1c1c323883510fa 0x24a44ae8a4b0cea 0x1cec3a087430e8a)) (q (w 0x211c44a88850bca 0x224c00c88571326 0x179448c85c28033 0x14741b9835c8047) (w 0x2634448856d10fa 0x1df454740279126 0xae1d3844d0f86 0x13ac0f281d3165d))))) (q (q (q (q (w 0xf7c2b781910046 0xcbc3c8851d0056 0x276c0a281791496 0x1822011c7c30ada) (w 0x21c2015c2e30992 0x50c3f980270046 0xac4c6889513b6 0x224c2b6895d1016)) (q (w 0x1c1c3a0873b110a 0x8e00c8b6b0e86 0x15b428e83730761 0x67c047817a804f) (w 0xa2403087f3103e 0xcdc11e825f053a 0x21c441a82e70432 0x332c3ee802d8272))) (q (q (w 0x21f4365851d06e6 0x225401180270ada 0x19d439c88b7131a 0x2dac39d887d0e86) (w 0x372011c8930032 0x13fc016840309d6 0x32ac25f899b0c12 0x21c4365851d06e6)) (q (w 0x22dc4c6832f0f22 0x1d0c38386750e72 0x1cec4ae887d0886 0x22144e881d3084a) (w 0x22540118857045e 0x645b587411496 0x2a013c8930ada 0x262c0588087023e)))) (q (q (q (w 0x1843f9881f02fa 0x8f412f829d0512 0x1e441738219066e 0x1f7441a81390f86) (w 0x14744e28373165a 0x9c449856d0d96 0x1cec3a18675131a 0x8c42b888513a2)) (q (w 0x2dac3a08a4b112a 0x9e449856d0032 0x1b2c22b89c50361 0x1094013880b0056) (w 0x1f0c3be802310ae 0x15b444a832f110a 0x292c39d895d131a 0x224c00c8b6b0e82))) (q (q (w 0x114c1c788d28047 0x75c4ed81e70366 0x24a401188650196 0x15b45b5873b131a) (w 0x224c44287c30efa 0x6600c832f112a 0x2dba011c2171741 0x34c46d40278cb2)) (q (w 0x18c467e8834808b 0xa6426b84d10bf6 0x39c00080110316 0x146565818a8097) (w 0x4402585410026 0x12e00081b70002 0x940a780f31015 0x26cc10e88f30fba))))))) (q (q (q (q (q (q (w 0x12c2a381730026 0x4e00080110532 0x44d980c51069 0x32a441a404b81ce) (w 0x1c9c01281a1038e 0x15044d982ab040e 0x4008818b01ce 0x215c2128a1e810f)) (q (w 0x48c4ef81fb1016 0x150404388470c62 0x13444428011097e 0x12c44980e70ada) (w 0x32043c0010fba 0xc0c38486a91496 0x1d44035841f0846 0x4a450f826f0e9e))) (q (q (w 0x20d40e5880b17de 0x6bc0088791011e 0x1ae091826b0ada 0x3941b082a500fd) (w 0x1ac3b588711426 0x113440f8011108e 0x1ae44987dd110a 0x4c073848308f5)) (q (w 0x1cbc37689b0811f 0x196c34881f913a2 0x162c2c48a0109d6 0x24621288dd0716) (w 0x13ac2c581e5165d 0x27627b85bb0b86 0x24442b84991511 0xcbc155808f10e2)))) (q (q (q (w 0x1f74043888b00d6 0x5e425f87910172 0x6bc0088013103e 0x15b426888851366) (w 0x4025889301ce 0x24c023812a80d7 0x272010c54b0042 0x1e440108857084a)) (q (w 0x224c0088179097e 0x86423888b110a 0x215c4e9858719e9 0x81c0108871109e) (w 0x1cbc3a78bef108e 0x4c25f80b90e06 0x22144d981af0316 0x202c24e856d09a2))) (q (q (w 0x39c035819d02ca 0x402588930022 0x1c6c03b89b28027 0x4c384851d06e6) (w 0x224c0ce888b0ada 0x12c0c580e700d6 0x1da008c0010022 0xbec46f801386e6)) (q (w 0x179439d87411122 0x21940088895097e 0x222c62384d10002 0x400880190002) (w 0x2334013817e8043 0x9e2f2873b1252 0x188c3068b951869 0x2c0a023c6230d1e))))) (q (q (q (q (w 0x12e0c5887d0022 0x460088b030315 0x15ac2b681ff1125 0x9cc66287dc80d7) (w 0x97c2bc881f17f6 0x2822043c04b112a 0x1cec4c6851d06e6 0x22c402480870bce)) (q (w 0x2254268801700d6 0x110c44888350096 0x1dc0b7406b90fa 0x1d041bf83dd11be) (w 0x110c025820f180a 0x2634543851e80ef 0x1cec2b5834708ba 0x10c42f285d30bae))) (q (q (w 0xc3418581690092 0x42467e888b00ee 0x642a4820d19d6 0x20d4025889500d6) (w 0x62035c87d1122 0xdcc504863d1372 0x179c39d898d0a3a 0x202c64787dd050e)) (q (w 0x225403587f308ae 0x21f4379856b0096 0x3342035c8351122 0xdcc4dc801909a2) (w 0x8f428e802d00fa 0x4e44c688b70cea 0x276c39d87390e86 0x8643ee82870bde)))) (q (q (q (w 0x115c4058c8f05ce 0x20d4379856b0886 0x12c44a887d1122 0x1de14e8336805b) (w 0x229405680fd0161 0x182420e83ad044a 0x2f6c37a88bf0362 0x8a203ec27f1542)) (q (w 0xd5403082d5010e 0x125c154812d08d2 0x23e100830b09a2 0x33644dc80d1193d) (w 0x23c3ee807d1126 0x4e41b980771016 0x19d428f851d138a 0x26344ae89911496))) (q (q (w 0x1f0c39d87410e86 0x1134197877d0f22 0x12c44a86f30ad6 0xb43f9806b10ae) (w 0xc2c0d381cd09e2 0x224426888b10092 0x20d443e80170886 0x1ac04385e680d7)) (q (w 0x134400b88b10092 0x21f444888350886 0xb43f9804b112a 0x5c25d8018802f) (w 0x20d402584430de6 0x9a00bc87d1122 0xde40d98b97027e 0x3644ed817f03ae)))))) (q (q (q (q (q (w 0x1e443e1856b1372 0x9e02588950efa 0x143428f860517e5 0xb62f2873b131a) (w 0x5a421883450471 0x1ee46768045021a 0x3244016880b0432 0x6401387910f86)) (q (w 0x207c1758031065e 0x20d443e803319fa 0x114c030817f1122 0x22142f2873b1252) (w 0x32c432804b112a 0xf5c249402d802e 0x139c11180668063 0xc407b8b031116))) (q (q (w 0x237c025801910fa 0x17940bf874106e6 0x640658027005a 0xcbc0258895110a) (w 0x5c4328891106a 0x2c0c6298c46804f 0x3302016c51907ba 0x82018c87d09aa)) (q (w 0xc2c02484b50b4a 0x17141ee8cf5197e 0x8a43038bcc8043 0x24a44c8851d00d2) (w 0x2fec39d89d9131a 0x86c10c880b180a 0x21943c887c30042 0x26e42b58213002e)))) (q (q (q (w 0x224441a80270062 0x238c025889510fa 0x224443e8027005a 0x2edc27c4017906a) (w 0x9e1b485e08043 0x12a018c37f08c9 0x86c4e64033837e 0xf40a484da808b)) (q (w 0x9ba033c44500f6 0x3c32e406b84c2 0x2b7a003c0b9000e 0xd9c56b400f8996) (w 0x14542d185310bc2 0x16c0978b4480fb 0x177c03e40878a82 0x168c298805b004e))) (q (q (w 0x9e04385410a2a 0x1e2a02dc52910e9 0x1fa203ec7910002 0x21e00f8177003e) (w 0x2e541af81df06b1 0x1ec018408f8c46 0x2e5405140318bbe 0x8c40474091898a)) (q (w 0x24430680c700aa 0x204a02ac12d053e 0x207c04382710002 0x2e1a043c08704e2) (w 0x65443b408f8062 0x11a42ed802907da 0x23c515838308ca 0x1ec64780310476))))) (q (q (q (q (w 0xa6000829f0936 0x188c06d82e70359 0x8fa018c29f025a 0xb9c10c830f0d7e) (w 0x27bc030808f81b6 0xc400086c910b6 0x5c014801f053e 0x2e43284017810e)) (q (w 0xc605c88be8053 0x195a043c0b90ca9 0x1f432d40918172 0x2e432f40938172) (w 0x2e4452409d80fa 0x1f4002409f80fa 0x28603e8adc800b 0x28e03e80b9114d))) (q (q (w 0xb92053c0b90de9 0x121a056c07d0172 0x2e400540b78172 0x1f4006400b80fa) (w 0x2e45cb400d8172 0x2e403e8068817f 0x30603e892a80d3 0x31603e80b904a1)) (q (w 0x56a063c0b90c75 0x1f416340cb8172 0x2e433e40cd8172 0x2e403e872481b3) (w 0x39603e81e081bb 0x1f603e80b90409 0x1c205cc0b90361 0xd405940718b16)))) (q (q (q (w 0x2ce2208b16806b 0x582073c21903b1 0xcaa078c09d0d06 0x20a443e82cf034e) (w 0xb5406440f390ee 0x280c06d40c981e6 0x20f415586aa81e7 0x21e42b68bef0096)) (q (w 0xfc0f5881281eb 0x192441e82db0096 0x1b84351874f01ea 0x1bc229803f8dce) (w 0x1c7443c40f58a96 0x295c37188d90c92 0x3de03780f5109a 0xb6c2a38a3910f1))) (q (q (w 0x20f4370874f007e 0x3d44268a5701ee 0x13c43e403f80de 0xfc400838510f2) (w 0x12c013818a80df 0x4f40e480b681eb 0x2ff406588130266 0x4e4030806500da)) (q (w 0x1c6c28f8cd508a6 0x1dc438486e10dda 0x13a4275856d014a 0x2db416f80a080db) (w 0x1d3c27f80711472 0x13ac03687030e5e 0x1b62b681230ee2 0xc7c3768a3312dd)))))))) (q (q (q (q (q (w 0x27dc409870301b6 0x3d443a806d14fe 0x1aac027883d10f2 0x123443988670096) (w 0x21342a58981093e 0xfc40082a500de 0x1b63888866807f 0x15b46218a4f1099)) (q (w 0xcc439803f0faa 0x2de105887880df 0x1864025406f80de 0x28e4079887881ef) (w 0xddc22886e10e9e 0x1f540378a99109a 0x3fe16d804b007e 0x20f40258cb50315))) (q (q (w 0x1b443c40ff81fe 0x1345378a0d10ea 0x2a6442680ff1002 0x1f54019887300de) (w 0x278c4c1403f807e 0x13643c804b0ada 0x219c43a849510e6 0x255402185fd14de)) (q (w 0x216c1d2884d054a 0x15d40d04043807e 0x5b406681ef131a 0x17c43ea80250246) (w 0x20f41528771093a 0x2134025856d0c3a 0x10c01f885b074a 0x28e416f8030804b)))) (q (q (q (w 0x7d44c6895d138a 0x15b4091816d019a 0x86403c81ba80db 0xbc11f8b41088a) (w 0x1f54020807b0326 0x1f401285ff00da 0x237427588770b0e 0x187441e856d1402)) (q (w 0xa943b8838b0096 0x213443984250086 0x9601f885b074a 0x18c4013c02710ed) (w 0x21d4021802f865e 0x12a012c879004a 0x94036c83d0c3a 0x82c01988670086))) (q (q (w 0xb5467c40258086 0x25f451c88290272 0x1c0c380870912ba 0x138c07c823e80df) (w 0x1ec64e819307ee 0x3b43ea8041165a 0x12c30e883d00de 0x4c44ad887910e6)) (q (w 0x10c01280990882 0x216c15283a5109a 0x29442714025807e 0x10622084831846) (w 0x46c090803100f9 0x15b406689c50d1a 0x21344788a888087 0xfb44e4406f8bc6))))) (q (q (q (w 0x308c02080350702 0x10c43b858710ce 0x21cc2b6877113a6 0xd643c804b037e) (w 0x141818167013d 0x1f544098063157a 0x1bc2a688f304be 0xdcc01a884d11e2)) (q (w 0x25f428e8071027e 0x1c6c52586470ae2 0x1d544ae87090d3a 0xb6c5f7874f0ea2) (w 0x6fc30e8873107a 0x216c2f187710096 0x15b40128801007e 0xbc43a400590f2))) (q (q (w 0x1603684f1000a 0x14017c03310e5 0xce15781e8800b 0x21f2002c0f70009) (w 0x21da01ac00501e6 0x2aac43a82ff16ee 0x12c38186a900ae 0x21cc41e881301da)) (q (w 0x219c24a82ab0532 0x200457a85f90bf6 0x21e417787d5004a 0x1412c884d006a) (w 0x20c03f10b6 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2089179),(2,1157562008062992476),(3,23576857594774246886965257),(4,1396146674501689375),(5,342296114151784466),(6,33618507613225018087701479954114147099096174018588),(7,22817710157),(8,2040027),(9,13208927223096604942405),(10,17047691476),(11,7416460412427028340857),(12,139654621692128),(13,145138219417609),(14,145140366901257),(15,905329640121639065),(16,871611341558262914637089013792),(17,869298094457921700),(18,1121516166130770012),(19,1148554809681068201),(20,1747438439814627332),(21,1711427238538682397),(22,1062978719776989371),(23,16711893088),(24,1769956437951479812),(25,1121523864859648153),(26,1121528812997517404),(27,13691617436),(29,1661872247864344584),(30,7859128224800700661913),(31,1121516165324832853),(32,1121523865195192412),(34,869297544769233062),(35,140203504967873),(36,13825851550),(37,2081017),(38,633900564601804708145187709001),(39,1148554810351853737),(40,1745074),(41,140754602647735),(42,5192928275964910388528224274899097),(43,15532622428658716827673),(44,1873559574641508400),(45,1612415125066465350),(47,1950072933779144723),(51,8301994199407677218969),(52,382843905034723349),(53,2398355982999265476630),(55,9187460450536461246536),(56,13577312604388663500847),(57,10182836931263069331474),(58,10182981046451145187346),(59,869297544567791780),(62,1765473183786131486),(63,7969961830873554124952),(64,544971292798263316),(65,136903627808965),(67,1783467236833591300),(68,102765631471777042886525013),(70,1787975236655317061),(71,9408708773487171666068),(72,1805985234970443780),(73,213860246470686),(74,9408708772937214582953),(75,129206911983799),(77,981902378725998615),(78,217708537167902),(79,215509513912350),(80,279803768318201326599764410372),(81,2877899259775260180484),(83,29017651143492963263545348),(84,120960574849172),(86,508963386433118249),(89,990910129816936596),(90,1531347033238708244),(91,141303956062320),(92,61146779985810572598560814346715496452),(93,15237474523479364001817),(94,140195249258550),(95,22971952030667556666966020),(96,8518891839115999011793877181210628),(97,990910679572709462),(98,279798025736176287515788148740),(99,188186230592479744849797677060),(100,65893467643398711292035164),(101,59485244978699422901577367967076859908),(106,25234964698),(107,981890834189705397),(108,188182603630526434778720468996),(109,186),(110,499955638966009886),(111,96717496956335008839499805),(114,14500744182780236283908),(115,124259109658805),(116,1058443779370057877),(117,11073953905),(119,1531343734301229076),(120,23576045938032805247467550),(121,140754603155697),(122,16711999657),(128,8892402627248079364297),(131,1085496718316200105),(133,631422266081186361973753061528),(140,58491711542886981463817855311657820185),(147,1531343733495922773),(153,12618554831201859461190),(155,195720317820963),(163,10773132750418941878306),(169,14499375053308271304738),(170,8671010170416655884454),(171,544982287914344473),(175,11437445232199427612719),(177,10847144907794660253730),(179,13578415989046484197455),(180,132507192090782),(184,1040451923600588958),(186,4868256207162478308274349630881952),(192,140203773485214),(193,3473529),(196,1148521271623344298),(197,234),(198,1657386792661819437),(204,9408956499507109429438),(206,1121523315103834265),(212,1966192),(213,140203236221103),(223,17114800353),(224,140202833617079),(225,15772377242),(231,1914091971288031279),(235,544994935049986108),(237,1121523314298626201),(246,1148520721666203687),(252,11215908654132681343016),(261,141303956250842),(266,229258174365781),(289,3121273),(300,1153058408100339881),(330,1080994768224952517),(363,96725429056287803458363437),(375,1153058408100077721),(381,229254349103172),(405,1148547110347849886),(411,869297544769216676),(421,1148550411902787771),(445,1459212463857270853),(455,544997683829055541),(463,129206911983797),(499,13577312605487772573765),(500,23891517517),(525,13135522968099845677088),(528,103366958043226976517808153),(531,12396644407632502292552),(555,66527701671977),(696,195720653479981),(698,23892107377),(758,206716306726967),(791,576945347238037414245242708116),(803,3547457),(804,136905372475561),(807,3252489),(817,3186983),(818,72846082535912671397879968),(819,3219749),(820,3252501),(824,3449113),(826,3514649),(827,3219805),(828,14647093112288856678418),(831,3350823),(849,3547445),(859,96717644530287597978984473),(864,206716306726937),(866,3219781),(868,123159933780061),(869,8121098276),(873,77077913186861234443927705),(879,13577312604387119996969),(880,3449173),(884,89464679908407982143356936),(886,3449175),(888,7859159753297432559769),(899,3514721),(900,3449189),(902,229255758389321),(903,28254445676),(910,195720653742153),(913,3187055),(941,8120729636),(945,140754602696887),(956,7121298996998348021926),(971,12986944727638753157151),(977,4464621033075992174633),(980,88255385108873683681992741),(984,119860593279134),(1055,12986944724889504055327),(1068,140754602647711),(1101,7859141737249454194841),(1115,3383607),(1123,140203705983135),(1125,11437445230550160171049),(1128,129208120131762),(1130,186923151433801),(1132,3481957),(1135,3481959),(1153,1540287703718486089),(1154,1612476689999913039),(1172,3416405),(1185,11437526295343385714710),(1186,3383639),(1187,123709488275606),(1189,1148524020402397338),(1192,995401083450245292),(1193,1481740908562669641),(1194,1153058408234655928),(1198,3416445),(1206,3481897),(1209,544996034964029478),(1214,23891681316),(1217,34156213174254881401921609),(1219,3449209),(1222,3416421),(1224,3416373),(1235,1148521271623344282),(1243,10330469444392132485142),(1245,71939757254703061325463722),(1255,5030565002197725974164590453653668),(1256,13577312604388260913200),(1257,13577312605488510935113),(1260,66527701696548),(1261,8121057316),(1267,96718234826095758131191840),(1268,13577312605488510672937),(1271,544986138151419924),(1273,66526292525078),(1277,1612349146650828835),(1287,96718234970215893875105817),(1290,140754602672239),(1292,1396220891603853350),(1297,140754603040999),(1302,41210611658986027296301700240565780628),(1303,9408956502256828285120),(1308,208914793332796),(1316,99136086636484344456749124),(1317,3481969),(1325,202317723713616),(1330,1121517267924459668),(1334,1603401327533981781),(1335,1153058409979224233),(1336,869295345343127705),(1340,8523251547150365376681),(1342,1612428867082706982),(1346,71939757254720105903128732),(1357,1396146674501820463),(1368,11806208975238511108128),(1374,96717644530288698296016921),(1377,981884784526155799),(1381,15772328114),(1392,186923486978125),(1402,1153058409375523029),(1410,12986944724889437282336),(1411,119860995301469),(1417,1017928978064244807),(1425,96717644530288697490612249),(1426,10920972421984172711944),(1430,968391031027835033),(1442,140203505017022),(1452,231454445838377),(1462,208913383825453),(1467,1153061708111863998),(1476,911217564834510601242796285999),(1481,544996034964021289),(1501,11806208974138999431207),(1502,11363464596172608692259),(1506,140203705983159),(1509,140203504820414),(1517,66524212011053),(1523,84628017358724685541613588),(1527,1711427238203236405),(1528,1148547113099509926),(1539,129206911951029),(1544,11437274093764252966950),(1546,8043739782374401204373),(1553,1121517267924459716),(1558,1153058409979240617),(1572,8121098308),(1573,1387144423116546068),(1588,846777347407683748),(1594,815249400095285269),(1597,8302025742199402438809),(1607,959372836052836505),(1626,140204444573889),(1633,11438129874450543730726),(1643,11476992165),(1658,130857656082605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1846902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0xbbc241808300fd 0x13602688668087 0x21d401a80250086 0x96442680410a82) (w 0xbc01f885b000a 0x20f413b8c4a800b 0x12c38a861d0d46 0x18405b856d0a3a)) (q (w 0x12fc6118a6506e6 0x10840034025800a 0x19c43768571015e 0x162452d40358e12) (w 0xcfc0fa80c50142 0xc0c01a86bd0e5e 0x204c04d806b0602 0x48c43380a50ee2))) (q (q (w 0x2f1201ac2db04ee 0x1bc4c180db0b0e 0x13242b680350532 0x12c30e883d098e) (w 0x219c002820b10f2 0x21d2012c02f004a 0x21f2012c02501ea 0x20fc0624027804e)) (q (w 0x1c0c3978b0513a2 0x48c02b84250ada 0x1874027883d10f2 0x1dc426384c910fa) (w 0x21d4409802f000a 0x2004152806f004e 0x20c6114027804a 0x12fc0138867006b)))) (q (q (q (w 0x85c0284027800a 0x960128801004e 0x106c5828007015d 0x1ae433683010606) (w 0x2ec035870b0dfe 0x1324433809b0246 0x192457a883d098e 0xbc05280050a8e)) (q (w 0x9940128259109a 0x9e07a88751026 0x26dc05784eb000d 0xfa458284fd13ce) (w 0x1bfc35c866d0ae2 0x29456180bb0e16 0x48c212881304ca 0x47c28d80b8807f))) (q (q (w 0x1061328be70456 0xdcc02080610151 0x19b436683e91492 0xfc385872b0d32) (w 0x109401a88670176 0x1dc4409802710f2 0xbc00284bf02f2 0x96442680f510ea)) (q (w 0x36a013c801004a 0x15b44c14035863e 0x219c0258035142a 0xa64616895510f2) (w 0x964426802f004e 0x9e07a8875004a 0xa9453789550099 0x213407a8875004e))))) (q (q (q (q (w 0x96017802504b2 0x308c43384eb1205 0x14744e88373018a 0x1c1438486ed1496) (w 0x9e2b687710e06 0x46c00d864f0139 0xe2c27e8953076a 0xa546114035884a)) (q (w 0x274400d803a807f 0x13ac04980c50c96 0xfc433838b006a 0x62c2c58589004e) (w 0x12fc0bc87710b0e 0x1bc212819d10ea 0x131c30e883d055e 0xbbc2b680050992))) (q (q (w 0x1f54019854710f2 0x1c3c611401b804a 0x260c4e988670e5e 0x1425f856d0036) (w 0x67443a82af00de 0x1f54019854710f2 0x6e017804b004a 0x1436481bf0029)) (q (w 0x186407940058036 0xd2c06d401590fa 0x3ba00dc87d10ee 0x864153823b00c2) (w 0x2d6428f88010272 0x15b400287e90e12 0x1b2406d801510f2 0x204a012c87d037e)))) (q (q (q (w 0x21d466b80c10312 0x86415381db046e 0x2fbc304880105aa 0x143f487710e9e) (w 0x15b443e81bf10e6 0x36c41e801510f2 0x9c3708024804f 0x9643e81bf0d92)) (q (w 0x27441bb82fb0e59 0x94426402f8ada 0x21cc42d86c9005e 0x20f40fb887d037e) (w 0x5443c80050fd2 0x864153889a804b 0x2d6428f88010272 0x15b400287e90e12))) (q (q (w 0x9406d801510f2 0x204c6038800805f 0x62c19f826904ea 0x9c27a8607004a) (w 0x21cc0fb89d1109a 0x6fc017872f0dbe 0x5443c856d10fa 0x1af400287e9107a)) (q (w 0xe7c0c54025805e 0x1af45ac880101b6 0x21e400287e90ada 0x31d42294027802a) (w 0x9c42d86c90c12 0x147c40081390432 0x1c243708b5912ba 0x143f486bd0d76)))))) (q (q (q (q (q (w 0x21e42b6887d037e 0x8f2013c0db002a 0xb341658cd701d2 0x200416a82ff0432) (w 0x9c50786b71646 0x7dc06d80250faa 0x21cc00287e9107a 0x62c00a81bf10f2)) (q (w 0x62c43e8cb510fa 0x56306887c800b 0x1cec43e8215011d 0x21ec42d86c90bca) (w 0x15b44ec4025800a 0x6343d440278286 0x174124402f8a56 0x21c02e86788067))) (q (q (w 0x22dc16b8943157a 0x8a43a286470e72 0xd6136873b1322 0xc241ac862b02e9) (w 0xee096828d05ce 0xfe43e8b4510ed 0x37a020c58910ea 0x164c00a404385be)) (q (w 0x5643e88770c3e 0x22dc18180090675 0x1363a286470e72 0x27c2dd840100b5) (w 0x109a027c52500fa 0x170c04986d70e3a 0xc40c681f50b12 0x1dc4583804d009e)))) (q (q (q (w 0x263442d84cd0996 0x1d04525807111be 0x1443d85e70e76 0x1dc401840518ada) (w 0x222c000887480af 0x1ae00280d480c7 0x29e40a88a7d00c5 0x86418f828b04aa)) (q (w 0x20f400b8a6c80db 0x9cc13688010faa 0x2634002887b04ce 0x3c05f406f8482) (w 0x87c00b87d502ae 0x213449482410ee2 0x21ec2f3873b0e1a 0x1c641e81b3000a))) (q (q (w 0x2004112860713dd 0x1c6002887b00e2 0x18403cc60708a5 0xb5409c828d047e) (w 0x21ec2f2873b1252 0x1cc03c407f800a 0x24433580d90006 0x163a039c00f0366)) (q (w 0x1ba42028b2502b2 0x7403989e90dbe 0xa401887230c9a 0x5c037883d05be) (w 0x2134007807f1026 0x24a43868a4b12da 0x15b42f2873b0e82 0x6cc002887b0ee2))))) (q (q (q (q (w 0x21f2007c0a5043e 0xf9c063401d8382 0x41427d406f8b7a 0x324067805f01fa) (w 0xfa404980e501f6 0x31c2dc86910d26 0x17e4c6845703f2 0xf7c039c08d010d)) (q (w 0x1bc02f85c313a2 0x237c0e7870702ce 0x1d043a187451496 0x88411285e70e76) (w 0x115c17082e30ee2 0x1443d8873071e 0x21f441e8829061e 0x17e002887b13b6))) (q (q (w 0xde422980e1017d 0x1be3b8885b0d92 0x30545c98587118d 0x1dc4a5823d0fd2) (w 0x20f401188130432 0x20a4011c00510f6 0x4e40d9892900de 0x20042f286cb0e76)) (q (w 0x1443d82d500be 0xfa427f405f90fa 0x204a003c0a1000e 0x3ec0458c15134e) (w 0x48c05880ab000e 0x97c030807b0faa 0x8643b88237047a 0xa140058118800f)))) (q (q (q (w 0x1f54032864d013e 0xde400784530062 0x1c42d86c90e3a 0x73c33a870702ce) (w 0x26344948a4b11be 0x179439d87410e86 0x1443d82d50ee2 0xb7416f887d10e6)) (q (w 0x17c16d88011052 0x1443d89db0272 0x216c03389ce800f 0x86419782d5001e) (w 0x2e09c80051052 0x91c0fb813702c5 0x24181867f067a 0x2e242c780dd0e52))) (q (q (w 0x1cec4c6826d0ada 0x1ce445b87411496 0x262f687450c8e 0x21ea007c137048d) (w 0x1014004c0050012 0x292c2b689e90dbe 0x1443d85ed0e82 0x198c0b18cc280bf)) (q (w 0x19610f81470cf6 0x13c417f863316ed 0x38c1f480a7006a 0xb6c0408bef00d2) (w 0x147c28e80651002 0x2634136832f0b6e 0x1ce445b873b12ba 0xe42c3805f10ea))))))) (q (q (q (q (q (q (w 0x7d43b8887d10ee 0x15b400484050b86 0x21ec2f687411496 0xbfc0204039800a) (w 0x15b40048039001e 0x22dc39d898d04da 0x1443d85ed0e72 0x3c17f803e8013)) (q (w 0x22dc39d898d04da 0x1443d85ed0e72 0x21f42d180648073 0x2634136851f10ee) (w 0x17c39c88b70e76 0x16f401c81f3031a 0x17b43a08a4b0012 0x1443d856d10ea))) (q (q (w 0x38c05080a68073 0x2045f7804d00d2 0xe41ef880105b6 0x296c0f9851f0a3a) (w 0x15b4004818d0b7a 0x25744c6877104da 0x17b43a08a4b0e76 0x32004c00510f6)) (q (w 0x9b42b8808101c6 0x1ce445b873b131a 0x292c2b688df02ce 0x133a006c5ed0e82) (w 0x113419f804309ea 0x3401780510b72 0x13402786670cee 0x237c525826d0c0e)))) (q (q (q (w 0x1d040e787450c8e 0x2428e83df0a3e 0x21ec2f6873b131a 0x27a017c56d000a) (w 0x36401888cb0606 0x28e45b68bef05be 0x9b43b883df005e 0x73c39c88b712ba)) (q (w 0x292c46f81670a3a 0x2634004851f0e82 0x21ec2b685ed0e76 0xb7c06c402f800a) (w 0xe62b68a3917de 0x134027800d02a5 0x257413680390c0e 0x1d040e788df1496))) (q (q (w 0x17b439d898d0a3e 0x22c049400d8ada 0x2c124867b0faa 0x1c1988801028e) (w 0x341f48a3917de 0xbc36f85c303ea 0x257413682410ee2 0x14740e78739116e)) (q (w 0x1d0452588df02ce 0x1cec4c680090a3e 0x1443d856d0bda 0x3c63488128017) (w 0x1cec39c898d116e 0x21ec19a83310bce 0x4e416a856d000a 0x1aa006c13b0fd2))))) (q (q (q (q (w 0x342e1872f130e 0xcd402c400d8ada 0x3428f89d9131a 0x362b6800510f6) (w 0x21ec00682431471 0x4fc4ec400d800a 0x1f52007c56d04f2 0x1d0422286c118f6)) (q (w 0x131c46c885b10e6 0x3425f83e90996 0x1443d800f1002 0x140c1887a801b) (w 0x21cc4a3809a805f 0x32c02884c9007a 0x91c04281030662 0x2f14409826d0496))) (q (q (w 0x1ce445b88290432 0x59c43e877100d6 0x2004001813911be 0x147c09e8137001e) (w 0x1fa42e1800d11b2 0x292c2dd85870dbe 0x15b4002887b005e 0xc41ef85c28007)) (q (w 0xdea006c2df0662 0xfa4001844d0752 0x1b140068a3900a2 0x4f4123830300fa) (w 0x27ec296895d116e 0x1cec39c851d0a3e 0x236452588df02ba 0xbc004800b0bce)))) (q (q (q (w 0x21ec13687710ada 0x29c41954003800a 0x21f4184821b012a 0x1fa413c883d1052) (w 0x1f54133881304fa 0x21dc002887b04fe 0x3600e88128017 0xcda005c00b1001)) (q (w 0x1443d800f81d6 0x76414800b04be 0x18cc13680531025 0x21ec2db801d107a) (w 0xc643e8829000a 0x1f5401cc31f0da5 0x21ec13682851026 0xfe10c825f000a))) (q (q (w 0x2f400f82730fa9 0x21ec43c803f107a 0x20a443e8031000a 0x3c41e40318016) (w 0x97c002887b050a 0x323c414400f8016 0x42c43e403f8016 0x21f201fc00b007e)) (q (w 0x25441c5852d03da 0xdcc596846710ce 0x11140e281390eb6 0x1f5403d86f1007a) (w 0x21d401f883d050a 0x1d0446f8877020e 0xc4426825f0bca 0x2c10b800510f6)))))) (q (q (q (q (q (w 0x2c2ba803c8063 0x1f540078828807b 0x179439d898d007a 0x21ec10b803110f2) (w 0x36a007c00b000a 0xc641e87d5191e 0x3c409826d04e6 0x3e002800b10f6)) (q (w 0xb9c187862106ad 0x21e4106882910fa 0xf6005825f0ada 0x276c17d81b300dd) (w 0x87c41e803d03ae 0x1cec49486c90016 0x3c42d887b0bca 0x22201ec873000a))) (q (q (w 0x75c4ed82d50272 0xfe2f2873b1252 0x15b443c803910f9 0x1f544148217007e) (w 0xf413682851026 0x216c364800b04be 0x1443d8873001e 0x20f400f87d4801f)) (q (w 0x1443d826d04e6 0xe61738828803f 0xa0c41e80310049 0x21ec00787e9050e) (w 0x3e005825f000a 0x1f5441e803b1025 0x1fa4143828304e2 0x21e2012c00510f6)))) (q (q (q (w 0x213433283771892 0x21f2018c12d05ce 0x17943a088df00da 0x3c012800510f6) (w 0xc441e403b8016 0xec409826d003e 0x3c012800510f6 0x3441e401f8016)) (q (w 0x7c3ea828504e6 0x36c007800510f6 0x125c02a8066801b 0x9cc13887d50fd2) (w 0x1443d87631026 0x85c033401f8c3e 0xa143f488130faa 0x1443d828304da))) (q (q (w 0x20f400f887c804b 0x3c006885b004a 0x15b443c401f8016 0x9400e883c8063) (w 0x2c007800d10b6 0x21da005c01f10f2 0x26ea006c87d008e 0x5443c400f8a32)) (q (w 0x3441e88130006 0x2f142d188768007 0xc43e801d9052 0x3ec09b80f0803f) (w 0x161c0c087a312e6 0x21f40b38829178a 0x236452588df039e 0x904005856d005e))))) (q (q (q (q (w 0x21d443c800d107a 0x5443b800510f6 0x21da001c003003e 0x9c3f4400d9596) (w 0x35c3bc825f1002 0x21e4184821b008a 0x36a00ac00510f6 0x86406d401f81ae)) (q (w 0x9643b844511a2 0xc5c0a881550091 0x204c5a283191432 0x7c2f48739116e) (w 0x1454002887b0016 0xd24317402790ee 0x2d1451184a7145a 0x4cc0428017053e))) (q (q (w 0x2fc4299838713e6 0xe428a8739128a 0x18443388770b46 0x216c0018027016a) (w 0x17a439d8929004a 0x7c002887b0016 0x54450c8b44802f 0x22dc4098877002e)) (q (w 0x2c00f85e90e72 0x5e43e800510f6 0x15b44be807103ad 0x1443d800310e6) (w 0x8c42d40258016 0x25f4012887d0272 0x2634409832f05ce 0x2c00f85e90e76)))) (q (q (q (w 0x5c43a800510f6 0x1e003851c802f 0x6c43c80171051 0x5c0568800802f) (w 0x161c5e2887c8037 0x21ec00589731026 0x7e3f4801b000a 0x6c40985b70029)) (q (w 0x5600f81510fd2 0xc439856d0055 0x15c4039851c8037 0x182426380b9084a) (w 0x21cc3b882270ada 0x292c4c8898d065e 0x5e400d844d0e82 0x179c39d895d002a))) (q (q (w 0x1443d800b0006 0x1a00ac0171002 0xc2f3873b131a 0x1814005800510f6) (w 0xe3c42d4007802a 0x20040018873000e 0x1e002887b002e 0x1c43c834b10ed)) (q (w 0x2d12003c82910fa 0x21d4414887d061e 0x662003c877000e 0x74409803505fe) (w 0x15941b78562802b 0x5e43b8829034e 0x14001819910f9 0x28a00dc877000e)))))))) (q (q (q (q (q (w 0x304401983ff177a 0x204c3d8811b1536 0xc7c1918ab10672 0x1dc400b801b05fe) (w 0x1ce445b887d1052 0x264411487450c8e 0x1cec4ae8bef0ad6 0x21ec00188730bd2)) (q (w 0x20f416d800b000a 0x164c0184017800e 0x25745f7887d10ee 0x1443d85e90e76) (w 0x6e003883d0016 0x5a00fcbc51025 0x2f6c01440178036 0x2c002887b0ee2))) (q (q (w 0x21cc00b84c70992 0x2f6c43d401b8006 0x7a011c00b000a 0x1d45dd805d0496) (w 0x20a408d81230126 0x191c39c88b710fa 0x1cec4c882290e8a 0x2c002887b0bd2)) (q (w 0x130c003883d05b6 0x8c04386690036 0x21cc00b84c70992 0x204a011c7710006) (w 0x744049804d012e 0x6c011833f1562 0x1d1432382db1052 0x2c003883d0bd2)))) (q (q (q (w 0x5c364800510f6 0x16f200dc8770006 0x60443c80fb018a 0x1dc400d85870b26) (w 0x1d04525887d10ee 0x2c003883d0bd2 0x131c264800510f6 0x5c301800310e6)) (q (w 0x213424080c28037 0x241402d88670712 0x1ce44a2874111be 0x1cec4c8822900c2) (w 0x2c002887b0bd2 0x12fc003883d05b6 0x6c00180170d92 0x2cc3ea402390ea))) (q (q (w 0x101420584fd0246 0x21d4482802310ce 0x1ce44a2874111be 0x8a403087430e0e) (w 0x21cc2f4873b1322 0xb6c005800510f6 0x1b2425f8007107a 0x5400d8003002e)) (q (w 0x5c26184c9098e 0x20f43b882db0bd2 0x21ec0018873000e 0x21f443b800b000a) (w 0x20040738828802b 0x5e43b8515002a 0x20a400dc3230331 0x21f4003800310ee))))) (q (q (q (q (w 0x4040934023800a 0x2443c40258a2a 0x20a40d58049004a 0x1b2443b85a30a4a) (w 0x216c2f6873b1252 0x1c41e8003002e 0x21ec43e801d1026 0x49a004c023000a)) (q (w 0x1124042847d072e 0x2f2c40982ff0492 0x21f443b8829178a 0x1ce445b873b1252) (w 0x2c002887b0bd2 0x840908056802f 0x24a446a8b6d15c2 0x1d0c383873b12ba))) (q (q (w 0x2c002887b0bd2 0x1c41e800310e6 0x57c04986d7013e 0x22dc2db800910ea) (w 0x1d0c38387970e72 0x2c002887b0bd2 0x1c41e800310e6 0xffc00b8867003e)) (q (w 0x3a004c87d1052 0x21f443b81a70642 0x20a400a88010432 0x2c00480488017) (w 0x200410c800c8013 0x2442d8829002a 0x140018007145e 0x2b2c364400990fa)))) (q (q (q (w 0x200410c88770006 0x22005c829002a 0x1400180070036 0x2c414887d10ee) (w 0x60431988588013 0xc00380090b26 0x20a443e8877000a 0x1602588948007)) (q (w 0x1472003c0110005 0x1d044c688df0026 0xfe458940098e76 0x2446f80370a52) (w 0x112c1ee85190e82 0x33d454240098ad6 0x169c0b8400b8a32 0x2428e806306e6))) (q (w 0x6a400c802d0ada 0x2634005858702d2 0x1425a85e50e76 0x34c06883dd0896) (w 0x1c00088350386 0x18b0006 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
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
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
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
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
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
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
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
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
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
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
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
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3106 := (m.upC 60 0 [61, 62, 56] (by decide))
  have Z3110 := (m.upC 60 0 [61, 56, 52] (by decide))
  have Z3111 := (m.upC 60 0 [61, 56, 44] (by decide))
  have Z3112 := (m.upC 60 0 [61, 56, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3168 := (m.upC 61 0 [60, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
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
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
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
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h44 h50 h52 h58 h59 h61 h62 h64 h81 h97 h111 h114 h122 h123 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := posOk (f:=f) (i:=97) ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mpr h97)
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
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
  have u63 := (R u62 (R u61 (R u57 Z3106 57) 61) 62)
  have u53 := (R u62 (R u61 (R u57 Z3110 57) 61) 62)
  have u45 := (R u62 (R u61 (R u57 Z3111 57) 61) 62)
  have u29 := (R u62 (R u61 (R u57 Z3112 57) 61) 62)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),(R Z4054 u45 45),(R u1 Z6 1),(R u1 Z6 1)⟩,Z1194,(R u7 Z1965 7),(R Z3103 u123 123)⟩,⟨⟨(R (R Z469 u66 66) u73 73),(R Z4142 u53 53),(R (R Z469 u66 66) u73 73),(R (R Z469 u66 66) u73 73)⟩,Z1392,Z2251,Z3498⟩,⟨(R u7 Z695 7),Z1539,Z2472,Z3759⟩,⟨(R Z973 u52 52),(R u97 Z1724 97),(R (R Z2801 u114 114) u126 126),Z3943⟩⟩,⟨⟨⟨Z187,(R Z4077 u29 29),Z187,Z187⟩,Z1280,Z2022,Z3299⟩,⟨(R (R Z524 u67 67) u73 73),Z1414,Z2267,Z3569⟩,⟨Z755,Z1575,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3792⟩,⟨Z1003,(R u97 Z1786 97),Z2841,Z3989⟩⟩,⟨⟨⟨(R u71 Z303 71),Z4096,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1322,(R u121 Z2093 121),Z3333⟩,⟨Z570,Z1465,Z2340,Z3619⟩,⟨(R u50 Z858 50),Z1615,Z2682,Z3862⟩,⟨(R u70 Z1097 70),Z1839,(R (R Z2884 u52 52) u64 64),Z4010⟩⟩,⟨⟨⟨Z421,Z4119,Z421,Z421⟩,Z1376,Z2165,Z3386⟩,⟨(R u6 Z650 6),(R u62 Z1499 62),(R Z2378 u126 126),Z3710⟩,⟨Z919,(R u97 (R u65 Z1670 65) 97),(R Z2747 u125 125),Z3905⟩,⟨(R u71 Z1148 71),(R u6 Z1920 6),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4033⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4059,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1202,(R u7 Z1977 7),(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨Z478,Z4154,Z478,Z478⟩,Z1402,Z2255,Z3509⟩,⟨(R u71 Z714 71),Z1561,Z2479,Z3763⟩,⟨(R Z977 u52 52),Z1752,Z2812,Z3959⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R (R Z4081 u29 29) u45 45),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R (R Z1292 u25 25) u58 58),Z2034,Z3309⟩,⟨Z533,Z1418,Z2271,Z3575⟩,⟨Z775,Z1581,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3825⟩,⟨(R (R Z1051 u69 69) u81 81),Z1800,Z2846,Z3994⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),Z4102,(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R (R Z1345 u25 25) u59 59),(R u121 (R u97 Z2104 97) 121),Z3341⟩,⟨Z577,Z1475,(R u62 Z2345 62),Z3641⟩,⟨Z882,Z1623,Z2692,Z3868⟩,⟨(R u70 Z1103 70),Z1848,Z2893,Z4016⟩⟩,⟨⟨⟨Z431,Z4124,Z431,Z431⟩,Z1380,(R Z2169 u122 122),Z3415⟩,⟨(R u70 Z664 70),Z1509,Z2387,Z3716⟩,⟨Z929,(R u97 (R u65 Z1681 65) 97),(R Z2752 u125 125),Z3913⟩,⟨(R u71 Z1155 71),(R u6 Z1925 6),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z4039 u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4065,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1212,(R u71 Z1997 71),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨Z490,(R (R Z4161 u53 53) u63 63),Z490,Z490⟩,Z1406,Z2259,Z3545⟩,⟨(R u71 Z726 71),Z1565,(R Z2485 u111 111),Z3780⟩,⟨Z990,(R u97 Z1773 97),Z2833,(R Z3977 u63 63)⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4086 u29 29),(R u70 Z277 70),(R u70 Z277 70)⟩,Z1301,Z2043,(R Z3314 u126 126)⟩,⟨(R Z553 u44 44),Z1422,Z2309,Z3602⟩,⟨Z787,Z1589,(R Z2641 u123 123),Z3829⟩,⟨(R u6 Z1069 6),(R Z1821 u44 44),Z2855,(R Z3998 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4107,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1356,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3372⟩,⟨Z616,(R Z1479 u125 125),Z2356,Z3654⟩,⟨Z898,Z1629,(R Z2696 u114 114),Z3877⟩,⟨(R u7 Z1118 7),Z1880,Z2907,Z4020⟩⟩,⟨⟨⟨Z440,(R Z4131 u63 63),Z440,Z440⟩,Z1384,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3434⟩,⟨(R u70 Z673 70),Z1518,Z2435,Z3724⟩,⟨(R (R Z945 u67 67) u81 81),(R u97 Z1687 97),(R u50 Z2766 50),(R Z3921 u45 45)⟩,⟨Z1168,(R u70 Z1944 70),Z3095,Z4044⟩⟩⟩,⟨⟨⟨⟨Z161,(R Z4072 u53 53),Z161,Z161⟩,(R u121 Z1249 121),Z2011,Z3295⟩,⟨Z510,Z1410,Z2263,Z3563⟩,⟨Z746,Z1570,(R u121 (R u97 Z2531 97) 121),Z3786⟩,⟨Z999,Z1778,Z2837,Z3984⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4091,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1318 u122 122),Z2051,Z3319⟩,⟨Z560,Z1427,(R (R Z2326 u111 111) u125 125),Z3614⟩,⟨Z845,(R Z1609 u64 64),Z2678,Z3858⟩,⟨(R u70 Z1089 70),Z1828,Z2869,Z4004⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4113,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R Z1372 u123 123),Z2154,Z3380⟩,⟨Z633,Z1493,Z2362,Z3690⟩,⟨Z907,Z1636,Z2730,Z3895⟩,⟨(R u7 Z1130 7),(R u97 Z1889 97),Z2911,(R Z4027 u53 53)⟩⟩,⟨⟨⟨Z460,(R Z4136 u45 45),Z460,Z460⟩,Z1388,(R (R Z2219 u111 111) u123 123),Z3472⟩,⟨(R u70 Z679 70),(R Z1531 u126 126),(R (R Z2458 u44 44) u64 64),Z3752⟩,⟨Z951,(R u50 Z1710 50),(R u62 (R u50 Z2771 50) 62),Z3931⟩,⟨Z1184,(R u70 Z1950 70),(R (R Z3099 u122 122) u123 123),Z4050⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z4055,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1196,(R u7 Z1967 7),(R u62 (R u61 Z3166 61) 62)⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z4143,(R (R Z472 u66 66) u73 73),(R (R Z472 u66 66) u73 73)⟩,Z1393,Z2252,Z3501⟩,⟨(R u7 Z703 7),Z1540,Z2473,Z3760⟩,⟨(R Z974 u52 52),Z1730,(R (R Z2804 u114 114) u126 126),(R Z3951 u29 29)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),(R Z4078 u29 29),(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1283,Z2025,Z3300⟩,⟨(R (R Z526 u67 67) u73 73),Z1415,Z2268,Z3570⟩,⟨Z758,Z1576,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3818⟩,⟨Z1032,Z1789,Z2843,Z3990⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z4097 u53 53),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1330,(R u121 Z2096 121),Z3335⟩,⟨Z574,Z1466,(R u62 Z2341 62),Z3620⟩,⟨(R u50 Z860 50),Z1616,Z2683,Z3863⟩,⟨(R u70 Z1099 70),Z1842,(R (R Z2885 u52 52) u64 64),(R Z4013 u63 63)⟩⟩,⟨⟨⟨Z424,Z4120,Z424,Z424⟩,Z1377,(R Z2166 u122 122),Z3388⟩,⟨(R u6 Z651 6),(R u62 Z1500 62),(R Z2379 u126 126),Z3712⟩,⟨Z921,(R u97 (R u65 Z1673 65) 97),(R Z2748 u125 125),Z3907⟩,⟨(R u71 Z1150 71),(R u6 Z1921 6),Z3052,(R Z4034 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4062 u63 63),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1204,(R u7 Z1978 7),Z3246⟩,⟨⟨Z480,(R Z4157 u63 63),Z480,Z480⟩,Z1403,Z2256,Z3510⟩,⟨(R u71 Z717 71),Z1562,(R Z2482 u111 111),Z3775⟩,⟨Z978,Z1754,Z2813,(R Z3961 u45 45)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R Z4082 u29 29),(R u70 Z271 70),(R u70 Z271 70)⟩,(R (R Z1293 u25 25) u58 58),Z2038,Z3310⟩,⟨(R Z550 u44 44),Z1419,Z2273,Z3577⟩,⟨Z777,Z1585,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3826⟩,⟨(R (R Z1053 u69 69) u81 81),Z1803,Z2847,Z3995⟩⟩,⟨⟨⟨Z315,Z4103,Z315,Z315⟩,(R (R Z1346 u25 25) u59 59),(R u121 (R u97 Z2107 97) 121),Z3351⟩,⟨Z578,(R Z1476 u125 125),(R u62 Z2346 62),Z3645⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),Z1626,Z2693,Z3874⟩,⟨Z1105,Z1849,Z2896,Z4017⟩⟩,⟨⟨⟨Z433,Z4126,Z433,Z433⟩,Z1381,Z2170,Z3417⟩,⟨(R u70 Z667 70),Z1510,Z2389,Z3718⟩,⟨Z931,(R u97 (R u65 Z1682 65) 97),Z2753,Z3915⟩,⟨(R u71 Z1156 71),(R u70 Z1935 70),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z4040⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4068 u45 45),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1213,(R u71 Z2000 71),(R (R Z3261 u111 111) u125 125)⟩,⟨⟨Z493,(R Z4164 u63 63),Z493,Z493⟩,Z1407,Z2260,Z3546⟩,⟨(R u71 Z729 71),Z1566,(R Z2486 u111 111),Z3782⟩,⟨Z993,(R u97 Z1774 97),Z2834,Z3979⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4087 u29 29),(R u70 Z278 70),(R u70 Z278 70)⟩,Z1303,Z2045,(R Z3316 u126 126)⟩,⟨Z554,Z1423,Z2311,Z3609⟩,⟨Z789,Z1595,(R Z2642 u123 123),Z3830⟩,⟨(R u6 Z1074 6),(R (R Z1823 u44 44) u52 52),Z2857,Z3999⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z4108 u53 53),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1365,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3373⟩,⟨Z622,(R Z1480 u125 125),Z2357,Z3656⟩,⟨Z900,Z1633,(R Z2697 u114 114),Z3878⟩,⟨(R u7 Z1120 7),Z1881,Z2908,Z4022⟩⟩,⟨⟨⟨Z442,(R Z4132 u45 45),Z442,Z442⟩,Z1385,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3436⟩,⟨(R u70 Z674 70),Z1519,Z2444,Z3743⟩,⟨(R (R Z947 u67 67) u81 81),Z1693,(R u62 Z2767 62),Z3923⟩,⟨Z1172,(R u70 Z1946 70),Z3096,(R Z4047 u63 63)⟩⟩⟩,⟨⟨⟨⟨Z162,Z4073,Z162,Z162⟩,(R u121 Z1255 121),Z2016,Z3296⟩,⟨Z519,Z1411,Z2264,Z3564⟩,⟨Z749,Z1571,(R u50 Z2560 50),Z3787⟩,⟨Z1000,Z1780,Z2838,Z3986⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4092,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R Z1319 u122 122),Z2054,Z3320⟩,⟨Z563,Z1455,(R Z2327 u125 125),Z3615⟩,⟨(R u50 Z849 50),(R Z1610 u64 64),Z2679,Z3859⟩,⟨(R u70 Z1091 70),Z1831,(R (R Z2880 u52 52) u64 64),(R Z4005 u53 53)⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4114 u45 45),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R Z1373 u123 123),Z2156,Z3382⟩,⟨(R u6 Z644 6),(R u62 Z1494 62),Z2366,Z3696⟩,⟨Z911,Z1637,Z2736,Z3899⟩,⟨(R u71 Z1139 71),Z1892,(R u121 Z2942 121),Z4028⟩⟩,⟨⟨⟨Z463,(R Z4137 u45 45),Z463,Z463⟩,Z1389,(R Z2220 u123 123),Z3488⟩,⟨Z686,(R Z1532 u126 126),(R Z2459 u64 64),Z3756⟩,⟨Z954,(R Z1715 u33 33),Z2782,Z3933⟩,⟨Z1186,(R u70 Z1951 70),(R (R Z3100 u122 122) u123 123),Z4051⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4057,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1198,(R u7 Z1968 7),(R u62 (R u61 Z3167 61) 62)⟩,⟨⟨Z474,(R Z4146 u63 63),Z474,Z474⟩,Z1394,Z2253,Z3506⟩,⟨(R u7 Z704 7),(R (R Z1558 u29 29) u63 63),Z2474,Z3761⟩,⟨(R Z975 u52 52),(R (R Z1745 u66 66) u114 114),(R (R Z2805 u114 114) u126 126),Z3953⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z4079 u29 29),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1286,Z2028,Z3307⟩,⟨Z527,Z1416,Z2269,Z3572⟩,⟨Z760,Z1578,Z2594,Z3820⟩,⟨Z1039,(R Z1797 u67 67),Z2844,Z3991⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4099,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1339,(R u121 (R u97 Z2098 97) 121),Z3337⟩,⟨Z575,Z1468,Z2342,Z3633⟩,⟨(R u50 Z863 50),Z1618,Z2690,Z3864⟩,⟨(R u70 Z1100 70),Z1846,Z2890,(R Z4014 u63 63)⟩⟩,⟨⟨⟨Z425,(R Z4122 u63 63),Z425,Z425⟩,Z1378,(R Z2167 u122 122),Z3390⟩,⟨(R u6 Z653 6),(R Z1502 u29 29),(R Z2380 u126 126),Z3713⟩,⟨Z923,(R u97 (R u65 Z1676 65) 97),(R Z2750 u125 125),Z3909⟩,⟨(R u71 Z1152 71),(R u6 Z1923 6),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4036⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z4063 u29 29),(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1207,(R u71 Z1988 71),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨Z481,(R Z4158 u53 53),Z481,Z481⟩,Z1404,Z2257,Z3512⟩,⟨(R u71 Z720 71),Z1563,(R Z2483 u111 111),Z3776⟩,⟨Z986,Z1763,(R (R Z2830 u53 53) u63 63),Z3963⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4084 u29 29),(R u70 Z272 70),(R u70 Z272 70)⟩,(R Z1295 u58 58),Z2040,(R Z3311 u126 126)⟩,⟨(R Z551 u44 44),Z1420,Z2274,Z3578⟩,⟨Z784,Z1586,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3827⟩,⟨(R (R Z1056 u69 69) u81 81),Z1812,Z2849,Z3996⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),(R Z4104 u45 45),(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R Z1347 u59 59),Z2117,Z3352⟩,⟨Z579,(R Z1477 u125 125),(R u62 Z2348 62),Z3652⟩,⟨(R (R (R Z895 u66 66) u81 81) u114 114),Z1627,(R Z2694 u114 114),Z3875⟩,⟨Z1110,Z1850,Z2902,(R Z4018 u29 29)⟩⟩,⟨⟨⟨Z434,(R Z4127 u53 53),Z434,Z434⟩,Z1382,Z2188,Z3432⟩,⟨(R u70 Z668 70),Z1512,(R (R Z2406 u45 45) u63 63),Z3719⟩,⟨Z933,(R u97 (R u65 Z1684 65) 97),(R u62 (R u50 Z2764 50) 62),Z3917⟩,⟨Z1158,(R u70 Z1940 70),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z4042⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4069,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1214,(R u71 Z2003 71),(R (R Z3262 u111 111) u123 123)⟩,⟨⟨Z506,(R Z4166 u63 63),Z506,Z506⟩,Z1408,Z2261,Z3550⟩,⟨(R Z735 u111 111),Z1567,(R u121 Z2525 121),Z3783⟩,⟨Z994,(R u97 Z1775 97),Z2835,Z3980⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z4089 u29 29) u63 63),(R u70 Z279 70),(R u70 Z279 70)⟩,Z1312,Z2048,Z3317⟩,⟨Z556,Z1424,(R (R Z2323 u111 111) u125 125),Z3610⟩,⟨Z791,Z1598,(R Z2644 u123 123),Z3831⟩,⟨(R u6 Z1077 6),(R (R Z1824 u44 44) u52 52),Z2858,Z4000⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4109,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R Z1370 u123 123),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3375⟩,⟨(R (R Z627 u69 69) u73 73),Z1481,Z2359,Z3658⟩,⟨Z902,Z1634,(R Z2699 u114 114),Z3879⟩,⟨(R u7 Z1127 7),(R u97 Z1883 97),Z2909,(R Z4023 u45 45)⟩⟩,⟨⟨⟨Z443,(R Z4134 u45 45),Z443,Z443⟩,Z1386,(R (R Z2195 u44 44) u59 59),Z3437⟩,⟨(R u70 Z676 70),(R Z1529 u126 126),Z2450,Z3746⟩,⟨(R (R Z948 u67 67) u81 81),(R u50 Z1705 50),(R u62 Z2768 62),Z3927⟩,⟨Z1178,(R u70 Z1947 70),Z3097,Z4048⟩⟩⟩,⟨⟨⟨⟨Z163,Z4074,Z163,Z163⟩,(R (R Z1263 u73 73) u81 81),Z2017,Z3297⟩,⟨(R (R Z521 u67 67) u73 73),Z1412,Z2265,Z3566⟩,⟨Z751,Z1572,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3789⟩,⟨Z1001,(R u97 Z1783 97),Z2839,(R Z3987 u29 29)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4093 u45 45),(R u71 Z301 71),(R u71 Z301 71)⟩,(R Z1320 u122 122),Z2059,Z3328⟩,⟨Z566,Z1457,(R (R Z2328 u111 111) u125 125),Z3616⟩,⟨(R u50 Z852 50),(R Z1612 u64 64),Z2680,Z3860⟩,⟨(R u70 Z1093 70),Z1834,(R (R Z2881 u52 52) u64 64),(R Z4006 u53 53)⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4117,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1374 u123 123),Z2161,Z3384⟩,⟨(R u6 Z647 6),(R u62 Z1496 62),Z2368,Z3707⟩,⟨Z913,Z1638,Z2739,Z3900⟩,⟨(R u71 Z1142 71),(R u97 Z1895 97),(R u121 Z2943 121),(R Z4031 u63 63)⟩⟩,⟨⟨⟨Z466,(R (R Z4139 u45 45) u63 63),Z466,Z466⟩,Z1390,(R (R Z2222 u111 111) u123 123),Z3489⟩,⟨(R u7 Z691 7),(R Z1533 u126 126),(R (R Z2460 u44 44) u64 64),Z3757⟩,⟨Z963,(R u97 Z1720 97),Z2783,(R Z3937 u63 63)⟩,⟨Z1191,Z1952,(R (R Z3101 u122 122) u123 123),Z4052⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4058 u53 53),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1200,(R u7 Z1976 7),(R u62 (R u61 Z3168 61) 62)⟩,⟨⟨Z477,(R Z4153 u53 53),Z477,Z477⟩,Z1395,Z2254,Z3508⟩,⟨(R u7 Z706 7),(R (R Z1560 u29 29) u63 63),Z2477,Z3762⟩,⟨(R Z976 u52 52),Z1746,Z2806,Z3955⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4080 u29 29),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,(R (R Z1291 u25 25) u58 58),Z2033,Z3308⟩,⟨Z532,Z1417,Z2270,Z3574⟩,⟨Z771,Z1579,Z2613,Z3823⟩,⟨Z1045,Z1799,Z2845,Z3992⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4101 u63 63),(R u71 Z313 71),(R u71 Z313 71)⟩,(R (R Z1344 u25 25) u59 59),(R u121 Z2102 121),Z3339⟩,⟨Z576,Z1471,(R u62 Z2343 62),Z3635⟩,⟨Z866,Z1620,Z2691,Z3866⟩,⟨(R u70 Z1102 70),Z1847,Z2891,Z4015⟩⟩,⟨⟨⟨Z428,(R Z4123 u45 45),Z428,Z428⟩,Z1379,(R Z2168 u122 122),Z3410⟩,⟨(R u70 Z661 70),Z1508,(R Z2381 u126 126),Z3715⟩,⟨Z924,(R u97 (R u65 Z1679 65) 97),(R Z2751 u125 125),(R Z3911 u29 29)⟩,⟨(R u71 Z1153 71),(R u6 Z1924 6),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z4038⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4064,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1210,(R u71 Z1994 71),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z484,(R Z4159 u53 53),Z484,Z484⟩,Z1405,Z2258,Z3514⟩,⟨(R u71 Z723 71),Z1564,(R Z2484 u111 111),Z3778⟩,⟨Z987,(R Z1768 u33 33),(R (R Z2832 u53 53) u63 63),(R Z3969 u53 53)⟩⟩,⟨⟨⟨(R u70 Z273 70),(R (R Z4085 u29 29) u53 53),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1298,Z2042,(R Z3312 u126 126)⟩,⟨(R Z552 u44 44),Z1421,Z2275,Z3579⟩,⟨Z786,Z1587,Z2621,Z3828⟩,⟨Z1057,(R (R Z1820 u44 44) u52 52),Z2850,(R Z3997 u45 45)⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4105,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1350,Z2135,Z3353⟩,⟨Z580,(R Z1478 u125 125),(R Z2351 u45 45),Z3653⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),Z1628,(R Z2695 u114 114),Z3876⟩,⟨(R u7 Z1116 7),Z1851,Z2906,Z4019⟩⟩,⟨⟨⟨Z437,Z4128,Z437,Z437⟩,Z1383,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3433⟩,⟨(R u70 Z670 70),Z1513,(R (R Z2408 u45 45) u63 63),Z3721⟩,⟨Z942,(R u97 (R u65 Z1685 65) 97),(R u50 Z2765 50),Z3919⟩,⟨Z1163,(R u70 Z1941 70),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R Z4043 u53 53)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4071,Z141,Z141⟩,(R u121 Z1246 121),(R Z2005 u111 111),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨Z507,Z1409,Z2262,Z3551⟩,⟨Z739,Z1569,(R u121 (R u97 Z2528 97) 121),Z3784⟩,⟨Z998,Z1777,Z2836,Z3982⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z4090,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R Z1317 u122 122),Z2049,Z3318⟩,⟨Z557,Z1426,(R (R Z2325 u111 111) u125 125),Z3613⟩,⟨(R u1 Z795 1),Z1601,(R Z2646 u123 123),Z3854⟩,⟨(R u70 Z1086 70),(R (R Z1825 u44 44) u52 52),Z2859,Z4003⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4112 u63 63),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R Z1371 u123 123),(R (R Z2143 u44 44) u58 58),Z3376⟩,⟨(R (R Z628 u69 69) u73 73),Z1492,Z2360,Z3689⟩,⟨Z903,Z1635,Z2729,Z3881⟩,⟨(R u7 Z1129 7),Z1886,Z2910,Z4026⟩⟩,⟨⟨⟨Z459,(R (R Z4135 u45 45) u53 53),Z459,Z459⟩,Z1387,(R (R Z2217 u111 111) u123 123),Z3439⟩,⟨(R u70 Z677 70),(R Z1530 u126 126),(R (R Z2456 u44 44) u64 64),Z3750⟩,⟨(R (R Z950 u67 67) u81 81),(R u50 Z1707 50),(R u62 (R u50 Z2770 50) 62),(R Z3929 u53 53)⟩,⟨Z1181,(R u70 Z1949 70),Z3098,(R Z4049 u29 29)⟩⟩⟩,⟨⟨⟨⟨Z164,(R Z4076 u63 63),Z164,Z164⟩,Z1269,Z2019,Z3298⟩,⟨(R (R Z522 u67 67) u73 73),Z1413,Z2266,Z3568⟩,⟨Z752,Z1573,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3791⟩,⟨Z1002,(R u97 Z1784 97),Z2840,(R Z3988 u29 29)⟩⟩,⟨⟨⟨(R u71 Z302 71),Z4094,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1321 u122 122),Z2061,Z3331⟩,⟨Z567,Z1460,Z2329,Z3617⟩,⟨(R u50 Z854 50),(R Z1613 u64 64),Z2681,Z3861⟩,⟨(R u70 Z1095 70),Z1837,(R Z2883 u64 64),Z4008⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),(R Z4118 u53 53),(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1375,(R Z2164 u122 122),Z3385⟩,⟨(R u6 Z648 6),(R u62 Z1497 62),(R Z2376 u126 126),Z3708⟩,⟨Z916,Z1639,Z2742,Z3903⟩,⟨(R u71 Z1144 71),(R u6 Z1918 6),(R u121 Z2944 121),Z4032⟩⟩,⟨⟨⟨(R (R Z468 u66 66) u73 73),Z4141,(R (R Z468 u66 66) u73 73),(R (R Z468 u66 66) u73 73)⟩,Z1391,Z2250,Z3491⟩,⟨(R u7 Z694 7),Z1534,(R (R Z2461 u44 44) u64 64),Z3758⟩,⟨Z972,(R u97 Z1721 97),(R (R Z2800 u114 114) u126 126),Z3940⟩,⟨Z1193,Z1958,(R (R Z3102 u122 122) u123 123),Z4053⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
