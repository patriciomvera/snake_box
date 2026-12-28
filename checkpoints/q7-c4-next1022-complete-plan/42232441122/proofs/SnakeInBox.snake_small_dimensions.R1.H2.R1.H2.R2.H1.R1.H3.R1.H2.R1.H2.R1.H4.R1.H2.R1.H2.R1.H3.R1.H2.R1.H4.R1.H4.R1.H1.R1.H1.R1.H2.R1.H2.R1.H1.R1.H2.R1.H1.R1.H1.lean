import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1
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
private def s1799776 : Store4 := (node (node (node (node (node (lf 9518817198302440767492) (lf 105015777091751) (lf 53332555767837) (lf 3252619)) (node (lf 1234000593027235859) (lf 140200686117051) (lf 132506789404841) (lf 10201735192)) (node (lf 10537361557) (lf 1477224663142137864) (lf 25233924152) (lf 14631305306)) (node (lf 8486285992611741450374) (lf 1744981) (lf 3211569) (lf 8486285992611741450374))) (node (node (lf 1122437) (lf 66524279119913) (lf 140202833862815) (lf 1105925)) (node (lf 46731190542357) (lf 5033730115) (lf 15772442827) (lf 16107315312)) (node (lf 53328528793625) (lf 120410416439491) (lf 2089087) (lf 123159530176596)) (node (lf 102266259726498) (lf 188022797295638) (lf 3293509) (lf 102266259726498))) (node (node (lf 110512261243017) (lf 136901614280857) (lf 1013431976446263456) (lf 14630821978)) (node (lf 47830836371475) (lf 5704851525) (lf 61030076833871) (lf 131952670539816)) (node (lf 2751766563) (lf 5436465223) (lf 3449251) (lf 131956831289446)) (node (lf 16040583343) (lf 119311441764505) (lf 3490133) (lf 16040583343))) (node (node (lf 1433735) (lf 105015911276699) (lf 196819964190758) (lf 12482723847)) (node (lf 119307817394327) (lf 118210990497987) (lf 9372026984762365821102) (lf 128655075131446)) (node (lf 56628003282983) (lf 53331750395977) (lf 3326223) (lf 56628003282983)) (node (lf 6863008549520194945170) (lf 9150593986187843240136) (lf 3457381) (lf 6863008549520194945170)))) (node (node (node (lf 1204359) (lf 855785096552530070) (lf 69825498701915) (lf 3449251)) (node (lf 14161191059) (lf 140200551866551) (lf 136905372803273) (lf 12483436602)) (node (lf 2214846487) (lf 8560262142083443769540) (lf 136904835801273) (lf 16107700336)) (node (lf 10920724715757726105608) (lf 186922681532436) (lf 3473717) (lf 10920724715757726105608))) (node (node (lf 1105927) (lf 101717107974313) (lf 140202699579599) (lf 1089553)) (node (lf 117110136283283) (lf 14161584323) (lf 1925325) (lf 100065759117336)) (node (lf 7084274890716363292816) (lf 5167996997) (lf 17114710206) (lf 136353669906516)) (node (lf 3288719399) (lf 122610110881991) (lf 3375433) (lf 3288719399))) (node (node (lf 9887797121271134814212) (lf 136901614182553) (lf 15504007363) (lf 15704563818)) (node (lf 100615985504407) (lf 117111747322053) (lf 140203907735787) (lf 117659824472116)) (node (lf 3020234789) (lf 14027448523) (lf 3383707) (lf 136355146301546)) (node (lf 11215841098488869093392) (lf 119311441666201) (lf 3424599) (lf 11215841098488869093392))) (node (node (lf 1695919) (lf 12953542837) (lf 128108608643271) (lf 13422878792)) (node (lf 7969714099905612644488) (lf 127007486173379) (lf 202317723713584) (lf 116560715481146)) (node (lf 56628540203047) (lf 8265082710607389065360) (lf 3277089) (lf 56628540203047)) (node (lf 1387139475112755220) (lf 9150593986187843141784) (lf 3408231) (lf 1387139475112755220)))) (node (node (node (lf 1597587) (lf 1515577) (lf 53332690001951) (lf 3187075)) (node (lf 14161240211) (lf 140200551833759) (lf 1117024664621465800) (lf 14228267092)) (node (lf 14966595743) (lf 8560262142083443769480) (lf 136904768684216) (lf 117661166649416)) (node (lf 8560081976655523119240) (lf 118761551708356) (lf 3408183) (lf 8560081976655523119240))) (node (node (lf 581639) (lf 106115288719513) (lf 9371950412022486253726) (lf 12080685108)) (node (lf 7822122132367603810436) (lf 15235342531) (lf 62129856929895) (lf 98967321215016)) (node (lf 1306066984232058915) (lf 12249052440094493458500) (lf 3162371) (lf 136353804124246)) (node (lf 7449468967) (lf 999917878962176198) (lf 3490121) (lf 7449468967))) (node (node (lf 1679493) (lf 9150449853405433495704) (lf 1053968771877191842) (lf 1187847)) (node (lf 7895918115861830975622) (lf 47833655337027) (lf 140203773485287) (lf 131953475846196)) (node (lf 99517145063587) (lf 16040714443) (lf 3195149) (lf 99517145063587)) (node (lf 12550840499) (lf 123709622493337) (lf 3244381) (lf 12550840499))) (node (node (lf 270353) (lf 1532061) (lf 131407143297191) (lf 14630838362)) (node (lf 120407060603027) (lf 8486466157489772093574) (lf 16175194289) (lf 126456320278586)) (node (lf 127004935774371) (lf 14295916739) (lf 3309861) (lf 127004935774371)) (node (lf 12148170901) (lf 122060489244874) (lf 3391851) (lf 12148170901)))) (node (node (node (lf 73733) (lf 31339772715033) (lf 140202833862875) (lf 3416479)) (node (lf 46730922074131) (lf 12953575609) (lf 1925227) (lf 15033573472)) (node (lf 12819095703) (lf 12175328519692063694914) (lf 876635) (lf 128656283091016)) (node (lf 10994520702001000833058) (lf 118761551593620) (lf 3350935) (lf 10994520702001000833058))) (node (node (lf 1630343) (lf 106115288703145) (lf 1585320401457348688) (lf 1572997)) (node (lf 30238247673875) (lf 4899512387) (lf 69826572574823) (lf 119858042454056)) (node (lf 12013854883) (lf 14027432133) (lf 3227907) (lf 126458870415456)) (node (lf 12819226795) (lf 999917328870719638) (lf 3457357) (lf 12819226795))) (node (node (lf 1302673) (lf 12819325107) (lf 23891312676) (lf 11275395112)) (node (lf 10330428896601853558792) (lf 56630687883331) (lf 140203773485231) (lf 12886392886)) (node (lf 1368103) (lf 8781650092566125297862) (lf 3211535) (lf 1368103)) (node (lf 12282388643) (lf 136904298930377) (lf 3514795) (lf 12282388643))) (node (node (lf 1319057) (lf 105565599989916) (lf 1071984270166769830) (lf 15704580202)) (node (lf 837756402579759250) (lf 40136939708425) (lf 1728691) (lf 139650460008506)) (node (lf 127005338427555) (lf 14430134419) (lf 3408169) (lf 127005338427555)) (node (lf 1396149973103861798) (lf 999919527894007962) (lf 3408241) (lf 1396149973103861798))))) (node (node (node (node (lf 1204357) (lf 105015642841255) (lf 12839366271999406669852) (lf 3375481)) (node (lf 10134659219) (lf 140200686117047) (lf 136904835915977) (lf 11275477032)) (node (lf 1286299) (lf 128106595147973) (lf 25233924152) (lf 15033958496)) (node (lf 8486322024707295297670) (lf 51132995510293) (lf 3326257) (lf 8486322024707295297670))) (node (node (lf 1220741) (lf 66524279119897) (lf 140202699612375) (lf 1089543)) (node (lf 46732801155093) (lf 1450199766641705027) (lf 129207851638955) (lf 16644186232)) (node (lf 53328528777241) (lf 129207314768067) (lf 1720444884026638398) (lf 126458065109076)) (node (lf 128654538793122) (lf 188022327394326) (lf 3342661) (lf 128654538793122))) (node (node (lf 6198790635083801870468) (lf 106115288604825) (lf 123709957996704) (lf 15033475168)) (node (lf 47832446984211) (lf 5704884293) (lf 61030076833839) (lf 102266661453876)) (node (lf 29140078338083) (lf 5302214727) (lf 3482023) (lf 136354877866086)) (node (lf 8781505959783715651750) (lf 123709622509769) (lf 3539285) (lf 8781505959783715651750))) (node (node (lf 1695879) (lf 105015911211163) (lf 1612349146650951718) (lf 12483354682)) (node (lf 119307280490633) (lf 127007083520195) (lf 1974385) (lf 131953610063926)) (node (lf 56628540153895) (lf 62127843418185) (lf 3522835) (lf 56628540153895)) (node (lf 1482805) (lf 8265118743802991411352) (lf 3506533) (lf 1482805)))) (node (node (node (lf 1335431) (lf 828762948696850582) (lf 53332690034719) (lf 3473785)) (node (lf 10403111059) (lf 140200551866543) (lf 136905372803241) (lf 1572881)) (node (lf 4228128799) (lf 7969930299079227113608) (lf 16712007896) (lf 16644571256)) (node (lf 128104447402149) (lf 1531274456545656852) (lf 3506485) (lf 128104447402149))) (node (node (lf 73735) (lf 101717107974297) (lf 140202699579551) (lf 1187973)) (node (lf 117108525703317) (lf 15235326147) (lf 1974477) (lf 12886147096)) (node (lf 8264866511433774596240) (lf 5436448837) (lf 17114579134) (lf 123159664394326)) (node (lf 4228259887) (lf 122610110881943) (lf 3408201) (lf 4228259887))) (node (node (lf 1286289) (lf 7084382990303170461848) (lf 15504007331) (lf 16107217008)) (node (lf 118209782161559) (lf 918844288368394372) (lf 140203907735783) (lf 123157382692916)) (node (lf 3557105701) (lf 16040730831) (lf 3178761) (lf 139653681234026)) (node (lf 1080961229026295952) (lf 136903762043033) (lf 3473751) (lf 1080961229026295952))) (node (node (lf 927837191354318982) (lf 1581243) (lf 131407277777095) (lf 14228185172)) (node (lf 7969822190145161576584) (lf 127008023044291) (lf 1657386792661942320) (lf 117660227125306)) (node (lf 88858040197222780681601030) (lf 8855446076609906966672) (lf 3391779) (lf 88858040197222780681601030)) (node (lf 169328347742228) (lf 1794139) (lf 3424615) (lf 169328347742228)))) (node (node (node (lf 1597603) (lf 31339772813353) (lf 69825364451415) (lf 3195259)) (node (lf 7748434236364146507923) (lf 7084410014100092207262) (lf 1117024664621465768) (lf 14362484822)) (node (lf 10671579287) (lf 8560262142083443753096) (lf 1040491) (lf 119860189937736)) (node (lf 8560118005452542083208) (lf 118761551708308) (lf 3473719) (lf 8560118005452542083208))) (node (node (lf 1122439) (lf 136902151184567) (lf 1843297) (lf 12214902838)) (node (lf 7822230220957683957892) (lf 14161633475) (lf 69826572574827) (lf 102265856147496)) (node (lf 11208532131) (lf 14027432139) (lf 3187075) (lf 126458467762266)) (node (lf 12819243183) (lf 999917878962176150) (lf 3162443) (lf 12819243183))) (node (node (lf 1679517) (lf 9150449853405299277976) (lf 2916420) (lf 1105937)) (node (lf 7896026205551422750854) (lf 47834058006599) (lf 131407411994831) (lf 136351522422836)) (node (lf 92370051022980) (lf 14966972615) (lf 3244301) (lf 92370051022980)) (node (lf 12148170915) (lf 136903762026697) (lf 3318163) (lf 12148170915))) (node (node (lf 401425) (lf 1581237) (lf 1071984270166999238) (lf 15033171975)) (node (lf 120409073885339) (lf 8486466157489704943750) (lf 1085498367650955440) (lf 128655343566906)) (node (lf 127005338443943) (lf 14295916691) (lf 3162407) (lf 127005338443943)) (node (lf 12416622741) (lf 122060489244826) (lf 3285391) (lf 12416622741)))) (node (node (node (lf 172037) (lf 66524279136297) (lf 123710025195679) (lf 3359103)) (node (lf 46731190509587) (lf 12953526433) (lf 1630363545428901930) (lf 15436226662)) (node (lf 14966579351) (lf 120410416455883) (lf 876603) (lf 131954818023496)) (node (lf 102816082649251) (lf 1761367) (lf 3547567) (lf 102816082649251))) (node (node (lf 1122313) (lf 136902151184565) (lf 1585320401457348640) (lf 13422862408)) (node (lf 47830433718291) (lf 46734412128323) (lf 62129856897103) (lf 123156577386536)) (node (lf 15235080355) (lf 1712333) (lf 3318163) (lf 128657893703776)) (node (lf 16040452267) (lf 123709622509781) (lf 3391829) (lf 16040452267))) (node (node (lf 1433745) (lf 12819325083) (lf 23891312676) (lf 12080021511)) (node (lf 10330428900450345598984) (lf 56630687948871) (lf 140203773452495) (lf 109963377180726)) (node (lf 30239321546787) (lf 1712209) (lf 3244303) (lf 30239321546787)) (node (lf 12282388627) (lf 123709622395033) (lf 3375461) (lf 12282388627))) (node (node (lf 1450129) (lf 1564735) (lf 1071983720075411622) (lf 16107233392)) (node (lf 1286173) (lf 1477224663142154308) (lf 15168323762) (lf 13423345736)) (node (lf 127005875298467) (lf 14698569923) (lf 3457321) (lf 127005875298467)) (node (lf 1396149973103861782) (lf 53332555817045) (lf 3441009) (lf 1396149973103861782))))) (node (node (node (node (lf 1335429) (lf 105015642742935) (lf 1826911) (lf 3408249)) (node (lf 10403094675) (lf 140200686117039) (lf 136904835915945) (lf 12080783412)) (node (lf 1286293) (lf 128107668906183) (lf 25233924152) (lf 15436611686)) (node (lf 1384489) (lf 186923151433796) (lf 3375413) (lf 1384489))) (node (node (lf 1351813) (lf 66524279021593) (lf 140202699612367) (lf 1106053)) (node (lf 46732801187861) (lf 13356277955) (lf 1071985919098699946) (lf 17046839422)) (node (lf 10625473221738958618640) (lf 981897982156300482) (lf 140203773386943) (lf 128657088397396)) (node (lf 3288703013) (lf 1540282755446259734) (lf 3162439) (lf 3288703013))) (node (node (lf 7379382255801213173892) (lf 136902151184553) (lf 123709555343520) (lf 15436128358)) (node (lf 47832447049751) (lf 97926090784102505085681668) (lf 69826438291503) (lf 12886376500)) (node (lf 3020202019) (lf 6375989319) (lf 3514795) (lf 139653412798566)) (node (lf 1450033) (lf 136904298930391) (lf 3359063) (lf 1450033))) (node (node (lf 1433759) (lf 102816351084699) (lf 196819494158374) (lf 1572871)) (node (lf 119309428007061) (lf 127007486189767) (lf 62129856716849) (lf 12886425658)) (node (lf 56628003266595) (lf 62128917192781) (lf 3424537) (lf 56628003266595)) (node (lf 169328549208100) (lf 9150593986187843240088) (lf 3539301) (lf 169328549208100)))) (node (node (node (lf 1597575) (lf 855785096552431766) (lf 53332690001999) (lf 3506553)) (node (lf 14161207443) (lf 140200551866527) (lf 132506789159081) (lf 1573009)) (node (lf 4228112407) (lf 8560226109437932765320) (lf 16712007864) (lf 17047224446)) (node (lf 128105521160359) (lf 119311307530437) (lf 3522869) (lf 128105521160359))) (node (node (lf 188423) (lf 136901614297269) (lf 8265145767599913156766) (lf 10201636888)) (node (lf 117110136316053) (lf 13624729795) (lf 16108044492) (lf 109961363914776)) (node (lf 8265006124671624773776) (lf 6241787981) (lf 140203706269886) (lf 128657222615126)) (node (lf 7449485359) (lf 122609976631495) (lf 3424585) (lf 7449485359))) (node (node (lf 1679505) (lf 9150449853405433594024) (lf 15772442819) (lf 16644087928)) (node (lf 118209782145171) (lf 954875284410613892) (lf 140203907735759) (lf 126455917625396)) (node (lf 3557138469) (lf 13893198023) (lf 3211529) (lf 136355548954736)) (node (lf 1080969475564880016) (lf 123709622493385) (lf 3490135) (lf 1080969475564880016))) (node (node (lf 1187857) (lf 12550840477) (lf 131407277777063) (lf 14362001415)) (node (lf 7969822190145161560200) (lf 7896134315035445444742) (lf 202317723467824) (lf 119859250413626)) (node (lf 88859811084653856798556166) (lf 14430150867) (lf 3178789) (lf 88859811084653856798556166)) (node (lf 1387139475112755220) (lf 122610245066955) (lf 3457383) (lf 1387139475112755220)))) (node (node (node (lf 873787397950718084) (lf 31339772813337) (lf 69825364418639) (lf 3219847)) (node (lf 1220629) (lf 9371810785588751483038) (lf 1080992019110232232) (lf 14630920282)) (node (lf 12819095707) (lf 12175256455500821782594) (lf 1040475) (lf 123158724870216)) (node (lf 8560118009301034123400) (lf 972894631594852500) (lf 3506487) (lf 8560118009301034123400))) (node (node (lf 1237127) (lf 136901614297257) (lf 53332689952801) (lf 12483338298)) (node (lf 7822230220957885309060) (lf 8338874188302428700867) (lf 62129856929871) (lf 12886278184)) (node (lf 12013838499) (lf 13758980293) (lf 3195139) (lf 128657491050586)) (node (lf 16040468655) (lf 972895731106496662) (lf 3244363) (lf 16040468655))) (node (node (lf 112160656195716) (lf 1531963) (lf 2916388) (lf 1187975)) (node (lf 1253401) (lf 56630151028807) (lf 131407411994799) (lf 139650057355316)) (node (lf 98967120789636) (lf 16040714439) (lf 3293453) (lf 98967120789636)) (node (lf 12148170899) (lf 119311307448473) (lf 3440993) (lf 12148170899))) (node (node (lf 663569) (lf 1581213) (lf 1071984270166999206) (lf 15033491552)) (node (lf 120409073901723) (lf 1646665) (lf 1859795) (lf 131953878499386)) (node (lf 127005875314855) (lf 14698602707) (lf 3211559) (lf 127005875314855)) (node (lf 828761849185206420) (lf 122060489179290) (lf 3309935) (lf 828761849185206420)))) (node (node (node (lf 303109) (lf 66524279136281) (lf 140202833862871) (lf 3383707)) (node (lf 46732801122323) (lf 869299194036617376) (lf 16040943843) (lf 15704342545)) (node (lf 14966841503) (lf 120410282221763) (lf 745531) (lf 136352864600136)) (node (lf 129205167055019) (lf 52232641372183) (lf 3490115) (lf 129205167055019))) (node (node (lf 40134926082057) (lf 101716973658265) (lf 1585320401457250336) (lf 14228168788)) (node (lf 30238650343447) (lf 5704818755) (lf 62129856897071) (lf 126455112319016)) (node (lf 8338730055520019054755) (lf 1679557) (lf 3350935) (lf 136354475212896)) (node (lf 12819226791) (lf 119311441764553) (lf 3424597) (lf 12819226791))) (node (node (lf 1695889) (lf 12550824091) (lf 1892455) (lf 12080701492)) (node (lf 10330428900450345582600) (lf 98530627489893313900199942) (lf 140203773452463) (lf 116560447045686)) (node (lf 56627600613411) (lf 53331750412361) (lf 3260687) (lf 56627600613411)) (node (lf 12550824099) (lf 136904298930329) (lf 3391845) (lf 12550824099))) (node (node (lf 1712273) (lf 106115691405495) (lf 136905372803303) (lf 16644104312)) (node (lf 2214830101) (lf 1477220814650114056) (lf 2039929) (lf 14228652116)) (node (lf 127005875364007) (lf 14698569875) (lf 3162411) (lf 127005875364007)) (node (lf 1396146674501730326) (lf 51133398294557) (lf 3457393) (lf 1396146674501730326))))) (node (node (node (node (lf 1597573) (lf 855785096552530086) (lf 53332690034775) (lf 3424633)) (node (lf 12013707411) (lf 140200686117023) (lf 128108608430249) (lf 12215001142)) (node (lf 1302559) (lf 128107668906181) (lf 25233924152) (lf 15705047146)) (node (lf 26940786663461) (lf 186923151433748) (lf 3391797) (lf 26940786663461))) (node (node (lf 1613957) (lf 106115288719541) (lf 140202699612319) (lf 1187845)) (node (lf 117108257235091) (lf 13624713411) (lf 1974507) (lf 92369177608216)) (node (lf 106113677910169) (lf 1053955576194228418) (lf 17114710238) (lf 131955623329876)) (node (lf 1433647) (lf 122610110882003) (lf 3211591) (lf 1433647))) (node (node (lf 7379454313395251101828) (lf 136902151184537) (lf 15772475619) (lf 15704342533)) (node (lf 118207768879251) (lf 117111478853827) (lf 110621361574202983892762670) (lf 116560312827956)) (node (lf 3557072931) (lf 7449862223) (lf 3547567) (lf 131957099724906)) (node (lf 62125695672361) (lf 136903762043081) (lf 3408215) (lf 62125695672361))) (node (node (lf 1695903) (lf 855786745484361882) (lf 131407277777123) (lf 1572999)) (node (lf 6789122479188201341064) (lf 127008023060679) (lf 202317723713616) (lf 109963645616186)) (node (lf 56628540137507) (lf 62128917192777) (lf 3490073) (lf 56628540137507)) (node (lf 169328549208084) (lf 9150562459341049888920) (lf 3359079) (lf 169328549208084)))) (node (node (node (lf 1335443) (lf 855784546461073558) (lf 69825498701911) (lf 3539321)) (node (lf 12013756563) (lf 140200551833775) (lf 136904835670185) (lf 13422960712)) (node (lf 6375596055) (lf 8560262138234951729288) (lf 16711876792) (lf 116561655005256)) (node (lf 6789194545579406164104) (lf 119311307530389) (lf 3359031) (lf 6789194545579406164104))) (node (node (lf 319495) (lf 106115288719529) (lf 9371954918371161129118) (lf 11275378728)) (node (lf 6641530511650192507012) (lf 14161600707) (lf 1957999) (lf 126454038577176)) (node (lf 2617548835) (lf 6241755205) (lf 140203706269886) (lf 131955757547606)) (node (lf 4228243495) (lf 122609976533143) (lf 3457353) (lf 4228243495))) (node (node (lf 1286277) (lf 9150449853405433594008) (lf 15772442787) (lf 17046741118)) (node (lf 6715326495144419672198) (lf 1630279) (lf 140203907735727) (lf 128654940913716)) (node (lf 88253503491431971867082756) (lf 14966972619) (lf 3178765) (lf 139654620758136)) (node (lf 12282405043) (lf 136904298930389) (lf 3539287) (lf 12282405043))) (node (node (lf 139273) (lf 1532085) (lf 128108608413863) (lf 14362402902)) (node (lf 32437539397651) (lf 8486430125394151096454) (lf 16175194345) (lf 123157785346106)) (node (lf 100616656707747) (lf 14698586323) (lf 3195173) (lf 100616656707747)) (node (lf 12416622771) (lf 122610245066907) (lf 3506535) (lf 12416622771)))) (node (node (node (lf 1089541) (lf 66524279136309) (lf 123710025195735) (lf 3309947)) (node (lf 29138736029715) (lf 9371810785588483047582) (lf 1117024664621220008) (lf 15033171985)) (node (lf 14966579355) (lf 12175328519692063703115) (lf 1040443) (lf 126457259802696)) (node (lf 8560118009301034107016) (lf 117112082825364) (lf 3522871) (lf 8560118009301034107016))) (node (node (lf 1368199) (lf 136901614297241) (lf 53332555735073) (lf 1572869)) (node (lf 1237015) (lf 1613893) (lf 62129856929839) (lf 109962437656616)) (node (lf 11476983971) (lf 1679563) (lf 3219847) (lf 136354072559706)) (node (lf 11745452199) (lf 999917878962077846) (lf 3342667) (lf 11745452199))) (node (node (lf 9961593105864873607174) (lf 4228341803) (lf 23891312676) (lf 10201653272)) (node (lf 10330428900450345598996) (lf 56630687899719) (lf 140203773485263) (lf 102266795671606)) (node (lf 98967322140804) (lf 16040845519) (lf 3162383) (lf 98967322140804)) (node (lf 12550856883) (lf 136903762026649) (lf 3490145) (lf 12550856883))) (node (node (lf 1187977) (lf 1482909) (lf 1044962122311188646) (lf 15436144742)) (node (lf 120409073868947) (lf 44535120453701) (lf 1859763) (lf 136351925076026)) (node (lf 100617059360931) (lf 14430134467) (lf 3227943) (lf 100617059360931)) (node (lf 1499191) (lf 120410617757850) (lf 3375473) (lf 1499191)))) (node (node (node (lf 565253) (lf 31339638497305) (lf 140202833862863) (lf 3441023)) (node (lf 29139004497941) (lf 4765294659) (lf 16040943819) (lf 15704662122)) (node (lf 1318945) (lf 129207314784459) (lf 1702429935492874298) (lf 117661971955796)) (node (lf 129205167022243) (lf 188022797295686) (lf 3195205) (lf 129205167022243))) (node (node (lf 79791760605864921497911300) (lf 136901614280873) (lf 123709958062288) (lf 14362386518)) (node (lf 47832447000599) (lf 5167980613) (lf 69826438324327) (lf 128654135607336)) (node (lf 1351717) (lf 1695823) (lf 3416479) (lf 128658296356966)) (node (lf 16040452263) (lf 136903762043093) (lf 3473749) (lf 16040452263))) (node (node (lf 1302663) (lf 12550758555) (lf 196819964190790) (lf 12214919222)) (node (lf 101715094462613) (lf 113812943986883) (lf 8855513644349823500462) (lf 119858981978166)) (node (lf 30239724216359) (lf 62128917192783) (lf 3293455) (lf 30239724216359)) (node (lf 12550824083) (lf 136903761928345) (lf 3424613) (lf 12550824083))) (node (node (lf 1204243) (lf 106115691405471) (lf 132506789404873) (lf 17046757502)) (node (lf 6241394717) (lf 1477224663142154248) (lf 3080313) (lf 14362869846)) (node (lf 6715398561535624495238) (lf 8043744303020015894674) (lf 3178801) (lf 6715398561535624495238)) (node (lf 1396149973036613654) (lf 53332555767885) (lf 3482023) (lf 1396149973036613654))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1d4607c800300a9 0x1d4e36c82170d89 0x1d561bb83790029 0x15623abc55900ad) (w 0x402b85350c2a 0x1d6e0b381690eb3 0xb7c3aec3210569 0x12a6254805485bf)) (q (w 0x13fa3afc5e708bd 0x163a3b0c5490c06 0x7e430187638c3a 0x18442a747658a0a) (w 0x1da602485310ecf 0x14c4000476b8002 0x1dbe25884608edb 0x1243b8c5370aa1))) (q (q (w 0x1c0a2acc5590ee7 0xcdc02a477584d6 0x12a23bcc4a50eef 0x5343b4477b84e2) (w 0x15243af47698002 0x1df604e83868ebf 0x1aa3bfc44709f5 0xe123c0c427084a)) (q (w 0x150c2f047838582 0x1e1e07b83f28f0b 0x17b23c4c37309f5 0x30c3ad478b8bfe) (w 0x1864302478d818a 0x149a3c8c5dd0f1f 0x112c27d4793899a 0xa34145806a8f2b)))) (q (q (q (w 0x13e412e83f28f2f 0x1e6e14585288f33 0x1aa3cec19b04cd 0x121423b479f8382) (w 0x67c25247a182e2 0x1e7e1aa879e8f47 0x1e961b683bf0765 0x179a3d3c2c108ad)) (q (w 0x8b410547a98c3a 0x1e3c2c347ab839e 0x13ca3d6c5050f1f 0xef41da47af8996) (w 0xd1c22f47b186da 0x141a3d9c2db073e 0x1ed62d785430c16 0x115a2d8c5450b61))) (q (q (w 0xb9c3d847b78bba 0x1ee6119850e8f63 0x14323ddc6030a0d 0x18042bb47bd8466) (w 0x76c0ec80148aef 0x181429f87b68f7f 0x1f0621183b88f6f 0x1f0e30386090bf5)) (q (w 0x186a3e2c7910a09 0x1e142c4461b8c3a 0x1f2611f85108f8f 0x162a3e5c6190b75) (w 0x17fc2df47cd8bb2 0x17023e7c3890bc2 0x133c03547d18a8a 0x181428147d38856))))) (q (q (q (q (w 0x16ee2dd853f0fab 0x7922a3c5470b19 0xdb41da47ad8f5a 0x7c00d83888faf) (w 0x14fc2bc81888037 0x91428647d98b0e 0x150c2bd47db890a 0x73c11682088af7)) (q (w 0x1f7e19183f68fbb 0x181a3e4c48f0f91 0x122428547e18a82 0x1f962ec85668fc7) (w 0x16ac3f3c6190bb9 0x1fae30c85868fd3 0x1fb62a2860d0a05 0x142a3f7c22d0a1d))) (q (q (w 0x15042ea47f188fa 0x1fd60de806a8fe7 0x1f4e29487d30a55 0x149a3fbc2e708e5) (w 0x12e423047f989b6 0x1ff625c845e8ff7 0x115a3ffc4ab00a9 0x1e9a22bc01f003a)) (q (w 0x3dc13348018f9e 0x2016202843c9007 0xc02403c2a505dd 0x3dc1fc4437886e) (w 0x15c29e85609013 0x158616b845e8a7b 0x176a405c2770ffd 0x18742e2480d8f52)))) (q (q (q (w 0x172630485c8901f 0x149a408c61d0bb5 0x17141cf48138992 0x90428748158a92) (w 0x16be2ff85ae902f 0x206629f860509fd 0x11d240dc79109fd 0xf043eb481d88fe)) (q (w 0x207e17284728faf 0x372410c2830a55 0x152411c21f007a 0x209e255882584ea) (w 0xd401c83b90cdd 0xf1c1ec872a9053 0x1c541e287109057 0xa1c3cf47119056))) (q (q (w 0x81a415c5270a56 0x5d40ca482d845e 0x20c61b783f2905f 0x20ce15383350599) (w 0xa722d9c6110b65 0x20de34388358506 0x1db241cc2d7073d 0x1f3c229476d8a66)) (q (w 0x20f61f886949077 0x114a41fc81b08a5 0x89434148418582 0x28c1c34843890e) (w 0x6540ba8686908b 0x1014204883c908f 0x212628986a4907b 0x110a425c14b0f4d)))))) (q (q (q (q (q (w 0x153c024484d880a 0x214628d8688909f 0x1ebe03e807b0f5d 0x14a2429c5130d3d) (w 0x4c1794855895e 0x8d41e388578306 0x152430185050d46 0xb3c10884630bce)) (q (w 0xc340cb84af02b2 0x195424684f30322 0x1ec03b805d00b6 0x7f242cc45d00fa) (w 0x17b405f85430b26 0x84411a84630d0e 0x65c16b84af02b2 0x1a4c34084f30322))) (q (q (w 0x1dc1df83d70916 0x1d6a231c07d00f6 0x36c06c810b012e 0x1944313806d03f6) (w 0x2e405e875a8217 0x216e328862700da 0x42c34282390d19 0x8bc346410b90b6)) (q (w 0x42c42ec6870473 0xb5434983c10d02 0x117c23082d705f2 0x14a414488508217) (w 0xf043c6869285ab 0x1b40f1824f03f6 0x93e34386510c4e 0xa4c127826f0d09)))) (q (q (q (w 0x93e02d805904f6 0x217e25f88550d49 0x90c340885b03f5 0x1a1c42f827b049e) (w 0x1a9426084af05aa 0x7e442e424f897e 0x1a94127852904f6 0xae408584af097e)) (q (w 0x180c2a485e70b1e 0x141430685450ace 0xb0434884630d46 0x4fc15b88590d1e) (w 0xa0c346410b8d3e 0x9ec0fc8687049f 0x12bc25f86a50a52 0x42c0c7815908c2))) (q (q (w 0x180c2a4858f0bce 0x1a8c03d80770a0a 0x1a3c160869108c6 0x1a7c09f82b710b2) (w 0xb5612785288217 0x130634682730d09 0x217e343885d842e 0x12bc25f86a505aa)) (q (w 0x1d842f342d58d3e 0x56416a84610ec3 0x1a8c0858211031e 0x1a3c160869108c6) (w 0x1dc22982b710b2 0x42e2ee813f00f6 0x1a3216ac0a30711 0x1ec03c8217106e))))) (q (q (q (q (w 0x1b42c081c888c7 0x26c0f348378352 0x167c0008049058a 0x20dc29b85350aa2) (w 0xcac17b818f0422 0x139c2748159053e 0x179c2fd846108be 0x180c30385490a82)) (q (w 0x1ec03b806d09fe 0x6142c386510c4e 0xc3411a88568aa3 0xf1c2478191032e) (w 0x1dc02e805b0caa 0x17da2cfc07d00f6 0xb5c1b384e70ebe 0xefc1e786930d32))) (q (q (w 0x167c34782c10d22 0x3622cfc2b708ba 0x401f82c50132 0x216c298854d0b42) (w 0x1a1c29985370a76 0x15b42b785710d02 0x1a140a7823d0452 0x6940c785510422)) (q (w 0xa7c19582f70682 0x139c2748159025e 0x17ec2b3846108be 0x15242a085450bce) (w 0x13fc30186070c1a 0x1b4229859f0d46 0x1944313807b00ee 0x12c40c285dd027e)))) (q (q (q (w 0x42e34f810b0d42 0x1a4c1a0c0bf03f9 0x8441e883bb0d02 0x1ebc42445318d22) (w 0x2fc1d145378d3e 0x1a0434982cf0a77 0x1a3c1ed83c3061a 0x14da298c5310582)) (q (w 0x1546085869b0902 0x6440cb81590a61 0x4fc03e807b00ee 0x1d9c2b94531856e) (w 0x6b407e816d0092 0x139c06c80db034a 0xe8c17b82f909da 0x1944313806d025e))) (q (q (w 0x87405f81fd017e 0xf441dd86810d26 0x1a3c42082bf0d22 0x6142ee8531090e) (w 0x15242e2858f0d36 0x181c2a085fb0c06 0x13fc30685450ace 0xbe610e81fc85ef)) (q (w 0x11b4297827b03fd 0x1ec03b818f032e 0x14c610881fc83ff 0x101420786a503fe) (w 0x7fe34986990742 0x15c605681e70d09 0x39c243809507c2 0x1ec03c8077032e))))))) (q (q (q (q (q (q (w 0x15662ac80568b3f 0x12bc27288050a5d 0x90e121868c89cb 0x2dc27e85870b3e) (w 0x17140ff80bf0d02 0x13fc30185490b1e 0xf822c3c693027e 0x39c3428487015a)) (q (w 0x161c1088217032e 0x7fc05b80bf0d02 0x4fc03d807900ee 0x15242e2858f09fa) (w 0x7fe34984ff0c06 0x63c243824307d1 0x1dc0ff81590322 0x13f434d813f00f6))) (q (q (w 0x48c06b41ff85ee 0x15b4024814f013e 0x5b42b985330a9e 0xf040d281ad0d02) (w 0xd9c34884ed09ce 0x8443478841057e 0x4bc0c8818f090e 0x1ec03b806d02b2)) (q (w 0x61409f86510c4e 0xbe434045878d36 0x1a3c42086910782 0x161c2988197090e) (w 0x177409f807b00ee 0x180c2a4858f0d36 0x159c30385410bf6 0x1a6427f860d0a8a)))) (q (q (q (w 0x12d42ac42f985ee 0x42407f81a5035a 0x10f421c84ed09ce 0x1a3c20282bf06ce) (w 0x11bc24387550772 0x18ac0c7819702e2 0x1ec03b806d0caa 0x2dc09f86510c4e)) (q (w 0x12409184e48213 0x15c2ab85330a9e 0x1a940fc80bd04f6 0x12d425984b70d02) (w 0xd9c34884e70782 0x189c0368841057e 0x180c2a4858f0ca2 0x181c2a085fb0baa))) (q (q (w 0xc320d6c1a509fe 0x1f403b848705ce 0x139630a8534857f 0x5b405c80010aea) (w 0x6b425b8681025e 0x1a4427684e70782 0x1a3c42082b906ce 0xbe40848211057e)) (q (w 0x17ec17b869903fe 0x13fc30385410baa 0x6142ee86510c4e 0x63a084c2b70d36) (w 0x1a1c0ba81ad8472 0x1dc2a886a10212 0x1a6c09f869f00f6 0x177422941098216))))) (q (q (q (q (w 0xb0434841098212 0x7fe1e383bf0d1e 0x1a8c24285370959 0x134085869b0212) (w 0x42e11d868c8213 0x214211cc1d110a1 0x11f43d742bf84de 0xbe609d818085ef)) (q (w 0x1b404c80a10ed5 0xe2225bc6510c4e 0x14d634785338582 0x5229bc2c308a5) (w 0x1a322a0c1d303aa 0x2104348454584e6 0x52c15f86848a9f 0x7540e780d2857f))) (q (q (w 0x195405681f501ce 0x154603c807700b2 0x1a7c08482bf0d05 0x65a15fc8190213) (w 0x159e03d8077046a 0x139a2c3c36709d9 0x168634c859f86ce 0x1214350876f0d35)) (q (w 0x63c0cb81590916 0x13a20cbc07b00ee 0x9a44284755830e 0x65c341814b0d0a) (w 0x14fc2f482bf0d46 0x42634f813f0212 0x8ec341814b0d09 0xafc3518109048a)))) (q (q (q (w 0xc9c1fb41098d1a 0x2bc1c78011010a 0x1a2434a826f016a 0x12c315851b0a32) (w 0x35434f805d009a 0x210416087ce832f 0x1d9e08484548a7f 0x11ea3e7c8490d3d)) (q (w 0x206c22a480582f6 0x84410e88469033 0x1a6a40dc07b00ee 0x8fc28648378ac2) (w 0x214640c86a2908f 0x42440c485787ae 0xb0440048598d46 0x1a4442c83df0d1e))) (q (q (w 0x2540cb868110ae 0x8d410541978212 0x1a943d788369003 0x176c2a485e70a26) (w 0x14242798455095e 0x42434f807d00f6 0x10142578526906f 0x17142f3839f08be)) (q (w 0x176c22a45c585ae 0x11f434d85c50a92 0x212441b81090a1a 0x1a3c02684ad0d3e) (w 0x215e1be80f8906f 0x20ba42cc80f0b09 0x20be03d8077046a 0x13cc34d84af08bd)))))) (q (q (q (q (q (w 0xc3416784ad0f5e 0x179c2df8389056e 0x176c2f085490a86 0x1ec03b804d08aa) (w 0xf4c348810900fa 0x12b22dfc7cf106e 0x13441b85bf0912 0x20de02684ac8b7f)) (q (w 0x11f434785c50d35 0x176c2a488370912 0x110a2e2c10908aa 0x171442448378832) (w 0x8e427d45c58d3e 0xaa405182ab0d0a 0xc343488681059a 0xb5c34783d307be))) (q (q (w 0x1a6c257845f059e 0x13431587af09e6 0x16fc03e807b00ee 0x176c2a485e70f9e) (w 0x1a7c08485c508aa 0x9bc3f782928473 0x143c14c805b00b2 0xe8442c81e68553)) (q (w 0x2ca2a4c0bf0146 0x1716025862b0112 0xe823e7c7ed0b99 0x1e1442047ed817e) (w 0x216628187ef8c16 0x180a2ddc5bb070d 0x91c346485b901e 0x218e0a581ec90c3)))) (q (q (q (w 0xc32303c7f30c0d 0x13431582f3059a 0x1f403b805d0caa 0x28c11686848fe7) (w 0x3c008845090cb 0x17342ec859490cf 0x21ae0b3846090d3 0x140c436c21108c5)) (q (w 0x21c607e843a90df 0x1e9a439c0a30b75 0x1e9e0a581e50f8e 0x10e22f5c6090bd5) (w 0x28c0f4487586ce 0x120c1e3831090ef 0x21e603e807705ce 0x181e43a860709fd))) (q (q (w 0x13ca43dc5170d11 0x21f603e807b08fa 0x163a43fc2b70615 0x164c0fc48119022) (w 0x11522a1c5ed0a86 0x219c27d45938296 0x118413d88549103 0x163e2c785e703f2)) (q (w 0x124a3d1c44f0f45 0x1e441a48558486 0x1a0a41ac68d00f6 0x18742fb4883890a) (w 0x37c04180ce8bef 0xa7206fc0590caa 0x1ec03c82830466 0xafe15f8454910b))))) (q (q (q (q (w 0x33a443c2b708a5 0x16432a80ad0152 0x175e2ec85d69113 0x206e112881b0d05) (w 0x1a92445c8210d19 0x17b422f488d8a2a 0x17b61cf85cb0bfe 0x118c260488f85ae)) (q (w 0x88c26044638422 0x156e2ad80569123 0x224e007801306fd 0x79a44ac4d10ecd) (w 0x17f22e0c5c10f9a 0xf40c445fd8bfe 0xa6434647cd82c6 0x22661378292912f))) (q (q (w 0x4c15881e109f5 0x172a44dc2ef0022 0x132c293489d8f16 0xd9c16082fa913f) (w 0x228e26885269143 0x1efe31586550f7d 0x1a92445c88b0d49 0x23c07c48a58a4e)) (q (w 0x1a6c223869e914f 0x99a454c4b90966 0x166c2cb44a38946 0x16b630485ac8b2f) (w 0x1a922b2c6090ac9 0x18242ef48ab8a2e 0x22b60eb84fa8bbf 0x15022dec6090b79)))) (q (q (q (w 0x1a222a0c62b0caa 0xa2410746099156 0x1b1c31e880a9157 0x18fc40586c8915f) (w 0xe4c1df86d29163 0x1b4e1b6810504ee 0x22ce0118027072d 0x22c41b686d30ffe)) (q (w 0x101c2f646d3915e 0x4143ff48af85ae 0x203422948b18046 0xf4c38948b588be) (w 0xa9c19348b78e6e 0x22d616b88b49173 0x114c3e3c7c703c9 0x8d435e88bb8296))) (q (q (w 0x4c15584fb03c2 0xe3410882cb0022 0x1d0c285850d07a6 0xe3601382b703c6) (w 0x1d2235ec5190e31 0x22dc35e83d30a32 0x155e3088556916f 0x1cde3a485190e6d)) (q (w 0xe3445a88b70a16 0xadc01387ff04e2 0x132c26484ab09de 0x146439d438d895e) (w 0x1af416b85ed080e 0x1cd428d86ec8d7b 0xf4c3ff82710d7a 0x22bc32046bd879e)))))))) (q (q (q (q (q (q (q (w 0xf3c35e863b0c86 0x1bc235ec73707a6 0x1ffc13887378a36 0xe6435e86450e7e) (w 0x132c26488b1071a 0x40c1fb438d895e 0x9c45c87ff0d7b 0x22c4255836f072e)) (q (w 0xe3626484cd071a 0xfcc1fa82b3064d 0x1ba23c0c781115f 0x1ffc13888b78a36) (w 0xe3445ec7250c7a 0x226c1dc438d8992 0x22f626488bc9137 0x201c29581190771))) (q (q (w 0x201e02f83bd0856 0xe5a45fc67d00d5 0x1ac1b68393100e 0x164a403c67d0e62) (w 0x1cb23e3c14b0f8e 0x1bac26488c18a36 0xefc31f87ff04e2 0x22c440384ef0a16)) (q (w 0x1334267838d117a 0x170c1c3438d8996 0x1634389859b07f6 0x28c08181e70f02) (w 0x1c4433486ad0ffe 0x133c26684c90c76 0x5642c744cd8956 0x11411a81910d52)))) (q (q (q (w 0x4fc32b862d0d4e 0x16240f381e50146 0x176c2f0861d0bfe 0x133416087a708a6) (w 0x1434108850b09e2 0x10ac295404589de 0x1636035879709e3 0x1a1a2e1c26b0d19)) (q (w 0x8fc11686830f9a 0x15e42c481e50d0a 0x17742f086190bfe 0x424340868f08b2) (w 0x8441e583c703fe 0x13bc34d850d0a16 0xbe427d45798996 0xeac1d381cf0416))) (q (q (w 0x9cc15482930a12 0xaa602d80590caa 0x22143e382130d0d 0x1a0c154868504f2) (w 0x14a443e84f30916 0x129c2e185790a4e 0xaa6025807b00fa 0x9d403586250ffd)) (q (w 0xefc1c942f9850a 0x146435f43ab86da 0x84c36c45798d72 0x178625385790f8e) (w 0xa3c353c66700d5 0x108c24585e10d5b 0x149c214842b05f2 0x92a2f0c2a90a52))))) (q (q (q (q (w 0xda2356c1e30d5a 0x6cc1b4c4f30956 0xf1c35682350526 0x1784286850b0796) (w 0x1074214842b05f2 0xbe615485270a52 0xfec05185c10709 0x11439987390d5e)) (q (w 0xe3426684cb0582 0x40c3a8404589fa 0xdd429583f3022a 0xf2c1e280450846) (w 0x13bc286850b0422 0xaa417c839b0956 0xbe61e387e2808b 0xe3601180270729))) (q (q (w 0x19e2022c2f90089 0x1e4a1cac6710a32 0xe542c644298852 0x1336267879a872b) (w 0x10a41548045072a 0xe5601b87f4808b 0x14a421583a908f2 0x132c44f87f108fa)) (q (w 0x1122c6c4290552 0x46444d4045894e 0x1e5c267806b0522 0xdd429585271052) (w 0xe6c0f180450846 0x163421482f90552 0x170608a83f2808b 0x149c41484cf00d6)))) (q (q (q (w 0xe6c21183750a56 0x117a2f0c4290552 0xbf22a1c1630a86 0xb0401e84530fd2) (w 0x1b7436d86a90d5b 0x1c5c35686ae8d53 0x15e435485430e46 0x13bc2868211047e)) (q (w 0xee41e582cf095e 0x163417c889b0766 0x10a43cb827b0bc2 0x1e9440982910552) (w 0x150e21585270232 0x1ffc32485190c81 0x13bc286824b04ee 0x1ac21585271026))) (q (q (w 0xa1c15485e10852 0xbbc1db83cb0522 0x46417c854306ee 0xaa4035842b0b1a) (w 0x146c361424b8852 0x143411f83b78d9e 0x1e5c022824b0916 0xaa4035842b1026)) (q (w 0xb04389424b8852 0x1b4c2a1c51908a6 0xe6c2c7861d0bb6 0xbe42f0804509fa) (w 0x1aaa2c7c1630552 0x84410c850f0796 0x163e12582850b1e 0x1cd22bcc4a70af1)))))) (q (q (q (q (q (w 0x15e42c7861d8a3a 0x1aca2bcc5e1094e 0x129c2bc86f30b1e 0x15e615484290f2e) (w 0x15e437085190dbd 0x1784125828f094e 0x191440586cc8af3 0xaa4022858d0af2)) (q (w 0x149c20e83690916 0xaa412584cf0366 0xaa43e9842905f2 0x122c423424b8852) (w 0xefc2a1866a8553 0x18642ee85e10a16 0x19e40b184610bd2 0xbe415486590992))) (q (q (w 0x11432e87ab0cbe 0x92c33b8035006e 0x13bc29484af0b1a 0x9cc44c42a98a52) (w 0x19743d582a905f3 0xd401b805f00c2 0x2c2022c0450496 0x1dda058c1f5020a)) (q (w 0x20c4125c3f10206 0x14c25642a986de 0x10a60bd820e86d3 0x1152264c175040d) (w 0x18442d24543830e 0x24604888808af3 0x163613381030ef1 0x179a2c7c40f0741)))) (q (q (q (w 0x13ea2d2c4e70bee 0x5640c745dd86ea 0x179e1ef85108bc3 0x179a2fbc04101cd) (w 0x6a40fc45e7891e 0x1dc42c046a98356 0x2356c1c90092 0x174c2aa44e589ca)) (q (w 0x155c02b45558092 0x17c630c85f08aaf 0x1322357c44708f5 0x9c41946b983ae) (w 0x1b4e19a88b88d9b 0x5520a9c02502a5 0x9c1654155804a 0x9e01382cc8597))) (q (q (w 0x60a0c0c0370301 0x1e40964183806e 0x55e0128156825b 0x2d20e6c07b0399) (w 0xd406940b58046 0x5fe01b817e81a7 0x33a068c03501a1 0xe43cf40cf806a)) (q (w 0x4ae03c812a859b 0x4a2021c0330085 0x1ec0e5412980f2 0x2ce01180b28397) (w 0xdaa057c023015d 0xcc023436b80fa 0xbbe01c82ee808f 0xbb2178c03905e1))))) (q (q (q (q (w 0xe417942ed8072 0x1b7e242882e85e7 0x1e8200cc019007d 0x7c162403f8896) (w 0xb1601882dc803f 0x5b20b5c02f02d5 0x740a7416d805e 0x72603981c8829f)) (q (w 0x10a2092c0710249 0x9242f342dd83b2 0x179e25885608853 0x21ca388c0391055) (w 0x23c04847138446 0x246017875a811f 0x238bc02d0f19 0x154c02440018a72))) (q (q (w 0x14e62ae80568093 0x20202bc55f00ad 0x15ac09840818ac6 0xa8e2ce82a28263) (w 0x147a198c5b90661 0x184c28f45538c2e 0xcc62ff83308a3f 0xa8a2aec5d90b99)) (q (w 0x166c04042a38bb2 0x4c630c81308103 0x15f22afc6110ae5 0x18542b745638c22) (w 0x147e30a851e8ad7 0x14e2000c6010001 0x174c02b45398be6 0x15be2cc858280af)))) (q (q (q (w 0x5201ac0350029 0x188400a406380c6 0xa601480148ae7 0x52019c0330029) (w 0xe400a4037806e 0x17e02f80148073 0x52030c0610029 0x195400a457d8ca6)) (q (w 0x166633880148b07 0x522cdc6630029 0x19dc00a459d8cb2 0x173632b80148b73) (w 0x522e9c65d0029 0x19e400a45d98cd2 0x17fe33f80148be7 0x52300c67d0029))) (q (q (w 0x197c00a46118cea 0x185633380148c27 0x5230bc66b0029 0x19ec00a46198cde) (w 0x26004806a802b 0x1aa005c00b00d5 0x1894035400d801a 0x1bc015801880d7)) (q (w 0xae01080428033 0x15ca021c021008d 0x188c0144047802e 0xce01080328053) (w 0x160a037c6290af9 0x18ac03545738c56 0x15f6320859880d7 0x16722c1c6350b35))))))) (q (q (q (q (q (q (w 0x19142dc45998c5e 0x167631685cc8b37 0x17622dcc6310ba5 0x19242f945cd8c76) (w 0x176632785fe8ba7 0x18422f9c64d0c01 0x18cc30945ff8c86 0x184631c86148c03)) (q (w 0x1862309c63d0c2d 0x192c00a46158c7e 0x185e0a48454802b 0x1b6c0ec81db0b99) (w 0x188616583908c33 0x11ea312c15303e9 0x1e22315c039006e 0x140f0464183aa))) (q (q (w 0x1dc021464b8006 0x193622484728087 0x13ea068c11b01a1 0x13ea329c371089a) (w 0x3e20e9c44f03a6 0x18c2164655822e 0x5e423d465780be 0x6ec0df813c8cb3)) (q (w 0x197e088812a8cbb 0x10be02e8059085d 0x15621d2c0bf0749 0x16322acc36506be) (w 0x884362458d833e 0xfec1c342218d6a 0xffc16183848cc7 0x19a613a84a88ccf)))) (q (q (q (w 0x15f2335c2470a1d 0x1a5400680090016 0x1d4038843c8cdf 0x19d6241850a8ce3) (w 0x1d2c33bc6690e19 0x19aa33cc64f0d4a 0x8dc287466b87ae 0x19ee06583b2846f)) (q (w 0x1dca33ec2210a01 0x143a33fc40107fe 0xa9c35e46958796 0xf4c19e82cb00aa) (w 0xdbc4598393072e 0x195604286548d7b 0x41402a833707ee 0xdbc45982a90d7a))) (q (q (w 0x92e12583f28553 0xcf41fb8655072d 0x195613a8825066e 0x1eb222dc14b08b5) (w 0xd9427346bd8296 0xc0601e83008db7 0x1cce0068009006d 0x18fc31682470d29)) (q (w 0x1cd625c87048d2b 0xe2a15dc2bb0709 0x1d5c427867f0586 0x193c33b438b8aae) (w 0x146c33c46778d4a 0x4dc0d046798a2e 0x1e0c21b88228e73 0x16bc051803d0582))))) (q (q (q (q (w 0x162c3f287d10b12 0x162e33f8844886f 0x26442782bb09c9 0x1d5c33f85bb0142) (w 0x2860a480998aae 0xaee1b786550495 0x17ca32ac5170da9 0x2c2cc46d58016)) (q (w 0x3400585b88ea3 0x1d923adc6850012 0x214057476582c6 0xcb421d47718202) (w 0x14e42b4432d887a 0x45c1fb4125824a 0x15a622784fa8a73 0x3fc21e477783b2))) (q (q (w 0x13ea21ec36710ea 0xe1a3bcc37d03b6 0x1e0e2008781814a 0x16a229cc53907e1) (w 0x1d42ac4789901e 0x1ade1b386b68ab3 0xe423c6c36f0725 0xe7a3cbc36d077a)) (q (w 0x1e2417d42d185a2 0x185e30b87728f13 0xcd615383350595 0x116a0aec15d08c1) (w 0xb41d1445b8586 0x1f4222479f8062 0x1f422147a180f2 0x1cc27547a580f2)))) (q (q (q (w 0x17f4273407380ea 0xcc61b1833080eb 0xe421b1c78f03cd 0x3401a44eb856e) (w 0x25c0f3478f8016 0x7ec0d781fc8f57 0x112422585d2835f 0x33e08980ce8f9b)) (q (w 0x17fa3b4c1470ed1 0x1f4e34c800b0012 0x114a2fcc7e70bf1 0x1402275c4f509d6) (w 0x1523e1c4e70f86 0x1f8e1548271067a 0x1d623f4c27700a9 0x11923fac2d905b6))) (q (q (w 0x1152403c3a3113a 0x444096480b829a 0x192c13986389047 0x13e41df838c9053) (w 0x9cc13581e09057 0x20be31c80050006 0xa7424781bf0395 0x34432f83e3041a)) (q (w 0x72e119804f0006 0x39c0df812700d5 0xf8e0118021041a 0x38403581b50539) (w 0xd5c0e583e30192 0x1ef43dc852909de 0x9e441082330506 0x13c41781cf03ae)))))) (q (q (q (q (q (w 0xfda070c4f91166 0x145c31a41cb869e 0x193c3dcc1d7069f 0x1daa070c82f01c2) (w 0x51c05282c3057a 0x14aa3bec77d029a 0x120c176425984b2 0x20ce28e857c8f7b)) (q (w 0x13442944847884a 0x21d628e863490e7 0x78412c85150c9d 0x966002800303de) (w 0x13c0eb823304f1 0x1e642be404f83de 0x13c0f0800704b2 0x786001800503de))) (q (q (w 0x18b412487c70b31 0x18cc0f084050a92 0x8440f785b9009e 0x18fc00380050006) (w 0x13e27c88b30c7a 0x20a20f0c1f7105d 0x28c29f41ef83a2 0x18040e785b904b3)) (q (w 0xf642ce863b03c2 0x18f4027850f07ba 0x1c00280031166 0x18ea027c0e109f2) (w 0x1a5431c40e19096 0xe6c2a381e90146 0x844027882b0c7a 0x1e642f285928f33)))) (q (q (q (w 0x123c28785990296 0x14003804f078e 0x151c0f347998006 0x28c41d48298bca) (w 0xe6c16086390d2a 0x18ec027882b0c7a 0x91431c46958f32 0x28c41480e10c5e)) (q (w 0x20ac31e83c70422 0x141e5859d0a1a 0x1a5428580070006 0x10dc0f4404f809e) (w 0xd3c32740e18296 0x18c40e781ee869f 0xe8431f404f809e 0x10de3dc860083df))) (q (q (w 0x17ca20fc41f0f25 0x14001804f09fe 0xa0c3254695800e 0x28c0f3464b8502) (w 0x18040e785b90446 0xc02785f303c2 0x18143f58007000a 0x13e4459863d0d2a)) (q (w 0x140f08436809f 0x18e221bc003000e 0x78430084051042 0x193c0028003000e) (w 0x32c0f7463d886e 0x192c29441ef816e 0x78430081cf0c72 0x1e660018007000a))))) (q (q (q (q (w 0x2084325835707c5 0x7bc3cc86390462 0x73c21b864f0c7a 0x1c00281e10c02) (w 0x1a54301880f0006 0x18d2027c04f0c5a 0x135c32482810a36 0x1ac1ab852b00d6)) (q (w 0x7be11d81f483c3 0xc28d826b0b05 0x8ee3248007000a 0x7ba0f0c1e109b2) (w 0x7be0278023004a 0x8c010824701cd 0x1914268823a87c7 0x18ea21bc1630477))) (q (q (w 0x123c31ec45f05ae 0x1f6c12281930b36 0x7f40ac84370c5e 0x940f785b9042a) (w 0x8400380050006 0x1e2c2cb80bf095e 0x16743f685cb0b9e 0x46c088863f07c6)) (q (w 0xc29584050856 0x961438007000a 0x78414384210a55 0x152c00c80d88223) (w 0x58c3fa8557012e 0x7f41d1840d05ea 0x2fc3f683e9035e 0x18a4311801701aa)))) (q (q (q (w 0x17cc1cd8643042e 0x1d8c00280070006 0x18343f28603101e 0x18b41ea863c802f) (w 0x182c3c5886b002e 0xc2f982170a0a 0x8ec00bc007000a 0x5204bc4af071a)) (q (w 0x191431d84cb0b3e 0x49c074801707aa 0x1fb41d0862d016e 0x25c1b7857d080e) (w 0x41c25780230042 0x203c30585fd0c86 0x17cc10b85050c06 0x1c0028003004a))) (q (q (w 0xdfc213852a802f 0x8614380070006 0x1c028849f064d 0x20cc21383f08047) (w 0x19c13586350046 0x8400280070006 0x784088839b002e 0xef417740178c66)) (q (w 0x13c430a40218772 0xc0f08287002e 0x7f200bc007000a 0x21d2011c6030ec6) (w 0x14ac213857d04d2 0x1c0028003050e 0x8c28240258c62 0x78400b80248047))))))))) (q (q (q (q (q (q (q (q (w 0x9606283a0802f 0x1aa028c0170a4d 0xa141438635108e 0xc00385290502) (w 0x5e0288017000a 0xd3a028c2a10629 0xdbc1cb4017802e 0x41e42d83a2812f)) (q (w 0x382088c17f08f5 0x9ac00b40e18146 0x49e42d8838802f 0x64e20a82d3073d) (w 0x7860ce828b04cd 0x213200bc0170c71 0xfb4192411f823e 0x8ee0de818083df))) (q (q (w 0x1aa134c2890a5d 0x101c1d0406b86ae 0xb4e1e7850e8543 0x1aa18ac26b069d) (w 0x20841038529037e 0x1ae00b804f0506 0x2084035811b0411 0xc5400b804f0506)) (q (w 0x1f9c2c9404f8c72 0xc5627f860500d7 0x8bc2f985b90b32 0x140018233044e) (w 0x18e40278017000e 0x1617783b88007 0x1e141822f0419 0x1daa00bc14703d1)))) (q (q (q (w 0x35a027c1490282 0xe8206bc3a1023e 0x1da208fc3a3068a 0x10e2117c2c3057a) (w 0xc3344233881e 0x111c268847a869f 0xef608180f8871b 0xf541f1c1f1015d)) (q (w 0xda41648391072e 0x184220ac4f9095a 0x138c2b984150cd2 0x4141c944218006) (w 0x12a420a442b89f2 0xb2c21587ff082b 0x13e42b98391067a 0x1d4305442b8006))) (q (q (w 0x10de27f84af00eb 0x54248836708f6 0x17cc27b80370072 0xe5a278c0030b9a) (w 0x13e425588b10596 0x155e19e82ca8a97 0x155c1cb810507c5 0x13c42ff83d107c7)) (q (w 0x10ac27c85730a96 0x22c4082841489e3 0x15cc2788307072e 0x1056001842b09f2) (w 0x10541e983d707c5 0x179a1f1c42b09f2 0xf5c30a85f30ec2 0x12a405785d30fae))))) (q (q (q (q (w 0x152c08281f1002a 0x166c21580350ae6 0xe427b83e308ee 0x155c1cb85cd006e) (w 0x10841f1c00309f2 0x221c4588396882b 0x5427f86050fce 0xf8c1e985f3082a)) (q (w 0xf8e27c85730856 0x7b220ac77d070d 0x19440368627045e 0xff43e587eb0712) (w 0x21b428287130c0a 0x20da1fec0bb0146 0x19ba210c07d00f2 0x28c21080d707fa))) (q (q (w 0x16402e83db0d02 0x203c436807d00b6 0x1e8430687e50c06 0x50e0a1877281af) (w 0x12a21fec0030ef5 0xc02a442b8006 0x12a6001882680ab 0x1ffa278c0031049)) (q (w 0xc058454b8006 0x15f6001862a8163 0xda01cc0030071 0xc03140378006) (w 0xd6001803480c7 0x195a02fc00300bd 0xc030459f8006 0x1636001858c80c3)))) (q (q (q (w 0x1cca15dc0030575 0xc12545cb8006 0x173e001878e8497 0x1f8a311c0030fd1) (w 0x101c33740038006 0x16402e836f073e 0x17840fc462980b6 0x4fc0a586870d06)) (q (w 0x1dc0f282990506 0x63a2f0c27b00f6 0x1ec03b81910a12 0x1a4416985a08c57) (w 0x1f9c2fd84530582 0xb4e23085e90bd6 0x16860fa80890161 0xdfa169c4af05a5))) (q (q (w 0x2241c783ed074e 0x22625284fb0566 0x15cc054853f0d21 0x7d404a8089089a) (w 0xbe40b781cf0342 0x5be02d805904de 0x12c141828904f1 0x12940f784fa8567)) (q (w 0x4c09c844f026e 0x14a40b782b30306 0x142402d805d0a4e 0x62c242848f0d1e) (w 0xb4c245804d095a 0x1a3c24586a10a12 0x564242869b091e 0x14ac068820e82df)))))) (q (q (q (q (q (w 0x41608280ae81a3 0x62e1b283ff0465 0x2c00680090b39 0x72c41841ef8d02) (w 0x1e4422941cb86de 0x3430042338a02 0xb4e343800b0012 0xd9626e82850a51)) (q (w 0x10aa1bfc2870a55 0x9c42a5427784ee 0xdb41df8390871f 0x7740ef8600874f) (w 0x9b6136805487db 0x19ba1ffc2350a19 0xfc4337448b8a2a 0x103c22086988a13))) (q (q (w 0x14fe03e8079080a 0x3b4075808301a5 0x64e40781928b3b 0x1e403b822b01d5) (w 0x17a604680d28457 0x1806349841d0f49 0x171a316c2ab0aad 0xb041cf84530fce)) (q (w 0x11411c86928b8f 0x171e16b85c68c5f 0x180434886318d1e 0x14a2319c3cf07b2) (w 0x134256849d112e 0xb2a31ac50f09c6 0x203c41c46398556 0x114c29385db080a)))) (q (q (q (w 0xb0402284ef0d26 0x1a3c31c83910d22 0x1a843f884890d36 0x142c27a804d0c6a) (w 0x1a9425388528913 0x17e422946358912 0x17e61b382c109ce 0xb3c2c9880d0ff9)) (q (w 0x1a3c247830b0d06 0x1dc1c080270bf2 0x11343d0869900fa 0x111c085875b0d36) (w 0x1a94454804d095a 0x143c31a86a10912 0x17402d80590a16 0x151c43186828913))) (q (q (w 0xb2c04a85e5091e 0x1a441c8839309d6 0x1134085875b0912 0x1740268635095a) (w 0x142c27a805b00b2 0xfda085c50f0422 0x13d441e448981ee 0x3dc25183f689d7)) (q (w 0x148c28a827b0cde 0x13d402d805900ba 0x113c226857309ee 0x113c04585728947) (w 0xac4337832707e6 0xec41d9840909d6 0x14fc22086930d32 0x16402e804d080a))))) (q (q (q (q (w 0x13d403e807900b6 0x145c25186888813 0x128e45485130d3e 0x2d2155c2ab004d) (w 0x1a4205ac3df07a6 0x2d434780950a66 0x1a0a275c04b03c6 0xbfc0ac803d0c56)) (q (w 0x1a6416b836708ca 0xf5c1e786930d02 0x2d434784eb077e 0x111c227869b02aa) (w 0x78c085804b032e 0x16c43e885db0f52 0x18e41cb40b58bc6 0xb52275c4f507a6))) (q (q (w 0x1a4416085e30fa2 0x13408580b509d6 0x1a6c22384ac85ab 0x1a641b382fb05ae) (w 0x1a041e583dd0d26 0x16c427182c105aa 0x2d427586910bc6 0x7b216ac04d0216)) (q (w 0x123c1178683043e 0x11342b987f300fe 0xe242df8447089e 0x1a6442280a30802) (w 0xf7c1ec86930d02 0x1a4416a868f078e 0x1f442a380b509d6 0x189c02685e30bca)))) (q (q (q (w 0x2d6085865100da 0x1fcc24785930d05 0x19ba16ac10b07a6 0x159c1fb816f111a) (w 0xf5c1cb81830ee2 0xb0434186910c56 0x17425084530b26 0x42c27a805b00b2)) (q (w 0x18e422781e302aa 0x13422682d50d1e 0x7fc22942d5816a 0x2d43b3844705aa) (w 0x21ea05ac4c10216 0x129c35042d584de 0x11442444eb816a 0x1a4c34f80b50d42))) (q (q (w 0x1a8408584eb0472 0x101c28440b5816a 0x29c1f4410b880a 0x49e09384fe89d7) (w 0x113422384f50041 0x21425083f68043 0x65c227844d0ae6 0x142627a83970722)) (q (w 0x10b425387970921 0x111c05a805900ba 0x13d41cb8391032e 0x128c44545158a12) (w 0x13fc301861b0d42 0x1a1c25380b50d46 0x1a4c1508407017e 0x20c34c85150042))))))) (q (q (q (q (q (q (w 0x1a8c27f8603101e 0x15cc0538681016a 0xe440cb844f089a 0x142433784f5072e) (w 0x145602c805b00ba 0x14541e684a70921 0xe440cb8447016a 0x94a28ac4f5072e)) (q (w 0x83c10586a50506 0x56420986870322 0xb5c232839f0a76 0xf341dd868f0d26) (w 0x20c27b807b00ee 0x2a40aa80a70d02 0x1e2c227844d0ae6 0x13fc301880f0c16))) (q (q (w 0xe5c0cb84470d36 0x2d435184f50722 0x16c02e85090cde 0x14a21ddc51500b2) (w 0x1a3424e84138bc2 0x20c1f48021085e 0x180c3b186050fd6 0x2a43ad822309fe)) (q (w 0x1a8c02e805b00b2 0x15cc0538681016a 0xe440cb844f089a 0xeec28484f5072e) (w 0xeee3cb82f28043 0x113428a8021061a 0xe5c1c88197088e 0x13d403e807700ba)))) (q (q (q (w 0x8415b883e8043 0x13fa010c0b50d46 0xe0c0f3442f8f6e 0x11542a2875b082a) (w 0x164313805d08a6 0x1f9c328806d00b6 0x13fc30287eb0f96 0x2d435180210d22)) (q (w 0x2d442f86a2882b 0x145641a86a48a13 0x8ec24686a10ff6 0x82c10481590276) (w 0x13dc20a82110a12 0x13fc305878b08ba 0xbca104c0b50d46 0x1fec352423b8562))) (q (q (w 0x123410286a10a5e 0x11840c08183095e 0x117402d81590276 0x60625387668277) (w 0x1e420384430d31 0x8161d0840500fa 0x19bc20ac08b07e5 0x113c102844d0ae6)) (q (w 0x2dc1d08405057e 0x164186830b0412 0x13d403e807700b6 0x18143f3804d0556) (w 0x1a4c27f8603101e 0x8ec05a86a30042 0x1a3a102c05d08ba 0x1f9c10282099082))))) (q (q (q (q (w 0x8434884ff0c0a 0x282102c0b50d46 0x4bc0c88683044a 0x1dc0368627027e) (w 0x2d4351865100f6 0x20640ac80210d22 0xd1c0d886810d32 0x117c23283c90786)) (q (w 0xb3c15882ef060a 0x2dc08783b30772 0x81422e84f500ba 0x1e2c30287cb080a) (w 0x2d435184ff0c16 0x43e05a88508143 0x113c226807f0ae5 0xec42d3810909ca))) (q (q (w 0xb3c1a282c5025e 0x1944313845f08c2 0x1014102839b09ea 0x19bc25083f08477) (w 0x11940d8855b0816 0x139400085a7058a 0x113c226857300fe 0x1741e181090d32)) (q (w 0x1b402d80590c4e 0x8141cd84f50ca2 0xbd411d8347080a 0x22921a2c60b0f16) (w 0xd1e25784050812 0x3340c785310d0d 0xb3c18683b90276 0x4bc2b9868308ca)))) (q (q (q (w 0xd14227844d0282 0xaf411d83470212 0xbd4087813f08a6 0x13d403e807b00ee) (w 0x1014102804d0556 0x182c3c586050fce 0x1a4427f86030ec6 0x28405a86a30042)) (q (w 0x4ee15882ee8143 0x18143f380a10411 0x1a8c010869109fe 0x12c435040a1816a) (w 0x113c341869f091a 0x31c343857302c6 0xc4c15883b30cf6 0x1dc02e845d0276))) (q (q (w 0x119422f804d0556 0x1f427f860b0f16 0x13d41d882cf0042 0x31e05a86a3040a) (w 0x12bc34f84bf1149 0xfec090843a8277 0x12ec33786870122 0x1a841f8807f019a)) (q (w 0x113c25384a10ae6 0x1a0422982bd0276 0x175c22f8465018e 0x182c30687e70f16) (w 0xb3c15884ff0c0a 0x11041d883b30d32 0x16c02c862700ba 0x13d403e807900da)))))) (q (q (q (q (q (w 0x2d435180210d22 0x36a063c0a1040a 0x640b580bd0242 0x15342ba87570422) (w 0x139425d8185031e 0x129c03f86a10926 0x1b431384510ae6 0x1174328807b00ee)) (q (w 0x6c40ac860d0fca 0x4bc09f8453057a 0x13fc30287e708aa 0x2d435180210d22) (w 0x19bc25b8662819b 0x1a9434184230292 0x1a7c25684bf091a 0x17402680cd089e))) (q (q (w 0x1f2c102805b00b2 0x114c15e82c305ea 0x18143f38455025e 0x1a8c010869109fe) (w 0x7cc05940cd816a 0x4ee010804b001e 0x4ec22884a710a9 0x33434080eb01d2)) (q (w 0xac4189845d00f2 0x117c0638205075e 0x1dc18582cf08ca 0x1e2c02682ab00fa) (w 0x1a8c01084ff0c16 0x18143f38209016a 0x1a8c010869109fe 0x1e8434c40c7816a)))) (q (q (q (w 0x60435040c7818e 0x18143f380a10946 0x31c27f86030c36 0x1d6a050c0b50d46) (w 0x118c139849d0826 0x1fac02d805900ba 0x13fc30187630c0a 0x28435280b50d46)) (q (w 0x1f9c22a81090d1a 0x1a8c06384ff0c0a 0x42408740a1816a 0x31e050869b088e) (w 0x1dc18984690615 0x13401082ab00fa 0x28606380a10d36 0x118c14e827d0c11))) (q (q (w 0x1a1c108807b00f2 0x1a3405a86a310ba 0xb0405a86a30466 0x8434880a10d1e) (w 0x1a4c20b848a8043 0xe2443286868143 0x178c40787d10fda 0xa543ee40b58bb6)) (q (w 0x28c342827304de 0x1fb41c480b70d0e 0x178c40787d10742 0x114c02d80590bb6) (w 0x1e422184050582 0x1a041ec868f00fa 0x1a441e2869307ba 0x1d6a063c7a1079e))))) (q (q (q (q (w 0x16c02c805d04b2 0x1892066c6910d1e 0xe2427d80951126 0xbe43e886df039e) (w 0x114c43985e3016a 0x16402682c1095a 0x1a44349802100b6 0x2d634780cd05ee)) (q (w 0x108405a86330d35 0xf641ee8681018e 0x10143d083c5079e 0x2d603e80790886) (w 0x124c27d82290b41 0xb3c25381cf061a 0xadc09f81090d0e 0x114c22a87ed073e))) (q (q (w 0x35c3f3880f0d0a 0x224428286050c06 0x8403b868107ce 0x110c20e84050f42) (w 0x1a8c300807d00f2 0x18c2063c691016a 0x1e8434880c707b6 0x1f403c8443080a)) (q (w 0x20e2063c69b0c02 0x1a0434788910f9e 0x1e8406383d1079a 0x1f403c8443080a) (w 0x2d4351869b0c02 0x3360fc8686818f 0x2240fa40d784f6 0x80c0ba873902a6)))) (q (q (q (w 0xacc144817b0402 0x1344357815901ae 0x1d9c010805b10e6 0x1d8c407839f059e) (w 0x141430286030fce 0x1e840638463080a 0x1e422180b50d46 0x372044c60100fa)) (q (w 0x3fc2a680198032 0xaf4117814b09ca 0x21141c481ed002e 0xf6c34080bb0146) (w 0x194403686270d1e 0x1f9430287eb0f96 0x18143f388410c1a 0x10143d0880f0742))) (q (q (w 0x140c03e80790886 0xcc205dc0b50d46 0xe5c0248403056e 0x1b43138095013e) (w 0xc640f385d10d22 0x435085b50326 0x51c0a68499094e 0xb4432886270212)) (q (w 0x1fac22a87ab101e 0x1414302860b0fce 0xf341b786810d1e 0x1eec05d869107a2) (w 0x1a9420287a10866 0x1641cd843107d6 0x1e4221808900ba 0x27e05a86a300fa)))))))) (q (q (q (q (q (q (q (w 0x1a9404f82d50d09 0x16402e80a10112 0x1f403c844300b6 0x13fa044c0890d4a) (w 0x1a3c348809f8fde 0x224434083db07a2 0x1e8405a86a30112 0x28619183f08113)) (q (w 0x99a05ac37d0f0d 0x16a205dc297026e 0x2ca063c2d7102a 0x12c07680eb0106) (w 0x15ca041c07900ee 0xdcc1b883250f46 0x2ce02e804d06de 0x206a06bc0950ae1))) (q (q (w 0x60c0c740dd9086 0x22242888155090a 0x4c15283b501be 0xdb41df83ab0596) (w 0x1dc02d804d074e 0xab417740df80f6 0x65411f815481d7 0x3fe03d80770322)) (q (w 0x10ba087c1570279 0xa94013413b8296 0x73c27d41418622 0x6061e9867482a7) (w 0x64e00883730c41 0xe641c983710595 0x7ce0cb839683db 0x5520fac13f1031)))) (q (q (q (w 0x170c3444135826a 0x1ec434942018a2e 0x2072101c0b7017e 0xe9434942058996) (w 0x11ec20282cf05ce 0xe42114c4d10a5e 0xb3c17386930c52 0xafc11982b70616)) (q (w 0x18143f3807d00ee 0x1a642838603101e 0x180c40782290112 0x9ec0c086a30a0e) (w 0x8410086a503f6 0x11d426884ac8453 0x1a94102804d0906 0x5b211dc0210402))) (q (q (w 0x156c04c85770292 0x189c1d0811f0822 0x22434c865100da 0x1d54341411f825e) (w 0x11dc23d8487095e 0x203c08f869305ce 0x182c30187cb0bfa 0x1a8c40c85070c0a)) (q (w 0x6bc11486910476 0x56410286a108ba 0x47e01082010d4a 0x1a3434187db0d45) (w 0xc4a0a4c219043a 0xe8c34941af856e 0x47a10cc2cf05ce 0x17f43aa411f8292))))) (q (q (q (q (w 0x141c341860b1032 0x11ec3518487095e 0x1a4c173887908ee 0x56410286a1017e) (w 0x80435281490042 0x120c10c8476840b 0x157430785030d46 0x81408f85950b2e)) (q (w 0x47e01081590292 0x1a94102c8850d19 0x21fc22942298402 0x1dc23d84d1057e) (w 0x8410086a500fa 0x2dc127820e847f 0x8fc17182190f7e 0x181430187e7101e))) (q (q (w 0x1a9411486a30a06 0x8a435180dd0402 0x56408f868701bb 0xa0c0e784c8823f) (w 0x88c341868d0d0a 0x20b2114c211044a 0x804352868d0506 0x6b2127c68302b2)) (q (w 0x93c0e781d902aa 0x56403d80770d06 0x6b60a581e482ab 0x89c3ad82290fd6) (w 0x8043528283040e 0x16c02c868d02b2 0x8a43ea815500ba 0x11ea113c2010d4a)))) (q (q (q (w 0xe5c3c28895054a 0x6b434885890726 0x76c3ad80af01c2 0x89c27c81cf0f7e) (w 0x12c02e822902aa 0x1a64010805b00b2 0x80435280d50112 0x55608f868f02b2)) (q (w 0x1a8a113c4050a4d 0x8043528155040a 0x19bc04a809682ab 0x1a4c05f82a101b2) (w 0x1a4415b86a3074e 0x1f8442083010a06 0x177c2b285ad0b92 0xd9c02d805900ba))) (q (q (w 0x81601e80890d32 0x11dc07f801305d9 0x1a44351848501be 0x81442085030d06) (w 0x139c2fd85df0fc2 0x12bc26586a106ce 0x22434c802100ba 0x52408f868f02b2)) (q (w 0x80435281550d0e 0xf444186a281bf 0x16b43f082ff0a06 0x11d40aa86870292) (w 0x8406f847b059e 0x47c347836702b2 0x13b207fc0890d32 0xbfc2d587e70a86)))))) (q (q (q (q (q (w 0x1a643508367007a 0x11d424286830112 0x8406f847b059e 0x17ec08f868f02b2) (w 0x1d6a102c6a101fe 0x17443982730bc2 0x804352805b00b2 0x9660978454849f)) (q (w 0x5b42af857f0391 0x13b412c81a50362 0x18143f388190f86 0x1a8c24b8503030a) (w 0xd9c07f85fb040a 0x47c347845d0d42 0x1a1c0a480890d32 0x8406f847502aa))) (q (q (w 0x18a434940ff82b2 0x5b6044869906da 0x2fc1d2843501b5 0x48c30b8756840b) (w 0x194403686270242 0x1a6428286050fce 0x2e43ac427d8112 0x19440368627017a)) (q (w 0x2e413e80da8173 0xbf41ae83610572 0x18342d787e505fe 0x57c01e85050c16) (w 0x11f434186a302b6 0x11d416780ff0902 0x56401080df08f6 0x22434c811f0d1e)))) (q (q (q (w 0x2e60aa86870292 0x150405ec77f0211 0x1a441b682eb0722 0xadc16086850d26) (w 0xbfc17e814b040a 0x16bc40787e50312 0x182c301860d0af6 0x22434c80b90a0a)) (q (w 0x36e167803d044a 0x5b40a581530d09 0x180c2bd880f0312 0x37e01085050c16) (w 0x1a4205ec0bd0721 0x37e16782c101be 0x1a1c06f87b505f9 0x89405c82cf01b6))) (q (q (w 0x167c29340db807a 0xdb41b7837306e2 0x1a4434281cf017a 0x114c420814b056e) (w 0x1a0c044817b08aa 0x1a9426584f30902 0x37e03d807d0402 0xdbc07fc42d0a4d)) (q (w 0x17405e811f86da 0x804352808900b2 0x15ec0c4854f017b 0x4e428282cb0c16) (w 0x1f1406f817f0026 0x89401e80db08f6 0x13427984810d06 0x8403e807b00b6))))) (q (q (q (q (w 0x1a8c26582f50172 0x36e10086a505ee 0x14a413d82830199 0x17f43b184e7095e) (w 0x118c283860b0c06 0x2e410086a50d1a 0x1a6406d86a106ce 0x1f640d640cd8112)) (q (w 0x1d6c341803d0296 0x16402e82730fb6 0x1a1c0a480b900b6 0x1a9406686a3110a) (w 0xe4201ec68d0402 0x60434740cd83e6 0x80c01140db807a 0x1efc011c6870292))) (q (q (w 0x37c08f877e81bf 0x2e4044805900ba 0x36c351803d0d1e 0x37e10086a509a2) (w 0x2bc24381cf02fd 0x194c1cb84730d5e 0x4c1b882c705c6 0x16c02580df0022)) (q (w 0xf434780d50042 0x4610086a509a2 0xf434780b90045 0x332011c0db0d46) (w 0x15ca06fc371058e 0x47e01080df0c82 0x1a0c08f86bd0eb5 0x374114817b02ea)))) (q (q (q (w 0x36c35180110046 0x1a9402d805900ba 0x4601e868f0402 0xc4a011c21f0d79) (w 0x120c34985bf0282 0x1f403b804d10f2 0x114c15f81ae81b7 0x47e28186050fce)) (q (w 0x88c0118683090e 0x1f403b80db0d46 0x1a44051803d0d1e 0x9c18940238022) (w 0x11cc3fb82e307ca 0x8403e8077009a 0x1fac43b41418112 0x1a0c0a585030c0a))) (q (q (w 0x13f41118141090e 0x1a4401e868f01aa 0x1a9401184d10022 0x89c1cf41538402) (w 0x28c0f48585101e 0x44348821f0296 0x11cc16788790d26 0x1a3c0a986a30906)) (q (w 0x8c2688021007a 0x8620aac2010d4a 0x52405f81fd10d2 0x57e36f815b8d0e) (w 0x1a4c23981550d06 0x54c35188790906 0x1a94010802309a2 0xf434780b90402))))))) (q (w 0x1a4c05c815e8047 0x54e01e868f10f2 0x56c241822d0a19 0x1a1405c802108e6) (w 0x21e434984830046 0xaac03d0d1e 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,14647012050793696116740),(1,1121516718034296976),(2,569519521387309359252769357974),(3,9408708772936610529430),(4,927837191354343568),(5,927837191689978000),(6,927848737300267152),(8,127007888384025),(10,1080970574069645424),(11,1387139475112747028),(12,693326213760490889654728597524),(13,22817710085),(15,11953868503918762827842),(16,1859729),(17,127003324227609),(18,1540282755446136863),(19,116561924366530),(20,106663500726279),(21,92369178460297),(25,106663500726409),(26,106663500767378),(27,106663836401810),(28,109414427410578),(30,127003324391449),(31,1121523314097201315),(33,13423149193),(34,140204444623063),(35,106663500726277),(36,14610163604140780027908),(39,1541626550355567458638367574507524),(40,12175256455500821782597),(42,13691486352),(43,14942214005766452543494),(47,106663500832914),(48,106664373272722),(49,113812473921682),(53,27984830505),(55,106663500726289),(57,202317723713553),(58,207265526038608),(64,1950072933779144723),(65,7969948304130679447697),(68,1843345),(71,128658296758419),(72,2089281327771555914135819929124868),(75,120410819035284),(76,254429258714397746048813600232375155682338060789399556),(79,8120868937),(80,1058467972921311427),(87,810733705035423890),(88,64079857656643871470452882),(89,8781708642110328496273),(90,122060489056403),(92,127003324112921),(93,42206883551859567470766568871793246362),(94,71939609622206974423867429),(99,1481740908562669641),(102,1053959424887521425),(103,819740354534367378),(104,631414104577480327468514738322),(105,963870386419851410),(107,11364153700248353644600),(109,75264266387685237840814100),(110,8523301086195369517081),(111,1053959424283533457),(112,29319587400940850791129113),(117,1035941177617612999),(127,77077802659537873295491230),(130,98966248267922),(131,207263780880406),(132,128657424261157),(133,519997083632838187841879793751),(135,68310950437827287245439139),(136,589329282504743889796995547298),(143,579426063757846455056918847544),(146,193132549993065123368197554182),(147,544992186069606473),(148,864779649745649816),(149,1008894837821505688),(150,1008911880453079196),(152,1878024136908111907),(154,12081062053),(157,66525017317417),(160,614090199132145385062737838225),(161,973043842424403098267788902404),(164,1040411232341254169),(167,10773132750418941878306),(169,9187518989634028838937),(170,1121527164602294297),(171,12080971941),(174,1612349146650714147),(181,10846928735012546469922),(182,1540348184710225990),(183,77078208528439338775928977),(191,819750800968704162),(193,1035927981531652258),(197,106390158108042179646234701),(201,972894631192232083),(203,128657424294033),(228,1369121227842879528),(229,120410819125402),(230,131954281685166),(233,129206710608035),(240,9408897926320587399322),(246,972894631192232084),(247,927837191354384408),(250,1351801),(255,1121515618656460869),(256,1187967),(260,195726492704853),(272,864790095776915513),(277,7969817698090406297745),(279,1724175668055445663579429754945540),(281,8120729656),(283,136903694672025),(284,9187564044874977255511),(285,1121523314298503313),(287,107602921246796438255575161),(289,101716168220817),(293,122060489244816),(295,93703115272956085101797432),(300,23891075107),(308,1148548761762881719),(310,112162736873616),(315,15772065936),(336,1540284404982276118),(337,1932084926770348099),(340,1121516718034206864),(345,1148522920622325905),(349,986405429336031376),(351,1603410124768157817),(354,12027664488512367419458),(358,1076469725167599760),(361,927841590474686518),(366,1040435979809480854),(367,68312389428000567846273219),(374,963883583378350274),(376,1035945575865450695),(377,1035945575865442498),(394,8120606761),(406,1585320401457225760),(410,13624737989),(416,11437373169657520111641),(423,15772164240),(433,207261700366356),(434,140203236270255),(436,16108044445),(437,1080987069898670284),(447,140202632290463),(453,3791258727433200855252494780795425303132422148),(454,1148547113099509926),(455,16174768272),(458,927846537807249552),(475,128655344173108),(477,69521093868668615327776962),(478,102265185853586),(497,959373385271623826),(502,873801144262352950),(510,15772115088),(511,136904768413865),(521,767615921053957537299698221109),(522,999919527893590163),(527,140203907621071),(532,136902687924377),(533,15771861136),(539,131399760617552),(542,12987016787982039982109),(555,2916357),(557,1603328201755893801),(561,140197464318009),(580,986403780672577683),(596,16174817424),(608,1187892),(614,140203907309743),(626,14499438098204019703812),(629,614085967338297851005363200147),(632,13691789456),(650,101167351865470),(655,1769983929903431738),(666,1531333834200227860),(667,23891451981),(668,120410617757855),(670,15089787958356128956422),(672,106664776065169),(674,1482897),(675,3547445),(676,28412966877249369411067929),(677,16174514320),(679,195727298011209),(680,64685390491119909361361041),(681,1819523525804507194),(682,14942204997467551956996),(683,13423386818),(684,2292152470062705267505270049783812),(686,3514711),(688,1612349146651091017),(689,3186987),(692,129206710583459),(693,3219749),(695,3350833),(697,106663500726417),(700,3187015),(702,8781690634857503539346),(705,873800593164091450),(707,1657386791789469744),(709,7971828802781407846060460454576132),(710,589330491430527478378198753424),(711,1540300898059345942),(713,23891189801),(716,873790697559441448),(717,1035934577795940454),(718,534854781291855223646099546248),(722,197369921388624),(727,3481929),(729,3187019),(732,873797294629208116),(733,544986138151419924),(734,3449173),(736,999919527893917855),(738,954879131560091793),(739,463922444504834121),(740,3449175),(741,7600842276523591581840),(742,900826588974825544),(743,7600842271575050961040),(745,1053948976305422442),(747,3514721),(748,1144020968852832382),(750,124259512541362),(751,3449189),(755,13208377722364716834889),(756,963886330949124247),(757,3449191),(758,495452590168531014),(760,3416427),(761,1116999371088609400),(763,60755311598650549368701076),(764,508967237542649929),(766,3481969),(767,1008912980031717472),(771,4464621025928227291209),(776,106665514123410),(777,954869784503271508),(778,963876983758012502),(780,900826590115070006),(782,128657491050555),(785,13691691152),(786,6789217068525479542932),(789,9187455922746370064529),(790,15235350725),(791,9408961006405942976657),(806,1071984270166769859),(810,139650056806452),(812,8781690634857772081315),(814,8818561578617231671459),(815,1008928922883293336),(819,186923486978125),(821,136903493427353),(823,981897980142665818),(824,193520556818449),(827,17047576702),(828,2080827),(830,1693459025088544889),(831,118780540864369113610452996),(851,927847088032825488),(852,1396146674501820463),(854,188181697009966716149051817988),(859,7379454296350136082472),(860,8523251548799699968169),(862,66524212011049),(870,14228742341),(873,128656686538949),(874,614080526323379183558149144696),(877,1657386792662081613),(879,1121523313090568337),(904,1148539964126404752),(907,2089303614319446410256819423412228),(922,1035933475935232111),(923,126456320319590),(936,510089935508051612032952303656),(937,864791196093849657),(939,14462598659850004201478),(941,927840490963058740),(942,68312389428000567644946627),(943,227056533954630),(945,3383607),(946,4464575970687949660201),(950,14351864145614343290884),(951,1612350796187099174),(952,98966449619093),(953,14499483139698522718212),(954,15033917536),(955,129206710624419),(956,124259512279187),(959,129208120131762),(960,1531274456545533981),(961,1531277205324603421),(962,3481957),(964,1544778657552711748),(965,3481959),(966,120411020501140),(969,140203907596495),(970,127007687327907),(973,140203705983151),(974,7010605019008228155546),(975,22951944199),(979,382846104259436585),(980,3383655),(982,66524212011044),(983,1148550411701772433),(985,1612476689999913039),(990,75264229494198190269325506),(992,9408825884121859932310),(993,544997684701429816),(995,3758530601),(996,1121515067961417897),(997,3416405),(998,1053969321632612458),(1000,3514709),(1001,8265069193209423577184),(1007,1058466323049767066),(1010,3514649),(1011,3416421),(1013,3416373),(1014,1540282755446136857),(1018,17115575191167699038926681480905146372),(1020,140203236507855),(1021,1612358493171146790),(1024,9187302805307043135638),(1025,8080529691030267969683),(1026,8781690634857772146851),(1027,463918595072901142),(1028,8191340772507713495187),(1029,23891189805),(1031,3383639),(1032,2924855),(1033,140203907703006),(1035,136903694655641),(1036,991268),(1037,8560329661437868187673),(1039,8781695141208057831625),(1040,140202632290487),(1041,1008928924963709084),(1048,122060489269402),(1052,1540287703718486089),(1053,5704810516),(1055,991300),(1056,23891451977),(1063,14315015698961427202052),(1067,8080624266071344644251),(1068,66526158331960),(1072,136901614051473),(1075,128658297348243),(1077,1612349146650828835),(1078,1148497627693129781),(1079,1693493657355624501),(1080,12986944728738600034325),(1081,140203505017022),(1084,1121523315238314129),(1090,1148554807130644625),(1091,2916549),(1095,495452590168531017),(1103,140203907670238),(1104,12101573072443377524806),(1105,140203505017054),(1107,837767947586076827),(1109,9408681751339450286230),(1110,124258908332215),(1111,8634076146023695745178),(1112,16174456976),(1114,495452589698654276),(1115,116560715669588),(1117,37387153874985),(1119,9150512897751291920504),(1120,128657222451259)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1799776,get4 s1799776 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1799776 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x5fc1868013004d 0x16c026823b08e2 0x120c008807d00ee 0x9e0aa803d0d1e) (w 0x5ec0e7822d0c49 0x8c342802701ba 0x55426880db012a 0x1a3c00882010d4a)) (q (w 0x204422c4027807a 0xc3405f82b703fa 0x1f240a986870212 0x1f403b80270dbe) (w 0x120c01186850172 0xf434788790d26 0x804352815509a2 0x1b7c0a4868681b7))) (q (q (w 0x47a013c02701b6 0x1dc40d814109a2 0x80435280d500fa 0x1a8c008803d0d1e) (w 0x11ac11f40db804e 0xddc2b9411f88da 0x5ec0e7877f06f2 0x4e409980b08283)) (q (w 0x504128817f001e 0xf9415f805b049e 0x1f403b847b0616 0x3e35180890042) (w 0x1a4c06e83410d0d 0x1d8c05c82e708de 0x1a0c11285030c06 0xf434780db090e)))) (q (q (q (w 0x3a058c0270d46 0x1d8c08f80b1110e 0x181430187e70fd6 0x121c34182250a06) (w 0x1a1401386a301b6 0xf434780110046 0xab4085400f81aa 0x1a4c179839f055e)) (q (w 0x1a6402d805900ba 0x149a008c2cf0112 0xb842a084fb075a 0x8e10086a50042) (w 0x2642a681210031 0x164c22a814d0b16 0x1f2c328806d0c4e 0x28c00b860d0fca))) (q (q (w 0x1a6427f86050fd6 0x8c3ad80178112 0x12ec008820905ea 0xb3c232845f0362) (w 0x1e2c02d805900ba 0x13fc301880f0c16 0x66348800f0d36 0x108c33783fb0b75)) (q (w 0xadc18583e50a4e 0x16c02c805d08a6 0x1a9406a807d00ee 0x28c00c84fd0402) (w 0x14d404486990d22 0x13fc30287cb0146 0xb1200cc4c10d22 0x15b41f285790736))))) (q (q (q (q (w 0x6940c3814f0616 0x1a3c15b82bd06be 0x114c27384e904b2 0x1f403b84551082) (w 0x1a442fe84fd01aa 0x1e2c22f82cf08c2 0x22434c84ff0c16 0x12bc0f1800f0d36)) (q (w 0x6a400b40238032 0x210427384e906be 0x182c3c584610bfa 0x1a6c044869909fe) (w 0x12bc011875b001e 0x16402e86910032 0x15bc0e4401780b6 0x6a400f80198b46))) (q (q (w 0x13a40a6829f06ce 0x164c22a845309ce 0x17f4230845f0db6 0x1a6c27f860b0f16) (w 0xe040448699001e 0x104c3524017802e 0x1fac34680238402 0x13fc30187630c0a)) (q (w 0x1643ad8017095e 0x118c2a2805d00b6 0x1d6a00bc2010d4a 0x22141398687042a) (w 0x1a3402d805900ba 0x143c0b7818e804f 0xf603d80770a1a 0xc3440382d70d1d)))) (q (q (q (w 0x7fc34982f3017e 0x60c0c680130a16 0x1dc02d805d02b2 0xadc007869b00fa) (w 0x64c057406d8d0e 0x1a3c160869103da 0x1340c8862b091e 0x1ee03d80770096)) (q (w 0xf403d823500d9 0x11542298683027e 0x16402e875b0b26 0x35410086a500b6) (w 0x5e00b86a30a8a 0x123434185930981 0x114c08482b70626 0x1dc2a7868f08aa))) (q (q (w 0x5c35084a700fa 0xadc1dd830a80db 0x17422a84530212 0x129c06f807d00ee) (w 0x149c257888e80f7 0x1a4c337842d080e 0xadc066836d06de 0x129c03d868f08a6)) (q (w 0x1a6402d805900ba 0x1a6c10086a50112 0x1b400b86a1001e 0x1a0c122803c801f) (w 0x1d6c0f287c7027e 0x16c02c805d04e6 0x9c00785e50a8e 0x1a8c34682010d4a)))))) (q (q (q (q (q (w 0x3c3c2860b09fe 0xdb416b8692801f 0xadc34880cd02da 0x18143f384531082) (w 0x129c27f8603101e 0x1a1c065822a802f 0x1a0c2c981630d0a 0xb3c008848d08ca)) (q (w 0xadc084830b0626 0x5c347845308aa 0x180c3f3878b101e 0x1dc27f86050c16) (w 0x129c007868100fa 0x21bc3ad401188ba 0x151402d805900ba 0xe4427c80bc802f))) (q (q (w 0x115415b86910212 0x18143f384531082 0x1a3c26584a7002e 0x80435287af08fe) (w 0x1542008c0110d36 0x2b407683c103ea 0x1a0403c8077047a 0x5e04f8691001e)) (q (w 0x9e405980d7072d 0x12bc22982b70046 0x1fac2fe876309ce 0x181430586030fce) (w 0x5c3ad886d0a0e 0x12c02e809f0d22 0x3c340805b00b2 0x22434c86a106ce)))) (q (q (q (w 0x1a8c008804d095a 0x1af2008c2010d4a 0x5e10086a510da 0x1a8c00886830982) (w 0x8e10085148023 0x8c069837d0829 0xe8415084050cde 0x141c3498603101e)) (q (w 0x17dc07680b70792 0x3c340807900ee 0x1d6c43680890d32 0x17402d80590a8a) (w 0x1402011c2010d4a 0x1643ad802786c6 0x8c04a805d00b6 0x1642a2875b10da))) (q (q (w 0x804352805d00b6 0x1b62aa85528047 0x3c34082430045 0x8c00b86828047) (w 0x16c02c85450eb6 0x1a8c008868f00ba 0x5e1ba87c08023 0x22140e781d704f1)) (q (w 0x4410086a50096 0x12e10988ba8047 0x12c34181350079 0x20c1ef868f0582) (w 0x1a3433582470d22 0x16c02c805d0eb6 0x1a94008800f0d02 0xf601186870402))))) (q (q (q (q (w 0x39c07683cb01a5 0x8c03c807700b2 0x4401e824103aa 0xf40f8800f0d02) (w 0x34c15982068047 0x39c1e5816f011a 0x164124850f0a1a 0x3c340807900ee)) (q (w 0x44011802109f6 0x21ca01ec2010d4a 0x23424a80d30566 0x143407383cb07be) (w 0x1e403b80590a1e 0x8427d800f0d02 0x4402684ad0046 0x151401e82010d4a))) (q (q (w 0x44007868110c2 0x1714335868c807b 0x3c3408545007a 0x44011802109f6) (w 0xdbc27780fe807b 0x1740cb85c50a16 0x8427d808900b2 0xf402284a70046)) (q (w 0x12e00882010d4a 0x8e411b85e901d1 0x1e403b80590096 0x8427d800f0d02) (w 0x11434984a70046 0x4410086a5007a 0x8431788168043 0x3c340803d094e)))) (q (q (q (w 0x3e10086a50022 0x81a008c13902fd 0x172a010c1d70512 0x3c1ca40238016) (w 0x34005857c807b 0x207c022c00f0012 0x13600786a68097 0x2c004800d0b35)) (q (w 0x111c3e64059801e 0x17604580ce80b7 0x196203bc34d01d5 0x1c409240798896) (w 0x1ee10a854880e3 0x8ba03ec0310fe9 0x740274083803a 0x13e10f80e0803b))) (q (q (w 0x6fc011c00f0045 0x23602081948113 0x137a04cc1b30329 0x1e2441c409f8382) (w 0x2be16b82c106ce 0x149a058c4d90a51 0xa3c05840b389ae 0xd24199836a8173)) (q (w 0x3c00485ce817b 0x33604580f88197 0x22d2067c14b0d65 0xc8c17640d58582) (w 0xa1c142875a81af 0x37602083e481b7 0x37e0b18167029d 0x332070c51b0d9d))))))) (q (q (q (q (q (q (w 0x137429740cd8226 0x26c077808081d3 0x20e2040c77309ca 0x26e2f7855d081e) (w 0x9da075c00f069d 0x6e40d040ed801e 0x24006858281df 0xfc207fc00f0016)) (q (w 0x1d42084c35106ea 0xfd2085c00f001a 0x9c412d8055063e 0x3c215411f801e) (w 0xc241ef802a8243 0xae0078483061a 0x22fa092c00f04d9 0x4ce0078425084e))) (q (q (w 0x4d6007800d0da9 0x34005803908f1 0x4e600780230012 0x1520a0c00f07f9) (w 0x3c1664055801e 0x52e00784a88293 0x1c420a9c00f09e1 0x3c2a54155801e)) (q (w 0x57e00788b082b7 0x22006c00f0019 0x3c0054009801e 0x59e007858c8017) (w 0xaa20b6c00f0575 0x3c125416f801e 0x5fe007862282eb 0xe3a001c00f0005)))) (q (q (q (w 0x9c402a400f801e 0x60e26e85288303 0x1bb20c4c4ab02fd 0x1b620c6c51b0a32) (w 0x1520c7c6ab043a 0x20c41f880f3063e 0x41c27f419186de 0x64e0e68194820f)) (q (w 0x34004800b0c29 0x6861758038832f 0x6b614782910019 0x17a0d7c4cf0a51) (w 0xa4402641b183b2 0x736366830c8367 0x9a0e7c4d10a5d 0xfda013c397012a))) (q (q (w 0x72e1b781cb0da6 0x34a050c37b0141 0x7e2045c1130116 0x82c16940d38122) (w 0x1b420eac211042e 0x766360874d062a 0xfd20f2c5130e0d 0xc1c1c941e9884a)) (q (w 0x3e608080f883db 0x406148828f0015 0x7c608e811507e9 0x7ce145828d0015) (w 0xbb20fac19b0279 0xdf403041fd8752 0x21407c41ff86f6 0x1be428d874a810b))))) (q (q (q (q (w 0x145c28986f281f3 0xdf403140f981f2 0x10941f8820186f6 0x8160b1876e8407) (w 0x442103c0090029 0xa941764111890a 0x18a105c3030413 0xa4a109c6d3054e)) (q (w 0x179c384421580d2 0x86637f86fb0e0a 0x11210ec5170e9d 0xf2c02e421f89c2) (w 0x122202ec3b90762 0x84c1f8422386fa 0x2140f64213816a 0xdbc1f883f3066a))) (q (q (w 0x13fc1c2872883db 0x178c3c287d10c16 0x74e0e9805e844b 0x32a10dc21b0ec9) (w 0x109400642278232 0x89422942298516 0x8ae4048062844b 0xfc40f680670da5)) (q (w 0x8b619a83f083db 0x1e3408bc1170109 0x45c1fb422f8396 0x19e4372423987e2) (w 0x8f628b86e48477 0x7b40e581170725 0x13740b9847a822f 0x6c60ed81b083db)))) (q (q (q (w 0x1d220edc5170de1 0x1fb4355423f8a36 0x180c40786d90dfe 0x15f2120c70b09fe) (w 0x1bda121c04500f2 0x19c434b424b847e 0x13e432e81fe849f 0x13e40bb820e84a3)) (q (w 0x1bbc28d873a82ef 0x8c0bb803684b3 0x1b4a0bbc4f9041e 0x9b61f983f7084a) (w 0x1c2213bc103114d 0x44c1fa427d8e6a 0xdf40bb41138236 0x33606683f28237))) (q (q (w 0x5de01180cb0419 0xfd20fac1f50015 0x7d2106c0f50836 0x744225815102e2) (w 0x67e0cf826682a3 0x184031805f043d 0x16e409d859883a3 0x7740e8413b8be6)) (q (w 0x87e28985d883eb 0xa561a9835708f5 0x99a14fc1df09f5 0x7740cf42a181ea) (w 0x26e04d8560833f 0x17e2153c1ed092d 0x86438342a98966 0x109c0c1800c8433)))))) (q (q (q (q (q (w 0xd9c38742ab884a 0x3d41fc42af8e42 0x32158c37b001a 0xc8403142b38642) (w 0xe5c05683e88573 0x32c00240ad8722 0x1dc1dc4005801a 0xaee0eb83ec80ef)) (q (w 0x18a09ac0090269 0xc7402a42bf85be 0x98419083f880ab 0xb1621287928587) (w 0xeca101c2b90405 0x22ba15cc3b9060a 0x25a163c0670836 0x12fc37940a98152))) (q (q (w 0xf543b842cb8de2 0xbc23242cd812e 0x1314230402f8062 0x24085416182c2) (w 0x113c0ee81668217 0xb46031832682cf 0xe4216ac36f02e9 0x219c14f42df86de)) (q (w 0xbae00687d285c3 0x57c08181cb012d 0xfd2081c4a702b6 0x7ea0adc3f110ae) (w 0xf541c8415f842e 0x115404184528397 0xbd611c809685df 0x9bc0bf833d066e)))) (q (q (q (w 0x9ac0b6417f86de 0x27604e808285ef 0x13a20b2c16508c1 0x17f425e84610352) (w 0x2430941a98f16 0xbe614681f3001a 0xbf614384270a59 0x25a17fc4230a4d)) (q (w 0x59c0304301810a 0xae403b43038516 0x108c08c811507f2 0xb1429584cf000a) (w 0xc161ba842305fe 0xb1429584cf044d 0x89e1ba82ff0572 0x1b9415cc51b0e0d))) (q (q (w 0xc12183c4a705ff 0x1baa113c423044e 0x146c07f43058a36 0xc0618088308617) (w 0x20c404b81150109 0x20640d284e8810b 0x137a040c7570102 0x114a189c06700ca)) (q (w 0xb3416f4319865e 0xc8624f83f4859b 0x852147c28f0a5d 0x146c372421580ce) (w 0x27c1a8815a864b 0x9d4293852b0626 0x146c3a3433185fe 0xa1414381348667))))) (q (q (q (q (w 0x276052809c866b 0xdfc09a40a5870e 0x27a19ec4d709b2 0xc4c17e41098212) (w 0x149c084852a85fb 0xcf619e85268213 0x27a0edc1db0e89 0xd062958527042a)) (q (w 0x14e19380530199 0x1c0a066c1f102b5 0x12e437d86ff0136 0x56e28b87448137) (w 0x8ea11bc3df046d 0x3e2193c0f901d6 0xda4066434581d6 0x33604f83510a56))) (q (q (w 0xd1e19384ef0a4d 0x14ac29380eb0199 0x1321a4c347064e 0x14ac14881c109ae) (w 0xd1c29580cd069f 0xd761a483270a4e 0xa4c08a83210a4d 0xd241ae83410643)) (q (w 0x149c29581c1068e 0x146c39f4347864e 0x1dc1fc43498de2 0xf1c00281150232) (w 0xd3c293400586ea 0xb14267800480ef 0x1afa002c5270a56 0xbfa08cc7190f4e)))) (q (q (q (w 0x174a1a7c14b1026 0xd021aec0ff0a36 0xd3c286852b0532 0x3ac1904299868e) (w 0x149c29581c10532 0x149c1a780cc8533 0xa6441080770a56 0x1bea066c0f900ef)) (q (w 0x12b214cc7030bf2 0x19dc0664321866e 0x3ac11e407780ee 0x1c9203bc077019a) (w 0x5a423040cd8a36 0x145c386423d8986 0xe7c20683168683 0x592151c55d0546))) (q (q (w 0x1dc3854165897a 0x1d5c0b2876c862f 0x1d3a0b2c773109e 0x146c3a48517067a) (w 0x97612e8276867b 0x7f2028c32900a1 0x13d412841fd86a6 0x9de20c852684a3)) (q (w 0x8a2194c44b1009 0x13641814229823a 0x46e1bd811a8607 0xb7a15fc201057d) (w 0x13dc0fa422f845e 0x75601181d483eb 0x34a08bc1170721 0x34e0fd80c50186)))))))) (q (q (q (q (q (q (q (w 0x7520fac1df03e9 0xdbc08b41d58196 0x1dcc33f8780822f 0xc5a1a7c6671016) (w 0xc5e03b86f7067a 0x184a19ec48f07fd 0x2e415c435f8016 0x1aac026807b0db2)) (q (w 0x109437e84050dfe 0x1c621b0c317084e 0x171c38d43638a36 0x3400585cc86db) (w 0x1ac2c843718012 0x1364294827b03f2 0x146c10881630e0e 0x10a428786d90d6a))) (q (q (w 0x2bc37d83df046e 0x1bfc3818709009a 0x1014212842706c2 0xd0418b83070dfa) (w 0x31428f875680d7 0x1ae03586e482c7 0xc1e004800d06bd 0xa1429484d90199)) (q (w 0xb4a1afc6e9060e 0xef20f7c1ef00f6 0x944047c3f7011e 0x9140a98157066e) (w 0xa1429481b5053a 0x7bc0cb424581d6 0x91426f85290506 0x78c07582750cbe)))) (q (q (q (w 0x7be2138425080a 0xdc214ec2850161 0xb5c1b14361815e 0xa1429484af0bda) (w 0x91c28783df01d6 0xd8c1b082ea86c7 0x91c28783df06da 0x14a426c88c086c3)) (q (w 0x7bc1b08197050a 0x1094213835f080a 0x9d409541ef8296 0x1b9a095c1e3048a) (w 0x91c28783df015e 0x1bd437780ff0256 0x10141af81ef0dd6 0xd1421384250296))) (q (q (w 0xd22035c31700d6 0x1c14142852909b2 0x56c212842700b2 0x1ae18b806b0de2) (w 0xf64222829b0a1d 0x10641a28340815f 0x1b9a07fc31700d6 0x54c06a833b015e)) (q (w 0x1be437280eb0596 0x106407f86eb0dd2 0x10640ed831700d6 0x1c2c035c31700d6) (w 0x146c0588748815f 0x8742128133066a 0x1ac37b8317015e 0x2c638b876e815f))))) (q (q (q (q (w 0x2bc36280ed0571 0x1ad410286d881ff 0x3fe07f86e48257 0x1d6c29484d901c1) (w 0x1b0c212842701b6 0x9cc361865500ee 0x8fa057c0af01fe 0x3fc05786f701d6)) (q (w 0x1dc20c8654815f 0x106407680f881c3 0x38607080ff80ee 0x38607080ff0d85) (w 0x3fe27e800f015d 0x117c36d82d9003d 0xa2c17c401f8ac2 0x113419184a482a7))) (q (q (w 0x56e26c819d0606 0x1320cec3230561 0x7820edc28b051a 0x56e0ad81df01ee) (w 0xc343f2803b01b1 0x27c0fd834b0b2a 0x14ac189814904f6 0x20ec20282b70a4e)) (q (w 0x84405f80a300f6 0x10a428686d90d56 0x35437d848f067a 0x1c1438487070962) (w 0x34443387788077 0x5640eb8289046e 0x176c3d484610256 0x1bec01d86b50b26)))) (q (q (q (w 0x1c2438384b101aa 0x3fc37e87050dfe 0x1b1427e80af0282 0xd9c2d285e68077) (w 0x75c40040bf8962 0x1f9c3e5834e81a3 0x36616b88a081ab 0x1c5c0ac80d10db1)) (q (w 0x17ac2c787fb016e 0x34634586370b92 0x202c2f2854703d5 0x48c21d412b829a) (w 0x4ac35641238802 0x28c09184e90356 0x62c29184290d56 0x3442ea85fb0c3e))) (q (q (w 0x18dc27e80af030a 0xb6416d809b0d16 0x1c3413e840f0bda 0x1c2437e87030076) (w 0x26e37f870501fe 0x1243ab80c10001 0x1e0c2c7816102ba 0x17ac405845b069e)) (q (w 0xb6c2ef85bd0b92 0x620785ed05b2 0x163c3c1810d0ab1 0x6ac0e3880f0fa2) (w 0x139c27485db0bc6 0x17ec30f85230b26 0x103c04d86b50002 0x1994345870904fa)))))) (q (q (q (q (q (w 0x1bfc38687030c6e 0x1bf407f803b0e0a 0xa3429540018d8a 0xb6422f403b884e) (w 0xb4c15d88aa8093 0x26e011800d0196 0x13f4057826f0001 0x28e13580ae8003)) (q (w 0x652000c00109fa 0xa6438440d1836a 0x4360f2870c81ff 0x3fc37e41238282) (w 0x48e091823a8257 0x1c520aec0230325 0xce41b541619082 0x15a20c5c311061e))) (q (q (w 0x1741fc419383ba 0x13c362419586ea 0x13e37d86ab0d6a 0xee2091c26b0245) (w 0x23a01ac039006a 0x48c193408f8642 0x5241a881948357 0x14ac01d8289013e)) (q (w 0x1dc21185270282 0x27e00081ab0846 0x142a0cac2810a55 0x108c04f8227000a) (w 0x4a2000c0010356 0x110c21f820d07ba 0x9c40c0833b066e 0x464367400584d6)))) (q (q (q (w 0x38204fc5130e4a 0x77c401406b80d6 0x13f4091806a81c3 0x1403b406b8002) (w 0x4035841700ef 0x123c124808c80d7 0x420c8076811b 0xdc23b400180d6)) (q (w 0xd5423b406b85da 0xd34239407788ea 0xfc035411986a2 0x11ca035c48505da) (w 0x3d4091c4770112 0xfc41f98129855a 0x121405a806b06f6 0x6ae450871880d7))) (q (q (w 0x2095c4af0255 0xaa42e6406b80d6 0x176400a85ff0c26 0x786225844900b6) (w 0x1ae000806b016a 0x7d20f1c2350d71 0x13ec1f883f30252 0x1aac207807a8253)) (q (w 0x1c0c38686c50db2 0x54404686fd0dfe 0x11d42708065036a 0x4a41bd81d102e2) (w 0x1ac24280b50282 0xc3203dc00103c6 0x84c01c8033017a 0x111c046c0b507e2))))) (q (q (q (q (w 0x1ec27a84490896 0x1ae000848500d6 0x11ec12181370541 0x944137815680f7) (w 0x74403d815189c2 0x5d427c837b05da 0x40a080b500d6 0x4dc150813882af)) (q (w 0x5440bac47502f2 0x4a427c837b03a2 0x2d40a081570906 0xaa094c06b0002) (w 0x84c0f08039017a 0x112427a80b507e2 0xae00084470896 0x1382035c06b0252))) (q (q (w 0x4a623b8473037e 0x134c050816700c5 0x4ac2394151816a 0xcec1ac412b8002) (w 0x55e03581810636 0xfd4087c25f021d 0xfc0ab846d06a2 0x5440fa80630256)) (q (w 0x9bc03580b50002 0x84404f870c807f 0x27e03b81710a1a 0x27c242846f021d) (w 0xfc1a683f504de 0x54405a81f500c6 0xfc201fc00100d6 0x1a4033837b0566)))) (q (q (q (w 0xfe035803f013f 0x120c02584d30219 0x40348067007e 0x2d4031403f80d6) (w 0xfc087c4490896 0x17201fc00100d6 0x13ec45681dd0342 0x1124225803480bb)) (q (w 0xdd405a83f300ba 0xd201fc001007e 0x23201ac00d0016 0x111c01581e1090a) (w 0x427a84490896 0xba43ae402b816a 0x1cec0d5874680bb 0xfe135803e80d7))) (q (q (w 0x4ae01b803908ed 0xa7a01fc00f007d 0x9841f9415186fa 0x5040e8415789f6) (w 0x5440ab816786f6 0xfc08f810c82af 0x6860e084e082f3 0x11d401e827f02f1)) (q (w 0xfc000811f0342 0x60419b83f482f3 0x120c176824301ea 0x177408f81a102f2) (w 0x5440ab801303ba 0xae015803f0002 0x48c01e814908e9 0x13ec1618062823f))))))) (q (q (q (q (q (q (w 0xfc015820102a2 0xd441a683288293 0x55c12d83f482af 0xac0348067052e) (w 0x9ac01f81490002 0xfc0878000807f 0xae002800f0056 0x8041f7817b0175)) (q (w 0xfe034806709f2 0xfc27d88ad0021 0xd4c1ab8473090a 0xac0008069052a) (w 0xfe0d182668023 0x70424182ed00f1 0x2c0cd8267023e 0x97418e83f680cf))) (q (q (w 0x54427d81d10302 0x1c9205dc1410002 0xab429c406b80d6 0x54402f8129021f) (w 0x4a600880bb0002 0x1384094810f0221 0x19407a805f0fbe 0x54400888ad0176)) (q (w 0x40a881670002 0x5d43de807a80bf 0x19408e819f09c2 0x1e542ee83ef00ce) (w 0x54402f801303ba 0x3c01580010022 0x87c02d401184d6 0x88a015c44b0892)))) (q (q (q (w 0x440158181066e 0x106400240118002 0xba423940058022 0x3a4006402b89b6) (w 0x16e095802b023e 0x12bc2fc808d0b99 0xe401b861308f2 0x112422380150bfe)) (q (w 0x44000805b09ea 0x1fe40084037800a 0xdc005805b8002 0x17e14580e8806f) (w 0x4402f87f90011 0x12bc2fc40678002 0x1141838371002a 0x17c02d800d05d6))) (q (q (w 0x1403380010022 0x142338526800b 0x1600084830022 0xdc00287f90015) (w 0x44000805f00ce 0x184171864c800b 0x13740ba403789ba 0x112c0ee800b03e6)) (q (w 0x19e145818280b7 0x140008425009a 0x137403c40058022 0x4e009800b05da) (w 0x4e2002c26b0009 0x11f426682c50996 0xec0088001000a 0x135425240058022))))) (q (q (q (q (w 0x46415681228023 0x1ee176812280f3 0x25a046c4250ff1 0x5ba05dc36f04da) (w 0x4141cb410f81c2 0x4161b7817f0006 0x43e0dd81c1021e 0xe1eb800305bd)) (q (w 0xa2c0b7410f821e 0x412087c10f0a52 0x149c21380030012 0xe087810309be) (w 0xe001842505a9 0xe001814102dd 0x854149803d0131 0x57404480d08133))) (q (q (w 0x2400680328113 0x416212819081a3 0x43e21284270019 0x1b142c986b70d75) (w 0xec026411189ce 0xc02f82f7011a 0x4a62248062823b 0x19c21384250099)) (q (w 0x5bc08e800305ee 0x19e3cd81388007 0x1ea08ec2ab0c21 0x67203dc425084e) (w 0x77c082857d021e 0x1344223819302b6 0xfc2082c36f0efe 0x149408e405380a6)))) (q (q (q (w 0xdbc1cb80a700ce 0xfa4212842700b6 0x9ac16f80030832 0x464225820280cf) (w 0x19e03382d48233 0x48a015c4490055 0x109421382090c5a 0xdbc033822d00ce)) (q (w 0x1c0c2c386fa80cf 0x13fc30585fd0e12 0x9940e181c50e16 0xab41fb836509f6) (w 0x5cc26e844903da 0xdbc1458067092e 0xe4208ec0030832 0x18407b80bb09d6))) (q (q (w 0x4c20c836f023a 0x4760018427084a 0x85c0a686a90d59 0x1d6c18c84ed087a) (w 0x1f9c2fe87630bae 0x182c301860d015a 0x206430384ff0c0a 0x54037804706ce)) (q (w 0x26c00482eb06e2 0xdbc08e8133021e 0x109c2128013080a 0xc24b81850832) (w 0x7b4087411d80ce 0x474105862d0aae 0x10940338003092e 0x3407a83f280cf)))))) (q (q (q (q (q (w 0x17c1b7844900ba 0x7741f1405d80ce 0x112c19b82d0823b 0xfc405a811d09f6) (w 0x8b402e806706de 0x3e007806706de 0x17621284270089 0xbd2007c105001d)) (q (w 0xdbc0fe82a5055a 0x3c001822f054e 0x184275809680cf 0x19c224862d022e) (w 0x4c20c800f0006 0x13fa033c425084e 0x10dc099407580ea 0x75401341058006))) (q (q (w 0x13dc31680ad0b72 0x541b3810500ba 0x43c17583710012 0x4c1b780670266) (w 0xc20c8425084e 0x1e415282f4804f 0x3c1b7807b0246 0x19e0138427084a)) (q (w 0x39c10882330e15 0x22c15b80f11046 0x5f404b80bb0086 0xd9423c80a702e6) (w 0x109c00984dd00c2 0x19c22482ed004e 0x3c11783e9084a 0x41203cc0030832)))) (q (q (q (w 0x4e4004801506ce 0x109c21282eb06e2 0x19c22480790832 0x9c21284270026) (w 0x442009c2d50206 0x181430587e70bfa 0x9c33e870a804f 0x6e4439402783b2)) (q (w 0x21ca008c4470022 0xc8c176838d007a 0x1094213805d0022 0x4600984d1088e) (w 0x441168085039d 0x3e009800f06de 0x3e007842305a9 0x47405580550569))) (q (q (w 0x25c16f82e107d2 0x1064001836f09f6 0x3c211842505e2 0x180c258875e8023) (w 0x13fc16b85d3002a 0x1d3405f87428027 0x1c7439887490e7a 0x108c20c883f007b)) (q (w 0x4415b8003001e 0x2400983708023 0x7cc0998059032e 0x109421182290516) (w 0x2240134013884e 0x1244294826b095e 0xfa407280e3015a 0x10941b780970722))))) (q (q (q (q (w 0x4c20c8423084e 0x862009c00f0006 0xf427f860b0f16 0x443168012804f) (w 0xc0b680268023 0x4420c8423001e 0x4e1b482788023 0x14aa008c1030021)) (q (w 0x4416a403d8516 0x1c1409386fe8023 0x3c20284230df6 0xfa4055812080ab) (w 0xbec15b809705be 0x1d3416b8367018e 0x1c7439e87430e62 0x3c202801100aa))) (q (q (w 0x40c00184230832 0x3e16a801101d6 0xdbc1f98771012d 0xcdc16683f68023) (w 0x37a02ac36f0592 0x12c43b784e9034a 0x1124225806080bb 0xad203cc4fb00cf)) (q (w 0xcac21c407b85c6 0x2c1ae4085865e 0x19e033807a8113 0x1560bf80550959) (w 0x3a028c34300a1 0x72c008405580aa 0x21c1f1401186de 0x1ec25084fa80f7)))) (q (q (q (w 0x3ac20282410eee 0xf540a082390646 0xc1b782df012e 0x1ee2118055001e) (w 0x3e03d8011001d 0x2a409281d30601 0x2841f8831f001e 0x3e03d805506de)) (q (w 0x3ac15b883f0e15 0xe0018055001e 0x3e265847f08f1 0x47a001c1030005) (w 0x19403481cf088e 0xe1c0f386c68023 0x1c8202ac7eb0f96 0x1e740ff407b82c2))) (q (q (w 0x114a043c4f907de 0x9a028c49b00a2 0x4c211879b09ba 0x1b2c2c986ba8027) (w 0x19c18e8180804f 0x21c0ef81dd00c2 0xe84336809c80c3 0x1eb404a8093016e)) (q (w 0xaf400e406780aa 0x3f432d86b11032 0x1fc07b805500ce 0x21c211840500f2) (w 0x10ec04280030516 0x121c11086fd004e 0x180c40786050fce 0x13fc30685d7049e))))))))) (q (q (q (q (q (q (q (w 0x89415b8061080a 0x76009828b0006 0x180c407839f0e3d 0x1b2c052881880ab) (w 0x20c40c40618ce6 0x3f4033c66d0d92 0x18421d8387073e 0x6dc23c82cf00aa)) (q (w 0x16c01b807f01c2 0x109c2128225003a 0x1f2c14584dd0026 0x93c301880f0c0a) (w 0x108c27f860d0bae 0x11e200ec003080a 0x121c0b9839f059e 0x18143f3872b004e))) (q (q (w 0x79a013c603101e 0x1fac1c186c50442 0xc37e84ff0c0a 0x19a02ac83f090e) (w 0x11e41678453073e 0xdc03f80e1036e 0x109c212805500b6 0x18143f3828b09ba)) (q (w 0x100427f8603101e 0xc20284230dfa 0x1374009801d004e 0x13fc30685d7049e) (w 0x7638584050846 0x9e40c851b019d 0x11e4167839f0609 0x203c013848702e6)))) (q (q (q (w 0xedc38384ff0c06 0x1bd2013c40509ba 0x9a01bc7470a36 0x92c00e80130846) (w 0x12d40284013803a 0x158c2d9838b0332 0x1e0c041884f0182 0xe7c1d0809d0eea)) (q (w 0x203c2f887cb0f3e 0x202c22982550c06 0x18143f384570a6e 0x1bfc40c814709fe) (w 0x18342eb824f0dfa 0x199c036401d89fe 0x191c39d87831016 0x1f9c290801d0e4a))) (q (q (w 0x175c12786050f96 0x1b1412a84ff0c1a 0x1dba00ec1a70e12 0x1bc42ba80c302d6) (w 0x1e0c28d867f0106 0x1e7c1d080a504b2 0x115c37f8147101e 0x206422985931016)) (q (w 0x18143e587e70c06 0x1bf427f860b0f16 0x13fc30685d7049e 0x7401b83b70e0e) (w 0x334374401d834e 0x10141f5801c804f 0x1c2c21180130006 0x7628d86ee8027))))) (q (q (q (q (w 0x1c1c009826f0649 0x1b5c3d980b08027 0x51440c40518de2 0x314061816500fa) (w 0x14192405585b2 0x133438380130006 0xd94009c707064a 0x6940c3801880b7)) (q (w 0x114c274876f003e 0x182c3f385fd0f16 0x12c427f88190c0a 0x1c9439387230033) (w 0x14200fc0030e42 0x203c28d86f105b2 0x109408d808e80a3 0x1861358285084e))) (q (q (w 0x2dc030826b00a1 0xe1a028c01300b6 0x199c02a840110e2 0x1cec39f86e10f66) (w 0x6c305878b00a2 0xe7c3cf86050f96 0x18430685d7049e 0x180c40783a1016e)) (q (w 0x10140d3801f09fe 0x9ac01b801300b6 0x4c14281af0026 0x4c1358304803f) (w 0x28c211801f0e5a 0x4c211800300b6 0x7e00186fc8027 0x1bfa028c8730025)))) (q (q (q (w 0xe34167805b873e 0x108c2028051037a 0x13fc301880f0026 0xb6c0b140518e16) (w 0x1bac36b839f0742 0x16a030c6610de2 0x2bc27f8603101e 0x1014211801302b6)) (q (w 0xcb40a1405b8006 0x1e0c12b80710262 0x1f2c3a986c501a6 0x3b43ab86d90c6e) (w 0xb6c16c807d0e2e 0xe843f680c3018a 0x1bfc31b86d90e0a 0x18402d80310e06))) (q (q (w 0x12640d3852107d6 0x180c40787630c0a 0x13fc30685d7049e 0x4c0ad8423015e) (w 0x14405c8003080a 0xe82028c01f0026 0x182c3c587b300aa 0x13fc301880f073e)) (q (w 0x4c14e805080b7 0x129424180d680a3 0x6f40dc811f071a 0x136421384250846) (w 0x21cc0018001088e 0x4c02880030002 0xb04240813a8027 0x3c26583710272)))))) (q (q (q (q (q (w 0xe400183070312 0x3e011800b0012 0xadc1b884870619 0x8cc2fc835b0216) (w 0x85c25787c3062a 0x9cc140875b0a52 0xcc0078015009a 0xe400183070266)) (q (w 0xb4c08780090016 0x174c1858427084a 0x2c0118039071a 0x43c21384250012) (w 0x7dc04d830a801f 0xe41c685d3001e 0x1094004800b0046 0x109c175810f084e))) (q (q (w 0x1182007c013084a 0x1f2c3338055097a 0x13fc305878b0c0a 0xb6c16c80c50122) (w 0x1d6c3c180518186 0xe841cf804d04e6 0x181430187cb101e 0x11c014840509fe)) (q (w 0x2c087800900de 0x109c1838423032e 0xbba023c003084a 0x203c3c183a10186) (w 0x181430187e70f96 0x6243ad82170a06 0x10141698047002a 0x43c004806f0052)))) (q (q (q (w 0xc1c21181970016 0xa60018425084e 0x124c11883e50315 0x134141800702ee) (w 0x180c407883906e2 0xc20284e309fe 0x32c0118423032e 0x43c00480390066)) (q (w 0x3c02c80290016 0x109421382eb0266 0x52c02640078026 0x43c0048007002a) (w 0x4c21284270016 0x10ec07e8050800f 0x175c1c383a1073e 0x180c30687cb101e))) (q (q (w 0xd72007c4ff0c0a 0x1c0008005071a 0x8c004800b0072 0x10942138013021e) (w 0xd9400f40078006 0xdec15683f08027 0xae200fc44908f6 0x71c3b94029871a)) (q (w 0x121c07d86b509d2 0x131c38380110242 0x15c3ab85f50a36 0xbb41cf8411081a) (w 0x203c3338029059e 0x182c30187cb0bfa 0x1c2c38484ff0c0a 0x1a2c33286370dca))))) (q (q (q (q (w 0x6f4009801f0e06 0x17c26e889f06ca 0x1c290845d01d2 0x461cd81a700d2) (w 0x149a009c0bd0399 0x643934029899e 0xa1414e81af0e4a 0x1ca439087230dfa)) (q (w 0xce0088003034e 0x26201cc2bd0545 0x15ac0a740418082 0x72435685810f06) (w 0x4bc2748187034a 0x1f2c3f388190a6e 0x182c2fe80730c0a 0x12c43b7804789fe))) (q (q (w 0x6c305878b00a3 0x15627f86050f96 0x14aa02bc0070079 0x14439b405f850a) (w 0x182c3c581a7003a 0x13fc30287cb0036 0x1461cd8003015e 0x1c028805f0e0d)) (q (w 0x16c200800e80a3 0x1e7c30287cb0036 0x242007c603101e 0xe7406184650072) (w 0x1040c740398822 0x16dc01c81fb0422 0x1ad400784110a7a 0x1bec297827b0436)))) (q (q (q (w 0x1b6406c86670f66 0xa3c38287030d16 0x14424c84d9053a 0xd1c0d3806507d6) (w 0x182c3c585af0c1a 0x18143e5801b0ec6 0x13fc301880f0f3e 0xcc02b80af000e)) (q (w 0x3e001839b0022 0x1c2437a829d0665 0x15c0038029001e 0x462088024801f) (w 0x3c012c8c10dd5 0x2104373400f80ae 0x13fc30287e70a36 0x13fc30585af00d6))) (q (q (w 0x5c16782e7004e 0x13740de801f00a6 0x1a4003800301d2 0x424007837500ae) (w 0xc22007c007001e 0x1b3405e801301ba 0x3c26c8526802f 0x17c38580070052)) (q (w 0x1374293400f800e 0x1c001800f0002 0xdc42fc8014801f 0xc1c175800d0016) (w 0x1ca41578074803f 0x136c026402781fe 0xe6003852a8067 0x106146885906e1))))))) (q (q (q (q (q (q (w 0x14604f879500c5 0x14409a87530081 0x10614680f704c2 0x1c01c86fd07e6) (w 0x1c2a028c003001e 0x98c09e813f1032 0x5c423d834d07ea 0xdec1be80450afa)) (q (w 0x3c02884f509f2 0x227c24b8039051a 0x1da028c26f000e 0x18c27a805382e2) (w 0x4e401580f70082 0x112c0294041851a 0x14c10083f280a7 0x10614681390082))) (q (q (w 0x3cc05a811907e9 0x9342ce804e80af 0x1f9c03d80410086 0x4b41f084ff0c0a) (w 0xa3437e813900ae 0xc00780070072 0x10613780510e16 0x12bc26d8009003d)) (q (w 0x227c00780030082 0x10601c828d000e 0x14c27a80170455 0x4e4025802b05ca) (w 0x3c0038003090e 0x1d6c2c9810a8057 0x4a415f4043851a 0x5640fc86d88097)))) (q (q (q (w 0x1d8c025844b08f6 0xadc05a82e50c06 0x10c3a984ff0466 0x13fc30287e704f6) (w 0xa34020802b001e 0x9bc003889f0072 0xa3400780330e16 0xe8c37f402b8072)) (q (w 0x1c2c2818603101e 0x9c2438017059e 0x32410882530e12 0xb741fa8021016e) (w 0x9bc133803f026e 0x12bc26d809b01ea 0x7dc134828903ae 0x227c001800f0056))) (q (q (w 0x340444017800e 0x41c33640218012 0x1b5a013c031005a 0x10341cf402b8a36) (w 0xb41d1866c8067 0x5c17f402d8062 0x4040d68206802f 0xa1c01040318522)) (q (w 0x5c29587f90502 0x11a00bc00f000e 0x1b64258876f02d2 0x1f2c3c5801b0e0a) (w 0x13fc3ba86050c16 0xfe00b80030dfa 0x15ac40c80d500b9 0x6c00881690eae))))) (q (q (q (q (w 0x1ecc3b786050f96 0x1cc301880f0f16 0x13fc30585fd0962 0x7439b802b0083) (w 0xfc18286fd004e 0xca015c0170006 0xac383403385b6 0x14ac3c981528057)) (q (w 0xc39388b70006 0x1e4c02c403f800e 0x1b12021c7410076 0x1a2c0c48757069e) (w 0x1e2c3f3823d0e12 0x18143e5801b0c16 0x180c40780330022 0x180c407802d0a06))) (q (q (w 0x10c01f87750a06 0x1c00780170056 0x1d4c0c48708805b 0xb4a016c02b005a) (w 0xb4371803b0f26 0xc94015800f000e 0xec3c98196805b 0x1c016872f060a)) (q (w 0x1c2c383802b001e 0x182c0d480548057 0x1dd437e870709fe 0xbfc00180170e0a) (w 0xbac148852a805b 0x14ac3c981b28077 0x3c003802d0e12 0x174a015c70b0056)))) (q (q (q (w 0x24006802f0082 0x16418382eb0016 0x62006c19705a6 0x182c3c586dd047a) (w 0x6a4023401989fe 0x1dbc00e80190036 0x1e2c30287cb0962 0x1b3a00cc4ff0c16)) (q (w 0x124069821704e6 0x1a743238527095e 0x14ac13d88210dc2 0x180c3b183490032) (w 0x182c3c5800d067e 0xbf40ca80af09fe 0x1c015882109c6 0x94001800f002e))) (q (q (w 0x36003802b032a 0x654006814b006d 0x149a006c0070056 0x5040064017800e) (w 0xc1c1bf86fc8033 0x199c040401d8006 0x12423081690e2e 0x1c24382803310d6)) (q (w 0x1c0c00886e50d16 0x182c3c585fd0c1e 0x1f2c00d8603101e 0x12bc36c84ff0c0a) (w 0x3c00c801d004e 0x1c409801709a2 0x12438b4011801a 0x57c0fc806f0066)))))) (q (q (q (q (q (w 0x2c1758059042e 0x28406d82d30012 0x14ac076827b050e 0x203c00e801b0022) (w 0x180c3e5878b0ec6 0x3c27f86050c16 0x5c26884af000e 0xa440224011801a)) (q (w 0x6e0e784d1088e 0xfc427a80ef0949 0x4c06c8370803b 0x74175830701a2) (w 0x16427f860b0b5e 0xc4080829105e6 0x204c001852f0142 0x1c007801b068e))) (q (q (w 0x4441086fc803b 0x1c12012c003000e 0x1c007801b1042 0x3c01d8010804f) (w 0x4c30c402b800e 0x34400a80d907e2 0x8c005811b041e 0x1c00180cb0012)) (q (w 0x1bea00ac1f7001e 0x44c05e86cd0612 0x56410780c907ca 0x204c001856108c2) (w 0x540d884af1042 0x9c01580a105e6 0x16bc00c801d068e 0x13fc012860b0f16)))) (q (q (q (w 0x204c00780110036 0x20840d9800d000e 0x460088007001e 0x65c01c82870dfd) (w 0x5a008c011001e 0x46006801109ae 0x6400888a3015d 0x360038003001a)) (q (w 0x1702008c0090069 0xdd4008803906ea 0x46003800d001e 0x1e4c0844015811a) (w 0x54008800d000e 0x3600880070166 0xbfa008c32103e1 0x554000852709a2))) (q (q (w 0xc0068005000e 0x11dc27a83f0800b 0x34400f84830026 0x3c00480230016) (w 0x149c25787f9113e 0xc0068001000e 0x227c0084005800a 0x1c29384d10a56)) (q (w 0x14001800d0002 0x420c803c8003 0xa426e83308007 0xc000841904ee) (w 0x9dc0e0852a8007 0x76a002c0010832 0x1064046852b032a 0xcdc16340078002))))) (q (q (q (w 0x1064295811503e2 0xcdc457400b8002 0x1c00483bd07ea 0x40018419011a) (w 0x96c0f440078016 0x1064295827706a2 0x14ac0ca81db0002 0x82004c0010832)) (q (w 0x1c0048331083e 0x2c00180010832 0x9dc24f81f08007 0x3ac02640078002) (w 0x1064002852b000e 0x106405980030002 0x1bca000c0030002 0x4001c18d0c3a))) (q (q (w 0x1464380400581f2 0x1c1a003c00304d6 0xe003800304d6 0x407c826b0219) (w 0x1e07580038006 0x1600280eb0dc9 0xa003c0070e01 0x147400240038282)) (w 0x19e400080070006 0x3000a 0x0 0x0)))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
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
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1443 := (m.upC 28 0 [30, 20, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1520 := (m.upC 29 1 [31, 25, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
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
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2145 := (m.upC 41 1 [40, 43, 33] (by decide))
  have Z2147 := (m.upC 41 1 [40, 43, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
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
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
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
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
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
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3105 := (m.sepC 60 (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3639 := (m.bitC 33 4 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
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
  have Z3745 := (m.bitC 45 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h32 h44 h50 h52 h58 h59 h61 h64 h110 h114 h122 h123 h126 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u110 := negOk (f:=f) (i:=110) (fun eq => h110 ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u128 := negOk (f:=f) (i:=128) (fun eq => h128 ((cell (p:=z) (x:=63) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u62 := (R u126 Z3158 126)
  have u118 := (R (R u126 (R (R (R Z3205 u110 110) u122 122) u125 125) 126) u128 128)
  have u94 := (R (R u126 (R (R (R Z3207 u110 110) u122 122) u125 125) 126) u128 128)
  have u5 := Z3893
  have u69 := Z3894
  have u86 := (R u118 (R u94 (R u70 Z1103 70) 94) 118)
  have u30 := (R u94 Z1481 94)
  have u54 := (R u118 Z2753 118)
  have good : Claims4 f s1799776 := ⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1353,Z2342,Z3854⟩,⟨(R (R Z391 u25 25) u41 41),Z1564,Z2680,Z3980⟩,⟨(R u70 Z664 70),(R (R Z1825 u44 44) u52 52),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R Z4093 u32 32)⟩,⟨Z947,Z2117,Z3546,Z947⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),Z1390,Z2418,Z3896⟩,⟨Z434,(R u1 Z1647 1),(R u118 Z2732 118),Z4008⟩,⟨Z746,Z1889,Z3211,Z4115⟩,⟨(R (R Z1051 u69 69) u86 86),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3639,(R (R Z1051 u69 69) u86 86)⟩⟩,⟨⟨Z187,Z1417,(R Z2483 u110 110),Z3922⟩,⟨Z487,(R u50 Z1707 50),Z2818,Z4044⟩,⟨(R u50 Z849 50),(R u7 Z1965 7),Z3333,Z4154⟩,⟨(R u71 Z1156 71),Z2253,Z3713,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z309 71),Z1466,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3951⟩,⟨Z560,Z1774,Z2856,Z4072⟩,⟨Z905,Z2022,Z3390,Z905⟩,⟨Z1263,Z2270,Z3780,Z1263⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R Z1371 u123 123),Z2385,Z3861⟩,⟨(R u65 Z403 65),Z1573,Z2690,Z3988⟩,⟨(R u7 Z691 7),Z1846,Z3098,(R Z4098 u32 32)⟩,⟨(R Z975 u52 52),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3568,(R Z975 u52 52)⟩⟩,⟨⟨Z88,Z1403,Z2425,Z3901⟩,⟨Z457,(R u65 Z1675 65),(R u126 (R u118 Z2787 118) 126),Z4017⟩,⟨Z786,(R u6 Z1912 6),(R (R (R Z3259 u123 123) u125 125) u128 128),Z4120⟩,⟨(R u7 Z1116 7),Z2201,Z3652,(R u7 Z1116 7)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),Z1421,(R u121 Z2528 121),Z3930⟩,⟨Z506,Z1730,Z2834,Z4053⟩,⟨(R u50 Z858 50),(R u71 Z1988 71),Z3341,Z4159⟩,⟨(R Z1184 u32 32),Z2258,Z3719,(R Z1184 u32 32)⟩⟩,⟨⟨(R u71 Z313 71),(R u94 Z1508 94),Z2623,Z3956⟩,⟨Z575,Z1784,(R (R (R Z2881 u52 52) u54 54) u64 64),Z4079⟩,⟨Z916,Z2059,Z3472,Z916⟩,⟨(R (R Z1293 u25 25) u58 58),Z2274,Z3786,(R (R Z1293 u25 25) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1375,Z2389,Z3866⟩,⟨(R u65 Z412 65),Z1579,(R Z2694 u114 114),Z3994⟩,⟨(R u71 Z721 71),Z1850,(R (R Z3102 u122 122) u123 123),Z4103⟩,⟨Z1000,(R (R Z2164 u110 110) u122 122),Z3574,Z1000⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1407,Z2434,Z3908⟩,⟨Z469,(R u65 Z1682 65),Z2807,Z4032⟩,⟨(R (R Z814 u25 25) u49 49),(R Z1926 u54 54),Z3317,Z4129⟩,⟨(R u7 Z1129 7),(R Z2217 u123 123),Z3658,(R u7 Z1129 7)⟩⟩,⟨⟨(R u70 Z276 70),Z1426,(R Z2537 u114 114),Z3940⟩,⟨Z522,Z1748,Z2843,Z4059⟩,⟨Z873,(R u71 Z2000 71),Z3373,Z873⟩,⟨(R u121 Z1249 121),Z2262,Z3745,(R u121 Z1249 121)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u126 (R u94 Z1517 94) 126),Z2639,Z3962⟩,⟨Z613,Z1797,(R u118 Z2889 118),Z4084⟩,⟨Z928,(R u121 Z2098 121),Z3495,Z928⟩,⟨(R u94 Z1301 94),(R (R Z2323 u110 110) u125 125),Z3803,(R u94 Z1301 94)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1383,Z2411,Z3875⟩,⟨Z425,(R u94 Z1614 94),Z2700,Z4000⟩,⟨(R u71 Z729 71),(R Z1878 u5 5),(R u61 (R u57 Z3122 57) 61),Z4108⟩,⟨(R Z1025 u5 5),(R (R Z2169 u110 110) u122 122),Z3613,(R Z1025 u5 5)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1412,(R (R Z2456 u44 44) u64 64),(R Z3914 u32 32)⟩,⟨Z477,(R u50 Z1696 50),Z2811,Z4039⟩,⟨(R u65 Z832 65),(R u70 Z1944 70),Z3321,Z4141⟩,⟨(R u71 Z1150 71),(R Z2222 u123 123),Z3675,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 Z301 71),(R u94 Z1455 94),(R (R (R u50 (R Z2566 u49 49) 50) u54 54) u58 58),Z3946⟩,⟨(R Z551 u44 44),Z1760,Z2847,(R Z4064 u32 32)⟩,⟨Z898,Z2005,Z3384,Z898⟩,⟨(R u121 Z1257 121),Z2266,Z3763,(R u121 Z1257 121)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R u94 (R Z1528 u86 86) 94),(R Z2645 u123 123),Z3970⟩,⟨(R Z627 u69 69),Z1803,(R u121 Z2944 121),Z4089⟩,⟨Z937,(R u121 Z2106 121),Z3509,Z937⟩,⟨(R (R Z1344 u25 25) u59 59),(R Z2328 u125 125),Z3827,(R (R Z1344 u25 25) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1359,(R Z2352 u62 62),Z3858⟩,⟨(R u65 Z396 65),Z1567,Z2681,Z3982⟩,⟨(R u94 (R u70 Z667 70) 94),Z1828,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z4094 u32 32)⟩,⟨Z950,Z2135,Z3551,Z950⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1391,Z2420,Z3897⟩,⟨Z437,(R (R Z1661 u41 41) u49 49),Z2745,Z4010⟩,⟨Z752,Z1895,(R (R Z3236 u59 59) u64 64),Z4117⟩,⟨(R (R Z1053 u69 69) u86 86),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3641,(R (R Z1053 u69 69) u86 86)⟩⟩,⟨⟨Z188,Z1418,(R (R Z2485 u110 110) u128 128),Z3924⟩,⟨Z490,(R u50 Z1710 50),Z2819,Z4049⟩,⟨Z850,(R u7 Z1971 7),Z3335,Z4155⟩,⟨Z1158,Z2254,Z3715,Z1158⟩⟩,⟨⟨(R u71 Z310 71),Z1468,(R (R Z2617 u49 49) u52 52),Z3952⟩,⟨Z568,Z1775,Z2859,Z4073⟩,⟨Z907,Z2023,Z3410,Z907⟩,⟨Z1269,Z2271,Z3782,Z1269⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),(R Z1372 u123 123),Z2386,Z3862⟩,⟨(R u65 Z405 65),Z1575,Z2691,(R Z3989 u32 32)⟩,⟨(R u7 Z694 7),Z1847,(R (R (R Z3099 u122 122) u123 123) u128 128),(R Z4099 u32 32)⟩,⟨Z981,(R (R Z2143 u44 44) u58 58),Z3569,Z981⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1404,Z2427,Z3902⟩,⟨Z460,(R u65 Z1676 65),(R u126 (R u118 Z2793 118) 126),(R Z4019 u32 32)⟩,⟨Z787,(R u6 Z1918 6),(R (R (R Z3260 u123 123) u125 125) u128 128),Z4124⟩,⟨(R u7 Z1118 7),Z2203,Z3653,(R u7 Z1118 7)⟩⟩,⟨⟨(R u70 Z271 70),Z1422,(R u121 Z2529 121),Z3932⟩,⟨Z510,(R Z1742 u114 114),Z2837,Z4055⟩,⟨(R u50 Z860 50),(R u71 Z1994 71),Z3351,Z4161⟩,⟨(R Z1212 u86 86),Z2259,Z3721,(R Z1212 u86 86)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u126 (R u94 Z1511 94) 126),Z2626,Z3958⟩,⟨Z578,Z1786,(R (R Z2884 u52 52) u64 64),Z4080⟩,⟨Z919,Z2061,Z3479,Z919⟩,⟨(R (R (R Z1294 u25 25) u30 30) u58 58),Z2276,Z3787,(R (R (R Z1294 u25 25) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1377,Z2394,Z3867⟩,⟨Z417,Z1581,(R Z2695 u114 114),Z3996⟩,⟨(R u71 Z723 71),Z1851,(R u61 (R u57 Z3116 57) 61),Z4104⟩,⟨Z1001,(R (R Z2166 u110 110) u122 122),Z3577,Z1001⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1408,Z2435,Z3910⟩,⟨Z472,(R u65 Z1684 65),Z2808,Z4034⟩,⟨(R u65 Z821 65),(R u70 Z1935 70),Z3318,Z4134⟩,⟨(R u71 Z1144 71),(R Z2219 u123 123),Z3661,(R u71 Z1144 71)⟩⟩,⟨⟨(R u70 Z278 70),Z1427,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u54 54) u58 58),Z3941⟩,⟨Z526,Z1751,Z2844,Z4060⟩,⟨(R (R Z894 u86 86) u114 114),(R u71 Z2002 71),Z3375,(R (R Z894 u86 86) u114 114)⟩,⟨(R u121 Z1251 121),Z2263,Z3756,(R u121 Z1251 121)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u126 (R u94 Z1520 94) 126),(R Z2641 u123 123),Z3963⟩,⟨Z616,Z1798,(R Z2910 u128 128),Z4085⟩,⟨Z931,(R u121 Z2100 121),Z3498,Z931⟩,⟨(R u94 Z1307 94),(R (R Z2325 u110 110) u125 125),Z3823,(R u94 Z1307 94)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1384,Z2412,Z3880⟩,⟨Z428,(R u94 Z1625 94),(R (R Z2723 u49 49) u54 54),Z4004⟩,⟨(R u71 Z730 71),Z1880,(R u61 (R u57 Z3123 57) 61),Z4109⟩,⟨Z1041,Z2170,Z3620,Z1041⟩⟩,⟨⟨Z141,Z1414,(R (R Z2458 u44 44) u64 64),Z3916⟩,⟨Z478,Z1698,Z2812,Z4040⟩,⟨(R u65 Z834 65),(R u118 (R u70 Z1947 70) 118),Z3326,Z4142⟩,⟨(R u71 Z1152 71),Z2250,Z3708,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z302 71),(R u94 Z1457 94),(R (R (R (R u50 Z2567 50) u52 52) u54 54) u58 58),Z3947⟩,⟨(R Z552 u44 44),Z1763,Z2849,Z4065⟩,⟨Z900,Z2011,Z3385,Z900⟩,⟨(R u121 Z1258 121),Z2267,Z3775,(R u121 Z1258 121)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1534,(R Z2646 u123 123),Z3972⟩,⟨Z633,(R (R Z1820 u44 44) u52 52),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z4090 u32 32)⟩,⟨Z939,(R u121 Z2107 121),Z3512,Z939⟩,⟨(R (R Z1345 u25 25) u59 59),Z2330,Z3828,(R (R Z1345 u25 25) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z1365,Z2382,Z3859⟩,⟨(R u65 Z399 65),Z1569,Z2682,Z3984⟩,⟨(R u94 (R u70 Z676 70) 94),Z1833,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R Z4096 u32 32)⟩,⟨Z951,(R (R (R Z2138 u41 41) u44 44) u58 58),Z3563,Z951⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1395,Z2422,Z3898⟩,⟨Z440,(R u65 Z1670 65),(R Z2752 u125 125),Z4014⟩,⟨(R Z760 u32 32),(R Z1900 u69 69),Z3257,Z4118⟩,⟨(R u6 Z1069 6),(R (R Z2195 u44 44) u59 59),Z3642,(R u6 Z1069 6)⟩⟩,⟨⟨Z189,Z1419,(R (R Z2487 u110 110) u128 128),Z3928⟩,⟨Z493,Z1715,Z2824,(R Z4050 u32 32)⟩,⟨(R u50 Z852 50),(R u7 Z1976 7),Z3337,Z4157⟩,⟨Z1163,Z2255,Z3716,Z1163⟩⟩,⟨⟨(R u71 Z311 71),Z1471,(R (R (R Z2618 u49 49) u52 52) u59 59),(R Z3953 u32 32)⟩,⟨Z569,Z1778,Z2869,(R Z4077 u32 32)⟩,⟨Z911,Z2025,Z3434,Z911⟩,⟨(R (R (R Z1291 u25 25) u30 30) u58 58),Z2272,Z3783,(R (R (R Z1291 u25 25) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),(R Z1373 u123 123),Z2387,Z3863⟩,⟨(R u65 Z409 65),Z1576,Z2692,(R Z3990 u32 32)⟩,⟨(R u7 Z703 7),Z1848,(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z4101 u32 32)⟩,⟨Z986,Z2145,Z3570,Z986⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1405,Z2430,Z3904⟩,⟨Z463,(R u65 Z1679 65),(R u118 (R (R Z2802 u86 86) u114 114) 118),Z4020⟩,⟨Z789,(R u6 Z1920 6),(R (R Z3261 u125 125) u128 128),Z4127⟩,⟨(R u7 Z1120 7),Z2207,Z3654,(R u7 Z1120 7)⟩⟩,⟨⟨(R u70 Z273 70),Z1423,(R u121 Z2531 121),Z3934⟩,⟨Z516,(R Z1744 u114 114),Z2840,Z4057⟩,⟨(R u50 Z863 50),(R u71 Z1997 71),Z3352,Z4162⟩,⟨(R Z1213 u86 86),Z2260,Z3722,(R Z1213 u86 86)⟩⟩,⟨⟨Z315,(R u94 Z1513 94),Z2627,Z3959⟩,⟨Z579,Z1794,(R (R (R Z2885 u52 52) u54 54) u64 64),Z4081⟩,⟨Z921,(R u121 Z2093 121),Z3488,Z921⟩,⟨(R (R Z1295 u30 30) u58 58),Z2313,Z3789,(R (R Z1295 u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1378,Z2399,Z3868⟩,⟨Z421,Z1584,(R Z2696 u114 114),Z3998⟩,⟨(R u71 Z726 71),(R Z1874 u5 5),(R u61 (R u57 Z3117 57) 61),Z4105⟩,⟨Z1002,(R Z2167 u122 122),Z3578,Z1002⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1410,Z2444,Z3912⟩,⟨Z473,Z1687,Z2809,(R Z4035 u32 32)⟩,⟨(R u65 Z826 65),(R u70 Z1938 70),Z3319,Z4135⟩,⟨(R u71 Z1146 71),(R Z2220 u123 123),Z3665,(R u71 Z1146 71)⟩⟩,⟨⟨(R (R u70 (R Z280 u69 69) 70) u86 86),Z1428,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u54 54) u58 58),Z3942⟩,⟨Z527,Z1752,Z2845,Z4062⟩,⟨(R (R Z896 u86 86) u114 114),(R u71 Z2003 71),Z3378,(R (R Z896 u86 86) u114 114)⟩,⟨(R u121 Z1252 121),Z2264,Z3760,(R u121 Z1252 121)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u126 (R u94 Z1523 94) 126),(R Z2642 u123 123),Z3964⟩,⟨Z622,Z1799,(R u121 Z2942 121),Z4086⟩,⟨Z933,(R u121 Z2102 121),Z3500,Z933⟩,⟨(R Z1319 u122 122),(R (R Z2326 u110 110) u125 125),Z3824,(R Z1319 u122 122)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z1385,Z2414,Z3881⟩,⟨Z431,(R Z1638 u128 128),(R u118 Z2727 118),Z4005⟩,⟨(R u71 Z732 71),Z1883,(R u61 (R u57 Z3124 57) 61),Z4110⟩,⟨Z1045,Z2188,Z3629,Z1045⟩⟩,⟨⟨Z161,Z1415,(R (R Z2460 u44 44) u64 64),Z3918⟩,⟨Z480,(R u50 Z1701 50),Z2813,Z4042⟩,⟨Z840,(R u118 (R u70 Z1950 70) 118),Z3328,Z4144⟩,⟨(R u71 Z1153 71),Z2251,Z3710,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 Z303 71),(R u94 Z1460 94),Z2594,Z3948⟩,⟨(R Z553 u44 44),Z1768,Z2850,Z4066⟩,⟨Z902,Z2016,Z3386,Z902⟩,⟨(R u121 Z1260 121),Z2268,Z3776,(R u121 Z1260 121)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1561,Z2678,Z3974⟩,⟨(R u6 Z644 6),(R (R Z1823 u44 44) u52 52),Z3052,(R Z4091 u32 32)⟩,⟨Z942,(R u121 Z2109 121),Z3517,Z942⟩,⟨(R (R Z1346 u25 25) u59 59),Z2336,Z3829,(R (R Z1346 u25 25) u59 59)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z1370 u123 123),Z2383,Z3860⟩,⟨(R u65 Z402 65),Z1570,Z2683,Z3986⟩,⟨Z686,Z1839,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R Z4097 u32 32)⟩,⟨Z952,(R (R (R Z2140 u41 41) u44 44) u58 58),Z3564,Z952⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1402,Z2424,Z3900⟩,⟨Z451,(R u65 Z1673 65),(R u126 (R u118 Z2781 118) 126),Z4015⟩,⟨Z771,(R Z1901 u69 69),(R (R (R Z3258 u123 123) u125 125) u128 128),Z4119⟩,⟨Z1110,Z2197,Z3644,Z1110⟩⟩,⟨⟨Z190,Z1420,(R u121 Z2525 121),Z3929⟩,⟨Z504,Z1721,Z2832,Z4052⟩,⟨(R u50 Z854 50),(R u7 Z1978 7),Z3339,Z4158⟩,⟨Z1176,Z2257,Z3718,Z1176⟩⟩,⟨⟨(R u71 Z312 71),(R Z1480 u125 125),Z2621,(R Z3954 u32 32)⟩,⟨Z574,Z1780,(R (R (R Z2880 u52 52) u54 54) u64 64),Z4078⟩,⟨Z913,Z2028,Z3437,Z913⟩,⟨(R (R (R Z1292 u25 25) u30 30) u58 58),Z2273,Z3784,(R (R (R Z1292 u25 25) u30 30) u58 58)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R Z1374 u123 123),Z2388,Z3864⟩,⟨(R u65 Z411 65),Z1578,Z2693,Z3992⟩,⟨(R u7 Z704 7),Z1849,(R (R (R Z3101 u122 122) u123 123) u128 128),Z4102⟩,⟨Z998,Z2147,Z3572,Z998⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1406,Z2432,Z3906⟩,⟨Z468,(R u65 Z1681 65),Z2806,Z4026⟩,⟨(R u1 Z795 1),(R u6 Z1923 6),(R (R Z3263 u123 123) u125 125),Z4128⟩,⟨(R u7 Z1127 7),Z2214,Z3656,(R u7 Z1127 7)⟩⟩,⟨⟨(R u70 Z274 70),Z1424,(R u121 Z2532 121),Z3938⟩,⟨Z521,Z1746,Z2841,Z4058⟩,⟨Z866,(R u71 Z1999 71),Z3372,Z4166⟩,⟨(R u121 Z1246 121),Z2261,Z3724,(R u121 Z1246 121)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u126 (R u94 Z1514 94) 126),Z2630,Z3960⟩,⟨Z586,Z1795,(R u118 Z2886 118),Z4082⟩,⟨Z926,(R u121 Z2096 121),Z3489,Z926⟩,⟨(R u94 Z1296 94),Z2315,Z3791,(R u94 Z1296 94)⟩⟩⟩,⟨⟨⟨Z35,Z1379,Z2409,Z3871⟩,⟨Z424,Z1585,(R Z2699 u114 114),Z3999⟩,⟨(R u71 Z727 71),(R Z1876 u5 5),(R u61 (R u57 Z3118 57) 61),Z4107⟩,⟨Z1003,(R (R Z2168 u110 110) u122 122),Z3579,Z1003⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1411,Z2450,(R Z3913 u32 32)⟩,⟨Z474,Z1693,Z2810,Z4036⟩,⟨(R u65 Z830 65),(R u118 (R u70 Z1941 70) 118),Z3320,Z4137⟩,⟨(R u71 Z1148 71),(R Z2221 u123 123),Z3670,(R u71 Z1148 71)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R u61 Z1443 61),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3944⟩,⟨(R Z550 u44 44),Z1754,Z2846,Z4063⟩,⟨(R (R Z897 u86 86) u114 114),(R u71 Z2004 71),Z3382,(R (R Z897 u86 86) u114 114)⟩,⟨(R u121 Z1255 121),Z2265,Z3762,(R u121 Z1255 121)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u126 (R u94 Z1526 94) 126),(R Z2644 u123 123),Z3968⟩,⟨Z625,Z1800,(R u121 Z2943 121),Z4087⟩,⟨Z935,(R u121 Z2104 121),Z3501,Z935⟩,⟨Z1322,(R (R Z2327 u110 110) u125 125),Z3826,Z1322⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z1389,Z2416,Z3883⟩,⟨Z433,(R u1 Z1644 1),(R u118 Z2729 118),Z4006⟩,⟨Z739,Z1886,(R (R u61 Z3129 61) u62 62),Z4113⟩,⟨Z1048,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3633,Z1048⟩⟩,⟨⟨Z164,Z1416,(R (R Z2482 u110 110) u128 128),Z3920⟩,⟨Z484,(R u50 Z1705 50),Z2817,Z4043⟩,⟨Z845,Z1958,Z3331,Z4153⟩,⟨(R u71 Z1155 71),Z2252,Z3712,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z308 71),(R u94 Z1462 94),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3950⟩,⟨Z556,Z1773,Z2855,Z4068⟩,⟨Z903,Z2019,Z3388,Z903⟩,⟨(R u121 Z1261 121),Z2269,Z3778,(R u121 Z1261 121)⟩⟩,⟨⟨Z368,Z1563,Z2679,Z3978⟩,⟨(R u6 Z648 6),(R (R Z1824 u44 44) u52 52),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4092 u32 32)⟩,⟨Z945,Z2112,Z3545,Z945⟩,⟨(R (R Z1348 u25 25) u59 59),Z2340,Z3830,(R (R Z1348 u25 25) u59 59)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
