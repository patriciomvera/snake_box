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
private def s2108333 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 136901614280873) (lf 136904835670185) (lf 126456320278586)) (node (lf 6789122479188201341064) (lf 113812943986883) (lf 1085497268139327664) (lf 6789122479188201341064)) (node (lf 98967590576290) (lf 132505178595529) (lf 3375413) (lf 98967590576290)) (node (lf 16040468655) (lf 1843357) (lf 3424633) (lf 16040468655))) (node (node (lf 148439304618014) (lf 855787295844155546) (lf 7584194667) (lf 117661166649416)) (node (lf 2214830101) (lf 1477224663142154308) (lf 1040491) (lf 2214830101)) (node (lf 127005338427555) (lf 186922681532436) (lf 3375433) (lf 127005338427555)) (node (lf 12148170899) (lf 123710025195679) (lf 116558433779736) (lf 12148170899))) (node (node (lf 46732801122323) (lf 105015911309487) (lf 69826572574823) (lf 123159664394326)) (node (lf 10805829783) (lf 981897982156300482) (lf 3187075) (lf 10805829783)) (node (lf 102816082665643) (lf 972895731106496662) (lf 3473751) (lf 102816082665643)) (node (lf 828761849185206420) (lf 193520556818512) (lf 128654135607336) (lf 828761849185206420))) (node (node (lf 100615985504407) (lf 13624729795) (lf 140203773485263) (lf 139653412798566)) (node (lf 1306066984232058915) (lf 14027448519) (lf 3326221) (lf 1306066984232058915)) (node (lf 12684992683) (lf 9150593986187843240088) (lf 3359079) (lf 12684992683)) (node (lf 1515577) (lf 196819964190758) (lf 102266795671606) (lf 1515577)))) (node (node (node (lf 13020446866) (lf 1116994424628641944) (lf 1925227) (lf 139650460008506)) (node (lf 7969822190145161560200) (lf 127007486189767) (lf 15168323762) (lf 7969822190145161560200)) (node (lf 56628003282983) (lf 1080987069898670284) (lf 3522869) (lf 56628003282983)) (node (lf 12819226791) (lf 1826911) (lf 3539321) (lf 12819226791))) (node (node (lf 13825851550) (lf 33539064504349) (lf 7584194605) (lf 128656283091016)) (node (lf 12684861595) (lf 128107668906183) (lf 876603) (lf 12684861595)) (node (lf 1035927981531660455) (lf 52232641372183) (lf 3162443) (lf 1035927981531660455)) (node (lf 12550824099) (lf 140202833862863) (lf 126454038577176) (lf 12550824099))) (node (node (lf 117110136283283) (lf 140200551866527) (lf 61030076833839) (lf 139652339056726)) (node (lf 12819095707) (lf 14027432139) (lf 3350935) (lf 12819095707)) (node (lf 129205167038635) (lf 119311441764505) (lf 3342687) (lf 129205167038635)) (node (lf 1396149973103861798) (lf 15772475619) (lf 100067638165556) (lf 1396149973103861798))) (node (node (lf 118209782210711) (lf 1613893) (lf 8855513644349823500462) (lf 136355548954736)) (node (lf 11476983971) (lf 14966972619) (lf 3293455) (lf 11476983971)) (node (lf 12684992677) (lf 14967070875) (lf 3506535) (lf 12684992677)) (node (lf 31339772715033) (lf 1071984270166999206) (lf 117659958689846) (lf 31339772715033)))) (node (node (node (lf 11275534473) (lf 105016045559963) (lf 131407411962059) (lf 1785946)) (node (lf 102815008776339) (lf 127008023109831) (lf 25233924152) (lf 102815008776339)) (node (lf 56628540203047) (lf 14430134467) (lf 3506487) (lf 56628540203047)) (node (lf 1369121227842879528) (lf 53332690001999) (lf 3416479) (lf 1369121227842879528))) (node (node (lf 10403111059) (lf 12685107381) (lf 15906726093) (lf 119860995244116)) (node (lf 1319069) (lf 8560226109437932765320) (lf 1933500) (lf 1319069)) (node (lf 10920724715757726105608) (lf 122610110882003) (lf 3391829) (lf 10920724715757726105608)) (node (lf 1387141674337476644) (lf 122610245099679) (lf 102265856147496) (lf 1387141674337476644))) (node (node (lf 954848893111279762) (lf 1144019321196232862) (lf 132507192090831) (lf 139652607492186)) (node (lf 14966841503) (lf 14027432133) (lf 3514795) (lf 14966841503)) (node (lf 837765199746654370) (lf 136903762043033) (lf 3490145) (lf 837765199746654370)) (node (lf 105015777091751) (lf 15772442787) (lf 116560312827956) (lf 105015777091751))) (node (node (lf 1253401) (lf 112713432342723) (lf 1657386792662171728) (lf 1253401)) (node (lf 1351717) (lf 16040845519) (lf 3277089) (lf 1351717)) (node (lf 1433647) (lf 122610245066907) (lf 3309935) (lf 1433647)) (node (lf 66524279119913) (lf 136905372803303) (lf 128655075131446) (lf 66524279119913)))) (node (node (node (lf 1417373) (lf 105015911211163) (lf 1071986469458493610) (lf 1966192)) (node (lf 837756402579759250) (lf 1035945575865442498) (lf 16712007864) (lf 837756402579759250)) (node (lf 100617059377319) (lf 8043744303020015894674) (lf 3309885) (lf 100617059377319)) (node (lf 131953275027628) (lf 105785658223678075989245982) (lf 100065759117336) (lf 131953275027628))) (node (node (lf 14161240211) (lf 12685058205) (lf 1080994218401956012) (lf 131955623329876)) (node (lf 1302559) (lf 12175328519692063703115) (lf 17114710206) (lf 1302559)) (node (lf 8560118005452542083208) (lf 118211661586583) (lf 3539285) (lf 8560118005452542083208)) (node (lf 103916265447603) (lf 140202699579551) (lf 117659019165736) (lf 103916265447603))) (node (node (lf 47832447000599) (lf 13356277955) (lf 140203907735727) (lf 139653010145376)) (node (lf 88521290514584) (lf 5302214727) (lf 3195149) (lf 88521290514584)) (node (lf 3288703013) (lf 136904298930377) (lf 3424613) (lf 3288703013)) (node (lf 855785096552530070) (lf 23891312676) (lf 128654940913716) (lf 855785096552530070))) (node (node (lf 119307280507029) (lf 1630279) (lf 1085498367919587536) (lf 119307280507029)) (node (lf 3557138469) (lf 62128917192781) (lf 3457321) (lf 3557138469)) (node (lf 4228243499) (lf 1794253) (lf 3482023) (lf 4228243499)) (node (lf 136901614297269) (lf 128108608430249) (lf 109963645616186) (lf 136901614297269))))) (node (node (node (node (lf 1335443) (lf 136901614280857) (lf 1117024664621465800) (lf 128655343566906)) (node (lf 7969714099905612644488) (lf 118210990497987) (lf 1859795) (lf 7969714099905612644488)) (node (lf 98967590600869) (lf 132506252353743) (lf 3391797) (lf 98967590600869)) (node (lf 11745452199) (lf 1745101) (lf 3449251) (lf 11745452199))) (node (node (lf 1433759) (lf 846779546229620890) (lf 7315742797) (lf 119860189937736)) (node (lf 4093911069) (lf 1477220814650114056) (lf 1040475) (lf 4093911069)) (node (lf 127005875298467) (lf 186922681532436) (lf 3408201) (lf 127005875298467)) (node (lf 12550856883) (lf 123710025162959) (lf 117657945423896) (lf 12550856883))) (node (node (lf 46732801155093) (lf 105015911309471) (lf 62129856897103) (lf 126458199326806)) (node (lf 12819112095) (lf 1053955576194228418) (lf 3195139) (lf 12819112095)) (node (lf 129204361732267) (lf 999917878962077846) (lf 3490135) (lf 129204361732267)) (node (lf 846776247694688404) (lf 193520556818464) (lf 131952670539816) (lf 846776247694688404))) (node (node (lf 118208171548823) (lf 14161600707) (lf 140203773485231) (lf 131957099724906)) (node (lf 11208532131) (lf 14966989007) (lf 3162383) (lf 11208532131)) (node (lf 15906218155) (lf 9150593986187708924056) (lf 3408231) (lf 15906218155)) (node (lf 31339772813353) (lf 196819494158374) (lf 1490998) (lf 31339772813353)))) (node (node (node (lf 1122313) (lf 1531963) (lf 13355938164705535279146) (lf 1638472)) (node (lf 32437539397651) (lf 127008023060679) (lf 2039929) (lf 32437539397651)) (node (lf 56628540153895) (lf 1080987069898653896) (lf 3359031) (lf 56628540153895)) (node (lf 16040452263) (lf 53332690034775) (lf 3187075) (lf 16040452263))) (node (node (lf 1234000593027235859) (lf 1423171021246398492) (lf 16175177963) (lf 131954818023496)) (node (lf 1286299) (lf 128107132035269) (lf 745531) (lf 1286299)) (node (lf 1384489) (lf 188022797295686) (lf 3342667) (lf 1384489)) (node (lf 12550824083) (lf 140202833862815) (lf 128653061865496) (lf 12550824083))) (node (node (lf 99516339658901) (lf 140200551833775) (lf 69826438291503) (lf 123159932829786)) (node (lf 14966579355) (lf 13758980293) (lf 3416479) (lf 14966579355)) (node (lf 102816082649251) (lf 136904298930391) (lf 3375457) (lf 102816082649251)) (node (lf 1396149973103861782) (lf 15504007363) (lf 102266661453876) (lf 1396149973103861782))) (node (node (lf 819742003801809042) (lf 5704818755) (lf 9372026984762365821102) (lf 139654083887216)) (node (lf 12013854883) (lf 16040714443) (lf 3326223) (lf 12013854883)) (node (lf 15906218149) (lf 14698569931) (lf 3539303) (lf 15906218149)) (node (lf 66524279136297) (lf 1044962122311188646) (lf 119858981978166) (lf 66524279136297)))) (node (node (node (lf 13423018121) (lf 103916399583387) (lf 131407411962027) (lf 1835104)) (node (lf 120407194820755) (lf 963883583378350274) (lf 25233924152) (lf 120407194820755)) (node (lf 96218610196643) (lf 14430134419) (lf 3522871) (lf 96218610196643)) (node (lf 132503030849709) (lf 69825498701911) (lf 3359103) (lf 132503030849709))) (node (node (lf 12013723795) (lf 12685107373) (lf 15906726061) (lf 123159530176596)) (node (lf 12684861589) (lf 8560262138234951729288) (lf 2089087) (lf 12684861589)) (node (lf 92919941079177) (lf 122610110881991) (lf 3424597) (lf 92919941079177)) (node (lf 1387141674337476628) (lf 140202699612367) (lf 1376296) (lf 1387141674337476628))) (node (node (lf 954862087519248530) (lf 1144019320927797406) (lf 132507192090799) (lf 126458870415456)) (node (lf 1318945) (lf 1712333) (lf 3547567) (lf 1318945)) (node (lf 1053937981860438178) (lf 136903762026697) (lf 3514795) (lf 1053937981860438178)) (node (lf 105015777091735) (lf 1053968771877191842) (lf 117659824472116) (lf 105015777091735))) (node (node (lf 18143619768341) (lf 112163609419970) (lf 1657386792662171696) (lf 18143619768341)) (node (lf 3020202019) (lf 8781650092566125297862) (lf 3522851) (lf 3020202019)) (node (lf 3288719399) (lf 999919527894007962) (lf 3408241) (lf 3288719399)) (node (lf 66524279119897) (lf 132506789404873) (lf 131953610063926) (lf 66524279119897)))) (node (node (node (lf 1679517) (lf 102816351084699) (lf 1062978719843958954) (lf 2031736)) (node (lf 981871590655615122) (lf 1646665) (lf 16711876792) (lf 981871590655615122)) (node (lf 127005338443943) (lf 1744981) (lf 3350935) (lf 127005338443943)) (node (lf 12282405043) (lf 123710025195735) (lf 102264782405656) (lf 12282405043))) (node (node (lf 7748434236364146507923) (lf 851282596235411612) (lf 1957999) (lf 136353669906516)) (node (lf 2214846487) (lf 120410416439491) (lf 17114579134) (lf 2214846487)) (node (lf 8560118009301034123400) (lf 122609976533143) (lf 3359063) (lf 8560118009301034123400)) (node (lf 103916265447573) (lf 8265145767599913156766) (lf 119858042454056) (lf 103916265447573))) (node (node (lf 47830836371475) (lf 13624713411) (lf 140203773485287) (lf 128658296356966)) (node (lf 123156108132508) (lf 7449731143) (lf 3244301) (lf 123156108132508)) (node (lf 4094042157) (lf 136904298930329) (lf 3457381) (lf 4094042157)) (node (lf 828762948696850582) (lf 195720318058532) (lf 131953475846196) (lf 828762948696850582))) (node (node (lf 101715094462601) (lf 56630687899719) (lf 1085498367919587504) (lf 101715094462601)) (node (lf 10773132750418941878306) (lf 62128917192777) (lf 3522857) (lf 10773132750418941878306)) (node (lf 7449468967) (lf 1794205) (lf 3252619) (lf 7449468967)) (node (lf 101717107875993) (lf 136905372803273) (lf 116560715481146) (lf 101717107875993))))) (node (node (node (node (lf 1597587) (lf 136901614182553) (lf 1117024664621465768) (lf 131953878499386)) (node (lf 7969822186296669536392) (lf 127007083520195) (lf 1859763) (lf 7969822186296669536392)) (node (lf 1368103) (lf 1008921229322191048) (lf 3473717) (lf 1368103)) (node (lf 12819226795) (lf 1745053) (lf 3473785) (lf 12819226795))) (node (node (lf 1695903) (lf 855786745484361882) (lf 7315742765) (lf 123158724870216)) (node (lf 4093878293) (lf 128106595147973) (lf 1040443) (lf 4093878293)) (node (lf 819750800968704162) (lf 972894631594852500) (lf 3457353) (lf 819750800968704162)) (node (lf 12282388643) (lf 140202833862871) (lf 119856968712216) (lf 12282388643))) (node (node (lf 46732801187861) (lf 140200551866551) (lf 62129856897071) (lf 128657222615126)) (node (lf 14966595743) (lf 5167996997) (lf 3219847) (lf 14966595743)) (node (lf 102815948431523) (lf 999917328870719638) (lf 3539287) (lf 102815948431523)) (node (lf 846777897163456660) (lf 15101272273) (lf 136350717116456) (lf 846777897163456660))) (node (node (lf 118209782161559) (lf 15235342531) (lf 140203773452495) (lf 136355146301546)) (node (lf 11476967587) (lf 16040730831) (lf 3211535) (lf 11476967587)) (node (lf 11879686309) (lf 1794139) (lf 3424615) (lf 11879686309)) (node (lf 31339772813337) (lf 128108608643239) (lf 109963377180726) (lf 31339772813337)))) (node (node (node (lf 40134926082057) (lf 4228358203) (lf 131407546245291) (lf 1736788)) (node (lf 102814874558611) (lf 127007486173379) (lf 3080313) (lf 102814874558611)) (node (lf 56628003266595) (lf 14430150867) (lf 3408183) (lf 56628003266595)) (node (lf 16040583343) (lf 53332690034767) (lf 3219847) (lf 16040583343))) (node (node (lf 10134659219) (lf 103916399665325) (lf 132507057873101) (lf 139651399532616)) (node (lf 10805813397) (lf 8560262142083443769540) (lf 1702429935492874298) (lf 10805813397)) (node (lf 26940786663461) (lf 188022797295638) (lf 3342673) (lf 26940786663461)) (node (lf 6863008549520194945170) (lf 122610245099727) (lf 131951596797976) (lf 6863008549520194945170))) (node (node (lf 117110136316053) (lf 140200551833759) (lf 110621361574202983892762670) (lf 126458467762266)) (node (lf 12819095703) (lf 1679563) (lf 3449251) (lf 12819095703)) (node (lf 129205167055019) (lf 136903762043081) (lf 3408225) (lf 129205167055019)) (node (lf 1396146674501730326) (lf 15504007331) (lf 1474612) (lf 1396146674501730326))) (node (node (lf 963857191877664914) (lf 5704851525) (lf 9372026984762097385646) (lf 139654620758136)) (node (lf 12013887651) (lf 14966972615) (lf 3522835) (lf 12013887651)) (node (lf 15906349229) (lf 14698569883) (lf 3391851) (lf 15906349229)) (node (lf 66524279136281) (lf 1071984270166769830) (lf 123157516910646) (lf 66524279136281)))) (node (node (node (lf 13423149193) (lf 105015911276715) (lf 1071986469458690250) (lf 1884262)) (node (lf 120409073901723) (lf 1035941177416278210) (lf 136904835801273) (lf 120409073901723)) (node (lf 100616656707747) (lf 14698569923) (lf 3178813) (lf 100616656707747)) (node (lf 132503030833321) (lf 53332690001951) (lf 3383707) (lf 132503030833321))) (node (node (lf 14161207443) (lf 12685107357) (lf 16175177933) (lf 126458065109076)) (node (lf 1286293) (lf 8560262142083443769480) (lf 1720444884026638398) (lf 1286293)) (node (lf 101716168335497) (lf 122609976631495) (lf 3473749) (lf 101716168335497)) (node (lf 1387139475112755220) (lf 140202699612319) (lf 109962437656616) (lf 1387139475112755220))) (node (node (lf 954862087519273109) (lf 5033730115) (lf 140203907735783) (lf 128657893703776)) (node (lf 53328528777241) (lf 1679557) (lf 3383707) (lf 53328528777241)) (node (lf 1053944579064430763) (lf 119311307448473) (lf 3375461) (lf 1053944579064430763)) (node (lf 105015642742935) (lf 23891640388) (lf 119858847760436) (lf 105015642742935))) (node (node (lf 10330428896601853558792) (lf 116561924366530) (lf 132507192107241) (lf 10330428896601853558792)) (node (lf 3557072931) (lf 1712209) (lf 3195173) (lf 3557072931)) (node (lf 4228259887) (lf 1843419) (lf 3441009) (lf 4228259887)) (node (lf 101717107974313) (lf 136904835915977) (lf 136351656640566) (lf 101717107974313)))) (node (node (node (lf 1679533) (lf 855787295844221098) (lf 1071985919098699946) (lf 2080894)) (node (lf 981886983818403986) (lf 44535120453701) (lf 136904768684216) (lf 981886983818403986)) (node (lf 127005875314855) (lf 22817710148) (lf 3547567) (lf 127005875314855)) (node (lf 12550840499) (lf 123710025195727) (lf 1245208) (lf 12550840499))) (node (node (lf 1220629) (lf 1564735) (lf 62129856929895) (lf 139652204838996)) (node (lf 4228112411) (lf 129207314800843) (lf 140203706269886) (lf 4228112411)) (node (lf 10994520702001000833058) (lf 999917878962176198) (lf 3408215) (lf 10994520702001000833058)) (node (lf 846777897163571364) (lf 9371954918371161129118) (lf 123156577386536) (lf 846777897163571364))) (node (node (lf 47832446984211) (lf 14161584323) (lf 131407411994831) (lf 131956831289446)) (node (lf 123156108132504) (lf 7449862223) (lf 3260685) (lf 123156108132504)) (node (lf 7315365933) (lf 136903761928345) (lf 3506533) (lf 7315365933)) (node (lf 855785096552431766) (lf 1892455) (lf 136351522422836) (lf 855785096552431766))) (node (node (lf 119307280507017) (lf 56630687883331) (lf 1085498367919390896) (lf 119307280507017)) (node (lf 94569275629730) (lf 12396716465226540220488) (lf 3162411) (lf 94569275629730)) (node (lf 11879702699) (lf 1843413) (lf 3375481) (lf 11879702699)) (node (lf 136901614297257) (lf 136905372803241) (lf 117660227125306) (lf 136901614297257))))) (node (node (node (node (lf 1597603) (lf 833265998702641304) (lf 1080992019110232232) (lf 136351925076026)) (node (lf 7969822190145161576584) (lf 118211393167559) (lf 1728691) (lf 7969822190145161576584)) (node (lf 56627600613411) (lf 1080978823360118984) (lf 3506485) (lf 56627600613411)) (node (lf 16040452267) (lf 1008926177527169180) (lf 3506553) (lf 16040452267))) (node (node (lf 1695919) (lf 1548349) (lf 7584194637) (lf 126457259802696)) (node (lf 10537361557) (lf 128107132035271) (lf 876635) (lf 10537361557)) (node (lf 1035923583082487970) (lf 1761367) (lf 3490121) (lf 1035923583082487970)) (node (lf 12282388627) (lf 123710025162911) (lf 123155503644696) (lf 12282388627))) (node (node (lf 99516071190675) (lf 140200551866543) (lf 69826438324327) (lf 131955757547606)) (node (lf 10671579287) (lf 7315497029) (lf 3227907) (lf 10671579287)) (node (lf 129204227498147) (lf 136903762043093) (lf 3318163) (lf 129204227498147)) (node (lf 1499191) (lf 1013431976446263456) (lf 139649252048936) (lf 1499191))) (node (node (lf 118209782145171) (lf 8338874188302428700867) (lf 140203773452463) (lf 139653681234026)) (node (lf 12013838499) (lf 13893198023) (lf 3260687) (lf 12013838499)) (node (lf 12685025453) (lf 14967070923) (lf 3457383) (lf 12685025453)) (node (lf 66524279136309) (lf 1071984270166999238) (lf 116560447045686) (lf 66524279136309)))) (node (node (node (lf 110512261243017) (lf 105016045559979) (lf 130307900334251) (lf 1753174)) (node (lf 120409073885339) (lf 127008023044291) (lf 25233924152) (lf 120409073885339)) (node (lf 56628540137507) (lf 14698602707) (lf 3473719) (lf 56628540137507)) (node (lf 62125695672361) (lf 69825498701915) (lf 3309947) (lf 62125695672361))) (node (node (lf 10403094675) (lf 103916399665309) (lf 132507057873069) (lf 117661971955796)) (node (lf 12684894365) (lf 7969930299079227113608) (lf 1941693) (lf 12684894365)) (node (lf 10920724719606218145828) (lf 1540282755446259734) (lf 3375445) (lf 10920724719606218145828)) (node (lf 1482805) (lf 140202699612375) (lf 139648178307096) (lf 1482805))) (node (node (lf 810733705035423890) (lf 860289795624386718) (lf 140203907735787) (lf 128657491050586)) (node (lf 14966579351) (lf 15906480331) (lf 3482023) (lf 14966579351)) (node (lf 129205167022243) (lf 119311441666201) (lf 3440993) (lf 129205167022243)) (node (lf 101717107957911) (lf 15772442819) (lf 109963242962996) (lf 101717107957911))) (node (node (lf 963870386419851410) (lf 5704884293) (lf 62129856946225) (lf 963870386419851410)) (node (lf 8338730055520019054755) (lf 16040714439) (lf 3490073) (lf 8338730055520019054755)) (node (lf 8707709976289488486564) (lf 14698504347) (lf 3285391) (lf 8707709976289488486564)) (node (lf 31339638497305) (lf 1071983720075411622) (lf 126456051843126) (lf 31339638497305)))) (node (node (node (lf 147339658756124) (lf 105015911276699) (lf 1071986469458690218) (lf 1917034)) (node (lf 120409073868947) (lf 1035945575865450695) (lf 16712007896) (lf 120409073868947)) (node (lf 127004935774371) (lf 14698569875) (lf 3277117) (lf 127004935774371)) (node (lf 97318457409704) (lf 69825364451415) (lf 3441023) (lf 97318457409704))) (node (node (lf 12013756563) (lf 12685058221) (lf 16175177901) (lf 128657088397396)) (node (lf 1548445) (lf 12175256455500821782594) (lf 17114710238) (lf 1548445)) (node (lf 128105521160357) (lf 122609976631447) (lf 3490133) (lf 128105521160357)) (node (lf 1387141674136010772) (lf 140202699579599) (lf 116559507521576) (lf 1387141674136010772))) (node (node (lf 1237015) (lf 1450199766641705027) (lf 140203907735759) (lf 131956428636256)) (node (lf 1297054836638056472) (lf 1941709) (lf 3178765) (lf 1297054836638056472)) (node (lf 1417261) (lf 136903762026649) (lf 3391845) (lf 1417261)) (node (lf 855785096552530086) (lf 23891640356) (lf 126455917625396) (lf 855785096552530086))) (node (node (lf 101715094462613) (lf 116561924391109) (lf 132507192107185) (lf 101715094462613)) (node (lf 3557105701) (lf 62128917192783) (lf 3375401) (lf 3557105701)) (node (lf 7449485359) (lf 1794261) (lf 3457393) (lf 7449485359)) (node (lf 101717107974297) (lf 136904835915945) (lf 1523770) (lf 101717107974297)))) (node (node (node (lf 13691617436) (lf 855787295844221082) (lf 1941613) (lf 116561655005256)) (node (lf 1286173) (lf 40136939708425) (lf 136904768684216) (lf 1286173)) (node (lf 100617059360931) (lf 22817710100) (lf 3490115) (lf 100617059360931)) (node (lf 12148170915) (lf 140202833862875) (lf 109961363914776) (lf 12148170915))) (node (node (lf 46731190509587) (lf 69823216705591) (lf 62129856929871) (lf 119861129461846)) (node (lf 4228112407) (lf 129207314768067) (lf 3162371) (lf 4228112407)) (node (lf 96218878664867) (lf 999917878962176150) (lf 3424599) (lf 96218878664867)) (node (lf 846777897163571348) (lf 9371954918370892693662) (lf 126455112319016) (lf 846777897163571348))) (node (node (lf 47832447049751) (lf 15235326147) (lf 131407411994799) (lf 136354877866086)) (node (lf 2617548835) (lf 14027448523) (lf 3293453) (lf 2617548835)) (node (lf 11611234469) (lf 8265118743802991411352) (lf 3539301) (lf 11611234469)) (node (lf 855784546461073558) (lf 196819964190790) (lf 139650057355316) (lf 855784546461073558))) (node (node (lf 119309428007063) (lf 56630687948871) (lf 1085498367650955440) (lf 119309428007063)) (node (lf 98967322140834) (lf 114912858317001) (lf 3211569) (lf 98967322140834)) (node (lf 12819243183) (lf 1843405) (lf 3408249) (lf 12819243183)) (node (lf 136901614297241) (lf 132506789159081) (lf 119859250413626) (lf 136901614297241))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x178c337c1e70b99 0x19ce0f081bd0ce3 0x2233ac0650681 0x21a33bc3110626) (w 0x96c20a467983f6 0x1394010467b84be 0x130c2c684e48cfb 0x44433fc0010042)) (q (w 0xaec1334681821e 0xa2c19e46838502 0x10cc218801e8d0b 0x1a1e2b083de8863) (w 0x14ec26a857d0919 0x1a2e2ca850a8d13 0x1a3624981c90afa 0x5c25f858b09ad))) (q (q (w 0x22348c0010d1f 0xafc20d469387a2 0x12fc0004695879e 0x1a5e21e83e0897f) (w 0x5c262c4c509b1 0xa2272c4e509b3 0x1a6e231869988c2 0x7a34ec0ab0135)) (q (w 0x105c20e816d059e 0x1a861bd84308d3f 0x1a8e0d481ab0011 0x8cc00f46a58446) (w 0x8d421846a7846a 0x8cc1bc801e8d53 0xc5400446ab846a 0x1a3a357c3170d5b)))) (q (q (q (w 0x14ba347c00101f2 0x1a1c18e86b189aa 0xc7a343c27b04da 0xf2424446b38082) (w 0x132c28181b28d6b 0x1ae61d980288d6f 0xdec00f46bb876a 0x1ac429d46bd86f2)) (q (w 0x10c196831f0d63 0x9b418e46bf80b2 0x1b0e02c81ca8d83 0x159a362c4cf0ab5) (w 0x17434046c78af2 0x16442bf46c980be 0x12da366c5570d97 0xf3424446cf88ae))) (q (q (w 0x92412380288da3 0x1b560a082208da7 0x1b5e2b0859509ed 0x89236cc2470971) (w 0x63401446db8296 0x1b7e0a7841c8dbb 0xcfa370c2ef0db9 0x126a371c30d068e)) (q (w 0x9b41ec46e586b6 0x1ba616a801e8dcf 0x140a375c5950ac1 0xf7a249c4930d96) (w 0xb7613f832b05ba 0x15fc265855707b1 0x1bb61d783448d97 0x1bbe1ef86eb0af9))))) (q (q (q (q (w 0x14122c9c5950b25 0x164429845058d8a 0x141a379c5230de3 0x6d429b85078aa6) (w 0x156c2bc85348deb 0x14da190c3210def 0x116401444d189a2 0x15fc24846f98772)) (q (w 0x142237dc5310996 0x124c0d8450989a6 0x135427b81308927 0xa9c14a44f78a16) (w 0xd0c18882e1092e 0xd2c1d283c7067e 0x1bf61a58496854f 0x87a27cc4cf09f1))) (q (q (w 0x34412946ff8462 0x1c0e1fd84968e03 0x7a277c55309dd 0x16442ab4705886e) (w 0x140a291c5230e0f 0x145411545038b22 0x1c260fc849a8a2b 0x153a385c3f1092d)) (q (w 0x62401444cd899a 0x12e437c84ba8e1b 0x1c3e14583e68df3 0xedc388c465096d) (w 0x68c122821e8e27 0x1c5e22083e08e2b 0x13ea382c4350e09 0x25c11244d389a6)))) (q (q (q (w 0x1c6612c829489f7 0x1c6e29885910a99 0x13aa38ec09706e5 0xf7a264c0210992) (w 0x1bac2aa44eb84f6 0x1c862ca853a8e3f 0x155229fc5830a7d 0x113c25b47238b2a)) (q (w 0x135429d832a8e4b 0x133c2ad83d889ab 0x80c24c453b8a6a 0x1ca6101849a8e4f) (w 0xf0a395c6f10afd 0x48c0ed472d8716 0x14962bc85248e5f 0x123208ac11503b5))) (q (q (w 0xa241f347318d9a 0x19241a3863c8e67 0x1cde16a82748e6b 0xb5c39cc381003d) (w 0x1cf616682c08e77 0x1aa39fc11d0275 0xe1438240338066 0xb2c13a47418962)) (q (w 0x162c294474384b6 0xf5437b831c8a53 0xc7a3a3c26d0e8b 0xcaa3a4c58709a2) (w 0x130425f474b84f6 0x130619083d4897f 0xc7a3a6c26d07a9 0x3dc373474f8086)))))) (q (q (q (q (q (w 0x135e26b80168ea3 0x12e23a6c4210e99 0x107c1eb47538876 0x139627280208eab) (w 0x130a3abc2fb0781 0x10841ea44c38b1a 0x108c13783d48eb3 0x1d6e08583e28847)) (q (w 0x70a3aec2690639 0xb0c1b9475f8462 0x132c2ab83d68ec3 0xfaa2abc4910afe) (w 0x48c1f747638246 0x1cc639883d68ecb 0x12323b3c2010931 0x7f40ed47498e92))) (q (q (w 0x140639085008ed3 0xbec3b5c38b0781 0xcb428081b28edb 0xcb2280c0590086) (w 0x1bec18f476f80b2 0x1dc6390857c8df7 0x16023b9c0f707b1 0xf437d44cd899a)) (q (w 0xcac358831c8b03 0xf4a358c27b04da 0x14421e9c003000a 0xf823bac5430aa6) (w 0x194043410f821e 0x1de61e484148eef 0x3dc0d885050dcd 0x15962c185648dcf)))) (q (q (q (w 0x6d23bdc10b07c1 0x1334246477d8086 0x14c436044cd8eae 0x14c62a684cb8996) (w 0xd44394477f8eae 0xf5c391850a8f03 0x1c8e08580f70392 0x159c267850f0391)) (q (w 0x1e0e07b83d6899f 0x1d4a3c2c3d30911 0x15840e483e1047a 0xf4436f450b8a16) (w 0x1b7e21e83de8ac3 0x87a3a9c1ff010d 0x1c842a54787833a 0x1a5410d83728f13))) (q (q (w 0xf5a10dc487057e 0x25c3b0478b8842 0x154c2a84761800a 0x15e42b383de8aa3) (w 0x9ec3c6c32b0a82 0x1bbe377848c8f1f 0x1e460e586c90391 0x132e24684cb0afd)) (q (w 0xc6600180070631 0x141e29b85070365 0xc7229bc30d0679 0x15da395c48d0e56) (w 0x6b424445778af2 0x140038265035b 0x1b1c2a04793852a 0x1e5e22a84b68f2b))))) (q (q (q (q (w 0x1e6617d826d0541 0x144a3cdc45b096d 0x160c2ac45138a3a 0x1e760d184888ab3) (w 0xc72299c5830a65 0x9ec13682a10de6 0x14ec18e458385f6 0xf7c38f83d48a77)) (q (w 0x1e7e12d82c28e3f 0x6c238fc27b0e3d 0x129c31447a18a0a 0x138e2c584e28f47) (w 0x17ea3d2c4a90c01 0x1e4c1a247a78952 0x1ea606683448f27 0x1e8607b87a10f05))) (q (q (w 0x12ea3d5c4a90c89 0x1ebe12687ad8772 0x1eb601486d30f59 0x17023d8c2d30609) (w 0x178a3d9c5bb094e 0x10ac3d987a103c6 0x93c0bf847d083e 0x92c01447b5844e)) (q (w 0xff43d887b50f6f 0xee41d283af07f6 0x1ed625c84b7076e 0x1ee60d787b7040d) (w 0x11ec23f84350609 0x7f4127817f0f77 0x125c1a8834d0f72 0xedc1dc87b50932)))) (q (q (q (w 0x1ed625b84b9074a 0x1ee607b826d0a75 0x1ef605b81af0475 0x33415386e3070d) (w 0xa41dc84bb0186 0x116422a87bd003a 0x1ef605b87b508ae 0xd143dfc2610585)) (q (w 0xa406480cd06e6 0xebc18783790976 0x116422b844f0f7a 0xd3438147bd8f6a) (w 0x1834360860a8e07 0xf5c2ad85790a6a 0xebc3a087b301ee 0x125c1fe8475096e))) (q (q (w 0x1ef4258842b083e 0x1e8c311455b8e06 0x18c23a2c74504da 0x1f062fd87a38956) (w 0xedc36747458e8a 0x1d1638187448f87 0x1eb436cc4590db1 0x1d163e187450f5b)) (q (w 0x107c25887ad0f79 0x156a3a2c7c30e8a 0x1f0c3a283470f5a 0x12e436987b48ab7) (w 0x1f0c215844f0962 0xccc38683ec8e8b 0x1c2c1f884b90772 0x11563e184550f2e))))))) (q (q (q (q (q (q (w 0x1e4a2adc7450ab5 0x1164014824d019a 0xc3c25d84b70da6 0x1c0c0d7855b075e) (w 0x1efa0d7c4550f86 0x3341b9834506f2 0x1c9422c80290192 0xebc18784bb096e)) (q (w 0x133c1ef455b8f86 0x148c15144cf8216 0x148e136800d07aa 0x16662f385e50b32) (w 0x18d431385230b51 0x8043d98599099e 0x107c23a849903c2 0x1bcc15144cf8876))) (q (q (w 0x16fc136800d063a 0x148e31a86270b52 0x149c2a9856907bd 0x1834136800d0546) (w 0x148c3d9859d0c16 0x12c40dc849907fa 0xa541328489099e 0xcfc1a2835104f2)) (q (w 0x156c22a87030f26 0x9343e186d3047a 0x10ec06686e30e4a 0x17e20dcc3b9096e) (w 0x14ec13686290952 0x2d40e1826581e2 0xa8e2578435070e 0x12c42408237032d)))) (q (q (q (w 0xa8e24c82070546 0x19dc0aa826501dd 0x12c405b8387003a 0x120c3d882a308ea) (w 0x12dc3928129090e 0x156c3e180290772 0x1b4c306870308aa 0x1b8c06182a7049a)) (q (w 0xc4414a834306a2 0x115406687030372 0x4a63e180290772 0x5562ec84a90b95) (w 0x4a41fe84990402 0xee439286d3035e 0x188a094c7c30052 0x6e625383d504da))) (q (q (w 0xd02132c29d0781 0x125410184870066 0xf6c07881c50386 0x174430f863304ca) (w 0x9e43818741016a 0x6e420f8705016e 0x15542a5856707c6 0x142c28785950af2)) (q (w 0x8f42ad81af0392 0x107c1c4824b0046 0x1c0c3dd87b108fa 0x116425b83a50f86) (w 0xce085812902fe 0x7a424d83510b39 0x1eca019c03303c2 0x12ac32741b98856))))) (q (q (q (q (w 0x10ac0dc8033038b 0x12dc1d287b108fa 0x156c094845902fe 0x16c20dcc7030f86) (w 0x10ac0dc86030066 0x12dc1d287b108fa 0x1b4c094845902fe 0x17aa019c7030f86)) (q (w 0x10ac01985f1094e 0x12dc1d287b108fa 0x4a422c817f0496 0xce38187c30ab6) (w 0x8e43a087470c69 0xcc2eb86270e0a 0x11f420f81af08aa 0xe943e187030f62))) (q (q (w 0x4a40bf8459096e 0x12dc1d287bb07fa 0x1c0c094845902fe 0xce3e186f90f86) (w 0x142094c3fd0ecd 0x6be0e081bd0166 0x6e600d801d0475 0x7a132c37f0e71)) (q (w 0x1b8214ec3850706 0xf343b142a38486 0x6c00c8438854f 0x10e609181de8037) (w 0x1e1222ac11d03ad 0x2a434f40398072 0xcb223ac225043a 0x128c31844cf8726)))) (q (q (q (w 0x148e18784888a17 0x18da293c3af0979 0x8722a5c631094e 0x53c10e455b833a) (w 0x10041a6849e8acf 0x15e61ae849c893f 0x15e22cac0590b41 0x131427f45798802)) (q (w 0x2262c191002e 0x151c26f44c38986 0xe9425d44df802e 0x1a7e0b181528b33) (w 0x872271c4e30041 0x10c425846f38292 0x10b4217801e8df3 0x10be065821e885b))) (q (q (w 0x15b2381c0ab043d 0xc3c19e456d8b22 0x1c2e1e483ee8b23 0x11ee23d82e50901) (w 0x11fe17882e308fd 0x1bfa165c2cb0f3d 0x69421c46ff833a 0x15e610285788873)) (q (w 0x1d8239cc43d09d5 0xdc01c4745862e 0x62638000806f 0x5a01cc4dd002d) (w 0x138400b44c789b6 0x136e2738020802f 0xaa010c4e90041 0x13cc070402b89da)))))) (q (q (q (q (q (w 0x95e28f825681c3 0x150a256c58f0959 0x154c12b44dd8aa6 0xae28e802a84af) (w 0x13f2070c51d01c1 0x163427a44e18b16 0x62bd800089cf 0x136a01cc56f0071)) (q (w 0x151c01044db8ade 0x5e28d80168043 0x13a620a81630839 0x22276c2bf04cd) (w 0x3f2279c1a5034e 0x1240e081bf02d2 0x762024c0030342 0x2d419244f580ce))) (q (q (w 0xcb43ba81cc89fb 0x1476067806c8a37 0x67e1e8819f0911 0x178a28fc023077d) (w 0x13a40a8423f847e 0x13a601382e9083a 0x10b60a7842d082d 0x3ba2a1c12107dd)) (q (w 0x13922a3c1870316 0x11d2272c2f905ee 0x50c20c4475829e 0x19241c586508287) (w 0xe4c31f45538cb2 0xe5c320456f871e 0x154e2a9856f0c96 0x15be25284a30bfd)))) (q (q (q (w 0x15ee2d981f10b99 0x13c22c5c26f0639 0xb54133458d8072 0x7fc24c458f859a) (w 0x1d860ff849a8c97 0x1d5a3b1c48503b1 0xe1a3b3c32b0f12 0x1c6c18e4775816e)) (q (w 0x198c17d86288e37 0x1e2603281d88f0b 0xd243c9c065067d 0x15ec2474349861a) (w 0x10c37a874e8f3f 0xf6e07b83da8deb 0x8a611480450365 0xc8a3d6c4410c29))) (q (q (w 0xc8e27184d704de 0x5de0bb817b025d 0xc7a0bdc3510ec1 0x129430e45078a0e) (w 0x1ece02081b68f63 0x13c2346c10b0d19 0x122226dc0d709b6 0x1ed60d284f187a2)) (q (w 0x2ec06b82f90b19 0x122205dc3c30782 0xc7a06bc317034e 0xa94139458d808a) (w 0xd3434242a584b2 0x1941a887528d0b 0x21c05680da8ea7 0x1c8429047bd810a))))) (q (q (q (q (w 0x16d617d85b48f7f 0xf82150c7bf0541 0x109c1ed4107820e 0x5c29643db84de) (w 0x109e2bb8470802f 0x1c62296c0f70f15 0x4e23c5c34105da 0x223dfc11d03fa)) (q (w 0x1aa3e1c3cb079a 0x3d434747c5818e 0x1f1e122821c8d1f 0x1a7a2b9c7070ae5) (w 0x1f263c38223030a 0x1f2e10f81610449 0x88a35bc6b70a19 0x129c33347cd8156))) (q (q (w 0x8dc11c86e88f9f 0x8e400f46e98962 0x9fc33f47d1846e 0x1e541f1467f84fa) (w 0x1f4e07c83d68f2b 0x1a46137826b0d21 0x1acc07c80f5008a 0x1f5e1fa82928fab)) (q (w 0x126a3ecc45b0971 0x155a3edc351040a 0x34c1e1455781ee 0x1f7e1a7833e8fbb) (w 0x7323f0c05f0659 0x95415b45138a26 0x8ac01c851684ab 0xade09283ee8073)))) (q (q (q (w 0x1ba28bc38b0edd 0x1dc43a5406f8182 0x53412382248fc7 0x1f9e0c184168fcb) (w 0xaa3f4c14d0449 0x62c09347eb8082 0x1fbe0c481268fdb 0x10523f8c2450979)) (q (w 0xfdc3df47f385e2 0x1fd61db84ba8f7f 0x1fde15e84510829 0xac23fcc38b0659) (w 0x62c3f342f585ea 0xe2c19547e7824e 0x1d423fec27b0ff7 0x1b2190c26d0642))) (q (q (w 0x10c19047ff818e 0x4240bb83e08643 0x9bc135868e82ef 0x1a3e1c983c084df) (w 0x6fc0e1820101f9 0xf2422d83ee8403 0x109e21385849003 0x8823eac7d5063d)) (q (w 0x77a401c0b70156 0x1b2402c4bb0a3a 0x121c0eb81db019a 0xbe617c868e900f) (w 0x1d6228ec0350a39 0xfa2347c48f0d9a 0x8cc258411b8236 0xe0413287050d9b)))))))) (q (q (q (q (q (q (q (w 0xb5c05b801e9013 0x8b4117801e9017 0x8be0a7841a845b 0x1fbe0ed87ef03b1) (w 0x12622adc2310ab5 0x203e1fe880d83fa 0x1d2a408c25f04e5 0x15cc1ea48138e42)) (q (w 0x15ce17d826d08e2 0xbf240ac25f04e9 0x123200bc0a1002e 0x25c11142fd8fc6) (w 0x205e08384be8fc7 0x6ba365c6cb0919 0x1cc240cc1c1005a 0x3a4112481b8842))) (q (q (w 0x1354290481d84a6 0x148613c870a89ab 0xa52385c1ff0939 0x3dc365481f84c2) (w 0x13de27b81cc9043 0x39e0ed80e70201 0x1222163c2c70071 0x137c2564823833a)) (q (w 0x1bb618786ec895b 0x15aa412c0e501f9 0x3ac09245138a26 0x10c0f281b281d7) (w 0x206400187ee8367 0x75a0d7c19b035e 0x1ffa40cc1a3048a 0x1ccc01447ff8062)))) (q (q (q (w 0x1f1601887c48e67 0x1f1a40fc2e7103d 0xf4411747c78346 0x150e1e68542845f) (w 0x1402274c2f109d1 0x7c42ab450183ca 0x13d60d384f483e3 0xa2212c4250fa5)) (q (w 0x33437045578316 0x20a60bf813a904f 0xacc15a82d104e9 0x1ade35b86c2856b) (w 0x1d2a361c18d08d1 0x9ec13682fb0542 0x20ae23184b88543 0xedc416c461096d))) (q (q (w 0x4bc23783e0905f 0x20ae125882a88df 0x7f411280e9024d 0x2b400780849063) (w 0x75a06ec0db01ba 0xb2418448338232 0x1e6431342c985be 0xc404c42df8cba)) (q (w 0xdcc0558098906b 0x20e6066824e906f 0xb0a41dc0f70b61 0x9b438f483d859a) (w 0x20fe15f82928e3f 0xd820c9c19308f9 0x9343db4841801e 0x210e25185de8f6f))))) (q (q (q (q (w 0x12f241ac0c71069 0x14036484588ce 0x211e03381de80db 0x130c01f808b0055) (w 0x984160402b89b2 0xe4c3a5403f85ce 0x1be2045c56909ba 0xde41bd84c38fa2)) (q (w 0x212e25586109093 0x10641e8818502a1 0x138c28a4151882a 0xb6c05f815b014a) (w 0x5dc09781b1036a 0xf841f181c9039a 0x1bac34584d30a12 0x3dc1ec85550abe))) (q (q (w 0x10ba097c1e30216 0x2ac41a417781a2 0xc3c1b986ed039b 0x209c1f442db85d6) (w 0x1aa217c1db07d6 0x134e19e8345069e 0x1aa271c431082d 0x1b8419e83430626)) (q (w 0xe942cc84b70492 0xf1c16983068a2b 0x209e0b581c2860f 0x1e2241ac7d10962) (w 0x10ac20c484d83f6 0x1dde0fd8776909f 0x1a72428c28907d9 0x1a76111821d0192)))) (q (q (q (w 0x32411981450439 0xa72429c09b003e 0x215e3a088558466 0x1f4242cc4670971) (w 0x1c6c3b54435886a 0xe0c3e8471b84da 0x10d63a084350962 0x17fe25484a70bfd)) (q (w 0x7b62ce81ed0bc5 0x14da379c2330de5 0x7f4008476b868e 0xd74203485b83fe) (w 0x76a393c7270e52 0x12c3824729823a 0xa2257c4af037e 0x217636c84b908ae))) (q (q (w 0x66242fc3cb0011 0x66609d813902ca 0x21860cd81f50e51 0x218e22f845d0051) (w 0x219617880d10db9 0xfba433c0670f85 0xa3c0044869851e 0xfe4232885090d7)) (q (w 0xc9427e804e90a3 0x13f61268028809f 0x12e2436c11903bd 0xedc014486f88b2) (w 0x1d0c15848718772 0x21d622d84bc90e7 0x12c23afc19d0ebd 0x1a3a11bc237086e)))))) (q (q (q (q (q (w 0x17242ed85d90cde 0x7c42ed466f8bba 0x171a0f8c5c30cd2 0x20862ef866d1042) (w 0x170243bc4a10c2d 0x14a43cc5d901ee 0x21e0428087015a 0x21ee0c68185082d)) (q (w 0xa2247c1ed091d 0xb4413b487d8492 0x12a4333487f8556 0x128430146098c12) (w 0x186a304c609094a 0x42c34b46678ce2 0xade1fb82b69103 0xaae15582d10609))) (q (q (w 0x702168c83b0b95 0x9c12741c18336 0x185439c86188b97 0x181239cc60f0c16) (w 0x19b241dc6010882 0x1f12303c607094a 0x19b61a2833d06a2 0x50e0c6814302a1)) (q (w 0x262441c22d0385 0x18ea442c0ab0192 0x13442c2848d063a 0x6b2443c55d0d8a) (w 0xecc3db84b10fa2 0x182418a8007000a 0x1418a888506e6 0xb543a18737102a)))) (q (q (q (w 0x3241658372835b 0x22141b942cb804a 0x20e04182069113 0x22220d6c3770359) (w 0x1d0c39b8005062a 0x223601d80089117 0xa2445c3771115 0x1cdc40a800709d2)) (q (w 0x50c068837705aa 0x50e0d6888b06ce 0x7020d6c2f10051 0x1cac2fd41c183ee) (w 0x12da40ac6070f62 0x2dc0e1488b831a 0x6341f7488f816a 0x3441d6870d0052))) (q (q (w 0x1415f88889123 0x67c0d080089113 0x7ac346419f8912 0x7ae18a88888343) (w 0x1642346c19d1105 0xddc39b4591875e 0x12141e8888c9107 0x3fe0d480fe9113)) (q (w 0xbca165c0d10595 0x92401483b308ae 0x1b2c30d4893848e 0x6140bf816f01e2) (w 0x22543ce8252912b 0xb2c1198893062a 0x96412d831504d2 0x1af443f888304be))))) (q (q (q (q (w 0x52420d42598286 0x50c35e825910ff 0xddc441825f04b6 0xdcc10b848884b3) (w 0x1ae612386b89127 0x1cac33287590cd1 0x1d6431b4665910e 0x199644386650c72)) (q (w 0x96612c866984d2 0x8641b980d10359 0xc5420d887b0cf6 0x9620d6c25f04b6) (w 0x50c44181ad06ee 0x6140bf816e8433 0x3fe0ce80fe84b3 0x224a33dc71d0011))) (q (q (w 0x122235cc3150d72 0x8cc129825901fe 0xc5435c86bd0f3a 0x86416a82770802) (w 0xc54165825f04b6 0xddc0a18883035a 0x50e3ab860a81ff 0x2120d6c2d107b1)) (q (w 0x126044804900de 0xd0424480670d25 0xf440a3841a80df 0x2263d885f6810b) (w 0x220a3c4a50bed 0x8c23640938126 0x10540c3841a8433 0x96e25485aa84b3)))) (q (q (q (w 0xb2e01485430011 0x18d4317874b0c3d 0x121c08f81de85a3 0x17943a585ee823f) (w 0xa408f800888db 0x66c0fa81bc823f 0x1a4e3d686188b57 0x2235cc2bd0fe5)) (q (w 0xbb414a40318062 0x1eb6395860c8e3b 0x1423f9c2950685 0x221e0e181bd0406) (w 0x147a449c0f70a75 0x53c112451f804e 0x11b623685e8912b 0x17a617682f107dd))) (q (q (w 0x89244bc1ab0911 0x1dcc2e04899812a 0x15fc38384a10bb2 0x6a444a47738f3e) (w 0x159e0d48566912b 0x11f2045c08b09d5 0x872275c2e305e2 0x3dc2db422d845a)) (q (w 0x1ce430b489b8ba2 0x2276178846a8e73 0x205244fc1490d79 0xed41bb889f04d2) (w 0x1a5435c82590052 0x966441825f06ce 0x17142ee812f0be9 0x68c41087730cbe))))))) (q (q (q (q (q (q (w 0x82c11987cb0f0e 0x9dc1f983ff0c12 0x11640c943f384d2 0xecc1da82ab0052) (w 0xfca0c9c3750d7a 0x9641b482d501fe 0x64e0c986bd06ee 0x19a2155c2330da9)) (q (w 0x64e1bb819304b2 0x6b425488790a75 0x183418e85350d8a 0x220c34a82770802) (w 0x1ba4258823302c2 0xb5413486bd06ee 0x57c11641938326 0x179a0d6c68d033a))) (q (q (w 0x187a116c5b70216 0x1f2a12cc63305f6 0x18721f9c48706da 0x304183423f847e) (w 0x1b3435e40c1804a 0x1a540b084b08a6b 0x9d429a86bd0c12 0x3fc25d837705aa)) (q (w 0xaec01440ff8326 0x9d612080288327 0x2216ac81f0689 0x6ac3f1453b8d06) (w 0x177612182748b8b 0x17d610b82bb06e5 0xcfa32fc3b30d9d 0x11c2154c3450552)))) (q (q (q (w 0x19a633186550f0a 0xa0e03382830011 0xf82341c15f1049 0x13b2225c1090896) (w 0x55c00b44ed879e 0x1af418f83c30782 0xf440d48474802f 0x1a36136860c88eb)) (q (w 0x225a35cc233028d 0x50410e46c587a6 0x1b3637b87828283 0x88a36ac185043d) (w 0x2bc0df46e98352 0x53c07740ad815a 0x1bde0f381ca815f 0x1af435c837b0df1))) (q (q (w 0x9bc1ea46b990ee 0x1ae430e477387ae 0x106020826e8d73 0xf823c2c0bb0659) (w 0x5cc239410d821a 0x1b1c2bb844507c2 0x13b618a84ec82e7 0x223c3c3af096d)) (q (w 0xb5223ac24708ea 0x33406483730552 0x116401482a9875e 0xebc3c3865f0976) (w 0x12a430b47e3861e 0x1af2410c5f7102b 0x12a42fe4825846e 0x6141b3884e90f3))))) (q (q (q (q (w 0x124c106879086cf 0x79e13587d503ce 0x10a4398815908e5 0xb6c014402b8056) (w 0x63418782a90dc2 0xac33e420d8976 0x164614385908057 0x24a16dc2ef05b5)) (q (w 0x11a2049c373010a 0x22234c0250046 0x99e17782eb04ce 0x79a3c8c4b70d71) (w 0x173430787ad05ba 0x1bc430a85e30c1a 0x1a2c2c286c70afe 0x79e246857d0e42))) (q (q (w 0x17da3d6c4fd0975 0x118410687ad03ce 0xddc35c879108c6 0x67c208809283cf) (w 0x9e41ef86148127 0x10ec014809309da 0x1ae4230846301fe 0x79c24685850d8e)) (q (w 0x24e3c886bd0866 0xdac21980850011 0x24c18b83150d7a 0xaec04c83728127) (w 0x12f204cc025000a 0x942e540ff8496 0xaee25485f683cf 0xb0a049c0931041)))) (q (q (q (w 0x24c30d441185d6 0x10602280408127 0x1af41b584330109 0x7360e6837286d7) (w 0x12dc25d82db0d85 0x18dc223863c85b7 0xd6e1ad8760888f 0x13410183570091)) (q (w 0xaa441786dc8093 0x13625d82db096e 0x12ec25b81e70d85 0x86601282188553) (w 0x132276c7470c55 0xde4161404d861e 0x183c04586128587 0x171a045c4410c16))) (q (q (w 0x11062ef862d0f72 0x19022e5c35d0ec1 0x1fba36ec6250d0e 0x5ac258476180ce) (w 0x5ae1bc86bd0fa2 0x1c9c15481f9035d 0x224412884902d6 0x16ac15441af8126)) (q (w 0xde40b587d1035e 0x6be04488251092 0x1418b841106e5 0x126c040835e8823) (w 0x16ac24a80828b57 0x30c064841100a6 0xdec3db824f1072 0x1c94367801506f2)))))) (q (q (q (q (q (w 0x12ec0c683fb0066 0x6bc0498089096e 0x1cdc18a809880a7 0x9340c686988107) (w 0x10c12d40998976 0x158c37885cd063e 0xdcc403810507c2 0x104212dc60d110a)) (q (w 0x96c30a4037806e 0xbac1bc8037041a 0x172c04c84bb0d86 0x10ec0d78053080e) (w 0x17dc0498089096e 0x96c24a82ae84b7 0x22141b983151106 0xbac1728379006e))) (q (q (w 0x1b8400880990d86 0x101c25d824d0b96 0x22404984b700a6 0x4c436b877a806f) (w 0x178c2d9810b01ee 0xabc00585cd0c2a 0x7ac18482991106 0x79c154843b06f2)) (q (w 0x12dc203820d0976 0x7840d78053006e 0x83604980890936 0x167407b81e30de9) (w 0xd742f1860d0b66 0x101c01b820d0b9a 0xde0d7809300a6 0x191c31586870c71)))) (q (q (q (w 0x182c2c1860e80a7 0x14c30686dd035f 0x10041fe804d0c2a 0x22425b843b006e) (w 0xde1bb83750126 0x13601780a700a1 0x32406682d506e5 0x146187834d0052)) (q (w 0x16fc2d483210c4d 0x26425b40538bae 0x26610284988127 0x29e02181e50d6d) (w 0x12ec32f845900a1 0x118c02841e5896e 0x12dc16d84bb105e 0x8362ca862e80a3))) (q (q (w 0x96e31486e70b81 0xaa414cc7251041 0x1734053859c85ab 0x29e307860d0bc6) (w 0x183430a81af0c25 0x89c053835d0c32 0xb541bd83750df2 0xa6402884bb047a)) (q (w 0x20a053c037092e 0xd7c17282b106f6 0xa6402883750d86 0x126442d864b092e) (w 0x29c12686e1006e 0x29c04984bb096e 0x21240fc82a880a3 0xdc24c829900a2))))) (q (q (q (q (w 0x120423d830480a3 0x24e1ae84968107 0x182c053c4210ae5 0xcf20d7c6130c2e) (w 0x7e61a6833f0506 0x189a141c27905e9 0x194c32e865b014e 0x14430e42998c6a)) (q (w 0x12a431b4051828e 0xb5608883e08553 0xe4415c42f58892 0x95e26e82570656) (w 0x141a086c4450219 0x14430d42b9808a 0x19f408684be860b 0x202a086c4d909ae))) (q (q (w 0xcdc28e416d82da 0x9561628254866f 0x1d92162c3d10859 0x118c23a4411879a) (w 0x11262418888885b 0x6b223ac3cb1121 0x1abc29d41ad803a 0x14760c684fc88f7)) (q (w 0x20d229dc19d0f91 0x69c3b04573803a 0x276429809c8b07 0x107443d82cf007d) (w 0x1c341f78029030a 0xea425c80d1007f 0x116c25b839f0792 0x165611b8264873f)))) (q (q (q (w 0x1c4c25b83b9007d 0x116c3c383c90fb2 0x16a60d38846807f 0x11d2224c3cf0891) (w 0xc2c14475851e 0x276001809c8b07 0x13622d5c4290fa5 0x162c2d5865b8b1a)) (q (w 0x1a1e35987728cbf 0x262049c3fb0125 0xd9c40a409987fa 0xecc014845910de) (w 0x17dc3d88305076a 0x1a66200880c86cf 0x1afc2f1882b1029 0xe24307859d0052))) (q (q (w 0xc141da83b30c1a 0x1b1c23787828d6f 0x1434287870709f2 0x118c25c823d0392) (w 0x78407b810b0c2e 0x126c2f185b30952 0x182c1ae85cb0af2 0x184c30c80290542)) (q (w 0x29e21e80a68543 0xed435b82a10c1d 0xd9c30683890766 0xa862fb87b1060a) (w 0x1852182c74f0b5d 0x100424b42a18542 0x186c1ba82a086cf 0x11be125886e8543))))))))) (q (q (q (q (q (q (q (q (w 0x205235bc6c90d2d 0xa8615085cd1092 0x1b5e2d988810bc5 0x6c2150c2a10bed) (w 0x20c40ef46dd8082 0x12c2373c1a303b2 0xde41bd86a70e0a 0x1c9e24582a10deb)) (q (w 0x10b41e782bf0839 0x1f92216c463029a 0x10b621681ab012e 0xac4277800b00e9) (w 0x1b0c0e582e50a22 0x12ec23486e1047a 0x13041c48269096e 0x78402c80430d7e))) (q (q (w 0x15e424c85e30b3a 0x1c7c30584010d32 0x185430c8617087a 0x20141e980d68017) (w 0x4140d182450b96 0x155437583e10dae 0x182c00585b30a5a 0x186430b843d0e3e)) (q (w 0x1c9c30686150c1e 0xa8429a86a1083e 0x1da2005c5cd0916 0x9ec3cc40758346) (w 0x41403a85e281af 0x133c38b80570d92 0x6da03ac53f0aca 0x56c2af81b78a12)))) (q (q (q (w 0xf0a07cc0f90b56 0x3e426240d581aa 0x1bcc35e40f982ea 0x8ac28085e30346) (w 0x11cc21484df0a32 0x167402180d501f2 0x12d430b823d0af2 0x15d42cb82f90942)) (q (w 0x82c09580750a9e 0x9fc045848b0542 0x1a4c1c9878d04fa 0x1834309800b0c3a) (w 0x183c30a87270c32 0x19f402d80008087 0x133c2258107098e 0x16ac1ed865f0b1a))) (q (q (w 0x1564299853f0aca 0xe4c3c6827d04fe 0x163405f84e48003 0x63c39084d1099e) (w 0x11cc2aa855d02ea 0x205a03ac78308e2 0x15042a286c70fd6 0x22e05f80bd099e)) (q (w 0x38428187b3097d 0x4240bc85630ad6 0x8ac045867d0896 0x136426f84d70a32) (w 0xe4c3c6827d04fe 0x28c0db408b81ee 0x1142c683c30a72 0x12d403a84290116))))) (q (q (q (q (w 0x153c2ba859705f2 0x10c2d980f70002 0x184c30c86930726 0x82c30a860f0c3a) (w 0x1c9c005848b0542 0x12ea000c5cd0c1a 0xf7a005c3b50492 0x68c0eb404384fa)) (q (w 0x1d63e58152808b 0x2045c36f0441 0x171444340a39092 0x6c35e816b02c6) (w 0x40ce82310962 0x2094051848b0542 0x22c43f40018002 0x28e38681da8117))) (q (q (w 0xd9a05ec6a10a69 0x19408a40bf869a 0x3863e2837281ab 0x179207cc1af0c31) (w 0x17bc2f685f3014e 0x21dc30e40a78be2 0x68c1208832820f 0xacc12f82b48213)) (q (w 0xbcc1bc830a822b 0x29e05385e68257 0x1520adc83d06e5 0x1d3432a416b816a) (w 0x3820bac6570c4a 0xc3c19e833f103e 0x5e60d484f081c3 0x6be187866d06e5)))) (q (q (q (w 0x120423c8181032d 0x6de36a82228303 0x1940ff80a30f11 0x1b8417581ae8147) (w 0x12ec00582450d86 0x1441d784b7017a 0x14600086b9075e 0x1443f181e5092d)) (q (w 0x600086b9075e 0x128431b825b0bb1 0x6be3c7805280a3 0x13ea0ebc4410c79) (w 0xdd400041e58356 0x8ae10186e48003 0x96e1f482ef07d5 0x97e1f5855707cd))) (q (q (w 0x18a210dc4310435 0xde43a242b58f32 0x22a179c3c90f86 0x1af41bd84310292) (w 0x2262045c3790d4e 0xbe61f782cb01d2 0x48407488990051 0x22c08340e987d2)) (q (w 0xc2e23582b68243 0x48600082f30241 0xfac1f3818b08d5 0x171c19085ae867f) (w 0xd9e31e862d0bbe 0x4aa028c0510c39 0x1a8c133828d0326 0xfcc24481a90356)))))) (q (q (q (q (q (w 0x941bc86bd04ee 0x4ae0908001004e 0xfd4399845d020d 0x401380250256) (w 0x1f2c35e41218242 0xf2c1e68009012e 0x4860008121090a 0x4ae32a82b50cc5)) (q (w 0xcfa090c6f50241 0xdec1b9821b04c2 0x2418a8489042e 0x99e18b88968327) (w 0xfba10dc21b0011 0x984185818d0312 0xdcc1bd821b0012 0x64c244879d042e))) (q (q (w 0x64e13386ad04ce 0x6a4368836b020d 0x64e00081210326 0x64a10bc18d08d5) (w 0xfa20c9c00105e6 0x86e12f870d0dc2 0x99c24485f50011 0x48609081930d5e)) (q (w 0x1a9c0a2c1450445 0x9de0d483790d7a 0x4840d4848906da 0xad621085c28243) (w 0xbce2e2869f0a69 0xb341e480270d4e 0xf2c004809706e6 0x4842418001079a)))) (q (q (q (w 0x18f2090c6f50326 0xdd40904193860a 0xdc4091881c8243 0x9c01284870d5e) (w 0x12243ce80ea8247 0xbc41f383f70246 0x401385e905da 0x1d411240eb8242)) (q (w 0xfd4149854280eb 0x52c112821b031a 0xaac35e41238052 0xefc23a814b86d2) (w 0x99c004802906ea 0x18da155c0010242 0x191426a812b8256 0x1d9c31643058942))) (q (q (w 0xc1432486590cd6 0xe2419f8279050a 0xe8400082670012 0x48407582ab0762) (w 0x9e418281d68617 0xc2c15b83f707ea 0xec4068808b08d6 0x1e7415580230742)) (q (w 0x3ac09083891046 0x22e13386ad0002 0x11ac07487d705f1 0x48c01180d1112a) (w 0x6a4368852306e2 0x3ac133808b000e 0x22e37a81210002 0x1d2074c6830445))))) (q (q (q (q (w 0x3ae01180090356 0x22091c359092d 0x99e44e818703ca 0xfb4004818303c9) (w 0xfb20c1c2670052 0x60e0c1870d042e 0xe6c1ce81230526 0xf241e683cb0242)) (q (w 0x1262091c0010116 0x25c03a825303a2 0x9c178800907da 0xf2c24281210306) (w 0x404583c9079a 0x15410280508307 0x89c0dd80b303c2 0xccc0db803b093a))) (q (q (w 0xefc04b828b0676 0x60c17680090052 0x121424181210246 0x22c1e483cd0796) (w 0x94c03a40518002 0x2cc35581b68167 0x25c1e483cd090a 0x2ce000808b0f86)) (q (w 0x147c35e823305e5 0xf243e183cd0242 0x48e1ba808b0002 0x48c1d682750b51) (w 0x1441f287c30166 0x1bd4000808b0242 0x127403d801080a3 0xa2c1a681150682)))) (q (q (q (w 0x344075407b8906 0xf341e48051012a 0x4090808b0796 0x119414683e680a3) (w 0x2ce16983088117 0xa208ac2471089 0x402881150e22 0x2b605680da8243)) (q (w 0xecc014824710b1 0x2c02881210002 0x10bc22a40db80a2 0x46a090c11d03fa) (w 0x144c3ad411b88be 0x9ec08581e900b2 0x48e1d9871080b3 0x79c127870d1051))) (q (q (w 0x14b42da85bc8307 0x6de33484710b9a 0x7320ddc1a50da1 0xf2c04541cd8586) (w 0x1084213848c8117 0x1c1c2bb81b683a3 0x186a0dbc57f0b0a 0x6de0f881b70f3e)) (q (w 0x12342c286c70e71 0x7a612384ba83cb 0x12220f8c1f703b1 0xb6412a42178f86) (w 0x5061238140849f 0x56e173826102b5 0x209a129c24b10d9 0x56c1b9425582da))))))) (q (q (q (q (q (q (w 0x21d41e4821a82b7 0x18ca133c023004e 0x1b6c357417582ea 0xf5213ac48706e2) (w 0x1812127c40b049e 0x93a146c6630952 0x14a4191813d087e 0x9bc26b805b09c2)) (q (w 0xcac19680410b1a 0x15f4390856d0de2 0x108c21287590416 0x12342bf87070842) (w 0x1834307881b01ea 0x16ac2c584ac8083 0x12cc02086370b1a 0x12342bf86f10e0e))) (q (q (w 0x5c430c85cd0416 0x206c3ea87588083 0x12342bf86f10e0e 0xa340aa86170c1a) (w 0xaa42fd40418082 0xe241b2804080b7 0x10630d83af06ee 0x9d437f8097042d)) (q (w 0x10415d8247033a 0x91c0a5413d8c2e 0x178416e86b68297 0xaca0aac4a90c02) (w 0x7dc20283610022 0x66c12581d904a6 0x9a4135814b02aa 0x161436387070eb2)))) (q (q (q (w 0xcac13c857f03ca 0x104306832d00ae 0x12342be87210712 0x10609e8377075e) (w 0x197416e8423002d 0x1b1c38380410cae 0xa6c2c385510b0a 0x18342bf86f103ca)) (q (w 0x12342be87210712 0x5e09e8377075e 0x19fc21480f30e61 0x9f402f805d021a) (w 0x183c00b86168083 0x52c1504017875e 0x4f400b8377075e 0xddc06d82ba802f))) (q (q (w 0xaec36c8617002e 0xddc30640178c2e 0x4363ec801681e7 0x9e409ec32b0c1d) (w 0xe2408681891002 0x15f43908017075e 0x4f2086c61b091a 0xa84246857d0e42)) (q (w 0xe241d78017085a 0x136c1e1413d86ee 0x212437885cd0b1a 0xcb43b7805f04fe) (w 0x184c30785e30c2a 0x1c842bf8171027a 0x12342c385510afa 0x5c21683af0542))))) (q (q (q (q (w 0x43441583770712 0x20fa086c0f3002e 0x86c400841d07ea 0xecc1d78189030a) (w 0x41e48463076a 0xfdc08d413d86ee 0x4f43ec414b8792 0x5c08683770002)) (q (w 0x11141f040178d76 0x15fc378858b0082 0x1a0424685850d8e 0x17413f827d00be) (w 0xcb419583c30142 0x1bc43908551063e 0x12342bf857d0b0e 0xc5413088368083))) (q (q (w 0x17e00283cb07de 0x1362086c8011029 0x27c2d98473031e 0x105c27183f9083e) (w 0x113430b83c904ce 0x8433e85710952 0xa4c19583950722 0x1c842c5810d04f2)) (q (w 0x16142be86f10aee 0x186c30c848d0afe 0x3cc02f86130bee 0x119c3cb8189030a) (w 0x12cc1ee8845022a 0x5c40118027002e 0xb244394021864e 0x43622c84b6813f)))) (q (q (q (w 0x60a08ac26b04ad 0x139c07d413d801e 0x64426284ff0b1a 0x37c239812d02b2) (w 0x1c1c40d84210846 0x16142bb857f0de2 0x10f434b80df891a 0x12342c286c701f7)) (q (w 0x55600b81e8825b 0x1b1c0b880fb0f49 0xddc150848d0b0a 0x1a0207dc617064e) (w 0xca402e83e3022a 0x4f40f6405d872a 0x14ac02e81cb03c2 0x16cc02083950992))) (q (q (w 0x182c25e823d0342 0x178c06b858b05ba 0x118c07f86150c26 0x8c1b280fb0812) (w 0x14942c3803702e2 0x1bc434585850d8e 0x12342be87210afe 0x3cc0aa82a1002e)) (q (w 0x18641bb83270042 0x1f82010c017021a 0x109432d4037872a 0x1eac2fe40418846) (w 0x17e2010c1550042 0x15fc38384a90e9a 0x1614292812b091a 0xa2c146805b091a)))))) (q (q (q (q (q (w 0x17c0e686ed04f2 0xddc42284670312 0x5540118027002e 0x8416d8021061e) (w 0x182a010c01702aa 0x2104156405b8f32 0x1763a182c9013e 0x4340108463096d)) (q (w 0x9e43cc4021802e 0x86010861a80bf 0x840008467096d 0x742010c01706ee) (w 0x27e31d863704b2 0x12ea06bc4650051 0x9b430540fb802e 0x5c3cb860d0cca))) (q (q (w 0x45c12d411586ee 0x17433d4117879a 0x22c14481170906 0xddc1fc80290e66) (w 0x11ea02ec021002e 0x7242f1411790be 0x45c1e683ef020a 0xa242be868b022f)) (q (w 0x72c3ea85c8827b 0x1bec01e803b00ae 0x4f418b81ab012e 0x1bc440d868f04d2) (w 0x12342be868b0afe 0x8f443e86170ce2 0x4541bb80210c1a 0x11c08b403b81f6)))) (q (q (q (w 0x19cc3af81bd0412 0x206c3ac80f104d2 0x15f4345857f0e0e 0xa24118819d091a) (w 0x17411e86d30c2e 0x1e5c07d8249022a 0x186430d803b002e 0x8406b80170f2e)) (q (w 0x1d201dc0fb0492 0x1194014809504ee 0xec3f882450346 0x19ba01dc0170042) (w 0xcaa023c5cf04da 0x1840f8405d8722 0xee01d882081af 0x37a06bc19b01ad))) (q (q (w 0x178c21e86970222 0x12342c286c70c2a 0x37e01d83770c1a 0x185a02ec27f00b9) (w 0x1b3c36940df81be 0xddc31c87a70976 0x1b3c01440f1802e 0x45632e800b8016)) (q (w 0x209433e80410b99 0x1b1c38382f50c32 0xdc2bf86f10b0a 0x12442be872100ba) (w 0x37c08a80f10c26 0x10600b80210076 0x10433888250c31 0x2c2f9404181be))))) (q (q (q (q (w 0x37c01080170082 0x2c43c40418576 0x8400b80410c8e 0x2e30d861701be) (w 0x1614096842102e5 0x18543068617091a 0x13f201dc3770076 0x1864020c4bb0d9e)) (q (w 0x2c01080170076 0x5c25b400b8c36 0x2f605e800a8077 0x444364858b0055) (w 0x174087804307c2 0xdc2fb86190c2a 0x1b1c2bb85890c26 0x1bc42be87210b0a))) (q (q (w 0x10ec2f1848d0afe 0xec22d80bd01e6 0xae00580170e4a 0xaa021c4fd10e9) (w 0x183c00b80210f5a 0xac230803a8057 0x111416a402b8016 0x140c36e831c8077)) (q (w 0x1e6c150405d8de2 0xddc00580bd0056 0x159c004400b802e 0x8cc2e2869510fa) (w 0xae35e84330292 0x334064815b0dd9 0x8401480fb061e 0x186205ec0170016)))) (q (q (q (w 0x18aa02dc61300b6 0x16c30640df8d82 0x19c424885850a4a 0x1bb413c828b033e) (w 0xf2402181eb019a 0xc3c014837710ea 0x2c05e802b0e4a 0x1852021c0170042)) (q (w 0x18c3ef405b8dde 0x139411485cc80c7 0x13242a483990782 0x184c22184450bee) (w 0x140c30c861500b6 0x123c2c385510afe 0x1604224405b83da 0x9e40ab805b033e))) (q (q (w 0x12cc19380b90e4a 0x18c0f680c906ca 0x7ac06686ed052a 0x2f435e80f30056) (w 0xa407d824d0086 0x5c010800b061e 0x27a021c1230057 0x18dc31a8639087a)) (q (w 0x6dc15a85c080b7 0x1fc03c81ad0332 0x1dec08286bd00fa 0xa641f086ed067a) (w 0x84293843b05de 0x16143638403061e 0x1b3c0218377091a 0x86015800b002e)))))))) (q (q (q (q (q (q (q (w 0x4ac16f86df01bd 0x5c367817504f2 0x6740df406386ee 0x1e437b80470462) (w 0x1bb419e805700fe 0x16c010823d00c6 0x1bc429286c70d16 0x15fc2c2857d0e0e)) (q (w 0xddc18780a7091a 0xac00586cf0086 0xd3c2c84021802e 0x86015800b0042) (w 0x11e1bb836301c1 0x11c14386c509a5 0x2c18780170042 0xb6c021802b004a))) (q (q (w 0xac00580170d9e 0x91425d400b8086 0x208400b800b0043 0x186c0158017105a) (w 0x12dc22d88208017 0x2c06d80170002 0x223c443400b86ee 0x2e1ba800a802f)) (q (w 0x3fa015c88b0b31 0xdfc3e8404388c6 0xf1a02dc4b1008f 0xa0a031c2e505e2) (w 0xc743fd83c104d2 0x161c37887210aa2 0x1e61c5857f0afa 0x1ae203ec2ff0561)))) (q (q (q (w 0xb5c1c3407f8016 0xeec00583be813f 0xa4140807c814f 0xfdc090407d84e2) (w 0x2f61fb84988173 0x326258823304c9 0x992066c065010d 0x1c741a040df8866)) (q (w 0x13c01680050dc6 0x9ca016c30d064a 0x13e03580050706 0x9406787190ed5) (w 0x1e2c371404f809e 0x512070c347061a 0x128c32740f18352 0x13c07040f38942))) (q (q (w 0x722027c347005a 0x2ac07440fb847e 0x8c42588705111e 0x142c31e40e9833a) (w 0x43e05880d881ff 0x219c0904111878e 0x4561fb819b10c2 0x1d4c3c480c30159)) (q (w 0x18b2056c2030336 0x33c12f41178946 0x52427141218676 0xddc00041238032) (w 0x32606f80c88003 0x6d4052815d058d 0x37e24983d70d96 0x6c4052815d0071))))) (q (q (q (q (w 0xe940154039836a 0x1694255859a8057 0x4ae2518610814b 0x802096c2fb0e35) (w 0x7c00b80b501ca 0x67434e8163053a 0x5e11884b105ae 0x6600c80b50401)) (q (w 0x7c29d802f0ae5 0x67400180190df2 0x6611884b105ae 0x2c028c37700a1) (w 0x193200bc019002e 0xbc425d40198946 0x1be205ac1e70972 0x12ac31140e58702))) (q (q (w 0x178a0a2c5f9027b 0xea441641558366 0x31406e41578052 0x3c3c980650eee) (w 0x3760058610818b 0x129425581598c3a 0x1884190862e82b7 0x18fa0aec5a30b72)) (q (w 0x129425586490016 0x1df4282875082e3 0x1ea20b9c0f703c6 0x21ac1f7870d01a2) (w 0x60e25585fa82eb 0x49601481250bd1 0x4861a081210679 0x19820c2c14f0dd1)))) (q (q (q (w 0x1d2c2e941898946 0x36c095418f8b9e 0x129c30b41918c3a 0x11840cfc6110333) (w 0x12ec0c682490052 0xe2406d8191096e 0x21641dc8028831b 0x1c4c36987130976)) (q (w 0x4ae095861c8343 0x17320d5c0db0342 0x34439941ad8d7e 0x1e6c0a583c90fb2) (w 0xac20a5c3f708b6 0xb8c04581350e6e 0xa4428871105da 0x12c2045c249048e))) (q (q (w 0xe1c35381358036 0xf2c14284870b1e 0x1b42075c0eb00ea 0x32c07581a90632) (w 0x12ec42c8465014e 0x6440a5808b0972 0x125c10281ab06be 0x22e06d83f7017a)) (q (w 0x1a1a075c1ad0c1d 0x16720a5c7070de2 0x18340c6801701d6 0x16b43bf859e81d7) (w 0x15340a141ab8b4e 0x13b40a1c74f0de2 0x55411384b1083e 0x71c3a785390a12)))))) (q (q (q (q (q (w 0x176c3bf85ce82ab 0x2fc30981ab02aa 0x18340c6801701d6 0x1904358862481d7) (w 0x1d5c32341558ca6 0x19343b6865c8357 0x1c842a681ab0e96 0x9b418e852f0de2)) (q (w 0x15e43ed81550c16 0x63406d808b01d6 0x14c40d5408b8c1a 0x18340c6860b0d62) (w 0x190c096862681d7 0x36c075864d0cba 0x1a642f140eb8c1a 0x125c102835e825b))) (q (q (w 0x4b407583f7017a 0x1ac432940eb8116 0x1a640fe8625017a 0x63407585ed0c82) (w 0x1862045c08b0c1a 0x3ae30580bd8efe 0x18ac2e781430b3d 0x2fc0c68017017a)) (q (w 0x184c04587db0c1a 0x2f6251861c8117 0x22a05fc0330255 0x1afc2ce40998132) (w 0x4b630785cd0bc6 0x22c05f880f0132 0x183406d8017031a 0x26608b86228117)))) (q (q (q (w 0x39205fc8430ba9 0x9c1284047808e 0x9043f440e5804a 0x107416782c0822f) (w 0x6741114143882e 0x6360f1872282ab 0x6ae22884530051 0x6b61d483ab0051)) (q (w 0x12e02581f7037d 0xa20d8c7750961 0x6ce417882b0f5e 0x12c209ac2390269) (w 0x12ac2d8409f813e 0x6de0588306836b 0xa2c34282f10241 0x8ea090c34d07ea))) (q (q (w 0xb4c0c0808b0252 0x2dc00e837f0706 0xd4c03f81b08253 0x59c24083c50106) (w 0x2dc24b8129003e 0xe5c32640838962 0x71430141298c86 0x10ac00b81818bfe)) (q (w 0x6f604184370d7a 0x6020e2c0f303ad 0x1b340c941c78856 0xd7407985df0b8e) (w 0x10dc14e86bd083e 0x1af40e2842b092e 0x10ac0de8437053a 0x3b40a941938106))))) (q (q (q (q (w 0x6040558803043e 0x54e23f86ce81db 0x602076c0d101d9 0x1af407684bb0492) (w 0x1c143dd84590052 0x10dc215873b02da 0x3b60c981530106 0x5b410387150301)) (q (w 0x10ac38280ab0d7a 0x29c0864153886e 0x24c0a9410d8052 0x1264041819301da) (w 0x34425b4093837a 0x22c0c040ed8972 0x1af4215873b0126 0x24e0418437053a))) (q (q (w 0x1af407987cf0ca1 0x3ce041842b086e 0x65c045880f0169 0x12dc076817f014e) (w 0x11dc07980330972 0x10dc39d829d0126 0x5742e940838106 0x16940b986308127)) (q (w 0x3ce31185bb0baa 0x434076844f0301 0x17aa0aec0b502a7 0x2079c4a301e6) (w 0x1932000c08307e2 0x1ac430741738956 0x4f63d1813d02e6 0x17f42fc86b10c01)))) (q (q (q (w 0xfc41fd813d0bf6 0x16fa09ec0010106 0xfc41fe85d71126 0x16e20bfc08304da) (w 0x5fc3a5818f025e 0xc74297872108da 0x82c1f883fd04da 0x182c09e808307f6)) (q (w 0x1e5209ec08307f6 0x179c168810b04f6 0x18bc30f85b70c6a 0xfc41fd83fd027a) (w 0x13743a5413d8106 0x6d42dd417f8ad2 0x5fc13d875b031f 0xff4000813d10ae))) (q (q (w 0x12ac2f5417f8106 0x40bf81938bc2 0x18020bfc13d10ae 0xfc4000817f02e6) (w 0x183c09e88570106 0xfec09e8857028a 0xf6209ec0010106 0x3dc0f18131053e)) (q (w 0x16cc2f1810b0eb6 0x1b1c27c850d0e0e 0xfec30581318a1e 0x405f808307fa) (w 0x2fa0b9c13d0066 0x215c34640bf8002 0x78c07d85f7025e 0x2fc2d985e30216))))))) (q (q (q (q (q (q (w 0x4f4019860b02e6 0x2fe04183fd07f6 0x20c1f880010031 0x4f401980bf0cc2) (w 0xa9200cc08307e2 0x14dc03b83250706 0x126c00c83890dc6 0x1de1ab80830f02)) (q (w 0x1d0424481b91021 0x4c407d812e817f 0x1734136810b03c6 0x20c1fe85b30bc6) (w 0xfc400086110312 0x1ac402940fb8106 0x15542a9881280a7 0x3dc2d283d906b6))) (q (q (w 0x19342ea826d0642 0xff405e863f0b76 0x3ec000808307e2 0x4c62518366825f) (w 0xc6c07d812f02f6 0x4f604183fb07fa 0x16ec2ea83210b49 0x404183fd027a)) (q (w 0x3ee07d812f02f6 0x3ec00b80010add 0xfec00080990c3a 0xfec30540998106) (w 0x33c42e40fb8106 0x7fc0d1824503b2 0x147406b40cf8042 0xb4c23e8457021a)))) (q (q (q (w 0x11bc25781970362 0x404183fd0336 0x8dc101822b0066 0xc6c000822b02ba) (w 0x60206bc0990066 0x400c83890e4a 0x12c40dc81b0825f 0xd6c0e38001027b)) (q (w 0xc6c00080d7025e 0x92408640d78132 0x641c484bb0d9e 0x35c40480e9019e) (w 0x264019808307fa 0x12e421d81ae819f 0x81c01082450712 0x3a41af80930936))) (q (q (w 0xfec1f883fd1012 0x264019831b0106 0x24a06bc0cf01f6 0x6b41af870900a6) (w 0xfec1f883fd0712 0x3ec019831b0106 0x10404c846f019e 0x54a020c09908de)) (q (w 0x10405a812f0b2a 0x404c803301ae 0x1640b885fc8083 0xfec0278001014a) (w 0x40a2808307e2 0xff40c7808307f6 0x40c980830002 0x14e02080010f82))))) (q (q (q (q (w 0x64094812f0cc1 0xfc40298635009e 0x104000808307f6 0x8340198130809f) (w 0x8b40f7800d09ee 0x179c2d085d11136 0x187c31885b70c6a 0xfc41fe804f10ae)) (q (w 0x104000808307f6 0x10400087c0801b 0x3421a800d002e 0x341868076801b) (w 0x14e020860c809f 0x641c5837d0c25 0x54006804f0092 0x14c04183fd07f6))) (q (q (w 0x13c30780010c22 0x4425400d80a6 0x106422340198bee 0x11f40cb817d08de) (w 0x6c400e82cd05a6 0x14f421d87070eaa 0x1ff407b827b0f1a 0x16dc31a862f0716)) (q (w 0x18cc2e8861f0c62 0x6440480e910ae 0x20c1fd83f107fa 0x6600680410002) (w 0x104000885701fd 0x2fa00ec0190066 0x126c01680e1039e 0xfc43e08347061a)))) (q (q (q (w 0x104000808307f6 0x74006801902f6 0xd1c2858734803b 0xc9c019801d0e12) (w 0x3402080010032 0x13a417684108003 0x1e6c06880a7016a 0x361e487d908b6)) (q (w 0xfc0d0830f0301 0xedc19b811e8033 0xc4c18884bb0772 0x151c09b8206803b) (w 0xa425c84970936 0x121c24183310772 0x1fd425d801d0cee 0x56c3a385f8803b))) (q (q (w 0xc3c09e841f0f82 0xc3c2a5402d861a 0x12dc21d80f9061a 0xb4369882f076e) (w 0x126a016c001003a 0x1fca019c34303a6 0xe9428a883903ce 0x1edc17780328083)) (q (w 0xe9401584b70082 0x6400e802d0696 0x9408840198622 0x101a00ec29505c2) (w 0x2c4015c3c70606 0xb406c802a805b 0x362015c34b092e 0x4016c307036e)))))) (q (q (q (q (w 0x741a180690056 0xd2c188849b03fa 0x121c24180b88057 0xb406183068083) (w 0x1261f8834b01ca 0x1044016810f00c5 0xd2c21c833900d2 0xca016c3f10cee)) (q (w 0xb402485dd0522 0xd2c00c802b0dfa 0xd9c18780f28057 0xd9a016c019061a) (w 0xc3418783f701e6 0xce37e802b0032 0x741a180c100d5 0xd2c189831107fa))) (q (q (w 0x7637e80330056 0xac00e82070935 0x10e4016401d8696 0xc4433b82cb10ca) (w 0xe9c19b83350626 0x4203801d0746 0x3bc09f82648057 0xac089849b026e)) (q (w 0xd2c33b84870906 0x741d183a70052 0x3aa00ec6130dfa 0x18742858611071e) (w 0x64186830f003a 0x7fc06640198002 0x761a8830d0626 0x7fc00e80d50029)))) (q (q (q (w 0x6600c8677090e 0x182200ec4a70c21 0xae0cf800b00a2 0x1efc39f81650201) (w 0x7f424f81bb0026 0x484387401387ee 0xa2c03d82a70cee 0x21ac19d8438805b)) (q (w 0x6940d381748067 0x1e4c06880a30dc2 0x1261a886750522 0x28a019c4f50065) (w 0xcc0688049090a 0xd443c986750522 0x1cbc33b403383fe 0x7fc0328033090e))) (w 0x29c17485608067 0x340768247024a 0x116c3ec839f0f36 0x498792)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,2040049),(5,2089179),(6,9408897950512930537658),(9,616563962963247929968853065880),(11,16711639221),(12,9187446938639141363892),(13,131957302050973),(14,1785963),(16,140202632241335),(21,2040042),(22,616564265785021177927317250216),(24,106663500800151),(25,1121523315238166681),(27,1540284404713578527),(28,93091309842839976410521636),(29,1612350795918270511),(31,140203505017047),(32,1121523314969731241),(33,1148547112495407279),(34,855786745887121574),(35,15772426421),(36,9408897950512259186856),(37,6936800029964349186201),(38,116558635663509),(45,15839535285),(46,15384967396431199903765),(47,12101960390808229814345),(54,963877533245440151),(55,581897108391433735659549286578),(58,70729171052474814881349786),(60,933476914734918036279056326741),(62,70125261608049452212535432),(63,219),(66,1062978718233108643),(67,534854176828936405283429826696),(68,2080954),(69,1121519466746175657),(78,8043699248328822980763),(79,1008926177527038108),(83,1008928926440472734),(86,75263897380730225351139464),(87,71032730672951778725888163),(89,131956429430990),(93,871543943390403539658929799191),(94,2080859),(98,4543794606302456801364909315399833),(100,15772426427),(106,64986552030362042941857945),(109,136903896236219),(110,2089050),(111,107605761685018846140211236),(115,55617340021346421800476822),(120,846779545894019226),(131,2081002),(132,842274297670394025),(138,9187518998431061680297),(139,8670811988391068295322),(141,8671014676765800259753),(145,1071985919098577069),(149,2080986),(150,7896026217646117339221),(154,131957100290205),(160,9408686257138100986029),(161,71939757254718455763452074),(163,1523839),(165,1878060423946084380),(168,71939794188730202729169068),(170,846779546430947482),(171,1148547112696660126),(172,1032282),(173,59),(181,116560313385109),(182,1941693),(187,1004406083547447455),(188,129206710657187),(193,116560715538516),(194,1058449279075770522),(198,3984960624771434192937),(200,139654688571579),(204,1917019),(213,132507192090782),(214,140202833862830),(216,1062972671993217228),(217,140203504885943),(224,824258248618221716),(252,75263823593768775262331042),(268,1144046262788341919),(279,1062978718233223331),(283,16174719149),(298,1067452629435916436),(306,1843372),(311,3136257270044453732370),(334,1745068),(337,1076469725167837367),(348,382838957433856029),(354,8892402629444485013660),(382,544992186069606473),(396,981902380739748003),(411,122609707712663),(420,999917329071923353),(536,15906726044),(609,129206307954844),(613,8120868937),(614,544997683829129289),(621,2877899259225504448536),(625,1071985919098437788),(629,1085497267535339696),(633,13020618931),(641,3416373),(643,382838957433856020),(651,12618009845614806229017),(653,3468379729814993813526),(656,1071985919433949255),(658,3481929),(665,3449173),(680,3514721),(681,1144037465285902431),(685,104466155479210),(691,1058450378654703779),(701,98967321780281),(705,8486470648993630453907),(709,22817710157),(710,186922681409565),(713,3383679),(714,16175079605),(725,195720653479981),(741,136902688039065),(750,113262516986039),(771,139654621249656),(805,136904768413849),(819,136351657132089),(827,14430134434),(828,65288746528717261354745992),(833,11476992165),(836,2809977),(840,3136257265096450080786),(841,131956831412335),(842,1062978719374139562),(845,140203773485214),(850,873801694353637530),(851,13691756731),(852,130307900022971),(855,14698569890),(857,186922681409555),(858,129208120131762),(862,1794220),(867,3481959),(871,140203907596495),(873,140201558532283),(883,616563659809352239834249511062),(888,3416405),(892,15772123292),(895,104466155479194),(896,1144036913717887150),(897,855787295844221085),(899,3416421),(901,1121523865061089433),(906,1148521271623344282),(912,3383639),(916,8523224525002509721750),(917,8120868932),(918,1585320401255981088),(921,71939646596776409353797790),(926,119860593516738),(932,8120868884),(939,1585329197751713865),(942,22818627669),(943,102816485245076),(945,1022421581367271574),(952,3088727),(956,1071986469458731210),(962,7140254965627992685187233973764120),(974,124258908332215),(976,486421748863377449),(984,2080827),(986,129206710624419),(987,140201558532279),(990,67707815720608279433494664),(995,1148521271623344298),(998,846779546229620893),(1000,13691756725),(1004,140203505017022),(1006,193524851810398),(1011,71335294362929935181734050),(1014,1076486766054400162),(1019,8892393622247847977167),(1020,1540284404982276118),(1023,117658147291287),(1025,104466155389085),(1036,1148520721666203814),(1040,1917114),(1045,140203504623791),(1053,8855473085557985108026),(1061,1785915),(1062,7932955736241568293017),(1063,1085498367852232874),(1066,14295736507),(1069,136901614297225),(1073,131407411994782),(1074,16040845503),(1076,8781690634858913095846),(1080,140202699579566),(1085,1062978719843868847),(1094,63475763668198435427893396),(1098,1058450378587398298)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2108333,get4 s2108333 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2108333 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (w 0x13e42a83850df1 0x542c180ad010d 0x1cca00ac06503fe 0x14608d802908ba) (w 0x12ec25c84630359 0x924123815680a7 0x3c33c405380a6 0x8c053804280b3)) (q (w 0xc04d4027804e 0x16002809a8007 0x2201ac0350011 0x25c004402f805e) (w 0x18e03380088087 0x22033c0910011 0x116c3bc4009811a 0x1ae0d1811680d3))) (q (q (w 0x12a03bc67703f1 0x69406a404b8336 0x1be279806e80f7 0x31200ac0330029) (w 0x52041c1fb069e 0xfc006401586a2 0x4e08a8012801b 0xc601880c70009)) (q (w 0xc601880c70005 0xfe1d883ad0051 0x212a029c0530055 0x14e02985f70016) (w 0x12dc25c824710e1 0x1fe403983c2810f 0xe4c0ac40738716 0xba420e408d8716)))) (q (q (q (w 0x24e2ee821c8123 0xb0204bc0c90055 0xf4420b841b05d6 0x16343484007800e) (w 0xbdc1c683c08133 0x28e02182228137 0x1bc435980990e55 0x12ea04cc48d0afe)) (q (w 0x1ea052c24902ee 0xf24028407b83f6 0xba40a1405187f2 0xb3400340a7883a) (w 0x2343074007845e 0xaf4042408d8c26 0x13cc0b480930146 0x27a042c15f0d2a))) (q (q (w 0x192a00dc4b10036 0x4ea049c5cb080e 0x3c2051c13902ca 0xa741bb86a7013a) (w 0x2a4018409d8706 0x8c12480748153 0x2b6071812680eb 0x222058c35d0e15)) (q (w 0x4a029c09700a6 0x19da009c0410066 0x21c2019c08300f6 0x83c258404188c6) (w 0x10ac36782e90832 0x924123802908ae 0x22627586ce8107 0x1eda04bc1a9015d))))) (q (q (q (q (w 0x77a057c4bb0d9e 0x62c035821d0152 0xc2035c1a3030e 0x2a610e8225046a) (w 0xef203ac0cb00e9 0x27205ac2f10432 0x16343c2409d870a 0x113c04184b88173)) (q (w 0x1c5401881d88107 0x6740fb82450096 0x5240ca816e8063 0x4c016404b8466) (w 0x14c045401387ea 0x27c20787cc805b 0x36c0d1816d0036 0x643ce80530002))) (q (q (w 0x1fb420c401b802e 0x2234108821303be 0x6c411a82cd00aa 0x5e41e780630962) (w 0x5406d81a30d6a 0x643ce802d00a6 0x56015801b002e 0xf3c20780090445)) (q (w 0x68c3ce81790013 0x29a00cc6a90862 0x7541438343016a 0x25c2b385dd0f8e) (w 0x120c33b8311029e 0x10cc35481030032 0x1e0a780068033 0x20ac1de401b8cee)))) (q (q (q (w 0x1b9a02ac0530052 0x154011824300ce 0x1dc031806f050e 0x6c3ce8179079e) (w 0x401680db0032 0xd340098053002e 0x49a009c02b002a 0x68c0548045029a)) (q (w 0x1b200ac02d01b6 0x401682430126 0x36c0098319006a 0xabc01280b28033) (w 0x7fc24a885b00da 0x98c12e8019002a 0xb42038053006a 0x36c00983190002))) (q (q (w 0x10c40a68802802b 0x68c0ef87e7024e 0x6e12280bc8033 0x122418c80150032) (w 0x36c00986110346 0x1ac0934015805a 0x84c16681df0832 0x10c437c83870422)) (q (w 0x660d1888d0156 0x2a420984b90179 0x5ac00c86110346 0xf3c00b80010126) (w 0xb400a848307a2 0x184200ac05301b6 0x5400cc0db0036 0x6e381809e802b)))))) (q (q (q (q (q (w 0x184400c87d90179 0x5600a805581b6 0xcdc03e80210431 0x104c3538489006a) (w 0x1ffc0548895043e 0x15400980010346 0xb400a80b10022 0x1ed201ac0db00d6)) (q (w 0xd40ef40638632 0xc7430640358346 0xac42cb82690a66 0x18742a982e5096a) (w 0x90c12282a30052 0x1540938035047a 0x14c21d80db00c6 0x5405880110026))) (q (q (w 0x9040354011805a 0x4606d8011006b 0x1140ff835f092d 0xd409380110032) (w 0x15400a8053005a 0x4606d801300c6 0x6406d84b90255 0x272008c02b0022)) (q (w 0xa2009c0110346 0xbc403a82330282 0x12e4010829d009e 0x91400881a30026) (w 0x4600883770256 0x1e02780db000d 0x1aa421880ab0309 0x12140044007800e)))) (q (q (q (w 0x4e02781908013 0x12dc10a80910da5 0x2406d812b0972 0x10c402780070d52) (w 0x6623086d2802b 0x1aa42068221017a 0x184400a84310156 0x16ca00ac04f01b6)) (q (w 0x178c30a85cd031a 0x644024823d083e 0x5400d84890cee 0x10c4004801101b6) (w 0x22c00b80070d52 0x153405d4007809e 0x146c15c842900ba 0x42c0f187a10a0e))) (q (q (w 0x1c430786130b66 0x430c85e3025a 0x6425d40018c1a 0x36c1c48553096e) (w 0x89c0004009809e 0x5c00885cd0962 0x6004804f000e 0x185403482cd0361)) (q (w 0x13c06d80010026 0x6027808b000e 0x21c00c80410975 0x36c3088001017a) (w 0x601580c9009e 0x1e30785170b39 0x4004c4ab0bed 0x17dc3d8800b0c22))))) (q (q (q (q (w 0xb340a840018002 0x8dc25887d10972 0x462158083089e 0x138c1e7873d109d) (w 0x8ec0b381610112 0x20c227800b016e 0x10ac25880110856 0x4e000861a8023)) (q (w 0x199a00ac0010c0d 0x20ec25a40018002 0x7ec0ed4017894a 0x90c0ec401980ca) (w 0x68c21587f70052 0x128412186170ec6 0x128c30884a50bee 0x18401181e10c3a))) (q (q (w 0x6e00081f30b3a 0x2c30880110331 0xdcc308401b8036 0x21a443283448043) (w 0x77424284f3051e 0x4aa011c11d0e52 0x19dc1a28871007e 0x408c806500f6)) (q (w 0xbb4014402b8af6 0xcb4307402d81a2 0xd602b8689011a 0x28c073403f8066) (w 0x15ec01f800f0272 0x7cc2ce81e10002 0x6c2e6403f8b9a 0x90c00b861c8037)))) (q (q (q (w 0x5e000823d0f6e 0x1061ee869307c1 0x68c022c15b0bed 0x164c00b81d90093) (w 0x78400d848d0afa 0x1674019808d07ba 0x46401485cd03e6 0x5e01f857b0002)) (q (w 0xcac13c875d0561 0x15fc2be86f10e42 0xd54306808d091a 0x3c0f080250f7a) (w 0x7cc2ce80330c1e 0x17342bd80010602 0x1e4308401b802e 0x1b1c020861d0016))) (q (q (w 0x183400d848d0b0a 0x5c01287bd06aa 0x183c007861303c2 0x40f9859d0066) (w 0xfc08285cd0af6 0x7cc2ce8033006a 0x3e2bd80010b9a 0x5e30980b90c19)) (q (w 0x5c1aa87dd00b1 0x15442d5832d00ae 0x161c38386f10e42 0x1864246857f0afa) (w 0x183c046800f07fe 0x184c2bd80010066 0x3e2e681f30b3a 0x161c2a8808d0ead))))))) (q (q (q (q (q (w 0x184a00bc613091a 0x3c3058619099a 0xd1402f860c8037 0x19dc00d83890692) (w 0x186400b806500f6 0x7cc2ce857b0002 0x182c24685850a4a 0x5e2e68613001e)) (q (w 0x18741c7807f0c21 0x400b8613015e 0x214025401b8712 0x10ac25186110d7a) (w 0x187402284a10c2e 0x5c2bd8001015e 0x424016884c802f 0xbb414b80450346))) (q (q (w 0x15ec00081e1002e 0x3c1ee81f30b3a 0xbf430540178b9a 0x62007c01b001e) (w 0x16742bd80010056 0x183c02485cd03e6 0x3e0008017001e 0x19403d86770045)) (q (w 0x1ca40d18146802f 0x218c290832e8033 0x185c00c805700c2 0x5c307811d0942) (w 0x187440c80448033 0x1c8400b808d0032 0x185408e848d0afa 0x17340f9859d001e)))) (q (q (q (w 0x62bd800103c2 0x72007c3750c21 0x5e30b81070016 0x1842005c00b0061) (w 0xafc30840198d5e 0x761bc86108037 0x1842011c0950c21 0xdec3084025811e)) (q (w 0xae02186108053 0x12016c3650631 0xd94001400586ca 0x20409980ac8007) (w 0xf402b81c103b6 0x1bc4390831f065a 0x7dc0cd857f0afa 0x70c0fa86828063))) (q (q (w 0x156c37f804d037e 0x7400f40338462 0x1401740358052 0xf3c0158222800b) (w 0xf3c20a402f890a 0xb14015403f8036 0x372012c025007e 0x1a6c091402b8332)) (q (w 0x1a01fc19d014a 0x178c30984910ee2 0x9401181aa800f 0x51c02781068047) (w 0x114027802b0c3a 0x1874251800e804b 0xa400e84c2801f 0x7435386f88057))))) (q (q (q (q (w 0x3d404c40418052 0x16ac28184a501be 0x1734246857f0e0e 0x1864251802b0002) (w 0x3c30e80250c1a 0x104083400f820e 0x1874251800f002a 0x524014801e801f)) (q (w 0x68c3538223002b 0x7e2158023003a 0x840a4801b0d49 0x10ac01186a7006a) (w 0x1a9c00a82208037 0x534017887a802b 0x6400d80150e02 0x10ac01186a7030a))) (q (q (w 0x51c00e8107001e 0x7c0a340158c3a 0x41c007861d002a 0x12007c61d0946) (w 0x156c0aa82490006 0x674132816304aa 0x208402d80dd0462 0x11c0078595026a)) (q (w 0x91400580328007 0x66c00780250462 0x2e012860c800b 0x14401f802d01f9) (w 0x37401283c90d6a 0x8c4007819d014a 0x660018612802b 0x1854050803b09b5)))) (q (q (q (w 0x5403883c3006e 0x178c003808d0c1e 0x161436384cb0c16 0x26c3af857d0e42) (w 0x78424685870aa2 0x18643a4803d037e 0x3c00b801101ba 0x8c400580030c26)) (q (w 0x29434d8087033a 0x5c0078231033a 0x140c14007808a 0x9400780dd000e) (w 0x14006800e8023 0x34c018859a801b 0x17f41c5872d00e6 0x161c2a8857d0e42))) (q (q (w 0x12ac2bf86f1063e 0x12340028027001a 0x37400b80070006 0x6cc00c8011001e) (w 0x4c003800f002e 0x5c06480088007 0xe2002c00f01ba 0xc740a5826f02b6)) (q (w 0x2c2c6858b0d66 0x12442bf86f10a06 0xc00280010b9a 0x26) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H2 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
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
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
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
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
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
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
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
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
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
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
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
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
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
  have Z2700 := (m.sepC 52 (by decide))
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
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
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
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
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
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
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h64 h96 h110 h114 h122 h123 h126 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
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
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2108333 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1416,Z2693,Z4084⟩,⟨Z574,Z1773,(R Z2911 u128 128),Z574⟩,⟨(R (R Z896 u66 66) u114 114),Z2043,Z3563,(R (R Z896 u66 66) u114 114)⟩,⟨(R u71 Z1146 71),(R u126 (R u110 Z2371 110) 126),Z3860,(R u71 Z1146 71)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R Z1478 u125 125),(R u50 Z2754 50),Z4103⟩,⟨(R u6 Z644 6),(R (R Z1820 u44 44) u52 52),(R u61 (R u57 Z3116 57) 61),(R u6 Z644 6)⟩,⟨Z937,(R (R (R Z2141 u41 41) u44 44) u58 58),Z3652,Z937⟩,⟨(R u121 Z1252 121),Z2412,Z4021,(R u121 Z1252 121)⟩⟩,⟨⟨Z431,Z1571,Z2811,Z4124⟩,⟨(R u71 Z717 71),(R Z1900 u69 69),Z3318,(R u71 Z717 71)⟩,⟨Z1032,(R Z2220 u123 123),Z3721,Z1032⟩,⟨(R Z1319 u122 122),(R (R (R Z2456 u44 44) u46 46) u64 64),Z4043,(R Z1319 u122 122)⟩⟩,⟨⟨Z506,(R u65 Z1679 65),Z2846,Z4157⟩,⟨(R (R Z814 u25 25) u49 49),(R u71 Z1991 71),Z3380,(R (R Z814 u25 25) u49 49)⟩,⟨(R u70 Z1091 70),Z2272,Z3784,(R u70 Z1091 70)⟩,⟨Z1375,(R (R (R Z2616 u49 49) u52 52) u59 59),Z4063,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R Z1426 u96 96),Z2700,Z4089⟩,⟨Z579,Z1778,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z579⟩,⟨Z905,(R Z2061 u72 72),Z3570,Z905⟩,⟨(R u71 Z1153 71),Z2382,Z3864,(R u71 Z1153 71)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1487,(R u50 Z2766 50),Z4108⟩,⟨(R u70 Z667 70),Z1833,(R u61 (R u57 Z3123 57) 61),(R u70 Z667 70)⟩,⟨(R Z949 u67 67),Z2188,Z3661,(R Z949 u67 67)⟩,⟨(R u121 Z1260 121),Z2416,Z4026,(R u121 Z1260 121)⟩⟩,⟨⟨Z457,Z1576,Z2819,Z4131⟩,⟨(R u71 Z726 71),(R u70 Z1935 70),Z3328,(R u71 Z726 71)⟩,⟨Z1039,Z2253,Z3757,Z1039⟩,⟨(R (R Z1344 u25 25) u59 59),(R u121 Z2525 121),Z4048,(R (R Z1344 u25 25) u59 59)⟩⟩,⟨⟨Z519,Z1693,Z2855,Z4162⟩,⟨(R u65 Z830 65),(R u71 Z1999 71),Z3388,(R u65 Z830 65)⟩,⟨(R u70 Z1100 70),(R u110 Z2306 110),Z3791,(R u70 Z1100 70)⟩,⟨Z1383,(R Z2642 u123 123),Z4067,Z1383⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z1457,Z2738,(R (R Z4093 u32 32) u96 96)⟩,⟨Z618,Z1789,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z618⟩,⟨Z916,(R u121 Z2104 121),Z3578,Z916⟩,⟨(R (R Z1184 u8 8) u32 32),Z2387,Z3875,(R (R Z1184 u8 8) u32 32)⟩⟩,⟨⟨(R u65 Z405 65),(R u126 Z1514 126),(R u126 Z2787 126),Z4114⟩,⟨(R u110 (R u70 Z674 70) 110),Z1848,(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128),(R u110 (R u70 Z674 70) 110)⟩,⟨(R Z975 u52 52),Z2197,Z3708,(R Z975 u52 52)⟩,⟨(R (R Z1291 u25 25) u58 58),Z2421,Z4034,(R (R Z1291 u25 25) u58 58)⟩⟩,⟨⟨(R Z469 u66 66),(R Z1584 u96 96),Z2835,Z4139⟩,⟨(R u71 Z732 71),(R u70 Z1944 70),Z3337,(R u71 Z732 71)⟩,⟨(R Z1051 u69 69),Z2259,Z3762,(R Z1051 u69 69)⟩,⟨Z1353,(R u121 Z2532 121),Z4052,Z1353⟩⟩,⟨⟨Z527,Z1720,(R (R Z2880 u52 52) u64 64),Z527⟩,⟨Z845,(R u71 Z2004 71),Z3472,Z845⟩,⟨Z1110,Z2315,Z3824,Z1110⟩,⟨Z1390,Z2678,Z4072,Z1390⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1468,(R Z2750 u125 125),(R (R Z4098 u32 32) u96 96)⟩,⟨(R Z627 u69 69),(R Z1798 u67 67),(R (R (R Z3100 u122 122) u123 123) u128 128),(R Z627 u69 69)⟩,⟨Z929,Z2112,Z3603,Z929⟩,⟨(R (R Z1213 u72 72) u96 96),Z2408,Z4017,(R (R Z1213 u72 72) u96 96)⟩⟩,⟨⟨(R u65 Z412 65),(R u126 Z1526 126),(R Z2802 u114 114),Z4119⟩,⟨Z686,(R Z1876 u5 5),(R (R (R Z3259 u123 123) u125 125) u128 128),Z686⟩,⟨Z1001,Z2211,Z3715,Z1001⟩,⟨Z1296,Z2427,Z4038,Z1296⟩⟩,⟨⟨Z484,(R u65 Z1670 65),Z2841,Z4146⟩,⟨(R (R Z786 u72 72) u96 96),(R u7 Z1971 7),Z3373,(R (R Z786 u72 72) u96 96)⟩,⟨(R u6 Z1069 6),Z2266,Z3778,(R u6 Z1069 6)⟩,⟨(R Z1371 u123 123),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z4058,(R Z1371 u123 123)⟩⟩,⟨⟨Z557,Z1746,(R Z2906 u128 128),Z557⟩,⟨(R u50 Z863 50),Z2025,Z3512,(R u50 Z863 50)⟩,⟨(R u7 Z1124 7),(R u126 (R u110 Z2363 110) 126),Z3830,(R u7 Z1124 7)⟩,⟨Z1405,Z2683,Z4078,Z1405⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1417,(R Z2694 u114 114),Z4085⟩,⟨Z575,Z1774,(R u121 Z2942 121),Z575⟩,⟨(R (R Z897 u66 66) u114 114),Z2045,Z3564,(R (R Z897 u66 66) u114 114)⟩,⟨(R u71 Z1148 71),(R u126 (R u110 Z2372 110) 126),Z3861,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 Z311 71),(R Z1479 u125 125),(R u50 Z2759 50),Z4104⟩,⟨(R u6 Z647 6),(R (R Z1823 u44 44) u52 52),(R u61 (R u57 Z3117 57) 61),(R u6 Z647 6)⟩,⟨Z939,(R (R (R Z2143 u44 44) u46 46) u58 58),Z3653,Z939⟩,⟨(R u121 Z1255 121),Z2413,Z4022,(R u121 Z1255 121)⟩⟩,⟨⟨Z437,Z1572,Z2812,Z4126⟩,⟨(R u71 Z720 71),(R Z1901 u69 69),Z3319,(R u71 Z720 71)⟩,⟨Z1034,(R Z2221 u123 123),Z3722,Z1034⟩,⟨(R Z1320 u122 122),(R (R (R Z2458 u44 44) u46 46) u64 64),Z4044,(R Z1320 u122 122)⟩⟩,⟨⟨Z507,(R u65 Z1681 65),Z2847,Z4158⟩,⟨(R u65 Z821 65),(R u71 Z1993 71),Z3382,(R u65 Z821 65)⟩,⟨(R u70 Z1093 70),Z2275,Z3786,(R u70 Z1093 70)⟩,⟨Z1377,(R (R (R Z2618 u49 49) u52 52) u59 59),(R (R Z4064 u32 32) u96 96),Z1377⟩⟩⟩,⟨⟨⟨Z141,Z1428,(R Z2723 u49 49),(R (R Z4090 u32 32) u96 96)⟩,⟨Z586,Z1780,Z3052,Z586⟩,⟨Z907,(R Z2063 u72 72),Z3572,Z907⟩,⟨(R u71 Z1155 71),Z2383,Z3866,(R u71 Z1155 71)⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),(R (R Z1505 u32 32) u62 62),(R u126 Z2781 126),Z4109⟩,⟨(R u110 (R u70 Z668 70) 110),Z1837,(R u61 (R u57 Z3124 57) 61),(R u110 (R u70 Z668 70) 110)⟩,⟨Z951,(R (R (R Z2191 u41 41) u44 44) u59 59),Z3670,Z951⟩,⟨(R u121 Z1261 121),Z2418,Z4027,(R u121 Z1261 121)⟩⟩,⟨⟨Z459,Z1578,Z2824,Z4132⟩,⟨(R u71 Z727 71),(R u70 Z1938 70),Z3331,(R u71 Z727 71)⟩,⟨Z1041,Z2255,Z3758,Z1041⟩,⟨(R (R Z1345 u25 25) u59 59),(R u121 Z2528 121),Z4049,(R (R Z1345 u25 25) u59 59)⟩⟩,⟨⟨(R Z521 u67 67),(R u50 Z1701 50),Z2856,Z4164⟩,⟨(R u65 Z832 65),(R u71 Z2000 71),Z3390,(R u65 Z832 65)⟩,⟨(R u70 Z1102 70),(R u110 Z2307 110),Z3792,(R u70 Z1102 70)⟩,⟨Z1384,(R Z2644 u123 123),Z4068,Z1384⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z1462,Z2739,(R (R Z4094 u32 32) u96 96)⟩,⟨Z619,(R Z1794 u67 67),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z619⟩,⟨Z925,(R u121 Z2106 121),Z3579,Z925⟩,⟨Z1193,Z2388,Z3880,Z1193⟩⟩,⟨⟨(R u65 Z408 65),(R u126 Z1516 126),(R u126 Z2788 126),Z4115⟩,⟨(R u70 Z676 70),Z1849,Z3211,(R u70 Z676 70)⟩,⟨Z980,Z2201,Z3710,Z980⟩,⟨(R (R Z1292 u25 25) u58 58),Z2422,(R (R Z4035 u32 32) u96 96),(R (R Z1292 u25 25) u58 58)⟩⟩,⟨⟨(R Z472 u66 66),(R Z1585 u96 96),Z2836,Z4141⟩,⟨Z739,(R u110 (R u70 Z1946 70) 110),Z3339,Z739⟩,⟨(R Z1053 u69 69),Z2263,Z3763,(R Z1053 u69 69)⟩,⟨Z1354,(R Z2537 u114 114),Z4053,Z1354⟩⟩,⟨⟨Z528,(R (R Z1742 u66 66) u114 114),(R (R Z2881 u52 52) u64 64),Z528⟩,⟨(R u50 Z852 50),Z2005,Z3486,(R u50 Z852 50)⟩,⟨(R u7 Z1116 7),(R Z2328 u125 125),Z3827,(R u7 Z1116 7)⟩,⟨Z1391,Z2679,Z4073,Z1391⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1471,(R Z2751 u125 125),(R (R Z4099 u32 32) u96 96)⟩,⟨(R Z628 u69 69),Z1799,(R (R (R Z3101 u122 122) u123 123) u128 128),(R Z628 u69 69)⟩,⟨Z931,Z2117,Z3613,Z931⟩,⟨(R u121 Z1246 121),Z2409,Z4018,(R u121 Z1246 121)⟩⟩,⟨⟨Z417,(R Z1528 u96 96),Z2806,Z4120⟩,⟨(R u7 Z691 7),Z1889,(R (R (R Z3260 u123 123) u125 125) u128 128),(R u7 Z691 7)⟩,⟨Z1002,Z2214,Z3716,Z1002⟩,⟨Z1307,Z2430,Z4039,Z1307⟩⟩,⟨⟨Z487,(R u65 Z1673 65),Z2843,Z4153⟩,⟨(R (R Z789 u72 72) u96 96),(R u7 Z1977 7),Z3375,(R (R Z789 u72 72) u96 96)⟩,⟨(R u6 Z1071 6),Z2268,Z3780,(R u6 Z1071 6)⟩,⟨(R Z1372 u123 123),(R (R (R u50 Z2567 50) u52 52) u58 58),Z4059,(R Z1372 u123 123)⟩⟩,⟨⟨Z561,Z1754,(R Z2907 u128 128),Z561⟩,⟨(R Z866 u2 2),Z2028,Z3515,(R Z866 u2 2)⟩,⟨(R u7 Z1129 7),(R u126 (R u110 Z2365 110) 126),Z3854,(R u7 Z1129 7)⟩,⟨Z1409,Z2690,Z4079,Z1409⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1421,(R Z2695 u114 114),Z4086⟩,⟨Z577,Z1775,(R u121 Z2943 121),Z577⟩,⟨Z898,(R Z2059 u72 72),Z3568,Z898⟩,⟨(R u71 Z1150 71),(R u126 (R u110 Z2374 110) 126),Z3862,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 Z312 71),(R Z1480 u125 125),(R u50 Z2760 50),Z4105⟩,⟨(R u6 Z650 6),Z1828,(R u61 (R u57 Z3118 57) 61),(R u6 Z650 6)⟩,⟨(R Z945 u67 67),(R Z2167 u122 122),Z3656,(R Z945 u67 67)⟩,⟨(R u121 Z1257 121),Z2414,Z4023,(R u121 Z1257 121)⟩⟩,⟨⟨Z440,Z1573,Z2813,Z4127⟩,⟨(R u71 Z721 71),(R u6 Z1912 6),Z3320,(R u71 Z721 71)⟩,⟨Z1035,(R Z2222 u123 123),Z3724,Z1035⟩,⟨(R Z1321 u122 122),(R u110 Z2472 110),Z4045,(R Z1321 u122 122)⟩⟩,⟨⟨Z510,(R u65 Z1682 65),Z2849,Z4159⟩,⟨(R u65 Z824 65),(R u71 Z1994 71),Z3384,(R u65 Z824 65)⟩,⟨(R u70 Z1095 70),Z2276,Z3787,(R u70 Z1095 70)⟩,⟨Z1378,Z2624,Z4065,Z1378⟩⟩⟩,⟨⟨⟨Z161,(R u61 Z1432 61),Z2730,(R (R Z4091 u32 32) u96 96)⟩,⟨Z612,Z1784,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z612⟩,⟨Z911,(R u121 Z2093 121),Z3574,Z911⟩,⟨(R u71 Z1156 71),Z2384,Z3868,(R u71 Z1156 71)⟩⟩,⟨⟨(R u65 Z396 65),Z1512,Z2782,Z4112⟩,⟨(R u70 Z670 70),Z1846,(R (R u61 Z3129 61) u62 62),(R u70 Z670 70)⟩,⟨Z952,(R (R (R Z2193 u41 41) u44 44) u59 59),Z3696,Z952⟩,⟨Z1263,Z2419,Z4028,Z1263⟩⟩,⟨⟨Z463,Z1579,Z2832,Z4134⟩,⟨(R u71 Z729 71),(R u110 (R u70 Z1940 70) 110),Z3333,(R u71 Z729 71)⟩,⟨Z1045,Z2257,Z3759,Z1045⟩,⟨(R (R Z1346 u25 25) u59 59),(R u121 Z2529 121),(R (R Z4050 u32 32) u96 96),(R (R Z1346 u25 25) u59 59)⟩⟩,⟨⟨(R Z522 u67 67),(R u50 Z1707 50),Z2857,Z4166⟩,⟨(R u65 Z835 65),(R u71 Z2002 71),Z3410,(R u65 Z835 65)⟩,⟨(R u70 Z1103 70),(R u110 Z2309 110),Z3803,(R u70 Z1103 70)⟩,⟨Z1385,(R Z2645 u123 123),Z4069,Z1385⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z1465,(R Z2747 u125 125),(R (R Z4096 u32 32) u96 96)⟩,⟨Z622,(R Z1795 u67 67),Z3098,Z622⟩,⟨Z926,(R u121 Z2107 121),Z3598,Z926⟩,⟨Z1202,Z2389,Z3881,Z1202⟩⟩,⟨⟨(R u65 Z409 65),(R u126 Z1517 126),(R u126 Z2793 126),Z4117⟩,⟨(R u110 (R u70 Z677 70) 110),Z1850,(R (R Z3236 u59 59) u64 64),(R u110 (R u70 Z677 70) 110)⟩,⟨Z985,Z2207,Z3712,Z985⟩,⟨(R (R Z1293 u25 25) u58 58),Z2424,Z4036,(R (R Z1293 u25 25) u58 58)⟩⟩,⟨⟨(R Z473 u66 66),(R u1 Z1647 1),Z2837,Z4142⟩,⟨Z752,(R u110 (R u70 Z1949 70) 110),Z3341,Z752⟩,⟨(R Z1054 u69 69),Z2264,Z3775,(R Z1054 u69 69)⟩,⟨Z1365,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z4054,Z1365⟩⟩,⟨⟨(R Z551 u44 44),(R (R Z1744 u66 66) u114 114),Z2886,(R Z551 u44 44)⟩,⟨(R u50 Z854 50),Z2011,Z3489,(R u50 Z854 50)⟩,⟨(R u7 Z1118 7),(R u126 (R u110 Z2358 110) 126),Z3828,(R u7 Z1118 7)⟩,⟨Z1403,Z2681,Z4074,Z1403⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z1476 u125 125),(R Z2752 u125 125),(R (R Z4101 u32 32) u96 96)⟩,⟨(R Z631 u69 69),Z1800,(R (R Z3102 u122 122) u123 123),(R Z631 u69 69)⟩,⟨Z933,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),Z3620,Z933⟩,⟨(R u121 Z1249 121),Z2410,(R (R Z4019 u32 32) u96 96),(R u121 Z1249 121)⟩⟩,⟨⟨Z421,Z1534,Z2807,Z4122⟩,⟨(R u7 Z700 7),Z1892,(R (R Z3263 u123 123) u125 125),(R u7 Z700 7)⟩,⟨(R Z1025 u5 5),(R Z2217 u123 123),Z3718,(R Z1025 u5 5)⟩,⟨(R Z1317 u122 122),Z2432,Z4040,(R Z1317 u122 122)⟩⟩,⟨⟨Z490,(R u65 Z1675 65),Z2844,Z4154⟩,⟨(R (R Z790 u72 72) u96 96),(R u7 Z1978 7),Z3376,(R (R Z790 u72 72) u96 96)⟩,⟨(R u6 Z1077 6),Z2269,Z3782,(R u6 Z1077 6)⟩,⟨(R Z1373 u123 123),Z2594,Z4060,(R Z1373 u123 123)⟩⟩,⟨⟨Z562,Z1760,(R Z2909 u128 128),Z562⟩,⟨(R (R Z894 u66 66) u114 114),(R Z2034 u8 8),Z3517,(R (R Z894 u66 66) u114 114)⟩,⟨(R u71 Z1139 71),(R u126 (R u110 Z2367 110) 126),Z3858,(R u71 Z1139 71)⟩,⟨Z1410,Z2691,Z4080,Z1410⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z1422 u96 96),(R Z2696 u114 114),Z4087⟩,⟨Z578,Z1777,(R u121 Z2944 121),Z578⟩,⟨Z902,(R Z2060 u72 72),Z3569,Z902⟩,⟨(R u71 Z1152 71),(R u110 Z2377 110),Z3863,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z313 71),Z1481,(R u50 Z2765 50),Z4107⟩,⟨(R u70 Z664 70),Z1831,(R u61 (R u57 Z3122 57) 61),(R u70 Z664 70)⟩,⟨(R Z947 u67 67),Z2170,Z3658,(R Z947 u67 67)⟩,⟨(R u121 Z1258 121),Z2415,Z4024,(R u121 Z1258 121)⟩⟩,⟨⟨Z450,Z1575,Z2817,Z4128⟩,⟨(R u71 Z723 71),(R u6 Z1924 6),Z3321,(R u71 Z723 71)⟩,⟨Z1037,Z2252,Z3756,Z1037⟩,⟨Z1322,(R Z2486 u128 128),Z4047,Z1322⟩⟩,⟨⟨Z516,Z1687,Z2850,Z4161⟩,⟨(R u65 Z826 65),(R u71 Z1997 71),Z3386,(R u65 Z826 65)⟩,⟨(R u70 Z1097 70),(R u110 Z2304 110),Z3789,(R u70 Z1097 70)⟩,⟨Z1379,(R Z2641 u123 123),Z4066,Z1379⟩⟩⟩,⟨⟨⟨Z187,Z1456,Z2733,(R (R Z4092 u32 32) u96 96)⟩,⟨Z616,Z1786,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z616⟩,⟨Z913,(R u121 Z2102 121),Z3577,Z913⟩,⟨Z1176,Z2385,Z3871,Z1176⟩⟩,⟨⟨(R u65 Z399 65),Z1513,Z2783,Z4113⟩,⟨(R u70 Z673 70),Z1847,(R u126 (R u110 Z3204 110) 126),(R u70 Z673 70)⟩,⟨(R Z973 u52 52),(R (R Z2195 u44 44) u59 59),Z3707,(R Z973 u52 52)⟩,⟨Z1269,Z2420,Z4031,Z1269⟩⟩,⟨⟨(R Z468 u66 66),(R Z1581 u96 96),Z2834,Z4135⟩,⟨(R u71 Z730 71),(R u70 Z1941 70),Z3335,(R u71 Z730 71)⟩,⟨Z1048,Z2258,Z3760,Z1048⟩,⟨Z1351,(R u121 Z2531 121),Z4051,Z1351⟩⟩,⟨⟨(R Z526 u67 67),(R u50 Z1710 50),Z2863,(R Z526 u67 67)⟩,⟨Z840,(R u71 Z2003 71),Z3437,Z840⟩,⟨Z1105,(R u110 Z2311 110),Z3823,Z1105⟩,⟨Z1389,(R Z2646 u123 123),Z4071,Z1389⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1466,(R Z2748 u125 125),(R (R Z4097 u32 32) u96 96)⟩,⟨Z625,(R Z1797 u67 67),(R (R (R Z3099 u122 122) u123 123) u128 128),Z625⟩,⟨Z928,(R u121 Z2109 121),Z3602,Z928⟩,⟨(R (R Z1210 u72 72) u96 96),Z2394,Z3883,(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨(R u65 Z411 65),(R u126 Z1525 126),(R u126 Z2794 126),Z4118⟩,⟨(R u110 (R u70 Z679 70) 110),(R Z1874 u5 5),(R (R (R Z3258 u123 123) u125 125) u128 128),(R u110 (R u70 Z679 70) 110)⟩,⟨Z992,Z2209,Z3713,Z992⟩,⟨(R (R Z1294 u25 25) u58 58),Z2425,Z4037,(R (R Z1294 u25 25) u58 58)⟩⟩,⟨⟨Z474,(R (R Z1661 u41 41) u49 49),Z2840,Z4143⟩,⟨(R (R Z760 u8 8) u32 32),(R u110 (R u70 Z1951 70) 110),Z3372,(R (R Z760 u8 8) u32 32)⟩,⟨Z1057,Z2265,Z3776,Z1057⟩,⟨(R Z1370 u123 123),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z4057,(R Z1370 u123 123)⟩⟩,⟨⟨Z556,(R (R Z1745 u66 66) u114 114),Z2889,Z556⟩,⟨(R u50 Z860 50),Z2019,Z3508,(R u50 Z860 50)⟩,⟨(R u7 Z1120 7),(R u126 (R u110 Z2361 110) 126),Z3829,(R u7 Z1120 7)⟩,⟨Z1404,Z2682,(R (R Z4077 u32 32) u96 96),Z1404⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z1477 u125 125),Z2753,Z4102⟩,⟨Z633,Z1803,(R (R Z3103 u123 123) u128 128),Z633⟩,⟨Z935,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),Z3629,Z935⟩,⟨(R u121 Z1251 121),Z2411,Z4020,(R u121 Z1251 121)⟩⟩,⟨⟨Z428,Z1547,Z2809,Z4123⟩,⟨(R u7 Z703 7),Z1895,Z3317,(R u7 Z703 7)⟩,⟨Z1031,(R Z2219 u123 123),Z3719,Z1031⟩,⟨(R Z1318 u122 122),Z2433,Z4042,(R Z1318 u122 122)⟩⟩,⟨⟨Z493,(R u65 Z1676 65),Z2845,Z4155⟩,⟨(R u1 Z795 1),(R u71 Z1988 71),Z3378,(R u1 Z795 1)⟩,⟨(R u70 Z1089 70),Z2271,Z3783,(R u70 Z1089 70)⟩,⟨(R Z1374 u123 123),(R (R (R Z2615 u49 49) u52 52) u59 59),Z4062,(R Z1374 u123 123)⟩⟩,⟨⟨Z563,Z1763,(R Z2910 u128 128),Z563⟩,⟨(R (R Z895 u66 66) u114 114),Z2038,Z3546,(R (R Z895 u66 66) u114 114)⟩,⟨(R u71 Z1144 71),(R u126 (R u110 Z2369 110) 126),Z3859,(R u71 Z1144 71)⟩,⟨Z1411,Z2692,Z4081,Z1411⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
