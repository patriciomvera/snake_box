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
private def s2173218 : Store4 := (node (node (node (node (node (node (lf 9518817198302440767492) (lf 12080685108) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 10920724719606218145800) (lf 8486466157489704943750) (lf 129207851638955)) (node (node (lf 1433759) (lf 12214255633) (lf 1433759) (lf 1433759)) (lf 132503030833321) (lf 62128917192783) (lf 132507192107241)) (node (node (lf 6715326495144419672198) (lf 116560447045686) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 12416639129) (lf 136904298930329) (lf 3211535)) (node (lf 14966579351) (lf 140200551866551) (lf 9371954918370892693662) (lf 3424597))) (node (node (node (lf 1122437) (lf 15436128358) (lf 1122437) (lf 1122437)) (lf 8560118009301034107016) (lf 8560262138234951729288) (lf 16175177933)) (node (node (lf 10134659219) (lf 15704342545) (lf 10134659219) (lf 10134659219)) (lf 1387141674337476644) (lf 14698602707) (lf 25233924152)) (node (node (lf 119309428007063) (lf 131953878499386) (lf 119309428007063) (lf 119309428007063)) (lf 1531963) (lf 999919527894007962) (lf 3178789)) (node (lf 11208532131) (lf 104465954111648) (lf 15772475619) (lf 3490145))) (node (node (node (lf 110512261243017) (lf 12080021511) (lf 110512261243017) (lf 110512261243017)) (lf 12684992683) (lf 5436448843) (lf 69826438291535)) (node (node (lf 46731190542357) (lf 123155503644696) (lf 46731190542357) (lf 46731190542357)) (lf 1396149973103861782) (lf 1761367) (lf 2089087)) (node (node (lf 120409073901723) (lf 128657088397396) (lf 120409073901723) (lf 120409073901723)) (lf 1423171021246398492) (lf 1826911) (lf 3375413)) (node (lf 95119098552483) (lf 46734412128323) (lf 131407277777123) (lf 3342703))) (node (node (node (lf 1417349) (lf 15435874311) (lf 1417349) (lf 1417349)) (lf 11879702699) (lf 6376005711) (lf 140203773452495)) (node (node (lf 30238650343447) (lf 136350717116456) (lf 30238650343447) (lf 30238650343447)) (lf 1515577) (lf 119311441764553) (lf 3350935)) (node (node (lf 1548445) (lf 139652607492186) (lf 1548445) (lf 1548445)) (lf 1564735) (lf 123710025162959) (lf 3178821)) (node (lf 100616656707747) (lf 56630151028807) (lf 128108608430249) (lf 3416479)))) (node (node (node (node (lf 1204359) (lf 12483338298) (lf 1204359) (lf 1204359)) (lf 101716705222823) (lf 44535120453641) (lf 1062978719843958954)) (node (node (lf 1187857) (lf 13422362641) (lf 1187857) (lf 1187857)) (lf 12282405043) (lf 123709085573321) (lf 1085498367919587504)) (node (node (lf 1253401) (lf 126456051843126) (lf 1253401) (lf 1253401)) (lf 136901614297241) (lf 9150593986187843240088) (lf 3326223)) (node (lf 53328528793625) (lf 140200551833759) (lf 193520556818512) (lf 3359063))) (node (node (node (lf 1105927) (lf 16107217008) (lf 1105927) (lf 1105927)) (lf 129205167038635) (lf 113813212455107) (lf 62129856929895)) (node (node (lf 10403111059) (lf 16643981329) (lf 10403111059) (lf 10403111059)) (lf 103916265447603) (lf 14698569875) (lf 16712007864)) (node (node (lf 119307280490633) (lf 117661166649416) (lf 119307280490633) (lf 119307280490633)) (lf 105015911276715) (lf 1794261) (lf 3211559)) (node (lf 12013854883) (lf 13356277955) (lf 15772442787) (lf 3424613))) (node (node (node (lf 237585) (lf 12482723847) (lf 237585) (lf 237585)) (lf 15906250925) (lf 14027432139) (lf 132507192090831)) (node (node (lf 99516339626131) (lf 136349643374616) (lf 99516339626131) (lf 99516339626131)) (lf 101717107957927) (lf 1540282755446259734) (lf 140203773386943)) (node (node (lf 1286173) (lf 119861129461846) (lf 1286173) (lf 1286173)) (lf 103916399665325) (lf 53332690034719) (lf 3522869)) (node (lf 774711505958748292) (lf 5704851525) (lf 128108608413863) (lf 3457393))) (node (node (node (lf 1679533) (lf 16107044871) (lf 1679533) (lf 1679533)) (lf 11745452199) (lf 14027448523) (lf 9372026984762097385646)) (node (node (lf 47832447049751) (lf 109963242962996) (lf 47832447049751) (lf 47832447049751)) (lf 31339772715033) (lf 136904298930391) (lf 3514795)) (node (node (lf 6375612447) (lf 136354475212896) (lf 6375612447) (lf 6375612447)) (lf 69823216672799) (lf 140202833862815) (lf 3162439)) (node (lf 127005875314855) (lf 98530627489893313900199942) (lf 136904835670185) (lf 3473791)))) (node (node (node (node (lf 1597587) (lf 14228168788) (lf 1597587) (lf 1597587)) (lf 128104984289445) (lf 1477224663142137864) (lf 7315742797)) (node (node (lf 663569) (lf 14362001425) (lf 663569) (lf 663569)) (lf 12550856883) (lf 132506252353737) (lf 1859795)) (node (node (lf 31338296188937) (lf 139650191573046) (lf 31338296188937) (lf 31338296188937)) (lf 101716973658265) (lf 1794139) (lf 3326231)) (node (lf 10805829785) (lf 12819341473) (lf 1585320401457250336) (lf 3490135))) (node (node (node (lf 581639) (lf 17046741118) (lf 581639) (lf 581639)) (lf 1053937981860438178) (lf 120410416439491) (lf 69826572574823)) (node (node (lf 14161240211) (lf 92369177608216) (lf 14161240211) (lf 14161240211)) (lf 103916265447573) (lf 22817710100) (lf 1040491)) (node (node (lf 7969714099905612644488) (lf 128656283091016) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 855787295844221098) (lf 15101239501) (lf 3424553)) (node (lf 1351717) (lf 13624729795) (lf 23891640356) (lf 3359079))) (node (node (node (lf 368669) (lf 14227767303) (lf 368669) (lf 368669)) (lf 8707709976289488486564) (lf 14027432133) (lf 132507192058031)) (node (node (lf 117110136348821) (lf 102265856147496) (lf 117110136348821) (lf 117110136348821)) (lf 105015642841239) (lf 118211661586583) (lf 140203706269886)) (node (node (lf 10805813403) (lf 131955757547606) (lf 10805813403) (lf 10805813403)) (lf 12685107357) (lf 69825498701903) (lf 3506487)) (node (lf 30239724216359) (lf 117111478853827) (lf 1044962122311188646) (lf 3375481))) (node (node (node (lf 647185) (lf 17046683655) (lf 647185) (lf 647185)) (lf 16040452263) (lf 13893198023) (lf 62129856946225)) (node (node (lf 100615582834835) (lf 123157382692916) (lf 100615582834835) (lf 100615582834835)) (lf 66524279119913) (lf 136903762043033) (lf 3227913)) (node (node (lf 10805829787) (lf 136354877866086) (lf 10805829787) (lf 10805829787)) (lf 12819325103) (lf 140202699612367) (lf 3375433)) (node (lf 6715398561535624495238) (lf 127007083520195) (lf 1117024664621220008) (lf 1187845)))) (node (node (node (node (lf 73733) (lf 14630821978) (lf 73733) (lf 73733)) (lf 8560118009301034123428) (lf 128107668906181) (lf 13429734148749316948012)) (node (node (lf 1712273) (lf 15033171985) (lf 1712273) (lf 1712273)) (lf 12550824083) (lf 14430150867) (lf 2039929)) (node (node (lf 10330428900450345582600) (lf 119859250413626) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 16711622825) (lf 14967070875) (lf 3522841)) (node (lf 15100813465) (lf 855787295642878112) (lf 15101321377) (lf 3375457))) (node (node (node (lf 1630343) (lf 10200743943) (lf 1630343) (lf 1630343)) (lf 7315234853) (lf 981897982156300482) (lf 69826572574767)) (node (node (lf 46730922074131) (lf 109961363914776) (lf 46730922074131) (lf 46730922074131)) (lf 846776247694688404) (lf 14295916693) (lf 876603)) (node (node (lf 102815008792731) (lf 117661971955796) (lf 102815008792731) (lf 102815008792731)) (lf 855786745484361882) (lf 1843357) (lf 3178801)) (node (lf 3020234789) (lf 15235375299) (lf 196819964190790) (lf 3506535))) (node (node (node (lf 1286289) (lf 14630469639) (lf 1286289) (lf 1286289)) (lf 7449485359) (lf 15906480325) (lf 131407411994831)) (node (node (lf 7822230220957885309060) (lf 123156577386536) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 855785096552530070) (lf 972895731106496662) (lf 3187075)) (node (node (lf 12684894365) (lf 126458467762266) (lf 12684894365) (lf 12684894365)) (lf 1548461) (lf 52232909938719) (lf 3211583)) (node (lf 56628540137507) (lf 954875284611965060) (lf 132506789404873) (lf 3473785))) (node (node (node (lf 1695889) (lf 11274616849) (lf 1695889) (lf 1695889)) (lf 11879702697) (lf 16040714439) (lf 1657386792662171696)) (node (node (lf 118209782161559) (lf 136351522422836) (lf 118209782161559) (lf 118209782161559)) (lf 101717107974313) (lf 119311307448473) (lf 3260685)) (node (node (lf 10671579287) (lf 139653681234026) (lf 10671579287) (lf 10671579287)) (lf 12819292319) (lf 9371954918371161194702) (lf 3539273)) (node (lf 26940786663461) (lf 127008023044291) (lf 131407546245291) (lf 10201636888))))) (node (node (node (node (node (lf 1204357) (lf 12214255621) (lf 1204357) (lf 1204357)) (lf 10920724719606218129416) (lf 1646665) (lf 1071986469458690250)) (node (node (lf 1695903) (lf 12215001142) (lf 1695903) (lf 1695903)) (lf 16174686381) (lf 62128917192781) (lf 132507192107185)) (node (node (lf 7895918115861830975622) (lf 117659958689846) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 16711622839) (lf 136903761928345) (lf 3244303)) (node (lf 14966841503) (lf 140200551866543) (lf 9371950412022486253726) (lf 3473749))) (node (node (node (lf 1220741) (lf 15704342533) (lf 1220741) (lf 1220741)) (lf 102816082665643) (lf 8560262142083443769480) (lf 16175177901)) (node (node (lf 10403094675) (lf 15704662122) (lf 10403094675) (lf 10403094675)) (lf 1387141674337476628) (lf 14430134467) (lf 25233924152)) (node (node (lf 88520954912905) (lf 136351925076026) (lf 88520954912905) (lf 88520954912905)) (lf 105016045559987) (lf 15101288661) (lf 3195173)) (node (lf 11476967587) (lf 103366442483872) (lf 15504007363) (lf 3514795))) (node (node (node (lf 6198790635083801870468) (lf 12080701492) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 15906218155) (lf 5436448837) (lf 110621361574202983892762670)) (node (node (lf 46732801155093) (lf 126454038577176) (lf 46732801155093) (lf 46732801155093)) (lf 1396146674501730326) (lf 188022797295686) (lf 8523735103)) (node (node (lf 120409073868947) (lf 131955623329876) (lf 120409073868947) (lf 120409073868947)) (lf 12685107381) (lf 53332690034775) (lf 3391797)) (node (lf 99517145063587) (lf 5167947843) (lf 128108608643271) (lf 3375473))) (node (node (node (lf 1679493) (lf 15436144742) (lf 1679493) (lf 1679493)) (lf 11879702695) (lf 6375989319) (lf 140203773452463)) (node (node (lf 47830836387863) (lf 139649252048936) (lf 47830836387863) (lf 47830836387863)) (lf 31339772813353) (lf 136903762043093) (lf 3416479)) (node (node (lf 1302559) (lf 126458870415456) (lf 1302559) (lf 1302559)) (lf 34638576148527) (lf 140202833862871) (lf 3195205)) (node (lf 127004935774371) (lf 56630687899719) (lf 136905372803273) (lf 3359103)))) (node (node (node (node (lf 1335431) (lf 13422362629) (lf 1335431) (lf 1335431)) (lf 128104984289447) (lf 1477224663142154308) (lf 1071985919098699946)) (node (node (lf 139273) (lf 13422960712) (lf 139273) (lf 139273)) (lf 12550840499) (lf 132505178595529) (lf 1085498367919390896)) (node (node (lf 18143619768341) (lf 128655075131446) (lf 18143619768341) (lf 18143619768341)) (lf 12416622761) (lf 9150562459341049888920) (lf 3211543)) (node (lf 53328528777241) (lf 9371806279240076607646) (lf 1585320401457250336) (lf 3408215))) (node (node (node (lf 73735) (lf 16643981317) (lf 73735) (lf 73735)) (lf 129205167055019) (lf 129206509478091) (lf 69826572574827)) (node (node (lf 12013723795) (lf 16644186232) (lf 12013723795) (lf 12013723795)) (lf 103915996995749) (lf 8043744303020015894674) (lf 16711876792)) (node (node (lf 119309428007061) (lf 119860189937736) (lf 119309428007061) (lf 119309428007061)) (lf 105015911276699) (lf 14698586269) (lf 3227943)) (node (lf 12013887651) (lf 13624713411) (lf 1053968771877191842) (lf 3457381))) (node (node (node (lf 368657) (lf 12483354682) (lf 368657) (lf 368657)) (lf 12684992677) (lf 13758980293) (lf 132507192090799)) (node (node (lf 117110136283283) (lf 139648178307096) (lf 117110136283283) (lf 117110136283283)) (lf 101717107957911) (lf 1540282755446259734) (lf 17114710238)) (node (node (lf 2214830101) (lf 123159664394326) (lf 2214830101) (lf 2214830101)) (lf 103916399665309) (lf 53332690001999) (lf 3359031)) (node (lf 810742502000967812) (lf 5704884293) (lf 131407143526599) (lf 3482023))) (node (node (node (lf 918828892453732484) (lf 16107233392) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226795) (lf 14027448519) (lf 9372022478413690945710)) (node (node (lf 84022336846697872777953286) (lf 116560312827956) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 66524279136297) (lf 123709622509721) (lf 3547567)) (node (node (lf 4228112407) (lf 139653010145376) (lf 4228112407) (lf 4228112407)) (lf 11732412989545260630046) (lf 122610245099727) (lf 3211591)) (node (lf 127005338427555) (lf 98531217785703672605851654) (lf 1117024664621465800) (lf 1105925)))) (node (node (node (node (lf 1597603) (lf 14362001413) (lf 1597603) (lf 1597603)) (lf 128105521160357) (lf 128106595147973) (lf 7315742765)) (node (node (lf 1187977) (lf 14362484822) (lf 1187977) (lf 1187977)) (lf 12282388643) (lf 8265082710607389065360) (lf 1859763)) (node (node (lf 10330428900450345598996) (lf 109963645616186) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 136901614280873) (lf 1558297154224209946) (lf 3375385)) (node (lf 10805813401) (lf 12819308721) (lf 193520556703776) (lf 3539287))) (node (node (node (lf 1122439) (lf 1187847) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 129206509461699) (lf 62129856897103)) (node (node (lf 7748434236364146507923) (lf 98966247473176) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 846777897163571364) (lf 186922681532436) (lf 1040475)) (node (node (lf 7969822186296669536392) (lf 131954818023496) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 855787295844221082) (lf 1843413) (lf 3457321)) (node (lf 2751766563) (lf 14161600707) (lf 23891312676) (lf 3408231))) (node (node (node (lf 630813) (lf 14228185172) (lf 630813) (lf 630813)) (lf 1433647) (lf 1712333) (lf 140203907735759)) (node (node (lf 6641530511650192507012) (lf 116559507521576) (lf 6641530511650192507012) (lf 6641530511650192507012)) (lf 100617327796375) (lf 122609976533143) (lf 140203706269886)) (node (node (lf 10537361557) (lf 136353804124246) (lf 10537361557) (lf 10537361557)) (lf 12685058221) (lf 69825498701855) (lf 3522871)) (node (lf 56628003282983) (lf 7822338331541218279556) (lf 1071984270166769830) (lf 3408249))) (node (node (node (lf 9961593105864873607174) (lf 17046757502) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040583343) (lf 14966972619) (lf 62129856716849)) (node (node (lf 118207768879251) (lf 126455917625396) (lf 118207768879251) (lf 118207768879251)) (lf 66524279119897) (lf 136904298930389) (lf 3178765)) (node (node (lf 10805829783) (lf 139653412798566) (lf 10805829783) (lf 10805829783)) (lf 12819325087) (lf 140202699612319) (lf 3408201)) (node (lf 8486285992611741450374) (lf 118211393167559) (lf 1925227) (lf 1089553)))) (node (node (node (node (lf 172037) (lf 15033171973) (lf 172037) (lf 172037)) (lf 8560081976655523119240) (lf 8560262142083443769540) (lf 16175177963)) (node (node (lf 1204243) (lf 15033573472) (lf 1204243) (lf 1204243)) (lf 6863008549520194945170) (lf 14698586323) (lf 3080313)) (node (node (lf 88520954929301) (lf 123157785346106) (lf 88520954929301) (lf 88520954929301)) (lf 16711622809) (lf 14698569931) (lf 3178785)) (node (lf 8264866511433774596240) (lf 104466222612656) (lf 123710025179297) (lf 3408225))) (node (node (node (lf 1122313) (lf 10201653272) (lf 1122313) (lf 1122313)) (lf 7315365933) (lf 1053955576194228418) (lf 69826438324327)) (node (node (lf 46731190509587) (lf 116558433779736) (lf 46731190509587) (lf 46731190509587)) (lf 846777897163456660) (lf 14564368533) (lf 745531)) (node (node (lf 102814874558611) (lf 119860995244116) (lf 102814874558611) (lf 102814874558611)) (lf 1548349) (lf 1745101) (lf 3211569)) (node (lf 3557105701) (lf 8338874188302428700867) (lf 196819964190758) (lf 3539303))) (node (node (node (lf 1417361) (lf 14630838362) (lf 1417361) (lf 1417361)) (lf 4228243495) (lf 1941709) (lf 131407411994799)) (node (node (lf 1237015) (lf 126455112319016) (lf 1237015) (lf 1237015)) (lf 828762948696850582) (lf 999917878962077846) (lf 3195139)) (node (node (lf 1319069) (lf 128657491050586) (lf 1319069) (lf 1319069)) (lf 1548445) (lf 69825364418639) (lf 3277119)) (node (lf 56628540203047) (lf 1630279) (lf 132506789404841) (lf 3506553))) (node (node (node (lf 1302663) (lf 11275477032) (lf 1302663) (lf 1302663)) (lf 132503030849705) (lf 16040845519) (lf 13577312605488510795824)) (node (node (lf 118208171532435) (lf 139650057355316) (lf 118208171532435) (lf 118208171532435)) (lf 101717107974297) (lf 136903762026649) (lf 3293453)) (node (node (lf 12819095707) (lf 136355548954736) (lf 12819095707) (lf 12819095707)) (lf 17114325175) (lf 8265145767599913156766) (lf 3195211)) (node (lf 22542605918217) (lf 127008023109831) (lf 130307900334251) (lf 11274616837))))) (node (node (node (node (node (lf 1335429) (lf 12214902838) (lf 1335429) (lf 1335429)) (lf 97318121824421) (lf 44535120453701) (lf 1071986469458690218)) (node (node (lf 1695919) (lf 12482723857) (lf 1695919) (lf 1695919)) (lf 16174686377) (lf 62128917192777) (lf 132507057856689)) (node (node (lf 7896026205551489900678) (lf 119858981978166) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 101717107875993) (lf 9150593986187843240136) (lf 3260687)) (node (lf 1318945) (lf 140200551866527) (lf 1843297) (lf 3490133))) (node (node (node (lf 1351813) (lf 15704563818) (lf 1351813) (lf 1351813)) (lf 102815948431523) (lf 8560262142083443753096) (lf 1080994218401956012)) (node (node (lf 12013707411) (lf 16107044881) (lf 12013707411) (lf 12013707411)) (lf 1387139475112755220) (lf 14430134419) (lf 136904835801273)) (node (node (lf 101715631349909) (lf 139650460008506) (lf 101715631349909) (lf 101715631349909)) (lf 105016045559979) (lf 1843419) (lf 3227941)) (node (lf 15235063971) (lf 1597507) (lf 15504007331) (lf 3375461))) (node (node (node (lf 7379382255801213173892) (lf 12214255623) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 11879686309) (lf 7315529805) (lf 132507192090855)) (node (node (lf 46732801187861) (lf 128653061865496) (lf 46732801187861) (lf 46732801187861)) (lf 1396149973036613654) (lf 188022797295638) (lf 8523604031)) (node (node (lf 837756402579759250) (lf 136353669906516) (lf 837756402579759250) (lf 837756402579759250)) (lf 12685107357) (lf 53332690034767) (lf 3473717)) (node (lf 99517413499043) (lf 5704818755) (lf 131407277777095) (lf 3408241))) (node (node (node (lf 1417373) (lf 15704342535) (lf 1417373) (lf 1417373)) (lf 12819243183) (lf 7449731143) (lf 8855513644349823500462)) (node (node (lf 47832447000599) (lf 100067638165556) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813337) (lf 119311441764505) (lf 3449251)) (node (node (lf 2214846487) (lf 128657893703776) (lf 2214846487) (lf 2214846487)) (lf 69823216705591) (lf 123710025162911) (lf 3227973)) (node (lf 100617059377319) (lf 56630687883331) (lf 136905372803241) (lf 3383707)))) (node (node (node (node (lf 1597575) (lf 13422862408) (lf 1597575) (lf 1597575)) (lf 128105521160359) (lf 1477220814650114056) (lf 1941613)) (node (node (lf 270353) (lf 14227767313) (lf 270353) (lf 270353)) (lf 12148170915) (lf 123709085556937) (lf 1085498367650955440)) (node (node (lf 13745439023113) (lf 131953610063926) (lf 13745439023113) (lf 13745439023113)) (lf 12416622745) (lf 9150593986187843141784) (lf 3227927)) (node (lf 10625473221738958618640) (lf 12819341497) (lf 193520556818464) (lf 3424599))) (node (node (node (lf 188423) (lf 16644087928) (lf 188423) (lf 188423)) (lf 129205167022243) (lf 129206375243971) (lf 62129856929871)) (node (node (lf 14161207443) (lf 17046683665) (lf 14161207443) (lf 14161207443)) (lf 103915996995733) (lf 1744981) (lf 136904768684216)) (node (node (lf 119307817394313) (lf 123158724870216) (lf 119307817394313) (lf 119307817394313)) (lf 105015911211163) (lf 1794253) (lf 3375401)) (node (lf 15235113123) (lf 14161584323) (lf 7315431461) (lf 3506533))) (node (node (node (lf 630801) (lf 13422362631) (lf 630801) (lf 630801)) (lf 15906218149) (lf 1679563) (lf 140203907735783)) (node (node (lf 99516339658901) (lf 98967321215016) (lf 99516339658901) (lf 99516339658901)) (lf 105015777091751) (lf 122610110881991) (lf 17114710206)) (node (node (lf 4093911069) (lf 126458199326806) (lf 4093911069) (lf 4093911069)) (lf 12685107381) (lf 69825498701911) (lf 3408183)) (node (lf 1368103) (lf 97926090784102505085681668) (lf 1071984270166999238) (lf 3506545))) (node (node (node (lf 253969) (lf 16643981319) (lf 253969) (lf 253969)) (lf 16040452267) (lf 14966989007) (lf 1974385)) (node (node (lf 84023517438318590189256710) (lf 117659824472116) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 66524279136281) (lf 136903762043081) (lf 3383707)) (node (node (lf 6375596055) (lf 128658296356966) (lf 6375596055) (lf 6375596055)) (lf 11732696719070832476190) (lf 140202699612375) (lf 3227975)) (node (lf 127005875298467) (lf 113812943986883) (lf 1117024664621465768) (lf 1089543)))) (node (node (node (node (lf 873787397950718084) (lf 14362386518) (lf 873787397950718084) (lf 873787397950718084)) (lf 128105521225897) (lf 128107132035271) (lf 7584194637)) (node (node (lf 1319057) (lf 14630469649) (lf 1319057) (lf 1319057)) (lf 12282388627) (lf 8855446076609906966672) (lf 1728691)) (node (node (lf 10330428896601853558792) (lf 116560715481146) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 136901614280857) (lf 14967070931) (lf 3424537)) (node (lf 123705863938201) (lf 12819243169) (lf 15101321433) (lf 3391835))) (node (node (node (lf 1237127) (lf 1105937) (lf 1237127) (lf 1237127)) (lf 3288703013) (lf 129207314800843) (lf 62129856897071)) (node (node (lf 1220629) (lf 100065759117336) (lf 1220629) (lf 1220629)) (lf 846777897163571348) (lf 186922681532436) (lf 1040443)) (node (node (lf 7969822190145161576584) (lf 136352864600136) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 855787295844155546) (lf 15101239453) (lf 3506473)) (node (lf 3020202019) (lf 15235342531) (lf 195720318058532) (lf 3424615))) (node (node (node (lf 630829) (lf 14362001415) (lf 630829) (lf 630829)) (lf 3288719399) (lf 15906513101) (lf 140203907735727)) (node (node (lf 7822122132367603810436) (lf 117659019165736) (lf 7822122132367603810436) (lf 7822122132367603810436)) (lf 105015642742935) (lf 999917878962176198) (lf 140203706269886)) (node (node (lf 1286299) (lf 139652339056726) (lf 1286299) (lf 1286299)) (lf 12685058205) (lf 52232909938767) (lf 3277117)) (node (lf 56628540153895) (lf 918844288368394372) (lf 1071983720075411622) (lf 3424633))) (node (node (node (lf 1302673) (lf 10200743953) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 16040714443) (lf 62129722499121)) (node (node (lf 100615985504407) (lf 128654940913716) (lf 100615985504407) (lf 100615985504407)) (lf 66524279021593) (lf 123709622493337) (lf 3195149)) (node (node (lf 12819112095) (lf 131957099724906) (lf 12819112095) (lf 12819112095)) (lf 17114325179) (lf 140202699579599) (lf 3457353)) (node (lf 8486322024707295297670) (lf 127007486189767) (lf 7449976939) (lf 1187973)))) (node (node (node (node (lf 303109) (lf 15033475168) (lf 303109) (lf 303109)) (lf 8560118005452542083208) (lf 7969930299079227113608) (lf 15906726093)) (node (node (lf 1543675923) (lf 15435874321) (lf 1543675923) (lf 1543675923)) (lf 1482805) (lf 14295916739) (lf 25233924152)) (node (node (lf 119307280507029) (lf 126456320278586) (lf 119307280507029) (lf 119307280507029)) (lf 136901614182553) (lf 14698569883) (lf 3244321)) (node (lf 1335331) (lf 104466222612640) (lf 15101272225) (lf 3440993))) (node (node (node (lf 40134926082057) (lf 11274616839) (lf 40134926082057) (lf 40134926082057)) (lf 11879686315) (lf 1053962173398221003) (lf 61030076833871)) (node (node (lf 46732801122323) (lf 117657945423896) (lf 46732801122323) (lf 46732801122323)) (lf 1499191) (lf 14295802005) (lf 1941693)) (node (node (lf 120409073885339) (lf 123159530176596) (lf 120409073885339) (lf 120409073885339)) (lf 33539064504365) (lf 1745053) (lf 3309873)) (node (lf 3557138469) (lf 1613893) (lf 1612349146650951718) (lf 3342701))) (node (node (node (lf 1679505) (lf 15033171975) (lf 1679505) (lf 1679505)) (lf 7449468967) (lf 1695823) (lf 140203773485263)) (node (node (lf 30238247673875) (lf 128654135607336) (lf 30238247673875) (lf 30238247673875)) (lf 855785096552431766) (lf 999917328870719638) (lf 3219847)) (node (node (lf 12684861589) (lf 131956025983066) (lf 12684861589) (lf 12684861589)) (lf 12685058221) (lf 123710025195735) (lf 3350935)) (node (lf 88859811084653856798556166) (lf 56629748359235) (lf 136904835915977) (lf 3187075))) (node (node (node (lf 1433735) (lf 12080021521) (lf 1433735) (lf 1433735)) (lf 16174686383) (lf 8781650092566125297862) (lf 1657386792661942320)) (node (node (lf 118209782145171) (lf 102266795671606) (lf 118209782145171) (lf 118209782145171)) (lf 136901614297269) (lf 136904298930377) (lf 3326221)) (node (node (lf 14966579355) (lf 139654083887216) (lf 14966579355) (lf 14966579355)) (lf 17114325167) (lf 9371954918371161194654) (lf 3375445)) (node (lf 10920724719606218145828) (lf 7896134315035445444742) (lf 131407411962059) (lf 11275378728))))) (node (node (node (node (node (lf 1597573) (lf 12482723845) (lf 1597573) (lf 1597573)) (lf 101716168335525) (lf 40136939708425) (lf 1071986469458493610)) (node (node (lf 927837191354318982) (lf 12483436602) (lf 927837191354318982) (lf 927837191354318982)) (lf 8855234388183685070992) (lf 114912858317001) (lf 1085498367919587536)) (node (node (lf 7896026205551422750854) (lf 123157516910646) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 136901614297257) (lf 8265118743802991411352) (lf 3293455)) (node (lf 53328528793629) (lf 140200551833775) (lf 53332689952801) (lf 3539285))) (node (node (node (lf 1613957) (lf 16107044869) (lf 1613957) (lf 1613957)) (lf 129204227498147) (lf 12175328513094859710530) (lf 1957999)) (node (node (lf 14161191059) (lf 16107315312) (lf 14161191059) (lf 14161191059)) (lf 1387141674136010772) (lf 14698569923) (lf 16712007896)) (node (node (lf 119307817394325) (lf 116561655005256) (lf 119307817394325) (lf 119307817394325)) (lf 103916399648939) (lf 14698586317) (lf 3162407)) (node (lf 11476983971) (lf 4765294659) (lf 15772442819) (lf 3391845))) (node (node (node (lf 7379454313395251101828) (lf 12214919222) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 12685025453) (lf 7315497029) (lf 140203907735787)) (node (node (lf 99516071190675) (lf 131951596797976) (lf 99516071190675) (lf 99516071190675)) (lf 105015777091763) (lf 188022327394326) (lf 1720444884026638398)) (node (node (lf 981871590655615122) (lf 139652204838996) (lf 981871590655615122) (lf 981871590655615122)) (lf 1548475) (lf 69825498701915) (lf 3506485)) (node (lf 99517413531813) (lf 5167980613) (lf 131407277777063) (lf 3441009))) (node (node (node (lf 1679517) (lf 15704580202) (lf 1679517) (lf 1679517)) (lf 16040468655) (lf 7449862223) (lf 9372026984762365821102)) (node (node (lf 47832446984211) (lf 102266661453876) (lf 47832446984211) (lf 47832446984211)) (lf 66524279136309) (lf 123709622509769) (lf 3482023)) (node (node (lf 4228128799) (lf 131956428636256) (lf 4228128799) (lf 4228128799)) (lf 69823216672815) (lf 140202833862863) (lf 3342661)) (node (lf 127005338443943) (lf 56630687948871) (lf 132506789159081) (lf 3441023)))) (node (node (node (node (lf 1335443) (lf 14227767301) (lf 1335443) (lf 1335443)) (lf 97318121808009) (lf 1477224663142154248) (lf 7584194667)) (node (node (lf 401425) (lf 14228267092) (lf 401425) (lf 401425)) (lf 12148170899) (lf 132505178579145) (lf 1085497268139327664)) (node (node (lf 18143619768329) (lf 136351656640566) (lf 18143619768329) (lf 18143619768329)) (lf 16711622837) (lf 9150593986187708924056) (lf 3277079)) (node (lf 10625756950164884652048) (lf 12819341489) (lf 1585320401457250336) (lf 3473751))) (node (node (node (lf 319495) (lf 17046683653) (lf 319495) (lf 319495)) (lf 837765199746654370) (lf 129207314784459) (lf 62129856929839)) (node (node (lf 12013756563) (lf 17046839422) (lf 12013756563) (lf 12013756563)) (lf 99517816152213) (lf 22817710148) (lf 136904768684216)) (node (node (lf 6789122479188201341064) (lf 126457259802696) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 102816351084699) (lf 1794205) (lf 3408169)) (node (lf 8338730055520019054755) (lf 15235326147) (lf 23891640388) (lf 3539301))) (node (node (node (lf 368645) (lf 13422878792) (lf 368645) (lf 368645)) (lf 15906349229) (lf 15906480331) (lf 132507192058063)) (node (node (lf 117110136316053) (lf 100066832859176) (lf 117110136316053) (lf 117110136316053)) (lf 105015777091735) (lf 122610110881943) (lf 17114579134)) (node (node (lf 4093878293) (lf 128657222615126) (lf 4093878293) (lf 4093878293)) (lf 12685107373) (lf 53332690001951) (lf 3473719)) (node (lf 56627600613411) (lf 112713432342723) (lf 1071984270166999206) (lf 3252619))) (node (node (node (lf 385041) (lf 16644104312) (lf 385041) (lf 385041)) (lf 12819226791) (lf 16040730831) (lf 62129856946257)) (node (node (lf 87421443301523) (lf 119858847760436) (lf 87421443301523) (lf 87421443301523)) (lf 31339638497305) (lf 119311441666201) (lf 3178761)) (node (node (lf 6375858207) (lf 131956831289446) (lf 6375858207) (lf 6375858207)) (lf 12819325111) (lf 122610245099679) (lf 3342663)) (node (lf 127005875364007) (lf 118210990497987) (lf 1080992019110232232) (lf 1106053)))) (node (node (node (node (lf 1089541) (lf 14630469637) (lf 1089541) (lf 1089541)) (lf 6789194545579406164104) (lf 128107668906183) (lf 7584194605)) (node (node (lf 1450129) (lf 14630920282) (lf 1450129) (lf 1450129)) (lf 12550824099) (lf 8855446076609772716176) (lf 15168323762)) (node (node (lf 10330428900450345598984) (lf 117660227125306) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 12416524441) (lf 14967070923) (lf 3490073)) (node (lf 15100813469) (lf 12685090993) (lf 15101321425) (lf 3318163))) (node (node (node (lf 1368199) (lf 1187975) (lf 1368199) (lf 1368199)) (lf 7315267629) (lf 129207314768067) (lf 69826572574799)) (node (node (lf 29138736029715) (lf 102264782405656) (lf 29138736029715) (lf 29138736029715)) (lf 828761849185206420) (lf 14564368595) (lf 876635)) (node (node (lf 7969822190145161560200) (lf 139651399532616) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 846779546229620890) (lf 1843405) (lf 3522857)) (node (lf 3557072931) (lf 14161633475) (lf 1892455) (lf 3457383))) (node (node (node (lf 9887797121271134814212) (lf 14362402902) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4228259887) (lf 1679557) (lf 140203773485287)) (node (node (lf 7822230220957683957892) (lf 119858042454056) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 855785096552530086) (lf 999917878962176150) (lf 3162371)) (node (node (lf 10805813397) (lf 123159932829786) (lf 10805813397) (lf 10805813397)) (lf 1548469) (lf 69825364451415) (lf 3309885)) (node (lf 56628003266595) (lf 954875284410613892) (lf 136905372803303) (lf 3449251))) (node (node (node (lf 1433745) (lf 10201735192) (lf 1433745) (lf 1433745)) (lf 11215841098488869093392) (lf 14966972615) (lf 1657386792662171728)) (node (node (lf 118208171548823) (lf 131953475846196) (lf 118208171548823) (lf 118208171548823)) (lf 12416639157) (lf 136903762026697) (lf 3244301)) (node (node (lf 14966595743) (lf 136355146301546) (lf 14966595743) (lf 14966595743)) (lf 12819292335) (lf 140202699579551) (lf 3490121)) (node (lf 1384489) (lf 127008023060679) (lf 131407546245347) (lf 10200743941)))) (node (node (node (node (lf 565253) (lf 15435874309) (lf 565253) (lf 565253)) (lf 8560118009301034123400) (lf 8560226109437932765320) (lf 15906726061)) (node (node (lf 1812127763) (lf 15436226662) (lf 1812127763) (lf 1812127763)) (lf 31339638464533) (lf 14295916691) (lf 25233924152)) (node (node (lf 119307817394327) (lf 128655343566906) (lf 119307817394327) (lf 119307817394327)) (lf 9150418326558640242840) (lf 14698504347) (lf 3277089)) (node (lf 2617548835) (lf 104466222547104) (lf 1013431976446263456) (lf 3473761))) (node (node (node (lf 79791760605864921497911300) (lf 11275395112) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 11611234469) (lf 1679437) (lf 61030076833839)) (node (node (lf 29139004497941) (lf 119856968712216) (lf 29139004497941) (lf 29139004497941)) (lf 1396149973103861798) (lf 972894631594852500) (lf 1933500)) (node (node (lf 102815008776339) (lf 126458065109076) (lf 102815008776339) (lf 102815008776339)) (lf 33539064504349) (lf 1008926177527169180) (lf 3326257)) (node (lf 88253503491431971867082756) (lf 4899512387) (lf 196819494158374) (lf 3285391))) (node (node (node (lf 1286277) (lf 15033491552) (lf 1286277) (lf 1286277)) (lf 7449600047) (lf 5436465223) (lf 140203773485231)) (node (node (lf 47830433718291) (lf 131952670539816) (lf 47830433718291) (lf 47830433718291)) (lf 855784546461073558) (lf 123709622509781) (lf 3227907)) (node (node (lf 1286293) (lf 136354072559706) (lf 1286293) (lf 1286293)) (lf 12685058205) (lf 123710025195727) (lf 3547567)) (node (lf 96218610196643) (lf 47834058006599) (lf 136904835915945) (lf 3219847))) (node (node (node (lf 1695879) (lf 12080783412) (lf 1695879) (lf 1695879)) (lf 11879686313) (lf 1712209) (lf 1657386792527724592)) (node (node (lf 118209782210711) (lf 109963377180726) (lf 118209782210711) (lf 118209782210711)) (lf 12416639145) (lf 123709622395033) (lf 3162383)) (node (node (lf 12819095703) (lf 139654620758136) (lf 12819095703) (lf 12819095703)) (lf 17114325151) (lf 9371954918371161129118) (lf 3391829)) (node (lf 10920724715757726105608) (lf 8486430125394151096454) (lf 131407411765419) (lf 12080021509))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26060a2800300d5 0x13624c1c1e90ba1 0x78c2e8498581f2 0x128c2528014930f) (w 0xebc1d586029313 0x263635d891a9317 0x1c024c7c70100e5 0x403986db0fbe)) (q (w 0x264e0ec81db1323 0x260a4cac3f709a9 0xd0c19949838d26 0x187403549978516) (w 0x1ec42dc49998c3e 0x1bb43e8869a9337 0x1d2a4cfc789133b 0x268e3e889a18fca))) (q (q (w 0x269e35089a5857e 0x1b5c4d4c7dd0de5 0x26b600089ab80ae 0x26be2d385a90029) (w 0x26c62d384370c11 0x16ea4d9c6d70001 0x1b7437a49b58c52 0x1c044dcc057136f)) (q (w 0x197c32e80868e03 0x255c359896b1377 0x16a400a8143027e 0x207430486070b4e) (w 0x1aa4dec89b10be 0x1acc4ab834f085e 0x26624dfc89b103a 0x26f43598957027a)))) (q (q (q (w 0x21c32e847512d6 0x226c42f881d04e6 0xe0c4b549bd82f6 0x10cc4ab80870d66) (w 0x270644d885f086e 0x6ba4e1c155028d 0x1ac043824d04de 0x544e1813d086a)) (q (w 0x1814305844f1382 0x226c198817b137a 0x6be40e885f135e 0x207409e89991361) (w 0x1b3c4b549bd9136 0x255c4e186b302fa 0xa5c1958015137a 0x6be40e885f035e))) (q (q (w 0x1acc4dec37512d5 0x50c14c89570662 0x26620d7c347035e 0x271e30489c58a5e) (w 0x524dfc351137d 0xcdc4e4c2970532 0x255c4e38437137e 0x226c42f881d0d66)) (q (w 0xd3c03549c7835e 0x207421689cb86a2 0xd444cc49cd9136 0x544e68609139f) (w 0xcd419c82970532 0x226c42f881d070a 0x27364e3896b035e 0x26ec302881d139d))))) (q (q (q (q (w 0x226c4e3896b139a 0x270400a49d190be 0xcdc19a82970532 0x27344dd860b13a2) (w 0x217c40e89c712d6 0x272a4e0c1af1136 0xe141c180870856 0x217c40e89bf12d6)) (q (w 0x1a4c19b83391136 0x181a215c1af1382 0x20741c289bb139e 0xcdc19c889b10be) (w 0x10ac0d789c10d26 0xd3c296806a8857 0x25ac359895706a2 0x270434983370856))) (q (q (w 0x6be44d881d035e 0x10ae25484a70029 0x26ae00081bd1355 0x1df24cdc6ed1335) (w 0x270625789bf8dda 0x1a5a4e3c0bd0961 0x15c404349cb8b42 0x14bc03549cd8ae6)) (q (w 0x20744e9c52d13a3 0xca434b49d59136 0x17ec35f49d78d9a 0x276e2fc86be93b3) (w 0x1acc4b589d913ae 0x6bc11489d512ae 0xd1c4ed49d5868e 0x4e44e149d7835e)))) (q (q (q (w 0x180c44d89990162 0x2754215869113ae 0x207442f81af045a 0x26fe4df87888273) (w 0x30c4ebc4c50962 0xafa4eec0e513b3 0xf2425749df83aa 0x278e07282c093c3)) (q (w 0xcca4f2c6e70f55 0x1acc4b5813906ea 0x275434a842b12ae 0x8b442f881d068e) (w 0x17fc3664139835e 0x27561ba81af0272 0x1acc4ab842f13a1 0x6bc114889b103a))) (q (q (w 0x127c34b41398272 0x4e44ea896a835f 0x274605a84b08273 0x1eda4eac6ff00e5) (w 0x27a63a789e78f96 0x27ae07480e71325 0x1e9c4f6c7e10fa5 0x27c632986ca93df)) (q (w 0x26f24f9c5a50d2d 0x26f609c89650d62 0x12bc1ed83bd0775 0xcc412186be93eb) (w 0x14bc035834f137a 0x255c296889b103a 0x26f609c89650d6e 0x10c4290832b0d9d)))))) (q (q (q (q (q (w 0x255c358896b0ae2 0x1a5409c89650d6e 0x217c40e8297002a 0x21a4dec9bd0532) (w 0xcd24fbc3850706 0x273428c89f98446 0xd3c4de89f70d9e 0x2074296852f00d6)) (q (w 0x1adc4ab889b10be 0x4e44b286b112d6 0x26f61c186cc8273 0x21a4e6c5a50029) (w 0x8b430549fb84e6 0x27ee23c89fa93fb 0x135a4ffc10b0581 0x16ca500c49909c6))) (q (q (w 0x1f943d84a038792 0xa942df8741140b 0x1362503c2e303aa 0x177427685d10d22) (w 0xd5c35f4a0987ee 0xa2417e82da9417 0x283e1ab83a2941b 0x1a844f6c9ed0e85)) (q (w 0x284e326868c9423 0x285624c84e109b1 0x130a50bc2f7141d 0x10322aac55507ce) (w 0x1db250cc80b07c6 0x174250dc7030f9e 0xc3c3544a1d87ee 0x130c23385b8943f)))) (q (q (q (w 0xdec4174a2187ce 0x1b9c3ec86a29447 0x1dde3748776944b 0x289e18782a50ffd) (w 0x1cca514c7a70b65 0xfdc50a4a25944a 0x28b618186aa9457 0x28be00e801b0549)) (q (w 0x1bb4518c7d10d45 0x28be51787fe9467 0x1caa51aca270d51 0xa4c00a472b8f9e) (w 0x1f2c3ec4a37852a 0x28a251dc7751473 0x28f63e98a298dc6 0x1f1a51fc56d09b9))) (q (q (w 0x290e3ea8a418fae 0x1f42522c9ef0d41 0x1f8a523c5b9140a 0x27943a24a498fca) (w 0x29363f0877e9497 0x1e8c3a34a4f8ee6 0xa94529c78514a3 0x1eac3e5878294ab)) (q (w 0x1e1252cc4b314af 0x1d0c1524a5b8dd2 0x297635087d30fc2 0x21a52fc35900d5) (w 0x1a7a530c5770caa 0x1dfc531c6e30fa6 0xc64142821e94cb 0x1d26375874894cf))))) (q (q (q (q (w 0xe8a508ca110541 0x28cc3a54a69850a 0x28e651c87329467 0xb72535ca2503fd) (w 0xbdc16c4a239446 0x1cb40ff4a6d8512 0x12ca537c74b0dda 0xffa538c01f0036)) (q (w 0x128c23586a7082a 0x158c2cf84d709b6 0x138c355446b89d2 0xadc1aa80d514e7) (w 0x7cc00781a10566 0xa245068a6d04de 0x29d618187eb002e 0x1aa253bc64d0d99))) (q (q (w 0x29ee2ef8a798632 0x1b2a53ec1ff0ff5 0x1ae42ba88231376 0xdf41bf8807010e) (w 0x29fe3f887eb06ea 0x2a062b584350a41 0xb62541c6e70e65 0x16ea542c28905fa)) (q (w 0xb62543c7d913ce 0xa141d04a898522 0x2a362f288269517 0x10341f18a7b103d) (w 0x13dc0ff880b0ff6 0x6453886ab101e 0xcca547c01f003a 0x201a548c291068e)))) (q (q (q (w 0x2a564178a938d6a 0x17a454bc1d50ff5 0x2a5c40f4a99903e 0x1f5254bc5d70bca) (w 0x282454c4a9b8dca 0x178c3534a09839a 0x2a763d187169533 0x1a7c08c8a9f8fb6)) (q (w 0x2a8e311806a9543 0x1dcc552c7e10f4d 0x13b450486a6954f 0x289e51386aa9413) (w 0x209a554c55d09ad 0x6454b8411090a 0x6c51a4a97803e 0x1f843a14a35803a))) (q (q (w 0x1ba43ed869e9557 0x7400d8a26955b 0x2abe18786aa944f 0x7400c85e914f9) (w 0x2ac617e86aa94fb 0x1a9a559c3db0b71 0x1b943ce4ab58bae 0x2ae61378086956f)) (q (w 0x29863668a610d9d 0x173255dca490f31 0x19843654abd87ee 0x173a560c575157f) (w 0xdbc5444ac383d2 0x2b1631885ba9513 0x29ec2f48a19103d 0x16fa50cc01f0032))))))) (q (q (q (q (q (q (w 0x18c42dc4ac787c6 0x29b61bd8a6c9593 0x1a3a551c6211545 0x742d94acb8c42) (w 0x1b8c3d38acd803e 0x1b1a567c69b0fa6 0x29645014ad18aa2 0x1cc63eb873095a7)) (q (w 0x16fa375c6eb0e6d 0x1cde51886ed0f62 0x1642518c1430671 0x2b5e2428ad58a82) (w 0x200a56cc3a907fd 0x202c5168a7d1412 0x643998775081a 0x126426c83db003e))) (q (q (w 0x5d423547338d4e 0x1b3c36589fb0b8a 0x1fac2b184db0d4e 0x1d14513446b8fe2) (w 0x12ca26dc7330dce 0xa943a386e90f0a 0x7400d84db101e 0x136e55787ff003e)) (q (w 0x10443fd84851519 0x7400c8a9703fe 0x28d43b9872f003e 0x28261b7839c8e67) (w 0x1ccc4018a85145d 0x1e1437186e90e8e 0x1e6a513ca710efe 0x28d63bf8a2f8fc2)))) (q (q (q (w 0x104253ec2e10d55 0x209c2428acd154e 0xba44014a8d8bca 0x17942eb87fb14ea) (w 0x1dcc2088485104e 0x6425a877f0dc6 0x206c084801f0036 0x202c271880f09d2)) (q (w 0xb843548a7d09da 0xbbc54687fa94eb 0x643548a750ffe 0x13a440d82e1003e) (w 0x29d653e84ed1016 0x200c4178a891525 0xc3c513873314fe 0x1ba43a382a50ffe))) (q (q (w 0x12cc3bf87850dc6 0x138c276880f1016 0x7c00e801b09b6 0x205c2508aa889b7) (w 0x13a4235882f0d66 0x204c53a84db1036 0x12142c8446b81b6 0x2864514877289b7)) (q (w 0x1cce00f801d0d52 0xbf4544837b1529 0x1ad4511480b950a 0x2a245478807039a) (w 0x1cbc3b987850606 0x1d0c3a386e30dd2 0x1ffc00e801b054a 0x1fea409c8031016))))) (q (q (q (q (w 0x204c17082ef0e66 0x394401880b0ffe 0x1c22235c0db08d6 0xaca370c0730dc2) (w 0xe62384c28b0686 0xc2c534473384f2 0x7400d8a5c8ff7 0x204e1f185b89017)) (q (w 0x1d6e38287bf0eb5 0x20aa40dc07306d6 0x1e92235c46b159e 0x1f943c44a19940a) (w 0x1e363eb878c9447 0x1b2a513c7e50f49 0x13c43564a298c8e 0x29d63c484c294d3))) (q (q (w 0x293425a4a7d8dda 0x2a362d085cc94ff 0x1e0c37387ab0b65 0x2a4e18a86a8951f) (w 0x1eb254ac3150d55 0x271435f4a978dd2 0x2b3e52687d29553 0xafa56dc69f14e2)) (q (w 0x150c2c64add839a 0x2b860f682da95bf 0x1b9c571c7d90d35 0x1dd2572c40d0eea) (w 0x2a6c34d4ae78f96 0x1b8c3e9869a9537 0x12cc575c77f15d3 0x2bbe0f082da95db)))) (q (q (q (w 0x70c0efc1df0439 0x2bce13f822095e3 0x202a57ac271043d 0x27bc34d480b85ce) (w 0x2be6142839a95ef 0x173257dc15b1545 0xd5c15a4afd87ea 0x2c0627f859e95ff)) (q (w 0x2c0e18b81990269 0x1a32582c37b0d9d 0x1b4a583c6530916 0x512369c37d0caa) (w 0x148426e80a90a5e 0xd644e94b098942 0x188c4e94b0b8d7e 0x137442b4b0d9616))) (q (q (w 0xf5a587c0350072 0x115c1e94b1188ae 0x2c4e29c806a87a7 0xdfc4fd4b1588b6) (w 0x10e258bc6cb0d9e 0xbfc16b4b19889a 0x297e1ad8a5e9637 0xbfc58ec1e9043d)) (q (w 0x2c860558100963f 0xa9c170833b0745 0x14f455142a7854a 0x14ec52f4b238d7e) (w 0x112c1eb4b259646 0x292c2d8444b8756 0xedc28d8b18964f 0x128454043b78d2e)))))) (q (q (q (q (q (w 0x2c6652b84ae9503 0x2cae1e48b298b5e 0x12c2596c37b0741 0x1a3c4534b2f94b6) (w 0x2cbe59787da9663 0x130a599cb2d1105 0x1b644d94b3587c6 0x2cde52c85ae9367)) (q (w 0x21ea59cc3c90b5d 0x12c259dc5e105ea 0x140c43b8b3d8186 0x2d06179869e967f) (w 0x227a5a1c6b1115d 0x183c453864d0b72 0x2d1e0dd8a02968b 0x221a5a4c6f300ad))) (q (q (w 0x2d361a38b4b8d72 0x284a5a7c60f1671 0x1b32509c099012e 0x4c2004b518c4e) (w 0xc1c2768b5383ea 0x1bb43e886a11156 0xf6c17085bd0f62 0x107c1108627039a)) (q (w 0x20dc2f3868d0436 0x25c049807900ee 0xb0a5aac5b70132 0x1edc07286e70e9e) (w 0xb8418385bd1106 0x8841f18627039a 0x224c43b868d0436 0x24c27184fb0bca)))) (q (q (q (w 0x264a2dec099012e 0x45c08a8167016e 0x20cc3f880890582 0x37407089928e9f) (w 0x2d5e41987f10112 0x2d5c3a7830b10fd 0x2d6606d84dc8e9f 0x1d3c5adc2ff1105)) (q (w 0xf8444984e510ee 0x16e42dd83e3080e 0x1b341c08b4a87c3 0x18ec5a888ae8e9f) (w 0x21dc5ab82c096bb 0x220c5ae8361062e 0x22bc31e86270e9e 0xafc5ad463d8c76))) (q (q (w 0x22bc31e86cd06c2 0xefc1f086270c76 0x1f4437687b10e96 0x1a843ed86e90e2e) (w 0xf2444785bd1156 0x6c41de8b551116 0xdec44143e19146 0x22bc3668361057e)) (q (w 0x7342dd86270c76 0x1d2c3d883e1042e 0x24c35087d10dda 0x223c2de88ab012e) (w 0xef45aa888b0792 0x1b321f0c8a30362 0x283c43f463d86f6 0x22bc31e888305ce))))) (q (q (q (q (w 0x25c04a86270c76 0x1ec23a7c2e11146 0x2d5e2dd899d933a 0xb8410b81cd0e9e) (w 0x223c2de88ab07c2 0xef45aa888b0792 0x6c404b80930b5e 0x30c25943e18f4e)) (q (w 0x1d3e257888e8b7b 0x2d5629486b7112d 0x2cca3a7c77f0e9e 0x2d6e04b809505ce) (w 0x1d3a5abc1cd16ad 0xf8645183e10b5a 0x954044873b04ed 0xf3405d84b08e9f))) (q (q (w 0x1bd43b1800100ae 0x10143a786dd0db6 0x19dc33c83a70886 0x1ec43e385bb0b72) (w 0x1f443ea86ed0dca 0x20cc3f880890d36 0x2d4a36ec1f70efe 0x86c110841f060e)) (q (w 0x1dc41b84ed0bd2 0x26404b809300f2 0x19dc4cd87c28deb 0x224c44d83e3090a) (w 0xf2444784e309e6 0xef42db86f51116 0x67c11a86dc8deb 0x1ec43e385bb0cf2)))) (q (q (q (w 0x1f443ea86ed0dca 0x16bc37a88ab0d36 0x183c31487a70362 0xf8645183e1114e) (w 0x21dc44980e50585 0x223c17084f509be 0x1bd65098b428dbb 0x394263474f9146)) (q (w 0x21dc44983db0ec7 0x222c27f84e7083e 0x1d3a36ec6dd0792 0x266e1f0889f0bb6) (w 0x86c11081cd0db9 0x6c404c80970126 0x26a439346dd877a 0x9640a581dd00ae))) (q (q (w 0x19dc08a8117046a 0x131c20284070cfe 0x20cc3f88089033e 0xbb407282c301ca) (w 0x13d426f88771126 0x222c59c83c7111e 0x7dc3d386dd0bc2 0x1e243a585ad113e)) (q (w 0x1b943e387d10dda 0x1f6c37487170faa 0xbb416144078d36 0x1b541b082c489bf) (w 0x24c10b82210b8e 0xb8416142c5812e 0x153445782c50dbb 0x224c44d84c50a82)))))))) (q (q (q (q (q (q (q (w 0xa8c19d8398858b 0x2d428280cf10fe 0x24c110812f0bc2 0x26a61b08097012a) (w 0x1b525a9c70100e5 0x19ce313867315aa 0x1d0c15f83171351 0x39443b80db0d32)) (q (w 0x1bb43a58789058a 0x224c0d8869b0fa2 0x178406785049353 0xb9c110812f10fe) (w 0x39443b89a905c2 0x25404982c501b6 0x1d2c34c81b1012e 0x1a6c3e886ed0f12))) (q (q (w 0xc5c28642c59126 0x73410d82170bc2 0x6c404b8093058a 0xb162038699113e) (w 0x6fc05f818b0225 0x1b64379872100ae 0x96443b81dd0e4e 0x19fc33b84e5046a)) (q (w 0x2ce41e38485111e 0x85c2f082e11116 0x2240e6819f0436 0x20cc3f880970126) (w 0x16b444f81f70362 0x139426f88768e43 0x17844458b39111e 0x24c39086dd0442)))) (q (q (q (w 0x227c3d381b1012e 0x1f44376874b0b5a 0x1c5c3ea86e50f8e 0x226c34d87db0dd2) (w 0x12142c446dd880e 0x222c393c5410e43 0x17242f0898909ba 0x1fd410b822103c6)) (q (w 0x6c404b8093106e 0x62c33949a981b6 0x1bfc36c86f300ae 0xafc070836100e6) (w 0x18ac3178877115e 0x223c33b84e50c5a 0x22459c83c7090a 0x1d2c2d688330fe2))) (q (q (w 0x1f1c3ce87d10dda 0x8d434d87d50dca 0x17841fb841e81c3 0x1b6a339c0990126) (w 0x439486db8fbe 0x21dc0cf81dd01ba 0x19dc27280e10c5e 0xefc242888f0cfe)) (q (w 0xb84339888b1672 0x226c16286dd1352 0x1b943ce87c7080e 0x20cc3f8869b0faa) (w 0xef444f81f70f4e 0xbfc10b40e18b5a 0x229c070888303d2 0x228c04b80931336))))) (q (q (q (q (w 0x3861f0889f0362 0x176c2d7860f114d 0x101e30785ae858b 0xb1420386f5114d) (w 0x227c07088a30f4e 0x1e9c2d740e187c2 0xf6c20f8506858b 0x1e4426385250a52)) (q (w 0x1d4435b86e9112e 0x24c26080e50586 0x223a317c8770132 0x13b4271888b0792) (w 0x19cc31788928ce7 0x229c30782c5077a 0xb8418e88830e9e 0x86c11081cd03d2))) (q (q (w 0x227c07088ab0bbe 0x228c04b809307c2 0x290438a40e18362 0xf861458b4a858b) (w 0xacc317c34d1695 0x228c1f0830f0dbb 0x21ec0dd887f0362 0xf8436e46f581c2)) (q (w 0x26b238ac8a30dbb 0x1fc404480b90182 0x18bc15c47299066 0x18343078b309337) (w 0x1c4a4d4c099012e 0x1aa2389c74b0fca 0xf242594a418bae 0x2d761e585ae9663)))) (q (q (q (w 0xa3c00a4b5f8c22 0x6c438a4b61851a 0x38443d81bb10fe 0x1a844d182c08e2b) (w 0x222c59c888e96c7 0x220a5b2c4ef09ca 0x7542df4b6785ee 0xf6c1fc889f16d3)) (q (w 0xa2400a88830776 0x1fd4349828d051e 0xd5c15c4b6b906e 0x1bb43d88b6b16db) (w 0x1a8a5b5c87b0fa2 0xf8415c4b6f85c2 0xd5c25d88a316e3 0x2c8426e4b7390fe))) (q (q (w 0xec41ab82b90512 0x14fc5b585170876 0x1d441b805d00b2 0x2dbc2c281b100f2) (w 0x21fc37a88ab0e2a 0x2dcc070887b0376 0x21ec0d881bb1126 0x27844454b6b81c2)) (q (w 0x1a545b64b7589ce 0x2dde0dd887f0362 0x2ddc5b583bd095d 0x223c3bf8b751136) (w 0x6c40dd889316e6 0x1dfc4e880e110f6 0x21ec0dd8b73111e 0x12ba5b5c1b101c2)))))) (q (q (q (q (q (w 0x13945b2888f0b5a 0x1e9c3bf889316d6 0x266e095899a96cb 0x18be0dd862f10fd) (w 0x12bc25883c50e51 0x6c44cd887716be 0x21fc3d3888f07c2 0x21ec0dc81b30376)) (q (w 0x1ca6451877f01c2 0x1ca44cdc3570565 0x21fc0d888a307c2 0x1ca6070887b0376) (w 0x7ec17b82c31105 0x2d9a5b5c2e1022a 0x21fc05a8b6b01ca 0x1f44376874b0376))) (q (q (w 0x1a843ed86e90e2e 0x38443d871505c2 0x2dc437a88ab16ca 0x6ec43f81b11146) (w 0x2dc237ac0e110f6 0x228c37a8877019e 0x1ca40dd887f0362 0x21ec31780e110f6)) (q (w 0x16ea070c8a301c2 0xbd4351462f8c4e 0x1c5631d85ba8deb 0x1ca61cf8347110d) (w 0x3825b2c36106ca 0x121433f4ae995d2 0x2dae242867696cf 0x177c45389b5113d)))) (q (q (q (w 0x85c11081cd0bca 0x21fa5b8c0970126 0x2dc443d81bb0dba 0x1b8c3d98ae91156) (w 0x38645181b101c2 0xc3c43d81bb10fd 0x2ba445580e10632 0x1b761a682b881c3)) (q (w 0x221c1a684bb01b1 0x228c02c87f50d72 0x10ec2904b718212 0x1b8c3d385b096e7) (w 0x228a5bac69f0fa6 0x189435f4b779686 0x2dee0f685d096f3 0x28c11883371695))) (q (q (w 0x36406a800f051e 0x16c02c87f50976 0x4245b888a300ee 0x2df657b85b096e3) (w 0x16425bfc813113d 0x1534457416d82da 0x2e0e18986a89703 0x223c597cb2f0d35)) (q (w 0x2e1645584bb016a 0x2b4a57bcaf71405 0x140c4458ad38792 0x21dc25d888f170a) (w 0x2dc607080b516e2 0x1ac44578a1316fd 0x189c3d286ed0f62 0x1a944d4868d0b62))))) (q (q (q (q (w 0x3844518099012e 0x2e1631386ca96ff 0x1ec426185b90a82 0x130a5c3c3e30f12) (w 0x225c37385430f1e 0x189c5a285290f6e 0x1e942d8860d0d16 0x227c1f18b870dda)) (q (w 0x26404b86a90bae 0x226c5bf80e11146 0x2d164518b4309e6 0x2b4c4478b551145) (w 0x1d02569c88b01c2 0x189c2dc4b559446 0x1b9c3c184b096ff 0x26a45c4c5b10f56))) (q (q (w 0x13dc44780e11146 0x183c5c44b8b95a6 0x223c5c585e3114e 0x3844518ad309ee) (w 0x7240d2869695a7 0x1b2c1f082b70a2a 0x17a459f866510fe 0x14fc1e4888b0bba)) (q (w 0x1643fa84ad095e 0x1e403b805d00b6 0x1e0c3528b711146 0x16220d2c7ab0dce) (w 0x2e2e2428b898a86 0x13dc294888b112e 0x1e6c2c281a5111e 0x69645387a70dc6)))) (q (q (q (w 0x13cc44589e1111d 0x1e0c0d2889b09fa 0x227a0d2c7ab0dce 0x178c2eb888b170e) (w 0x6963d286ed034a 0x222c5018b45111d 0x16c430788a70bc6 0x2d0c07088a3034a)) (q (w 0xcec15041a59146 0x21fc1f086969687 0xf5c1d680c3075e 0x140c20f888f10ee) (w 0xf6c1f1888b09ee 0x1a3444f86270b72 0x24c02e87f51426 0x2ddc5698099012e))) (q (q (w 0x16c43d286ed0f62 0x228c07081a51352 0x191c30d868a87c3 0x1aaa4d4c099012e) (w 0xee421c4b45871a 0x17430386050a2e 0xedc3014b8d80f2 0x2e3e11781ab035a)) (q (w 0x1b2c35f8b8d064a 0x1e403b805b0d9a 0x16c5c78b8c9723 0x12aa5c6c07900ee) (w 0x17402c853f0ac6 0x2e3e009800f0a2a 0x30c2628b550545 0x21fc1768b5581ca))))))) (q (q (q (q (q (q (w 0xcec1bd83571106 0x2e563c484c49727 0x1df40728b978dda 0x2e4c5a288aa9733) (w 0x1fd405380d6968b 0x2b40834b9380b2 0x20dc0988137059e 0x2e6e04a809300ea)) (q (w 0x4d437680db1729 0xac625882b10efa 0x21dc5cd80b51726 0x150404a8093168a) (w 0xac25a2c88f1126 0xac604a8093016a 0x4dc05682fb020d 0x1d441b82b10262))) (q (q (w 0xac644980950126 0x22ac2628aad0f21 0x41c556c2e10612 0x4c409b80db015a) (w 0x1d441b82b11726 0x223c44980950126 0x20dc05681028563 0xb841514b9580ea)) (q (w 0x2e7607284c49737 0x30c2588a531735 0x1f644f28b3894a7 0x108c445869f0c1e) (w 0x7cc32685c7114e 0x2ac416f82f91156 0x130c07283db1106 0x8bc30488a3098a)))) (q (q (q (w 0x16c529887f069a 0x2640498077106e 0x1b3403c83b70676 0x1aec44343b785c2) (w 0x21fa5cdc34d14a7 0x1bb43be8b9b167a 0x2e541d083b70f12 0x1af45a282b110ee)) (q (w 0x224c2a08097012a 0x225c34a8691111e 0x1d403c8583171e 0x17402c853f0b2a) (w 0x299425842b18a2a 0x25c04a83a2876f 0x10741d683d6968b 0x175444f83e31116))) (q (q (w 0x3941ed8883059a 0x1743fa84c50986 0xb3634880990126 0x1bb43c485410d92) (w 0x2541cf43ad8efa 0xeb65a283ad012e 0x16c3fa82f90391 0x2e6c4f188829737)) (q (w 0xb343c886e90ea2 0xb842a083610d92 0x30c43f82b9073e 0x2541d684b1016a) (w 0x223c34a8b45012e 0x1dfc53188aa859b 0x2d45c984b1152a 0x24c16688770262))))) (q (q (q (q (w 0x223c5a282e1012a 0xeb651187d0859b 0x24c5c98aad026d 0x2d44eb4a63812a) (w 0x298c17d8137155b 0x36c0568107172a 0x2e3c2ca82b1059a 0x16428a85830a7e)) (q (w 0x1e403a883700ba 0x224c2a080950126 0x2ab444940ad911e 0xbec09b42b181b6) (w 0x1d441b8103020e 0x1a82166c0950126 0x109420e84011676 0x2640498079106e))) (q (q (w 0x14541e4888a8a2b 0xb3400880f110ee 0x2dbc09b42cd877a 0x12bc16681050a2b) (w 0x1e24376877d0fa2 0x24c03a8837098a 0xb3606d8893012a 0x2ac40828315026d)) (q (w 0x20dc15882cd1156 0xac604a809300ea 0x41c050831b026d 0x2540498075106e) (w 0xc2406b8136859b 0x1643fa82cd01e2 0x21da166c0950126 0x36c44982cd13b2)))) (q (q (q (w 0x223c2a082b110fe 0x21dc3e88514859b 0x1e2405a80c30dda 0xb3445584c513ae) (w 0x25404982b110fe 0x36c44788930a82 0x39418188828563 0x1df43768789098a)) (q (w 0x145606184b1059b 0x1d1c4ebc1bb0549 0x21ec25887850dd2 0x21dc098831d016a) (w 0xb8404a80930a2a 0xc3c43f4515911e 0x224c2a085150dd3 0x6ec2d945158562))) (q (q (w 0x222c20e83bd13b3 0xf6c04c809307c6 0x1604292858294c7 0x145628a86aa955b) (w 0xeda55bcab70fa9 0x4c41708b3b816a 0x2d1604a8093026a 0x25417082ed1665)) (q (w 0x29b443f4b33812e 0x2e7425888830186 0x1bb437187890efe 0x2ccc34f87d10fa6) (w 0x1d42c08b4510ee 0x22ac158854100f2 0x2cce44788930a2a 0x220c0618a1710fd)))))) (q (q (q (q (q (w 0x1e243bf8b9d0962 0x1f443e986ed0dc6 0x21dc34d8097012a 0x22ac1588541168a) (w 0x165444788930a2a 0x1fd42d189cc8563 0xf5c20f4515906e 0x20dc02e87f50802)) (q (w 0x273604c809300f2 0x2d161da83af083d 0x273604c8093139a 0xf2426189bf095d) (w 0x2d3435f4b6f87c6 0x17402d8a130c4a 0xdd45a54a139146 0x228c50985c10d9a))) (q (q (w 0x16aa2e0c6971396 0x41a2d5c00f0022 0x1d441b8121165a 0x16c2509c097012a) (w 0x1ec43d385bb0bea 0x1f4c0ea86ed0dc6 0x1a7c43d88830fa2 0x4bc17083170602)) (q (w 0x2dc407085ab1426 0x227c04a80931146 0xdd435e8b8c8beb 0x284e1d083a30d92) (w 0x17d44d485ed062e 0x25c04a86990a12 0x2dbc44589cd1666 0x223c44982b1113e)))) (q (q (q (w 0x1a9450945f58a82 0x27342fa88ab034a 0x25c04a8b6f1116 0x224c1588b330a82) (w 0x1a5c2e0889f111e 0x1e8c3a845c1815a 0x2e6459f45f58f22 0xa5443f8883139b)) (q (w 0xb3459f4a13851e 0x224c43b85070dd2 0x2dbc44f42cd911e 0x4c0d483fd0ba2) (w 0x224c4478079106e 0x29f2374c88b0d26 0x12bc2e8877d07b6 0x7c45b783c9113e))) (q (q (w 0xc2418e888b0dd2 0x20dc35282cd0a06 0x1a4c447889300ee 0x182c194822e859b) (w 0x1a4c03b805b0d9a 0x21dc50980148dd3 0x105c28184190776 0x195c44f8b6f1116)) (q (w 0x20dc3fa81a50dd2 0x284e35486931126 0x4bc43b89cd0a0d 0x35c43f8883020e) (w 0x284c007828d0526 0x20dc02c87f5059a 0x224c04a809300ea 0x6342c649cd911e))))) (q (q (q (q (w 0x436b86d90e36 0x27407483a7018a 0x131426184af0962 0x1b943c4877f0f3a) (w 0x1f4c3ea86ed0dc6 0x20cc3f880890fa2 0x1a7c36bc88310fe 0xa4c43f888305ce)) (q (w 0x226c2a0819d051a 0x42444788ab1126 0x6761588b330a12 0x227c38dc1d90b75) (w 0x228c30586270cae 0x1b5c37687b10d72 0x221c117869f0fa2 0xaf42a0807700b6))) (q (q (w 0x1b5e455887f05ce 0x1e243bf89f50985 0x1f443e986ed0dc6 0x27d44e486d693eb) (w 0x20dc3fa82e70d3e 0x42445586930a82 0xb845ad46d790fe 0xa5400a89f50d3e)) (q (w 0x1fd443f86d71106 0x22ac3498541106e 0x4bc15683a28daf 0x25c04a809305c2) (w 0x5408389f50d3e 0x67436b8289051e 0x1a4c4e688ab0a12 0x150441b87f50b82)))) (q (q (q (w 0x224c44d8b33015a 0xac42bd8517111e 0x1632056c07500f2 0x2b4556419d8296) (w 0x285a056c07900ea 0x283a156c097012a 0xac604b809505c2 0xeda2e0c5a10c05)) (q (w 0xc0409a46d78186 0x186c33549cd81f2 0xf2458c85b493eb 0xa845258a029427) (w 0x2ac44414a178376 0x2cce3eb87b4955b 0x2b42ae86b3112d 0x7542dd4b4d915e))) (q (q (w 0x2e362f4887b16e3 0x108a5c7c0c30549 0x24c1fb85dd09da 0x2adc34d4b938132) (w 0x1a5a5cac721156f 0x16841fb83bb1392 0x1ca5ccc8370fea 0xda41d383e91436)) (q (w 0x1b1c2dd85b904b6 0x12045cc889f0c62 0x1e742578589077a 0x1b943d887e30efe) (w 0x1f4c3ea86ed0dc6 0x130441980890fa2 0x1ad444386b11146 0x286e34d8b951116))))))))) (q (q (q (q (q (q (q (q (w 0x16e45ccca050ef9 0x26bc05980b50962 0x134c1f789c90d2e 0x2e6e41b87f507b6) (w 0xef45c68b99095d 0x24c5cd841d0846 0x2e4c44f84ed0132 0x2e6e30685ae9733)) (q (w 0xf5c376898b0f4a 0x108c1de8b8d0f62 0x24c02e87f5083a 0x18c45cc498b8132) (w 0x228c4478b93113e 0x22bc35a88870d62 0x1b8c3bf89e0971b 0x2e7e390879b1733))) (q (q (w 0x286c4558b8d1116 0x286e457888f0a82 0x182c34b8291045d 0x1dc02d80130b4e) (w 0x16a418381f2971b 0xa4434b82d905be 0x1b1c35a8361110e 0x16e43da86e50fce)) (q (w 0xf5c20e83db09a6 0x18c435888a3171a 0x13b45c9889f0cd2 0x1dc41b805d0fea) (w 0x150404c809300f2 0xb7a5d0c8af0cda 0x221c20e8291099e 0xf5c35a836107b6)))) (q (q (q (w 0x2e3436385b9039a 0x227c33486310b76 0x1e403b805d0fea 0x22bc2a080990126) (w 0x1ad44434b8d8cda 0x2e342d086970522 0x1f8c35888a3115e 0x1a6c3e886ed0f62)) (q (w 0x2e7c4458ba11156 0x286c4418541111e 0x14fc25085170a32 0x2d3444d805d00b2) (w 0x1a3250dc8af015a 0x1a3a5a6c099012e 0x2e3630d8099012e 0x1ca25d0c4f11529))) (q (q (w 0x25436383610d6a 0x276443f4729812e 0x222c43d83570792 0x22ac2f185e50d7e) (w 0x1bb43d287d10d36 0x1a2c31387290fc6 0x2e3430d8099012e 0x22bc50d88a716ee)) (q (w 0x14fa4ecc88f0a82 0x2b44ec85630ada 0x1072056c05d00b2 0x1adc45149d9877a) (w 0x286e2b688971352 0xafc2d88a270e95 0x16c25c6c1d50376 0x16ac34b4ba38376))))) (q (q (q (q (w 0x16ec1b08b50974b 0x2e9e3a587b1057e 0xeac4e580130dd1 0x12fc31286c907aa) (w 0xcec05a86bf073e 0x16c3fa82a1054a 0xeae04b809500ba 0x12fc26c80a101a5)) (q (w 0x104420783bd07b6 0xeac3a186e30ee6 0x21fc43b81bb007a 0x222c2428aaf0636) (w 0x126402c87f51726 0xb8445385631136 0x2dfa1d5c4e30d56 0x228c20e8b9107b6))) (q (q (w 0x16cc306860f077a 0x26404981bb1746 0x1eac3a086ed0f62 0x21fa373c7450dce) (w 0x1afa373c6e7155e 0x2d0c1cf46e98c1a 0xb8404b80950d92 0x289c5d1474190fe)) (q (w 0x1afc0ea860d174e 0xb84181838d1106 0x6ec3a086cd0e8b 0x17bc3738aaf10fe) (w 0x7dc35386ab114e 0xeae27183ab113e 0x4405083d5097d 0x20dc02e87f50202)))) (q (q (q (w 0x4406946e780ea 0x136456c83ff097e 0xc4c18385df0dce 0xeac43d831d0bd2) (w 0x1fd427186ab0d4e 0x126403c883700b2 0x1b9e2d489fc8757 0xafa3a0c3170bd9)) (q (w 0xfdc3a049fd86c2 0x289e35e839e8e83 0x6ac160860906c2 0x101c45185a90d2e) (w 0xef41e880150872 0x285420e80db01e6 0x1e441b87f50e82 0x26404b80950126))) (q (q (w 0x1bb43a588830932 0x1f4c37187a70fa2 0x1b943ce87211116 0x22ac170869d0faa) (w 0x2b402e856d0756 0x158c44d8a1b114e 0x76c4ea47418a82 0x227c37985bb0db2)) (q (w 0x185c33789cb00ae 0xef420385af1146 0x20dc50a841d1642 0x264049808900ea) (w 0x220c24c88330fe2 0x1cc0de87008db3 0x16fc43f81db054e 0x25404485ed0616)))))) (q (q (q (q (q (w 0x227c41987f1012e 0x104c1fb84bf016a 0x62c0c486d907b6 0x16242c684810906) (w 0x220c24c874110ee 0x1d0c3e886ed0f62 0x222c3e986e30f4e 0x1f54372879d0e42)) (q (w 0xeac45582e10d3a 0x226c50d88a7015a 0x222c27085410ac6 0x1f54372879d0e42) (w 0xeac45585410d3a 0x226c50d88a7015a 0x1622153c2e10ac6 0x1e742dc85af0cde))) (q (q (w 0x1b8c37287b10f4e 0x1f443e987d50dda 0xf6c1fb889f0d3a 0x13842128423077a) (w 0x22ac2a080990126 0x286c45380ad0756 0x16e236cc5631136 0xfdc2f646f38c52)) (q (w 0x1a5c28a85ec8e03 0x1c0450a80fd0596 0xb8436c82a705fe 0x22ac5ca888b0932) (w 0x226c50d88a70756 0xa9e05685410ac6 0xb2e04b80951659 0x4dc26984bd0839)))) (q (q (q (w 0x26404a8093026a 0xa8a36cc0ad09c2 0x1d0c3ce858d13fe 0x1bb437186e50e96) (w 0x1a7c3e887d30faa 0xcec1ab836110fe 0x21dc17683a30742 0xa9c16588830db2)) (q (w 0xeac4558b951116 0x2b42a08097012a 0x286c45385631136 0xeae0dd82a0854f) (w 0x1d429485330afd 0xa9e15380ad00f2 0x15ea36cc28b0665 0x1e403a85290a66))) (q (q (w 0x1e62056c2a7015a 0xe0436642a79446 0x1b962a08b9c8dc7 0x2541bd83030741) (w 0xcbc29046ed812e 0x1d0634a84371362 0x2ba43d8c60f0b61 0x27fe20e888a93ab)) (q (w 0x286e008814316e5 0x1e82574c4991329 0xdd436747a18f46 0xe825a1c0ad165b) (w 0x2dfe04b809506c2 0x1632529cb4314a5 0x1acc4574abb9576 0xb044414a5394a6))))) (q (q (q (q (w 0x1f2c3db85b89687 0xf8c5c8c4c30f1e 0x294e52988969727 0x21fa5cac0db025d) (w 0xb845ad82b18562 0x220c156887e96b7 0x1a6a156c2ed05e6 0x1c0c0394ba7948e)) (q (w 0x27564ea88a28e07 0x1f4a5d4c33b0d7d 0x1df25d5c69b1732 0x12c41608bad9342) (w 0x12aa5d7c0e50186 0x283a255c00f0026 0x283e04b8095061e 0xb025d7c2e5175d))) (q (q (w 0x299425745f58bea 0x1e1452882a294cb 0x2ec624c84d494a3 0x2b3e34d8acf095d) (w 0x1f225d9c9c9045d 0x4c443b4bb58f96 0x2545b24bb781b6 0x27d43474b65812e)) (q (w 0x25c03b8079169a 0xc642f749f58132 0xc3c3a2887e9773 0x1aac5dc85e910f6) (w 0x228a3a2c89f0d4e 0x189c31d868b0c36 0x1a5a5dcc099012e 0x4400983b50536)))) (q (q (q (w 0x279c3c74bbb87fe 0x2efe32686ca977b 0xb025e0c9af0d2d 0xbb43678bc386c2) (w 0x36c43b8b051106 0x1b3c5ad8bc2978b 0x2f1407c88831787 0x1f943a584d701b6)) (q (w 0x294c250869b0fa2 0x2a41994bc5815a 0x20dc0808b21178f 0x274409b4bc980ea) (w 0x12141e4840a9797 0x227c1fb888b179b 0x1dd426a83db1592 0x1a6c3ec87cb0f6e))) (q (q (w 0x149444d8529111e 0x22bc0568a530942 0xc5c1cc4775978a 0x541498696978b) (w 0x1fd441b83f90a2a 0x18343138604979f 0x2f4e32b86ca97a3 0xa4c58484370029)) (q (w 0x128426e80fd0522 0x228a5ebc69717ab 0xa445ea88870d72 0x137407e85150d2e) (w 0x1fd441b850f07ee 0x1a6425080ad00ea 0x145652985250eea 0x16414882950289))))))) (q (q (q (q (q (q (w 0x20dc51b4bd980ea 0x28ec2054a378fea 0xf6c5edc3c90d36 0x3e444584dd090a) (w 0x1284056851509de 0x149444d888f0eea 0x2c14457451594a6 0xf6c2dc863117bb)) (q (w 0x26bc4ea4bdf913e 0x20dc5ef84dd01fa 0x28dc34b4bdf8fea 0x1fd441b8bd697c3) (w 0x2d2a5f1c4a100ea 0x2f8c45186970522 0x1f643e587b717be 0x1a6c3e987e10f4e))) (q (q (w 0x294c25087750a2a 0x12145ed4b4b815a 0xf6c1f78be39116 0x1edc5ef8b4b17c2) (w 0x1f643f087cb0f4e 0x2b428a869b0fa6 0x226c44787750942 0x22ba28aca530a4a)) (q (w 0x2d2e31386310d96 0x1edc44f83db0b72 0x2b434d87d90f96 0x164057814497bf) (w 0xfdc5f14be180ea 0x226c44783db17be 0xb025efca530a4a 0xa3443f82e716fe)))) (q (q (q (w 0x2dfe3fa8837002a 0x2dfc584843713a9 0x20dc03a8b210242 0x128426e80db0156) (w 0x2b436740ab9106 0xd841a3839896ff 0xa2c43f82e70582 0x1f943d3874b0156)) (q (w 0x1a6c3e987d10fc2 0x1d441b8b210242 0x220c3ba8097012a 0x128426e80db0a2a) (w 0x2f7c34b80ad14a6 0x2f22055ca530942 0x221c1a383990242 0x220c04b809506ca))) (q (q (w 0xd845bf412186c2 0x6b44d782309793 0xd1c19983310286 0x2f244578365110e) (w 0x16c3fa883706c2 0x2f263498a5300ee 0x50c29086010671 0x1ac444388a3135e)) (q (w 0x1a4c3fa88370d6a 0x2f7c5bf88ae97bf 0x294c05584a1015a 0x14842fe86ca97bf) (w 0x26bc52980ad0152 0x16e22fec7f5106e 0x17f426e83db170a 0x227c52984a1015a))))) (q (q (q (q (w 0x180419b45fd8b42 0xe2c0a183470a42 0x1fd441b89af0bfa 0x1284056807700ea) (w 0x1f643e587b70d26 0x294c28a80ab0d36 0x1f843d389d517be 0x14a43ba869b0fa6)) (q (w 0x2a45b940ab94a6 0xf6c5ac45158022 0x1edc3a585b91786 0x1f643e887cb0fca) (w 0xdec4418b5b0d42 0x227c36586270d9e 0x294c25080ad177e 0x2f5a2fec0ab114e))) (q (q (w 0x1d43fa8837135e 0x294c25080ad01fa 0x180644985fd16ee 0x1dd652984a1179d) (w 0x2ee41568a470d41 0xf6c3ba889f115e 0x3f407c88770c02 0x224c2fe80ab114e)) (q (w 0x18065dc8ba6855b 0x22bc05588a7113e 0x2d323bac3db0bfa 0x1a5c2e1c5c30b96) (w 0x13743ba83f9146e 0x229c25080ad055a 0xab652988930156 0x191430281ab045d)))) (q (q (q (w 0x2f84290843b0c36 0xfe42e186971392 0x1fd441b807900ba 0x1284056807700b6) (w 0x6ac5d945c394a6 0x1a5c3018605086e 0x227c1ed86008b97 0x2ac45385c3115e)) (q (w 0x1d7c3a940ab8bfa 0xac617382b08c03 0x1f443f2874b0582 0x36c09087538d36) (w 0x2b405584d509ba 0x22bc52988830942 0x2ae44982ad0bfa 0x12bc1d3809d1325))) (q (q (w 0x15442dc85bb0962 0x2ee43a986c70aa6 0x20cc04487f116ca 0x1f4c3f0877f113e) (w 0x1f9c3ec87cb0f6e 0xac434f87d50fae 0x149444d8529111e 0x2ba2090c8af14a6)) (q (w 0x17dc34b42ad89c2 0x40459086bf0a2a 0xac6167831b071a 0x168444f81bb140d) (w 0x21ec06185150d2e 0xc6443b81011642 0x283c355887f0636 0x1d441b807900ba)))))) (q (q (q (q (q (w 0xec429042cf9106 0x14a4167888e8bef 0x128426a83db09ae 0x294c44980ab1156) (w 0x17dc51b42cf815a 0x26bc5bb45f797b2 0x3f426a85f70d2e 0x294c25084d7059e)) (q (w 0x1fd441b8893015a 0x1b2c15886aa859f 0x17426b82cf0d9e 0x2b403a883700f2) (w 0x22ac52988930942 0x1ad445742b18156 0x17421d8657059f 0x20dc03c83b107fe))) (q (q (w 0xe2c1cf45fd89da 0x17f42e586bd17a6 0x10ec1ff89c9110e 0x20dc03c805d0762) (w 0x1dc03a805b0fea 0xac42768097012a 0x2ac45586970bee 0x2b452988930942)) (q (w 0x26c430d866880b7 0x2dfc1fc8b770c16 0x2f84195832f1392 0x1e434b805b0a42) (w 0x2b403b87f5106e 0x16e52988930942 0x183c2058aa70b5d 0x229c45184850ce6)))) (q (q (q (w 0xed41ff85c30b42 0x20dc03c83db00b6 0x222c52985251136 0x2ac45582b109da) (w 0xd3415a405b9126 0x12d4061887f05fa 0x16cc3d587cb0f06 0xcbe584867301c2)) (q (w 0x145421d810101aa 0x1fd441b807900ba 0x21dc447807500b2 0x128426e869309e2) (w 0xb045d684b4876b 0x2db443f80c305ca 0x2f2458c8a030362 0x3f405088830ce6))) (q (q (w 0x223c3fa8837135e 0x222c27888770a52 0x1a4c06d82b109da 0x2ac455805b09ba) (w 0x2b452988930942 0x3541dc832e8b87 0x170c28a83b50202 0x20dc03c805d0d26)) (q (w 0x223c03a80590fea 0xac427888770a52 0x294c250805b09ba 0x224c05680ab1156) (w 0x19cc52c85b2865f 0x30c3fa8bd501c2 0x1d4590828910fe 0x20dc056805b09ba))))) (q (q (q (q (w 0x21dc250832f0d2e 0x2ac45582b109e2 0x294c294888f1126 0x140c509888a80b7) (w 0x283c43f80c310ee 0x228c0708ad30c1e 0x294c294888f114e 0x2ae02d81a50e9e)) (q (w 0x1a5a0d2c7d70f51 0x2ac35342b18522 0x14a4595888e8157 0x1774453888b0c1e) (w 0x294c45180ab0bae 0xcbe2a687208157 0x2f4c1dac8a7115e 0x12bc3bf87e10f36))) (q (q (w 0x14a444d888f0792 0x16c52980ad0a4a 0x177444585d70156 0x14563eb87808773) (w 0x2d822e1c52514a5 0x131a2e5c7f5106e 0x1df407287e50f12 0x140c59f83db10ee)) (q (w 0x2640498425083e 0x1dfc51783b48bfb 0x173425786450cae 0x17f444583fd0792) (w 0x28dc44185cb10fe 0x20dc03c805d07ae 0x223c2d084c10fea 0x1aa45c082cc8b97)))) (q (q (q (w 0x2f841958b7f0d4e 0x1a5c2e584370a42 0x168402d84c1015a 0x170c44d83b90156) (w 0xcda166ca530a52 0xee611686090d7a 0x14741dc82cf110d 0x1fd441b842b0a36)) (q (w 0x294c2d082cd0d2a 0x2ac0568bd30156 0xf6c1f189fe8157 0x16fa166c0990126) (w 0x27045c342cf839a 0x1a9c2f1888b0792 0x223c02d80ab113e 0x222a1dcca530a52))) (q (q (w 0x27d42a685e316de 0x226c055889f115e 0x14a4447805b0a4a 0xf841dc442b94a6) (w 0xee602d842b1352 0x222a1f0c10b0961 0x1e043cc8b3f076a 0x1f9c3f187d70fca)) (q (w 0x223c507872910fe 0x226c02d854d0a52 0x22bc3188a530a4a 0x2ac44f83b9114e) (w 0x10ae30b85b0876b 0x102c2e1ca4f095d 0x12142e5c3e30792 0x21dc281888b0bfb)))))))) (q (q (q (q (q (q (w 0x1bb443f8883175e 0xed43678361141e 0x226c055889f015a 0x294c294888f0a4a) (w 0xed61dc88a700b6 0x21ec3c28a9714c5 0x108c1de85e9095e 0x222c5c883db059a)) (q (w 0x24c2a6863116de 0xcac0a246738132 0xebc25385210d2e 0x1bb61eb844b0022) (w 0x131c05a80c3176d 0x1f2c3bf878f0962 0x16e43d987b70fc2 0x1b3c5a586ed059a))) (q (q (w 0x1fd402e8673115e 0x254049807500b2 0x1d14367405d911e 0x228c4c58aac8ce7) (w 0x2e4444583db0d62 0x19a42a6863116de 0x17443f8673115e 0x226c056807700f2)) (q (w 0x294c294888f0a4a 0x2ac44f83b500b6 0x29d202ec3b9114e 0x1f441de87e5059a) (w 0x1de2a6869b159e 0x514055c38105bd 0xec444185210bee 0x36c4f58011094e)))) (q (q (q (w 0x16fc2638401039a 0x1edc3c4841d1442 0x1f2c3f282cd1116 0x1f441de83c9078a) (w 0x1e434d8acf0fb2 0x1d402c88370fe2 0x20cc04c80930112 0x131a02cc5b70982)) (q (w 0x164457407581b6 0x12ba02cc88f00ee 0xa8443f4077951e 0x183435f833b06ae) (w 0x1e64d480e10b62 0xb2c1b080db1685 0x17b418b83a1025e 0x12bc05a83bd083e))) (q (q (w 0x1d0c3a584b100f2 0x1f843f287a70efe 0x2d6c35087d30fa2 0x26404b80950126) (w 0x17b203cc8ab0b6e 0xc0418b88830242 0x1dfc25880b5025e 0xef406d87e1083e)) (q (w 0x1a6c56784c50fa6 0x24c03c88af0a9a 0x16dc4478099012a 0x226c02c85050a12) (w 0x130429280ad1156 0x294c294805d00b6 0x174455899f07b6 0x1c143df870e80f3))))) (q (q (q (q (w 0x2742a7807301d6 0x131c261825d13d6 0x12c42dc8a210b7e 0x1f943bf87b70f12) (w 0x1f441e287e10f96 0x1a6c56787d30fb2 0x164284810900f2 0x2b441980890fe2)) (q (w 0x174292889b1156 0x294c294888f0982 0x2f4c4ea405980b6 0x22ac0568bbf114e) (w 0x1c740c6407980ba 0x52c1f5876d0f9e 0x16242c6845f02ca 0x20cc04484c3098a))) (q (q (w 0xf6c03a40898212 0x22bc03c841d0262 0x12c405a80890a9a 0x1e9c3bf879d0f12) (w 0x1f843eb87e51116 0x1f441de83c9078a 0x1a6c56787d30faa 0x22ac04c80950126)) (q (w 0x223c02e85251136 0x227c02d8a530a52 0x15345ee888280eb 0xf6c26384c301ca) (w 0x1f94445841d0f12 0xef41e488770a12 0x1a6c56780750fa2 0x223c26080990126)))) (q (q (q (w 0x149444d805b0a52 0x2b402e88ab14a6 0x574551405980b2 0x28642d740758046) (w 0x1adc49840798b72 0x2763ee86fe8113 0x1372056c6b712bd 0x5fc26e40e19776)) (q (w 0xb2e43780868243 0x1b3a166c6b9129d 0xee61c483b58aee 0x17de04389f70769) (w 0x1a2a02dc4c100b5 0x2a8c035867388a6 0xd6c1c780870fde 0x15d42bb837d06b2))) (q (q (w 0x1bb602d86cb0d9a 0x29e238eca51095d 0xb8c50b47298bca 0x213c423883f10a6) (w 0xdfc355808709c6 0xcec3678b05071a 0x1d1602d86530caa 0x1d3e0dd83c900ed)) (q (w 0x20fc592875390a6 0x15dc04387ef109e 0x1954329805b0e8a 0x10ea3a2c7290dda) (w 0x13b454c476d8762 0x8c01384be8eeb 0x1e0624c8b230eff 0x21c4278753107d)))))) (q (q (q (q (w 0x15d42bb878106fa 0x179434086cb0d9a 0x1d1435f805b0d4e 0x1adc43347538eea) (w 0x1954346478190b6 0x224495427b84f6 0x24ea3c2cb290792 0x1e143ccc9150d76)) (q (w 0x1eae2ba89f08f0b 0x17da3c2c7750f09 0x19544de47f18f02 0x16c3c287f11067) (w 0x1d1435f47858f56 0x1d163ba87850c1a 0x1d163a284e30ea5 0x186c32386ed0d7d))) (q (q (w 0x1d4e01b8ab88ddb 0x1b342bb84cd0ba6 0x19345df8ab50bae 0x1d123c2c7ab00b6) (w 0x5fc07046ed8dda 0x27dc32a80870712 0x128436786cb161e 0x130414e86ed0ada)) (q (w 0x1e143d5877500b6 0x1374296876c81c3 0x21c0bd817f0a42 0x1b2c5148b0f0caa) (w 0x13042b684a10d9e 0x21a376c7ab00b6 0x1d163d5805b06fe 0x16223b6c3c91255)))) (w 0xdf43a24775880a 0x1e1635d895a8e8b 0x29823f8c6b71209 0x16e3d5805b0e8a)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(44,145),(45,140203907539078),(46,2039953),(58,1085497815008977040),(59,5704810532),(60,495455339551440964),(68,128656282968136),(78,3186959),(85,9408681751339450286230),(86,136354072559723),(112,1148554810352132149),(144,8191322758108935610527),(156,15033917536),(182,12986944721037992124439),(206,1585320401456832533),(210,3449189),(215,124259109585043),(239,70124486727690471777525896),(317,9408924972659376513193),(339,2892119),(342,1040453574143418569),(344,124258908332215),(354,3023129),(357,9150512897751291920504),(358,128657222451259),(359,196823789396038),(407,12987079847173117632585),(469,1387141674337476649),(470,3088727),(474,140202162503839),(475,66526158192660),(476,140202162446495),(489,954873085387358340),(496,1531270604764946455),(515,195720653922372),(533,195720653414436),(549,116561857257604),(565,1677910021),(597,981902380739748003),(621,12987016787982039982112),(623,11437526291493953937430),(650,3449173),(682,1540287703517159503),(725,128658297348243),(734,1531270607113986073),(736,1071986469458731210),(737,22079512644),(741,463918596079878217),(762,1544768760807088150),(763,77076954028228644248354950),(766,4169428084752130941001),(768,3547447),(791,196828621234214),(798,17114710199),(825,1085498367919366320),(873,140203907596463),(875,544982287914541081),(876,855787295844245658),(877,3219715),(878,842272648067317908),(880,15089787958356128956422),(881,140203705983159),(882,1540353673946128409),(883,1071985917487964323),(884,1540205),(885,3547433),(886,140203907571927),(889,1612350796187099206),(890,206716306530329),(896,74962256302719313584382120),(897,14610172612439680614406),(900,102816686710948),(905,2547993),(906,1612358492768493606),(909,1612349146650828835),(910,3136252770294392332308),(912,1585329197751713865),(915,1585389671965007945),(916,16712081577),(917,3252519),(920,3449129),(921,7010609525906390458528),(923,544992184458739750),(928,71335294326897291684176051),(932,3547445),(935,46734143561769),(937,927846537807249552),(941,2613519),(945,1540278906014588953),(950,981894675970039877),(954,12986944728737325310021),(955,3514697),(959,118761551708293),(960,15705260167),(962,128657491050555),(966,3449175),(972,119860996030548),(976,3514721),(981,140203907539151),(984,195720653922340),(1016,119858982117430),(1021,1085470876437389472),(1029,66524144902149),(1033,1612349146651091017),(1037,193137688850243785514731831302),(1049,140203907309743),(1216,61662079763847515659788432),(1217,8560329690579088072873),(1218,7969961829224420925593),(1219,8560329705973257412771),(1220,968389929234120836),(1222,123157785346139),(1223,14462598659850004201478),(1224,1582191371073917402547305542893572),(1225,17115392637104586048600636859390935044),(1226,8523395679932775022793),(1227,104466155479194),(1228,1067482314773233796),(1229,101167217918116),(1230,2941049),(1231,2809977),(1232,3383607),(1233,3088695),(1234,1697891148137685030),(1235,544969643530838054),(1237,12629004730223369785420599748915675140),(1238,1541626551262151142884897198227460),(1239,1058470716800811140),(1240,1062978719374139562),(1241,14351864145614343290884),(1242,1612350796187099174),(1243,3219725),(1244,14499483139698522718212),(1245,9408915967106033516678),(1247,2810197),(1249,119857371898002),(1250,1067482319001092228),(1251,186922681409555),(1252,873801144060657796),(1253,129208120131762),(1254,7969961814378463568008),(1255,8744815140767158894724),(1256,22818234453),(1257,120408067145860),(1259,1387139475112796180),(1260,7969930299079226622021),(1261,131407411642539),(1262,3468379745757912539161),(1263,11437445230550160171049),(1264,22817710153),(1265,11437373172956122243097),(1266,3481957),(1267,3481959),(1268,2941239),(1269,17115575208504904992823864716592988164),(1270,3088693),(1271,3088741),(1272,140203907596495),(1273,127007687327907),(1276,7010609527555657932954),(1277,8818439988572977234054),(1278,1396220891603853350),(1280,1121518367436087446),(1281,195718774595620),(1282,3383655),(1284,846779546632380576),(1285,1933493),(1286,1121496924677259414),(1288,544968544019193892),(1290,968391031363518614),(1293,579423041849166354041907142803),(1294,8560329705974398525606),(1295,16712007861),(1296,1612476689999913039),(1297,3383639),(1298,19932323896),(1299,130304880017568),(1301,1040449725718405270),(1302,16711876791),(1304,8080529691030267969683),(1305,20871847992),(1306,2892117),(1308,3088681),(1309,3088713),(1310,25300598820),(1311,9408825884121859932310),(1312,136905372786872),(1313,3088753),(1314,23958855736),(1316,3383679),(1317,2924853),(1318,3416405),(1319,2793801),(1320,1535760462040702996),(1322,1535758262815981588),(1323,2924885),(1324,196268530368532),(1325,3514709),(1326,544966344794472468),(1327,112162870788228),(1330,66526158291000),(1331,9187564043772244574344),(1332,1121523864993988761),(1333,4464364289959383040008),(1334,140200014946454),(1335,11474127037969012654088),(1336,22817710085),(1337,136903627808952),(1339,140203907670206),(1340,16712007849),(1341,16711999657),(1342,227055460081734),(1343,229253879201812),(1344,1058466323385409690),(1345,3481897),(1346,1121500773102297238),(1347,207265324654630),(1348,102816686727318),(1349,1085471976150343840),(1350,1071985919501590726),(1352,104466155495578),(1353,136904768397465),(1354,136903694655641),(1356,136905372664009),(1357,3448953),(1358,3514649),(1359,3088665),(1360,4464364285010708168712),(1361,1085497812794343556),(1362,3416421),(1364,1058466321572954244),(1365,3416373),(1367,16711876789),(1368,136903694672053),(1369,196825936937063),(1371,2891897),(1373,210562987048992),(1374,8781695141208057897161),(1375,140203236507855),(1376,140203236450511),(1377,8781695141208057634985),(1378,1612358493171146790),(1379,1612345297286537254),(1380,1612358493171146822),(1381,1085495067505434800),(1382,2916357),(1383,8120868932),(1384,14093884489946423222334),(1386,1585389670891126816),(1387,12987512192737345085472),(1388,8486430125394151121030),(1389,66526158192645),(1390,1396207697866981431),(1391,1585320401255981088),(1392,8523224525002509672598),(1393,3473529),(1394,544975691784421384),(1395,3481929),(1397,2793593),(1398,66526158290964),(1399,6789226075724801400982),(1400,70124486754715368412176520),(1401,8560118007651766665352),(1402,72241877839983394625495176),(1403,66526158331940),(1404,1085471976418902185),(1405,1085497813129887876),(1406,8781695141208057831625),(1407,101167217918100),(1408,8302034746649273958553),(1409,8302007703607811686536),(1410,17114579127),(1411,9408924972659309617328),(1413,129757070098564),(1414,132505849168004),(1416,116561454579844),(1417,1013422077888299140),(1418,1067476818288836740),(1419,1148539964126003334),(1420,23958560836),(1421,855784546461098150),(1422,70126220762173494508462216),(1423,8560329682332281020552),(1424,6715421074035196485766),(1425,1085484620802293892),(1426,132505446514820),(1427,20737523748),(1429,7248453705),(1430,17114579131),(1431,8120868884),(1432,186922681573396),(1433,3449191),(1434,1540287703718486089),(1435,59379332710420),(1436,195720318197833),(1437,81921737138232),(1438,186922681409561),(1440,206716306628633),(1442,8560311681679344820360),(1443,1603328201487458345),(1444,14315015698961427202052),(1447,1603343596932210761),(1448,17114316911),(1449,1582216129875072045039775274549252),(1450,232759024658444849163868217369),(1451,91817341993063),(1452,999917328870719511),(1454,195720318197837),(1455,195720251088973),(1457,544969643530838038),(1459,13577312604388260913200),(1460,1612345296145539113),(1461,13577312605488510935113),(1462,99517749035156),(1463,463922444504834121),(1464,1612349146650828841),(1466,66527701696548),(1468,1080992567121117356),(1469,8560329705973257527459),(1470,8121057316),(1473,136904768397481),(1476,1585320401255981136),(1477,12987016787981838770249),(1478,32644797438128138798669865),(1479,11363577186163292930073),(1480,495452590168531014),(1481,495452590168531017),(1482,6789122479188067024919),(1483,227055460081686),(1484,27985092681),(1485,23892697156),(1486,1540282755446136857),(1487,508960090515742793),(1488,136903627546777),(1489,195720317935657),(1490,1053968770736210067),(1491,66527836299334),(1492,1933373),(1493,8120868937),(1496,999917878962200774),(1498,3481969),(1502,2941271),(1503,140203907670238),(1504,8670915568431570927748),(1506,7010609521507941220505),(1507,7010609527555859079315),(1509,102766664489433625011486805),(1510,12101573072443377524806),(1512,1058470168655421549),(1513,140203505017054),(1517,544982289525317702)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2173218,get4 s2173218 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2173218 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd5c35f861b0f01 0x384376805b1086 0xde407a82d880b7 0xacc0ae80d481c3) (w 0x117c26146ed856e 0x1e062a585910e8b 0x1aa43dc5371625 0x2dea443c53d0a76)) (q (w 0xeb426448938b4a 0x189244fc3e30d36 0xb7a451c06700ca 0x7a416b48a783da) (w 0x1da63ee87689157 0x1ce24c5c3e90e72 0x26a613b8073013a 0x24024dec3851375))) (q (q (w 0x2f024e0c2e706de 0x24e419b84a10286 0x24f44d8854d1392 0x20444e985250452) (w 0x24ec4e28853111e 0x26f44a386c70d66 0xd84429888f1022 0x2c45d249bd8c4e)) (q (w 0x1cc04e86ee8163 0xa445ab82d693ab 0x27de5cb87d093eb 0xb5c0f489f5127d) (w 0x13124fac2ff0522 0x1f943c489ff8a9a 0x12443464a078fa2 0x283c503893c941f)))) (q (q (q (w 0x250c14280db0bce 0x189c0f4893f0c62 0xbfc54482d713ea 0x2b1c49349f58522) (w 0x1f643e587b713ea 0x7a449f81cd0d36 0x27d617f829105ae 0x1b52503c5410989)) (q (w 0x1e24503862f8c5e 0x1f443e587e50f6e 0x2a2406d869b0fb2 0xb5c0f4893f039a) (w 0x27d44a382ff0522 0x11ec0c0808693eb 0x18ba503c6cd0d9e 0x2f044a04a138aea))) (q (q (w 0x26240f4893f0c76 0xb5c0f08a8901fa 0x214c40882ff0522 0x21c50989470b76) (w 0x3fc429888f03ca 0x7340f4893f1512 0x1edc17f829105ae 0x24e434d87d90f96)) (q (w 0xd1406b49f593ea 0x1acc49d4a138686 0xe6a50cc56b142f 0xb5c1058a29868e) (w 0x251435482ff0522 0x85a4fac2ff13ea 0x28be33c81b104ea 0x16fa51bc70911d5))))) (q (q (q (q (w 0x13fc09a499d933a 0x66a523c0410332 0x1a5a529c17102a2 0x73410b4a618942) (w 0x29d635b894094c7 0x15dc2b689bb1276 0x13524ddc6cd0d9e 0xa645e34a8f87de)) (q (w 0x10741e78b10952f 0x21c03583f3090e 0xe7413c827f0326 0x223c40883470736) (w 0x2a9e02084ef10a6 0x402556c93901ee 0xd1c1ce8a9702e6 0x2a5e4fa8853155a))) (q (q (w 0x2a9a556c28b0661 0x13bc02081350322 0x1362553ca971272 0x11ec0434ab587de) (w 0x2b1e11683309573 0x24ea569c6951312 0x286435980870ade 0x1aba50cc853111e)) (q (w 0x66a357c5e909da 0x9e41cd83a1068a 0x11ec2bb85630bee 0xcca574c6cd0d9e) (w 0x1ba433c4b0994a6 0x1f241a3839b04ea 0x18c434e87d90f96 0x22ec4fa890105da)))) (q (q (q (w 0x250c1428a28961f 0x2ba44a38b0f1627 0x223c55386af128a 0xdb2553c93910a6) (w 0x18d41b6c0730eb6 0x9e457a46338c66 0x2ba42ba80410bee 0xb0a3adc6cd0d9e)) (q (w 0x261c4c44ae9839a 0x5dc0cd49898d22 0x2bd61cd83a1068a 0x139c57a82791431) (w 0x2a5c26c84dd09de 0x2624447875b128e 0x2a9c49f83f70bc2 0x1d6e40888531272))) (q (q (w 0x15344fbc9f70d35 0x1ab254bc945127a 0x2845094aa78a06 0x39417681169427) (w 0xee01d80411176 0x25042d086590b99 0x64404383f50d62 0x22ea57ac853111e)) (q (w 0x8c41984b2981ca 0x6a40d38330967f 0x2d2e0c283989687 0x72a5a6c041025d) (w 0x17a45534b578346 0x3a431985ba954f 0x250c1618ac5057e 0x17842f381cd127e)))))) (q (q (q (q (q (w 0xa840d88221042e 0x1f943a187b70e96 0x1f643e887e10f96 0x2514173869b0fa6) (w 0xcec1a188eb154e 0xc8444688510736 0x1044fa89010eb6 0x4dc509839c96b7)) (q (w 0x251c54b84ff0332 0x223c40880db140e 0x2a9c020875b10a6 0xf944f584c4940f) (w 0x19f42dd85b90902 0x1b3436786270a82 0x284e446880f10a2 0xf9c1f289eb152d))) (q (q (w 0x284c4a38ac51592 0x1f24446880f10a2 0x1e243ec87cb0f6e 0x24f434d87d10fca) (w 0x183c4a04a13928a 0x189c32b867916c3 0x29c34b4b658d9a 0xd142d080d70532)) (q (w 0xe745a689410686 0x2d944a38af50d62 0x1f24509893f0bc2 0x291c34d87d90f96) (w 0x250c5538945140e 0x2d6c13a828504f2 0x27d4480875b1022 0xd162f486a8814f)))) (q (q (q (w 0xb0c01d81b114c5 0x1d0c3a587170542 0x1f6c3f087e50f46 0x251435087d30fa2) (w 0x61447582e5068a 0xe6c1d0833b0686 0x1d6c05388bb01ca 0x2ae201dc9f51202)) (q (w 0x251c36686cf0ad2 0x214c4478a13161e 0x281e4a289f51202 0x2d944a3887b152d) (w 0x1f2c3e48a07127e 0x251417686a10fb2 0x9e413f8943068a 0x39401d8275050a))) (q (q (w 0x223c40880a71176 0xee4fa89010eb6 0x1834053c3470d7d 0x9dc240898a8eb7) (w 0x19e433b81bd074e 0xafa4c5c5b10b5e 0x2a3212bc25704aa 0x18ac49f894107ee)) (q (w 0x2722503c6270c62 0x274a4e4c3311362 0x183c4a089c90452 0x214c44788110c1a) (w 0x2b224e4c6b31276 0x262e56281db1316 0x1cea3b2c7cf0ec9 0x26de13b8057136e))))) (q (q (q (q (w 0x214c44789bb1271 0x1b9637286ce9377 0x2509cb09073d 0x1e2437246db8db6) (w 0x26ec35087d10fca 0x179c30d86889377 0x18c44a08943050a 0x284a523c6270c76)) (q (w 0x1a4c4a18a0f068e 0x174c2e68a070412 0x291c49f83f70bc2 0x26ec4a3888f0c4e) (w 0xc644a283171176 0x27d4480803b05c2 0x2b4c2ae84d4940f 0x1ac435989411276))) (q (q (w 0xd1c507c8531022 0x262a523cac907b6 0x1e9c44688511392 0x1f643e587b70f92) (w 0x24f434e87d30fc2 0x1e9e45d89bb128e 0xd1c3d384e7148d 0x1a743ec87cb0f6e)) (q (w 0xc2c47589bb128e 0xc644a283171176 0x2404201803b05c2 0x24e450381f713ea) (w 0x223c4088b0c8f4f 0x262e4a386b31276 0x1e9c4a188bb1376 0xb8418c8945062e)))) (q (q (q (w 0x1e9e4fa89010076 0x73450c8b590585 0xcd42e685d104da 0xe7c5098a530d26) (w 0x169459f49c9911e 0x8242e886930b42 0x283a503c27904fe 0x262450389c909ce)) (q (w 0x1e9c49f85e107ee 0x1d2c40888531272 0x1a741a387d10fca 0xc5c45d89bb128e) (w 0xc644a289f51202 0x63a3d3c03b05c2 0xfc08a8117017e 0x1efc3ee871f0dde))) (q (q (w 0x156c03987050dfe 0xd9c1b48b9d0a9a 0x22343ed87a30e2e 0x1d2c1608851101e) (w 0x1a843e887e50f12 0x26ec4a387a701ca 0x24040fb840305c2 0x22ec18588eb13ea)) (q (w 0xec18c8945062e 0x116c0ad806a8077 0x1afc1cd839d0492 0x20444478319068e) (w 0x63e0bb83a0817f 0x1bfe3e487cb0f3d 0x1bea3d3c813127d 0xdb237dc0570f2e))))))) (q (q (q (q (q (q (w 0x1644264818907be 0x153c2a5836c87bf 0x97415f436d87be 0x1504368425f84be) (w 0x1e7433e85910c4e 0x1f543e587d70f92 0xf7e242869b0fb2 0xf7c49e85670d9d)) (q (w 0x9e40c28943010e 0xe740b88275050a 0x223c1a189970736 0x251401d892710a6) (w 0xf7c4a147dd817e 0xe7413a8285030a 0xec49383470736 0x1b3a1efc0bf128a))) (q (q (w 0x2ba410b49898ac6 0x22ec02281b101ca 0xe8419d81990542 0x214c44788110736) (w 0x223c408887a9377 0x262449c89bb04fe 0x1d0c3a583df127a 0x1f4c3e887e10fca)) (q (w 0x1f7447582e70d3a 0x240405f89450076 0x1d6c33b43df93ea 0x17da4ddc4850fbb) (w 0x17de36788330aea 0x45c2a084090991 0x10261cf81850d9e 0x6c410d85db0f4d)))) (q (q (q (w 0xdb4204833b0542 0xb04161825b039a 0xa142fb893901ca 0x223442889bb1286) (w 0x223c40880450642 0x1d0c1708b5110a6 0x1edc3e487d30fc2 0x1f5c3ce87d90f96)) (q (w 0x1f943c4874b0faa 0x1f6c3d187170fa2 0x23ac4fa89011682 0xf7c18b88bb0616) (w 0x251401d8927128e 0x1504367421b817e 0x2624372893886db 0x1f943c4821b127a))) (q (q (w 0x22ec4758b410fa2 0x25141ef83170616 0x251c4fa8901017e 0xf7e12182308437) (w 0x56c22689d30a7d 0x18343018347073a 0x28a413a827f0cfe 0x18ac49f89410b42)) (q (w 0x223c40886270c62 0x1f2424285850436 0x249c34d87d90f96 0x102605f89450076) (w 0x102433e82751451 0x1f643e587c9090a 0x251401d89270d36 0x2740394409817e))))) (q (q (q (q (w 0x10262048b12813b 0x2044514827f10f5 0x1026204893d111e 0x24f42fbc4850b25) (w 0x21ea372c39f030a 0x65c4cc86050452 0x223c408839f0dca 0x8242e74197868e)) (q (w 0x25042d08197042a 0x189c318862b127e 0x1f543eb879d0436 0x22ec18588eb1682) (w 0xec4938409062e 0xcc20cbc0bf128a 0x266435f42098452 0x1ac44a08539042b))) (q (q (w 0x65c1a389bb127a 0x1f2410d888f1022 0x23ac5a087d90f96 0x102418b88bb0616) (w 0x2fc4a2803b124e 0x2fe57d86be8077 0xe7a0cbc6b11281 0x250c1428347017e)) (q (w 0xee44788110076 0x4da10dc17d0665 0x154c4d444098082 0xcb6196860a8dcb) (w 0x1f7238bc5a10ba9 0x26f419647438f8e 0x24ec1a384351502 0x21c35886b31282)))) (q (q (q (w 0x214c447837106e6 0x264a196c375128e 0x154c4a089af0136 0x1f8c36386b1065a) (w 0x24e433b87c30fca 0x2b1456483e307ba 0x12143a187d70f6a 0x223440788511022)) (q (w 0xdcc043845d06c2 0x2404429888f06e2 0xdd44a3863106de 0x9241d1432d8eb6) (w 0x29c355887b0b3a 0x2044196893d068e 0xcb618c803b111e 0xc641968345124d))) (q (q (w 0xe8c0ad8998865b 0x19e435882751282 0xf7644788110f8e 0x1a740d889c1146d) (w 0x1f5c3d487d50b62 0xd1c3ad86bf07ba 0xec1ba89470c62 0x24fc4a1832d128a)) (q (w 0x1ac45548940865b 0xcb41c686b31276 0xdd44a3888f1022 0x11bc347432d8076) (w 0x11b4346438d8d12 0x64c1d143dd88f6 0x1a3630d86be8b3b 0xcb401d83751315)))))) (q (q (q (q (q (w 0x10d44e28602865b 0x250449d85a10cb2 0x223c40886b10d66 0x223c1b88373010e) (w 0xec1ba894710a6 0xfec2ea403b865a 0x1d0e243841c865b 0x4d23a5c0e516c5)) (q (w 0xa4445547898082 0x112e013844a8f4f 0x7223d4c09514a5 0x940e541c9804a) (w 0xf6601383d88397 0xf5a1eac02707a9 0xdc0f943d7804e 0x7d601b81f483e7))) (q (q (w 0x41a06cc02301b1 0xdc0f84107806a 0x41601a810483e3 0x402081c0350205) (w 0xe44fd4101806a 0x66e04a819a8f6b 0x10a022c0330089 0x25c14340438066)) (q (w 0x35e01180d6812f 0x34a06ac02301a9 0x26424a40d38046 0x124e04c8492850f) (w 0x11a04cc099092d 0xe41ff40478066 0xff601c83fc87ff 0x2c82200c0390801)))) (q (q (q (w 0x9c5884495806a 0xf4e01383d2892f 0x1c223dbc03915b1 0x8fc5ab47c3861e) (w 0xfe00c803e8f93 0xfaa1e6c01f0799 0xc41f443eb8062 0x77601781dc87d3)) (q (w 0x6fa075c02d01d5 0x23c13b41bf803a 0x636046818c84ef 0x382076c02d01d9) (w 0xa4c45340e18602 0x1f5618e8aa68f97 0x2c5a3ebc6291025 0x12a450d47dd8072))) (q (q (w 0x1b5e17986d68fc7 0x2fa057c0af0161 0xbc4c94095812a 0x2fe01689ea8163) (w 0x1d2a319c6310c65 0x1b7c000474b85da 0x1b7e37c80568003 0x15a37bc6f700ad)) (q (w 0x1c1403940578dfa 0x1ce38380728df3 0x1c6237ec7a30f21 0x1f843ca47058ebe) (w 0x1c663ef87228e0f 0x1bc2391c7df0ef5 0x1f3c38646f18f9e 0x1c963e787248e1b))))) (q (q (q (q (w 0x1b7a000c7cf0001 0x1efc37c46df8f7e 0x1ce3cb80728df3 0x1cfa388c75d0e21) (w 0x1d7402b473f8eba 0xd601a801480af 0x5203fc07f0029 0xa400a475d8fd6)) (q (w 0xce01980148053 0x5201bc0370029 0x1ec00a40398072 0x1f603e801480f7) (w 0x523afc8350029 0x216c00a477b906e 0x1e5642580148f23 0x523cbc83f0029))) (q (q (w 0x20ec00a47a390c6 0x1f3e42180148f7f 0x523efc84f0029 0x21cc00a47e190ce) (w 0x1fae43780148fcb 0x5241ac85f0029 0x214c00a4837908e 0x20fe42b80149077)) (q (w 0x21a00ac86b0029 0x2c04340098012 0x3600680868017 0xfa043c7ef010d) (w 0x11201fc08b0056 0x8402140458042 0x11e01080468087 0x1d723e4c0250f91)))) (q (q (q (w 0x1fb4014475d802e 0xce01080328053 0x1dea3afc7f30ebd 0x1fd4043477b8fea) (w 0x1fbe1b78a90810f 0x1e523c8c8190f21 0x1ff43cb47959012 0x1e8e41087a28f2f)) (q (w 0x1f3a3dfc7f90f7d 0x20343ef47cf9002 0x1f8641287e08fbf 0x1faa3f2c8310fc9) (w 0x207441a47eb905a 0x20de4028836906b 0x20fa41dc8111075 0x20a400a483f902a))) (q (q (w 0x1bfe37f867e802b 0x6e42d8458f8b1e 0x180c121860a9053 0x211e2ee86ac9087) (w 0xadc15a824b0391 0x1752427c0cb1097 0xaea429c039006e 0x17c242bc0250046)) (q (w 0x216e2e785d5082e 0x213e007828f109d 0x6ba42fc0fd05b1 0x57c25f41af851e) (w 0x22fc072890490c7 0xc002829a90cf 0x11e049804690d7 0xad415d828d0391)))))))) (q (q (q (q (q (q (q (w 0x21be2d185cc8127 0x40a439c181020d 0x169c34b488f8302 0x1ec2c048a7893a) (w 0x20c2bc498b80fe 0xa3434b45798afa 0x8c15b457d8b52 0x2042c04993804a)) (q (w 0x25cc5b489109353 0xf420749af91c6 0x2042bf49bb890a 0x270623b8400937b) (w 0x271601c803509b1 0x272623b84730775 0x210e3058843045d 0x17524f5c08508e6))) (q (q (w 0x5dc0cd41eb83d6 0xbb417588b093eb 0x233c17a88b493f7 0x39426449fb93f6) (w 0x283e1aa82b4940f 0x12045a94a1381a2 0x11dc2114a198906 0x15dc0064a1b88da)) (q (w 0x150c4b04a298aea 0x252251bc96b12aa 0x252a523c5470a9a 0x28dc52389570aae) (w 0x1ad43598918946f 0x233417388ce94a7 0xbac17888e494c7 0x2a0634e8a6394c6)))) (q (q (q (w 0x23b24ebc0c313ad 0x12ba546c8ef0a86 0x1b7c38f4a918796 0xeea553c18d152f) (w 0x7ca554c44d08ae 0x1c343814ab98526 0x2b4e35d89608e1b 0x184c4144ad98d6a)) (q (w 0x2ba618d86aa8c27 0x34004800b0f21 0x297c35f4897912e 0x14f429d899915eb) (w 0x244046859095f7 0x2c3e2ee86a69613 0x25e2588c485081d 0x2c4e41888af15f6))) (q (q (w 0x1aaa574c4fb15d1 0x2c8627d8b178612 0x2bea59fc2f10d39 0x222e498880d1116) (w 0xb025abcb9d1219 0xa9c3904b5986ca 0x2d8e0b0853e96b7 0x12ba53eca7d0fa1)) (q (w 0x1da43b04a35946a 0x2d9607c82d88ed3 0x26423b0c09d0ec1 0x135a0e7c1d3039e) (w 0x12642728b7381f2 0x22744308b5296ef 0x2dfe27186a696f7 0x186630c80570f79))))) (q (q (q (q (w 0x2cf23dec60d16cd 0x12ba5c0c0c314aa 0x1aaa5c2c3c90a2a 0x6ec2da4b8789e2) (w 0x2e5e0dd8a108b6b 0x2e9630a84830ced 0x10425cbc33b172d 0x2401b4bad807a)) (q (w 0x5dc1cf4baf801a 0xcfc06282a29767 0x2e1e18d8b86867f 0x30c5dbc8150ff2) (w 0x17415189d31773 0x2eee35f833b06b2 0x1fe43ef80c31661 0xc0c35584f109da))) (q (q (w 0x140038815100a 0x1d1c4e98a5b0006 0x1d1e35f8bbb06b2 0x2eee18d83031169) (w 0x28b25e0c4ed161d 0x20143fc880d0a06 0x2f1e3cd87209787 0xb0412f870d01d9)) (q (w 0xf061e084ae8e1b 0x45e4c0bd076d 0x2743818b490782 0xf0634f87d3149a) (w 0x97612c825d03f9 0x2f3e045808f0405 0x2f560f683fb175d 0x2f5e27783f709b1)))) (q (q (q (w 0x7b426e856b175d 0x2c5a5eac4a117aa 0x29442584b1789e2 0x14bc4cc8b0a94a3) (w 0x25e4457883117b3 0x22be56c86b50d72 0x1b6a5eec3c90819 0xf2c1e28b490176)) (q (w 0x2744c783b7095e 0x23dc31888f28177 0x2f7e35a88fa8db7 0x1312232c4650985) (w 0x3e4099409f813e 0x2144574883897c3 0x64235811497c7 0x202c40140198036))) (q (q (w 0x11ae00587ea8037 0x250a405c00b0f2d 0x1f3a5f2c93f0c62 0x21fc004800d0016) (w 0x124e224849290ff 0x2dca5f3c1d5134d 0x103c4444be98942 0x21325f6c3db17d7)) (q (w 0x2fbe018802b1622 0xac01781bb03fd 0x63437c871e97e3 0x6342418a968e3f) (w 0x6362c6858902ca 0x211a54bc0c50961 0x2b9c5f748478a06 0x1dc25f9c4c90f1e)))))) (q (q (q (q (q (w 0x24450c4bf59446 0x2dde5bb88909433 0x13125facbf50815 0x2fde3c6851507c2) (w 0x131a4cac4e71329 0x21ea5fcc031005a 0x27325fdc21506b2 0x2f3a4e6c19909d6)) (q (w 0x23c33e4bfd8376 0x2ed433b4bff8122 0x15942b08bae9803 0x2fee29c8bfa9807) (w 0x20623d8c1bb0f61 0xa8a40ccbfb0a4a 0x27b60618b4113da 0x2e5a602c0a101a5))) (q (q (w 0x10444444b9785e2 0x28b2603c0910116 0x11dc3db4c0989e6 0x19142e74c0b89b2) (w 0x303e0cc8136981b 0x3046005800d0069 0x872421c6931085 0xb0a609c1e9060e)) (q (w 0x263a60ac2c104b6 0x30662318c1782de 0x306e2d185a50fc1 0x1c2260ec1790201) (w 0x26e460c4c1f861a 0xbf416b4c198062 0xb6c1c481029843 0x13042df81cd05ae)))) (q (q (q (w 0x26ae0db89aa9847 0x226c00580091069 0x309609c891a9137 0xcc209cc1391319) (w 0x2a943e2498d8702 0xcdc13583de8f8b 0x290c34e4c278db2 0x90419c4c298cee)) (q (w 0x55419b4c2b8666 0xea61d48400985b 0x1c72617c4910845 0x1adc4bc4c318186) (w 0xd741af806a9867 0xf941f38990986b 0x131c5de85be9323 0x30e606782b4986f))) (q (q (w 0x274a61dc1bd0b61 0xd5c02ec85700ba 0x1ae44124c3d862a 0x1d4437e8b9c987f) (w 0x215a620c0e50582 0x31164358c4386ae 0x311e34a84e30efd 0xc1ab83470535)) (q (w 0xaa46224c49800a 0x6440434c4b90d6 0x8416e812f04e2 0x3d40974c4d8046) (w 0x313e01180210322 0x2022628c6591085 0x31561488c538d6a 0xa2c6294c579062))))) (q (q (q (q (w 0x316e187885698b3 0x31761e583c51359 0x271c0de81b7018a 0x318635a883098bf) (w 0xdec4358c4b18b5 0x20c462dc6cf06ea 0x31962a0854d18c7 0x1afc329865d0c49)) (q (w 0x18c1c28323010e 0x1b3c365827300c2 0x2de66258b788647 0x15c4633c6bb0f21) (w 0x1c002800318d3 0xb846204c6b9012 0x312c61e805d0f7e 0x15ec1c3880510d6))) (q (q (w 0xd840c18c6b010e 0x316c40e8c6500c2 0x20540018005000e 0x21c32f8c3e80bb) (w 0x174366847b1012 0x2e4c4064c3d98b6 0x15cc29f877f09ee 0x17c03187a3187a)) (q (w 0x316c40e8c650d2a 0x1743668627102a 0x30f60018005000e 0x2de6030806316f1) (w 0x1a4c16486a50ba1 0x1aa42e382dc8593 0x13dc1fe8b790592 0x15cc0c0853f0efe)))) (q (q (q (w 0x195c331864d010e 0x174366847b187a 0x316c34a805f00c6 0x195c366405d800e) (w 0xb043f0836116f3 0x1e4c55286010f62 0x1efc0728b9d0f16 0x1c002800309f6)) (q (w 0x6142c54c3d85c6 0x141c5c2812f0f3a 0x1e5c2428c3d1022 0x17742ef8015101a) (w 0x319401180210bae 0x201414587cf103a 0x316c02e829110e6 0x1c35586a9102a))) (q (q (w 0xcd25c2c003000a 0xe0c366834704da 0x15c42b98519010e 0x30f602f80630a7e) (w 0xd8436686271721 0x3943c986010582 0x1efc1f18b3505ca 0x30f427b84fb101a)) (q (w 0x31943558b850f46 0x316c14587cf103a 0x20140018005000e 0x2e1640a805d0522) (w 0xff42e88b930f45 0xd84366862708f6 0x180416182c1039a 0x1efc0728b9d0f26))))))) (q (q (q (q (q (q (w 0x13dc27d86a5101a 0x319434a86930efe 0x140038c5b103a 0x17414888050006) (w 0x30f65c282e1102a 0x20444ee831b0ff1 0x1f3c4028b85187a 0x319402e828b0522)) (q (w 0x20740018005000e 0x2f1c00a405d902a 0x208425785d7149a 0x140018b6f0792) (w 0x27744024b85800e 0xc14582910f9e 0x1e5a61ec007000a 0xa6c5c083070376))) (q (q (w 0x1efc61e830f0f9e 0x1c00280030636 0x207440882e118ca 0x312e5cf880c8537) (w 0x20dc41083db0591 0xc5ce8b350986 0x1e42164c007000a 0x31ae2948c5b8d66)) (q (w 0xc00280070536 0xa6e40a805d1062 0x31aa636c61b0c05 0x20c40018005000e) (w 0x2e144064c6f80ba 0x204463286a90bc6 0x2d6e5ad8b3498e3 0x140c3df8c3d18a5)))) (q (q (q (w 0x20446328b5b0fbe 0x1c0028003002a 0x17743544b5b903a 0x2d6c4108c4b187b) (w 0x31bc4088c71002a 0xc002800718ca 0x205402e8831103a 0x17614d86ab0536)) (q (w 0x6ec2da86750405 0x1f3c01e8bad05de 0x175c1448797002a 0x2e7441088370bbe) (w 0x1c002800316de 0x2a0c4f2877d1446 0xf24257878315ce 0x80c2ab8c628407))) (q (q (w 0x16543df880d0d52 0x1e44355850109fa 0xc00380050a4a 0x205402e85331022) (w 0x189c36588308537 0xf8c5b785b90aae 0xf24257877d140a 0x1afc15488008b6b)) (q (w 0x16bc03b860d0376 0x1e5c257878313ca 0xf242da88210bbe 0x1c00285250f22) (w 0x17429988110006 0x4c2154c29b102a 0x80c3fc830910e6 0x1a9415485410b32))))) (q (q (q (q (w 0xc14d80230042 0x205402e85331022 0xb1c4f188048407 0x155c41886cf06c2) (w 0x14042ca87bf0592 0x268451182030d4e 0xb841e484af0efa 0x1429287910536)) (q (w 0x204440a8003000e 0x2022101c05d0a66 0x20c419182a98d76 0xc543fc42c98aae) (w 0xc8c1b0886b1882 0xc8e40282e10d9e 0xc8e19186b31061 0xc8c2cac2910551))) (q (q (w 0x270420e42c98592 0x9c01080070b2e 0x1f7c27e8b0f0592 0x14943c8829b0406) (w 0x205400380050006 0xa2c622405d80ba 0xa6e1e48c308407 0x2032164c6cf1061)) (q (w 0x845f04323968e 0x2ee415245978046 0x311c40884c10e92 0x31222dac2e100ba) (w 0x2e8c30686bf0606 0x1e5c0dd85b50f5e 0x17427685e90d56 0x16d60018005000e)))) (q (q (q (w 0x19d63cb8b19168d 0xf240018005000e 0x203402e8c471022 0xc7435549c18b6a) (w 0x1c725dcc4f116b7 0x16bc30686bf0676 0x2ee43df80c314b2 0xc00280071382)) (q (w 0x17462388110792 0x20c238ec5b5101a 0x2f862a089c1960a 0x1e6c20881110b25) (w 0x12d43c18a4d15ce 0x179440e8015090a 0xbbc35587fd09d2 0x2edc061871d05c2))) (q (q (w 0x311c40884c10792 0xc002800700ba 0x1ff2088c5b5101a 0xf2452c83230632) (w 0x204427680c3101a 0x13c43df86a9188e 0x1a9c0038003000a 0x200202ec05d0222)) (q (w 0x20c2088c05d061e 0x444101432398a6 0x17602e88010512 0x1b34088c647187d) (w 0x20241b083651062 0x16d614488050516 0x2e7407282ed0be9 0x840bb812f0f7e)))))) (q (q (q (q (q (w 0xc02e87eb0046 0x150440a8007000a 0x1743a587ea8beb 0x1c7600380050006) (w 0x1b3432a8653010d 0x1c743fc812f0722 0x8400188730bea 0xa2440288570046)) (q (w 0x1b2a1c8c8150b6a 0xa2c40483910222 0x194c1bf80868223 0xe4636786cb0caa) (w 0x19542dac37d0d99 0x15d42bb80870beb 0x2052088c1110722 0x31644184391898a))) (q (q (w 0xa1411041118222 0x1e442a3881c8e97 0x1400185290a66 0x315441b4873800e) (w 0x194c2b480869863 0x30fe36686cf0caa 0x27c2620c17f025d 0x15c429f4c458ace)) (q (w 0x17c03189f1188a 0x60c0be8334988f 0x31560dd8b749897 0x1faa62cc3f71041) (w 0x14001805d0d36 0x943a54c63800e 0x193c2e7474b8042 0x7c415f81d51042)))) (q (q (q (w 0xa441b88805010e 0xd840c888af0f2a 0x1b04349839b0746 0x14001874b0f2e) (w 0x1a0c35f4c65800e 0x20140ea88210b9e 0x1a4c45787950522 0x1400187970d82)) (q (w 0x9d40fe81cd000e 0xcec06187f918ca 0x1e5c0dd82a1054a 0x2a0c3e98aab0e96) (w 0x318c3e889a10fb2 0xc00381110f9e 0x2ea41504c65800a 0x2aac34281bb1753))) (q (q (w 0x17541fd850498df 0x36c2ec864f0266 0xafc0ea82c11042 0xdc440281f1010e) (w 0x66445787950522 0x12b434980230042 0xd843e889a10d82 0x31bc1cd83a302ea)) (q (w 0x318c3e98c650f2e 0x1c08887cf00ba 0x1efa637c0050006 0x1e5c5558c6f13ae) (w 0x4443e78c630fa6 0x275e0028003000e 0x1e5c4eb833b0755 0x1f3c63187d31556))))) (q (q (q (q (w 0x1400180070222 0x8bc14881f48757 0x189c306860504d2 0x1c542dd85af0fc2) (w 0x20343d181cd0792 0xa142f385db042e 0x840128c650756 0x1f4c552869300c2)) (q (w 0x1c63187d913ce 0x1f821d5c0050006 0x16ec11785af17a2 0x7340f283c90e2a) (w 0xa4410b880d0f46 0xa143a585e70bb6 0xbc417387fd106e 0x1f6455289e70756))) (q (q (w 0x840128c630fa6 0x4443e7869300c2 0x14001805d0fd6 0x6641d043ab800e) (w 0x14fc2b980868e2b 0x2c143668c3f0caa 0x1afc6248c4706f6 0x20c4256805f00c6)) (q (w 0xdec43549d78756 0x63c043486b86ea 0x1b3c32a86530d06 0x20c44eb886b0d9a) (w 0x1e420c7c1110756 0x20941d5c5730d6e 0x19543298647010e 0x1c00286cd0d9e)))) (q (q (q (w 0x446088886b0006 0x20ec0888c6b1061 0x140038003031e 0x17434f87ea8223) (w 0x63e00380050006 0x12d24ebc18b0b25 0x30fe1528bd18b5a 0x1e54623c61b014d)) (q (w 0xc35886b50fc2 0x2052632c007000a 0x21c3df85750e3a 0x21ac1be8805061a) (w 0x1b340c18361058e 0x1c00280030d96 0xdfc1d586ce858f 0x194c3238087104a))) (q (q (w 0x319441882c70caa 0x44400380050006 0xeae18688568223 0x2e438ec8010ff2) (w 0x13ac26b4c65817a 0x1b3c362883098df 0x1f6c3d085890a82 0x542428361031e)) (q (w 0x1c00280030222 0x12c46248c6498e3 0x63c3e98a4d057a 0x15042a682c898cb) (w 0x1dfc2708815098a 0x31c43ef8c651076 0x268451182c106c2 0xc34a818f0fa2))))))))) (q (q (q (q (q (q (q (q (w 0xe42638c007000a 0x31ce36789890a82 0xa2c63ac9c70f9d 0x31cc41883650f2a) (w 0x31c440e85331022 0xd8451187d3149a 0xc3e889a10582 0x31c60c78007000a)) (q (w 0x319441d84e50efd 0x39c06e883f0ff2 0x1c002800318e2 0x80c4004c658d2a) (w 0x3194101c2e105ce 0xc02e87eb057a 0x2cba632c007000a 0x8c25f8811017a))) (q (q (w 0xa243e78695004e 0x319441b805d0fd6 0x31c60018007000a 0x31ce0f2837705b9) (w 0x319441b828918e9 0x31d60018007000a 0x13e42fbc5f71019 0x540c28c751076)) (q (w 0x1f3c17987f90222 0x20dc02e87eb0512 0x14003800318ca 0x1e843e98a4d18e2) (w 0x11d436a4c758fb6 0x21c3c888310a42 0x9e42a085430a9a 0xb4440a8217098a)))) (q (q (q (w 0x4bc06d80f905a6 0x1a6c3e88a2318ea 0x1a540118021004a 0x313c4c082f10ffa) (w 0xa243e782f30ff2 0xa44170805d0fd6 0x1c0028c65106e 0x17c03080630006)) (q (w 0x271c40842d18fea 0x1f4c40e8a4d09ea 0xbcc3fc869b05a2 0x1743f582890f9e) (w 0x14632883718e2 0x21a168c003000e 0x15b463342d38cc6 0x319441b82911012))) (q (q (w 0x31840018007000a 0x319441b82911012 0x26060018007000a 0x146328c57106d) (w 0x313262bc003000e 0x36c06f87f90602 0x1b3440a847b098a 0x2c1443585411302)) (q (w 0x319441b828918ae 0xb4435187d11446 0x14001805d0fd6 0x2e2c40a40df800e) (w 0x3a438d899085a3 0x198c26284c30f46 0x15a42b18087102a 0x37c3f987ed002e))))) (q (q (q (q (w 0x150400380050006 0xe7a4c0c47b0c4e 0x6142c64c4d9892 0x95c4c0881d189a) (w 0x1b34313867904ea 0x150415e8111002a 0x26843ec89e7176a 0x1f6c3d087d11446)) (q (w 0x1c0028003031e 0x312416388569303 0xaf44c086c910d6 0x17410187ea858f) (w 0xaf400380050006 0x260662486be8407 0x145e23985170871 0x145a4c0c2bd1301))) (q (q (w 0x8ba28bc00700c6 0x18344c04327864e 0x27d2163c203058e 0xe6c62687fd062e) (w 0x1acc13a8c551032 0xaf43fa805f0cf2 0x260430687d9176a 0x80c0c786b10fc2)) (q (w 0x44400a805d0fd6 0x1e5414587cf06c2 0x1c163883106ca 0x20c436180050006) (w 0x59405d4c4d858e 0x1f3c408858d037a 0x67c1458529103a 0x16c43ca87911032)))) (q (q (q (w 0x1ad435986390c6e 0x313416082bf0d8e 0x1fd43f987ed002e 0x26843e98a4d154a) (w 0x1f8430687db0f42 0x292416388310d62 0x54101818f0fa2 0x1743f585410222)) (q (w 0x1af400380050006 0x31438f40bb9302 0x16341db86d70902 0x14a440e88110b12) (w 0x543f987ed0a4a 0x63c3ed87a10222 0xc02e87eb0406 0x1b143c88007000a))) (q (q (w 0x1f3c1b483670d66 0xc1b287950516 0xd841648007000a 0x1a5463742c78176) (w 0x18e636b87ce8593 0x13e427282d11019 0x20743c8818b0ff2 0x20ec3bf85330a52)) (q (w 0x5434a814b0962 0x1e843e98a4d0222 0xc101818f0fb6 0x1f7a168c007000a) (w 0x150c242883f09c2 0x20743c8858d0b26 0x1a543bf85330a52 0x1f6c3d08111002a)))))) (q (q (q (q (q (w 0x140018203031e 0x30438e4819800e 0xf4406471d818a 0x20fc26e811907ee) (w 0x1efc0ea882101ca 0x215c185830d0f2e 0x204438e82a31002 0x2aac34a82d11032)) (q (w 0x2ec3ed8a9d0fa6 0xb1c16080db057e 0x80c0c787d11342 0x1400380031892) (w 0x12c440842d1857a 0x17de2fb881c8e3b 0x5340a788190e39 0x63c3e98a4d05a2))) (q (q (w 0x13e42fb42d18406 0x5434a877f0a66 0x63c3ed87a10222 0x1c00280030406) (w 0x66427f81308bef 0x1b3a40cc0230042 0x15342c6485790d6 0xf243ef8819103a)) (q (w 0x1e842fb8811159e 0x215c41880db0fb6 0xb0407287f90756 0x63c3e889a1058e) (w 0x312402e87eb0406 0x140038003057a 0x156c36345f78176 0xc5c3fe455b8c6e)))) (q (q (q (w 0x61438f812f03a2 0x1fcc3f680230042 0x156c2fb88198ff2 0x1fe41d588571062) (w 0x44400a80e901ca 0x36c15f80bb1492 0x1f444d082c70582 0xc6248203031e)) (q (w 0xb4415e8005000e 0x121412b867c8757 0x1c3c40e880d0df2 0x3b438682c909de) (w 0x543f987ed0ff2 0x1f645da80df0222 0x1a541d5883f09ae 0x268416382c101b6))) (q (q (w 0xc101818f0fa2 0x37e05d8007000a 0x21cc2dc8c590a1d 0x29243ec89e70d8e) (w 0x20fc26e83db09ae 0x36c05d86950756 0x1f444d082c70582 0xc02e8203031e)) (q (w 0x16422adc007000a 0x2034287848510e6 0x156c318882107ee 0x1e840888015103a) (w 0x20fc26b84dd0fb6 0xb0406d86950756 0x63c3e889a1058e 0x14001805d0406))))) (q (q (q (q (w 0x2f722fbc0bb000e 0x2044406871d021a 0x4242fb853309ce 0x1f6457387d3149a) (w 0x20fc26b84dd07b6 0xb0406d86950756 0x63c3e889a1058e 0x1c00280030406)) (q (w 0x18dc56844e78176 0x12140b680de8bef 0x13bc40e880d0bee 0x5427387f90592) (w 0x1f6c3d08a490222 0x1a541d5883f09ae 0x268416382c101b6 0xc101818f0fa2))) (q (q (w 0x37e05d8007000a 0x20841fb8b111019 0x424087855b0c62 0x5440e85f71032) (w 0x29243ec8ae70222 0x5941ed82d1057e 0x13743ee883101be 0x36c34a83ab107e)) (q (w 0xb1c16087f50176 0x80c0c787d11342 0x43e00380050006 0xb2440883e10f7d) (w 0x20c406f810f0a66 0xeac41f84dd0fba 0x2ec16382c101b6 0x1f4c3e88a4d1342)))) (q (q (q (w 0x1a543fa8203031e 0x2ee00380050006 0x20dc29285950f21 0xc00380050176) (w 0x43e17989ec81bf 0x1c00280bb1861 0x3e41c8416d8006 0x21ac366418f81b6)) (q (w 0x5b60b688308407 0x2ec41b82890406 0x189c00380050006 0x183c30487e0858f) (w 0x9d413c8679045e 0xbfc1ce83a10d7a 0x44400a869300c2 0xb1c3ec8bb50522))) (q (q (w 0x61428b828910d6 0x5b458285410b1a 0x1c00280bb106e 0x318c3ed87a10006) (w 0x25a163c0df103a 0x2e5c1cf42c984ce 0x61416387970592 0x21ac10185410b1a)) (q (w 0x444030816d160a 0x2ec41b82890f9e 0x14001805d0fd6 0x318c3ed87a1000e) (w 0x202202ec0df103a 0x197441283750d72 0x21c23d86cf010e 0x37e18782b68177))))))) (q (q (q (q (q (q (w 0x174011802516d9 0x5b61a383308223 0x2a1c34e420386ea 0xb460ea82eb058f) (w 0xc35c82030f29 0xe4602e8007000a 0x2ec136865f104a 0x8c01280de8177)) (q (w 0xc6c09740df80ba 0xe421d5c0230042 0x208432b88250462 0x1403081d50723) (w 0x16e41f1880c87c3 0x8743d185e909cf 0xf843fe8a7b0632 0x1f3c17282c3039a))) (q (q (w 0x14001802501be 0x3943138021000e 0x1e3c3c989e70c02 0x20541d587bf173a) (w 0x15042bb818102ee 0x1c00280030d9e 0x1b3a06fc37f0102 0x2ec1d5c37f0ad2)) (q (w 0x1bbc01f811487c3 0x7544c8809d016e 0xb0c263854b0806 0x3945ce850d182a) (w 0x1fcc3f680170212 0x1fac260881d05ce 0x268400280070006 0x1f6c54e87d11446)))) (q (q (q (w 0x1fe427c84e6816f 0x1f644f3871b016e 0xc3f582e70d42 0x1dfc1c88007000a) (w 0x2de002862700c2 0x36c0c884b70261 0x150c5ce84c50ff2 0x8405b849b0f22)) (q (w 0x20740b180810046 0xb9c35087d11446 0x1400180df0fd6 0x15cc36740b7800e) (w 0x17c03180b70a7e 0x201405d83e106fe 0x2dc1da883e816f 0x1400180bb06fe))) (q (q (w 0x268416140b7800e 0x265c15440df8fa2 0x1b3c2b9817d0f22 0x1c002800306fe) (w 0x37c35041319002 0x2ec05b813081bf 0x2ee07484c4816f 0x1b2a098c3e70b71)) (q (w 0x31a404342a9816e 0xdd41be837f1012 0x1400180070d9a 0xb0a05bc2a9016e) (w 0x2dc19142a98c02 0x8c0108c0e8723 0x1efc14d880c876b 0x14001850109fa))))) (q (q (q (q (w 0xc6c1da429b800e 0x4cc0c8810687c3 0xc6c5c38137096f 0x139e01180210006) (w 0x1436354854d1709 0x41a28bc4990efd 0xe7409784eb06e6 0x840018199076a)) (q (w 0x156e1c883470046 0x13bc34b85a10bd5 0x12840118021026e 0x1741998179028e) (w 0x1656001805f068e 0x12143ef83f30839 0x61408f859308fe 0x8c404380150b2a))) (q (q (w 0x5e41308285020e 0xccc198821d042e 0xb041618361039a 0x14001802501b6) (w 0x1840138021000e 0x2014173869900ba 0x156c40e8391068e 0x1e843e889a1062e)) (q (w 0xdc40fa45958fb6 0x1d2c57c82170bb6 0x840028025050a 0x11f22fbc391068e) (w 0x1724406809915ae 0x7d421a85e10cb2 0x51c1348231010e 0xafc1b083330662)))) (q (q (q (w 0x9410b8221039a 0x18402f802100c6 0xe441a3880500ba 0xc2fb8015103a) (w 0x107a04cc007000a 0x11fc24287df07ea 0x1964301860d0cfe 0xc10581f50b42)) (q (w 0x9c0108007000a 0x1ef4301447d84ea 0x17842d08659101a 0xf9405f84c48c6f) (w 0x16e427788150a9a 0x1e8c2f58631158a 0x10d423e821d0c6e 0x8c4043814708ba))) (q (q (w 0xe5413c83330662 0x6140c8809904ea 0x1e842ca812f0266 0x2ed44f389a11446) (w 0x943ec87d10fb6 0x17c0118021002e 0x1a6402e87f300c2 0xe441a3880505ce)) (q (w 0x2dc418855b103a 0xc18b85f7002a 0xb9c34e8007000a 0x1b7c3aa4099900a) (w 0x31ac41d447d8682 0x1400386d70ab7 0xc04c87bf0006 0x2dc4188007000a)))))) (q (q (q (q (q (w 0x16561d684c68133 0x16ca2fbc3170769 0xd043ab86fb088e 0x53c3f980170476) (w 0x2aac62a82a50542 0xb9c34e87d3154a 0x2643cb83210376 0x201400380050006)) (q (w 0x7c42ea40178722 0x18de08888008133 0x17943a54017802e 0xf8628083e08dbf) (w 0xb0a377c54d13b9 0x156a37cc1150e26 0x1c00280030dde 0x2044286880c8ab7))) (q (q (w 0x1fe418d84fb0a06 0x943e187cf0ab6 0x1bbe0028003000e 0x30c30683c9166d) (w 0x138c2768811101a 0x1f3c377883f176e 0xc00380250f86 0x1bbe40e80a7000a)) (q (w 0x1e5c0dd8b270549 0x204406186ab0632 0x183400380050006 0x156c40a470d85ca) (w 0x1efc38684bf0932 0x8c40e86ef09ce 0x2dc4188805004e 0x29c01287c30f9e)))) (q (q (q (w 0x140038017105a 0x316a00bc3910006 0x20c400b80278a4a 0x1c0028003016e) (w 0x2de2718516802f 0x1e421c8c5431739 0x1cac0ee44e78a52 0xb4e33082d283bb)) (q (w 0x12ba2adc4850cf9 0x1c363a686ef949a 0x131a387c37b1061 0x14141f18199172a) (w 0x8c01088150a16 0x9c40f9450b901a 0x1c7613781f28e27 0x1cae18080f91511))) (q (q (w 0x142a3a6c4ff0769 0x844e683b509fe 0xbcc31b450b802e 0xc28587bf0eab) (w 0x12b41708007000a 0xadc400450b8d32 0xdec1b783228eff 0x18da3dec0170f27)) (q (w 0x1ef4455879705e2 0x14001850b1042 0xb8400b805d000e 0xb62285c7d11446) (w 0x270231bc01700ba 0x20543f6c5410a9a 0x5c31b80f9031e 0x288c17080170f26))))) (q (q (q (q (w 0x20743aa87f90fa2 0x304a285c69b0a16 0x8401286378bbe 0xa7c2594755802e) (w 0xf2450189930f9e 0xb8402e85e9101a 0xc0028a4d154a 0x2b1438747f3800e)) (q (w 0x1c0028003002a 0x9410e81cd002e 0xdb4262470f8042 0x21c2ba86ce86db) (w 0xb5c0f282d901fe 0x200600b82e100ba 0x20041b6c36d1029 0xb8400b82d901b6))) (q (q (w 0x1fcc354480180ba 0x1fce285882d05c2 0x207440a850d1785 0xbbc3fc83e101f2) (w 0x17416c87f30f2e 0x310c3e78017057a 0x1c170850b105a 0x314a286c0050006)) (q (w 0x201600b87f386de 0x11ec043450d8a1a 0x79436786cd1033 0xb8402e837b05ae) (w 0xb4c3894825802e 0x313c41286cd000a 0xb8402e837b05ae 0x60436742d3802e)))) (q (q (q (w 0x1efc17787fd104a 0x20c41bd82d905a6 0x1f3c00b805d0a1a 0xc00382e11886) (w 0x20043fe42d3800a 0x310c3e787bf05de 0xdec0028003000e 0xdb2286c01705c2)) (q (w 0xb6406d850d01f2 0xb8400b805d06f6 0x20721b6c2d30f16 0x3e440a89ff07c2) (w 0x5c02e82d901b6 0x2014418450d85c2 0x200627885968e27 0x20b400b87f30a19))) (q (q (w 0x20c4169878b0a16 0xdbc3ca450d86da 0x2b140e682d70d6a 0x1d5436f87a3002a) (w 0x14343df82ef0ffa 0xb4c3d9836d1062 0x142c4168c430f9e 0x17400380050006)) (q (w 0x5a169c2e1002e 0x2c8400b436d9002 0x143651680168a17 0x1e3c41889e71845) (w 0x150c5c884c30c62 0x20341f185290f22 0x17440e850d09ee 0x140018007002e)))))))) (q (q (q (q (q (q (w 0x143605b88150a16 0x1b7c3d180151812 0x1efc17787fd0eaa 0xc62187cf0a16) (w 0xb8400b8007000a 0x17de27a85f69003 0x20541f182cf0439 0x13e4272880d0bd6)) (q (w 0x20162db8021004a 0x61440a87ed0b19 0x8c01081370b2e 0x1fe42fb881d002e) (w 0x1f3c17887fd05e6 0x20043f582e11886 0x1c00282d31076 0xb3c10b45978006))) (q (q (w 0x203440a828507c6 0x165c27c84e5100a 0x1f643ed89e70f42 0x1ff401080250d36) (w 0x1f3c17987f905e2 0x20043f582e11886 0x1400182d31076 0x1e4c45542cf800e)) (q (w 0xbc43fe801700ba 0x20043f58c430f9e 0x1400182d31076 0x1e8a169c2e1000e) (w 0x1400182d3059e 0x150c26242cf800e 0x165e27986aa85a7 0x13122fbc9ff1029)))) (q (q (q (w 0x11fc20f47ed8aae 0x310c5d187ce9003 0xb3c35187d3154a 0x201600380050006) (w 0x140038ba90f9d 0x6ec402860d0006 0x140018c430f9e 0x1a8c3e98aab000e)) (q (w 0xdec1914805859e 0x21c2ba86d4904b 0xb6441f862701fe 0x1c3c41883e30b76) (w 0x1e8c00a8ac50e6e 0x7940f4874b039a 0x279c40287fd043a 0xc01286a30fb2))) (q (q (w 0x1740108007000a 0x1c3e40682cf002e 0x1c3e38786a91059 0x1aac35f833b0535) (w 0x20441e485af0c1a 0x310c3e780171812 0x29640038003000a 0x302440883c90186)) (q (w 0x203400b83e10f7e 0xc0038c430f9e 0x16f43df429b800a 0x102c1f1883f06da) (w 0x1f3c3d68a5b0eee 0x1400180071886 0x172c3a3436d8792 0xdb42d7860d0a7e))))) (q (q (q (q (w 0x1b7c3d18015090a 0x1fd402f80630eaa 0x310c3e78017057a 0x20740028003000e) (w 0xf2433a83c9095a 0xc0038c430f9e 0x143400a4063800a 0xc3aa86df0f46)) (q (w 0x40a1b6c007000a 0xc16b82db06f2 0x25a1f0c01700ba 0x5cc0f983a10bae) (w 0xc08182d50102 0x18600b8061000a 0x102e544882505b1 0x142c1b683e100c2))) (q (q (w 0xa6c031883b016e 0x17400380050006 0x1c3c40682cf002e 0x5c02e840a80c7) (w 0x202435a89c0816f 0x223c0bc87ef002e 0xc00b80b70206 0x1c3f684e6816f)) (q (w 0x5a14dc003000a 0x7bc410436d960a 0x15042b8889f010e 0x1fac406836d002e) (w 0x21e00380050006 0x1e421b6c4f50769 0xdec16b82d3010e 0x288c02e829b1062)))) (q (q (q (w 0x205416786a30fa2 0x1400180630fd6 0x207400b8c4f000e 0x102a043c0b706da) (w 0x5c02e808701b6 0x51c3f78322810f 0x3fc26786cf0a52 0x5c02e805f05b2)) (q (w 0x21c3c985170006 0x29342de4087802e 0xb3c35187d3016f 0x8c012877f0792) (w 0x3e43df829b80ba 0x5c02e87bd05b2 0x1400180630fd6 0x20340438811000e))) (q (q (w 0xed61bd898886db 0x943df80c30efd 0x2934259805d0046 0x1fac16786a30fa6) (w 0x1c002800300c6 0x21c408880d0792 0x1fb42928790804b 0x63c2a08b051062)) (q (w 0x940cc812f01b6 0x288c00b80230042 0x1a8c1b688150fa2 0xc03187eb059e) (w 0x2f82012c007000a 0x4cc06d818f13fe 0x2074282829b0ff2 0x20441b68815004a)))))) (q (q (q (q (w 0x1a8c3e88a23010e 0xc40680630fd6 0x8c0108007000a 0x17da010c2cf002e) (w 0x1c4c16c80db01f2 0x207400b805d1062 0x1b3413888188047 0x1741bd8b0505ae)) (q (w 0x1d340114025802e 0x8400b8c4f004a 0x14cc59e88108047 0x143df81110f9e) (w 0x18e52680070006 0x1f4451180230fa6 0xb62043c2cf0d46 0xdec58280250302))) (q (q (w 0x17da012c01700ba 0xde416c80db01fe 0x94418801700ba 0xc8c1a3839c80bb) (w 0x1fcc02f819b004a 0x8c043881d00ba 0x5c35187d11446 0x1760128831059e)) (q (w 0xf843ca80611511 0x1aac27685030d6a 0x5c02e882d0bd2 0x1400180070042) (w 0xe72010c0251062 0x1fbc1a380630f52 0x8c3e9801706de 0xb3c34f87d11446)))) (q (q (w 0xc01086a90fd6 0x20c46298007000a 0x18345d44021804a 0xb7a011c1bb1746) (w 0x2aac011402581fe 0x1e5c34d87d3154a 0xbdc17f87eb0f9e 0x1c00280030606)) (q (w 0xe01082cf002e 0x130a002c3ff09b9 0x5e1f180078a86 0x861e48a59168d) (w 0x40a02ec1bb14b9 0x30c010405f82f2 0x43 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,14647012050793696116740),(1,133),(2,569519521387309359252769357974),(3,1540284404982276166),(4,927837191354343568),(5,927837191689978000),(6,927848737300267152),(10,1080970574069645424),(11,12618036870511374032969),(12,153935386189829),(13,100063678734341),(16,382846104058011673),(17,1603450795893104681),(18,7932955736241568268447),(19,1013416579659087999),(20,106663500726279),(25,106663500726409),(26,873787398286360708),(27,873790147803627652),(28,896322989347455108),(29,116560783286356),(31,145140367032329),(33,92369178460297),(34,109961364504713),(35,13423149193),(43,15089778950057228369924),(44,145),(45,140204444623063),(46,544966344794513428),(47,963855542610223250),(57,14942214005766452543494),(58,1085497815008977040),(59,5704810532),(60,495455339551440964),(61,873787398823231620),(62,873794545850138756),(63,932351786366419076),(68,128656282968136),(73,6936804533563573993620),(74,132503768932484),(75,1080961229026328744),(76,589329282504743889796995547298),(78,14351918195407746891782),(79,1540282755445907475),(83,1933499),(85,9408681751339450286230),(86,136354072559723),(87,128658296758419),(88,2089281327771555914135819929124868),(91,1878047778421514265),(93,1540282755446136863),(95,2089303614319446410256819423412228),(105,810733705035423890),(106,954848893111279762),(107,954862087519248530),(108,954862087519273109),(111,544966344928706582),(112,100617260621977),(117,10256632915856673923090),(118,10256777031044749778962),(128,819742003801809042),(129,963857191877664914),(130,963870386419859607),(131,963870386419851410),(135,544982288182976537),(144,8191322758108935610527),(152,1612349146651091023),(156,15033172059),(182,104466155454634),(198,58488323967010290048089726279456260100),(203,128657088569428),(205,1008894837821505688),(206,1585320401456832533),(210,3449189),(215,124259109609619),(223,10773132750418941878306),(228,94569275629730),(229,98967590576290),(231,17115392637100354808231985657279463428),(238,14647174186978827886626),(239,70124486727690471777525896),(245,8781690634857772081315),(248,819750800968704162),(249,1035923583082487970),(250,1035927981531652258),(257,140200283357354),(260,8670825501939333480621),(266,1058449276995240068),(269,8228103644170304241823),(299,1396146674501820463),(302,10920972421984172711972),(303,1396176911138742319),(315,1369121227842879528),(317,9408924972659376513193),(323,1080987069898670284),(339,2892119),(340,1950089428668301334),(342,1040453574143418569),(344,124258908332215),(354,3023129),(355,544996034964029478),(356,1080995314088116392),(357,9150512897751291920504),(358,128657222451259),(360,544996034964021289),(361,1540284404982276118),(403,6973675499864565571746),(406,8781690634858913194150),(407,12987079847173117632585),(415,11363577187812761837597),(418,136902688047273),(454,1085497268139319472),(456,12618009845614806229017),(468,1035945575865442501),(469,17114603679),(470,3088727),(474,140202833797303),(475,66526158192660),(476,140202162446495),(480,11053554020163295020783789603717998995456904970244),(486,11953868503918762827842),(489,116561655931074),(490,112163609419970),(491,116561924366530),(492,116561924391109),(494,1085495068512084144),(495,1067481766225600674),(500,12027664488512367419458),(501,12027736546106405347394),(510,963883583378350274),(511,1035941177416278210),(512,1035945575865442498),(515,195720653922372),(516,65289410679062857581273236),(533,195720653414436),(549,14228742341),(562,1540292101764997199),(565,614080526323379183558149144696),(574,22971841336687916407193604),(585,1008921229322182856),(586,819753549076562071),(587,14228693186),(597,981902380739748003),(603,4381530368342877996609697995702408),(621,12987016787982039982112),(623,11437526291493953937430),(650,3449173),(682,1540287703517159503),(685,13577312605487772540976),(700,1144037465621479638),(702,129206710608035),(711,34156139337734041719144480),(714,207263780880406),(715,136904298897592),(718,846777896827855001),(725,128658297348243),(730,17114710191),(736,1071986469458731210),(737,22079512644),(762,17114734767),(766,4169428084752130941001),(768,3547447),(777,195720250761257),(780,277331515939561721611654660100),(791,13209017296739560644646),(793,279808000370303285935342747654),(795,9187518980837935972488),(796,58639543808839462515548185),(798,17114710199),(825,1085498367919366320),(838,16175161532),(855,1121514518205628585),(873,140203907596463),(875,66526158168089),(876,855787295844245658),(877,8855473082259450224692),(878,842272648067317908),(880,15089787958356128956422),(881,140203705983159),(882,21103462062049277020071906463400984582),(883,1071985917487964323),(884,1540205),(885,3547433),(886,524942193923226595085950009476),(887,27985092676),(888,3252489),(889,1612350796187099206),(890,206716306530329),(891,14610163604140780027908),(892,16926990787603447708549128),(893,14942204997467551956996),(894,3514711),(895,1589832798117167152),(896,74962256302719313584382120),(897,14610172612439680614406),(898,3547417),(899,3416411),(900,102816686710948),(902,20871553092),(904,3350807),(906,1013414382112473241),(907,1071985919434211494),(908,3219749),(909,1612349146650828835),(910,1035932928931324066),(911,193132549993065123368197554182),(912,1585329197751713865),(913,3219787),(914,3252517),(915,1585389671965007945),(916,16712081577),(917,118210050842777),(920,3449129),(921,7010609525906390458528),(927,3350833),(928,71335294326897291684176051),(929,65289632134584929007206536),(930,1540282755446349903),(932,3547445),(935,46734143561769),(937,927846537807249552),(941,1532013),(942,106663500726277),(943,106663500726289),(944,11990734953972924284934),(945,1540278906014588953),(946,3252549),(948,2679109),(950,981894675970039877),(954,12986944728737325310021),(955,3514697),(957,106663500726417),(960,12988048112296238112800),(962,128657491050555),(964,65289410679062857581273238),(966,3449175),(968,981891382267494490),(970,873800593164091450),(971,873790697559441448),(972,119860996030548),(976,3514721),(977,1035934577795940454),(979,8523251548799699968169),(980,123156108107928),(981,140203907539151),(984,1603343596931948585),(986,1076469725167599760),(987,1035941177416278213),(991,873787398353469464),(993,136901748498596),(994,3023205),(996,12080996517),(997,1040435979809480854),(999,873797294629208116),(1002,136902687924377),(1003,13208377722364716834889),(1006,140202632339600),(1007,900826588974825544),(1008,1053948976305422442),(1009,70730351788226115544768659),(1010,1144020968852832382),(1013,1116999371088609400),(1014,1540300897656692758),(1015,12550856858),(1016,119858982117430),(1021,1085470876437389472),(1024,8560194582591139020881),(1029,510089935508051612032952303656),(1033,1612349146651091017),(1037,193137688850243785514731831302),(1044,195720317870121),(1049,140203907309743),(1050,1008912980031717472),(1051,873798394140835894),(1053,954869784503271508),(1055,963876983758012502),(1057,71939757146614470708412578),(1059,1121523314298650777),(1061,6789217068525479542932),(1063,959367887847751827),(1065,71939609680752668994322564),(1069,614090803816416128959495078054),(1071,7932955736791659724947),(1073,972894631594852509),(1075,8043600154838470156311),(1079,1071984270166769859),(1085,123706602029188),(1087,927840490963058740),(1091,117109532262532),(1093,117111410999368),(1097,1044962120432017571),(1099,981897980142665818),(1101,8265069193209423577184),(1105,131957302050973),(1107,129206912049330),(1109,8523251547150365376681),(1111,2080827),(1217,8560329690579088072873),(1218,7969961829224420925593),(1219,8560329705973257412771),(1220,140202833797310),(1221,628941248031083332740756684932),(1222,9408686257138436554922),(1223,14462598659850004201478),(1224,17115575191167699038926681480905146372),(1226,8523409194030192017609),(1227,104466155479194),(1228,1067482314773233796),(1229,101167217918116),(1230,66527366266918),(1231,2809977),(1232,3383607),(1233,3088695),(1234,1697891148137685030),(1235,544969643530838054),(1236,9371954918370892693679),(1237,1541626553982344917482255098626052),(1238,1541626551262151142884897198227460),(1239,108208232837426736717086790),(1240,1062978719374139562),(1241,14351864145614343290884),(1242,1612350796187099174),(1243,188181697009966716149051817988),(1244,14499483139698522718212),(1245,99136086609449551411879961),(1246,9371954918371161129135),(1247,2810197),(1249,119857371898002),(1250,65289927305004255789858948),(1251,186922681409555),(1252,8338932739496235008195),(1253,129208120131762),(1255,8744815140767158894724),(1256,22818234453),(1257,120408067145860),(1258,9777125665127778091014),(1259,1585320400517308441),(1260,7969930299079226622021),(1261,131407411642539),(1262,3468379745757912539161),(1263,11437445230550160171049),(1264,22817710153),(1265,11437373172956122243097),(1266,3481957),(1267,3481959),(1268,2941239),(1269,71939757254721204609564834),(1271,3088741),(1272,140203907596495),(1273,127007687327907),(1274,1008928922883293336),(1275,66526762426390),(1276,7010609527555657932954),(1277,819747501359702073),(1278,1396220891603853350),(1279,1540300898059345942),(1280,1121518367436087446),(1281,195718774595620),(1282,3383655),(1283,12617996332615760011289),(1284,846779546632380576),(1285,1933493),(1286,1121496924677259414),(1287,828761849185149076),(1288,544968544019193892),(1289,959367887847833757),(1290,968391031363518614),(1291,119860995547220),(1292,2292152470062705267505270049783812),(1293,8560293671679284551816),(1294,8560329705974398525606),(1295,16712007861),(1296,1612476689999913039),(1297,3383639),(1298,19932323896),(1299,130304880017568),(1300,9408843898519362584720),(1301,1040449725718405270),(1302,16711876791),(1303,7464382347161512546255984665657381),(1304,8080529691030267969683),(1305,20871847992),(1306,23690125380),(1307,1144037465285902431),(1308,3088681),(1309,3088713),(1310,25300598820),(1311,9408825884121859932310),(1312,136905372786872),(1313,3088753),(1314,23958855736),(1315,981902375034560607),(1316,3383679),(1317,2924853),(1318,3416405),(1319,2793801),(1320,382838957433856020),(1321,14631256191),(1322,1535758262815981588),(1323,2924885),(1325,3514709),(1327,112162870788228),(1328,124259512541362),(1329,819754099503210553),(1330,66526158291000),(1331,9187564043772244574344),(1332,1121523864993988761),(1333,4464364289959383040008),(1334,140200014946454),(1335,11474127037969012654088),(1336,22817710085),(1337,136903627808952),(1338,128657088274516),(1339,140203907670206),(1340,16712007849),(1341,16711999657),(1342,207264250781766),(1343,229253879201812),(1344,1693453527530406009),(1345,3481897),(1346,1121500773102297238),(1348,102816686727318),(1349,1085471976150343840),(1350,8043744285420178628660),(1351,8191327264458147438787),(1352,22817710157),(1353,136904768397465),(1354,136903694655641),(1355,186922681409565),(1356,136905372664009),(1357,3448953),(1358,3514649),(1359,3088665),(1360,4464364285010708168712),(1361,1085497812794343556),(1362,3416421),(1363,188180185373013794954013704196),(1364,1017928978265587907),(1365,3416373),(1366,855787295844245674),(1367,16711876789),(1368,136903694672053),(1369,196825936937063),(1370,7969961829224622350486),(1371,2891897),(1372,8486326531056171548839),(1373,210562987048992),(1374,8781695141208057897161),(1375,140203236507855),(1376,140203236450511),(1377,8781695141208057634985),(1378,1612358493171146790),(1379,8670825501939333480611),(1380,1612358493171146822),(1381,1085495067505434800),(1382,2916357),(1383,8120868932),(1385,139652607492155),(1386,1585389670891126816),(1388,17047437371),(1389,66526158192645),(1390,1396207697866981431),(1391,1585320401255981088),(1392,8523224525002509672598),(1393,3473529),(1394,544975691784421384),(1395,3481929),(1396,16711852185),(1397,2793593),(1398,66526158290964),(1399,6789226075724801400982),(1400,70124486754715368412176520),(1401,8560118007651766665352),(1402,129756063465604),(1403,66526158331940),(1404,1085471976418902185),(1405,129206911631492),(1406,8781695141208057831625),(1407,101167217918100),(1408,8302034746649273958553),(1409,8302007703607811686536),(1410,17114579127),(1411,9408924972659309617328),(1412,193520556818449),(1413,129757070098564),(1414,132505849168004),(1415,136904701575369),(1417,139652271947882),(1418,1067476818288836740),(1419,136903627563161),(1420,23958560836),(1421,855784546461098150),(1422,70126220762173494508462216),(1423,8560329682332281020552),(1425,1085484620802293892),(1426,132505446514820),(1428,7822104082230603603991),(1429,7248453705),(1430,17114579131),(1431,8120868884),(1432,186922681573396),(1433,3449191),(1434,1540287703718486089),(1436,195720318197833),(1437,81921737138232),(1438,186922681409561),(1439,206716306628649),(1440,206716306628633),(1441,855787295844130979),(1442,8560311681679344820360),(1443,1603328201487458345),(1444,14315015698961427202052),(1445,855787295642877985),(1446,60755311598650549368701076),(1447,1603343596932210761),(1448,17114316911),(1449,1582216129875072045039775274549252),(1450,232759024658444849163868217369),(1451,103372012833922886163685401),(1452,11437553315291949621270),(1453,136903694557337),(1454,195720318197837),(1455,195720251088973),(1456,1053958868621434964),(1457,1008926177527169213),(1458,7932955736791659724953),(1459,13577312604388260913200),(1460,1612345296145539113),(1461,13577312605488510935113),(1462,99517749035156),(1463,463922444504834121),(1464,1612349146650828841),(1465,8191327264458147291289),(1466,66527701696548),(1467,8191313736063253135377),(1468,140203505017022),(1469,4665206772184756009858194104090628),(1470,8121057316),(1471,136904768676053),(1472,382836758209134617),(1473,136904768397481),(1475,16711868569),(1476,1585320401255981136),(1477,12987016787981838770249),(1478,32644797438128138798669865),(1479,11363577186163292930073),(1480,495452590168531014),(1481,495452590168531017),(1484,27985092681),(1485,23892697156),(1486,1540282755446136857),(1487,508960090515742793),(1488,136903627546777),(1489,195720317935657),(1490,1657386792662081613),(1491,66527836299334),(1493,8120868937),(1494,12101424440460393652249),(1495,62266099929281262238433412),(1496,999917878962200774),(1497,1004407183126167711),(1498,3481969),(1500,136903627448473),(1501,136901613240344),(1502,2941271),(1503,140203907670238),(1504,136904701567177),(1506,7010609521507941220505),(1507,1873559573903425609),(1508,544982287914541075),(1509,102766664489433625011486805),(1510,12101573072443377524806),(1511,1333096278779002897),(1512,1531283802394238996),(1513,140203505017054),(1514,38385900758362177215100286465173749892),(1515,8523364151435908554902),(1516,129207314284676),(1517,544982289525317702),(1518,1477227411921223688),(1519,139650056806452),(1521,136894834999303),(1522,8855473099851636269140),(1523,4464575970687949660201),(1524,8191340775807120760985),(1525,12101964876264102830088),(1526,12101964941685715771400),(1527,1477290636524396551),(1528,1333096279584350215),(1529,495210171447647959731914588167),(1530,1544778657552711748),(1531,15532581896262875619353),(1532,22951944199),(1533,129207716937860),(1534,1333096279584350225),(1535,202317723713553),(1536,1914091971422290000),(1537,557140423225748309131459166340),(1538,810733705035440277),(1539,180333329285137),(1541,569519823655680271254642270358),(1542,8892389116999288766630),(1544,62266099888742817472839812),(1546,1396146674501804054),(1547,118478235554923072574324742),(1548,1927017100693637863179502787624964),(1549,1053969321632612458),(1550,819740354534367378),(1551,102816485245081),(1552,9187334333254019203238),(1554,15033172026),(1555,586854307718535750471763902618),(1556,4464621033075992297528),(1557,855786745484386458),(1558,846779546229620893),(1559,72846340934460285912662152),(1561,139653681234011),(1562,918838239980290180),(1563,463918595072901142),(1564,7859159753297432559769),(1565,195720317935661),(1566,136904701452472),(1567,102770058352531977319915540),(1568,57732997009081030029770888),(1570,140203907621071),(1571,16175161531),(1573,1004406083547381919),(1576,581901641568073349944506171554),(1578,544994932298260521),(1582,1724175665335251888982071854546948),(1583,6896229735904172368657696923107332),(1587,981891382267494459),(1590,1085498367852429514),(1593,828762948495548566)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2173218 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0xb72030c4fd161d 0x21e1bd806385fe 0x44617f836f0f4d 0x63e0dc81b31359) (w 0x5a4089429b8b62 0x16ea167c0e3098a 0x26e212ec1d304ba 0x73c4c781fd046e)) (q (w 0x131c23184c4839f 0xa6c12e81ce846f 0xf144d541cf831e 0x15342c4425d8796) (w 0xc8e35887e08537 0x2fea1b6c6b50f29 0xc4c0e443e18006 0x1e52205c2b50572))) (q (q (w 0x102c14584638d76 0x187c4e9815f0f22 0xc3bd899906be 0x187c4e98c668967) (w 0x139e00187950ef6 0x189c31888530f45 0x139e14584e689eb 0x12bc20f83c90fbd)) (q (w 0xad415c81c90426 0x57c41d83d7050e 0x1f4c526853d10f6 0x186c01c803300fe) (w 0x26641af861d0c3e 0x1a8c00184e70ef6 0xd7c0af82b505c2 0x12cc3f5877b1332)))) (q (q (q (w 0x1752109c00309ce 0xc8a259c5a10cae 0x118460b44e78426 0x142e1738a108a0b) (w 0x84c286c6b70fc1 0x16f60ad819a8a2f 0xd5c28bc5170d7d 0xc3bd8b0d0f22)) (q (w 0x1f942cc86ce8b97 0x1dec10a819b0646 0x56c001835700f6 0xd5c1cd839f061a) (w 0x14bc28b87908bef 0x1ae43ca451786ae 0x1afc27387e506ea 0x145c10a87e10bee))) (q (q (w 0x139e00183570ef6 0x92428bc45b0c49 0x172c1ab86bf0426 0xc27a44e789ce) (w 0x12f425d841c89eb 0xc9a25dc15f0a7e 0xc57a42418482 0x1e42193c77b0a76)) (q (w 0x14a429e82150a1a 0xc193877b0d7a 0x143660087d8864f 0xcd22e5cc5f0961) (w 0x273a2fbc16102aa 0xc4cc46758006 0x1ae001806a8dbf 0x2c32387c00313a5))))) (q (q (q (q (w 0xc52f47138006 0x1d1e0018b248e6f 0x2c523a5c0031545 0xc591474d8006) (w 0x1bb600186ec8eab 0x221a3bdc00310f5 0xc04a477f8006 0x1e4e0018852812b)) (q (w 0x271201cc0030071 0xc01b47a78006 0x1fe001807e806f 0x1ea01ac0030069) (w 0xc4c5407b8006 0x1f6001807c8f7b 0x2eba3f9c00317a9 0xc58547f58006))) (q (q (w 0x1ff60018bd88ff3 0x852402c00315f5 0xc60842158006 0x20360018c029013) (w 0x130a001c0031869 0x243df4811874e 0x205643b800b001a 0x206634e89ef080d)) (q (w 0x20da40ec2850d1d 0x220c0058009001a 0x209633185b49043 0x15dc416c37f0d9d) (w 0x214e0f385ce9063 0x1d2c42bc34f0d7d 0x51a435c5390ef6 0x584035415182a2)))) (q (q (q (w 0x2cf4472487388b6 0x20da43bc30f1776 0x1f0243dc2970532 0xd2c03546e18dc2) (w 0x8b4304434b8692 0x220e00880d48f83 0xb621e9c15f07a6 0x2ab2443c2db0e3a)) (q (w 0xc1c354488f869a 0x26061ad86de913f 0x10924c5c2850d11 0x225a1d4c4230752) (w 0x29f434f49938d66 0x4d405081069333 0x2d0c0f849ab826e 0x2706552878a935b))) (q (q (w 0xf2433b87c50b5d 0xbfc16c47c5890a 0x50c19b49c58d26 0x273e51e869a939b) (w 0x274e15b80a10dd9 0x17c24f6c60f16f9 0x27be2ea85cd041a 0x28f623084670ced)) (q (w 0x22aa232c46708c9 0x2ae416e446785fe 0xec41ff4a5985b2 0x87c0d081ca94bb) (w 0x185c5a44a5f8442 0x2a1e1448c2094fb 0x2c3a551c1bb139d 0x29bc1614aad89ee)))))) (q (q (q (q (q (w 0x2ae60d88b7c94df 0x2c6a223c44708f9 0x1b843214ad186f6 0x1b860cf85b08c87) (w 0x1cfe3b3873f04ed 0x10223b3c3750d99 0x2b5e18884f9019e 0xeb634d83ad05a5)) (q (w 0xb5a57ac00f01ad 0x128451f4afb83c2 0x2c2e05a82ba947f 0x722559cab30839) (w 0x172c2d84b0d8346 0xaa615487ba9623 0xada0d4c1a903e1 0xa8a58ac0cf0622))) (q (q (w 0x221a590c0c305ca 0xa2437689d3001e 0x3e417d82da93a7 0xd9415f4b238512) (w 0x1fd600587f486cb 0x1e4a3a9c0590ea5 0x164004800d0016 0x17e054805e964b)) (q (w 0x1e8a57ecafd1649 0x1640058009001a 0x2cde2d08c1a964f 0x9025c2c0a91839) (w 0x11c452e42418356 0x2636148898c94bb 0x1f025cac2ff18e5 0x16940f547c18b52)))) (q (q (q (w 0x1416048850483d7 0x2dea4f5c47b13d5 0x23438f481f903e 0x2d561728b548e3f) (w 0x26425bdc2f118a9 0x7412e49918062 0x7600e818e84bb 0x217a0c6cb090319)) (q (w 0x1643fa418f852a 0x87a42fc2710feb 0x1041104b978082 0x2ebe0dd8b809753) (w 0xf5a5dbc17f0f69 0x2eee210842308a2 0x9cc3324bc38802 0x12145fa8b3497ab))) (q (q (w 0x1b325ecc3e30792 0x19743654be18cbe 0x2f825fdc57517eb 0x11241434c01870e) (w 0x244044c0388d2 0x2a40a2480980b2 0x14840aa81449813 0x30460dd88d0981f)) (q (w 0x1d4a609c44d0875 0xf2403c4c1788ee 0x306e0f1821c80f3 0x124a58dc1e51635) (w 0x3ec03d446988d2 0x124e35888f481f7 0x21fa60ec2830745 0x1a3a610c37f06fa))))) (q (q (q (q (w 0x1042844c238bce 0x30d60cc859e9863 0x310e0ea81d9037d 0x23d2624c6b911e9) (w 0xbb44724c4d8d6e 0x2e5e2f38b96989f 0x23ea629c6b311f5 0x5e46044c558d62)) (q (w 0x315e07e82de9813 0x10e250ec5e11439 0x132262cc4710762 0x2ef61f187d7177a) (w 0x1ee437e854d1669 0x1ff602c87fc98b7 0xd3410a815f0569 0xc10a4c5f80b2))) (q (q (w 0x318602c852d0a5e 0x7405c830d117d 0x318e35d8859112a 0x12c4631830b11ad) (w 0xf141e582bb149a 0x1a6c56781b10fa6 0x1da631c6bb16fa 0x1aa40d885e90eda)) (q (w 0x257c18782bb0126 0x52430f860d18c6 0x14f449d86bf02be 0x16435d8c61042a) (w 0x16a4135822e80ef 0x1da3b6c6030c0e 0x343ca407786ae 0x318e02c800b0012)))) (q (q (q (w 0x23f449182d111a1 0x319617d83150622 0x1b3c2be85770955 0x180c136822e98cf) (w 0x2e40584c698c12 0x29344f384b10b76 0xf9c5ce878b0f1e 0x7ca635cb9107ca)) (q (w 0xb7c15c82b5040e 0x2d3404941f38512 0x23f463588b718ca 0x1b3c0c081f3040f) (w 0x24740b18807110a 0xe240bf820683e7 0x201c442854303e6 0x245a0f9c91d02c6))) (q (q (w 0x2cac48981f31062 0x189c32e865718c6 0x57c30f86bd0c1a 0x294c492891902b6) (w 0x245429c891b18c2 0x1dc50586df0a7a 0x2ae449141f380b2 0x11cc421840b0572)) (q (w 0x1b34365818318c6 0x187c35e860d03e6 0x3184529892502be 0x16403b8a0b0dbe) (w 0x81e32f85b483e7 0x3184529892503e6 0x75447e41f380ee 0x281463383890b76))))))) (q (q (q (q (q (q (w 0x195c3d28c63123a 0x182c2d886270cbe 0x70c5fd88d10872 0xae425581b10346) (w 0x4c2d4828d0afa 0x1af422d860d03e6 0x282c36f853d02be 0x1dc6308a53124a)) (q (w 0x278c464407780b2 0x2684350890f12a6 0x7ce4f287d90f4a 0x164004800d0425) (w 0x2fec0f985b08427 0xd8430683850426 0x257c359897e83e7 0xbe418881f316ea))) (q (q (w 0x8b40d881c90816 0xcdc15c82e104d6 0x1dc1458c5f0db2 0x1b7c30f815502be) (w 0x3184505860d0d7a 0x14d4035407780b2 0x7c20f9c0590a62 0x60c10d421384e2)) (q (w 0x12ae05081008437 0x148451f81551811 0x173a298c4750942 0x16416d85d1176e) (w 0x164006880a8a6b 0x1641a7870e8b6b 0x137427781009017 0x1b7c302484389aa)))) (q (q (q (w 0xc340494a3f80b2 0x93415d4ab9819a 0x1641a54b75849e 0x1bcc4f482c08697) (w 0x1dfe02c877e8de7 0x27a6366885f05bd 0x1642b885730595 0x164006846a8597)) (q (w 0x2ede12682b888d7 0x317e02c80030d7e 0xd2632c24b0395 0x127424f82b70386) (w 0x139425f4c678d2a 0x149c0354c6b8932 0x181a293c0590a56 0xe42e9452b8c36))) (q (q (w 0x1fd4004800d0016 0xfd42e94c6f80b2 0x16c411d82a098e3 0x5ec4e14c73837a) (w 0x19d24e1c3370662 0x16436f467580b2 0x1ae02c806a8dbf 0x1123dac0590f69)) (q (w 0x164021404580b2 0x1c3e02c870e8087 0x1cda389c0590e25 0x1643ee473780b2) (w 0x1d1e02c87468fbb 0x1d323a5c0590e95 0x1643aa474d80b2 0x1d602c80748eab))))) (q (q (q (q (w 0x28a23bdc0590ef5 0x1640064a2980b2 0x2602c8008801b 0x1fca005c0590015) (w 0x1643fc47f380b2 0x201602c88048ff3 0x203210ac0590429 0x164001480d80b2)) (q (w 0xf8602c83e08007 0x21ca435c05910d5 0x1644c0487380b2 0x260662a88f480b3) (w 0x253a62ac36f05ad 0x126c4a4822d0d6e 0x126424f849d107e 0x31d434a820298eb))) (q (q (w 0x31d61a7877e8407 0x1acc4aa4c778eaa 0x126424d89490406 0xd441a7806a8407) (w 0xcdc0bd814698f3 0x31f633186cc98f7 0x1a540e2835d0571 0x80c35d891698ff)) (q (w 0x80e24c849b1292 0xa5b5c60d16d5 0x183c4a74c818c42 0x145e12685169907) (w 0x28d61e48a351711 0x1afc642c53b0005 0x2a6627b8a98990f 0x1d563aa8c81190d)))) (q (q (q (w 0x320635c86b71231 0x17a427b83070d59 0x8261a782089913 0x17ba645c4e31761) (w 0x2a4e5498a950a06 0x1d2a646c1e905b5 0xad2647c2b5019a 0x1af46474c91819a)) (q (w 0x16562ca869a991f 0x8ba649c3011511 0x6b63038603035a 0xe7413f815b00d5) (w 0x8c264ac3190736 0x98414b80970c36 0x1ac0aa85f70666 0x51a64bc45b0492))) (q (q (w 0x1ea40b882990a4a 0x1ac12183350662 0xe7c1cd815b0636 0x1a8264bc45b192e) (w 0xa343f24c9985ce 0x2ed433f4c9b851e 0x19843318808993b 0x32862f085d2993f)) (q (w 0x452651c245012d 0xf454fc6a3153e 0x1940e44ca585ea 0xd2376c6ed01aa) (w 0x352653c5a50b46 0xbe46464ca982be 0x2c41f4cab8512 0xcb2656c00d0012)))))) (q (q (q (q (q (w 0x7b42d2800b0cc2 0xfec0048038995f 0xbe44554cb187f2 0x10dc6344cb38512) (w 0x1c9639286f698d3 0x32d632d86591011 0xb6a65bc0b90039 0xa2417b83771012)) (q (w 0x1f9265cc3790ea6 0x1a2a65dc009001a 0x3f46534cbd84ca 0x33061fc85d4997f) (w 0x330e07f837905bd 0xd2012c3890049 0x315c64f8ca71982 0xe2012c02505be))) (q (q (w 0x19846384c9f87f2 0xfc44c14c718bc2 0x79416e4cc58bc2 0x12fc43180d2998f) (w 0x218e32a86cc81a7 0x3e4664c30105b9 0x1f4c55287b09997 0x1f841788ccd8d46)) (q (w 0x32bc43f85b5002a 0x198c32686571452 0x18f458285750aee 0x241c389e89453) (w 0x15dc51480fd052a 0x315a514cb050aea 0x315e14a800903de 0xb7c01284d303d5)))) (q (q (q (w 0x327c2ea402583de 0x7bc01286930526 0x962bb857518ae 0x315e2d285a3106d) (w 0x7c2657c44b083d 0xfdc6504ccf84de 0x31ae0678c6a9943 0x2c02668c1c70575)) (q (w 0x115c0014b018922 0x306e0e18c1a99a7 0x324603580031921 0xf3c20f84490775) (w 0x326e64d82b899ab 0x1afa36ec28b0db9 0x66a66bc35d0c46 0x5041cd839f0602))) (q (q (w 0x14bc29287ef06de 0x87a66cc70f06b2 0xe8266dc2850bb6 0x337e13c8cdd86ee) (w 0xafa65dc00b1975 0x2cdc3d14ce18162 0x13d627a86310c56 0x251a3d1c7b111a5)) (q (w 0xc4406a4ce3832e 0x25fa672c2b30572 0x2dec47b4ce78d62 0x25b2674c8df12f6) (w 0x15344b34ceb8d62 0x25da676c97d12a2 0xc3461c4cef8d62 0x33ce0dd88dc99e3))))) (q (q (q (q (w 0x104e20c841309a9 0xc67ac2f70565 0x4d40ab80d699ef 0x9ac3024cf98266) (w 0x1ac44ba4cfb84e6 0x2ef60728bbc99fb 0x33fe4bc840712f9 0x340649286b912f1)) (q (w 0x1ad4681c6b1123d 0x1fa680cd011a0b 0x2bfa683c4a70952 0x7544da4d098512) (w 0x2662ef80989a17 0x343648882e711f5 0xada687cc1111cd 0x2e7445b4d118512))) (q (q (w 0x643fb4d13922e 0x1fde35a89168033 0x248c68ac6b512fd 0x34663338b249a2f) (w 0x137426a84f11709 0x25fc686869c9a37 0x347e35a8cba9a3b 0xd2c15c4d2198c6)) (q (w 0x5540bd81448697 0x1a6c25789449a47 0x1eb44f28a5b0fb2 0x296e69185208f5b) (w 0x32f21c5c0850715 0xc15a4cbd84e6 0x349e17d8d109a4b 0x22da67bc28919ed)))) (q (q (q (w 0xe2a694c91701ca 0x58415c438b8106 0xbec06a4d2b82be 0x251a696c2b90566) (w 0x1e9a697c9150d6a 0x2a698c28d051e 0x10dc52d4d338ad6 0xbac5f34a5b8022)) (q (w 0x296e2538a5a97cf 0xacc15d828f01a9 0x34de0bf88089a6b 0x125a1a5c28b0695) (w 0xa5c3d34d398a52 0x182269dc6970532 0x101c4bd4d3d8452 0x34fe3d68acf12ee))) (q (q (w 0x34fc4a184071281 0x18ec4ba47ad8f5a 0x18ac4b6463b92de 0x12da31dc63b0c62) (w 0x248a25bc137109e 0x89c304484f8d6a 0xa344f94d3f8b52 0x350e0e382b29a83)) (q (w 0x24726a2c3170265 0x1ad44904d478d6a 0xb9c17988b49a93 0x353635c89769a97) (w 0xd26a7c6b11215 0x344c47e4d518142 0x24445ce88ca9a27 0x2c940f587929aa7)))))))) (q (q (q (q (q (q (q (w 0x1e4e6a6892283d7 0x2262392c725037d 0x30c5764b099612 0x355e10583989aab) (w 0x35664a78b9d1189 0x25364a68b9d1185 0x356e14482f90565 0x357648d854d122d)) (q (w 0xffa6afca3b1759 0x202416e43ff88ee 0x1ad448d4d618fea 0xc044fa8b049ac7) (w 0xacc18a80d49acb 0x2ef448f4d678572 0x248448b88b711fa 0x23925dec913123a))) (q (q (w 0xb5a6b4c8cd16e2 0x2144d44d6b83de 0x35b605a8aec9353 0x4ae15c812b0565) (w 0x35be145834319e1 0x3462407cadb101d 0x2b6e03e807f00f6 0x1fac3e78aa30f2d)) (q (w 0x1f3e3d888ce8f2f 0x1fae23b847b0ba9 0x2a8e34d8a4316cd 0x2b1a5b3c2990d2d) (w 0x6ec4694ac7852e 0x9b42ea4d7191d6 0x18ac3e24d7384d2 0x9f41cf4d758c1e)))) (q (q (q (w 0xcc4130839a9aef 0x35ee23d86669af3 0x35f62b5856f0019 0x27e2696c2891a59) (w 0x31e419a49f9869e 0xf662ee83d89aff 0x360646981d51201 0x8c242bc8570e1d)) (q (w 0x1b6636c833704d6 0x33226bbc3711aed 0x20240024cc986de 0x297426e4005801a) (w 0x21ee148887a9b07 0x3242235c00908d5 0xa644e64c91861a 0xcac2188520939b))) (q (q (w 0x361e2b889f09b0b 0x362646882eb11f9 0x362e17882f51165 0x363647582e71201) (w 0x23fe47482e711fd 0x363e26e841709ad 0xd26c8c0cd0575 0x36444fd4d9381e2)) (q (w 0x1ad448a4d9185c2 0x365e65c82d89b2b 0x2c32580c1991601 0x2e6c3fc4b0d847e) (w 0xbc2df4b9b877a 0x8a40354d998062 0x309635a8c249b37 0x366a6cec6b511a1))))) (q (q (q (q (w 0x366e1998331027a 0x4c22dac0090b69 0xa0c66c41318c82 0x6641d146418e1e) (w 0x9426d0c3171b3f 0x31a20e0c1c1044e 0x2c2a113c0130b4e 0x31e46cd4b0b8362)) (q (w 0x2bea634c29106de 0x2342c94afb8526 0x1ac44984d9b8122 0x16ae2d58b669b47) (w 0x369618581c7042d 0x226a53fca7f0fa5 0x295c5d1489b801a 0x2e8e135833294af))) (q (q (w 0xcda5d9c1831765 0x2a3c6984da7852e 0x55c0ac82b4951f 0x36ae17382c09b53) (w 0x334e6358cd319e1 0x31ac66983d11a61 0x6542044c6b89de 0x65627f8311019a)) (q (w 0x1c3c29781c71a69 0xc4618583570a52 0xa340fa826f0735 0x9fc6d28cf70566) (w 0xd5c296870f038e 0xc440208cd38616 0x1c4c2f585ed1a63 0x18c45cd8ab29a6b)))) (q (q (q (w 0x2e6e29687369567 0x36b638987fd19f9 0x85c23787c90c0d 0x2acc0e68c03050e) (w 0x1f6455289e7158a 0x187c13f869b0fa6 0x10469a852d0e1e 0x17b42f58525062e)) (q (w 0x358a6d7cdad0e26 0x6326d8c835139a 0x27fc258858d0296 0x27343fb4db38a9a) (w 0x36cc6d847f7907e 0xec6ca4db1949a 0x26c43fb8db11b67 0x9fc0e082170f92))) (q (q (w 0x42438782330c3e 0x28bc5be47c9862e 0x288c3e447f78c62 0x2a9456687db0f42) (w 0x279c56281cd0fa6 0x2e6c34d87d10fb2 0x34d46d784f909de 0x17b42f585250082)) (q (w 0x25923e4cdad0e26 0x9543724a2f8d62 0xa1c33e858908ba 0x36645628ab308fe) (w 0x2ed44f387a117fe 0x1f4c3ec87db154a 0x14b438782330d36 0x13bc517863103ee)))))) (q (q (q (q (q (w 0x242a372c5250082 0x36c05f836100c6 0x27fc09883e50d8e 0x183c4b2894f0a9a) (w 0x2b1456481cd0fee 0x29245118acd17fe 0x1f445528bb513ce 0x1b9434d87d30fb2)) (q (w 0x17ac29283170082 0x36b431887130bda 0x14bc36f46e58f92 0x1b943fe8cea8f93) (w 0x1c3c13f839a8dcb 0x1b943fe8cee8fef 0x2ace11489cc8dcb 0xec55986390f7d))) (q (q (w 0x8a44d8827f0382 0x239c59e88b68c73 0x36cc31c86b51567 0x1a6c3e98a4d0e6e) (w 0x17b4294852d0e1e 0x18e63728d350e26 0x65a5cdc6b11189 0x124e2498b9b0dae)) (q (w 0x18e43728d350a52 0x1c3c30f84928c73 0x34d437286390a52 0x124c42b884e8927) (w 0x16c412e85ae8c73 0x33bc3e486388dcb 0x2f412e44938926 0x213e0c684c48c73)))) (q (q (q (w 0x19e20ebc1d70b75 0x2ed431a85bb04aa 0x13bc67c425593ce 0x6fa5cdc041062e) (w 0x1cec4d98719138e 0x8d413b819f0e72 0x33fc33c89b5078a 0x29345da89e704aa)) (q (w 0x1f4c3ec89ed154a 0x25fc438882f0d36 0x25f44bc86290c1e 0x1ce429489468e73) (w 0x25cc2f681f70ffa 0xd2249c7130926 0x15cc368473981e6 0x15b43654ceb86fe))) (q (q (w 0x33e618b83a099df 0x5ec2908d8f1b05 0x1b3269ac56d02fe 0x34d40024dad870e) (w 0x33bc6c386cf0caa 0x24526d7c4a10ada 0x34da6d8c9131732 0x363c6c386cf0caa)) (q (w 0x15b46d784a119de 0x363e66b870e9a6f 0x318a6d7c6b9122d 0x9fc1cc4db38d72) (w 0x1b560bd86d49b6b 0xaea692c30b1a49 0x26c26dbc30b0386 0x11e429849b1847e))))) (q (q (q (q (w 0x20c040866488f3 0x36e60e38d5a8a63 0x14826ddc6cb0925 0x20c0088431028a) (w 0x239c2e589ec828b 0x24844428915123e 0x2502218c01f1092 0x7c45088651622)) (q (w 0x293455286b911ea 0x10c4374869b0fa6 0x34c434d87d3149a 0x14a438787ad06b2) (w 0x1c4c2f585ed0ffa 0x10ee23a843a8863 0x172e1be837f08d5 0x12c42f5c0c50c71))) (q (q (w 0x146c30f8d3e8c73 0x20b4235451b8e1e 0x124c374c65d0cbe 0x10c43c98dbb0862) (w 0x1e4e17482c28863 0x23e223cc47917a9 0x14c46754b1185c6 0x1b2c23c86ce99d7)) (q (w 0x1ba637486ca88f3 0xda698c0110201 0x13ec25b4d3f8342 0x25ca18ac0cf062a) (w 0xf2449b44b79a8e 0x9cc0024d47928e 0x11e43658d3517f6 0x9bc0fa4d358d9e)))) (q (q (q (w 0x34d62508d349b77 0x352379c2e50de5 0x1ad448840a5814a 0x36fe35a88e29b7b) (w 0x37064a789ff12c9 0x9345ba80a50565 0xd5c3878a93014b 0x363c3fc830f0a5e)) (q (w 0x2a540948b749527 0x1fe41888cd30e1e 0x1ad44b941298626 0x24dc3a788e2952b) (w 0x1ff46804cd391f6 0xe8c1bc819a9b87 0xc1c39b827f0fee 0x3716387852f0a5a))) (q (q (w 0x1afa443c0fd110d 0x14b43878003049a 0x12a421d85209b8f 0x4bc283443b8022) (w 0x140c0cd4dc98d56 0x5126e5c6ab0746 0x10c20e8497094e 0x9246e586a50636)) (q (w 0x2f54237870f0d7a 0x1f7429787fd06fe 0x10c436786cb0ff2 0x51638985ef1b86) (w 0x24c2057c0af0875 0x36c435c89411656 0x25b221dc5bb0f66 0x10ec6d8c91d0d72))))))) (q (q (q (q (q (q (w 0xe8c0968217039a 0x1c3c35e827f049a 0x1ff430686ab0a0e 0x1b2c31387f90632) (w 0x17946e185e91a6a 0x14a42928431028a 0x116c229868e825b 0x10c6517896a828b)) (q (w 0x35221dc31d0d59 0x148206ac0a302a6 0x140bd817f1b06 0x1954002c4a109da) (w 0x5ee36586cf1b0e 0x1b3c5fd865f0009 0x24e2002c6cb08f2 0x1ae43f046559652))) (q (q (w 0x129c29046ad98c6 0x107c0578d231a72 0x11d422d80430a0e 0xc6418d87dd08de) (w 0x1b2c2928bd50ff2 0x1c4c00286a90d9e 0x34043fe812d0d4e 0x2be28186a6800b)) (q (w 0x24da517c60f0f89 0x25544b9896b0bfa 0x2422594c94712fa 0x33b45ab494d929a) (w 0x27fa463c951118e 0xf6c4004b5781ca 0x25b4517892e9003 0x24be49f896312de)))) (q (q (q (w 0x1b92002c7fd0009 0x250230ccc730c32 0x76c2dd49638d72 0x27431fc63f12df) (w 0x2a446398a211692 0x75e31a81d699db 0x26ca5d4c3171751 0x26e45a4898f03ae)) (q (w 0x1ad4374897e83af 0x21ca374c6b912ee 0x5c40a84873849e 0x5c625e83d282a3) (w 0x337a1e9c2f71a11 0x9fc6d24cdf85fe 0x31ae24c8c6a9a13 0x1fca547c695151d))) (q (q (w 0x364453147f383de 0x309e1458c269a47 0x2ae243bc30310ed 0x1a462f4ab980ca) (w 0x1af635e8c9698bf 0x1b62012c6630049 0xdc46bc46638516 0x1fde43987f68db3)) (q (w 0x3512443c295110d 0x39c6704c9789f2 0x3162670c2c101d2 0x9ac3058cfb089e) (w 0x2c963a985d5164a 0x2c9266bccd70ef5 0x2de456086cb0aee 0x2c9632b8cef0b42))))) (q (q (q (q (w 0x29a1aac3551571 0xe1c01246bd8d7a 0x221e0078886804b 0x325a55cc5251b89) (w 0x185c61d4c978082 0x33bc54b89b899df 0x123c5654cfb9522 0x1437489229597)) (q (w 0x115622a82868dd3 0x2ba372c9c70dc9 0x17a444f40af8bc6 0x34d6005883a913f) (w 0x24ca69cc6b91261 0x2c3ef4d4596de 0x28ba6bcc009001a 0x3469a4d838c52))) (q (q (w 0x2cf44654d358012 0x1b3432f89629b0f 0x258e48a8d3506fa 0x364640a89dd1041) (w 0xdf43668267144d 0x36446564da58ff2 0x369433286cd06f6 0x15043fe852f13ea)) (q (w 0x35e24fac5730ae2 0xf8c69c4d9197b2 0xdf436686271722 0xc6c35585030ffa) (w 0x2e446c8889a9723 0xc6c35585031a8a 0x1b3432f82cc9723 0x27d45c88cad06fa)))) (q (q (q (w 0x15c42b989630a82 0x14bc0cd49f58e26 0x2f644894b919b4a 0x2e4418d86ab0a06) (w 0x245c490891b18c6 0x1c4c2a0896313ea 0x1ba46e185730ae2 0x1b3432f8db092c7)) (q (w 0x15c42b98b2706fa 0x1ba44b1891d152a 0x27d62f486a692c7 0x331a4b1c52512c5) (w 0x2f844bb4a95860a 0x15c416585cb0d72 0x258c49186e91a2a 0xe1e1c388628b97))) (q (q (w 0x26d2081c2950205 0xc4c1a246e9817e 0x2e4651f8d0092c7 0x21fc366865f1891) (w 0x239c2b885731842 0x2f664738bdf000a 0x2f64094c1291525 0x98c0fa45cb8b96)) (q (w 0x3532549c221043a 0x371c1594bd98ffa 0x2f644914bdf86ae 0x14044d545cb8b96) (w 0x2f862f582a097b3 0x14bc63c874b0d7d 0xf941e64c498a5a 0x204e40985b9174a)))))) (q (q (q (q (q (w 0xc4016802f186d 0x2a945268cfa98c7 0x2f361f18bcc998f 0x163268ac6b1129d) (w 0x8243874d398316 0x15cc1c286ce9a8b 0x36461f285b89a9b 0xb5a4ddc3e31375)) (q (w 0x30ac1184da58522 0x208443d80aa9857 0x2ae3fa800d1012 0x21ee6ac8d0b1161) (w 0x2732247c48f0d1d 0x371658681c90496 0x371e2a6863b0d8d 0x61455dc54d1576))) (q (q (w 0xd1c1cd83a306c2 0x21dc43d88c69b9b 0x14543c68b3317ee 0x15346e38abb0fce) (w 0x253243bc31b0632 0x371c43b87e70f1a 0xc6418d86bd06c2 0x372a43bc54d1b9a)) (q (w 0xd1c297839b06e6 0x21ee3fc870f0492 0xc6c4718baf1195 0x2ca443d82e10632) (w 0x33643fe887711f6 0x172c3fc870f0492 0x10c43fe8ce30d32 0x325435e44318ffa)))) (q (q (q (w 0xdd41a3852d10ef 0x1a642e5843110f7 0x16f2094c7130252 0x3452218c3a306e6) (w 0x4a609489550ffa 0xe6c0acc1590335 0x21ec09448c78742 0xb6a094c6990b96)) (q (w 0xb6a4a6c035006e 0x1f2442b4abb8ea6 0x2ca627689f48f93 0x1482577c0f915dd) (w 0x135426b83b1170a 0x57406c4bf78942 0x24dc6c1897881b3 0x33664b9896b12fa))) (q (q (w 0x3456485860f1219 0xebe21083af1775 0x40429080831825 0x128426b8bf7170a) (w 0x304e66c894697ef 0x2a1650687531509 0x108c2108451050d 0x128468d852099b3)) (q (w 0x1e9c0808ab49a37 0x2e8e5d18336956b 0x2d926c1c1e5043d 0x2aee07c83091576) (w 0xdbc1488b651571 0xdbc35e81290606 0x1fdc13f84309573 0x1fe41a38b870e1e))))) (q (q (q (q (w 0xb945c744318632 0x10c621881288fef 0x18ec49780791b45 0x1fe430687fd1826) (w 0x1e63fe8ce30e26 0x35f400583231975 0x1e41ed84dd0ad6 0x1ff42d5810106e2)) (q (w 0x10c435e83730942 0x1e655c8129170e 0x13b455a8d3317ed 0x16ac1b9837100f2) (w 0x12843fe86bd170e 0x1e62188ab90252 0xc8e01c803509b9 0x208c43288a116a5))) (q (q (w 0x2054010887e8863 0x16ae6bc8d350b6a 0x231e13e8377118d 0x346a03cc0791b85) (w 0xe045ea87b508ea 0x1b2c3e486cf1a9a 0x1e42b680050ada 0x5ec35340058252)) (q (w 0x1e42b680051a6e 0x17bc35340058252 0x358203cc50116b6 0x166c1d08da504c6) (w 0x4a6516836f0606 0x5ee18d819917b1 0x244447d8b551195 0x72a2cdc94712aa)))) (q (q (q (w 0x334c4a3492f849a 0xf40ea86f8956b 0x16d407280c305ca 0x35e4593887f1042) (w 0x28c237cc815195a 0x3645d14a318532 0x986130833081b3 0x1732002c5250009)) (q (w 0x1732238c47508e2 0x1d0255cc5d110be 0x35d43ef47418dbe 0x1f9400a88351076) (w 0x1f962d285a3166e 0x16843f2852d0fc5 0x2d563338098906b 0x17442e682710ccd))) (q (q (w 0x238c01088ca97ab 0x2f664a3893711f6 0x2fde006800b0645 0x14609ca7b0d79) (w 0xdc01c85d099c7 0x1d041d88bd49a37 0x1a5c195852f0a42 0x2d9a3a0cd1b094e)) (q (w 0x9bc2ea44a98952 0x2b6c1d88b5504e6 0xac419585210ffa 0xcae25487410d2e) (w 0xcac25387c915b5 0x9cc333432b8952 0x173c1b98752894f 0xa5c4f9851b094e))))))))) (q (q (q (q (q (q (q (q (w 0x1d0667180050656 0x5040d3880b066d 0x17741fe81eb0baa 0x298428d84a70e82) (w 0xcac009829713e6 0x7ae67180050952 0xcc01c841f0fc9 0x14b424b82870fc6)) (q (w 0x7ac2d085a50b46 0x20d40f5432b800a 0x7ae002832b0bba 0x2ae43a987b50b9d) (w 0x1a5c6c2807e8657 0x338c0f58d070952 0x31e411283368953 0x89614b852d0e1e))) (q (q (w 0x12a414b86970a3a 0x23543d8894e8953 0x27341ef88568a37 0x11342d0808518f2) (w 0x168c03f81430a42 0x12a434880050b4a 0x23a20f5cc4903d6 0x23dc47588f5169e)) (q (w 0x14766c389468953 0xce20f5c52503d5 0x11641ec47419856 0x14644fc870e87b3) (w 0x11dc23d85cc8fc7 0x20d626189029017 0x89423b80991015 0xdc428c8d191af6)))) (q (q (q (w 0x7ac0028c1306de 0x60c60940998ffa 0x2660f58099000a 0x1d02112c23d0461) (w 0x1466040807b0532 0x1a9a04ccc490131 0x28c403e485789fa 0x28c2474cd7b04da)) (q (w 0x31bc2e9807d04d2 0x129c2e948e991d2 0xff4253c8e90ea6 0x7ac2ae855f10ae) (w 0x2642d085a50b46 0x27045a743fd800a 0x20ec3ef87bf173a 0x2cdc62b8015107e))) (q (q (w 0x3623dfc5a50b46 0x371400480b30f86 0x5ec08287bf0286 0x29ec1fe85dd008e) (w 0x15042ae855f0252 0x1694349869103d6 0x7c2059c0050132 0x11dc23d85d314f2)) (q (w 0x16940f585811352 0x36605980050132 0x15ac25384cd0d4d 0x16942d181eb01b2) (w 0x36600280990b42 0x1fe41a383df1399 0x168c0f589a90f7a 0x2cc04c85a10b4a))))) (q (q (q (q (w 0xdc46094105800a 0x4142b587e50012 0x2640f580d90bba 0x1d02059c0b3000a) (w 0xc0c6b5894d0286 0x168c34980b306de 0x1404c85a10b4a 0x60c28c40b39892)) (q (w 0x16942d080b30282 0x140f580990b46 0x31ba059c87b0133 0x168433340d98c9a) (w 0xdc03e8d1b0ba6 0x1bb442540378072 0x141ec87f8820b 0x11c41d88ab88253))) (q (q (w 0xc1c29a88aa83d7 0x196c42943b183d2 0xf7e2b9882c87b3 0x2da206cc5d701b1) (w 0x75417480e50552 0xc0c52c43fd87c6 0x15c455f44a786f6 0x157627b89f4899b)) (q (w 0xca27dc4fb16b5 0x322afc009001a 0x27ca376c5710ae6 0x8fc19b47418526) (w 0xd2e145834b0692 0x1a6a3dec1911789 0x1042286c60f0a1a 0x8d462144119476)))) (q (q (q (w 0x1efe31489b50cf2 0x16223e1c3f10775 0x2c35647df8886 0x20fe0c48a188fcb) (w 0x1b523c4c3170f11 0x1ea41cc46d58a62 0x352c62788b29097 0x215e4398bb690a7)) (q (w 0x21ee43e8bfd10f1 0x22ae32685d90ba5 0xe6a474c5bd073d 0x21d2092c39f024a) (w 0x1ec446c49a9822e 0x24824e0c96511e2 0x246a4e6c9750d72 0x288437449f38d72))) (q (q (w 0x2df2374c91d11fa 0x75c4c88617036a 0x6d61f280e901ce 0x204c11a81f90e7d) (w 0x279c2038679136a 0x1f4c3ec8aa5176a 0x18a434d860f13da 0x25044a1893f080f)) (q (w 0x1f8a39fc529127a 0xf9437447e386fa 0x1ba651186b9123a 0x1fe42978d65144d) (w 0x36b442f826705ba 0x1fe61be85730ae2 0x36c3fc87e30dd1 0x67425846e9904a)))))) (q (q (q (q (q (w 0x242c5108a91036a 0x279c374896512da 0x1f4c5268a710fb2 0x1e8458484c317f2) (w 0x131406d87f90fb6 0x1cfc34d87d11446 0x2734412854104a6 0x6761be88630fc6)) (q (w 0x6744a787e31b5d 0x1f8c2e5419d8ada 0x15b42948825033a 0x176c3cb419d840e) (w 0x19346bc8c6f0792 0x14a469a8d8f1156 0x1fd400580090072 0x35e42f0841e84a7))) (q (q (w 0x28bc23f85b5077a 0x189c6148b7b1032 0x21fc366860f05ce 0x94c00a84e706ea) (w 0x14a469a82cb0066 0x1fd401c84b30fc2 0x208437680090016 0x1f846d985730ae2)) (q (w 0x2c3fa80390966 0x1bb42b985710012 0xaf40558db284a7 0xe425987e104a6) (w 0x15c4004800b0fea 0x15cc44d86ed0ae6 0x16ea055c19d0ae2 0x293454881b50c6a)))) (q (q (q (w 0x1a6c3ec89e70fa6 0xf9c1f280e90162 0x21fc54b81b581ce 0x288c26284c309ce) (w 0x1a6c3e987d1149a 0x1d7c3ae80290a82 0x32b400586ed0012 0x15c42b98d350ada)) (q (w 0x33b430c42538a52 0x131407380e91522 0x2aac4f38a23152e 0x1f643e88aa5149a) (w 0x21fc173869f0fa6 0x208412980151b1e 0x1d7c3ae80290a82 0x32b400586ed0012))) (q (q (w 0x15c42b98d350ada 0x142466c40e98a52 0x21c6b085ed0602 0x288c59a8d7906f6) (w 0x1504336869b0fa2 0x1fd42b68cad0a52 0x2401c80331012 0x2c9c074800b0dda)) (q (w 0x15c42b982cb0156 0x1c4c00a40ab833a 0x2c37680090156 0x2ae0ce85710ae6) (w 0x130c2c6814b0369 0x288c3d084b1098a 0x1f4c3e887db149a 0x12cc35640e98d36))))) (q (q (q (q (w 0xe405580050166 0x1bb43fa80090016 0x14a42b88573033a 0x6766018cae8157) (w 0x1cec54b8719037d 0x7e411a8277136e 0x183c5af819f0cf2 0x1f4c5268aa513da)) (q (w 0x1a6c3ec8bb517fe 0x6fe1be86ce836b 0x245a129c54f0175 0x2d3c48942cb859a) (w 0x674618841a859b 0x6fa20dc44b1806 0x28bc00a41bf8156 0x340058d790fc2))) (q (q (w 0x1b3a225cd351136 0xf24576456d8156 0x15ce05a86dc8ae3 0x247a286c62d0a19) (w 0x343f24619859a 0x165442a462d8012 0x130a356c031005a 0x39c11b454b8a96)) (q (w 0x2152374c09d1366 0x1bb6018802d098e 0x18b239dc0c10961 0x1b3c55f837506fe) (w 0x1efa316c1bf0156 0x1c6430789ed198e 0x29c412981db131e 0x28844da87d3149a)))) (q (q (q (w 0x2ffc3e88a2313ce 0x1a6c3ec8bb50c52 0xf9e1f3854a8e33 0x1f822a5c23f0461) (w 0x240068d990e32 0x2c9c69a889b0016 0x101a39fccad1042 0x1f644f389010c7e)) (q (w 0x9540da44078d36 0x101c53887191a2a 0x19b431489b513e6 0x279c6cc87d3149a) (w 0x2f7a0dac69b0fb2 0xb9c60788f50d2a 0x2c4670809b05c2 0x106c3138d910b76))) (q (q (w 0x208c29487dd0d96 0x2c144858b2d1142 0x1b3c1b08be711ba 0x242c5e682531262) (w 0x36c40da894112ca 0x288c4d08ae7025a 0x279c39f845d0fa2 0x2cb42e5869b0fb2)) (q (w 0x2ac582866d19d6 0xb2c29481bf0c5a 0x2732058c0ab165a 0x2ac59680b10e26) (w 0x1ba40738c148163 0x39e37b8b490002 0x4b648682e711ed 0x6d648182e711d9))))))) (q (q (q (q (q (q (w 0xb2e5d481a103e9 0x2c2203c0ab0d95 0x754100441b8f92 0x14a44168d348c53) (w 0xf9c6c880be8c5b 0xb9c6d582bf0ebe 0x24005889b164e 0xdfc52d8c211042)) (q (w 0x29c43678c6106c2 0x279c4d08a230c5a 0x1f4c3ec87d1149a 0x2ac20d81bf0d36) (w 0x2c420386570c4e 0x18b40558b048c5b 0x15b61bf856c8c5b 0x18b631681bf195a))) (q (q (w 0x2c4316865d080d 0x18b60d381f0880f 0x12ba31ac63512dd 0x18fe5268aab17c2) (w 0x106c2038bd30b95 0x2c605585290162 0x15b4203c00917ed 0x2c405584a1037e)) (q (w 0x2cb2266c4cd0837 0x2ac4f884790156 0x2c6266841b0162 0x2c223cc3810d9d) (w 0x2c620d80ab17ea 0x303a20dc0ab0fb9 0x17740ce85d10d22 0x1fd4005855f0896)))) (q (q (q (w 0x2efc05981bf0012 0x1b2c32b8627157e 0x14a405880050156 0x359a055c3df0836) (w 0x177c5c140b19a56 0x6fe0c88cf8833b 0x2a441f3825316a5 0x2aac5118c73152e)) (q (w 0x1f4c3e88aa5149a 0x2aa1efc2e71932 0x2c3f040ab8a4a 0x239a20dc00d0012) (w 0xe7a225c8b71642 0x25e2266c249049e 0x274457f455f9a0a 0x172e5bd88dc8adb))) (q (q (w 0x5960b381650581 0x89a0b3c25312a9 0x14dc00142279362 0x2002374c6bf0583) (w 0x12bc0038589077a 0x1f6c5268a230f42 0x2bfa38cc7d30fa2 0x1e5e18b873f851e)) (q (w 0x10062008011020d 0x1efe055857b0da1 0x41c0e181e10439 0xc5c57f41e1806a) (w 0x5fc0c8839c8f93 0xa3454981070556 0x1043e4828f0512 0x27b44e642ab862e))))) (q (q (q (q (w 0x10022afc55f19ce 0x10060fa80850102 0x3dc01a8af11011 0xaac07983f307de) (w 0x1aa155c3170082 0x11443e4c00319a2 0x102421184210326 0xe623eec3170082)) (q (w 0x20413c821f0ea6 0xb540fa47e1810a 0xb563f0821f0732 0x41a3f1c2891a49) (w 0x20c3f187e58e7e 0x13bc27f8317050e 0x41c0bf839c850f 0xa1c20f83d70022))) (q (q (w 0x10400182d5050a 0x47408f84f9062e 0x1e5a143c4ef0386 0xaac66a43d7823a) (w 0x41c0bf87bd0422 0xd5c57f83d30d2a 0x13bc08e83170082 0xf5e0e183d7006a)) (q (w 0xa1a3cbc69315fd 0x5fc3de82110556 0x2bfc1e9828f020e 0x13bc3cb83d70006) (w 0xaea143c317023a 0xc5c08e828706ae 0xaae2a18718850f 0xd2074c54301d1)))) (q (q (q (w 0x10460d83cf0e7e 0x47414385e1062e 0x121e243841e87af 0x8142e8471987ea) (w 0x1ec653839907e2 0x1f8440480ef02fe 0x10460d811f0576 0x47414385e1062e)) (q (w 0x79c13c821e8f2f 0x1041eb87188fc7 0x1f921ebc2870bc2 0x349238cc5e1163e) (w 0xaec10285d10d26 0xfd41eb80030e32 0x1f8c08e84ef1012 0x10418b82870bc2))) (q (q (w 0x20c1ab8796850f 0x36d40354287850e 0x108422883d78006 0x10241f880cd0846) (w 0x3bc0bf819100f6 0xc5c0208c1b050e 0x2af408340ef8bc2 0x31c23783af1586)) (q (w 0xfd43ee8423019e 0x17843f180ef1012 0x3be14383170082 0xc035827f05a9) (w 0x2eea16acd51079e 0x77c00581e107e6 0x360a0efc0130386 0xfbc404810704f2)))))) (q (q (q (q (q (w 0x354416a842107da 0x31c066811b03be 0xa1c18b8041019e 0x134c19141df81de) (w 0x100407983ef09a2 0x2ea410f81c303ca 0x3bc18b804104f2 0x78216ac2870fba)) (q (w 0x20241f983ed0e7e 0x1040ef87dd05aa 0x1aa0efc287062e 0xea454981c708a6) (w 0x3bc07a80410106 0x64420480cd01ee 0x786143831703be 0x2b5c0f080131785))) (q (q (w 0x77c04180f70322 0x77e07782870082 0x70c146835719c9 0x6441ab839c83c3) (w 0x124a16ac31702fe 0x46c39f43238156 0x10416a89ab020e 0x3492083c287062e)) (q (w 0x33c63384bf08ae 0x41a16ac287062e 0xfb43a143a987a6 0x1ac1cc83cf1972) (w 0x34b46a881c70422 0x33408d835703c2 0x3c414482d50752 0xa1c18b8041020e)))) (q (q (q (w 0x64c204410783be 0x14fa16ac317019a 0x1afc2b183a988b6 0x1aa1d7c35709aa) (w 0x7d420e8d09079e 0x36821fac08508da 0xfd4404857f04f2 0xd5c07b80f90082)) (q (w 0xd41f784a3075e 0x31ac16a80f303c2 0x77c2f48323020e 0x128c421828701de) (w 0xb540f0803507de 0x31ac07980f901ee 0x107201ac287020e 0x1eb2077c3cf08a6))) (q (q (w 0x11544ec8ba90bd2 0x9c41348085147e 0x179c128804103ea 0x2ea42f081f504d2) (w 0x3394349827f19ee 0x3bc03581c71a12 0x78427383571606 0x4cc06380cf05aa)) (q (w 0x3be0208317006a 0x3413c83570249 0x139c3c4819107da 0x31c06782d503c2) (w 0x10418b80350266 0xdc410a8d00820f 0x341ab810706fa 0x139c3c4819107da))))) (q (q (q (q (w 0x31c06782d503c2 0xd402083170266 0x2ac2c040ef81de 0x9fc5d441078af6) (w 0xb2c10f4125838e 0x1ef20efc3170082 0x64c5a6425186f2 0xa1e01a8317019a)) (q (w 0x7d6102825103e9 0x214138826f0f7d 0x13fc01a8a6d03be 0x121a102c0ef09de) (w 0x9461e7800d07da 0x1d2c40e84530a7d 0x13e427f85e70e26 0x139a165c28701de))) (q (q (w 0x7d412842d5818e 0x31c0938d3f0fc2 0x10410f835701de 0x71c03581c3062e) (w 0x2e420fac2871752 0x644102827104d2 0x2d340ef86930516 0x87c0fa83d315fe)) (q (w 0xa1c01a83170082 0x64412884e683eb 0x2bfc5a68db7051e 0xd5c01a83170082) (w 0xa241578a92806b 0x9461bf839c840b 0x107c1d982050d2d 0x139c22983cf168a)))) (q (q (q (w 0x1ac01a80c703c2 0x1040fa827f04f2 0xa1c07784f9062e 0x81610883a283eb) (w 0xeea157c357062e 0x4aa191c6930d2a 0x342148323055e 0x784273812706ae)) (q (w 0x10b40d6412b818e 0xe641b9855f0dbe 0x19a403481b10422 0x2aa2157c2510106) (w 0xabc15986930d2a 0x49c1ab83170256 0x4ae06381e109ce 0x6c42af85a7147d))) (q (q (w 0x9ac1b8837d042e 0x9e41cc826f04e6 0x49c0f084e70256 0x4ae1ab8317018e) (w 0xa3c273844d0645 0xc5c0958aff1b6e 0x356c6dd412b86ae 0x71c68481e107ae)) (q (w 0x1f2403580c7024e 0x7d420c84170256 0xc5c02083570596 0xa1c07784f90a06) (w 0x3bc2f0812481df 0xfc41e7841e824b 0x114c01a80c709ce 0x1042f08c1b0fc6)))))))) (q (q (q (q (q (q (q (w 0x49403580ef062e 0x78c0e54035850e 0xa1418b8cdb1752 0xe8a063c041006a) (w 0x1fd40c880c70496 0x1f8c1428cdb1752 0x72a063c041062e 0x3be10f821d04fe)) (q (w 0xec2092c181020d 0x177c354412b8bbe 0x1afc1a7877a83c3 0x87609c895683eb) (w 0x1b8411a81f90e49 0xa92135c5b10cf2 0x1d2416181ff021a 0x1e943d789a10dd6))) (q (q (w 0x9be0f48a1c821b 0xa1e3b88a23002d 0x29f2157c61f0ef5 0xffc26c42cb8c2a) (w 0x34c05080111402 0xf52050c499097e 0x34e08080110a76 0x20c0c087b71915)) (q (w 0x302c50040d381a6 0x1aa1a7c4e30932 0x2b4c49243af9a86 0x256a1ebca530767) (w 0xd3a1f6c6b10d66 0x28627180a101a6 0x34e4908ac91239 0x25221a7c1e515a1)))) (q (q (q (w 0x1ad448c43f590ce 0x1e743c68b9c87ff 0xa1e14389ba8803 0x241220bc6b31221) (w 0x150c210c9110156 0x2ac45644298a9a 0x191c31e442d912a 0x2ac482895d12b6)) (q (w 0x115627e89f488a3 0x2d406784b1128d 0x84e10985d088af 0xa246558cbf0761) (w 0x151c39043b18bbe 0x2b9c3cd8bad11c6 0x12142578783149a 0x1acc49b446d8792))) (q (q (w 0x151c5e3446f9782 0x11b425788cb149a 0x6745d0846f0792 0x282c45183a888db) (w 0xf8c62d8ac888df 0x124e24c87a6890f 0x30ba268c6b31975 0x1adc20d455f8bc6)) (q (w 0x157e27e855e8af7 0x347a249c4e30925 0x2a2416e879506f6 0x2c3fa80090606) (w 0x1e522c0c809001a 0x2644c945e99a3e 0x19a665d8d210e8e 0x19a2370c5e514cd))))) (q (q (q (q (w 0x5ec44d471980b6 0x39437e8815002e 0xf8c2df8c370f72 0x178c6bc8719195a) (w 0x2c9c0ea80ab112e 0x1604410866901b2 0x2401986e10b6a 0x1c663fa800d0016)) (q (w 0x2054392c31b0d51 0xcc37085b507fa 0x1fd4006800b0012 0x160441080d9164e) (w 0x277206cc6690e32 0x226c41d88150a86 0x35e42af8a99015e 0x2401c803301b2))) (q (q (w 0x1604410800b001a 0x287c43f80ab112e 0x32b206cc6690e32 0x36633480d900b6) (w 0xc645c081bb0b69 0x1aac40a887f05c2 0x124c41d8b87155e 0x157e00680090016)) (q (w 0x1401b85df0b55 0x1a54203837b0afe 0x364181894d05ba 0x2c00680090926) (w 0x157c27484f109da 0x160640487f5141a 0xc0c334c37b05b9 0xd5c590887e8dc3)))) (q (q (q (w 0x1e1c3a486bf0676 0xf2459584af0c1a 0x13c440a84931076 0x2400684ed1af2) (w 0x157c2c088210016 0x2ac04c85e88927 0x32b42568a350f22 0x36400a84850926)) (q (w 0x157e0058009001a 0x242af83271075 0x225a2afc00b001a 0x1fd405584b30af6) (w 0x3400580090072 0x118e59684628b03 0x1e442f4c5290009 0x3400580090d66))) (q (q (w 0xda38cccbb0b6e 0x1c64593473f8bba 0x3642af8d790e7e 0x157e004800b001a) (w 0x34005800908c5 0x2ac44b8585020e 0x15ea231c4930abe 0xc64077455f8966)) (q (w 0x1fd450f85810df2 0x3400580090066 0x144c940ef8926 0x15ee231889b09e6) (w 0x2c0048cbb006e 0x3ba01bc0d9001a 0x20243fa80370dc2 0x13cc41d84fd0a02)))))) (q (q (q (q (q (w 0x3400484631136 0xf8420d40378016 0x1e3c4f387d701df 0x160459383e30ec6) (w 0x20243fa86691042 0x140440a80d9002a 0x118c44d84fd1af2 0x32b4005800d0012)) (q (w 0x1be601b86a50926 0xba43ca870d16b1 0x414410828b01ca 0x16d42d583c9150a) (w 0x1be465d857b0bbe 0x20546bc80370d4a 0x13cc28084fd1076 0x2c00680091012))) (q (q (w 0x118c44d8493195a 0x75415485ba806f 0x1e42082cb0f164e 0x1d4437e87ed0a46) (w 0x2c0048493195a 0xd8460942a9801a 0x1ad43ca82a913c6 0x35e41fe8b270b56)) (q (w 0x208440a80e5020a 0xc64181831b0b6a 0x2abc27a86ab05c2 0x2400680d9002a) (w 0xdc231889b0016 0x4162498cad1976 0x20ec3c583c9016d 0x20542cb88210ec6)))) (q (q (q (w 0xf8c5818319010e 0x20243fa8d790bde 0x32b443f80d90066 0x2c9c55786a70926) (w 0x2de006800b0012 0x205408687b101dd 0x20840bd82e303aa 0x11542da84a70376)) (q (w 0x540198809016e 0x2c004800d01b2 0x124c5938aaf10fe 0x226c01b81050b02) (w 0x157c593403788c6 0x366358841a816f 0x2ac44b86b701dd 0x179c21140ef9976))) (q (q (w 0x2401341058922 0x9e077800d0016 0x15043a387210029 0x2c0048499080e) (w 0x32b43ed87a1001a 0x225c013889b002e 0x3be3e88a230156 0x2407789e11075)) (q (w 0x1f4c526800d0016 0x32b4074801481df 0x325c5cd82851076 0x1d74014803503be) (w 0x3400580090ebe 0x9c44d803708d6 0x21c41080ab112e 0x3a62db88090fea))))) (q (q (q (q (w 0x32b442185410b19 0x3400480390722 0x2ac44b889b0016 0x1e843e88a231042) (w 0x18d400a417b8fb6 0x20ec2f38cad07be 0xa464b80e91736 0xdc235875f0eba)) (q (w 0x21c41080271136 0x1f644f388090fea 0x3bc6bc803510fe 0x56006800b0012) (w 0xe541f280bf0c5d 0x85c00382d30aaa 0x1e9c0d88cad020e 0x5405a8127054a))) (q (q (w 0xd418b887f05ce 0x1d740c2817b102a 0x2c004875f0066 0x226c01b846b001a) (w 0x20840558897004e 0x2aac40487f5010e 0x288c3ec89e70fa6 0xa60778d790fa2)) (q (w 0x2d417383b71075 0xc5c097887f09f2 0x2401980350f12 0xdc235800d0016) (w 0x20243fa80871042 0x2cf4273887e817f 0xe446568a151076 0x2401c80bf102a)))) (q (q (q (w 0x9c44d800b001a 0x21c41080ab112e 0x1f4c52688090fea 0x3bc6bc87d11446) (w 0x20ec59e887e817f 0x19c0ab82031a4a 0x2440a819b0722 0x9c44d800d0016)) (q (w 0x21c41080ab112e 0x1f4c52688090fea 0x19e34a87d11446 0x41c10b83950d9d) (w 0xb9c15284990362 0x5443f80b501ae 0x19c01a83170326 0x3bc6bc80bf0052))) (q (q (w 0x2c00680090066 0x2084013803708d6 0x2aac40487f5010e 0x2401c80b70fa6) (w 0x2ac44b800b001a 0xdc235869b0fea 0x106a013c4d1002b 0x5465d86b10ffa)) (q (w 0x2c00680270f22 0xabc0fa40158012 0xbac3348836804f 0x24273402985c2) (w 0x8a019c00d0016 0x16d4019887f05e2 0x2a9401b846b002a 0x2401440239556))))))) (q (q (q (q (q (q (w 0x2024006800b0fea 0x542da803708d6 0x1a8401187d28053 0x8e01b846b0052) (w 0x36465d40299a3e 0x14b463440338046 0x1e4401980290f2a 0x340118cbb0d66)) (q (w 0x277a014c0090016 0xa44108b710d86 0x1f643e889e71342 0x139c43f82f10d42) (w 0x11ac006800b0012 0x32ec00a85b5006e 0x8ec22340298046 0x16c44e782a5029e))) (q (q (w 0x8ec23e40339422 0xe615282a1029e 0x1d7c3ae83210065 0x1f4c5558aa505e2) (w 0x6ec01b846b167e 0x139c43f80150b6a 0xdb4004800d0016 0x26006800b0012)) (q (w 0x2600480231975 0x1afa005c60f1261 0x20c401b400d86ba 0x22da00ac20717f6) (w 0x3362011c8bf0d76 0x31ec44740679436 0x102a043c28b069a 0x1ac058815f0346)))) (q (q (q (w 0xa2c4e182430efe 0x2c61a686bf08b6 0x2de032815f0815 0x1ac61380a318bd) (w 0xa2c00780b7042a 0x2de1a686bf08b6 0x2ac04cc5290131 0x2572058c0b70162)) (q (w 0x2de36386b30c62 0x2fe4b986b312b1 0x36603280690a7d 0x22e2074c34d0cc6) (w 0x12e463f40ef8792 0x14e410a41278efe 0x53e1c48008825f 0x55e48986bb1255))) (q (q (w 0x21e445487d51111 0xdd435e417b90ea 0x242b38bf48477 0xaa61d582070543) (w 0x2112157c3171515 0xb4017836d8586 0x15dc2ba80288713 0xf960d081f0872b)) (q (w 0x41627f80410209 0x2522203c2fb16c9 0x1ad435d89550156 0x106e2d08c0c8817) (w 0x108e328864f0011 0x255428e89bf1aa5 0x24dc3ad8b2a888f 0x118e18d8a6888ab))))) (q (q (q (q (w 0xb8c5c78a4b168d 0x14bc62c446b8376 0x180c224806b0b9a 0x1a2414086870b42) (w 0xa0630d86450bb6 0xf44035804515e5 0x2724365447d88b2 0x1a5434980ab087a)) (q (w 0x12e61c5839a8927 0x124c25c83110879 0x34242e485c70646 0x1f2413f80cf008a) (w 0x20144518625064e 0xa2c146830b0006 0x17842ed828f0512 0x1fc03e80088623))) (q (q (w 0x1fe22d831080fb 0x228c3e480cf02e1 0x178403f8459100a 0x11f203fc30b0bb6) (w 0x18943e4824d019e 0x5c618584591146 0x11c433380ab0879 0x79c1f887c30b9a)) (q (w 0x9fc1108219008a 0x1f2412680cf0c4a 0x5c4451845b0c4a 0x346c34a830b0e8e) (w 0x2014147828d0d26 0xc1d7407f80fe 0x1f20b8c30b1426 0x27b44ae407b80f6)))) (q (q (q (w 0x116c0b8407d92b6 0x7ac628407f80fe 0x4820b8c5a10012 0xfdc28741218306) (w 0x1aa0f3c4dd09ae 0xacc064824d08b6 0x32a2064c28f15fe 0x1dc45141eb80fe)) (q (w 0x116c3e4815b0ff6 0x3241ab830b03d6 0x2bfa064c3570616 0x1a4c2d185a505aa) (w 0xd5c28b82b283d7 0x1d4c68442198616 0xe6c09181910716 0x1f24035827f0746))) (q (q (w 0x228c10c828b08b6 0x48e06483570616 0x1ac29f827f1b41 0x2ac22d88a30433) (w 0x81429a431186ae 0x32cc1e98d5b0236 0x48c14481e91956 0x7ac1ab807f0622)) (q (w 0x1d4a03fc30b0192 0x46e64f85d50242 0xd5c3a5815b0ff5 0x83c62081708247) (w 0xe8c1ce82790422 0x36dc145828f00f6 0x64c0668c910576 0x1fc30e86df0c3e)))))) (w 0xc2c1ab80c90246 0xff 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,14647012050793696116740),(1,13691756725),(2,136904634491092),(3,1540284404982276166),(4,13825851550),(5,1053952271551668296),(6,15839174829),(10,140204444573911),(11,12618036870511374032969),(12,153941828894725),(13,100063678734341),(14,188186834760201105790816354310),(16,382846104058011673),(17,119859250921496),(18,9408879931715770310831),(19,15772426427),(20,113261375897703),(25,7221300426536340583060360768126980),(26,110513066680473),(27,136903023509662),(28,6247252051825009350696904639512580),(29,116560783286356),(31,145140367032329),(33,11275534473),(34,13423018121),(35,13423149193),(43,15089778950057228369924),(44,15906726077),(45,140204444623063),(46,544966344794513428),(47,117658147291287),(48,136904701649097),(49,855784545857093782),(51,594281344819665946943241633928),(53,13691617436),(57,14942214005766452543494),(58,132507057496213),(59,1925301),(60,9187559539076863951001),(61,13020446866),(62,8855491117548277809188),(63,130307631521961),(67,8043622688784894886034),(68,128656282968136),(73,6936804533563573993620),(74,16174776481),(75,1080961229026328744),(76,139654688628923),(78,14351918195407746891782),(79,1540282755445907475),(80,616563660731806546456424644760),(82,586847658626514359212085313688),(83,1933499),(85,2089179),(86,136354072559723),(87,136905372541081),(88,16711639221),(89,136903896236219),(91,115461271192207011437330494),(93,1540282755446136863),(95,139653413552230),(99,72846340961476386118508697),(105,108207716328594869120974906),(106,116558635663509),(107,954862087519248530),(108,123159933780141),(111,544966344928706582),(112,100617260621977),(115,255943100267599583776071213641346715519662077262217220),(116,579423646275191669961425961114),(117,10256632915856673923090),(118,10256777031044749778962),(119,900803494062628888),(125,968380583385489559),(128,819742003801809042),(129,7896030720696392024215),(130,8892344063958369771673),(131,1008928926440472734),(134,883906115040616682517260697625),(135,544982288182976537),(136,127006143865001),(141,4827785482279489260633876944142482),(144,968389381894693023),(146,1008928926440472727),(147,117112149811363),(148,1121524415018467525),(149,9187519004478375608489),(150,8855256909476933795897),(151,15772426428),(152,1612358492499927119),(156,15033172059),(162,132506722082992),(167,1148531167496429742),(168,119857573224594),(171,119860190724168),(172,1008910231185637528),(178,1396146674501689375),(179,103372529486879834889445407),(182,104466155454634),(189,540471540387610641),(198,7139687984254185796885952914972676),(199,968378385838825619),(202,8301940156211544694937),(203,128657088569428),(205,1008894837821505688),(206,136904701288617),(210,3449189),(212,819753550150434983),(214,71939794188730202393526444),(215,124259109609619),(218,7896026217644036898873),(223,855780697566339225),(224,71335294173751263377039523),(228,94569275629730),(229,98967590576290),(231,2194800032385321308686015562851482927395126465505192361988),(235,32702359267591966461027046038783956510260336836612),(238,14647174186978827886626),(239,574473698879455158262861996185),(240,136904701313193),(243,5030609577711801332004364750094486),(248,819750800968704162),(249,15101239468),(250,15839535291),(257,14295916630),(258,8597029516245009211552),(259,17114685615),(260,1058450378587521197),(265,591805464999363104327379255458),(266,15772123292),(268,65894279507322232290640025),(269,1004406083547447455),(270,15034171488),(274,1053939631262097570),(275,8707921669112951423141),(283,188022327468054),(285,140204444180648),(288,103915862737067),(296,1148521271421829279),(297,1540284404713578527),(298,1914091971288031279),(299,1396146674501820463),(302,210470662604424519479910858758),(303,1396176911138742319),(304,7010609527555859292335),(309,500954797045618511639514452023077033345028),(311,8523413693780588945577),(315,1369121227842879528),(317,9408924972659376513193),(320,132506923622569),(323,279805582297429244527849578521),(333,1585336894333050960),(336,1148547112696660126),(339,2892119),(340,17114685665),(341,933476914734918036279056326741),(342,1040453574143418569),(343,1085471975143637145),(344,124258908332215),(352,15101042869),(354,3023129),(355,544996034964029478),(356,1080995314088116392),(357,14315182367881767813124),(358,107601777481063140648722490),(359,103373488145576027773673492),(360,544996034964021289),(361,1540284404982276118),(362,873797844385079445),(394,616558824954601489610138919048),(401,909835989534924979),(405,8560329705973794463902),(406,8781690634858913194150),(407,12987079847173117632585),(415,11363577187812761837597),(418,136902688047273),(421,7527113854721228750996),(423,1148518522240229545),(426,99517077889177),(434,11437553315291949621286),(438,11437801011620979326983),(451,140203907276975),(452,170436516577287),(453,1144028117624897718),(454,1085497268139319472),(456,12618009845614806229017),(458,1148540514955804775),(468,1067476271620587676),(469,17114603679),(470,544988887333396502),(472,9187518998431061680297),(473,139652607983742),(474,140202833797303),(475,66526158192660),(476,140202162446495),(480,11053554020163295020783789603717998995456904970244),(486,11953868503918762827842),(489,12282405012),(490,112163609419970),(491,17047437498),(492,8671014676765800259753),(494,1085495068512084144),(495,164713781367789105920887681178640851189764),(496,1925345),(498,819750800968704165),(499,1540287703919812687),(500,12027664488512367419458),(501,12027736546106405347394),(502,15705260159),(506,8043744286523381202967),(510,3800421132487614603289),(511,119859250716762),(512,1589822351347212313),(515,7932955736241769693337),(516,65289410679062857581273236),(517,14362001467),(520,1697901044883292168),(521,8597182655677521797317),(523,139650191286326),(525,1085496718383702182),(528,100064014581814),(529,132507192058014),(532,819708464871432246),(533,195720653414436),(534,8456454161),(536,579387977797812130688010534940),(541,1121523865060974745),(547,628938225310561788265973399605),(549,762627285891918790006554443831),(552,1148479484744908854),(554,1144024269065273429),(555,12544929983943918395518),(561,136904768675993),(562,188023938146383),(563,1040435979809603753),(564,123159329726664),(565,3136275285543548690457),(566,5152348603290487404969693008322645),(567,8855491120853323251893),(572,140202632241335),(579,4685981958111478079561),(583,8892393620597171101872),(586,819753549076562071),(587,14228693186),(595,77078208514909848531697814),(596,107603253436816251594113076),(597,819742003801809045),(601,1148547113099509926),(603,139653413290086),(605,554663031731783739946193559688),(614,130304879992992),(621,12987016787982039982112),(623,11437526291493953937430),(637,136903493230745),(642,14462675240287337824262),(645,544968543952085028),(646,544997684500103247),(650,3449173),(652,70729318639943150436868250),(653,107603031985791179437031477),(654,12544930000986281328693),(659,14698586284),(661,1085498367852232874),(664,1080995317913796767),(666,574474002033287802400930152614),(677,1053937981793280162),(682,1540287703517159503),(685,13577312605487772540976),(686,136903493492905),(694,1531325040523886677),(696,66526158331924),(697,102816485244949),(700,1144037465621479638),(702,129206710608035),(711,34156139337734041719144480),(714,66526292525078),(715,136904298897592),(717,5152261941744122295589939454918716),(718,846777896827855001),(734,123156108132504),(736,1071986469458731210),(737,22079512644),(741,8633832897761170505781),(756,16711991515),(757,25692219556204164505796614),(762,17114734767),(763,104466155389085),(766,4169428084752130941001),(768,3547447),(777,195720250761257),(780,107603031922750680258486330),(788,89464310932993562019962888),(790,819750801170038951),(793,279808000370303285935342747654),(794,1612350795918270511),(795,9187518980837935972488),(796,102761830924513524303659014),(797,1080992568865448047),(798,17114710199),(799,1032467684651535479698578604038),(800,132505849520311),(801,2555858464789129534723152861593606),(810,7896161310237211942935),(820,1148519072331514006),(825,1085498367919366320),(826,130307900022971),(838,16175161532),(854,14362288135),(855,1121514518205628585),(862,136901949874344),(873,140203907596463),(874,77077876491556762013655195),(875,66526158168089),(876,846779546632339631),(877,8855473082259450224692),(878,102816485245076),(879,15906726044),(880,1148554806459416726),(881,140203705983159),(882,881516070650737554236553428998),(883,1071985917487964323),(884,15839535285),(885,3547433),(886,22952984583),(887,27985092676),(888,3252489),(889,2292177235513468507785305417523222),(890,206716306530329),(891,14610163604140780027908),(893,14942204997467551956996),(894,3514711),(895,1589832798117167152),(896,74962256302719313584382120),(897,14610172612439680614406),(898,3547417),(899,3416411),(900,102816686710948),(903,1794220),(904,3350807),(905,1974491),(906,1013414382112473241),(907,1071985919434211494),(909,1612349146650828835),(910,1035932928931324066),(911,23575750731575332442406918),(912,1585329197751713865),(913,3219787),(914,16712007833),(915,1585389671965007945),(916,16712081577),(917,118210050842777),(920,3449129),(921,7010609525906390458528),(923,1671357),(924,968380583385440407),(925,186922681212953),(928,127007687368867),(930,1540282755446349903),(931,1974485),(932,3547445),(933,16175177884),(934,15906644140),(935,46734143561769),(937,113262516822174),(938,16174981301),(941,1532013),(944,11990734953972924284934),(945,1540278906014588953),(946,3252549),(947,17114710203),(948,2679109),(950,71939794188730202729169068),(954,12986944728737325310021),(955,3514697),(957,1843372),(959,1745068),(960,12988048112296238112800),(962,128657491050555),(964,7969898756287098986646),(966,3449175),(969,11437229046221966090262),(972,119860996030548),(976,3514721),(977,107602220121856116385284149),(980,123156108107928),(981,140203907539151),(984,1603343596931948585),(986,131404995747998),(991,77077802659535673735233694),(992,1062978718233223331),(994,4169459615997507575881),(996,7527100343922078220436),(997,1040435979809480854),(999,107601113317211693811941429),(1002,136902687924377),(1007,1585320401457225797),(1009,8560329682881969725576),(1013,1040455773703495846),(1015,12550856858),(1016,119858982117430),(1017,69823546725023656029962390),(1019,11363577185613537116185),(1021,1085470876437389472),(1022,1925339),(1026,1925333),(1029,1044962122311393487),(1030,8302039254095380144290),(1031,116556353175557),(1032,1540282755446251587),(1036,544997684500004920),(1037,193137688850243785514731831302),(1039,569483248557709473859642834972),(1042,17114652847),(1044,195720317870121),(1046,17114579103),(1049,140203907309743),(1050,12618536816799457525814),(1055,18777313034753681551416683047986184196),(1059,1121523314298650777),(1061,67706856507945140240998552),(1063,58492968678424516077053820713075671044),(1065,819754098429468729),(1067,1067452629435916436),(1069,614090803816416128959495078054),(1071,131405465313438),(1073,140203907334319),(1077,16175079611),(1079,1071984270166769859),(1081,1941693),(1083,1121508470153511099),(1085,1333164457022914577),(1089,954870333856481429),(1091,8486470648993630453907),(1093,117111410999368),(1095,104466155479210),(1097,1044962120432017571),(1099,981897980142665818),(1103,136902688039081),(1105,131957302050973),(1107,129206912049330),(1111,2080827),(1123,72846045601889378150629528),(1140,8264997132316984983704),(1151,7379517383580169338937),(1175,130304208838818),(1201,136902688022697),(1216,139653681676340),(1217,8560329690579088072873),(1218,7969961829224420925593),(1219,8560329705973257412771),(1220,140202833797310),(1221,1085498367919587497),(1222,1148521271623344298),(1223,14462598659850004201478),(1226,8523409194030192017609),(1227,104466155479194),(1228,544987237797380152),(1229,101167217918116),(1230,66527366266918),(1231,2809977),(1232,3383607),(1233,3088695),(1234,1697891148137685030),(1235,544969643530838054),(1236,84630415435441622728450056),(1237,534854781291855223646099546248),(1238,57430913249739798144680103),(1239,108208232837426736717086790),(1243,188181697009966716149051817988),(1244,14499483139698522718212),(1246,9371954918371161129135),(1248,107603032030833776471711840),(1250,1022421581300048022),(1251,186922681409555),(1253,129208120131762),(1254,131957100331120),(1255,8120729636),(1257,569516497928940579173858312344),(1258,9777125665127778091014),(1259,1585320400517308441),(1261,131407411642539),(1262,3468379745757912539161),(1263,11437445230550160171049),(1264,22817710153),(1265,11437373172956122243097),(1266,3481957),(1267,3481959),(1268,77076621914775524683792534),(1269,8670987650768714547362),(1270,66528037658660),(1271,614090803816416128958354473145),(1272,140203907596495),(1275,66526762426390),(1277,819747501359702073),(1278,1396220891603853350),(1279,1540300898059345942),(1281,195718774595620),(1282,3383655),(1283,12617996332615760011289),(1284,846779546632380576),(1285,1933493),(1286,1121496924677259414),(1287,828761849185149076),(1290,968391031363518614),(1291,119860995547220),(1292,2292152470062705267505270049783812),(1293,8560293671679284551816),(1294,8523413693780588830886),(1295,16712007861),(1296,1612476689999913039),(1297,3383639),(1298,19932323896),(1300,77077544364569200979935353),(1301,1040449725718405270),(1302,16711876791),(1305,20871847992),(1306,3579078225700204445769),(1307,1144037465285902431),(1308,3088681),(1309,3088713),(1310,1657386792527847503),(1311,1071985919098437788),(1312,136905372786872),(1313,3088753),(1314,23958855736),(1315,981902375034560607),(1316,3383679),(1318,3416405),(1319,2793801),(1320,382838957433856020),(1321,14631256191),(1322,1535758262815981588),(1323,187473980727337),(1324,69520245219352135603650710),(1326,126457461932231),(1327,70124486750212318741995656),(1328,124259512541362),(1329,819754099503210553),(1330,66526158291000),(1333,4464364289959383040008),(1335,16926990801121394355781640),(1337,136903627808952),(1338,128657088274516),(1339,140203907670206),(1340,16712007849),(1341,16711999657),(1343,207263646646292),(1344,1693453527530406009),(1345,3481897),(1347,1121500773102297254),(1350,8043744285420178628660),(1351,8191327264457543295155),(1352,22817710157),(1354,7010587002960048496790),(1355,186922681409565),(1357,3448953),(1358,3514649),(1359,4464364281162216144904),(1360,4464364285010708168712),(1361,4464621031975742414896),(1362,3416421),(1363,188180185373013794954013704196),(1365,3416373),(1366,136904701550793),(1367,16711876789),(1368,136903694672053),(1369,12544623738619433754682),(1370,9371900862528698515582),(1371,2891897),(1372,8560329705973794521246),(1373,75263565298804501731590297),(1375,140203236507855),(1376,140203236450511),(1377,8781695141208057634985),(1378,1612358493171146790),(1379,1058450378654703779),(1380,1612358493171146822),(1381,1085495067304075440),(1382,2916357),(1383,8120868932),(1386,1585389670891126816),(1388,17047437371),(1390,1396207697866981431),(1391,1585320401255981088),(1392,8523224525002509672598),(1393,3473529),(1394,544975691784421384),(1395,3481929),(1396,16711852185),(1397,2793593),(1398,66526158290964),(1399,64986552030362042941857945),(1402,954862087989067925),(1403,66526158331940),(1404,1085471976418902185),(1405,855785096552456355),(1406,71939646596776409353797790),(1407,101167217918100),(1408,1085491220154228889),(1409,8302007703607811686536),(1410,17114579127),(1411,9408924972659309617328),(1412,193529079644177),(1413,846777897162416149),(1414,11476992165),(1416,9150395774467387613225),(1417,139652271947882),(1418,7859128224800700661913),(1419,136903627563161),(1420,23958560836),(1421,855784546461147305),(1422,70126220762173494508462216),(1425,968374537346662553),(1426,140203505017047),(1428,136903627710633),(1429,7248453705),(1430,17114579131),(1431,8120868884),(1432,186922681573396),(1433,3449191),(1436,195720318197833),(1437,81921737138232),(1438,186922681409561),(1440,206716306628633),(1441,855787295844130979),(1443,1603328201487458345),(1445,855787295642877985),(1446,60755311598650549368701076),(1447,1603343596932210761),(1448,17114316911),(1451,12618144956902162227225),(1453,136903694557337),(1454,195720318197837),(1455,195720251088973),(1456,1053958868621434964),(1457,1008926177527169213),(1458,7932955736791659724953),(1460,1612345296145539113),(1461,13577871053491706536009),(1462,99517749035156),(1463,463922444504834121),(1464,1612349146650828841),(1465,8191327264458147291289),(1466,1067454278904684692),(1467,8191313736063253135377),(1468,140203505017022),(1469,66527701671977),(1471,136904768676053),(1472,382836758209134617),(1474,100065961246871),(1475,16711868569),(1476,1585320401255981136),(1477,12987016787981838770249),(1478,32644797438128138798669865),(1479,11363577186163292930073),(1481,495452590168531017),(1482,100617059377302),(1483,72845197051658138817970329),(1484,27985092681),(1486,1540282755446136857),(1487,508960090515742793),(1488,136903627546777),(1489,846779546229661850),(1490,1657386792662081613),(1491,66527836299334),(1492,8560194570494699405465),(1493,8120868937),(1494,12101424440460393652249),(1495,382836758209175577),(1496,999917878962200774),(1497,122608164405407),(1498,3481969),(1500,136903627448473),(1502,39881586526911833660153123659926192186),(1504,136904701567177),(1508,544982287914541075),(1509,102766664489433625011486805),(1511,1333096278779002897),(1512,1531283802394238996),(1513,140203505017054),(1515,8523364151435908554902),(1516,76774611865835098239860862),(1517,544982289525317702),(1518,1477227411921223688),(1521,136894834999303),(1522,8855473099851636269140),(1524,8191340775807120760985),(1525,12101964876264102830088),(1526,12101964941685715771400),(1527,1477290636524396551),(1528,1333096279584350215),(1529,495210171447647959731914588167),(1532,22951944199),(1533,140203504885967),(1534,1333096279584350225),(1535,202317723713553),(1536,140203504623791),(1538,810733705035440277),(1539,180333329285137),(1540,102265051635863),(1544,837761893560393765),(1546,1396146674501804054),(1547,1004412131129745566),(1548,1927017100693637863179502787624964),(1550,1085470876638748832),(1551,102816485245081),(1553,8892393607402762928297),(1554,15033426016),(1556,4464621033075992297528),(1558,846779546229620893),(1561,139653681234011),(1562,1013431976446263449),(1564,7859159753297432559769),(1565,195720317935661),(1566,136904701452472),(1567,102770058352531977319915540),(1570,140203907621071),(1571,16175161531),(1573,1004406083547381919),(1574,128654940790836),(1577,139650057068596),(1578,842274297670418598),(1582,1724175665335251888982071854546948),(1584,15772377269),(1585,6912925703),(1586,103915929772194),(1590,1085498367852429514),(1592,9408879922918737649830),(1593,1603450795893104685),(1594,14295736507),(1595,16174981307),(1596,13691756731),(1598,140203236245679),(1600,14631256171),(1601,1053959968133062742),(1602,14295736501),(1603,15839436981),(1604,1121513418693992617),(1605,1121518367436087494),(1606,8523224525002509721750),(1607,8892398097806908604569),(1609,102816619372694),(1610,1121508470153511081),(1612,206716306645045),(1613,76773947729005798654902398),(1614,1914091971287842864),(1615,1040449724778561682),(1616,8781690628810659405990),(1617,1080961229026295973),(1618,4464440851152175808532),(1619,127008827957394),(1620,116558434312338),(1621,1040432131384615062),(1624,8523364145386782736542),(1625,1040435979809628329),(1626,1076489519061254295),(1627,14124589081765086717061592231679492102),(1630,1085497266528575663),(1632,8781690634858913095846),(1633,968374537145335967),(1634,8523301092793580413097),(1635,126045016344620517864636420),(1636,842273746773549206),(1637,968378385771577497),(1638,4464621031423234973737),(1639,860287595661549730),(1641,9371846808337248141397),(1643,16175079605),(1644,594281344819634416248291901576),(1646,828762948562706592),(1647,100617059377312),(1652,9150666023437828227180),(1655,195720653479981),(1656,959370086871089305),(1657,1053934678895403045),(1658,846777347407757476),(1659,112162468438180),(1661,973128477820549521680449536004),(1662,131957099847792),(1663,13135225826743652696132),(1664,17047568570),(1665,128655343738938),(1666,15704998015),(1669,13208377722364716572713),(1670,9371765743541136859193),(1671,837768498012176421),(1672,828762948898160788),(1673,103371053621283938575827002),(1674,1080992565644075062),(1675,139654621249656),(1678,13873095594086592053374),(1681,56826228893425309376782393),(1683,824258248618221716),(1684,7896044216645155479575),(1685,99517749035165),(1687,139652205330516),(1688,878301993499820183),(1692,1585320401456832537),(1693,8338901217047823794363),(1694,8707921672961711890605),(1696,127007687352483),(1697,6936804533563976687785),(1698,1058466321707524274),(1699,1144030867007455301),(1700,131953878622320),(1703,128655075303478),(1704,106663500767381),(1706,544982288719847449),(1707,70426939602078055414423712),(1708,103371791617131180762841143),(1710,8265105217605241397306),(1711,13909205359683929710617),(1713,123157785600096),(1716,108205576281092440699232308),(1718,81921737138244),(1719,117110539198617),(1720,954862088324022309),(1721,1040455772025512107),(1723,1085470876840091808),(1727,918838790138970266),(1728,7822239234750920949799),(1732,6863008542919232012345),(1733,810731503931039785),(1734,7822239241349198676025),(1737,873798943896707223),(1738,116560715833428),(1739,7600887321317233541270),(1740,24025817095),(1741,23623114769),(1742,102265856712744),(1743,1013413282600845465),(1744,1013413282063917209),(1747,846779545692692634),(1748,828761849185181853),(1749,11437526295343385714710),(1754,7010609525906256240800),(1755,846776247090700436),(1756,846777347407716521),(1757,1035932929870848162),(1758,139650191024182),(1759,139649251500072),(1760,103371791662201263306391574),(1764,41376765158459141780414671724852969608)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2173218 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22064c3730011 0x5c632c81238cb6 0x24520f5c3730661 0x202c55c420f8d76) (w 0xc4612681c88423 0xc9e00481f10fd5 0xa61bf837d0051 0x66a1d7c22d1b4d)) (q (w 0x31e443b419b9b52 0x1f543598454887b 0x116c1a38c9506ea 0x232a22cc03b014e) (w 0x32541ba84590d66 0x1166053845b068e 0x11c628a8b3d18a5 0x111c22ac6af08a9))) (q (q (w 0x11c43f380b711f6 0x56c1d18285017e 0xdd41b783190a7e 0x116c1a38c9506c2) (w 0x2cc0588a7b014e 0x116601d84590212 0x11642a38455146d 0xd1c64a83750632)) (q (w 0x2cc01d80a708b6 0x277445f44558272 0x1abc3ea894908b3 0x1fa45da855b1256) (w 0x11c64ae8631016e 0x28dc35787c51255 0x2574482863108e2 0x11544b088ef12ae)))) (q (q (q (w 0xe8c13a8285017e 0xd841b7837502b6 0x116c64a8a7b0a7e 0xc641a380a70c1a) (w 0x2fe05980b10076 0x25d222ac6b112b5 0x15dc00444718d6e 0x2b043678c7d08fb)) (q (w 0x12e645186be8927 0x1b92268c9db1895 0x1dea273caa5149a 0x29400644f5838e) (w 0x14043bd853906ba 0xb04097435d89e6 0xb06189835c825f 0x9ae677861704d5))) (q (q (w 0x1ea1aec9831919 0x24f2251c4a50946 0x113c21c44a58042 0xcb2227c6050c16) (w 0x11d4304432d8cb2 0xa2c19b44fd8c0a 0x156e1718b8c8a2f 0x157e324864b0011)) (q (w 0x2214cc29900f5 0x258c04945698ad2 0x25a049c15f061e 0x15de1ce83a304ca) (w 0x14c42bdc47b020d 0x16ae36785818d9a 0x1ea2b4c5670ad1 0x1afa2dac28d051e))))) (q (q (q (q (w 0x186c50545c996c6 0x153405588fa8c4b 0x22317c8ed151a 0xee65fd8c010772) (w 0x282c10a861f0125 0xd7c25c409386ae 0xea61d486be86bf 0x12e62c6883f0b11)) (q (w 0x22ea109c2130b99 0x99c00440ef81de 0x2c141d586cd0ace 0x15a4582456786f6) (w 0x194613e8cdc8c97 0x198e3bd83591839 0x238a352c8b10332 0x1b961bd836f1b3a))) (q (q (w 0x1be635a834711a1 0xb2437c86cd11c5 0xe841ce86e5048e 0x22c40cc86a50dca) (w 0xa441308096848f 0x98411e833084c3 0x91a11ec2910732 0x23341708a6305e6)) (q (w 0x54407882d8848f 0x1b32078c7ef047a 0x2c1407081518af6 0x23441a380f0847b) (w 0x3c6372823d115e 0xa4411ec6bb11a1 0x1b32078c8d701e2 0x22bc5148a5904e2)))) (q (q (q (w 0x3e46658c9311a2 0x2372078c6e501e2 0x351405588e30d62 0x2ac45788d10522) (w 0x298c17086e501e2 0x91c46682f31162 0x298c45788d10c82 0x36c1d640f18156)) (q (w 0x235407888d71926 0xbcc458829116ca 0x298c1b782e1119a 0x235c11e824711b2) (w 0xd543a540f181e2 0x98604088c6848f 0x2c8c07c80e10fe5 0xdfc00443ad8512))) (q (q (w 0x124a352c6cf0c83 0x124e4128ac10c82 0xcdc0518153010d 0x21e145834d0dba) (w 0x1cdc35483970289 0x2bc66941458d7e 0x2be52989470b36 0x54e6408785123d)) (q (w 0x188c387861b0162 0xfb455a4397828a 0x24b425288c08b37 0x1472252c8f111b2) (w 0xfb447d88e314ae 0x1dfc387860d0a06 0x166c30d86a70c46 0xe5c311877f0e1e)))))) (q (q (q (q (q (w 0x8c21cbc1450c36 0x5542fb83330356 0x14761ee89f08357 0x56c439837f073d) (w 0x41c369459b8e96 0x16c28e859b0012 0x514311874d072e 0x1b340c186ca872f)) (q (w 0xe5c05f81528a3b 0x1dfc387861b0e9a 0x25821cbc1450c46 0x1c3c2cdc3ed1866) (w 0x19060a2861b0c46 0x190436683930d51 0x5160a283970d06 0xe4e47e844b1229))) (q (q (w 0xe5e43185690d9d 0x53a225c0ab02a5 0x53e6228397070e 0x19aa1c3c44b1a01) (w 0x24ea1cbc0830102 0x235c47788bf08d6 0x191c0a9444b9256 0x112c48246418a3a)) (q (w 0x175c2f446a78d66 0x8f446b46e5828a 0x23f435d8904847b 0x54c30d876c8df3) (w 0x1c3e1f081528e1b 0x1c660c084ab097d 0x2f6239fcca907a5 0x30c52a47438d66)))) (q (q (q (w 0x8ec37286408ea3 0x1c32320c1450bca 0x311406c89f108e6 0x2432986cd095a) (w 0x8ec37285f50c82 0x296211dc1450bca 0x3d600480f506f2 0x9c4328811f05b9)) (q (w 0x19240a9464184e6 0x1a04053864101ea 0x1b942eb83030bca 0x5142f184ad0a0e) (w 0xe3c3394641945a 0x12b437286bf0b92 0x372403a83a2871f 0x12b42f185e5008e))) (q (q (w 0x64c0a286850606 0x178c25685070e96 0x1a2a03aca2d028a 0xe3c2298a5904fa) (w 0x175c2f280750b92 0xc0c25686e5028a 0x6b40a940758c82 0xe8439b8685089a)) (q (w 0x1b942f286bd073a 0x6b61818651028a 0x188434287370745 0x1d408f81ad071e) (w 0x5142f185070c82 0x12b406c8303145a 0x2541d140758dca 0x47e31086850e6e))))) (q (q (q (q (w 0x1b9408f80a714a5 0x175c443873f17b2 0x8ec2f284ad0606 0x5142f18075162e) (w 0x1d429b873680eb 0xc0c0a2811f0d7e 0x2c4312815280eb 0x1b9435341ad8dca)) (q (w 0x8ec2568bd900ea 0x5142f285e3035a 0x1afc19d80ae871f 0xc6c51b811f014e) (w 0x1b942f2838f170e 0x8ec0a28075095a 0x21ac3874075835a 0x1d63728075015f))) (q (q (w 0x8c1fe840b122d 0x175c2f180a10dca 0x178c3728157028a 0x1b942f2823d028a) (w 0x1e6437286f9028a 0x24fa011c0750dca 0x175c01180a18e8e 0x1d0a011c075028a)) (q (w 0xf4537865500b6 0x23ac6b88d8105de 0x234c49f89011176 0x8c63b89271276) (w 0x5142f185d70bca 0x1e62011c0750dca 0x2c402dc0750dca 0x8e01187550046)))) (q (q (q (w 0x1d40a285d70141 0x5c057893c8143 0xf8c5b487b90dfa 0x24ec46989011272) (w 0x17945c38747124e 0x1d437281450bc6 0x1af2011c0a10046 0x8c0a285e506de)) (q (w 0x54a02dc05b0047 0x1b94011805b100a 0xa3c64f82128047 0x2acc48a405b8512) (w 0x2860f18a1c80eb 0x2be4b2860f12cd 0x47e32e865f0011 0x4ae34a86910255))) (q (q (w 0x3be59e80ef095d 0x5164a38b811195 0xce41a880a9028d 0x2a64f4826d131a) (w 0x1b3423d85310cca 0x55e148838108f2 0x29c1ba845b0879 0x16420d6c59b02a6)) (q (w 0xe14004423b8802 0xa3e18e81e0847b 0x6b405580991a01 0x6b61fc886e8133) (w 0xe8c1cd81750b79 0x16e146805a82eb 0x9140e5431d8d26 0x1d040228637163a))))))) (q (q (q (q (q (q (w 0x1162ef83070d5e 0x72e48384291205 0x1f2a195c1830655 0x46a19ccc9f09a6) (w 0x2aec3da8293052a 0x26141fd8b730306 0x63c19c411b89e2 0x46c3498aba831f)) (q (w 0x26141fd818f0306 0x46e18484f116e6 0x46c34a8ae10945 0x329a08dc30901f2) (w 0x14f410a40f381e6 0x1aaa19ccc75031f 0x24821a8c31b0a06 0x2e8418a438f8d76))) (q (q (w 0x201404c4047808e 0x5360a6858c862b 0x1dfa1fec0cf07a5 0x33c1868c8716ea) (w 0x102e1328ca28803 0x1b1a066c0cd07a5 0x1afa1b3c36704be 0x1fc35f442988b6)) (q (w 0x924035445386ae 0x116c1ce839b02b6 0x2432c8afc88f3 0xa5e14b82988a07) (w 0xe7214cc3d90a05 0x2dc21ecc3a30816 0x229c03d440b8c62 0x197c2b441af835e)))) (q (q (q (w 0xa82281c6cf0d9a 0xa8628183850706 0x1b3c32e837f006d 0x2ea281c2070d96) (w 0x300432540bb8ab2 0x40600781008ab3 0x51a007c00f028d 0x4406b41478022)) (q (w 0x26e04d807a8023 0x1ea06bc29500f5 0x127c03d40a38146 0x50e0a1807a852b) (w 0x1ea07ec0fd00f5 0x4ec03d413f827e 0x1ee065807a8277 0xa52065c29301ad))) (q (q (w 0x1ff404c40d7893a 0x127666280ca852b 0x101a24fc6570b81 0x4fc28c44078512) (w 0xa4e1498aee8a33 0x16aa2dec17d0da9 0xba408645c18046 0x55e0558156821b)) (q (w 0x75a135c05504d5 0x101425741d79b32 0x13ae2758b72880b 0x18862d185a51aa1) (w 0x1d3231bca531249 0x179c34786418c46 0xe6a324c2850922 0x2032328c37b05fe))))) (q (q (q (q (w 0x128c59184eb03ca 0x13ae359892483cb 0x294a129ca2304a5 0xf841c346558a52) (w 0xb341e48b188ce7 0xc041d042cd9226 0x5c48b46818332 0x2e1c48b46859226)) (q (w 0x1e448d85fd0d4f 0x24844898915123a 0x1ba41c940798046 0x5448b43938ab2) (w 0xcec1c9891b0bfa 0x1e1c35f891f0e92 0x2cac257860d0c1e 0x246a19dc9150792))) (q (q (w 0x1e419d43938ce6 0x247448980231242 0x296219dc09300f3 0xdec44f82d301b6) (w 0x1df447e8a230606 0x1448c8b3d13ba 0xd4445b46bd922a 0x81c48b85410d7a)) (q (w 0xcec47380150a06 0xcee03c86731236 0x23441a2c3190689 0x1d43c189e50f62) (w 0x248423788e706a2 0x19cc19d891f0046 0x1431b8079000a 0x13ac14a891880f3)))) (q (q (q (w 0x17bc5bf89168677 0x2ac48c8403050e 0x248457488b711a2 0x247403c833b0046) (w 0x23f40ea810c850f 0x201448f8a2d0f62 0x13dc55788e71a1e 0x8c49082871226)) (q (w 0x234403c8ae9116e 0x32140c7410d923a 0x4360868392850f 0x245c2a188051779) (w 0x1aac2cb84e31236 0x2ba439483190aba 0xcec055891900f2 0x189c31e44eb821a))) (q (q (w 0x138c48b85431726 0x246c05589190d56 0x322448983070b2e 0x1e419d810d09d6) (w 0xa9c00b4079923a 0x4364028386802f 0x2342153c5dd0b9d 0x287c473846b14f2)) (q (w 0x22dc08689151226 0xcee03c8bc10e4a 0x67c38181fb03b9 0x8dc08a82cf0fee) (w 0x1c143a482c3182a 0x1df43c389a11446 0x239c06182e5167a 0x1e42db88851092)))))) (q (q (q (q (q (w 0x22dc19d89171a52 0x287c08689150e4a 0x24942a686a6833f 0x2eb42a088b70a06) (w 0x177c46884850e42 0x1e6c57389130792 0x1e0c4f28619149a 0x24842ee810d122a)) (q (w 0xe4c03c819f0046 0x177448983c9095e 0x43448a8079033e 0x22dc08d8916833f) (w 0x2b9c3cd8bad0536 0x12142578783149a 0x43448a80790792 0x8c490819f11fa))) (q (q (w 0x7ee1bd8b7883bb 0x1e40fd82cd123d 0x8c490810d122a 0x2e7a0fdc19f11fa) (w 0x245c339891b0a9a 0x8c490810d122a 0x8de0fd89251226 0x249448d81dd11a1)) (q (w 0x1120eec91303f6 0x46c0ee812b0762 0x1e40cf88fd046e 0xc2442340458ce6) (w 0x1e461e80448257 0x343c3a8807483bb 0xb8417e830711ce 0x23f4022812b116e)))) (q (q (q (w 0x43448a8079033e 0xe54367404583ba 0x66415740798052 0x67e1808d9e8257) (w 0x1d9a0eec53505ad 0x122c34341fb8c9a 0x15a436842378bb2 0xb361448d96855f)) (q (w 0xb3e1bb83790011 0xd7464683f90195 0x261c25142d781f2 0x3cc10843098d22) (w 0xc2426c84d501ee 0xb5e18282d681e7 0xcee344838d0cd5 0xe362b085650011))) (q (q (w 0x1b2a132c2650011 0xe5641983938ad2 0xec614284911845 0x29ba235c57508f9) (w 0xbec61c447d8376 0x8f611e86ce8917 0x11207ec5a301f9 0x30c49d44eb8d6a)) (q (w 0xa8404c44f7917e 0x2ac15481528543 0x51c14b41538542 0x15862d08d3a8543) (w 0x12fa0f2c29303c9 0x12ae2558d3107aa 0x163211ec5690479 0x42e2a182d30216))))) (q (q (q (q (w 0x26da0d7c57d035d 0x19dc33f823504b2 0xfe40948322846b 0x29842da805b086e) (w 0x11cc305405b8b42 0x21cc12481748253 0x18ac4ad45658efe 0x169403d457592ba)) (q (w 0x1ec15a457d8b46 0x186651a89608b2f 0x5d6187835702e9 0x18de04280810b05) (w 0x19ae04c83390ce5 0x181430484750871 0x1a261f0809888eb 0x45406d872709ad))) (q (q (w 0xfe41ea84bf016a 0x2814382879f135e 0x103c3b8877915ce 0xf6c011897d090a) (w 0x24dc01e868912d6 0x2444174849909c6 0x12aa1eac8e31196 0x138c64584d90302)) (q (w 0xf5629d83d50932 0xf561ea84e31459 0x351c4f08a4f1759 0x251c011897d090a) (w 0x25ac47188cb07aa 0xf565c389370d12 0x25f424282950c31 0x251c4aa893712d6)))) (q (q (q (w 0x20141ea86890046 0x24c04c43d58132 0x20140a2409387aa 0x232c17781bb0132) (w 0xd44471809311f6 0x574035409387aa 0x16a423a41458496 0x1204286415d8026)) (q (w 0xfac3b483cc8497 0x1a6c521867e87ab 0x238c65b88ca88eb 0x2d415d830b061a) (w 0x2cbc0d888ad10e2 0x23ec2d88357128e 0x2a942d78947078a 0x12ae4bf869b0fa6))) (q (q (w 0x33d2286c2330efd 0x37465246198512 0xf342428235003a 0x143446586f70eca) (w 0x21c415d80b5019e 0x244425688ad105e 0x14360d883570c32 0xb0c1e681f91545)) (q (w 0x7437b80dd0eca 0xc3447188cb0372 0x21c428682e10616 0x1f645da88ad105e) (w 0x12b434d87d11342 0x6c41ab86191222 0x28ac0c081008373 0x1d8c4aa4101855a)))))))) (q (q (q (q (q (q (q (w 0x232c18589af0202 0x24dc67882b300f6 0xefc1d385b51936 0x186448881b9074a) (w 0x25ac47d83570956 0x1f4451187d913ce 0x2a942d881b10b5e 0x25f44bf869b0fa6)) (q (w 0x2554515897280f7 0x161c50c881104aa 0x45408c80db0312 0x121449b882f10e2) (w 0x80c27084be8203 0x14a44b0800712aa 0x1f6417981008313 0x1f6c54e87d11446))) (q (q (w 0x16fc4b941018d36 0x2ea410b85e1039a 0x1dfa0dcc3170082 0x40446581b904fe) (w 0xf341d38189016a 0x288c3ec89e7095a 0x1d941de869b0fa2 0x24dc41788ad0dee)) (q (w 0x18e44a34101890a 0x1214378803f0202 0x6f447182350dee 0x20bc438807b0376) (w 0x2ed4526896b115a 0x16bc2d881b10fb2 0x25f434d87d3154a 0x374161407b92fe)))) (q (q (q (w 0x23ec0008cf71222 0x2dec0d982f503f2 0x1c0c039873d04ee 0x28f40b482590e3e) (w 0x2e943ef859308ea 0x15421f83c30886 0x22b4417887100f6 0x26843ec8bb512d6)) (q (w 0x16bc3ed87a10fa2 0x1f4c55285b10362 0x64be897f0d36 0x15618684570575) (w 0x9dc5bd88fb06ae 0x28f446580730e7a 0x164c2c4818b030e 0x1e8452688ad10e2))) (q (q (w 0x2a942d881b10fb6 0x11d412c80510fa6 0x1a6c3ec8bb50cee 0x2582039c97f12fa) (w 0x9543b0407b8a52 0x16341ea83cd030e 0x255451b80071022 0x1f644b588ad10e2)) (q (w 0x1f6c3d087d11446 0x14e28880530d36 0x6e402083db0975 0xfc12a89d481bb) (w 0x28ac2a4811912e6 0x30140c58d3905e6 0x2d413f80dd1196 0x138425f877f0a76))))) (q (q (q (q (w 0x1ec28880530932 0x25ac4568871128e 0x1e8454e87d913ce 0x5241de869b0fb6) (w 0x18e4471829d126e 0x293445688710376 0x6c44bf869b0fa6 0x10743808424807f)) (q (w 0x2a3c159830b0086 0x232c39d894680a7 0x1f4c526835700aa 0x14a03dc97f0d36) (w 0x14a451b405389c2 0x16342a0807b00a6 0xd5c02a88cb0316 0x120449b803f11f6))) (q (q (w 0x4039847f090a 0x16c42d781b1077a 0x1f4c5268aa512d6 0x25f434d87db0f42) (w 0x2a5c62e400192fe 0x12042a28588807f 0x2d453f869e80a7 0xc15982b905c2)) (q (w 0x271c01f8ace80ab 0xfe34d87d3149a 0xa24591871d16c9 0xe844398cbc80e7) (w 0x1ee13e81991b3e 0x1a0206ec0ab10b1 0x220443a828506f6 0xbc417382f310f2)))) (q (q (q (w 0x1f645738c068203 0x21404087be82d3 0x25e1cf80970592 0x1b34253865d0249) (w 0x626405832a830f 0x1b34365837d0ad1 0x6e614286808317 0xeca0fccd5f0de9)) (q (w 0xc540498295017e 0xeca12ac66b046b 0x1411a8099004e 0xc6404981e104aa) (w 0xc346cf40938126 0x242198602846b 0x171c0f681ef05aa 0x32d416d41ed8b42))) (q (q (w 0x22920f7c5a10baa 0x2ce444485d908ea 0x22345e8808f0122 0x2a7408c8875019e) (w 0x1f4c3ed8aa5149a 0x7dc43d808d0d42 0x95605a8bcf0116 0x175212cc3d1097d)) (q (w 0x24432285d917da 0x22b213bc5a10116 0x22141f884b30d6a 0x17c45b6828b0b6a) (w 0x1a843ec8ae704ee 0x2f3c0e681b104aa 0x23c045887b0402 0x1f64541869903ee)))))) (q (q (q (q (q (w 0x47451642558d3a 0x1de4382811710ea 0x36c0f783db081e 0xbf4506817f056e) (w 0x2340488289150e 0x2cc444641178116 0x1c1408c8875019e 0x2343b98779149a)) (q (w 0x46208ec0b50116 0x189c43a867b058a 0xf6c44685d5008e 0x301c20783c90b5a) (w 0x23404880b5023a 0x45c2d0808f0116 0x24a023c8890362 0xf6c25981178d6a))) (q (q (w 0x22240458091081e 0x223208ec28b110a 0x4743b982871732 0xae208ec5dd1112) (w 0xd5c08e81b1008e 0x175c45281f7179e 0x11e12a88a90bba 0xf6c2ea862717fd)) (q (w 0x1cc43bb87c7081e 0x22c04880470e6a 0x22242eb88a50b42 0x11e12a88a90bba) (w 0x301c1e488051119 0x80408ec7350eee 0x23c0458047039a 0x95445485dd1112)))) (q (q (q (w 0x11c08e887a808f 0x22a42ee888903ee 0x28d444a404784aa 0x201414a8891111a) (w 0xbbc44088750236 0x2264023809105c6 0x282a08ec5dd1112 0x21d41aa82558dbe)) (q (w 0xea213bc1f705d2 0xd5c40283d302be 0x21f413b888118c2 0x28fa08ec047023a) (w 0x2c340f681ef0b8a 0xa2415986df01c2 0x21f41ab83d306aa 0xbac17888751102))) (q (q (w 0xb842d081f705ea 0xf8408e4047808e 0x2ff2023c0471152 0x22a417880e1944a) (w 0x7b639b868c823b 0x186c30186870892 0x7be02385a10c8a 0x220443e80cd04a9)) (q (w 0xbd417582f110ea 0x9563068a0a819b 0x2ed4541867f10f6 0x244066869d0fb2) (w 0x7bc45281f7011e 0x21f45d78874819b 0x287c170831b111a 0x33445486a9100a))))) (q (q (q (q (w 0x28e45e74047808e 0x7be17880cd8d3a 0xaca13bc2e11335 0x46443a8357061a) (w 0x23434d87db153a 0x9dc5b680b50116 0x9f404c88a884fb 0x11c04c427d808e)) (q (w 0x47643e811d056f 0x151c456427d84fa 0x1ac445642c5912a 0xb6e597888c8593) (w 0x21d41e980b5019e 0x33417582f51102 0xadc454827d0362 0x3340f7887c819b))) (q (q (w 0xadc454827d0362 0x21f41448880819b 0xe1a0f7c2f105d6 0x47406680470516) (w 0x33635988ac808f 0x23c04582e30c51 0x1240268047103e 0x1b4037804b00e2)) (q (w 0x22542918004823b 0x9f60a988ad0d66 0x11c2f486b31129 0xba60a988ad056f) (w 0x366a195c6b51109 0x22945ff87cd0f42 0xe9617488990046 0x113430383250ed9)))) (q (q (q (w 0x183435f85c900d2 0x1b2c2a083150b1e 0xe9431380990d9a 0x2294047808d0122) (w 0x2ac17488990046 0x1bfa15bc2b7115a 0xd5c35f8d9b0c1a 0x2202174c08f0122)) (q (w 0x19f408e86270c7a 0x1a743ec8bb51506 0x2264174887d05e2 0xadc454808f0122) (w 0x1adc218411d915a 0x12408e842d07c2 0x134036806f00e2 0x36c4d4411d8096))) (q (q (w 0xc560dd8a6a85d3 0x21f44408a6303aa 0x7dc0458cd7029e 0x11c40f82b71152) (w 0x12c0388049009a 0x2294456806d00de 0x2c14440414f823a 0x8042c581d50a82)) (q (w 0x1f643ed8a830f42 0x22c04680910d42 0x134023881f011e 0x1bc02580710092) (w 0x226415b88a900da 0x1afa0a7c8ad029e 0x21f443a8357191e 0xb840f782f105ea))))))) (q (q (q (q (q (q (w 0x229415b88a9029e 0x384454411d823a 0xd5c67a40e1856e 0x2a8443a414f8512) (w 0xacc15c82fb016a 0xa245e781b1011a 0x22a410081d51102 0x207c047808b056e)) (q (w 0x1c4024804d008e 0xd5c036806f0096 0x22a451280e110fa 0xa4462a40e1856e) (w 0x1cc0d082768403 0xb8402381f71646 0x2204178887d03de 0x38417a887505d6))) (q (q (w 0x472023c2b71152 0xd0c50440738656 0xbc443e82e100e6 0x21d40cc82eb1102) (w 0xadc45480e105ea 0x38655b859080e7 0x24403988990a9a 0xadc454811d011a)) (q (w 0x7ca023c0471122 0x1652039cb15038e 0x12341e7841d07b6 0x4cc03580db1b26) (w 0x70c27f8041032a 0xf240b4411d838e 0x5a644688890d36 0x22440b4811d1a4d)))) (q (q (q (w 0x476023887903ca 0x1cc08e80b505b5 0x1ce02388790512 0x4041b7832b1159) (w 0x21f402388790256 0x2faa039c2e100e6 0x175456183db0bc2 0x228444e81e90b42)) (q (w 0x22c048862b0c62 0x406313804710f2 0x22b41bd8cdf055d 0x2b9c5ff86270202) (w 0x229434d87d9176a 0x11c43c819900e6 0x21e427a814e80e7 0x2a6c3e3411d808e))) (q (q (w 0x47443e41958cfa 0x1ce039887505e6 0x47604780910329 0x11d430783e11141) (w 0x656452808f0122 0x65414283570469 0xb9c176887d10ea 0x11c43c80731102)) (q (w 0xd5c04a87fa80e7 0x70e0238879032b 0x7962a0854d16ed 0x13bc1ed8bdb1111) (w 0x3e42508be909ba 0x7944488895111a 0x2c14456854d0a8e 0x3820f2c0910a82))))) (q (q (q (q (w 0x794070c08d0122 0xbcc43a82e71102 0x22640e181ef90fa 0x4045ff41c380e6) (w 0x1afc30684748203 0x70c452808f0122 0x70c1ab81ee8387 0x402039c0731132)) (q (w 0x4065718bb515ce 0x2a7408c80b515fd 0x22c04686a30fb6 0x11c43c82f900e6) (w 0x1a820e1c8750512 0x22c04883c90822 0x1cc34f41ef80e6 0x150c2a6842c83e7))) (q (q (w 0x9de1ab8c38846b 0xd444481ef111a 0x21e417c82890386 0x14a416241c3808e) (w 0x30c2a0888d160a 0x23404881190b22 0x70c43e80730116 0x1642157c7a1153a)) (q (w 0x244157887503ca 0x1a7c3ed87a1011a 0xd3c32541e580e6 0x79444c804710f2) (w 0x30c3a3888c855f 0x2340dc88750232 0x46602388790116 0x1cc08c81011149)))) (q (q (q (w 0x1f6c54e81c310fa 0x4041b7832a8203 0xabc45681e51132 0x10c2080c0730d42) (w 0x79444c83e10d72 0x12c0808291110a 0x1bc036804d0092 0x8d4070410180e2)) (q (w 0x22642a18b088233 0x70e18b8b968373 0x79621686bb1109 0x2545838029073d) (w 0x2292014c5e7050a 0x1f645da80290cfe 0x22b435f860d03e6 0x21e404780910d6a))) (q (q (w 0x1aec2164029808e 0x1f645da8bff0c62 0x123a0f9c0730d3a 0x22942f382850e96) (w 0xd6c023887903e6 0x70a014c0290e6e 0x1e842c941c3850a 0x192444c869f0fb6)) (q (w 0x11c43c808d0122 0x1d9c45641f380e6 0x2ed433e86270c62 0x7cc452869d0fb2) (w 0x23c0488029110a 0x194c11e402980e6 0xe4a0f9c3951066 0x12442f0864d04f6)))))) (q (q (q (q (q (w 0x178420d84310592 0x11c43c8029113a 0x134037804900da 0x327211ec04b00e2) (w 0x1a7421887d90c1e 0x24402585cf0b42 0x1bc036804d0092 0x1784039808f00e2)) (q (w 0x11c43c8029113a 0x23c313811c811f 0xcaa047c23d114a 0x193409088ad0a32) (w 0x189c08e88a50846 0x1a442d085a50b46 0x224450e8ca107ee 0x227404788990232))) (q (q (w 0xa602388790052 0x80c27282e909b9 0x103c44683db1762 0x22c046809103de) (w 0x2244014888900e6 0x1f6c2a08ae7153a 0x1cc34f80e10fb2 0xa40b4408b8232)) (q (w 0xa604588990a66 0x220403989fd0d99 0x22e01481cd0202 0x4044408add0051) (w 0x22c45686c300e6 0x1f444d0811d0c4e 0x2292045c0730d3a 0x792047c08b188e)))) (q (q (q (w 0x2204047888506ca 0x268401481cd0202 0x23e039869d0fa2 0xdd440f8b51058d) (w 0xa40e6807303f6 0x1b403780710092 0xe1c456804b009a 0x1ac404588a5011e)) (q (w 0x1c4024808f0862 0x12c026806d00de 0xa418c88a88053 0x21e2039c04710f2) (w 0x22a4039804703c2 0x170c60340738052 0x2224539888d0792 0x11c43c83190d5e))) (q (q (w 0x332045c0291152 0x227c440408f82a6 0xa404788a8819b 0x8ec0668888811f) (w 0x23c44c82350bfa 0x11c43c808d0122 0x1c4024804d103e 0x2244036806f0096)) (q (w 0x22c4468023114a 0x22a40398005112a 0x9f444c40058052 0x2234002817b0bfa) (w 0x134039881f008e 0x1bc02580710092 0x2294045889100da 0x1601488a90046))))) (q (q (q (q (w 0x157444480170371 0x1acc45681531132 0xa4454804710f2 0x1240268073103e) (w 0x1b4037804b00e2 0x16002808b1122 0x22a400282951129 0x72c41a40058052)) (q (w 0x2574011895e802f 0x11e2f3898a8053 0x19b438986bb0051 0x1afc01183471246) (w 0x18bc47840498c36 0x14d431082b48097 0x7a465982f91956 0x280c5f1404d8512))) (q (q (w 0x20f45f882ef0376 0x1b62f185e5109a 0x2fc417783511071 0x1b42db883d0bde) (w 0xb401884ca80db 0xc44ce406f8a9a 0x2172038c86d005e 0x155c2a1809302a6)) (q (w 0x20e4203884480e7 0x23635a88488117 0x22a047c69b10d9 0xa4a045c2f505d6) (w 0x28ec5f74091860a 0x38620180cd8d36 0xb0a080c6b710c9 0x4760178119805a)))) (q (q (q (w 0x2e8417e8a7313a5 0xbc01687928243 0x1c45d088390c02 0x21320b4cc6310aa) (w 0x13b40d888511406 0xbf4558812114e6 0x16dc41e8169108a 0x2a943dd8c6310aa)) (q (w 0x1c44208d990f66 0x29cc5ee88508243 0x2ca4189884d02d3 0xac01888410242) (w 0x1ddc631885500e2 0x5a2090cd990f72 0x2154038802b0062 0xc1c1c4416998c6))) (q (q (w 0x5a4426417b85c2 0x318c42a817b0d5e 0x18043dc877700e2 0x20e20b4cd990f76) (w 0x1b45f882ef08c6 0x1bac0908169107a 0x36643d987bb154a 0x1b60388c6310aa)) (q (w 0x11f2038c5df0875 0x2104038883d05c6 0x46c2788ba1108a 0x2184017802b005a) (w 0x268408e407180da 0x20e41778bf10e5a 0x2d1c428411b80e2 0x46c422830314e6))))))))) (q (q (q (q (q (q (q (q (w 0xbbc5f8872f154a 0x1c441c8aaf1082 0x1b44308bc1109a 0x16c23688588237) (w 0x21a45a78865164a 0x1dcc1878a41154a 0xf24010840d1082 0x13a4271885d10a2)) (q (w 0xac018883d0236 0x1b44308bc1109a 0x218453d80711072 0x288c5fc402180da) (w 0xc41e4840d0ee2 0x8442a88510056 0x1c606e887080b7 0x2fca06ec02310d1))) (q (q (w 0x54c42c885d00e6 0x215401680310156 0x37606e84030042 0x14a408dc6b310b1) (w 0x16e06e887100b6 0x2134036806110c1 0x1534038406180b6 0xb401884c905a6)) (q (w 0x20e418d884680e3 0x21045568851167a 0x16c42685dd143e 0x16e3be806d10c2) (w 0x288c010806f10a9 0x186030885d00b6 0x2ac42c80730995 0xb4018806110e2)))) (q (q (q (w 0x16c511802110aa 0x84356886c8043 0x13bc079405b8982 0x2182030c5e107ee) (w 0x2652037c06d08a6 0x1ce1fb85e10612 0x1cc42683c915c9 0x218401580310ac6)) (q (w 0x2144010886d00da 0x21a2039c05b10aa 0x21842ed85e1019a 0x336010886d00da) (w 0x37601080e110d9 0xb9c35089a30711 0x1b5c41c82d7108a 0x16c42a806d10c2))) (q (q (w 0x84436806f1082 0x1cc42e80cd10a2 0x21b41788a3280e7 0x386039883d0042) (w 0xbc40708a290711 0x21b40368861053a 0x20f402d88550042 0xdec04540e180e6)) (q (w 0x2db2045c02110da 0x293425880b50512 0x214453581b10fa6 0x215407088410116) (w 0x1cc41e802b00b6 0x1a8c017802110da 0x2154010886d0116 0x2104039883d00b6))))) (q (q (q (q (w 0xb406f405b81c2 0x16c42282eb005e 0x844368073107a 0xac0188bdc80b7) (w 0x1f444d081188063 0x15cc08a4073805e 0xb41b784071072 0x7fc0d887db153a)) (q (w 0xac01787d91506 0x21c40468073108a 0x2fc4420407380b6 0x1a743ec8a8300e6) (w 0x46a039c02110da 0x211441c8841075a 0x1cc17582f505e2 0x84436806d10c2))) (q (q (w 0x21b4356805b10e2 0x84047405b8042 0x184018884c80e7 0x1f445738a230dda) (w 0x214403688610fb2 0x1ce039805b107a 0x9bc1ae889301f9 0x22e1fb85e105fe)) (q (w 0x213404584df1089 0x1f4457389a10062 0xb434d86ad0fb2 0x20f40368861005e) (w 0x21b4039883900b6 0x2112018c8510042 0xb406783d301be 0xc4010886d005e)))) (q (q (q (w 0x84519886c80b7 0xb41e9836c80e7 0x2d454f408d805e 0x16c41c8073011a) (w 0x84436802b005a 0x22c0388854805b 0x3743e8884d1446 0x21843a388690d3a)) (q (w 0x84436803100da 0x16c18a883c80b7 0x84436802f0056 0xac03983888057) (w 0x132015c02d1082 0xbcc422884106ae 0x21b4036886105da 0x267c038402d8042))) (q (q (w 0xb9c42282d710aa 0xb441c806f1082 0x21b40368861019a 0xff4422402d8042) (w 0xbc417588391082 0xac016883d05ea 0x86018802110da 0x1494402810110b1)) (q (w 0x86018802110ba 0x9da015c6d30011 0x12c4469402d861a 0x2d401a802d15d6) (w 0xe32016c30d15fe 0xbe2488c3500f6 0xeac1d182650739 0x123424480031b7e)))))) (q (q (q (q (q (w 0xd414588d1061a 0xa2c6ce40318332 0x16e0678258809b 0x160a036c5b50d2a) (w 0xbc2b4838b0306 0x66461a807b073a 0x9242bb402f89fe 0x1c635f806f8746)) (q (w 0xa2c1868525005e 0xd5c01a80310332 0xc601a804c805f 0x348c0c9824707b1) (w 0xc341ab83a90d7e 0xc4471804d8156 0xd4016802f00da 0x13e40268dbe8063))) (q (q (w 0xa2c468802f0062 0x36f2016c035005a 0xa2c6c484ad009a 0x161401682eb006a) (w 0x1a5427c805a805f 0x335c03840318b6a 0xbc483804d8332 0x240401a830d06ae)) (q (w 0xbe01682eb0062 0x1a6c3e98a4d0ad9 0xbac480802f061a 0xd5c0178cf1005a) (w 0xd4186804c805b 0x1b4678402f86ae 0x33c0368afe809b 0x249202dc30d09f2)))) (q (q (q (w 0xedc50b406d8d76 0xa2c57f80b508ae 0x1a743e98a4d07ae 0x1c6016805b061a) (w 0xea2039c4f90099 0xc44113407b86aa 0xaec145828d0b6a 0xd5c186845715fe)) (q (w 0xa2c22b8afe8117 0x1f4c526808b070e 0x22e01a830d0d3a 0x23601680710d62) (w 0x247c1458b3b15fd 0xc3404689410d6a 0x1ff401680710116 0xd4c026402d80e2))) (q (q (w 0x1c401684f90a4e 0x7440ed88da805b 0xd5c017807a809b 0xd401680ab00b6) (w 0x15dc037800c805b 0x1eac015400d86ae 0xbe19681228057 0xd62f085a10531)) (q (w 0x7c202dc0ab08dd 0x15fc22780810026 0x18b2038c60b08e6 0xea2038c0711ae6) (w 0x57203dc34d185a 0x7aa045c7c1089a 0x13ac049408d8686 0x840028632811f))))) (q (q (q (q (w 0x33e00289b8819b 0x1bea02bc00500ad 0x8404e40dd800a 0x144c7409d800a) (w 0x8450c40df8042 0x3ce010871e81c3 0x3f601080050781 0x1412080c0051831)) (q (w 0x840e741158042 0x1412e4119800a 0x1400e411b8042 0x842f5401d8042) (w 0x144db411d800a 0x48e00281d68243 0xf7a0aec00519f5 0x18fa0b4c021000a))) (q (q (w 0x39a0bdc0050042 0x331a073c021000a 0x1401c41b9800a 0x840028c5c8073) (w 0x140108642839f 0xce002803283a3 0x139a0ebc0210971 0xb2a0f0c021000a)) (q (w 0x1413541e5800a 0x84002881a83d7 0x7ee0028aa683df 0x160108005007d) (w 0x243a010c6b30125 0xfe53188e11622 0x242a0ffc6110071 0x89e4bb88f505ce)))) (q (q (q (w 0x21417f82cf0e65 0x8ee0c08494846b 0x8f635f853b0e6d 0x1dfa123c2890915) (w 0x35a0bac1750492 0x2ba40ba40d7824e 0x5d60c18c16824f 0x96645f85431181)) (q (w 0x248a12ec15f141d 0x996055895f0d76 0xdd42fb85f90d99 0x99635f821504ca) (w 0x35fc19885bd0541 0x2ac056426b8156 0x25a056c26512ee 0x25e1bd847905fe))) (q (q (w 0xa9a132c323052d 0x256422585a10cb2 0xebc2ad831b03e2 0x5540ad88d70aee) (w 0x201410a861f017e 0x2c447783470046 0xdbc48283610c1a 0x10f41b883730012)) (q (w 0x257c04c80a708b6 0x133c13886e0817f 0x28b436685ab08d6 0x54c011837b160a) (w 0x6260c48b7884df 0x81c0a9837b030d 0x6245e94187802a 0x2fc00a808e8313))))))) (q (q (q (q (q (q (w 0x1a6435583e10a0e 0x256c18c8109095a 0x2794394895d169e 0xd144958b310f06) (w 0x6c4215408f8186 0x24140718d110246 0xf1405a80b90182 0x2e742628a911442)) (q (w 0x69440b84af0962 0x306599878d0a2a 0x24ac1e482550b5d 0x69406089490d5e) (w 0xa404788ef0626 0x1c8449540c18d32 0x23c47783130d5e 0x3043ce86990052))) (q (q (w 0x258c49540c192b2 0xa406089490bfa 0x256404788ef0d32 0x150428180988183) (w 0x2c402281170182 0x23bc0ce808f11de 0xb0435540b1811e 0x23bc18980b112ae)) (q (w 0x14045ad408f811e 0x2522058c08f117e 0xa3c5dc89590bfa 0x1a6401480b112ae) (w 0x23c45f87d51256 0x24ec14380988053 0xfd4379408f8052 0x256c1378361120a)))) (q (q (q (w 0x121c04988050b82 0xc64539894907c6 0x22fc04788ef0b0a 0x24ac011895d09f6) (w 0x2564014893b0aba 0x1aaa047ca790bbe 0x23c4ab84f30632 0xffa014c0291276)) (q (w 0x24c2c28699017e 0x340ad83a8811f 0x36011830f06ae 0x24c04c802714a5) (w 0x32047c08f12ae 0x360a98a0b024e 0x1bc482831b08b1 0xea430f815b012e))) (q (q (w 0x3447781530d7e 0x201449d80290046 0x140c2a080151292 0x22fa011c08f0132) (w 0x241449589dd06a2 0x113424f81870e9e 0x150401188730e6e 0x54281893b1292)) (q (w 0x344778099100a 0x36047802911ae 0x49408381770269 0x2ac10e40159436) (w 0xa6178805c8047 0x1764bc881912f9 0x1be12d816b03dd 0x18b2047c37f037d))))) (q (q (q (q (w 0x4fc199409784d2 0x96012846a8163 0x1ce205fc1bb0fed 0xc5c2ce40c18022) (w 0x49e32f846a81c7 0x34ac0aa81a301d1 0xd3414583a900f6 0x181c19286be80f7)) (q (w 0x194c30d89f108e6 0x3a61c283830012 0x62209ac1511609 0x2ac3f841518b42) (w 0x1adc48541539216 0x131c072825882b7 0x1a7c3e88a230986 0x13720c3c49b0406))) (q (q (w 0x62605083f70946 0x119451e87451851 0x1f4451187d9176a 0x8e422280ce833b) (w 0x37a0d2c67d0cf2 0x69433e85b908be 0x66c0b982cc834b 0xbdc14482cf0732)) (q (w 0x282c126874c82e7 0x90c04383868337 0x66c505877b010f 0x1984004419b87c2) (w 0x7be41283ab0316 0x25244828b9d117d 0x3261b880c8843b 0x1dec29b83590431)))) (q (q (q (w 0xffa10cc5330a72 0x62c2cd4239868e 0x86445f425587c2 0x257c17882f311ae) (w 0x9660cd88ef001a 0x24ec45f83c91aa9 0x344af85330432 0x280a10cc19b11de)) (q (w 0x6ec299893b148a 0x257c12c821911ae 0x8660cd88ef001a 0x2dc445f819f1209) (w 0x189c3ec89e70dae 0x23bc006895f04aa 0x17644ac86a10336 0x24ec1ac82830d1e))) (q (q (w 0xbc424885330ef6 0x86449583b111ae 0x344af819b11de 0x60c23d80088337) (w 0x19040cd418384e6 0x14e436f84548337 0x67c0fa83fe833f 0x47c5968386833f)) (q (w 0x67c4b08255105a 0x7d61a38c80833f 0x256c0fa8599073d 0x1b242b482670cbe) (w 0x67a0fac19f04aa 0xd1c1eb42198b32 0x9541c68267073e 0x86610c81f5033e)))))) (q (q (q (q (q (w 0x18dc333802707ad 0x9540cf847b0432 0x67c0c1819b03ea 0x12cc1c3402784aa) (w 0x5ac0b784c48337 0x5be3d8895a82d7 0xdec33481810269 0x5f43f78c80833f)) (q (w 0x256c013837b026a 0x2c14012837b16f2 0x7d61e4893a804b 0x1ee1c3874700f5) (w 0x11aa015c82d0055 0x1ea015c02b0bea 0x1dfa03dc0270be6 0x258402d86bf010e))) (q (q (w 0x1ec03e86b10362 0x344af80270be6 0x1dc4ad407b86ae 0xc2c0e4407b80f6) (w 0xd0c14582b9056a 0x3204402895a80fb 0x2fec1038078810f 0x32044ad83d700f3)) (q (w 0xd8c02689a48393 0xb9c0b48c99008e 0x2574228861b0c8e 0x256c49585b7102e) (w 0x294c4b089491902 0x255c043893b0392 0x1ec4778919004e 0x5a2026c00d12be)))) (q (q (q (w 0x1a6c3ec89e70c6a 0x73403188d682d3 0x189c06f85bb03a6 0x4d436681630302) (w 0x5a4482837b160a 0x6e44f38a231442 0x1a6c3e987d90fa2 0x25245298961009a)) (q (w 0x205c043893b0392 0x1ec477802712ae 0x257a026c00d12be 0x1341e4800d159e) (w 0x134086893a809b 0x14f4121826a809b 0xdd435f877f0a76 0x21e3a38347100a))) (q (q (w 0x201402685b70b36 0x6e412d80de821b 0x205c0b580cd0b76 0x134190807b11de) (w 0xf9c3ec89e70fa6 0x255c34d87d11446 0x43449d8949004e 0x15ea066c00d12be)) (q (w 0xdd459686cd09a2 0x28dc05b4135868e 0x134066813512c2 0x257434d87d11492) (w 0x336013800d12be 0x25841ba85811659 0x9c066895b0d62 0x29a066c04d0b6e))))) (q (q (q (q (w 0x1b342bd8bb30d06 0x6e61a383750d9e 0x25841a3868d08a9 0x13406681b90393) (w 0xac0e440cd804e 0x6aa0e4c0cd009a 0xea434680951aee 0x19da04ac0d9068e)) (q (w 0xbcc0898587187e 0x13bc06d88bf09ee 0x24ac1ed84d509ba 0x2aac5268bab1592) (w 0x1f644f38bb50fa6 0x257c34d87db153a 0x24ec0138957001a 0x25844ae85410c62))) (q (q (w 0x142c09081a481b3 0x1cac482836916e2 0x1d5c1a0810f117e 0x96c6778ba501ba) (w 0x36405b85bb152e 0x2b1c4b084a30c62 0x1ec477881700f2 0x33402683470642)) (q (w 0x2ed43e98a4d154a 0x1f4452487d913ce 0x257c0e4895d0d36 0x24ec0138957001a) (w 0x17dc1d44079821a 0x1b34596846b04da 0x13403c859b068e 0x1e60668027021a)))) (q (q (q (w 0xd841a3868d016d 0x2a5c63980fc816f 0x7640ed80b70aa6 0x268435882bf12b6) (w 0x2a945268aab1492 0xb9c34f87d30fa2 0x3244b0890508ba 0x1e41b0837506de)) (q (w 0x205c026810d1276 0x1ec477802712ae 0x269a026c00d12be 0xd84064832d039a) (w 0x8ac44b40798b42 0xa5c1998331027e 0x104c28740b7958e 0x8a42ff82650efe))) (q (q (w 0x5e407b8333066a 0x7342ea85d1005e 0x1a7c3e889a10586 0x168426a84dd01b6) (w 0xbe56384a305ce 0xbc1fd83f9016d 0x23bc01382e700f2 0x2564006895f00f6)) (q (w 0x272a017c347009a 0x3361488ac70946 0xd1c017890506de 0x9c4ab8a470a82) (w 0x330206cc04d12b2 0x18c06580ff196a 0x7a419682cf08ce 0x3641ff40638b42)))))))) (q (q (q (q (q (q (w 0x1344ac8bd312c2 0x2afc35240d98a82 0x3642cd40dd904a 0x1344ac854101ba) (w 0x25640888a5281b3 0x128c15840fd809a 0x1ac4066895a81ff 0x22bc48c836f068e)) (q (w 0x1344ac80dd12c2 0x2464017859a819b 0x258406689050d6a 0xbe026895901ba) (w 0x1ad448c87470129 0x256406e8961004e 0x52c1514095809a 0x79461d40cd829a))) (q (q (w 0x120404e80cd01c2 0x2aac552829b0b1a 0x1f6c3d082530fa6 0x1f4452489a106ce) (w 0x205c4ae82e70d3e 0xbc4a4802712ae 0x256406c80dd12c2 0x23bc006895f009a)) (q (w 0x73438b40cd80f6 0xafc21183db07da 0x2541b083731332 0x24643e889a1019a) (w 0x241417386b50d3e 0x344af807b11de 0x256406e896101b2 0xbe0178949009a)))) (q (q (q (w 0x235c04ac1bb0065 0x205c52983210222 0x2a9401780dd12c2 0x256434f87d31556) (w 0x257c03d88ef009a 0x3f446b40cd801a 0x258401780cd05e2 0x257c03d88ef01ba)) (q (w 0xbe0268959001a 0x24ac2ed872112b9 0x41c23b8c710ba6 0x1f6c3d0837f0306) (w 0x1f444d082bf039a 0x23bc4ab82e70d3e 0x2414006895f00f6 0x9c2608579004a))) (q (q (w 0xe1a066c04d12b2 0x15ec0c88251068e 0xc5c06686cd16f2 0x36ac1fa80d911ae) (w 0xb9c34f87d11342 0x23bc482800d12be 0x13042bc802500f6 0x1344ac8027005e)) (q (w 0x2de40b7895c819b 0x1a7c3e98aa514ee 0x15e4012890505ce 0x1344ac802f0982) (w 0x257c03d88ef004e 0x66a066c0cd001a 0xdd41bf810708ee 0x268415f81cd019a))))) (q (q (q (q (w 0x2414173869f0fa2 0xbc2608579004a 0x23bc013804d12b2 0x336006895f00f6) (w 0x9448282e71999 0x344af807b11de 0x2de44ad8a7712ba 0x1344ac80cd06c2)) (q (w 0x9c01784c10af2 0x9d4047821c81c3 0x235c0268959004a 0x256c070860f0cf2) (w 0x2de44ae86270af6 0x3341b08a770d9a 0x1f643e88bb51446 0x9448282e70d3e))) (q (q (w 0x23bc01384c10af2 0x2564006895f00f6 0x9601780d9009a 0x180a066c82508d5) (w 0x11ec239892b16d6 0x9c4ab857f006a 0x8346ab40e18b42 0x3f61fc85d5035a)) (q (w 0x6f43bf80051275 0x312c1148033036e 0x2aac5528ad9102e 0xf5c1a3869d0fa6) (w 0x256c031890505ce 0x258403d88ef0d62 0xbc066800d12be 0x944a4804d12b2)))) (q (q (q (w 0x41c5da80e0820f 0x2414173869d0fb2 0x23bc358895b00c6 0x2524066896100f6) (w 0x1344ac802f004a 0x136a070c00d12be 0x24ac4f7820b1696 0x32c401a82110fd6)) (q (w 0x9c4ab800d0afe 0x1344ac85a10cda 0x5dc07e80b6820f 0x1e456381070106) (w 0x1e8435a8919068e 0x2414173869d0fb6 0x189c2ba85a100c6 0x257c03d88ef01c2))) (q (q (w 0x3344b080d9001a 0x256401780251292 0x17c2031c66d009a 0xfe42e8831f17ae) (w 0x1fbc34a81a9073a 0x5dc0c0821b016e 0xd1c041837302fa 0x3344b0866d07fe)) (q (w 0x168401780251292 0x1f4c55287b112b6 0x344af82f10d3a 0x1ec477806311ae) (w 0x1c205bc04d12b2 0x11cc3f586e701fe 0x2dc2bf83fb08f6 0x2a943d8895b0b42)))))) (q (q (q (w 0xffc178869d0fa6 0x23bc013806311ae 0x2584006895f00f6 0xbc0128949019a) (w 0x2462031c04d12b2 0x235c4578b7b0eb6 0x344af807b11de 0xbc0128949019a)) (q (w 0x2eca038c04d12b2 0x258403882850472 0xbc0128949019a 0xf72038c04d12b2) (w 0x24aa05bc2850bb6 0x8dc3a385b303ea 0x2dec3e9860d154a 0x235c178869d0376))) (q (w 0x1c42bf8423016e 0x23bc013806312ba 0x334006895f00f6 0x256401780251292) (w 0x2144de400d809a 0x944a480cd001a 0x1344ac8027005e 0x1b))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,9372063014108468854892),(1,13691756725),(2,4464494900946049187844),(3,1540284404982276166),(4,13825851550),(5,1053952271551668296),(6,1785946),(7,981874339568910491),(8,954870335467126933),(10,4706073692590371789555169647337608),(11,12618581870393822855222),(12,153941828894725),(13,100063678734341),(14,2804202359321729925138),(16,17047691355),(17,17114595424),(20,66524010586132),(21,17114734807),(22,905323592807555193),(24,959377233696678041),(25,881506399723674387580610445316),(26,1058472919515340958),(27,136903023509662),(28,762604010232545086754993242116),(29,116560783286356),(31,1116992775226982457),(33,11275534473),(34,16711630906),(35,1085498367919333545),(36,16175161464),(37,1008923976355536948),(41,1585329197751689295),(42,61661895323431672513994820),(43,1842014031989407748),(44,15906726077),(45,9408920470160334815413),(46,76775645036595923336593464),(47,117658147291287),(48,1040449724912836761),(51,594281344819665946943241633928),(53,13691617436),(54,139650460008539),(55,2877975834164675797015),(57,959377234166456473),(58,12544740835510159867962),(59,1925301),(60,581901641863171716073820454967),(62,842272647664648340),(63,130307631521961),(67,140203169325243),(68,128656282968136),(69,8707921668562658607267),(70,842272648067367071),(71,1148514673345421465),(72,968374536541331609),(73,17047691390),(74,881506399723674387580610486276),(75,100067035119783),(76,2040042),(77,13020446739),(78,213860246470686),(79,1540282755445907475),(80,8523413693780588830883),(81,106663500800149),(82,586847658626514359212085313688),(83,1933499),(84,42373990401343590016781148455217520798),(85,2089179),(86,140204377079928),(87,1080992568462647392),(88,58639912860837070832418975),(89,136903896236219),(93,1540281106178695199),(95,11363577185613537157145),(96,532378296602710629000131305621),(99,72846340961476386118508697),(100,13825990843),(101,13020618931),(103,1769956437951479812),(105,108207716328594869120974906),(106,116558635663509),(107,14295916725),(110,17114652894),(111,215509513912350),(113,846773498311581849),(115,3813849393540614601613152230402033262247772164),(116,1148550411902771387),(117,10256632915856673923090),(118,10256777031044749778962),(119,12544740843204861665333),(120,810740300024061992),(121,2877899259225504448536),(122,69520835515162494309302425),(125,968380583385489559),(128,235231579674516340720154148868),(129,7896030720696392024215),(130,8892344063958369771673),(133,106398090135932982180126741),(136,127006143865001),(138,1765463286167887918),(139,17047691323),(140,32705069070835729072779648942522450199650622390276),(141,3136257270044453732370),(142,382843905034723349),(143,140203773485214),(144,22971398560786952654913540),(145,487303126865505672410533518177031822655492),(146,1008928926440472727),(147,1148549312391405783),(148,8781708649257959547050),(149,1085491218006483097),(150,8855256909476933795897),(151,15772426421),(152,1612358492499927119),(154,1148547112629878971),(156,15033172059),(157,873801142919995547),(161,986394983572717723),(162,112162870960277),(163,981891931754954907),(167,12282405028),(168,140203505025255),(169,140203437506614),(171,9408920470160737263799),(172,1008910231185637528),(173,128655075008566),(174,118790097390203799033257988),(178,1396146674501689375),(179,103372529486879834889445407),(180,2454451367624149532526646026215428),(181,188022327336991),(182,104466155454634),(184,131407411994782),(185,67707446803754949526552728),(186,122608902725799),(189,15384967396431199903765),(193,16040845503),(195,554661520684955454932303413303),(196,69823805010983479823114390),(197,17114710241),(198,7139687984254185796885952914972676),(199,15772328124),(202,16174719145),(203,128657088569428),(206,113945723119710774787432504),(207,77077286146198008763965606),(213,70729171056983362311127197),(215,8670987645271357694130),(218,7896026217644036898873),(220,1148550411164762299),(223,855780697566339225),(224,71335294173751263377039523),(225,1085478022457639065),(229,1008923976489754678),(231,25692219515670119061798916),(232,38085258972482823352860702),(235,7139687984254185805901948531187716),(238,70126220951325229083672742),(239,574473698879455158262861996185),(240,1878060423946084380),(242,1747458785141817348),(243,5030609577711801332004364750094486),(245,911231467481445165681302798340),(246,16175161548),(247,17114652897),(248,819750800968704162),(249,140203907621051),(252,4464472393944639283225),(253,22971214034791723016847364),(255,762604011376243219324985442308),(256,102816686727334),(257,14295916630),(258,8597029516245009211552),(259,17114685615),(260,1058450378587521197),(263,116560715538516),(265,70126220951332925597876386),(266,15772123292),(274,1053939631262097570),(275,9150639002940380889145),(282,846777347005030560),(285,1004402784475480215),(286,1933525),(288,103915862737067),(291,959370087005331609),(293,544997684500242511),(299,1396146674501820463),(302,101167217918109),(303,1396176911138742319),(304,8892339551011886981272),(320,132506923622569),(331,13020651699),(333,1585336894333050960),(340,17114685665),(341,933476914734918036279056326741),(342,1040453574143418569),(360,544996034964021289),(361,1540284404982276118),(362,873797844385079445),(398,8560329699924802691240),(403,571996610686721521227194974366),(406,8671010170416655884454),(407,12987079847173117632585),(412,15772328123),(413,628946386445522133719029514414),(415,11363577187812761837597),(421,7527113854721228750996),(423,1148518522240229545),(426,99517077889177),(431,131957100290205),(451,1917114),(455,131953878499419),(456,12618009845614806229017),(459,1144045712696983711),(469,17114603679),(471,1058449279075770522),(474,140202833797303),(476,140203504885943),(489,12282405012),(490,252565158334463871949644275778),(492,8855283933276875825312),(496,1925345),(498,819750800968704165),(499,1540287703919812687),(500,12027664488512367419458),(501,12027736546106405347394),(512,14295670937),(514,1531270607986565191),(516,65289410679062857581273236),(517,13208440776058034642985),(523,139650191286326),(528,100064014581814),(529,132507192058014),(532,1679548),(536,579387977797812130688010534940),(547,628938225310561788265973399605),(564,123159329726664),(565,140202699579566),(568,131957099724891),(572,130304880115896),(585,17114652887),(587,14228693186),(590,1040442027123564713),(593,14430134434),(594,67707668218725379429564512),(596,107603253436816251594113076),(601,1148547113099509926),(603,139653413290086),(614,130304879992992),(638,1062978719843999914),(651,846779546430947482),(653,107603031985791179437031477),(654,17114710175),(661,1085498367852232874),(664,1080995317913796767),(677,1053937981793280162),(682,1540287703517159503),(684,140203504967863),(687,132507192090782),(688,71032915271017248933298363),(690,1067476271284813976),(691,140202833535153),(692,140202833862830),(696,66526158331924),(701,1076483471210889374),(702,1040456322788008085),(714,66526292525078),(715,64382458077957500022702242),(730,13020602547),(741,8633832897761170505781),(768,3547447),(777,195720250761257),(780,103366375415972),(784,127008827957397),(786,16175161525),(794,1612350795918270511),(797,1080992568865448047),(804,132506252288169),(805,140202833535150),(808,1148521271354851497),(810,14295711871),(817,132506252148896),(825,1843386),(826,130307900022971),(832,1013414382045364377),(834,846815671782084846337718444090),(838,16175161532),(850,140202632396974),(875,66526158168089),(876,846779546632339631),(877,8855473082259450224692),(878,102816485245076),(879,15906726044),(881,140203705983159),(884,15839535285),(887,27985092676),(894,3514711),(899,3416411),(900,102816686710948),(904,3350807),(906,1013414382112473241),(908,552186547374797631666814910615),(909,1612349146650828835),(912,1585329197751713865),(913,3219787),(917,118210050842777),(923,1671357),(925,186922681212953),(931,1974485),(933,16175177884),(937,113262516822174),(947,17114710203),(950,71939794188730202729169068),(954,12986944728737325310021),(957,1843372),(959,1745068),(960,12988048112296238112800),(964,7969898756287098986646),(976,3514721),(977,107602220121856116385284149),(980,123156108107928),(996,7527100343922078220436),(999,107601113317211693811941429),(1007,1585320401457225797),(1009,8560329682881969725576),(1013,1040455773703495846),(1015,12550856858),(1026,1925333),(1031,116556353175557),(1032,1540282755446251587),(1042,17114652847),(1044,195720317870121),(1046,17114579103),(1061,67706856507945140240998552),(1063,58492968678424516077053820713075671044),(1065,819754098429468729),(1067,1067452629435916436),(1069,614090803816416128959495078054),(1071,131405465313438),(1077,16175079611),(1081,1941693),(1089,954870333856481429),(1093,117111410999368),(1095,104466155479210),(1105,131957302050973),(1111,2080827),(1140,8264997132316984983704),(1151,7379517383580169338937),(1175,130304208838818),(1216,139653681676340),(1218,7969961829224420925593),(1220,140202833797310),(1221,1085498367919587497),(1227,104466155479194),(1232,3383607),(1237,534854781291855223646099546248),(1238,57430913249739798144680103),(1248,107603032030833776471711840),(1250,1022421581300048022),(1251,186922681409555),(1254,131957100331120),(1255,8120729636),(1259,1585320400517308441),(1263,11437445230550160171049),(1264,22817710153),(1265,11437373172956122243097),(1267,3481959),(1269,8670987650768714547362),(1270,66528037658660),(1275,66526762426390),(1277,819747501359702073),(1279,1540300898059345942),(1283,12617996332615760011289),(1285,1933493),(1290,968391031363518614),(1297,3383639),(1301,1040449725718405270),(1316,3383679),(1318,3416405),(1320,382838957433856020),(1326,126457461932231),(1327,70124486750212318741995656),(1330,66526158291000),(1338,128657088274516),(1344,1693453527530406009),(1345,3481897),(1351,8191327264457543295155),(1352,22817710157),(1354,7010587002960048496790),(1355,186922681409565),(1358,3514649),(1362,3416421),(1365,3416373),(1371,2891897),(1378,1612358493171146790),(1379,1058450378654703779),(1381,1085495067304075440),(1382,2916357),(1383,8120868932),(1386,1585389670891126816),(1391,1585320401255981088),(1395,3481929),(1398,66526158290964),(1402,954862087989067925),(1403,66526158331940),(1404,1085471976418902185),(1405,855785096552456355),(1407,101167217918100),(1408,1085491220154228889),(1409,8302007703607811686536),(1410,17114579127),(1411,9408924972659309617328),(1413,846777897162416149),(1414,11476992165),(1417,139652271947882),(1421,855784546461147305),(1431,8120868884),(1436,195720318197833),(1438,186922681409561),(1440,206716306628633),(1441,855787295844130979),(1446,60755311598650549368701076),(1451,12618144956902162227225),(1454,195720318197837),(1455,195720251088973),(1456,1053958868621434964),(1463,463922444504834121),(1464,1612349146650828841),(1468,140203505017022),(1472,382836758209134617),(1474,100065961246871),(1476,1585320401255981136),(1477,12987016787981838770249),(1479,11363577186163292930073),(1482,100617059377302),(1486,1540282755446136857),(1487,508960090515742793),(1489,846779546229661850),(1491,66527836299334),(1493,8120868937),(1497,122608164405407),(1498,3481969),(1508,544982287914541075),(1509,102766664489433625011486805),(1522,8855473099851636269140),(1533,140203504885967),(1536,140203504623791),(1540,102265051635863),(1544,837761893560393765),(1546,1396146674501804054),(1551,102816485245081),(1554,15033426016),(1561,139653681234011),(1567,102770058352531977319915540),(1571,16175161531),(1574,128654940790836),(1577,139650057068596),(1586,103915929772194),(1590,1085498367852429514),(1593,1603450795893104685),(1601,1053959968133062742),(1606,8523224525002509721750),(1632,8781690634858913095846),(1633,968374537145335967),(1636,842273746773549206),(1639,860287595661549730),(1643,16175079605),(1644,594281344819634416248291901576),(1647,100617059377312),(1652,9150666023437828227180),(1655,195720653479981),(1657,1053934678895403045),(1662,131957099847792),(1663,13135225826743652696132),(1665,128655343738938),(1666,15704998015),(1669,13208377722364716572713),(1670,9371765743541136859193),(1671,837768498012176421),(1673,103371053621283938575827002),(1674,1080992565644075062),(1675,139654621249656),(1678,13873095594086592053374),(1685,99517749035165),(1687,139652205330516),(1692,1585320401456832537),(1694,8707921672961711890605),(1696,127007687352483),(1697,6936804533563976687785),(1699,1144030867007455301),(1700,131953878622320),(1703,128655075303478),(1706,544982288719847449),(1708,103371791617131180762841143),(1710,8265105217605241397306),(1713,123157785600096),(1716,108205576281092440699232308),(1718,81921737138244),(1719,117110539198617),(1720,954862088324022309),(1723,1085470876840091808),(1727,918838790138970266),(1733,810731503931039785),(1734,7822239241349198676025),(1738,116560715833428),(1744,1013413282063917209),(1749,11437526295343385714710),(1754,7010609525906256240800),(1755,846776247090700436),(1756,846777347407716521),(1757,1035932929870848162),(1760,103371791662201263306391574)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2173218 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x9632380e90d99 0x25fa013c3f30011 0x114491402f8126 0x18e010800c809b) (w 0x4ec19b40718166 0x22a03dc5a70bf6 0x2e7c494408b845a 0x24e4a8894b1272)) (q (w 0xde1c28383006d 0x22e19c80b30115 0x19d436f8155075d 0x1a4c03d408b8116) (w 0x25c667833480f7 0xca40948036816f 0x2cc03186cd0d96 0xce4045867500f6))) (q (q (w 0x197401b40638dbe 0x19d42fc83350042 0x3403186df02aa 0x1c2010c3390166) (w 0x8419b85f90ece 0xce433a86df02aa 0xf62010c099014e 0x68c2a54037840a)) (q (w 0x8435d804480c7 0x32038c0ab001a 0x45a03dc0ab0d76 0x86010804500e2) (w 0x11626a823b09b1 0x2a3c1f7823b1429 0x2ac00640718b6a 0x2e00589328117)))) (q (q (q (w 0x2661a482230a2d 0x1b8a058c2970161 0xe0414880ab0152 0x52040c081010a) (w 0x11343b640158082 0x1afc1ac87370d9a 0x9632380250c36 0x17c2042c0210bd9)) (q (w 0x844b840a98042 0x33601088c88167 0x251206cc02111f1 0x8428740e18042) (w 0x3f6010895281d3 0x25ea07fc0211269 0x8448741078042 0x43e010831e821b))) (q (q (w 0x1422089c02112ed 0x8441541178042 0x4ee01089688253 0x216a09fc02111c1) (w 0x8468b414b8042 0x5be0108d1c829b 0x20bcc02119d1 0x840f340018042)) (q (w 0x2b601080ac8303 0x89a01fc021007d 0x3e454a40218042 0x68e35a804c8337) (w 0x320d2c6b10225 0x60c26e41a98a42 0x1a4c06583f91982 0x32e0f48c8d05ba))))) (q (q (q (q (w 0x60e3ed87a10e41 0x3e404884a30195 0x6b6292800c8197 0x2ae05586b70019) (w 0xba078c0f1027d 0x363407041bd9a1a 0x74e40781288393 0x3f207fc8ff01fd)) (q (w 0x169405040fd836a 0x6e00d81288143 0x1f22065c3050195 0x168419641b58616) (w 0x76e439847883b3 0x2320f3c3570851 0x7cc0dc408d8516 0x7ce1bb8b1a8373))) (q (q (w 0x73a034c0690695 0x1784063401f803e 0x73e1d383d4818f 0x6aa052c24f0149) (w 0xc0407a416182c2 0xc6018807081eb 0x2942038c4ad01dd 0x13c0f540ef82f6)) (q (w 0x4c1fc8212809f 0x1284006417b8b46 0x7ae217800c8357 0x320fac4370019) (w 0x10d400642058ad6 0x8362b7800c8417 0x32108c52d0019 0x50400642138a52)))) (q (q (q (w 0x4f609e800c8283 0x3210cc51f0019 0x50c006421b8a5e 0x50e2888438801b) (w 0x3a0a3c511028d 0x144429f400f8a22 0x6e601581b8843b 0x582052c0650149)) (q (w 0x14cc2b2406580ca 0xc6270803082c3 0x214a027c051009d 0x362028c2e10e2a) (w 0x2e7437e87db0d46 0xe840cc82239166 0x89e2b4837d0a82 0x14411383170445))) (q (q (w 0xdf42a080d904f2 0x3132028c8e50ad2 0x22c368882d023e 0x35a4313818a8447) (w 0x7bc476805111e6 0x1f644f389890446 0x1441ba867280a3 0x23d4093813480a3)) (q (w 0x1b3404580510d6e 0x1ec47383750d9e 0x2040be800880a3 0x1b3c23d80510fde) (w 0x1ec47383750d9a 0x14434d80d880a3 0x214c095803e80a3 0x1adc220842680f7)))))) (q (q (q (q (q (w 0x1c44075809f0a26 0xfac3b5876f0e46 0x11cc0a1408188be 0x181430580130c3a) (w 0x20a204bc09703e2 0x2d844a1409f8c2e 0x7e05c801e81d7 0xba093c0ab0225)) (q (w 0x694017412b8d62 0x1afc10887368287 0x83410280088317 0xb54310818103e3) (w 0x1ac00680690132 0x1a5c10d82110b46 0x1a60d5828b1a82 0x18e28b8ba300c5))) (q (q (w 0x71404cc21100d5 0x8920c0c155001e 0x80436c839b1686 0x4aa0e2c36f0662) (w 0x18a100c113024e 0x86c04c420581aa 0x88e17280cc841b 0x28a112c6b70225)) (q (w 0x128c1dd40a3828e 0x4e00985a307f2 0x51e14e82f101e1 0xab44aa85430425) (w 0xab2113c96b0a82 0x25542708a2b0e32 0x1f7c0e78187140e 0x232c4fd8911044e)))) (q (q (q (w 0xef40d880730c32 0x33fc4f683570496 0x100c35888fb12d6 0x1f4c55281f7095a) (w 0x1f6c3d087d11446 0xa6c0de40738be6 0x11fc55b8b890116 0x73e01a8908830f)) (q (w 0x89e0868acf0391 0x1dd40c28b4d01fd 0x130c2c680b501b6 0x288c3d084b1098a) (w 0x1f4c3e887db149a 0xfc17082270d36 0x89e08688530392 0x1634115c1851795))) (q (q (w 0x214c170822a845b 0x8ae34d87d3149a 0x1dbc1e283e90b71 0x78402b89cf0cde) (w 0x120c25880c5053e 0x8b4115859308c2 0x29344f387a119de 0x1f4c3ec87db154a)) (q (w 0x200c47282e10d36 0x13bc01f80410806 0x70a02bc85301fa 0x1ec580810502ea) (w 0x167a03dc853007e 0x1d4c13c821f082a 0x26ac1f984d30012 0xb840cc8b0302fe))))) (q (q (q (q (w 0x41601f804109fe 0x57c25e8011092d 0x4627f8041083a 0x87c10b8145006d) (w 0x122400482790ea6 0x4401f82e1091a 0x4dc581817f020a 0xb8401f80410332)) (q (w 0x9fc3bd401189fe 0xfc17081990742 0x434429807b0022 0x3f40e582268023) (w 0xb8420484f909de 0xde0088907007e 0x201403dc6b70041 0x2cbc0e441058116))) (q (q (w 0x43401b80b5020a 0x15c06e8908806f 0x1e842c68adf0a82 0x22c086869b0fb6) (w 0x15c082890080af 0x6140968011120e 0xde0868853006e 0x217c0d0892f1315)) (q (w 0x70c0478b070442 0xb8401b82850bce 0x434429803f0082 0x36ec0c88422806f) (w 0x68457c83a3008e 0x10414285e70442 0x193c06340578386 0x179c142827103be)))) (q (q (q (w 0x24bc02b408f8386 0xa1411081a118ca 0xb842f381c30082 0x15e01f810d10a6) (w 0x31e01b84170435 0x36c1de8d6d1699 0x7240c389ff083e 0x3f42f0804105c2)) (q (w 0x6f434d87d11446 0x4401f8061120e 0x41601b810d10a6 0x13e44d5808319b1) (w 0x4402082e1020a 0xfc03085e100ae 0x5a041c10d10a6 0x1f44511808307b6))) (q (q (w 0x4401f80610d36 0x8200bc10d10a6 0xdc0de88050d62 0x20c57a80c08107) (w 0xb842778789026e 0x434429803f0082 0x1bc3634083818e 0x2924562813100df)) (q (w 0x1f643e886b513ce 0x3f40e5869b13ee 0x5c48486310106 0x4b40088037037a) (w 0x27da00bc10d00ae 0x18c456286b500de 0x8424081cf021a 0x29243d086b10b22))))))) (q (q (q (q (q (q (w 0x1f643e887db13ce 0xdc0de803f0d36 0x61402b812d120e 0x72c07e80170322) (w 0x1be08688530022 0x1352041c8051a9d 0x1f6c0d587a115aa 0x13bc23f869b0d66)) (q (w 0xa7c57640c190a6 0x31e08688e5139e 0x6f406380831201 0x30420e4083806e) (w 0x20c1de8ba707b6 0x18427789090c62 0x10400b818500de 0x241c01b81bd007e))) (q (q (w 0x15c09688530022 0x1ad42104011821a 0xd1c00bc8fd0d76 0xfe4f081c8806f) (w 0x2784480818f00f5 0x22c34d87d3149a 0x43401b801101fe 0x84402803e806f)) (q (w 0x293401b81bd0d62 0x4407f869b0fa6 0x82c3014011821a 0xde1ad80e28043) (w 0xfe13f824f1b41 0x15e07b84ef0f11 0x1b7c10d805118a5 0x1444c0801105ce)))) (q (q (q (w 0x1b7a037c01105ce 0x1ac435981130436 0x132041c1bd00de 0xe741ba804d8d76) (w 0x22c36f80590326 0x1ec03782e10106 0x36202cc0830116 0x1be00888530446)) (q (w 0xde14280370e95 0x29c02cc05900dd 0x14447d86b511ce 0x11a008c01105ce) (w 0x7ac035406f811e 0x1964010407b8c06 0x4402640218b42 0x20e02c80a70116))) (q (q (w 0x68a02cc0590d7d 0x20c0de8059068e 0x8646bf40118022 0x1661148d3d0192) (w 0xcda041c0ab005d 0x3634985a7001a 0x23e00684fd00b1 0x180a02bc19100ad)) (q (w 0x165a053c1f50b4e 0x30634985a90b4e 0xba063c6b30425 0x151c4aa40e38d66) (w 0x1acc61940f78a86 0x3fe359806c81fb 0x3572082c86b070d 0x2a42e6412d8d6a))))) (q (q (q (q (w 0x4c6259865703c6 0x22c0a986b71ab1 0x1a1448e41379446 0x16c457b800a828b) (w 0x54e35981ac8017 0x74203dc6df00f5 0x320c4a8417584be 0x33c0f28b5c82ff)) (q (w 0x7720c3c0df013a 0x16842f081e9093a 0x64e36b88ca831f 0x1afa0d0cd551195) (w 0xc10a41bd869a 0x1ffa001c21b0422 0x6dc002401b8036 0x2aac35a80058066))) (q (q (w 0x1a6c3e98aa519de 0x1ac119801e836f 0x86c10884af0962 0x166398004803f) (w 0x145c1c2800f0145 0x1dec1218857111e 0x1ba4045834d0516 0x34ac0aa80628147)) (q (w 0xd3414581bd0e96 0x2044202808080c7 0x1c1698b890216 0x1e25784b10a86) (w 0x20666b835f0145 0x3052051ca750115 0x37e38580df01da 0x3b62a481650b19)))) (q (q (q (w 0x54c4bc86b70359 0x245401d88d28217 0x24fc5f286b505a2 0xf8408541559202) (w 0x59659c89308217 0x2504475803b0f45 0x23745b8896c835b 0x362c07841bd9216)) (q (w 0x1a5c1fc804481e3 0x70e0d585a10ac2 0x8a413f81c1011d 0x86c10886df00d6) (w 0x2eac489408f868e 0x1acc04786b5122a 0x1ad468941c1818e 0x344a096c12d1446))) (q (q (w 0x1ea0e4c6b51aba 0x29c10d85b51a86 0xc2c1ab85a100fe 0x1fe358816480f7) (w 0x12a452680710075 0x70434d87d3154a 0x1c60e08387018e 0xa2c384820515fd)) (q (w 0xc2c682816586ae 0x1c606381c100e2 0x1d20e0c6b3011d 0x1f4c52680758d6a) (w 0x70406380110d3e 0x73e0fa81a88397 0x62401a8b8501f6 0xd60d580a10b42)))))) (q (q (q (q (q (w 0xec00d81b71301 0x33f406380110396 0x6e0e58d050396 0xc2c06381c102c9) (w 0x196c0f840a18036 0x7a01ac07b006a 0xd425b86310e36 0x1ad447e88b71a72)) (q (w 0x1c400d86b31b2a 0x1f644f387d3149a 0x1a6c6b187db0f42 0x4b4050810b018e) (w 0x42c050869b0fa2 0x358a00fc0a11a92 0x1cec0c3407b8a8e 0x18c431a85bb009e))) (q (q (w 0x2b3447e88b7123a 0x15442a98d950d6a 0x2a9400d80351ac6 0x279c5da87d3149a) (w 0x31c34d807b0fb2 0x42c03880a1003e 0x1a6c3e88a230392 0x2846a480a10216)) (q (w 0x6c0508d048037 0x82406a807c8037 0x236200fc28b132e 0x24f446088f1017e) (w 0x35c40194035920e 0x1f4c5558aa511d6 0x1a6c3ed8a9d0032 0x98c42580b6809f)))) (q (q (q (w 0x73c0584071935a 0x196c0b881f10282 0x70c56380710296 0x27ec08585a100f2) (w 0x2332038c1ab068e 0xb444794079967a 0x1e405f807b8db6 0x22cc04a88b080f3)) (q (w 0x13c038807900fb 0x645268aa50642 0x1acc4fd87db153a 0x1a6c3e98aab021e) (w 0xa2038c01b018e 0x239445a88cf0186 0x2fc47640299202 0x1c403e8b9d11aa))) (q (q (w 0x2a941908029009e 0x1f4451187d31556 0x1a6c3ed8a9d0032 0xc063801b13f6) (w 0x2fc45e40198d66 0x1c4025893911aa 0x1f4c55580350a9a 0x42c00d80c70d36)) (q (w 0x6c06380290032 0xd1c563801e8033 0x643598002803f 0x237405f88c48033) (w 0x26043e98aab0d62 0x2a9400c80c7035a 0xa600d8a810fa6 0xa448587cf11c9))))) (q (q (q (q (w 0x2a043e98aa50032 0x6ec0ff40298036 0x25d446f88f702f2 0x1f4c5558029104e) (w 0xc8400d89fb1502 0x18ec0de40298032 0x1a45ab894e806b 0x259446280350d66)) (q (w 0x279c51180c70d62 0x42c34e87d90fa2 0xa400c801b13f6 0xca00cc0191a9e) (w 0x3044014caa51556 0x22bc3e9880711ce 0x11201ac9fb1502 0xfe405480130832))) (q (q (w 0x1a5c2da831d03ea 0x12da009c1ab0b42 0x234435980130816 0x1a743ec89e70d6a) (w 0x6401a81c913f6 0x42c34e87d11446 0x6400b801b13f6 0x641c380191a92)) (q (w 0x84402c806a802f 0x6636f85a10042 0x5540db807b1199 0x1acc109821b0032) (w 0x1a743e98aa5159a 0x3427e401b8382 0x145c06481810d66 0x1b7c586888f011a)))) (q (q (q (w 0x361a38355183e 0x6c467809511c9 0x2a94555800d159a 0xc8400b869d0fa6) (w 0x34008401b8382 0x3600b81c10036 0x31c01d80051301 0x1f4c5528aab159a)) (q (w 0x3400883210d3a 0x1f4c552800a8037 0x35bc34d81b10076 0x5c00d802d183e) (w 0x33cc019400b801a 0x6e56686b11302 0x2a043e98aa51556 0x250201ac3210022))) (q (q (w 0x6c44f6893115ee 0xd40168c1f1ade 0x2e00680170016 0x237c3e981bb0051) (w 0x23dc359808f1502 0x2c41383210022 0x250c0d88af6801b 0xb44028c1f1266)) (q (w 0x33f40058017001a 0x3632a800b8016 0x1ad447380051229 0x2a945558acd001a) (w 0x2c008869d0fa6 0x360858c24800b 0x244c57b8b0b0ae1 0x2c32a86b5122a)))))))) (q (q (q (q (q (q (q (w 0x14186802d06ae 0x36d43bf4005802e 0x2e1b7834705fe 0x2aac55283210035) (w 0x1ea4005869d0fa6 0x42c00287ef100a 0x5c00580f0802f 0x1408587ef0f52)) (q (w 0x70403a400b8caa 0x2c34d87d3149a 0x22dc5c788e6802f 0xa60788d0f1a5e) (w 0x824359813d0131 0xd61b787ef0522 0x1400b88af0052 0x2c34d87d31556))) (q (q (w 0x36d457d82308017 0xa443d4816d046a 0xbfc1a3836f0fde 0x2c0028387002f) (w 0x22bc00d40298216 0x2aac005802901e2 0x2e34d87d3154a 0xa600280350ca9)) (q (w 0x63c48b832f1225 0x128c4c2403b8196 0xdaa022c09109de 0x245c363816b04b6) (w 0x5743ac80451aba 0x18c45d58ac51226 0xec069891d07b6 0x29345528807057a)))) (q (q (q (w 0x29243ec89e70fa6 0x1f6c3d087d11446 0xca01dc9150d36 0x2aac01d81471a1e) (w 0x239c34d87d3154a 0x3401a8301100e 0xa408580050016 0x15c5ca8026801b)) (q (w 0x32013c0f9008a 0x444681400d8d6a 0x36c0e68cc88053 0x1ac44b68dc1158a) (w 0x1f643e889e71446 0x14085872b0d36 0xa41c3800d0016 0x6a005c00d000a))) (q (q (w 0x2a945558981028e 0x34005869b0fa6 0x1acc106400b8d6a 0x6e1ab8db9001b) (w 0x2452014c36f02d9 0xa43598213165e 0x2d4144801b161a 0x14005814f07a6)) (q (w 0xd4490400b8d6a 0x33f400580050d6a 0x22bc04a40058016 0x6610d80188017) (w 0x6e00285f31625 0xee00080c3187d 0x2934008801b128e 0x23ec0b787d31556))))) (q (q (q (q (w 0x11608580051196 0x2b3c08d86bb0065 0x251c54b8b2f017a 0x2a94008882f0036) (w 0x5bc3e98aab149a 0x84c00dc00511f6 0xa942d68aec8097 0x163408a8592809f)) (q (w 0x4cc0c280db1b56 0x33c02780b50812 0x463986350c2a 0x20bc277806112e6) (w 0xcfc18b897d12d6 0x48202bc041124a 0x9d412b8a5f0466 0x5d433c405983ee))) (q (q (w 0x26843ec8bb5033a 0x36c60a40618fa2 0x2d40c8809d169a 0x7ec02780090f02) (w 0x183430b81e50042 0x17843f1805900c2 0x59c0b48a9112e6 0x24dc020805712aa)) (q (w 0x23c492833f13c2 0x444b5882f062e 0x2aac5268aa51222 0x26843ec89e70fa6) (w 0x1f6c3d087d11446 0x17cc4be88fb02de 0x12c4a3801b0212 0x6e0858005008a)))) (q (q (q (w 0x20bc00d800b11c5 0x1f4c5558aa50022 0x2e00288fb02de 0x6e4bc860f0001) (w 0x144be810b0016 0x25f4402801a8017 0xea00dc10b000a 0x6c4a38aab05e6)) (q (w 0x232c5a087d3149a 0x86085800511f6 0x255407b8cef109d 0x278454b8937004e) (w 0x48a01dc109105e 0x2b3c42783c50a9e 0x1e843ec89e7138e 0x29345488a970fb6))) (q (q (w 0xf9c3e98aa519de 0x11634d87d11446 0xec000860d0315 0x2a94005802111f6) (w 0x1f4451187d3149a 0x251c34d87db0f42 0x25f4085896b0036 0x51c04a400b800a)) (q (w 0x20bc00588e3115e 0x1f4c5558aa511f6 0x1b2005c0050d36 0x2cbc05a8aff0516) (w 0xc2c002801b128e 0xb46a3401b8016 0x2d42da84b51106 0x8440e381b50566)))))) (q (q (q (q (q (w 0xc2c1ab820d0436 0x1a6c3e98a4d128e 0x14005801b0426 0x26c00e89ec8037) (w 0x864028d4112f2 0x8201dc5a1035d 0x103c0fc83a7078e 0x121401e817b13ae)) (q (w 0x25f400589370152 0x1f6c3d087d915ce 0x288c1c889550406 0x238c175869d0fa2) (w 0x2444085896b0036 0xec4bc4021800a 0x80c01080730062 0x25ac4be839112aa))) (q (q (w 0x1f44511800b053a 0x238c175810b0d3a 0x16dc00289110036 0x8420088ca8043) (w 0x2c4a010c0050016 0x25f401089731a16 0xbac34e87d913ce 0x14488801b11c6)) (q (w 0xf940ec40218426 0x7c36e80c906e2 0xe444aa80b500da 0x25e44888a231196) (w 0x185c2a481d6803f 0x25cc00086350232 0x2e400e89ed003e 0xb41e288cb0e76)))) (q (q (q (w 0x2a4449b8acf00a6 0x25ac41789e1165e 0x2a943e8897d0016 0x279c54187d3149a) (w 0x1a743ed87a10fb2 0x244400d88e305d6 0x42c0028021128e 0x1f4c6a386ee803b)) (q (w 0x6c47182eb0d3a 0x1401089471222 0x305404f8100803f 0x278c548873b0b2a) (w 0x4c4aa8b9d01ca 0x2934552897d105e 0x1f4451189a10fa6 0x6c47182eb0d3a))) (q (q (w 0x7401089471222 0x2c00f802d1196 0x1cec0734013800a 0x251c417895502ce) (w 0x1a41c340318366 0x2d7c30983c50062 0x4c4bc805d13da 0x25ac00f802d1196)) (q (w 0x2934552897d0016 0x1f4451189a10fa6 0x6c47182eb0d3a 0x1401089471222) (w 0x152009c01d0216 0x7f42da81b10b5a 0x189c3388211014e 0x75430682d112f2))))) (q (q (q (q (w 0x4c4b980011a16 0x279c0108947003a 0xbac34e87d91506 0x42c488801b11c6) (w 0x6002897d0016 0x8fc12284fd02e5 0x25e406086df0efe 0xd5c12380d113da)) (q (w 0x53c0d882f707a6 0x4c59789468027 0x25f400083d3016a 0x6005810b000a) (w 0x1f4406e8541026d 0x424988050d3e 0x60c34f40058022 0x1adc445400b8022))) (q (q (w 0x2e000808b0016 0x2c2f084f90029 0x150409c8005062e 0x22c0f7849301ba) (w 0x21c1c340058002 0x440280050017 0x11dc09889ea800b 0x4d428e85e10012)) (q (w 0x7bc32b81510b42 0x4e06e8493104a 0x1a7c3ed87a11715 0x5600880930112) (w 0x253c6ac80410555 0x1adc3e88a231282 0x178409c869f02b6 0x150409c8013002a)))) (q (q (q (w 0x22c0f7849301ba 0x4e00280110002 0x1a9200ac0230001 0x6e5fd820708d6) (w 0x7ec31a833d1239 0x57406f401d81e6 0x2a5c076801d15be 0x760298bc9167a)) (q (w 0x7448180451211 0x2cf45528a9101de 0x6c09a820f149a 0x7600880510116) (w 0x2b3c35d811d0065 0x1440458a75165e 0x2a94566801d1556 0x1f444d087db0f42))) (q (q (w 0x1a743e987d913ce 0x5600080150022 0xaa44c48375070d 0x2a940d6820e803b) (w 0x33bc31a8430803f 0x25b454885550176 0x2a5c35b890b129e 0x279c511801d003e)) (q (w 0x1f643e88aa5149a 0x14404586a10fa6 0x400a82a90022 0x160028013003b) (w 0x6c1548135071d 0x11c4009c0010116 0x16000808b000a 0x2c1424981e9033d))))))) (q (q (q (q (q (q (w 0x113439b401f85fe 0x27141ce82410c12 0x4940bb81db05b2 0x11ec1dc8c01023e) (w 0xbfc1bd8b050d9a 0x337c0ac86508043 0x19942bd819b04f2 0x11ec00f80210a62)) (q (w 0x7e582837b0d9a 0xd3c5ca86810205 0x192c2b383b50756 0x4002837b003e) (w 0x25c3f58008800b 0x22c32b85a10a3a 0x172a00fc0dd104a 0x185c0c640218d6e))) (q (q (w 0x3ac54b847105a6 0x5fc11e8b9d03a6 0x8430680af1a2a 0x293451187a1003e) (w 0x1a843e987d10fb6 0x22c24980dd0a82 0x40288005028e 0x201400a8012803f)) (q (w 0x2c00a4013803e 0x11c400f80130002 0x4e000808b0026 0x4c0f782a90015) (w 0x4c0f7801d0002 0x4c15484710002 0x1dfa009c0010116 0x240bb823d099a)))) (q (q (q (w 0xdec366847b104a 0x28c0008013160a 0x22c4e0851b000e 0x58c5bc85b7057a) (w 0x1b3423d88250012 0x2a940098b0506f6 0x288c3e98707149a 0x1a843ed87a10fa2)) (q (w 0x140a381ef0926 0x1fbc4e6800100a2 0x20945bc800902fa 0x2c141bd86cd08f6) (w 0x230a003c0010026 0x51200ac93f0dae 0xf6c03384a50d76 0x45c02180850b72))) (q (q (w 0x1f444f38a23002a 0x4d407a86a10fb2 0x15641dc88051802 0x189c02881470116) (w 0x2c141bd86cd08f6 0x1400380010026 0x140ab8386800b 0x160008013000e)) (q (w 0x1e505840102c1 0x228c4f5811f0d95 0x9740af86931b6e 0xdfc004837506ae) (w 0x282c18581db06fa 0x292004c001000a 0x2410e806b007e 0x282c045830b000e))))) (q (q (q (q (w 0x26000800503ce 0xc9c349857d0571 0x209406e8d411766 0x93412480d706ae) (w 0x1c17b8a0b0efe 0x400288050016 0x1dc00240078012 0x14000800700b6)) (q (w 0x4bc0408672800f 0x60008005000e 0xbc359808f0345 0x62004c001000f) (w 0x4017814d0d66 0x314362818c8017 0x2fc15289df0586 0x2aac3d0860119de))) (q (q (w 0x1ecc3dc87bb154a 0x2c05981d5158a 0x44086880501c2 0xbc09d81070252) (w 0x364004813f0376 0xd40a640098002 0x24005c001005e 0x401781a50013)) (q (w 0x4c00d81268027 0xaa411240138002 0x54c01740158116 0x4e0008013002a) (w 0x66359808f0299 0x4c1ab80ad000d 0x2b40a140078002 0x4009800706ae)))) (q (q (q (w 0x62c311820c800f 0xa0424980fd0027 0x351c0d0401d800e 0x71200fc8fb128e) (w 0x540174021868e 0x19240158153003e 0xc5c3314015800e 0x1d1c00a40238332)) (q (w 0x62a00ac0070046 0x8e003861b0d66 0x2a940c5860d00fd 0xb600886a10fa6) (w 0x29740d4821b1811 0x9840f884d709aa 0x5e0d582ff002e 0x80400b802d032d))) (q (q (w 0x7400380230d66 0xba00bc01501d2 0x1c0158017003e 0x179c56581ec802f) (w 0x9cc474401f850a 0x1cdc023833b072e 0x8e14285e71596 0x7c01186230019)) (q (w 0xac00e8015002e 0x7843e9400d800e 0x251c46582f30d46 0x524006802f11f6) (w 0x7c011860d0e96 0x74003802b002e 0xdc0c5400d802a 0x1c00686b3002b)))))) (q (q (q (q (q (w 0x44395806c802f 0x278452687d30d42 0x5400b8937128e 0x1c0158049003e) (w 0x9c0374015801a 0x7e3958386803b 0x7c017801114c9 0x7400b89471a8e)) (q (w 0xac0068037002a 0x6540038747000e 0x2ac0954007800e 0x62006c1130002) (w 0x13200ac6c10002 0x22c1548017826a 0x40038015005e 0x6600081a5002b))) (q (q (w 0x7600083570159 0x5408980190105 0xdbc57c40158002 0x8ba00cc2ff068e) (w 0x16a434681f306b2 0x11a4636852b0d26 0x64142868b008e 0x5200fc3e10c36)) (q (w 0x9e35980238026 0x157c1bc81bf0325 0x9400f894711f6 0xa1402487470c4a) (w 0x9c00a8019070e 0x2dbc03789368033 0x25ac4b980f7088e 0xa0430d894711f6)))) (q (q (q (w 0x1c3a38625004a 0x9c0118c33003f 0xe1a015c019002a 0x8c00f802b0372) (w 0x6600a80270032 0x7e0dc8025070d 0x54003801912aa 0xf840824007804e)) (q (w 0x692003c015000e 0x2e000802f0016 0x38406682ef1701 0x30044028b7901ea) (w 0x1b3423d8007027e 0x6ec1008b0506f6 0x4fc005801d01b2 0x4c005c001000e))) (q (q (w 0x5462380fe802b 0xe1c00ac00b004a 0x69c14182308033 0x1ea416f8d77073e) (w 0xa4010830100be 0xd1c1b787ef0522 0x7600580150032 0x2d0c6618065001d)) (q (w 0x35dc1cf82830462 0xa439580130f52 0xd1c1b787ef0522 0x2c00e80150032) (w 0xc8401c85b08017 0x3fc5528aab0796 0x1a8c0dd87d314ca 0x20bc47d88e3128e))))) (q (q (q (w 0x2c00880070d66 0x140098005003e 0x50c002c0050e8e 0x1c0248008800f) (w 0x141124007800a 0x6c00b40098116 0x14003808b0012 0xe1c3128062800b)) (q (w 0x1e00280010c4a 0x1c08980ab0286 0xd5c05680e28013 0x140018005000e) (w 0x1608280038012 0x14001c3e10005 0x14000800c800b 0x6))) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H2_R1_H1_R1.H3 := by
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
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z571 := (m.upC 11 1 [15, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z743 := (m.upC 15 0 [14, 13, 47] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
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
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1351 := (m.upC 26 1 [27, 24, 10] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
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
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1567 := (m.upC 30 1 [31, 26, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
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
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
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
  have Z2457 := (m.lowC 47 0 [46, 45, 43, 39, 15] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2465 := (m.upC 47 1 [46, 45, 15] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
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
  have Z3158 := (m.sepC 61 (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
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
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3735 := (m.bitC 44 1 (by decide))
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
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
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
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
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
  intro h32 h44 h50 h52 h58 h59 h61 h64 h96 h110 h114 h122 h123 h126 h128
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := posOk (f:=f) (i:=96) ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mpr h96)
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
  have good : Claims4 f s2173218 := ⟨⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3908,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R Z976 u52 52),Z1798,Z2745⟩,⟨⟨(R u71 Z311 71),Z3985,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1202,Z2019,Z2886⟩,⟨⟨Z521,Z4066,Z521,Z521⟩,(R u96 Z1407 96),Z2268,Z3384⟩,⟨(R u71 Z730 71),Z1573,Z2433,Z3710⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3928,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1003,Z1849,(R u126 Z2793 126)⟩,⟨⟨(R u65 Z396 65),Z4005,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1291 u25 25) u58 58),(R u121 Z2102 121),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨Z563,Z4086,Z563,Z563⟩,Z1428,(R Z2328 u125 125),Z3488⟩,⟨(R u65 Z821 65),(R (R u96 Z1638 96) u128 128),(R u121 Z2525 121),Z3762⟩⟩,⟨⟨⟨Z187,Z3947,Z187,Z187⟩,(R u70 Z1091 70),(R u6 Z1909 6),Z2823⟩,⟨⟨Z434,Z4024,Z434,Z434⟩,(R (R Z1345 u25 25) u59 59),Z2170,Z3211⟩,⟨⟨Z622,Z4118,Z622,Z622⟩,(R (R Z1505 u32 32) u62 62),Z2382,Z3563⟩,⟨Z872,Z1698,Z2621,Z3825⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3967,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1139 71),(R u7 Z1967 7),Z2849⟩,⟨⟨Z480,Z4045,Z480,Z480⟩,Z1375,Z2251,Z3328⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4139,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1534,Z2413,Z3632⟩,⟨Z926,Z1752,Z2683,Z3875⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3912,(R u65 Z25 65),(R u65 Z25 65)⟩,Z982,Z1806,(R Z2751 u125 125)⟩,⟨⟨Z315,Z3991,Z315,Z315⟩,(R u121 Z1246 121),Z2042,(R Z2907 u128 128)⟩,⟨⟨Z527,Z4071,Z527,Z527⟩,Z1411,Z2272,Z3390⟩,⟨Z746,Z1579,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3716⟩⟩,⟨⟨⟨Z88,Z3932,Z88,Z88⟩,Z1039,Z1879,Z2807⟩,⟨⟨(R u65 Z405 65),Z4009,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1296,(R u121 Z2109 121),(R (R (R Z3100 u122 122) u123 123) u128 128)⟩,⟨⟨Z568,Z4103,Z568,Z568⟩,Z1465,(R u126 (R u110 Z2361 110) 126),Z3500⟩,⟨(R u65 Z832 65),(R u65 Z1670 65),(R u121 Z2532 121),Z3778⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3951,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1099 70),(R u70 Z1935 70),Z2835⟩,⟨⟨Z453,Z4029,Z453,Z453⟩,Z1350,(R (R Z2195 u44 44) u59 59),Z3257⟩,⟨⟨Z633,Z4123,Z633,Z633⟩,Z1512,Z2386,Z3570⟩,⟨(R Z894 u114 114),(R u50 Z1707 50),Z2630,Z3829⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3971,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1148 71),(R u71 Z1988 71),Z2857⟩,⟨⟨Z493,Z4051,Z493,Z493⟩,Z1383,Z2255,Z3337⟩,⟨⟨(R u7 Z695 7),Z4144,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1553,Z2418,Z3642⟩,⟨Z933,Z1768,Z2693,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3918,(R u65 Z32 65),(R u65 Z32 65)⟩,Z990,(R (R Z1825 u44 44) u52 52),(R u50 Z2759 50)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3995,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1255 121),Z2054,(R u121 Z2942 121)⟩,⟨⟨Z544,Z4076,Z544,Z544⟩,Z1415,Z2276,Z3430⟩,⟨(R u96 Z771 96),(R u96 Z1616 96),(R (R Z2460 u44 44) u64 64),Z3722⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3938,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1053 u69 69),Z1889,Z2811⟩,⟨⟨(R u65 Z412 65),Z4015,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1307,(R (R (R (R Z2140 u41 41) u44 44) u46 46) u58 58),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z575,Z4108,Z575,Z575⟩,(R Z1476 u125 125),(R u110 Z2366 110),Z3510⟩,⟨Z845,(R u65 Z1679 65),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3784⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3957,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1105,(R u70 Z1944 70),Z2839⟩,⟨⟨Z466,Z4034,Z466,Z466⟩,Z1360,Z2211,(R (R Z3261 u125 125) u128 128)⟩,⟨⟨(R u70 Z661 70),Z4128,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u126 Z1517 126),Z2390,Z3578⟩,⟨Z903,Z1721,(R Z2644 u123 123),Z3858⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3977,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1155 71),(R u71 Z1997 71),Z2863⟩,⟨⟨Z503,Z4055,Z503,Z503⟩,Z1390,Z2259,Z3353⟩,⟨⟨(R u71 Z714 71),Z4155,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u96 Z1562 96),Z2422,Z3652⟩,⟨Z945,Z1775,(R Z2699 u114 114),Z3900⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3922,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z999,Z1839,(R Z2777 u62 62)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3999,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1261 121),(R u121 Z2093 121),Z3052⟩,⟨⟨(R Z553 u44 44),Z4081,(R Z553 u44 44),(R Z553 u44 44)⟩,(R u96 Z1419 96),(R u110 Z2306 110),Z3439⟩,⟨(R u96 Z784 96),(R u96 Z1634 96),(R u110 Z2465 110),Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3943,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1076 6),(R Z1900 u69 69),Z2815⟩,⟨⟨Z425,Z4020,Z425,Z425⟩,(R Z1320 u122 122),(R u110 Z2150 110),(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z609,Z4113,Z609,Z609⟩,(R Z1480 u125 125),(R u126 (R u110 Z2371 110) 126),Z3545⟩,⟨(R u50 Z858 50),(R u65 Z1685 65),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3791⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3961,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1120 7),(R u70 Z1950 70),Z2844⟩,⟨⟨Z473,Z4040,Z473,Z473⟩,(R Z1371 u123 123),(R Z2220 u123 123),Z3318⟩,⟨⟨(R u70 Z673 70),Z4134,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u126 (R u96 Z1522 96) 126),Z2395,Z3608⟩,⟨Z913,(R Z1745 u114 114),Z2679,Z3862⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3981,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u96 Z1194 96),(R u71 Z2003 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z510,Z4060,Z510,Z510⟩,Z1403,Z2264,Z3376⟩,⟨⟨(R u71 Z723 71),Z4161,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u96 Z1566 96),Z2429,Z3660⟩,⟨Z952,Z1786,Z2730,Z3904⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3909,(R u65 Z21 65),(R u65 Z21 65)⟩,(R Z977 u52 52),Z1799,(R Z2747 u125 125)⟩,⟨⟨(R u71 Z312 71),Z3986,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u96 Z1204 96),Z2025,Z2889⟩,⟨⟨Z522,Z4067,Z522,Z522⟩,(R u96 Z1408 96),Z2269,Z3385⟩,⟨(R u71 Z732 71),Z1575,Z2434,Z3712⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3929,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1032,Z1850,(R u126 Z2794 126)⟩,⟨⟨(R u65 Z399 65),Z4006,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1292 u25 25) u58 58),(R u121 Z2104 121),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨Z564,Z4087,Z564,Z564⟩,Z1455,(R u110 Z2356 110),Z3489⟩,⟨(R u65 Z824 65),(R (R u96 Z1639 96) u128 128),(R u121 Z2528 121),Z3763⟩⟩,⟨⟨⟨Z188,Z3948,Z188,Z188⟩,(R u70 Z1093 70),(R u6 Z1918 6),Z2832⟩,⟨⟨Z437,Z4026,Z437,Z437⟩,(R (R Z1346 u25 25) u59 59),(R (R (R Z2191 u41 41) u44 44) u59 59),(R u61 Z3226 61)⟩,⟨⟨Z625,Z4119,Z625,Z625⟩,(R u96 Z1508 96),Z2383,Z3564⟩,⟨Z873,(R u50 Z1699 50),Z2623,Z3826⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3968,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1142 71),(R u7 Z1976 7),Z2850⟩,⟨⟨Z481,Z4047,Z481,Z481⟩,Z1377,Z2252,Z3331⟩,⟨⟨Z686,Z4141,Z686,Z686⟩,Z1545,Z2414,Z3633⟩,⟨Z928,Z1754,Z2690,Z3880⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3915,(R u65 Z26 65),(R u65 Z26 65)⟩,Z984,(R (R Z1820 u44 44) u52 52),(R Z2752 u125 125)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3992,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1249 121),Z2043,(R Z2909 u128 128)⟩,⟨⟨Z528,Z4072,Z528,Z528⟩,(R u96 Z1412 96),Z2273,Z3424⟩,⟨Z752,Z1586,(R (R Z2457 u44 44) u46 46),Z3718⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3933,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1045,Z1881,Z2808⟩,⟨⟨(R u65 Z408 65),Z4010,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1300,Z2112,(R (R (R Z3101 u122 122) u123 123) u128 128)⟩,⟨⟨Z569,Z4104,Z569,Z569⟩,Z1466,(R u110 Z2362 110),Z3501⟩,⟨(R u65 Z835 65),(R u65 Z1673 65),(R Z2537 u114 114),Z3780⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3952,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1100 70),(R u70 Z1938 70),Z2836⟩,⟨⟨Z457,Z4031,Z457,Z457⟩,Z1351,(R (R Z2196 u41 41) u59 59),(R (R (R Z3258 u123 123) u125 125) u128 128)⟩,⟨⟨(R u6 Z644 6),Z4124,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1513,Z2387,Z3572⟩,⟨(R Z896 u114 114),(R u50 Z1710 50),Z2632,Z3830⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3972,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1150 71),(R u71 Z1991 71),Z2858⟩,⟨⟨Z495,Z4052,Z495,Z495⟩,Z1384,Z2256,Z3339⟩,⟨⟨(R u7 Z703 7),Z4146,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1555 u32 32),Z2419,Z3644⟩,⟨Z937,Z1769,(R Z2694 u114 114),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3919,(R u65 Z33 65),(R u65 Z33 65)⟩,Z992,Z1828,(R u50 Z2760 50)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3996,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1257 121),Z2059,(R u121 Z2943 121)⟩,⟨⟨(R Z550 u44 44),Z4078,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1416,(R (R Z2298 u41 41) u46 46),Z3432⟩,⟨(R u96 Z777 96),(R u96 Z1618 96),(R (R (R Z2461 u44 44) u46 46) u64 64),Z3724⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3940,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1057,Z1890,Z2812⟩,⟨⟨Z417,Z4016,Z417,Z417⟩,(R Z1317 u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z577,Z4109,Z577,Z577⟩,(R Z1477 u125 125),(R u126 (R u110 Z2367 110) 126),Z3512⟩,⟨(R u50 Z849 50),(R u65 Z1681 65),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3786⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3958,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1110,(R u110 (R u70 Z1946 70) 110),Z2840⟩,⟨⟨Z468,Z4037,Z468,Z468⟩,Z1362,Z2214,(R (R Z3262 u123 123) u128 128)⟩,⟨⟨(R u70 Z664 70),Z4129,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u96 Z1518 96),Z2392,Z3579⟩,⟨Z905,Z1741,(R Z2645 u123 123),Z3859⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3978,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1156 71),(R u71 Z1999 71),Z2869⟩,⟨⟨Z504,Z4057,Z504,Z504⟩,Z1391,Z2261,Z3372⟩,⟨⟨(R u71 Z717 71),Z4157,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u96 Z1563 96),Z2424,Z3653⟩,⟨Z947,Z1777,Z2700,Z3901⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3923,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1000,Z1846,(R u126 Z2781 126)⟩,⟨⟨Z368,Z4000,Z368,Z368⟩,Z1263,(R u121 Z2096 121),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z554,Z4082,Z554,Z554⟩,(R u96 Z1420 96),(R u110 Z2307 110),Z3469⟩,⟨Z787,(R (R u96 Z1635 96) u128 128),Z2468,Z3759⟩⟩,⟨⟨⟨Z141,Z3944,Z141,Z141⟩,(R u6 Z1077 6),(R Z1901 u69 69),Z2817⟩,⟨⟨Z428,Z4021,Z428,Z428⟩,(R Z1321 u122 122),(R u110 Z2156 110),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z612,Z4114,Z612,Z612⟩,Z1481,(R u126 (R u110 Z2372 110) 126),Z3546⟩,⟨(R u50 Z860 50),Z1687,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3792⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3962,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1127 7),(R u110 (R u70 Z1951 70) 110),Z2845⟩,⟨⟨Z474,Z4042,Z474,Z474⟩,(R Z1372 u123 123),(R Z2221 u123 123),Z3319⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4135,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,(R u126 (R u96 Z1523 96) 126),Z2399,Z3610⟩,⟨Z916,Z1746,Z2680,Z3863⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3982,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1196,(R u71 Z2004 71),(R Z2882 u52 52)⟩,⟨⟨Z513,Z4062,Z513,Z513⟩,Z1404,Z2265,Z3378⟩,⟨⟨(R u71 Z726 71),Z4162,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u96 Z1567 96),Z2430,Z3663⟩,⟨Z954,Z1789,Z2733,Z3905⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3910,(R u65 Z22 65),(R u65 Z22 65)⟩,Z978,Z1800,(R Z2748 u125 125)⟩,⟨⟨(R u71 Z313 71),Z3987,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u96 Z1207 96),Z2028,Z2898⟩,⟨⟨Z525,Z4068,Z525,Z525⟩,Z1409,Z2270,Z3386⟩,⟨Z739,Z1576,Z2435,Z3713⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3930,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1035,Z1851,(R Z2802 u114 114)⟩,⟨⟨(R u65 Z402 65),Z4007,(R u65 Z402 65),(R u65 Z402 65)⟩,(R (R Z1293 u25 25) u58 58),(R u121 Z2106 121),Z3098⟩,⟨⟨Z565,Z4089,Z565,Z565⟩,Z1456,(R u126 (R u110 Z2358 110) 126),Z3491⟩,⟨(R u65 Z828 65),Z1640,(R u121 Z2529 121),Z3775⟩⟩,⟨⟨⟨Z189,Z3949,Z189,Z189⟩,(R u70 Z1095 70),(R u6 Z1921 6),Z2833⟩,⟨⟨Z440,Z4027,Z440,Z440⟩,(R (R Z1348 u25 25) u59 59),(R (R (R Z2193 u41 41) u44 44) u59 59),(R u61 Z3227 61)⟩,⟨⟨(R Z627 u69 69),Z4120,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u96 Z1510 96),Z2384,Z3568⟩,⟨Z876,(R u50 Z1701 50),Z2626,Z3827⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3969,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1144 71),(R u7 Z1977 7),Z2855⟩,⟨⟨Z484,Z4048,Z484,Z484⟩,Z1378,Z2253,Z3333⟩,⟨⟨(R u7 Z691 7),Z4142,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1547,Z2415,Z3635⟩,⟨Z929,Z1760,Z2691,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3916,(R u65 Z27 65),(R u65 Z27 65)⟩,Z986,(R (R Z1823 u44 44) u52 52),Z2753⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3993,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 Z1251 121),Z2048,(R Z2910 u128 128)⟩,⟨⟨Z529,Z4073,Z529,Z529⟩,(R u96 Z1413 96),Z2274,Z3425⟩,⟨(R Z760 u32 32),(R u96 Z1614 96),(R (R (R Z2458 u44 44) u46 46) u64 64),Z3719⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3934,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1048,Z1884,Z2809⟩,⟨⟨(R u65 Z409 65),Z4013,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1301,Z2117,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨Z571,Z4105,Z571,Z571⟩,Z1468,(R u126 (R u110 Z2363 110) 126),Z3508⟩,⟨(R u65 Z837 65),(R u65 Z1675 65),(R u50 Z2560 50),Z3782⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3955,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1102 70),(R u110 (R u70 Z1940 70) 110),Z2837⟩,⟨⟨Z459,Z4032,Z459,Z459⟩,Z1353,Z2201,(R (R (R Z3259 u123 123) u125 125) u128 128)⟩,⟨⟨(R u6 Z647 6),Z4126,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u126 Z1514 126),Z2388,Z3574⟩,⟨Z898,Z1715,(R Z2641 u123 123),Z3831⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3973,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1152 71),(R u71 Z1993 71),Z2859⟩,⟨⟨Z496,Z4053,Z496,Z496⟩,Z1385,Z2257,Z3341⟩,⟨⟨(R u7 Z704 7),Z4153,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1558 u32 32),Z2420,Z3645⟩,⟨Z939,Z1773,(R Z2695 u114 114),Z3897⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3920,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z995,Z1831,(R u50 Z2765 50)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3997,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1258 121),Z2061,(R u121 Z2944 121)⟩,⟨⟨(R Z551 u44 44),Z4079,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1417,(R u110 Z2303 110),Z3434⟩,⟨Z778,(R u96 Z1621 96),(R u110 Z2462 110),Z3735⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3941,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1069 6),Z1892,Z2813⟩,⟨⟨Z421,Z4017,Z421,Z421⟩,(R Z1318 u122 122),(R (R (R Z2143 u44 44) u46 46) u58 58),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z578,Z4110,Z578,Z578⟩,(R Z1478 u125 125),(R u110 Z2368 110),Z3514⟩,⟨(R u50 Z852 50),(R u65 Z1682 65),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3787⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3959,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1116 7),(R u70 Z1947 70),Z2841⟩,⟨⟨Z469,Z4038,Z469,Z469⟩,Z1365,(R Z2217 u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4131,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,(R u96 Z1519 96),Z2393,Z3602⟩,⟨Z907,(R Z1742 u114 114),(R Z2646 u123 123),Z3860⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3979,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1163,(R u71 Z2000 71),Z2875⟩,⟨⟨Z506,Z4058,Z506,Z506⟩,Z1395,Z2262,Z3373⟩,⟨⟨(R u71 Z720 71),Z4158,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u96 Z1564 96),Z2425,Z3656⟩,⟨Z950,Z1778,(R u61 Z2702 61),Z3902⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3924,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1001,Z1847,(R u126 Z2787 126)⟩,⟨⟨(R u1 Z370 1),Z4003,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1269,(R u121 Z2098 121),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z557,Z4084,Z557,Z557⟩,Z1421,(R u110 Z2309 110),Z3471⟩,⟨Z792,(R (R u96 Z1636 96) u128 128),(R u110 Z2474 110),Z3760⟩⟩,⟨⟨⟨Z161,Z3945,Z161,Z161⟩,(R u70 Z1086 70),(R Z1902 u69 69),Z2818⟩,⟨⟨Z431,Z4022,Z431,Z431⟩,Z1322,(R u110 Z2161 110),(R u126 (R u110 Z3204 110) 126)⟩,⟨⟨Z616,Z4115,Z616,Z616⟩,Z1486,(R u126 (R u110 Z2374 110) 126),Z3550⟩,⟨(R u50 Z863 50),Z1693,(R (R Z2617 u49 49) u52 52),Z3817⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3963,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1129 7),Z1958,Z2846⟩,⟨⟨Z477,Z4043,Z477,Z477⟩,(R Z1373 u123 123),(R Z2222 u123 123),Z3320⟩,⟨⟨(R u70 Z676 70),Z4136,(R u70 Z676 70),(R u70 Z676 70)⟩,(R u126 Z1525 126),Z2409,Z3613⟩,⟨Z921,Z1749,Z2681,Z3866⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3983,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u96 Z1198 96),Z2005,(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z516,Z4063,Z516,Z516⟩,Z1405,Z2266,Z3380⟩,⟨⟨(R u71 Z727 71),Z4164,(R u71 Z727 71),(R u71 Z727 71)⟩,(R u96 Z1569 96),Z2431,Z3707⟩,⟨(R Z973 u52 52),Z1794,Z2738,Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z23 65),Z3911,(R u65 Z23 65),(R u65 Z23 65)⟩,Z979,Z1803,(R Z2750 u125 125)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3988,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1212,Z2038,(R Z2906 u128 128)⟩,⟨⟨Z526,Z4069,Z526,Z526⟩,Z1410,Z2271,Z3388⟩,⟨Z743,Z1578,Z2444,Z3715⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3931,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1037,(R Z1875 u5 5),Z2806⟩,⟨⟨(R u65 Z403 65),Z4008,(R u65 Z403 65),(R u65 Z403 65)⟩,(R (R Z1294 u25 25) u58 58),(R u121 Z2107 121),(R (R (R Z3099 u122 122) u123 123) u128 128)⟩,⟨⟨Z566,Z4102,Z566,Z566⟩,Z1459,(R u110 Z2360 110),Z3498⟩,⟨(R u65 Z830 65),(R u1 Z1644 1),(R u121 Z2531 121),Z3776⟩⟩,⟨⟨⟨Z190,Z3950,Z190,Z190⟩,(R u70 Z1097 70),(R u6 Z1924 6),Z2834⟩,⟨⟨Z450,Z4028,Z450,Z450⟩,Z1349,(R (R (R Z2194 u41 41) u44 44) u59 59),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨(R Z628 u69 69),Z4122,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u126 (R u96 Z1511 96) 126),Z2385,Z3569⟩,⟨Z882,(R u50 Z1705 50),Z2627,Z3828⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3970,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1146 71),(R u7 Z1978 7),Z2856⟩,⟨⟨Z490,Z4049,Z490,Z490⟩,Z1379,Z2254,Z3335⟩,⟨⟨(R u7 Z694 7),Z4143,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1552,Z2416,Z3641⟩,⟨Z931,Z1763,Z2692,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3917,(R u65 Z31 65),(R u65 Z31 65)⟩,Z989,(R (R Z1824 u44 44) u52 52),(R u50 Z2754 50)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3994,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1252 121),Z2049,(R Z2911 u128 128)⟩,⟨⟨Z532,Z4074,Z532,Z532⟩,(R u96 Z1414 96),Z2275,Z3427⟩,⟨(R Z763 u32 32),(R u96 Z1615 96),(R (R Z2459 u46 46) u64 64),Z3721⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3937,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1051 u69 69),Z1886,Z2810⟩,⟨⟨(R u65 Z411 65),Z4014,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1303,(R (R (R (R Z2138 u41 41) u44 44) u46 46) u58 58),(R (R Z3103 u123 123) u128 128)⟩,⟨⟨Z574,Z4107,Z574,Z574⟩,Z1471,(R u126 (R u110 Z2365 110) 126),Z3509⟩,⟨Z840,(R u65 Z1676 65),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3783⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3956,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1103 70),(R u70 Z1941 70),Z2838⟩,⟨⟨Z463,Z4033,Z463,Z463⟩,Z1354,Z2203,(R (R (R Z3260 u123 123) u125 125) u128 128)⟩,⟨⟨(R u6 Z650 6),Z4127,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u126 Z1516 126),Z2389,Z3577⟩,⟨Z902,Z1720,(R Z2642 u123 123),Z3854⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3974,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1153 71),(R u71 Z1994 71),Z2862⟩,⟨⟨Z501,Z4054,Z501,Z501⟩,Z1389,Z2258,Z3351⟩,⟨⟨(R u7 Z706 7),Z4154,(R u7 Z706 7),(R u7 Z706 7)⟩,(R u96 Z1561 96),Z2421,Z3651⟩,⟨Z942,Z1774,(R Z2696 u114 114),Z3898⟩⟩⟩,⟨⟨⟨⟨Z35,Z3921,Z35,Z35⟩,Z998,Z1833,(R u50 Z2766 50)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3998,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1260 121),Z2063,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R Z552 u44 44),Z4080,(R Z552 u44 44),(R Z552 u44 44)⟩,(R u96 Z1418 96),(R u110 Z2304 110),Z3437⟩,⟨(R u96 Z781 96),(R u96 Z1624 96),(R u110 Z2463 110),Z3756⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3942,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1073 6),Z1895,Z2814⟩,⟨⟨Z424,Z4018,Z424,Z424⟩,(R Z1319 u122 122),(R u110 Z2144 110),(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z579,Z4112,Z579,Z579⟩,(R Z1479 u125 125),(R u126 (R u110 Z2369 110) 126),Z3515⟩,⟨(R u50 Z854 50),(R u65 Z1684 65),Z2594,Z3789⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3960,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1118 7),(R u110 (R u70 Z1949 70) 110),Z2843⟩,⟨⟨Z472,Z4039,Z472,Z472⟩,(R Z1370 u123 123),(R Z2219 u123 123),Z3317⟩,⟨⟨(R u70 Z670 70),Z4132,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u126 (R u96 Z1520 96) 126),Z2394,Z3603⟩,⟨Z911,(R Z1744 u114 114),Z2678,Z3861⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3980,(R u71 Z302 71),(R u71 Z302 71)⟩,(R Z1184 u32 32),(R u71 Z2002 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z507,Z4059,Z507,Z507⟩,(R u96 Z1402 96),Z2263,Z3375⟩,⟨⟨(R u71 Z721 71),Z4159,(R u71 Z721 71),(R u71 Z721 71)⟩,(R u96 Z1565 96),Z2427,Z3658⟩,⟨Z951,Z1780,Z2727,Z3903⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3927,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1002,Z1848,(R u126 Z2788 126)⟩,⟨⟨(R u1 Z379 1),Z4004,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1283,(R u121 Z2100 121),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z560,Z4085,Z560,Z560⟩,Z1425,(R u110 Z2311 110),Z3472⟩,⟨(R u1 Z795 1),(R (R u96 Z1637 96) u128 128),(R Z2486 u128 128),Z3761⟩⟩,⟨⟨⟨Z164,Z3946,Z164,Z164⟩,(R u70 Z1089 70),Z1905,Z2819⟩,⟨⟨Z433,Z4023,Z433,Z433⟩,(R (R Z1344 u25 25) u59 59),(R Z2167 u122 122),(R (R u126 (R (R Z3206 u122 122) u125 125) 126) u128 128)⟩,⟨⟨Z618,Z4117,Z618,Z618⟩,Z1487,(R u110 Z2377 110),Z3551⟩,⟨Z866,(R u50 Z1696 50),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3823⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3964,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1130 7),(R u7 Z1965 7),Z2847⟩,⟨⟨Z478,Z4044,Z478,Z478⟩,(R Z1374 u123 123),Z2250,Z3321⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4137,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,(R u126 Z1526 126),Z2410,Z3620⟩,⟨Z925,Z1751,Z2682,Z3868⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3984,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u96 Z1200 96),Z2011,(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z519,Z4065,Z519,Z519⟩,(R u96 Z1406 96),Z2267,Z3382⟩,⟨⟨(R u71 Z729 71),Z4166,(R u71 Z729 71),(R u71 Z729 71)⟩,(R u96 Z1570 96),Z2432,Z3708⟩,⟨(R Z975 u52 52),Z1795,Z2742,Z3907⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
