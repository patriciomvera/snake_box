import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1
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
private def s2184186 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3457393) (lf 548899) (lf 548899)) (lf 128105521225897) (lf 8560262142083443753096) (lf 139104396091597)) (node (node (lf 1543675923) (lf 2064401) (lf 1543675923) (lf 1543675923)) (lf 1450033) (lf 132506252353743) (lf 811091)) (node (node (lf 10404224882845128286226) (lf 126458199326806) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1116994424628740264) (lf 51133398294605) (lf 3514795)) (node (lf 3422855203) (lf 1597507) (lf 7181459523) (lf 3277117))) (node (node (node (lf 1122437) (lf 3441023) (lf 1122437) (lf 1122437)) (lf 102815948431523) (lf 129207314768067) (lf 69826438324271)) (node (node (lf 83417800140907063963435012) (lf 16644374568) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 3557187603) (lf 1531270608053633044) (lf 16711884985)) (node (node (lf 4093911069) (lf 131957099724906) (lf 4093911069) (lf 4093911069)) (lf 1548349) (lf 9298167940976408625308) (lf 3293455)) (node (lf 3557138469) (lf 117111478853827) (lf 131407143297191) (lf 3195211))) (node (node (node (lf 110512261243017) (lf 2031621) (lf 110512261243017) (lf 110512261243017)) (lf 11611234469) (lf 14027432133) (lf 140203773485231)) (node (node (lf 118208171548823) (lf 119858981978166) (lf 118208171548823) (lf 118208171548823)) (lf 11437260579666835947558) (lf 122060220711062) (lf 1720444884026638398)) (node (lf 2214846491) (lf 1135011022429913244) (lf 140202833862863) (lf 3326245)) (node (lf 56628540137507) (lf 98530627489893313900199942) (lf 1117024664621465800) (lf 3490135))) (node (node (node (lf 1302663) (lf 16107233392) (lf 1302663) (lf 1302663)) (lf 7449468971) (lf 14027448523) (lf 132507192107241)) (node (node (lf 101715094462601) (lf 119860189937736) (lf 101715094462601) (lf 101715094462601)) (lf 31339772813337) (lf 50033349713947) (lf 1157564759124410592)) (node (lf 14966841503) (lf 105015911309471) (lf 123709890961617) (lf 3375413)) (node (lf 8486285992611741450374) (lf 1646665) (lf 1071986469458493610) (lf 3359079)))) (node (node (node (node (lf 1597573) (lf 3424627) (lf 1597573) (lf 1597573)) (lf 8560118005452542083208) (lf 58829979607107) (lf 1135037413930401964)) (node (node (lf 5570256915) (lf 117657945423896) (lf 5570256915) (lf 5570256915)) (lf 7583703081) (lf 132506252353737) (lf 2072825)) (node (node (lf 102814874558611) (lf 139652339056726) (lf 102814874558611) (lf 102814874558611)) (lf 11584834534455804051498) (lf 123709890977997) (lf 3211529)) (node (lf 3422904355) (lf 97322144410151951708749891) (lf 195720318304324) (lf 3440961))) (node (node (node (lf 73735) (lf 10201636888) (lf 73735) (lf 73735)) (lf 129204361715875) (lf 5167996997) (lf 140203907735787)) (node (node (lf 1237015) (lf 102266661453876) (lf 1237015) (lf 1237015)) (lf 3959840803) (lf 1761367) (lf 1153058409375531192)) (node (node (lf 6241624093) (lf 16644964464) (lf 6241624093) (lf 6241624093)) (lf 33539064504365) (lf 69825364451407) (lf 3277079)) (node (lf 99517413531813) (lf 954873085387358340) (lf 1071984270166769830) (lf 3244369))) (node (node (node (lf 368645) (lf 17046741118) (lf 368645) (lf 368645)) (lf 12685025453) (lf 15906480325) (lf 9372026984762366017710)) (node (node (lf 118209782210711) (lf 131953610063926) (lf 118209782210711) (lf 118209782210711)) (lf 105015777091751) (lf 136903762043081) (lf 140754603065566)) (node (lf 6375596055) (lf 4228341791) (lf 122610245099679) (lf 3309863)) (node (lf 88859811120685952352403462) (lf 127007083520195) (lf 1925227) (lf 3490139))) (node (node (node (lf 1695903) (lf 2064519) (lf 1695903) (lf 1695903)) (lf 91277957943850287122169894) (lf 14966972619) (lf 132507192074449)) (node (node (lf 119309428072601) (lf 16644636744) (lf 119309428072601) (lf 119309428072601)) (lf 3825639449) (lf 12765561280206010400794) (lf 3162371)) (node (lf 2214830105) (lf 140200551833775) (lf 8302034753247350751392) (lf 3506485)) (node (lf 10920724719606218145800) (lf 1477224663142137864) (lf 7584194667) (lf 3506535)))) (node (node (node (node (lf 1335443) (lf 3252619) (lf 1335443) (lf 1335443)) (lf 58827026571307) (lf 120410416455883) (lf 69826572574827)) (node (node (lf 84672462880915) (lf 16644243480) (lf 84672462880915) (lf 84672462880915)) (lf 132503030849705) (lf 5704933443) (lf 2072757)) (node (node (lf 120407194820755) (lf 2031840) (lf 120407194820755) (lf 120407194820755)) (lf 105016045559963) (lf 139103053766869) (lf 3195149)) (node (lf 93469629776035) (lf 111063963566275) (lf 195720318058532) (lf 3162439))) (node (node (node (lf 1122439) (lf 13422362629) (lf 1122439) (lf 1122439)) (lf 1053937981860438178) (lf 6241787981) (lf 132507192058063)) (node (node (lf 30238650327059) (lf 128654940913716) (lf 30238650327059) (lf 30238650327059)) (lf 33538661834789) (lf 12617996332616565440534) (lf 16980484285)) (node (node (lf 14832345243) (lf 17047683198) (lf 14832345243) (lf 14832345243)) (lf 11658617006051033448476) (lf 12913148743045081579550) (lf 3244315)) (node (lf 810742502202318980) (lf 47833655337027) (lf 132506789404841) (lf 3424597))) (node (node (node (lf 9887797121271134814212) (lf 12080701492) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 15906349229) (lf 5436465227) (lf 9372022478413690945710)) (node (node (lf 7896026205551422750854) (lf 126456320278586) (lf 7896026205551422750854) (lf 7896026205551422750854)) (lf 104465954168998) (lf 123709622493337) (lf 141304359002361)) (node (lf 10805829783) (lf 8523341879) (lf 140202699579551) (lf 3522857)) (node (lf 100617059377319) (lf 118211393151171) (lf 13355938164705535475786) (lf 3342687))) (node (node (node (lf 270353) (lf 12080783412) (lf 270353) (lf 270353)) (lf 16040468655) (lf 16040845519) (lf 141303419314385)) (node (node (lf 7969822186296669536392) (lf 119860995244116) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 136901614297269) (lf 121510733373595) (lf 3227907)) (node (lf 123705863954585) (lf 1144019321196298398) (lf 9445746396616225063072) (lf 3424567)) (node (lf 101716705222823) (lf 128107132035269) (lf 7584194637) (lf 3457387)))) (node (node (node (node (lf 73733) (lf 3416479) (lf 73733) (lf 73733)) (lf 10994520702001000833058) (lf 129207314784459) (lf 69826572574767)) (node (node (lf 46732801122323) (lf 116559507521576) (lf 46732801122323) (lf 46732801122323)) (lf 1080961229026295952) (lf 5839151123) (lf 17249018073)) (node (node (lf 981871590655615122) (lf 131956831289446) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466222637210) (lf 139103322218709) (lf 3162383)) (node (lf 3557072931) (lf 5704818755) (lf 1612345298024710182) (lf 3375433))) (node (node (node (lf 1122313) (lf 1835141) (lf 1122313) (lf 1122313)) (lf 3020251173) (lf 7315628109) (lf 140203773485287)) (node (node (lf 84023517438318590189256710) (lf 102266795671606) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 11363446580124630417428) (lf 122060287959238) (lf 210015244632158)) (node (lf 12684861589) (lf 139100905971885) (lf 123710025195679) (lf 3277089)) (node (lf 56628003282983) (lf 56630687899719) (lf 136905372803273) (lf 3359063))) (node (node (node (lf 918828892453732484) (lf 14362402902) (lf 918828892453732484) (lf 918828892453732484)) (lf 3288719399) (lf 6375989323) (lf 1657386792662171696)) (node (node (lf 31337759301653) (lf 16912957498) (lf 31337759301653) (lf 31337759301653)) (lf 104465886920854) (lf 136903761928345) (lf 141304358969569)) (node (lf 12819095707) (lf 69823216705583) (lf 141302345490653) (lf 3260715)) (node (lf 127005338427555) (lf 7896134315035445444742) (lf 131407546245291) (lf 3424613))) (node (node (node (lf 1319057) (lf 1835153) (lf 1319057) (lf 1319057)) (lf 12819226791) (lf 12396576851988690042896) (lf 9445818464107210014896)) (node (node (lf 50029859676187) (lf 16644735060) (lf 50029859676187) (lf 50029859676187)) (lf 101716973658265) (lf 999920078253801626) (lf 3350935)) (node (lf 1008894837821472912) (lf 11806195463340117327904) (lf 811043) (lf 3359035)) (node (lf 128104447402121) (lf 8560262142083443769540) (lf 132507057873101) (lf 3285391))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3482023) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 6789194545579406164104) (lf 1663051) (lf 139104396091565)) (node (node (lf 1812111379) (lf 2064529) (lf 1812111379) (lf 1812111379)) (lf 7583703087) (lf 123709085556937) (lf 811059)) (node (node (lf 10404368998033204142098) (lf 131955757547606) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1116994424628740248) (lf 51133398294557) (lf 3547567)) (node (lf 2886000675) (lf 5033730115) (lf 7315677253) (lf 3350935))) (node (node (node (lf 1220741) (lf 3473791) (lf 1220741) (lf 1220741)) (lf 129204227498147) (lf 981897982156300482) (lf 69826438291535)) (node (node (lf 99516339658901) (lf 16912810024) (lf 99516339658901) (lf 99516339658901)) (lf 3959873587) (lf 12544200348022960848916) (lf 141303956185305)) (node (node (lf 6241394717) (lf 16644915306) (lf 6241394717) (lf 6241394717)) (lf 4094124085) (lf 1826911) (lf 3326223)) (node (lf 88253503491431971867082756) (lf 117111747289283) (lf 130857454854342) (lf 3244363))) (node (node (node (lf 6198790635083801870468) (lf 2031749) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 12684992683) (lf 14832771277) (lf 140203773452495)) (node (node (lf 118209782161559) (lf 15033876534) (lf 118209782161559) (lf 118209782161559)) (lf 11437260579666835947542) (lf 123709622509769) (lf 141304358887647)) (node (lf 2214846487) (lf 1135011022027194524) (lf 140202833862815) (lf 3162407)) (node (lf 56628540203047) (lf 98531217785703672605851654) (lf 1117024664621465768) (lf 3359067))) (node (node (node (lf 1433735) (lf 2031623) (lf 1433735) (lf 1433735)) (lf 4228243495) (lf 14966989007) (lf 141303419363565)) (node (node (lf 101715094446217) (lf 126457259802696) (lf 101715094446217) (lf 101715094446217)) (lf 3825655849) (lf 12765570287955625001034) (lf 1157564759124345056)) (node (lf 8191210140627843104918) (lf 140200551866551) (lf 141302345474257) (lf 3391797)) (node (lf 1384489) (lf 1477224663142154308) (lf 129758144315562) (lf 3408231)))) (node (node (node (node (lf 1204359) (lf 3473779) (lf 1204359) (lf 1204359)) (lf 8560118009301034123400) (lf 12175256455500821782594) (lf 1135039063399170220)) (node (node (lf 10134659219) (lf 126454038577176) (lf 10134659219) (lf 10134659219)) (lf 91882494582086001678942224) (lf 8855378520966094717072) (lf 2040021)) (node (node (lf 120407060603027) (lf 16644784218) (lf 120407060603027) (lf 120407060603027)) (lf 11584834534455804051482) (lf 139103322218715) (lf 3227913)) (node (lf 11208532131) (lf 13356277955) (lf 195720318304292) (lf 3522881))) (node (node (node (lf 188423) (lf 11275378728) (lf 188423) (lf 188423)) (lf 129205167055019) (lf 6241755211) (lf 132507192090831)) (node (node (lf 47830433718291) (lf 117659824472116) (lf 47830433718291) (lf 47830433718291)) (lf 3959840787) (lf 1540282755446358086) (lf 17249050845)) (node (node (lf 10805813403) (lf 16913399920) (lf 10805813403) (lf 10805813403)) (lf 33539064504349) (lf 69825364451359) (lf 3490073)) (node (lf 6641602578041397330052) (lf 954875284410613892) (lf 130857387475110) (lf 3342673))) (node (node (node (lf 630789) (lf 10201653272) (lf 630789) (lf 630789)) (lf 15906250925) (lf 15906611405) (lf 8855513644349823500462)) (node (node (lf 6715326495144419672198) (lf 16644489270) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 105015777091735) (lf 136903762043033) (lf 140754603065534)) (node (lf 6375858207) (lf 8523341883) (lf 140202699612367) (lf 3408169)) (node (lf 96218610196643) (lf 118211393167559) (lf 61030211084363) (lf 3539291))) (node (node (node (lf 1695919) (lf 17046757502) (lf 1695919) (lf 1695919)) (lf 11879702699) (lf 16040714443) (lf 132507192074417)) (node (node (lf 6789122479188201341064) (lf 16913072200) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 31339638497305) (lf 12765570287405265141786) (lf 3187075)) (node (lf 10625473221738958618640) (lf 140200551833759) (lf 9445746397716005191840) (lf 3522869)) (node (lf 10920724719606218129416) (lf 128106595147973) (lf 62129722712109) (lf 3359083)))) (node (node (node (node (lf 1597587) (lf 3449251) (lf 1597587) (lf 1597587)) (lf 58827831877675) (lf 129206509478091) (lf 69826572574823)) (node (node (lf 1220629) (lf 16912678936) (lf 1220629) (lf 1220629)) (lf 132503030833321) (lf 5704933395) (lf 1745077)) (node (node (lf 120409073901723) (lf 2064608) (lf 120409073901723) (lf 120409073901723)) (lf 103916399583387) (lf 121510733455517) (lf 3244301)) (node (lf 1351717) (lf 1613893) (lf 1892455) (lf 3211591))) (node (node (node (lf 1237127) (lf 13422862408) (lf 1237127) (lf 1237127)) (lf 1053944579064430763) (lf 7315529805) (lf 132507192058031)) (node (node (lf 47832446984211) (lf 16644472884) (lf 47832446984211) (lf 47832446984211)) (lf 29140480991253) (lf 122610110881991) (lf 16980353213)) (node (node (lf 10805813397) (lf 17047715966) (lf 10805813397) (lf 10805813397)) (lf 139100906021045) (lf 123710025195735) (lf 3277083)) (node (lf 1368103) (lf 56629748359235) (lf 136904835915977) (lf 3473749))) (node (node (node (lf 1417373) (lf 12214919222) (lf 1417373) (lf 1417373)) (lf 8707709976289488486564) (lf 5436465223) (lf 1974385)) (node (node (lf 1253401) (lf 128655343566906) (lf 1253401) (lf 1253401)) (lf 104465954168982) (lf 136904298930377) (lf 141304359002353)) (node (lf 12819112095) (lf 8523341871) (lf 9371954918370892693662) (lf 3162411)) (node (lf 127005338443943) (lf 127007486173379) (lf 13355938164705535475754) (lf 3514795))) (node (node (node (lf 401425) (lf 12215001142) (lf 401425) (lf 401425)) (lf 11745452199) (lf 8781650092566125297862) (lf 141303419314353)) (node (node (lf 7969822190145161576584) (lf 126458065109076) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107875993) (lf 122610245001371) (lf 3260675)) (node (lf 123705863938201) (lf 1144019321196232862) (lf 843875) (lf 3473719)) (node (lf 97318121824393) (lf 128107668906181) (lf 7584194605) (lf 3506539)))) (node (node (node (node (lf 172037) (lf 3359103) (lf 172037) (lf 172037)) (lf 10994736874783114616866) (lf 120410416439491) (lf 69826438324327)) (node (node (lf 29139004497941) (lf 119858042454056) (lf 29139004497941) (lf 29139004497941)) (lf 3691421747) (lf 46734814781461) (lf 17249018041)) (node (node (lf 1286173) (lf 16644882534) (lf 1286173) (lf 1286173)) (lf 855787295844155546) (lf 139103322218701) (lf 3211535)) (node (lf 29140078370853) (lf 5704851525) (lf 131407277777095) (lf 3408201))) (node (node (node (lf 40134926082057) (lf 15436128358) (lf 40134926082057) (lf 40134926082057)) (lf 3288703013) (lf 13758980293) (lf 131407411994831)) (node (node (lf 87421443301523) (lf 109963377180726) (lf 87421443301523) (lf 87421443301523)) (lf 11363464596172608667668) (lf 122060287959190) (lf 210015244632126)) (node (lf 14832607389) (lf 139100905971869) (lf 123710025162959) (lf 3178789)) (node (lf 56628540153895) (lf 56630151012419) (lf 136905372803241) (lf 3408215))) (node (node (node (lf 385055) (lf 1835143) (lf 385055) (lf 385055)) (lf 4228259887) (lf 6375989319) (lf 13577312605488510795824)) (node (node (lf 10330428900450345598996) (lf 139650460008506) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 1515577) (lf 9150593986187843240136) (lf 141304358904033)) (node (lf 14966579355) (lf 69823216705567) (lf 123710025179345) (lf 3309867)) (node (lf 127005875298467) (lf 8486430125394151096454) (lf 130307900137643) (lf 3457381))) (node (node (node (lf 1450129) (lf 15435874321) (lf 1450129) (lf 1450129)) (lf 16040452263) (lf 12396716465226540220432) (lf 9445818464107209818288)) (node (node (lf 50031738724379) (lf 16913170516) (lf 50031738724379) (lf 50031738724379)) (lf 136901614280857) (lf 120960977551514) (lf 3416479)) (node (lf 1335331) (lf 1441185969646010416) (lf 7181492323) (lf 3391803)) (node (lf 101716705222821) (lf 7969930299079227113608) (lf 132507057873069) (lf 3375473))))) (node (node (node (node (node (lf 1204357) (lf 3359091) (lf 1204357) (lf 1204357)) (lf 8560118009301034123428) (lf 58829979623499) (lf 1135039063399416012)) (node (node (lf 1812127763) (lf 100065759117336) (lf 1812127763) (lf 1812127763)) (lf 3288703017) (lf 132505178579145) (lf 679987)) (node (node (lf 102815008792731) (lf 16644751446) (lf 102815008792731) (lf 102815008792731)) (lf 1116994424494424216) (lf 1567303803656044572) (lf 3383707)) (node (lf 3422871587) (lf 5033746499) (lf 7315677221) (lf 3375425))) (node (node (node (lf 1351813) (lf 3506559) (lf 1351813) (lf 1351813)) (lf 129205167038635) (lf 1053955576194228418) (lf 69826438291503)) (node (node (lf 7822230220957683957892) (lf 139649252048936) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 3691405347) (lf 14832804037) (lf 141303956185273)) (node (node (lf 4093878293) (lf 16913350762) (lf 4093878293) (lf 4093878293)) (lf 4094124077) (lf 69825364451415) (lf 3227925)) (node (lf 95119098552483) (lf 117111747322053) (lf 130857454854310) (lf 3293515))) (node (node (node (lf 7379382255801213173892) (lf 2064389) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 15906218155) (lf 15906513101) (lf 140203773452463)) (node (node (lf 118208171532435) (lf 126456051843126) (lf 118208171532435) (lf 118208171532435)) (lf 11437233557518980268054) (lf 136904298930391) (lf 141304358756543)) (node (lf 2080595991) (lf 1564735) (lf 122610245099727) (lf 3211559)) (node (lf 88858040197222780681601030) (lf 113812943986883) (lf 1117020816129196200) (lf 3391835))) (node (node (node (lf 1695879) (lf 2031751) (lf 1695879) (lf 1695879)) (lf 7449468967) (lf 16040730831) (lf 132507192107217)) (node (node (lf 119309428007061) (lf 128656283091016) (lf 119309428007061) (lf 119309428007061)) (lf 3825655833) (lf 12765570287955625000986) (lf 1157564758855909600)) (node (lf 1318945) (lf 140200551866543) (lf 141302345474209) (lf 3424565)) (node (lf 26940786663461) (lf 1477220814650114056) (lf 130857655943338) (lf 3424615)))) (node (node (node (node (lf 1335431) (lf 3506547) (lf 1335431) (lf 1335431)) (lf 8560118009301034107016) (lf 12175328513094859710530) (lf 1957999)) (node (node (lf 10403094675) (lf 128653061865496) (lf 10403094675) (lf 10403094675)) (lf 97318524526761) (lf 5839167571) (lf 2039989)) (node (node (lf 120409073885339) (lf 16913219674) (lf 120409073885339) (lf 120409073885339)) (lf 11584834534455803985946) (lf 123709890977949) (lf 3293449)) (node (lf 11476967587) (lf 13624713411) (lf 195719646969892) (lf 3547567))) (node (node (node (lf 319495) (lf 12080685108) (lf 319495) (lf 319495)) (lf 129205167022243) (lf 7315497035) (lf 132507192090799)) (node (node (lf 47830836387863) (lf 119858847760436) (lf 47830836387863) (lf 47830836387863)) (lf 1482805) (lf 1540282755446358038) (lf 17249050813)) (node (node (lf 10537361557) (lf 139654083887216) (lf 10537361557) (lf 10537361557)) (lf 4094074925) (lf 69825364418639) (lf 3162395)) (node (lf 810740302977712260) (lf 954875284611965060) (lf 136905372803303) (lf 3375445))) (node (node (node (lf 368669) (lf 11275395112) (lf 368669) (lf 368669)) (lf 12684992677) (lf 8707854109071898132676) (lf 9372026984762365821102)) (node (node (lf 7895918115861830975622) (lf 16912924726) (lf 7895918115861830975622) (lf 7895918115861830975622)) (lf 101717107859607) (lf 123709622493385) (lf 140754602934462)) (node (lf 86441664369572614550798358) (lf 4228309039) (lf 140202699612319) (lf 3424553)) (node (lf 100616656707747) (lf 127007486189767) (lf 61030211084331) (lf 3342685))) (node (node (node (lf 927837191354318982) (lf 10201735192) (lf 927837191354318982) (lf 927837191354318982)) (lf 11879702695) (lf 14966972615) (lf 141303419363505)) (node (node (lf 7969714099905612644488) (lf 139651399532616) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 101717107974313) (lf 122610379350219) (lf 3195139)) (node (lf 88521357631641) (lf 860289795624386718) (lf 9445746397716005126304) (lf 3359031)) (node (lf 97318121824421) (lf 128107132035271) (lf 7315742797) (lf 3391851)))) (node (node (node (node (lf 1597603) (lf 3187075) (lf 1597603) (lf 1597603)) (lf 58827831894059) (lf 120410282221763) (lf 62129856897071)) (node (node (lf 29138736029715) (lf 98967321215016) (lf 29138736029715) (lf 29138736029715)) (lf 797232803100295312) (lf 6107619411) (lf 138555109834932)) (node (node (lf 120409073868947) (lf 17047486590) (lf 120409073868947) (lf 120409073868947)) (lf 105015911211163) (lf 139103053766861) (lf 3260685)) (node (lf 29139809902627) (lf 4899512387) (lf 1612349146651181126) (lf 3227975))) (node (node (node (lf 1368199) (lf 14228168788) (lf 1368199) (lf 1368199)) (lf 1417261) (lf 6241755205) (lf 140203907735759)) (node (node (lf 47832447049751) (lf 16912908340) (lf 47832447049751) (lf 47832447049751)) (lf 11363464596172608782372) (lf 122610110881943) (lf 1153060608667254972)) (node (lf 12684894365) (lf 139100906021037) (lf 123710025195727) (lf 3522847)) (node (lf 30239321546787) (lf 47834058006599) (lf 136904835915945) (lf 3490133))) (node (node (node (lf 1679517) (lf 13422878792) (lf 1679517) (lf 1679517)) (lf 1433647) (lf 6376005711) (lf 62129856946257)) (node (node (lf 18143619768341) (lf 131953878499386) (lf 18143619768341) (lf 18143619768341)) (lf 101167352037526) (lf 123709622395033) (lf 141304359002337)) (node (lf 14966595743) (lf 8523341855) (lf 9371950412022486253726) (lf 3195179)) (node (lf 127005875314855) (lf 127008023044291) (lf 13355938164155175485482) (lf 3375461))) (node (node (node (lf 663569) (lf 13422362641) (lf 663569) (lf 663569)) (lf 12819226795) (lf 1712209) (lf 141303419117745)) (node (node (lf 7969822190145161560200) (lf 128657088397396) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297257) (lf 122060556427466) (lf 3293443)) (node (lf 725166411895472272) (lf 1144019320927797406) (lf 876643) (lf 3506487)) (node (lf 128104984289447) (lf 128106595131529) (lf 13429734148749316948012) (lf 3539307)))) (node (node (node (node (lf 303109) (lf 3383707) (lf 303109) (lf 303109)) (lf 102816082665643) (lf 129206509461699) (lf 61030076833871)) (node (node (lf 46732801155093) (lf 126455112319016) (lf 46732801155093) (lf 46732801155093)) (lf 3959857203) (lf 1531274456545771588) (lf 16712016089)) (node (node (lf 1946378261) (lf 16913317990) (lf 1946378261) (lf 1946378261)) (lf 103366643761306) (lf 139103322218653) (lf 3244303)) (node (lf 3020234789) (lf 5704884293) (lf 131407277777063) (lf 3457353))) (node (node (node (lf 79790579942186610048679940) (lf 15704563818) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 7315234853) (lf 14832738507) (lf 131407411994799)) (node (node (lf 100615582834835) (lf 116560447045686) (lf 100615582834835) (lf 100615582834835)) (lf 1499191) (lf 118761685827734) (lf 210015244501054)) (node (lf 8117414157133615939732) (lf 851282596235411612) (lf 140202833862871) (lf 3195173)) (node (lf 30239724199971) (lf 56630687883331) (lf 132506789159081) (lf 3424599))) (node (node (node (lf 647215) (lf 15436144742) (lf 647215) (lf 647215)) (lf 3154468903) (lf 7449731143) (lf 1657386792661942320)) (node (node (lf 101715631349911) (lf 116561655005256) (lf 101715631349911) (lf 101715631349911)) (lf 3825655861) (lf 9150562459341049888920) (lf 141304224686305)) (node (lf 12819095703) (lf 69823216672815) (lf 141302345490641) (lf 3457327)) (node (lf 127005875364007) (lf 8486466157489772093574) (lf 130857723322570) (lf 3506533))) (node (node (node (lf 1712273) (lf 2031633) (lf 1712273) (lf 1712273)) (lf 16040583343) (lf 123709085573321) (lf 9445818464106941382832)) (node (node (lf 50031738740763) (lf 139652204838996) (lf 50031738740763) (lf 50031738740763)) (lf 136901614182553) (lf 122060489179290) (lf 3449251)) (node (lf 2617548835) (lf 1441185969646010400) (lf 6913024067) (lf 3440955)) (node (lf 128105521160357) (lf 8560262138234951729288) (lf 139104127639757) (lf 3408241))))) (node (node (node (node (node (lf 1335429) (lf 3391859) (lf 1335429) (lf 1335429)) (lf 8560081976655523119240) (lf 58829979639883) (lf 1135039063399415980)) (node (node (lf 3422773267) (lf 109961363914776) (lf 3422773267) (lf 3422773267)) (lf 7583703085) (lf 132506252353741) (lf 203416228479026)) (node (node (lf 120407194837147) (lf 16913186902) (lf 120407194837147) (lf 120407194837147)) (lf 1531963) (lf 123709890978005) (lf 3178761)) (node (lf 6644097059) (lf 5570617411) (lf 7315431461) (lf 3408193))) (node (node (node (lf 1613957) (lf 3539327) (lf 1613957) (lf 1613957)) (lf 102816082649251) (lf 1679437) (lf 132507192090855)) (node (node (lf 7822230220957885309060) (lf 100067638165556) (lf 7822230220957885309060) (lf 7822230220957885309060)) (lf 3691405331) (lf 14295802005) (lf 141303956054201)) (node (node (lf 6241361941) (lf 139653681234026) (lf 6241361941) (lf 6241361941)) (lf 4094124061) (lf 52232909938719) (lf 3227927)) (node (lf 99517145063587) (lf 918844288368394372) (lf 127558852591782) (lf 3178833))) (node (node (node (lf 7379454313395251101828) (lf 2064517) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11879686309) (lf 14832738501) (lf 9372026984762366017742)) (node (node (lf 118209782145171) (lf 128655075131446) (lf 118209782145171) (lf 118209782145171)) (lf 11437260579116744491030) (lf 123709622509721) (lf 140203773386943)) (node (lf 6375596059) (lf 4228341815) (lf 140202699612375) (lf 3227943)) (node (lf 88859811084653856798556166) (lf 118210990497987) (lf 1117024664621220008) (lf 3440987))) (node (node (node (lf 1433759) (lf 2064391) (lf 1433759) (lf 1433759)) (lf 7449600047) (lf 13893198023) (lf 141303419363561)) (node (node (lf 101715631349897) (lf 131954818023496) (lf 101715631349897) (lf 101715631349897)) (lf 3825639465) (lf 12765570287955624935450) (lf 1157563659344281824)) (node (lf 2214846489) (lf 140200551866527) (lf 9445746397716005191888) (lf 3473717)) (node (lf 10920724719606218145828) (lf 1477224663142154248) (lf 1941613) (lf 3457383)))) (node (node (node (node (lf 1597575) (lf 3539315) (lf 1597575) (lf 1597575)) (lf 1400875) (lf 12175328519692063703115) (lf 62129856929895)) (node (node (lf 10403111059) (lf 131951596797976) (lf 10403111059) (lf 10403111059)) (lf 132503030849709) (lf 6107603027) (lf 2072789)) (node (node (lf 102815008776339) (lf 16107962480) (lf 102815008776339) (lf 102815008776339)) (lf 11584834533905444192282) (lf 121510733455565) (lf 3178765)) (node (lf 11476983971) (lf 13624729795) (lf 1603340847549022244) (lf 3391811))) (node (node (node (lf 581639) (lf 12214902838) (lf 581639) (lf 581639)) (lf 837765199746654370) (lf 5436448837) (lf 140203907735783)) (node (node (lf 47832447000599) (lf 126455917625396) (lf 47832447000599) (lf 47832447000599)) (lf 31339638579237) (lf 1540278906820018198) (lf 141304224653501)) (node (node (lf 12684861595) (lf 2064632) (lf 12684861595) (lf 12684861595)) (lf 4094074909) (lf 69825364418591) (lf 3195163)) (node (lf 810742502000967812) (lf 1630279) (lf 132506789404873) (lf 3391829))) (node (node (node (lf 630829) (lf 12080021511) (lf 630829) (lf 630829)) (lf 15906218149) (lf 1695823) (lf 9372026984762097385646)) (node (node (lf 7896026205551489900678) (lf 139650191573046) (lf 7896026205551489900678) (lf 7896026205551489900678)) (lf 105015642742935) (lf 136904298930389) (lf 140203706269886)) (node (lf 10805829787) (lf 4228309023) (lf 140202699579599) (lf 3457321)) (node (lf 127004935774371) (lf 127008023060679) (lf 61030076604459) (lf 3318163))) (node (node (node (lf 139273) (lf 12080021521) (lf 139273) (lf 139273)) (lf 12819243183) (lf 16040714439) (lf 141303419347177)) (node (node (lf 7969822190145161576596) (lf 117661971955796) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 101717107974297) (lf 122610379350171) (lf 3219847)) (node (lf 123705863954589) (lf 1144019321196298414) (lf 9445746397715736690848) (lf 3408183)) (node (lf 128104447402149) (lf 128107668906183) (lf 7315742765) (lf 3441003)))) (node (node (node (node (lf 873787397950718084) (lf 3219847) (lf 873787397950718084) (lf 873787397950718084)) (lf 58827831861283) (lf 129206375243971) (lf 69826572574799)) (node (node (lf 46730922074131) (lf 109962437656616) (lf 46730922074131) (lf 46730922074131)) (lf 1080961229026328720) (lf 5839151171) (lf 17249018089)) (node (node (lf 837756402579759250) (lf 128658296356966) (lf 837756402579759250) (lf 837756402579759250)) (lf 104466222637226) (lf 139103053766813) (lf 3326221)) (node (lf 2751766563) (lf 5167947843) (lf 1612349146651181094) (lf 3342663))) (node (node (node (lf 1630343) (lf 14362386518) (lf 1630343) (lf 1630343)) (lf 3288703019) (lf 7315497029) (lf 140203907735727)) (node (node (lf 84022336846697872777953286) (lf 139650057355316) (lf 84022336846697872777953286) (lf 84022336846697872777953286)) (lf 11363464596172608782356) (lf 122609976533143) (lf 2089087)) (node (lf 14832378013) (lf 139100906021021) (lf 140202833862875) (lf 3211553)) (node (lf 30239724216359) (lf 56630151028807) (lf 128108608430249) (lf 3539285))) (node (node (node (lf 1679533) (lf 14228185172) (lf 1679533) (lf 1679533)) (lf 3288719403) (lf 5302214727) (lf 1657386792662171728)) (node (node (lf 13745439023113) (lf 16644522042) (lf 13745439023113) (lf 13745439023113)) (lf 855785096552431766) (lf 136904298930329) (lf 141304358969585)) (node (lf 10671579287) (lf 69823216705591) (lf 123710025212113) (lf 3244331)) (node (lf 100617059360931) (lf 127008023109831) (lf 131407546245323) (lf 3391845))) (node (node (node (lf 1187977) (lf 14362001425) (lf 1187977) (lf 1187977)) (lf 16040452267) (lf 62127843434569) (lf 9445818464107210014928)) (node (node (lf 1269787) (lf 131955623329876) (lf 1269787) (lf 1269787)) (lf 136901614297241) (lf 122060556427418) (lf 3326211)) (node (lf 1008894837821505680) (lf 4228358193) (lf 811075) (lf 3522871)) (node (lf 128105521160359) (lf 128107668971721) (lf 139104396091627) (lf 3342701)))) (node (node (node (node (lf 565253) (lf 3408255) (lf 565253) (lf 565253)) (lf 129204361732267) (lf 129207314800843) (lf 69826438324303)) (node (node (lf 46732801187861) (lf 128654135607336) (lf 46732801187861) (lf 46732801187861)) (lf 3557187619) (lf 1531274456545771540) (lf 16712016057)) (node (node (lf 2214830101) (lf 139653412798566) (lf 2214830101) (lf 2214830101)) (lf 104466155389082) (lf 9298154428528259072156) (lf 3260687)) (node (lf 3557105701) (lf 112713432342723) (lf 128108608413863) (lf 3490121))) (node (node (node (lf 79791760533807327459983364) (lf 16107217008) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 11879686315) (lf 15906480331) (lf 140203773485263)) (node (node (lf 100615985504407) (lf 117659958689846) (lf 100615985504407) (lf 100615985504407)) (lf 31339772796951) (lf 999917878962077846) (lf 1720444884026638398)) (node (lf 1302559) (lf 1135011022429913260) (lf 123710025162911) (lf 3227941)) (node (lf 56628003266595) (lf 56630687948871) (lf 136904835670185) (lf 3473751))) (node (node (node (lf 9961593105864873607174) (lf 15704580202) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 4228243499) (lf 7449862223) (lf 1657386792527724592)) (node (node (lf 119307817394327) (lf 117661166649416) (lf 119307817394327) (lf 119307817394327)) (lf 31339772813353) (lf 1794139) (lf 141303956250849)) (node (lf 14966579351) (lf 105015911309487) (lf 141302345490593) (lf 3211569)) (node (lf 6715398561535624495238) (lf 8486466157489704943750) (lf 130857723322538) (lf 3539301))) (node (node (node (lf 1204243) (lf 2031761) (lf 1204243) (lf 1204243)) (lf 8781505959783715651750) (lf 132505178595529) (lf 9445818463007429755056)) (node (node (lf 50031738707987) (lf 119861129461846) (lf 50031738707987) (lf 50031738707987)) (lf 833265998702641304) (lf 1810525) (lf 3482023)) (node (lf 2885984291) (lf 1441185969377509408) (lf 6913024035) (lf 3522875)) (node (lf 101716705222793) (lf 8560262142083443769480) (lf 139104127639725) (lf 3441009))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x177249ac0c30979 0x1c6c02f4937871a 0x1bb440b871a9273 0x70c49dc00300be) (w 0x106c1c8493d8382 0x25061e784b8927f 0x13d24a1c3570d75 0x251e20f89458a96)) (q (w 0x17f62ff85fd00b1 0x1c3a4a4c81d0ed9 0x252e02886e9102a 0x10842f1494d8006) (w 0x1ba63748002929f 0x165a4a8c6eb0132 0x1bbc38849538c1e 0x1c6e38d871180a2))) (q (q (w 0x1624aac2790321 0x177c2f28251087e 0x256619b85fc92af 0x252a4adc51500b1) (w 0x1eb24a5c0030342 0x1d8c15b495d8e0a 0x25743dc495f8df6 0x258e0dd82c092c3)) (q (w 0x1f6a4b2c0af0585 0x25a62c489678dfe 0x1f9a4b5c11509ed 0x25be3b9896d9006) (w 0x25c605a80b31279 0x18d44b9c6d30d91 0x25de21f84fa92eb 0x1b224bcc5750ba9)))) (q (q (q (w 0x9f4036497b8dae 0x1fae40e87ea92fb 0x25fe2ba85e90ba5 0x25f24c0c22d0bc9) (w 0x95c10c497d88de 0x1bb42bb80029307 0x123c34346ef8dde 0x261e2b9858a930b)) (q (w 0x1f824c4c39b0b19 0x1fe43ac498b903a 0x1e52399c7330eb3 0xf3c2d347959022) (w 0x263e4098820931b 0x264e36089918f7a 0xefc255845f0b29 0x1e7e380879e932b))) (q (q (w 0x1de24cbc7d70b19 0x266618487798e0a 0x16323a3c8110e8d 0xedc2ca499b8ae6) (w 0x267e2a384c0933b 0x1d9a4d0c81d1035 0x26962c689a392ce 0x1da23d7c8190f5d)) (q (w 0x26a63da89a78fa6 0x26ae3ed88030f65 0x1bec4cb49ad8942 0x1c0638087b4932f) (w 0x1c0c3b549af8942 0x26c621084fc8ed7 0x12ea4d9c2f505a9 0x1bec3f149b58a46))))) (q (q (q (q (w 0x26e64a48760936f 0x1b2a4ddc1d505a9 0x207440249bd8c5e 0x1d3a4dfc6870ec2) (w 0x1234250474f8dfe 0x270e00f801b1383 0x206c38287fb0cb1 0x1c1440d86bc938b)) (q (w 0x272630b86b8938f 0x1cba4e3c9c70ec1 0x117c35d472f902e 0x205439649cb8d7a) (w 0x1c143ea899a8e5b 0x20743c249cd9036 0xf3c25f476d8eda 0x27464c786ba939f))) (q (q (w 0x162395c7d30e55 0x20643eb49d38c06 0x275e29984ba93ab 0x1d8a4ecc4c30975) (w 0x276e3c387639032 0x1b24eec3af0b29 0xf3c2d149df84f2 0x278e32186c893c3)) (q (w 0x165a4f2c1d50b49 0x16624f3c5730c26 0x15cc2ca49e98ae6 0x274a4f6c61313d7) (w 0x180433f49d38c02 0x1c143ea858c93df 0x26843ea49f19036 0x1d36409874c93e7)))) (q (q (q (w 0x1d424fac6230d71 0x45418f47518e06 0x27e6344884493ef 0x1f863f0881d0f31) (w 0x1be602f86f90e45 0xee42ca47238fa2 0x21024fdc57b0fa3 0x1bfc41149f993f2)) (q (w 0x1f524fec7db0d76 0x20743dc49ff9316 0x28064b084aa8f73 0x12aa3dec8130f79) (w 0xd4435e4a039322 0x281e314897a940b 0x1ecc37f87db0b19 0x282e1a886ba9413))) (q (q (w 0x12fa506c6310b45 0x1e72507c53b0796 0x16c433f479d9006 0x284e1e685a29423) (w 0x19f250ac4d50add 0x256a50bc46b08c2 0x18cc33e495b8a2e 0x286e22383aa9433)) (q (w 0x1692506c3d71419 0x82a50ec63303b2 0x14c19f4a1f83aa 0x10ec1d5433f8682) (w 0x268c2c54341871a 0x1024202894c9443 0x139427180fb01fe 0x1272511c213042e)))))) (q (q (q (q (q (w 0xe6c2c48a259356 0x28a604e82b6944f 0x1ba2515c3b90955 0x26b42c446e98dd6) (w 0x28b61cd85888dd7 0x28be246809d093d 0x142518c5230ad9 0x75416c470f8e1e)) (q (w 0x28d62f48a2c9467 0x21fe441868910fd 0x2702441c32306f9 0x10b420549c1813a) (w 0xb0a2eac5d50ba6 0x2bc2574a378536 0x28ee11d837a9473 0x1bb238dc71b00bd))) (q (q (w 0xc3a286ed902e 0x5a404d80da947b 0x5a62f485888137 0x27443b84a3f8aea) (w 0xa8c3434a418582 0x17b41ce85889487 0x6ec2cc4a458aea 0x2bc1a382c2948f)) (q (w 0x292e30d85969493 0x2012526c2a30585 0x123c4c284a112ba 0x293e30d859492bb) (w 0x1e2a528c7d50b15 0xe6c4d647038e06 0x109427e478b945a 0x294e2ba858a945b)))) (q (q (q (w 0x1bee37d87d70b15 0x16aa3ebc1db0b4d 0x123424f4a5583b6 0x1bfc3ed898894af) (w 0x1f6e30686c88dff 0x1d8252cc6110d71 0x123424e4a5b8f72 0x297e144865894bb)) (q (w 0x12b252dca5b056d 0x280452b4a61815e 0x12ac4b0849c9403 0x258624683b90736) (w 0x298e3dd8819100d 0x20143434a659486 0x1f4c3ba47058e0a 0xc8c1854a678f82))) (q (q (w 0x15cc0e0859694d3 0xad44d1898894d7 0x204c3f24a6d833e 0x1dc2538c82114df) (w 0xb0441087719026 0x201a539c351140a 0x1a1c2cb89b7936e 0x27415c4a758376)) (q (w 0x29e64c587ac94ef 0x179c2c44a7b893a 0x29fe41086b894fb 0x261a37ec7e50dfa) (w 0xa6c15a4a81833e 0x2a160cf82b49507 0x1fea543c64f0bb9 0x195c40dc81b103a))))) (q (q (q (q (w 0x4c08a8a2c9513 0x200c3f385949517 0xee43f3c4ab0f7e 0x1c7638e805e951b) (w 0x2a3e16189710581 0x29841a88a670585 0x1ae2533c0af05ca 0x17a45294a919406)) (q (w 0x2a561dc89ea9527 0xada54bc34b0d75 0x20023dac7b5134e 0x263c40448019006) (w 0x184c4c7c6870d72 0x25b43df49a78ae6 0x1b4c31786c89533 0x2a7630685de9537))) (q (q (w 0x130254fc6390d91 0x2a8600983d50196 0x28b6009808f1459 0x1ae23bbc78d0eed) (w 0x20963e087d3104a 0x16223ecc8130fb1 0x204c3d849ab9356 0x2a8e36886c88f63)) (q (w 0x1272552c36305b1 0xa7415a4a099412 0x1a1c53184aa954f 0x16544ff858894c7) (w 0x2aae1c684249553 0x202a556c9a30569 0x205438c496992d2 0x1a1c4db85948e33)))) (q (q (q (w 0x15d448b49b78772 0x21940364aaf8ae6 0x67c5568a809563 0xe6c4b48984955b) (w 0xa7414d88b892d3 0x2ace1b586cc930b 0x67c55ac39b1411 0x18dc1b286ca956f)) (q (w 0x277e01a89de9573 0x201640e88051485 0xb02403c8070d0d 0xb8c1518a43868e) (w 0x289e2b98a269577 0xcf602a80570679 0x2af628d851d00b1 0x1f9255fc36112f9))) (q (q (w 0x14bc35e47e593a2 0xdc4033836e93a3 0xdc60ed82d886df 0x1e42560c1d505a1) (w 0x15c3034791902a 0x4bc4ab46058c0a 0x165a303c31f062e 0x11d41ff49578ae6)) (q (w 0x23c624a88f09587 0xc62562c47507f5 0xebc5624ac78256 0x2b261168316958b) (w 0xb12565c61b0d71 0x1002566c5a70366 0x13640794acf8082 0x63c18b4ad18082))))))) (q (q (q (q (q (q (w 0x2b560c681ae95a7 0x2b5e046812d0149 0x2b662df84d90d51 0xa56dc22b062d) (w 0x111433e46ed8dda 0x125425544458cf2 0x9941604add8a4a 0x14f43664adf84ce)) (q (w 0x2b8e29b86cc95c3 0x17a572c2450461 0x89418b47198e32 0x17e42fd805895cf) (w 0x2bae0ad831895d3 0x1d923f6c8190fd9 0x176c27d47659026 0x2bbe02080f495db))) (q (q (w 0x1fc2578c4c30971 0xb844b247f19006 0x107c31d85dc95e7 0x19e4232867e95eb) (w 0x2be640d86ba95ef 0xd0a57dc3d70b55 0x4ec2908afd80ae 0x2c0611f829695ff)) (q (w 0x1a0c15281a30b15 0xd0601383409607 0x2b5a555c43b1555 0x940d54ad78046) (w 0x6b601281ac8357 0xeb20d7c025035d 0x9c1d343ad804e 0xeae01383aa874f)))) (q (q (q (w 0x5da0f0c03503c1 0x940d8417780f2 0xa5e03d82968363 0x342053c023014d) (w 0xd40ef40d18066 0x33e01980ce83bf 0x32a066c0330199 0xdc4be40cb8066)) (q (w 0x8de11b898292fb 0x10a022c0310089 0x1e40bc40438062 0x1e603c817482f3) (w 0xa520bac07b0531 0x8c052429580f6 0x1f603e848a8047 0xea2018c031008d))) (q (q (w 0xdc1ed4047804e 0xa6601b83dc814b 0xf7a1d4c03707b1 0x9c50d43d9806e) (w 0x1ee03d8b00804f 0x2821edc24115a9 0x1d423d40a18036 0xf600c803c87bb)) (q (w 0x11e201fc019007d 0xbc1e143df80ea 0xf0601783c08787 0x7120e4c02d0391) (w 0xb40e341c5805a 0x2de01580b6838f 0x5aa0d1c01d0345 0x1cc145416b80e2))))) (q (q (q (q (w 0x2e601580b88517 0x2afa23cc2fd15a1 0xbf456c447b806e 0x260e30789fa8917) (w 0x2a8204dc2e90135 0xb449e49fb801e 0x25c60158970927b 0x25a250dc5731551)) (q (w 0x1bc40014aa18aea 0x1bce37980028de3 0xa37ac6f50005 0x1c5402840038dee) (w 0x1c4e38980508def 0x17a028c71700a1 0x1c8402f47158e3e 0x53639a814c80bf))) (q (q (w 0xe22134c75d04d1 0x202c34343898f1e 0x1c7e40486868e2f 0x1a1a390c80d0d0d) (w 0x200c1344687901e 0x1cd63e987c084d3 0x1dfa3aec7d30f91 0x1e340a6477f8f1a)) (q (w 0x1e3640e87c2829b 0x1f123bdc8190ef5 0x20641c4478f9032 0x1f0640c88068713) (w 0x1d0a38fc8130e3d 0x20543a94743902a 0x1cf640b873c8ea7 0x1e823aac8170ea9)))) (q (q (q (w 0x204438547a1902e 0x1c9640887248e17 0x1cfa393c8110e4d 0x2044378473f9022) (w 0x1bce3fc86f28de3 0x1c5237bc7f90ded 0x1f3c38647158ff2 0x1e963e787a48e1b)) (q (w 0x17a37ac7cf0de9 0x1e0c3a0405f8f9e 0xe3c180028e83 0x5a028c78300a1) (w 0x19400b40338066 0xd601a801680cb 0x5a01bc037002d 0x18c00b406180c2))) (q (q (w 0x1e0e426801680c7 0x5a3e1c85d002d 0x214400b47c59096 0x1f3e42a80168f93) (w 0x5a3e9c85f002d 0x219400b47f990d6 0x201e42d80169007 0x5a404c869002d)) (q (w 0x215c00b480b90a6 0x203e42c8016901b 0x1b200bc861002d 0x34036400b8016) (w 0x3e007806c801b 0xfa01ec0290079 0x1bc01e40298052 0xa60378028807b)))))) (q (q (q (q (q (w 0x10a01fc0210089 0x8401840438042 0xc6135807a8043 0x1e0a012c02507b5) (w 0x20ec3e140459056 0x1ee41487c480db 0x1f3a1edc82d0f91 0x20f43e947839066)) (q (w 0x1f1642487f88f87 0x201a3e4c8431005 0x211c40447cf9072 0x1fe6417880a8fa7) (w 0x203a401c8351019 0x20fc00b4807906e 0x202614d8b02802f 0xb043b6c76d06f5))) (q (q (w 0xa8c1a382e30376 0x6ae12081aa9017 0x9162ee82450bc9 0x2a12406c4210721) (w 0x6aa407c29d05ce 0x91430541ab831a 0xd42d548118bba 0x15408b4813806e)) (q (w 0x205e11f85de902b 0x8240cc0c705a5 0x57c066402180ee 0x199c33785dc80ef) (w 0x19403085528cdf 0x20a61ab86bc903b 0x45a415c5750b11 0x183c2e8482d82b6)))) (q (q (q (w 0x20ce1a586bc905f 0x33a41ac57b1495 0xcc25e40cf82be 0x16bc2d14837806e) (w 0x1794122822e9073 0x177241dc06b08d2 0x2ba42ef483d95d2 0x7642d5483f845a)) (q (w 0x9dc13d81909087 0x21261168606908f 0x203a425c2a30581 0xd2c4e3880f8646) (w 0x21461ce849c909b 0x115c1e180030f2d 0x1dac4074003805e 0xa7442ac68710a7))) (q (q (w 0x21663e0881e90af 0x1c9c38e48299052 0x216e14e87c08e4f 0x233a405c2891015) (w 0x3fc4a6485d868e 0x1bc43ab821a90bf 0x219640f86b890c3 0x21a62bd861b131d)) (q (w 0x21ae14482e706f5 0x20d24c7c2890cb9 0x5f40e449c78376 0xad20f4c1eb03d2) (w 0xb4a194c3290336 0xa241bd4a4b8186 0x22844358928950b 0x2afe06184ba9553))))) (q (q (q (q (w 0x17d62fa80510fed 0x1fde24884930dd1 0x250a4dcc9b9101d 0x126c2c64ad18c26) (w 0xca224dc2b90d02 0x1dfc4134329853a 0x2b66344891295ab 0x2142580c6270b45)) (q (w 0x2b6448848518a02 0x2c162348aaa9607 0xfa2583c19f0b21 0x2c01a4b098076) (w 0x27c15b4b0b801e 0xcae14e832b161b 0x12b2587c48d0e3d 0x88c2ef4b11891a))) (q (q (w 0x12442c0871e9627 0x40c399821a8b03 0x2c561cd85908e67 0xb0c56f87270171) (w 0xc8407b830a8e4f 0x2c6635a84f7162f 0x128258dc5751245 0xf5c5854b1d8736)) (q (w 0x1c145284b1f83b6 0x2c863da8a5694a3 0x26d2591c48d1211 0x207c16186bd0152) (w 0x63c11749b58ede 0x124424986ec964b 0x1bbe2bc86ee964f 0x2622594c3cf0b55)))) (q (q (q (w 0x15d44584b2b8ae6 0x2c9e0cc8b26965b 0x1c5a22ec45d0955 0x132c55f4b2f92da) (w 0x26664cc87609663 0x246a599c74f03cd 0x12642564b358c36 0x343e44b378102)) (q (w 0x11600680449673 0x2160a280850205 0x2c007800d07b5 0xd6449c410390e2) (w 0x1d5410d435986b6 0xf6e0eb82d086b7 0x1ce2438c1dd0b55 0x56c27d4b3b8e2a))) (q (q (w 0x2cfe01d83e4967b 0x10ae272842b09d5 0x109259ecb3d09e9 0xfac1d34b4188ce) (w 0x20b427d4b438716 0x2d1e2b9871e968b 0x21ae1a5832310d5 0x12aa5a4c4c91281)) (q (w 0x125c2554b4b891a 0x24e4308835a892f 0x1aec0ca814704c2 0x1d9415b41959396) (w 0xd6e59d816a84c3 0xe9a24bc3b1092d 0x2aa259dc38d0876 0x130c4a04aa98646)))))))) (q (q (q (q (q (q (q (w 0x2a161918a849283 0x2a9c18581950611 0x1d943bd89a10652 0x6563c487870f0a) (w 0x203c3b187871551 0x17c458343298696 0x25443874aa9873a 0x2d362bd87c092a3)) (q (w 0x12ba5a7c6110d75 0x28fa5a8c02f0056 0x186435d4b538736 0x1d4039865c96ab) (w 0x2d664b3871696af 0x29620cac1951509 0x2d6e51f8a8593e6 0x2d7629f853b1615))) (q (q (w 0x245a194c3291141 0x2d7e35c8a590c26 0x29da4d4c9a90941 0x67c5494b6185d6) (w 0xe3c23383a89527 0x2d962ba8a6c96c7 0x652298c7230a61 0x24ac1a5832305ce)) (q (w 0x213434488671102 0x28a20cac329053a 0x1c04390472385d2 0x65434488a29453) (w 0xed454841958652 0x8e410d43298c2e 0x123c272421b82fe 0x1da43808b1c8473)))) (q (q (q (w 0x2a4631385a4876b 0xca58ec52913e9 0x254a5b3c00d001e 0xa8415b49538af6) (w 0x98c1624095812a 0x55c06542c58586 0x15e414f87c096d3 0x252e0cc894a96d7)) (q (w 0x2db62bc829f0e3d 0x13f409d843d00b1 0x2c3e74b6f89ee 0x16223e7c879001a) (w 0xd8c18b487996b2 0x15c40aa807896e3 0x1a0c15a4b738ace 0xb141a7871896eb))) (q (q (w 0x2d6454942c58586 0x27543fe4b778aea 0x18442c48b7994be 0x90c18f4b7b8aea) (w 0x257c3b74b7d8632 0x1dba5bfc2c312bf 0x12242b84b818f82 0x2e161c583d89707)) (q (w 0x12825c3c48907fd 0x123404e87b58f6a 0xd1c5c082c29713 0xce419d80589717) (w 0xef41df893a8677 0x2e3e2dc8400971b 0x16623f0c7e107cd 0x182254cc4af1532))))) (q (q (q (q (w 0x294a5c8c05500a6 0x5540bb4a538342 0x2e4e05f80ea82ab 0x25325cac46909f5) (w 0x1b2a4a6c39d0732 0x296c5304b978c72 0x79a52dc48d013a 0x1a044d44b998512)) (q (w 0x67c1cd89890572 0x2e6e3d789b49353 0x2e762bb85790dd1 0x168c2d3863303bd) (w 0x25d62a08974973f 0x1ebc3e085830939 0x2e8e1a882c09743 0xca25d2c22b0bbd))) (q (q (w 0x2b7c32c43298a5a 0x49452b4ba78506 0x47c52b41258252 0x47e092837d0246) (w 0x48e217843114b9 0xdea092c6d50d91 0x29d2090c37f0242 0x28e2094c60f0af6)) (q (w 0x44c27b4a578772 0xe0e1c1840a94eb 0x102e057809d16fd 0x14943ba873514c1) (w 0x1bde37b87809753 0x1e0618b82730461 0x1c625d5c0830201 0x1a243e94bad8c3e)))) (q (q (q (w 0x1f2400280070012 0x160048007000a 0x1e16e83471105 0xb0a004c32f1619) (w 0xa6c16e834f016a 0x2c362928a729107 0x2ebe1158365063d 0x71a5d8c27d06e9)) (q (w 0x9cc2ef4bb38e8e 0x2ede22d8594976b 0x2ee614d82dd1715 0xad25ddc1d30b51) (w 0x28c251dc32d1476 0x15043644a3182ca 0xa9c24987c0977b 0x2efe12c837a854f))) (q (q (w 0x2f060c2817d0569 0xb625dfc263177d 0x9e40f04bc383c2 0x30c26389d6978b) (w 0x1b3c33386cc978f 0x2f2e13782969793 0x2f3627a84710bb9 0x2f3e06184c70979)) (q (w 0x2f4620f862b0bb9 0x1b3254cc3b91531 0x149435e4bd38da6 0x2f5e26a83fa97ab) (w 0x12b25ecc0090e1d 0x19d41064bdb8a4a 0x2f76140837a8ceb 0xe561ca85770b19)))))) (q (q (q (q (q (w 0x26225efc61b0d75 0x1a0e0cf89a90d06 0x2ed24d4c49517b5 0x2ab25dac1e104f6) (w 0x79a556c323053a 0x2c42142c285033a 0xd240a64b118a4e 0x2b4588414d81fa)) (q (w 0x2f6e05284c09623 0x2f8619681a10575 0x26b61cd89ad0d05 0x15b25f1c5b113c9) (w 0x55c06646658cca 0x2f9e36986ca97cb 0x26b25d2c63d1749 0x2fae2468be9813a))) (q (q (w 0x2fb60cc829f0571 0x36a5f7c1650ad9 0x252a06dc4ad1462 0x1afa4a5c39d0732) (w 0x16aa518c52f06aa 0x9041174bf18c72 0x2fce09781168483 0x17425fac5250d71)) (q (w 0x144ac4bf78c1a 0x17f600285fc92b3 0x256a02cc00500b1 0x144e9495b800a) (w 0x2ba60028ae893a7 0x2af2303c0050c0d 0x144094abd800a 0xde00280369027)))) (q (q (q (w 0xd241bc005106d 0x140324035800a 0xce002803280cb 0x20f2030c00500c1) (w 0x1440e483d800a 0x18e0028062903b 0x20fa424c0051091 0x14585483f800a)) (q (w 0x2c7e0028b1e9617 0x2d725b3c00516cd 0x1419d4b5d800a 0x160028b6e8677) (w 0xb025b7c2870e35 0x1ea5fcc29b05ba 0x21b4006800f0016 0x21b65ca84f680f7))) (q (q (w 0x290e46c8a431199 0x34005800f0ff1 0x74c2d247f990e6 0x16325cac5b110e7) (w 0x2dd63ec876516ea 0x2fee225813b00b1 0x181a12dc25b16a9 0x175e2eb824f12aa)) (q (w 0xb4a4aac22d0bc5 0x17425aac2d5178a 0xccc18b4bc58bd2 0x67c510880e8667) (w 0x2ff63a481c49443 0x2ffe1ff8b850801 0x342600c60d0b45 0x22e07a80f30116))))) (q (q (q (q (w 0x2a32601c11509f5 0x45418e4c05891a 0xb640fb82d2980f 0x168c0fb85c69813) (w 0x2743c54c0b8b56 0x303e21084f4981b 0x195a608c35112c9 0x117222ac45508be)) (q (w 0x14bc256445d88be 0xa0c5b7445f815a 0x304e297893896df 0x305624a85251455) (w 0x297a052c38f0149 0x165a57cc61115f2 0xd442b981bb0fca 0x305e2f9870e8fcb))) (q (q (w 0x64260cc2f70199 0xd5435e4c1b8362 0x2e3c5c283fe983b 0x307e0668b54970b) (w 0x2bca610c38b0755 0x28f40e24af38536 0x15e40be858a947b 0x308e2df840082fb)) (q (w 0xb42526c3471499 0x8b42ef4c25839a 0x27764ee83fa984f 0x2fe2198c6f70661) (w 0xb8415b46f786a2 0x4c08b4c29813a 0x30c17782d49857 0x30b61b182d085df)))) (q (q (q (w 0x212a541c2dd1505 0x345854c2f86ae 0x277e43f89de9617 0x30c645081d51235) (w 0x30ce46686891195 0x204a61ac15f05b1 0x21fc005800f001a 0x2f960478be4986f)) (q (w 0x1b2509ca13186d 0x21fc006800b001e 0x2da60478b6880db 0x292120c18d0481) (w 0x9cc59240a588ce 0x2e563198b94964b 0x20ea527c57b149d 0xe14001483b88e2))) (q (q (w 0x2ab61738aac8007 0x296a5e2c5751789 0xbc5c64a5b85c2 0x252e00e894a971b) (w 0x191e323806b0c91 0x296a324c5ef14a5 0xb946084a538536 0x2dee2f48b7a94b7)) (q (w 0x2c2a0cac1e30329 0x32425d4b0b90fe 0x30e613d8b0a9823 0x25f261dc0410415) (w 0x1b2425c8c3d82ba 0x21fc262853d0976 0xeaa61fc6d915c2 0x31061fe83ff0882))))))) (q (q (q (q (q (q (w 0x2a3400988eb07b2 0x1a7c17b804300ee 0xb4416c82f50d42 0x241c246891d0ae6) (w 0x148c345868911f6 0x2c3e94c4390fe 0x311643f800d001e 0x255c1df89710959)) (q (w 0xe644b687bb0b2a 0x17a443c87170f82 0x18dc320892b124a 0x310c619829b188a) (w 0x148c2a085431872 0x22d436586cd0c1a 0x15cc44088450d1a 0x241c24686d9123a))) (q (q (w 0x1a2c34488fb187e 0x6645c684aa92e3 0x2cc3b587bb154e 0xc8c34387c1016a) (w 0x23644c282dd1772 0x9541b483651866 0x148c2a08161188a 0x2204422868d116a)) (q (w 0x30fc483848d0ae6 0x12ae345868911f6 0x15cc23c88551145 0x165453c8a5c90ab) (w 0x215447583b90736 0x15cc26b856b09fe 0x257c4b24855891a 0x2154205889292bf)))) (q (q (q (w 0x23644c282dd0646 0x5740a983671866 0x22d434588fb06d6 0x1a2461f89070d1a) (w 0x12ac364860d068a 0x13fc06d440b8db2 0x1ebc3958735093e 0xb844b2876f0eea)) (q (w 0xa6c24680af013a 0x228c24588ea81b7 0x2a3a3baca9316a6 0x262c4a48595077a) (w 0x224c16e87750faa 0x219c422829b01b6 0xfe206dc5731102 0xe6c47584d30b7e))) (q (q (w 0x2ab443c88a30726 0x23341b188d9053a 0x249449585e901b6 0x113c31f863508ca) (w 0x9f4205897d188a 0xd1425586c90c1a 0x30fc483848d12e2 0x22d434588fb0db2)) (q (w 0x1a2448e85730d1a 0x122c44940db90fe 0x12e2205c8a311d6 0x9f432544ab8796) (w 0x215632086ca8eeb 0x153c4b8c63f0d91 0x21561b4885494f3 0xefc1de8777151d))))) (q (q (q (q (w 0x2ee62468a630d0e 0x181a621c1390685 0xb42303c87f0456 0xe645474c4783a2) (w 0x4c42238520951f 0x31261a084fd09ea 0x36e34480db1225 0x1792625c5730b11)) (q (w 0x2c5b34c4d84ea 0x30f43644b6790fe 0x45a627c87f0d9a 0x14c2904c51811e) (w 0x13d4098811698a7 0x10f42124c5589fa 0x22a415188a698af 0x1a3434488b4914f))) (q (q (w 0x16e426983f898b3 0x31761dc8a1a98b7 0x186c3f24c5f8736 0x1642eb806298c3) (w 0x108420c810d022a 0xd0c18b45d790fe 0x319623689de98c7 0x319e0b085a50b46)) (q (w 0x1f04634c81f0d81 0x1692636c35718d7 0xe6c50d4c6f83ba 0x31ce26284b898e3) (w 0xa5263ac4c90149 0x5841694c77847e 0x1a5c2b34c7982be 0x2ec0304c7b8d3a)))) (q (q (q (w 0xd5c15182c68177 0x31fe23a865698fb 0x10a640c2fd15dd 0x2e165c2887f03fe) (w 0x320e2f384750ced 0x182642c15d0121 0x16f433f40c5818a 0x322631a86c8990f)) (q (w 0x2eaa645cc591165 0x51e27484e3028e 0x1c6439f8809174d 0x13da404c70f0e26) (w 0x43418e4ba782b2 0x2e9e0b08ba69757 0x1b3a628c15718a1 0x16dc4c64c8d8c8a))) (q (q (w 0x323e2da85a4931b 0x164286810709ed 0x8c2648c87f0832 0x108a20ec015083a) (w 0x8ba649c467071e 0x8be2f185dd04ee 0x1afc64aca7112ad 0x79c1bb82b4992f)) (q (w 0x25243a8876b0582 0x67c2c687d50fbe 0xdde16f81bb0ae6 0x31423a8c16115d5) (w 0x267c27a8aeb8262 0x16924cfc46b09fa 0x21fc16a85a7187a 0x21fc0078044987b)))))) (q (q (q (q (q (w 0x198e3318664808b 0x199643f85fd0bbd 0x15ac2b7844300f9 0x32661a8892c8887) (w 0x326e3658c3905b1 0x21fc2a5854d1561 0x21fc0078b389563 0x25617480949673)) (q (w 0x6ba64ec2f31495 0x37416c41af849a 0x143c02c4c9f85a2 0x16a2287c87f0a26) (w 0x2c007800d006e 0x162289c87f1616 0xc5c18c8225021a 0x21fc4ac4ca190fe))) (q (q (w 0x17f643f85fc92b3 0x25f202cc87f00b1 0x21fc01f497d90fe 0x10e43f8042807f) (w 0x274a4adc87f12b5 0x21fc57449d390fe 0x2af643f8abc95d3 0x3a23dc87f08f5)) (q (w 0x21fc005400f90fe 0x3643f800c8017 0x212241ec87f1079 0x21fc41f484990fe) (w 0x2c7e43f8b1e907f 0xcea5aec87f16b9 0x21fc002433b90fe 0x21fe43f8bfa800b)))) (q (q (q (w 0x2fee315862d0015 0x1b3413b84710015 0x18444fe4ca38d96 0x329e1108316994b) (w 0xb8c15281b51745 0x2a362928a8c854b 0x1c6a45fc351117d 0xcd402c471b880a)) (q (w 0x19143654ca9866e 0x8a6114800c9957 0x1bf630d86fd1069 0x2b9a656c6d515c1) (w 0xbd40214caf866a 0x276c15a4cb185ee 0x106402c42b586f6 0x276e27b84f5021a))) (q (q (w 0x32425d6c6211759 0x19145b34c918a72 0xda41684cb38c86 0x16dc2d44cb583ba) (w 0xbb61768c46996f 0x82c1048247052d 0x2c0068806852f 0x4d403c4807801e)) (q (w 0xf5c00580369973 0x1cfc3894cbb87aa 0x19dc12582948e7f 0x18ec5b34cbd8cfa) (w 0x2de42c54cbf8c7a 0x3c3e24cc18bd2 0x9bc33d4cc38016 0x331e61c85a6998b))))) (q (q (q (q (w 0x11ec1af8361186d 0xf5401b447b87ae 0x332e21085dc9993 0xb62666c0bf05ad) (w 0x15040924ccf896e 0x334e0e882d699a3 0x33561b4836b001d 0x25f266bc63717cd)) (q (w 0x12fc57086c906d6 0x16aa66cc0c3098e 0x90c1184cdb859e 0x33760ad831f0ea2) (w 0x2a4e54985e916f1 0x2a6a05ec0bd0609 0x153c5854cdf8a7a 0xf3c65b454f8aa2))) (q (q (w 0x217e07d885e8aa3 0x2d9a50ac4891429 0x13ea65bc62b0c5a 0x330a670c86d1556) (w 0x1e7c3904cc3801a 0x1e7e1dc848d07c6 0x338e2f4857510f1 0x33960ab808f01a1)) (q (w 0x20f2673c27906e9 0xb02674c0590832 0xcdc02c4ceb927a 0x33be34783aa99db) (w 0xc0410081fd04a5 0x34402c807901e2 0xfd418a810d0ad2 0x133425c8693094e)))) (q (q (q (w 0x11841a083a710da 0x1b9c27a841108ce 0xd8c03480150022 0x11ac36444cd8a96) (w 0x1336266854b09ea 0x1336266831110d9 0x1b9e27a841119dd 0x152c677c34109e9)) (q (w 0x152c37384cd0d16 0x2d6c47b44cd802a 0x2492373c8fd11ea 0x23de495893316b6) (w 0x33c60c881db19cd 0x33c6678818b0b55 0x1a40c881cd19cd 0x33cc0d3869499e7))) (q (q (w 0x1b9435a41a78b86 0xc541888cf1034e 0x13d427d853508e2 0xd0402383eb00d2) (w 0x16220d3c4cd002a 0x1a3c497469593e6 0x11ca0d3c1a713e7 0x2472678c9550c8e)) (q (w 0x1a2449989250dfa 0x33ce29181910366 0xc54679868d0361 0x245a679c95509f6) (w 0x33cc6784cf596f6 0x11041f585b30b7e 0xeac1a0804700ae 0x13360d384cd002a))))))))) (q (q (q (q (q (q (q (q (w 0x239e48c83b911cd 0x233445a829b06ed 0x13321bbc91d1146 0x19ea0d3c1a70d16) (w 0x248a266c2950dc2 0x24c448d8c970c36 0x24ba678c3450366 0x6440d88cf38d22)) (q (w 0xc54291854b19e2 0x16f44aa84fb09ea 0xd0402380570b5e 0x33c60d380150756) (w 0x5467885b9008d 0x2cd449141a7834e 0x33c64f981a6966b 0x33c267bc8210d79))) (q (q (w 0x13e20d3c1a70d16 0x45c1b98cf18a96 0x441d5834100aa 0x69c0358069002a) (w 0x3cc099802299f3 0x541d3413381e2 0x24ac51f892499f7 0x15a4345891099fb)) (q (w 0x45c0958cfb07e6 0x13d4436841108c2 0x69c03480110a96 0x4b408b486d99f2) (w 0x1a40358372825b 0x69e0d3886d19f3 0x21b6008811709f5 0x33ee0b0815909f1)))) (q (q (q (w 0xa8c461486d90da 0x1af449848c390f2 0x21b267fc7d51342 0x541d5834100aa) (w 0x34060ca88b290db 0x340e13e82750bbd 0x33d644e8cf51231 0x24a44508b7b1245)) (q (w 0x13ea682c93116f7 0xc4435a4d078622 0x342629984fb0dca 0x2244246829b14cd) (w 0x22cc49889051196 0x342406880f10dce 0x6440d881fd0b7a 0x4449786910046))) (q (q (w 0x89c4ef852312aa 0x584006835f06ca 0x24942f4892a8dcf 0x20843ec8cfc94cf) (w 0x148c67ec9330d7a 0x34243488c1a9a13 0xd9437385bf0b72 0x58400689df044e)) (q (w 0x25541f983f509ea 0xd04023805500ae 0x541a283930756 0x320d3c86d034e) (w 0x642373c36506ce 0x27cc0d3486d844e 0x1af42f4869493e7 0x306e49989251256))))) (q (q (q (q (w 0x342e55783770b76 0x69e0d3868b13e5 0x27ce1f5838b008d 0xeb2686c4410cf5) (w 0x2052687c3f10882 0x344602383ad0026 0x23ec4958a3511d5 0x5a44954a35924a)) (q (w 0x16e44974d13924a 0x16aa68ac0671a22 0x12340944d1793e6 0x233445189070546) (w 0x249447d891d1256 0x24442d985bf11b2 0x34441b485370a8e 0x1f64689412980ce))) (q (q (w 0x2abc60d4d199042 0xe4c4978c1b8b66 0x19c6888523068a 0xd0427d84f50252) (w 0x236046812c8253 0xd0427d8d150251 0x4bc61583aa8253 0x4b635a8691067a)) (q (w 0x2c0a615c0670d8a 0x346e33d8d158dba 0x2dec4938a3f1259 0x4bc6284b7b99fe) (w 0x248c0b489289a3b 0x24c435e88210fb2 0x346c68b8aaf02d3 0x9f468783450726)))) (q (q (q (w 0x30ac291826f04f2 0xd0427d812909ea 0x2442094c1290d12 0x20541d54c2b8a6a) (w 0x1f3a40ac00f0016 0x33c427c800f0a6e 0xdcc1a08945102a 0x4a6094834119f6)) (q (w 0x33c633d8697125d 0x342a68bcb1b02d1 0x33c468b85ab0d1a 0x343c4f983930a46) (w 0x1dc451b88ca99e3 0x33de4988cf71a17 0x2f6268bc2dd1195 0x19240e087f70eca))) (q (q (w 0x33fc37e88691042 0x232c48d829b17be 0x21f447c89311246 0x12f41f983ad084e) (w 0x33dc054802b13f2 0x148c4f986dd0aa6 0x16ac5578d1702d2 0x1a4435a86891916)) (q (w 0x13d4188852319e2 0xd94137835f09f6 0xe4c035827d04f2 0xd0467d89f3068a) (w 0x2514622402b8252 0x2ce25ecc34119f6 0x33bc6158cf18016 0x1f0c5ad80169857)))))) (q (q (q (q (q (w 0x30aa67bc00f0016 0x19ea615c34119f6 0x13d42388697052a 0x11c1d6800f00ae) (w 0x33ec68785b90b76 0x30ae0158c2b0682 0x33f267fc5351225 0x30ac67785230726)) (q (w 0x2f66015834517b2 0x2072615cd070d69 0x13ec08a8cef906e 0x33f61a0804707e6) (w 0x22445f5c2e717d5 0x23e447488a1120a 0x16ac01082cf01da 0x186c6024d078b62))) (q (q (w 0x23e449188e9120a 0x341c55789311236 0x94a26dc9f309b6 0xe7c2de8059035a) (w 0x2b5c0bb8c8b09b6 0x151418a8311021a 0xdd467e800f09f6 0x69c33386730dba)) (q (w 0x148c348802b19f6 0x2f6427a8c2b0d8a 0x24c226dc1290682 0x33ec372853519ee) (w 0x13d461586c50a46 0xac0d3839309b6 0x1a5c094834117b2 0xd040948bd91856)))) (q (q (q (w 0x4a6345892e8057 0x186c48e44db8056 0x23c0664673924a 0xfac1c583a897b3) (w 0x33f61c988f699ef 0x31c683c3d1006d 0x3c00588369a37 0x1a3c26d48378a8a)) (q (w 0xe34032402b8056 0x186c36044db9556 0x4a634781289a3f 0x3d2690c06b06d9) (w 0x29a207ac0ed0596 0x29c45274a69853a 0x241448d8bdf0772 0x348e498892311d2))) (q (q (w 0x12342bd860f0fcd 0x24b4484891f0772 0xc2a3f3c92711da 0x349646b88b3053a) (w 0x24cc45181951169 0x346c25c4d2791b2 0x34044504d1b8976 0x30da680c8d71262)) (q (w 0x132c5b44d298c9a 0x228a695c4c10972 0x2494466891d138e 0x2c2348c029a5b) (w 0x25ac26d84f49a5f 0x34c613e85dc89b7 0xd04699c81509f5 0x34d441d84f49a6b))))) (q (q (q (q (w 0x34d61a08cfb1a62 0xaa130c2611041 0x3c3e74d379a06 0x2c3458b389a73) (w 0x34d45d389471673 0xdcc69b81a70056 0x18a69acd37174e 0x193a69dc27d126e)) (q (w 0x1943e485b90b66 0x1b1c238800f008e 0x300c27a8d3b0bba 0xac0d3834119f6) (w 0x2e9c59c4cfb9a6a 0x25ac607806300ca 0x33ec0d3802b1a6a 0x13ec18a85e29673))) (q (q (w 0xe843e94d3b9676 0x34bc01581a71a76 0x2e9c69a8b391a6e 0xae67d868f19f6) (w 0x69e0988159022d 0x230a1d0c9d51a25 0x236447d8907091a 0x9bc557867b14ce)) (q (w 0x277c0078cd50b56 0x1b1c2a3854b0a6e 0x69c27e81610d8a 0x69c27e46c58026) (w 0x230e1a080270026 0x16e460d4b398056 0x2ce42918345125e 0x27cc1a083930d8a)))) (q (q (q (w 0x111c1d680271a1e 0x297448246c58056 0x2ce63ee870111f2 0x94c0c986890b1a) (w 0x9bc2d58aaf0d66 0x152c00789df04ea 0x256c27f86c70a8e 0x1aac33d46c782c2)) (q (w 0x24c44f88b5e9837 0xb2c1018193121e 0x16ac557826f097a 0x9e40b0806b0aa6) (w 0x170c1b7852304fa 0x9e413785ab1836 0x5841b9850b04fa 0x1b1427e86890d8e))) (q (q (w 0x4c1f983f5034e 0x27cc6878027075a 0xac22383930682 0x56455584fc834f) (w 0x202c45142cb80d2 0x2364466891d1256 0xac25281a686df 0x1b1613e8cc4834f)) (q (w 0x1b1e1b583690f9d 0x230a1b7c32306dd 0x3a3e7c02b094a 0x202e01380151076) (w 0x5842a586c706d9 0x202c283816106e6 0x1f3c2768d3102c2 0x3a363c1a70056))))))) (q (q (q (q (q (q (w 0x1b1c49b880b88e2 0x1f3c0b084ed1a62 0x1b220d3c02b034e 0x260c49546c784fa) (w 0x24944758907123a 0x15ec14e8a288f9f 0x246c459848d14ba 0x23e446b8923120a)) (q (w 0x23ec24689069077 0x243e28680589187 0x13f24c1c15d16cd 0x107c32749f1862a) (w 0x8945afc5df0bc6 0x9c0154c1b9a06 0x33562a384b8998b 0x331601584a51989))) (q (q (w 0x22d44668af31125 0x3441b4cfb920e 0xd8425c8545106f 0x5740b084be9a27) (w 0xb2a698cd1306ea 0x16f41d342cb82c2 0x152c31a84729a6b 0x34de1b28367001e)) (q (w 0x228448d8c611195 0x31861af89311246 0x8c07a8305183d 0x4c1b081770d22) (w 0x31846988375002a 0xe2c1c682cb1a6e 0xfd41f98d0f198a 0x111c1d685bd0b5e)))) (q (q (q (w 0x69c01585170a16 0x8942f140f5925e 0x24bc4ad80f5183f 0x33141c681a70056) (w 0x3d4252802a81eb 0xd942a5800e81eb 0x1ff432c892a98c3 0x24a2698c58913aa)) (q (w 0x28fe59c8923147e 0x344c51f4b3999aa 0x13bc18e4d1386be 0xcd41ba82750972) (w 0x2ce46898a3f12b6 0x13fc1c982cb125e 0x3d4662838b034e 0xac22383ad07e6))) (q (q (w 0x13f40b0880a81eb 0x178c6818937062a 0x1444497480b871a 0x3314405802b01ea) (w 0x16e41d340f5834e 0x111c25283aa926f 0x94c34681ac9673 0x4c418a831100b2)) (q (w 0xd94630817509fa 0x342427e4175802a 0xd144ad8059021a 0xe843f18d2c98c3) (w 0x11ca684c933155e 0x34de0078d138a6a 0x148469b835f1a11 0x191c63080530d12))))) (q (q (q (q (w 0x16e42df85b302ea 0x111c1c983ad1a1e 0xe2c1c680f50056 0x69c662880b0596) (w 0x2482015c02b094a 0x245a07ac9190c36 0x3d607a86130c22 0x2c2c0bacb6705b1)) (q (w 0xb2e2838026834f 0x202e29b86db0ace 0x34ca48bc511004d 0x335c1a0854d0a96) (w 0x24bc48b868f1792 0x67c45a49218056 0x331630d8a9698c3 0x13d2684c34b11b1))) (q (q (w 0x34ce59d83a7088e 0x2494466861b1285 0x159a69bc8d9123a 0x233269dc3f307e2) (w 0xb6269ec8d906ae 0x1a3c1a04d3f83ba 0x11a6a1c4f51a83 0x351e4978d458d1e)) (q (w 0x2f0a6a4c15b0119 0x314425e855300d6 0x154416801102b6 0x1a3c1a084fb0756) (w 0x314425e4bc3922e 0xb7c1ab8bb89a97 0x246c48288f9130a 0x21f446b88a11196)))) (q (q (q (w 0x1a44459884110c6 0xac5e189311a96 0x2abc2de83eb0a46 0x13ec02a85af1242) (w 0xfcc34783ab0682 0x24bc48b8d431a8e 0x248436e812c9243 0x1a3c1a084fb02b6)) (q (w 0x4b649789171a86 0x16bc5cb8b3b0cdd 0x229e4c288a682b7 0x4b43148b3b0bb9) (w 0x2c9464f81789243 0x5d25dcc053027a 0x33a4589821f176a 0x1a4c253833f1772))) (q (q (w 0x19bc2ef834109e6 0x18a45e486cb0a9a 0xfc440585bd128e 0x4b40ad892107e6) (w 0x2c4c030415b8056 0x1c685878882eb 0x232c459834705c6 0x3c405488d71142)) (q (w 0x1e180816502f2 0x33a40488b130f91 0x1c045813d019e 0x1a4c253833f0602) (w 0x2f241a0854d09e6 0x16f41fa86290bba 0xfac66a83f11016 0xac096892107e6)))))) (q (q (q (q (q (w 0x1772003cb3902b6 0x22e59d85c50c4e 0x33e27a8d4909f5 0xca0adca71152d) (w 0x2f616c82d1017a 0x42c27b855f0279 0x87c33d80590dc2 0xcfc678806304d6)) (q (w 0xd041148693094e 0x17742ef841f0832 0xb643f287f88217 0x32dc661804500da) (w 0x18b45fd862b1872 0x162036c10b0c1a 0x42e083811102ea 0x14e404881750999))) (q (q (w 0x19c08584f702be 0x2c0a09ecb3d0832 0x14e458141659a76 0x129c09e866702ca) (w 0x16bc0368b3d0682 0x4b4015808b07e2 0x441174007800e 0x34cc27d882d00db)) (q (w 0x16f402a80570876 0x2ce409680071a6a 0x22e11485de800f 0x22e209ec62917cd) (w 0x2fec416416586a2 0x13d427d8b3d0bba 0x1a3c1d5834100aa 0x1e0038917025a)))) (q (q (q (w 0x2aaa096c5bd1a89 0x14dc488417588d6 0x3d434a86b882f3 0x8be68b88b2843f) (w 0x12e2180c14f00f1 0x5d427a433f8a66 0x74c2d541758d9e 0xbcc5ec43f18c8a)) (q (w 0x157e0e882d105b2 0x69a337c52319f9 0x44403041a78abe 0x19c327810a8d27) (w 0x1b3e0d281908d2b 0x23ec45a89c11125 0x9dc2f146e1920e 0x2d6c464480b8bba))) (q (q (w 0x294c4484921918e 0x16dc3488d00928f 0x2d6c46a4bb9808e 0x5a4490835711a6) (w 0x170c55781a71262 0x2aac27d868f1772 0x2c0c29b85350a66 0xac1c98d430a46)) (q (w 0x1e4978917000e 0x15c27d806d022d 0x245c1d5834100aa 0x1e003892f0d1e) (w 0x245c0038d411679 0x210c4094007925e 0x1f020b4cc3700db 0xa8c46548438546))))) (q (q (q (q (w 0x1cfe39f81a291a7 0x235645d8a2b1189 0x223c46488e71471 0x2404530888a911f) (w 0x13ec2a58aaa91cf 0x14d427a491789ee 0x1a5427b4921883e 0x64234ac9210a72)) (q (w 0x107c5e642298452 0x2aae59188fc94c3 0xca42ec85d11b5 0x15ec6024b23811e) (w 0x23a447c89050c36 0x34da5dcc91b1246 0x13d25e1cd2d14e2 0x6ec55d4bcd8a66))) (q (q (w 0x2f663098a969577 0x203a571c6d915c5 0x26962b9819f134a 0x28225f3cae31225) (w 0x2f9c0034a09891a 0x203c4574be78056 0x1a24003489d913a 0x16cc345804697f7)) (q (w 0x2f9e5fd8be6993f 0x2fee35282f716e5 0x2a1e4058a61150d 0x13ea3f3c7e711f9) (w 0x330e5fd82d318a2 0x2a1c6618bc31265 0x343c0138be70056 0xfcc1d580550682)))) (q (q (q (w 0x11c2d985bf0b72 0xb42013cb03000e 0x2f9e5fd8a8783ba 0x9e003868b004d) (w 0x9a5fdc6130fc9 0x193a003c0070d12 0x194013c5dd1016 0xd446914cc392aa)) (q (w 0x21b40064cfd9196 0x44c29c84f890db 0x348e1a888ca9a17 0x34b600681d710d9) (w 0x171a69ac68d19e5 0x8b418f44cd899a 0x326664c88c89a6f 0x18c03280611a51))) (q (q (w 0x2dde14d8b769a77 0x9fa630cc611145 0x2dd453f41ef83de 0x29fe0cf82e70c36) (w 0x1b2c2a588470c95 0x16740b44d418d9a 0x350e2a587c910da 0x5c3e18b5b0f89)) (q (w 0x21b40ec800c802f 0x2dec5ad8c988f87 0x11c452a89231262 0x350c00b87c30a46) (w 0x2cf427a81b10a46 0x27cc02b85b71806 0xe4c1d580470682 0x5a200bc0071a6a)))))))) (q (q (q (q (q (q (q (w 0x33dc3e4800d0c8a 0x1f160ba85470a96 0x16aa5bdc3931a09 0x23da682c46d08e2) (w 0x271247bc5230d1e 0x34ca4e2ca590c22 0x1f145bd85b711ee 0x5c6708113022a)) (q (w 0x5e003802b0726 0x151c67b806d1561 0x2cec60189450c5e 0x1104266406d8b5e) (w 0x1f0c29a863100d6 0x1f241d380570362 0x34d42d88c0300da 0x16bc6998b3b167a))) (q (q (w 0x11c3478007002e 0x1f2200bc0170b5e 0x129c048406d92d6 0x300c697834102be) (w 0x2e9403687c9022a 0x1f22036c017000e 0x44c18f43a79806 0x1b4116800d0883)) (q (w 0xac00b8af5174a 0x43402c4017800e 0x1b627a84f70876 0x151429a8bb91229) (w 0x2c141d344a78a46 0x2412266c00709b6 0x3b447c88cb128e 0x69c3e2cce51166)))) (q (q (q (w 0x1640bb83a50046 0xc5c190892f066a 0x152c29b800d044e 0xfac66a81750a46) (w 0x170c2e083f307ea 0x4400b8d350056 0x245c0868113099a 0xac0ba48f7800e)) (q (w 0x9fc0eb837682eb 0x89c18b8343051e 0x4341c98ab10c6e 0x335c0064915922e) (w 0xac0ba854b122a 0x44c26680171a6a 0x5d647b8007122e 0x89c0e5829104fd))) (q (q (w 0x2cec4a2800d0c6e 0x44c47b81750b7a 0x1334003802b122e 0xc5c19a892e82eb) (w 0x1ae247bc06d0442 0x1e43e2491581ea 0x339413f82010266 0x14cc00681a70396)) (q (w 0x4401185230a6a 0xb440fe8190922f 0x7f44364945839a 0x345b481cb15de) (w 0x25143e28545097a 0x191c2e1891702ee 0x148c1f583f507e6 0xe9401183130642))))) (q (q (q (q (w 0x2cf4337833500b2 0x13ec08680110b82 0x13340ba88f7160a 0x1c0158d35002e) (w 0x21b429a86e483fb 0x1ad418b8ad3004a 0x2c1459e866f03fa 0x133469a802b11ee)) (q (w 0x16320fec175000e 0xac47b43a598c2 0xd0a1f5c007099a 0x29fc48d44cd821a) (w 0x24c445989231142 0x19be29183930642 0x19bc35a86dd1221 0x7f400b81751a6a))) (q (q (w 0x24bc096892f07d6 0x211c006401783fa 0x25ac12687c91092 0x13d420f802b062e) (w 0x276c11284f70226 0x242096c017000e 0xc4c2f1417582be 0x5d469741fd89f6)) (q (w 0x8ac02c81390f92 0x13cc69b831f044a 0x13cc18c417583fa 0x1c01583a707d7) (w 0x1c0158ac9025a 0x10ec0ba43a7802e 0xac09683a703fa 0x1f4a00bc017000e)))) (q (q (q (w 0x2b241f5812d9806 0x276a0bac02b000e 0xac344817515ce 0xd020bac017000e) (w 0x7f400b83a78d16 0x4b20bac175000e 0x33fc006412d960a 0x2cf40968317044e)) (q (w 0x329c03641fd960a 0xac34481fd09b6 0x1b60ba8017000e 0x13ec0868afd126d) (w 0x34d400b806d160a 0x1ae20fec175000e 0x2abc49980f51a32 0x148c1c981fd07d7))) (q (q (w 0x7f600b8175193e 0x6c221dc6d71571 0x1a2c12680470b7e 0x10ec64f86971a82) (w 0x4b40fe854b001a 0x2cf400b8d350056 0x1c0368175160a 0x13d2003c0170d12)) (q (w 0x1e00b8007074e 0x2cf4530880b001d 0x9dc6868058802f 0x28144634047843a) (w 0x118c238867a80db 0x5d610e8316825b 0x4b2023c26b008d 0x94a0fec00f052a)))))) (q (q (q (q (q (w 0x28aa0f7c21d03de 0x296464c426b891a 0x20aa036c6bd00da 0xe9e4918929150a) (w 0x1ae2231c32104a5 0x22cc30d819f139a 0x24c4491891b1142 0xe4c34783ad0b7a)) (q (w 0x24bc34880170a46 0x24c226dc007071a 0x2444299855f19fa 0xe8c2e284a7001e) (w 0x2cf401584db073e 0x1c1c684fb002e 0xe9a253c5af0747 0xe9e49189290bd2))) (q (q (w 0x3c29a84a70dc9 0xcd435a8317043a 0x2cf40158059075a 0x13ec086892f0d1e) (w 0x16aa253c007071a 0x136e35a86670f02 0x19ea337c6ad03f9 0x18cc2d5826d0d5a)) (q (w 0xe8c2d884db0cde 0x2cf41c580150056 0x24bc3478d0f002e 0x1c2538057071a) (w 0x9cc13b85aa8747 0x148c1d38930894f 0x5c1d18393074f 0x7ba1d1c007071a)))) (q (q (q (w 0xcd414686b50d86 0x17042e1839f00b2 0x118c02c41ef99ae 0xfcc1fa839f0f8a) (w 0x6b4139826d03ba 0xfc42d581550b8e 0x3c66b81ef0c8a 0xe8c2a585470a6e)) (q (w 0x148c1c580150056 0x4c3478023167a 0x13ec086892f0d22 0x2412011c007071a) (w 0xe9a0d6c8f9091a 0x235a0f7c3931a2a 0xe7e3e288b30646 0xe7a1d1c5c3034e))) (q (q (w 0x20541d185ab03ba 0x7bc2a585470d86 0x34441f983f51a2a 0x4ac35a868f0d22) (w 0x5c067882d17e6 0x8c49784fb167a 0xe34009802b0a46 0x2492011c0070716)) (q (w 0x8c27a40cf8aea 0x318a011c007071a 0x1a2c1d680570d1a 0x434023802b0b72) (w 0x8c36f838d09f6 0x1c29c8535001e 0xe7e68884fa83df 0xe3429c85b90d16))))) (q (q (q (q (w 0x1a24003802303de 0x10ec00741ef8046 0x1a2c01143a38a96 0x1ac34b81fc874f) (w 0x318a0fec5bb0aa6 0x3c34b868d008e 0x7bc01581fd0a8a 0x2cf41d184fb021a)) (q (w 0xeb402b8007071a 0x1a2401185b9074e 0x1545a240478046 0x16e400983a7075a) (w 0x1c1c680470046 0x20ac583889e808f 0x7bc41588b083df 0x7be53388210fb2))) (q (q (w 0x24cc48a8be700d9 0x343c34e868d03de 0x13ec08685230726 0x2cf429a800f15c6) (w 0x87c3f3406d871a 0x16fc2da8a67155e 0x148c1c9868b00da 0x8c5718533008e)) (q (w 0x1c1c680170056 0x1a5c65540479226 0x14d429c800e80db 0x7f6238864c83df) (w 0xe7a10fc1ef1225 0x1a5c2b8439f80ce 0xfcc27d882d0256 0xe340098d0f073e)))) (q (q (q (w 0x8c581868b043e 0xeb2023c047000e 0x11c27a421f8d16 0x1c1c680230d12) (w 0x2c0a011c4a5000f 0x11e003892f0a16 0x87a1c6c19f16e9 0x11c00384470b72)) (q (w 0x202c2d983ea843f 0xb2c28381ef075a 0x13b429184470726 0x2c0c10f8047000e) (w 0x241a1cfc0470d12 0x1f7438088fb14ba 0x202c5578a670b12 0xeb41d585b3001e))) (q (q (w 0x111c27f83930046 0x11c10f800709da 0x1a241cf854d0a96 0x111c1d6421f808e) (w 0x87c2998b02873f 0xe8e2dc83ac843f 0x12fa1d3c5b30759 0x21721f5c0370066)) (q (w 0xa0469843f18696 0x1f8c2cb81b304fe 0x24cc1d080f519ea 0x8743238a67155e) (w 0x307c3238473001e 0x13f4286811300b2 0x87c01583931892 0xeac68783411686))))))) (q (q (q (q (q (q (w 0xeb449785bf0746 0xe860118007088e 0x1a9449982d71785 0x53c01381e10ade) (w 0x314408b806900ce 0xac62484fd0a1a 0xfcc6878341043e 0xe8c1d580150026)) (q (w 0x111c1d6892f0b7e 0x7861d08023000e 0x24bc0f08ae31891 0x8e011821f0056) (w 0x8c015c50b1221 0x1aac36641e1800e 0x8c34481e0843f 0x12e426389fa8047))) (q (q (w 0x3c08984fc83c3 0x11c25283a68743 0x1e00384470046 0x11e48d8a4f1245) (w 0x87401b83d10741 0xe8e27e81150442 0x314a1d3c24d0685 0x106c00743d180ae)) (q (w 0x3c5b38bda87e7 0x106e316860687eb 0x106a21dc0a50981 0x142448744639a06) (w 0x12966818ada88e7 0xfde2b683f70ad5 0x165be80050631 0x11cc09d843d0a41)))) (q (q (q (w 0x2df418c84fd0a1e 0x16226dc11512d6 0x13dc27a810d082a 0x143e1e383908a0f) (w 0x107c2ef827b0c9d 0x19be4aa822d0322 0xe442ee846f004d 0x58467846ab8842)) (q (w 0x44c00646ad9a06 0x3213fc31f04fe 0x3222361c36106be 0x34bc4b546d78a96) (w 0x13cc1c880628f03 0x1f9e2128c028f8b 0xf72405cd231261 0xf761f283e7085e))) (q (q (w 0x2a72217c18f1769 0x208418486bb041e 0x1eac1ee48158efa 0xfbc25d43dd8df2) (w 0x75c5af43ef8982 0x293a217cbb5085e 0x115422d87ff14de 0x15f62be859488b7)) (q (w 0x208a416c0ab1719 0x14e427b48478fe2 0x31c1e3803690db 0xc140708bd69163) (w 0x6cc1d782d105b2 0x159a47bc835149e 0x1e2487c4890986 0x53e0a7812b8256))))) (q (q (q (q (w 0x11641c1491589aa 0x245e08684f68707 0x8e1c98a7d0045 0x13da49bc4190899) (w 0x159c09a84d50602 0x1b7424486b507ee 0x276a180c5f70a16 0xb42cc43f792b6)) (q (w 0x10e42c4402d805e 0x6e43128956805f 0x32846578cec8373 0x1160058044928f) (w 0x1c6038807306fd 0x33c2039c4210a1d 0xefc2ca450f86be 0x118c67849cd8c46))) (q (q (w 0x18ac4f885e094fb 0xd841af8cf1083e 0x212466587c893e3 0xc740898bb094ff) (w 0x1f245648b1313e2 0xfdc19a8225180e 0xc06180891093e3 0xc042e24a858a46)) (q (w 0x14d453e4301925e 0xc0618089110a72 0x213453ec6911165 0x2a14450830111ae) (w 0x1e2180c5c5125e 0x4d426a84f70226 0x12242b686b50ace 0x2444426c50b0dba)))) (q (q (q (w 0x2a16291892f0b8a 0x14e429a850f11ed 0x24442448691109a 0x20844658a6f1236) (w 0x2a1437e86b90376 0x24bc00388a10b8a 0x246c18089230c36 0x1d944078a7c8a1f)) (q (w 0x248c30d8a971042 0x213646b88a11236 0xc0649783010a1e 0x2132287c47313b5) (w 0x274c2fb8523122e 0x24bc180860312b6 0x1f645408a7c909b 0x186c42686b91042))) (q (q (w 0x179c49785f71246 0xc0648d88a10602 0xe82426c10d09f9 0x23de2108bd108c6) (w 0x29f626d8c850015 0xfa24aac41912a9 0x88c12943e9807a 0x18b404541a5834a)) (q (w 0x1f22111cbd1001a 0x2a161128c07034a 0x235a54ec2b30941 0xee41f34ad39066) (w 0x1be03a806f10ee 0x17dc47b83351509 0x2c9c2c640758526 0x31421f3c9d50f82)))))) (q (q (q (q (q (w 0x1ad409784c113e2 0x21de27b8c0f0bee 0x88c3e4808f0981 0x29443b86670216) (w 0x303c27b84f50832 0x17dc18085bd0056 0x2052085c92f0a46 0x235c14e834b0e3e)) (q (w 0x1ad4459832113e2 0x1b74348848d181e 0x42c48889050a16 0x1a3c47c891b0ae6) (w 0x42e49785f70a46 0x307a111cca90d69 0xfda276c95b09da 0xd2c534407580ea))) (q (q (w 0x13dc07b86911166 0xac569881f0ef6 0x42c497807511ae 0x2f4435640758602) (w 0x199e2fb8ca91942 0x19c43348c2b14fd 0x199c20c89371806 0x13b62fb800709da)) (q (w 0x14cc488466795a6 0x1c7c2468669920a 0x1a3c47c4671853a 0x208434888b30ce2) (w 0x1d427688d70cce 0x24bc085891b0ae6 0x42e38483e880eb 0x33f21f4c691115d)))) (q (q (q (w 0x159c4a28079098e 0x141c24387c90ada 0xc4c18883351952 0x274c27b86b50226) (w 0xc042de86dd122e 0x2444497896b00ea 0x2c62189c92f0056 0x11c2f383b706b2)) (q (w 0x29bc3bd83e71056 0x3314410881f0fb2 0x1b7434888b3053a 0x246c43e88631082) (w 0x23a447c839b1246 0x2abc18988d71222 0x16f449780750056 0x1f44334402b8602))) (q (q (w 0x148c565882114de 0x16f44748aaf0056 0x248c48d861b0602 0xae497868f00ea) (w 0x27543b1849b0f81 0xc0620184f880eb 0xc62189c29d0e09 0x2eac086835984ea)) (q (w 0x271c03a87e287cf 0xa6c2b9819f05be 0x124e249894a8937 0x159a015c02b1261) (w 0x2042276c5090906 0x2f6446c46679762 0xfb425c46699256 0x1443e685048ce3))))) (q (q (q (q (w 0x1ab624189368a0b 0xbe4051817315dd 0x10541ec40a389aa 0xa7440a42f98822) (w 0x251a3e6c34b0646 0x256c2ff85151836 0x178c235864e8fa3 0x17fc018828d0cca)) (q (w 0x2a5c50588b8851b 0x184c01189dc8c9f 0x195c23a80238ae6 0x4345768baa902b) (w 0x1574578890490ef 0x27b4011848d075e 0x1f343ec8a6f0e3e 0x33c425288d7053a))) (q (q (w 0x23e435589210d2a 0x1c34786b50d5a 0x22cc01589290b82 0x142c48d857319e6) (w 0x8ac18e4023925e 0x276c29a853919e2 0x200440a48af821a 0x208441187d914de)) (q (w 0x22bc46b8a97102b 0x8c2f385fd0bfe 0x104497850b09aa 0x246c30985c10b86) (w 0x2182011c02b1252 0xe1c184818304ba 0x1fc3bd89e713da 0x1f2440f8a6f0e3e)))) (q (q (q (w 0xc8c14e8a970f9a 0x1aac46b81a50696 0x145c3e88235051a 0x170c00386b512b6) (w 0x218c42085c9125e 0x184c2b98cf31166 0x69601589291236 0x1c7c4c384930b11)) (q (w 0xa7454b88210fb2 0x1a3c43b88f911ae 0x179c2fe811b0a2e 0x24bc01186e5034a) (w 0x33cc459887d10c6 0x24a448d86130ae6 0xe443e440238056 0x255449b8c0307da))) (q (q (w 0x1c65485150832 0x71410d8a82851b 0x97437a87490eb6 0x349418480890306) (w 0x1dec4f389ed070e 0x207c3b28a6f0e3e 0xd2c14e8a971042 0x22cc431884111ae)) (q (w 0xa32044c6130ae6 0x8c190808912b2 0x17042e4891b1252 0x24bc01585c303c6) (w 0x29bc41a402399e6 0x25fc10187ef0366 0xe1e1078031004a 0x1c22682f907f5)))))))))) (q (q (q (q (q (w 0x32a424184ed0d5e 0x2f1c1798387062e 0x235c29183451016 0x205454b8acb17be) (w 0x33cc497850b09aa 0x3d42e085c30082 0x8c49185e91236 0x8e488802b1252)) (q (w 0x1afa17cc85b10c9 0x89460343879042 0x4ac338856887db 0x14cc261869509ee) (w 0x1ce00380730d5a 0x232a095c2631719 0x148c4a184f70abe 0x235c42d82f9103e))) (q (q (w 0x1a546788d03128e 0x23e424686ab14c2 0x1ab4039868f120a 0x8c2e185c1000e) (w 0x184c2b98cf31166 0x142c48d802b1252 0xc8c0444073925e 0x14cc1fb826391ae)) (q (w 0x141217cc5c91166 0x1ebc3b18a2f17c2 0x1c621fbc2e9013a 0x964143870f139a) (w 0x1ff422f89e70cb2 0x184c1fb87bb0fc6 0x15cc24686eb073a 0x137c47c83f7813a)))) (q (q (q (w 0x224443e88631082 0x24142fe811b0bce 0x1cc2ff82f90d1e 0x8c49785c303c6) (w 0xac4948cf31166 0xa3404440739236 0x170437281a50642 0x33cc49785c303c6)) (q (w 0x172401589291236 0x252c2c4407380e6 0x256443b41a5930e 0x24a413185fd0a2e) (w 0x692131c5c91166 0x98c03941a58ae6 0x33cc49785c303c6 0x15a2039c91b0056))) (q (q (w 0x1fb403c87fd18fe 0x100c27b8bc50226 0x17a45e685330986 0x11c09589e684c7) (w 0x2db4381811f012a 0x1fd43d8876514de 0x13d42018bc50fde 0x21f442085230a5e)) (q (w 0xba4491891b0c26 0x28f2023c32f091a 0x294c12c829f0542 0x123437e89c510d2) (w 0x1bac1978399008e 0x137c482848d07ee 0x15cc43e88631082 0x142c49185e91236))))) (q (q (w 0x224434788f9013a 0x14cc48b8262808f 0x248c48d8613008e 0x98454b40478a16) (w 0x11c46b829d0646 0x27448d861305d2 0x2444448868f11f2 0x24a467988b300e6)) (w 0x170c0f1892f0046 0x11c02b0b82 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,30830375736082308503060484),(2,999919526551707802),(3,129758010237125),(4,11363577186163293044765),(5,113261375897747),(6,113261375938718),(7,113262785314974),(11,8707921669664317980867),(16,13423149193),(17,9372063010260581572735),(18,12080996517),(19,76775645045663053291045066),(20,145140366901257),(22,196819494387719),(23,1603335349655412804),(24,16107577515),(25,106663500767378),(26,106663836401810),(27,109414427410578),(30,145138219417609),(31,13423018121),(33,11275534473),(34,927837192025522216),(40,15089778950057228369924),(44,13691617436),(47,14942214005766452543494),(48,106663500832914),(49,106664373272722),(50,113812473921682),(54,9408961002007694917807),(55,1477298332434505745),(56,175926021652497),(58,126034132639500296744484900),(59,1004420374849577106),(60,88521290514584),(61,927837191354384408),(62,1080978823360118984),(66,1270064574820999191),(68,5030498149806576291219254802874408),(69,8781713157804248031390),(70,102265185853589),(77,1261037034668236822),(80,10182836931263069331474),(81,8301940156211544694937),(82,126457461932231),(83,954862087519273109),(91,10256632915856673923090),(92,10256777031044749778962),(93,873787398823288983),(94,614076899398386931573699428514),(98,968380583385489559),(101,819742003801809042),(102,963857191877664914),(103,16913350755),(104,963870386419851410),(109,17114800358),(122,1080992568865448047),(129,927840490963058740),(133,118486831746674119514849304),(143,102770500975310554949681181),(144,1441185969377509405),(145,1531271707766693965),(146,1148557009174143198),(148,213),(150,9445818463006825767088),(153,534854176828936405283429826696),(158,1148557009375551678),(163,7018411948854286449054533474811925),(166,130869688371029469389119510),(167,10805797016),(170,123160268906652),(173,197370860912699),(178,837769594772381754),(180,71939609590682877617750162),(181,1297054836638056472),(186,855787295844196525),(187,123156108132508),(188,140204377366747),(190,195720317820963),(202,1080933733517140009),(209,10773132750418941878306),(210,7220805245081456353340006162628614),(211,64685132263725575039074459),(213,98967523492005),(214,136353804877907),(215,103915929772194),(216,98967590600869),(220,1612358492499599401),(226,10846928735012546469922),(227,10847144907794660253730),(228,10847144912193109418018),(239,819750800968704162),(240,571996308418521761406137057438),(244,6004321182253668927820097734909960),(247,1013432526403297454),(254,9372026984762365960366),(269,1342130966160039973),(271,1148557008100368574),(273,9445872506202152861883),(276,8670897547437199876254),(279,136351657132089),(283,1342104578082299938),(284,12765570287955625025562),(288,102266259726501),(290,130857655943341),(301,1720444884227596335),(308,128452426897000134244384806),(309,12618036868861838139465),(319,4827755765672994872631162500858019),(322,1333096279047479334),(325,11216124826914795126824),(330,97318457409704),(331,72544109294885952004866184),(332,1035945575865450695),(338,1396185707164540963),(339,1878054926387961875),(346,18740564065546316900859940),(354,7890624882220976496232911356428294),(357,1013431426891686082),(374,855784546662473897),(375,968374537346662553),(384,999920078253408331),(393,1860040527677186101),(404,4685981949314378358857),(405,11363577187812761837597),(408,188185324230183448801647394820),(409,1139515171880214698),(413,139101912670389),(414,112712626946228),(415,1013430327178879174),(416,14228742341),(428,846779546028302490),(429,193132549993065123368197554182),(439,623994323835348579803558535221),(440,1040435979809480854),(443,9298194941131548328004),(449,12175278980096028401733),(451,1891581669866717246),(452,126034132625999394608021571),(454,15532464787827211018281),(458,195717969240100),(463,121510263587013),(464,67103463590368790980288686),(465,549711574064342531236320092331),(466,13135216786554619707460),(467,1135011022027137180),(468,963883583378350274),(469,116561924366530),(470,116561924391109),(474,1391659019605188628),(480,12027664488512367419458),(481,12027736546106405347394),(488,1135030266232471725),(492,1035945575865442498),(493,855785096552505507),(494,54500619650197871383622213826284421126),(495,1513254010252525640),(499,986391685037940893),(500,139103656788020),(501,8191327264457073377426),(502,8670956106328527184019),(503,1049460773398061206),(504,1144016572147818555),(505,986399931912011934),(506,69521425950597087592038558),(517,9445868009739417616408),(525,1085496715564769455),(526,7637866384454172639403),(533,12765570287405265166362),(535,5152326321881675633140641303953575),(541,8486502191234794717334),(544,986392784549527711),(545,633897843965326329546490314912),(546,9445818464106941358256),(554,1657386792527847503),(557,38387564223372725196677199),(558,1540292101295194191),(559,12618144951404268347417),(561,1085497268340482223),(569,123709890977964),(572,9187383865151929393302),(573,8523364145387923792055),(581,1153058407294771353),(587,1540282755446284355),(589,38387342839913744695730217),(594,1062978717293699247),(595,127006881996971),(597,999917878962151625),(614,76170407160909068781322395),(621,9298158932676165722259),(642,28110846062271158846357508),(643,8191345281054673428652),(647,8670983146620136677548),(649,8781695141206715383966),(664,235235811468354868127023104006),(679,1148540514955804839),(680,8781690628810659405990),(687,64684541936385620895318171),(702,1612349146650951747),(704,1896074272699867186),(746,7343049350197241128486661276581930),(747,586854611093760847591421329563),(762,277331515939561721611654660100),(766,139104127639708),(770,138554573168874),(771,1071985916682657967),(803,1144046262788374758),(804,195720250826797),(807,1720477324451766382),(817,72846599242925462586622112),(818,1139541563380416668),(819,5152356033651544184778932434157726),(820,14094447511374073421927),(823,5152326321881675633140641572356259),(825,1135035764393893999),(826,636374026533547846395690778760),(833,107597534220988089853354004),(835,237501088940082),(841,986394981894971547),(865,927846539149631651),(866,9445818463005819003055),(867,1153061707239121071),(871,779216205366214819),(875,1153061708514418895),(880,102767992790143510034710596),(883,1148531167496462499),(884,14351864145614343290884),(885,3984938119419493122068),(886,14499438098204019703812),(887,1769969080590188548),(888,14647012050793696116740),(889,14794586003383372529668),(890,14942159955973048942596),(891,1396185707164639270),(892,15089787958356128956422),(893,229255422951460),(895,1914083723407073316),(896,3514709),(897,3547457),(898,227055728476210),(901,3252489),(902,3318025),(903,14315015698961427202052),(904,14499483139698522718212),(905,14610163604140780027908),(906,14794640053176776130566),(907,233103042428978),(908,14351918195407746891782),(909,145655974592827369775372087065332959723524),(910,14610172612439680614406),(911,231453774987314),(912,235302065684530),(913,11363577188362316300313),(914,3252501),(915,28317832031714857941190544562782150670487830790150),(917,3514649),(918,3186971),(919,3219739),(921,17614096474918247351157474233877225490),(922,3514711),(926,3219749),(927,1541591888941272553707278082113540),(928,3350821),(929,3186983),(931,3252519),(934,3449129),(935,3481897),(936,122608164495519),(937,3186987),(938,3219755),(940,3285291),(942,3514715),(945,3416373),(946,3449141),(949,3547445),(950,1400653572999675952),(952,3449143),(954,8855513644349823500479),(955,3547447),(956,3383611),(957,3416379),(959,3547451),(960,8117553783566612283539),(961,900826588974825544),(965,3984938119419493163028),(966,3383643),(967,3416411),(968,3187015),(970,3252551),(974,3481929),(975,255045269985485213823152980018),(976,3219787),(978,3318091),(983,3416405),(984,3449173),(986,210474592166844187422956601364),(988,3383639),(990,3449175),(992,229254751731762),(993,8523323606392395554974),(994,552187453515696958486411960466),(999,108208159095515029616378056),(1001,138551485546642),(1003,1044962120432017571),(1004,3449189),(1005,140754602934383),(1008,1616836251590639624),(1010,572017632728244265),(1011,579422437386238531228627591315),(1013,3383659),(1014,3416427),(1016,3481963),(1019,14351949740946371952644),(1020,927841590474686518),(1024,3481969),(1025,954869784503271508),(1026,1860040527677186103),(1027,963883581633183830),(1028,18481970014608444131287848475173595666880934154306831687663620),(1029,139654621216831),(1030,1058466322244468931),(1031,169328750534697),(1032,9298240007917838893258),(1033,1071983717927633042),(1035,1071986469458288813),(1036,968378385838825619),(1037,3137905),(1038,76775054691294352141205650),(1042,188574767890526),(1044,38387010757986372278476850),(1045,195720318378052),(1046,17115575191167699038926685329665687556),(1047,109411956125732189210689610),(1049,210015244501051),(1050,1612358492768493606),(1051,67405695090315592111341726),(1052,1085498367583789254),(1053,5030617007165130612277684007043140),(1054,1085498367852232860),(1055,8892402629444485013660),(1057,1878054926186668087),(1059,3137899),(1060,1071985916682657955),(1061,11437260581316170539046),(1062,999919527357014173),(1064,1531273906789957709),(1065,238048227270697),(1066,1153061708111470767),(1067,441397847418904617),(1068,210563054059570),(1069,1878054926186668085),(1070,1144016572148334655),(1071,15121510078609214046209153087049875460),(1077,11806488226453155913769),(1078,1013430877135560858),(1080,1071983718196240559),(1081,1071984270166581417),(1084,486442641329258546),(1087,130306960498860),(1089,1396163716932083743),(1095,6937178365188342412731275467743314),(1102,11364230276286700634171),(1107,102266796671027),(1112,7933005284633897877655),(1119,963870384338944063),(1121,138552828133459),(1129,136351656140851),(1130,846820507485345285507434299446),(1139,846820508001719015980996902967),(1144,981901272838471763),(1159,77380144799411771899830473),(1162,1013429226660176027),(1168,1058469622255935695),(1178,972895730301067417),(1180,14462598659850004201478),(1181,1582191371073917402547305542893572),(1182,2089281327771555914135819929124868),(1183,986402131136774339),(1184,1040455223880638665),(1185,1720444884026351671),(1188,3383607),(1189,210470662604424519479910858758),(1190,1724175665335251888982071854546948),(1191,1062978719374139562),(1192,115708633757849303062952971453800430747652),(1193,1612350796187099174),(1195,196819964190758),(1196,1139541013624758459),(1197,139103053766828),(1198,3615971712746970824724),(1199,1764723158218520291320311362822164),(1200,3800452668132514504777),(1201,93695551328666912121307177),(1202,93694961032856553415655449),(1203,3481957),(1204,3984938122718229372978),(1205,999920078253678739),(1206,3481959),(1207,2941239),(1208,1153061708111790287),(1209,1148557009375576286),(1210,1148557009375469775),(1211,1067474072664383642),(1212,1630363545428901930),(1213,1148554810352320734),(1214,131404995747998),(1215,1630365194897940522),(1216,1071985917487964323),(1217,113262516879511),(1218,102266795630643),(1219,195720318345252),(1220,1603335349118509092),(1221,3383655),(1222,1040449724912836774),(1223,1657386792661942313),(1224,3137879),(1225,1544804498559189054),(1226,108211478892380371997573199),(1227,229254751617060),(1228,11400367093718708535338),(1229,195719982514212),(1230,13208364209366475857993),(1231,631421661544606689548570247354),(1232,3383679),(1233,2924853),(1234,463908148974362665),(1235,4685981958111276711986),(1236,1540300897656692758),(1237,187473981096004),(1238,25692699261632521009700884),(1239,1932090974889607188),(1240,1058467972921188506),(1241,1121496923871953046),(1242,1030031402612367521627907743794),(1243,33249260510082084213694514),(1244,170978017976361),(1245,1040432681274646678),(1246,1153061708514517182),(1247,169881123831858),(1248,12544177830023884349465),(1249,186922815889413),(1250,4685981960860928294960),(1252,1720444884227965007),(1253,210015244378174),(1254,13208440770560141221967),(1255,8523395679932774949014),(1256,1720444882482872351),(1257,139104396091548),(1258,3416421),(1259,1013430327178879126),(1260,1013431976379097238),(1261,8670969634721742938284),(1263,113262516822174),(1264,1071984270166909129),(1265,1153061707843354831),(1266,1071984270166646953),(1267,1612358493171146790),(1268,196819494158374),(1269,196819964190790),(1270,1612358493171146822),(1271,77380587593332631719747760),(1273,128107333345477),(1274,1720444883556876367),(1275,986392784549527699),(1276,5),(1277,69823657405494696363671704),(1278,196271349284926),(1279,2941285),(1280,28413151353713250492006420),(1281,1724930340168548422),(1282,210015244501047),(1283,1148554810352296158),(1284,3615976217447250821156),(1285,210015244632119),(1286,1085495069049020623),(1287,8302007728900203421846),(1288,77380144848956314797605033),(1289,8781695141206379839646),(1290,77380144799411770624311449),(1291,9445818460806728736944),(1292,77380144830941916288123055),(1293,495455339551440964),(1294,1085495069048692899),(1295,70126220762173494508462216),(1296,486442639785631785),(1297,470968576149796767899684002923542193684484),(1298,1607835650211070020),(1299,3984960641266122113097),(1300,187473309876274),(1301,12618036868861838114889),(1302,70730351788226115544473747),(1303,12544200349122673680409),(1304,1720444884026581023),(1305,1040435979809530006),(1306,107603696185707713820950626),(1307,11437260579666835972118),(1308,12617964804669589348377),(1309,96725429042773705840017453),(1311,74962256307222364193259588),(1312,38387453335714659312222246),(1313,93701049016916500661288998),(1314,195720251088973),(1315,13208332681418425950249),(1316,93694961019345754533543961),(1317,968378385838825625),(1318,1396148323836420118),(1319,1612358492768493638),(1320,486442641329111076),(1322,1071983718196240547),(1323,103366957998188231062380569),(1324,1720444884228071518),(1325,11437553330685045260313),(1326,1531274456680013892),(1327,1657386792662171689),(1329,3615985224646304251954),(1330,1544788553761251383),(1331,138554573144173),(1332,1414164371814653978),(1333,1612349146650828835),(1334,242661940067096226279310377001),(1335,3449191),(1336,3137895),(1337,4685896363877215911974),(1338,999920078253678751),(1339,93090424309049696622772249),(1340,1153061708111732943),(1341,1616842849465811012),(1342,5111716931693953180404876351537299),(1344,1603340847884443689),(1345,1387141674270367780),(1347,1040435979876753583),(1348,1724940787072729168),(1349,70730351788226115544768659),(1350,314470019238996674107950121033),(1351,28317742830096356685428786290441153867019794300932),(1352,1085496718383702182),(1353,508967238213476393),(1354,1612349146651091017),(1355,210015244632123),(1356,31133455808773400778031126),(1357,1148557009375518942),(1358,102761830983068566870712357),(1359,1153061708111864030),(1360,3984978655114875707442),(1361,1148557009912447198),(1362,1148520721598955670),(1363,11363464597822077575204),(1364,13134590733973505613865),(1365,1144031967324389459),(1366,486445388564701225),(1367,15705358435),(1368,1148554259388391598),(1369,1153061707239055519),(1370,3615976216347537907748),(1371,29622077164319030540410921),(1372,1153061708514156719),(1373,1396172513293557801),(1374,139103322218668),(1375,999917878961954969),(1376,1040435979876753577),(1377,8560262138234951237713),(1378,7969898771128894758983),(1379,855787295844081821),(1380,1058450378654703779),(1382,767592950577760924499639156758),(1383,70125667467947571225632921),(1384,14093884491596093153335),(1386,3137851),(1387,116560313409685),(1388,2040032),(1390,1540300897656692806),(1391,11437481256048577101871),(1392,1153061707440644286),(1393,1148554809278423230),(1394,1067481766225600674),(1396,132507057873052),(1397,121508518387863),(1401,11437373172956055117849),(1402,1062978720179642575),(1403,9445818463007429746864),(1404,4685981960860928032809),(1405,1071983719337287846),(1406,1135019818724262044),(1407,9298167940976408502452),(1408,1085496718383702214),(1409,224),(1411,1603340845535633449),(1412,12101424440460393652249),(1413,113261375971486),(1414,38386752472029849033523238),(1415,1896069325031907378),(1416,12617982821817884336153),(1418,1603340846676647972),(1419,11585406543835483824178),(1421,16644915299),(1422,1720444883556851791),(1423,69823399079013472785457310),(1424,227807264501303328064137478164),(1425,106663500800151),(1426,102266125508775),(1428,1071983719337238694),(1429,1603338097897578532),(1430,128654940856372),(1431,197368914526258),(1432,1121518367435841689),(1433,15679984690623282462756),(1434,1117021365884412015),(1435,1540282755445858323),(1436,14832672962),(1438,120960977551519),(1439,12101392913613734617113),(1440,1053954476615459010),(1443,231454110531634),(1444,1121523315708190921),(1445,1540282755446382662),(1446,1878059875398467634),(1447,1720444884228071486),(1448,188022327492615),(1449,1603343596932210761),(1450,8486331036854419472534),(1451,202317723713553),(1452,196269402898482),(1453,572019282264440900),(1454,8302039254095380144290),(1456,93090424295537247869239321),(1457,117661368910023),(1458,264944860774233071227494613033),(1459,113261375897751),(1460,100065961246871),(1461,229253677752355),(1462,231452701007907),(1463,2292105426830165765949484571869188),(1464,1148521271623344298),(1465,77379554481080115716653208),(1466,15532464787827211018276),(1467,4169446090902155468841),(1468,1607847196761096233),(1470,104466155413658),(1471,153522700824964436900500914196),(1472,170980635459634),(1473,77380144799410672119652512),(1474,2776770847971051732626157993881245964991602840),(1475,72846340934460285912662152),(1476,215427259018350419494434127897),(1477,29621708112329671178600470),(1478,2089303612203088261587729672962052),(1479,75264524574546076341141640),(1480,138554371817629),(1481,55617339931267281554931848),(1482,132506654728361),(1483,1153061708111863998),(1484,10920981429183024775204),(1485,844340396719560480393039110194),(1486,1751954682080706564),(1487,72846340961471986796920994),(1488,15385075500416389234738),(1489,11437553313642615029798),(1490,1062978720179380399),(1491,120960977461407),(1492,93998668357907540909416473),(1494,117572721930475793989894150),(1495,1148547110146531482),(1496,1144045709810909342),(1497,14647174186978827886626),(1499,13208364209366475989071),(1501,8781695141206178521257),(1502,1153061708313141455),(1503,1441184869865873447),(1504,11363464596172608692259),(1506,1630365194897940554),(1508,1148550411768807614),(1509,131954214576300),(1511,1013428126947401881),(1512,1085497268340744399),(1513,1148557009375445182),(1514,1720444882751512638),(1518,1441249191698858040),(1520,1387139475112828948),(1521,1085498367583641769),(1522,117658147291287),(1524,25692699261632521009700889),(1525,3210116314929519992857),(1526,1387139475112747028),(1527,9445746397716005126177),(1528,1148547113099509926),(1530,1720444884026613847),(1531,13356519129057466269770),(1532,1396149973036736550),(1533,572019281995685929),(1534,14905212431228647825442),(1535,574473699433001613256558190728),(1536,127558852591727),(1537,990912328102273171),(1538,33249260510085932840034377),(1539,986391685037899923),(1540,1049443179064270998),(1541,74962256325246107747139769),(1542,32644613074284487991795737),(1543,1058467972988494019),(1544,999917878961954975),(1545,970583377699784130053646974982),(1546,12618144960200965808201),(1547,117269973957713831009583108),(1548,75263528310740760795472018),(1549,5152326321881675633140641840980141),(1550,210015244501023),(1551,1062978718233223341),(1552,116561924382917),(1553,75263602201309745218134152),(1554,855785096552456355),(1555,1071986469458370723),(1556,93090424327065194845323289),(1558,1148520721666203814),(1559,11437553315291949621286),(1560,1116993324109840424),(1561,1490998),(1562,1004407182790541471),(1563,1071983718733037726),(1564,131405465313438),(1565,70125113957525223174881433),(1566,8560329686730864517286),(1567,140204444491991),(1568,70125667485961969869537416),(1569,1135011022027194517),(1570,138552290951326),(1571,855785096552505513),(1572,9298167941526634266821),(1573,195720318345284),(1574,1071985917487997103),(1575,1153061707239186583),(1576,102265051635863),(1578,8191340768108593004690),(1579,1053963822665654466),(1580,2039860),(1581,75264524615078472987492548),(1582,4058770141606545268804),(1583,4058770141606545367113),(1584,138550546071589),(1586,1004412131129745566),(1587,1071984270166974655),(1588,1873567271357235262),(1589,38387453497865138430525490),(1590,314470019054511214022663528498),(1591,1071984270166646959),(1592,4058770141606411051078),(1593,1121520017173307590),(1594,9187514495933093601479),(1595,97318457401512),(1596,122607896027295),(1597,9187528011130492125392),(1598,11437553315291882373142),(1600,75263602169766953224446100),(1601,9445818464106940571729),(1603,77380144848943669944123561),(1604,1153061708514443471),(1605,1474612),(1606,1148544913472209071),(1607,1121527164602491046),(1608,8670983144969795371167),(1609,119860459299015),(1610,210563859537958),(1611,4685968447312394436646),(1613,77380661222659848177696918),(1614,968378385771602073),(1616,8670956115124821655739),(1617,9445881488109351452819),(1618,1607854893543809086),(1620,139101912670395),(1621,1153061707843092655),(1622,1148557008301646014),(1623,1139539911093215405),(1624,136901614297225),(1625,1148549312122437783),(1626,1148544910922014895),(1627,1085498917607686295),(1628,103914654646424),(1629,8523364145386782736542),(1630,77380144857964063808143528),(1631,1076489519061254295),(1632,4169459615447818510372),(1633,5152326321881675633131296193470610),(1635,8818588629354134683806),(1636,1040449724778561682),(1638,7010591510957521100953),(1639,8228216240208503824550),(1640,1148557009174143183),(1641,7010591510958125162646),(1643,1148557009375183023),(1644,77380661308245835431469209),(1645,8781690619464139595927),(1646,70730388551099426396192927),(1647,9408979020804251197655),(1649,508965587268436018),(1650,117659959255191),(1651,1144019320927740062),(1652,8892402629446632571036),(1653,3456755715068729765043245875887660757487321092),(1655,76775054691295451652833426),(1656,136353267695774),(1660,139651869827258),(1661,93701049143017298549997630),(1664,9372063014105919160488),(1665,129758144225455),(1666,127008559980710),(1667,968387732694122642),(1668,138550948388927),(1669,8302025745497400500383),(1673,71939388288306286689861830),(1675,136351656124469),(1677,8191327264457945964706),(1678,103916332343447),(1679,14093884488297558556734),(1680,932350138709885086),(1682,94909827262577441050689562),(1683,9372081028504428642472),(1684,76775645036653653402173598),(1685,9187478466035421986971),(1686,7600900832114974679198),(1690,181),(1691,1058450378587398298),(1692,123159128162462),(1693,76775645036653652596768914),(1694,1135009372893601855),(1695,1040435979809579158)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2184186,get4 s2184186 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2184186 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24c2015c14302d5 0x96432c40238046 0x25b4400861512ae 0x1ce2a386c8808f) (w 0x1b2200bc421002d 0x212403140958c52 0xfbc21d412b86ca 0x151c0ae815909fa)) (q (w 0x9861b58c448287 0x18dc131c3690d95 0xbe63ed8a94851b 0x2f2431b814307e9) (w 0xfde2a380730dae 0x13d45d383f30849 0x18dc35a8691067a 0x1b5c3648bc90cc2))) (q (q (w 0x2f2431b89828877 0xfdc03983ef0dae 0x1bc43a40738a8e 0x1b5c678406f90f6) (w 0x232a1fbc36b06d2 0x2ba45e844939576 0x256369809489db 0x210441d8995151d)) (q (w 0x1eec3b7887d10c6 0x235c15187c10fc6 0x15cc48288f9091a 0x1a444598d171236) (w 0x1a3c04a843b09fe 0xfdc465834500e6 0x24bc0bc80230da6 0x335c55840738046)))) (q (q (q (w 0x8c49780731792 0x8c36d891080e7 0xd941b38cf10dae 0x8c5e4802300e6) (w 0x2df2039c02302f2 0x10f427e409589de 0xfde249891a82f3 0x23ec4838a2f1169)) (q (w 0x233424688048877 0x124e46c88fb120e 0x14560a9815d01e5 0xfbc4be899f16cd) (w 0x204228bc27d0286 0x9f41304569883e 0x107c12242618d9a 0x19c62bd882e8cc3))) (q (q (w 0x28b427e843d09ed 0x11bc4cf443d811e 0x11cc64884f48d2b 0x1a4033864a8d57) (w 0x11ac1c880648d5b 0x10d401746af88de 0x95c0a08732805f 0x34820a0c37b06fa)) (q (w 0x1dd4366425780d2 0x142c36a84f508d6 0x11ac212437d824a 0x1b9658789048d7f) (w 0x24bc01181251221 0x1cce3be830a8dfb 0x1f26059809916fd 0x29a433880f70601))))) (q (q (q (q (w 0x1a1c38b877f0fe2 0x32b44884301853a 0x1cc2e080230a2e 0xdac10f45178dfa) (w 0x87e320863f19e2 0xdec4ab898b0f09 0x5022e0c2830386 0xc243e4809f14d6)) (q (w 0x1df43c487e314d2 0x12345d083471642 0x23e44658d170dca 0x137c27f8511043e) (w 0x17cc2e4860d0ae6 0x241446b8323053a 0x145c48d80731252 0x1bf4011892f1166))) (q (q (w 0xd1c3be8a688283 0x302447c88cb0dca 0x2e9c07b81570d1e 0xa7428b814109ee) (w 0x1cc2e188d71166 0x18fc678891b0ae6 0x24bc37e80230c82 0x303c34984f68283)) (q (w 0x24bc34881408d27 0x1d8c19587128283 0xe641ce87e30de2 0x1f245c68a1b0b2a) (w 0x1a3c1a385c111f2 0x1644658d17046a 0x55c20c817b1812 0x13d45d38693020e)))) (q (q (q (w 0x21f4431884109ee 0x33c409f860d0ae6 0xc8c14e86410c7e 0x265440441079166) (w 0xe744658d170656 0x1dac3bb87e30faa 0x21e43ff821f0e6a 0x1c8434387c10e0a)) (q (w 0x23e411a848d0dca 0x2414083851112b6 0x2104459829d0a2e 0x235c494887d10c6) (w 0x15cc03985c303c6 0x18fc678813f1236 0x24bc37e80230c82 0x41e49786910282))) (q (q (w 0x41c497837d1221 0x13f2011c0730046 0x1dd2039c4f515d6 0x49c28241078d2a) (w 0x1b2408386cc8283 0x142420884f4820f 0x12e40528072843f 0x145e26289d70a23)) (q (w 0x1ebc52e81410941 0x144628884ba8283 0x26222e0c68d0045 0x318414e87050faa) (w 0x241c246868d116a 0x23642dd89130a2e 0x8c2b985b911d6 0x2474011868b11f6)))))) (q (q (q (q (q (w 0x17cc2f881408d2b 0xe6c54a8c5d0fc6 0xe6c4764141891a 0x9f41fa46fd91fa) (w 0x41c364814314f2 0x50e28886a30d9a 0x41a3bac7e10b29 0x41e01185110d46)) (q (w 0x183e07a860f124d 0x224a3e6c44b0c15 0x184c0a0443b8876 0x23ec4758933120e) (w 0x1f4642288811256 0x23ec4758141120d 0x1f8642288811256 0x1fd649586131265))) (q (q (w 0x24ac47589070282 0x349a402c8451102 0x1f42404c5c10d2a 0x20242df869d0a22) (w 0x1f4634a802309be 0x215453c836b07e9 0x41c28886a30d9a 0xda41ed41078046)) (q (w 0x313c5b383eb0d4a 0x32425c83cb078e 0x41c1f784c9018e 0x18343f041078046) (w 0x2ab431f8a6687d7 0x236445188b504c2 0x1b6436483eb0b7e 0x1a5426f81071226)))) (q (q (q (w 0x41e3e880230b82 0x244c36c87db0281 0x24ac47d88eb120e 0x1a5426f88451102) (w 0x290a130c7d10046 0x22d416f81bb1372 0x16fc46c88a3119a 0x41c453802304c2)) (q (w 0x50c01142618b82 0x22d41b788d88287 0x41c13081430b7e 0x170434a80230fa2) (w 0x2fe2083c0230d16 0x41c48e41438eda 0x98614482b4820f 0x215a1b7c5e915f1))) (q (q (w 0x28a424e43eb8ae6 0x8c344810687df 0x41e1cd83ee8047 0x41a01dc03b0ee9) (w 0x183464141078ae6 0xe6c54a879f0b12 0x12342b9871712ce 0x144642d881e87eb)) (q (w 0x26d22e0c48d1066 0x1dbc52d469585ba 0xfd23b6c2a30f82 0xbac5f443f5965e) (w 0x19f42fd865085d7 0x1a40338b850cfe 0x159c09b847300f2 0x1dd636f84890ade))))) (q (q (q (q (w 0x2e3c1ff838b0595 0x122450a856701ce 0x54403c42cb8dbe 0xb2c2b78567026e) (w 0xa8c1728a488f3f 0x31cc36c8c4e8fa3 0x1dd23edc4c50976 0x1b7c26986a90596)) (q (w 0x12342b983f48597 0x1dd634688b487eb 0xb2c47583f5053a 0x1f86483891d0dbe) (w 0x19a440f885b18b1 0x8c06d89330fc2 0x24742b988d91226 0x19a647d8907091a))) (q (q (w 0x1b7c244879f0d51 0x1fd40ad89ec8f3f 0x145a0adc9331256 0x2364011815b0f3e) (w 0xebc26284bb123a 0x244c33487db18e6 0x145e599877282b7 0x1aa2334c2fd0d51)) (q (w 0x19a217dc4d705f6 0x136464047e189ae 0x274170895e9013 0x20be21a8504902b) (w 0x1d8241dcb8115e5 0x12e2430c2b70626 0x219626484bb1162 0x1302434c8e71189)))) (q (q (q (w 0x1f0243ac4bb18ea 0x2b545344877955e 0x56a43dc34b152e 0x2efc2cb415b8d12) (w 0x6fc2cb48af8c2a 0x94443f41bf8c2a 0x1076035841c90ff 0x4921c1c4290705)) (q (w 0x14cc3ed41258a6e 0xfc618383f08853 0x316a3edc1dd163d 0x14f466c48b18912) (w 0x183e2c9860e9173 0x6fa095c6410255 0x176c2eb41bf8afe 0x175e0338cdc8aff))) (q (q (w 0x7822afc0670abd 0xb740a141e187aa 0x176e08a8a7c8287 0xb0c05a80b319d5) (w 0x340c21f8c9291cf 0x16ac61b82750bca 0x1504365816113be 0x18e436c86c90a6e)) (q (w 0x183e329860e91ef 0x20522ebc1610bad 0x56c48848158536 0x17cc0d0898691fb) (w 0x24de04f849e922f 0x29a2242c48513dd 0x56c49743498692 0x159c26a8890928b))))))) (q (q (q (q (q (q (w 0x23a43b084890e46 0x123436e83f50e0a 0x251e2858323053a 0xdf4180834b1261) (w 0x235c48d85c90bd2 0x222180c9290a16 0x235c19182ad032a 0x5c42b540899252)) (q (w 0x20b404d495589aa 0x245c2ca88af0a0a 0x25b43958787005e 0x1da43b18b2112ce) (w 0x27439182e90ece 0x1a4c0bd89551122 0x50467888e9027e 0x1b5430686410c7e))) (q (q (w 0x248c0448931024a 0x137c4a389290602 0x246c43e88410046 0xa7448288f9091a) (w 0x142c0ad88d70646 0x246c2b988fd128a 0x16ec33c402382b6 0x241c2e08932805f)) (q (w 0x26e00688028113 0x2c007800d0f05 0x2c007809a8283 0xbe148802e8137) (w 0x23ea0bdc9bf0e45 0x2b6429b85230112 0x134c5c140238046 0x8e34480228113)))) (q (q (q (w 0x8c180c68911b1 0x17064c8826a8047 0x8c34485731239 0x1a4e1798cd28047) (w 0x20a2395c7e3148d 0x17c41ef47838546 0x4d41f348038cba 0x213427643e782ee)) (q (w 0x183442444ed883e 0x20a635e86b9068a 0x1d445be8c430121 0xd943208606905b) (w 0x23f61e887cc909b 0x8ac09584210bc9 0x10841d0412b8c82 0x4ac08a8bae928b))) (q (q (w 0xd4416e88e68257 0x2de454048e78536 0x25561b386cc928f 0x3c24adc10d063d) (w 0x66c0f5495f99ca 0x66e383870f0052 0xdfa2bec3bd0af9 0x8c24cfc34d0506)) (q (w 0x2a943fc49c796fa 0x25da3fccb0b16ce 0x23323e6c60b0f9a 0x247449988a30fca) (w 0x25de2468a008fcb 0x1f9649986730fc9 0xb524eec345192d 0x9443e649ef93be))))) (q (q (q (q (w 0xd0e12883428f9b 0x13d24f8c2710415 0x6c2500c4b9014a 0xd846224a15849a) (w 0x2da427e4a2986be 0x12e425d838f145b 0x231c2f488c8945f 0x28de16e8a36947b)) (q (w 0x2294493860f1525 0x2252307c91f125a 0x311a44ac2dd05c6 0x152441b4a4386be) (w 0x2c2c4d948378a8a 0x291e2a28549096a 0x22d44958a931145 0x315c27b4a49924a))) (q (q (w 0x29865b48a5389fa 0xb0a53ccb0b052d 0x2945164a7d86a2 0x2982516c4b90976) (w 0x12e425d8a2f0796 0xbd45218a468797 0x26244ff8834945f 0x20da41ac8eb124a)) (q (w 0x20de17a8a43145e 0xd844ef81151a0d 0x21d416981cd09fa 0x20dc17a89b30982) (w 0x27fe69584fc90eb 0x12ac517c0c916cd 0xbd441b88751486 0xe6c1bb48378992)))) (q (q (q (w 0xa5243ac8fb11d6 0x291e33f867704e2 0xc72530c35f0835 0x2cac48e435986b2) (w 0xbdc4f78a4a94ff 0xb8453b49ef8186 0x6be0d78316950b 0xce01b80330981)) (q (w 0x2902547c27b0bc9 0x11cc4364aa585c2 0x21b6089836116fa 0x251603380691289) (w 0x44c26d8d3700c1 0x201448e4aad928a 0x282e07a8a0a900b 0x306c112887f0639))) (q (q (w 0x2aee17b8be49563 0x303c239887f183d 0xa6c6144acb8842 0x2b563b08a8295a7) (w 0xbd44d989df05a5 0x15b40a784f695b7 0x2bae137867c95cf 0x23ec45a88151125)) (q (w 0x4341d34aed920e 0x30e418f8317040e 0x2bbe033806b04ee 0x141a578c34302e9) (w 0x2fac081450788e6 0x11440381410136 0x2fac449404580f6 0x23ec47588b51146)))))) (q (q (q (q (q (w 0x14e4622407b920e 0x26da081c5350137 0x135c2b34141891a 0x19cc602480795ce) (w 0x23ec48e893311d6 0x135c0a74ae7920e 0x256e4ad83a695f3 0x14e45564b058356)) (q (w 0x10ec2b989aa961f 0xfcc68949ab923a 0x2bb21e2c47d078a 0xa6c42c43f386a2) (w 0x282e45a8a0b15db 0x24ac45a89471145 0x2c4e07a8947923a 0x20bc3704b1994ce))) (q (q (w 0xcb43b787af0876 0x224c1f98af3065e 0x24cc44088cd116a 0x29021f9c907108a) (w 0x1fd444a829b0376 0x24cc46688b51146 0x14e44ed41bb923a 0x340c60d837508e6)) (q (w 0x29d455886aa8877 0x1aae1ba85390226 0x24ac451836f1249 0x15ec2e946e19266) (w 0x300c00b8cc2905f 0x2ec46268374802f 0x225628484191a16 0x7fc622862d0cf9)))) (q (q (q (w 0x2bac1ba4a758b72 0xd0c18b4ab19762 0x19fc13b8aeb9722 0x16e40ff8c450cfa) (w 0x23ac638891c83ff 0x23ec579c9330ce6 0x9242664b1f94ce 0x9fe13f8317063e)) (q (w 0x133665b8ae90bc1 0xb6416882f700ed 0x181c1158c3913ee 0x137c402407786be) (w 0x2f922f0c68911f6 0xb4c49085651012 0x16fc17a81a70d52 0x2aec168460789a6))) (q (q (w 0x251c2f3842f05b2 0x1a340028ad70c0e 0x1fd456c886d0bc2 0x26aa217c689123a) (w 0xfe41ff83930082 0x25f42f389470b7e 0x142423988111836 0x11f4490841f09fe)) (q (w 0x24743fa842f1452 0x21b42f084d30d1a 0x276a217cad90d12 0x1f4a303c0570a12) (w 0x2b2c1a183a70cde 0x1426d810d1942 0x15fc1ac466f8c0e 0x182c12888110aff))))) (q (q (q (q (w 0x1aac21d827d04a3 0x2b6421786070cde 0x1f4a217c68d0d12 0x69c2af8c25078a) (w 0x2c4c49941a785ea 0x31ec1fc455f94ce 0x134c689834109e2 0x69c2af460b88fa)) (q (w 0x1784346800509b6 0x1a24436842f0c8e 0x119c1fc41a795b2 0xfe627b84fd1672) (w 0x73427a86cf08e5 0xc5430587d308ce 0x134c2df83f9022a 0x2b643448a2908fa))) (q (q (w 0xc5458c860e862b 0x69c1af8a29078a 0x1a3462c8ad910da 0x10bc32385e10d12) (w 0x241c2468a0a834f 0xc5649988cd155e 0x23ec346842f034e 0xd0c00b41a78d12)) (q (w 0xc7c08684ef09e6 0x2ec41284017862e 0x8ac00b88950876 0x14d4622868d00ee) (w 0x290a00bc5390d12 0x157c18a807785ea 0x14d429c8c45002e 0x1a2456c88fb034e)))) (q (q (q (w 0xbdc02240178d1a 0xeac56d82d51162 0x3c5b38b0b07b2 0x1a3456c8a6110da) (w 0x69e1a283f2808b 0x13b462284df155a 0x1b7c2dd87e084a3 0x9441e2c875062b)) (q (w 0x118c1a083d91162 0x8942fd8c1f129e 0x13b430380450a1e 0x5c346868915b2) (w 0x9465b38ada808b 0xf660028be505a5 0x13f42398293142d 0x1abc33e43f989ee))) (q (q (w 0x11cc0e683ad0526 0x2f942b689b30a12 0x12041fc8115029e 0x1dc18a82cb04a2) (w 0x21b400b86df0b76 0x318441a41cd95b2 0x1a34557891d11f6 0x2a6447643f98d12)) (q (w 0xfe448f89091556 0x2d5416880a90366 0xd7c55782f707b6 0x11456c886d188a) (w 0xd21edc1cd0d12 0x13c40eb83ad0722 0x15bc2b582d9090e 0xf640a78be50d42)))))))) (q (q (q (q (q (q (q (w 0x5c36f829907b6 0x31141af84db000a 0x75e3448ad910da 0x282214cc5b90595) (w 0x241c47d8c610736 0x1b7c40384ff11d6 0x1a340228aaf0902 0xa640eb81cd0d12)) (q (w 0xfd2022cad9002e 0x241c48e88fb0536 0x18220e6cc3311d6 0x2bbc33c844515e2) (w 0x16ec0e641d78522 0xa6434486df18b2 0x21d40228ad9002e 0x1a2456c8299008a))) (q (q (w 0x942022c0170d1a 0x2abc573407780ee 0x5c344810314c2 0x40e56c80450a46) (w 0x12243548cb117fd 0x1b7c08184d30b72 0x2b640228535002e 0x137c0d3841a8207)) (q (w 0x75c5c8802e834f 0x16ec346868915de 0x93c30441cd8522 0x2ec42438207005e) (w 0x69c0e68ab119ce 0xc5401f8c450522 0x1b7c34686890b76 0x11429c8535002e)))) (q (q (q (w 0x1a2443a810315b2 0x7fa017c1030d1a 0x69e2dc8ab114ea 0x39c044809508e5) (w 0x2ffc55881a705fe 0x134c2dc84890d52 0x14d429c8103005e 0x2b6400b86df008a)) (q (w 0x2bca00bc68d0d12 0xebc346866f14ce 0xbe344853318e6 0x346c12286cf0abd) (w 0xbc514897d059e 0x12ec346868911f6 0x131450084730746 0x31cc05284fd0226))) (q (q (w 0xbe56c80170a66 0x19cc451803b1125 0x1dc475891d1266 0x15bc55784750902) (w 0x1e401786df099a 0xebc25d86891662 0x280423983a30a1a 0x29427e8113098a)) (q (w 0x2b6400b853318e6 0x2c7c333866e805f 0x28b41e284fd0226 0x28040528509005e) (w 0xebc262868d0d12 0x5c56c853318e6 0x6ac5828316805f 0x20dc06486c31a5a))))) (q (q (q (q (w 0xee346868910ca 0x116089815d0009 0x89c13f81cb0fc9 0x136c33780330c8e) (w 0x14cc25d804516ce 0x14c1a1857e8067 0x181c2878c1b1022 0x16fc17e8c3a812b)) (q (w 0x9bc04a83cb0376 0xcc1a28ce71762 0x31cc1e3868d0d12 0x12ec0228b670076) (w 0x1314299802f0956 0x1e7a019c01715b2 0x12ec01780330b72 0x2b6400b8533098a))) (q (q (w 0x8c299815a802f 0x36c56c8c59002e 0x169423785a6802f 0x11ac23385a28047) (w 0x169c61c85a2805f 0x63c22085128067 0x5a201dc5a503b2 0x18f40064045998e)) (q (w 0x74c2d340959092 0x9ec32641038b6a 0x1120adc5a70b46 0x2e94007800d006e) (w 0x1f0a022c4db155a 0x2ddc45a4169874e 0x69e49588cd1146 0xc6a0d5c3d3127d)))) (q (q (q (w 0xe3c01b41bb95fe 0x13d427b81130066 0xd401b85a68397 0x7360898004806b) (w 0x1aea0ebc2790b55 0x17a42ba85d1108e 0x9f432641d98c22 0x277c4be85a483ff)) (q (w 0x5e454542458066 0x946110831c82f3 0x9be20f863b1301 0x1484118813b180d) (w 0x15457e427987a2 0x4540bc896a84ff 0xa661b08b0e82f3 0x91402283431941))) (q (q (w 0xb7459042998532 0x241c47d8c330536 0xb7413042cb98b2 0x30cc4518c610536) (w 0xc8416542619256 0x176c1f684ff0126 0x25145878061174e 0x143c029829900ce)) (q (w 0x2b6434486070d1a 0x18f44084299802e 0x136c01a8421001e 0x132c4eb42cb848a) (w 0x176c0ae80a70532 0x19c4a28b0f00c2 0x143c34680530596 0x2b6434480170c0e)))))) (q (q (q (q (q (w 0x1a5c26b856e82bb 0x1842ed8153014e 0x1a240338945161e 0xa6628780530d1a) (w 0xb2e40984211021 0xb2e165863d1889 0xfb4005887f1749 0x1f414c82cb12d6)) (q (w 0x2b6434486070a1e 0x57600b815d0b66 0x2ab4022824f0f85 0x6440e78260808b) (w 0x44c18e8321049a 0x1141a2824506c2 0x5c287868d18b2 0x5741168ad90d12))) (q (q (w 0x2565568094808b 0x343e1824f1749 0x1a5c34e844302a6 0x16cc34480950a1e) (w 0x2b6400b815d008a 0x30cc1a886e0808b 0x7740e980959266 0x81417e803e82bb)) (q (w 0x2924127c27115de 0x1694306868d074e 0xd441f94261802e 0xc5a14cc933119a) (w 0x11cc10e850d04c2 0x9140ae8ad90d12 0xe3c1e483a100ce 0x56c0bc80370396)))) (q (q (q (w 0x5760228689002e 0x7fc1af8153186d 0x2a1c0898b0a84c3 0x98418f82cb85a2) (w 0x110c2398243012a 0x1a5c34e869f18f6 0x9fc03e80450b6a 0x16cc56c86890d1a)) (q (w 0xb2c002407d802e 0x54c694424384c2 0x53a130c00506b2 0x90c1308ad712be) (w 0x1a5c34e869f0886 0x16d4010804515b2 0x1f400b868d0b66 0x3324639407d82ba))) (q (q (w 0x5c0bc807d02bb 0x5a203ecad9008a 0x13d427e850d0226 0xc5c00a827f084a) (w 0x89c3468689048a 0x545298113001a 0x90e1a286e082d3 0x9860d8824d062e)) (q (w 0x1f0c11381690b6a 0x1a345298113001a 0x2b643448045002e 0xc5a022c07d002a) (w 0x62c0c685a503fe 0x8942fd85de80fb 0x62e313850f02d3 0xd840ef831507e5))))) (q (q (q (q (w 0x142d3818d868a 0x3c1d08113071e 0x92443f86790c66 0x1a2434686df09be) (w 0x72c01a850702ba 0x16b456c818b02f2 0xc62002c017008a 0x169c3198113031a)) (q (w 0x1a3426f85a30066 0x62c0bc815d0d12 0x5c02285ad15b2 0x91418b418d800a) (w 0x72e2d68067043a 0x72c1d0838f0319 0x5e401a8507000a 0x5c02285ad0316))) (q (q (w 0x44c529400595b2 0x1400a8a1d001a 0x5c02285ad0316 0x11cc27a400595b2) (w 0x11620f863b0cc2 0xffc0ea80410531 0x119452483ad09a6 0xf4c1c885a30c1a)) (q (w 0x142408a806502ba 0x8c01784f509fa 0x14346804509be 0x5e656c8689002e) (w 0x16d4344824309b5 0x1c0d58d3b002e 0x11434481790c0a 0x5e600b800515b2)))) (q (q (q (w 0x2520c5c3d718e5 0x8c0e7818d83b6 0x140bc80450d12 0x6420e5c01715b2) (w 0x11cc110818d04c2 0x1a240bc868d008a 0x5c0e585b515b2 0x118463d4045800a)) (q (w 0x2b640e5804509ea 0x2be427c4045800a 0x92c239856d0ace 0x1204017867d0cee) (w 0x1142d686df0c62 0x1656c8017000a 0xf4457f8231180d 0x1c0d5881d0f02))) (q (q (w 0x14d403580690c0a 0x6ac67740458a8a 0x204447e84490f02 0x1a434e804515ea) (w 0x168c234853500d6 0x1a34002846d08e2 0x9bc0c64045802e 0x168c2da8d05008a)) (q (w 0x5c002847108da 0x6bc12740458d12 0x27dc01b83c904ee 0x1a340e98c8f04ee) (w 0x11469482450066 0x5e600280170a72 0x63613982770b49 0x6be138826d0b49))))))) (q (q (q (q (q (q (w 0x2545438c191a7d 0x34a40c689f702f2 0x1429c82450a66 0xd20bcc017008a) (w 0x72e29c81ef0016 0x17944fb8421006d 0x5e401bc63d0456 0x14e401982450396)) (q (w 0x5e600b8045000a 0x20b20e5c9c7063d 0x244a0efc15f02c2 0x3324019417982f2) (w 0x7fc0eb42318aa6 0x27dc3e2831e83af 0x11400284a703ae 0x5c302800703af))) (q (q (w 0xd7c168424382f2 0x90c2cf80950d3e 0x5e42da80451a52 0x90e0028539002e) (w 0x179427987cd06b1 0x92e5d2863d0456 0x11400282430136 0x75c00b409b802e)) (q (w 0x4e407980a683af 0x24434f83e706b2 0x12cc66484b7022a 0x142a98d2903ae) (w 0x16d4010868d008a 0x1c2eb80170b66 0x26c0bc80050c0a 0x1c2cd880c83af)))) (q (q (q (w 0x108459e88fd0bba 0x311408981df00c2 0x5e404d81d70496 0x5c3468045000a) (w 0x92c4ad807c800f 0x91400687c3044e 0x34dc326803a80fb 0x1f4033811302c2)) (q (w 0xc5c361809480fb 0x1f0c113824b142a 0x1c03e85b5001a 0x5c00280450d1a) (w 0x31e469b80948137 0x1a7c04d811302c2 0x1a34003807d0b6a 0x1a240228005002e))) (q (q (w 0x11b423885a2800f 0x1b7c5758678808b 0x8c4319818d035e 0x1141228013001e) (w 0x6344fb407d8b5a 0x1f401a800b012b 0x1a340228689048a 0x1400385d70b5a)) (q (w 0xdc289407d802e 0xd444664037848a 0x2cf457f87508137 0x14e40ef80350842) (w 0x5a4674810d006e 0x1a3403e86271602 0x1c2d680450d12 0x244a01bc017000a))))) (q (q (q (q (w 0xdc50e800d0a72 0x1c2d68689008a 0x32002c005002e 0x19c0e54007943a) (w 0x9fc57f87e6806f 0x1a241b28c4480fb 0x1b6429b8ae313c6 0x168a0bcc005002e)) (q (w 0x3a0e5c64307a6 0xd40e58245191a 0x1ea01ac005002e 0x1a6434d81338266) (w 0x5dc07641cb8042 0x3aa0bbc10d15ae 0x72c4f141d78d4e 0x8c0e78a131546))) (q (q (w 0x190c2d183d701a2 0xd40068017000a 0xd9464641cb8d1a 0x1044551827883bf) (w 0x2c27e8643083e 0x77c008811512d6 0x3122113c017000a 0x190c03281ab1546)) (q (w 0x77c69c8005002e 0x5e41138017000a 0x3434b89e28357 0x77c11381cb0356) (w 0x72e0bc8005002e 0x191403183c90b45 0x152c0bc80171a72 0x75a0efc0050396)))) (q (q (q (w 0x43456b817702aa 0x5de0dd84fa82ab 0x840bb815500f5 0x16940c6868d03a6) (w 0x18c2d186cb071e 0x5c69c864506ca 0x151c0ef80d10a96 0x1ee0bc80050396)) (q (w 0x34e40aac3651955 0x5e400b807b0da2 0x1ee00281cb0a96 0x3437386450075) (w 0x2c1b280948077 0x152c00b803b00f6 0x4ca01dc0050396 0x1b4435186a50d1a))) (q (q (w 0x5e469c83651956 0x16cc2da80210a96 0x151c06880170076 0x1b203dc0050396) (w 0xec03d800b06ca 0x1400b81cb0a96 0x1fe43228c6e8077 0x1400b80350a96)) (q (w 0x32aa01ac03b057a 0x152c3fc8cb50d4a 0xaf400b80350356 0xd6002803b06c6) (w 0x30b42d286a50d95 0xd8c1b881db1966 0x4ac178807c80db 0x328c3fc86d1196a)))))) (q (q (q (q (q (w 0x89c4fb83190a96 0x1b401a8013022a 0x5e401d82bd06c6 0x73201ac005002e) (w 0x1401a854d06ce 0xee31e85e4806b 0x323c2d3897d1581 0x1b62da81d505ea)) (q (w 0x1ee017838f0065 0x75417a8c3d1581 0x25631e887280fb 0x346022802f09f9) (w 0x2342095c54b13c5 0x30e44f84133913a 0xda4655417794f2 0x636317897a82f3))) (q (q (w 0x31420d5c38f0b45 0x1cc2128a5300aa 0x72e53488d88377 0x2f1449241cd8ef6) (w 0x76e3f681d79256 0x20ba088c11114a5 0x18408b41df8fda 0x294a08bc055082a)) (q (w 0x812113c467071e 0x10410342318606 0x89e11384fc8487 0x323a125c5b71775) (w 0x16d404a424f83a6 0x9862ba8a62812b 0xdea137c3250e21 0x1c45b78711064a)))) (q (q (q (w 0x9e631b897280e3 0x8a14cc39b11d1 0x70c4ab4023839e 0x195c0918b6e8597) (w 0x48e5ab89c30cb2 0xb3e14385eb0cb1 0x12ba165c6150595 0x45c21242f18e6a)) (q (w 0x2c5298c550016 0x1f62da807c8017 0x3ba08bc38f0751 0x153455942ff95ae) (w 0x2c0c36a892e8607 0x9e4322837c8637 0x9e65818537024a 0x24ba192c6450d91))) (q (q (w 0x1b1c570427984f2 0x6dc1ad837e8687 0x142c5d3435b8512 0x2c0c29b86cd0743) (w 0xe9e26a85668747 0x1b321d6c3df0cad 0x3400543c586c6 0x2e5818537001e)) (q (w 0x33c418d83a3125d 0x14dc1be400d84f2 0x194c497812b1606 0x24a2007c00d0636) (w 0xc6c006800f0dae 0x3e36d8568801b 0x2c0a13cc47d159d 0x205c33c437d8742))))) (q (q (q (q (w 0xb9444843a18bf6 0x33c41be892e8747 0x3436486cd0c82 0xc6e18d8b030a6e) (w 0x49410f800f0d91 0x14dc006831b0c7e 0x1f44205400d9606 0x1fec3bb8b5314be)) (q (w 0x33c24986870faa 0x1234495892514ce 0x2334151890711f6 0x1a240c6842911b2) (w 0xd4364860d11ee 0x14dc36c8129002e 0x2a007cb03001a 0xd447b800f0606))) (q (q (w 0x4a400b812b064a 0x3458185370db2 0x3614c88f88017 0xf7c0d187410f55) (w 0x4963088bc4801f 0x24ca095c94b0941 0x11c42b7418d8d12 0x123447f421f88ca)) (q (w 0x254c4914303891e 0x2a3a18dc9291236 0xbc212437d964a 0x1ba4197870e8797) (w 0x2dac15d82a107a3 0x277a1ecc7630f82 0xb54169853f0a76 0x79439f43db957e)))) (q (q (q (w 0x261c32c817d0476 0xecc1db893a82fb 0x8ee2f88c1683cb 0xf9e5be8c430631) (w 0xfb629f84c50975 0x23c20d7c1af1431 0xd4446043f38606 0x102e2438a4687f3)) (q (w 0x1284208c39b11d5 0x21741f881648853 0xfcc18188ee82cb 0xfc6555800b0607) (w 0x9ba1f9c38b173d 0x18742e8426f864e 0x4dc03c442f880e 0x254209bc5670ade))) (q (q (w 0xcbc55482b90aee 0x1f643b2871f065a 0x29cc41082b5036a 0x67c1a88a050536) (w 0x12f20dac2e70512 0x12e4022803302be 0x10ee26483cf0b66 0xce25b815f0065)) (q (w 0x9601280310405 0x273a09dc13b0a3d 0x89433244418986 0x16e45c3444580a6) (w 0x1a24622446189a6 0x26a4292882488cf 0x119e2338cf088d3 0x308a1a1c53d0685))))))))) (q (q (q (q (q (q (q (q (w 0x1ac1ba44738082 0x1b2c23886cc8927 0xdac233425784ae 0x12ce2478a8c894f) (w 0x1336233854112e1 0x99e35c82670d79 0x136e2928a0317a9 0x13b65ea89911351)) (q (w 0x18342d381b31481 0x8c6121823089df 0x234446287d11115 0x13c6292890c8487) (w 0x1372279cb5d0981 0x13762b6856b0912 0x141e319863108cd 0xa6c53b89a30d05))) (q (q (w 0x142604e819f05be 0x14362fc84870ced 0x184032806308cd 0x18e24a84da80c3) (w 0x12e2032c6111251 0x14ec019c4bd0066 0x143e1ea84db8972 0x5de14b806702ed)) (q (w 0xf9a289c22d0639 0xa6c54243e795ae 0xd9c1b284668a43 0x15163098bf48a6f) (w 0xc7418b815906e9 0xabc45781c482b3 0xdd60c2873f0536 0x5f648b85f302f9)))) (q (q (q (w 0x163439f82b106e9 0x5f4389894d0e8e 0x6142b985010a06 0x25fc511823686eb) (w 0x1e8c20685e9138a 0x21c22b86f10eae 0x200411c84e316ae 0x207c411878f0fda)) (q (w 0x1c7c01686b9030a 0x123c4f3861313da 0xe641ce801f14de 0x2bb4502402d8ae6) (w 0x179421f8422810f 0x18ec57d440d8bbe 0x177c23585e28847 0xa8c5c0884a887f))) (q (q (w 0x8c62de82308a8f 0xe5e37683970e21 0x71a249c0690925 0xb622a5c5730af2) (w 0xf622a6c15302a2 0xae421b83990d0a 0x1d8c540858d17c2 0xb9c0cf857313aa)) (q (w 0x18ac316846687b3 0x154e1798ccc886f 0x119a178c2f10e41 0x119a2afc46d02be) (w 0x1fca2a0c5410a86 0xf4415d45438eba 0x15c21e8cbed17c2 0x15d4660456989aa))))) (q (q (q (q (w 0x17c29583828aff 0x116410c875b0f4a 0x1adc34580048707 0x6740cb821888b3) (w 0x101c49c87550afe 0x1ff43f6897f178a 0x213c43785e914be 0x2a4c1b7835306aa)) (q (w 0x65c22c88ac832f 0x65e54988b31152 0xf3c5a484710065 0x4ca22cc4c90b66) (w 0x4ce4538765168e 0x1b221abc3571a3d 0x2f4a2bfc6cb02c2 0x23d22cdccd70a82))) (q (q (w 0x2cb42ba888d0e46 0x24604880608b57 0x25d42cd828d094d 0x1a40338650851b) (w 0x22941f5891e8b37 0x151a2ddc8b711b6 0x37c16b45bf868e 0x175e14e872085af)) (q (w 0x9d443881170075 0x1786203871a8bb7 0x27ea0fec54f03f9 0x7f60fe864d00d2) (w 0x119a2a7c1cf1319 0x228a2f2c63f0c82 0x23ec47588b505d6 0x17e60a984428bd7)))) (q (q (q (w 0xad22f5c5eb1125 0x1b2215ac29b06a2 0x23c08c45fb8a7a 0x9dc5b8831f066e) (w 0x11c4356864b1936 0x23e1b183c50d96 0xc941e2c36708cd 0x1ea192c6cd13c6)) (q (w 0x11ac32686bf00ce 0x18161ea85a280f7 0x1ee03d81ab0795 0x233c15186fd19c5) (w 0x249c49688db07e2 0x2c20a807a8357 0x20843b88cfa80f7 0x6341e5c1650d76))) (q (q (w 0x2c00280cd06e2 0x1840e785a50c1a 0x82a066c0170b6a 0x275c01f80cb05ea) (w 0x16d406684c5131a 0x244c00b8061039e 0x193413881ff00ce 0x18401181cf0b4a)) (q (w 0x1a2434685b50016 0x7540fe40cb802e 0x332430281030b4e 0x1932066c0150b6a) (w 0x1b44f2806900ce 0x1b600b85b50016 0x7bc326806918a9 0x16d403d800b000a)))))) (q (q (q (q (q (w 0xf2c0d5407b802e 0x183403d81030792 0x1b4002868d0d12 0x5c06580cd15b2) (w 0x1844552407b8016 0x24ac4668d3d116a 0x229c34489251126 0x6ac64781b30d1a)) (q (w 0x16d403d85a30792 0x5c06580cd00da 0x442036c00b000a 0x27fa03dc01300d2) (w 0x152403d40cb805e 0x32ec02280ca80f7 0x116008807b08ce 0x275c03dc18b0879))) (q (q (w 0x5c56c84c50a66 0x1db4466406d80da 0x33c46c88c3120e 0x1f40c680cb9126) (w 0x2c002868900da 0x2c0c6406d802e 0x1403e80ca819b 0x1a2406680170016)) (q (w 0x33626289128197 0x7b4647866d0d52 0x5c06585b50d12 0x334019410380da) (w 0x1145068cc90067 0x73c022c0170d12 0x16d414881030412 0x5c065807d00da)))) (q (q (q (w 0x73c0e98044819b 0x32c03e806d0b6a 0x1ec0ae4103802e 0x2b64262853313ae) (w 0x6ec25d407b802e 0x152400580050d42 0x1ec00a8023000e 0x32c03685b50416)) (q (w 0x1e01f8103002e 0xa4c11981030321 0x1b4148800b000a 0x1c01f80cd03f6) (w 0x16d40038291008a 0x5c065807d00da 0x15442a48506800f 0x32c08180071692))) (q (q (w 0x2782003c06d002e 0x156427d402388b2 0x73420180f709fa 0x3164327881f03b6) (w 0x63400581650d12 0x2c0028ad90fc2 0x1f400380170b6a 0xc544894045802e)) (q (w 0x1a24306804500db 0x55c17f4045800e 0x14e4346815b044e 0x2b6426b831502e2) (w 0x5c2da800b00d2 0x3ba03dc00705fa 0x13d4039808d0aca 0x1f8429a802f01a2))))) (q (q (q (q (w 0x2b642da82fd09ae 0x5c003807b08ce 0x114127800b000a 0x1e3458005802e) (w 0xdc2022c1610489 0x27ba039ccc9096e 0x24d41eb8abf02c2 0x2064039407b8996)) (q (w 0x132c55f893500f6 0x13bc4f0407385ee 0x24aa03dc5b3079e 0x67c528408d8d12) (w 0x1c1456a40cb8536 0x1caa066c29b033e 0x2f52068c57b169a 0xf6a081c5250b82))) (q (q (w 0x130c50741118186 0x119c31d8a1282b7 0x62e29288be82bb 0x1b3436586410a81) (w 0xd9426641918db2 0x6ae36c819106ce 0x6ee42a836b0999 0x12b451580af110d)) (q (w 0x3c20e6c86911aa 0x24ca049c0930152 0x2ea4483409b8136 0x24344668cfb1126) (w 0x26c35d41d38606 0x4620edc9330fea 0x4c08c40118022 0x1fe03f80608027)))) (q (q (q (w 0x18208ac11500c1 0x43c03040c7818e 0x1860848060821f 0x10ba01bc10f006d) (w 0xa6c3e441098af6 0x5600a83f28233 0x7320f6c2dd0569 0x2c04741cd8952)) (q (w 0x5f6027817c811f 0x1b2a0fdc2e306b5 0x131c55f41fd8da2 0x89e26184da83ff) (w 0xe5a119c7650e45 0x1bbc2c585890332 0x71e3a481c6848b 0x16c44de82570089))) (q (q (w 0x1504366424f9536 0x1b540dd885504e3 0x1a043428074856b 0xa8404c82b880eb) (w 0x18641a986ba85ff 0xe5e1aa89d086b7 0x6762f9819d1629 0x4f4681857f06d9)) (q (w 0x4f614686290bee 0xf2e3ee870114b9 0x1d60cc807516d5 0x12c20c8c1bb0321) (w 0xf3c19f41bb8152 0xf6e29689c8867f 0x3072113c3cf044d 0xe8459243f38a56))))))) (q (q (q (q (q (q (w 0x26721d0c6271522 0x2c1c085442f8c46 0x13c21c8431048a 0x91618088d68217) (w 0x2eda218cc3d05a1 0x164221cc9f50c46 0x10f6387823b0342 0x19da22cc293190d)) (q (w 0x244a23fc5af08fe 0x2bdc32844ad8dbe 0x7542d444b18cf2 0x14fc23344b78b62) (w 0x150436444cd8a76 0x2fd226dc6db1572 0x161c25144ef903e 0xa6c4df8ad289fb))) (q (q (w 0x15462448c868a93 0x154243844716e5 0x1664132859480ab 0x111e29f8c1084cb) (w 0x2fd21e2c3c50d99 0x15022b2ca5f1036 0x1b640aac32502aa 0x16663448906864b)) (q (w 0x1b64138ccab04e1 0x166626285988b53 0x2b322e0c6891239 0x1a1c1788777075e) (w 0x181e2d480da8c0b 0x23944468a57118d 0x182e44789028c13 0x23ac533841118b9)))) (q (q (q (w 0x166434488fb123a 0x18d430684cf09a6 0x119c36c85410d92 0xc94303836706ca) (w 0x15cc53241ab8356 0xd9e48c88c90c16 0x131426783f11085 0x1eec0d583010d6e)) (q (w 0xf8c32a85888b33 0x22ec1cd83b9152a 0x1e744b68599117a 0x134c3dd87bf13aa) (w 0x2332305c573099e 0x15cc3e088a70d22 0x35c32a878a8c1f 0x1f8c1f183e5152a))) (q (q (w 0xee4257860f0f36 0x22f445d88850736 0x25c21440d78ae6 0x1c041de8689127a) (w 0x2bc39082f1058e 0x237447088870a4e 0x1bc4ca82f91062 0xd143b7879b0fc6)) (q (w 0x73429185730c0e 0xd9c30580d70546 0x135c26986b707e2 0x2c36c84c5099e) (w 0xa8c3e081ab0602 0xd9c2b9860b01ae 0x1adc1f881ab0602 0x131426b84d3099e))))) (q (q (q (q (w 0x27041f4891c812f 0x90a06bc8f30f5e 0x222c1cd80d70ede 0x135c04b88e311e6) (w 0x25e0d584cf09a6 0x35e50385230399 0xa8c0688a390079 0xf7438588cd0772)) (q (w 0x1bc4ca81490e3a 0x15cc1dc84af04ca 0x22ea01ecb51039a 0x182401e88870fa2) (w 0x1f8c0e68523140e 0xfc43b7879b0f76 0xf634486530d6e 0xa8c2cc80d710ed))) (q (q (w 0xf42b986b707e2 0x6ac18080970b82 0x131426784d709a6 0x205201ec689119a) (w 0x1f8c3e7406f8646 0x2abc4ea8a34812f 0x133c2698c89012e 0x150436c8191098a)) (q (w 0xf41b4836b08ce 0x241a01ec6890c0e 0x25e262803d0d22 0x15cc1cd89af0bad) (w 0x25c45580d1813a 0x237c47788891202 0xfc426984d7007a 0xc0435b84c5099e)))) (q (q (q (w 0xc8c2d5403d8356 0x18143b78b2d0ec6 0x1adc1f880af12ca 0x224a04bc8a7068a) (w 0x241a06bc4d70d12 0x20ec4494191898a 0xb8404b41cd819e 0x1a74619819101ae)) (q (w 0x133c262868918b2 0x6ac180860709ae 0x119a04bc03d11ee 0xda41b5854113c6) (w 0xf430386d9012e 0x33c065403d8d1a 0x23dc4868a67092a 0x1b6436540978016))) (q (q (w 0x319c2d6809681af 0x35c34486d90d92 0x30fc483409798b2 0x226a04bc0970d12) (w 0x226444b889f1542 0x16b42d985b514ce 0x1a2436586c918ce 0x23dc36c800b0d16)) (q (w 0x28f45504097812e 0x22f445d88c1118e 0x319c0bc85ad0b66 0x1a2c36586c90a82) (w 0x35e47b86d90016 0x33442bf826308cd 0x25e04b80d682f3 0xc0404b829d18b1)))))) (q (q (q (q (q (w 0xd942a04097864a 0x36a06bc6cb0d92 0x9f44c14097812e 0x6ae36c86cc8323) (w 0x69a121c8f701b5 0x241c49281cd0916 0x3164344868d1866 0x30fc34583f10db2)) (q (w 0x3164180829d0d6e 0x18bc321846706d6 0x9f41a2824301b6 0x36a0d3c0970356) (w 0x36a0d3c1a7064a 0x25c0d385410c8a 0x6ae03485f8834f 0x190c2d4854108ce))) (q (q (w 0x1b6406d862f0c8a 0xf60d38097007a 0xf1204bc0350601 0x1b540aa40db8a82) (w 0x69e345803482ab 0x279a0e6c5b713c9 0x287a121c54514e2 0xe642c642638b6e)) (q (w 0xb1e31385de84cb 0x2472170c39b1055 0x2b40a642f98fea 0x53606384bc815b) (w 0xc961cb899108bd 0x23430886891249 0xd9601e8912811b 0x23434489330d12)))) (q (q (q (w 0xd9e2368aa2811b 0x116551804503f9 0xe2c02a868b0755 0x134c02184610802) (w 0x15624486df0b72 0x4ce0b28133070d 0x7f602b844b148d 0x32f42dd860d0265)) (q (w 0xc0c2aa80670ea2 0xdf411441338a46 0x2442338ab11a6e 0x2e4409983c70a7e) (w 0x14c0988a470362 0x5c649813b0a3e 0xbdc17d8689007a 0x11b407080e30d16))) (q (q (w 0x15c40fe88b10ade 0x1aa402a8b8f01ce 0x16e436f848909a6 0x14c5c88a4681c7) (w 0x119c31385390a3e 0x7f407181af197a 0x39c2b8856f08da 0x122434488b1171e)) (q (w 0x134c2dc86df0d52 0x32f2029c68b00aa 0x15bc099806b043e 0x4ec07080e7097a) (w 0x541c5801708c2 0x1224344803d1672 0x1aa402a82f705f6 0x1a2c26985b90dbe))))) (q (q (q (q (w 0x3084230401580a6 0x1aa400a808901ce 0x15426985b90dbe 0x291a00ac0530d16) (w 0x14c00a80570892 0x562dc86df0912 0x119a01ec35908cd 0xc5c029c36106be)) (q (w 0x2262d68a9080ab 0xfe2070c8530601 0x1f4404b40e38316 0x20842348771121a) (w 0x233448386bb015e 0x1aea04bc8930136 0x111a071c6b901c6 0xb640ee8467098e))) (q (q (w 0xbcc5f240e78186 0x4ce03e80168263 0x4ee43188411275 0x2420c5c4370bbd) (w 0x135401041af818e 0x6b2075c0eb01de 0xcfa077c4d1098e 0x2b7448341ad8986)) (q (w 0x32465f41b1921a 0x21f4344888083fb 0x8a629d84aa843f 0xb6217dc1a30b19) (w 0x162098c2d10262 0x18d406d430380c2 0x36e36d84db1572 0x13b219fc1710ae1)))) (q (q (q (w 0x1121b5c0af06a2 0x18e41b285a306ce 0x90433a40458b6a 0x2ba41a085df08e6) (w 0x5c41f386e3107a 0x2ec23c80f102da 0x1a2402285a5039e 0x1454245868b0d1a)) (q (w 0x13642da809502ba 0x5da05dc04105fa 0x2ec31380f18b42 0x16d402083c9079a) (w 0xfb437140bb85fa 0x1a2426580c10d52 0x38c01a864e8183 0x7bc07b89b081c7))) (q (q (w 0xd40b289130396 0x207c3de877b0362 0x3041d480e31042 0x1834313863b08ce) (w 0x1a243458c59031a 0x30465d40e3875e 0xa6c16e8b0c8183 0x57648688cd120e)) (q (w 0xca437782831825 0x16fc0a1811914e6 0x241c461832305ba 0x219c46688fb11d6) (w 0x5944c2821f108a 0x31640ae80350602 0x3040a1c6890d16 0x306344818d1256)))))))) (q (q (q (q (q (q (q (w 0x73c060831515b1 0x2ec07185a50366 0x11404a85b505fa 0xfb448940bb80fa) (w 0x2a440e78689018a 0x30604a84670b6a 0x73c221869b052d 0x13141f680c502a2)) (q (w 0xfc0608ad90a7e 0xf541eb802308ce 0x8e05d80950b6a 0x224c47d806f120d) (w 0x1be1808165119a 0x6cc03781a702b9 0x63404b860d0b4a 0x25604d81d280df))) (q (q (w 0x16d405d802300dd 0x114345807d18b2 0x157460740238d12 0xffc62086e30ac6) (w 0x57426c848b0082 0x31640c6806f0286 0x1a243458b011256 0x169c0d9807d008a)) (q (w 0x18ec01985b50046 0x1a242da80230b46 0xce27889068047 0x242a022cc931021) (w 0x1540ac406f8d12 0x16204bc06700d2 0x8940878105082e 0x9f42ed40bb845a)))) (q (q (q (w 0x7fa060ccf906e6 0x16d433440c58a76 0x218c344886681c7 0x57646988d68287) (w 0x59633d86c50529 0x23ec06784110b19 0x5de18a801482db 0x69e0a1821f1445)) (q (w 0x1c420e5c21f0e1d 0x87c38941cf843e 0x14610f805083df 0x17e0a1821f00bd) (w 0x8b60a1821f0e29 0x9060a1821f0df1 0xa5e10f81430e31 0xbf60a1821f0e39))) (q (q (w 0xd9e0a1821f1271 0x1bc21bec1430dd1 0x50c37643878286 0xea60a186f28717) (w 0x1c9a1d5c1430de9 0x1bba1dcc143043e 0x50c3fb43bd8286 0xf1e10f8b8c878b)) (q (w 0xb1610f81430589 0x2eb2198c21f0661 0x2e721e6c143043e 0x87c42f43dd8286) (w 0x50c29843e38286 0x50c0d243e5843e 0x87c28241a5843e 0x50c10f8b6e87cf))))) (q (q (q (q (w 0xfc610f88e687d3 0x17d20cdc21f0335 0x50c09143f9843e 0x87c0a181fa8247) (w 0x1c60a1807083f7 0x6d610f81430369 0x4ae10f81430255 0xffe0a1821f1299)) (q (w 0x7960a1821f03c9 0xf660a1821f07b1 0xf4610f814307a1 0xdd211dc21f0475) (w 0x9ba1bac143043e 0x87c0be426f843e 0x50c10f838282fb 0x87c0a185e08707))) (q (q (w 0x10a610f843c8803 0x42e0a1821f0215 0x72a09dc21f0275 0xdf40e54143852e) (w 0x10f60ae8704843f 0xb5416981b313b9 0x23403289228887 0x165422b867080cb)) (q (w 0x208440f8a6f0fda 0x15ec309845b0d72 0xda61b484a68893 0x1002048c2cd0121) (w 0x1ad2166c2150426 0x1d1c0e2444b8c02 0x624134445b85fa 0x325435d4185830a)))) (q (q (q (w 0x9a630b83668313 0x11862d686270cf1 0x82a037c06f1219 0x71a104c209048e) (w 0x27c10f41c78756 0x1d541b342478132 0x6b60d6801688d3 0x1eaa236c4ad1255)) (q (w 0x484028c3df00a2 0x8b6116873888e7 0x1ba23cc3cd0395 0x247400b857312ba) (w 0x1282245c68b11f6 0x1bc0e9848f1736 0xd9404d89330822 0xa6c04e82ad05ca))) (q (q (w 0x1a2c47d88cd1126 0x16011800485cb 0x23ec28488a305ca 0x233444988eb0d16) (w 0x18640db8a4085cb 0xb961728c58836f 0x1bc449836b1265 0xa6c245436b86ca)) (q (w 0x1dd434588fb013a 0x1044466889305ca 0xdda172c68b11f6 0x23ec20881e30d1a) (w 0xecc12343778d16 0x24ac0d0819913da 0x14043ea831514fe 0x41c38287e31226)))))) (q (q (q (q (q (w 0x211414d848b0f82 0x15cc499841111d6 0x5c037848f123a 0x1dd434588fb06ca) (w 0xb9446683771146 0x5ae116816a862b 0x24343ef803501c1 0x23ec340848f0b1a)) (q (w 0x222070c19f0d16 0x21ac617892b0366 0x1d8406787891292 0xc8c4078a6d16ea) (w 0x24cc34588fb0822 0xb7c14d88eb06ca 0xc544668301033e 0xa04230408998b2))) (q (q (w 0x2c1c06781e70bce 0x1dcc4ea87c10e9e 0xd944998ba30ede 0x79e0cf82df0536) (w 0x8b60678b5902d9 0x16b454881b303cd 0x2aa40e741e78dbe 0xcbc4da836713aa)) (q (w 0xcc2958529065a 0xa240da81b703da 0x244c11681e71256 0x22401a806f0136) (w 0xa6c16f819f01c2 0x23ec208884518b2 0xd9449988cd0d16 0x2d4c2364089862a)))) (q (q (q (w 0x1bc24787050faa 0xa6c4928007019e 0x38c34688b50046 0xb9418a80891146) (w 0x233434588fb11d6 0x22626b8912800f 0xdac48340cf800e 0x1a2c00b8913098a)) (q (w 0x3860678007119a 0xd94499809b09d9 0x224c4668907015e 0x2bc002890c815f) (w 0x33c003868b098a 0x1dd2057c91301c2 0x2bc45188eb0a12 0x1a2c47d8893119a))) (q (q (w 0xb1a003c0070112 0x2c1c107892b0bce 0x1e244b3830910d6 0x203c5ba87670efa) (w 0x24cc68482e70646 0xa7400b88fb0822 0x318401a8301116a 0x1c09988a30d1a)) (q (w 0x8b2044c3650d16 0x2d8444940af9186 0x1f7c3b580af00e6 0x228c630808902da) (w 0x1a3445a829d0266 0x23ec00b80350602 0x1282044c0070d16 0x1ee438089a90126))))) (q (q (q (q (w 0x80c1a28bdc8127 0xde2057c2f505a2 0x1d7c0b383550516 0xecc312838b03ca) (w 0x6cc4f389e90b2e 0x68415882af015e 0x15cc14f82a10326 0x1f448e848b14fe)) (q (w 0x1edc4c589670e06 0x27425087ad0f66 0x1a3445a85eb05d6 0x24cc4228893007e) (w 0x123c003841111d6 0x23ec1b2808900de 0x1b603680af8d16 0x135c067c111120d))) (q (q (w 0x1b417c89130966 0x24cc03e891d0ae6 0x1bc475868b11f6 0x2bc17b83650112) (w 0x12cc067406d800e 0x24cc48e82f90ae6 0x135c00382f711f6 0x23ac044806f1226)) (q (w 0x33e05783650d16 0x123c3ea80930fb9 0x91c17389ac8127 0x16341ca819d0af2) (w 0x1cc48380931552 0x24ac48984d7019e 0x123c2088933108a 0x23ec1b2808900de)))) (q (q (q (w 0x1c05782f70d16 0x1ce47588a30042 0x24c35485ad14fd 0x104449984d70dbe) (w 0xbdc1b2808900de 0x1a2c47d8007015e 0x226483891311d6 0x2afc16a851518c9)) (q (w 0x132c0618a4b126a 0x8463080730112 0x1c05782f700da 0x99c1b34007916a) (w 0x1a34003406d87e6 0x24cc3fa8442800f 0xe642bb83a480e7 0x24741e1807d0d1a))) (q (q (w 0xf8447d82f700e6 0x1f641b2868b000e 0x36406a837e80e7 0x1c7c0c283ff0942) (w 0xd9c1ee861906a6 0x1ec419280ab07d2 0xafc1bd40898396 0x1e0c38f80870662)) (q (w 0x2cc05a83dd07d2 0x224c03988cd0136 0x23ec42281cb0112 0xcc34588c31256) (w 0x6c441387031046 0x20843de89a90152 0x241c1b2806f1266 0x47427240738f26))))))) (q (q (q (w 0x20843d88503093e 0x2972044c81f0f1e 0x90a049c39d0a02 0x24cc42287f502fa) (w 0x15dc2c440af9256 0x2bc1e180cf8732 0xf843c980730be6 0x20043ec892b000e)) (q (w 0x2243de81b11046 0x24c46189330066 0xd9403788210f62 0x1ce34588fb120e) (w 0x1f6434580cf11f5 0x30041ef865a819f 0x33c1e187910f4e 0xa1c057891d0b66))) (q (w 0x211403981cf0be6 0x1f64495800707c2 0x6c41d788231002 0x24cc01980890f7a) (w 0x20843d880931186 0x23ec483836500de 0x738d16 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,30830375736082308503060484),(2,1121523315506839721),(3,16913473736),(4,11363577186163293044765),(5,2089179),(6,136353670561861),(7,1643068319514160961698552676130850),(8,981874339568910491),(9,981891931754954907),(10,1121528813467541672),(11,136904634491092),(16,13423149193),(17,136904970133673),(18,72542338389438828110987400),(19,76775645045663053291045066),(20,145140366901257),(21,1297054836503805975),(22,8539208914063286591853024137355333),(23,127558852665547),(24,16107577515),(25,1135026967227129951),(26,136903896236219),(27,8633950029289935356063),(29,1058472919582498986),(30,927844889881985178),(31,13423018121),(33,11275534473),(34,76171182144862937153110215),(35,1914091971288031279),(40,24483625881584896529629188),(41,113262516986039),(42,927844889882189994),(44,13691617436),(47,222656339492894),(48,873801142919995547),(49,572007186294161470),(50,131957099847791),(54,14463967798671241338958),(55,1785946),(56,534977052211652088029986547080335158640644),(57,115763945508642156334202958),(58,1878047777616207907),(59,9187406393047214530718),(60,88521290514584),(61,5050891984594594748645059640877106),(62,136904701305001),(63,13020446739),(66,1270064574820999191),(67,4685914399168258302005),(68,14130629348859973353501),(69,8781713157804248031390),(70,136905305702511),(71,633902378470248627224138178743),(72,58639728370867339409965204),(74,5152356027001677449665177336348799),(75,1144017671995867295),(77,139654889652287),(80,10182836931263069331474),(81,8301940156211544694937),(82,126457461932231),(83,954862087519273109),(86,1072084487135599528868707557401),(91,10256632915856673923090),(92,10256777031044749778962),(93,8670884048183659585691),(94,614076899398386931573699428514),(96,5152313940969350606445128260706462),(98,1013428127551381657),(99,968380584794800279),(101,3984938117768413618217),(102,3615931166605556752425),(104,31132976170904537451110425),(107,1153061708313141435),(109,140203907621051),(115,69823768085965186472009881),(117,68008866511834724789567636),(119,1117016417209884755),(120,4868370110341400174780225030529160),(122,1080992568865448047),(129,38387195211919061015928894),(131,3800443657084633423922),(132,13355929156956256428111),(133,484616590729698311493694998928920223563780),(135,873801142920011931),(136,8302007728898659770521),(138,986394983572717723),(139,963883583579685063),(140,215427258796989490610053750803),(143,102770500975310554949681181),(144,1441185969377509405),(145,61151384105179070044943191091162890268),(146,1630372891680661578),(148,213),(149,841824919413230137012828405778),(150,9445818463006825767088),(152,7896062248093545185435),(155,77379554490087314971410584),(157,74956278805445373977673746),(158,77380661434357071700828346),(160,33249260510082084415021106),(161,23576857594774246886965252),(163,7018411948854286449054533474811925),(166,7969961822627082723490),(167,10805797016),(170,1148557008704381115),(172,9371792768990950310058),(173,1013428127551529110),(174,136351925583923),(178,633898146676459625115962146984),(180,1085498367852109997),(181,2877899259225504448536),(186,855787295844196525),(187,1121528813467541657),(188,9445881522748464570551),(189,29621818896379103754469401),(190,7464808181607999058473310184767492),(196,572017632728301606),(197,1085497268340342942),(198,17047691390),(200,131405465510039),(202,1080933733517140009),(203,54406347864620273301405737),(205,528167416438781947352555924246856848310276),(209,10773132750418941878306),(210,107598382906339412232339474),(211,7017978670445036409790575547867140),(213,633897843965326329546087587999),(214,9187491979034468450505),(215,7932973750639003910292),(216,12618707973384560435270),(218,2576145822525533716545153916018692),(220,1612358492499599401),(221,12618253041643951898694),(223,1612350795918204963),(226,10846928735012546469922),(227,252559716987521837669936152580),(228,10847144912193109418018),(229,1747438439814627332),(230,1071983718397567145),(231,1769956437951479812),(233,5111707026662702961258575468421182),(235,13356577748428912443466),(236,572019282264277054),(237,14094456525174022258791),(239,15385080012813586194474),(240,69823768117495332001464478),(242,255037713608641146354984435716),(244,6004321182253668927820097734909960),(247,1783467236833591300),(253,53171411936819234062960055222343532568),(254,8818602140153620652183),(255,1013431976378949785),(260,8560118007651766681736),(269,1342130966160039973),(271,22972025741072761161400324),(273,9445872506202152861883),(275,1044962122244219081),(276,1013428677844263113),(279,136351657132089),(280,5030634329559787679654067295273124),(281,15532541349020674965529),(283,1342104578082299938),(284,12765570287955625025562),(285,1747458785141817348),(288,224855362748446),(290,1523770),(291,210472778704296257388619669508),(293,8781690621113876734121),(295,633902378470253129171545276585),(296,846779545894019226),(299,1153061706232447158),(301,1720444884227596335),(304,3948026617973076181042),(305,69822882502625414641688712),(306,1603335349118459940),(308,14462819373070820950046),(309,12618036868861838139465),(311,1769956439092584452),(312,1153061707843379390),(316,574472188275695565923736166553),(319,138552223965364),(322,1333096279047479334),(325,11216124826914795126824),(326,9445881522748665897143),(330,97318457409704),(331,213860246470686),(332,136352864313413),(338,1396185707164540963),(339,1878054926387961875),(346,1148557008972816567),(354,117579473290159948114051094),(357,1612350795918270511),(358,264946674236744958718098243588),(359,1657386792662163501),(363,65591236305604590248927385),(368,1603340848153141321),(373,3136315827835799674905),(374,855784546662473897),(375,968374537346662553),(376,3615953696699328118806),(380,1144052859925217391),(381,881501563171890735469918748706),(382,217708537167902),(383,11363577186163292930067),(385,7527145383217088184475),(393,1860040527677186101),(397,13208985781440727531558),(402,572004986935042073),(404,4685981949314378358857),(405,11363577187812761837597),(409,1139515171880214698),(413,139101912670389),(414,112712626946228),(415,77379554481080115716677785),(416,14228742341),(417,1153061707440644271),(420,1414162722144378906),(427,115457101728133599696740407),(428,103366643802266),(429,210015244656687),(434,17114824953),(435,215509513912350),(436,140201558532279),(439,572019282264178729),(440,1040435979809480854),(442,2256101356080684308355045538839687533285532501705515745284),(446,1751936541212688388),(449,2576101250941131395784070798860322),(451,1787965338231652356),(452,126034132625999394608021571),(453,1769950939722170372),(454,15532464787827211018281),(459,210015244443679),(463,121510263587013),(464,77380144844453266469634219),(465,136349642858551),(467,77379554490089513995018393),(468,1805979736741134340),(469,1823994135250616324),(470,911225422852347127172663181384),(474,1391659019605188628),(476,421968579764885573702909716409178833223698),(478,216060678782980),(480,12027664488512367419458),(481,12027736546106405347394),(482,1751946989861617668),(483,255041944849009797557095907332),(485,1607835650345312324),(486,1751970081485447198),(488,6247170344760028166065747717668868),(492,126034317106939383767007236),(493,1720444884227907663),(495,1513254010252525640),(497,225328059175747842285173432324),(498,3505286745255513014302),(499,3431499763460834820100),(500,34155032438489284604035076),(501,463915845555757097),(502,1121520016703086742),(503,3615976216347537866802),(504,6287861445035046257876057496920068),(505,210015244476447),(506,633898146454499650953439420466),(507,11438098344863561375785),(508,33853944816841030470172676),(511,25692219515670119061798916),(512,264946674236686412472698241028),(517,633898146602654643769402818728),(518,8781708644858772078762),(525,1085496715564769455),(526,932356736383549611),(529,1058472920455176358),(532,960749069052707266935260413956),(533,12765570287405265166362),(535,13208440770560141156425),(536,1044962119492493478),(539,132507192090782),(540,14094924830806597451855),(541,136904701567177),(542,15238127599858473517138),(543,129758144356522),(544,8523409194030191943830),(546,1139541563380555949),(547,1013428677844066463),(548,4685981960860928368719),(549,9445872508950931939516),(554,1657386792527847503),(556,77380144848943669944098985),(557,23576045938032805247467550),(558,1540292101295194191),(559,12618144951404268347417),(561,1085497268340482223),(563,13825851550),(564,164382223220766),(569,53170762899716149077159023557770313732),(572,314470321617926425320769159172),(573,8523364145387923792055),(575,77380144857966264375173321),(578,77380587593332631518388400),(585,139651869827254),(587,1540282755446284355),(589,38387342839913744695730217),(594,1062978717293699247),(600,5192925804921273150664215358734510),(601,314470019238996674107950145609),(603,8892402627246200119465),(614,123710025162926),(622,42540326499454122751438858546780045464),(630,572007186294095894),(631,1873567271357210711),(633,68010010345082981123899542),(638,102762716471829448997773332),(643,132507192058014),(646,77380144857965714686615757),(647,8560329705424709935299),(648,1724932538856071221),(649,1058449279075770522),(651,11474127041817504694308),(656,11363577185613537116185),(667,140201558532283),(672,140202833862830),(673,2974043),(675,29621708125842119395303462),(676,29621818896379103888711705),(677,1324112719359836199),(678,100616455331999),(679,1040449724912836771),(680,77380144848953015792959657),(681,7010586999661312336025),(687,122608902586519),(690,38387564232380473401860137),(692,77379554481075717200412825),(702,1612349146651091011),(704,1896074272699867186),(717,1144045712696983711),(735,3615931166055868063782),(746,7343049350197241128486661276581930),(747,1927594522087743541),(754,140203773485214),(765,1153061708313141463),(766,139104127639708),(804,195720250826797),(817,72846599242925462586622112),(824,13355951675504417628234),(825,1135035764393893999),(835,237501088940082),(841,7010587002960048496790),(842,1030031402612367521627840618546),(854,1080995317913796767),(866,9445818463005819003055),(882,15533275520425351880754),(885,3984938119419493122068),(891,1396185707164639270),(893,229255422951460),(895,1914083723407073316),(896,3514709),(897,3547457),(898,227055728476210),(902,3318025),(907,233103042428978),(911,231453774987314),(912,235302065684530),(913,11363577188362316300313),(914,3252501),(918,3186971),(919,3219739),(921,15495544278082228994074),(922,3514711),(926,3219749),(929,3186983),(931,3252519),(934,3449129),(937,3186987),(940,3285291),(942,3514715),(945,3416373),(946,3449141),(949,3547445),(950,38387010726461174886883353),(952,3449143),(955,3547447),(956,3383611),(957,3416379),(959,3547451),(965,3984938119419493163028),(966,3383643),(967,3416411),(970,3252551),(974,3481929),(976,3219787),(983,3416405),(984,3449173),(986,210474592166844187422956601364),(990,3449175),(992,229254751731762),(1003,1044962120432017571),(1004,3449189),(1005,8523364145387386757278),(1013,3383659),(1014,3416427),(1016,3481963),(1024,3481969),(1025,911225422852347127722418962480),(1029,139654621216831),(1031,169328750534697),(1034,26297272802366881110859801),(1044,14094370921041806483550),(1045,195720318378052),(1047,13355938164705535516714),(1049,210015244501051),(1052,1085498367583789254),(1055,8892402629444485013660),(1062,140203504656559),(1064,1531273906789957709),(1067,441397847418904617),(1068,210563054059570),(1069,1878054926186668085),(1072,242661032893111665791353634836),(1080,1071983718196240559),(1084,486442641329258546),(1085,572017629775437850),(1089,1396163716932083743),(1116,9445881507353757933721),(1159,77380144799411771899830473),(1162,1013429226660176027),(1163,1603343596663513133),(1179,12544200348022960726045),(1184,1040455223880638665),(1185,1720444884026351671),(1188,3383607),(1194,1153061707239088287),(1195,196819964190758),(1196,1139541013624758459),(1200,3800452668132514504777),(1201,93695551328666912121307177),(1204,3984938122718229372978),(1206,3481959),(1207,2941239),(1211,3468402264857574424596),(1212,1630363545428901930),(1215,1630365194897940522),(1219,195720318345252),(1220,1603335349118509092),(1221,3383655),(1223,1657386792661942313),(1225,1544804498559189054),(1227,229254751617060),(1228,11400367093718708535338),(1229,195719982514212),(1231,11806425144722022850592),(1232,3383679),(1234,463908148974362665),(1235,4685981958111276711986),(1236,1540300897656692758),(1238,25692699261632521009700884),(1243,33249260510082084213694514),(1244,170978017976361),(1245,1040432681274646678),(1248,12544177830023884349465),(1253,210015244378174),(1254,13208440770560141221967),(1257,139104396091548),(1258,3416421),(1260,1013431976379097238),(1263,113262516822174),(1267,1612358493171146790),(1269,196819964190790),(1270,1612358493171146822),(1273,128107333345477),(1276,5),(1278,196271349284926),(1282,210015244501047),(1288,77380144848956314797605033),(1289,8781695141206379839646),(1290,103915929796773),(1293,495455339551440964),(1296,486442639785631785),(1298,1607835650211070020),(1299,3984960641266122113097),(1303,968387181864665239),(1304,1720444884026581023),(1305,1040435979809530006),(1307,1396149973036736534),(1309,96725429042773705840017453),(1311,74962256307222364193259588),(1312,38387453335714659312222246),(1313,842274297670394025),(1314,195720251088973),(1315,77380144848956864553386152),(1317,968378385838825625),(1318,1396148323836420118),(1319,1612358492768493638),(1322,1071983718196240547),(1324,1720444884228071518),(1325,11437553330685045260313),(1326,1531274456680013892),(1327,1657386792662171689),(1332,1414164371814653978),(1333,1612349146650828835),(1335,3449191),(1339,93090424309049696622772249),(1341,1616842849465811012),(1342,11437553313642615029782),(1344,1603340847884443689),(1345,1387141674270367780),(1347,1040435979876753583),(1348,1724940787072729168),(1354,1612349146651091017),(1355,210015244632123),(1358,102761830983068566870712357),(1359,1153061708111864030),(1360,3984978655114875707442),(1363,11363464597822077575204),(1364,13134590733973505613865),(1367,15705358435),(1368,633902075796035822704527851678),(1370,3615976216347537907748),(1371,29622077164319030540410921),(1374,139103322218668),(1375,999917878961954969),(1376,1040435979876753577),(1377,8560262138234951237713),(1378,7969898771128894758983),(1379,855787295844081821),(1380,1058450378654703779),(1384,14093884491596093153335),(1385,11363577188362450542617),(1390,1540300897656692806),(1391,11437481256048577101871),(1394,1067481766225600674),(1403,9445818463007429746864),(1409,224),(1412,12101424440460393652249),(1416,12617982821817884336153),(1419,11585406543835483824178),(1421,16644915299),(1422,1720444883556851791),(1425,106663500800151),(1426,102266125508775),(1428,1071983719337238694),(1434,1117021365884412015),(1435,1540282755445858323),(1439,12101392913613734617113),(1440,1053954476615459010),(1445,1540282755446382662),(1446,1878059875398467634),(1447,1720444884228071486),(1449,1603343596932210761),(1453,572019282264440900),(1457,117661368910023),(1458,264944860774233071227494613033),(1460,100065961246871),(1461,229253677752355),(1462,231452701007907),(1465,77379554481080115716653208),(1470,104466155413658),(1476,215427259018350419494434127897),(1477,29621708112329671178600470),(1481,55617339931267281554931848),(1482,132506654728361),(1483,1153061708111863998),(1484,10920981429183024775204),(1489,11437553313642615029798),(1490,1062978720179380399),(1496,1144045709810909342),(1497,14647174186978827886626),(1502,1153061708313141455),(1503,1441184869865873447),(1504,11363464596172608692259),(1509,131954214576300),(1511,1013428126947401881),(1514,1720444882751512638),(1520,1387139475112828948),(1521,1085498367583641769),(1526,1387139475112747028),(1527,9445746397716005126177),(1528,1148547113099509926),(1530,1720444884026613847),(1531,13356519129057466269770),(1532,1396149973036736550),(1533,572019281995685929),(1534,14905212431228647825442),(1536,127558852591727),(1538,33249260510085932840034377),(1540,1049443179064270998),(1541,74962256325246107747139769),(1542,32644613074284487991795737),(1546,12618144960200965808201),(1555,1071986469458370723),(1560,1116993324109840424),(1561,1490998),(1562,1004407182790541471),(1573,195720318345284),(1576,102265051635863),(1580,2039860),(1583,4058770141606545367113),(1584,138550546071589),(1588,1873567271357235262),(1589,38387453497865138430525490),(1590,314470019054511214022663528498),(1591,1071984270166646959),(1592,4058770141606411051078),(1595,97318457401512),(1598,11437553315291882373142),(1605,1474612),(1614,968378385771602073),(1618,1607854893543809086),(1620,139101912670395),(1622,1148557008301646014),(1623,1139539911093215405),(1628,103914654646424),(1639,8228216240208503824550),(1640,1148557009174143183),(1645,8781690619464139595927),(1647,9408979020804251197655),(1664,9372063014105919160488),(1675,136351656124469),(1678,103916332343447),(1682,94909827262577441050689562),(1683,9372081028504428642472),(1686,7600900832114974679198),(1690,181)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2184186 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x75c011898f1145 0xefc2298457123a 0x20040d880730c2e 0x207c41187bd0fda) (w 0x24ac1b289331042 0x43c18c4023920e 0xf240228a1304fe 0x16cc3468c0118de)) (q (w 0xbe404683451052 0x1af446688d90c1a 0x1c502883317ea 0x8c1b2806f1266) (w 0xd944998033120e 0x1a2c00280168047 0x143468d26800b 0x1a2c011803506ca))) (q (q (w 0xa243d388028047 0x1ae4295829714be 0x1ff440f84390372 0xf62019c5730fc6) (w 0x245c5548399048e 0xcc4ea8b6b1336 0x24cc422891d05f2 0x6b4037848f07c2)) (q (w 0x24ac45188fb0046 0xd9434688b518c2 0x1c21d868b000e 0x21640ed40358046) (w 0x1ec48e40458ae6 0x26c14d82dd008a 0x1bc2478933119a 0x1a2c47d8365035a)))) (q (q (q (w 0x1c011868d116a 0xfcc5f6845a808b 0x1d8421c89e706b6 0x1f0438287e3103e) (w 0x8a403b40738ae6 0xba4039829d11b2 0x4442238893013a 0xaf403e82f5123a)) (q (w 0x78c34688b5008a 0x6b4037848f006a 0xd9434588fb1266 0x1c01184c91256) (w 0x106c33940239226 0x148c2338ab118d6 0x2a40ad84bb07da 0xc8c3b788d9146e))) (q (q (w 0xa6c2a481d30f82 0x5417a88cd0136 0x123c48e85731266 0x23ec1b2801700de) (w 0x5dc44984890d16 0x1a3426985b90d52 0x8c00386df18b2 0x1404a40179226)) (q (w 0x5dc00a843b00fa 0x8c00b868d1226 0xd94499868b000e 0x1e1c38756800b) (w 0x87a00ac48f1819 0x5e20484050426 0x1c142e885d30552 0x49447a40238fd6))))) (q (q (q (q (w 0x1c7c3f6848f09c2 0x2a5c43d8821103e 0x4740804035853a 0x1e3411c40458106) (w 0xa6c1a8869480ef 0x1c042c184a280f7 0xae43b087690e0a 0x5c405f80f280fb)) (q (w 0x177c63b867a8107 0x15e02b840a811b 0x138a017c02f022d 0x532049c4050a02) (w 0xf3c2d787d70a1e 0x6400e81ea812b 0x7626180948033 0xb0204ac12b0575))) (q (q (w 0x2d3204dc1c3069a 0xfda057c8f9091e 0x245c12340cf9372 0xe741cc89d507b2) (w 0xe4c01c8ac481ab 0x16340f589ed0cba 0x1f643a68a6f1002 0x15cc30988211046)) (q (w 0x1b3432285408073 0x1b5415a80d7011e 0x3665d982fc811f 0x7fa070c34f06cd) (w 0x336c27940e3899a 0x107418140f394aa 0x89405d84670826 0xd145a740bb8456)))) (q (q (q (w 0x44624c87c08203 0x45e24484c3026d 0x293208ec2a1070d 0x43c3ed412b8152) (w 0xb641b880e50122 0x13041ea847b1496 0x1752048c0c3157e 0x60e281830002)) (q (w 0x3961e382a10221 0x152087c29304a5 0x178c2ef815908d6 0x101410f4111894a) (w 0x63449841338812 0x100c1c9844c829b 0x3f438f873282db 0x9742004171853a))) (q (q (w 0x616234821882ef 0x120c6c0fd0619 0xfcc0b540058d12 0x2084090837f1396) (w 0xb342e8416b8f12 0x2c037419d8ba6 0x6c61518b8a835b 0x2ee2ef80bb0bb9)) (q (w 0xc6a0dbc005125d 0x2ef20e9c00514de 0x232a0ebc6290db6 0x72a0edc0050746) (w 0x4f40db41e781f6 0x4f636d81d70a6e 0x2fc401d838f0819 0x5842a089df04ea)))))) (q (q (q (q (q (w 0x1b2a005c00b153e 0x2444314813d0db6 0xbc2d1403b800a 0x4f600285c4805f) (w 0x171a0ebc0050b85 0x1448d41ed800a 0x87e00288908407 0x2412116c00511f1)) (q (w 0x144744243800a 0x9d6002892884cf 0x228213fc0051245 0x141824281800a) (w 0xa8e0028c0a850f 0x3402157c0051861 0x1405e42b1800a 0xae60028d24817b))) (q (q (w 0x345a15dc005147d 0x1440542bf800a 0xb3600286e4858f 0x3214cc0050531) (w 0x1418d400d800a 0x8c6002823085bb 0x2c6a16fc00509b9 0x1407742e5800a)) (q (w 0x4ee002813a81df 0x10f20aec00502b9 0x1411742f5800a 0x2be00280ae845f) (w 0x2cd2067c005019d 0xbcc16a4005800a 0x13340e882f78186 0x2f2c56042f983fe)))) (q (q (q (w 0x8260ea82630412 0x1ba131c4f900dd 0x16dc104430189ea 0x30c4dd42098082) (w 0xc161d58bfc8607 0xa3218ac1531971 0x1b540bc428d8da6 0x8a6261822882f3)) (q (w 0x11fa181c2f30605 0x36c047431b8c62 0x9e626a8278811f 0x6aa198c01f07fd) (w 0x6c12341ab82c2 0x24e24780928037 0x222056c5270159 0x18440cb4089891e))) (q (q (w 0x91e36d824e832f 0x5f200cc0190335 0x10d408540498092 0x5f620c806e8217) (w 0x1ba0cdc42100dd 0x142c037424f883e 0xd96299806e869f 0x1ba1b5c53500dd)) (q (w 0x105403743718a72 0x44e089806e86ef 0x1ba086c10d00dd 0x13dc0374115822a) (w 0x1be27d806e86f7 0x42009c4df0025 0x137c2aa401189be 0x23e1b1808e86ff))))) (q (q (q (q (w 0x2b205dcc270175 0xa3412340ad82ce 0x126026804882cf 0x42a00fc01f01a9) (w 0x32a402a404b8096 0xfec241847d004a 0xdca026c4d50082 0x1ad41bd82d30622)) (q (w 0x12042b6817313a6 0x197206ac34f08ce 0x2182085c6590866 0x12542a34173853a) (w 0x90c619824505ca 0x30cc1718280848f 0xe2c0df824085c7 0x6fe1e087930f2e))) (q (q (w 0x2e5a120c2970475 0x18e436a8cd10016 0x9c636a82708017 0xc4613f85e904e9) (w 0x1f0411c82a907c5 0x102427143638f1e 0xf321b1c78f06c6 0xd9a0c6c5cd031a)) (q (w 0x3ec0a1437381fa 0x18842e584e701fa 0x9bc1b943878c3e 0xa02187c309061e) (w 0x322c15f82e717c6 0xe560ae8c6c86e7 0x72c2c383c50941 0xba40048a7717da)))) (q (q (q (w 0xa1c16843a3813a 0x1de03b87ac874b 0xdea0c2c25f0309 0x3dc1bd425f962e) (w 0x1b0429482968783 0x3ec2e682150396 0xc2e185830901fa 0xc8c61982e50199)) (q (w 0xa04116848f048a 0x4a469a8c8b0793 0x8f42f6830a879b 0x207c3b0877d1506) (w 0xb9442d83130e3e 0x9fc4fc8167029a 0x30cc1a3815d1606 0x91469a8c8b0646))) (q (q (w 0xf34094822d091e 0x16541dd829682cf 0x17342f6801b0396 0x7045418309047a) (w 0x1d8404f877d0386 0x5cc38f85470fc6 0x15ec05782f502e2 0x27e424781670406)) (q (w 0x574094822d04fe 0xc8c1178c33068e 0x59e1228d351916 0x1df40d880850571) (w 0x72c2c084910e5a 0xd1c4fc809f0036 0xbd61228c8b0646 0x90c15c83650781))))))) (q (q (q (q (q (q (w 0x5cc3b0848d0ef2 0x322c122822d056e 0x85c4cc8a828627 0x17bc18982f50332) (w 0x59c1a782e50bda 0x4a41168b0304fe 0x8bc619834702ba 0x91469a8c8b0646)) (q (w 0xc2a0b3c311036e 0x109210bc77d1042 0x13041c780a507ae 0xdec0978c5113b2) (w 0x2d0217ac3650602 0x4cc0a3430b871e 0xde412c828a828f 0xa3c0ac40cd819a))) (q (q (w 0xbfc0a34159847e 0x123c0cf82a500fa 0xa6c00481cb0e5a 0x127203ec5ed0bde) (w 0x6cc3d68231001a 0x1d7403e82810dee 0x1dbc38287610e42 0x8bc247829b0f82)) (q (w 0x27e4619822d1916 0x64c4c48266828f 0x1f414081470aa2 0x1ad427f8abd02b2) (w 0x1b7418389f90bce 0x1d843ea822f029a 0x1dbc390875d0e0a 0x8b4247829b0f82)))) (q (q (q (w 0x36c61986911916 0x2b4c01580cc80fb 0x1d7c03e8321019b 0x28dc00481cf0e6e) (w 0x1dbc3c387610dee 0x17bc14d87c10e0a 0xb1c645822f0bda 0x36c34882e5029a)) (q (w 0x30cc58189f90ca6 0x4a4116848f04fe 0x1f61888167036e 0xa2c1b28bef06f1) (w 0xa9424681bd0486 0x252438287870582 0x66454187610ec6 0x36e14d81ad029a))) (q (q (w 0x1d8416080cd0585 0x1f0438287890ede 0x1d7c06d83c50e3e 0x27e40e581cf0e6e) (w 0x3bc0a740cd8536 0xd9425d837b0ada 0xb0c24680a90486 0x243b089490e0a)) (q (w 0xc846548487019a 0x17b42f786dd0d6a 0xb94188834f0bd2 0x322c117829b036e) (w 0x2c0c2f382c71a6a 0x59c094822d1866 0x1f613f807d035a 0x322a066c519036d))))) (q (q (q (q (w 0x33458140db8d22 0xa041498a10828f 0x12743d9879d167e 0x130410f8561075e) (w 0x8b427f81ff088e 0x59e064801d04ce 0x11d42d88b090501 0x1ecc33d86790f3a)) (q (w 0x119c283849d051e 0x340ff8167043e 0x1b7427f801d04ce 0x8b41a7848f157a) (w 0x9141aa817082cf 0xc84654845b1916 0x4f412981e305da 0x1b1433d867f04ee))) (q (q (w 0x10bc1d784b90ac2 0x1b7415e859512ae 0xa340a6851b069e 0x99c55e828f04aa) (w 0x3453d41bd8406 0x2ad40c98181037a 0x119c08b8267020e 0xd3c24786dd09fe)) (q (w 0x6060ff8203045a 0x19dc33d82930279 0x111c2cd85610986 0x2af436e82e50302) (w 0xa340a68167000a 0x1f458185e7036e 0x2df41224181828e 0x172c63583450696)))) (q (q (q (w 0x1f1c27284e301ee 0x13f41e841bd8e3e 0xe04169801b05b6 0xdc0ab87b10eca) (w 0xa7c11c84670f8e 0x3dc110821d0542 0x1a445be83171916 0x1f44fc8053066a)) (q (w 0xde13f85ef0bda 0x1c9425180ad0141 0x9bc0f7833106ce 0x79a050c48d064e) (w 0x1dfc050830d031a 0xe1c3e387cb0f62 0x1b042e686210c3e 0xa7415582a9103e))) (q (q (w 0xdc122834b06c6 0x17bc0a68525037a 0xa341a78abd0bda 0x9fc4fc81b705ca) (w 0x123427f807d1606 0x51c11681810486 0x2b614681b68143 0x31a20a3c07d1606)) (q (w 0xdc122834b06c6 0x6f42f685ef02af 0x99c2de81b7052a 0x166c33d86770966) (w 0x5341bf800500ce 0x148c4fc85e7028e 0x15ec1168243091a 0x6da0c0c27f0406)))))) (q (q (q (q (q (w 0x13fc0c0818d869e 0x2c0c05085570ab2 0x16bc24b82668303 0x188430f86770276) (w 0x1eec40f86c10c1a 0xd2c15582a906c6 0x17b40de8037048a 0x6dc55e823505ca)) (q (w 0x179c0a6837f027e 0x155c2ac84ff13f2 0x6041168243091a 0x2c0c0508523031a) (w 0x1f458180ad04fe 0x6f42f68156806f 0x183428382030af6 0x2af411a828f0cf6))) (q (q (w 0x14fc247814d036e 0xdc1b2853d099a 0x9fc4fc85e7045a 0x155c2ac852309fe) (w 0x2c0c0668b030142 0x56c0618116806f 0x149413540a180d2 0x91407b831c815b)) (q (w 0x27e43c783630472 0xc5c12240c3891e 0x207c36083450696 0x8fc12485ed0186) (w 0x13fc2f38523025a 0x2af411a86dd006e 0x6dc1a78519045a 0x51c0a680051606)))) (q (q (q (w 0x30e13f82030af6 0x207c3c7809306c5 0x336247834b0d82 0x1e3c27180890265) (w 0x123c11a89f9103e 0x25e42a18238822f 0x4ec0c280f70812 0xd141a983550632)) (q (w 0xa8414f81170d82 0x91465486911916 0x113c4fc81bd019a 0x45e2bd848f046a) (w 0x11bc2608391018d 0x43c33d822108d6 0x2ad414081930526 0x314645821f05d6))) (q (q (w 0x13fc6548691073e 0x146c55e86dd0902 0xd3c28c822d091e 0x34410f410f84ce) (w 0x8b434880c51916 0x43c122848f04ce 0x149412186dd0142 0x14641168005022e)) (q (w 0xd3c27f8abd0a36 0x15ec0618147029a 0xdc0db820304fe 0x2862f38b0300fa) (w 0xa4c1408ab701b5 0xc6c33d82e504ce 0x8b424780a10c62 0x1b7428c834f157a))))) (q (q (q (q (w 0x13fc01b8481036e 0xa5201bcb030bce 0x19ec33b82490b62 0x28603584810c62) (w 0x159c65c80e905ad 0x49c1f340c38ada 0xdcc55b89ad01a3 0x27e41bf86911916)) (q (w 0x43c6678870821f 0x99c2f685ef0186 0x19c36281dd05ca 0x291c14a85af0cd6) (w 0x1f4146827f0502 0x1b7401b86b50142 0x28ca087c5e71606 0x45e2b6815102a6))) (q (q (w 0x45c0b0815f1465 0x1f4087829108ce 0x1b7401b86b50142 0x30d2087c5e71606) (w 0x16742a6856d02c2 0x43c33d867f0a0e 0xdc58186dd00fa 0x156c0b1410f8bce)) (q (w 0xa1c233802101da 0xb6416981dd03aa 0x3ac175821e8043 0x164c15781d50592) (w 0x2d9414040eb9916 0x3b616d8c8b04ce 0x87c04e83b50e45 0xb54076811785e6)))) (q (q (q (w 0x1224133802101d6 0x99a010cc8b053a 0x2f8a075c29d022e 0x322c0758ac10322) (w 0xa041738b6481d7 0x322c14e802101d6 0x4bc09a8139048a 0x99c02c8ca90676)) (q (w 0xc840878489090e 0x1ad4050827f00fa 0x179c01b8b030dba 0x81c179803e8043) (w 0xabc2a885b1040a 0x322c17288570502 0x93419c8249048a 0x1f42c98021066a))) (q (q (w 0x179c58186dd0d6a 0x32a417a4021806e 0x7fc0a7856d090e 0x1234121836506f6) (w 0x1ad403e8021091e 0xdc2f38b030dba 0x119c28388708043 0x84347822c81d7)) (q (w 0x3742b44021836e 0x1a4416c82d1050e 0x9b406ec4890dba 0x1b7424486c50522) (w 0x19ec13d80dc81db 0x122436280ed0aa2 0x269464540dd8dba 0x15c654833b048a)))))))) (q (q (q (q (q (q (q (w 0x1b741018281027a 0x1d9c0c986fe81db 0x87c01f8723040e 0xa741fa8243193a) (w 0x121c13e8ca9048a 0x1b74190867f0cf2 0xc4a01fc1d104ce 0x2741748765042e)) (q (w 0xd2c11689f90e46 0x43e6458245053a 0x87c17b81410485 0x15ec122829d021e) (w 0x90a08bcc8b045a 0xbcc6028b73096a 0x302406182d10a46 0x32a419b8053090e))) (q (q (w 0x15ec645803f022e 0x1ad419085ef0bda 0x8b4033828d029a 0x179c06e82670dba) (w 0x3b4348829103a2 0x9fc09480dd001a 0xdc36e86b50406 0xa340a680050bce)) (q (w 0x8403e8b03036e 0x90c07789b6807f 0x7dc0fc80e30106 0x43c08b829d043e) (w 0x19ec2438ca9048a 0x17bc2f6857b0962 0x534002827f0642 0xa3401f865108ce)))) (q (q (q (w 0x80c1338c8b00fa 0x1b7435a800d01da 0x2c0c01081b7006e 0x7cc5c940678bce) (w 0x5bc09c821f03e2 0x32a402c810f022e 0x30e12483210af6 0xd8410081f505a1)) (q (w 0x30c243833d0cee 0x99c00680ed00ce 0x17bc2f686b50406 0x179c01b86dd04fe) (w 0x1944233814d000a 0x2c0c0db828d007e 0xa52033c02100fa 0x19ec33b82490b7a))) (q (q (w 0x1a3c03340c38912 0x1f414686510186 0x1b7401b86b5007e 0x842f38b03036e) (w 0x99a01fc1b70d22 0x354033c2430966 0x37c07480c509aa 0x1b742b685671972)) (q (w 0x1ac034828d029a 0x30c03340698902 0x1a41b584710a76 0xfc035868f045a) (w 0x1b7435a814d000a 0x2c0c2f381b7051a 0x80c2bd803700fa 0x15aa010c27f0042))))) (q (q (q (q (w 0xde0ff84471972 0x99a01fc11506f5 0xda465640678986 0x2a1c51782d280d3) (w 0x1f61a7830080d7 0x140c07d80770939 0x35629280cc80ef 0x1ba010c0210621)) (q (w 0xdf411d40df821a 0x96c0cc838281d3 0x162c32485d3024a 0x1fc432c8a591286) (w 0x21e43fe881f0faa 0xa6c3e087050e2e 0x185c54483da81db 0x2cc09d40ef88ee))) (q (q (w 0x5f402c40b5816a 0x16c457b410f8bba 0x4a630c8268822f 0x622096c3710601) (w 0x4be1ae86250386 0x45209ac19b0bb9 0x4d60868135107e 0x8b400683cb05c1)) (q (w 0x4e6010827f04ce 0x320a0c24f0601 0x842bd88790d1e 0x8451341478b92) (w 0x8b424784ff0b92 0x54e133834f0a32 0x1f543488a811915 0x123c2e480210e0a)))) (q (q (q (w 0x15ec1a78519045a 0x1b7424484590502 0x55e0a98abd0c06 0x20bc10c8385000d) (w 0x1fac0dc8a4f0ba2 0xa8454087d51316 0xc1c3488c8b053e 0x15ec2e4802113f2)) (q (w 0xa7406d40078c36 0xa040ab8007048a 0x1b740a9848908b2 0x1e55e8603046a) (w 0xc6c33f823f00a9 0x39a0a9c5af0912 0x8b2062c0c500a6 0x55e13382e5156e))) (q (q (w 0x155c0b381310631 0x16c408b867f00a6 0x55c14082af0526 0x8b424784ff02a6) (w 0x32a4101834f0a32 0x2af430186dd0a36 0x4ea08bc6911916 0xb04295818304ba)) (q (w 0x441a284e500fe 0xc7418b80f70026 0x101c204820f012e 0x172401085d10ba6) (w 0x32c14040138d6e 0x56433c407f8b62 0x1dbc009860d00fe 0x1c7c3e087c70fde)))))) (q (q (q (q (q (w 0x45c1178c330536 0x32a434882e51916 0x1b7435b85c90042 0x180c28e851b09fe) (w 0x1464116848f157a 0x4e0038203069e 0x1b7433c82930791 0x4fc0ce40cb8c06)) (q (w 0xcac065860d0a0e 0x27e4156807f045e 0x1fbc61982450042 0xb9438287610e3e) (w 0x8b4247815d0b92 0xd3c28c8abd01b6 0x32e00980070406 0x120409c81670485))) (q (q (w 0x146427f85570912 0x90a08bcabd0c06 0x59a06ac9f901aa 0x18c406a828f099a) (w 0x1b7433f86770c1a 0x1464116834f09fe 0x80c55e8603046a 0x32c0098245000e)) (q (w 0x80c08b85c905ca 0x4e2e480cb000e 0x99c0068a2505c1 0x1c10180130b5e) (w 0xd3c28c822d091e 0x1e2e4802109fe 0x33440f821303bd 0x243a009c34b0d82)))) (q (q (q (w 0x51c1ab80cb8a46 0x912066c0070dba 0x174a06acc33072a 0x844fc85d1002e) (w 0xd3407040178b92 0x45e1d5874881c3 0x2b9209cc34b09d9 0x1a14274415384e6)) (q (w 0x94404b801082af 0x6144bf40118442 0x124c2128300812f 0x884008831706ca) (w 0x302008c0591952 0xbcc10440bf817e 0x4d408984368183 0x1772037c17d00de))) (q (q (w 0x25bc04d4135882e 0x15dc0e341598596 0x57e07e834882b7 0x12da08ec29f0239) (w 0x48a0b0c60d075e 0x14bc09387010ffa 0xaec3ee89d50f16 0x194077848d16b6)) (q (w 0x9d4116800d16a6 0x99c0a682e50486 0x25a006c02104fe 0x2d3c30884550296) (w 0x1a3c006409794b2 0x3be22f821e801b 0x83c4d081010665 0x20ac3ea87eb12fe))))) (q (q (q (q (w 0x84347822d0532 0x9fc13a814d00ca 0x49e1b2807c8203 0x268443c829f012d) (w 0x27543fe87d50fd6 0x322c093848f1056 0x49416784030202 0x1f544ea87eb0ffa)) (q (w 0xc1c14c82e51056 0x9d413f8021001a 0x534032868f045a 0xd2c652882a801b) (w 0x534122822d0532 0x3434782750042 0x25e2018126801b 0x4063f680af0ce2))) (q (q (w 0x144a006c00d04fd 0x32a402c803f021a 0xd3c03e817d0336 0x43a02cc365007f) (w 0x1a44117410f8bfa 0xf7c1f4865e824b 0x58e24788508297 0xdea0a5c23b0295)) (q (w 0x18f431d84670226 0x59c222803e82cf 0x14432e403f869e 0x48c1f485f300a3) (w 0x5f61b8846682df 0x59a091c23b0245 0x59e31e863b02fa 0x39c14380c91465)))) (q (q (q (w 0x18f431d806b08ce 0xcdc086803c80d7 0xfc087837106d6 0xfa01ec167088a) (w 0xd3c01e403f86ca 0x3261be8428807b 0x2db42508163166e 0xec43ec87b10f7a)) (q (w 0x149403188210112 0x1a44645803d17aa 0x31f2073c48d13f2 0xbf405a87470a96) (w 0x26844a4839706b6 0x43e2bb8579048a 0xdf452e804b0851 0x4643ea87ad0f32))) (q (q (w 0x30cc1178815021e 0xc8c246832913f2 0x15dc2bc82451916 0x26ec05f82d08097) (w 0x27c02581d505e6 0x5345c487b5043e 0xa741338243091a 0x12e1228c8b0646)) (q (w 0x26ec56080bf043d 0x2fe16d82e9057e 0x8b412180e70095 0x12e3478267029a) (w 0xa742468879017e 0x90c07382451916 0x1a3c133814d045a 0x27c1f383ee82cf))))))) (q (q (q (q (q (q (w 0x12344fc87b50096 0x9146458323053a 0x534116824301ce 0x17c42f9868f04ce) (w 0xac40ca80bf02ce 0x39c12286911916 0x9d411682990486 0x1a3c0068267029a)) (q (w 0x322c5b680c88097 0x12840b180810d22 0x1dc1d887d90f62 0x4e429280631042) (w 0x39c122804b17aa 0x9d40a689f9001a 0x99c121848d0532 0x1282025c68f045a))) (q (q (w 0x17c43d78a5d01a2 0x2a5462f87e30be6 0x12c10186130206 0xa6413a814d13f2) (w 0x8b41338243091a 0x2b040f6404b8d1e 0xf4c2d180638546 0x1842ec822b08ce)) (q (w 0x2b2418c8317020a 0x10a2030c5fd12b2 0x2243ec87b102c6 0x18c01740779042) (w 0x2fd430685dd16c6 0xca414b806100ee 0xbe246803d0a4a 0x1f04031ca9d1311)))) (q (q (q (w 0x2a543f189d50f5e 0xbc10186130ae6 0xd4c12286911916 0xd1416383550696) (w 0x34121848d0096 0x9d40a6826713f2 0xbe347822d0532 0xd6c1f980d90ded)) (q (w 0x12e4d089491396 0x12840b18a3b0035 0x123c3d687850ec2 0x4ea03bc5770af2) (w 0xfcc51b89ad0102 0x252402589cb06b6 0x15e42bb80771342 0x5aa025c29b091e))) (q (q (w 0x140c1d183e906b6 0x14a43b587011042 0xfbc2f985f10a56 0x21c34387210e3e) (w 0x8bc14d804b10f2 0x123c0a689f91866 0x3cc211404b9916 0xd7c029863b07ae)) (q (w 0x29c09a81ae80ef 0xc640488ca9066e 0x2e9461380bb099a 0x1a3c03b806100d6) (w 0xfc348804b00c3 0x8b414c827504ce 0x342c9802f0d1e 0x27417487b4807f))))) (q (q (q (q (w 0x12c17c806b843e 0x30ca025cc8b091e 0x87c26382f900f6 0x1d9440787230502) (w 0x3dc534877d0ef6 0xa741a7836506f6 0x12c15840778646 0x322c14e832300ee)) (q (w 0x164c01f82450d22 0xa6413a814d04ce 0xfe017868f045a 0x184c2f389fd1895) (w 0xc5c13e808a8097 0x8940898467022a 0xdec0a0819b066a 0xd3c093805906ca))) (q (q (w 0x67c1ba84a280ef 0x26244ab82a10566 0x29bc38f88010e06 0x208c41387d90f62) (w 0x184c24786bb1042 0x12c03b407b8ae6 0xdec07b887b048a 0x322c03d834f06ca)) (q (w 0xfc10186130d22 0x53413389f9001a 0x1a3c116829904ea 0xa8409d403f805e) (w 0x25a41db83b3053e 0x18a025c5731436 0x27ac3f189d50f5e 0x15cc14f82a103ca)))) (q (q (q (w 0x14a4281824080c7 0x123c03189a7020e 0x80c309804b0c26 0x1643488c8b00c2) (w 0xd2c1a98245195e 0xfc1a282c706aa 0x27e40068299005e 0x8b413a814d04ce)) (q (w 0x1e9c0a5400d8d1e 0x2a41e182f0805f 0xbf45198795023a 0x2d3c1ad83db068a) (w 0x8da01fc59307c2 0x4744bf86590eae 0x1c7c5b687ed1002 0xfc410881f1046))) (q (q (w 0xc9404e86eb0732 0x3b461980c1043e 0x8b4246827513f2 0x322c0cb82810486) (w 0x53413a806505ca 0x47201fc30704fe 0x27543e0882b0732 0x45b687ee8097)) (q (w 0x12c3f182dd08b6 0x17c17e87a10e92 0x2fd4518835b06ce 0x3b4101844913f2) (w 0x9fc246827500ca 0x29143d483ac8003 0x208c3ec804b1002 0x12340008821103e)))))) (q (q (q (q (q (w 0x80c64581970892 0x9d411680650486 0x2abc4fc827f029a 0x8418383e1007e) (w 0x6348868f001a 0x31c13b8bb1063d 0x143c25e824b1646 0x153c2db853f099a)) (q (w 0xfe1e784c31282 0x9d413f81970501 0x18e183803f00c3 0x1cc16e829f08b5) (w 0x87c025809d0fc6 0xf9417e81ff091e 0xb1c1aa83510a46 0x12a435d8a5906b6))) (q (q (w 0x11244fc81e301ea 0x45a025c27f0406 0xa6c15081c50732 0x40403a80470b12) (w 0x207c41187d903a6 0x27e40f1804b1042 0x9fc101868f045a 0x87c52180e2808f)) (q (w 0x11c16d82e9057e 0xc1c03082751916 0x43488063155e 0x60a68021001a) (w 0x11e15482ab0609 0x91454b848d0a21 0x19417282431916 0x1a3c348814d045a)))) (q (q (q (w 0x5fc007404b8002 0x25fc32b82cf08a2 0x1862668940801f 0x162a031c3cf0496) (w 0x1fb44008a45001e 0x208440f88230fb2 0xd2c54b81d906de 0x9fc01083e1055a)) (q (w 0xb94032822d04ea 0x34000814d048a 0xd404b400f8d1e 0x3c645834b03b2) (w 0x9d403282e5048a 0x4025827f029a 0xdac23340018d1e 0x19740858472801f))) (q (q (w 0xef4132813a806b 0x27543b18b6b05fe 0x34c1d2404b93f2 0x7a45cc80290366) (w 0x67c173804b0e96 0x73464582810512 0xb1c3a487070d22 0x1b402f8297068a)) (q (w 0xf841f98bd5140a 0x1a3c116848d04ea 0x128a025c5250406 0xe74280842b008a) (w 0x4a414b872f005e 0xa02022c6190c2e 0x224022405f8182 0x8b424689f907c2))))) (q (q (q (q (w 0x1ec4121852504ea 0x200440f878f1042 0x1d0c0e440459046 0x2aa40908b990032) (w 0x7341408289033e 0xd544418b111866 0x186430683e1008a 0x1f6413a86130406)) (q (w 0x1c0c3de87710e9a 0x20846458b6d104e 0x661168243091a 0xafc17381cd0501) (w 0x1a446458019008b 0x1864101803d0096 0x3430686130c2e 0x90c13a83070002))) (q (q (w 0x10b420740198d1e 0x4741cc83890b12 0x27545b587c101ca 0x1e8417e8573091a) (w 0x24091404b86ce 0x47438287ad0ec2 0x12c3f187fd0afa 0xd6c1ed829705fa)) (q (w 0x15cc5188bf5091a 0x8ec1ce8c4a80cb 0x1b61b38297039e 0x192028c10b00a1) (w 0xf410189f90b92 0xd6c025406597ea 0x1ce5188bf50b92 0x37c1b585fd004d)))) (q (q (q (w 0x6cc026834100fa 0x1f8c4f589e7075e 0xf41a7868f00e6 0x45fa82db057e) (w 0x1cd40dd4027801a 0x14c23387e90d26 0x113c29689cd077e 0x13540208083004e)) (q (w 0xafc173821f0502 0x15cc03282db05d2 0x345fa803d0406 0x123413a89f90002) (w 0x9e645868f045a 0x1ec40b1808902dd 0x14e41188011042 0x1964032c5f300a1))) (q (q (w 0x1ce1a982830242 0x90c29280530459 0x14e1f089f904ea 0xa242b2812100c9) (w 0x30cc10f80c10502 0x14c1aa88831622 0x8b413a89f907c2 0x20843de87710486)) (q (w 0x209c38188231002 0xb9c02f821e80a7 0x56a02fc2e9057e 0x2fe40da80870166) (w 0x27e41638c33146e 0x2f841984065891a 0x22404e89c10156 0x1ec4116821f1352))))))))) (q (q (q (q (q (q (q (q (w 0x149441087bd0eca 0x1c343a440758486 0x2e640f581c90052 0x3041408289033e) (w 0x14c02e8065057a 0x1dc43a6827507c2 0x34c29285931042 0x207c5b5805f00ea)) (q (w 0xf41168243091a 0x322c3478001001a 0x90c00c8691004e 0x7141448034807b) (w 0xd54150838b0e8a 0x12345b5804b059a 0xfc44f387d9122e 0x2734039857d0ee2))) (q (q (w 0x29bc12182030ae6 0x1234077403593f2 0xd2025c22d0486 0x1a3c11685c907c2) (w 0x178a01acc8b04ea 0xe4c1a085890bce 0xa04020804d004a 0xb6c17482e7043e)) (q (w 0xe2012cc8b0d1e 0x1d140e28289033e 0x1d415084d50716 0x1cc01a8b6b059a) (w 0x6cc1f88c33004a 0x279c2be89cd075e 0xf4101857313d6 0x1dc453788010e06)))) (q (q (q (w 0x207c41188270fb2 0x1a4464580271042 0x8b4121848d0032 0xf8434789f904ea) (w 0x1c1200cc001001a 0x96619815d021e 0x15e41de80990345 0xe742c484a10b22)) (q (w 0x47c11d8071009e 0x1e14013c73d091a 0x27e401287d50f5a 0x96122834b091a) (w 0xac201ac5770169 0x940f180398d22 0xa5c094868f045a 0x9d430c8617072e))) (q (q (w 0xf60e68038804b 0x18340128203001a 0xb8a012c2750c26 0x36a026c1db0146) (w 0x340128045808a 0x9d430982030c1a 0x29f42bc8034804b 0x1dc40ae8c330e3e)) (q (w 0x1a3c116848d007a 0x9441080450486 0x184c30b86190406 0x9d400c800d0c1a) (w 0x48401540258486 0x7aa015c283133e 0x71c1448a5f0b0a 0x1c2439b80290056))))) (q (q (q (q (w 0x15cc2bb80b3077a 0x1c7c53e8a5b030e 0x27e40ae8c331482 0x20843b8874d0696) (w 0x209c38188231002 0x9a014c245152e 0x2d2c2968367052e 0x3042d3804b075e)) (q (w 0x9d44fc85b703aa 0x1f641a58243045a 0x9e0f187bd0f62 0x279c2be80470f81) (w 0x78c01382030ae6 0x90c116848d13f2 0x1c0c4108a6f103e 0xaf413a8a97104e))) (q (q (w 0x9c02e8072804f 0x341f080290072 0x1a3c116848d13f2 0x1c0c41188010486) (w 0x9140128a97104e 0x2c92013c2750032 0xc4105820d0352 0xff421f80f08053)) (q (w 0xa42ef85e30682 0x15cc2fe82030b6e 0x1c7c02684d50082 0x57411781db05c6) (w 0x10c2014c2db0d1e 0x200a015c5b703aa 0x68c0e289870506 0xeac39d87a70e92)))) (q (q (q (w 0x216c15482ab06fa 0x15f402489cd0f82 0xac101857313ce 0x207c4fc83e103c6) (w 0x20044108a6f0fb2 0xaf413a8a971046 0x9c16d80290072 0x12340128a971042)) (q (w 0x641168243048a 0x534000800d0d1e 0x2efc19780508033 0x13c01740258506) (w 0x1da013c29700da 0x182014c0590bfe 0x128a015c3cf10e2 0x7f4220402f8732))) (q (q (w 0x18f426640318056 0xf62208b29006b 0xae01580350061 0x55a018c3650971) (w 0xa0c1c2805101f6 0xaac154845b037e 0x14a422b84e2806b 0x14ac07e82388083)) (q (w 0x1bda01ac041006a 0x6cc144819f0a2e 0x1a4459482811916 0x18343098203007e) (w 0x14ac0fd4045829a 0x2437b85210a52 0x322c0cf81b50536 0x27e401f86910502)))))) (q (q (q (q (q (w 0x1d94347822d091e 0x209c38188210ee2 0x9d461980450d76 0x400c8029001a) (w 0xbea01fc2c7029a 0xa5c0df873b0732 0x3a42c440478ae6 0x8e4016838501f2)) (q (w 0x104023852b09c6 0xa9c1ba80490536 0x27b44f38a6b0e3e 0x80c2b98bfb025e) (w 0x1e3c4008703007e 0x208c41387d914de 0x11435d8821103e 0x12a41f08029091e))) (q (q (w 0x27e400680010032 0x1a3c1168275029a 0xe201fcc33058e 0xf201cc60d00c6) (w 0x20840d987710256 0x30cc01c86bb1482 0xe60ae8245029a 0x2a41d78365097d)) (q (w 0x1c7c52689ed091e 0x2b44410877114de 0x57401c82030ae6 0xb1c619803f048a) (w 0x3400c84c30002 0x1a3c1168275029a 0x2c741ad845a8073 0x14ac016403d87e6)))) (q (q (q (w 0x104251802508b6 0x1c0c48b89ed06ea 0x1ec4537878f1002 0x207c41188270fb2) (w 0x123c309803d1042 0xba012c2a1053e 0xd6c013813b0a06 0x208c3ff83f3163a)) (q (w 0x25b453789d50f5e 0x27401289e70fc6 0x27e414082f9043e 0xa8414f848f057a) (w 0x7c0cf8996804b 0x184c14f80250066 0x24013401f8ae6 0x14ac3ea876106b6))) (q (q (w 0x1c143ff88210a52 0x322c00f871f134e 0xf84014848f0d22 0x15cc116827513f2) (w 0xd200fc02b0406 0x207c3c787d906ea 0x209c38188231002 0x208453789e713da)) (q (w 0xaac2478613152e 0x10c561865c804b 0x940f1828903ae 0x216c38f8c8b05de) (w 0x6cc0248031091e 0x20044f689e7075e 0x207c41187d914de 0x7c1228a971042))))) (q (q (q (q (w 0xac10186130ae6 0x12a41f08039057a 0x3400080190986 0x8b413a814d13f2) (w 0x3609280018d1e 0xb9c10f82f90501 0x400680db05d2 0xd7c07140018032)) (q (w 0xdc41bd400d993a 0xdea00cc34f0226 0x7e2b3856d122a 0x19f46548277062d) (w 0xdac2338291090a 0xd3c00c8ab1003e 0x42de84890dba 0x14342d8808c804b))) (q (q (w 0x2af435a8ca9090e 0x17dc36e8ba502d2 0x1bc11140278c4e 0xa62fb86dd069e) (w 0xd3c35a825f0489 0x1e2015c5f70dba 0x121c2b3856d098e 0x78408681150022)) (q (w 0xd3c1b2801906f6 0x2da2008c0010dba 0xc4016c4c1098e 0x49c1bd890f014a) (w 0xbe36e834f06ca 0x12e2018c33d0895 0xdec018830b005a 0x1a441a78365024e)))) (q (q (q (w 0x149400c402d8dba 0x1694306850718d6 0x1f043b78ba30366 0xb94010848d00fe) (w 0xce3488c8b0536 0x17442e9813f02ed 0x6842d2860d0a0e 0x2e8c004858f0366)) (q (w 0x1f543b087ef0532 0x1c1438f82270ede 0x44247807f0f82 0x8bc14d80330486) (w 0x27e400086911916 0x30cc163868f045a 0xb940a6827f0042 0x140c07e84788023))) (q (q (w 0x84c2e781a709d6 0x24c30f8621061e 0x9144fc852501aa 0x1cc2019c48d02ba) (w 0x2f0404282151766 0xcac4078a690612 0x8bc1918a370dee 0x1d7401986911916)) (q (w 0x1c843b787610efe 0x12343e087050d0e 0xce0ae82451866 0x67407f861f0771) (w 0xcac534815f0e46 0x1a44645822f0646 0x1dbc3b0877f0fde 0x1f0438286870e3e))))))) (q (q (q (q (q (q (w 0xcc121802d091e 0x164c008824502ba 0x1a3c11689f90002 0x9fc0108c33058e) (w 0x92008c2e5029a 0x12340a38c6b0a4a 0x126c140829b058e 0x1a3c11686911916)) (q (w 0x31aa012cc33029a 0xbc24781470196 0x322c14d80250486 0x1a3c11686dd0d22) (w 0x40038c33058e 0xe9a012c203029a 0x51c10f85230912 0x1b74246876d01aa))) (q (q (w 0x57412280071866 0x2bc40f80cc805b 0xb4121802f091e 0x14012824502ba) (w 0x417280110406 0x30cc347822d029a 0xe34140401184fe 0x16bc2d8877d0532)) (q (w 0x83c1d083230612 0x189c01385df048a 0x17dc347822d0dba 0x19da012c6911916) (w 0x99c30684890b7a 0xb629280ad0d82 0x58c10f823d0745 0xa6426389690b1a)))) (q (q (q (w 0x13344ec84bb04ce 0xa04054802d0486 0x1f543d689630586 0x20843b587770f76) (w 0x1c7c34387c10e0a 0x1b740148463091e 0x322c14d85f713f2 0x62a019c5730d22)) (q (w 0xac107803586e2 0xbc166877d0612 0x1a44645829b0bee 0x1ca2017c2451866) (w 0x3fc05c821b0eb2 0xae4184802d154e 0x1df4410876b0386 0x6c42a481710e6a))) (q (q (w 0x175c38f86870b7e 0x33c140802f091e 0x15cc01982450646 0x8b436e80250406) (w 0x8bc2fb85c90d1e 0x30cc3488c8b0536 0x40a682c70022 0xd64007837a8023)) (q (w 0xd3c4e986b1021a 0xddc226400f8032 0x5942cf89f3017a 0x121c02b8d2d01d6) (w 0xcd465480a1142a 0x141c5f1800f0d6a 0x1b74347834f0032 0x2af416f402f8d22))))) (q (q (q (q (w 0x4c42a6855f16fa 0x141c2d382d90aa6 0x16c45f181d5172a 0xd8428340338dba) (w 0x4b2019cbe30066 0x2f8c2d385070616 0xe61a785b103aa 0x7c1b580dd08cd)) (q (w 0x1ad465484870032 0x7e1a786dd001e 0x88a01ec13d00ad 0xfe1a786dd001e) (w 0x1062478503126d 0x10e55e86b302e9 0x3744e986b1158d 0x119c1af80430ae2))) (q (q (w 0x111c36e84890452 0x89408840438986 0x1ad2022cabd0d66 0xde1a78365006e) (w 0x722023c19f0df5 0x1d2414280b700b6 0xea41d5801b0e52 0x6e1d882eb135a)) (q (w 0x99c0018bf71071 0x24c150829f0036 0x1f543f5878d0e0a 0x123c2c989f90b16) (w 0x2b744d483af033e 0xb9c023874b0f76 0x90c01985250502 0x84347822d057a)))) (q (q (q (w 0x1a4464582e504fe 0x2a742c74003805e 0x6e4ea87af0f82 0x99c0628015043d) (w 0x440178003003a 0x534010868f045a 0x43488c8b05ca 0x3465c856c8007)) (q (w 0xf462f824306ca 0x6413386b5090e 0x1b7400f800f007e 0x36101868f045a) (w 0x9e41a289930095 0x16f402a831706ce 0xa0410782110716 0xa841c983990662))) (q (q (w 0x6c540882f0212 0x27543f680af16d6 0x1494247827f13f2 0x8b41218c5f04ce) (w 0x63c0a9400f8042 0x2a41a282d9062e 0x1eec40f89a90d82 0x274c358811b001e)) (q (w 0x14943488c8b05ca 0x5b42e8400f8486 0x32a427787ed0036 0x99c244800f0d6a) (w 0x8436e824318be 0x322c172827f000e 0x3e116848f0d22 0x31c410f83af179d)))))) (q (q (q (q (q (w 0x3c0218267002a 0xc1018005001a 0x4434882e51916 0x1c010868f045a) (w 0xe0a6800104fe 0xa02006c57510ad 0x90c01c848d10ae 0x322c347822d0022)) (q (w 0x3e00082e50d22 0xa0435a866317c5 0x7fc51082f5029e 0xb94007836506f6) (w 0x1b743488c8b0062 0x9fc00380210022 0x3e122814d0002 0x98463581610501))) (q (q (w 0x5341a58575001a 0x441218525053a 0x8b4247814d0002 0xc0c03540158d1e) (w 0xa74006839b0502 0x5400e82670646 0x44007848f01b6 0x413f868f045a)) (q (w 0x98a006c003048a 0x174429180f70806 0x1df43f78c6b14d2 0xd2c12182cd091a) (w 0x3e14e82030af6 0x174410f82330fdd 0x49c1b2840303fe 0x322c14e8323001e)))) (q (q (q (w 0x1400380210d22 0x3e13f82030af6 0xaac40f87ed002d 0x31ac36085030552) (w 0xd2c01089f90026 0x4e247827f0af6 0xaac28180230fa9 0x2a841cd8a270b12)) (q (w 0x243c133848f0af6 0x4c29185250486 0x341018005001e 0x4436e8003048a) (w 0x84347822d13f2 0x53413f8001000e 0xd2c14e80248007 0x189c0138373048a))) (q (q (w 0xfe2002c6911916 0x275400d858d0342 0x30544b087bb0a06 0x15cc4fc82670532) (w 0x252003c525091e 0x1eec28187af0ec6 0xd4c1e38add12ee 0xa8414f80750d82)) (q (w 0x90c292848f13f2 0x8b410f809d05d2 0x123c2b9821f02f6 0x135419f400d845a) (w 0x183421b813f001a 0x109c24380070186 0x194c35a83211952 0x1724347822d0dba))))) (q (q (q (q (w 0x1410186911916 0x90c2fb84630052 0xc2fb8044800f 0x7c433f400d8002) (w 0x15340a88c0905a6 0xf42b68cb9062a 0x121c02184cd03fe 0x1c36e86b51952)) (q (w 0x17dc0088463001a 0x40a68003000a 0xb401a802a800f 0xc243dd8281041e) (w 0x1df4410885b07d6 0x1b7412182cd091a 0xd2c10185730bee 0x322c1228323053a))) (q (q (w 0x3474260400d8d22 0x1ad426180a506f6 0xd3c01b812706ca 0xbe4391821e801f) (w 0xfac34382810ed6 0xc8c006800f091e 0x15cc0038245053a 0x1a4464580050406)) (q (w 0x53411680030bee 0x1a3c00086dd0022 0x190c1b440019606 0x1792001c17904e2) (w 0x213406b854112aa 0x11740a140058daa 0x2f0400b81a115be 0x1fc404f8163154e)))) (q (q (q (w 0x1dbc3dd87ad0ec2 0x1c1438b817102e6 0x90c12381190f82 0x30cc14d848f13f2) (w 0x1e122827f05ca 0x6ac60684c7043d 0x6441b6844104ce 0x14f42fd834319be)) (q (w 0xd141228323000e 0x322c138815504ae 0x1a3c116848f0daa 0x1a441178001035a) (w 0x2a0a003c2e50042 0x4ca006c1a1065a 0x52416084eb0382 0xa5c07081450162))) (q (q (w 0x340e581cf058a 0x26c02081630212 0x1eb43b0875d0fe2 0x1c1439087170ede) (w 0x27e40038203015e 0x8bc347822d091e 0x1a446458c330536 0x6b413f82e50042)) (q (w 0x1d4c11d40078002 0x2404c821b034a 0x1df415b8aa70612 0xd1c19187d50ec2) (w 0x5642b987050e3e 0x1413a8203048a 0x1c2e4803b0016 0x322c619822f0536)))))))) (q (q (w 0x8b424789f90d22 0x1600081ad0d1e 0x1eb40af80410339 0xb34382877d0fde) (w 0x1e14e848f13f2 0x11946068067026d 0x14f445c8069043e 0x123c36a86911916)) (q (w 0x1ab40d6868f045a 0x84001828d02f2 0xb940038001056a 0x914306802104fe) (w 0x140478179056a 0x322c0d6868f045a 0x6dc58180010d22 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H2_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z259 := (m.upC 5 0 [1, 21] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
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
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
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
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1271 := (m.upC 25 0 [24, 27, 17] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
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
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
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
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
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
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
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
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3357 := (m.bitC 3 4 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3808 := (m.bitC 52 4 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3839 := (m.bitC 56 3 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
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
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h48 h50 h52 h58 h59 h61 h62 h64 h114 h122 h123 h125 h188
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2184186 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3829,(R u1 Z17 1),(R u1 Z17 1)⟩,Z995,Z1851,Z2793⟩,⟨⟨(R u1 Z370 1),(R Z4011 u62 62),(R u1 Z370 1),(R u1 Z370 1)⟩,Z1163,Z2045,(R u57 Z2926 57)⟩,⟨⟨(R Z601 u5 5),Z4126,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1423 u96 96),Z2334,Z3337⟩,⟨(R u1 Z800 1),Z1640,(R u57 Z2505 57),Z3602⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3883,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1035,Z1895,Z2821⟩,⟨⟨Z442,(R Z4045 u60 60),Z442,Z442⟩,(R u57 Z1226 57),(R (R Z2141 u44 44) u58 58),(R u122 Z3094 122)⟩,⟨⟨(R u6 Z647 6),Z4158,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1481,Z2381,Z3388⟩,⟨(R u50 Z863 50),Z1721,Z2639,Z3663⟩⟩,⟨⟨⟨Z187,(R Z3933 u60 60),Z187,Z187⟩,(R u70 Z1089 70),(R u70 Z1944 70),Z2847⟩,⟨⟨Z507,Z4068,Z507,Z507⟩,(R Z1344 u59 59),(R (R Z2222 u105 105) u123 123),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u7 Z688 7),(R Z1530 u96 96),Z2416,Z3496⟩,⟨Z913,Z1768,(R Z2694 u114 114),Z3722⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3972,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1126 7),(R u71 Z1988 71),Z2886⟩,⟨⟨Z561,Z4104,Z561,Z561⟩,Z1378,Z2294,(R Z3313 u96 96)⟩,⟨(R u71 Z732 71),Z1572,Z2472,Z3563⟩,⟨Z947,Z1799,(R Z2750 u125 125),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3837,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1001,Z1869,(R Z2804 u114 114)⟩,⟨⟨(R u1 Z386 1),Z4022,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u32 Z1181 32),Z2054,(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨Z612,Z4131,Z612,Z612⟩,(R Z1450 u61 61),Z2357,Z3352⟩,⟨(R u1 Z809 1),Z1661,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3616⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3904,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1043,(R u6 Z1912 6),Z2834⟩,⟨⟨Z474,Z4049,Z474,Z474⟩,(R u57 Z1234 57),Z2170,(R Z3103 u123 123)⟩,⟨⟨(R u6 Z653 6),(R Z4162 u60 60),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1486,Z2396,Z3427⟩,⟨Z882,(R Z1743 u114 114),(R Z2645 u123 123),Z3691⟩⟩,⟨⟨⟨(R u6 Z259 6),Z3938,(R u6 Z259 6),(R u6 Z259 6)⟩,(R u70 Z1097 70),(R u70 Z1950 70),Z2854⟩,⟨⟨Z519,Z4073,Z519,Z519⟩,Z1353,Z2257,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 Z704 7),(R u32 Z1537 32),Z2421,Z3505⟩,⟨Z924,Z1775,Z2700,Z3739⟩⟩,⟨⟨⟨(R u71 Z312 71),(R Z3976 u62 62),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1132,(R u71 Z1999 71),Z2891⟩,⟨⟨Z572,(R Z4110 u60 60),Z572,Z572⟩,(R u32 Z1387 32),(R Z2301 u61 61),Z3317⟩,⟨(R u32 Z751 32),Z1578,Z2483,Z3569⟩,⟨(R Z976 u52 52),(R (R Z1825 u44 44) u52 52),(R u50 Z2754 50),Z3791⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3854,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1008,Z1880,Z2808⟩,⟨⟨(R (R Z417 u89 89) u105 105),(R Z4029 u60 60),(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,Z1196,(R u57 Z2072 57),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z619,(R (R Z4144 u48 48) u60 60),Z619,Z619⟩,Z1457,Z2361,Z3373⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z1687 u105 105) u113 113),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3642⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3915,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1053 u69 69),(R u6 Z1920 6),Z2838⟩,⟨⟨Z486,Z4058,Z486,Z486⟩,Z1274,(R Z2196 u59 59),(R u122 Z3202 122)⟩,⟨⟨(R u70 Z668 70),(R Z4166 u60 60),(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1506 u62 62),(R Z2404 u48 48),Z3445⟩,⟨(R Z897 u114 114),Z1748,Z2680,Z3710⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3948,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u70 Z1103 70),(R u7 Z1962 7),Z2858⟩,⟨⟨Z526,Z4084,Z526,Z526⟩,(R (R Z1370 u89 89) u123 123),Z2262,Z3291⟩,⟨(R u71 Z717 71),(R u32 Z1541 32),Z2427,Z3515⟩,⟨Z929,Z1783,(R Z2721 u61 61),Z3757⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z3984,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1146 71),(R u71 Z2004 71),Z2902⟩,⟨⟨Z577,Z4114,Z577,Z577⟩,Z1405,Z2311,Z3321⟩,⟨Z772,(R Z1583 u96 96),Z2487,Z3575⟩,⟨Z982,Z1837,(R u50 Z2765 50),Z3806⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3875,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1025 u5 5),Z1886,Z2815⟩,⟨⟨Z431,Z4037,Z431,Z431⟩,(R Z1214 u96 96),(R u57 Z2080 57),(R u122 Z3090 122)⟩,⟨⟨(R Z628 u69 69),Z4154,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1477 u89 89) u125 125),Z2367,Z3382⟩,⟨(R u50 Z854 50),(R u50 Z1701 50),(R (R Z2618 u52 52) u59 59),Z3652⟩⟩,⟨⟨⟨Z141,(R Z3924 u48 48),Z141,Z141⟩,(R u6 Z1063 6),(R u6 Z1925 6),Z2843⟩,⟨⟨Z496,Z4063,Z496,Z496⟩,(R Z1293 u58 58),(R (R Z2217 u105 105) u123 123),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u70 Z676 70),Z1525,Z2412,Z3472⟩,⟨Z905,Z1754,Z2690,Z3716⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3960,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u7 Z1116 7),(R u7 Z1973 7),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z530,(R Z4088 u62 62),Z530,Z530⟩,(R (R Z1374 u89 89) u123 123),Z2269,Z3296⟩,⟨(R u71 Z726 71),Z1549,Z2464,Z3522⟩,⟨Z937,Z1794,Z2730,Z3778⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),(R Z4000 u48 48),(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1153 71),(R Z2033 u48 48),Z2907⟩,⟨⟨Z584,(R Z4120 u60 60),Z584,Z584⟩,Z1415,(R Z2326 u125 125),Z3328⟩,⟨(R Z790 u96 96),(R u32 Z1608 32),(R u57 (R u50 Z2497 50) 57),Z3589⟩,⟨Z987,Z1846,Z2782,Z3823⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3830,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z998,Z1852,Z2794⟩,⟨⟨(R u1 Z373 1),(R Z4012 u62 62),(R u1 Z373 1),(R u1 Z373 1)⟩,(R u32 Z1172 32),Z2048,(R u57 Z2927 57)⟩,⟨⟨(R Z602 u5 5),Z4128,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1424 u96 96),Z2336,Z3339⟩,⟨(R u1 Z804 1),(R u1 Z1647 1),(R u50 Z2547 50),Z3613⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3884,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1037,(R Z1900 u69 69),Z2823⟩,⟨⟨Z459,(R Z4046 u62 62),Z459,Z459⟩,(R u57 Z1229 57),(R Z2142 u58 58),Z3095⟩,⟨⟨(R u6 Z648 6),(R Z4159 u60 60),(R u6 Z648 6),(R u6 Z648 6)⟩,(R u32 Z1482 32),Z2382,Z3390⟩,⟨Z866,Z1724,(R (R Z2641 u113 113) u123 123),Z3665⟩⟩,⟨⟨⟨Z188,(R Z3934 u60 60),Z188,Z188⟩,(R u70 Z1091 70),(R u70 Z1946 70),Z2849⟩,⟨⟨Z510,(R Z4069 u48 48),Z510,Z510⟩,(R Z1345 u59 59),Z2254,Z3245⟩,⟨(R u7 Z691 7),(R Z1533 u96 96),Z2418,Z3498⟩,⟨Z916,Z1769,(R Z2695 u114 114),Z3733⟩⟩,⟨⟨⟨(R u71 Z309 71),(R Z3973 u60 60),(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1127 7),(R u71 Z1993 71),Z2887⟩,⟨⟨Z567,Z4107,Z567,Z567⟩,(R u32 Z1380 32),(R Z2297 u61 61),(R Z3314 u96 96)⟩,⟨Z735,Z1573,Z2475,Z3564⟩,⟨Z951,(R (R Z1820 u44 44) u52 52),(R (R Z2751 u113 113) u125 125),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3839,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1002,(R Z1874 u5 5),(R Z2805 u114 114)⟩,⟨⟨(R u65 Z396 65),Z4026,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1186,Z2060,(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨Z613,(R Z4137 u60 60),Z613,Z613⟩,(R Z1451 u61 61),Z2358,Z3353⟩,⟨(R u65 Z821 65),(R u65 Z1670 65),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3619⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3906,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1045,(R u6 Z1914 6),Z2835⟩,⟨⟨Z478,Z4053,Z478,Z478⟩,(R u57 Z1235 57),(R (R Z2191 u44 44) u59 59),(R u122 Z3196 122)⟩,⟨⟨(R u70 Z661 70),(R Z4163 u62 62),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1487,Z2398,Z3437⟩,⟨Z892,(R Z1744 u114 114),(R (R Z2646 u113 113) u123 123),Z3696⟩⟩,⟨⟨⟨(R u6 Z260 6),Z3944,(R u6 Z260 6),(R u6 Z260 6)⟩,(R u70 Z1099 70),(R u70 Z1951 70),Z2855⟩,⟨⟨Z521,(R Z4074 u60 60),Z521,Z521⟩,Z1354,Z2259,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u7 Z706 7),(R u32 Z1538 32),Z2422,Z3509⟩,⟨Z925,Z1777,Z2703,Z3741⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3978,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u71 Z1139 71),(R u71 Z2000 71),Z2892⟩,⟨⟨Z574,(R Z4111 u62 62),Z574,Z574⟩,Z1389,(R Z2302 u61 61),Z3318⟩,⟨(R Z761 u48 48),Z1579,Z2484,Z3570⟩,⟨(R Z977 u52 52),Z1828,Z2757,Z3801⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3861,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1013,Z1881,Z2811⟩,⟨⟨Z421,(R Z4030 u62 62),Z421,Z421⟩,Z1202,(R u57 Z2074 57),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨Z622,(R (R Z4145 u48 48) u62 62),Z622,Z622⟩,Z1462,Z2362,Z3375⟩,⟨Z845,Z1693,Z2594,Z3644⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3916,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R Z1054 u69 69),(R u6 Z1921 6),Z2839⟩,⟨⟨Z490,(R Z4060 u60 60),Z490,Z490⟩,Z1277,Z2201,(R u122 Z3203 122)⟩,⟨⟨(R u70 Z670 70),(R Z4167 u62 62),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1514,Z2409,Z3446⟩,⟨Z898,Z1749,Z2681,Z3712⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3950,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1105,(R u7 Z1965 7),Z2859⟩,⟨⟨Z527,Z4085,Z527,Z527⟩,(R (R Z1371 u89 89) u123 123),Z2266,Z3292⟩,⟨(R u71 Z720 71),(R u32 Z1543 32),Z2433,Z3517⟩,⟨Z931,Z1784,(R Z2722 u61 61),Z3763⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3986,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1148 71),Z2005,Z2903⟩,⟨⟨Z578,Z4117,Z578,Z578⟩,Z1409,Z2317,Z3323⟩,⟨Z778,(R Z1584 u96 96),(R u57 (R u50 Z2490 50) 57),Z3577⟩,⟨Z983,Z1839,(R u50 Z2766 50),Z3808⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3880,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R Z1027 u5 5),Z1889,Z2817⟩,⟨⟨Z433,Z4039,Z433,Z433⟩,(R u57 Z1220 57),Z2126,(R u122 Z3091 122)⟩,⟨⟨Z633,(R Z4155 u60 60),Z633,Z633⟩,(R Z1478 u125 125),Z2369,Z3384⟩,⟨Z856,(R u50 Z1707 50),Z2626,Z3653⟩⟩,⟨⟨⟨Z161,Z3928,Z161,Z161⟩,(R u6 Z1069 6),(R u70 Z1938 70),Z2844⟩,⟨⟨Z501,Z4065,Z501,Z501⟩,(R Z1295 u58 58),(R (R Z2219 u105 105) u123 123),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u70 Z679 70),Z1526,Z2413,Z3488⟩,⟨Z907,Z1758,Z2691,Z3718⟩⟩,⟨⟨⟨(R u7 Z295 7),(R Z3964 u48 48),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u7 Z1118 7),(R u7 Z1976 7),(R Z2883 u64 64)⟩,⟨⟨(R Z550 u44 44),Z4089,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1375,Z2270,Z3298⟩,⟨(R u71 Z727 71),Z1550,Z2466,Z3524⟩,⟨Z939,Z1795,Z2736,Z3780⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z4003,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1155 71),(R Z2035 u48 48),Z2909⟩,⟨⟨Z590,(R Z4121 u62 62),Z590,Z590⟩,Z1417,(R (R Z2327 u105 105) u125 125),Z3331⟩,⟨Z792,(R (R u32 Z1609 32) u64 64),(R u57 Z2499 57),Z3591⟩,⟨Z988,Z1847,Z2783,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3833,(R u65 Z21 65),(R u65 Z21 65)⟩,Z999,Z1860,(R Z2800 u114 114)⟩,⟨⟨(R u1 Z379 1),Z4017,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u32 Z1174 32),Z2049,(R u57 Z2928 57)⟩,⟨⟨Z609,(R Z4129 u60 60),Z609,Z609⟩,(R Z1427 u96 96),(R (R Z2353 u48 48) u62 62),Z3341⟩,⟨(R u1 Z806 1),(R u1 Z1653 1),(R u50 Z2548 50),Z3614⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3885,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1039,(R Z1901 u69 69),Z2824⟩,⟨⟨Z472,Z4047,Z472,Z472⟩,(R u57 Z1231 57),(R u122 Z2160 122),Z3096⟩,⟨⟨(R u6 Z650 6),(R Z4160 u62 62),(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1483 32),Z2394,Z3415⟩,⟨Z872,Z1730,(R (R Z2642 u113 113) u123 123),Z3668⟩⟩,⟨⟨⟨Z189,(R Z3935 u62 62),Z189,Z189⟩,(R u70 Z1093 70),(R u70 Z1947 70),Z2850⟩,⟨⟨Z513,Z4071,Z513,Z513⟩,(R Z1346 u59 59),Z2255,Z3247⟩,⟨(R u7 Z697 7),Z1534,Z2419,Z3500⟩,⟨Z919,Z1773,(R Z2697 u114 114),Z3735⟩⟩,⟨⟨⟨(R u71 Z310 71),(R Z3974 u60 60),(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1129 7),(R u71 Z1994 71),Z2888⟩,⟨⟨Z569,Z4108,Z569,Z569⟩,(R u32 Z1381 32),(R Z2299 u61 61),(R Z3315 u96 96)⟩,⟨Z739,Z1575,Z2477,Z3566⟩,⟨Z952,(R (R Z1823 u44 44) u52 52),(R (R Z2752 u113 113) u125 125),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3840,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1003,(R Z1875 u5 5),Z2806⟩,⟨⟨(R u65 Z399 65),Z4027,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1190,(R u57 Z2067 57),(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z616,(R Z4138 u62 62),Z616,Z616⟩,(R Z1452 u61 61),Z2359,Z3357⟩,⟨(R u65 Z824 65),(R u65 Z1673 65),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3620⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3908,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1048,(R u6 Z1915 6),Z2836⟩,⟨⟨Z481,Z4054,Z481,Z481⟩,Z1269,(R (R Z2193 u44 44) u59 59),(R u122 Z3197 122)⟩,⟨⟨(R u70 Z664 70),Z4164,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u32 Z1492 32),Z2399,Z3441⟩,⟨(R Z895 u114 114),(R Z1745 u114 114),Z2678,Z3707⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3946,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1100 70),Z1952,Z2856⟩,⟨⟨Z522,(R Z4075 u62 62),Z522,Z522⟩,Z1356,Z2260,(R (R Z3260 u123 123) u125 125)⟩,⟨Z709,(R u32 Z1539 32),Z2424,Z3510⟩,⟨Z926,Z1778,Z2704,Z3749⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z3980,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u71 Z1142 71),(R u71 Z2002 71),Z2894⟩,⟨⟨Z575,Z4112,Z575,Z575⟩,Z1403,Z2304,Z3319⟩,⟨Z766,(R Z1581 u96 96),Z2485,Z3572⟩,⟨Z978,Z1831,(R u50 Z2759 50),Z3803⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3866,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1019,Z1883,Z2813⟩,⟨⟨Z424,Z4032,Z424,Z424⟩,(R Z1210 u96 96),(R u57 Z2076 57),(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨Z625,(R Z4146 u48 48),Z625,Z625⟩,Z1468,Z2363,Z3376⟩,⟨Z847,(R u50 Z1696 50),(R (R Z2615 u52 52) u59 59),Z3645⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3918,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1057,(R u6 Z1923 6),Z2840⟩,⟨⟨Z493,(R Z4061 u62 62),Z493,Z493⟩,(R Z1291 u58 58),Z2203,(R Z3208 u125 125)⟩,⟨(R u70 Z673 70),Z1516,Z2410,Z3467⟩,⟨Z900,Z1751,Z2682,Z3713⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3956,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1110,(R u7 Z1967 7),Z2862⟩,⟨⟨Z528,Z4086,Z528,Z528⟩,(R (R Z1372 u89 89) u123 123),Z2267,Z3293⟩,⟨(R u71 Z721 71),(R u32 Z1544 32),Z2434,Z3519⟩,⟨Z933,Z1786,(R Z2726 u61 61),Z3775⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z3991,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1150 71),Z2011,Z2905⟩,⟨⟨Z579,Z4118,Z579,Z579⟩,Z1410,(R (R Z2323 u105 105) u125 125),Z3325⟩,⟨(R Z786 u96 96),(R Z1585 u96 96),(R u57 (R u50 Z2493 50) 57),Z3578⟩,⟨Z984,Z1841,(R Z2777 u62 62),Z3809⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3881,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1032,Z1890,Z2818⟩,⟨⟨Z437,Z4042,Z437,Z437⟩,(R u57 Z1223 57),(R (R Z2138 u44 44) u58 58),(R u122 Z3092 122)⟩,⟨⟨(R u6 Z638 6),(R Z4156 u62 62),(R u6 Z638 6),(R u6 Z638 6)⟩,(R (R Z1479 u89 89) u125 125),Z2371,Z3385⟩,⟨(R u50 Z858 50),(R u50 Z1710 50),Z2627,Z3656⟩⟩,⟨⟨⟨Z162,Z3930,Z162,Z162⟩,(R u6 Z1076 6),(R u70 Z1940 70),Z2845⟩,⟨⟨Z503,Z4066,Z503,Z503⟩,Z1322,(R (R Z2220 u105 105) u123 123),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z682,(R Z1528 u96 96),Z2414,Z3489⟩,⟨Z909,Z1760,Z2692,Z3719⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3968,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u7 Z1122 7),(R u7 Z1977 7),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z559,Z4102,Z559,Z559⟩,(R u32 Z1376 32),Z2273,Z3304⟩,⟨(R u71 Z729 71),Z1552,Z2469,Z3540⟩,⟨Z942,Z1797,(R (R Z2747 u113 113) u125 125),Z3782⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z4009 u60 60),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1156 71),Z2042,Z2910⟩,⟨⟨Z596,Z4122,Z596,Z596⟩,Z1421,(R (R Z2328 u105 105) u125 125),Z3333⟩,⟨(R u1 Z795 1),(R (R u32 Z1610 32) u64 64),(R u57 Z2502 57),Z3593⟩,⟨Z992,Z1849,Z2787,Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z22 65),Z3835,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1000,Z1866,(R Z2801 u114 114)⟩,⟨⟨(R u1 Z385 1),Z4020,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u32 Z1178 32),Z2051,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z610,(R Z4130 u62 62),Z610,Z610⟩,Z1428,Z2356,Z3351⟩,⟨(R u1 Z808 1),(R u1 Z1655 1),(R u50 Z2560 50),Z3615⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3886,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1041,Z1905,Z2833⟩,⟨⟨Z473,Z4048,Z473,Z473⟩,(R u57 Z1232 57),(R u122 Z2163 122),Z3097⟩,⟨⟨(R u6 Z651 6),Z4161,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1484 32),Z2395,Z3425⟩,⟨Z873,(R Z1742 u114 114),(R (R Z2644 u113 113) u123 123),Z3689⟩⟩,⟨⟨⟨Z190,(R Z3936 u62 62),Z190,Z190⟩,(R u70 Z1095 70),(R u70 Z1949 70),Z2853⟩,⟨⟨Z516,Z4072,Z516,Z516⟩,(R Z1348 u59 59),Z2256,Z3257⟩,⟨(R u7 Z701 7),(R u32 Z1535 32),Z2420,Z3501⟩,⟨Z921,Z1774,(R Z2699 u114 114),Z3737⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3975 u62 62),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1130 7),(R u71 Z1997 71),Z2890⟩,⟨⟨Z570,Z4109,Z570,Z570⟩,(R u32 Z1386 32),(R Z2300 u61 61),(R Z3316 u96 96)⟩,⟨(R u32 Z745 32),Z1576,Z2482,Z3568⟩,⟨(R Z973 u52 52),(R (R Z1824 u44 44) u52 52),Z2753,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3841,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1004,(R Z1876 u5 5),Z2807⟩,⟨⟨(R u65 Z405 65),Z4028,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1193,(R u57 Z2070 57),(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z618,(R Z4143 u48 48),Z618,Z618⟩,(R Z1454 u61 61),Z2360,Z3372⟩,⟨(R u65 Z830 65),(R u65 Z1679 65),(R (R u50 Z2566 50) u58 58),Z3623⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3910,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1051 u69 69),(R u6 Z1918 6),Z2837⟩,⟨⟨Z484,Z4057,Z484,Z484⟩,Z1271,(R (R Z2194 u44 44) u59 59),Z3199⟩,⟨⟨(R u70 Z667 70),(R (R Z4165 u60 60) u62 62),(R u70 Z667 70),(R u70 Z667 70)⟩,(R u32 Z1493 32),Z2401,Z3443⟩,⟨(R Z896 u114 114),Z1746,Z2679,Z3708⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3947,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1102 70),Z1958,Z2857⟩,⟨⟨Z525,Z4076,Z525,Z525⟩,Z1365,Z2261,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z714 71),(R u32 Z1540 32),Z2425,Z3512⟩,⟨Z928,Z1780,Z2716,Z3756⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3983,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1144 71),(R u71 Z2003 71),Z2896⟩,⟨⟨Z576,Z4113,Z576,Z576⟩,Z1404,Z2306,Z3320⟩,⟨Z769,(R Z1582 u96 96),Z2486,Z3574⟩,⟨Z981,Z1833,(R u50 Z2760 50),Z3805⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3868,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1022,Z1884,Z2814⟩,⟨⟨Z425,Z4036,Z425,Z425⟩,(R Z1213 u96 96),(R u57 Z2078 57),(R u122 Z3089 122)⟩,⟨⟨(R Z627 u69 69),Z4153,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1476 u89 89) u125 125),Z2365,Z3380⟩,⟨(R u50 Z849 50),(R u50 Z1699 50),(R (R Z2616 u52 52) u59 59),Z3651⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3920,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1060 6),(R u6 Z1924 6),Z2841⟩,⟨⟨Z495,Z4062,Z495,Z495⟩,(R Z1292 u58 58),Z2214,Z3211⟩,⟨(R u70 Z674 70),Z1517,Z2411,Z3470⟩,⟨Z903,Z1752,Z2683,Z3715⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3958,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u7 Z1113 7),(R u7 Z1971 7),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z529,(R Z4087 u60 60),Z529,Z529⟩,(R Z1373 u123 123),Z2268,Z3295⟩,⟨(R u71 Z723 71),Z1547,Z2463,Z3521⟩,⟨Z935,Z1789,Z2729,Z3776⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3995,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1152 71),Z2017,Z2906⟩,⟨⟨Z580,Z4119,Z580,Z580⟩,Z1411,(R (R Z2325 u105 105) u125 125),Z3327⟩,⟨(R Z789 u96 96),(R u32 Z1589 32),(R u57 (R u50 Z2496 50) 57),Z3579⟩,⟨Z986,Z1842,Z2781,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3882,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1034,Z1892,Z2820⟩,⟨⟨Z440,Z4043,Z440,Z440⟩,(R u57 Z1225 57),(R (R Z2140 u44 44) u58 58),(R u122 Z3093 122)⟩,⟨⟨(R u6 Z644 6),Z4157,(R u6 Z644 6),(R u6 Z644 6)⟩,(R (R Z1480 u89 89) u125 125),Z2380,Z3386⟩,⟨(R u50 Z860 50),Z1720,Z2630,Z3658⟩⟩,⟨⟨⟨Z163,Z3932,Z163,Z163⟩,(R u70 Z1086 70),(R u70 Z1941 70),Z2846⟩,⟨⟨Z506,Z4067,Z506,Z506⟩,Z1325,(R Z2221 u123 123),(R (R Z3236 u59 59) u64 64)⟩,⟨Z686,(R Z1529 u96 96),Z2415,Z3491⟩,⟨Z911,Z1763,Z2693,Z3721⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3970,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u7 Z1124 7),(R u7 Z1978 7),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z560,Z4103,Z560,Z560⟩,Z1377,Z2276,Z3307⟩,⟨(R u71 Z730 71),Z1571,Z2471,Z3546⟩,⟨Z945,Z1798,(R (R Z2748 u113 113) u125 125),Z3783⟩⟩,⟨⟨⟨Z368,(R Z4010 u60 60),Z368,Z368⟩,Z1158,Z2043,Z2911⟩,⟨⟨Z599,Z4123,Z599,Z599⟩,(R Z1422 u96 96),Z2329,Z3335⟩,⟨(R u1 Z798 1),(R (R u32 Z1612 32) u64 64),(R u57 Z2503 57),Z3596⟩,⟨Z994,Z1850,Z2788,Z3828⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
