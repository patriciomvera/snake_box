import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 136351656640566) (lf 286739) (lf 286739)) (lf 11879702695) (lf 1053955576194228418) (lf 1657385143260479536)) (node (lf 100615582834835) (lf 35737953558581) (lf 1745097) (lf 3350935)) (node (lf 10805829783) (lf 68723570860077) (lf 140202833862863) (lf 3547567)) (node (lf 127005338443943) (lf 6644342851) (lf 136355080093896) (lf 3219847))) (node (node (node (lf 630813) (lf 126456722931776) (lf 630813) (lf 630813)) (lf 4362477609) (lf 1695823) (lf 17249018089)) (node (lf 10268893333) (lf 35737953443865) (lf 1117015867118911640) (lf 3244303)) (node (lf 10625612834976808796184) (lf 139100906021021) (lf 17248821471) (lf 3195219)) (node (lf 97318121808009) (lf 117111747289283) (lf 129207851638955) (lf 98966247473176))) (node (node (node (lf 5570224147) (lf 1736788) (lf 5570224147) (lf 5570224147)) (lf 12148170899) (lf 8781650092566125297862) (lf 139104060407996)) (node (lf 120407060603027) (lf 136901614280857) (lf 139103322218715) (lf 3277083)) (node (lf 11476967587) (lf 12953510047) (lf 15772442787) (lf 3473761)) (node (lf 129205167038635) (lf 13893165251) (lf 130307833036972) (lf 105564391079976))) (node (node (node (lf 10182836931263069331474) (lf 138553498501216) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 103915996881045) (lf 5704933395) (lf 141304224751841)) (node (lf 10805813403) (lf 1414162721943142426) (lf 1826911) (lf 3506485)) (node (lf 99517413499043) (lf 1144016572148727966) (lf 1071984270166769830) (lf 3441009)) (node (lf 11611234469) (lf 15638012041) (lf 69826438291503) (lf 119858847760436)))) (node (node (node (node (lf 1335443) (lf 116560715481146) (lf 1335443) (lf 1335443)) (lf 1433771) (lf 5436448837) (lf 811091)) (node (lf 10671546515) (lf 35737953558569) (lf 2040033) (lf 3514795)) (node (lf 1302683) (lf 68723839311925) (lf 14967070879) (lf 3162439)) (node (lf 127005875364007) (lf 15235326147) (lf 1925227) (lf 3441021))) (node (node (node (lf 1679533) (lf 139650862661696) (lf 1679533) (lf 1679533)) (lf 97318457409704) (lf 5302214727) (lf 140754200363192)) (node (lf 10268876937) (lf 106115288719541) (lf 1558297154224275482) (lf 3178773)) (node (lf 106113677893785) (lf 139101174472877) (lf 9445746397716005126304) (lf 3473749)) (node (lf 8560081976655523119240) (lf 116561924366530) (lf 1062978719843958954) (lf 109961363914776))) (node (node (node (lf 10403111059) (lf 138552693194836) (lf 10403111059) (lf 10403111059)) (lf 12550824099) (lf 53331750395977) (lf 25636626526)) (node (lf 120409073868947) (lf 136901614182553) (lf 121510733455517) (lf 3195173)) (node (lf 12013854883) (lf 12550856879) (lf 61029808365607) (lf 3309923)) (node (lf 129205167022243) (lf 1035941177416278210) (lf 1957999) (lf 123156577386536))) (node (node (node (lf 99516339626131) (lf 2064508) (lf 99516339626131) (lf 99516339626131)) (lf 846776247694688404) (lf 186922681647172) (lf 1157564759124410592)) (node (lf 12684894365) (lf 12550824091) (lf 69825498701903) (lf 3424567)) (node (lf 98967590576290) (lf 1441187618644951072) (lf 7047274569) (lf 3391859)) (node (lf 12685025453) (lf 58829979639883) (lf 131407411994799) (lf 128654940913716)))) (node (node (node (node (lf 1122313) (lf 128655343566906) (lf 1122313) (lf 1122313)) (lf 1958063) (lf 14027432139) (lf 1859763)) (node (lf 1253401) (lf 66524279136297) (lf 2039961) (lf 3227913)) (node (lf 1318945) (lf 68723570810909) (lf 17114587295) (lf 3375433)) (node (lf 1384489) (lf 1017924579749298371) (lf 13355938164705535475754) (lf 3359103))) (node (node (node (lf 1433759) (lf 1638472) (lf 1433759) (lf 1433759)) (lf 3959857203) (lf 14027448523) (lf 25502392380)) (node (lf 50029725442067) (lf 106115288719529) (lf 121510733373595) (lf 3211543)) (node (lf 1008911880453079192) (lf 7084401006900703232156) (lf 6913024035) (lf 3391835)) (node (lf 1400875) (lf 56630151028807) (lf 7315742797) (lf 1245208))) (node (node (node (lf 1220629) (lf 126458467762266) (lf 1220629) (lf 1220629)) (lf 11363464596172608782372) (lf 114912858317001) (lf 17249067231)) (node (lf 981886983952621714) (lf 1531963) (lf 139103322218701) (lf 3195179)) (node (lf 8338730055520019054755) (lf 17114292383) (lf 13208364209916567142438) (lf 3457383)) (node (lf 1417261) (lf 12101532530700077023300) (lf 7449960495) (lf 136350717116456))) (node (node (node (lf 117110136348821) (lf 138553901154406) (lf 117110136348821) (lf 117110136348821)) (lf 1396146674501828630) (lf 14832803989) (lf 3162371)) (node (lf 14832607389) (lf 1548349) (lf 12913153249393756454942) (lf 3440955)) (node (lf 56627600613411) (lf 17248559281) (lf 8121032777) (lf 3375481)) (node (lf 15906349229) (lf 120410282221763) (lf 140203773452463) (lf 102266795671606)))) (node (node (node (node (lf 145140367032329) (lf 116561118134336) (lf 145140367032329) (lf 145140367032329)) (lf 4362477615) (lf 14832738501) (lf 206716307046456)) (node (lf 10330428896601853558792) (lf 66524816023605) (lf 16711950537) (lf 3260685)) (node (lf 35736342732825) (lf 103916399665325) (lf 193520556818512) (lf 3162443)) (node (lf 97318121824421) (lf 46734412161093) (lf 130307900334283) (lf 3473791))) (node (node (node (lf 1543675923) (lf 138551887888456) (lf 1543675923) (lf 1543675923)) (lf 3959840787) (lf 16040714443) (lf 141304224522429)) (node (lf 10404224882845128286226) (lf 106115288703129) (lf 120960977551514) (lf 3490073)) (node (lf 2886000675) (lf 12953542831) (lf 15772475619) (lf 3342687)) (node (lf 10994736874783114616866) (lf 127007083520195) (lf 139104127639757) (lf 138548666662936))) (node (node (node (lf 29139004497941) (lf 1835104) (lf 29139004497941) (lf 29139004497941)) (lf 101716973740181) (lf 123159329751240) (lf 141304359002305)) (node (lf 4093878299) (lf 11584825526706189451290) (lf 9298167940976811344076) (lf 3309873)) (node (lf 1315075283132653602) (lf 1144019870952112302) (lf 131407143297191) (lf 3285391)) (node (lf 3288703013) (lf 15638012103) (lf 8523735119) (lf 102266661453876))) (node (node (node (lf 1237015) (lf 138555109113976) (lf 1237015) (lf 1237015)) (lf 12416639127) (lf 1826967) (lf 3227907)) (node (lf 6375612447) (lf 68723839311931) (lf 123710025195679) (lf 3375425)) (node (lf 56628540203047) (lf 9445602263833815416992) (lf 136904835915977) (lf 3473785)) (node (lf 7449485359) (lf 129206509461699) (lf 1144045712696787118) (lf 123157516910646))))) (node (node (node (node (node (lf 548883) (lf 138550679928886) (lf 548883) (lf 548883)) (lf 1450159) (lf 1053962173398221003) (lf 1657385143260282928)) (node (lf 10268893331) (lf 31339772813353) (lf 2040021) (lf 3416479)) (node (lf 1319071) (lf 68723570860061) (lf 140202833862815) (lf 3178821)) (node (lf 127005875314855) (lf 6644392003) (lf 136355080093864) (lf 3375485))) (node (node (node (lf 147339658756124) (lf 128655746220096) (lf 147339658756124) (lf 147339658756124)) (lf 11215908654132681343016) (lf 5436465227) (lf 141303956185273)) (node (lf 10268893321) (lf 66524816023593) (lf 1794139) (lf 3260687)) (node (lf 10625756967207516225564) (lf 106115557138605) (lf 17248821469) (lf 3375445)) (node (lf 128104984289445) (lf 117111747322053) (lf 1071986469458690250) (lf 100065759117336))) (node (node (node (lf 10134659219) (lf 126458065109076) (lf 10134659219) (lf 10134659219)) (lf 12550856883) (lf 1712209) (lf 2089087)) (node (lf 120409073885339) (lf 106115288604825) (lf 123709890977949) (lf 3178785)) (node (lf 12013838499) (lf 17114341559) (lf 1053968771877191842) (lf 3490145)) (node (lf 102816082649251) (lf 127007486173379) (lf 1135037413930401964) (lf 109962437656616))) (node (node (node (lf 10182981046451145187346) (lf 1884262) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 846777897163571364) (lf 6107586627) (lf 141304224751809)) (node (lf 10537361557) (lf 12685107355) (lf 53332690034767) (lf 3522869)) (node (lf 99517413531813) (lf 1581121) (lf 1071983720075411622) (lf 3457393)) (node (lf 12684992683) (lf 8560226109437932765320) (lf 110621361574202983892762670) (lf 123157382692916)))) (node (node (node (node (lf 1597587) (lf 123157785346106) (lf 1597587) (lf 1597587)) (lf 16040452267) (lf 7315529805) (lf 811059)) (node (lf 12282159251) (lf 35737953558553) (lf 1843353) (lf 3547567)) (node (lf 14966579355) (lf 68723839311917) (lf 140202699612367) (lf 3211591)) (node (lf 819750800968704162) (lf 13624729795) (lf 61030211084331) (lf 3473789))) (node (node (node (lf 13691617436) (lf 116561655005256) (lf 13691617436) (lf 13691617436)) (lf 105564995961004) (lf 6375989323) (lf 2072701)) (node (lf 6789122479188201341064) (lf 101717107974313) (lf 1558295504352788506) (lf 3227925)) (node (lf 123708011454617) (lf 139101174472861) (lf 1859683) (lf 3490133)) (node (lf 8560118005452542083208) (lf 116561924391109) (lf 1071985919098699946) (lf 116558433779736))) (node (node (node (lf 12013723795) (lf 139652204838996) (lf 12013723795) (lf 12013723795)) (lf 12550824083) (lf 5436448841) (lf 210015244632158)) (node (lf 837756402579759250) (lf 9150449853405433594024) (lf 139103053766861) (lf 3211559)) (node (lf 15235080355) (lf 12550856863) (lf 13208364209916567371846) (lf 3359079)) (node (lf 837765199746654370) (lf 1646665) (lf 7449960551) (lf 1376296))) (node (node (node (lf 117110136283283) (lf 2080894) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163456660) (lf 186922681647124) (lf 1157564759124213952)) (node (lf 14832378013) (lf 12550758555) (lf 69825498701855) (lf 3473719)) (node (lf 98967590600869) (lf 11806208974138999439392) (lf 7047274537) (lf 3424627)) (node (lf 15906250925) (lf 58829979607107) (lf 140203773485263) (lf 136351522422836)))) (node (node (node (node (lf 40134926082057) (lf 136351925076026) (lf 40134926082057) (lf 40134926082057)) (lf 1450033) (lf 13758980293) (lf 1851570)) (node (lf 18143619768341) (lf 66524279136281) (lf 15101239449) (lf 3178765)) (node (lf 35736342749209) (lf 95507501207548606221221916) (lf 9371954918371161129118) (lf 3408201)) (node (lf 89462576903014139050622984) (lf 1613893) (lf 13355938164705535279146) (lf 3383707))) (node (node (node (lf 1695903) (lf 126457259802696) (lf 1695903) (lf 1695903)) (lf 3959873587) (lf 16040730831) (lf 208915598770236)) (node (lf 50031738724379) (lf 101717107875993) (lf 122060556427466) (lf 3227927)) (node (lf 1335331) (lf 9298023808194401632412) (lf 7181459523) (lf 3440987)) (node (lf 58827831877675) (lf 1468216364308684866) (lf 7315742765) (lf 126454038577176))) (node (node (node (lf 29138736029715) (lf 128657491050586) (lf 29138736029715) (lf 29138736029715)) (lf 11363464596172608782356) (lf 123709085573321) (lf 140754603065566)) (node (lf 1286173) (lf 33539064487963) (lf 139103322218653) (lf 3260715)) (node (lf 1351717) (lf 17114259631) (lf 128108608643271) (lf 3359083)) (node (lf 3288703019) (lf 12101532530700077023240) (lf 8523735143) (lf 138549740404776))) (node (node (node (lf 810733705035423890) (lf 139653412798566) (lf 810733705035423890) (lf 810733705035423890)) (lf 11437233557518980268054) (lf 14295802005) (lf 3187075)) (node (lf 8117414157133615939732) (lf 35738222026805) (lf 15101321435) (lf 3522875)) (node (lf 56628540153895) (lf 17248559265) (lf 8121032745) (lf 3408249)) (node (lf 8707709976289488486564) (lf 129206375243971) (lf 1144045712696983758) (lf 105565330604086)))) (node (node (node (node (lf 11275534473) (lf 119859653066816) (lf 11275534473) (lf 11275534473)) (lf 35737416605737) (lf 15906480325) (lf 25233924152)) (node (lf 10330428900450345598984) (lf 31339638497305) (lf 15101141145) (lf 3326221)) (node (lf 53328528777241) (lf 103916399665309) (lf 193520556818464) (lf 3195211)) (node (lf 128104447402149) (lf 1459208065542299714) (lf 130307900334251) (lf 3506559))) (node (node (node (lf 1812111379) (lf 139651399532616) (lf 1812111379) (lf 1812111379)) (lf 12282405043) (lf 14966972615) (lf 140754468831452)) (node (lf 10404368998033204142098) (lf 136902151184565) (lf 122060489179290) (lf 3522841)) (node (lf 6644097059) (lf 12953542815) (lf 15504007363) (lf 3375457)) (node (lf 129204361732267) (lf 13893181639) (lf 139104127639725) (lf 139648178307096))) (node (node (node (lf 46731190542357) (lf 126458870415456) (lf 46731190542357) (lf 46731190542357)) (lf 99517816152213) (lf 123159329734856) (lf 141304358969569)) (node (lf 2214830101) (lf 1414163272303001642) (lf 8265136760400524181660) (lf 3375413)) (node (lf 1315079681447600162) (lf 1144019870952112286) (lf 1071984270166999238) (lf 3342703)) (node (lf 4094042157) (lf 13490512009) (lf 8523735087) (lf 105565196386356))) (node (node (lf 30238247673875) (lf 12282290327) (lf 1630359) (lf 3260675)) (node (lf 2080595991) (lf 33539064504365) (lf 15101321423) (lf 3408193)) (node (lf 10847144907794660253730) (lf 4765294659) (lf 136904835915945) (lf 3506553)) (node (lf 7449468971) (lf 129207314800843) (lf 1144045712428351662) (lf 1490998))))) (node (node (node (node (node (lf 548899) (lf 105565599039546) (lf 548899) (lf 548899)) (lf 16040468655) (lf 1053962173398212802) (lf 1657385142991847472)) (node (lf 10671562903) (lf 31339772813337) (lf 1745049) (lf 3449251)) (node (lf 14966595743) (lf 35738221977645) (lf 14967070927) (lf 3227973)) (node (lf 127005338427555) (lf 13356277955) (lf 128108541313192) (lf 3391869))) (node (node (node (lf 1417373) (lf 136352327729216) (lf 1417373) (lf 1417373)) (lf 106114751783081) (lf 6376005711) (lf 17249018041)) (node (lf 12416393367) (lf 66524816023577) (lf 52232909840411) (lf 3293455)) (node (lf 106113677910173) (lf 106115557138589) (lf 15101304993) (lf 3391829)) (node (lf 6789194545579406164104) (lf 112163609419970) (lf 1071986469458690218) (lf 102264782405656))) (node (node (node (lf 10403094675) (lf 128657088397396) (lf 10403094675) (lf 10403094675)) (lf 12282388643) (lf 5436465225) (lf 210015244632158)) (node (lf 120407194820755) (lf 136902151184553) (lf 121510733455565) (lf 3277089)) (node (lf 15235063971) (lf 17114341551) (lf 1892455) (lf 3514795)) (node (lf 129204361715875) (lf 15503777987) (lf 1135037413930401964) (lf 116559507521576))) (node (node (node (lf 86321931657363) (lf 1917034) (lf 86321931657363) (lf 86321931657363)) (lf 846777897163571348) (lf 12470404363979179180050) (lf 141304224555201)) (node (lf 12684861595) (lf 103916399648939) (lf 69825498701915) (lf 3359031)) (node (lf 94569275629730) (lf 1441187618913452080) (lf 1908841) (lf 3482023)) (node (lf 15906218155) (lf 1663051) (lf 140203773485287) (lf 1474612)))) (node (node (node (node (lf 1597603) (lf 1523770) (lf 1597603) (lf 1597603)) (lf 1433767) (lf 7315497029) (lf 679987)) (node (lf 12282224791) (lf 66524816023607) (lf 2040009) (lf 3383707)) (node (lf 1302679) (lf 68723839311901) (lf 140202699612319) (lf 3227975)) (node (lf 1035923583082487970) (lf 15235342531) (lf 61030076801067) (lf 3506557))) (node (node (node (lf 647199) (lf 119860189937736) (lf 647199) (lf 647199)) (lf 1466419) (lf 6375989319) (lf 25502392428)) (node (lf 1269787) (lf 101717107974297) (lf 122610379350219) (lf 3277077)) (node (lf 1008894837821505688) (lf 139100905971885) (lf 7181492323) (lf 3539285)) (node (lf 8560118009301034123400) (lf 1630279) (lf 1941613) (lf 119856968712216))) (node (node (node (lf 12013756563) (lf 123159932829786) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 6510223437) (lf 141304358887647)) (node (lf 981871590655615122) (lf 9150449853405433594008) (lf 139103053766813) (lf 3227943)) (node (lf 12013887651) (lf 17114292407) (lf 13208364209916567371814) (lf 3408231)) (node (lf 1053937981860438178) (lf 44535120453701) (lf 8523735147) (lf 126455112319016))) (node (node (node (lf 99516339658901) (lf 128658296356966) (lf 99516339658901) (lf 99516339658901)) (lf 1499191) (lf 186922681532436) (lf 1157564758855778496)) (node (lf 12684861589) (lf 102816351084699) (lf 69825364451407) (lf 3359035)) (node (lf 1368103) (lf 17248559293) (lf 66527500755017) (lf 3506547)) (node (lf 12684992677) (lf 12175328513094859710530) (lf 140203773485231) (lf 138550545711156)))) (node (node (node (node (lf 145138219417609) (lf 138550948364346) (lf 145138219417609) (lf 145138219417609)) (lf 35737416622121) (lf 14832738507) (lf 2039929)) (node (lf 10330320810210796666888) (lf 35737953542185) (lf 16711852233) (lf 3195149)) (node (lf 53328528793625) (lf 106115557187765) (lf 1843297) (lf 3424585)) (node (lf 89464347826477860678582308) (lf 46734143692867) (lf 13355929156955920744490) (lf 3408255))) (node (node (node (lf 1695919) (lf 128656283091016) (lf 1695919) (lf 1695919)) (lf 3691405347) (lf 13893198023) (lf 141304224653533)) (node (lf 50031738740763) (lf 136901614297257) (lf 122060556427418) (lf 3326231)) (node (lf 2617548835) (lf 9298023808193998979228) (lf 7181459491) (lf 3277151)) (node (lf 58827831894059) (lf 1468229558850871362) (lf 8389501005) (lf 128653061865496))) (node (node (node (lf 46730922074131) (lf 136354072559706) (lf 46730922074131) (lf 46730922074131)) (lf 11363446580124630417428) (lf 114912791199944) (lf 141304359002361)) (node (lf 2214830107) (lf 33539064422427) (lf 139103053717709) (lf 3309867)) (node (lf 29139809902627) (lf 17114259615) (lf 131407277777063) (lf 3391851)) (node (lf 3020251173) (lf 12101532530700077006856) (lf 7449927759) (lf 139649252048936))) (node (node (node (lf 954848893111279762) (lf 136355146301546) (lf 954848893111279762) (lf 954848893111279762)) (lf 1396146674501730326) (lf 120960574849172) (lf 3195139)) (node (lf 1302559) (lf 35738222026797) (lf 123710025195727) (lf 3277117)) (node (lf 56628003266595) (lf 141300197695649) (lf 7047028777) (lf 3424633)) (node (lf 1433647) (lf 129207314784459) (lf 1144045712696983726) (lf 116560447045686)))) (node (node (node (node (lf 13423018121) (lf 123158187999296) (lf 13423018121) (lf 13423018121)) (lf 3288703017) (lf 15906611405) (lf 206716307046456)) (node (lf 10330428900450345582600) (lf 66524279119913) (lf 16711950489) (lf 3162383)) (node (lf 53330676293661) (lf 139100906021045) (lf 1585320401457250336) (lf 3342667)) (node (lf 128104984289447) (lf 1459212463857246274) (lf 130307900137643) (lf 3539327))) (node (node (node (lf 3422724115) (lf 119860995244116) (lf 3422724115) (lf 3422724115)) (lf 12550840499) (lf 16040714439) (lf 140754468831420)) (node (lf 120407194837147) (lf 101716973658265) (lf 123709890978005) (lf 3195163)) (node (lf 6644129827) (lf 17114341563) (lf 15504007331) (lf 3408225)) (node (lf 102815948431523) (lf 127007486189767) (lf 138554371817676) (lf 98967321215016))) (node (node (node (lf 46732801155093) (lf 128657893703776) (lf 46732801155093) (lf 46732801155093)) (lf 103916265447573) (lf 6107603027) (lf 141304358969537)) (node (lf 4093911069) (lf 1414163272303001626) (lf 9298167940976811344028) (lf 3391797)) (node (lf 95119098552483) (lf 1144019870952046750) (lf 1071984270166999206) (lf 3375473)) (node (lf 7315267629) (lf 15638012101) (lf 69826438324327) (lf 109963242962996))) (node (node (lf 1252017190694215698) (lf 828762948696850582) (lf 14899789974) (lf 3293443)) (node (lf 6375596059) (lf 33539064504349) (lf 17114603743) (lf 3440961)) (node (lf 100616656707747) (lf 5033730115) (lf 128108608430249) (lf 3539321)) (node (lf 7449468967) (lf 129207314768067) (lf 7449976913) (lf 126456051843126))))) (node (node (node (node (node (lf 141841429446674) (lf 109963645616186) (lf 141841429446674) (lf 141841429446674)) (lf 11745452199) (lf 1679437) (lf 1657384043480219696)) (node (lf 12282175639) (lf 66524279136309) (lf 1843401) (lf 3482023)) (node (lf 10671579287) (lf 35738221977629) (lf 17114587355) (lf 3342661)) (node (lf 127005875298467) (lf 13624713411) (lf 136355079848104) (lf 3416479))) (node (node (node (lf 1679517) (lf 138551351017536) (lf 1679517) (lf 1679517)) (lf 106114751766697) (lf 7449747535) (lf 16712016057)) (node (lf 88520954912905) (lf 66524279021593) (lf 1558297154224275530) (lf 3326223)) (node (lf 106113677910169) (lf 139101174472885) (lf 17248821409) (lf 3424597)) (node (lf 8560118009301034123428) (lf 116561655931074) (lf 1071986469458493610) (lf 105563317338136))) (node (node (node (lf 12013707411) (lf 136353669906516) (lf 12013707411) (lf 12013707411)) (lf 12282388627) (lf 6510223439) (lf 25636626542)) (node (lf 120409073901723) (lf 136902151184537) (lf 139103053766869) (lf 3178789)) (node (lf 11476983971) (lf 17114341535) (lf 57731273482279) (lf 3539297)) (node (lf 129205167055019) (lf 15503843527) (lf 138554371571884) (lf 119858042454056))) (node (node (node (lf 99516071190675) (lf 2031736) (lf 99516071190675) (lf 99516071190675)) (lf 828761849185206420) (lf 1744981) (lf 141303956119745)) (node (lf 14832345243) (lf 12550824107) (lf 53332690034719) (lf 3408183)) (node (lf 98967322140834) (lf 1441187618913452064) (lf 8121032807) (lf 3359091)) (node (lf 11879686309) (lf 58829979623499) (lf 131407411994831) (lf 126455917625396)))) (node (node (node (node (lf 13020446866) (lf 126456320278586) (lf 13020446866) (lf 13020446866)) (lf 16040452263) (lf 12249124497688531386436) (lf 203416228479026)) (node (lf 819742003801809042) (lf 31339772715033) (lf 1646745) (lf 3178761)) (node (lf 1826975) (lf 68723570810925) (lf 17114587343) (lf 3342663)) (node (lf 1035927981531652258) (lf 15235375299) (lf 13355938164705535475786) (lf 3539325))) (node (node (node (lf 148439304618014) (lf 123158724870216) (lf 148439304618014) (lf 148439304618014)) (lf 3691421747) (lf 7449862223) (lf 208915598770236)) (node (lf 50029859676187) (lf 136901614297269) (lf 122610379350171) (lf 3162391)) (node (lf 1008911880453079196) (lf 139100905971869) (lf 6913024067) (lf 3359067)) (node (lf 8560118009301034107016) (lf 56629748359235) (lf 8389501035) (lf 123155503644696))) (node (node (node (lf 801725406134829203) (lf 1785946) (lf 801725406134829203) (lf 801725406134829203)) (lf 33538661834773) (lf 6510223433) (lf 17249067247)) (node (lf 981886983952629915) (lf 9150449853405433495704) (lf 139103322218709) (lf 3457321)) (node (lf 15235113123) (lf 17114292399) (lf 13208337187768711561254) (lf 3424615)) (node (lf 1053944579064422562) (lf 40136939708425) (lf 7449960527) (lf 128654135607336))) (node (node (node (lf 117110136316053) (lf 136354877866086) (lf 117110136316053) (lf 117110136316053)) (lf 1396146674501828646) (lf 14832804037) (lf 1157563659344150720)) (node (lf 14832345237) (lf 846779546229620890) (lf 69825364451359) (lf 3391803)) (node (lf 30239321546787) (lf 17248559289) (lf 66527500754985) (lf 3252619)) (node (lf 15906218149) (lf 120410416455883) (lf 140203773452495) (lf 139650057355316)))) (node (node (node (node (lf 145140366901257) (lf 109964048269376) (lf 145140366901257) (lf 145140366901257)) (lf 3288719401) (lf 15906480331) (lf 25233924200)) (node (lf 10330428900450345598996) (lf 35737953542169) (lf 16711852185) (lf 3244301)) (node (lf 53330676293663) (lf 139101174472891) (lf 53332689952801) (lf 3457353)) (node (lf 89464347826474012186542088) (lf 46734412128323) (lf 131407546245323) (lf 3441023))) (node (node (node (lf 13825851550) (lf 136352864600136) (lf 13825851550) (lf 13825851550)) (lf 3959840803) (lf 14966972619) (lf 141304224653501)) (node (lf 50031738707987) (lf 106115288703145) (lf 999920078253801626) (lf 3424537)) (node (lf 2885984291) (lf 12953542839) (lf 13060772241828601151522) (lf 3318163)) (node (lf 58827831861283) (lf 13490512067) (lf 8389500973) (lf 136349643374616))) (node (node (node (lf 46732801122323) (lf 139652607492186) (lf 46732801122323) (lf 46732801122323)) (lf 11363464594523139899412) (lf 123159329751244) (lf 141304359002337)) (node (lf 1946378261) (lf 32439015923739) (lf 139103053717661) (lf 3457327)) (node (lf 29140078370853) (lf 864793395251757214) (lf 128108608413863) (lf 3457387)) (node (lf 4094009387) (lf 128106595147973) (lf 7449927727) (lf 100067638165556))) (node (node (node (lf 954862087519273109) (lf 138554169589866) (lf 954862087519273109) (lf 954862087519273109)) (lf 1396146124410372118) (lf 1827015) (lf 3219847)) (node (lf 2214846491) (lf 35738222026781) (lf 140202833862875) (lf 3350935)) (node (lf 56628540137507) (lf 141300197630113) (lf 66527500509225) (lf 3449251)) (node (lf 3288719403) (lf 120410416439491) (lf 1076488969238724782) (lf 119858981978166)))) (node (node (node (node (lf 368669) (lf 1572928) (lf 368669) (lf 368669)) (lf 4362477613) (lf 8707854109071898132676) (lf 206716307046456)) (node (lf 88520954929301) (lf 66524279119897) (lf 16711753881) (lf 3211535)) (node (lf 53330676293657) (lf 139100906021037) (lf 193520556703776) (lf 3391821)) (node (lf 128105521160359) (lf 117111478853827) (lf 131407411962059) (lf 92369177608216))) (node (node (node (lf 1812127763) (lf 123159530176596) (lf 1812127763) (lf 1812127763)) (lf 12148170915) (lf 16040845519) (lf 140754468700348)) (node (lf 102814874558611) (lf 136901614280873) (lf 123709890977997) (lf 3244315)) (node (lf 11208532131) (lf 12953510063) (lf 15772442819) (lf 3440993)) (node (lf 129204227498147) (lf 15503794375) (lf 138554371817644) (lf 100066832859176))) (node (node (node (lf 46732801187861) (lf 136354475212896) (lf 46732801187861) (lf 46732801187861)) (lf 101716973625493) (lf 5704933443) (lf 141304358772929)) (node (lf 4093878293) (lf 11584825526706189451290) (lf 9298167940976408625308) (lf 3424565)) (node (lf 99517145063587) (lf 1144019870683611294) (lf 1044962122311188646) (lf 3408241)) (node (lf 7315365933) (lf 15638077641) (lf 69826438291535) (lf 116560312827956))) (node (node (lf 1252030385236402194) (lf 1515577) (lf 1843413) (lf 3326211)) (node (lf 6375596055) (lf 68723570860085) (lf 15101321375) (lf 3522881)) (node (lf 127004935774371) (lf 5570601027) (lf 136904835670185) (lf 3187075)) (node (lf 11142328842871013457958) (lf 981897982156300482) (lf 1657385143260479568) (lf 128655075131446))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x218a43dc0e30055 0x1f6a43ec8670ace 0x1f5a43fc287051a 0x220643f87f30532) (w 0x1fca441c2a30f7d 0x159c30b48858532 0x22260c1855e910f 0x168a445c5670c31)) (q (w 0x1e22446c389070e 0x2246316888f8d0a 0x1a7a449c69f005d 0x1c01786750f02) (w 0x225e0bb8179112b 0x222244cc3f70721 0x142c25948898c22 0xaa44ec3fb1137))) (q (q (w 0x1b9244fc5bb0b72 0x228e3b888a18f26 0x1dfc34948a584de 0x229e00380230ce2) (w 0x22a629f8541001d 0x22ae29f83fd0b51 0x1532456c671000d 0x19dc34a48af8b96)) (q (w 0x1a5634f86778046 0x3a458c3f50055 0xaa459c2490496 0x227a45ac321063e) (w 0x132c01548b78642 0x22ee34687229173 0xda45ec5390c25 0x9ba286c50d0a16)))) (q (q (q (w 0x32425a48bf82e6 0x1d463b287509183 0x1bae137854d0dd6 0xda461c7870ee5) (w 0x18ea462c351069e 0x105c25c48c7882e 0xff40e4800e9193 0x233610880369197)) (q (w 0x16aa3a9c7930ea5 0x10f446648cf8392 0x1c643bf870291a3 0xd9c049827091a7) (w 0x1b6c37c86e904a6 0x1e443cb868d0d0a 0x105446348d5845e 0x235e22e860e918f))) (q (q (w 0x1d2a191c3230055 0x1d6436948d98f26 0x18f246dc6c10da7 0x237e32c88dd864e) (w 0x238611d82af04f9 0x1c32461c8c30db9 0x238e350870d8ede 0x1e5a472c3bf0abd)) (q (w 0x1de430f48e78eee 0x18ea474c6cf0d0e 0x1a3437648eb8cb2 0x1b363b786cc8ddb) (w 0x1d82476c50708f9 0x1dc2477c7750eee 0x1e4c3c848f191b2 0x191c47ac77111e7))))) (q (q (q (q (w 0x23e63c3872491ef 0x1b8639587450dc1 0xaa344c6890e55 0x1dcc30d48fb8652) (w 0x23fe39288fd8d06 0x12d2371c68b0dc5 0x23f436e4901897a 0x1a343c8864691fb)) (q (w 0x2416284847c9207 0x19220cbc8e9032d 0x1a0c3a648e989ca 0x241e15d86288e9b) (w 0x242634187850c61 0x1dcc485c7870f09 0x18a2487c631121b 0x12ea488c57b058a))) (q (q (w 0x1d9a489c50507f6 0x245630786db0f26 0x18c2343c6870d9d 0x1e4432446cf85f2) (w 0x23d4324468d8d1a 0x1af248cc61b122f 0x2ec34f86bd8f02 0x143c01b469f805e)) (q (w 0x192421786469237 0x1dd43bb86fc923b 0x24863428774923f 0x1b9637287930df1) (w 0x23da473c8e70c8d 0x1ae2491c88b0ba6 0x1e1c36e46b98e8a 0x109e21386448dbb)))) (q (q (q (w 0x1e42492c6dd0df5 0x1a1439f48bb9176 0x249e10680368d0b 0x1914494c8f30e75) (w 0x24b61df855a9257 0x143c497c5ef0ca5 0x24ce0c1855c9263 0x1b7a49ac88f0e4d)) (q (w 0x8341ae488f911e 0x24e62ef8644926f 0x1cf249dc3270c7d 0x1c42392c7250f0e) (w 0xb72388c74b0f26 0x1a04353474b85fe 0x1a9e39c8681805e 0x1ce611e831504c5))) (q (q (w 0x1912213c425084d 0x23cc3c148bb9176 0x156a49fc62d127b 0xb0431449418a72) (w 0x251647c87729287 0x185a4a3c16d0ac5 0x1d9438b494991ee 0x1e5c49086168e2f)) (q (w 0x2536146861a9297 0x156a4a7c227035d 0xc9c1324951877a 0x22e626688b892a7) (w 0x255614d80130139 0x18ec31e83291171 0x2566195863e92af 0x256e41885750f95)))))) (q (q (q (q (q (w 0x17124aec48910b1 0x171620e802b09a6 0x257e329834711a1 0x6b247dc32b11f5) (w 0x12c04749618306 0x240e481878292c7 0x104c1d449658c62 0x1dfc38c4967870e)) (q (w 0xfac1f388a68e33 0x25ae02e825292d3 0x11aa4b6c3090c61 0x22b24b7c77b0d12) (w 0x17423546738ce6 0x22464488774915b 0x8a4b8c29f0c35 0xbcc12846938d26))) (q (q (w 0x94a4b9c2990462 0x1774323497580b2 0x25e6117827092ef 0x19d234ac695005d) (w 0x1c36586758f02 0x9bc47386e88d97 0x228e451827091cf 0x15324bdc5ad0c81)) (q (w 0x113c303497d8bba 0x260622785fe92ff 0x152a4c1c23304e1 0x1a2c37f49858bba) (w 0x1bfe2a186128d17 0x12ca4c3c4010975 0x130431f49898802 0x26360c3855e9317)))) (q (q (q (w 0x18a24c7c1870ac5 0xad413e4991857e 0x13842e486529327 0x265e2e68644932b) (w 0x146a4ccc2210c01 0x1a143ba499b823e 0x2400585428d0b 0x2676152861a8eeb)) (q (w 0x1d3a47fc8ff08d5 0x26863cb899f8eee 0x1e5c374c7770dd1 0x1da24d1c64904de) (w 0x5cc307854d0e9a 0x269622785188e9b 0x9524d3c1730a99 0x1a1430b49a980ba))) (q (q (w 0x238e471802e9357 0xb3a4d6c7750c25 0x942165c2cb00de 0x26ac4d249af845e) (w 0x14b42a549ab8ae2 0x242c39e49b18b96 0x18624dac6311367 0x24f432249b79122)) (q (w 0x26ee49e86309373 0x1d724dec5fb0b45 0x1e0a3c8c7910f26 0x1e1431649bf91b2) (w 0xbfc31846838d06 0x270617285a88f0b 0xff445582ed0975 0x270e486863285db))))) (q (q (q (q (w 0x271600580c9130d 0x1d0a4e3c5af0c59 0x1a1430f47438e8a 0x2726494851a8d0b) (w 0x1872350c6a1005d 0x90430949cb8ee6 0x185c4a28468939b 0x1d8e3b28762928b)) (q (w 0x273e32488f50c31 0x185c4e8c8f50c89 0x2756459861293a7 0x2c1e2808f08f9) (w 0x276602680ca93af 0x261e0058049130d 0x1c524edc07908f9 0x168425d47158eee))) (q (q (w 0x1ade3bb86b68b43 0x194a4eec2430c25 0x1ddc39349df8bca 0x278632a86528e4f) (w 0x19ba4f1c23104a1 0x21024f2c653067a 0xe1c20049e78906 0x1a763bf869c93d3)) (q (w 0x11f24f5c0e50971 0xd5401b49ed821a 0x8c411787f093df 0x27ce1a9803693e3) (w 0xda4fac0e50055 0x144401b49f7868e 0x235c3a2876c93f3 0x249c2b0472b8e56)))) (q (q (q (w 0x1cac235474588ee 0x14b4375472b80ba 0x235e1e685188dd7 0x11743b4c7690c1d) (w 0x8cc13749fb8f0e 0x1d24ffc28913fb 0x2806133826301da 0x172c2b485af0bfd)) (q (w 0xa41984a03889e 0x134c0154a05804e 0x13540154a0789a2 0x14f44c64a0989ae) (w 0xd6c0188358931b 0x394463802a86b3 0xd6e25a84b303e2 0x1702505c4c70c7e))) (q (q (w 0xb72506c027004a 0x1d3c2a64a0f8466 0x1dfc384474f8eee 0x16f401485be8e13) (w 0x16fe2d685a48b7b 0x18bc508c90b0ebd 0x4fc0b44a138c02 0x285e2d78844942b)) (q (w 0x19124e9c4e513a5 0x14c42a64a198bba 0x4140964a1b82ee 0x28760a08168820b) (w 0x1c1250fc3170c79 0x138423e47058ede 0x19d633a80069443 0x18ba139c9db04e5))))))) (q (q (q (q (q (q (w 0xc441294a238b5e 0x13ac324405980b2 0x289e0fe826e944b 0xe72188c3110c61) (w 0x28a61e983d506f6 0xba515c1e50399 0x1e1c3aa469d8d3a 0x1b7e3bb86de8eab)) (q (w 0x186a2cec59d0971 0x28be3c48a2d9242 0x1d5a518c9c30c35 0x24a428e47578eca) (w 0x28d61fd84409467 0xfec29c85e70b45 0x28e61e38562946f 0x3c426f80290669))) (q (q (w 0x47c14b8366866b 0x19c43bf86c69477 0x14bc298800702b2 0x27a620989e88ce3) (w 0x287a51ec2bb0e71 0x78450e4a1f8cc6 0x26b602689ac943b 0x233a46ac28511a9)) (q (w 0x19e400348cf8a82 0x19ee33d80068cf3 0x1a33ec67d000d 0x1a6401140078cfe) (w 0x1a5e34b80228cff 0xba011c69b0045 0x1a9401746998d46 0x7fe36b81fe805f)))) (q (q (q (w 0x1192207c71f081d 0x1d2429b44658e42 0x1a6e3b3860e8a6f 0x183a351c76b0c1d) (w 0x1d940ff460f8eda 0x1a9638086ba83ff 0x1cba35dc7010de5 0x1e4c34d46d78f26)) (q (w 0x1bbe3c386ee8d37 0x103a379c7870e61 0x1e1c3b4440f8f0e 0x1a8e3bb86a28e03) (w 0x1b22357c77f0d5d 0x1e0436846c98f02 0x1c6e3c0871a8da3 0x1a42232c78108c9))) (q (q (w 0x1dbc35546918ede 0x1ace3b786b28d57 0x19ea33cc76f0cf1 0x1d6433f467b8eb2) (w 0x1a663ac86988cff 0xba33ec7370cf9 0x1bdc35a402f8e6e 0x1e37b80068d6b)) (q (w 0xd92011c6f70045 0xa240b9826f0dca 0x91c00746e58466 0x47c150836a8def) (w 0x168c0f285aa8e3f 0x1cbe14483648e43 0x99c13281ed02c9 0x186239bc06b0e63))))) (q (q (q (q (w 0x1c842e347498ae6 0x9c06547598b46 0x1d9e3c287e48ecb 0x1cde00482410e6d) (w 0x1da61c383a10eb1 0x21923b5c0cb0971 0xa243d1476d8b5e 0xa2c3cf476f8542)) (q (w 0x5923b7c76f0f7e 0x1dde132826b047e 0x8fc309814504c5 0x1e062b988668eff) (w 0x184a3c3c53b0ab5 0x8fc30947938a7e 0x14ec0074a3f8a82 0x42c0654a418a7a))) (q (q (w 0x29162e5858e9487 0x3a4bec52d12f9 0x10dc1c84a478a7a 0x1c840e54a498876) (w 0xd421b8a4b8b56 0x293e0c28562949b 0x294614982910f3d 0x29443df82a70f45)) (q (w 0x1c4192826494a3 0x1134223869494a7 0x295e28789f894ab 0x1efa52cc1bb0b4d) (w 0x1f5a52dc7bd050e 0x296e52d8291053a 0x29763e0829d0fb5 0x297415182990f79)))) (q (q (q (w 0x297e35e889294bb 0x1b12530c6c30241 0x1e52531c1210cfe 0x299e3248a658e02) (w 0x227a534c6b30d41 0x18ec31f8a6b8656 0xe6c003870694db 0x1b9611086e494df)) (q (w 0x135444f88fb0c79 0x1ab2538ca6d09ae 0x85c30246ad8cf6 0x88414a836494e7) (w 0x29de345879c94eb 0x269253cc0f109b5 0x20d2495c5d31256 0x5cc4be4a7b889e))) (q (q (w 0xbec0ab825092fb 0x29fe110836494fb 0x186a53aca750fa1 0x112428c4a81853a) (w 0x2a164e886189507 0x1c02543c1210a3d 0x2a2e2998a8988c6 0x20c24e7c29d139d)) (q (w 0x12044e78a8d8aee 0x2a3e272884e939f 0x120c43349cf939e 0x17fa4e7c9cf1523) (w 0x21aa549c44f0b9a 0xed24e7c7cb139e 0x273c3f24a9586f6 0x12443d849cf90b2)))))) (q (q (q (q (q (w 0x210422e88ad152f 0x19ca54cc7970e4e 0x213a54dc45f08c2 0x191a54cc8671532) (w 0x2a3c3244a9d8ba6 0xa7448c4a999532 0x29f2550c7cb153f 0x2a8e14e8a7d8462)) (q (w 0x273c54c8a8f1541 0x174c42d49cf90d6 0x1f944e788589533 0xac1c389ea939f) (w 0x11d424a841b074a 0x290a24ac1f1098e 0x231c25c8a43808a 0x282c24a80ed0056))) (q (q (w 0x131c31f863b03e2 0x125621b89e881db 0x18f2550c2d101d9 0xd6c31d4aa5913e) (w 0x1aac350435b8c7e 0xec06a821500c6 0xb741b28a3b06ce 0x7ec34f40d584a6)) (q (w 0x21a455088408d3f 0x13843244aa1939e 0x11d2553c4c706b6 0x231c20d84b91486) (w 0x28b452e832b11f6 0x1f441ad8aa70f2e 0x131c31f863b05a2 0x28b651688668657)))) (q (q (q (w 0x13845054a438f2e 0x131c31d8a430c92 0x290e14e88669417 0x352195c32b1416) (w 0x210206ac23105e6 0x352195c86b0656 0x1df436e86ef0d16 0x4c1ea40d58ee6)) (q (w 0xb7c01d80ba9417 0xb7e35e86d10372 0xb72232c4650e01 0x21a252ec25301ae) (w 0xcae4e78aa10656 0xec05d81f714bd 0xb7416d825306ca 0x1e5c36f823105e6))) (q (q (w 0x1e7434587950dde 0x2a8602f825294bf 0xd9a553c23105fa 0x1692554c2f3022e) (w 0x94a555c541037e 0x249602e8a3b124a 0x19e422f85330d45 0x1afc36086d30372)) (q (w 0x554369c0570176 0xb7416d82150436 0xbcc1b289e304a6 0x86e36f8aa70462) (w 0x18042ff821714a9 0x86c40f42178b5a 0x1e54377879d0d16 0x2aa440f421b8f2e))))) (q (q (q (q (w 0x20c2556c79d0d16 0x1d0c4d28aaf891a 0x2a5a558c6450f36 0x297c40f4ab380ba) (w 0x1e5c36f8aa70946 0x85c246895a94bf 0x25662668958842f 0x2a9c52f821712ad)) (q (w 0x1e5c3cc86df0ec6 0x55c55884e909d6 0x18f252fc6470f96 0x29f44f182f1042e) (w 0x1e6436f8763154e 0x13ac52f86470f2e 0x86a10bc7cb1562 0x1734432421b8946))) (q (q (w 0x256455ac89f14bf 0x2ab410d4ab792ae 0x236c0dc421b956e 0x2acc12948db8176) (w 0x2ab631e82f10462 0x1b7437d8a3b152d 0x207c31e82f1155a 0xd6c2668ab4955b)) (q (w 0x86c32484e1155a 0xbcc40f421b956e 0x86e10d87ca955b 0x85a55ac5390b49) (w 0x113c41842178436 0xa6c54b421b8bfe 0x1b4a10bc2170f96 0x278c1298215026e)))) (q (q (q (w 0x2aa41b282dd05b6 0x1a2c3ca86ef05e6 0x29f455382310f3a 0x2092369c7970dbe) (w 0x1e5c49086d30c36 0x2ade21385188da7 0x2ae625186d30c91 0xb6a55dc61b10cd)) (q (w 0x1bc455ec2dd0d3e 0x2a9c1298057145a 0x2afe17982310946 0x2afc371877d1575) (w 0x2aee3778abc8dc7 0x2af63db861b0ee6 0x9c45138a6900f9 0x29a455d86e694d3))) (q (q (w 0x8c4553825300ae 0x29a401f82dc9577 0x1b6c45086ed04e2 0x191a36dc2311576) (w 0x13ac27486d30dc6 0x128c10b87cb1572 0x117c1cb84688da7 0x118402b88fe8dc7)) (q (w 0x1b4e369881e9573 0x1a4c3718ab90cf1 0xb82371c69d0d42 0x1b0435080bb03f6) (w 0x1c0233dc67b0cf2 0x117c2348abb8702 0x5541188ab90cf6 0x1b7455386ef11f2)))))))) (q (q (q (q (q (q (q (w 0x13a427586470ee6 0x186c3b888f30c92 0x1dcc47c86e28cf7 0x19ec43346e38c36) (w 0x1a4400b4abf8946 0x65405d85770d7e 0x7ec0fe819305c2 0x113428f401783f2)) (q (w 0x1a7436186930242 0x13ac27480170327 0x1a1c37786470c92 0x1d0c3b888f30ef2) (w 0x15c53e8aa70ef6 0x1dcc36e825500ba 0x219c00bc2310c36 0x1b4c1b187cb157e))) (q (q (w 0xda0cac2170946 0x141401b41f9878e 0x85c521468788fa 0x1bda0cac7cb032a) (w 0xbcc4924217848a 0x6560ca886a8da7 0x1bde4ac889f12ad 0x6561958195139d)) (q (w 0xda195c67b12e5 0x273e2828925867e 0xde2521c1470395 0x19d2088c1110426) (w 0x21a255fc45f08c2 0x2720cac859032a 0x174c3f34ac180b6 0x6560ca87e49587)))) (q (q (q (w 0x11aa55bc4e9156d 0x2afa562c46100ae 0x17c12b846b02aa 0x224c35e8ac50176) (w 0x1b7c393823105fe 0x2ea563c7850f12 0x8c4553825300ae 0x1f2c2518ac69593)) (q (w 0x95a563c4e909d6 0x16340dc4acb80be 0x19240fd8ac6959b 0x23cc16e82db0c8e) (w 0xbfc3c287830dda 0x2b2416e4ac78462 0x1e243c186df0dda 0x1a6436087850462))) (q (q (w 0x15c12b4acf85fe 0x6e400f81570176 0xb7416d813d0b1a 0x1e0c36f86a30dda) (w 0x216200fc2310f12 0x15e4358195158e 0x1e220abc8fd1545 0x12443d54257945a)) (q (w 0x191c029869e8b1b 0x23cc12982dd05b6 0x1e243c186df0dda 0x13ac11882ff0f0a) (w 0x223c02c405389d2 0x1bb452e40598622 0xc443c487830dbe 0x1aac0298062945b))))) (q (q (q (q (w 0xec27580bb0d7e 0x23cc12982dd0c92 0x1e243c186df0dda 0x8c417f8a2c80c7) (w 0x1aac03187848d57 0x18e251823105fe 0x2a42516c4850f6d 0x18e4208063053a)) (q (w 0x1a7a52ec4830fa1 0xb7416d86470076 0x1b7c37688f304a6 0x13a43c287890f06) (w 0x1aac11882ff09d6 0x1aae48587848d3f 0x2b463248ac78f2a 0x12143cf469f8d3e))) (q (q (w 0x1a7c52e829f15a7 0x128c0ca80630f8a 0x15e435885900ae 0x18e07d803f0175) (w 0x2b3a34fc4e515a1 0x192448e81fb09d6 0x1bb447982db0c8e 0x1a7c41e87850f06)) (q (w 0x20c252ec23105fe 0x1e12567c7b1091e 0x119c4f3425784ae 0x1a7406d8a6095ab) (w 0x297456a825681b7 0x95e42c8057032a 0x29763e4869f0f8d 0x1a7c42a84910f59)))) (q (q (q (w 0x217c24887ae94c3 0x65414e829b14c2 0x65452e825700ae 0xd9a02bc86b00ae) (w 0x95e17c8195823e 0x5cc452c8a50c31 0x3140074a5d8ade 0x15e02b87e494c3)) (q (w 0x55a543c6c3150d 0xe2c0074157853a 0x186c4618aa695ab 0x19ec00b4ad7853a) (w 0x1a745434017853a 0x5c41b85db089e 0x13a427584a3091e 0x2b243708ac4950f))) (q (q (w 0x85444986bd0176 0xbcc14a836505ba 0x13ac2518231150e 0x1cfc37e86f109d2) (w 0x5c1798abc842b 0x8543db829d1572 0x13a427584a30462 0xf2455a8400842b)) (q (w 0x132c1c58435091e 0x12d425d847d0c6a 0x1edc0d880ad010e 0x2b5c16d82dd10f2) (w 0x8c4378821505fa 0x219a10ac5c909c2 0x191c10a89211502 0x169210ac84100ae)))))) (q (q (q (q (q (w 0x85432446f18362 0x1c5c00a83d2842b 0x185c34e87790d1e 0x191c22785710bb6) (w 0x11f424783ad0f86 0x138427584e9010e 0x8543e886490f3e 0x1b7433d8254842b)) (q (w 0xa6c11889710ee6 0x19ee251886700ba 0x25d2369c2310da5 0x21024bac23105fa) (w 0x85610a87cb0cf6 0x1dcc36e832b002d 0x29a200bc29d1502 0x1cfc39386e9158a))) (q (q (w 0x295436181210a3e 0xbf417d85db0d3a 0xa0c32386db05e6 0x128c11880171002) (w 0x48642084e909d6 0x173405d81b905c1 0x5bc44986bd0da2 0x9c44fe8a2700f6)) (q (w 0x1b7437788a112ea 0x55c32387730ee2 0x19ec42387f512e2 0x128c11881210536) (w 0x2afa03dc4e909d6 0x22b44498255026a 0x29a44fe8a2700ba 0x1dc447c86dd1142)))) (q (q (q (w 0x186c3238ab90ee6 0x1f443e287bf14b6 0x8c427584e900f6 0x6e203dc2150c92) (w 0x5c42a41218da2 0x192427287c7107a 0x64a00bc85900f6 0xb7417082fd03f6)) (q (w 0x119c11880d50c8e 0x1bbc0ab84e909d6 0x2a043b9877b0e86 0x12d40568ad3053a) (w 0x1ee203dc4e1098e 0x1eb203dc07b090a 0x5c272807b090a 0x35644f864080f7))) (q (q (w 0x4002813d08c9 0x173444986d10372 0x13a427584e508ce 0x12d405682e103f6) (w 0x1bbc2708231098e 0xf4c54a83d4826b 0x1c34416816f8026 0x176c52a86a10902)) (q (w 0x191c09a85730ba6 0x13ac272801702ae 0x25d43bc871709d2 0xa7c30d87730dba) (w 0x15c4303413580f6 0x1b642d684490446 0x224c01786410cee 0x75c0fd82f105e6))))) (q (q (q (q (w 0x1f0c32382e105ba 0x131c25a8481015a 0x5c11881350f8e 0x13a427584e509c2) (w 0x25d43bc87630dde 0xa7c30d87730dba 0x1bea03dc86900f6 0xbcc51d82dd0dde)) (q (w 0x38c23a41358462 0x23ec320889f074a 0x21d41fa83fd0902 0x28b409a88250b9a) (w 0x12cc25a80ad0c8e 0x1ec43c8855098e 0x5e00b84e109ca 0x1ee071804500e5))) (q (q (w 0x4d6431894110c9 0x19220abc4811061 0x42c25c4017802e 0x8562ba8a0a8327) (w 0x12a2111c39f001d 0x150430942558166 0x17fa17ec2450507 0x2162195c44b0b62)) (q (w 0x24845404017802e 0x5e3e580170f2e 0x219a224c2f31475 0x113c10a4017802e) (w 0x91e1238612842b 0x7e2225c3c5001d 0x28bc3c24465867e 0x1b0e35587728cf7)))) (q (q (q (w 0x1f2a00bc67b002d 0x219c00b86d9853a 0x64e0c984b2802f 0x1b6e1c283d70749) (w 0x12ca3e8c663103d 0xe541da4a2d8c6a 0x224a543ca0b07a6 0x13942ed85cd05be)) (q (w 0x247406b815501fa 0x29f416e86490c8e 0x1bbc479825313c6 0x1bf437d86f90dbe) (w 0xbcc14a822106ca 0xb7e1188663103e 0x2a1a54ac5791259 0xb7c4344a878026))) (q (q (w 0x15e3e5801700ae 0x218a16fc2970da5 0x120c00b46d38ba6 0x1642728052956b) (w 0x94a029c2310536 0x14c3244059911e 0x2b2a029c58d158e 0x118455f80bb02aa)) (q (w 0x224c36a86c1003e 0x1e2436f802f0d32 0x1bb416d81fb05ba 0x23cc32382310f06) (w 0x13a402987850f06 0x1a7c17f8ad109d6 0x1f2c02b8017156a 0x224c2e68120802f))))))) (q (q (q (q (q (q (w 0x191c0aa80fd03f6 0x5c42c401f923a 0x14e01c807c802f 0x11a200bc01710d5) (w 0x10342ff405788ba 0x1a2c3a3407d889a 0x48634886968177 0x1f920aac07b08e9)) (q (w 0x104c1d24017802e 0x15322c6c38703f7 0x24920b8c53102e2 0x47c1b4469f8682) (w 0x22c007488f8542 0x2ad62db862e924b 0x8743034abd8602 0xe743828696843b))) (q (q (w 0x2afe18186308c0f 0x1a4c563c5b50c59 0x2b2e55e8ac9957e 0x21a2568c2a104ad) (w 0x2a0443c4ad38cca 0x20941798a7495af 0x2b5c3328a8114eb 0x1e5c3ce89210d16)) (q (w 0xbcc53f4a818c92 0x1df4345881f15b3 0xb6a56ec29b15b7 0x29f44f182dd003e) (w 0x1be436f86ef11e6 0x29d417986fd0df6 0x2b7430c801f904a 0x1be6118829b0f02)))) (q (q (q (w 0x219a24dc49b0f4d 0x2b6424d49e38e92 0x1be44f1877d0d16 0xa7414a88248937) (w 0x2a04569849b0df3 0x122c3dc449b802e 0x29d648b8ad693c7 0x109e213842d07a5)) (q (w 0x3e434c86c50245 0x11fc424805d12aa 0x25d421386470bb6 0xa742b985150026) (w 0x23cc35c8a7513c6 0x1dc43bd86dd0e2e 0x2b5c41c87730ef2 0xd8c332812390f2))) (q (q (w 0x10b648b8748884f 0x1b1656c8a770c91 0x1be4362842d1049 0x1b161cc8468885b) (w 0x1cd4278845d0cee 0x1d2239ac6991126 0x7e216801f15b6 0x5c24d84270df2)) (q (w 0x29c443244278462 0x126e1e58ace885b 0x281a4f1c52d0e01 0x29d65368aa50652) (w 0x219a53ec487002d 0x176c3234a81953e 0x1ec402e8954953f 0x145439a848b01f2))))) (q (q (q (q (w 0xa745518841154e 0x1ae447c842f085a 0x1dc44798a9f0ef6 0xa743a487730dba) (w 0x1cd624587b0885b 0x23cc418842d0c8d 0x10b614e87490ee2 0x10b44aac5cd0c8d)) (q (w 0xa743a4877111e6 0x48c00b8a8110ce 0x29f4213801706c6 0x1be4118801e8247) (w 0x13ec01b401f8246 0x134c53a412389fe 0x7c3e5442794da 0x7c2448016803f))) (q (q (w 0x10b62998894803f 0xcc2278c6a709e1 0xa5c4b544fb83e2 0x14ce10c836489ff) (w 0x1d22353c6bb0f1d 0x7c433829d0d86 0x6e200fc0170912 0x94a0dcc13703aa)) (q (w 0x1744b881d59186 0x6e60dc82da8d77 0x12a2361c01f0f95 0x186443346f988ba) (w 0x230e27689388e93 0x22ba49cc6111495 0xad40d548af8a5a 0x41c0474a4b8306)))) (q (q (q (w 0x29d615c873894db 0xbfc12986e108d5 0x8842b986048dc3 0xbbc1048a2a94fb) (w 0x2a8e47786189503 0x39c1774aa78bfe 0x2b5e06184b895a7 0xaa56cc45d1159)) (q (w 0xf4a56dc32d065e 0x1bc13247118e22 0x2ee05d836695bb 0x12e256fc10906ad) (w 0x179c49c4ae1886e 0x2b9634d878295c7 0xc2428f89b30c65 0x1c9428d4633823e))) (q (q (w 0x1cbe110872e8e4b 0x25b24d9c10d0155 0x1692573c61b121a 0x289c3234ae9838e) (w 0x2bb6332863e95d7 0x2bbe2ec84e90c89 0x257a578c6570ca5 0x1174235495f8cb2)) (q (w 0x1aee14f86ba95e7 0x2bd62e5852d0e99 0x1b8257bc69b0ee1 0x6404c46e180ba) (w 0x19fc37a83128133 0x1b8622e86e08627 0x2e237ac30f1569 0x3fc3244ab58076)))))) (q (q (q (q (q (w 0x62c2b14af984e2 0x2bf6450873a95f7 0x94c36f878912d9 0x183a57fc30900ba) (w 0xc1c5504b018a5a 0x2c0e0e682ee9543 0x52582c21106bd 0x7641b241218242)) (q (w 0x5ea0ecc30504a2 0x113c30246cb8d96 0x9a2584c221160f 0x242c37d4b0b863a) (w 0x636106818c961b 0x1922587c27b08f9 0x10fc2d140f981f2 0x15ec5254b118966))) (q (q (w 0x2c4e08f80969497 0x2ba629c85e915d1 0x18ea213c665084d 0x4e40bd4b158cae) (w 0x5ee29c85628273 0x99413482bf02c9 0x2c6607380cc962f 0x18fa58dc0eb0259)) (q (w 0x170258ec32701d6 0x7840e54b1f883a 0x2c8e07280ca9643 0xe92592c1e90455) (w 0x87c34a4b278836 0x1f6c37287d8843f 0x1b963de87e70fae 0x2ca6117828104dd)))) (q (q (q (w 0x251a570cae10969 0x251e323826f0b92 0x8f449c84170b8d 0x9040074b2b847e) (w 0x18c2597c23f165b 0x19744884b31945e 0x2cd61a289f69667 0x157259bc6591262)) (q (w 0xcbc31f4b398302 0x3c40154b3b913e 0x31425a4b3d883a 0xcc2fc4b3f8a12) (w 0xf8a5a0c21106c2 0x1a043ad4b438036 0xc6418d802a8eb7 0x2d1611e82630637))) (q (q (w 0x1d25a3c1c90b51 0x63413e4b498016 0x7ee44681fa9697 0xe92446c389164d) (w 0x242c4e34b4d8712 0x2d46501875f169f 0xea25a9c0c90971 0x3241774b558712)) (q (w 0x2d6632b863e96af 0x146a5adc38d0791 0x67c2c34115822a 0x185a0cfc5630ab6) (w 0xff42594b5d8ae2 0x109421785fe96bf 0x2d8617c862e884b 0x87a2f0c5e10c8d))))) (q (q (q (q (w 0xc34318421f8432 0x2d962e4864696c7 0x6b25b3c38b0791 0x1d3a50ac1af142a) (w 0x102c28f474f82e6 0x7740ef836a8817 0x178e3ad85e296d3 0x28023adc65906ad)) (q (w 0x196449d413f827e 0x4fe004813e96d7 0x5925b6c31d0c81 0x5240c54b6f8282) (w 0x2dce17f862e96e3 0x94a46ac8d50c91 0x2a4a5bac05d050a 0x28bc3164a938aea))) (q (q (w 0x1826304846a96ef 0x9f25bcc00900e5 0x2dee11d8087055a 0x26ba5bec4e50a31) (w 0x14413249af8502 0xc5c31f4b7f85e2 0x2e0e487861e9703 0x29b24a8c951006d)) (q (w 0x5045904a6d8092 0x2d9e21a8b669643 0x5ea521c2071485 0x15045a34b858bca) (w 0x293e29e8a4e968f 0x29324c2c52d1309 0xa5c57f4a4d887e 0x1da61c4876895ff)))) (q (q (q (w 0x1b0a370c2310dc1 0x190c00f46c3849a 0x136401384dc803f 0x17cc01a85f489b3) (w 0x17ce32186c289bb 0x2bd200fc191003d 0x8cc4a345f58ad6 0x251e10780368d87)) (q (w 0x234257ac35513e5 0x80c0d64b87821a 0x2e2e10885f69713 0x143c5c6c5eb0ca5) (w 0x17414b8b12971f 0x47c39288ac9627 0x39c20c84de8e4b 0x2e464b384bb0966))) (q (q (w 0x1046218841108ad 0x1e843ec828b04ad 0x32a22bc7db0fae 0x9426f4b938092) (w 0x12cc07380ca972b 0x4341ab4b978976 0x2b96572862c9733 0x10025cdc28104e1)) (q (w 0x8cc3eb4b9d882a 0x5fc0d54b9f8fb2 0x9de11982769743 0x13a0c2c185006d) (w 0x2240074ba3821a 0x2e9e0d881f2974b 0x12ac25380fd1569 0x2ad648586ce81fb))))))))) (q (q (q (q (q (q (q (q (w 0x8cc4fd4ba98ee6 0x1ab6356806093f7 0x2eae108810f006d 0x12d25d6c0c305dd) (w 0x2e4a5d7c10f0212 0x15f44724b93820e 0x10d41c583fe91cb 0x1bde33186f69763)) (q (w 0x18ea5d9c0ef04c9 0x2b6c5524b3b9676 0x213c5dac4cb099a 0x8240e54bb79676) (w 0x168c2d385411773 0x168c10581ca9777 0x83c0c54bbd8b52 0x2f06021808e977f))) (q (q (w 0x2f0e3fe88871001 0x12cc5e2c0e71725 0x10e45e3c4bb11da 0x157c5c3855c9793) (w 0x123c0474b8784fa 0x227c2d24bcb88fa 0x1b415c8776979b 0x7c40f7826a8eef)) (q (w 0xa345d48618979f 0x170e50485c297a3 0x18f45e9c1ef04d1 0x2bdc4454bd595b6) (w 0x2f5e118829915ef 0xaa5ecc15f001d 0x15825edc4c9098a 0x118444b4bdd877a)))) (q (q (q (w 0x42458c446188be 0x77c1894b1985de 0x1f2c2b7886297bf 0x2ee61758bb88adf) (w 0x9a25f0c1090199 0xbba165c2630596 0x14b457b4be197c2 0x7160e2803695ef)) (q (w 0x2474277869d1591 0x1dcc4858abd0c92 0x2af63b888f3153e 0x223a564c15f04c5) (w 0x198c538488f8442 0x24ec0f78b1e97c7 0x18ec26a8ada963f 0x5f40074be58c7a))) (q (q (w 0xa9414987f297cf 0x1e9c14687a297d3 0x133c5ac4be997d2 0x250c24f858496b3) (w 0x12cc06188b097d7 0xc9419148b1896a 0x2fb60c1827c8647 0x194a5f7c06d04c9)) (q (w 0x2ac070812f0a4e 0x38648f861e8157 0x194a097ca5708f9 0x4c0cb45278cde) (w 0x940b24197854e 0x8aa48fca0100ea 0x28060d681ab03ce 0x1bea5f8c0ef00e9))))) (q (q (q (q (w 0x242617c82571212 0x3862b980e1111d 0x15ce11d82ab17d9 0x14f401b85ef1471) (w 0x8845094187830e 0x2fd61fe8bbc97e7 0x11f25fbca410ac5 0x4645604bf98116)) (q (w 0x2eae21f8baa9583 0x2fb2045c08b1481 0xf142b14bfb8562 0x1c36386869697fb) (w 0x1192514c0131451 0xd2c01b44658682 0x30061e38bff8692 0x2fe2601cbfd001d))) (q (q (w 0x17bc5ee491b9236 0xdc1e0812e97bb 0x2fe4288891a980b 0x301e0a78a2a9237) (w 0x2f72604c50115e1 0xee44444bdd8afa 0x1a9c16e4c0b8afa 0x2bd2353c2ff16e6)) (q (w 0x9ec2b14b739262 0x3c29d8c05181b 0xd54327818703f2 0xd540fc418786a6) (w 0x2dca607cbf906a6 0x27e20c3cc0f030e 0x143e0c3850f0be2 0x61c4fcc65116e5)))) (q (q (q (w 0x2a3654687ca96e7 0x62a1f1c96707c5 0xa8c53f4c0f841a 0x30462c3856094ff) (w 0x482551caa312fd 0x9aa090c11d023e 0x8845514c1382c6 0x24b260ac5710546)) (q (w 0x11f260bc5390bca 0x57c5d04c198112 0xac1918bee9743 0x14447e825297df) (w 0x27a425c48fd88ea 0x8f45854ae195c2 0x2eb618d8bac9617 0x9ba60dc509006d))) (q (q (w 0xaf403a4c1d912e 0x12ca60fc26304d2 0xc5c3364c218a0a 0x184a611c6410c76) (w 0x252c3244c258a7a 0x30a61ee83a4984f 0x30ae610800d07de 0x218a616c2490c25)) (q (w 0x98a617c8650a5a 0xafc5644c31857e 0x248430b88669867 0x21942ee8862986b) (w 0x30de15c8adc8bbb 0x12da52dca5b0c31 0xaa41314c398a16 0x149a61ec3231877)))))) (q (q (q (q (q (w 0x5243094c3f8686 0x8c43a54c418ac6 0x310e07180ca8e97 0x21aa622c0171019) (w 0x243b54c478c92 0xea44b38193004e 0x8242d243a9801a 0x26844be476b8422)) (q (w 0x218c43287fb12ee 0x25f643589778f96 0x309c4354c498afe 0x312e270856510ce) (w 0x312a626cbe90c31 0x31240878037069e 0xdc1a78349149e 0xf5c259810f1756))) (q (q (w 0x15944b383a7168e 0xea61d48c2b001a 0x5421ebc351006d 0x9c61441c38386) (w 0x340048ae10196 0x15043b54b478062 0x21a25a3cb471893 0x29dc5684c4b8eda)) (q (w 0x2b46110881e94ef 0x30ac5d78b47006d 0x313e1248c24968f 0x5740f94c51968e) (w 0x25f42c083a30056 0x80c104856518a2 0x2ebc01b8349069e 0x2b841718c2b0186)))) (q (q (q (w 0x7ca628cb470752 0x16141d1802b02c2 0x1f921d1cc251866 0x18bc184c81f0612) (w 0x21ac32487951216 0xe8c4348c338eda 0xce4101820918a2 0x12cc27080c30492)) (q (w 0x2b84171864113d2 0xea45d78037069e 0xdc6248b471856 0xcca1d1cc2b175e) (w 0x1d92199c0270052 0xea61d383ab0016 0x184a3b2c76d0c5d 0x310a5a3c00f0712))) (q (q (w 0xf741d44c2b808a 0xea64b380310972 0x259c0c98c21006d 0x310e11d89529843) (w 0x1d221d4c3a91841 0x21ac32487971242 0x221643f88848e93 0x221440082811049)) (q (w 0x3241748b46910b 0x259c1d184b9168f 0x5cc45743a98752 0x3126064800e9843) (w 0x7ca57dc57b15f5 0xe1c614416782ce 0x31462598c298826 0x30d43c44c538a0e))))) (q (q (q (q (w 0xadc13282f10eca 0xd44f484b28ecb 0x1ec453b8648986b 0x207c43587cb10b2) (w 0x9fc3a44a77901a 0x30442b98c3298ab 0x21a41ee847708f2 0x29dc4344c1189c2)) (q (w 0x138460884970af6 0x1204241858094ef 0x1ac0074a7794ee 0x30d42798a769823) (w 0xd741ac8211041a 0x29de62983a9175e 0x30ce3f282870ff5 0x99a62bc043001d))) (q (q (w 0x2ebc4e74c598476 0x5a40d24c5b98a2 0x2d3462a87650052 0x161c00e85630c22) (w 0x11cc23b84850b02 0x2d042b2886907ba 0xd842708203041a 0x30d42418baf18b6)) (q (w 0x314c53b8c5b06c2 0x1d961d48baf0746 0x209442f81950f6d 0x1e74490868b0c3e) (w 0x9fc43586490f2e 0xd64106848504fa 0x1384328852106ba 0x1884026858d0966)))) (q (q (q (w 0xdb40658b9307ba 0x2b8431d82f101ca 0x2ebc2b287650c82 0x2d1c57043598752) (w 0xd5a1acc3590746 0x2d443f4435d806a 0x14863f387dd0fc6 0x194611882f305b9)) (q (w 0x1a9a3b2c32304d1 0x21d43f582310b5e 0x124453646a79026 0x10dc5a947eb88fa) (w 0x29645dd4813806e 0xa45dd48758422 0x293421f8b5514ef 0x64c43a80370966))) (q (q (w 0xa4c3d84a4d92ce 0xf740fd4ae18ff6 0x2d1e1ac821110ea 0x7ee0fd8a770749) (w 0x9c0128b4d1779 0x88c2c684b90196 0xe8c1ac8a4d175e 0x10fc1ee81fa949b)) (q (w 0x3144526800b006e 0x7ee5a38359175e 0x29362d382eb0971 0xa3430c4a779756) (w 0x2d7c460800e968f 0x2d360fd83590746 0xd641088c291499 0x163453b4a4d83f6))))))) (q (q (q (q (q (q (w 0x204c1ac83a30446 0x2ebc0fd8b4d149a 0xc6c13441fb8752 0x39c08480ca8447) (w 0xf741d543598976 0x184a1d1c1fb0832 0x11bc0fd43a9842e 0xd41b041fb8746)) (q (w 0x13e027800e8747 0x207a409c32304c9 0x1f6a526c80d0d9e 0x3a53bc2ff05f2) (w 0xa940704b4d939a 0x2d5611d8c3c81c3 0x2042614c2110ca5 0xaac62c4c35938e))) (q (q (w 0xe8e01983a2987b 0x314607780f104d1 0x9a413182ad00e9 0x1e144e387e898a7) (w 0x212c2f987de98ab 0x8442b14c5b9012 0x43c2828927006e 0x317e261802a98bb)) (q (w 0xd6600583fd06b1 0x2cb63098a3f1659 0x1d252ec29114b9 0x3186131826b0482) (w 0x168c631c43f0bf5 0x7040f94c65895a 0x88e11e822298cf 0x28d628585eb1469)))) (q (q (q (w 0x31a63088541009d 0x2c0a635c1c10b51 0x7ca581c3490486 0x205a636c2090406) (w 0x8ec3094c6f934a 0xe9420c84b298e3 0x22143eb4c738b1a 0x294430c487f90fe)) (q (w 0x31d60858c2a910b 0x1bbc4068a0f0ff5 0x27c64f88b9e98ef 0x12e25cfcc2b04d1) (w 0x309263cc4b318ea 0x58c1314c7b847e 0x17c40c0856298fb 0x320629c8b2c98ff))) (q (q (w 0x20343fd8bd1103d 0x72a642c8691907 0x184a643c5a7006a 0x191c4354c89829a) (w 0x1e8a646c8f31917 0x1f94647c287053e 0x168c10585a89923 0x324e27984b28417)) (q (w 0x1f2a0eac1d50c31 0x7742ff4ad195a2 0xaac13141dd8c0a 0xfec5884c958476) (w 0x1f644b688049623 0x27fa64bc63114ee 0x240c36749ff82e6 0x326e1d689849933))))) (q (q (q (q (w 0x327625c819313b1 0x9a413182c100e9 0x328651f8c10993f 0x316430981450e61) (w 0x26f262cc23b055e 0x1f924dec20b1622 0x17ce435880d0be6 0x3112651cc250e61)) (q (w 0x82c2fd4ca58afe 0x70c01b4ca78b46 0x32a610580368387 0x2752655cae9006d) (w 0xc5461b4cad9482 0x30940074c37847a 0x32c611e8612995f 0x70a659c22f0ff5))) (q (q (w 0x616124853d030a 0x19120e1c24b0c25 0x269c3e54cb58bba 0x2c446544cb78ff6) (w 0xc7c32041938326 0x2e7e5918b9e9623 0x185a60dc5051835 0x198c4ab490f921e)) (q (w 0x32e622788389953 0xeaa20cc4190755 0x242c5264cbb8af2 0x32fe0b18266997b) (w 0x33063e281730fe9 0x330e41f844f1055 0x1f92629cadb18a5 0x31c25d4cc592da)))) (q (q (q (w 0x8240e64cc7806e 0x12ec20a831b05de 0x2e560148b949993 0x3a665c3f7006d) (w 0x2d9c23e4ccd87ee 0x317e25f8c5e999f 0x14a25f7c2b917dd 0xedc1c843df87be)) (q (w 0x32466488c0876f 0x24fc3234cc9847a 0x168c21e8ca699a3 0x2d5a669c3fd0722) (w 0xfdc25d4b578496 0x333444d4cd585d2 0x335e5ed84b4999b 0x191a501c7631405))) (q (q (w 0x30425a4cd98bba 0x335c5ed81548183 0xf661ec847c99af 0x2fca040c081001d) (w 0x13e425a4bf385f2 0x1efc53f87f299b7 0x217453d85fe94ff 0x3376035847494f7)) (q (w 0x1e7a66fc44f1075 0x26a670c2a3054a 0x7845b74ce380f2 0x339645c88b096df) (w 0x13ac4498b630ced 0x1e404b4b6389d2 0x339e56d8640812f 0xede29f83fd076d)))))) (q (q (q (q (q (w 0xda458cbdb1161 0x33ae19c8ce98676 0x33b628481c7006d 0xaa677c16303e5) (w 0xda5d6c23d175a 0x18b25d1c24b1746 0x1b3c4104cf18b5a 0x4ac1bc4cf3901e)) (q (w 0x541ea412b8586 0x5740df81f2802b 0x3429f8bf482bb 0xb0e448861683e7) (w 0x163423a43d590d2 0x58c11e82629123 0x159430b4bf58632 0xbcc14c836499eb))) (q (q (w 0x31ac30882ee99ef 0x12b4257831f0382 0x1dd40e144ad9172 0xadc0b181a4895f) (w 0x33e6004807498d7 0xbba67dcb9308f9 0x71c5ab4cfd8492 0x5462a0815099ff)) (q (w 0x218c2e988f7110d 0x25e2681c8671a03 0x1c844584d05850e 0x340e681886a9a0f) (w 0x31825dacbb51675 0x22e42668c6182c6 0x342615b8327098e 0x1676061859d1759)))) (q (q (q (w 0x8fc5d6c20d031d 0x89c6358b5504c6 0xc9c26588b902c6 0x26b40074b55856e) (w 0x343621c85fa9a17 0x343e0f681e90349 0x344626588b50c79 0x344e00781c116ad)) (q (w 0x12d41ec80491645 0x345e45b863e9a2b 0x186268cc89f099a 0x19c0074d1b91ee) (w 0x347e041800e9a3b 0x1864690ccbd0ee5 0x349628386529a47 0x32262a08c890b49))) (q (q (w 0x168606485a116ad 0x64e29f83fd0325 0x11d265eccbd10d1 0x32f43b94d279856) (w 0x34a61ec8cce997b 0x1f2c40f89ff0ff5 0x42469484ba9a57 0x207a694c507021a)) (q (w 0x16b43784cc5998a 0x242c3778b6105b6 0xfec68346f185f2 0x349e69384b49a0f) (w 0x12d423a81091855 0x34be20a84ba9a5b 0x28741f0c3e10349 0x7bc1f04a1d8b4e))))) (q (q (q (q (w 0xdb40c78265143a 0x241138c3f06de 0x276461580cb0cde 0x12ec25e84c917b6) (w 0xcc2c08583113a 0xfec68185eb006a 0x945c983d887c3 0x169c2a081cb0976)) (q (w 0x17ac01a85810b46 0x12ca0e5c3fb1a06 0xeec51a4a1d883a 0x340c2c0866f08a6) (w 0x114c32f8b9488a7 0x72c50e85c7113a 0x72e68183fb07c2 0x72c625856507a9))) (q (q (w 0x340c59a866e8397 0xadc40943d58396 0xadc0af826a87c3 0x12d408383d888a7) (w 0x2f4457a87fa9027 0x72c2b2880d103e 0x72e68183d50cbe 0xf5640682f9103d)) (q (w 0xda0e5c1cb10d1 0x84469488d11792 0x1d661fd8758946b 0x28d468181cb0ca5) (w 0xfec39041cb9a06 0x2cd662a8c348e43 0x12d2522c52d1489 0x1244c384bb082a)))) (q (q (q (w 0x2f2621e8bc8930f 0x17da5e8c48b011d 0x2bd261ac0330062 0x58c64a4c55913a) (w 0x34ce45c86391a63 0x22e431c816318d9 0x184c25a84bb0b32 0x2e6400782410092)) (q (w 0xf741db83d9147e 0x31b41ab4d35976a 0xb6c1098ba698db 0x25cc1798cf702a6) (w 0x207c0a9c7e50462 0x16ec5d3c6530c72 0x194440f4cf79172 0x12d40568d378fca))) (q (q (w 0x1bbc36e880d19ee 0x33d43be868b0ee6 0x315267acd030396 0x33d469a8bb51a66) (w 0x315668181cb0b02 0x33d63f28299103d 0x315467bc6590ca5 0x1e8a62ac1cb1a06)) (q (w 0x34d63fa87d7115a 0x340a1dbc3b7001d 0x236a69ccc550c9e 0xd941b381f701ee) (w 0x4dc01d80d7103e 0xb6c3f2825103aa 0x27c443f880d05ba 0x1b74377868b15ea)))))))) (q (q (q (q (q (q (q (w 0x185c17887730efa 0x15942518d39154a 0x340c62a85eb0b12 0x72c45c81d1099a) (w 0xedc044803681ef 0x7ec07b8a3f07b2 0x16040e588b90b76 0x340c62a85ed0bd6)) (q (w 0x1344098b228113 0x167c2cb86130c82 0x72c04484b50966 0x17b44fb8c550b02) (w 0x1366818c550bd6 0x160a044c1ed13e9 0x1a2c5d3404d809a 0x1dcc3be86dd0dde))) (q (q (w 0x203468188b90c2e 0x12ea07bc5650396 0xcc00583f70196 0x3dc32c89568197) (w 0xd7207bc1cb1a06 0x18d432941378066 0x3de0e58d0301ee 0x2e4c68a8a0d0c81)) (q (w 0x75625a83d91a52 0x16040e58d0301ee 0x18d463640f7809a 0x340c45c86531a52) (w 0x22e41968163192a 0x3de07b85830396 0x7de411828d0ffd 0x340c67b80f703a9)))) (q (q (q (w 0x13602685810396 0x1f943d88b13103d 0x28d468140f790b2 0x10e45c5404d809a) (w 0x72e57884c10966 0x1ed20eac4c71a4d 0x1002128c85d023e 0x2c4c3d2435d8872)) (q (w 0x202c40487d9100a 0x1360268866876f 0xf665af8a610969 0x20162598bc50975) (w 0x2e2a409c5231925 0xd6a43fc6531792 0x177443548db898e 0x27d6119880c92af))) (q (q (w 0x315a51ac4890099 0x31643098b4b0a7e 0x29861578a3f0476 0x2bc63e28bf31031) (w 0x2e9e2c2848d0099 0x23325e2c48d0b09 0x21fc3298d29171e 0x207a466c04d0c42)) (q (w 0x1d0c302851f0222 0x113c64c82f10ec6 0x18844b287990f36 0x1594244864710b2) (w 0x20c415f88cd10d6 0x174c0268ba70afe 0x21a4466880d10d6 0x1c46388854a8223))))) (q (q (q (q (w 0x9040358cbf17b5 0x24945a5496599ba 0x13424c858497e7 0x21aa62ac111188a) (w 0x10742e34c6d8ba6 0x2d6c21e8bba9933 0x15040078bf916ce 0x2e5464c81f30752)) (q (w 0x13462a857f0912 0x69410285fa8753 0x32240a485a90872 0x333a0a6c14d0286) (w 0x5340078bbd0096 0x7464c81f30c26 0xe8c5ad404b8922 0xde2644c80508fa))) (q (q (w 0x2c6c01b80f1044a 0x2d9c20a8c190056 0x3c2488c8907f6 0x306664c81f30a82) (w 0x11f45ad843d190d 0x207a643c541100a 0x1ba43f287fb1736 0x2e6e4f88c970f12)) (q (w 0x1ee441382df0fd9 0x322640a884910c2 0x2d9c23e80791736 0x12440258c19190e) (w 0x2e5464c86270c42 0x12e026857f0222 0x21a464b8c8d0f05 0x1dac0a6818e9737)))) (q (q (q (w 0x741bc81f11a1e 0x199c309849d0a4a 0x1342bf8c5f044e 0x2e6e6368b9a829b) (w 0x741bc8bad1a1d 0x5342a0849d0a4a 0x15fc5cd82270cce 0x12c62f8111009a)) (q (w 0x2e6c1628c550752 0x536088804d18aa 0x20c442c8a0310c9 0x312c434862d0f16) (w 0x4440268ca50753 0x3a088c14d146a 0x184c5b3854117f2 0x85c0a6cb5f0966))) (q (q (w 0x12765af804d0afe 0x12d42598b670fd5 0x1272333c04d0a4b 0x31542bf83a90222) (w 0x199a088ca35009a 0x31542bf83a90096 0x1342448111009a 0x12e0268483119a)) (q (w 0x218a088ca1715e1 0x11c03a404b8096 0x11e0f78bcf04c6 0xc9c49d88b917d6) (w 0x32a433182bb12b2 0x22e40b18c52893b 0xd6c3ba84cb099a 0x12c3098621176a)))))) (q (q (q (q (q (w 0x199e5d3823b009a 0x22e42488adb18c1 0x12c29284cb099a 0x280e02682bf0afe) (w 0x2d5445c80a9179d 0x32a4331893b1a12 0x105c50e4a17857e 0x13044c5863b15b6)) (q (w 0x280c5d34a358cc2 0x280e62286678cce 0x4b2578c6670be5 0x23ec11383790682) (w 0x22e426684cb056a 0xd0616f87b0825b 0x20343f2884110b2 0xd6c0968b55903e))) (q (q (w 0x199c02584910c42 0x134244804d15e2 0xe8c0818926825b 0x7bc0d28af186f2) (w 0x132c65488fb044e 0x124400e8b551172 0x15fc29286270c42 0x199c025804d1406)) (q (w 0x231c259412d825a 0x6964c584c111f6 0x14a41fd83df08a9 0x170407280e9096e) (w 0x7c40d28a050662 0x1984260898b0c76 0x1340258667025a 0xf7e07284b4825b)))) (q (q (q (w 0x22e456d81ef0c79 0xd7425d457f8996 0x233409646678016 0x4b431080ec825b) (w 0x18a4025c04d0096 0xaec1628c44809b 0x4b615a8c4481db 0x1ecc6798b0d04ad)) (q (w 0x203c438885b1042 0x280e2488b54919b 0x1d2586c2c916a9 0x2225cdc04501c6) (w 0x2e6c13282670666 0x1e8c4ff879e8113 0x1e3c374868b04ae 0x95e40f86cf0f12))) (q (q (w 0x99e13f84911199 0x105426f83231765 0x3c1208613190e 0x12345ca8c9903e6) (w 0x8ec0a64333947e 0x12341d483330a4a 0x174c4818766829b 0x21a40a6886b101a)) (q (w 0x19ac026414d90c6 0xb0412b414d829a 0x95e13f82af057e 0x203412b8b0d0be5) (w 0x99c43480ed10b2 0x12ea0a6c14d01da 0xdc084810d199e 0x113c5574257891a))))) (q (q (q (q (w 0x99e3d8811f0a3e 0x1e343a18859103e 0xb064348491149a 0x534160865d0099) (w 0x1e7c17f896a809b 0x1fec4fe81730f7a 0x1e2436f86e910c6 0x210440689f10ece)) (q (w 0x9fc15d82c5058e 0x5341608343009a 0xa143d3404d90d2 0x1224026414d8502) (w 0xb061578628809b 0x16a2164c2c90c51 0x1e82199c20b1642 0x18a2466c14d0516))) (q (q (w 0x15ac3e149038cba 0x17b412b496b8ad2 0x1954329887f171e 0x2bc40d34257809a) (w 0x7bc26588fb058a 0x17cc45c8ca903d6 0x95c026804b16aa 0x12344ad897c95e3)) (q (w 0x95c0258af11322 0x250c1648c4492fb 0xb2612b804b12fa 0xb26164835b0099) (w 0x7c40d283df0661 0x130451a898b0c76 0xb040968628834b 0x13402581a50592)))) (q (q (q (w 0x1d0c133412d84ae 0x69640f86470f36 0x95c43585dd10b2 0x4b402686610cc6) (w 0x105c2e0412d8922 0x95e12b886a84cf 0x14a424c83fb08a9 0x227c07280e9096e)) (q (w 0x28d44c5863b140a 0x39637b86610982 0x205c3ee82df0f51 0x174c0d240e9905e) (w 0x216412b849110c6 0x13409686f701ca 0x3962ea8892809b 0x4b62eb81750a99))) (q (q (w 0x28020bac1170a35 0x19ca0d2c17d06a6 0x19dc3498893025a 0xb260f88b3c84af) (w 0x2332198c2a91885 0x6240fc43df86c6 0xdce1b98b1c8313 0x263a22ac41d0b85)) (q (w 0xd645af44998a7a 0x12de1138c6a86b3 0x3172294c507178d 0x14c409645c38a76) (w 0x7e126801e825b 0x1dda466c23d1501 0xa45ea4777804a 0x25f62b88aa29287))))))) (q (q (q (q (q (q (w 0x2e8a4c5c53d1881 0x1674015498f8192 0x2ae61580aa8b3b 0x16ac3b584171761) (w 0x249c2b180370412 0x14e449886530a22 0x12aa288c5e51a4a 0x14fc6344a3588ba)) (q (w 0x2a8e2b58c209503 0x1dda2e1c3c50b85 0x15dc0cb4325864a 0x15de3218c44832f) (w 0x21123bbc05f08d5 0xa5c3d14af18b96 0x12e44d68b22961b 0x2c7624f8832935b))) (q (q (w 0x2c8e40f84ff0f61 0x63a24eca170939 0x8060d781ab0402 0x73250bc23314cd) (w 0x263c4658401001a 0x2e5426f82ef01de 0x12d425d8415066a 0x3262465c031018e)) (q (w 0xbac2d34a67972a 0x226c25d8b951932 0x2cf628583fb0bd6 0x18ea5d1c3fd198d) (w 0x8643004ba79a22 0x1dd63ba8246975b 0x14724c9c2431325 0x8bc1374bb1822e)))) (q (q (q (w 0x1f1414a87f51982 0x113c10f86049767 0x2f1e10c8368976b 0x2c1a5eac30714a9) (w 0x31945c84b078ad2 0xff44de8cd30416 0x171c64c88c88417 0x26f61fa831a9193)) (q (w 0x22e45b685b90b39 0x12ea2cec31d1a26 0x26f606485a1137a 0x21ac3e5856b12ed) (w 0xea4431497790c6 0x8842e58a128753 0x1f2c43488650ad6 0x18c2509c863103e))) (q (q (w 0xcec58d405980b2 0x12b41764beb86f2 0x18d456b41938326 0x3c1fe8193113e) (w 0x64e30982490496 0x18e445a83f516a5 0x2e9e68c8ba6895b 0x33b42d041938326)) (q (w 0x324256891305de 0x64c5d386111152 0x106c1d5419390d2 0x71c10885aa895b) (w 0x82c5338b5f1836 0x6b2454c62b07fa 0x22a44ea4205840a 0x26ee4dd86489153))))) (q (q (q (q (w 0x64a60cc1ef02d5 0xbc467f48a99152 0x138428489bb006e 0x23024ddc0c91226) (w 0x21ac4dd85a1066a 0x22a429f8541001e 0x169a0c9c1930c56 0xc6c18c83f51192)) (q (w 0xdc58281c716ae 0x26f4489850917fe 0x1e4c2ce800f0192 0x64c11e8a3f0c26) (w 0x168653684ba8327 0x1fcc3fc8b130f45 0x24a450c48a98fae 0xa044bc48c98a3a))) (q (q (w 0xa0414487bc9253 0x26144d086468513 0x2c224c2c86310ca 0x20c43e589970f22) (w 0x207c4ad885910ca 0x1104265845a9343 0x12c41ad445b8966 0x53c50082ef0c42)) (q (w 0xe3c45a800f02fa 0x23401b845b07de 0x1244246801d08fa 0xad41a489dd0486) (w 0xe345f38992829f 0x306c0a7445b88f6 0x53e4ee834908b6 0x124423e810d011d)))) (q (q (q (w 0x20c42b4898488b7 0x116a258c5dd10c6 0x123425784b1075a 0x47c22788c888b7) (w 0x216443287b11062 0x338c23e44b1903e 0x1c443b083ad0d6e 0x47c150844f1612)) (q (w 0x1f2c3d888310026 0x30bc4ad881f10b2 0x12c2388c5dd10c6 0x53c38884b189c2) (w 0x21ac431849109ba 0x53e0c984af091a 0x218c24884b108b5 0x64c435814f091a))) (q (q (w 0x12ec5ce84b4829f 0x1f342ba883288b7 0x12341d444b192d6 0x1f7a0a7c193029e) (w 0x28ca0c9c8191252 0x191c26ec11f089e 0x1c463d8881f1062 0x13743d948c98ba6)) (q (w 0x232441086491066 0x124402684e110d6 0x201a0a7c859029e 0xa2c3fa40e981d2) (w 0x13fa26ec8190f56 0x20743d787e305e6 0x53a27fc80b107e 0x8bc57f414f891a)))))) (q (q (q (q (q (w 0x201e3fd87b10fca 0x207a141c2490505 0x1fac25d4807900e 0x23261c7838d0fd7) (w 0x1f224b5c20905dd 0x202c40e87f913fe 0x26ee19b814e9327 0x124445c822717d5)) (q (w 0xb1433183171702 0x23264648cd2937b 0xcec19c8913006d 0x299c464800f0192) (w 0x2e444dd814f0a4a 0x26f424685258506 0x12344de83a9029e 0xce401b48c9829e))) (q (q (w 0x286628489bd8a0a 0x2612464c8c9029e 0x12c437b886b0bba 0x1a1a2eec14f1192) (w 0x23c19c85dd075a 0x124419d86f7095e 0x177624689bb029e 0x14960a78a190a4a)) (q (w 0x1492343c283001d 0x12342ee83a9091a 0x177610785aa8a4b 0x232601380250b8d) (w 0xff41058a67193a 0x13428489ce8417 0x14624c2c14f0a4a 0x23cc3a1864919be)))) (q (q (q (w 0x20324ddc7830f1a 0x216443489bb0f0a 0x149402684e10fca 0x2eea4e7c14f0dee) (w 0x58c01583f50422 0x16b4132826300d2 0x26ec318862d05e2 0x13843c9800f10d2)) (q (w 0x3a50cca3f10b2 0x82e30882410416 0x153c2ef88d70765 0x1c2c54d81771436) (w 0x11b420686770d26 0x117c393899f0e86 0x1fec50b87970f36 0xc0c180886b0c92))) (q (q (w 0x218c318862d101a 0x1cc402888691376 0x184c50c852b0962 0x3b44e78a3f0416) (w 0x1384420803710b2 0x149402685090a0a 0x12340a786f7130a 0xca413389ac81db)) (q (w 0xb142f941778c7e 0x22e416481eb06f2 0x2564248810502ee 0xea43318ca9093a) (w 0x14940268509029e 0x1faa076c48d01da 0xd345c588d10872 0x19544f08ba706a2))))) (q (q (q (q (w 0xcc46541058a0e 0x5de59e83a8829f 0x3b428388c50099 0x141c026810502ee) (w 0x312c509404d81da 0x136246804c81db 0x21aa082c22f16e9 0x263c007417799a2)) (q (w 0xc0649e862e8417 0x2662194c22f14c9 0x122402643a98ad6 0x117e1ef8b0c809b) (w 0x1276235805d0f61 0x149621c84350ab5 0x177e2af89470ab5 0x21aa176c89f05d9))) (q (q (w 0x2bea2e6c8650b9a 0x230452045f38bf2 0x271452047eb809a 0x235e29c87eb0996) (w 0x157c2ad820f0bf1 0x24f665987e4841f 0xd40198ccb0965 0x26163318b8092b3)) (q (w 0x1324d6c6631221 0xf0c44c49bb9482 0x31c56a85de9133 0x83a4e7c4b3096a) (w 0x133425d82ed0716 0x3c30989cf05d2 0xbb6176800e939f 0x844509c20d0ac5)))) (q (q (q (w 0xbb4007838b0be6 0xba425a84bb099a 0x70c4e7861313ba 0xbb610885f885d3) (w 0x235c0268c2d05d1 0x25ac4c742e9809a 0x137c00780ef0496 0x12ec19a841507fa)) (q (w 0x157246bccb1096a 0x263e2ef892711a2 0x22ca46bc0c711ad 0x32c40a784bb0716) (w 0x263c46b820f018e 0x82a0a7c2e9009a 0x299c26f876b01de 0x12ec25a841507fa))) (q (q (w 0x299c455420b85d2 0x324175800f16be 0x17ca105c2e90416 0x1004581838b1426) (w 0x12d420a8b95066a 0x82c17682e90976 0x53e0268cb1029e 0x31c06489271805)) (q (w 0x13410582ed029e 0x32c4465414f99d6 0x1344c7833b0417 0xbae0a7824905d2) (w 0xdc0c28c1915d1 0x9240268cb10416 0xbac2bd814f05d2 0x2e544c445f3809a)))))))))) (q (q (q (q (q (w 0x82c0c2816b0052 0x924006804d1962 0xbac2bd814f0be6 0x53e67582e9009a) (w 0x1fac0648d2f1389 0x1340a785391376 0x184c66a800e829f 0x12620b5c14f0386)) (q (w 0x5aa0c2c439086a 0x2fe41af416b985a 0x22d45ab8a2b143e 0x105429c80350066) (w 0x32425d84351182 0x13429e853b001e 0x2d5a105c14f02d6 0x2e5426f81cd01e2))) (q (q (w 0x12ec20a820b01e3 0x14e400780c91182 0xd40b5853b0a7a 0x53e244804d029e) (w 0x18bc3c188f3188d 0x106c65d416b90d2 0x70c2e1800e8417 0x70e616804d029e)) (q (w 0xba621d843f0ab5 0x141449382ed0ac1 0x1340e18539029e 0x21ac2e689a085d7) (w 0x53c23b82ea85db 0x22d44638b5285d7 0x5aa21dc6610982 0x1384178843b1896)))) (q (q (q (w 0x53c02681c30a72 0x2904064803712d6 0x13d402681c30c22 0x22e419a416b829e) (w 0x53c27082ec866b 0x15e40e1857b0a72 0x1ba449441c3809a 0xbac0b581c285db)) (q (w 0x5ac4de814e82d7 0x23120a7c14f021e 0x13427b865b125e 0xf0c2ad416b829e) (w 0x278407841c38bde 0x12ec2f783fb07de 0x2406488c1006e 0x3c6026814f069e))) (q (q (w 0x3c44c89e11721 0xdc0a7804d0bde 0x5ac078814f069e 0x1340b580f11482) (w 0x53c283804d189e 0x32a078c14f06a2 0x32e25d84b301ce 0x2e5a0b5c5e90b55)) (q (w 0x247c39842eb87fa 0x13410581fa8877 0x14941c585de83f7 0x60c15a8b868417) (w 0x17ce2f387588b87 0x24ba32dc5e91671 0xafc5fa47598a16 0x163444685aa8fd7))))) (q (q (q (q (w 0x232e2f588c49157 0x4dc1ab89271711 0xdc4a3820491af 0x12ec29f8c48840b) (w 0x142c2f583fb1a0e 0x247e30883908a17 0x2e5c6658185001d 0x59e0e781669313)) (q (w 0x20c20e7c2451849 0x268642c8245934a 0x1e1a4ddc53b0c25 0x116c25d89bd8716) (w 0x47c3d849c58212 0xc640f082ee939f 0x2902509c23d0446 0x4741b34a1780d6))) (q (q (w 0x28ae0c085609433 0x142c007850d1745 0x22f4141834f0496 0x116c0138b928497) (w 0x1f2a286c8050802 0x219c4188859182a 0x299660a87ce9467 0x2a6e292853d1999)) (q (w 0x2a6a0e1c53b0385 0xda54dc4b31182 0x21e244cc53b1132 0xd1433746a78d4e) (w 0x20e243cc5f10ca6 0x1d8c31688611302 0x185c3b987791216 0x27a46934ad590ce)))) (q (q (q (w 0x27a625980350062 0x1e244908c330c35 0x1a9c57fc869166a 0x12ec5cb80ad12ca) (w 0x31f457f88668d4f 0x1a9e35385250c22 0x59e004873702cd 0x2e5c007853d0a49)) (q (w 0x226401b86a702ce 0xd1c1b6836f06e2 0x16f443c866f187e 0x27120b3c6530906) (w 0x15c441843718066 0x25964868b348d4f 0x19ba4e2cbe90c35 0x131c390887913ee))) (q (q (w 0x194c29c848317b6 0x32b257fcd2d0bca 0xd3c46080c71996 0x2c0e28384b50966) (w 0x163458185071a59 0x2b52581c5070966 0x15944f28ad58b92 0x2c0c26385071896)) (q (w 0x259430b4b0d8906 0x258c132886710d2 0xf1c23e848508e2 0xd1c1b6836f006e) (w 0x21e46928c3f0cde 0x2b5426384830a0e 0x2c0c2638c4b161a 0x4b2c5650906)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,224854557343762),(10,812168458712587121297870618648),(11,1144037462735388731),(15,69822948220969),(17,224855228514332),(23,222656339492894),(35,586847658626514359212085313688),(37,1049465171914481850),(38,136904634491092),(39,7158138430403755819156),(41,1252017190694215701),(43,186923084324932),(44,4611956265194912890900),(49,1270064574820999191),(61,98966449619093),(62,13577299091390355578949),(64,873798943896707223),(68,5111692164732180307130734076977304),(69,127008828219543),(75,10330856755609555116052),(76,693326213760490889654258810900),(85,347127563295402191187457133535643248541832),(93,1589806406616678432),(96,999920078253432979),(101,8191340770858446119098),(106,1139539913106489500),(109,23576414872910430543740949),(112,544988885588189209),(114,1765472083737165854),(116,554657590975218587414949437512),(118,9298212981919142182972),(120,136903896236219),(123,84633072379159158811435030),(124,210015244001311),(126,856739739813442738857416294421),(130,11363577188362450542617),(136,4746608791865785890961614365687867),(138,1585320401456848921),(144,29319255323512129057988617),(145,15101321390),(149,77379554359467530467483801),(150,1612345848115879971),(151,140201021522070),(154,1071984267951423590),(155,113812339900598),(156,10847144907794861588519),(159,64079857656643871671869592),(166,864774695164502069),(167,1144051209248342203),(168,8670771448846790983843),(169,53175489270654579300603429070880383035),(170,8117526766917053014168),(171,1744968),(174,71335294173751263377039523),(179,23295492562843978051088210581707800187028771389613),(181,8671010170415783207082),(183,6653437518339196773096183984103449),(184,13208364209916566904867),(186,1585320401457127455),(187,139646366236780),(189,1071985919434211494),(194,1040445327000658083),(195,140203236507831),(196,1040440927611838622),(198,126455112851618),(201,93699573304411104028844054),(202,11806353092076122865689),(203,4464440851153048338457),(207,74962182506741866738270393),(210,631419544817460075943246979208),(220,777516413555760094553181634597),(225,1148545463832142019),(226,1058459173606678686),(229,77078356106902678663839963),(231,15503646883),(234,76472749431399451878441118),(236,96725429056284504722128941),(238,1657385142991847469),(249,8707921669112951423148),(251,8633941017688204460089),(252,127006949097630),(253,1121524415018467525),(255,15680227885003563155494),(256,574473698252265855907775398024),(258,72241877939066984071413896),(261,8560329705973593170078),(263,76775423666717570975252678),(266,12101501001654058950681),(267,13020618931),(269,13577704418656092225633),(270,13577290084189959725097),(271,2878034384807786692636),(273,918837140468826260),(290,193527469056094),(291,15168102547),(293,9408897950512594985147),(296,8634085116382598930465),(298,12765570287405265018909),(299,487301631484059932586579860380762268467218),(307,130307833028780),(313,93699942266246004316979238),(315,1396148323769171990),(321,15772115107),(324,810740296265965623),(352,1153058409375260853),(353,68727597793384),(356,15906611389),(357,5030565002197725974164590453653668),(367,3579051192006067265561),(372,1044962122311393487),(373,71032583243123724316295314),(374,1896051180942303254),(382,15772082339),(384,210564866211900),(388,105565196886077),(392,208915598319645),(393,22971952030670855738851356),(397,112162871140533),(401,112163139592373),(402,869294245160394905),(404,1724932538856038453),(405,13577299093040092782665),(408,1139516820879220884),(409,8707921672961711882405),(410,554663938832012844388297638060),(416,5608247094305165369397),(428,1058467972921188538),(429,1153060607727730907),(430,1076488967493869762),(440,71939720388259054008098975),(441,1139516820744839325),(465,139651869786294),(468,13577299093589781389353),(475,5679629350240220396136532833419286),(490,105565599539261),(491,140201558499502),(492,8670969634721742733471),(495,810731500172943415),(496,7527140876319328641172),(497,70125519893996081396629640),(517,1585326998728319008),(519,15385070990219155161156),(520,15034097867),(524,121510263587013),(530,1657384043480342607),(531,139103993340097),(534,32342418481323986898894866),(541,524942193923226597285644402834),(548,11806353092076055732249),(549,127006948999314),(553,7121289988698977624212),(554,1067481769380061356),(555,6490846498365386159343272775655476),(557,8634076146023695663258),(559,6715425574330449731637),(560,31132976175410885589000222),(562,127006949253303),(586,128657827389637),(588,1071983718196240547),(589,1646616),(590,1531307441894604853),(598,130306356609221),(599,128658297020563),(600,126457260343401),(603,7121258459103539544200),(620,1135030266232520916),(622,7822284278447064383545),(632,3542202753600092225566),(637,8744621485983115149468),(639,6247536819142467168007055869739058),(645,77077691956552683652341922),(646,70730351788226114873671831),(647,140203773452471),(648,140754603040999),(656,70730646958645992888442932),(658,1044962122311262411),(659,77078319276469324007325888),(660,1148538315060330682),(665,1441187618913452079),(667,14905446649199556313122),(695,126455112474729),(697,1040432131384615062),(699,1008908583193346175),(703,9445872497955748356261),(710,13624737989),(718,76473229046734922362298530),(720,8191340768108324520087),(734,16913375466),(735,1071985919098437741),(737,75264192600716638376313001),(738,1067481769648562348),(742,17047568495),(750,8670987639221694840999),(751,8560329705973794521246),(752,210015244574767),(753,38085258972482823352860702),(761,76170997645892054930809036),(762,3948067147619131342889),(771,3099395315892465532956),(772,186923621195796),(775,235302065684530),(793,37782916796570231655276569),(808,1414166021082095642),(813,8671014676765800259753),(819,72241951798120116749811859),(824,3800475159739217780754),(825,213859441066002),(826,216058464321554),(827,216059135492124),(828,218257487577106),(829,563016477834674229),(830,222655534088210),(831,220457182003228),(832,224855362748446),(833,27985420396),(834,194071923327032),(835,129205636915346),(836,3514709),(837,3547457),(838,27717001310),(840,3252489),(841,213310356422684),(842,2878034374362090684444),(843,217708402933788),(844,220457316237342),(845,227055728476210),(846,213860246470686),(847,13826007223),(848,217708537167902),(849,231453774987314),(850,3547417),(851,13422764137),(853,229256563482677),(854,19949194638162829280190482),(855,3186967),(857,3252503),(858,3350807),(859,3449113),(860,3514649),(861,4464494904794943995929),(862,3219739),(865,7748648061243099940566988172492855),(866,1531270608053706825),(868,3219749),(869,30830043577578349324943378),(870,3252519),(871,208915598417979),(872,3219755),(873,15436079215),(875,3383643),(876,92367097372725),(877,128106796474565),(878,3416373),(879,3449141),(880,37782289553216984526004249),(881,20106297634198736015212106583418060828),(882,569510453373624978173438951476),(884,3449143),(885,272379151245845020691453591590),(886,3383611),(887,3416379),(888,1032513932521261816584878907442),(889,3416411),(890,208915598319661),(891,1139547610694770881),(892,1558297154224300058),(895,1053968769662468258),(896,229254751731762),(898,3252549),(900,3187015),(902,179775251775516),(904,60453375215072732934578270),(906,3449161),(907,3481929),(908,3187019),(909,3219787),(911,96717644530287597978984473),(912,8781708649257691111597),(914,29319919496391667548069913),(915,3449173),(917,29622040270830881779105817),(919,1441187618913443881),(920,6789217068525479542932),(922,1843224),(923,959367887847751827),(924,869297544769216676),(929,3514721),(930,8781695141207856496798),(932,1144050651774042168),(933,1414199006430928922),(934,272378244514564317867667767337),(935,127243501266566929411661865),(936,3481959),(937,3383659),(938,3416427),(939,3481963),(940,1153061707843330255),(941,77682892889230488867553438),(945,3481969),(946,7527140876319328600212),(947,208919289897019),(948,9298230999067840258243),(949,129758144512175),(950,15704498285),(951,819747501359243321),(954,128658296987795),(955,1531270608053510173),(959,103366442524835),(960,16643858473),(962,208915598368821),(963,1071984270166769859),(968,3137905),(969,15772180658),(1000,141304224751680),(1013,1121499123700572329),(1026,999919527357005975),(1027,7084369478402897322069),(1033,141302345457866),(1082,1062978718233215151),(1084,77078319276465475716628655),(1085,112161730027669),(1086,16644882537),(1087,77380661348782630594371770),(1088,864791196093849657),(1089,6715371514092491055158),(1090,13872771290930942517352),(1091,25233924199),(1092,8560329690579088072873),(1093,206716307038264),(1094,130307363242181),(1095,1441205211434917913),(1096,990909029634605204),(1097,215509513912350),(1098,2877989338365145890834),(1099,31132717844420014532444178),(1100,8523382158137434161310),(1101,1148538865957069002),(1102,1148547112361484495),(1103,139104127639708),(1104,3383607),(1105,1697887849535651862),(1106,4464580470988974997542),(1107,2804202360970796040210),(1108,5679629344195222336144917345517590),(1109,8781717661403473027242),(1110,1531270608053510169),(1111,1612347497450889254),(1112,8670969634171584471212),(1113,13020651699),(1114,139101912670395),(1115,1139541013624758459),(1116,139103053766828),(1117,187475256262750),(1118,15772475570),(1119,11437445227251558137897),(1120,999920078253678739),(1121,1720444883556851791),(1122,17114448059),(1123,140754468577483),(1124,16913375389),(1125,140203773485243),(1126,71637488735172821102379162),(1127,1071985917487964323),(1128,16040648862),(1129,2711877),(1130,38386863053417298511962137),(1131,574462213530775507571869728904),(1132,3383655),(1133,1153060607727722709),(1134,1153060608667033781),(1135,1148557009039663285),(1136,1121496924677259414),(1137,179775386009630),(1138,1040455772226789542),(1139,4685968421471253839910),(1140,210015244525659),(1141,1148557009039884481),(1142,140202431004822),(1143,3088753),(1144,3088743),(1145,3383679),(1146,3137913),(1147,25301082222),(1148,3416405),(1149,139101912703165),(1150,544757999817130445397331189810),(1151,544982289659396116),(1152,1013431976647631002),(1153,1148554809747972280),(1154,120409812099222),(1155,1153058409375342773),(1156,4612122903329330626585),(1157,3416445),(1158,3121529),(1159,68727597760572),(1160,1153058409308233897),(1161,129207314800794),(1162,169881123831858),(1163,25301082206),(1164,69827109306424),(1165,1148526768912973971),(1166,25636626511),(1167,909835989534924979),(1168,3449209),(1169,69827109380152),(1170,106664910143639),(1171,13825794206),(1172,1396151622304178198),(1173,572013784035213385),(1174,1071984270166999241),(1175,1153061707843354831),(1176,140754603008207),(1177,8781695141208057634985),(1178,3121493),(1179,1144019870951989406),(1180,71939757146614470708412578),(1181,1153060607593291957),(1182,12215287859),(1183,25703719020),(1184,1071985919501590726),(1185,9445872475962764271764),(1186,544992735221399620),(1187,131405465313438),(1188,69827109437544),(1189,25703686248),(1190,206716306726967),(1191,70124818809618394554597512),(1192,71939646596776409353797790),(1193,9334921797192333541524),(1194,25636626539),(1195,139653682085999),(1196,999920078253842627),(1197,13423149161),(1198,2039904),(1199,1148557008100188353),(1200,70126220762173494508462216),(1201,819753549076562071),(1202,631420150793214589027848200392),(1203,14228742341),(1204,32342123319906909152313362),(1205,846779546229661850),(1206,208915598417973),(1207,207263646760980),(1208,206716306628633),(1209,11363739320698083385380),(1210,11363460092572981239833),(1211,1144042963649085608),(1212,1396146674501853206),(1213,139102986403949),(1214,4464598507928680857648),(1215,13577290084191100805168),(1216,13577299093589848760393),(1217,1396148323836420118),(1218,1139547609687924923),(1219,8634076146023695310995),(1220,4685786330017304990491481010847890),(1221,130857387475107),(1222,1044962120432017571),(1223,1044962122311254174),(1224,1153058409375244457),(1225,767590531287221683573232558176),(1226,140754602025055),(1227,210015244607582),(1228,13577299093589848498217),(1229,1585320401457127449),(1230,206716306726937),(1231,3449191),(1232,193529080512606),(1233,4685896363877215911974),(1234,193520556818505),(1235,108202919607636519910039593),(1236,93090424309049696622772249),(1237,66526963810377),(1238,1139547610426122409),(1239,11363487116369903132708),(1240,1612347497450889286),(1241,6789122482486937550984),(1242,23690453052),(1243,563016481123401784),(1244,209465488818270),(1245,15503745202),(1246,1071984270166810819),(1247,3121511),(1248,71335294344902343942168755),(1249,207266331328572),(1250,1693459025222631545),(1251,25502392427),(1252,210562987048992),(1253,228706539601976),(1254,15168086163),(1255,83569393803297),(1256,207266465562718),(1257,4686017990757257584731),(1258,15168192699),(1259,8523395668385687912600),(1260,837767947586076827),(1261,14899789847),(1262,15168135351),(1263,1153061708111864030),(1264,1148557009912447198),(1265,1878059875398467634),(1266,77078319276469324007325883),(1267,2039892),(1268,70730351792736862601691311),(1269,990912328102289565),(1270,14899789983),(1271,140201558466734),(1272,102266796671027),(1273,140201558466718),(1274,12482699315),(1275,140201558548654),(1276,140203236516023),(1277,15385025960270732156983),(1278,1396148323836420134),(1279,11437445232199628939305),(1280,70124781916130796891324552),(1281,9187487471585006665908),(1282,923343489412317364),(1283,139103322218668),(1284,139103053717676),(1285,99135754491495030840434713),(1286,15906717853),(1287,1414163272303042586),(1288,3121521),(1289,7527113854721228750996),(1290,70124486750212318741995656),(1291,1040456322788008085),(1292,11806353092076122865693),(1293,13208364209916567019555),(1294,1067475172176011466),(1295,1139547610761666747),(1296,13288783967),(1297,208915598762044),(1298,210015244525599),(1299,11437481256048577101871),(1300,6653432566578375548787331332120601),(1301,8781695141206178521257),(1302,9482765994899462119626),(1303,25569468472),(1304,563016481123041336),(1305,9150593976838906544193),(1306,1558295504554115098),(1307,1062978720179642575),(1308,1071983720075485350),(1309,11806353092076122841113),(1310,1121502422638174372),(1311,15772065955),(1312,15504007314),(1313,102266125508775),(1314,1630362445917511754),(1315,127008828309650),(1316,1017936125225369795),(1317,9187518980837935972488),(1318,208920095703165),(1319,1071983718196175011),(1320,819747501359702073),(1321,7859182271295569412253),(1322,3579033167161190498332),(1323,17114587310),(1324,8781713157803979694253),(1325,13872771297529086025832),(1326,544992183452057641),(1327,15704514671),(1328,9187537021075908370600),(1329,22971951954095916701679640),(1330,579406717734580295956221730881),(1331,1135037413259452628),(1332,6287821823396858951391669190328338),(1333,1139541013624791229),(1334,100065961246871),(1335,2804229396314603143186),(1336,1153060608600088769),(1337,13577299091389214482473),(1338,869297544567750809),(1339,864790092890742843),(1340,8265136760400524181693),(1341,911194599339529463560217116776),(1342,13577348634283650588713),(1343,96721149938642137723142198),(1344,1058470717337813140),(1345,1585320401457225801),(1346,4686017990757257560120),(1347,54504960150234700149680389885052395545),(1348,1878054926790713394),(1349,1878059874593038386),(1350,109962438058089),(1351,119855291048031),(1352,1745016),(1353,111225861363988196437336105),(1354,1121527164602958025),(1355,2039832),(1356,1035951068121260128),(1357,631419546256477270822753001659),(1358,25636626535),(1359,25636626479),(1360,93090424349583742737989661),(1361,1612347497383387177),(1362,1153060608599883932),(1363,4464607521177330122808),(1364,96717644530287048760139807),(1365,1071986469458256035),(1366,105557210390581),(1367,2039880),(1368,1121466133586387038),(1369,136894902345749),(1370,229256563531835),(1371,1720568580225638479),(1372,544982287914541075),(1373,1878046129221296178),(1374,1697926886896394299),(1375,208915598368797),(1376,84627943612281336904228872),(1377,1035926878865449012),(1378,186922681409555),(1379,25502392397),(1380,6936804533563976655011),(1381,213330758180923),(1382,90069069184355891866329122),(1383,589848),(1384,12886278193),(1385,8154307660125851435165),(1387,990912328102273181),(1388,1531273906789720089),(1389,139101912670389),(1390,7859159753297432559769),(1391,864793395251757211),(1392,100065759666233),(1393,581901641568073349944506171554),(1394,563009333626552370),(1395,563016478237327413),(1396,1062978720179380399),(1397,115463853326510728799469615),(1398,1139534415548391612),(1399,210015244525647),(1400,1053958868487168084),(1401,186923084324884),(1402,17114448055),(1403,4464594007628192350258),(1404,115463853326510728799469599),(1405,5050909321196418182810300444950690),(1406,2892087),(1407,5172596350573371310845136480010426),(1408,1927599471299543090),(1410,1144045709878018206),(1411,13577299090840599732272),(1412,111225234156669792634282025),(1413,1139513522209980564),(1415,122059079737511),(1416,1139540462862295213),(1417,84628386424216047893815318),(1418,1148557009039925468),(1419,75262569062031781549850772),(1420,66801195160903945496641682),(1421,1008927823371681944),(1422,1121522761320939592),(1423,77380587575319331715063973),(1424,102266259726501),(1425,93094372344644627551658034),(1426,105565801291950),(1427,130305551278274),(1428,1396151622304178214),(1429,623993719630913865353629384876),(1430,129207784456373),(1431,13020602547),(1432,68727597400120),(1433,1148554809680863401),(1434,1711496513744961661),(1435,140204712976577),(1437,1153060608600146101),(1438,631425591033158303207332110523),(1439,120960977199251),(1440,1144045712696623286),(1441,70125372288515545213763736),(1442,918837140670292132),(1443,1693419987324641335),(1444,954870333856481429),(1445,69520023853916902279889046),(1446,124257834541218),(1447,27985420395),(1448,563008784206405705),(1449,990912328102273171),(1450,8265096213708481659032),(1451,986391685037899923),(1452,1148557008301629628),(1453,1035952722691031239),(1454,25233924169),(1455,1058467972988494019),(1456,1711436585125814331),(1457,7707630123940124206880991633326124),(1458,25637544063),(1459,126457461932231),(1460,11806407135271382786080),(1461,1148557007965921461),(1462,1139540462862295221),(1463,11476992165),(1464,819753550150434983),(1465,17114652855),(1467,68727597793336),(1468,810737553594581141),(1469,100617462005913),(1470,1585336894333083728),(1471,828761849184362517),(1472,1153060607593291963),(1473,563016480854605880),(1474,1148547113099509926),(1475,70126220951325229083672742),(1478,1153061708111790287),(1479,140754603040975),(1480,9298167941526634266821),(1482,1135030266232471725),(1483,8191340768108593004690),(1484,864793395251757207),(1485,116558635663509),(1487,56221729135165843711418514),(1488,70126220762172394527023240),(1490,106663500832919),(1492,207266330976315),(1493,1958111),(1494,13577299093589848498223),(1495,14765744287),(1496,12986944728737795022879),(1497,767586904140746849981877985333),(1498,61146719128683379337840900113948721180),(1499,1153060608599826522),(1500,94569476931739),(1501,8781713157803979784364),(1502,71335294344902343740719266),(1503,1076460377775333538),(1504,819742003801809045),(1505,1693489814769680438),(1506,136904835907752),(1507,1441187618644942880),(1508,9408915959963302092986),(1509,8191259701116008644754),(1510,9335124487216131555484),(1511,1067454278904684692),(1512,1013409982320926866),(1513,8744603467186022228116),(1514,240184850767562447870874714142),(1515,36573806514019564524101685),(1516,873797844854939794),(1517,121510733455532),(1518,9408879922918737649830),(1519,32946032777861764011687964),(1520,65893393987040003075834002),(1521,1139547610694721729),(1522,1153060608667197621),(1524,864791194214801465),(1526,8523224525002509721750),(1527,7527140876319328665753),(1528,995412076083191954),(1529,69520392793304725548499106),(1530,842274297536159913),(1531,1071983718196101266),(1532,122059079737491),(1533,8523265057399156056214),(1534,1071983720075387046),(1535,13825958071),(1536,127006949204151),(1538,1148525119041421462),(1539,1067481769782395051),(1540,1148557009174143183),(1541,8523301092793580413097),(1542,8781690634857772146839),(1543,100066833784994),(1544,959373385405841557),(1545,6936804533563641110676),(1546,4464598507928680931369),(1547,1148547113166889161),(1549,14967070894),(1550,6287802016356599324695094744039442),(1551,524943402849046212464709173394),(1553,76776124715052714621108411),(1554,15503605923),(1555,69827109388382),(1556,140754602934447),(1557,102265185853589),(1559,15705358435),(1560,9187325324955051434148),(1561,100067638714425),(1562,131407344877727),(1563,959372836052836505),(1564,9408830389920309264538),(1565,7121289989799294681252),(1566,824258248953856148),(1567,77078319276469324007325879),(1570,1144037463138140328),(1571,25637666910),(1572,986394983572717723),(1573,16913350765),(1574,13872816334623797616744),(1576,995395035397914781),(1579,106663500767381),(1580,1121496924677275796),(1581,9371900854832117121108),(1585,1144045712428490926),(1587,71335294173757310892351652),(1590,17046560871),(1591,12987408653376625033280),(1592,15168102581),(1593,999919527222878402),(1594,122608030015637),(1595,1878103311409184794),(1596,990912328102264981),(1597,15503630499),(1598,6936804533563976687785),(1599,9408879933363896836265),(1600,129208120000693),(1601,7084387493899106459752),(1602,9298023806544865337448),(1604,623989487468014358430909399164),(1605,25637666926),(1607,819738703185780789),(1608,819754098429468729),(1609,123709823869130),(1610,846777347407683748),(1611,1711473424000778365),(1612,138554371711148),(1613,13208765042928055550055),(1614,8117553791813754970268),(1615,616558219569349973360910762130),(1616,1058463023441027221),(1617,8523224523902998085780),(1619,76775497467204114939756746),(1620,1139547610761879745),(1621,8707921675710759395486),(1623,127006613586066),(1624,15168135349),(1626,1720503715952058462),(1627,108205576227017358930927714),(1628,1135017065582436433),(1630,207274854842554),(1633,1008922878185996369),(1634,208920095654013),(1636,579423041849062757504434585747),(1638,9408830389920308936850),(1643,67103463621890688830242968),(1644,210022426263679),(1645,1013430877135560858),(1646,990909029164687507),(1648,756688308402659385),(1650,9335110969269954240684),(1651,1139540462862434485),(1652,113262651203758),(1653,13826007227),(1655,71333560148283137287602345),(1656,25503309949),(1658,105565196853305),(1659,1148557009174118593),(1660,954852741670437013),(1661,999907981410926747),(1662,846779545692692634),(1664,15436079225),(1665,17047683302),(1666,1396182408629755926),(1668,76472712537900308336287896),(1669,1053968769662337179),(1670,1144045712428327086),(1675,9445872506752915439803),(1677,572023680512360504),(1678,873797844385079445),(1679,106663500783767),(1680,207270828261501),(1681,7084387462562756493368),(1683,67103500542409780936261790),(1685,11437846116895210397755),(1686,8191345281055881461946),(1688,846777347407716521),(1689,77682818958157147962515625),(1690,102766516906484831129059382),(1691,1414235848190681114)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x279401b84c71535 0x141c1a7848306a2 0x2a6c2f788c49537 0x27a254dc47f12ca) (w 0x120c01b8879098e 0x21e6283837108fe 0x34b40ea816717b5 0xdc443c81c318e6)) (q (w 0x2a6c23f89650a0e 0x184c11f8cd682cf 0x3c242835d0052 0x41c5208905078a) (w 0x12d42c68037167e 0x17c42f785070966 0x3422541c382ce 0x434333845b120a))) (q (q (w 0x70c26280370212 0x141c0b385ef0be2 0x4dc5fc898882cf 0x70e2838035078e) (w 0xd64639847f15fd 0x59e0b385070496 0x1d4443188af10c9 0x283427d424b8ef2)) (q (w 0x13ee037826a86e3 0x236a333c117043d 0x172c43148798cb2 0x15b62b68830915f) (w 0x29b41a6858d1a4d 0x2d9c23e8485020e 0x141c0b384b3096a 0x21f462582c291b7)))) (q (q (q (w 0x113c2e585fe920b 0x21c4430883910ee 0x1de448587630c5a 0x21f462586170ee6) (w 0x120c46d84c712cb 0x236e23f8a9102ce 0x29c24c4c16710c5 0x2d7c63949e98cb2)) (q (w 0x149c0eac4c703aa 0x236c1a785ed0062 0x149e1a284830a0e 0x2c4254dc69d1595) (w 0x279256ac4c70b76 0x141c4588ad50906 0x17ac1eb48b191b6 0x22c629388db1162))) (q (q (w 0x2a447e81a90dc9 0x8b40a4888100e6 0x163430982fd08ea 0x190417881e903da) (w 0x314015889f0a82 0x7541fa80bd07b2 0x131c25a88790966 0x59c283804b11b6)) (q (w 0x2a60aa84b480e7 0x23b205ec7671019 0x2d7c25a83c9020e 0x242c05e8868820f) (w 0x218c2b386170ee6 0x1ce0b388b100e6 0x17ac1fd88cf0a15 0x167c06284ba817b))))) (q (q (q (q (w 0x1e4c5968149801e 0x120c61f823b05fa 0x7520aac50711b6 0x1cda0eac4c707b2) (w 0x11c44ec836f07c2 0x3c33784c9098a 0x227448983fb0196 0x7542418037171e)) (q (w 0x32e46d8507147e 0x141c51f81d510d1 0xd1c33741e991b6 0x28a43e541ed8ca6) (w 0x1a5c25b844f0e0a 0x16d440f88590f62 0x1b3c181862d03a2 0x1c5c00e8467101a))) (q (q (w 0x1dcc48586310ef2 0x63c41885670c2e 0xcc083815517b6 0x7544c481e90196) (w 0x1cc4588a3f090a 0x141c46d81670a4e 0xd3c05e83d680e7 0x31cc69340bd91b6)) (q (w 0x12f405e88db16be 0x2a205ec50700e6 0x12f42498b5f18e6 0x28fc283807311b6) (w 0x240405e80c5001e 0x1cc25e850716be 0x2d0a039ca9111b6 0xee41c840a98b06)))) (q (q (q (w 0x3162048518817b 0x186a039c48100e5 0xe2c22d40cb9922 0x29144384107886a) (w 0x904132415590ee 0x7461648bd282cf 0x1f2c568871f103d 0x32120eac8590f62)) (q (w 0x41c25d41e990fa 0xc0e2b78618820f 0xc401a8539131d 0x1f5c3c287f087b3) (w 0x242c45082711006 0xf864f887730ee2 0xdc631f83710c75 0x218a249c0731081))) (q (q (w 0xa64573450b8ada 0x15b614689fc8a4f 0x152a2c6c2f514a9 0xe437186710baa) (w 0x26bc1298aa903b2 0x167e119828d05e6 0x1b3e29c857b0cb5 0x302372c38b172d)) (q (w 0x1694060cbcd0c6a 0x1b942b147058a72 0x19da38fc00b0a76 0x74c16c473785ea) (w 0xf8a0e9c2f506ca 0xcac5da43e38822 0x104614688828657 0x1d9e3fd828d103d)))))) (q (q (q (q (q (w 0x34dc40648778c36 0x220430d87730dde 0xaf42c58a3290f3 0x4411980ab05c2) (w 0x2b422783d30ff6 0x207c3bc87170dde 0x2aa2c5c773101a 0x2c2400887cb057a)) (q (w 0x20c4227858b07a6 0x1c5c3b180ad10f2 0x1a9c30b881f0ef2 0xefc250885910ca) (w 0x143422d88ed075a 0xd141a9820d0e3e 0xd428380730be2 0x34aa008c34f0062))) (q (q (w 0x23c05180a5035a 0x26c41d688ed130e 0x2034106820310c6 0x196401a804b0062) (w 0x1de43a8850710fe 0x1b92051c7711142 0x21f405140ab8016 0x2082051c34f0022)) (q (w 0x2f0c443861b051a 0x4443f86590146 0x342a051c507069e 0x1fa410981a902be) (w 0x1ed412882df06d2 0x116c1e4848f07b6 0x5b403c88ed0156 0x2284345826f04e2)))) (q (q (q (w 0x29743b8877d0f9e 0x7dc3ff8233110e 0x2174408886d1046 0xd403980a3108a) (w 0x21fc32c804b0062 0xd4c1a785070022 0x295421285188023 0x21643f28aa90dc6)) (q (w 0x2034420881f03a6 0x1d0c3bc87630dde 0x1dcc3be868b0ef6 0x8b405688810c2e) (w 0x4cc3098a3f096a 0x3c06984cd0b5a 0x2f342d285650e0a 0xf64329820906b2))) (q (q (w 0xd3c0fa80730a72 0x442f68353068a 0xbac00740a38a0e 0x3043b540ab8062) (w 0x3062f686530412 0x339a0e9c5991459 0x6a416681631172 0x7de24783db035a)) (q (w 0x1ef2128c34f1019 0xf242cf83db0352 0x9c403c88ed075a 0x1fec0fa803513fe) (w 0x1dc445087790ea2 0x1dcc36e877d0d16 0x2164440881f0c32 0x28fc116814310c6))))) (q (q (q (q (w 0x15045e680d30c26 0x12c1a983450266 0xd641048203041a 0x1eca099c5070bda) (w 0x7dc24787cd01c2 0x9c403c88ed0792 0x20843fe828d0466 0x7dc1e4414390b6)) (q (w 0xa34138807911da 0x1fe440e89930466 0x7dc3e541f58096 0x9c403c88ed0792) (w 0x23b2166c23313fe 0x1cc5ad84a10106 0x339c67788b885d7 0x1efc3eb83db95b6))) (q (q (w 0x123c3d180e105be 0x185c3b888a1059a 0x22041ed8410859b 0x7dc47642cd859a) (w 0xf6c440827100f2 0x1fcc1198a5d0f82 0x22840a181f5059a 0x141c02586170ee2)) (q (w 0x74c43a83f505d6 0x194c09980ab0182 0x80c1ac84930412 0xd4c051887d041a) (w 0xd3c00883450bda 0x461288507006a 0xd141a98cbd10ed 0x464338011069e)))) (q (q (q (w 0x1a2c406874b08ad 0x29343c1878f0dda 0x235c398886910b2 0x263c00e86110a7a) (w 0x30ac31084910c4a 0xd1401a845b015a 0x1c7c32989e106a6 0xc42f880f1041a)) (q (w 0x141c039804d091a 0x18841ec40a38022 0x1342f886530146 0x4628380730022) (w 0x219a051cd050fc9 0x1e043e540ab8d4e 0x256420c88988183 0x7d6657813380e6))) (q (q (w 0x3a0fbc3990d29 0x1ea2099c2490266 0x60c5ee4209823e 0x9462e88694841b) (w 0xd92166c5d114e5 0x7840e642eb843e 0x325459281a687b7 0x34cc666815f02fa)) (q (w 0x14f439844118556 0x207c15187ca884b 0x115e49e87008547 0x339431a81c10b4d) (w 0x17ac32983fb1136 0x1436008803688b7 0x20643ef84490f55 0x2ab416c4449907e))))))) (q (q (q (q (q (q (w 0x1bbc40687e50462 0x2e7c61c42d98ee6 0x16ac12388b91642 0xfec2f580330e42) (w 0x30ac5908268848f 0x227425d85a70c72 0x85c019824703a6 0xfec09b865306b2)) (q (w 0x62a0e9c5eb19ee 0x41c4764147828e 0x32e2083c10d0212 0x216453d85ff138e) (w 0x1dcc3bc890b0ec6 0x62e62580ab0c2e 0x44123c107006d 0x1bbc0a9458b8a0e))) (q (q (w 0x1df434587730dba 0x2204406881f0c36 0x22e431c8635165a 0x27bc1ac8347175e) (w 0xf5c01b85390a22 0x54e28380110b16 0x13fc3f28341103d 0x5221a0c9f1101a)) (q (w 0x21020a4cb2d147e 0x1b741a044ff8682 0x9ba1a0c9c50ee6 0x1fc440785d508c2) (w 0x84c1b445998c1a 0x20843d98143023e 0x16ec265804b10b6 0x123c5f48baf1172)))) (q (q (q (w 0x54c08688ed0792 0xd542c583d706b2 0x141c0088037068e 0x1df434587711142) (w 0x175423087fa8287 0x1de43a8887d0a9e 0x22842cc81430a56 0x2a0402888ff0ee2)) (q (w 0x4241d68341165a 0x16ec555818f0926 0x2ebc07a8be91172 0xd541a38073138a) (w 0x54c47683c9091e 0x4342c583d706b2 0x11862838011006e 0x1184406854b0285))) (q (q (w 0x124c1a08b2d0a56 0x16ec1d68aab031e 0x1d4443e8baf1172 0xd1c03989c50ef2) (w 0x23b41e4848f06aa 0x162c1eb835902a6 0x141c0088037021a 0x50c0a484fe8287)) (q (w 0x1cc4e287730dba 0xf242478355068e 0xd640a9810d11da 0x4401b858b07ae) (w 0x17940f641438a0e 0x141c00880370286 0xd440f441498b16 0x52400880370286))))) (q (q (q (q (w 0x2e5464c81f28287 0x54e03984a08293 0x4401b83470285 0x50e008803706aa) (w 0x20c247813303e9 0x4ce1e388ed0066 0x22a20c9c1930fe9 0x1ae450981930146)) (q (w 0x1dec45c84cb1142 0x2f044e288c10ee2 0x4dc099808f14da 0x196403980330022) (w 0xf1c47680790eb2 0x2fda047c5070286 0x23b4047891b04f6 0x50c00883c70bde))) (q (q (w 0x21944d88862811f 0x8f413240a3875a 0x28468287e5063a 0x28c4768079014a) (w 0x1de43b887511142 0x23c43e87fb0c2e 0xeec2578bca8143 0xcc28380a102a6)) (q (w 0x21fa050c08f0286 0xcc00880a10eb6 0x28604781430a0e 0x1dd45cb40a3869a) (w 0xedc07b8448814b 0x1dec3be86b90d16 0x128405486170822 0x23b448d8079010e)))) (q (q (q (w 0x29421a843112ce 0xd0c051804b10fe 0x44047887d0142 0x1cc0a185070066) (w 0x6c416c8616811f 0x74c1e385a710fa 0x33dc29480ad0c6a 0x2e3c489889d08b6)) (q (w 0x4404785eb07f6 0x70a047c1430a0e 0xcd45ab40a18066 0x23045ca81cd1992) (w 0x442838073001e 0x17bc44c833d1316 0x50c0198011078e 0x1cc04785071722))) (q (q (w 0x141c21e89e48147 0x2792052c08f0286 0x62a054c507011e 0x12bc5e580a90b92) (w 0x28c04781430066 0x1cc59e8507014a 0x28e1a6808f0286 0x50c1dd83c712c9)) (q (w 0x5fc2c340a5811e 0x29045fb800f0ab6 0x23b403984a10106 0x323c59a87ec8153) (w 0x32c3b983e11216 0x123c5e0896304ca 0xdbc04780330152 0xfdc476807906da)))))) (q (q (q (q (q (w 0x194c09b80a50a52 0x50c05185071792 0x1d5448281548153 0x2a443e86170ee6) (w 0x312c052852907ca 0x2eea052c0a3011e 0xfec44e8b951932 0x2f240478073014a)) (q (w 0x29628381430146 0x2f24052808f187d 0x219c05185070286 0x1954497850c811f) (w 0x1cc047804d0a0e 0x141c4f085e5020e 0x28e039808f009a 0x296283892f006d))) (q (q (w 0x23c039804d0022 0x197405080368153 0x3c402680110152 0x327a054c073011e) (w 0x44442440cb98a2 0x4462bd899081ef 0x2a628381070151 0xfec51b8a1d0be5)) (q (w 0x1692083c53913de 0x4ce5ca8a671486 0x12d409986210ab9 0x3c4008810715be) (w 0x194c32e85390146 0x1cc02680a90bca 0x21a2008c08f0a0e 0x23b2039c0110cae)))) (q (q (q (w 0x2d1a047c01117a2 0x1f62051c54b11e2 0xf5451140a994ee 0x2ea441141079216) (w 0x27143b981071022 0xd3c43480110916 0xd4c00886570cbe 0x13dc29184b4820f)) (q (w 0x41c43341338022 0x41e00884f71852 0x44260810919b5 0x50c08380a48287) (w 0x21a400884f70396 0xa9c3d340a580e6 0x83457a41438f82 0xf1c1a6808e82a7))) (q (q (w 0x2943158904811f 0x31c01b80c9011e 0x91a047c1070266 0x4432f84f70142) (w 0x26745a787728143 0x242c2d78b610f4a 0x280425886170ee6 0x10d4476827904f6)) (q (w 0x121c291801d1926 0x42401b81370916 0x197c27b80a10096 0x23c40f81330022) (w 0x4432f80a5020e 0x122c2d0408f90ca 0xdc468843911da 0x13dc1a8834d0ca6))))) (q (q (q (q (w 0x28604781070022 0x41c00884f7048d 0x2945e48652814b 0x4427b808f0142) (w 0x15942ae408f90ce 0x1dcc1378b4702da 0x179440686f10dce 0x27d414680730a72)) (q (w 0x4432f88c5103e 0x320a039c08f0ff6 0xf22050c80f0ace 0x23b4243852316be) (w 0x228a052c01109ee 0x21c440a888b0466 0x1e405080c9851a 0x197c32b88c5014a))) (q (q (w 0x2ad437340a18022 0x324050823304e2 0x23140528079051a 0x2f62050c0110cae) (w 0x22045f481a70106 0x28440f408384fe 0x3132050c0110cbe 0x222a042c0851752)) (q (w 0x1bec3b98a7f0106 0xdc4938203156a 0x1ff417c8567010a 0x28440187f30fe2) (w 0x12c052880507fa 0x197c32b88c509ee 0x2bd404780730022 0xfec40980108097)))) (q (q (q (w 0x2d9a025c08f0096 0x42447684bb090e 0x13dc6148037021a 0x4427b89df0022) (w 0x12c5c6808f0096 0x219c047801109ee 0x1ce14587b68097 0x4600884890095)) (q (w 0x252c4cb404b90d6 0x20e270804b10ca 0x248430d82930935 0x21943fd89970f2e) (w 0x4404180ab10d6 0xaa041c86709c2 0x9945a2807103de 0x134456d4085847a))) (q (q (w 0xf406f88a6811f 0x57c0be81aa8143 0xc8c609802a814b 0x89449381ac8193) (w 0x307a083c0350062 0x4360af823f064e 0x136a099c0111a05 0x11744274155883a)) (q (w 0x6c652185dc8317 0x322a0e1c5250801 0x15ec31441cb8b9a 0x74e29a8700839b) (w 0x18f431d831f140d 0x216422e872483d3 0x22520f6c7e5109e 0x23920f9c3af0762)))))))) (q (q (q (q (q (q (q (w 0x16ec50341f58306 0x31f4015420d8c7e 0x207449487f8848f 0xbb43cb42d98fc6) (w 0x3645ef42ed8c92 0xbbc0848b04866b 0x13944e488e88683 0xdb6346873a86b3)) (q (w 0x213c08f835910d5 0x282a1acc8590f62 0x23cc47443b78e2a 0x2fb423c84b48793) (w 0x1cc4021843a87ab 0xf5e29c8cb08087 0x2d321f0c2f70e6d 0x4442744018f26))) (q (q (w 0x10ae21583ec8823 0xc01d8a350df2 0x10c615b8bf48007 0x221a21dc9c30c2d) (w 0x301a224c5d313a2 0x21ec177896b0b36 0x116e308831b0446 0x170a230cbbf0abd)) (q (w 0x15ec11d85730116 0x11e602d846a8117 0xfb454985b30cee 0x10a41da870b0e36) (w 0xf4c2538399072a 0x1c5437987631416 0x1cfc39e87410e4e 0x113c2728013134a)))) (q (q (q (w 0x20c443587b10f96 0x1234088895b0a8a 0x872249c45d0922 0xa3c03f421d8b66) (w 0x16c057809d012a 0x87433b811b0162 0x2a1c385870f0d6a 0xfa435b87150ec6)) (q (w 0x1be439f874107ce 0x113c22e89a5094e 0x117423c40958026 0x1c32057c4910f62) (w 0x282c543821d0732 0x1cfc3a087150ec6 0x129430582e08163 0x6cc2e885930b22))) (q (q (w 0x1c3c33b86810b66 0x282c54383990e16 0xe642d8840e894b 0x874166869507ce) (w 0x203425287150ec2 0x147c08f881f067a 0x139c27180af0162 0x1bbc3798755012a)) (q (w 0x1ec44ad854511f2 0x219408887cb0922 0x20c422784930a22 0x46c34a4095891a) (w 0xb341cc84e709c6 0x282c4d0851f043a 0x254389873d0ebe 0x1f2c24887b112b6))))) (q (q (q (q (w 0x124c28888650222 0x2562468831089e 0x1c92057ca0d02a9 0x53c416845d09ca) (w 0x119c28a87a901d2 0x2c641d87dd102e 0x20e456c893512d9 0x2c40088655105a)) (q (w 0x2c640b87dd0f52 0x3a633c85310e01 0x46e01281c11799 0x239c3cb860b0e9d) (w 0x83210ec1730c8e 0x8aa0f4c1e9116e 0x23c31e420d83d6 0x2972115c657162a))) (q (q (w 0xcb431e42cd8c1a 0x129608f851e881f 0xd14257cb8f13ed 0x98a27bc65d09a3) (w 0xc745f044ff96de 0x50458b4507847a 0x282401580cb01de 0x107411e8b1903ca)) (q (w 0x143618e863d0c7e 0x148e01280ef162d 0xac46680451285 0x8f40048523154a) (w 0xc7431e863f083a 0x159e263814e8a53 0x18fc294850d0022 0x1d458b450d863a)))) (q (q (q (w 0x32c0a081e10a46 0x184c29d89768197 0x6f4131800f055e 0x28243f581c103c2) (w 0xc742b38b190196 0x143432a8491047a 0x6f6038889e8197 0xd7c2d5803507fd)) (q (w 0x5140848027141a 0xbbc1a08507001a 0xc740f78b6f02ca 0x116c3094145847a) (w 0x51464f8027004a 0x8f418e82bf055e 0x32c5b686550cc6 0x516286848301e2))) (q (q (w 0x2834177859b0c25 0x51413280751736 0xc740658b6d0906 0x1252065c491047a) (w 0x23045a98cdd0b3a 0x143432a814f0ace 0x32e065800b0012 0x1f420a2c2af04c9)) (q (w 0x198432a80cb06b2 0x2d6a065c4910a1a 0x134c5524341891a 0x14045c643598c7e) (w 0x1174572445b806e 0xa420d8bbc892b 0x256a1c4c389001a 0x11d2269c933125a)))))) (q (q (q (q (q (w 0x143664c85c70836 0x227a291c2b7179e 0x11d21b9c52306e6 0x16e450485630db6) (w 0x6042868bcf0a72 0x143615b8bcf0bd2 0x3cc042810906c1 0x29ac2dc8a090662)) (q (w 0xdcc29189e9113e 0xdce15b8bcf0a1a 0x496092810901e5 0x22ac2af85e7128e) (w 0x2c8423a839f070a 0x114c0428241001e 0x16e4504895304d6 0x2f3c29c889f14d6))) (q (q (w 0x196c2918373056e 0x6aa1b9c53906e6 0xe4405e8559003a 0x196c01484171656) (w 0x744a741ab8a72 0xe7e20d839f0056 0xee405e85970ab5 0xac11381af003a)) (q (w 0xadc007839f0356 0x227c037806b0a72 0xdcc12d823f00e2 0x143608183788357) (w 0x14341a3847f0cd1 0x3c48f83f9006e 0x89c25b81810aae 0x1bc44f802b003a)))) (q (q (q (w 0x8fc15b837300e2 0xc8c2bd857d0482 0x100c52486528a1b 0x148e30880110cb2) (w 0x20c6848cfb0969 0x247c29183a30806 0x7425b85570aaa 0x170400780c900de)) (q (w 0xadc28685bd141a 0x90411d823d047e 0xe42041c57b0afa 0x1844007850d8896) (w 0x105c120823f0a47 0x12da041c0830a53 0xdcc2aa806f003a 0xe942de85c70ed2))) (q (q (w 0xdca2aac57d0836 0x11cc06441bd837a 0x106c2aa81bd141a 0xe7a041c2b70106) (w 0x170406481ef00de 0x6f615b841b141a 0x14942fc80110805 0x6041dc80bd0ab6)) (q (w 0x89c0d781a7003a 0x3240f7806f0b82 0x6f450685290b82 0x8fc308800f056e) (w 0x20e04181ab0482 0xadc5298323048d 0x20c45e85bc817b 0x6ae3318906834f))))) (q (q (q (q (w 0x57c007853b0a19 0x33740d3832704c6 0x2f420d8417083a 0x6aa041c2b70106) (w 0x11c2e041a78af6 0x82c57141ab941a 0x186a0dec539006e 0x4940de437395c2)) (q (w 0x114c11e8241001e 0x227c19382b704ca 0x27b2092c5390cb6 0x11b4420439f821e) (w 0x1e5c64543b98e4e 0x165c1c883930772 0x3c225855b0b92 0x14e432c8083047e))) (q (q (w 0x18d4092806900a2 0x49629c8613113e 0xe4e23e83bf0941 0xdcc42a8af3108d) (w 0x72c3cb87271242 0x99c62b8c7917f6 0x2e6c0f7853b119a 0x254c131861300a2)) (q (w 0x18d432c81a70106 0xee619382b70efe 0x83c01982e913ad 0x8ec1208b2f0896) (w 0x4943bf83b90c22 0x49632c8327056e 0x1994092857d0941 0x72a092c1a70106)))) (q (q (q (w 0x24ea107c77111e6 0x7bc01583b9883a 0x9044a9826300d2 0x1a60928327056e) (w 0x3ac2af819906f1 0x114c06486110896 0x10745f8826b04ca 0xc9c04182b71276)) (q (w 0xee40d54199824a 0x6642be84a106b2 0xc9c04182b700d2 0x263a034c125034e) (w 0x254a092c1030746 0x184429d853d1a3a 0xc9c58f82628333 0x249c25b41a7856e))) (q (q (w 0xde405381270746 0x1074064802b044e 0x28340d3823d1276 0x29e0348327056e) (w 0xac26d82270255 0x445b5841d141a 0x68c1bc412b864e 0xcc464a809f170e)) (q (w 0x29c11d81830ae6 0x66419380830256 0x15ca04fc2b700d2 0x96c30940a7810e) (w 0x158c1cf89268257 0x1ce45a083a30896 0x19c05382b70256 0x27c32c82b70332))))))) (q (q (q (q (q (q (w 0x1a40368067021a 0x2ac30b409f8106 0x2cbc225891e814f 0x114c13384ad0482) (w 0x20c04f8bcf04ca 0xadc034848f064e 0x6844d981bc813f 0x4361bc82250346)) (q (w 0xd8406883fd02d5 0x18d40798bb90212 0x904007810d0cb2 0x9ac2298331047a) (w 0x16ec094806d17de 0x66404f85b9113e 0x1a615b832700d2 0xadc229852304c9))) (q (q (w 0x156c0cd8562813f 0xadc0b3809e821b 0x105c041848f095a 0xadc03488c90192) (w 0x4ae29c812a813f 0x4ac131891f1659 0x12b42cb8539056e 0x4ae04f8083091e)) (q (w 0xd1c1bc848b0cd1 0x6040ce8037024e 0x4ac2ad85630af6 0x49e0348539056e) (w 0x3c1fc891f04c5 0x179c086856302fe 0x12b429c82b7024e 0x27c0338083091e)))) (q (q (q (w 0x330c28c4083878a 0x3c11f8ac8821b 0xadc04f80670106 0x20e547885880cf) (w 0x139441d409f90d6 0x139441f4127905e 0x59e1e38ce88257 0x5920ccc2e90bbd)) (q (w 0x2b44302419b83de 0x40608080f2833b 0x33f20d0c52f1511 0x330c5be41a38392) (w 0x69e425883f107a 0x2b644d28b1d0f65 0x1e5c3cd87270e86 0x1f9c43984e50c92))) (q (q (w 0x1f920d5c85b10a2 0x311a0dec72715b2 0x32c19e81bd0f2e 0x210454b80f109b2) (w 0x6f6078833d013e 0x1d8c583848d1059 0x27c2e986490f32 0x6ac0de8857109a)) (q (w 0xcf407583790426 0x198c20e891109b6 0x21041628317143e 0x3ae07884d90196) (w 0x21620d5c0f1013d 0x113c25241bd89ca 0x278c3af832a8427 0x1ecc3da84e70ad2))))) (q (q (q (q (w 0x1ddc3d387ad0f52 0x89642c822f115a 0x2b0402d83cf08d9 0x267c3b189b10656) (w 0x129439f87410d6e 0x15a422784e707be 0x1f843ed87dd0fd2 0x8943f387a10fc6)) (q (w 0x84c3ee42259a6a 0xba63d087e30fb6 0x1caa1b0c22f1601 0x1fcc411852d045e) (w 0x2f521d1c8211036 0x28ec28f8bc703b6 0x2c4c08f80ff06d2 0x1ed21d1c3a308be))) (q (q (w 0xd863d187b306c2 0xba41b083a310b1 0x1a24352868b0e7a 0x896112872d11f2) (w 0x117c1098afd04e1 0x20b43fb87ad00f2 0x11f43f0881b109a 0x1244112860d08ba)) (q (w 0x17bc2f584e1091a 0xd4401b88d10842 0x194c1a685c90422 0x3c426c80cb0356) (w 0x28ea0d5c4e101d6 0x1d8c345832b060e 0x15a410987410e8e 0x20ac3d58843108a)))) (q (q (q (w 0x12444988b8f0b92 0x212c32988c5091a 0x20f427184e509ce 0x6ac3ef8819107e) (w 0x3c426c80cb09c2 0x24c446241ab81d6 0xd86506863c844b 0x23e439e872518dd)) (q (w 0x7b440f43a3915a 0x3ac06581ed8f62 0x136424888410356 0x4241af41ab81e2) (w 0x123405843b985de 0x2b6447c873d0426 0x2c641488570f76 0x19540588a8f03d9))) (q (q (w 0x3ac0d588410922 0x216407884d90196 0x127c4cd87a08163 0x1cea0f6c9a50fba) (w 0x1fbc27281ed0792 0x2c43f187e10fb6 0x32c07581ab0caa 0x7b2058c0f109b2)) (q (w 0x24ac43140eb86da 0x12340e681ab9062 0x3ac06582bf0cd6 0x3c440f809f0c86) (w 0xcd425440eb8c86 0x21a4362862d0c62 0x1cf4393890b0de6 0x213c4d2845d0e7e)))))) (q (q (q (q (q (w 0x3c416888310106 0x1234058898506c6 0x2dfc318408381d6 0x1cf4393890b15e6) (w 0x11c20740eb8e7e 0x2cec0478358839b 0x436086883e811f 0xda0f6c88917d9)) (q (w 0x142423b82051456 0xca432442058a0a 0xbbc2418b9a8653 0xaec19acb6f04ca) (w 0xd6611e8a3d062a 0xcc1af8625171d 0xdc1a0839e86bf 0x8f4157861306be))) (q (q (w 0xcd4131434186b2 0x1a1a19ac23d0682 0x8f44b580450f26 0x16ac20b83fe8683) (w 0x3c41ff43598b4a 0x14fc241802914b2 0xa0c30981650336 0xd4108834104d2)) (q (w 0x22f419a4341847a 0x28e219ac23d0682 0x10e42d443418bce 0x8f4177435f8b4a) (w 0xf26330863a86db 0xda1dbc3b70e7d 0x2ec10943cf8a06 0x2c243c886468177)))) (q (q (q (w 0xde41018228881f 0x8a62d685908407 0x992229c5751611 0x14041e7445f9736) (w 0x1b41568264879f 0x18ec53c863c80db 0x826104881688ef 0x216224fcb8f15e9)) (q (w 0x213c32a8489012a 0xcbc1b040958022 0x18fc0aa863c86c3 0x47c14580ba82ab) (w 0x1186230855a8177 0xbbc02280e30a0d 0x38e11e831d1616 0x194a280c2bf04c9))) (q (q (w 0x12245014503821e 0x148e22e88408a1b 0x14963e3845d0f89 0x14a6416845d1055) (w 0x14b6428845d1085 0x11da095c12b1079 0x32da23bc63d140a 0x11822aac86312ae)) (q (w 0x112e11d82410896 0x2392112c6550449 0x22b43f3417f82fe 0x5343ed45578f66) (w 0x2bc23b414d87be 0x84c41c40af86e2 0xf7e41387b910c2 0x11de40c88ad0f4d))))) (q (q (q (q (w 0xba43f680a91369 0x1e2464b83de8153 0x13f432945598e7e 0x1fbc561821c8abf) (w 0x82a10ec5450f7a 0x17e41ae80311482 0xf143c3420b8872 0x26f452381c286bb)) (q (w 0x53c62241c38416 0x120c2b3c0110417 0x198431180470b17 0x170450681f10c7e) (w 0x4420b81c30af6 0x752023c483009a 0x2cbc65145998d16 0x339c19783f100ea))) (q (q (w 0x15ec32083c90b16 0x18ec3118483009a 0x2cbc3094075808e 0x53c6548a050793) (w 0x3c29e80470c82 0x13403a81c307e2 0x3092023c0110906 0x11c008814f193a)) (q (w 0x3a03ac483009a 0x53c64e80751376 0x11c241804d0022 0x9c5068ce680eb) (w 0x28344f58640804f 0x3112023c04700ea 0x24ec47d88c71926 0x53c33189110c7e)))) (q (q (q (w 0x1d6241804d0022 0x1a2c50781950f45 0x1e7440f88590dde 0x21ac40686490f2a) (w 0xd6c27082f11926 0x9fc25c80ad18b2 0x99c63c89cd084a 0x44431d863f03e2)) (q (w 0x1d40a78371165e 0x13400880470016 0x53c5aa41958906 0x19840e1c0110906) (w 0x24da0f8c075032a 0x99e00888e1175e 0x99c021804907a9 0x24008814f055e))) (q (q (w 0x173420787ca8093 0x20c44ad881f10b2 0x44246886b04cf 0x65603a81950cc2) (w 0xbc40e58c770f29 0x12d405680450a02 0x2cbc024801d040a 0x440a780470016)) (q (w 0x65415f857b00ea 0x1234241804d03e2 0x126133804a808f 0x2c6a023c491008d) (w 0x159a03ac3790206 0x198c241804d1222 0x1d415d80470982 0x32a433188fb03d6))))))))) (q (q (q (q (q (q (q (q (w 0x11c26584c11172 0x12440e141038922 0x53e08180470982 0x130400881030091) (w 0x112a024c48d008e 0x6563088103847e 0xcb431386210399 0x9ac1208bf08387)) (q (w 0x1240b182bf1862 0x22e4248814f065a 0x72a023c483008e 0x21a46258011127e) (w 0x79c0b44049808e 0x73c00e8a4b12c2 0x53e2bd82b5091a 0x1e8c3eb82970fe5))) (q (q (w 0x2f3c504414d829a 0x1bc5b582b917ca 0x2dac20e863c80df 0x171422a84da82d3) (w 0x15fc0f7889f083a 0xc9c49d863d01de 0x73e306846a839b 0x131c03581e10a0d)) (q (w 0x2542035c0ef1412 0x79e32d80370bce 0x7c63d784e50f59 0x20fa102c4e510a1) (w 0x20243d588191212 0xa3c3f9423f9092 0x9063b787a70f82 0x99e1a9835508b5)))) (q (q (q (w 0xa3e4c08999102d 0x206214bca1112fd 0x26921adc81b08ba 0x1eec3d487af03e2) (w 0x11741cc894483e3 0x202457880f686e3 0x22c0a740f79086 0x3321eac491029f)) (q (w 0x2c06840098012 0x2e00580cc81a3 0x3a022c045001d 0x2fc007406580ca) (w 0x2fe37b8046801f 0x1b2066cc0b042d 0x1854053406d8476 0x20e28a8082814f))) (q (q (w 0x10b2076c62b01d9 0x164c2ca85d10b9e 0x14ec29e8c5687e3 0x10b632b8266881f) (w 0x146a08ac4eb0229 0x23fa07cc4eb01f2 0xb41f6444b80b6 0x12a425380030172)) (q (w 0x24bc4fb402d88ba 0x5cc4734455879e 0xa562e98295045e 0x116e45f860b134d) (w 0x1152283c4eb1761 0x192222ac65f068a 0x8bc57c456789de 0x24341884287850e))))) (q (q (q (q (w 0x23d4474457f8c2e 0x74e11a81d28b17 0x303211ac45d11fd 0x126624c89250a76) (w 0xc40638c1b0969 0x167e4a687fa8b3b 0xf3e1a783cf0ca5 0x4122d0cb6510d5)) (q (w 0xdca2d7c22f122a 0x5e44fe45c1891e 0x171e241804c8b87 0x24922eac2ad15b9) (w 0x15ec49945dd8a76 0x1eb402e883c8bbf 0x1f3c14d86e08bd7 0x214c42287b50fd2))) (q (q (w 0x20ac37087a88537 0x1e7a2f6c82d0fba 0x1ef43e387c50dc2 0x249c2f885628be7) (w 0x27ca1abc13706ae 0x3922fccc090a06 0xa2410e40e58bae 0x8763ed87e70fae)) (q (w 0x154e2a983c50791 0x1ef4321856b0439 0xd3c52b421d8fce 0x8ec0a2434f8ca6) (w 0x17642768a84828b 0x12e421b80368c2b 0x10de2ce896b096a 0x247a2cec2f10289)))) (q (q (q (w 0x40c1fe83c503f6 0x40e29c8613165e 0x108c1cd88d307d9 0x2df44d280c506fa) (w 0x1f52062c4e5094e 0x1cf40f888e9042a 0x1ca447c88f30e2e 0x7ee22e84690e46)) (q (w 0x1f140d38575076d 0x69e0fd87ab1986 0x146431685fd0c95 0x1c9c479873d0f12) (w 0x20ac234872311f2 0x69c093883b0a52 0x1e244e380c483f7 0x265c06242158e66))) (q (q (w 0x18c43c188f30dae 0x1f74028814505e2 0x8543938ad915e6 0x1f74028859c818b) (w 0x242c56c8af30c62 0x31439f873d0e4e 0x14a441587a903f6 0xfb2062c1271076)) (q (w 0x15d438e83d30852 0x5143de80230026 0x113c56c8af300a2 0x129c06c837d0c0e) (w 0x5ba093c2f10952 0x174c2ec87030e12 0x11743228575073a 0x16d409384630a4a)))))) (q (q (q (q (q (w 0x18c431689c703be 0x1c5448586f311e6 0x1cfc39e873b0e4e 0x21ac22784e516fa) (w 0x12244ae80c5034e 0x1ec4241848d0922 0x412062c84f0922 0x442e6410585fe)) (q (w 0x21942bc88ae824f 0x20cc2e58834828b 0x218c2e5886482df 0x1d8c4bf8830834f) (w 0x7ee110862d0f16 0x207a10ac4e711c5 0x1f2c625886903f6 0x20c414b89c683f7))) (q (q (w 0x1f2c40f822110d2 0x15ec0a2856510b2 0x122443281a71896 0xdec10a83b4852f) (w 0x1d0c1e98a0b134a 0x271c3c4878d0e2a 0x85642c8013089e 0x213c24485450aca)) (q (w 0x36a1cec5cf0ba2 0x146428f8af309ce 0x1e243c687270e86 0x1ec424b862d1082) (w 0x21644278363089e 0x312c1ce85cf0ba2 0x20c414b8489034e 0x69c2bd87cb028a)))) (q (q (q (w 0x36e093886510d2 0x2784093c35314ad 0x5162e485cd01b6 0x282416481eb00e9) (w 0x122402380ae80eb 0x19541a784830caa 0x17344f08a57068a 0x2102057c0db0b92)) (q (w 0x189c2128c11012a 0x14ec3088a4f0af6 0x140c057855306ae 0xd1432a834f028a) (w 0x17242e689e114ae 0x1d1204ac1a701b6 0x19544f085031262 0x2542e485cd015f))) (q (q (w 0x256c0fd40db834e 0x122406d848d10b2 0x330c3194145857e 0x7ee42487ab1032) (w 0x1cf43c4862d07bd 0x127214bc8f90e4e 0x21640fd818b8316 0x312c24687e5052e)) (q (w 0x36c00884830922 0x36e0a285cd0912 0x1d0c41882130f61 0x207c434862d0f1a) (w 0x173432a8c4b10b2 0x12443148489091a 0x1ed206dc09501b6 0x208c41a885d0426))))) (q (q (q (q (w 0x297c481886a828b 0x1ec20fdc09501b6 0xa6c2e885cf042a 0x21a440685f30bda) (w 0x21ac42780af067a 0x151452f85c90096 0xb144ad82bb04fe 0x7ec1638095091a)) (q (w 0x120c24481a701b6 0x25660882648097 0x16942d4843907fd 0x78e0f185a681b7) (w 0x26e08f82a10135 0x7ee40682ff00b1 0x85638c83ed1469 0x190214dc36102a9))) (q (q (w 0x150406d42a1898e 0x37c04e40db801a 0xdf407e409d81ba 0x19fc34b86c10cf2) (w 0xb1668b863a8577 0xc420bac4e702e9 0xdf41f642c79216 0x111c271851886af)) (q (w 0x93e12781ce873b 0x29c20c6c18d16f5 0xdfc55d43b58cca 0xd1432f84ae86ff) (w 0xf7e1fe88b2876f 0x272a1ffcb2f0179 0x30ea14ec6ab053a 0x11f2211c23b064e)))) (q (q (q (w 0x11742f5416782ce 0x16411f8727093a 0x8b453b80a90ab2 0x184c596814d1912) (w 0xd442418491101a 0x2bc1ae8a9503f2 0x17942ad84890022 0x1b3c59985df0a72)) (q (w 0x1662bd85390bca 0x15cc5c3840f04c9 0x2be11d81830556 0x7d40f6898d0bb9) (w 0x5361df857d0562 0x9a20f6c5711301 0x80a0facbc112c6 0x18a0f5c37903d6))) (q (q (w 0x18e16d82e101b2 0x366193832501a9 0x283c17081d71599 0x10401f86d50e02) (w 0x2be42178a69005e 0x191c324898315d6 0x29a2017c6ef0466 0x83c30e40418002)) (q (w 0x15f429c81e683af 0xc9c32c829a83cf 0x21f43a441f98022 0x8fe5e286288407) (w 0x207c3e582950fc9 0x63c500429b90c6 0x2364450845a85b7 0xde61838a1885c3))))))) (q (q (q (q (q (q (w 0x6be130825d035d 0x54212ec4ff0b49 0x175c5d641518392 0x9863b6862c8393) (w 0x107a214c56f136d 0x16a2217c4590b7a 0x1a144d244478a82 0x18f426a88fa88b3)) (q (w 0x15c430f445b91d6 0xc9c576446399c2 0x14e42f385aa895f 0xaf615e8c1289ff) (w 0x30f2281c23b0ba9 0x45c195452982be 0x43c289432b823a 0x78e0f18bba821f))) (q (q (w 0x9922a9c21717e5 0x329a077c0ef065e 0x224a1e0c38b0782 0x28340aa456f8bb2) (w 0x2da451845758c7a 0x6fc06d45798616 0x36e26a8a09098e 0x3360668183170d)) (q (w 0x1a432041bf8562 0x174c10242b1864e 0x16765f180aa840b 0x11222e5c9e910d5) (w 0x27a443184a3013e 0x4ca224c3b50b96 0xa7c491413397c6 0x214442a87e10f5a)))) (q (q (q (w 0x2154272892a8b9f 0x217c2eac83710de 0x175c22485ce8baf 0x2f8c2e584850266) (w 0xf7c21b4133876a 0x131c06a80c315ae 0x227c1b78a5287bf 0x254a21bc23d14e2)) (q (w 0x704071836f00d6 0xf7c21b8c231412 0xed45388be3047a 0x3432035c32713d2) (w 0x38e2d285a90ed6 0xdbc4a98c110a7e 0x190406d89e914e2 0x25242ea43df864e))) (q (q (w 0x10dc4a4885e886f 0x8161028a98886f 0x38a1efc3df0265 0x38e4f483df0c22) (w 0x10da15cc2b909f5 0x221443343df840a 0xf7c32487971242 0xae400e84b710d6)) (q (w 0x7840dd8423031e 0x190406d8a0901c6 0x27a41da8be30542 0x36e09983270b3a) (w 0x3cc1018a6d1441 0x2cbc13f8375070a 0x1c43b2826b08ea 0x24e4631847c81c7))))) (q (q (q (q (w 0x41e079810714da 0xddc0d681b1031d 0x66c15b80bd020e 0xe941c28387001a) (w 0x740718475111a 0xcc424280710b02 0x227c2dc85bb00e2 0xc9c03580db0c6a)) (q (w 0x2f8c53889e90266 0xa3c4c087c2817b 0x38e1a6880c81b7 0x5245af410785f2) (w 0x4c04d413381e2 0x26e10381468027 0x5420a3cb490dfd 0x6cc453414982fa))) (q (q (w 0x164411b83eb07ce 0x5463a9869b0b1e 0x19e443185310c1d 0x15432a86970222) (w 0x23a443583950732 0x1c9c479846908d6 0x1cec3a182f505ee 0x117410980bb0e7e)) (q (w 0xa2c48488690466 0xb7c3f2883102fb 0x6dc29a8228835b 0x1a5c32a86790c7a) (w 0xe6402a87cf10d6 0x11ac22988e9072a 0x1d543b188f308d2 0xbc417a82f70e4e)))) (q (q (q (w 0x1cfc39e87410e76 0x12c22e82130176 0x6ce474886a8363 0x1340e581331901) (w 0x6de435864909c2 0x1b7c24881050f61 0x6dc3f287850f12 0x119c078880d0c56)) (q (w 0x4cc1e441058ff6 0x1f9429c89a509c2 0x242c355874304c2 0x20c408287950f36) (w 0x13424688590c56 0x41623380f1101a 0x4ce02589b904c1 0x9120d9c1b310b1))) (q (q (w 0x13940d9879b0e86 0x414427885910d6 0x35c05c4105891a 0x26943ee403b8076) (w 0x213c0f884e515b2 0x1c9c495855681af 0x139422e89a50e7e 0x21ac233804d109e)) (q (w 0x22ec56c41b390b2 0x20cc3ee87a90ba6 0x13442784e50366 0x119c2468491029e) (w 0x6ce082885910d6 0x15dc4b68337103d 0x6cc43581050fca 0x35e06b886a836f)))))) (q (q (q (q (q (w 0x1d0c248848d0416 0x6dc3c4878d0e4e 0x6ce42c84670366 0x40c3b6804b02ed) (w 0x216443584e5109e 0x41423381b30116 0x21ac0818132836f 0x31408284670116)) (q (w 0x4140d9808b036e 0x41624681aa8117 0x134427813389ca 0x216443584670116) (w 0x5c19b880c8117 0x1c9c3c4862c8357 0x44427845d093a 0x159410d41b38116))) (q (q (w 0x14843c582c10ec6 0x216402581b304c2 0x127c3b6848d0922 0x22402741b38116) (w 0x127423582e900a2 0x9ec3938743180a 0x293450087890f1a 0x18ac1a6835306aa)) (q (w 0x44427845d08ce 0x123400e8621034a 0x6cc312865d0922 0x1c9c24e41a58116) (w 0x8ec12180a90ab2 0x1a2c18481d48153 0x213c22e849d0e5a 0x6de3f2808b0022)))) (q (q (q (w 0x207c0838a6101d9 0x197405481a5036e 0x1174315848d0366 0x12440458011109e) (w 0x27e404581870153 0x36a054c0a90116 0x98450885650eda 0x1f2a076c57b0096)) (q (w 0x972083c83108a6 0x331417885ad047a 0x61e318862d149a 0x15746078b711849) (w 0x36a0d2c53907b2 0x256c130878b0ec6 0x14e40d9c04b0eda 0x14440d941b790b2))) (q (q (w 0x6ee045848d10b2 0x22c2f280a90349 0x178c4e78bc6834b 0x1a2c083839d02ea) (w 0x1e343c787630e86 0x90440f81870f16 0x17940d286230b12 0x44427864310b2)) (q (w 0x124424681b70a8a 0x6cc0dd808b0152 0x194a083c48d10b2 0xd1452b41878cba) (w 0x27da0c3c187034b 0x41c0c385ef0be2 0x47410f41078116 0x107c221851f0c06))))) (q (q (q (q (w 0xc6c2c7840707ca 0x1404210814502ea 0x2e643b187570e86 0x1443f2839f124e) (w 0x62c23e878b0f1a 0x295c40f826108d6 0x60402585bd052e 0x15841d3852b0c22)) (q (w 0x1364599835d0ab6 0x44427845d0c56 0x123402c876d0152 0x124442c84670116) (w 0xda0a2c1070af6 0x5142f785f1073e 0xc6c04441458116 0x14423d8501009e))) (q (q (w 0x11ac15f8ba1165e 0x2ccc14b8807085e 0xf1c1e283a7080a 0x1db4246801d028a) (w 0x1364083857b00b2 0x213c22e862b08ce 0x1244054808b0022 0x201a083c8630113)) (q (w 0x2d4443284f70922 0x2164083848d1062 0x207a083c0a90116 0x2d444184145939e) (w 0x2244318859091a 0x16643c7418190ca 0x203419a82f10c62 0x124412087b11212)))) (q (q (q (w 0x216408380a9103e 0x61e045818109ee 0x1ec407582131061 0x13dc40f823d0922) (w 0x12340c382bf0302 0x22c008884f020e 0x2cc35640eb90b2 0x14bc29882dd016e)) (q (w 0x1c9c35186ed08d6 0xbe411987890f06 0x218c4068a4d02fa 0x207c41880eb0ff6) (w 0x12340c084f7030e 0x44427845d10b2 0x93404480a90116 0x9c2008c489020e))) (q (q (w 0x347421240398072 0x2102044c53d0a76 0x4ac46a408b8022 0x2a602687ab0fea) (w 0x1d0c3b888f301f1 0x5e413740eb8ef6 0x41e670814281f3 0x19220a1c23b1179)) (q (w 0x2cbc200417d8f2e 0x1c0411c81508303 0x61e1df847c82a3 0x2a6a0c5c0df0625) (w 0x7bc2e241b3953e 0x199421388dd095e 0x17c30688fe836f 0x18643b986dd1542)))))))) (q (q (q (q (q (q (w 0xf1c24c405f8532 0x99415b81648377 0x78618a823d04d2 0x7c618785b70875) (w 0x15342a8852f0765 0x5b42b288a48407 0x179c1e383410ab6 0x1a7a103c53919d6)) (q (w 0x82e29c81830682 0x1dc445089db1a09 0x18e09c80628437 0x19cc2ff844d0d25) (w 0xba09cc52f0a92 0xbe48e82330082 0x8ec56d806d048d 0x14c0fe82748083))) (q (q (w 0xe20fec6af0d3a 0x37c50c4039807a 0x7f4354803900c2 0x7f6205862c80c3) (w 0x24458980790725 0x21c600847c8453 0x9f409f8b4a848b 0xc1c129413f8476)) (q (w 0x94e2e88bac848f 0x16941dc843917fd 0x1a5212ec76b0b52 0xa041b58bc7060a) (w 0x36c42c4269843e 0x2162137c7990ec6 0x213c22e84890746 0x12443f287b1013e)))) (q (q (q (w 0x21a419b80cb0912 0x2ac2138c48d0022 0x21ac42784e50096 0x21a213ac48910b2) (w 0x2c9450a408b8116 0x83450a427b863e 0x9ec06a8641004a 0x18842468491003a)) (q (w 0x2c41a68275058a 0x22c06583370912 0x9d607882b50692 0x9ee141853f0aa5) (w 0x3c4138c2711081 0x32d213ec6290caa 0x21ac42c84e504de 0xcdc078884f069a))) (q (q (w 0x1224025827512b6 0x9c6112827084df 0xb12137c0f104de 0x2b4a137c26f0c4a) (w 0xb242ba81550b36 0x16b413e826f0c6a 0x277424480f10486 0x9be171804e82ab)) (q (w 0x249431e832100ee 0xa0c29f827b0c4a 0x9d42488243117a 0x9c213dc0cb13ba) (w 0x35c086427181e2 0x1d0c435884f09ca 0x32d43cb879b0e4e 0xd34435885909ca))))) (q (q (q (q (w 0x32c078884f04e2 0x55206bc4890922 0x35c45e827b0b0a 0xbba06bc2750486) (w 0x3e29f859b001e 0x35e045848d01ad 0x35a062c0c510d1 0xc6c04240d78906)) (q (w 0x1e4c1418924810b 0x15ac3e541558486 0x10542d3424390c6 0x12444b14271883a) (w 0x2bec2ad427588fa 0x35c1cf827484f7 0x43c2d5838b0c26 0x120c078865506b2))) (q (q (w 0xfc2a38138821f 0xa044d184a903b2 0x14c440f885905da 0x1a8c3f28863109e) (w 0x210436f884f08ba 0x1e7437987630d16 0x19243cb87950f32 0x4e6435809f0ff6)) (q (w 0x8b409c83c504f5 0x32c07880d70c26 0x275413dc6630caa 0xa0c241810f038e) (w 0x43e44f80d30b5a 0x184c007c611001d 0xa0c45b889f038f 0x10fc21e827484fb)))) (q (q (q (w 0x12b448f40338066 0x4e4145c3c5091a 0x34c2d680cb0b2e 0x195406b8663113e) (w 0x22cc116848301e2 0xd413d413984fa 0x9f44598139021e 0x3c06985ad0906)) (q (w 0x43e14188b7113e 0xfe409cc2e70b55 0xa0c45b889f001e 0x144c13a427b9166) (w 0x3c406b827b073e 0xe2c09c42758906 0x22dc44f800f04ea 0x43c1a788b30506))) (q (q (w 0x120c14585fa821f 0x232c01985971166 0x184c06b810f0422 0xa0c45b889f001e) (w 0xce46589e0801f 0x1afc01d82470171 0xfc07d83830cf2 0x1b7c37984a9094e)) (q (w 0x268c3cb87950276 0xa0432482ed0652 0xb945e640b9845e 0x172410285390c26) (w 0x43e190848301e2 0x1b7c3458aa105d5 0x43c32387970f3a 0x4ac17888b5080e)))))) (q (q (q (q (w 0xa0411784ef09da 0x139440e80cb0fc6 0x287c24180f1109e 0x43e06b87fb001e) (w 0x4ae1e2862108c1 0xa5442d853913aa 0x190431e80b10f92 0x13943f1881d021e)) (q (w 0x3c442780d70ff6 0x3c50f80cb0906 0xcc435410f8506 0xd3a019c4e1021e) (w 0x4e632a810f9196 0x8843de85250171 0x207c427828906ca 0x1fec168879d0d16))) (q (q (w 0x81632480f101ae 0xb1431e80b105e2 0x21ac0078a1f0196 0x84601984830272) (w 0x3c50f80cb0409 0xcc241813910d6 0x2704309420585e2 0x88645a853f07e6)) (q (w 0x1fec17680830325 0x11dc3ed408381ae 0x1e416c808306b6 0x35c0788077009e) (w 0x1de37487271166 0x1be43ef80a91031 0x213c06b8077015a 0x1e54379879701e2)))) (q (q (w 0x275429c84910c92 0xbc419082050442 0xa0c0078a1f0196 0xcc241813910d6) (w 0xd6c5d9852c80ef 0x87411786a308ba 0x1ba4427852b0a72 0x35c14d87fa8107)) (q (w 0x275409580cb10d6 0x2c432487970106 0xcc10880770c82 0xa0c0078a1f0196) (w 0x4e443580d70ff6 0x7c48301e2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,856754247476720975063967506451),(3,224854557343762),(4,981874339568910491),(5,981891931754954907),(7,1139547610694811835),(8,16711131221),(9,84628386370172851560062998),(10,812168458712587121297870618648),(11,1144037462735388731),(15,69822948220969),(17,224855228514332),(19,1139539363350618269),(22,3858478138927570461853956096910640642932310037),(23,69293757928318546660364353312410288152),(28,1396146674501591059),(29,1270046982769172501),(32,76472085190970317695426713),(33,524942193923226597285644402839),(34,106663500800149),(35,139104932937947),(36,16712024283),(37,16712024175),(38,136904634491092),(39,7158138430403755819156),(41,1252017190694215701),(43,186923084324932),(44,1148554809949610153),(47,4464580486932564713501),(48,3568541200344887694725964696079522510946893845),(49,427443507701435880969120881308097438867479),(50,873787398689071253),(51,586854611536437669914335322265),(52,9335119981415266427049),(53,9335110964320407085237),(54,846777347407585433),(55,77380661434341675719106713),(57,9150269673678358126647),(58,5192923327831825979874024357298328),(61,98966449619093),(62,13577299091390355578949),(64,873798943896707223),(66,8744716069821694279861),(68,69823841733316148160954521),(69,16913473748),(71,1153060608600187061),(74,64382458077957500022702242),(75,10330856755609555116052),(76,693326213760490889654258810900),(77,100067035119783),(78,10330451431642890444808),(79,139653010899039),(80,22972025817643301749407765),(81,299614738804488120801866293303),(82,70124486763725866201800840),(83,25234571385),(85,16644636777),(87,8560329685081529950377),(88,9187487476534151176361),(92,314465183092924285932586590261),(93,3578997148810605944857),(94,9335110973667598205121),(95,139104932815041),(96,16644374633),(98,9372081033454378475688),(100,61662338072320388378099860),(101,139104932552885),(102,70126220951334574999658665),(104,981891933634019483),(106,1139539913106489500),(107,16711639223),(108,76473229051237971831095449),(109,911184322289327003306744938593),(112,544988885588189209),(113,17114259514),(114,215511728971806),(116,126045163873535462872596498),(117,207266465456159),(118,616564870321790012533106516065),(119,9335047897981899915421),(120,136903896236219),(123,5111746645579663416925184821362772),(124,11437445227251558137903),(126,856739739813442738857416294421),(128,66497856770734982150938772),(129,75264303281177234289107112),(130,1121522759576068190),(131,864783497633407033),(134,12987516750769710415956),(135,140754603040955),(136,1153058409308135593),(138,1585336894332592153),(141,9335124487216131694765),(144,29319255323512129057988617),(145,15101321390),(146,76775349875234925046055073),(147,17114587319),(150,1612345848115879971),(151,140201021522070),(153,1121522759576068187),(154,1071984267951423590),(155,113812339900598),(159,569516497928940579173858214038),(161,129208119910581),(162,105563317608481),(163,579425459442407026887769653397),(164,71031291808899631072706723),(166,1040442027794686121),(167,1121523313090568344),(168,69294386187834501602953923268027310108),(169,1148544912062865577),(170,129205167120535),(171,1744968),(174,71335294173751263377039523),(179,8523395667286511960214),(180,77380661434337277672652981),(181,8671010170415783207082),(183,1053968770064572488),(184,13208364209916566904867),(186,1585320401255800863),(187,139646366236780),(189,1071985919434211494),(190,28186763358),(191,1040455772226789539),(192,1058470170266607778),(194,1040445327000658083),(195,127008492822678),(196,1040440927611838622),(197,22971952030670855738851349),(198,8486326532155280474265),(202,1044962119291134120),(203,4464440851153048338457),(204,8560329705974935371934),(205,130303403532450),(206,13577668421745044684880),(207,74962182506741866738270393),(208,1878057675569782834),(209,1058449279075770522),(210,17114587329),(211,15705358447),(213,9371954901876137689256),(214,41376278269179289965490234996426203161),(215,70124671222156655263391880),(216,2821383227734903643823954465701896608725524505),(217,115466435870718982831431710),(219,1139534413736353957),(220,777516413555760094553181634597),(221,1071983718800220311),(222,123153825914971),(223,70126220951334575603638441),(225,626472924107811030752149340312),(226,1058459173606678686),(227,71637525628660968320155805),(228,13577290084191503392815),(229,25637667050),(230,9445872482560035299477),(231,186922681393172),(232,8744752085973725454484),(233,1878059873988960291),(234,11806925119055035826236),(235,1144042956333580344),(236,96725429056284504722128941),(238,1657385142991847469),(240,7121285485099551572116),(241,8781713157803979808954),(243,1058472919515340958),(244,1153060608600187067),(245,77379997081325300033585312),(246,13577348634285529899081),(248,563016480854548525),(249,31132533399492327435911186),(250,56826228951972104599961751),(251,210473383425532540429361463324),(252,77078356106899379256303797),(253,6862751776163257270292),(254,14021110831814080569376),(255,15680227885003563155494),(256,574473698252265855907775398024),(257,886463599641382996312943296550),(259,581901641051496926143844900914),(260,7379562404181669642273),(261,1058472918978584745),(262,130305014243502),(263,25302122730),(265,1585320400047841305),(266,7890714022367577188123653593120794),(267,13020618931),(269,13909844939554049941557),(271,2878034384807786692636),(273,918837140468826260),(274,1148557009912389819),(276,381157461705111694155380141632488449941529),(277,1148557009039925429),(282,544985588395606036),(287,1153058409241051304),(288,864791195288797241),(289,15436415081),(290,1040453572264124569),(293,1697985717815017510),(295,1531270606644224051),(296,33551639448860288771932188),(297,13577290085840837943343),(298,12765570287405265018909),(299,487301631484059932586579860380762268467218),(302,5152316418058797682647630043562154),(304,25503285373),(307,1153061708111814839),(308,6490564214786651952120659947274268),(311,58639875962840374909780116),(312,1071985918763180202),(313,93699942266246004316979238),(315,1396148323769171990),(323,115463853326546462927396895),(334,4612231011160864235561),(337,105564391546937),(344,9335092953770188251305),(349,470965917450376662092883498898317918773266),(350,6936791018366443921556),(352,1153058409375260853),(353,68727597793384),(355,229256563433501),(357,5030565002197725974164590453653668),(358,544992185331146793),(365,4706088538500487376354342432161928),(368,124825649627337668243677225),(382,15772082339),(384,210564866211900),(385,1693479915003781176),(388,105565196886077),(392,208915598319645),(397,112162871140533),(401,112163139592373),(402,869294245160394905),(405,7464199113295060534023777998610465),(408,1139516820879220884),(409,8707921672961711882405),(427,12175328513094859710533),(429,981901279884894272),(430,130857454854339),(431,1062978719843999914),(432,1153060608532717725),(438,846779546430947482),(440,4464580490232441970761),(441,206720401080441),(444,11806353092075854405661),(447,229252805451826),(452,8670893063630996660410),(457,74961924220797439194628246),(462,193520556793935),(468,13577299093589781389353),(475,140203504967873),(480,76775497467204114939699395),(484,15168192693),(487,1153061708313141435),(490,136904701305001),(491,129208119943349),(493,1053937981793280162),(496,1769956439361036347),(497,70125962633868248935350408),(504,896301233387681435252978597906),(511,7859231816389833957545),(519,127008827957397),(520,2089050),(524,121510263587013),(529,1139516820879220900),(531,139103993340097),(532,8486258947371389780024),(533,12175328522440708546626),(534,1148557008972816567),(536,869297544567824553),(547,1062978718233084067),(549,4464494916889773056025),(553,13577299087540454170665),(554,140203236532417),(555,1878101112252022866),(556,4464580493531580801080),(557,9445881522748330254529),(559,64080005244108910235967640),(561,13872708231737985540161),(562,127006949253303),(572,1531270608053313561),(585,633902076091179209434537353301),(586,4612172461069321281586),(588,1071983718196240535),(589,1646616),(591,140754603040951),(594,1585320400517603353),(600,126457260343401),(616,140754603040961),(617,8781695141208057634921),(622,7822284278447064383545),(632,3542202753600092225566),(635,140204444573889),(639,1058472919918264490),(641,959370087005331609),(643,12987079838375883579423),(645,126457259958377),(646,1121512868334223540),(647,140203773452471),(648,140754603040999),(657,14227824723),(659,68727597441077),(660,824258248953847956),(665,1441187618913452079),(667,14905446649199556313122),(682,886441843551989960257565425762),(687,140754603065569),(691,210015244476447),(694,11437526296992921608230),(695,1765480880367058974),(697,1040432131384615062),(698,77380587561803036952789180),(700,96718677800160054162595872),(703,563016480854548509),(709,207266465456219),(710,240184850767562451169409482780),(716,15975889279713394491452),(719,206720400826433),(720,25637667055),(727,29621818896379103888711705),(734,16913375466),(735,1071985919098437741),(736,206721676394617),(737,11437445228900892729391),(739,16711991515),(742,17047568495),(752,210015244574767),(753,38085258972482823352860702),(762,3948067147619131342889),(764,9445881522748464570551),(772,186923621195796),(775,235302065684530),(778,4686017987457850138680),(808,1414166021082095642),(819,29319329160039565273341980),(824,3800475159739217780754),(825,213859441066002),(826,216058464321554),(827,216059135492124),(828,218257487577106),(829,563016477834674229),(830,222655534088210),(831,220457182003228),(832,224855362748446),(833,27985420396),(836,3514709),(837,3547457),(840,3252489),(841,213310356422684),(842,2878034374362090684444),(843,217708402933788),(844,220457316237342),(846,213860246470686),(847,13826007223),(848,217708537167902),(853,229256563482677),(857,3252503),(860,3514649),(861,4464494904794943995929),(862,3219739),(865,7748648061243099940566988172492855),(868,3219749),(869,30830043577578349324943378),(870,3252519),(871,1121525515335098537),(872,3219755),(873,15436079215),(876,92367097372725),(878,3416373),(884,3449143),(885,272379151245845020691453591590),(887,3416379),(889,3416411),(890,208915598319661),(892,1558297154224300058),(896,229254751731762),(904,60453375215072732934578270),(907,3481929),(908,3187019),(909,3219787),(915,3449173),(919,1441187618913443881),(922,1843224),(924,869297544769216676),(929,3514721),(934,272378244514564317867667767337),(936,3481959),(938,3416427),(945,3481969),(946,7527140876319328600212),(947,105565331071033),(950,15704498285),(955,1531270608053510173),(959,103366442524835),(968,3137905),(969,15772180658),(1083,206721072414841),(1086,16644882537),(1091,25233924199),(1093,206716307038264),(1094,130307363242181),(1095,1441205211434917913),(1096,990909029634605204),(1097,215509513912350),(1099,31132717844420014532444178),(1103,139104127639708),(1104,3383607),(1110,1531270608053510169),(1114,139101912670395),(1118,15772475570),(1119,11437445227251558137897),(1121,1720444883556851791),(1122,17114448059),(1135,1148557009039663285),(1140,210015244525659),(1143,3088753),(1145,3383679),(1146,3137913),(1147,25301082222),(1148,3416405),(1151,544982289659396116),(1154,9298276034515498410105),(1156,4612122903329330626585),(1157,3416445),(1159,68727597760572),(1163,25301082206),(1164,69827109306424),(1166,25636626511),(1168,3449209),(1169,69827109380152),(1170,106664910143639),(1182,12215287859),(1184,1071985919501590726),(1186,544992735221399620),(1188,69827109437544),(1193,9334921797192333541524),(1194,25636626539),(1197,13423149161),(1198,2039904),(1199,1148557008100188353),(1201,819753549076562071),(1204,32342123319906909152313362),(1205,846779546229661850),(1207,207263646760980),(1208,206716306628633),(1209,11363739320698083385380),(1210,11363460092572981239833),(1212,1396146674501853206),(1213,139102986403949),(1214,4464598507928680857648),(1217,1396148323836420118),(1224,1153058409375244457),(1226,140754602025055),(1227,210015244607582),(1230,206716306726937),(1234,193520556818505),(1236,93090424309049696622772249),(1237,66526963810377),(1238,1139547610426122409),(1240,1612347497450889286),(1243,563016481123401784),(1247,3121511),(1251,25502392427),(1257,4686017990757257584731),(1262,15168135351),(1265,1878059875398467634),(1267,2039892),(1268,1148557008972718273),(1272,102266796671027),(1277,15385025960270732156983),(1278,1396148323836420134),(1280,70124781916130796891324552),(1283,139103322218668),(1284,139103053717676),(1291,1040456322788008085),(1293,13208364209916567019555),(1298,210015244525599),(1299,11437481256048577101871),(1303,25569468472),(1306,1558295504554115098),(1311,15772065955),(1318,208920095703165),(1320,819747501359702073),(1323,17114587310),(1325,13872771297529086025832),(1329,22971951954095916701679640),(1330,579406717734580295956221730881),(1334,100065961246871),(1335,2804229396314603143186),(1338,869297544567750809),(1342,13577348634283650588713),(1345,1585320401457225801),(1349,1878059874593038386),(1350,109962438058089),(1356,1035951068121260128),(1358,25636626535),(1359,25636626479),(1361,1612347497383387177),(1363,4464607521177330122808),(1367,2039880),(1369,136894902345749),(1371,1720568580225638479),(1372,544982287914541075),(1374,1697926886896394299),(1375,208915598368797),(1378,186922681409555),(1379,25502392397),(1380,6936804533563976655011),(1381,213330758180923),(1383,589848),(1388,1531273906789720089),(1389,139101912670389),(1392,100065759666233),(1396,1062978720179380399),(1399,210015244525647),(1401,186923084324884),(1402,17114448055),(1403,4464594007628192350258),(1413,1139513522209980564),(1415,122059079737511),(1425,93094372344644627551658034),(1426,105565801291950),(1427,130305551278274),(1428,1396151622304178214),(1431,13020602547),(1432,68727597400120),(1435,140204712976577),(1452,1148557008301629628),(1453,1035952722691031239),(1454,25233924169),(1457,7707630123940124206880991633326124),(1461,1148557007965921461),(1462,1139540462862295221),(1463,11476992165),(1465,17114652855),(1467,68727597793336),(1468,810737553594581141),(1469,100617462005913),(1472,1153060607593291963),(1473,563016480854605880),(1474,1148547113099509926),(1485,116558635663509),(1490,106663500832919),(1493,1958111),(1498,61146719128683379337840900113948721180),(1499,1153060608599826522),(1501,8781713157803979784364),(1502,71335294344902343740719266),(1504,819742003801809045),(1511,1067454278904684692),(1515,36573806514019564524101685),(1519,32946032777861764011687964),(1524,864791194214801465),(1526,8523224525002509721750),(1527,7527140876319328665753),(1533,8523265057399156056214),(1534,1071983720075387046),(1535,13825958071),(1540,1148557009174143183),(1544,959373385405841557),(1546,4464598507928680931369),(1547,1148547113166889161),(1550,6287802016356599324695094744039442),(1553,76776124715052714621108411),(1555,69827109388382),(1557,102265185853589),(1559,15705358435),(1561,100067638714425),(1562,131407344877727),(1563,959372836052836505),(1570,1144037463138140328),(1572,986394983572717723),(1573,16913350765),(1579,106663500767381),(1581,9371900854832117121108),(1587,71335294173757310892351652),(1590,17046560871),(1592,15168102581),(1594,122608030015637),(1597,15503630499),(1598,6936804533563976687785),(1599,9408879933363896836265),(1600,129208120000693),(1605,25637666926),(1610,846777347407683748),(1613,13208765042928055550055),(1616,1058463023441027221),(1621,8707921675710759395486),(1624,15168135349),(1627,108205576227017358930927714),(1633,1008922878185996369),(1634,208920095654013),(1644,210022426263679),(1651,1139540462862434485),(1653,13826007227),(1656,25503309949),(1658,105565196853305),(1660,954852741670437013),(1664,15436079225),(1677,572023680512360504),(1678,873797844385079445),(1679,106663500783767),(1680,207270828261501),(1681,7084387462562756493368),(1685,11437846116895210397755),(1688,846777347407716521)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x122400784830115 0x139405c87e4801f 0x213c22e82d112ba 0x1fec43580cb01e2) (w 0x2104008886901ae 0xc5c2ba4033903e 0x3c400780330cc6 0xce00888690912)) (q (w 0x4443482251082 0x82203bc4831082 0x20e28c851b089e 0x2a64e389bf1545) (w 0x213c22e85af0f61 0x124431f82f10fca 0x35c3fd80330caa 0x3c403b800f185e))) (q (q (w 0x21a424480b10196 0xce24188410022 0x1f94117874d0f95 0x12c61787fb10c6) (w 0x3c4427845d0486 0x35c03b800f0196 0x1f12058c8410066 0x4442288430152)) (q (w 0x35c3fd80b110d2 0x120c0198077001e 0xce0a083da801f 0x1f2c3d880131061) (w 0x195411f401390b2 0x3c6224077855e 0x22630880888153 0x120c40c89090f55)))) (q (q (q (w 0x444ae800f101a 0x19aa058c24110d2 0x2e624482c116e6 0x20643d584dd1211) (w 0x203424880b90906 0x21a4008895d001e 0x2e42bd80b08173 0x2c424b88408163)) (q (w 0x3b2058c8690022 0x257406284830206 0x2e42bd80b110d2 0x2c60588b73091a) (w 0x256c418844f0339 0x31624988408173 0x40c427895d0a22 0x35e27287108197))) (q (q (w 0x32c076c65510d6 0x120c4ae8103109e 0x20a078c0b1091a 0x9dc03c847d09c2) (w 0x1e5c3cd86e90e86 0x2cbc323816d078a 0x184c3fd886b1402 0x15ec0a780590d9e)) (q (w 0x203429c80f1057e 0x123400e895d001e 0x2574076811080b3 0x164023884f091a) (w 0x1e4405c40ed8162 0x195443584e50c96 0x2e6023884f12ba 0x3164ae86430189))))) (q (q (q (q (w 0x2ee3d580bb1055 0x3c40681b10f61 0x2ec4188047109e 0x15d43fd82f1103e) (w 0x2e4062886b16e6 0x164023884f01da 0x2c44ae8489091a 0x20a02cc4910906)) (q (w 0x2e63cd80b18e86 0x2ee4ae80d7109d 0x12c29c835d0791 0x188406540c58b92) (w 0x31402584830af6 0x474333405980b2 0x139405c8648818b 0x2574026884f10d6))) (q (q (w 0x1e343a184a48173 0x293440c87ab1986 0x127c32a88690022 0x12444ae84890172) (w 0x123400780590906 0x35e3748d2a8197 0x1cfc44782130f85 0x6b443180d70dfa)) (q (w 0x1fec007880d12ba 0x213c06587b113ce 0x1642488483009a 0x21aa026c48d103e) (w 0x123402c80770176 0x1de026804b008e 0x1f143cf81b10f85 0x11c427800f101a)))) (q (q (q (w 0x1d7422988348177 0x2ec0b982e10dd6 0x3c40682330096 0x208c2fa87c08177) (w 0x218c24180bb06b6 0x1dc3fd82410466 0x3c40680470962 0x1234026805912ba)) (q (w 0x12c424180f6808f 0x3c008804d091a 0x11e023886900b2 0x43203bc4830171) (w 0x312c00886830e7a 0x87a05cc48910d2 0x181443280b507d2 0x1d8c37c84a704aa))) (q (q (w 0x269439e87410de6 0x2034418845d089e 0xac203884f001e 0x159442083610386) (w 0x12405c86551322 0x12c023805900ee 0x2e64ae804d091a 0x1d8c235805b1769)) (q (w 0x84c39f87410e4e 0x101c22e88310f62 0x26440e1802b0aca 0x44434865506c2) (w 0x139c27180770096 0x164246881f0172 0x11c0268049109e 0x1244241884112ba)))))) (q (q (q (q (q (w 0x1260938652808f 0x120c023800f0a19 0x213c099886a808f 0x11ac55987e48097) (w 0x30bc4f8860f0d12 0x11c22e800f0686 0x11c27b804b109e 0x279c24488590096)) (q (w 0x2cdc023404b8b8e 0x136241808b0096 0x44026800f18b5 0x7ea02cc48310d2) (w 0x147c14289830126 0x12441ea87ab0ff6 0xf2c661804b00b2 0x1b9c118883f155e))) (q (q (w 0x443ef86ab0e7a 0x3c40688690906 0x1344d680a8801f 0x1224023800f0096) (w 0x27c2498104801f 0x213c331886b10b2 0x21040088869017e 0x12e2448047001e)) (q (w 0x21a402584f703f1 0x11c00788410022 0x13a007c4830912 0x3c433401180ca) (w 0x20040398824808f 0x2c9a025c00f17d2 0x2c3a026c4750902 0x267424d405994ae)))) (q (q (q (w 0x21640a2851e80e7 0x21f2045c44300ef 0x3c2c14093801e 0x2a60078586813f) (w 0x128205cc00f0b01 0x3c33740bb801e 0x32e0078668817f 0xb3a06bc00f0cd9)) (q (w 0x3c0cf40ed801e 0x3de0078c2281e3 0x302081c00f0595 0x3c48240c1801e) (w 0x2ae00780aa820b 0x8a2086c00f0725 0xa4c3d9400f801e 0x4668f80108223))) (q (q (w 0x11f2093c4bb109d 0x85c1e28bfd1756 0x21c0c18bed0c22 0x4ce61980468257) (w 0x17e209cc53d02fd 0xacc09541418cae 0x53e29c816a8257 0xe22064c2b70191)) (q (w 0x1964037416b8826 0x5a6193816880df 0x6fa052c2ab0149 0x9240a4417f8afa) (w 0x10615680408293 0x1d20c9c57108b1 0x14fc1e040758c6a 0x4163158104833b))))) (q (q (q (q (w 0x213a0cfc3f5109d 0xfbc42741ad87fa 0x6fe282884e8363 0x213a0e1c3fb109d) (w 0x12fc42741fb897a 0x826260884e840b 0x213a108c4c3109d 0x13d4427421789e6)) (q (w 0x88627c884e843b 0x213a112c509109d 0x131c42742298996 0x31e063884e845f) (w 0x213a061c0c3109d 0x1324427423f899a 0x90e262884e8483 0x213a123c3f7109d))) (q (q (w 0x12d442742499892 0x9d6259884e84ab 0x33a13bc4b9109d 0x128c20140cf8946) (w 0x34625180d084f7 0x22005c4a30015 0x128c26d40098946 0x5a632c816884fb)) (q (w 0x1d2140c65908b5 0x15c402f4075899e 0x6761e2819c80bf 0x113c28e8a830189) (w 0xa16062851e8507 0xf4403e81210a3d 0x113c0ee8a7d07a6 0x47c03e80148243)))) (q (q (q (w 0x1a84348851f018a 0x4841d8828309ce 0x113c53e86050432 0x1dcc0a88770802b) (w 0x19d40968680818b 0x4861d9870b0e1e 0x224c253871b06ad 0x45e20481170a2e)) (q (w 0x182c2ca82d70955 0x4b63aa86f30c1a 0x546227828512f9 0x16c408e82510655) (w 0xa945c141dd8b66 0x312c0a187e48433 0x2045f6808884a3 0x14f429d823b055a))) (q (q (w 0xf1c02c85628103 0x1ec4040835315ea 0x207c3e5885901c2 0xd0c57a85ef1812) (w 0x2063f28251008e 0x17bc04081bb0ae5 0xaf2040c7e515ea 0x78c5dd818d1a3a)) (q (w 0x11f41dd84350176 0xbf4309853f124a 0x295c57a834d0476 0x38624f864f085a) (w 0x10d406780251775 0x42457a834d0c9e 0x3284492804f08fa 0x127c070879305fa))))))) (q (q (q (q (q (q (w 0x9652b823b0822 0x69c431801510b1 0x1dec3b187170e86 0x20c404984630ef2) (w 0x11043a1808a809f 0xeec30b83e30ef6 0x27c00d804f0902 0x11c40f80930822)) (q (w 0x6e57a83430282 0x57c0b18a09028d 0x190464a826501de 0x2ea027c2ab0476) (w 0xe341c7844108a2 0x22e52b86130a86 0x8ec0458cf90a51 0xe142a1408b95ea))) (q (q (w 0x2804052847500b2 0x120405c801d035e 0xcbc592808b0c26 0xaac0278adb0c72) (w 0x941a1823b0036 0x295c02481410b5a 0x5b412580a68037 0x6c024cb7b091e)) (q (w 0x16b401280470126 0x11c04980488037 0xf41bd82568093 0x5d40e7894500b6) (w 0x16cc2d889b113c6 0x219443188590f62 0x23e4420845d185e 0x1dec3a187790ea2)))) (q (q (q (w 0x24c02386170ee6 0x1ae4009403d903e 0xcb402784630ef6 0x20c4023881f0b5a) (w 0x118c2cc877c8027 0xe8423985430a52 0x339c320841f05e2 0x20c403c80131412)) (q (w 0xf4309848108fa 0x10cc21c80490456 0x6c2fb8421087a 0xd0c012881f008e) (w 0x295c2d6823b0822 0x127c1a180be8027 0x1ec417c82188037 0xd344068047103e))) (q (q (w 0x6c24583430126 0x1f940098c4b10d2 0x9da009c3530102 0xda00dc27518ea) (w 0xca01ec225037e 0xaa019c36d12d6 0x39c00481610452 0x166272817c8093)) (q (w 0x16e2d985b10d25 0x952040cb9b0065 0x112045c0c70442 0x844015400b8016) (w 0xf141c84045840a 0x92412a409f8a76 0x33e5798208814b 0x9da070c20904e9))))) (q (q (q (q (w 0x67c13a40e78186 0x70c10e827481df 0xac0618254828f 0x6360e185a282fb) (w 0x6be5ae88ef03d9 0x3cc03281ad04ed 0x185a032c0c30346 0x1920ddc45d12de)) (q (w 0x53a032c129047e 0xaa094c037038a 0x6320a7c5a3033e 0x19120c6c5390bce) (w 0x6fe54f8a250ade 0x33aa0e2c5db0add 0x14e42d181cf8386 0x78c2f38cea83c7))) (q (q (w 0x14bc1d7854a83c7 0x1a5c0728a1b0cf2 0x2d405980b70cee 0x5e40f940b38ad2) (w 0x2d650d854d0a96 0x9dc13a810b0251 0x42e0c6819f177a 0x184429f824905dd)) (q (w 0x4a41af8cea8253 0x6b429f85a282f3 0xccc00d826a83db 0x150429f80948037) (w 0x2b2460840958c22 0x70c13a41f3965e 0x2945bc804c8433 0x6c412380c3010a)))) (q (q (q (w 0x8bc01e827504aa 0x33ac19c8b8106de 0x2242026c22f01ee 0x9d412a81091856) (w 0x190c026864909c2 0x964100404d845e 0x54418400d801a 0x207c42c8863034e)) (q (w 0x1dec3b187170e86 0x56049861f0ef2 0x87a07bc4e71125 0xa943d841098232) (w 0x11c2428119903e 0x223450b84748363 0xac0788bce8403 0x80420d8b27070a))) (q (q (w 0x57c0e340f188ea 0x21403880ed0446 0x8f45b680d50b72 0x4044b14085863a) (w 0x1c423a410194da 0x71e32080d5164e 0x35a012c3530049 0x63a10ec63f08fe)) (q (w 0x52e10681a90296 0xb6a0c7c0351189 0x52e0a5825f02be 0x3b4081877f0335) (w 0x2e423a818f0296 0x184c00e8201111a 0x874320823d090a 0x105c09b827a81db)))))) (q (q (q (q (q (w 0x104463d8c11013e 0x2164058877a8207 0x11f2058c0ab0c3e 0xd40188b5b1782) (w 0x3201ac01d0296 0xd43098b2f04b6 0x69c06d400d803a 0x216405884e1001a)) (q (w 0x1d8c23a81030172 0x2ac242861f0ef2 0x1e44c1400d8b5a 0x54078864d08fa) (w 0x20341c287fb08e6 0x1dc4450800d164e 0x11c0d880ed0c3e 0x9c31f8b590822))) (q (q (w 0x3610e86410156 0x11f43d88145012d 0x140c15581f3071a 0x14430f877b0d72) (w 0x5bc60a87cc802b 0x208200ec0db1362 0x208a00ec01d1362 0x98a013c83514ca)) (q (w 0x11f413c877f0336 0x54013801d075a 0x2164309876309c2 0x1de43a8823b16e6) (w 0x20c2d680ab0c3e 0x184c42c888d08ea 0x140c30f877b0e86 0x1904055800d0476)))) (q (q (q (w 0x11c0d8821d16b2 0x4c406880f2801b 0x184c080812f0062 0x21423a853f070a) (w 0x104406a8071038e 0x14fc638401596b2 0x87424281c7002a 0x84c42c400d801a)) (q (w 0x563d8881f1062 0x6c430f877b0e86 0x3405584cf008e 0x218a006c481090a) (w 0x207c3e581a70752 0x9e0c284fe803b 0x1a2c42c814506cd 0x207c055861f0efa))) (q (q (w 0x11c0d8848105e2 0x422006c47f001a 0xc61b283670226 0xd606081530125) (w 0x2242006c4850019 0x95413a848500f6 0x1d0c242801480e3 0x11fc67a86190ef6)) (q (w 0x11c24080ab001a 0x5633e8536801b 0x1ee46285ef079d 0x2552041c00d1081) (w 0x2d74042c77111e6 0xfc204bc86b1062 0x219201fc03f01f6 0x85c0704097812e))))) (q (q (q (q (w 0x25e04b80468163 0x35205cc3e10061 0x9540cf80c3116a 0x159c10b82090162) (w 0x29406181a28163 0x67c0d688b50056 0x29610b820901c2 0x2a2061c89f029d)) (q (w 0x162409a817b0306 0x13c432440d190c6 0x76433b40db8a2a 0x32c43f2893d00be) (w 0x1b7408d80a506e2 0x2d743be868b0ee6 0xbc1b880b880bf 0x1fec02f880d01b6))) (q (q (w 0x14e42ed85d90b92 0x23cc3b985d310c6 0x1df434587711142 0x1cd202fc1c516ba) (w 0x36c1b883e10062 0x3441e38bff101a 0x17642e480ab00be 0x23cc2e988630bb6)) (q (w 0x2d743be868b0ee2 0x3404b88411062 0xa9439a4031838a 0x1f940a187fa80bf) (w 0x2b407f86511306 0x82440682550c92 0xc42b380b1042e 0x1bbc47988a100be)))) (q (q (q (w 0x218c5ae87730ee2 0xc604b85d31062 0x17e41888f716b9 0x11c435881f0062) (w 0x15f40664031890e 0xefc4a040978a72 0x2c62b28093014b 0x19c205cc3bf02f5)) (q (w 0x11743bb40cd816e 0xbcc0dc897281a3 0x1cc05340db8462 0x72c3cb80739242) (w 0x4ac3d840e1903e 0x3c6443885a81db 0x2162079c0e1008d 0x159426940fb8062))) (q (q (w 0xf4428381f681ff 0x2ac41883ad089e 0xde40b680b90ac6 0x1f9449e8b2903b2) (w 0x1fec474828d176e 0x1c5c45087430d16 0x1dc43bd877d0dba 0x35c2cf87730ef2)) (q (w 0x3ec04180f30a72 0x21ac2ed85d90b92 0x23a45db40b98062 0x36c122880c8203) (w 0x71400786d10f62 0x19242ed84e109d6 0x1bbc35c81010fca 0x185c3b9877b0dba)))))))) (q (q (q (q (q (q (q (w 0x342e480b901fe 0x162401880d710d6 0x3ec04180f30a72 0x25a007c86b0c8e) (w 0x186c2cf80c104fe 0x1e5c49080a70c2e 0x3e40f80f3001e 0x21ac54c88f701e1)) (q (w 0x40205cc031001e 0x2e430b877111e6 0x3cc01880d710d6 0x1b4a018c00f0126) (w 0x33d468d886b001e 0x3c049886b0062 0x244086400f808e 0x22844c1802f00f2))) (q (q (w 0xc63b9877111e6 0x1bcc235803b0df1 0xd9a01dc45d11f2 0x2a03cc11d05ee) (w 0x7441b683510012 0x8f431f8a0703ca 0x8ac32b8411063a 0xb7405b86ca8013)) (q (w 0x2e11985330e5e 0x25a425582d5007d 0xbd431f80cf0072 0x260c00582f105ee) (w 0x2a2c450868b0ada 0x1bbc379875503a6 0x1dcc3b8877d11f2 0xa34119861b15ee)))) (q (q (q (w 0x117440f88650ff6 0x8ac2d684110106 0x195c1b08009101a 0xd430b403f801e) (w 0x143c0a04035814e 0xfac1e68a6e816f 0x844a28239046e 0x1c042c785ff1362)) (q (w 0x30bc0498863018a 0x1d543b18751016e 0x117401a87730ef2 0x5042e4884110ca) (w 0xd84004880d007e 0x16b432b8411001a 0x195c047800f0456 0x5d43504009801e))) (q (q (w 0x77428f402184a6 0x29bc2b8844f02a2 0x12ac1f383eb0072 0x8f45858033015a) (w 0x23fc0288865063a 0xe740ba828d08ba 0x6d42c9403f8822 0x224c02d89690ba2)) (q (w 0x2c33a867305ea 0xe411989e31516 0xfc406807913fa 0x1a2c2348175073a) (w 0x74c3b188a10e86 0x23e437786f30eaa 0x1dc43bd877d11fe 0x117414687730ef2))))) (q (q (q (q (w 0x210443287fb0b3e 0x1044006881f10b2 0x3a005c009001e 0x15c4010403f869a) (w 0xf9c1f58a6f0cf2 0xe7411c812d046e 0x1c045b98c2e8043 0x1d8c3a184690042)) (q (w 0x1dcc3bc877b11f2 0x2194406845d006a 0x4c40f88591082 0x2c01f824d0822) (w 0x2e004800f001a 0x11e41cb821f06d1 0x153c0308897023e 0x8614680390146))) (q (q (w 0x16e30583811839 0x48410980610169 0xe402d802106f6 0xe741eb809310c6) (w 0x1d0c345846902ea 0x8d447c87511142 0x1de43b8877b0efa 0x167c22e828d0ee6)) (q (w 0x207c42c88410ff6 0x2c1268411001a 0x52010c009001e 0xe7402d837f0276) (w 0xe423489fd02ea 0x1c0447c88a10e86 0x1dcc3b8877b046a 0x167c22e828d0466)))) (q (q (q (w 0x216442087fb101a 0x10440068021103e 0x24007800b0b12 0x1dc2c681d4802b) (w 0x994069806d0556 0x218c0e48637113e 0x22f400980250126 0x11ac0ba8051093e)) (q (w 0x23e43b187430d16 0x1dcc3bc877b0efa 0x2104406845d006a 0x8ec01f881f10b2) (w 0x34004800b002a 0x11c126800f0822 0x2e27180f68013 0x2c8a00ac65700f5))) (q (q (w 0x1dcc36e881f05e6 0x121c055861d0916 0x27c43f28cf50106 0x3c00a880d0012) (w 0x8610d87f4802b 0x84012c45d08ad 0x24c21e861d0ee6 0x33d4208800d118a)) (q (w 0x5461780090fca 0x3c32b855f09fa 0x1874243850a8043 0x210422e87010ee6) (w 0x34617802113e2 0x240078cf50822 0x195c0f44021802a 0x25cc0668650806b)))))) (q (q (q (q (q (w 0x218c40688bf03b2 0x1c0201cc81f0ff6 0x27c401c803f8a46 0x1bbc450868b006a) (w 0x1dcc3b8877d0dba 0x3401080930c3a 0x3c3f28cf50822 0x1dca00ac0150012)) (q (w 0x30bc208800d007e 0xd344068231016e 0x243f28015085a 0x2dc049861d001e) (w 0x3c0048cf5002a 0x14c4bc4015808e 0x74c55c86750d62 0x8d456c81751516))) (q (q (w 0x117442c88650ff6 0x1dc4450877311f2 0x207c30d877b0e86 0x543f28cf5127a) (w 0x3c20880830012 0xd651385e28043 0x45c09d813d03fd 0x2ed4134860514de)) (q (w 0xe043b1807d043e 0xe405880aa8073 0x2ae4234839d006a 0x24f43fd81750e02) (w 0x1bcc3bc858910b2 0x1dec3a187711142 0x23e4068877d0d16 0x151440f861b0ee6)))) (q (q (q (w 0x1044321884119ea 0x104429185e50fca 0xe60d080e8806b 0xe7407c8ab90d42) (w 0x24f43fd886302ea 0x210422e881f10b2 0x1dec4508743006a 0x104430d87730ee2)) (q (w 0x340108cf50fca 0x360048015001e 0x860068b73001d 0x104422e8bd701c5) (w 0x1f45da839a806b 0x19d400380e50e0e 0xe7401a852f0a62 0x2ae422e84690126))) (q (q (w 0x218c3bd874302ea 0x1dcc47c80d110b2 0x186c3bc87630822 0x84041800d0fca) (w 0x3c00a800919ea 0x109c003c047103e 0x24842e080a68013 0x185a006c1cb0f2e)) (q (w 0x56432800f810a 0x54060814d0155 0x3a006c00d000e 0x21ac432800d0126) (w 0x5624380aa801b 0x187a004c0090019 0x36055820f15c2 0x135c26a84710191))))) (q (q (q (q (w 0x1c00680bd0562 0x860998918801b 0x1340048035837a 0x4cc30d877111e6) (w 0x12040048007001a 0x3540e780e6801b 0x5e201fc007062e 0xac0e0822702ba)) (q (w 0xc5c11f8229113e 0xc2026c03f000e 0x23cc48c864709c2 0x6741c840318ee2) (w 0x31f40614053835a 0xac40f6823f165e 0xadc193853900d2 0x2044a9405b800e))) (q (q (w 0x1c193823d0e72 0x2400680ba80c3 0x1de2be80a480d3 0x86412a80c7006d) (w 0x1e62e48076806f 0x29b45d281ad024d 0x1ee09c818703ce 0x23cc03ec6d31915)) (q (w 0x4cc30d80818ee2 0xd401084e100f6 0x23cc0e5800900d2 0x86099861b0ee2) (w 0x19243cb872708d5 0x59c491885a806b 0x13843fc87af0526 0x13422e803509ca)))) (q (q (q (w 0x2e6c4b5833b1782 0x8f4030895300a2 0xc9c004800d1082 0x360038021056e) (w 0x16c03d85e90079 0x18648b8372806b 0x2a74323807910b5 0x2a7442d407989ca)) (q (w 0x260c11980628107 0x1b043fd8a9d13fa 0x2a7c35086990d9a 0x20c27484eb101a) (w 0x1fec54e811080c7 0x840c8803500c6 0x1e445087730dde 0x1841b9877111e6))) (q (q (w 0x360048069001a 0x36006820f06e5 0x309a010c22f007d 0x81a01ac00d0182) (w 0x32da030c00714a2 0x117a031c8630ba6 0xac0e0836d06de 0x2edc01f823f0452)) (q (w 0xfe0038317047a 0xd400481bd0041 0x22b2034c8410043 0x1f2c0308863059a) (w 0x1a449e87b10fca 0x30430b877311f2 0xfa030c7fb001a 0xd40108061037a))))))) (q (q (q (q (q (q (w 0x173468d40218012 0x840068a510182 0x6fc35e803a8043 0xf7404f4035944a) (w 0x2cbc0ca81ad0152 0x218c47485390c26 0x187c3b8892311e6 0x3040048c4510b2)) (q (w 0x75c010800d14a2 0x3600680c114a2 0x23cc3b984e50069 0xf401b40218ee2) (w 0x1c18b8064806b 0x227c0f18006806f 0x23a4094835e8077 0xcec1b68ceb0092))) (q (q (w 0x36453a889f16de 0xfe0038317064a 0x121442080210c35 0x24026885905a2) (w 0x8601088408093 0x1c247806b014e 0x13442c82d1001a 0x4cc024404d8012)) (q (w 0x82024c00d009a 0x2442c82d1090a 0x218c2e982e08043 0x1dc401080370076) (w 0xa44060800d14b6 0x863fd80490f96 0x123c01f88f5014d 0x2442c80490042)))) (q (q (q (w 0x123c02f4021801a 0x8600680210b9a 0x29c48c84eb0061 0x248c4318485091e) (w 0x2442c800d0266 0xc63fd8021101a 0x218c02d82910f95 0x322c54e85c9005e)) (q (w 0x1dc427588f31142 0x29c2c58c270ee6 0x244018848f0156 0x20340048859001a) (w 0x2b3a010c7fb0042 0x123c053402f96ba 0x1e5c490802e8063 0x3404880210396))) (q (q (w 0x8619b8006801b 0xbe006820b000d 0xbc01bc4810179 0x2400381ab000e) (w 0x1204038402f801a 0x265c27084e5045e 0x1dc4479802f10ca 0x21643d887e512e2)) (q (w 0xe6404c402f8012 0x1a54000846d00fe 0x1a3c35982fb02b2 0x1a8435d89a90d92) (w 0x8c457788930d3a 0x7c54f8a2512ea 0x1b7447c829f00ba 0x1ae43b888f30ee6))))) (q (q (q (q (w 0x2032000c9710ef6 0x1f9442080010042 0x2401788590f62 0x32000c00d04da) (w 0x4ac680401f8042 0x2400f880d002e 0x11f2000c00d0002 0x1de401e87511936)) (q (w 0x66a00bc61713a6 0x14e45b7835f004e 0xdc003401f8d3e 0x4fc51f8042804f) (w 0x1c154823b004e 0x14fc19b8bbc804f 0x1040af84151a3a 0x227c21183311a62))) (q (q (w 0xc9c006806d01aa 0x9f40d6402f800e 0x59429f80290b52 0x2fba01bcb6f1a3a) (w 0xdc0b08447082a 0x227c06a802f16de 0xc9c004806d0a06 0x1c21183310476)) (q (w 0x82c680402f801a 0x9a01bc00d000e 0x108c0178037003e 0x7e00680070002) (w 0xf0c2b185c91291 0x1a7c0c1840f18ae 0x9e05785650ae6 0x13c615863504a9)))) (q (q (q (w 0x5c01e808d039a 0x84049833113a6 0x1c1938423067e 0x1734013886310ca) (w 0xc9c004815f10b2 0x1c00084230662 0x187a00bc01f001a 0x21943e582a7010a)) (q (w 0x7c00b80c10f62 0x6bc114897a802f 0x10405588310376 0x21041988051091e) (w 0x8600383270a06 0x219401080c1001d 0x7c00b88590b9a 0x600680090002))) (q (q (w 0x15f41df82250331 0x21aa004c53900f6 0x4cc0c940018002 0x459b8006801b) (w 0x6bc4ca800c801f 0x16b441880070cb2 0x120400080070502 0x1342006c47f10b2)) (q (w 0x210200bc0070cb2 0x5c6178411004a 0x4cc04986190ee6 0x36006800f0002) (w 0x40068343000d 0x2dac0378074801b 0x1d92007c00711be 0x11f461a847112c6)))))) (q (q (q (q (q (w 0x2cdc0d2865312be 0x1bc4f481690cb2 0x237c5b58a0903de 0x1c000800f0552) (w 0x13440fc400f801a 0x1c0008659001e 0x7d423e400f801a 0x108c27e895f0916)) (q (w 0xc9c0008347036e 0x11c003800f001a 0x1e61785548003 0x982006c00110d1) (w 0x5e3b9800f9216 0x86434801f8c36 0x38a012c1ad013d 0x9e3f2893d0462))) (q (q (w 0xbe3f2829f0935 0x2a9c2d681e30ed9 0x1a540e284450c2a 0xcdc3fd8a9f050e) (w 0x19dc355880d1142 0x1dcc48586f5158e 0x15fc5ae877111e6 0x121c05587e51062)) (q (w 0xde000886b10d2 0xdc01dc3370265 0x2d743b986ab101a 0x1f9424388691062) (w 0x248c43140378002 0xdc017803f90d6 0x2d7463688f6805f 0x106418886b10c6)))) (q (q (q (w 0x1db2017c037005e 0x443489b7076e 0x30bc6258494806f 0xdc0998267004e) (w 0x197c43484550126 0x9e000802f0822 0x440f852710d1 0x9e42080270fca)) (q (w 0x2bbc0758a9f0d29 0x21aa017c77111e6 0x1bd4563802f067a 0x1dcc406890b058e) (w 0x149c40f861b0cf6 0xbe000886910b2 0x4cc36c829f01d9 0x9e01387e5005e))) (q (q (w 0xe2017c92310d5 0xec017403788ba 0x93c34b80370822 0x2b143188ac7101a) (w 0x207c47c890b0d56 0x7c42bf85270ee6 0x21a43f288630c2e 0x210400080270126)) (q (w 0x3745ef4027808e 0xee23f80268073 0x26da021c18d1955 0x64c0ab40498b6a) (w 0x9c01d885909ca 0x5e00b86188077 0x22c02185ad136d 0x3d4021404d901a))))) (q (q (q (q (w 0x13e2d685b50d2a 0x1460068015002d 0x18643b986ab0099 0xec0fd800d0fca) (w 0x5600a8051004e 0x21642e681af02ad 0x26da026c0011896 0x20345778a9f009e)) (q (w 0x1aac47986f50622 0x18643b987711216 0x1204055404f90b2 0x54026804f00a3) (w 0x1f94013803b001a 0x295c139401590d6 0x14e45c28c7f02da 0x1361a881e68077))) (q (q (w 0x2032010c0010041 0xa74027c309067a 0x1f9406087cb1706 0x16e000801510d2) (w 0x1f945c182ff009d 0x13e000801510d2 0x16c02780770155 0x5600a80210bca)) (q (w 0xcf46624021807e 0x1dcc48586ab101a 0x843f288631116 0x560008869002a) (w 0x16f2010c0010fa5 0x426f404f8002 0x17600087b880b7 0x200a02fc001017d)))) (q (q (q (w 0x406540618002 0x60008c4a80cb 0x1ec200ac015008d 0x9c2428015053e) (w 0x18ba00ac0470fca 0x9e2db860103b6 0x2bbc4498ac70ced 0xb6215802c80d3)) (q (w 0x85c02280ef02f9 0x1ae02f810e808b 0x2162036c24d0029 0x146a037c86b00b2) (w 0xf4077407196c6 0x348430d403d8486 0x18c40c58af280eb 0x174c013407780da))) (q (q (w 0x540d6801a804f 0x1fec4fd88408037 0x10443b98079901a 0x139c531407b985e) (w 0x4c316407f8a3e 0xdf451a401380da 0xdc11b80a105a6 0x1a4c34b87190006)) (q (w 0x11745798945081a 0x2afc318884103be 0x218c316876d0b12 0x203404986f311f2) (w 0x170c00540039216 0x26ac33b88630ff6 0x18b431881df0092 0x242c01f8411157e))))))))) (q (q (q (q (q (q (q (w 0x18643b987711142 0x120441888590126 0x242c40680030026 0x104404986190ee6) (w 0x11fc001c00d007e 0xd0c03d861c8017 0xedc01f800b0126 0x24c6918003007e)) (q (w 0x2bc00a4003801a 0x4e0c6869e8017 0x186c490848700dd 0x42a009c0030026) (w 0xa629c80290486 0x1fe40758ab70365 0x21ac40683bf0d86 0x228447987731216))) (q (q (w 0x186c3bd87430ee2 0xde29c84870006 0x202a009c0030026 0x24844358059157a) (w 0x2e2be800a807f 0x26da009c013003d 0x14e42d6817f0182 0xa024c0130006)) (q (w 0x4c0278049006e 0x15f460b801e8027 0x2ddc04d85be806f 0x7c29c85e5170a) (w 0x4c1a183bf006e 0xaac04b40138006 0x4c03a401f802a 0x2624780088027)))) (q (q (q (w 0xffc029846f0035 0x104429c80290646 0xeaa00dc015056e 0xa6208805302d6) (w 0xa401bcc810029 0xc00985390036 0x2a40ca86128037 0x4c29c801b0053)) (q (w 0x32200dc0150006 0x33c400d40499736 0x2ac30c87731216 0x1dcc4858a4d0026) (w 0x6e00980ab0c32 0x2032027c92100dd 0x186400d886b157a 0x1fea00dc0130156))) (q (q (w 0x60411683c50076 0x228400d861318f6 0x2ac29c86190ee2 0x54001820b0026) (w 0x4c00185390052 0x28bc1308075002a 0x9c40774003801a 0x6e02786168027)) (q (w 0xa63e482910ff1 0xee3d882a70f95 0x172027c2f10c5d 0x18202cc0610526) (w 0x185a010c0210522 0x10202ec86b0102 0x28940d94041891e 0x242c34f8421001a))))) (q (q (q (q (w 0x1dcc406877111e6 0x21ac42c80930c2e 0x186001804115c2 0x172432383010019) (w 0xef400082f10ac2 0x60c00f800b0afa 0x119424c400b8d3e 0x23cc32385c900eb)) (q (w 0x2c05586170ee2 0x184435823b17f6 0x24007400b802a 0x1641b9803f0ee6) (w 0x2c0308003091e 0xeac01280368013 0x23cc2d085a2801f 0x960cf85390ee2))) (q (q (w 0x942d6804f00cd 0x242c01f8261001e 0x18424280a70ee6 0x2b8400680150012) (w 0x11fc004c00b0006 0x81402481268017 0x540a381c30422 0x1dc44798abd19b2)) (q (w 0x3443580930c2e 0x2c19f81230d3e 0x2e004880d0916 0x2c001804115c1) (w 0x2624580088017 0x15842e481770019 0x7c2be83bd0002 0x1d2007c69f0306)))) (q (q (q (w 0x5411d8bfb0b42 0x3c053877111e6 0x24570400b8016 0x21aa004c0030016) (w 0x11942ad400b80fa 0x191c2e4800b0112 0x2a4435800304fe 0x29c3b888f30012)) (q (w 0x7aa005c015091e 0x4c2d28323024a 0x218c044855d0136 0x138464585c918da) (w 0xa42c58261122e 0x242c479800b0042 0x2a405387730ee2 0x24001827f091e))) (q (q (w 0xec00a806510d6 0xec24580090006 0x172004c0090006 0x243b3812b0126) (w 0xc00481190006 0x2600180090546 0x1214570400b8686 0xb0a007c00b0006)) (q (w 0xe7410a40138eda 0x1d0c0598acb0a5e 0x242c37980790ea2 0x216443187fb1062) (w 0x1dec2c485b50b6e 0xb0c42087730ef2 0x2ac40680a7020a 0x41200fc0090822)))))) (q (q (q (q (q (w 0x2c004801f076e 0x1fa007c48f001e 0x1d0c22789ab157e 0x16dc42c88311216) (w 0xb0c3b9877b0b6a 0x24208880d014e 0x2400784550156 0x34247809106c6)) (q (w 0x26001800b15c2 0x1dcc4858a4d0019 0x464004848f014e 0x78a001c0030012) (w 0x1bc00a831500ce 0x248448582610082 0x123c00180a70ee6 0x16dc31640098916))) (q (q (w 0xe6447c890b00ee 0x29c4a287731062 0x1174055800305a2 0x23e448580768017) (w 0xc19e8008801f 0xe428f4009801a 0x18b4227890f158e 0x1b400182d110b2)) (q (w 0x37c3048062803f 0x9842d68bdf03c6 0x21ac563890f0c5a 0x1de447c890b0ea2) (w 0xb4442080a70ee6 0x123c0608c3706c6 0x540048003066e 0x2c420400980da)))) (q (q (q (w 0x30dc1b1848f0012 0xcf400680150006 0x248443b40098006 0x522005c2610f12) (w 0x2a010c01502be 0x1d9c5bb400b869a 0xa61558014804b 0x5201bc2b70029)) (q (w 0xc5400a403982c6 0x10618c8014807f 0x52024c23d0029 0x1b40ad404f84ca) (w 0x18639c801480b3 0x2f7a031c31b0029 0x2dec00a406580da 0x1b6218801480cf))) (q (q (w 0x52037c3d70029 0x328400a407583c2 0x1e604a801480ef 0x4a200ac0330029) (w 0x104402e40338a82 0x24c00d405d8126 0x6c087800a8037 0x2402f800300ba)) (q (w 0x309a00dc12b0017 0x11f44358a8d09c2 0xd2c0c4834d091e 0x1760018067010e) (w 0x10e2d680430001 0x6e005801b00b9 0x18c02d81a30021 0x10640938053033e))))) (q (q (q (q (w 0x31c01a8225091e 0x4021853915d2 0x121400580490b5a 0xc2005c4110006) (w 0x2c31687891242 0x2c2c580a68017 0x2164087886b091e 0x2402f80030002)) (q (w 0x2600d8009004a 0x704020803304b9 0x1242d68001008a 0x122c00440018822) (w 0x1dc1374009801a 0x27740aa853f00f2 0x2e02480290042 0x1aa008c06d00e9))) (q (q (w 0x1dc008801b88fe 0x124309853f0a82 0x2b8401740118006 0x24001800b0022) (w 0x2e16188630eda 0x319a008c01b0005 0x6e01f8039044e 0x19434880190139)) (q (w 0x16d454f86a1003e 0x216408a8aef1662 0x23cc35c8743008a 0x1dcc3b8877b1216) (w 0x21ac3d88ae10c32 0xd8c0c8800905a2 0xc2d6801b066e 0x77c206800e8033)))) (q (q (q (w 0x185c48789450ee6 0x3e22e800305a2 0x2c42083630032 0x2457089b68033) (w 0xc19b80190037 0x2419b8ae08033 0x660018019002e 0x1dcc485800f0c59)) (q (w 0x17f428f400f8c2e 0x207c42c8647023e 0x1ec4001886b0002 0x23cc485862d0012) (w 0x1dcc3bd87430ee2 0x6400481190c32 0x141f680fc803f 0xaec38e86c1123a))) (q (q (w 0x21ac20680230cfe 0x15c22580550616 0x2bcc00786310c5a 0x1bcc479801f08ba) (w 0x1dcc3b888f91216 0x1ec408c88410c32 0x2c004800305a2 0x1600985890032)) (q (w 0x21041b1800f0821 0x6600588408027 0x1b0407e837d0059 0x1034011867f0e3a) (w 0x242c3798af30c5a 0x1dcc186830b11f2 0x185c007890f128a 0x3e22e800305a2))))))) (q (q (q (q (q (w 0x1420885890032 0xd3402580168033 0x4c00480030032 0x2102002c00b000a) (w 0xcc1af400b801e 0xac007c1c119d6 0xf401a85ad0482 0xfc19c83370036)) (q (w 0x7f403840138006 0x21ac08f8579153e 0x207c00487b110b2 0x1d0c345847f0033) (w 0x1dec3be890b11e6 0x41c18187730ee2 0x1400480130037 0x218c166844a8027))) (q (q (w 0x1fec54f87cb00d2 0x1ec442c8337022a 0x21ac01d81df0006 0x11200fc0090c5a) (w 0x18b42d6801f001e 0x242c001803f121e 0x1dec3a1877111e6 0x4c42086170ee6)) (q (w 0x4214400f800a 0x1a2c00781070032 0x1df448588f30e86 0x185c3b987710ef6) (w 0x60048003000a 0x5c41018059032d 0x1f2c6368173004e 0x1a7434086c70e1e)))) (q (q (q (w 0x218c2b388c30bc2 0x1d8c48587fb0f62 0x1dc447987790ea2 0xcdc52883030ee6) (w 0x400280090006 0x14004801b10d6 0x62c480010016 0x18743bc8751000d)) (q (w 0x14004833714a2 0x5a003c0030002 0x140048007020e 0xc19e80018002) (w 0x1c0088000800f 0x420885890016 0x1d8c003801c8017 0xd3452883030ef2))) (q (q (w 0x24001800b0eda 0xc0378001000a 0x1603780028003 0x1dcc485800104c1) (w 0x24c000c00d0c2e 0x1e22002c005000f 0x52005c26100e6 0x124030804f1736)) (q (w 0x26001803f0012 0x2005c00b103d 0xdc004400f80a2 0x38400780050013) (w 0x1340014005800a 0x240054003800e 0x4055800f0006 0x3040004003800a))))) (w 0x23800d0006 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z870 := (m.lowC 17 0 [16, 21, 25, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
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
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2291 := (m.upC 44 0 [46, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2511 := (m.lowC 48 0 [49, 50, 52, 32, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2652 := (m.upC 51 0 [50, 55, 59] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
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
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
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
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h46 h50 h58 h59 h61 h64 h95 h105 h107 h108 h114 h120 h122 h123 h125
  have u46 := negOk (f:=f) (i:=46) (fun eq => h46 ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := posOk (f:=f) (i:=95) ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mpr h95)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u31 := (R u95 Z1534 95)
  have u43 := (R u107 Z2170 107)
  have u44 := (R u108 Z2223 108)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u56 := (R (R (R Z4149 u50 50) u114 114) u120 120)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4074,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u71 Z1142 71),(R Z1901 u69 69),(R (R u56 Z2881 56) u64 64)⟩,⟨Z503,Z1376,(R u108 (R u107 Z2251 107) 108),Z3328⟩,⟨(R u71 Z717 71),Z1490,Z2416,Z3620⟩,⟨Z931,(R u1 Z1650 1),(R (R Z2694 u114 114) u120 120),Z3868⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4096,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u56 Z1181 56),Z1958,(R u108 Z3095 108)⟩,⟨(R u108 Z557 108),Z1392,(R u108 Z2275 108),Z3385⟩,⟨(R Z760 u8 8),Z1517,(R u108 Z2467 108),Z3699⟩,⟨Z989,Z1724,Z2745,Z4016⟩⟩,⟨⟨⟨(R u1 Z383 1),(R (R Z4116 u50 50) u114 114),(R u1 Z383 1),(R u1 Z383 1)⟩,(R u121 Z1252 121),Z2005,(R (R Z3209 u122 122) u125 125)⟩,⟨Z613,Z1417,Z2358,Z3446⟩,⟨(R u65 Z824 65),(R u95 Z1566 95),(R u121 Z2532 121),Z3761⟩,⟨Z1039,(R u107 Z1783 107),(R (R Z2802 u114 114) u120 120),Z4035⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4145,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1312,(R u57 Z2074 57),Z3302⟩,⟨(R u70 Z661 70),(R (R Z1454 u31 31) u61 61),Z2382,Z3569⟩,⟨Z876,(R u95 Z1586 95),(R Z2645 u123 123),Z3828⟩,⟨(R u70 Z1089 70),(R u108 Z1845 108),Z2824,Z4054⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4079,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u95 (R u71 Z1150 71) 95),(R u6 Z1918 6),(R u57 Z2926 57)⟩,⟨(R u107 Z513 107),Z1380,(R u108 (R u107 Z2255 107) 108),Z3337⟩,⟨(R u95 (R u71 Z726 71) 95),Z1494,(R u107 Z2421 107),Z3642⟩,⟨Z942,(R u65 Z1676 65),Z2700,Z3876⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4101,(R u70 Z279 70),(R u70 Z279 70)⟩,(R (R Z1212 u72 72) u120 120),(R u7 Z1971 7),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u108 Z568 108),Z1402,(R (R Z2299 u46 46) u61 61),Z3412⟩,⟨Z777,Z1522,Z2485,Z3712⟩,⟨Z1000,(R (R Z1744 u66 66) u114 114),(R Z2751 u125 125),Z4020⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4121,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1260 121),Z2022,(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64)⟩,⟨Z625,Z1421,Z2362,Z3489⟩,⟨(R u65 Z832 65),(R u95 Z1571 95),Z2607,Z3773⟩,⟨Z1048,(R Z1795 u67 67),Z2806,Z4040⟩⟩,⟨⟨⟨Z453,(R (R Z4151 u50 50) u114 114),Z453,Z453⟩,(R Z1320 u122 122),(R (R (R Z2138 u44 44) u46 46) u58 58),(R Z3311 u120 120)⟩,⟨(R u70 Z673 70),(R u95 Z1466 95),Z2390,Z3575⟩,⟨(R (R Z896 u66 66) u114 114),(R (R Z1612 u31 31) u64 64),(R u56 Z2653 56),Z3835⟩,⟨(R u70 Z1097 70),Z1866,Z2845,Z4058⟩⟩⟩,⟨⟨⟨⟨Z141,Z4085,Z141,Z141⟩,(R u95 (R u71 Z1156 71) 95),(R u70 Z1935 70),(R u121 Z2943 121)⟩,⟨Z527,Z1384,(R u108 (R u107 Z2259 107) 108),Z3353⟩,⟨Z739,Z1500,(R u107 Z2427 107),Z3652⟩,⟨Z951,(R Z1687 u105 105),(R Z2722 u61 61),Z3880⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4106 u50 50) u114 114),(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1223 57),(R u71 Z1988 71),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z587,Z1406,Z2311,Z3424⟩,⟨(R Z790 u72 72),Z1528,(R u57 Z2503 57),Z3735⟩,⟨Z1004,Z1752,(R u56 Z2756 56),(R (R Z4025 u50 50) u114 114)⟩⟩,⟨⟨⟨Z421,Z4134,Z421,Z421⟩,(R Z1291 u58 58),Z2038,(R u95 Z3247 95)⟩,⟨(R Z632 u69 69),Z1428,Z2369,Z3519⟩,⟨Z840,(R u95 Z1576 95),(R Z2619 u59 59),Z3789⟩,⟨Z1057,(R Z1820 u44 44),(R u56 Z2810 56),Z4045⟩⟩,⟨⟨⟨Z466,Z4156,Z466,Z466⟩,(R (R Z1345 u31 31) u59 59),(R u108 Z2156 108),Z3317⟩,⟨(R u70 Z679 70),Z1481,(R Z2404 u43 43),Z3593⟩,⟨Z902,(R u95 Z1622 95),(R u56 Z2664 56),Z3858⟩,⟨(R u70 Z1103 70),Z1883,Z2850,Z4063⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4091,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u56 Z1172 56),(R u70 Z1949 70),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨(R Z551 u44 44),Z1388,(R u108 Z2266 108),Z3376⟩,⟨Z751,Z1512,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3661⟩,⟨Z978,Z1704,Z2732,Z3884⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4111,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u57 Z1235 57),(R u71 Z2000 71),Z3200⟩,⟨(R Z601 u5 5),Z1413,(R (R Z2327 u105 105) u125 125),Z3437⟩,⟨(R u1 Z804 1),(R u95 Z1562 95),(R u121 Z2525 121),Z3757⟩,⟨(R Z1027 u5 5),Z1775,Z2787,Z4030⟩⟩,⟨⟨⟨Z433,(R (R Z4140 u50 50) u114 114),Z433,Z433⟩,Z1298,(R (R Z2062 u72 72) u120 120),Z3294⟩,⟨(R u6 Z641 6),(R Z1449 u31 31),Z2376,Z3550⟩,⟨(R (R Z868 u2 2) u50 50),(R u95 Z1582 95),Z2639,Z3823⟩,⟨(R u6 Z1069 6),(R u108 Z1833 108),(R u56 Z2814 56),Z4049⟩⟩,⟨⟨⟨Z474,Z4165,Z474,Z474⟩,(R u95 Z1354 95),(R u108 (R u107 Z2203 107) 108),Z3321⟩,⟨(R u7 Z695 7),Z1485,Z2412,Z3614⟩,⟨Z916,Z1639,Z2681,Z3862⟩,⟨(R u7 Z1120 7),Z1890,(R Z2856 u120 120),Z4069⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4075,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u95 (R u71 Z1144 71) 95),(R Z1902 u69 69),(R (R u56 Z2883 56) u64 64)⟩,⟨(R u107 Z504 107),Z1377,(R u108 (R u107 Z2252 107) 108),Z3331⟩,⟨(R u95 (R u71 Z720 71) 95),Z1491,Z2418,Z3632⟩,⟨Z933,(R u1 Z1659 1),(R (R Z2695 u114 114) u120 120),Z3873⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4097,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1184 u8 8),(R u7 Z1962 7),Z3096⟩,⟨(R u108 Z562 108),Z1393,Z2276,Z3386⟩,⟨(R Z763 u8 8),Z1518,(R u108 Z2473 108),Z3707⟩,⟨Z990,Z1730,(R Z2747 u125 125),Z4017⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4117,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1255 121),Z2011,Z3211⟩,⟨Z616,Z1418,Z2359,Z3469⟩,⟨(R u65 Z826 65),(R u95 Z1567 95),(R Z2537 u114 114),Z3762⟩,⟨Z1041,Z1784,(R Z2803 u120 120),Z4036⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z4147 u50 50) u114 114),(R Z443 u2 2),(R Z443 u2 2)⟩,(R Z1317 u122 122),(R u57 Z2081 57),Z3303⟩,⟨(R u70 Z664 70),(R u95 Z1457 95),Z2384,Z3570⟩,⟨Z882,Z1587,(R Z2646 u123 123),Z3829⟩,⟨(R u70 Z1091 70),Z1848,Z2832,Z4055⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4082,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u71 Z1152 71),(R u6 Z1921 6),(R u57 Z2927 57)⟩,⟨(R u107 Z516 107),Z1381,(R u108 (R u107 Z2256 107) 108),Z3339⟩,⟨(R u71 Z727 71),Z1496,Z2422,Z3644⟩,⟨(R Z945 u67 67),(R u65 Z1679 65),Z2704,Z3877⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4102,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R (R Z1213 u72 72) u120 120),(R u7 Z1973 7),Z3158⟩,⟨Z574,Z1403,(R (R Z2301 u46 46) u61 61),Z3415⟩,⟨Z784,Z1523,Z2488,Z3713⟩,⟨Z1001,(R (R Z1745 u66 66) u114 114),(R Z2752 u125 125),Z4021⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4122,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1261 121),(R u56 Z2023 56),(R (R (R Z3236 u31 31) u59 59) u64 64)⟩,⟨(R Z627 u69 69),Z1423,Z2363,Z3500⟩,⟨(R u65 Z834 65),(R u95 Z1572 95),(R Z2615 u59 59),Z3784⟩,⟨(R Z1051 u69 69),Z1799,(R u56 Z2807 56),(R (R Z4041 u50 50) u114 114)⟩⟩,⟨⟨⟨Z457,(R (R Z4152 u50 50) u114 114),Z457,Z457⟩,(R Z1321 u122 122),(R (R (R Z2140 u44 44) u46 46) u58 58),(R Z3314 u120 120)⟩,⟨(R u70 Z674 70),(R u95 Z1468 95),Z2392,Z3577⟩,⟨(R (R Z897 u66 66) u114 114),(R Z1613 u64 64),(R u56 Z2654 56),Z3837⟩,⟨(R u70 Z1099 70),Z1869,Z2846,Z4060⟩⟩⟩,⟨⟨⟨⟨Z161,Z4087,Z161,Z161⟩,Z1163,(R u70 Z1938 70),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨Z528,Z1385,(R u108 Z2262 108),Z3372⟩,⟨Z745,Z1502,Z2432,Z3653⟩,⟨Z972,Z1693,(R Z2724 u61 61),Z3881⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4107,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1229 57),(R u71 Z1994 71),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨Z590,Z1409,(R (R Z2323 u105 105) u125 125),Z3425⟩,⟨Z792,Z1531,(R u57 Z2505 57),Z3737⟩,⟨Z1013,(R (R Z1768 u3 3) u43 43),(R u56 Z2757 56),Z4026⟩⟩,⟨⟨⟨Z424,Z4135,Z424,Z424⟩,(R Z1292 u58 58),Z2042,(R (R Z3258 u123 123) u125 125)⟩,⟨Z633,Z1434,Z2371,Z3522⟩,⟨Z845,(R u95 Z1578 95),Z2623,Z3801⟩,⟨(R u6 Z1060 6),(R Z1824 u44 44),(R u56 Z2811 56),Z4046⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4157,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1346 u59 59),(R u108 Z2158 108),Z3318⟩,⟨Z682,Z1482,(R u107 Z2409 107),Z3596⟩,⟨Z907,(R u95 Z1623 95),(R u56 Z2665 56),Z3859⟩,⟨Z1105,Z1884,(R Z2853 u120 120),Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4093,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1174,(R u70 Z1950 70),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R Z552 u44 44),Z1389,(R u108 Z2267 108),Z3380⟩,⟨Z752,Z1513,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3663⟩,⟨Z981,(R (R Z1716 u2 2) u50 50),Z2733,Z3885⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4112,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1246 121),(R u71 Z2002 71),(R (R Z3205 u122 122) u125 125)⟩,⟨(R Z602 u5 5),Z1414,(R (R Z2328 u105 105) u125 125),Z3439⟩,⟨(R u1 Z808 1),(R u95 Z1563 95),(R u121 Z2528 121),Z3758⟩,⟨Z1034,(R u107 Z1777 107),Z2788,Z4031⟩⟩,⟨⟨⟨Z434,Z4141,Z434,Z434⟩,Z1303,(R (R Z2063 u72 72) u120 120),Z3296⟩,⟨(R u6 Z644 6),(R (R Z1450 u31 31) u61 61),Z2377,Z3563⟩,⟨(R (R Z870 u2 2) u50 50),(R u95 Z1583 95),(R Z2641 u123 123),Z3825⟩,⟨(R u6 Z1071 6),(R u108 Z1834 108),(R u56 Z2815 56),Z4050⟩⟩,⟨⟨Z477,(R u95 Z1365 95),(R u108 (R u107 Z2205 107) 108),Z3323⟩,⟨(R u7 Z697 7),Z1486,(R u107 Z2413 107),Z3615⟩,⟨(R Z921 u3 3),(R u1 Z1644 1),Z2682,Z3863⟩,⟨(R u7 Z1126 7),Z1892,(R Z2857 u120 120),(R (R Z4070 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4077,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1146 71),(R Z1904 u69 69),(R (R u56 Z2884 56) u64 64)⟩,⟨(R u107 Z507 107),Z1378,(R u108 (R u107 Z2253 107) 108),Z3333⟩,⟨(R u71 Z721 71),Z1492,(R u107 Z2419 107),Z3635⟩,⟨Z937,(R u65 Z1670 65),(R (R Z2696 u114 114) u120 120),Z3874⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4099,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1194,(R u7 Z1967 7),(R u108 Z3097 108)⟩,⟨(R u108 Z563 108),Z1394,Z2291,Z3388⟩,⟨Z768,Z1519,(R u108 Z2474 108),Z3708⟩,⟨Z998,(R (R Z1742 u66 66) u114 114),(R Z2748 u125 125),Z4018⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4118,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1257 121),(R u56 Z2017 56),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z619,Z1419,Z2360,Z3472⟩,⟨(R u65 Z828 65),(R u95 Z1569 95),Z2594,Z3763⟩,⟨Z1043,(R u107 Z1786 107),(R Z2804 u114 114),Z4037⟩⟩,⟨⟨⟨Z448,(R (R Z4148 u50 50) u114 114),Z448,Z448⟩,(R Z1318 u122 122),(R Z2086 u43 43),Z3306⟩,⟨(R u70 Z667 70),Z1459,Z2385,Z3572⟩,⟨(R (R Z894 u66 66) u114 114),(R (R Z1609 u31 31) u64 64),Z2647,Z3830⟩,⟨(R u70 Z1093 70),Z1852,Z2843,(R (R Z4056 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4083 u50 50) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,(R u95 (R u71 Z1153 71) 95),(R u6 Z1924 6),(R u57 Z2928 57)⟩,⟨(R u107 Z519 107),Z1382,(R u108 (R u107 Z2257 107) 108),Z3341⟩,⟨(R u95 (R u71 Z729 71) 95),Z1497,Z2424,Z3645⟩,⟨(R Z947 u67 67),(R u65 Z1682 65),Z2713,Z3878⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4104,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1216,(R u7 Z1976 7),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z580,Z1404,Z2304,Z3417⟩,⟨(R Z787 u72 72),Z1525,(R u57 Z2499 57),Z3715⟩,⟨Z1002,Z1746,Z2753,Z4023⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4132,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1269,(R u56 Z2025 56),Z3245⟩,⟨(R Z628 u69 69),Z1424,Z2365,Z3501⟩,⟨(R u65 Z835 65),(R u95 Z1573 95),(R Z2616 u59 59),Z3786⟩,⟨(R Z1053 u69 69),Z1800,(R u56 Z2808 56),Z4042⟩⟩,⟨⟨⟨Z459,Z4153,Z459,Z459⟩,Z1322,(R (R (R Z2143 u44 44) u46 46) u58 58),(R Z3315 u120 120)⟩,⟨(R u70 Z676 70),Z1471,Z2396,Z3589⟩,⟨Z898,(R u95 Z1617 95),Z2655,Z3840⟩,⟨(R u70 Z1100 70),(R Z1875 u5 5),Z2847,Z4061⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4088,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1168,(R u70 Z1940 70),Z3052⟩,⟨(R Z549 u44 44),Z1386,(R u108 Z2263 108),Z3373⟩,⟨Z746,Z1508,Z2435,Z3654⟩,⟨Z973,Z1695,(R Z2725 u61 61),Z3882⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4108,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1231 57),(R u71 Z1997 71),Z3198⟩,⟨Z596,Z1410,(R (R Z2325 u105 105) u125 125),Z3430⟩,⟨(R u1 Z795 1),Z1533,(R u57 Z2506 57),Z3754⟩,⟨Z1019,(R (R Z1772 u3 3) u43 43),(R u56 Z2767 56),Z4027⟩⟩,⟨⟨⟨Z425,Z4137,Z425,Z425⟩,(R Z1293 u58 58),(R (R Z2060 u72 72) u120 120),Z3291⟩,⟨(R u6 Z635 6),Z1436,Z2372,Z3524⟩,⟨Z847,(R u95 Z1579 95),Z2627,Z3803⟩,⟨(R u6 Z1063 6),(R Z1825 u44 44),(R u56 Z2812 56),Z4047⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4159,(R Z469 u66 66),(R Z469 u66 66)⟩,(R (R Z1347 u31 31) u59 59),(R (R Z2168 u105 105) u122 122),Z3319⟩,⟨Z686,Z1483,Z2410,Z3602⟩,⟨Z911,Z1632,(R u56 Z2666 56),Z3860⟩,⟨Z1110,Z1886,(R Z2854 u120 120),Z4066⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z4094,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u56 Z1176 56),(R u70 Z1951 70),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨(R Z553 u44 44),Z1390,(R u108 Z2268 108),Z3382⟩,⟨Z755,Z1514,(R (R Z2460 u44 44) u64 64),Z3670⟩,⟨Z984,(R (R Z1718 u2 2) u50 50),Z2736,Z3886⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4114,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u121 Z1249 121),(R u71 Z2003 71),(R (R Z3206 u122 122) u125 125)⟩,⟨Z610,Z1415,Z2356,Z3443⟩,⟨(R u1 Z811 1),(R u95 Z1564 95),(R u121 Z2529 121),Z3759⟩,⟨Z1035,Z1778,(R (R Z2800 u114 114) u120 120),Z4032⟩⟩,⟨⟨⟨Z437,Z4142,Z437,Z437⟩,Z1307,(R u57 Z2070 57),Z3297⟩,⟨(R u6 Z647 6),(R (R Z1451 u31 31) u61 61),Z2378,Z3564⟩,⟨Z872,(R u95 Z1584 95),(R Z2642 u123 123),Z3826⟩,⟨(R u6 Z1073 6),(R u108 Z1839 108),Z2817,Z4051⟩⟩,⟨⟨(R (R Z496 u3 3) u43 43),(R Z1372 u123 123),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3325⟩,⟨(R u7 Z701 7),Z1487,(R u107 Z2414 107),Z3616⟩,⟨Z926,(R u1 Z1647 1),Z2683,Z3864⟩,⟨(R u7 Z1129 7),Z1895,(R u56 Z2862 56),Z4071⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4078,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u71 Z1148 71),Z1905,(R (R u56 Z2885 56) u64 64)⟩,⟨(R u107 Z510 107),Z1379,(R u108 (R u107 Z2254 107) 108),Z3335⟩,⟨(R u71 Z723 71),Z1493,(R u107 Z2420 107),Z3641⟩,⟨Z939,(R u65 Z1673 65),(R (R Z2699 u114 114) u120 120),Z3875⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4100,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1200,(R u7 Z1968 7),(R u108 Z3098 108)⟩,⟨Z564,Z1395,(R (R Z2297 u46 46) u61 61),Z3390⟩,⟨Z771,Z1520,(R u108 Z2480 108),Z3710⟩,⟨Z999,(R (R Z1743 u66 66) u114 114),(R Z2750 u125 125),Z4019⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4120,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1258 121),(R u56 Z2019 56),(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64)⟩,⟨Z622,Z1420,Z2361,Z3488⟩,⟨(R u65 Z830 65),(R u95 Z1570 95),Z2598,Z3764⟩,⟨Z1045,(R u107 Z1789 107),(R (R Z2805 u114 114) u120 120),Z4039⟩⟩,⟨⟨⟨Z450,(R (R Z4150 u50 50) u114 114),Z450,Z450⟩,(R Z1319 u122 122),Z2117,Z3309⟩,⟨(R u70 Z668 70),(R u95 Z1465 95),Z2386,Z3574⟩,⟨(R (R Z895 u66 66) u114 114),(R (R Z1610 u31 31) u64 64),(R u56 Z2652 56),Z3833⟩,⟨(R u70 Z1095 70),Z1860,Z2844,Z4057⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4084,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u71 Z1155 71),(R Z1926 u46 46),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R Z521 u67 67),Z1383,(R u108 (R u107 Z2258 107) 108),Z3351⟩,⟨(R u95 (R u71 Z732 71) 95),Z1499,(R u107 Z2425 107),Z3651⟩,⟨(R Z950 u67 67),(R u65 Z1685 65),(R Z2721 u61 61),Z3879⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4105,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u57 Z1220 57),(R u7 Z1978 7),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨Z584,Z1405,Z2306,Z3422⟩,⟨(R Z789 u72 72),Z1526,(R u57 Z2502 57),Z3733⟩,⟨Z1003,Z1749,(R u56 Z2755 56),Z4024⟩⟩,⟨⟨⟨(R Z417 u105 105),(R (R Z4133 u50 50) u114 114),(R Z417 u105 105),(R Z417 u105 105)⟩,Z1275,(R u56 Z2028 56),(R u95 Z3246 95)⟩,⟨(R Z630 u69 69),Z1426,Z2367,Z3512⟩,⟨(R u65 Z837 65),(R u95 Z1575 95),(R Z2618 u59 59),Z3787⟩,⟨(R Z1056 u69 69),Z1803,(R u56 Z2809 56),Z4043⟩⟩,⟨⟨⟨Z463,Z4155,Z463,Z463⟩,(R (R Z1344 u31 31) u59 59),(R u108 Z2154 108),(R Z3316 u120 120)⟩,⟨(R u70 Z677 70),(R Z1479 u125 125),Z2398,Z3591⟩,⟨Z900,(R u95 Z1620 95),Z2656,Z3854⟩,⟨(R u70 Z1102 70),Z1880,Z2849,Z4062⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4090,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u56 Z1170 56),(R u70 Z1941 70),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R Z550 u44 44),Z1387,(R u108 Z2265 108),Z3375⟩,⟨Z749,Z1511,Z2444,Z3656⟩,⟨Z975,Z1698,Z2729,Z3883⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4110,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1234 57),(R u71 Z1999 71),Z3199⟩,⟨Z599,Z1412,(R Z2326 u125 125),Z3434⟩,⟨(R u1 Z798 1),(R u95 Z1561 95),(R Z2511 u50 50),Z3756⟩,⟨Z1022,(R u107 Z1774 107),(R u56 Z2768 56),Z4029⟩⟩,⟨⟨⟨Z431,Z4139,Z431,Z431⟩,(R Z1294 u58 58),(R (R Z2061 u72 72) u120 120),Z3293⟩,⟨(R u6 Z638 6),Z1445,Z2374,Z3540⟩,⟨Z856,(R u95 Z1581 95),Z2630,Z3806⟩,⟨(R u6 Z1065 6),Z1828,(R u56 Z2813 56),Z4048⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4160,(R Z473 u66 66),(R Z473 u66 66)⟩,(R (R Z1348 u31 31) u59 59),(R u108 (R u107 Z2201 107) 108),Z3320⟩,⟨(R u7 Z688 7),Z1484,Z2411,Z3613⟩,⟨Z913,Z1633,Z2667,Z3861⟩,⟨(R u7 Z1113 7),Z1889,(R Z2855 u120 120),Z4068⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),(R (R Z4095 u50 50) u114 114),(R u6 Z261 6),(R u6 Z261 6)⟩,(R u56 Z1178 56),Z1952,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨Z554,Z1391,(R u108 Z2269 108),Z3384⟩,⟨Z758,Z1516,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3672⟩,⟨Z986,Z1721,Z2738,Z4015⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4115,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1251 121),(R u71 Z2004 71),(R (R Z3207 u122 122) u125 125)⟩,⟨Z612,Z1416,Z2357,Z3445⟩,⟨(R u65 Z821 65),(R u95 Z1565 95),(R u121 Z2531 121),Z3760⟩,⟨Z1037,(R u107 Z1780 107),(R (R Z2801 u114 114) u120 120),Z4033⟩⟩,⟨⟨⟨Z440,Z4144,Z440,Z440⟩,Z1309,(R u57 Z2072 57),Z3300⟩,⟨(R u6 Z650 6),(R Z1453 u61 61),Z2381,Z3566⟩,⟨Z873,(R u95 Z1585 95),(R Z2644 u123 123),Z3827⟩,⟨(R u6 Z1077 6),(R u108 Z1842 108),Z2823,Z4052⟩⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z1375,(R u108 (R u107 Z2250 107) 108),Z3327⟩,⟨(R u7 Z704 7),Z1488,(R u107 Z2415 107),Z3619⟩,⟨Z928,(R u1 Z1649 1),Z2693,Z3866⟩,⟨(R Z1132 u31 31),(R Z1900 u69 69),(R (R u56 Z2880 56) u64 64),Z4072⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
