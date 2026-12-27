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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 138550948364346) (lf 286739) (lf 286739)) (lf 11879702697) (lf 13758980293) (lf 1153052362330144944)) (node (lf 30238247673875) (lf 35737953542185) (lf 1843401) (lf 3260675)) (node (lf 1319071) (lf 106115557187741) (lf 140202833862815) (lf 3178813)) (node (lf 89462576903014139050622984) (lf 15235375299) (lf 61030211084363) (lf 3441021))) (node (node (node (lf 630813) (lf 139651399532616) (lf 630813) (lf 630813)) (lf 3959840787) (lf 6375989319) (lf 206716307046456)) (node (lf 10330428900450345598996) (lf 101717107875993) (lf 52232909905947) (lf 3326221)) (node (lf 123708011454621) (lf 9298023808194401697948) (lf 17248821471) (lf 3342673)) (node (lf 58827831861283) (lf 56630151028807) (lf 1941613) (lf 119856968712216))) (node (node (node (lf 5570207763) (lf 126458870415456) (lf 5570207763) (lf 5570207763)) (lf 11363464594523139899412) (lf 1513254010252525640) (lf 139104060407996)) (node (lf 120407194837147) (lf 9150449853405433495704) (lf 121510733455565) (lf 3162395)) (node (lf 1351717) (lf 17114292383) (lf 1053968771877191842) (lf 3408225)) (node (lf 3288703013) (lf 12101532526851584983048) (lf 69826438324271) (lf 126455112319016))) (node (node (lf 10182836931263069331474) (lf 12416639127) (lf 186922681647172) (lf 17249067201)) (node (lf 4093878293) (lf 68723839311931) (lf 69825498701915) (lf 3309873)) (node (lf 56628540137507) (lf 12953559225) (lf 1071983720075411622) (lf 3424627)) (node (lf 7449468971) (lf 120410416455883) (lf 140203773485263) (lf 116560447045686)))) (node (node (node (node (lf 1335443) (lf 119859653066816) (lf 1335443) (lf 1335443)) (lf 12953460909) (lf 14832771277) (lf 1153051262549885104)) (node (lf 100615582834835) (lf 66524279119913) (lf 1646745) (lf 3482023)) (node (lf 1302679) (lf 139100906021045) (lf 140202699612367) (lf 3440961)) (node (lf 89464347826477860678565896) (lf 46734412128323) (lf 61030076801067) (lf 3383707))) (node (node (node (lf 1679533) (lf 126458065109076) (lf 1679533) (lf 1679533)) (lf 12148170899) (lf 14966989007) (lf 140754200363192)) (node (lf 10268893333) (lf 106115288703129) (lf 1558295504352788506) (lf 3260687)) (node (lf 2617548835) (lf 12953542831) (lf 9445746397716005126304) (lf 3424597)) (node (lf 129204227498147) (lf 127007486189767) (lf 16980484331) (lf 128653061865496))) (node (node (node (lf 10403094675) (lf 139653010145376) (lf 10403094675) (lf 10403094675)) (lf 103915996881045) (lf 15101206735) (lf 25636626526)) (node (lf 102815008776339) (lf 1414163272303001626) (lf 139103053766813) (lf 3178785)) (node (lf 95119098552483) (lf 1144019870952112302) (lf 61029808365607) (lf 3359079)) (node (lf 11879686315) (lf 128106595147973) (lf 16040943847) (lf 100067638165556))) (node (node (lf 99516071190675) (lf 828762948696850582) (lf 14832804037) (lf 17249050849)) (node (lf 10805813397) (lf 68723570860077) (lf 69825364451407) (lf 3506485)) (node (lf 127004935774371) (lf 17248559289) (lf 57731273269289) (lf 3375481)) (node (lf 11745452199) (lf 129206509461699) (lf 9372022478413690945710) (lf 126456051843126)))) (node (node (node (node (lf 40134926082057) (lf 136352327729216) (lf 40134926082057) (lf 40134926082057)) (lf 3691421747) (lf 15906611405) (lf 203416228479026)) (node (lf 10671546515) (lf 66524816023577) (lf 15101239449) (lf 3178761)) (node (lf 53330676293663) (lf 106115557138589) (lf 9371954918371161129118) (lf 3342661)) (node (lf 6789194545579406164104) (lf 117111747289283) (lf 130307900137643) (lf 3539327))) (node (node (node (lf 1433759) (lf 139652204838996) (lf 1433759) (lf 1433759)) (lf 12550824099) (lf 16040714443) (lf 25502392380)) (node (lf 6789122479188201341064) (lf 136901614280857) (lf 122060556427418) (lf 3227925)) (node (lf 11208532131) (lf 12953510047) (lf 6913024035) (lf 3359067)) (node (lf 129205167022243) (lf 15503777987) (lf 139104127639725) (lf 98967321215016))) (node (node (node (lf 1220629) (lf 2064508) (lf 1220629) (lf 1220629)) (lf 846776247694688404) (lf 1008921229322191048) (lf 140754603065566)) (node (lf 837756402579759250) (lf 12685107355) (lf 139103053717709) (lf 3408169)) (node (lf 94569275629730) (lf 1144016572148727966) (lf 13208337187768711561254) (lf 3178861)) (node (lf 12685025453) (lf 13490512009) (lf 17114718439) (lf 123157382692916))) (node (node (lf 117110136283283) (lf 31339772813337) (lf 1827015) (lf 17249018049)) (node (lf 14832345237) (lf 68723839311925) (lf 15101321435) (lf 3424567)) (node (lf 127005338427555) (lf 9445602263833815416992) (lf 15638257833) (lf 3473785)) (node (lf 16040452263) (lf 1053955576194228418) (lf 17248936169) (lf 105565599039546)))) (node (node (node (node (lf 11275534473) (lf 123158724870216) (lf 11275534473) (lf 11275534473)) (lf 3959873587) (lf 6376005711) (lf 25233924200)) (node (lf 1253401) (lf 101717107974297) (lf 15101141145) (lf 3195149)) (node (lf 53330676293657) (lf 139100905971885) (lf 1585320401457250336) (lf 3162443)) (node (lf 8560118009301034123400) (lf 116561924366530) (lf 1071986469458690218) (lf 102264782405656))) (node (node (node (lf 1204243) (lf 136354072559706) (lf 1204243) (lf 1204243)) (lf 33538661834773) (lf 8781650092566125297862) (lf 140754468831452)) (node (lf 50031738707987) (lf 136901614182553) (lf 123709890978005) (lf 3375385)) (node (lf 12013854883) (lf 12550856879) (lf 15504007363) (lf 3277151)) (node (lf 3288703019) (lf 44535120453701) (lf 1957999) (lf 116559507521576))) (node (node (node (lf 29139004497941) (lf 138554169589866) (lf 29139004497941) (lf 29139004497941)) (lf 1396146674501828646) (lf 6107586627) (lf 17249067257)) (node (lf 2214830107) (lf 1548349) (lf 9298167940976811344028) (lf 3260715)) (node (lf 56627600613411) (lf 1441187618913452064) (lf 1071984270166999238) (lf 3309935)) (node (lf 15906349229) (lf 1663051) (lf 17114718383) (lf 138550545711156))) (node (node (lf 810733705035423890) (lf 66524816023607) (lf 1843413) (lf 3187075)) (node (lf 6375612447) (lf 68723570810909) (lf 15101321423) (lf 3359035)) (node (lf 1035923583082487970) (lf 13624713411) (lf 15638012073) (lf 3219847)) (node (lf 35737416605737) (lf 5436448837) (lf 17248919761) (lf 1523770))))) (node (node (node (node (node (lf 548883) (lf 139650460008506) (lf 548883) (lf 548883)) (lf 12953460911) (lf 14832738507) (lf 1071986469257216176)) (node (lf 30238650343447) (lf 35737953542169) (lf 2040033) (lf 3350935)) (node (lf 10671579287) (lf 139101174472891) (lf 14967070927) (lf 3277117)) (node (lf 89464347826477860678582308) (lf 1017924579749298371) (lf 61030211084331) (lf 3506557))) (node (node (node (lf 147339658756124) (lf 119860995244116) (lf 147339658756124) (lf 147339658756124)) (lf 12282405043) (lf 7449862223) (lf 17249018089)) (node (lf 10330428896601853558792) (lf 136901614297257) (lf 1558297154224275530) (lf 3162383)) (node (lf 123708011454617) (lf 9298023808194401632412) (lf 15101305041) (lf 3277139)) (node (lf 10994736874783114616866) (lf 1468216364308684866) (lf 68726792478797) (lf 123155503644696))) (node (node (node (lf 1812127763) (lf 128657893703776) (lf 1812127763) (lf 1812127763)) (lf 103916265447603) (lf 1513262256791076940) (lf 2089087)) (node (lf 102814874558611) (lf 9150449853405299277976) (lf 139103053766869) (lf 3195163)) (node (lf 29139809902627) (lf 17114259631) (lf 1892455) (lf 3440993)) (node (lf 7315267629) (lf 12101532530700077023240) (lf 69826438291535) (lf 136350717116456))) (node (node (lf 10182981046451145187346) (lf 12282388647) (lf 186922681647124) (lf 141304358772929)) (node (lf 10537361557) (lf 33539064504365) (lf 53332690034719) (lf 3375413)) (node (lf 56628540203047) (lf 12953559217) (lf 1908841) (lf 3506547)) (node (lf 7449468967) (lf 129206509478091) (lf 140203773485231) (lf 119858981978166)))) (node (node (node (node (lf 1597587) (lf 123158187999296) (lf 1597587) (lf 1597587)) (lf 12953460905) (lf 15906513101) (lf 811091)) (node (lf 10268893331) (lf 66524279119897) (lf 2039961) (lf 3514795)) (node (lf 1826975) (lf 139100906021037) (lf 140202699612319) (lf 3522881)) (node (lf 101716705222821) (lf 46734412161093) (lf 131407546245323) (lf 3408255))) (node (node (node (lf 13691617436) (lf 128657088397396) (lf 13691617436) (lf 13691617436)) (lf 12550856883) (lf 16040730831) (lf 2072701)) (node (lf 10268893321) (lf 136902151184565) (lf 122610379350219) (lf 3293455)) (node (lf 2885984291) (lf 12953542815) (lf 1859683) (lf 3473749)) (node (lf 129205167038635) (lf 15503794375) (lf 15906726093) (lf 136349643374616))) (node (node (node (lf 10403111059) (lf 1884262) (lf 10403111059) (lf 10403111059)) (lf 846777897163571364) (lf 14027432137) (lf 210015244632158)) (node (lf 120407194820755) (lf 1414163272302936090) (lf 139103322218709) (lf 3277089)) (node (lf 99517145063587) (lf 1144019870952112286) (lf 61029808136231) (lf 3408231)) (node (lf 11611234469) (lf 14027399367) (lf 17114718443) (lf 102266661453876))) (node (node (lf 117108257235091) (lf 1515577) (lf 14832803989) (lf 17249050817)) (node (lf 12684894365) (lf 68723570860061) (lf 69825364451359) (lf 3522869)) (node (lf 100617059377319) (lf 17248559281) (lf 66527500509225) (lf 3408249)) (node (lf 1433771) (lf 129207314800843) (lf 16040960233) (lf 136351656640566)))) (node (node (node (node (lf 145140366901257) (lf 138551351017536) (lf 145140366901257) (lf 145140366901257)) (lf 3959857203) (lf 8707854109071898132676) (lf 1859763)) (node (lf 12282159251) (lf 66524279021593) (lf 16711852233) (lf 3227913)) (node (lf 35736342732825) (lf 139101174472885) (lf 1843297) (lf 3227975)) (node (lf 8560118009301034123428) (lf 117111747322053) (lf 131407411765419) (lf 92369177608216))) (node (node (node (lf 1695903) (lf 123159932829786) (lf 1695903) (lf 1695903)) (lf 12550824083) (lf 14966972615) (lf 208915598770236)) (node (lf 1269787) (lf 106115288604825) (lf 999920078253801626) (lf 3277077)) (node (lf 11476967587) (lf 17114341559) (lf 7181459523) (lf 3391835)) (node (lf 837765199746654370) (lf 15503843527) (lf 16980484301) (lf 100066832859176))) (node (node (node (lf 29138736029715) (lf 2080894) (lf 29138736029715) (lf 29138736029715)) (lf 846777897163456660) (lf 6107603027) (lf 141304359002361)) (node (lf 981871590655615122) (lf 12550824091) (lf 139103053717661) (lf 3424553)) (node (lf 98967322140834) (lf 1581121) (lf 128108608643271) (lf 3309933)) (node (lf 15906250925) (lf 128107132035269) (lf 16040911055) (lf 1474612))) (node (node (lf 99516339658901) (lf 66524279136309) (lf 1826967) (lf 17248821441)) (node (lf 14832607389) (lf 68723839311917) (lf 123710025195727) (lf 3473719)) (node (lf 127005875298467) (lf 4765294659) (lf 128108608430249) (lf 3506553)) (node (lf 1958063) (lf 1679437) (lf 17248919785) (lf 109963645616186)))) (node (node (node (node (lf 13423018121) (lf 1638472) (lf 13423018121) (lf 13423018121)) (lf 3691405347) (lf 7449747535) (lf 206716307046456)) (node (lf 18143619768341) (lf 136901614297269) (lf 16711753881) (lf 3244301)) (node (lf 10625612834976808796184) (lf 139100905971869) (lf 1585320401457250336) (lf 3342667)) (node (lf 8560118009301034107016) (lf 116561924391109) (lf 1071986469458493610) (lf 105563317338136))) (node (node (node (lf 1543675923) (lf 138553095848026) (lf 1543675923) (lf 1543675923)) (lf 11363464596172608782372) (lf 1712209) (lf 140754468831420)) (node (lf 10404224882845128286226) (lf 7084382990303170461848) (lf 123709890977997) (lf 3408153)) (node (lf 15235080355) (lf 12550856863) (lf 15504007331) (lf 3318163)) (node (lf 3020251173) (lf 44535120453641) (lf 69826438324327) (lf 119858042454056))) (node (node (node (lf 46731190542357) (lf 138555109113976) (lf 46731190542357) (lf 46731190542357)) (lf 1396146674501828630) (lf 6107586579) (lf 141304358969569)) (node (lf 1946378261) (lf 35738222026805) (lf 9298167940976408625308) (lf 3309867)) (node (lf 30239724216359) (lf 1441187618913386528) (lf 1071984270166999206) (lf 3482023)) (node (lf 8707709976289488486564) (lf 58829979623499) (lf 140203773485287) (lf 139650057355316))) (node (node (lf 954848893111279762) (lf 31339772715033) (lf 1745097) (lf 3195139)) (node (lf 2080595991) (lf 95507501207548606221221916) (lf 17114603743) (lf 3391803)) (node (lf 1035927981531652258) (lf 15235326147) (lf 136904835670185) (lf 3375485)) (node (lf 1369121227842879528) (lf 7315529805) (lf 17248886993) (lf 126456320278586))))) (node (node (node (node (node (lf 548899) (lf 109964048269376) (lf 548899) (lf 548899)) (lf 106114751766697) (lf 15906480331) (lf 1153052362329948336)) (node (lf 1252017190694215698) (lf 66524816023605) (lf 1843353) (lf 3416479)) (node (lf 1302683) (lf 103916399665325) (lf 17114587355) (lf 3350935)) (node (lf 89464347826474012186542088) (lf 1613893) (lf 59930565173323) (lf 3539325))) (node (node (node (lf 1417373) (lf 123159530176596) (lf 1417373) (lf 1417373)) (lf 12550840499) (lf 14027448523) (lf 17249018041)) (node (lf 10330428900450345598984) (lf 136901614297241) (lf 1558297154224275482) (lf 3211535)) (node (lf 1008894837821505688) (lf 9298023808193998979228) (lf 123709890896033) (lf 3375445)) (node (lf 102816082665643) (lf 127007083520195) (lf 68726792478765) (lf 1245208))) (node (node (node (lf 5570224147) (lf 136354475212896) (lf 5570224147) (lf 5570224147)) (lf 101716973740181) (lf 14027448525) (lf 210015244632158)) (node (lf 120407060603027) (lf 1531963) (lf 121510733455517) (lf 3244315)) (node (lf 29140078370853) (lf 17114259615) (lf 61029942616163) (lf 3490145)) (node (lf 7315234853) (lf 12101532530700077006856) (lf 69826438291503) (lf 138549740404776))) (node (node (lf 10182981059645553156114) (lf 12282388631) (lf 1531270608053633044) (lf 17249050873)) (node (lf 12684861595) (lf 33539064504349) (lf 69825498701903) (lf 3391797)) (node (lf 10847144907794660253730) (lf 17248559293) (lf 66527500755017) (lf 3539315)) (node (lf 1450159) (lf 129207314784459) (lf 140203773452495) (lf 123157516910646)))) (node (node (node (node (lf 1597603) (lf 1572928) (lf 1597603) (lf 1597603)) (lf 864788446912544936) (lf 14832738501) (lf 811059)) (node (lf 10671562903) (lf 35737953443865) (lf 15101239497) (lf 3547567)) (node (lf 1318945) (lf 139100906021021) (lf 17114587343) (lf 3547567)) (node (lf 97318121808009) (lf 1459208065542299714) (lf 130307900334283) (lf 3441023))) (node (node (node (lf 647199) (lf 136353669906516) (lf 647199) (lf 647199)) (lf 12282388643) (lf 13893198023) (lf 25502392428)) (node (lf 12416393367) (lf 101716973658265) (lf 121510733373595) (lf 3326223)) (node (lf 2886000675) (lf 17114341563) (lf 7181492323) (lf 3490133)) (node (lf 129204361715875) (lf 13893165251) (lf 15906726061) (lf 138548666662936))) (node (node (node (lf 12013756563) (lf 1917034) (lf 12013756563) (lf 12013756563)) (lf 846777897163571348) (lf 15101206733) (lf 17249067247)) (node (lf 120409073901723) (lf 1414162721943142426) (lf 139103322218701) (lf 3195173)) (node (lf 99517413499043) (lf 1144019870952046750) (lf 13208364209916567371846) (lf 3424615)) (node (lf 12684992683) (lf 114912455614601) (lf 16040943823) (lf 105565196386356))) (node (node (lf 99516339626131) (lf 35737953558581) (lf 14295802005) (lf 141304224555201)) (node (lf 14832378013) (lf 35738221977645) (lf 12913153249393756454942) (lf 3359031)) (node (lf 127005338443943) (lf 17248559265) (lf 16712016103) (lf 3424633)) (node (lf 16040452267) (lf 129207314768067) (lf 17248936173) (lf 138550679928886)))) (node (node (node (node (lf 145140367032329) (lf 139650862661696) (lf 145140367032329) (lf 145140367032329)) (lf 3557187619) (lf 1695823) (lf 1851570)) (node (lf 12282224791) (lf 106115288719541) (lf 14295834777) (lf 3326217)) (node (lf 53328528777241) (lf 139101174472877) (lf 193520556818512) (lf 3408201)) (node (lf 8560081976655523119240) (lf 112163609419970) (lf 129207851638955) (lf 98966247473176))) (node (node (node (lf 1695919) (lf 1785946) (lf 1695919) (lf 1695919)) (lf 6863008549520194945170) (lf 16040714439) (lf 208915598770236)) (node (lf 50031738724379) (lf 136902151184553) (lf 120960977551514) (lf 3211543)) (node (lf 15235063971) (lf 17114341551) (lf 7181459491) (lf 3440987)) (node (lf 1053937981860438178) (lf 1035941177416278210) (lf 16980484269) (lf 105564391079976))) (node (node (node (lf 46730922074131) (lf 138553901154406) (lf 46730922074131) (lf 46730922074131)) (lf 1499191) (lf 5704933443) (lf 17249067261)) (node (lf 981886983952629915) (lf 12550758555) (lf 9298167940976811344076) (lf 3457321)) (node (lf 1368103) (lf 35738221944865) (lf 128108608643239) (lf 3342701)) (node (lf 12684992677) (lf 15638012101) (lf 16040911023) (lf 126455917625396))) (node (node (lf 117110136316053) (lf 35737953558569) (lf 1630359) (lf 9482770506747171569856)) (node (lf 8117414157133615939732) (lf 68723839311901) (lf 140202833862875) (lf 3506487)) (node (lf 127005875364007) (lf 5033730115) (lf 16712016073) (lf 3539321)) (node (lf 1450033) (lf 5167996997) (lf 15906709713) (lf 116560715481146)))) (node (node (node (node (lf 13423149193) (lf 126457259802696) (lf 13423149193) (lf 13423149193)) (lf 3691405331) (lf 6375989323) (lf 25233924152)) (node (lf 31338296188949) (lf 106115288719529) (lf 1117015867118911640) (lf 3260685)) (node (lf 123708011454623) (lf 7084401006900703232156) (lf 193520556703776) (lf 3178833)) (node (lf 1400875) (lf 1630279) (lf 1062978719843958954) (lf 109961363914776))) (node (node (node (lf 1812111379) (lf 139652607492186) (lf 1812111379) (lf 1812111379)) (lf 11363464596172608782356) (lf 53331750412361) (lf 140754468700348)) (node (lf 10404368998033204142098) (lf 9150449853405433594024) (lf 139103322218715) (lf 3424537)) (node (lf 12013887651) (lf 17114292407) (lf 15772442819) (lf 3342687)) (node (lf 4094009387) (lf 57729796874309) (lf 61030076833839) (lf 123156577386536))) (node (node (node (lf 46732801155093) (lf 139654889193596) (lf 46732801155093) (lf 46732801155093)) (lf 1396146674501730326) (lf 12470404363979179180050) (lf 141304358969537)) (node (lf 4093878299) (lf 35738222026797) (lf 1826911) (lf 3178801)) (node (lf 56628003282983) (lf 1441187618644951072) (lf 1044962122311188646) (lf 3359091)) (node (lf 1433647) (lf 58829979607107) (lf 131407411994831) (lf 102266795671606))) (node (node (lf 954862087519273109) (lf 66524279136297) (lf 2040021) (lf 3219847)) (node (lf 6375596059) (lf 106115557187765) (lf 15101321375) (lf 3440955)) (node (lf 1384489) (lf 13624729795) (lf 1117020816129196200) (lf 3391869)) (node (lf 1369129474381430828) (lf 7315497029) (lf 17248886961) (lf 128655343566906))))) (node (node (node (node (node (lf 141841429446674) (lf 116561118134336) (lf 141841429446674) (lf 141841429446674)) (lf 11879686313) (lf 14027432133) (lf 1153052362061512880)) (node (lf 1252030385236402194) (lf 31339638497305) (lf 2040009) (lf 3449251)) (node (lf 14966579355) (lf 103916399665309) (lf 14967070879) (lf 3408193)) (node (lf 89464347826477860678582280) (lf 46734143692867) (lf 59930564976683) (lf 3359103))) (node (node (node (lf 1679517) (lf 1736788) (lf 1679517) (lf 1679517)) (lf 12148170915) (lf 14027448519) (lf 16712016057)) (node (lf 10330428900450345582600) (lf 106115288703145) (lf 1558297154224209946) (lf 3244303)) (node (lf 1008911880453079192) (lf 12953542839) (lf 17248821457) (lf 3391829)) (node (lf 129204361732267) (lf 13893181639) (lf 1639370194860736556) (lf 126454038577176))) (node (node (node (lf 10134659219) (lf 138553498501216) (lf 10134659219) (lf 10134659219)) (lf 99517816152213) (lf 14027448521) (lf 25636626542)) (node (lf 120409073885339) (lf 1414163272303001642) (lf 139103053766861) (lf 3277083)) (node (lf 1315075283132653602) (lf 864793395251757214) (lf 61029942616103) (lf 3514795)) (node (lf 7315365933) (lf 13490512069) (lf 13503516619794991923246) (lf 139649252048936))) (node (node (lf 86321931657363) (lf 12282290327) (lf 186922681532436) (lf 141304224751809)) (node (lf 14832345243) (lf 68723570860085) (lf 69825498701855) (lf 3424565)) (node (lf 100616656707747) (lf 12953526449) (lf 66527500754985) (lf 3252619)) (node (lf 16040468655) (lf 120410416439491) (lf 140203773452463) (lf 1490998)))) (node (node (node (node (lf 13020446866) (lf 126456722931776) (lf 13020446866) (lf 13020446866)) (lf 1466419) (lf 15906480325) (lf 679987)) (node (lf 12282175639) (lf 66524816023593) (lf 16711950549) (lf 3383707)) (node (lf 53328528793625) (lf 106115557138605) (lf 17114587295) (lf 3227973)) (node (lf 128105521160357) (lf 117111478853827) (lf 130307900334251) (lf 3506559))) (node (node (node (lf 148439304618014) (lf 138552693194836) (lf 148439304618014) (lf 148439304618014)) (lf 12282388627) (lf 14966972619) (lf 208915598770236)) (node (lf 12416393365) (lf 136901614280873) (lf 122060556427466) (lf 3195157)) (node (lf 6644129827) (lf 12953510063) (lf 6913024067) (lf 3539285)) (node (lf 129205167055019) (lf 127007486173379) (lf 139104127639757) (lf 139648178307096))) (node (node (node (lf 801725406134829203) (lf 2031736) (lf 801725406134829203) (lf 801725406134829203)) (lf 828761849185206420) (lf 15101206729) (lf 17249067231)) (node (lf 120409073868947) (lf 12685107371) (lf 139103322218653) (lf 3162407)) (node (lf 99517413531813) (lf 1144019870683611294) (lf 13208364209916567371814) (lf 3457383)) (node (lf 15906218155) (lf 15638012103) (lf 16040943791) (lf 109963242962996))) (node (node (lf 117108525670547) (lf 31339772813353) (lf 120960574849172) (lf 17249018081)) (node (lf 12684861589) (lf 35738221977629) (lf 12913288357382577569822) (lf 3408183)) (node (lf 127005875314855) (lf 106115557171377) (lf 15638257865) (lf 3449251)) (node (lf 1433767) (lf 981897982156300482) (lf 16040960209) (lf 139650191573046)))) (node (node (node (node (lf 110512261243017) (lf 119860189937736) (lf 110512261243017) (lf 110512261243017)) (lf 3557187603) (lf 5436465227) (lf 2039929)) (node (lf 819742003801809042) (lf 101717107974313) (lf 16711852185) (lf 3178765)) (node (lf 53330676293661) (lf 139101174472861) (lf 193520556818464) (lf 3457353)) (node (lf 8560118005452542083208) (lf 116561655931074) (lf 1071986469458690250) (lf 100065759117336))) (node (node (node (lf 13825851550) (lf 126458467762266) (lf 13825851550) (lf 13825851550)) (lf 1482805) (lf 16040845519) (lf 141304224653533)) (node (lf 50031738740763) (lf 136902151184537) (lf 122060489179290) (lf 3227927)) (node (lf 11476983971) (lf 17114341535) (lf 15772475619) (lf 3244383)) (node (lf 1417261) (lf 1646665) (lf 1135037413930401964) (lf 109962437656616))) (node (node (node (lf 46732801122323) (lf 139653412798566) (lf 46732801122323) (lf 46732801122323)) (lf 30239992635415) (lf 5704933395) (lf 141304359002305)) (node (lf 1286173) (lf 846779546229620890) (lf 8265136760400524181660) (lf 3195179)) (node (lf 30239321546787) (lf 1441187618913452080) (lf 131407143297191) (lf 3285391)) (node (lf 15906218149) (lf 8560226109437932765320) (lf 17114718415) (lf 136351522422836))) (node (node (lf 117110136348821) (lf 35737953558553) (lf 14899789974) (lf 3162371)) (node (lf 1302559) (lf 68723570810925) (lf 123710025195679) (lf 3522871)) (node (lf 819750800968704162) (lf 6644342851) (lf 16712016041) (lf 3187075)) (node (lf 35737416622121) (lf 7315497035) (lf 15906709681) (lf 123157785346106)))) (node (node (node (node (lf 368669) (lf 138551887888456) (lf 368669) (lf 368669)) (lf 3959840803) (lf 7449731147) (lf 206716307046456)) (node (lf 10330320810210796666888) (lf 136902151184567) (lf 1794139) (lf 3293453)) (node (lf 106113677893785) (lf 9298023808194401697964) (lf 15101321425) (lf 3211601)) (node (lf 58827831877675) (lf 56629748359235) (lf 1071985919098699946) (lf 116558433779736))) (node (node (node (lf 3422724115) (lf 1835104) (lf 3422724115) (lf 3422724115)) (lf 11363446580124630417428) (lf 53331750395977) (lf 1153060608667254972)) (node (lf 87421711769747) (lf 9150449853405433594008) (lf 123709890977949) (lf 3490073)) (node (lf 15235113123) (lf 17114292399) (lf 15772442787) (lf 3375457)) (node (lf 7315234859) (lf 57729259970569) (lf 69826438324303) (lf 1376296))) (node (node (lf 46732801187861) (lf 12416639143) (lf 1744981) (lf 17249067233)) (node (lf 4093911069) (lf 35738222026781) (lf 53332690034767) (lf 3211569)) (node (lf 56628540153895) (lf 11806208974138999439392) (lf 1071984270166769830) (lf 3391859)) (node (lf 7449485359) (lf 12175328513094859710530) (lf 131407411994799) (lf 105565330604086))) (node (node (lf 1237015) (lf 66524279136281) (lf 1745049) (lf 3227907)) (node (lf 6375596055) (lf 106115557187757) (lf 140202833862863) (lf 3522875)) (node (lf 26940786663433) (lf 15235342531) (lf 1925227) (lf 3416479)) (node (lf 106114751783085) (lf 14027432139) (lf 1153052362330144976) (lf 136351925076026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1f3242fc0e30055 0x1f22430c27304f2 0x218e43087df050a 0x1eca432c26b0496) (w 0x1f7a433c7df051e 0x5bc2ae4869850a 0xdec1bc859690d7 0x21be343878090db)) (q (w 0x1a9401748718c5a 0x19ec3bc86a490e7 0x58c43ac007005e 0xf9c1c1487782c2) (w 0x21ee178862e90f3 0x12ba435c61310d5 0x21fe1f5887d8a12 0x16be2d885af0055))) (q (q (w 0x16c638c87770e39 0x1da438cc7890dd9 0x1a5a440c2590e3b 0x1c01186770eee) (w 0x14f41f6859c9107 0x19de33b8006910b 0x19f6011867d0d31 0xf9401548878d4a)) (q (w 0x764202802a9113 0x3a445c5990b3e 0xaa446c2310466 0xaa447c30d0616) (w 0x1a3c3924891898e 0x1a1439384629127 0x225e29b8614912b 0x142c44cc509006d)))) (q (q (q (w 0x22760af82589137 0x118a44fc0cf0961 0x1d6c3a748a180a2 0x1daa452c6f31147) (w 0x195432848a78efe 0xda455c5d71153 0x18e2456c341067e 0x6c400748af880a)) (q (w 0x196432848b187da 0x22d60f980369167 0xda45bc5c90b3d 0x6c42cf48b98ba6) (w 0x22d621a88b49177 0x1842457c403115d 0xc3c01548bd88a6 0x1d263c48748917f))) (q (q (w 0x18ea36cc7570db1 0xa6c13448c18626 0x229c37248c38446 0x1c4e3b38712914f) (w 0xaac462c6710c51 0x1be634786f8918f 0x11da464c29f0c51 0x1e243c348cb8a0a)) (q (w 0x191c467c769119b 0x234e3bf872691a3 0x1ba639687470dd1 0xaa345c68b0e59) (w 0x176401b48d5862a 0x23663b5861c91af 0x237639388db8d0a 0x12c2375c68d0dd5))))) (q (q (q (q (w 0xb6c16348df8972 0x236e46d86e491c3 0x238e34787870c8d 0x1872472c20b06e1) (w 0x141c23b48e78ed2 0x23ae270864891d3 0x23b6342877d0c61 0x1dac477c77f0ef9)) (q (w 0x18e2479c63111e3 0xec423b48f589a2 0x23e615a862891ef 0x140c47dc3eb096d) (w 0x1b8c3c4875c91fb 0x1a2436a48ff8c22 0x1b5617086308d13 0x24062eb84490c09))) (q (q (w 0x1a3e34787870c91 0x1874481c8cf0c91 0x1b0e3bc86c2920b 0x241e01780bd0d4a) (w 0x191a484c50d006d 0xd3a485c6490846 0xb641ac490d8216 0x1b063bb86c0921f)) (q (w 0x1afa488c6870ed9 0x244e3b986bf8e8e 0x1b9248ac5b50055 0x106c32246e58efe) (w 0x146e272851b0837 0x1e1a48bc6e50e0d 0x1a1c3a147879126 0x224e0f780368d0f)))) (q (q (q (w 0x191448cc8cd0e7d 0x24761d585589237 0x143448fc5e50ca1 0x248e0b7855a9243) (w 0x1b9a492c86f0e51 0x16cc48a486f90de 0x24a62d98608924f 0x1912369c76f0da5)) (q (w 0xc4c31e492b8b86 0x24be108823e925b 0x1c9e393877f0e81 0x1ab2498c2e70591) (w 0x1cf4341c02f0d06 0x89417e824a8d5b 0x24d62d9802a9267 0x106a49bc2a711c9))) (q (q (w 0xc6449a441b8832 0x172c45949358636 0x24ee466877a9273 0x554134493d8c5a) (w 0x25064698466927f 0x18a24a1c5370ab1 0x5542ad49458562 0x234c3b549478a56)) (q (w 0x252e0b982689293 0x1c5a4a6c5d30ab1 0x244430c47178eb6 0x59c134494f8f1a) (w 0x254e13c861c92a3 0x24524aac2050335 0x22e248ac0ed0822 0xea42ac48b98baa)))))) (q (q (q (q (q (w 0x2566189824c92af 0x11da448c4c91121 0xc5444843cb8796 0x18f24adc6390c76) (w 0x2244015895d862e 0x256e4ad85b50b66 0x16da4afc483107d 0x2586208802b099e)) (q (w 0xfba4a6c3b31299 0x5c42ad4963915e 0xc5c46a49658baa 0x259e0b7819891ab) (w 0x18c4471c8e30ef5 0x25ae269892692d3 0x23d24b6c63d0c76 0x19ac4b688d50b66))) (q (q (w 0xc84012831e91eb 0xde42008398863f 0xf741ed88828643 0x129425180b50172) (w 0x1d624b7c19f0342 0xbc2e386ab0e76 0x1d6602e823c8b8f 0xbc431849718426)) (q (w 0x1dcc345846292e7 0x19de33c867692eb 0x1db233cc05d08c5 0xa2c30e487190e2) (w 0x1a5e34b802292ef 0xa1410982db0475 0x25ee2dd864692f3 0xba4bec21104b5)))) (q (q (q (w 0x1de433d4887910e 0x1bb43c486b88cf7 0x15b433286288d73 0x25fe14a83708ddb) (w 0x92a4c0c5bb0a9d 0x96a4c1c29b0446 0x16ec2a649858432 0x1a36346870a930f)) (q (w 0x18e2385c79106b2 0x195431d49898caa 0x26361f884b69317 0x15824c7c4bd0c79) (w 0xabc314499182e6 0x265615182689327 0x180a4cbc5b90a99 0x15ac30f49998b72))) (q (q (w 0x267616c86309337 0x145c343c6870ed9 0x1db614881190c3a 0x267e004800b0a81) (w 0x9643af877f0ddd 0x268e148861c9343 0x187a4d2c5370b2d 0x118a4bac05d12ea)) (q (w 0x1a2c23048dd91ba 0x1dbc3a649a78f1e 0x1bc24d4c78d0e9b 0x57c2a746f18ede) (w 0x26b602e823e9357 0x26be15e80750581 0x265a4d8c07104a1 0x23bc3a04997873a))))) (q (q (q (q (w 0x26d6438861a9367 0x26de316893b0c89 0x18b24dcc93b0c61 0x18c2342c6850efa) (w 0x23c431a477d85ce 0x2c067898c8c6b 0x1d163a38744931b 0x46428b86870c41)) (q (w 0x246648c85168d0f 0x187a353c6a7005d 0x8a430a49bb8ed6 0x18644a48460937b) (w 0x2706467861a937f 0x18524e1c1690ab5 0x2c006837f046a 0x27043244235876a))) (q (q (w 0x271646786449383 0x174432849c78c32 0x223430a49c98caa 0xec404b8476911b) (w 0x13406849cb8016 0x273e03f8476939b 0x96a37bc70d0ded 0x25cc13687810de2)) (q (w 0x165425b49d18422 0x1af63b786bc93a7 0x1ca24eac22b0c29 0x194c32847298ede) (w 0x229645282588ca7 0x1f4a4ebc2130475 0x11f441349d9926a 0x2776077892693b7)))) (q (q (q (w 0x1a8a4efc37907e1 0x39425a46a38eee 0x8d611a847693c3 0xda4f1c10908ed) (w 0x102430249e5868a 0x27a619a803693cf 0x17d422884090c71 0x22f413689a093d7)) (q (w 0x20d43df815f0a5a 0x213441387e7101a 0x8443ee49a19096 0x11f44d089ed8426) (w 0xd1c0f286050b52 0x27be1a180369343 0x15d42bb89eb1342 0x27a427d85050ada))) (q (q (w 0x1964328850d0a1e 0x8dc4f782ba9343 0x181c2d9845093e3 0xd1c0f289f38c02) (w 0x122c24389f10546 0x143c4f489a10c52 0x196432884fb0a1a 0x27c619b80369343)) (q (w 0xfc24fac50f006d 0x176430349f786fa 0x143445549f98402 0x22f43a3876293f7) (w 0x22b44d0472d8e5a 0x157a3a3c9fb0b96 0x268623888bd9126 0x17444e4856d0a1e))))))) (q (q (q (q (q (q (w 0x1cb423149fd93f6 0x114c296821300ba 0x21343fc88270f4a 0x11f4245884b106a) (w 0x27f43a389fb115a 0xd1408482348e8f 0x194445685d9006e 0x121c11b87470a0a)) (q (w 0x1d1e4fe89fb0cb2 0x12dc23b84c713ed 0xdc08281090962 0x141432889390bb2) (w 0x15324fbc9fb0cb2 0x14b42b4815f114a 0x212c40d884d0f7e 0x9ac15789ff8fce))) (q (q (w 0x17ae2dc85eb0c52 0x1e943df828d13fd 0x90c3148577101a 0x185410785eb1316) (w 0x122c1ce83b506fe 0x27f4243823508ee 0xd1419b89fb115a 0x19442dc81091272)) (q (w 0x27ec01b86590a1e 0xf6c16e8886846b 0x153c05b82c7083e 0x1d3c252896f0946) (w 0x1d6c22986fb0e66 0x1bcc29688270efe 0x964426896d0dde 0x57c2d489d901ae)))) (q (q (q (w 0x1814493821904ea 0x1f9c42587f90f7e 0x158c4f58835101a 0xee61dc85148487) (w 0x90a1edc75f0c21 0x22b44fb874713fa 0x13741a1833503ba 0x13ec4fd848713e6)) (q (w 0x7942ec86590ca2 0x13ec4f98577046a 0x8d42ec81e50ca2 0x8d64fd8659090e) (w 0x962121c5771325 0x17ae13a841f8432 0x1ea205c40b08a1 0x1d1e127824b01de))) (q (q (w 0xc723a7c10b0699 0x1db23adc0270052 0x133c015475f89c2 0x1344015496f899a) (w 0x229c11d499389a6 0xd2c018834893b3 0x394457802a8693 0x12c425781d90697)) (q (w 0x27ce261863d13d7 0x181a4fbc2190591 0xe0a4fdc673089e 0x6c0cd49fd87d2) (w 0x271e27089c693ff 0x18ea500c5bb0c89 0x1d9c3874a038606 0x281626e84768e1f))))) (q (q (q (q (w 0x3a33dc67b000d 0x1cec34f40c98192 0xbe411e469f8046 0x139c3244a0780b2) (w 0x282e0f182589413 0x6d2506c2f90c61 0x1a8c0174a0f839e 0x16ac2d6802a8d47)) (q (w 0x284e0d5802a9423 0x245631d89150c79 0x28562e785cd006d 0x8a50bc44d0a51) (w 0x1a6431685a50b46 0x16fc01786a50ef2 0x1dbc37345bf941a 0x1a962c884b48d33))) (q (q (w 0x1e04373c9110c39 0x18d631a861c9433 0x182250dc3eb0871 0x181a215c6010856) (w 0xdc250ec4370852 0x16a431d411f823e 0x28861d98560943f 0xc92511c91506e1)) (q (w 0xc9607984db0052 0x289608c828306b1 0x280a4efc40113bd 0x14dc45b4a038cce) (w 0x259629d8964916f 0x25d24adc66b12b5 0x14fc45d49758516 0x19fe33f80069177)))) (q (q (q (w 0x8a003c681000d 0x1a6c01146818d3a 0x8e35080228d37 0xba34ec6a9005d) (w 0x1c8c22e402f8d56 0x1a863ae861088bb 0x1842354c7610c21 0x1d9430846ab8ec6)) (q (w 0x1bfe38686fe8c23 0x1a82386c7890e61 0x1dfc37d46a18f12 0x1c8e3bf87328df7) (w 0x1aa21edc77f07b5 0x1ddc36746a98ede 0x1abe3bc86ae8d9f 0x1b5a366c7790d99))) (q (q (w 0x1d9c34946d78ef2 0x1ac63b386b08d27 0x19fa35bc7670d6d 0x1d5c003467f8ece) (w 0x1a063ab8680800f 0xba34ec7570d39 0x1c1434a402f8e76 0x8e38280228d2b)) (q (w 0x167a382c22f001d 0xe0a398c597039e 0x7540a8473387da 0x1c439dc24f049a) (w 0x1d7601380d08eaf 0x1d5a3b0c77d0fa5 0x12d23abc0090452 0x9d43cb476381a2)))))) (q (q (q (q (q (w 0x9dc3c94275851a 0x5423b2c2750f66 0x1d9e1268253044e 0x18523b7c5390ab1) (w 0x89c30a47778a7a 0x14e400747798a7e 0x41c068477f8a76 0x260629689808f13)) (q (w 0x289e219842f0705 0x28a62cf87310365 0x165a515c035085e 0x28442cc4a2d9422) (w 0x5c42b04a2f8362 0xa4c008818882e3 0x9fc13e87928313 0x1ecc14987969463))) (q (q (w 0xc441264a319462 0xb841ab4a3380ee 0x27d628689f4946b 0x1eca51bc1a70b35) (w 0x1f2251cc7b104e6 0x28e651c827d0512 0x28ee3da82890f99 0x28ec14782850f61)) (q (w 0x46c34086ca8f63 0x28ee1ed878a8d97 0x16ba51ec6b70d4d 0x28fe31c863d062e) (w 0xf6a152c2a50c51 0x235431d4a418426 0x28fc26984d10b5e 0x2e605c888289a7)))) (q (q (q (w 0x1142521c56d0c51 0x3cc26b4a45884e 0x29263a28514948f 0x8ea525c15f1301) (w 0x1872526c2e3028a 0x10fc28a4a4f8512 0x27164e2861a94a3 0x21d60ae815910e9)) (q (w 0x14cc529c45907b5 0x270614489c094ab 0x270452bc56b1035 0x138441a49c188f6) (w 0x213a4e0c9c114b3 0x214c4e08a5b88fa 0x116c33f49c18f7e 0x20fc4e087d294bb))) (q (q (w 0x297e24587a49383 0x1ca441384530cf2 0x115c33b4a618f1a 0x298441a4a6388aa) (w 0x29643244a61909e 0x2412530ca6114cb 0x2932533c7bf0512 0x29645334a4d8426)) (q (w 0x20fc42989c114c2 0x29862e485589383 0x27824e0c9c10fa5 0x103c1ca802b06f2) (w 0x764261846f0926 0x1e2602487888927 0x3bc01588af096a 0x18e40ec89f30926))))) (q (q (q (q (w 0x124e16284c30c7a 0x18e24f0c5af0c75 0x299e31e89eb93d6 0x7dc03186b10d4d) (w 0x28941ac803d01b2 0x36611e82c906ae 0x209a483c1e1120d 0x124e4e088510926)) (q (w 0x299c534c4dd0c91 0x1e242374a6b8986 0x2354457840f096a 0x1e3437387b1062e) (w 0xb143e18a6714d6 0x1e26261863d0c72 0x1e34457c6e7109d 0x192426e89f294d7))) (q (q (w 0x27ce261863914d6 0x27cc535c289109d 0xb6c06c47898f12 0x1e2441340d98426) (w 0x1a3406c478990a6 0x1dac3ba86e50df6 0x8f406d82c881b3 0x124c3c4885093e7)) (q (w 0x17c11e44939382 0x29b610982e50f13 0x29be16d811106b1 0x29c629f81a90b31) (w 0x17451289170479 0x115429986a8922f 0x1b640d1867f14e7 0x15c05e86c50d8e)))) (q (q (q (w 0x7dc0fc81430db3 0x275c11e82c9058e 0x29b410982db06ae 0x132449341f98d32) (w 0x29de3a2851694eb 0x1e4434681f91019 0x7e63c6878b0df6 0x1e443468a6f1019)) (q (w 0x29ee243881a94f3 0x203253ec05d14bd 0x127c0fc4a7f92b6 0x8f20fcc95b14f2) (w 0x18ec16c821314fa 0x1c1c5128a5e94f3 0x18ec16c8a790dca 0x29d45334a79901a))) (q (q (w 0x7e432484dd14f2 0x16620fcc7bf12b6 0xa1c52f4a758a6e 0x1b620fcc1f90f7e) (w 0x275c11e81f70256 0x29bc1ab82c9058e 0x1a343c586fb05b6 0x293453682130f22)) (q (w 0x204236cc78d0d32 0x1e3448886d90c3a 0x275e20d85148db3 0x29e624f86d90c91) (w 0xb1a53ec61d109d 0x1bf4540c2c9120e 0x29b411e8057115e 0x2a0e16d8213093e)))))))) (q (q (q (q (q (q (q (w 0x2a0c375877514f9 0x2a0637d8a8094fb 0x96c5058a3d0109 0x28f454086ee947b) (w 0x84c536823d00ae 0x28f402182c89503 0x1c6437c825b1507 0x2a061098a810dc6)) (q (w 0x139436c8a7d0c8d 0x7e43df8a7909ce 0xe2423046d9893e 0x15c46e438988aa) (w 0x1b644064a7988ae 0xe2453c867e8db3 0x29f635186a70d2e 0xb22542c8d10c39))) (q (q (w 0x18fc25882d90166 0x2f40f082cc950f 0x1c33f86c70d4e 0x11841bb83da9513) (w 0x84c53c8a8908aa 0x29b437d88d30286 0x139c323876b0dca 0x1da4466864909ca)) (q (w 0x234c53e43778c3a 0x213a53ec61d0ed6 0x4a544c49f06ee 0x2f42b586c50d26) (w 0x78c0c082cd0306 0x6020c1c1df03c2 0x10fc096801303fa 0x46c05e851d059a)))) (q (q (q (w 0x1b2436e86970d86 0x29f435188730d22 0x192427384e50306 0x1dc434486fb0c8e) (w 0x1dcc3a28769119a 0x17402b8a4d14da 0x18743b586e5047e 0x2a2442780138426)) (q (w 0x127c36c83530f7e 0xecc01b418183f2 0x1a4628180368307 0x29aa349c18308ee) (w 0x6063df818103f2 0x245a0fcc22d0e09 0x60442946d985b6 0x25e20c0c4931382))) (q (q (w 0xcbc01b449386ee 0x6ca48bc5030e0b 0x115c33d49c1826e 0x6044284a4d88aa) (w 0xe2433d4181907e 0x16c02a83898d2e 0x29ac52688dc94d7 0x26fa535c6a310e6)) (q (w 0x15bc48e4a89949a 0x29e02d80a6923b 0x21ca0c0c1810fa5 0x275a1c4c6a30712) (w 0x15c23149d789ca 0x50c5264a8b88ae 0x2f402f824108c6 0xb9c43986c31516))))) (q (q (q (q (w 0x1e0434c87290426 0x15c05e4a8d8efa 0x2a3e1098a6d047a 0x139c3df849f1519) (w 0x17c1204a8d89ca 0x2a4e2c481a29523 0x191c32481e11519 0x1be446682c9058e)) (q (w 0x84c173877d0ef6 0x1be454782c8951b 0x84c3c0877b0d32 0xb9c34e86c70efa) (w 0x2f402b8240952b 0x16240d1801f028a 0x1be416482c7025e 0x1e043bd86990d52))) (q (q (w 0x2a3441f401f8426 0x1172097c8530302 0x1e020a2c001000a 0x122c3cf4241915e) (w 0x1a7c3a985a688bb 0x22be53b87828d3f 0xb1c3238053120d 0x1be4466823d0592)) (q (w 0x1df43c0877b0d32 0x1394273821305ce 0x28344378a0680a7 0x1a6437c89f2940f) (w 0x27ce50687810ef6 0x1b14358805300c5 0x192401e84e7017a 0x1be4466823d0592)))) (q (q (q (w 0x29de3c0877b0d32 0x27ce10982e713e5 0xb9c4f98a770ef9 0x1eaa53bc49f0426) (w 0xa2452d4a8d88fe 0x1f0a53bc82714ee 0xf44834a9788fa 0x8f416482c70c8e)) (q (w 0x1dec34c86f9119a 0x139c272877d0f02 0x27ce4f9821305ce 0x1e2c54cc8ef0ef9) (w 0x27cc54ec6491537 0x2a7e23f879293e7 0x1ee44f98a970516 0x4bc24f818114ee))) (q (q (w 0x2f2097c853107e 0x1b2207dc0fb0086 0x192208dc11b0d46 0x138454e46c99276) (w 0x7842738a949277 0xb1c32386491216 0x1df43bd86f9119a 0x84c173893b1046)) (q (w 0x29de244881a93e7 0x9043be4a958f4a 0x90422f89da8483 0x20fc097818113e6) (w 0x1ef449d87ba8483 0x20e424587a093e7 0x122c3d14a979276 0xa241438a97108a)))))) (q (q (q (q (q (w 0x27cc120812f0302 0x4be429812f0302 0xb840c0c11906b1 0x27ce1ff84508483) (w 0x57c440c8810c35 0x88405e4a978ace 0x1f4a110c2c70596 0x6fc163412f825e)) (q (w 0x1e6a0dfc2e90c5e 0x29b2165c7ad0cd6 0x2a86144861d114e 0x4e14483770025) (w 0x216c551c66b1021 0x2a2a552c49f0026 0x1b0c05e8a8f0dd2 0xd5c16481f710e6))) (q (q (w 0x84c55282db0502 0x1bf427284e7093e 0x29d41f84a8f8e12 0xdf42168489076a) (w 0x12dc23b8637098e 0x674059808f0962 0xb1c164885b0f56 0x1bf454782e51542)) (q (w 0xb962dc84dd0426 0xb944888a4f109d 0xb96413812f0c8e 0x192231bc19d0b31) (w 0x7841c442e585ca 0x29b4163812b0376 0x234c37286fb12f2 0xb6c53c861d0ed6)))) (q (q (q (w 0x191c33587b50f62 0x192410984e709ca 0xb943e287c30f72 0xddc11f42e5825e) (w 0x84c4bb876b0dca 0x127c427805d050e 0x1b6610986d886ef 0xb943df8377104d)) (q (w 0x1b94249801285cb 0x4e1448a4f0ed6 0x191c54082db1545 0x4c42d87eb04de) (w 0x209c27284e7093e 0x36433588068927 0xddc417882d12ee 0x13942738493050e))) (q (q (w 0x8fc0948a4c86ef 0x282c02e867910e6 0x1b9438c8a3d083e 0x29e43b5876911a6) (w 0x1ecc51c861d0c8e 0x13941bb87c30f72 0xb94324821309ce 0x4c41c423f825e)) (q (w 0x192427087bb1046 0x3f44834013847e 0x8f416482c700ae 0x4c41f423f8426) (w 0xb2e23f82ca8027 0xb2a172c66b1019 0x1394273845f01b2 0x4bc54f8289149e))))) (q (q (q (q (w 0x1c7420f42cb8026 0xdde2b3815f0c36 0xb92249c0c5001d 0x12c405982c905b6) (w 0x1bec26e82130986 0x36433588088f67 0x4c22f812f0f66 0x1dac27284e709c2)) (q (w 0x366165828b0c3a 0xb2416d866b0f69 0x1eec26184b10166 0x4c109812f01b2) (w 0x1dac37d84e109ba 0x2144165828b0c3a 0xb2437d870681b3 0x2a8c10982db144a))) (q (q (w 0x130c25880b3151a 0x138406c885b1072 0x4e009812f09ba 0x1e6071804900f1) (w 0x3a06cc1750ac1 0x4c32442cb87da 0x1ece08384b48027 0xda3dcc38f001d)) (q (w 0x18523e1c5dd0bbe 0x29d611689078a7e 0x293a009c013107d 0x1efc009878d1222) (w 0x289616d8a248027 0x1852009c013109d 0xcbc0c14a4f845e 0x2a3650c877c9503)))) (q (q (q (w 0xa243df40138026 0x4e4278013151f 0xfc23d9c7b3095d 0x19944284a9f885a) (w 0x1b62097c013025e 0x11f400946d98506 0x1df44d985149543 0x281c27080529367)) (q (w 0x8f2029c213050e 0x14c324486f90de 0x2a42029c45d1536 0x115c52680bd0286) (w 0x21cc36d86c7003e 0x1e0434c802f0d3a 0x1be416381e10592 0x233432382130ef6))) (q (q (w 0x1394029877d0ef6 0x24ec1738a9d09ce 0x1efc09780131542 0x7e47786ee8027) (w 0x212009c013107d 0x4c42940538076 0x4be22984608027 0x1f4a0a1c07908dd)) (q (w 0x10041ca40138026 0x153a22ec37903c3 0x1c1249dc53102b2 0xec46e47058662) (w 0x86412d8a3d08ae 0x281e049800e8077 0x902526c2eb0c61 0xe2c2304a91851a))))))) (q (q (q (q (q (q (w 0x13b4229867d1537 0x1ce634e88730e72 0x1c8254ac3b71529 0x14b41ed47218046) (w 0x2a8618a896e953b 0x1e92551ca3f13c2 0x13e401b4aa5890a 0x133c5514aa789fa)) (q (w 0x1ab42764a3f947e 0x2a8e289895e8d5b 0x1aaa3acc2830eb1 0x1bfc3c2468b8d16) (w 0x1dec38684a28d57 0xb1c2c186468dff 0x68a2c1c6fd0f1a 0x8f20ddc12b0376))) (q (q (w 0x1744bb870d914e 0x6ee0dd82c6914f 0x1292554c2090c09 0x249c31d4aab88a6) (w 0x2abe2e4855a955b 0x28a2558c4e91255 0x40c04b4a298c26 0x1ba637484629567)) (q (w 0x21da55ac2e7047a 0x96429780810106 0x2ade38c86a104b6 0x283a530c53714c1) (w 0x19e2507c2d703d6 0x1bdc3084ab988a6 0xc6418d802a9577 0x9c01285b6957b)))) (q (q (q (w 0x2b0603a824c957f 0x1dea561c42f0969 0x98c2b04ac58d42 0x1c9e393851684c7) (w 0x22aa563c5a90b2d 0x172448e4ac989fe 0x187447889729597 0x2b3e0d78598959b)) (q (w 0x18d2568ca0b0c8d 0x114c2314ad385ce 0x2b5e14588a695ab 0x2ad256cc6a10ed1) (w 0x1c0c17d4ab580ba 0x114c55a47038d02 0x93c1b08250956b 0x20e041825a86c3))) (q (q (w 0x192256dc03d0175 0x158256ec25b01fe 0x1e044b94adf82ee 0x17411e869915c3) (w 0xbc44534ae385e2 0xbbe1778788914f 0x25ca3c4c1b505ad 0x19f435a4ae591de)) (q (w 0x1086210854c95cf 0x243a574c5710ab5 0x7041ab490f8d1a 0x9620e0c2ed0476) (w 0xe1c441423b82b6 0x87422b83da85db 0x2bae47787069107 0x11da0bcc1ef02f1))))) (q (q (q (q (w 0x3e43244aed84ce 0x12bc21b859695df 0x2b8c307867895e3 0xe7e1cf83c095e7) (w 0x110a1e0c5b90b31 0x464050441b8836 0x2bd622485fe8887 0xe7a49fc07f127d)) (q (w 0x15c4491439f8022 0x14dc2ef8ace95ef 0x25264a4846495f3 0x158251fc66d147d) (w 0xabc0a84afb8a6e 0x186a57ec24d04a2 0x2766139821113b2 0x492069c0e701a5))) (q (q (w 0x19a431c4aff81da 0x2c0e07280d09603 0x1862582c1f50329 0x103c1ca4ad995b2) (w 0x2c2608b8516960f 0x2c2e108826d04b1 0x1a7a561cac30961 0x86c33f4b0d87fa)) (q (w 0x15c40bb4b0f9106 0xdf42ac85611623 0x3c11182251452 0x2c4e1148537044e) (w 0x21ca58ac2590fd9 0x191c4858aef03be 0x2c66114800e962f 0x82c3044b1b844e)))) (q (q (q (w 0xcd44f84b1d8cd6 0x195e32b8921163f 0x145c21e80df110d 0x156a590ca510a2a) (w 0x2c962b88b2382da 0x2c9e2d7831b0c79 0x18f431c830d124d 0x249c185863a861b)) (q (w 0x2ca618684cf12de 0x2972595c2251581 0x3cc015445988b2 0xc1c0154a5d8822) (w 0x6c42ce4307860a 0x2cbe0bc8268965b 0x18a20f0c86d03c1 0x1802598c5770546))) (q (q (w 0xdec5834b338416 0x2cd61bd8394960f 0xe6259bc0cf0969 0x46448c4b3986f6) (w 0x110259ec6491677 0x2bc03e47218e42 0x2be06782d680fb 0x24b259fc1c306ad)) (q (w 0xdfc1da492d8cd6 0x93c02387469683 0x2d161f684ae9687 0x6125a3c2e10c5d) (w 0x8c39e4b498282 0x2d2e2e286468e7b 0x18c212ec27904b9 0x16e43234b4d85ea)))))) (q (q (q (q (q (w 0x2d460bd8190969f 0xed25a9c5a90c71 0x7dc3514b5586fa 0x2bce1418af296af) (w 0xd7a5acc3fb0a39 0x16620e1c1c3038e 0xc24320435f8362 0x2d76099815096b7)) (q (w 0x93a5afc2e70c5d 0x13944954b61855a 0x174138823c96c7 0x2d9e50c862c96cb) (w 0x1d1c5a18009165d 0xa641344b698446 0x14525b5c223011e 0x24fc0c24b6d89c2))) (q (q (w 0x24fe35e86d3014a 0x2dbe16c80510499 0xda5b8c8f30c41 0x12c559495792ae) (w 0x2d562168b549567 0x2bea4e0c1e91381 0x14fc5964afb8bb6 0x5c629d8170965b)) (q (w 0x261a592c5d51649 0x15ac0c449878a5a 0x28ae21b8a2a8313 0x1a1a571c28315c5) (w 0xa4445346878522 0x2ad61098ab4914f 0x1362587c60d161d 0xda26ac4d5004e)))) (q (q (q (w 0xd144f741f183e2 0x27be08488b489b3 0x19425b9c1e50331 0x110a5bac50d0bc2) (w 0x19e2221c05d0506 0x136a393c1190e4e 0x12dc25780e7081a 0x9dc1204b778642)) (q (w 0x1f243ca87cb16f3 0x12c0684b7b8f9a 0x2dfe01284da96fb 0x12dc25780e701a1) (w 0x2b16562862c9703 0x1f225c1c40307e1 0x2d525c2c7cb0432 0x7241064b87890e))) (q (q (w 0x2e2e21289f29713 0x3a5c6c109009d 0xf542be40918122 0x2e462bc8608971f) (w 0x2b6a5c9c5d70ca1 0x2b6e25484a301fa 0x1b52587cb0f07b5 0xda5cac76b11de)) (q (w 0x2e660f98b978216 0xb5a5cdc1e50c05 0x4142584b9d818e 0x2e86070867c973f) (w 0x2df25d1c10b173d 0x8c40074b7d8206 0x10b41be83ee974b 0x57c2b48550974f))))) (q (q (q (q (w 0x2c9e59386389753 0x131c2648abd13c1 0x2eb60f581b29757 0x28b45d7c59b0a7e) (w 0x2ebc2cb4bb18b96 0x165c0f681b2975f 0x10f41e14bb38b3a 0x11c04b4bb58742)) (q (w 0x12bc0738b7c976f 0x10c45dcc4b71196 0x15744f7855a9777 0x122404b49ef84d2) (w 0x16bc2cc4bbd88ee 0x7640eb82528b5f 0x2f060798322977f 0x11ba5cacb950c35))) (q (q (w 0x9425e1c40f0822 0x2f1655e863b03ae 0x2f1e26284c10055 0x157a5e4c5a90b35) (w 0xea62b785d30752 0x115622a845710ed 0x34e16b810501a5 0x115e3df85671095)) (q (w 0x2f2e135824f1471 0x2cfa5e6c2d51759 0x242c2e34b3f838e 0x19a45944bcf8c8e) (w 0x92c4d782509653 0x2f4632a830c935f 0xaa5e9c30b1325 0xda17fc30105fe)))) (q (q (q (w 0x24d431c41ad835a 0x52c12543018c7a 0x18e42688abc97ab 0x24d64b689350c76) (w 0x1f7a5ebc167001d 0x1e5a5ecc29104fe 0x2f665ec879b04f2 0x12c425780c71111)) (q (w 0x57c5b587e69113 0xc4445f4bdb82aa 0x17f42f981da8623 0x2f760b78268917f) (w 0x166c2cb813f0365 0x2f86113800e97bf 0x11da28cc91b0a31 0x5d44ab491b93ea))) (q (q (w 0x244c05149578ab6 0x244e14980110c42 0x1d1c03d802502a1 0x904476870697c7) (w 0x60c23b4be585c2 0xa5c5ee4be782ea 0x17945104be98446 0x2fae0b9853b006e)) (q (w 0x8325f6c3ed1765 0x74e30385ff03a6 0x29a5f7c09308ed 0xe1c03240a78226) (w 0x10dc5cc40658cee 0x2e660f286048227 0x2f725f8c0930efd 0xec42b04bf3853a))))))))) (q (q (q (q (q (q (q (q (w 0x2a061988a8097eb 0xda5fbc1191091 0x2fe61d983390676 0x165a484c90917dd) (w 0x17445744bfb87da 0xdc1d6891a95d3 0x2fbc28789089237 0x15cc1d2886a9213)) (q (w 0x2d7c35582c897fb 0x248426c46ab85ce 0x3006133856097ff 0x60c00785391236) (w 0xd0c1a2864d17d6 0xd0c1a2818297d7 0x2fac5ff4c0397de 0x193c5ff4beb9806))) (q (q (w 0x295c3df4beb97d6 0x272627d89c894af 0x2e249ac6551269 0x22c23b40b9816a) (w 0x300e0a7825297ff 0x8f2602c613049d 0x236e237805111b6 0x2b0e56189df0969)) (q (w 0xc6618c85b50c75 0x301e0ae85bd0a9d 0x43c28b80ff0149 0xa2c2b2861e9813) (w 0x2e761838b9c9817 0x303601583e51459 0x2a5a607c507006d 0xab403d4c118422)))) (q (q (q (w 0x12ba609c24b04a2 0x14ec30a4c158a06 0x253e4a78648982f 0xf8460cc3d50729) (w 0x185260dcc15001a 0x14b44254c1d8462 0x18644274c1f909a 0x3086323878d1222)) (q (w 0x308e42685bb1095 0x308c3234c219842 0x1ec430d8769119a 0x2b02612c853109e) (w 0xd9c3024c278552 0x28e430d436986d2 0xc4414a824a9473 0x30ae296854e9853))) (q (q (w 0x18524a4c9490c31 0x24c209cc5610272 0x10c430249318426 0x30be07180d0985b) (w 0x19d2618c0130ff1 0x214a619c60509e2 0x19cc3024c358c92 0x9c0048762986f)) (q (w 0x341cc83210f66 0x7cc0f585988733 0x25ec4d48a4a8ec7 0x1efc425884d0fce) (w 0x15ec61dc8531873 0x213c4a788528af7 0x186a61ec4dd0ac6 0xcfc61e4c3f97b2))))) (q (q (q (q (w 0x5c42bd810b006e 0x44c01b833f0672 0x2cb41e484af0216 0x342b18321072e) (w 0xda0b8c3991836 0x9c60c43998682 0x340048ac301a2 0x14fc3b143c98062)) (q (w 0x1e321e4c3c90af7 0x84c3e9493f927e 0x31066108852987b 0x306c5d183c9006d) (w 0x214c4818c3e8793 0x31161188c169887 0x101c6194c478792 0x15e46124c33872a))) (q (q (w 0x2e3a612cc330ac6 0x310c6128b2b055a 0x342b18c47109e 0xcfc19481e503e6) (w 0x13745d180370672 0x190460d89df095e 0xf240b88ac305a2 0x203417887d282e3)) (q (w 0x158c2bb8c3a9657 0x8c419c8171182e 0x306c5d18037067e 0x2e8c01b857b0792) (w 0xa419141719836 0x2c3ae43c9804e 0x18522bdc3970736 0x30ba3aec00f06f6)))) (q (q (q (w 0xf542bd4b8f8092 0x15ee1908031096a 0xda60dc2950e75 0x305619087b3182a) (w 0x30524acc22312b1 0x2184434457b8af6 0x1fac136881090d3 0xb4c3ae486990d2)) (q (w 0x5c425a875d819e 0x3a2bdc57b0642 0xde460c4c15819e 0x100625783798802) (w 0xf4e1e9840708a1 0x100260cc2ad0499 0x188c33a4c258a0a 0x3102619c3d30c0a))) (q (q (w 0xd941268c310ae2 0xf4c30283690c46 0x277c25743698ac6 0x148430249df806a) (w 0xd46198c3b8a3e 0xd340f981e513be 0x3a619cba3184a 0x11742574c4380e2)) (q (w 0x214c610856f188f 0x15d46234c218ac6 0x2e8c19786911842 0x1f9a348cc33184a) (w 0x3a610c7d304e6 0x15846204c47808e 0x11b423883690c26 0x277c1e986050ce2)))))) (q (q (q (q (q (w 0xd40f981ef03ca 0x2e8c2b1869106a2 0xda66198c250af6 0x1a441a884f113bd) (w 0xda66128ba306d2 0xf4e0078047165d 0x1eaa348c223049d 0x188440888450302)) (q (w 0x1e343c889110d1a 0x9a413588530c92 0xd341a481ef08fe 0x12bc26e864f0a42) (w 0xf54311804d08ba 0x3941b280d116fa 0x1904561863905b2 0x15ec5d1856306d2))) (q (q (w 0xda633a8604809b 0x1340b8875d1585 0x148601a8346809b 0x1d7610982db0591) (w 0x277e23b848b1565 0x26c2355c2130d55 0x10bc59b49b18452 0x26a44bd4b37806e)) (q (w 0x7cc51b8bae9353 0x30ce0148bae984b 0x12bc51584371672 0xc843d98c25006e) (w 0x1f9c13f87a48643 0x30941ea81e09457 0xe5259cc04d03e6 0x2eca0f0c1e11866)))) (q (q (q (w 0x3440138025166a 0x2e8c3dc845d096a 0xc860b8804d0642 0xdc21b83d503c1) (w 0x2e8c20083210016 0xda0f0cb39009a 0x12d2190c4af07d6 0x44c200c59b05aa)) (q (w 0x2d1444f800e966b 0x2ce60f0804d02e2 0x1340f983790801 0x117459a437983c2) (w 0x2cdc02681710f72 0x2e8c0f08b3906f2 0xc1c128404d8af6 0x39c08280d082e3))) (q (q (w 0xde6316885083c3 0xe6a0f0c1e1096d 0x15ee026840d07aa 0x1362bd84690099) (w 0x11a62958561183d 0x9322bdc03506a1 0x13c00747b9852a 0x2ce60f98b98966b)) (q (w 0xda5ccc3110499 0x1b544064ba3984a 0xddc3e24c338ff2 0x20043f6885510b6) (w 0xb9c17087cc86ef 0x31264de800e9883 0x414007822f009d 0x88c60d4c4b8212))))) (q (q (q (q (w 0x313614c86909837 0x1942614c2231851 0xa5c3484c4f83e6 0x15ee019857a98a3) (w 0x314e07880f304a1 0x20ac418897b1051 0xdc0f985609053 0x315608585031126)) (q (w 0x1eba62bc4bf0055 0x20c43ed88150e4e 0xfb40f047db9092 0x1de458c41e18016) (w 0x9f454b48498c2a 0x316608480369633 0x286a0b8c22502e1 0x286e01b85090bc2))) (q (q (w 0xdc50a83eb0b35 0x184c29f8b3498b7 0x226619f889898bb 0x1e2619c822b0f11) (w 0x317e0f581e503b5 0x193644c864d0871 0x185244cc4f30871 0x9f41bb4c618446)) (q (w 0x318e42d87c50fda 0x11741ca840d095d 0x218443487c8881b 0x17541018c3690c3) (w 0x319e0838b8e98cb 0x3a5c2c9ed1709 0x29c4007406f80de 0x12bc63384b498d3)))) (q (q (q (w 0x32c634802a98cf 0x6b42cc4c698182 0x89c60b41ad8a7e 0x9340c7825098d7) (w 0x31be62087f898db 0x92a434c8690fa5 0x69c2cc4c71829e 0x178c51b4c738bc6)) (q (w 0x18522f1c4ab006e 0x191c429413d827a 0x167263ac8cd146f 0x1cea0f6c59703da) (w 0x8643f34c778582 0x1c36386861a98f3 0x1bf263dc2190fd5 0x2f8415e4c7d8de2))) (q (q (w 0xaf615e80b097c3 0xafe00d82bf0321 0x31fe11182970495 0x7fe0d381ff03b5) (w 0x3a578c3eb15e1 0x8a45f0404b8096 0x1f2c4b987f097c3 0x17aa3e5c6311882)) (q (w 0x1b2436a45eb82be 0x92c158807a8d93 0x1de46214c8184a2 0x185409a873a9907) (w 0x3216111829b0d22 0x3a0eac1d50499 0x172c6064c87965a 0x32260f68036981b))))))) (q (q (q (q (q (q (w 0x322e11282fd184d 0x1f9a646c2250c29 0x8cc30a4c8f8422 0x324e3d8861a9923) (w 0x2cda64ac20d0c09 0x1efa64bc50b067e 0x322264cc7e71356 0x1812578c7b315e2)) (q (w 0x1ed2644c429086e 0x219e433827904fa 0x326e42985631871 0x1862607c503181d) (w 0x15d41cd4c9d91e6 0x82417f81da8737 0x21b62e5886c993f 0xaf2650c8ef1865))) (q (q (w 0x25cc3e942bd803a 0xdc06684b69947 0x329e18881da994b 0x1fb43ec828f1821) (w 0x21543e2885b1026 0x32a6554802a9823 0x32ae16b81eb0369 0x32b625b8403060e)) (q (w 0x1ef44218a4b0fc9 0x2dfe0148b7e995f 0x3a658c3e7006d 0x1b740fe4cb387ce) (w 0x171435141fd8d46 0x32de17b8630996b 0x32e61f585cd0b2d 0x315a65dcb5508ed)))) (q (q (q (w 0x173c5674c578976 0x33c656889e959f 0x2f1c2374cad844a 0x2be11980ae997b) (w 0x57c52582111149 0x32fe2eb8604914b 0x21f2660c5091725 0x2cdc44f487d9966)) (q (w 0x32ce5e384b0966f 0x2e9616b80af1749 0x1e5207cc0f90149 0x3e2661c2890526) (w 0x6741e040f981fe 0x1bf43c682c70c8e 0x1bf603b8cbc8783 0xb9c5af85a10781))) (q (q (w 0xf063b588ef1222 0x11da5afc0e7096d 0x2240074cbd879e 0x3316038846e8113) (w 0x1ff63fd85bb0ff9 0x331e14782910f25 0x25ea052c07f0149 0x1864664c769119a)) (q (w 0x213442585631997 0x5641d18550999b 0x72c5ae4005800a 0x153c0ae838882b3) (w 0x228c3b588d31276 0x1c4c00243a38ee2 0xe8c2e286a70712 0x139c53c863105ee))))) (q (q (q (q (w 0x120441f8a0d09ca 0x23bc4698289076e 0x18643b888a30ed6 0xc9c3f343a3904e) (w 0xf0454b880d0ff2 0x14ac488828915c2 0xe8c2b186190c1a 0xe8e42885630fa6)) (q (w 0x2f6c3d2829314d5 0x234c49d854f02ba 0xf063b888a30ed6 0x169c00283fd1511) (w 0x1a9c43987530e26 0x71c1e085c5005e 0x1394273862d0c62 0xedc2b18481107e))) (q (q (w 0x1dac47788270afe 0x2e82002c7711146 0x118c43981c707fa 0x139c316863108c2) (w 0x2d2c240883f09ca 0x234c47780050c16 0x21441d188270ed6 0x158c30c8769119a)) (q (w 0x12f43348b52800b 0xf0644888888747 0x2b3c16b8105006d 0x3c29f82311972) (w 0x6ac1858885015e 0x2fba1e0c5a90782 0x1de429e800f079e 0x17ac3f382230c2a)))) (q (q (q (w 0x1fe4009895b101a 0x1c6400283a30782 0x212c3df86190ed2 0x1374666857d0ac6) (w 0x1dac4778b4c800b 0xf9425d84128747 0x221400747138b56 0x1cce29e87328ea7)) (q (w 0x1902535ca111951 0x112c2094a89957a 0x158c4a74a9787ca 0x3a002c00515c3) (w 0x11ec2be406b80d6 0x31a46174005800a 0x12c45a28cc508de 0xe4c26084129743))) (q (q (w 0xe4e2d583e50896 0x22221eac3d50df9 0xcac01b4bdb978e 0x213a654c329185f) (w 0x53c0ed4005800a 0x333e18282070356 0xaa389c44d0e25 0x321a5cec225173a)) (q (w 0x2e740578c8787ca 0xc1c078825299a3 0x2b3c6524cd38056 0x2b3e29e83ed1972) (w 0x33565ce83e50b39 0x2e9606380f31749 0x2e361198b8d006d 0x31c25b83eb001e)))))) (q (q (q (q (q (w 0x3c40154cd781e2 0x12dc47e8b8d07ca 0x6c40d7800f019e 0x18c416c888919a2) (w 0x214426e8acf199e 0x33660a4800e99a3 0x203416c8c9f015e 0x327e0d589730c62)) (q (w 0x315c4444cdb959e 0x23bc428871319b6 0xa464f47138ed6 0x2cb61f28b2c993f) (w 0x2e940578c8709b5 0x136c1f284b6974b 0x6bc0078cd7019e 0x327c4448ba50362))) (q (q (w 0x1f4c389863105b2 0x18643b588ef19a2 0x1374567804d0ac6 0x327a389c851000a) (w 0x1f4c30c876b11de 0x21443898bdb199e 0x13740028563159e 0x2e9607585288e27)) (q (w 0x2144643c5a10c59 0x327e30c876b11de 0x942389c5630e26 0x2012668c2290092) (w 0x24da66bc7f30daa 0x203a66dc673023a 0x30da66ec7fb0daa 0x149608e8525142a)))) (q (q (q (w 0x12c40248c510691 0x7fc1904cdf829e 0x53c014831119b6 0x5240d481da99b7) (w 0x3c5a78a708293 0x69c65383688353 0xfac50a832108a2 0x6a425884af0196)) (q (w 0x81c0148579029e 0xda65bf8b45000a 0xfb41c189971459 0x149449b49978a7a) (w 0x329e4ce8c330ce6 0x2d1466d8cdf0351 0x23343b08207194e 0x18643b5876911de))) (q (q (w 0x1d820d4c7f90ac6 0xda63fc885106d2 0x7fc63f82a716a1 0x53c4ce8c330292) (w 0xda43b0847f0036 0x1dac3b488ef119a 0x21443fc81a90c32 0x142bc8563040e)) (q (w 0x24da0a4c71309ba 0x173c0d641a98ce6 0xda600781ff806e 0x2d46113814b1825) (w 0x2fb6006853d17d9 0x31b20c7c18f0499 0x329e11484b70092 0x63e078818f18a5))))) (q (q (q (q (w 0x336e29f8cb903fd 0x52c12980f116a1 0xaa5a8cbed001e 0x8a465383e5031e) (w 0xa9c31882d916a2 0x1dac47788511866 0x2d4600285630c32 0x3040628cdb001d)) (q (w 0x30625783e50056 0x2fb426e8b510962 0x23bc3b087130292 0x21442b186190ed6) (w 0x32ca3b0c7130ff2 0x2fb43b08bc70182 0x30638984dd0292 0x21440a4c8710c31))) (q (q (w 0x1d8622e846e8e27 0x3062b18c9f0181 0x21325a8c5630c31 0x30464fc84b1996) (w 0x32d432340c18ac6 0x13942738a4d0d2e 0x32d62d68cce994f 0x213c57080c1109d)) (q (w 0x2e841038c3a8183 0x11bc03b8a110056 0x19a45334ccb8972 0xc2c5c74ccf897a) (w 0xf942f8885f18d2 0x19045a2863908de 0x13426184b1095e 0x2adc01d430b8b52)))) (q (q (q (w 0x9ac10c825908aa 0x8a463f824b0fce 0x131c38c8abd029e 0xa141ab403b9122) (w 0x1f4c53f85f185b6 0x3c37081fb0076 0x16e42e28a71005e 0x139c27285a902fa)) (q (w 0xee44881b7107e 0x228c26489970c8e 0x1a343b488cd0ee2 0xf043fc86190eea) (w 0x1d74172417d89ba 0x84c25880b3150e 0x12bc1f28a890fa6 0x13741e087f90b52))) (q (q (w 0x16e45fd803a85cb 0x5f429586470b52 0xf043fc8ccf05ca 0x1dac37d884b09ba) (w 0x1dd43468769119a 0x142b188270c32 0x137418585a9009a 0x213c570884f0182)) (q (w 0x3242002c84f199a 0x53c0c8403b933e 0x25043b540c1854e 0x1ea0becc0b00ba) (w 0x2b0c23742e58012 0x18e449389dd01ca 0xc2e261896d16a6 0x249a1e0c2130d41)))))))) (q (q (q (q (q (q (q (w 0xb5a2fac5f5174a 0x19a44c746e18462 0x4d40998cd490bf 0x27cc2cd494182a2) (w 0x10403149978c0a 0x16002885293bb 0x1e643cd86d50f59 0x3a4075824c93e7)) (q (w 0x29fe139897c81d7 0x2c9a398c73117b5 0x1a945ce4a879756 0xa143ea46a5818e) (w 0x6ac0574ac3901e 0x2e9659b800e95c3 0xbba34ac6950e21 0x1c2c4bd42ef8c1e))) (q (q (w 0x2eae633846e8e17 0x1d4e0d58ae10ea5 0x172c27a865f0ca1 0x32f25edc00515c3) (w 0x2fee282800f0116 0x2f363278bcd096d 0x136c225833f1929 0x8946298b7f0b96)) (q (w 0x14fc29e8bfa98d3 0x25046298b7f181a 0x2f6c2bc8b7f044a 0x1a40074bfb800a) (w 0x14fc0a88251192b 0x2fb460683230c26 0x5446294ccd96fe 0x942667c6130a7e)))) (q (q (q (w 0x333c2cc8b5d17c2 0x3c407987670532 0x2dfc5f685cb199a 0x15e45ed800517f6) (w 0x2fee5e6859a97c3 0x303426d853f07ca 0x33365bf80050b96 0x9c669833d0581)) (q (w 0x144a08c69199a 0x2ec24a0c57916fe 0x31a626d8bb187ca 0xb02666cb7f000a) (w 0x2d741298cd389b2 0x3cc6678cb90b32 0x2f844a08ccd01e2 0x2dfc00285cb0af2))) (q (q (w 0x325460c494197b6 0x3336045800e97c3 0xd045e68cc1006d 0x14fc1f2859b035e) (w 0x2dfc2e58c0d09b6 0x2f34079818e979b 0x30cc428418f844a 0x18643b588ef031e)) (q (w 0x142b189410afa 0x33041cc418f97b6 0x19545434941867e 0x2f365bf8c68950f) (w 0x16645d6833719b5 0x3cc0768937199e 0x2dfc330832d179a 0x1454385cb031e))))) (q (q (q (q (w 0x29c43a9418f97b6 0x2a5c0158753860e 0x13400285cb0afa 0xf942004bcd831e) (w 0x2f32634c5cb0056 0x63c0028c69196a 0x6c459b82ca979b 0x2e7419f83410802)) (q (w 0x172c5e68027004a 0xdda200c18f000a 0x318a1bbc8ef1866 0x1a439d82991866) (w 0x23bc309853d001e 0x1454386190ed6 0x142c25840698ac6 0xfb40078cd1006e))) (q (q (w 0x31cc0e681cb166f 0x1a465c85990b2e 0x2a5c0158a710802 0x172c026818f0afa) (w 0x32546024069800a 0x2cda54bc2ad0a7a 0x16642cb8c73039a 0x29c40a78a971972)) (q (w 0x319c60c4a978b96 0xac191861307ca 0x2a1c0348a97181a 0x1a6200818f000a) (w 0xdda54bc50b173d 0x2a5c01b83431462 0x1dac200818f10fe 0x142b18a870c32)))) (q (q (q (w 0xddc2bc849c86ef 0x12c2034cbdb00d2 0xdde00780c50a0a 0x2fb40c780050a7e) (w 0x2a5e2008069004a 0x186c59bcca10ed5 0x31345e58c63179b 0x158c0398377044e)) (q (w 0x10045f6818f150e 0x172c54b859916ba 0x2f2e0348025000a 0x1d1a606c0251759) (w 0x3034004822719a6 0x1a40128b5d1796 0x2a5c2cc8cb90802 0x2d8254bc0050b96))) (q (q (w 0x1cc1bb82270296 0x15e424e802517da 0x142008069152e 0x2c7a034c18f17b6) (w 0x1a40c7c6611982 0x2ec40154069800a 0x1006282865086ef 0x100254bccd7103d)) (q (w 0x172c0348b5d8be6 0xf3c50d4069800a 0x1d5c16083450686 0x1432781e1001e) (w 0x178a1e7c57d092a 0x29c41e745e38a16 0xf3e2fd80050b96 0x319c28583ed06d1)))))) (q (q (q (q (q (w 0x11bc43f8cc51742 0x2e861c985cb1437 0xf3c3288cc10bc5 0xe4c2e587531742) (w 0x14034857d009a 0x178e1ea802a879f 0xcdc554844713d1 0xe4c2f183cf0cc2)) (q (w 0x1a400285cb0afa 0x64412287768727 0x1d4038801b001e 0x8a41658a28848b) (w 0x69c0bd824504a2 0x53c5388c7f03b6 0x1fb44c2880082f7 0x314403f8bd911e6))) (q (q (w 0x12b4038804f16c2 0x222c2cd800f0c26 0x5ec16c81cd110a 0x29c43b48719150e) (w 0x81c0a78cb50b96 0x172c0158cb51436 0x13046348baa82f7 0x140bd802907ca)) (q (w 0x1bf20bdc579009a 0x1d409241db804a 0xc3c665893704a6 0x76c0148cb5029e) (w 0x31a41bb4245854e 0x198419b8245178e 0xe4c30c81db02f6 0x1a42e58563009a)))) (q (q (q (w 0x345d6404d800a 0x2c1c22e83950b3e 0x13140ed83d50d4a 0x13450885ad0b56) (w 0x13600285cb00d2 0x6ac2cd83eb1159 0xc82034c0050b96 0x69c44d817b973e)) (q (w 0x172c5388153117e 0x2b845bf8069063e 0x317c01b41db800a 0x76c66086510a16) (w 0x172c5388153063e 0x26220a9c00500d2 0x19442858ba30956 0x1a40a986551982))) (q (q (w 0x22b20a9c0050b96 0x31c327800511f6 0x2fea0edc0050056 0x172c0ed83e5165a) (w 0x76e0028941000a 0x76a122c5091159 0x16620edc04d02a6 0x214209ec53f027a)) (q (w 0x324c3b588ef0f96 0x76e2b1804d03b6 0x54c0ed88911311 0x120a9c04d000a) (w 0x63c0a941db865a 0x274c0574153800a 0x8cc30a831f819e 0x2b3c5d28325001e))))) (q (q (q (q (w 0xcfc1a0864f19b6 0x13400289410cbe 0xc8432a89408643 0xc86002832d000a) (w 0x21845c2825b0fcd 0x1fc0848c5b0686 0xac30980f1009e 0x2eb41f284ad0b32)) (q (w 0x4f40f0800f175e 0x1da438c85cb16fe 0x2df446543938c32 0xd41da84b1018a) (w 0xe4c5a2817b001e 0x15e419086550cbe 0x193c2b1804d02a6 0xed4465417b800a))) (q (q (w 0x5ec66d80330212 0x19543278393168a 0x15e4002865f0642 0x1362b1804d02a6) (w 0x5ee29e83ed15e1 0x19421c9cca110a1 0x142e5804d09ea 0xf562e58650879f)) (q (w 0x11440d3802706ed 0xdc1008605132e 0xf3c1ea85090a16 0x13419081530af2) (w 0x2c7a026c0050b96 0xdda0d3c6611202 0x11421bbc0270052 0x69c1e7c3d50a12)))) (q (q (q (w 0x1984105860506ee 0x54c2bc8321009a 0xda2026c0050b96 0x325c0bd887f0a16) (w 0x140348bc71112 0x2e3c2374069809a 0x5ee59b861882a7 0x1a6428856300d2)) (q (w 0x1a20d3c0050caa 0x1a602681a70616 0x29ac1e78447163d 0xddc2e584b9098a) (w 0x27a20d3c0050cc2 0xcdc02681a710fe 0x1a40ed800500d2 0x1a61c9876a809b))) (q (q (w 0x142e58b5d0099 0x69e620862e809b 0x32ea0edc1210a51 0x1d743ec4321997a) (w 0x2d421b4c8131002 0xdde002865500d2 0x3e607c801103f5 0x1efc40685eb0fcd)) (q (w 0x41419084b6879f 0xdc255c5050212 0x12b62008cc10bb2 0x142e4068b470ff1) (w 0xdde00283770959 0x11fc0678cd9057d 0x554190891b096e 0x84412d8b0b00fe))))))) (q (q (q (q (q (q (w 0x1440987ed0fb2 0x1a96651880c8bc7 0x1da447787190bc6 0x158c430861b0ed6) (w 0x11ac0b845e38afa 0xcf419f85e3029e 0x2f1c2be80050682 0x1432a83770982)) (q (w 0x2b943e945e38bfa 0x21443a9c80d0dfb 0x118410d806490c3 0x962032c6a111ba) (w 0x1943078a6302c2 0x168c34b869b0d62 0x9e4441862d038e 0x20343f38631169a))) (q (q (w 0x212c40d8851104e 0x1c6447788d3067a 0x1da44308237109a 0x307c2f18b510ed6) (w 0x1432a8377009a 0x4d409d819080cb 0x25c43e80ad0156 0xb4c19080370c2a)) (q (w 0xd0425884af067e 0xc86002889f067a 0x95e2a882570d41 0x17f42be80650641) (w 0x21843b5406586ee 0x19542b18c930643 0x178e0328579000a 0xcf41a080971979)))) (q (q (q (w 0xcf424a82c10eae 0x2dfc65644958af2 0xe9c5de8009113e 0xcf41a0833f006e) (w 0x13403285e3092a 0x1432a865f06ee 0xdda026c0050a0a 0x235c3284065848a)) (q (w 0x1341bb83411982 0x1360028065000a 0x12b2032c21907b5 0x16002804d0cc2) (w 0x2d1c16385a10c6d 0x13617088ef0df6 0x213a122ca111971 0x19541ea4005800a))) (q (q (w 0xf561f5873086ef 0xfac1228b5f10fd 0x54e0a984b0848b 0x12c42378105171d) (w 0x178e20184b6892b 0x2e62191c0e50645 0x52c12945fd854e 0x2eec01b4637854e)) (q (w 0x12ae0f984ab116a 0x2032398c4351775 0x1f4a3abc7d3050a 0xa443ca4861850a) (w 0x148601985209107 0x1ea642181190f51 0x12b2421c44d0621 0x214a256c0050cb2))))) (q (q (q (q (w 0x8643fc48899846 0x235e2418004917f 0x23ce3fc8a410fa5 0x298a47dcca71401) (w 0x1ca43a684631276 0x293434b88fb0f1a 0x1442d1862d0b4a 0x18b431882d9049a)) (q (w 0x4c14f822311c6 0x1efc41f88891872 0x209c429884d0ff2 0x235c25685770ac6) (w 0x213246bc851000a 0x23ee46688e392f6 0x12b44298c330ef6 0x12b642588d710a2))) (q (q (w 0x12b6256847d0009 0x1854597853d188d 0x235e3bc8223190a 0x30240fe81df0c8d) (w 0x1e340df8187176a 0x1a2438b86bf0e8a 0x1bd437888ef0df6 0x9ec20f86ef0de6)) (q (w 0x235c3f3821902be 0xd4c1558a5f0022 0x297a0fec7bf0ff2 0x30cc3c2868d1522) (w 0x142b181fd101a 0x20fc00987bf0ff2 0x15dc2ba881b0ff2 0x120c00284ad1272)))) (q (q (q (w 0x24e44298851000a 0x7f64258005095a 0x2cba256cc470e75 0x14f429f86f5940e) (w 0x2d544ef48d78c26 0xc02480c4b1095e 0x246e33283191122 0x24ee618800503fa)) (q (w 0x217c25e85f50c71 0x7f400286651276 0x1a2e34584608beb 0x17d600285770be9) (w 0x209c41f86d90f49 0x217e40687f90fa6 0x194a49dc093165d 0x17d40fe80050956))) (q (q (w 0x12ae2b487be83fb 0x18a22fac4090c11 0x10442fa498983fa 0x274e15a8c308beb) (w 0x2de24c4c9890556 0x7c2f549e98d1a 0xa6c1518c30803f 0x203400f87e69437)) (q (w 0x7e42887bf1866 0x286c00f82af10bd 0x7e314848b0ff2 0x1e9c66e8aeb0481) (w 0x1fec42a8841101e 0x9ac245801f1437 0x7e0fe89890c52 0x217a4c4c92515e5)))))) (q (q (q (q (q (w 0xae442f4a6b8916 0xd3215cc7f90026 0xed446181ef0066 0x1ec0058bef0126) (w 0x230e111824d01e2 0x183c450c8a10499 0x10fc443420f841e 0x191c16e82df03be)) (q (w 0xd744eb851d1412 0x1c243a1878d0302 0x27a43c241818232 0x20343f387a50e13) (w 0x122c46188511866 0x2dfc5e08625090e 0x19c442f801f0ce2 0x20fc3fc848b003e))) (q (q (w 0x124071807a803f 0x230e0fe88c681c7 0x230c4e981fd1189 0x32140a783229187) (w 0x18540718c05049a 0x121c48082230962 0x7e461801f0916 0x7e00f88c314d5)) (q (w 0x9043cb85eb0f25 0x1e043c286f10d1a 0xac43fc880d0daa 0xae4135829b055e) (w 0x906428801f1186 0xae6135848b1435 0x7c15c8241107d 0x32ec25b401f9186)))) (q (q (q (w 0x121c01b81050212 0x196466088b30bb2 0x1fe200fc01f0483 0x120c00f42b9987a) (w 0x3d40808126803f 0x230e0f985e88647 0x2316304842b08a1 0x2244493863b03a2)) (q (w 0x299c4e9c4c70992 0x7c33281fd090e 0x12f44f5898e93d3 0x7e00f866513d2) (w 0x1e724c7cb8708ed 0x206440287cf0db2 0x27a645584d88db3 0x27ae2de81631855))) (q (q (w 0x297250dc1110a2d 0xa544ac4a5d83b2 0x28be29f8a2e92b3 0x2d124c8c53b1321) (w 0x81406041e183c2 0x1a4e0ba86928183 0x301a533c5051771 0x14e462a4a878a5a)) (q (w 0x916284824495d7 0xe7a507c225141d 0xa45e2439f8ad2 0x244e2b5891295e3) (w 0x32aa09cc53b0271 0xa044524b1f844a 0x8be117893a8503 0x1932452c4bd13a5))))) (q (q (q (q (w 0x33c5c6464d8682 0x8fe211823e9277 0x167c3b18405174d 0x224c2b0803703d6) (w 0xc644b7830093a7 0x143c4e94b2d8cd2 0x100429b89210ca2 0x114c25449d38bb6)) (q (w 0x2d4629e8c5c968f 0x8ba575c3b115d5 0xf9c326422f8012 0x16fe2e085be8c9b) (w 0x24a202fc05f08c5 0x102c30049298896 0x1d643d2440b8c0e 0x4644574759901a))) (q (q (w 0xf6c4ce820e915f 0x6d2107c8d311de 0x24ec45883f1001a 0x2dfc26d82d701e2) (w 0x12c425b8403064a 0x2ab2458c031019a 0xc3426384c9111e 0xfb4652493b8cca)) (q (w 0x293e4cf8a4e933b 0x145a4cac22b1329 0x1a541c64aad822a 0x22941864015802a) (w 0xac0638b1e8d2b 0xf9418348a5860e 0x205408c87ae963f 0xc7c58f84b696bb)))) (q (q (q (w 0x92416b431f819e 0x2d7e32c8242963f 0x23e25b0c0c709b5 0x18c247cc6710aee) (w 0x224c134486f90de 0x33c049833b11fa 0xa8c3bb853f001e 0x2542049c22b13aa)) (q (w 0x26e43244951811e 0x2e1e136897c96fb 0x26524c3c9a9130d 0x265623a837f17ae) (w 0x12c2052c0a508ed 0x1fca4d4c4b71706 0x9dc3f046d98db2 0x2b8a3f0c8070f3e))) (q (q (w 0x199459847f38422 0x1ca457987d295c7 0x21443d28ca30f02 0x122c579c827101a) (w 0xce46074b3195c6 0xb644b488509707 0x1ec21c824d0b72 0x229401383e1088a)) (q (w 0x2cc45a1814f0296 0x2e0c23b8095006e 0x2754049899f132a 0x122c15183390456) (w 0x199434a409395c6 0x1e943f987d28547 0x26244b946958fce 0x241e11889068fe7)))))))))) (q (q (q (q (q (w 0xa8c42886951019 0x24c41385770916 0x224c5b980368d2b 0x33c18f88fd0a0e) (w 0xc7c0074989801e 0x8943bb87790c2a 0x1de43bb8988863f 0x262600d82250c2a)) (q (w 0x216408c82770e15 0x211c3d688130fda 0x277c25b470b90aa 0x265426e8b7c932b) (w 0x1ec12682d90e16 0x1504013838106fe 0x1d1c0a7814b114a 0x122c30a89890076))) (q (q (w 0x24c34a8225055e 0x121c42985770546 0x24e2b48a4a804f 0xa8e245893b15e5) (w 0x32140ac80e3163d 0x894245829b16d2 0x206459e879c8d2b 0x1e4e59e87928e17)) (q (w 0x2ea430783b908c1 0x1bc43a6874504b2 0x57c3c6878f0e52 0x1d943c987e70c92) (w 0x2cf43d343b9907e 0x203438583b91082 0x1e4448780ae8773 0x3c08c8649035e)))) (q (q (q (w 0x201c3cf87e1006e 0x141c42983b9104a 0x1ddc18f84dd0a06 0x89430a852b120e) (w 0x122c01382a30d2a 0x1e9c0498796863f 0x1e4c28b81190f52 0x1ef42b48cae8127)) (q (w 0x2652049c0931082 0x8321bfc38106fe 0x79e30485ff03ce 0x189431384110812) (w 0x4d409f8747173a 0x24045bf837f0a82 0x1a5411286151276 0x24c40d437f8076))) (q (q (w 0x1e3c3a68745101a 0xdfc26e86490f1a 0x122c01382a30d2a 0x23b2013c853063e) (w 0x7ac16b409385b2 0x9e24380268547 0xe4c3c5431f94d6 0x9c00f84dd186a)) (q (w 0x662013c31f1236 0x9a0b5c20102d6 0xb2c25b4199864e 0xda165c4db018e) (w 0x33c195832911fa 0x140c1948036863f 0x9c44d6437f8a0e 0x15064ad80268773))))) (w 0x3a165c2cb1201 0x241c16585ab159e 0x664013837f063e 0x165c4870a82)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,136355080093915),(3,220456510832658),(9,1144037462735388731),(10,2804229396314603192329),(15,9187514498682141180090),(17,224855228514332),(19,76775977060028734246650048),(23,222656339492894),(29,128658297020563),(37,106663500800151),(38,1032513932521261816584878907442),(41,1252017190694215701),(47,1531270608053510173),(50,1878054926186668087),(52,207274854842554),(53,959373384130699413),(55,959373384130732181),(60,98966449619093),(62,954864837908988053),(65,11437233557518980210713),(68,873798943896707223),(72,106663500832919),(73,27985944701),(82,84632998619136283962974216),(83,84627943612281336904228872),(87,986391685037899923),(92,27505866598602031528951835),(96,7121258459103539544200),(100,873801142920011931),(105,66801195160903945496641682),(108,8781690634857772146863),(113,116558635663509),(117,828761849185181853),(124,50516343149746498064749630663216586777),(125,1270064574820999191),(137,1958111),(141,23576414872910430543773720),(143,77378373745326615895974041),(151,186923084324932),(156,130857387475107),(158,130857723322531),(161,8117526766917053014168),(162,1801489334609272867),(164,68727597793384),(169,67103500542409780936261790),(172,11476992165),(181,8560118013149727498376),(184,918837140468826260),(188,126455112851618),(189,864793391426117736),(190,36573806455467821767237657),(192,1039908019973489344202100113433),(193,127006949097630),(196,89464975092337560468619289),(199,17114554561),(204,628948804075755390948557152439),(211,14020390286112150356027),(212,8301904131263621832864),(214,8781713157804248031390),(221,777516413555760094553181634597),(223,14020939695025690132525),(224,96725429056284504722128941),(225,11806407135271382786080),(233,77380034150464828573335720),(234,6789217068525815111828),(237,77379554490089513994952861),(240,1058467972921188538),(243,77379960363488533735112872),(246,1062978719843958959),(248,131405465313438),(252,13020618931),(254,1049465171914481850),(255,1062978718501462174),(263,126037305911864475186274386),(272,777511577262185825677240156188),(279,1035929081647267987),(282,17114833145),(285,11437233557518980341801),(287,427445830382119131187872100886601441648668),(288,1148554809613992155),(289,140754199945385),(290,1148547112764137679),(299,8377521562812139998024433421180951),(302,11437526296992653033494),(305,8781690634857772146867),(314,819738699427684393),(320,314469112581547954985826164777),(337,846779546229661850),(338,1153058409375260825),(348,12483723315),(350,41210124826677110246065858751696650388),(351,41210124826677110246101892497390469272),(357,628948804260249856032665927867),(370,954852741670437013),(374,210472778962622732014591377426),(375,93090424430653484034334749),(383,112163139592379),(384,140754468700341),(387,112162871140533),(389,140754468692181),(390,140754468700347),(392,112163139592373),(396,140754468380845),(400,207274854842548),(401,554663635604325655115828756628),(402,76170591772478738653487284),(420,139650863153334),(421,9445872488058130366619),(431,8781713157805590405283),(432,869294245831540884),(436,94909974863554934945579034),(443,140204713009374),(444,25503432812),(447,122610244919483),(452,6896229738623997239905925789351954),(457,229265087398074),(460,140201558499502),(461,1121524414548639941),(463,99135717566478937183559705),(465,207266330976285),(468,127007486189734),(476,93090424304546096995401753),(480,1860040527677186101),(484,1135019818925662394),(485,122059818082454),(487,11437846116895210397755),(489,569511057762752311693304676501),(490,589330491430671611160809824443),(493,229254751731762),(512,140754603065563),(517,77380034150473625606095024),(518,999919527222878402),(525,14094825751614325399628),(527,1396148323836420134),(528,108202919607636519910367311),(533,1153051262549876912),(545,84628386424216047893815318),(554,31132976175410885589000222),(555,126455112474729),(556,218259165700130),(558,13624737989),(564,1071985367463542883),(585,986394981894955163),(586,8191345281055881461946),(597,92366024007753),(598,58639691468378040452792471),(617,1153060608600088769),(618,1135030266232520916),(620,17114448055),(645,1711473424000327788),(652,4685968444013859700768),(653,14094897809208430420000),(656,113812339900598),(658,71335294340409189943607457),(672,76776124719553015713587412),(701,139651869786294),(705,126941897023481972852744242),(727,9335124487216131555484),(728,2761035),(735,114852638899395477320933406),(739,4095654622004349616158),(753,999920628009640090),(757,11437445232199628939305),(760,11806461178467112624176),(762,1153049062788407472),(766,7527140876319328641172),(776,237501088940082),(794,563016481123041336),(795,7121289988698977624212),(806,636378257294296660728056668347),(809,1148557009912447198),(811,140204712976577),(827,213859441066002),(828,1531270608053510169),(829,216058464321554),(830,216059135492124),(831,218257487577106),(832,220457182003228),(833,224855362748446),(834,27985420396),(835,4464580493531580735513),(836,3481897),(837,441399498229973042),(838,3547457),(839,27717001310),(840,828762948898160788),(841,8523382150988729401494),(843,213310356422684),(844,3449141),(845,217708402933788),(846,220457316237342),(847,490950638600290332),(848,227055728476210),(849,213860246470686),(850,208920095654013),(851,217708537167902),(852,231453774987314),(853,563009331009069082),(854,3542202753600092225566),(855,3219733),(856,3252501),(859,3252503),(860,2547993),(862,3449113),(863,3514649),(864,3186971),(865,3219739),(868,572025878461554747),(869,22971951954095916701679640),(870,3219749),(871,3186983),(873,3449129),(874,208915598417979),(875,3219755),(876,554657590975218587414949437512),(880,846779545692692634),(882,3416373),(883,28253823032),(884,169880251416596),(885,3547445),(886,139104932913336),(888,3449143),(890,69520392793304725548499106),(891,3547447),(892,3383611),(893,3416379),(894,229260255010881),(895,1715923141182242890),(897,22971952030670855738851356),(898,13826007223),(900,115154796441196758221381657),(902,36573843236356631646584852),(903,3252549),(905,138546586157160),(907,3481929),(908,3383607),(910,3088695),(912,2988723862498156314652),(913,3416411),(915,29319919496391667548069913),(916,3449173),(918,1535781355110703154),(920,9408915959963302092986),(921,1058466322244468931),(924,56494137167415175174682425662042783772),(925,6789217068525479542932),(926,192969391308828),(930,3514721),(931,64079857656643871470452882),(932,3383655),(935,1144036913785028782),(937,229261060767869),(939,105565196853305),(940,93094372344644627551658034),(941,923343489412317364),(942,1414166021082095642),(943,4686017983609559326745),(944,990909029634605204),(945,129758144512175),(946,819747501359243321),(947,6936804533563573993620),(950,544988887534542873),(951,1071984270166769859),(955,15772180658),(956,15772065955),(958,208915598368821),(959,15504007314),(963,3137877),(964,70729097265501268687995034),(984,864790095776915513),(985,120960977551519),(988,7121289989799294681236),(993,131407411994782),(997,1711473424000778365),(1005,5152286700545276938076911628435538),(1017,562996687028002841),(1022,8634112156673470488634),(1044,14094456515277746765908),(1057,1013424828077023413),(1060,129207784456373),(1071,8265096213708481659032),(1072,98964167204921),(1073,864791196093849657),(1074,58035376137026914900451385),(1075,864791195288543289),(1076,1116998272919437369),(1077,8560329690579088072873),(1078,1148547663123751107),(1079,4611956265194912890900),(1080,25301065836),(1081,215509513912350),(1082,31132717844412317951049746),(1083,31132717844420014532444178),(1084,8338914723447854104771),(1085,1711436585125814325),(1086,9408830389920308936850),(1087,1148547112361484495),(1088,4464580470988974997542),(1089,6641512480203614920756),(1090,1062978719374139562),(1091,2878034374362090684444),(1092,139653682085999),(1093,8781708649255677542556),(1094,15168192699),(1095,139101912670395),(1096,139103053766828),(1097,13825794206),(1098,229253879316500),(1099,15772475570),(1100,71939388288306286689861830),(1101,140202699612334),(1102,11437445227251558137897),(1103,999920078253678739),(1104,102765631471777043825991762),(1105,3481959),(1107,37783396357864705432633369),(1108,140204713033950),(1109,140204712902863),(1110,17114448059),(1111,1715924790650871833),(1112,343041848743425162644070104493265276780703),(1113,140204444598494),(1114,16040648862),(1115,129208120066218),(1116,16040911006),(1117,1071985917487964323),(1118,8781695141206715580574),(1119,12482699315),(1120,1153060608667033781),(1121,1144045712696983758),(1122,77379960363497330633670832),(1123,136904768495797),(1124,1153058409375342775),(1125,140202431004822),(1126,3383679),(1127,3137913),(1128,25301082222),(1129,3416405),(1130,139101912703165),(1131,8671005667364703756456),(1132,27918278712),(1133,544757999817130445397331189810),(1134,544982289659396116),(1135,1013431976647631002),(1136,11584848044704527695914),(1137,210022425419879),(1138,9445602263833815359648),(1139,27649843256),(1140,120409812099222),(1141,210015244525659),(1143,3416445),(1144,3121529),(1145,1878103311275278418),(1146,16980287681),(1147,127008492773526),(1148,16711688361),(1149,227064855650407),(1150,129207314800794),(1151,169881123831858),(1152,75264118773204650772988086),(1153,25301082206),(1154,69827109306424),(1155,15772115107),(1156,1148526768912973971),(1157,25636626511),(1158,1144036913784996014),(1160,3449209),(1161,4464440851152175808532),(1162,140754468438177),(1163,1004423126380372126),(1164,210562987048992),(1165,139104932815029),(1166,130857387704521),(1167,1153061707843354831),(1168,140754603008207),(1169,8781695141208057634985),(1170,3121493),(1171,16980484252),(1172,9445872504002122948784),(1173,1720444883556876367),(1174,139102986444981),(1175,11363446581224343371796),(1176,1414199006430928922),(1177,869297544769216676),(1178,140204712829109),(1179,9445602263833614033056),(1180,140204444573918),(1181,139104932815035),(1182,25703719020),(1183,521343162078902474647345499092058512760840),(1184,140754602909883),(1185,1071985919501590726),(1186,1153058409375244441),(1187,1071984270165958695),(1188,4464580486933705687060),(1189,8523224525002509672598),(1190,127558852821199),(1191,69827109388382),(1192,6789226075724801400985),(1193,206716306726967),(1194,70124818809618394554597512),(1195,71939646596776409353871518),(1196,1139516820879220884),(1198,1153060607593291933),(1199,2039904),(1200,1067481769648562348),(1201,9445872496305608679618),(1202,127558852403363),(1203,70126220762173494508462216),(1204,69827377872956),(1205,139104127525077),(1206,140754468643004),(1207,139103322218668),(1208,93090424327067394069930009),(1209,208915598417973),(1210,4464580486933705564185),(1211,206716306628633),(1212,11363739320698083385380),(1213,210015244607591),(1214,1396146674501853206),(1215,77378373745326066475860128),(1216,13208440772759567261734),(1217,1121499673590669476),(1218,1396148323836420118),(1219,572015983528304710),(1221,140204713017532),(1222,70730351788226115544768659),(1223,1121522765952278678),(1224,1071983718196240547),(1225,139103053717676),(1227,5192886189328821805438692761141418),(1228,1062977069368344687),(1229,1693419985244192809),(1230,71032583243129772234465454),(1232,8781695141207856496798),(1233,206716306726937),(1234,1071986469458731210),(1235,210562181644356),(1236,8634076146023695663258),(1237,108202919607636519910039593),(1238,93090424309049696622772249),(1239,5030565002197725974164590453653668),(1240,959370086870974611),(1241,4612122919273658540085),(1242,563016481123401784),(1243,572025879535648862),(1244,25703718972),(1245,228706539601976),(1246,15168086163),(1247,544992735221399620),(1248,102266125508775),(1249,8781695141208057520291),(1250,4686017990757257560120),(1251,4686017990757257584731),(1252,140204712976609),(1253,8523395668385687912600),(1254,837767947586076827),(1255,14899789847),(1256,562985691240636438),(1257,140754603040999),(1258,15168135351),(1259,1720568580225638479),(1260,4464580473187998277668),(1261,2039892),(1262,10182981076687983411221),(1264,1153060608599883932),(1265,14899789983),(1266,140201558466734),(1267,9445804952207809421488),(1268,140204712902839),(1269,13208350699117684908079),(1270,102266795630643),(1271,70126220951325229083672742),(1272,140201558548654),(1273,14020660508690956353560),(1274,17114587310),(1275,1414163272303042586),(1276,9445881511201578803369),(1277,8781695137907845111984),(1278,8670987641972017627331),(1279,70125077064037075755761816),(1280,1720444883825385566),(1281,1139547610761666747),(1282,13288783967),(1283,106664910143639),(1284,210015244525599),(1285,11437481256048577101871),(1286,208915598319645),(1287,71637488735172821102379162),(1288,15906726044),(1289,1058458075168858268),(1290,16040943774),(1291,9445746397716005101728),(1292,25569468472),(1293,1585320401457127455),(1294,1153049062922641584),(1295,140754468823228),(1296,1071983720075485350),(1297,9445872482560505217200),(1298,11806353092076055732249),(1299,1017936125225369795),(1300,71939757146614470708412578),(1301,100065759666233),(1302,1071985919098699932),(1303,1071985916481134748),(1304,819747501359702073),(1305,7859182271295569412253),(1306,11806479192865622130736),(1307,25637666926),(1308,13872771297529086025832),(1309,210563054059570),(1310,6287821823396858951391669190328338),(1311,139103993340097),(1312,1878054926186668085),(1313,140754200355000),(1314,1008921229187940551),(1315,8265136760400524181693),(1316,235851754487888),(1317,108203546810446375008264233),(1318,208915598368797),(1319,128658296987795),(1320,1585320401457225801),(1321,1878054926790713394),(1322,1878059874593038386),(1323,109962438058089),(1324,119855291048031),(1325,1745016),(1326,15906611389),(1327,2039832),(1328,129208187412678),(1329,213860716535842),(1330,210021351678049),(1331,1148538315060330682),(1332,25637412991),(1333,9187487471585006665908),(1334,11363577187812761837597),(1335,96717644530287048760139807),(1336,1071986469458256035),(1337,1896074272699867186),(1338,15772082339),(1339,1253448),(1340,544982287914541075),(1341,2039880),(1342,20106297634198736015212106583418060828),(1343,1396182408629755926),(1344,127006949253303),(1345,3501638964748910414951233356520409489012359191),(1346,69827109437496),(1347,13208350699117684842537),(1348,1139540462862434485),(1349,186922681409555),(1350,563016477834674229),(1351,92367097372725),(1352,96718677692073663306997785),(1353,90069069184355891866329122),(1354,1646616),(1355,14020660513089405796424),(1356,229256563482677),(1357,1531270608053706825),(1358,1878059875398467634),(1359,1053954476615459010),(1360,1139534415615500477),(1361,2040033),(1362,1843224),(1363,15101321390),(1364,9445804952206936907949),(1365,1558297154224300058),(1366,1585320401456832537),(1367,1058473471284887718),(1368,1720444883556851791),(1369,100065961246871),(1370,37782289553216984526004249),(1371,1022569605315196523417243631641),(1372,1531273906789720089),(1373,170980635459634),(1374,139101912670389),(1375,138554371817629),(1376,7859159753297432559769),(1377,8486367063999016386617),(1378,563009333626552370),(1379,1139541563380875466),(1380,140204712927439),(1381,129208120262857),(1382,563016478237327413),(1384,115463853326510728799469615),(1385,4612231013359887515701),(1386,186923084324884),(1387,4464494904794943995929),(1388,544992736093814834),(1389,856739739813442738857416294421),(1390,115463853326510728799469599),(1391,589329282504743889796995547298),(1392,140203504967899),(1393,139104932520105),(1394,229256563531829),(1395,153386972708892),(1396,1148544913740472486),(1397,127008560079043),(1398,122059079737511),(1399,210015244001311),(1400,9445872475962764271764),(1402,9445804952208547782863),(1403,1071983720075288745),(1404,1062978720179380399),(1405,1148547113099509926),(1406,75262569062031781549850772),(1407,1008927823371681944),(1408,139104060448988),(1409,851282594758877330),(1410,8560050449808729636913),(1411,130307363242181),(1412,1585320401457127453),(1413,1396151622304178214),(1414,490950638130528284),(1415,126045163851019115077058615),(1416,8597223169929810075810),(1417,8781708652003919814830),(1418,93701048998870216314601510),(1419,1765621069173366817),(1420,544992183452057641),(1421,13020602547),(1422,9335115478366401601705),(1424,871539107576350050454855843870),(1425,8781695141208057569449),(1426,127008761045161),(1427,1153060608600146101),(1428,16980385979),(1429,105565196886077),(1430,16980385973),(1431,69520023853916902279889046),(1433,9445804952208547520681),(1434,7158138430403755819156),(1435,207270828261501),(1436,140753327751343),(1437,1724931989905612825),(1439,1441211808504807469),(1440,1035952722691031239),(1442,1058467972988494019),(1443,1558295504554115098),(1444,89466598545432033404174344),(1445,210015244574767),(1446,208915598417949),(1447,25637544063),(1448,1058470717337813140),(1449,140754468823260),(1450,126457461932231),(1451,14351918205854382628894),(1452,1585326998728319008),(1453,1139540462862295221),(1454,9371810764144247578657),(1455,140204444131497),(1456,623989487800177363242882392219),(1457,1720444883556900943),(1458,93090424327065194845323289),(1459,68727597793336),(1460,569516497928940579173858312344),(1461,100617462005913),(1462,1585336894333083728),(1463,828761849184362517),(1464,563016480854605880),(1465,8560118008751278309512),(1466,140754603040975),(1467,9298167941526634266821),(1468,96718677692073663307112473),(1469,6490846498365386159343272775655476),(1471,1135030266232471725),(1472,8191340768108593004690),(1474,102266796671027),(1475,1396151622304178198),(1476,864788446912536744),(1477,123159329726664),(1479,102265185853589),(1480,9445795929614049476777),(1481,140754602934479),(1482,4612231011161266937912),(1483,14966964398),(1485,1071986469257216175),(1491,119860459299015),(1492,108202661326181395658629161),(1494,102266125508770),(1495,8781713157803979784364),(1497,71335294344902343740719266),(1498,99135754595091017147949064),(1499,819742003801809045),(1503,1067454278904684692),(1504,9298154414233064259756),(1505,130306423758996),(1507,121510733455532),(1508,1139541563380678826),(1510,7084387462562756493368),(1511,14093884487747735240734),(1512,140204712886459),(1513,1139532216055341243),(1514,6936804533563976655011),(1516,864791194214801465),(1518,8523224525002509721750),(1519,71939794188730202393526444),(1520,58639839042330630196314265),(1521,4300326452619072284963998948040850),(1522,4612122903329330626585),(1523,8523395661787611512982),(1524,1040432131384615062),(1525,17114652855),(1527,122059079737491),(1528,127008828219543),(1529,8523265057399156056214),(1530,1071983720075387046),(1531,9371954865034578108441),(1532,127006949204151),(1534,8523301092793580413097),(1535,122059079491731),(1536,8781690634857772146839),(1537,6936804533563641110676),(1540,106395802739648596984143880),(1541,13872496535614242856985),(1543,14967070894),(1544,623996741687014830660478369916),(1545,524943402849046212464709173394),(1546,986394983572717723),(1547,15503605923),(1549,7121267470700773654676),(1550,15168135331),(1551,15705358435),(1552,100067638714425),(1553,128658296529007),(1554,1062978718233215151),(1555,7859182273494592667801),(1556,918840439138066596),(1558,9445795929614452351152),(1559,113262651203758),(1560,1144037463138140328),(1561,208920095703165),(1562,25637666910),(1563,8781713152306824356016),(1565,1071986468787577008),(1567,13872816334623797616744),(1569,959373385405841557),(1570,15503679651),(1571,106663500767381),(1572,124257834541218),(1573,873798943896756372),(1575,140754602934447),(1577,995395035397914781),(1579,123709890977964),(1580,13825851543),(1584,15168102581),(1585,76171477256712379035877500),(1586,8707903658013849297071),(1589,15503630499),(1590,8597029514596345782420),(1591,864793395117137981),(1592,6936804533563976687785),(1594,27718041710),(1595,5030513005693503166717893411012756),(1596,12214296627),(1597,1116992771199557683),(1598,2580791),(1599,846777347407683748),(1600,616558219569349973360910762130),(1601,1058463023441027221),(1603,25503309949),(1604,1153051261945897136),(1605,959372836052836505),(1606,15168135349),(1607,12214247475),(1608,15168135315),(1609,13872816333525359730792),(1610,873797844385079445),(1612,108205576227017358930927714),(1613,9371999959865798082728),(1614,68727597760572),(1615,1053968765165707368),(1616,229261060817021),(1617,208919289897025),(1620,13826007227),(1622,579423041849062757504434585747),(1624,986399931912011934),(1625,999919528095088794),(1626,1058448728917385385),(1627,208915598319661),(1630,128108004450454),(1631,9445881513400602321072),(1633,810731503931039785),(1634,990909029164687507),(1635,756688308402659385),(1636,207266465538151),(1638,106663500783767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212c42989871099 0x136c20885ff0ac6 0x12dc1ce88b5018e 0xdc4c78477084e) (w 0xec1958329012e 0x66448082cb0916 0x66601386710a82 0x13c15180ef00f9)) (q (w 0x13e11980cf006e 0x121c013837f0331 0x7c283891680fb 0x265a077c02700fa) (w 0x3c0368a1103d6 0x1ddc39d85cf0406 0x7b4207839a8333 0x8a400783ed0e66))) (q (q (w 0x11c401b81990c26 0x30c41558779118e 0x141c281867111f2 0x121c013807d003e) (w 0x30c464d88c6803f 0x1f401388f901de 0x1414120401f803e 0x9b4437401f803e)) (q (w 0x8445b240278422 0x3a6074837080fb 0x3be40d84ab1095 0x2ba0ccc2111475) (w 0x120c00f41ed839e 0x118c02e87a4803f 0x156c21a855c8483 0x10c4216855884db)))) (q (q (q (w 0x15740f885588597 0xc7e64787d283e3 0x156a1bfc3af10f1 0xe6e0f88893116a) (w 0xcac255cc8d1161 0x178c4c645418736 0x10c421689908abb 0x6d407980ae8ad3)) (q (w 0x178e5bf85cf89b6 0x8cc007837d11d1 0x42406684ab096e 0x7c2b6839b0656) (w 0xebc60a44ab9276 0x174c1658559096e 0xebe00f856d0956 0xebc118893b0a81))) (q (q (w 0x15b44a6801f0ada 0x157444f43af803e 0xf842e744ab819e 0x12ac25b8b7f006a) (w 0x14dc3bf80cf113e 0x7c49d83af0a76 0x6ac2d68598875f 0xebe24183ae8957)) (q (w 0x3a2a0c0cd1351 0x7c1d78c9115d6 0x10dc2ac455d983a 0x26e432244338866) (w 0x173e4b28036886f 0xc92313c339006d 0x17544d043259122 0x15b41d7834f006a))))) (q (q (q (q (w 0x11cc02745d5803e 0x231c314877f0a06 0x15741d785d50ce2 0x189a027c01f0ada) (w 0x13e02783af0a06 0x13a2aec6711191 0x22b2027c3af0216 0x13d432d83af923e)) (q (w 0x178a2eac04f003e 0x17941f583e10ca6 0x33c44f8037096e 0x7c027833f0012) (w 0xdfc3298b768bc7 0x13c00f85e5001e 0x178c027833f006e 0x17542f1877f0baa))) (q (q (w 0x141400f8c45003e 0x17560278341009e 0x1cea2f1c5df0b3d 0xdf40f8462797c6) (w 0x177c59141f18596 0x1174583859e8597 0x2dca2efc45d0b36 0x196e29083471126)) (q (w 0xf5425b853d1829 0xf5628485e107d6 0x3a013c2f1004d 0x14265c08cb10ad2) (w 0x185234ac5d11165 0x1964521470b8a72 0x12dc1be876e8e67 0x1e923a6c1051352)))) (q (q (q (w 0x72c16b47938232 0x1ea61128171060a 0x26723f0c16d0abd 0x8cc1ea800f1136) (w 0x8ce44b8907067e 0x7b240cc4510c05 0x5dc103860303b2 0x12dc212842d0abe)) (q (w 0xda0f6c00f019e 0x21421bfc53906fe 0x1d74409486f8c62 0x1aac3f848799002) (w 0x23bc37d887910f6 0x21ee32a830a90f3 0x226e3df827d0fcd 0x3429c837d15bd))) (q (q (w 0x4141a289a9096e 0xcc3a648a58066 0xe4c3d888d88e9b 0x2f6430e4393909e) (w 0x1f645c387ec8f63 0x1c644378b2b1026 0x28e43b5876911de 0x1ea42b18571109e)) (q (w 0x32cc00484c103da 0x2acc5db80970962 0x11dc03f847f1396 0xcf41a080370766) (w 0x11f443d8505067e 0x7b62e884010cc2 0x1414257845d0929 0x273430a48b183da)))))) (q (q (q (q (q (w 0x14142b083b11352 0x299a476c893098a 0x23b429c855307e2 0x2fbc28443f18982) (w 0x141401a83b30a42 0x26c415f83928a13 0x180c0eb81d908fe 0xfc41a181e50efe)) (q (w 0xdc449845111da 0x21ec23c847d0a12 0x13045e384010cc2 0x75e0f685d11162) (w 0xc43a685711149 0x75e28285d103ae 0x20044098a250fb1 0x27cc3e581ed908e))) (q (q (w 0x1dac3ba88ef0d1a 0x11fc4278619057f 0x3c30189bd0ac6 0x11442cc8a710392) (w 0x13145e384c11422 0x176c23e840d092a 0x14141bb823303c2 0x198429b82450cbe)) (q (w 0x206a0ebc1d713a6 0x11740a942338aca 0x11fc0818ab3067a 0x12bc2588b5508ee) (w 0x1f3a081c50503ae 0x2b0c2b28805050a 0x1e0448886190c3a 0x10ec4cc42458f96)))) (q (q (q (w 0x203c4a987e88727 0x66a1f8c6190466 0x2142200c207029e 0x1daa3a6c1030986) (w 0x1d34431861d0ea6 0x1cf4277474d867a 0x14745378419087e 0x1dd402c87450d1a)) (q (w 0x4643b6870d0ee6 0xb6c10982851816 0x1f6440087ad0aca 0x2154423881f1026) (w 0x127c3a6847f048a 0x2f1c0db81d70c86 0x1660c781030986 0x5c4126814f0581))) (q (q (w 0x11f419e847f08d6 0x40c2608307178e 0x53e1968059044a 0x2961ce83bb0149) (w 0x19f436f80f910e5 0x16f41ac835d05be 0x106421f80a50a9a 0x1afc3a2868d0a3a)) (q (w 0x1dc43b987751146 0xa4431081190d0e 0x1eb4409852d0aca 0x211c40f88591002) (w 0x75434840f990aa 0x18741f8826b0446 0x3e461987811222 0x1645e381b70986))))) (q (q (q (q (w 0x53c23f810308d6 0x296c0c781d70a0a 0x724301405988f2 0x50c25840f98b36) (w 0xfac45d83d48207 0x16419f83990bc2 0x53e10386028287 0x13142608a111031)) (q (w 0x7840f2840d092a 0x2d142068152831f 0x172c282818e82a7 0x3e20c7c03700b2) (w 0x2f1c5338a11084e 0x172c43f83eb098a 0x63c08488ca81f3 0x14140f080f9076a))) (q (q (w 0x75c23e800500b2 0x54c02c40f98286 0x141407c84b90286 0x2d1420681028287) (w 0x3e402c84b90922 0x32c00787790a0a 0x14145a288df0286 0x16602c80f90972)) (q (w 0x162065c3a50705 0xdf44d4405988f6 0x2b4c3fd40f9885a 0x2e02081c8550faa) (w 0x5aa0a1c03307d6 0x157a00bc2a1002e 0x1e920a9c5d10ade 0x3e425b418f92ee)))) (q (q (q (w 0x63e0c787d281f3 0x186a0eac6610ca1 0x111c01b41d788ae 0xd429b839a840f) (w 0xdec1cb42458062 0xe5e2b987e086f7 0x2b321ccc2331095 0x9e420f43bb850a)) (q (w 0xfc636a87ec87ab 0x14e42b0837d1701 0xb7433e400b8016 0x10362ec88a885bb) (w 0x10663f382791019 0x1414206443f8c3a 0xd0c034843e881b 0x213c206833f066a))) (q (q (w 0x1fe44988b7a80d3 0x1dec3c286f90d1a 0x1cec428883f1866 0x6c309853b0cb6) (w 0x188c24586250736 0xd44d480b3171e 0x19443298343066a 0x179c2ea81ef0016)) (q (w 0x16400f84870062 0x912005c0690a0a 0x179c328800b0c46 0x141402c8069003e) (w 0x14ec0b4826c8017 0x72e0e581b480d3 0x1cea122c43b0c05 0x17440ea440d8a76))))))) (q (q (q (q (q (q (w 0x125618f83da83ab 0x1f72277c13702ed 0x2c5412c87df0daa 0x1dac3b488ef0e32) (w 0x14b65c288630c3a 0x254c10c804d0ed5 0xfc2026c8470fca 0x1da4477871907aa)) (q (w 0x28445d743f18ed6 0x21fc25b8b7f018a 0xfac2f080590286 0x40e5618102818b) (w 0x42408280f91195 0x14140058143806e 0x16f622a82588ae7 0xdde28283770ae5))) (q (q (w 0x14b415e815515d1 0x136026880a857b 0x136c07888490579 0x12dc258849d07ca) (w 0x4240808105123a 0x14dc4f281e1066e 0xddc1a080590bb6 0x15cc282800b006e)) (q (w 0x16840d381ec857b 0x7845d685991092 0x69e082810916a2 0x4640aa8b0506b9) (w 0xfc63ba868d07e2 0x318c1f8814b03d9 0x1340d3880d0daa 0x1a341e88b7f03fa)))) (q (q (q (w 0x136c0788b510eea 0x23bc4f984b707ca 0x1ec408284b10ed6 0xed42448bd900b2) (w 0xd040f082bd1196 0xdc2b983770212 0xd043fc85050016 0x15cc2e5800b006e)) (q (w 0x69e02c849c809b 0x2c01b83370099 0x1360058037068a 0x22aa0f0ca4f1701) (w 0x14220f6c04d0a0a 0xc9405742bd8066 0x227c5bf81b5195a 0x2c2828059001e))) (q (q (w 0xdfc1968139015f 0xcc00583b30bca 0x7b42828b77009a 0xc8430e413980b2) (w 0x185409a88651826 0x136c2088603041a 0x33c16982d1015e 0xcb40028b7f018e)) (q (w 0xeb421384af096e 0x2c2828435085a 0x4e402c81ed009a 0x12dc2228b60815f) (w 0x3c43e83e70c9a 0x2cac43741b580b2 0x18743b588ef1822 0x4ec0cb824f10c6))))) (q (q (q (q (w 0x6d41188615026a 0x2ac0f68651000a 0xec04b80a9015a 0x232c02680330272) (w 0x1342eb8505015e 0x28444424005865a 0x31c06782d5001e 0x17841f588fd1176)) (q (w 0x1619e804d000a 0x1cc432886610a41 0x2ae282804d000a 0xaf4019842d03c1) (w 0xda2056c333018a 0x1dac47786fb1866 0x180c0c68253031e 0x2e3c58180d1157e))) (q (q (w 0x63a057c0190166 0x63412980cf857e 0x136c2db80f10c06 0x2bc2588b7f1782) (w 0x10940d383d70032 0x2424047826107c2 0x2ddc05688cb14ce 0x7f402c80330016)) (q (w 0xccc0f680c5057a 0x141402687310156 0x1b52002c84f000a 0x314c640400b8e12) (w 0x16434a801e8033 0x197c002c0050a0a 0x1427a8c4f009b 0xf6c4a3825880b3)))) (q (q (q (w 0x1ed4149879a8157 0x168c2d2869a815b 0x3160268940815f 0x16400284f50285) (w 0x164398865080b3 0x1427a804d018a 0x1345708004809b 0x13613b87aa800b)) (q (w 0x1663c682790dcd 0x79410640c58fce 0xc44601802a81a3 0x4ee63c8ac48273) (w 0x20d2060c0c10055 0x14d41ed414388a6 0x63e10a85a7031b 0x1c9a0d3c5330b4d))) (q (q (w 0x20d441f81b588a6 0x31c401541e18fa6 0x1f9427087e283db 0x1e5c5f287dc83fb) (w 0x8c63f287df0fda 0x1ee03d80f10c7d 0x1b2407f890b1505 0x8644c288cd0df2)) (q (w 0x8c45f289690ef6 0x20343b282e10daa 0x2c3d742318de2 0x1fe411888150fde) (w 0x121c54b400b90a2 0x217440082750302 0x27cc61987c51026 0x122c2ea800b0f02)))))) (q (q (q (q (q (w 0x257c2b688c70906 0x138448c88ea8017 0x20ec118c1190303 0x94e3d6881310ba) (w 0x139c34b8b570f75 0xfec0e184e109ca 0x18b428b851d06ba 0x23bc3a2868d169a)) (q (w 0x29943c5878f0f22 0x1e9424587650232 0x15b4463880d0916 0x257c005825310a6) (w 0x2e2b6848b118e 0x20d408c818110a5 0x203441f87a504a7 0x15b42458483118e))) (q (q (w 0x23aa13ac00b1236 0x11c31342bd919a 0x22bc61940478e76 0x932168c80d0f4a) (w 0x145c02887410126 0x1e9441a811915aa 0xb4411285d5101a 0x1bb423e88510916)) (q (w 0x3232168c56d118e 0x1a3c39242d38a6e 0x257c399885305a2 0x214a168c47d104e) (w 0x1384429432194b2 0x1754190895e864b 0xb46168847d0e66 0x7d43f389670f7d)))) (q (q (q (w 0x4645488b7906b6 0x20fc24584870036 0x1e1434682e10906 0x122c3d2856d0daa) (w 0x231c40682d10ff2 0xb7c16e42d18ada 0x1bb4168885085bb 0x190c23e800a85a3)) (q (w 0xb44157829b0c56 0x1e9411888348017 0x1ddc6244231901a 0xd6e00288348643) (w 0xac616882b10f49 0x1d1428b81191019 0x72406843698f06 0x2cc619822505ae))) (q (q (w 0x34631882d9094a 0x3441bbc45313b5 0x10ec28a87410e46 0x18b42d086010bfe) (w 0xda42e88659055e 0x15b446382d10562 0x2c4298005106a 0x2e005885281a3)) (q (w 0xac622880290419 0x34426e86950015 0x1e3a005c483107e 0x10741ef40d19492) (w 0xf45a38aab06d3 0x63c33b437f8006 0x234c23083fd1516 0xf6c2c28b46831f))))) (q (q (q (q (w 0x63c030803f007a 0xff439183870b4e 0xf46469845308c2 0xf6a001c0030719) (w 0x18411c818f034e 0x1c443aa83d10006 0x1a5c34080230d66 0x11840e380e107fa)) (q (w 0x234c22986310c5a 0xa2c11e400391de 0xa6c13a418f8c1e 0x138439341a785a2) (w 0x1b64027881708a6 0x201422f85130f3a 0x25ca13ac8210f9e 0x1dfa1e8cab9124a))) (q (q (w 0x3a1ebc55917fe 0x22e046808b0b9e 0x74e20582b103a5 0x287a158c2af05a1) (w 0x15e44fd43f18cd6 0x43c590441d8416 0x13d63078b1889b7 0x1472282c4fb189d)) (q (w 0x2dd44f845098232 0x2bf2296c65d066a 0xac00c80f10266 0x89406981cf1326) (w 0xc2431d863d0822 0x940788afc8033 0x283c0248af0804b 0x2401289e10056)))) (q (q (q (w 0x18ec31e8411044a 0x130c02740098612 0x18f40048019000a 0xfba004c6650612) (w 0x222c30283810892 0x1d6441340198b36 0x133c4f0402585b6 0x161425140498c7a)) (q (w 0x182c47787230c5a 0x73e2298ac481a7 0x11da1c0c537155d 0x15c41c044cf954e) (w 0x31f4163453382de 0x180c1ff85968ae7 0x16162e485370b56 0x2f0c2fe85c91625))) (q (q (w 0x176629b85710596 0x32c2ab801b032d 0xb2c2028b130706 0x6c4aa41978a6e) (w 0xb2e207838f0056 0x32c1c1c58b0ab1 0x8140cd801b074a 0x3c16581970056)) (q (w 0x1d40388537054e 0x1764123822700ee 0x17b4080837080e3 0xe94065855903e2) (w 0xac03a84010036 0x3c15383110272 0x2afc11482270c26 0x23d42b880710416)))))))) (q (q (q (q (q (q (q (w 0x1d412389fe832f 0x101420880cb08de 0x3c153820b032e 0x15c411482270c26) (w 0x1d412382ca8197 0x32c2078abf0272 0x15c4007807111ea 0x1c615382270452)) (q (w 0xa9c519831103d9 0x3c038870a80eb 0x15c410581928197 0x331460b80ca8327) (w 0x1c403a840f0822 0x32e515861c80e3 0x12720cbc10b13c5 0x32a0cdc4770756))) (q (q (w 0x9fc3f741f19222 0x296441f42058f5e 0x2e9c1c1422790a6 0x294a114c537080a) (w 0x19cc0ed42cb8a5e 0xe0e0d886e083b7 0x2a6c02d805505d9 0xbb62298ad508c2)) (q (w 0x200a075c0eb0249 0x20543f787c70bd6 0xe3e324812590ae 0x23921d2c2110771) (w 0x199c20884d701da 0x135415a83031406 0x175411340ed8baa 0xc0e270883e856b)))) (q (q (q (w 0x7cc1a088ab006d 0x175426a82b50ca2 0x114c3ed42b589ba 0x78440643b9907a) (w 0x3b400481e18f4a 0x13542458827056a 0x6d43cb40ed8baa 0x2120dac7e30f92)) (q (w 0x2e1c54581c115ce 0x46408887950422 0x1a345848a510a2e 0x1ca434c86f10e8a) (w 0x19243c6878f0f22 0x20340da82750772 0x122c2438ae3107e 0x15dc314826b046a))) (q (q (w 0x20c459d88ea810b 0x201c41288230f3e 0x2162458235010a 0x6d616b8105069d) (w 0x175426a866501d9 0x2b545b7863081db 0x1d0c3a0872911de 0xad64358bdc84eb)) (q (w 0xee601980350699 0x1006328833f172d 0x28820ccc1990c91 0x2aec20f440f8bba) (w 0x89416b458b8432 0x2f745f889ee8bb3 0xda2f0c16f0ae2 0x3a27fc4ff0a02))))) (q (q (q (q (w 0xa64126406d80da 0x834301407380e6 0x18e4523863a841b 0x17dc07487668a03) (w 0x3a618989270b6a 0x1eea03dc24900f5 0x2dd426c4249913a 0x34606886488bcb)) (q (w 0x1a4a2f3c66d0c7d 0x17ae5b5808f0662 0x48e091867306e1 0x79c07682430639) (w 0x1334268840906de 0x18a407980290bea 0x121c46240ed8cca 0xac0e886090a46))) (q (q (w 0x18e431d80f301da 0x1bdc1c740ed8cca 0x307c35486110f1a 0x7f4124883683cf) (w 0x20fc09281e709c2 0x49660f86110dee 0x202441982530f41 0x20fa0f3c82708a6)) (q (w 0x8643f741fd8462 0x79c09281fd1006 0x90c4a28235034e 0x2584463829b0012) (w 0x16d44c988910b52 0x1994314826b01da 0x157c29d8176824b 0x102c01a83b3129a)))) (q (q (q (w 0x192c3c3867883cf 0x50c3e9822714be 0x79c2dc8853104e 0x16a44b08487046a) (w 0x3b42da89931122 0x156a0a1c1250cca 0x1e2412f88b9027e 0x4fe115833b05ae)) (q (w 0x264c2d4896110bd 0xa9446481250b6a 0x19943148143027e 0x16d452e892701ce) (w 0x209a09fc0ed0b52 0xa940a1c22703c2 0x264c44889611192 0x16a409286650b6a))) (q (q (w 0x22d430341e181da 0xec04b8477084e 0xca41958037143a 0x25e461840a8077) (w 0xaec04b803b0af5 0x784243848b0c52 0x49433285b512c2 0x8d407685a9027e)) (q (w 0x25e08586508077 0x8d4042c2270109 0x1994092803b11f2 0x264c44885a912c2) (w 0xaea01dc0ed0b6a 0x122c092862903c2 0x16a44b080850cca 0x3b42da89931122)))))) (q (q (q (q (q (w 0x18a41b38665024a 0xee11a803b0cca 0xc04186848314d5 0x249c01d863d062e) (w 0xee23e866501da 0x1362042c23510a5 0x114c41340ed9592 0xc2c00f4125906a)) (q (w 0x4fe01d856d0cca 0x13340e681d10031 0x3cc41f85b912de 0x1e3431d88eb0c96) (w 0x21343788b530b52 0x214c0af82811616 0x1f9c40688351096 0x199411a87d30f7e))) (q (q (w 0xec2b685770ac6 0x2ae44134019827e 0x292c4268a5f09a6 0x1bbc37988d31146) (w 0x1efc09f88350cca 0x158c2b6884b0aee 0x9bc0af82590076 0x15b442585770f7e)) (q (w 0xc7c3f380850076 0xf6a00cc0190fa6 0x1ec3a34085983e 0x1ee4ac822301d2) (w 0x7864758119127d 0x79e09f847d0249 0x1fe437482130049 0x50c3d28b2900ba)))) (q (q (q (w 0x4fc24587d3101a 0x782012c45f03ce 0x88c5b4895f0282 0x1efc3d2828d0536) (w 0x23ac596883e8287 0x20d41e786f10f1a 0x50a0f0c84b0ff2 0x15b42b187a50022)) (q (w 0x20d401d85770f7e 0x214c0f0848b027e 0xec2b68577101a 0x117c0128009027e) (w 0x8d401d85751036 0x14041b189e68013 0x4fc332863b0c72 0x288a012c00908be))) (q (q (w 0x50e2d985f711aa 0x89c32588f30f15 0x942dc8a15183e 0x4fc0a18a030662) (w 0x15b4117807b10a6 0x15dc22f8009053e 0x79c332848b046a 0x18ec31c8aa10076)) (q (w 0xa7c01d86650286 0x3a431d40258012 0x15dc33282ab0626 0x6203dc03b0012) (w 0x9411a813f044e 0x222464c401980f6 0x2143a580e99096 0x2ca451f8b85183e))))) (q (q (q (q (w 0x8d4012807b0032 0x15b42bb85630012 0x11f441381e70076 0x662708a008013) (w 0x1e6a012c72d1571 0x2e4a01dc8070cf2 0x225435d407b8a1a 0x13ec3284085814e)) (q (w 0x4fe1d8876e814f 0x2bfa0a1cb1b0c29 0x7a0f0c3710202 0x120c42f41e78562) (w 0x23e4002804f03ce 0x157a0f3c48b009f 0x12bc3d984711172 0x89e23e81e683fb))) (q (q (w 0x9b4219826717cd 0x183c231422f8736 0x201c5f288248463 0x8d641787f50f3e) (w 0x1e6c3da827b0fbd 0xe2c4df42498eca 0xe4007425388a6 0x19e033800e8073)) (q (w 0x3a05fc0bf001d 0x2ff40fc400f8186 0x97e2ed89a48187 0x1ca0d3c2b1034d) (w 0x8b44a840738446 0x9be58d84ac84db 0x8fa042c05b0109 0x21d45a4423f94da)))) (q (q (q (w 0x14402a8387049e 0x1d1456a84611812 0x1e0c39486bd0da6 0x15622980110f02) (w 0x14a2127c0bf1669 0x14ec6234281823a 0xc56a42a58a72 0x2bbc28b400391a6)) (q (w 0x16c46e42b189ce 0x258408981da8577 0xc2e2d485b5124e 0x113c2bc841d0c12) (w 0xb41ef430d8416 0x1294251837f0176 0x247c4f8436788a6 0xdbe331833509fe))) (q (q (w 0x2e2a1bfc4eb0c91 0x82c59986030ce6 0xbe45b8438f8ae2 0x23c450642f984e6) (w 0x170c210439b8c32 0x138448243cf9256 0x10ce46788ea8843 0x15bc256c4470bfd)) (q (w 0x17fc21481d4899b 0x1e920eac6610ba2 0x11a13dc7bf04f6 0x5340758b2f091e) (w 0xc3c1048c2912fe 0x19c416882230052 0x54409a8614808f 0x30b420940eb8446))))))) (q (q (q (q (q (q (w 0xd8c222846b08da 0x260c1b08c2916d2 0x290c111804701d6 0xcbc19880370ce2) (w 0xa4c427826b0b42 0x1e943df82870fa6 0xa34406827b0fce 0x213a023c7bf0f4a)) (q (w 0x203414780eb8916 0x3aa09ac0470f7e 0x11c3df87d30512 0x536245804681d7) (w 0x9ee21584890af9 0x88c13d83630495 0x2dac0bc81310e0a 0x9ec1b2824a84f7))) (q (q (w 0x16845b581790262 0x88c09a804704d6 0x534427827d0fce 0x289a098c0eb0f7e) (w 0x32544a48555070a 0x2c42b5860300a2 0x2f9c00e881b0852 0x5cc41a84530912)) (q (w 0x16845b5808f0bd6 0x4c438283311172 0x2b04413836b06da 0x1f9c111813506ca) (w 0x1efc0a6884f04fa 0x7602380eb04d6 0x2334058c8eb107d 0x121430c88350ed2)))) (q (q (q (w 0x133440d856b0bd6 0xccc3828853003a 0x3ac19888b90b42 0x213c13e87e7026a) (w 0x4c402387bf029a 0xac62b81da803b 0x22642798aa907c2 0x221a023c6730892)) (q (w 0x4c642680eb8b4a 0x7e209ac20b0c05 0x23c15a8bdd0762 0x10ec45c8602829b) (w 0x1d1441a851511d2 0x16843c5878f0006 0x1e9423f883f104e 0x76e502820b0c92))) (q (q (w 0x19cc09188430c11 0x3084406820b03b6 0x1f9c2b185a104f2 0x2cca0edc7a504d6) (w 0x203442986610ba2 0x122c427827903b6 0x1e943f385630b42 0x157c0b48ccc83b7)) (q (w 0x76c04688b9027e 0x22a0edc7a50ac6 0x932045c3b10766 0x2034125cc9506ca) (w 0x180442782791842 0x2c94100848b0c26 0x168445c80370b9e 0x8063f3826b0ae2))))) (q (q (q (q (w 0x9ee64a81051669 0x122c4278c211636 0x22c1d8826b029a 0x23620a6c5710f4a) (w 0x52c0c942878006 0x63610d818c851b 0x169441a812505da 0xad641388d3109a)) (q (w 0xecc04a85cf140d 0x80c300430f8762 0x65c1b0c8b9006e 0x174c57a43638b42) (w 0xd8e2d0867306c6 0x19cc27c84fd06c1 0x282c175873886cb 0x8642c186490846))) (q (q (w 0x1c642a087f90c8e 0x244446982b5119a 0x169430e876b0ed2 0x9fc41380f7109a) (w 0x213c3d28a810fce 0x144c241848508f2 0xeac40d83b10766 0xecc1b0833710a6)) (q (w 0x19cc2d0836506c6 0x22e457a8360856b 0x79c61843638ce6 0x79e00f81a70baa) (w 0x297c4274365800a 0x9e01383bb00ba 0x1ca4354821b05d9 0x4961b2812485db)))) (q (q (q (w 0xcb42ea8a6510a5 0x1bac11e82e70ff2 0x19e4392872f119a 0x4943e9805d04e2) (w 0x1f9c2b688c7063e 0x297c551883f104e 0xb42092c56d0aba 0x2ad44ed42d18536)) (q (w 0xe1624587a506db 0x122c1c282830f49 0xf860028835070b 0xf861f088f91019) (w 0x13c41a84e11365 0x122c304847d0876 0x15dc2d0820b0ce2 0x20d2027c3e110a6))) (q (q (w 0x13c4068385044e 0x8dc2898012809f 0xdb441a4227809e 0x122c3d28227000a) (w 0x17a2027c04f003a 0x11da113c6010856 0x142f484350a06 0xe163308cbe86db)) (q (w 0x20fc1f0c4e1129d 0xe5c1e686028857 0xdc45c81e502d6 0x30c2b78bdd0212) (w 0x180a061c16f0752 0x111c286867506d6 0x121c5f384cf099a 0x157c0ba82671126)))))) (q (q (q (q (q (w 0x15bc1d581971172 0xda0b5c62b0b42 0x22f21b5c8b91736 0x5ac40d43cd9172) (w 0x11ae22988dc82d7 0xcec3fc446d904e 0x1f4c241883f009e 0x2a12247c8b905a2)) (q (w 0x174442985b9050a 0x22e2266c48f109e 0x23444cd44cf8662 0x1f4c5f487bf003a) (w 0x5ac267880d099a 0x213c45c80950b72 0x123e2e88853091e 0x13e428f8c65006d))) (q (q (w 0x184c13144cd89fa 0x133e219899a84c7 0x213c2b686710bfd 0x2fcc3df801d099e) (w 0x140c429883504c6 0x20fc38283330852 0x5ac2d08477099a 0x14e46004263891e)) (q (w 0x264413184cd940e 0x5bc2af4263891e 0x79401b44d18ae2 0x65c23b84f91876) (w 0x13364c884cc89a7 0x213c41a84cf10a5 0x3642b6869313ea 0x1efc0b5822f0ac2)))) (q (q (q (w 0x11dc0cb84d1003a 0x123c26684d3107e 0x1fcc41340d98b42 0xb4423e87a50fa6) (w 0x10a42ff86750916 0x5d42aa889313ea 0x65c131880d0c56 0x123c26684d308ee)) (q (w 0x30d206cc0d90b42 0x8be26e80370a1a 0x233411783431869 0x15b4427861b0ed2) (w 0x137406c855f0ac6 0x740cb84cd08ee 0x1f4a06cc48f09a2 0x98e16887f9009e))) (q (q (w 0x1802168c905109e 0xdae1d9836b0a4e 0x1efc0b58b371335 0x15b442744cd803a) (w 0x19d2266c571099a 0x18041b582690c4a 0xce40f284cd061e 0x18ac01881750686)) (q (w 0xec40fc848f0b42 0xb420bac0d91502 0x11b442742d189c2 0xb4441f848308f2) (w 0x3e4625883500a2 0x9a42ad826b0a76 0x2541d881f9091e 0x214c082833b0216))))) (q (q (q (q (w 0xecc0ba8037068a 0x1cdc27640f981b2 0x1adc56a890b0c92 0x1da404388d3119a) (w 0x209c30e89130ed6 0x120c23c87a5109e 0x3dc12a8513090a 0x74c1318674810f)) (q (w 0x2cd40288087107e 0x5cc3df801d0072 0x5ac1db80f902de 0x2541d881f9091e) (w 0xd1442981050676 0x18ac1d98175006e 0xcec26680d91502 0xecc5408175006e))) (q (q (w 0x168c426408781b2 0x4c452687f881b3 0x192406c84e701f3 0x160c5e7416b9216) (w 0x86456e813105d6 0x233438c890b0ff2 0x214c30d87691222 0x3640ee8329066a)) (q (w 0x158c04387e70a86 0x3aa0bac571003a 0x160c4858ad105d6 0x244407b88cd0e32) (w 0x190c30d83510ed2 0xbac16441d38432 0x56c0ab80eb0172 0x1bec52a8719083e)))) (q (q (q (w 0x169410c876b0ed2 0x3fc2c384a68173 0x1c6405b825b059a 0x1da405c86fb0e46) (w 0xdc20a861b0ed6 0x214c0028337106a 0x1fe410c80d903a6 0x5d4043884d0fce)) (q (w 0x158c2b887bf003a 0x20fc1d980468173 0x16842758a09106a 0x8c46458826808f) (w 0x1fc050825b0f4a 0x2dc423b80df01c2 0x1afc38c88d30766 0xbe43e984dd0ee6))) (q (q (w 0x36432385c101d6 0x233445c8649008e 0xdc20a884d0ed2 0x21c3f388530656) (w 0x186c3b580b9065a 0x158c2b8801d02ea 0x2862e0884c808f 0x305429d894d0b9d)) (q (w 0x5da05cc8b9027e 0x157c29d8425026a 0x303c1d9894d096e 0xca401b88b90172) (w 0x2e62d08047010e 0xe5c06fc2070c05 0x5aa075c8b90416 0x1bbc37888ef0f1a))))))))) (q (q (q (q (q (q (q (q (w 0x740bb841f03ba 0x157c29d815501d6 0x20fc45c83ab123a 0x2e43fc87e710a6) (w 0x16840238363000a 0x2b440b540eb810e 0x23bc46681358e32 0x744cd876b0ed2)) (q (w 0x1fe410c883f0f7e 0x4d20abc0870fce 0x18743b5876911de 0x1f9c3fc8219107e) (w 0x10240fe4135810e 0xecc01b845102da 0x4d413f87a507ae 0x1f9c45c864909ba))) (q (q (w 0x214c40d8157010e 0xecc0ed415b800a 0x1874065827f0402 0x56c3c689110c32) (w 0x55c105838f0c06 0x2e409f80eb1036 0x21c3f3800510a6 0x168402383631172)) (q (w 0x180c21d8b6c8173 0x20fc2d0801d0416 0x19243c78745120a 0x2e441a88b909c2) (w 0x16840238363107e 0x19840ea83608173 0x3ac05c885281d7 0x209a05cc5a1008e)))) (q (q (q (w 0x55e23f80eb8006 0x180c21d8b6d0e82 0x7413f820b0f4a 0x1f9c2d084330c3a) (w 0x1eca0adc047010e 0x12245c584510812 0x9fc10587a50c06 0x21c3f385a1003a)) (q (w 0x5ae05c8033008e 0x1da4466832b0269 0x144c05c816b0c3a 0x214a09ac15b106a) (w 0x4d605c8135066e 0x11c09a82b5107d 0x5342ab828c808f 0x9ac00e827f03b6))) (q (q (w 0x1f9c30e86191842 0x234402380b9010e 0x11c2e888530b72 0x191c0ef8130808f) (w 0x214c28d83a306ba 0x2de408c87f90682 0x1da4466827901b2 0x1dd434687730e8a)) (q (w 0x11c07b880d12a6 0x150205cc0870fce 0x20d426e88e90762 0xd0442984330c92) (w 0x20344a98769119a 0x2e43d2808d0066 0x2e604387e7008e 0x11c4068b3712a5))))) (q (q (q (q (w 0x129a09ac0870fce 0xa8c09880b3082e 0x8ea0a6c0d903ba 0x15c425187bf0c1e) (w 0x10e409883d707b2 0xdc11784150766 0x10ec08887a5029a 0x36428a85170eda)) (q (w 0x1c64466872304f2 0x22e43b987450ed2 0x18c417a82d90172 0x1f9c4a9876b11de) (w 0xeec3e98225010e 0x14023880d106a 0x55c3d24111826a 0x1f9c4a9876b029b))) (q (q (w 0x20d4023880d010e 0x15c43df4157800a 0x7d40fb843b0c06 0x55c08c835d0a3a) (w 0x44426f84e30262 0x1d1413c80d90b42 0x22e43ba868d0ee6 0x18c417a81350172)) (q (w 0x254c3b588ef106a 0x203400280870fce 0xecc4e74111808e 0x7740f1803704ba) (w 0x191c48584dd0262 0x214c50486490746 0x1c6409a80b90222 0x3644a98769119a)))) (q (q (q (w 0x11c40680870fce 0xf0c1b983c48173 0x59420d856b02fe 0x19f436786770e3e) (w 0x120440d41118d2e 0x87410d8111026b 0x3fc56e835d04ba 0x150c06c813115de)) (q (w 0x242c05c883f04f2 0x1c643b887170c92 0x254c3ba868d0ed2 0x21c3f38047101a) (w 0x2cfa050c6470142 0x254c05087750d1a 0x21c40687e704f2 0x21c3f38059008e))) (q (q (w 0x1f9a02cc047101a 0x203404380a192a6 0x203402c83a3008e 0x10043fc4059808e) (w 0x17fc0fa8449146a 0x3fe32f85a10c02 0x197c19f84ff0ca1 0x3fc2b18bcc8223)) (q (w 0x203441f811104f2 0x3fc650870681ff 0x174408880870fce 0x2e441f805910a6) (w 0x120c4274047808e 0x203205cc04700b3 0x1f4c46380ff97ca 0x11c427856d009e)))))) (q (q (q (q (q (w 0x10a4200411184d6 0x1e920abc659075e 0x1f4c39989450222 0x20fc0ab87f9009e) (w 0x168432c85ff0172 0x446023884f0ada 0x13c0abc00b0fa5 0x20fa027c047109e)) (q (w 0x276a027c04f0172 0x2db43a187291572 0x17520adc047109e 0x213c0ad883508fa) (w 0x213a0adc83f008e 0x56c3d24165890e 0x214c023884f02ae 0xadc013880c82af))) (q (q (w 0x1f4c04387e71486 0x125c413856d128a 0x2e40ab8047109e 0x17fc21d804f0ff2) (w 0x11c427856d0b42 0xaf43bd40278222 0x69c1b286a5106a 0x20fc338811110a6)) (q (w 0x11c42780270cde 0x9e023884f08fa 0x328c023800b109d 0x16e4323878b11de) (w 0x2e01385d110a6 0x11f40238125109d 0x2c4068047109e 0x9e5a788528017)))) (q (q (q (w 0x11e10888ff00f9 0x13e19a807b13e1 0x2ba043c4490709 0x8e4030884d0d62) (w 0x2b5456c80e1007e 0x307c41a863108a6 0x18643b588ef11a6 0x212a01fc00b0732)) (q (w 0x2c64f40618016 0x2e42088c8530173 0x8cc0884125889e 0x168410581250223) (w 0x89a092c67300c2 0x1684300815783e6 0x221a0adc00b0ce6 0xac01b80d701ee))) (q (q (w 0x35e0e2844d0892 0x57406b8b4f0bfd 0x8241018189030e 0x442be815b03ea) (w 0x185c06c85a1076e 0x1efc24287a50ce6 0x1da446683cf0d12 0x228c60f885300c2)) (q (w 0x115c00e861b0ee2 0x35e09281350016 0x57c092c3330fcd 0x1efc00e8011030e) (w 0x1a2406b81f50416 0x1e9440d86190ee2 0x1842408233090a 0x4d404389f0826b))))) (q (q (q (q (w 0x21e2d080d7066a 0x32a06bc661009d 0x23ec3b441358912 0x35c429806102b7) (w 0x23345a5416b8c32 0x1474273873f0d46 0x2224429883f0a32 0x1a5c04380d70016)) (q (w 0x169433e871f0882 0xedc06c8061109a 0x119c539838c82db 0x2d2a0bac7290462) (w 0x43c35181750f1a 0x1a5c387816d013a 0xedc41f80d9015e 0x21342d280d710a6))) (q (q (w 0x2760438061104e 0x43e030878d12f5 0x541b6807f013d 0x8c4233883514e6) (w 0x43c39486bd15aa 0x209c04e811500b6 0x1054223860308f6 0x20fc06c85a1006a)) (q (w 0x35c42983b7010e 0x115c10585670ac6 0x1840b5884d0016 0x187424487050f4a) (w 0x214c4268cc9026a 0x3e200ac06101ae 0x1dac47784e3065a 0x36430c8005106a)))) (q (q (q (w 0x18411980b910a6 0x16e043883f002a 0x1d1402d84db0a2d 0x23bc31885a50ee6) (w 0x20fc40d86190ed6 0x18400a8233010e 0x27ac092405b909a 0x2e442987711146)) (q (w 0x18400a82330c32 0x137c590409d909a 0x18c404e805b005a 0x2e44298005106a) (w 0x1dac477884d0b4a 0x206c30c87730e8a 0x541198087107e 0x54088402d80c2))) (q (q (w 0x11fc413405b80c2 0x16c01fc005007e 0x5601687a5002a 0x13a016c03f0f49) (w 0x5402c403f8ce2 0x16600a8a5a809f 0x7c41a84e112bd 0x2c06b885300b2)) (q (w 0x90202cc015109e 0x21342458a010f0e 0x20d4229805900c2 0x54427800b003e) (w 0x214a02dc7d3104e 0x54427805b007e 0x16e00a8164807f 0x20d42298c1f041d))))))) (q (q (q (q (q (q (w 0x209c155800b003e 0x21e00a884f007e 0x6143f3814116d1 0x2ab4098815d13d6) (w 0x1d043a58c09176a 0x21c35d86d10e2a 0x158c3df801d0022 0x122c3d288c70486)) (q (w 0x20fc02d881b109a 0x36401f82ab009e 0x213c33880610016 0x213c23e8059002a) (w 0x11f400f4015802a 0x154619403f8016 0x1efc00e80ef067a 0x138426f885316be))) (q (q (w 0x88c14d82750a2e 0x20fc08c83d10fa6 0x122c24188270f4a 0x2034030800b08fa) (w 0xfc41a83b7002a 0x19dc38b839e809f 0x118410d821d0e56 0x3f425440558d16)) (q (w 0xe842c081310946 0x3bc5d489ab150e 0x16941768735076e 0x2140058c1f109a) (w 0x4400a880d04ee 0x122c3d280d90f7e 0x18402787e708a6 0x16601f8835104e)))) (q (q (q (w 0xe1c02c8b0f0e95 0x1694057869700aa 0x209c2298085109a 0x20d40058c1f01b2) (w 0x203413b8061007e 0x4402787e7002a 0x4624587a50f7e 0x196402ac07b1159)) (q (w 0x214c3c588ea80b3 0x114c1578b5f041e 0x120c4138011107e 0x20d40058c1f08fa) (w 0x11c4ed4011807e 0xbc43d2800b183e 0x1f9c3e98015101a 0x13c245801106ee))) (q (q (w 0x1532008c03f106a 0x294098855103c6 0x1a1c21e84dd09c6 0x36414881190a12) (w 0x1dc44518061183e 0x18643b987450d7e 0x213c1db800b0732 0x53400a880d0022)) (q (w 0x1dac477863105ea 0xe6400a880d0c32 0xedc0058011109e 0x213a01fc005106a) (w 0xb61db8011005a 0xe8409881630fcd 0x15342a780f7068a 0x1ec2dc80370746))))) (q (q (q (q (w 0x1dc445186510a0a 0x13ec01682910c42 0x20340308c1f01b2 0x444278399002a) (w 0x20fc32f83b70016 0xe6464f402d807e 0xedc0058011109e 0x29dc008c02d10a6)) (q (w 0x5440689a30f4a 0xfe00e81d6805b 0x11e030815b0059 0x13e40682911529) (w 0x18c43c089110059 0xb600a880d05ea 0x1dac47783411865 0xdc24c87a51346))) (q (q (w 0x197c4fc85ff0bae 0x5440685a1089e 0x206c2bc804710a6 0x70c390405b8022) (w 0x1dd43a2868d0a3a 0x1db430e84df0ee6 0x4406c82910232 0x20d40168015101a)) (q (w 0x1860238853000a 0x20fc008881b152a 0x53441a405b80b6 0x1dac0238853000a) (w 0x216005805b007e 0x206c030848d107d 0xe32030c0850022 0x1b043888adb06ea)))) (q (q (q (w 0x23740e386970046 0x114c31886d5137e 0x23bc3918061104e 0x7422b803f0ed6) (w 0x1441a802d00b6 0x2c06c804710a6 0x560088015101a 0x54427801114f5)) (q (w 0x5629b89d48023 0x50a016c1f318b1 0x27d201fc5530762 0x2cd2023c651067e) (w 0xb9c03e405b80da 0x1f61a189f480c3 0xfba042cc430499 0x21e2cc859d0862))) (q (q (w 0x286a04ec091049d 0x23bc506409f89c6 0x1fbc13e87c6814b 0x2e63bb8c42815f) (w 0x2cca06cc17916d5 0x14b440640ef8ae2 0x29e32f80a681ef 0x24ca07cc04b08ed)) (q (w 0x6ac16b40fd854e 0x44629b8aca821f 0x26ea08ac2230f71 0x25ba092ca990512) (w 0x23541f84131839a 0x5362bc8b32826b 0x9320adc009109d 0xa5c5f489ef054a)))))) (q (q (q (q (q (w 0x9b20aec22302de 0x1d8c4fa41638542 0x22e44ab41658ca2 0x37407d416b8662) (w 0x2a4a07dc2c7059a 0xf6c4fb82cd037a 0xbc02280430db6 0x2b4456e8423147a)) (q (w 0x8643238649130a 0x451e402f8df6 0x1160f887808087 0x2d9a0b6cc7b0ffd) (w 0x44316400b8016 0x5e622b89b482eb 0xa8a0bfc4570c31 0x52c07e4185860e))) (q (q (w 0x61e23a8b3481fb 0x18fc4c9820903c1 0x175c1064189924e 0x7e437a41bd806a) (w 0x74e2d9863e8387 0x9320eac8d50bcd 0x30ba078c0f10636 0x27f20edcc370892)) (q (w 0x271c41f41dd875a 0x78e19e87f883c3 0x1ec28784710799 0x19642b685d11166) (w 0x7ce0f484ee83e3 0x1ca423180db0949 0x7d63c587230f1a 0x28e12d86b90145)))) (q (q (q (w 0x7de28b81190005 0x7a0fec8eb10a5 0x1843d241a7834e 0x1df43c086990916) (w 0x17543fc81a70fa6 0x20fa030c7e708be 0x71c34f41a783fa 0xfdc2bf80dd0403)) (q (w 0x5d431884a3094a 0x1e2c47787230c5a 0x214c2708453034e 0x1860308835107e) (w 0xf601e80db0175 0x1b2a05dc3270ff1 0xc28b878b15de 0x283424d88051536))) (q (q (w 0x13842298ab90076 0x18c40e3873f0e4a 0x214c3bd862d08be 0xa6c450403b907e) (w 0xb6401d87cd01b7 0x8ac392877b0c62 0x114c03087f90d1e 0xee41f885309c2)) (q (w 0x1f2c16c822301b5 0x184392877b0c62 0x138401d82c50d1e 0xee41f885308a6) (w 0x117c01d81e71069 0x36e22f81e68077 0x1e2c3c7874503ed 0x36c41a84e10c92))))) (q (q (q (q (w 0xee429883f0076 0x128c06983f50401 0x83c230862d0c62 0x7d439488ef0e46) (w 0xa7c324878d0f16 0x7c41a84e108a6 0x18401d855d0ada 0x7e41f885308be)) (q (w 0x23e400f80130175 0x279200fc0610076 0x196400f834300f6 0x7c400f403b803e) (w 0x1ee0cb803680c3 0xb9c31980f70021 0x1e044b980590ff2 0x1441a84530d52))) (q (q (w 0xf6437f40d3803e 0x31bc2d0859f0c66 0x27d4023816503d6 0x14b449c85cb09ba) (w 0x1441a852b183e 0x1644f640db8cb2 0x20d422980db01a6 0x18401d801f000a)) (q (w 0x4409d40d38fa6 0x1441a8453183e 0x1643fc80610076 0x3fc3d24061803e) (w 0x1fe4030852d0492 0xec41f80590916 0x7e00f80d316be 0x7a01dc7931019)))) (q (q (q (w 0x2e24302401f8906 0x325420640598b32 0x209a030c53b0a72 0x1124382401f803e) (w 0x1da446682b081a7 0x47a06dc7730e8a 0x9c455a40dd8566 0x1ffc41688390fae)) (q (w 0x97207bc7eb0f56 0x159c0af861b0e3a 0x224c06040ff851e 0xc4449b81010242) (w 0x306224844d0ce6 0x2b2080c1c71619 0xeac0a940ad998e 0x166c167863a823f))) (q (q (w 0x175c2d488ab085e 0x4ee1a0833f006e 0x22aa0a9cbd317a1 0x88c44b415f9912) (w 0x69e3c6864882cb 0x25b20f3cb1b0641 0x1724301415382a6 0x7d613389ee83e3)) (q (w 0x48a070c0e10e05 0x84456841238416 0x20c040887683ef 0x285c0ea4083930a) (w 0x17bc18541d58ce6 0x21e50980868403 0x1ae0358c430585 0x1762023c64f008d)))))))) (q (q (q (q (q (q (w 0x1654217842d01f2 0x54207cc53f0a7a 0x894128824d054e 0x842d3415185fa) (w 0x71c380875105f6 0x5542b188808043 0x17741d9840f0ab2 0x19fa101c5371952)) (q (w 0x195409d420f842e 0x54e32a81528277 0x242c10c8043005d 0x19f40dc8220805f) (w 0x10e58b83550d86 0x88c55e807303d9 0x110c03f819a8373 0x2fe423b41ed8132))) (q (q (w 0x14fc1af4211811e 0x7e00f8850842f 0x8ac3bb8907140d 0x1044201859a8437) (w 0x2be411485e2843b 0x7a110c537035e 0x72a004c47d0012 0x184c030401f8266)) (q (w 0x2e612380b880c3 0x1f5c42d828317c9 0x2442288110f56 0xa144bb879a8267) (w 0x72c44187cc8397 0x1fe415f81330c3a 0xc140d285d88267 0x72e02e846a834b)))) (q (q (q (w 0x11da113c009109d 0x3d4043422f999a 0x2407b885a810f 0x1fac026881081eb) (w 0x29a026c00917b2 0x35c40640a78b96 0x8c62018bae81ef 0xc6431d8b27157a)) (q (w 0x16a432a813b0b96 0x14f44b18bc88473 0x7440e6815f0b5e 0x172c00280f3063a) (w 0x2d4c11c85a90276 0x8c446a40f38caa 0x2d4c4c580f3062a 0x172c09d86550b52))) (q (q (w 0x8844a6803681e7 0x57e07988508277 0x4ea0e6c8710141 0x7340af413b8a6e) (w 0x168407b8227067a 0x213c2d081cc82bf 0xdc07b83430012 0x4ca0e8c0f310a2)) (q (w 0x2fc59a806700da 0x19c24e40918122 0x26ea05fc00900de 0x1f4c119828510f2) (w 0x127403982270206 0x2cc07280e708de 0x281c58380bf166a 0x143421c8521074e))))) (q (q (q (q (w 0x16342d085f903a2 0x184c29f853d0122 0x3dc1a98a1102be 0x242e580a701e6) (w 0x2e54229882e80e7 0x1aac3eb409195b2 0x1fe4434809110b6 0x158c2be8c6d170a)) (q (w 0x241a984890816 0x29c002883508fe 0x57c2d080f701e6 0x7942f28b750a56) (w 0x172c039865113ea 0x14fc59a80e50166 0x24650886130a7a 0x2444354861d02d9))) (q (q (w 0x8d42298aab0e6a 0x177a05fc009009a 0x24405f846f08f6 0x20d459a80b301ce) (w 0xd4c07980a7000a 0x14ac0af8a1101ee 0x163c29e853f0c26 0x17942e5865109ba)) (q (w 0x1cc328847300e6 0x33c07a40918b96 0x244037806700da 0x14fc29e80730bca) (w 0x29c07b8353000a 0x19e0af8a1101e6 0x244442789a30f49 0x3dc2d0862d0f02)))) (q (q (q (w 0x1be07988510012 0x27042cf8ba708ed 0x17940028b6b0c9e 0x8cc3894073811e) (w 0xd4c03981030912 0x1cc0e6885080e7 0x172c033806f109e 0x16ac2d080f301ee)) (q (w 0x19e004815f0b5a 0x8a41c089c1116d 0x57c03389d30be6 0x1f2a033c0050b5a) (w 0x18643b588ef0286 0x158c427835310a2 0x3dc57d838106fa 0x19c12f853701e6))) (q (q (w 0x27d4576406f8012 0x2e9c530857102ee 0x27040f481370052 0x14dc2cc800500de) (w 0x1be033825f0b96 0x4ec19e8b1115f5 0x85c57c83410306 0x19c2e5800500de)) (q (w 0xb6407c808680df 0xf8c1dd8c9d0fa6 0x3fc3f6407387d2 0x89c03988550f8a) (w 0x281c0258c47068e 0xdc26a843907d2 0x1fc244847b024e 0xd4c0028cbd032e)))))) (q (q (q (w 0x242be856313ea 0x1ce0cb83468097 0x3dc2fd813d0095 0x1bc03380f3014e) (w 0x12e2e589f50ca2 0x1852043c4250379 0x11dc130826511ae 0x3dc1a9807300de)) (q (w 0x12ac043407393ea 0x3dc1a985cb0b2e 0x27443f3408780ce 0x333463b87d31822) (w 0x21c309853d188e 0xcf4456847700fe 0xd4c0258073042e 0x1bc03380f301ee))) (q (w 0x12e00485cb13ea 0x166c30181c90379 0xe9c21684270afa 0x19c07b83530b96) (w 0x39c00900de 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1878069770197835800),(2,2089179),(3,220456510832658),(4,249),(5,1053969314787303480),(7,873801142919995547),(8,15704498285),(9,1144037462735388731),(10,129208119943351),(11,8560194574343392796825),(12,14093884488297558581339),(14,11275182137),(15,128654538793125),(16,117269826370243847596228660),(17,224855228514332),(18,3615971712745964191769),(19,25637667055),(22,16040706199),(23,69293757928318546660364353312410288152),(28,13020446739),(29,105563317608481),(30,1270046982769172501),(31,128108608413877),(33,520003631430117401962870302020495412019228),(34,209469180149881),(35,140203706278075),(36,1153060608600187068),(37,1148547110884720808),(38,105565331324985),(39,110513804484665),(41,1252017190694215701),(42,17181958331),(44,5192886189328821814446990990622888),(45,58639580774394002482086038),(47,1531270608053510173),(48,8523418180336443785369),(50,1878054926186668087),(51,17114702059),(52,1044962121035882659),(53,614082641943644588797381066901),(54,873797844385112213),(55,17114685671),(56,8744797139563191902377),(57,1148547111488905384),(58,7859231815839272812713),(60,98966449619093),(61,13826048174),(62,17114587319),(65,51509674117993261778587186935177207833),(66,64382458077957500022702242),(68,873798943896707223),(69,1044962120498880663),(73,27985944701),(75,140754603065503),(78,7158138430404091420820),(79,1585320401255800863),(80,206720400826433),(81,16926990841646643236995080),(82,229256563433501),(83,17114685665),(85,8458532399486750099253676028125234),(86,864783497633407033),(87,9371765736944067092537),(88,210021754331227),(92,8670929080880995778709),(93,12953509946),(96,8301976191606438830216),(97,8707903644818099069097),(98,210568691523649),(100,873801142920011931),(101,206720401080441),(104,69825498693712),(105,123709085458615),(107,2089153),(108,8486326532155280474265),(109,207266465456159),(110,77378373745322217379700889),(111,71939794175218853084512414),(112,22971952030670855738851349),(113,116558635663509),(116,886441843551989960257565425762),(117,1878117601235394584),(118,140204712927415),(119,9445804952208480411817),(120,9335047897981899915421),(121,17114833131),(123,2089024),(125,94911081208762367813697559),(126,869297544567791779),(128,490950638130667548),(135,8670816494189718904986),(136,15772475593),(137,1958111),(138,869298094457921684),(141,23576414872910430543773720),(143,140203236335782),(145,8301904131263823159449),(146,4612231011160864235561),(151,186923084324932),(152,1139534415615467691),(153,9298167925031744995480),(154,139103993168065),(156,61662338072320388378099860),(159,130857454854339),(161,15168192693),(162,1801489334609272867),(164,68727597793384),(166,9445804952206467145897),(167,8781713156155114889385),(168,7121285485099551572116),(169,140204712829115),(171,633902075722266875104602144944),(172,11476992165),(173,2072696),(174,8560329685081529950377),(177,100616656674969),(178,129208119910581),(181,8560329705973458935991),(184,918837140468826260),(186,25503285373),(188,8486258947371389780024),(189,864793391426117736),(190,36573806455467821767237657),(191,206723622436985),(192,69825498669088),(194,7527113854721564467354),(195,7342677937531519189140),(196,5192923323902411111642323863437464),(198,1878059873988960291),(199,93091752596224042141425684),(201,8523265057948307865764),(204,4685914399168258302005),(205,74961924220797439194628246),(210,842272647866065050),(211,28186763358),(212,8301904131263621832864),(214,8781713157804248031390),(218,628931575333132726761755623594),(220,76472085190970317695426713),(221,777516413555760094553181634597),(223,14020939695025690132525),(224,96725429056284504722128941),(225,8486376073401455673506),(229,4464521940136804917273),(231,4612172461069321281586),(233,1153060607593390268),(234,76473265967260062923104416),(235,1693479915003781176),(237,71939794143689258384621742),(238,1058470171139145923),(240,8264713368702391484507),(241,17114259514),(243,1058470170266607778),(246,381157461705111694155380141632488449941529),(248,8707921676262193103024),(249,100067035119783),(250,70126220951325229083672727),(251,115463853326510728799494191),(252,13020618931),(254,210023767351387),(255,1062978718501462174),(256,1139542113270898881),(257,581901641051496926143844900914),(258,9371765728147974070329),(259,114912455409822),(262,589330793883424378461810426024),(263,1787965339506991138),(264,1040453572264124569),(267,1071986469458370723),(269,129205167120535),(270,1071985918763180202),(275,120),(279,999907981947846809),(281,109959283810407),(287,52178446091567276756332043565258965045),(290,1071986469256953937),(293,636359820216208745114195214489),(297,4464580490232441970761),(299,8377521562812139998024433421180951),(311,7158165462447820128407),(317,58639580774394002616295574),(320,77379554490089513994952863),(323,4612231004015783510040),(326,69822587354719135307448483),(337,846779546229661850),(338,127008827957397),(348,12483723315),(349,4464494916889773056025),(350,227057674756187),(357,1878057675569782834),(361,129208119943349),(366,1769956439361036347),(370,954852741670437013),(375,93090424430653484034334749),(383,112163139592379),(384,140754468700341),(385,123153825914971),(387,112162871140533),(390,9445872500153563750569),(392,112163139592373),(396,140754468380845),(399,12215287859),(401,554663635604325655115828756628),(402,139644487065691),(420,139650863153334),(421,9445872488058130366619),(429,2089050),(435,3858478138927570461853956096910640642932310037),(436,12175328522440708546626),(439,140203236532417),(444,25503432812),(445,124808798470341),(447,210015244476447),(449,1058449279075770522),(452,6896229738623997239905925789351954),(455,71939794170716354579538089),(457,1062977067220328529),(459,8781690621113876734121),(460,126457259958377),(461,563016480854548509),(466,11363577185613537116185),(468,127007486189734),(476,139651869835450),(477,68727597441077),(480,1860040527677186101),(484,1135019818925662394),(485,122059818082454),(489,569511057762752311693304676501),(490,11437526296992921608230),(491,8781695141207789322393),(493,229254751731762),(496,572023680109650011),(517,77380034150473625606095024),(524,105565331071033),(526,1071980419862765737),(527,1396148323836420134),(528,572023679639838776),(533,1008876143640379483),(537,207266465456219),(539,572025879535534140),(543,206721072414841),(545,84628386424216047893815318),(554,31132976175410885589000222),(555,126455112474729),(556,218259165700130),(558,13624737989),(564,1071985367463542883),(565,544985588395606036),(585,986394981894955163),(586,1878101112252022866),(597,1071985919098577069),(598,9445804952208547635401),(618,1135030266232520916),(634,544992185331146793),(645,1711473424000327788),(658,71335294340409189943607457),(665,129208119910569),(692,1040445327000658083),(697,1400652473420890154),(706,1058473471284715696),(709,3615931166055868063782),(728,2761035),(734,6287802018472846797398943818203166),(735,114852638899395477320933406),(739,4095654622004349616158),(748,846779546430947482),(751,1071985917353828522),(752,1040432681274720425),(760,11806461178467112624176),(776,237501088940082),(794,563016481123041336),(795,7121289988698977624212),(811,140204712976577),(827,213859441066002),(829,216058464321554),(830,216059135492124),(832,220457182003228),(833,224855362748446),(834,27985420396),(838,3547457),(843,213310356422684),(846,220457316237342),(847,490950638600290332),(848,227055728476210),(849,213860246470686),(851,217708537167902),(854,3542202753600092225566),(855,3219733),(863,3514649),(865,3219739),(870,3219749),(875,3219755),(882,3416373),(885,3547445),(893,3416379),(894,229260255010881),(898,13826007223),(908,3383607),(910,3088695),(913,3416411),(930,3514721),(932,3383655),(935,1144036913785028782),(939,105565196853305),(941,923343489412317364),(942,1414166021082095642),(943,4686017983609559326745),(944,990909029634605204),(945,129758144512175),(950,544988887534542873),(951,1071984270166769859),(955,15772180658),(956,15772065955),(980,7527113854721228750996),(993,131407411994782),(1022,8634112156673470488634),(1044,14094456515277746765908),(1072,98964167204921),(1075,864791195288543289),(1076,1116998272919437369),(1078,1148547663123751107),(1080,25301065836),(1081,215509513912350),(1091,2878034374362090684444),(1092,139653682085999),(1094,15168192699),(1095,139101912670395),(1097,13825794206),(1101,100066833408057),(1105,3481959),(1107,37783396357864705432633369),(1110,17114448059),(1115,129208120066218),(1116,16040911006),(1119,12482699315),(1120,1153060608667033781),(1122,77379960363497330633670832),(1126,3383679),(1128,25301082222),(1129,3416405),(1130,139101912703165),(1132,27918278712),(1133,544757999817130445397331189810),(1136,11584848044704527695914),(1137,210022425419879),(1139,27649843256),(1141,210015244525659),(1143,3416445),(1146,16980287681),(1147,127008492773526),(1153,25301082206),(1154,69827109306424),(1157,25636626511),(1158,1144036913784996014),(1160,3449209),(1162,140754468438177),(1168,140754603008207),(1169,8781695141208057634985),(1171,16980484252),(1172,9445872504002122948784),(1174,139102986444981),(1175,11363446581224343371796),(1177,869297544769216676),(1178,140204712829109),(1179,9445602263833614033056),(1182,25703719020),(1185,1071985919501590726),(1189,8523224525002509672598),(1190,127558852821199),(1191,69827109388382),(1193,206716306726967),(1198,1153060607593291933),(1203,70126220762173494508462216),(1205,139104127525077),(1206,140754468643004),(1208,93090424327067394069930009),(1210,4464580486933705564185),(1212,11363739320698083385380),(1214,1396146674501853206),(1216,13208440772759567261734),(1218,1396148323836420118),(1233,206716306726937),(1234,1071986469458731210),(1235,210562181644356),(1238,93090424309049696622772249),(1239,5030565002197725974164590453653668),(1242,563016481123401784),(1243,572025879535648862),(1247,544992735221399620),(1248,102266125508775),(1249,8781695141208057520291),(1250,4686017990757257560120),(1252,140204712976609),(1259,1720568580225638479),(1260,4464580473187998277668),(1262,10182981076687983411221),(1268,140204712902839),(1271,70126220951325229083672742),(1274,17114587310),(1283,106664910143639),(1284,210015244525599),(1285,11437481256048577101871),(1286,208915598319645),(1287,71637488735172821102379162),(1288,15906726044),(1289,1058458075168858268),(1290,16040943774),(1292,25569468472),(1300,71939757146614470708412578),(1301,100065759666233),(1302,1071985919098699932),(1303,1071985916481134748),(1304,819747501359702073),(1305,7859182271295569412253),(1307,25637666926),(1310,6287821823396858951391669190328338),(1311,139103993340097),(1312,1878054926186668085),(1314,1008921229187940551),(1318,208915598368797),(1322,1878059874593038386),(1323,109962438058089),(1329,213860716535842),(1332,25637412991),(1338,15772082339),(1340,544982287914541075),(1342,20106297634198736015212106583418060828),(1343,1396182408629755926),(1348,1139540462862434485),(1350,563016477834674229),(1351,92367097372725),(1354,1646616),(1356,229256563482677),(1358,1878059875398467634),(1359,1053954476615459010),(1362,1843224),(1363,15101321390),(1364,9445804952206936907949),(1365,1558297154224300058),(1368,1720444883556851791),(1369,100065961246871),(1371,1022569605315196523417243631641),(1372,1531273906789720089),(1374,139101912670389),(1375,138554371817629),(1379,1139541563380875466),(1384,115463853326510728799469615),(1385,4612231013359887515701),(1386,186923084324884),(1387,4464494904794943995929),(1389,856739739813442738857416294421),(1390,115463853326510728799469599),(1394,229256563531829),(1399,210015244001311),(1403,1071983720075288745),(1404,1062978720179380399),(1408,139104060448988),(1414,490950638130528284),(1417,8781708652003919814830),(1420,544992183452057641),(1421,13020602547),(1422,9335115478366401601705),(1426,127008761045161),(1428,16980385979),(1429,105565196886077),(1430,16980385973),(1434,7158138430403755819156),(1435,207270828261501),(1436,140753327751343),(1440,1035952722691031239),(1445,210015244574767),(1446,208915598417949),(1449,140754468823260),(1450,126457461932231),(1452,1585326998728319008),(1453,1139540462862295221),(1454,9371810764144247578657),(1457,1720444883556900943),(1459,68727597793336),(1461,100617462005913),(1462,1585336894333083728),(1464,563016480854605880),(1471,1135030266232471725),(1474,102266796671027),(1477,123159329726664),(1482,4612231011161266937912),(1491,119860459299015),(1495,8781713157803979784364),(1497,71335294344902343740719266),(1503,1067454278904684692),(1511,14093884487747735240734),(1514,6936804533563976655011),(1518,8523224525002509721750),(1519,71939794188730202393526444),(1520,58639839042330630196314265),(1523,8523395661787611512982),(1524,1040432131384615062),(1525,17114652855),(1530,1071983720075387046),(1531,9371954865034578108441),(1541,13872496535614242856985),(1546,986394983572717723),(1549,7121267470700773654676),(1551,15705358435),(1552,100067638714425),(1553,128658296529007),(1554,1062978718233215151),(1555,7859182273494592667801),(1560,1144037463138140328),(1561,208920095703165),(1567,13872816334623797616744),(1569,959373385405841557),(1571,106663500767381),(1573,873798943896756372),(1577,995395035397914781),(1584,15168102581),(1586,8707903658013849297071),(1589,15503630499),(1590,8597029514596345782420),(1594,27718041710),(1596,12214296627),(1599,846777347407683748),(1601,1058463023441027221),(1603,25503309949),(1605,959372836052836505),(1609,13872816333525359730792),(1610,873797844385079445),(1614,68727597760572),(1616,229261060817021),(1620,13826007227),(1626,1058448728917385385),(1627,208915598319661),(1630,128108004450454),(1633,810731503931039785),(1638,106663500783767)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2d040e483cb0c05 0x19c2cb859b175e 0x21e2e588ad00de 0x2e9c01483ff0419) (w 0x3dc1a98005010e 0x1cc01b810900ce 0x21e2e589f50096 0x4240438cbd0af9)) (q (w 0x27d40258073006e 0x4ca025c00900de 0x333462382c1049a 0x180c327857d197a) (w 0xfbc1e483ff1672 0x79461286130a7a 0x1419f87630686 0x3dc1a980f3014e))) (q (q (w 0x172c01881ad00de 0x24025803500ce 0x8cc4d18a948063 0xb843c08c9d1222) (w 0x21443fc884b1866 0x3dc037822706a6 0x1bf446c404b81e6 0x3dc1a9886910a2)) (q (w 0x12c19e822701e6 0xec28e40738012 0x62c301843b107e 0xc1c0b8824d18da) (w 0x1dcc3a2822506a6 0xb540c3403b8c36 0x102410e80878872 0xcfc01b803b0806)))) (q (q (q (w 0x1340188341008e 0x8cc07b835308fe 0x320c053847b044e 0x85c03982250eee) (w 0x12c19e85cb00ce 0x27d404380368077 0x11742ef8407035e 0x11ec01d846f072a)) (q (w 0x85c1a087771906 0x1cc11285cb00ce 0xf1c1bd403b8096 0x11e1f184130872) (w 0x934636818b0c05 0x1b4183822502e2 0x85c44680470056 0x1cc65a85cb00ce))) (q (q (w 0x3cc26a80310096 0x162868005014e 0x109c23b8ccd0939 0x29c2868005088e) (w 0x172c033804b042e 0x21b40ee40058012 0x12c45680050a7a 0x62c122400580ce)) (q (w 0x31b412682510a3a 0x2dc43b982d90e8a 0x215430e81190732 0x320c02687a71082) (w 0x11fc23d803b0eee 0xcf40398225000a 0x172c01882270096 0x3cc05380f706a6))))) (q (q (q (q (w 0x1872002c06f00ce 0x2544a5403190c2 0x654159801a8077 0x12e004857c808f) (w 0x19d2033c0090939 0x24160406f8012 0x21e00489ae80e7 0x1aa048c0090335)) (q (w 0x240f6406b8012 0x109c1e583b48013 0x184c2f040a788ee 0x1862059c5711246) (w 0x12dc41a40bf8aca 0x2fd40898476819f 0x2f7430981f90762 0x12cc41a40e582de))) (q (q (w 0x39604780e481e7 0x89a059c8b90165 0x1442940f59842 0x39615080e481f3) (w 0x4e200bc579002d 0x19b418640ff854e 0x44e29c8bf48207 0x6e2093c53d03b9)) (q (w 0x8b401d41338532 0x4de01487a88077 0x89a09cc26503e9 0x15bc0b5413b8196) (w 0x57e13981f6827b 0x20d20b5c74904ad 0xfb441a416d87ca 0x5de281883482e3)))) (q (q (q (w 0x20d20c1c3eb1069 0x12ec41a41878972 0x65625e88348317 0x20d20cbc4bf1069) (w 0x13cc41a419b89e2 0x6e627b8834835f 0x20d20dec5071069 0x130c41a41c9898e)) (q (w 0x3360668834839b 0x20d2063c0c71069 0x131441a41d18992 0x7a6260883483bb) (w 0x20d20f6c3e71069 0x305441a41f58926 0x836258883483ef 0x20d2110c4af1069))) (q (q (w 0x127c06a4229896a 0x8b624f84d681ab 0x4e2118c49f0a21 0x7bc5b5413984c2) (w 0x16dc18d815c83df 0x14cc0618bbf0056 0x5cc4f7415d852e 0x16cc1e442358a76)) (q (w 0x93419c80c302ba 0x14e4152803704de 0x9a41d481390212 0x30e2b78223046a) (w 0x18203ec07d13d1 0x88c14c808917ba 0x21ca044c53b0a72 0xb1c16682dd016e)))))) (q (q (q (q (q (w 0x2245038090816f 0x19ac46041398a72 0x8d633580ee82bb 0x18ec31c81c911a9) (w 0x6f40bb80368473 0x24403f8442837b 0xa940de80908477 0x7dc09b81a5192a)) (q (w 0x7440e485390056 0x2d6c1128c6b0c2a 0x6963358238826f 0x906504890b10e5) (w 0x7e2ec82a3003d 0x69a121c1c90055 0x7dc59a424589c2 0x90e0e88242848f))) (q (q (w 0x11e10580470325 0x1ae0fc806b07a5 0x8320c9c37d153d 0x22e20fcc0cd0372) (w 0x65c0154249823a 0x7dc10641978316 0x94656a8194849f 0x8a212ac1950441)) (q (w 0x235406e4257818e 0x82c58e85b3124e 0x5b4110425d8cd6 0x60c0d7822084bf) (w 0x19ac18b80dc835f 0x145206ec20b124e 0xaa130c6450726 0x98e2cb84ab02da)))) (q (q (q (w 0x169c526811b16b1 0x1a8c31681c70042 0x882010c6830eaa 0x10a41eb426589ba) (w 0x9b60c18ca884cf 0xb5a137c5370b2e 0x9c6309853d03ee 0x270a133c3b304cd)) (q (w 0x14f42cb42738a76 0xe3c4d2427582e2 0x42c08280f284ef 0x82c30488c50812) (w 0x9d451781f681e7 0x6841664105818e 0x7de0b6859c8343 0x184c29f853d0109))) (q (q (w 0x2c6c5ea8c42810b 0x16b429283708507 0x62c0cb83110412 0x8260c182208317) (w 0x764110834b0419 0xd320ecc6390c7a 0x9a40c8810903ca 0xa443d2416782ce)) (q (w 0x89c23f8191901a 0x88c0a5816683cb 0x11bc03b892682cf 0x1924475826484d3) (w 0x214c30e8769119a 0x1904134845d107e 0x20fa132c22703ca 0xa1642982698842))))) (q (q (q (q (w 0x99649a847904c9 0xc944758b5d0a2d 0x1dcc4668745107e 0x89c0f2861d0ed2) (w 0x11fc13284cb039a 0x1e62132c47b126a 0x1ab408c81170086 0x191c4858aef03be)) (q (w 0x2fdc3d740438c92 0xd5c1ac80430513 0x1dd437d88cd0d1a 0xfcc16c876b0ed2) (w 0x79411384790c3a 0x20341328309157a 0xd6405882888087 0x1da43ba88cd0d1a))) (q (q (w 0x11e4113861d05b2 0x2034132804303ca 0x2852021c47f126a 0x8a4082c105019a) (w 0x1e43b041e582da 0x1e6106822108fe 0x1374132c7571209 0x89c02181cd00f2)) (q (w 0x99423c830310a6 0x11ec42982270086 0x2ce20a9c15300f3 0xe5422888db12d6) (w 0x1d6c449811f0226 0x248404b834705b2 0x1f4c32a85d112da 0x2fac5c284790eae)))) (q (q (q (w 0x25e0a9804300f2 0x1db400386b313b9 0x116c25080b50256 0x25e411e875d058e) (w 0x1b9437d82cb07b6 0x8ca003c2db0426 0x1dac30d813b0912 0x1fe4425883f000e)) (q (w 0x1d5c04b8c1f101a 0x10c1ad87d302a6 0x1f403c845f08f2 0x89c03c800500f2) (w 0x10e10a820e800f 0x95203cc007104d 0x8fc32340978336 0x1662b88058816b))) (q (q (w 0x47e2d481951601 0x4ae23b84851565 0x25c106848116aa 0x1d6c0e9413b8336) (w 0x54c0c9812a82a7 0x6540cd8097041a 0x68204bc669165a 0x1a9c1ed84590942)) (q (w 0x20ac3fa85c10432 0x22fc1ed412b8df6 0x2da095c12b08a6 0x209c3fc881b04a6) (w 0x2b442b18bcf0b12 0x4ac305860d0156 0x1924485837f0b72 0x1bec46687190c8e))))))) (q (q (q (q (q (q (w 0x9e42a1876b0ed2 0x3d430e8481101a 0x25c0038b2d0fce 0x1ff204bcb2910a6) (w 0x20a4323845300ca 0x1963b58769119a 0x28f205bc1950275 0x13ac11e864700ae)) (q (w 0x1bbc3c586e309d2 0xf6c350819905b6 0x268c22987d30ff2 0x3d460f8065104e) (w 0x1c596880d170a 0x1f9c04b80b71652 0x2b445e7405790a6 0x196466871906fe))) (q (q (w 0x19a45a981310091 0x16a42e485370b32 0x5aa04bc0570093 0x152c2a4854708b2) (w 0x96c12c86a702c2 0x191c485837f1696 0x196466871900ca 0x1f9a095c0f511cd)) (q (w 0x2ca45c2812b00ca 0x15c59680f50afe 0x89c4298097016e 0x1960cd81d880af) (w 0x25c204bc669032a 0x1fe43e987a505b6 0x1d5c30e876b0dca 0x1624163412b81ca)))) (q (q (q (w 0x191c16d82131482 0x233442687f90fa6 0x324c3b587690df6 0x209c229812b14ae) (w 0x25c596880d0902 0x15e02b80071652 0x1fe2095c45300bd 0x307c018876b1482)) (q (w 0x2cb441387d308a6 0x2ca404b8057000e 0x12402bc853101a 0x191c0ef85f08093) (w 0x25e3fd87d5179e 0x84c16d81bb12f1 0x1fe409dc7d30263 0x2d2c55888730dae))) (q (q (w 0x1a3408f837f012e 0x1dd437286fb119a 0x15fc018876b0ed2 0x15c0248b29165a) (w 0x1261138853101a 0x20fa02bc3090c75 0x8ec3d240978092 0xbbc02f411f8422)) (q (w 0x54e0e4825e80bf 0x5ae18083190485 0x283a0c9c08915ed 0x4dc1848927018e) (w 0x4e430a413798d6 0x24209ccc6b0446 0x2614017807f0132 0x1dac3b488cd0e32))))) (q (q (q (q (w 0x254c3b48c7500ff 0x4e43fc87e704f2 0x4de0038049026e 0x70451e800114f9) (w 0x1da438c87e7063e 0x1b9402f87750d1a 0x18743b588d30fa6 0x47c0728c308003)) (q (w 0x170400487a50002 0x1f4c27384e509ba 0x209c30e87730d7e 0x18743b488cd0c8e) (w 0x1c42681370eae 0x25c27384dd0092 0x12241cc4001901a 0x268c30c87a50013))) (q (q (w 0x444488d100bf 0x60248303101a 0x240a062c0c50c91 0x224630411f8002) (w 0x268c30e87a50eae 0x203400080c5023e 0x408f805e8003 0xf45554001901a)) (q (w 0x214a01ec72308c6 0x23aa000c2270002 0xf202fc453134e 0x1b1201ec45311a6) (w 0x128c01e83dd0086 0xd2201ec72308a6 0x5b454481d104c6 0x16a42e48537158e)))) (q (q (q (w 0x72450940438002 0xc245ad85d903a2 0x1862062c5a9020a 0x15143f383d50e3a) (w 0x464017411f8a92 0x7ec38c868d06ba 0x254c58c87690eea 0x2d2c35186dd04f2)) (q (w 0x6dc3f384e709ca 0x54c54481d10056 0x191c2d484dd18f2 0x31441f884b0ff2) (w 0x192402480430002 0x2843b58769119a 0x7441274043901a 0x2be410b8263121a))) (q (q (w 0x16a42e4853704ea 0x23843e840a18002 0x17c43e440c58fee 0x2f3c50581df0fba) (w 0x1d5c32380c51412 0x139c03f40c5970a 0x137440587df0fe2 0x2843238649018a)) (q (w 0x172429b8599033a 0x42d4857f0a86 0x1c64466876b0df6 0x18743ba868d0ed2) (w 0x1c02480430eae 0x223c0d5827080ff 0x7440e4802b04c6 0x137413a8217049e)))))) (q (q (q (q (q (w 0x16a432386490b72 0x1d5c30e8769119a 0x1f22050c0010086 0x47c09883db0b7a) (w 0x171443987f90dae 0x191c504890b1096 0x23343b586fb0dca 0x2e1430e87690e32)) (q (w 0x209c4068757107e 0x1c021807f0142 0x10e000857f0092 0x1fe08b82df06b1) (w 0x95a021c04310a5 0xdc015818303a2 0x223c16b833b0356 0x792050c3390456))) (q (q (w 0x16a408280a10392 0x14cc0b280128143 0x45e0a98a88818b 0x4643d3813301b1) (w 0x77c0e4877906ba 0x282426e85c7022e 0x1a3432486471216 0x18743b48775119a)) (q (w 0x16a408b40d98afe 0x244a741198392 0x1e9c099811909ba 0x36414782910f82) (w 0x402185a902ca 0x3143fc4009812e 0x2d432440c58142 0x3143ea87fb05b6)))) (q (q (q (w 0x1da437286fb119a 0x243ab861d0ed6 0x402180a10092 0x53c22b400980f2) (w 0xb3409685510ac6 0x2f41c4839d043e 0xe42958477014e 0x6dc3bc8615140e)) (q (w 0x1b0c0e881c90056 0x16e4439811704ea 0x1fc5a5890b09ba 0x1fe432486471412) (w 0x1bec45188cd0d1a 0x1dc43b4877511a6 0x2842d4861d0ed6 0x8a2024c2230a86))) (q (q (w 0x5c5ef8a15020e 0x46426e894f0732 0x4cc01481c902da 0xa3c14887bf0f4a) (w 0x10c05085a90092 0x150c03c80970002 0x1b5c09d40178012 0x23343fc8b4b0482)) (q (w 0x1dac3b486e50df6 0x25c00480170062 0x402180a10afe 0x26113880d10a6) (w 0x110200bc41904d1 0xdd420b83df0b62 0xfe41de87230946 0x3444a7805f0f16))))) (q (q (q (q (w 0x25c22984e111d6 0x42bf8007104e 0x611388530012 0x249c62980e7003d) (w 0xc04184822500ae 0x2ac01f84688013 0x307c1ea85d102aa 0x1dac3b483db0e32)) (q (w 0x114c13c821912a6 0x1fe440688270fce 0xd6c00386550012 0x14000807d0002) (w 0x152004c2270002 0x272400040318caa 0x10e2298494807f 0xe62018c0310001))) (q (q (w 0x1dac30f80498902 0x2e14413845307b6 0xd6c0038c1f0062 0xfc00480010eae) (w 0x40768001000a 0x14c4be4007844e 0x63453c867b0d6a 0x11ac55c809f14aa)) (q (w 0x114c41f884d0fce 0x1da438c876b11a6 0x203430e87730e8a 0x1c3e98757063e) (w 0x41ad80790012 0x2018c001000a 0x2a7201fc03117d6 0x307c26e83c1007a)))) (q (q (q (w 0x27c00289e9109a 0xc43e9883f1096 0x114c3b987450ed2 0xfc30e876b00f2) (w 0xd6c00380090eae 0x6113880d0002 0x330c3df4007947e 0x41978aa68013)) (q (w 0xf60938ca88063 0x82410680cd006d 0x2029c1bd007f 0x10c4134055864e) (w 0x17242d480ee8087 0x11a02bc0010cd6 0x6c4b340478282 0x25d202fc29d01ca))) (q (q (w 0x554023407988a6 0x1bac20f8047874a 0x15c4392872f0e32 0xb8c0cf857280ff) (w 0x19dc0aa8697083e 0x28c10080810ab6 0x9441c583bf03aa 0x15c403f84650256)) (q (w 0x17422980010206 0x253403c8037023a 0x15c42958535164a 0x1742298465070e) (w 0x206000810300fe 0x18442c586eb008d 0x2c9455340478ae2 0x114c023852b0102)))))))) (q (q (q (q (q (q (q (w 0x94403280010206 0x17459487f900fe 0x1e9418f87d31036 0x15c33587e7109a) (w 0x82c2b8805f01ea 0x40818485044e 0x2572023c479104e 0x8e42da89270486)) (q (w 0x1e940e587d280af 0x19ac02b406581ea 0x17c03280578002 0x196000820b0ae2) (w 0x2e2c45c828501e5 0x19406e825d046a 0x17c07a86570cd6 0x89c000820b0ae2))) (q (q (w 0x24202fc827008e 0x81a032c1090216 0x19445c8607072e 0x19ac02f84890756) (w 0x11c2b880010416 0x1daa023c00111ea 0x2dc07a861f0086 0x1c1138399183e)) (q (w 0x10e02380010206 0x1e943e98c0b1035 0x307c1ed876b1096 0x15415c405f88a6) (w 0x4113810300be 0x10c0238007104e 0x1c0ca81d8800f 0x433580430062)))) (q (q (q (w 0xc606b8000800f 0x424288f5000d 0x4d2021c067000f 0x82c2bc866b1252) (w 0xc7c01240558002 0x9660f87d30f4a 0xdc40868181107d 0x82c3358025053a)) (q (w 0x209c02380070002 0x15e4335892911aa 0x10c02a80010416 0x19ac0ab814c804b) (w 0x17e000820b0af2 0x19661188d10195 0x235401282430c79 0x82c2bc866b1252))) (q (q (w 0x15402f85b50002 0x214c01880470086 0xe6421540258062 0x406e81a48087) (w 0x154021815a80bf 0x11c003802500be 0x782021c03110a6 0x461181a50732)) (q (w 0x122411380470086 0x1c000802501ba 0x447a803110a6 0xc4c48a8936800f) (w 0x1e00380010cd6 0x4193807d1862 0x309c5198188804b 0x10e00083130cd6))))) (q (q (q (q (w 0x57407884110459 0x4335816b125a 0x9411182950086 0x307c07440258002) (w 0x1f9c13e82848087 0x9402b80070f7e 0x295a012c2270062 0x1f4c41380790902)) (q (w 0x12143d28025000e 0x23d41138057004a 0x60128b2d0002 0x2ec595400790a2) (w 0x44145863515a6 0x9600088510f4a 0x43fc8a9910a1 0x295c30f876b002a))) (q (q (w 0x120401285330012 0x23bc0ba40098fa6 0x9630e80158ed6 0x2407a803190a2) (w 0x80c3fc40478002 0x229c56b880d05ce 0x21443d287e7063e 0x1f4c00480f5008e)) (q (w 0x2611388270002 0x22023c0030ed5 0x11c30c4009890a 0x1561c5817c808f) (w 0x4a44c0869f1369 0x26b417b869714c6 0xa2c428860f031e 0x41202bc00100ba)))) (q (q (q (w 0x25d202fc0c71422 0xe6c425805500ae 0x1dac3b888a30dca 0x21441cc881b0c32) (w 0x214c2408aa50002 0x78a02ac0090fa6 0x73c3e9831f0426 0x1460f88510022)) (q (w 0x4004805506b6 0x9ba004c227104e 0x2d2c08d40558b92 0x119c088805d1096) (w 0xff45ac80db13ae 0x15fc07b869f10a6 0x18c40ba862d05ee 0x23bc05288cd0e8a))) (q (q (w 0x1da43b983bb11a6 0x214441f861d0ed6 0x209c00080090fa6 0x1f4c1458a9480af) (w 0x10a4328405780ae 0x1984105840b0c0e 0x1f9a03cc5710ba2 0x174193811b02be)) (q (w 0x2d6406d89d708ce 0xbdc34f88530716 0x18c4316857f000a 0x233438c874502ea) (w 0x1fe446988ef014a 0x1dac3b48773101a 0x206c30e83bb151a 0x15c428883f0fa6)))))) (q (q (q (q (q (w 0x2ca004c0010012 0x2a6405d405d8662 0x17442580bf0ed6 0x21443e9881b151e) (w 0x24135875701ea 0x26413800100ae 0x89a02bc29d00b9 0xeec42840098012)) (q (w 0x1124654405d901a 0x233423c80b080fb 0x2430d807f8ed2 0x2040888a568103) (w 0x20600088510022 0x2460008b6710a1 0x24204bcb2b0c69 0x982040c8530102))) (q (q (w 0x1dac477862d0b42 0x1dcc3a28769119a 0x161452289428123 0x168400881f10b92) (w 0x28623c8008813f 0x20fc27080910c39 0x214c428820b0142 0x20600080810ae2)) (q (w 0x214404083bb1019 0xfa040c0010fa6 0x9bc57c87c30372 0x1fe44da85a10022) (w 0x61c2468a57024a 0xfe00087bf10a2 0x1562d080550021 0x1da446685bf0c8d)))) (q (q (q (w 0x214430d876b11de 0x1544da40918002 0x295a02ac00110a2 0x4c3fc805508f6) (w 0x2404087d3007e 0xfe0b8859e8027 0x28423d809f16cd 0x4c42885710416)) (q (w 0x165a009c0010012 0x17202ac5ff1716 0x4e00087d30026 0xc200ac0150c35) (w 0x4e00980050002 0x33a018c09b14fd 0x2060de805d8306 0x26e02f82a31952))) (q (q (w 0x28e0b884dd019d 0x2960f485ab03c9 0x104031803116b1 0x18b427a8147125e) (w 0x1dcc3a286e5110e 0x1b3435788ef141a 0x2b7434e814510e6 0x23345b18b4b0e32)) (q (w 0x186c3b583db0ed2 0x2762018c00110a2 0xc417b862f038a 0x2422f87e7063e) (w 0x23bc009884b0fa6 0x4428861b0ed6 0x271427380908063 0x1064298889109a))))) (q (q (q (q (w 0x19ec01c80a30c91 0x2b74297853110e6 0x1f9c18f80311696 0x17c19382ff0706) (w 0x1c640048041014a 0x1f4c3b58a990ff2 0x186c3b488cd16c6 0x214c42880131096)) (q (w 0xfec5b640318002 0x18b465b80190d3e 0x23343a28a0d0062 0x1dac3b4877311de) (w 0x4c42587d30c36 0x66000885110a6 0x2400c847b0465 0x4e009884b107e))) (q (q (w 0x23640008ae510a1 0x28400987d3101a 0xde200cc0d70027 0x6404b40318002) (w 0x214400980050022 0x43e240138002 0xe600088128033 0x1ba020c0010fd9)) (q (w 0x455f40638002 0x60008b7e80df 0x165c02a8b8b00b1 0x1562e4853715f2) (w 0x181a009c013044d 0x19cc105857100fa 0x17340ed40598b92 0x774015407d806a)))) (q (q (q (w 0x17c13680ce8123 0x159c2b287b6812f 0x2540ff8a068143 0x8845aa817108ee) (w 0x1e92051c19b035e 0x2423f80130516 0xe9c38240098fa6 0x2600482268027)) (q (w 0x2ae0fc81af006d 0x3ea058c36906cd 0x8dc00440b38346 0x212c4718852816b) (w 0x7a40de825f016f 0x241118075065e 0x52c05c40bb901a 0x31fc12681750012))) (q (q (w 0xa5c1118b7105b2 0xe6430d876b11de 0x306a05cc00908f6 0x88c53a87771886) (w 0x20fa05bc0b70012 0x203205ec853048a 0x75c3b488cd016e 0x2e543fc40b78172)) (q (w 0x1c05b80b908ae 0x1b0c36b80b2816f 0x26144398161037e 0x2d8c5048219083e) (w 0x212c41f87e71696 0x1c6446686fb11de 0x15fc30d876b0ed2 0x19442940b390a6))))))) (q (q (q (q (q (q (w 0x11fc05b80b300cb 0x2cc23d83988167 0x11e400387f9050a 0xbc16580828167) (w 0x1f9c51b8219083e 0x10e2017c37f1562 0x14408a40838306 0xba433e83fd08ce)) (q (w 0x2d8c5b8887305b2 0x2d2c5b38a4d1412 0x234c425883f104e 0x1dac3b488cd11de) (w 0x2405987f90c36 0x2e650a80de816f 0x2e205bc0b710a5 0x6f42d08477012a))) (q (q (w 0x158c05e8b6702ea 0x1dac47789110732 0xe6410580130c3a 0x187205bc32f016e) (w 0x2de05b80b9966e 0x14fc2cb81830e09 0x2414a82750386 0x2fc2e68704817f)) (q (w 0x69c0ba85a109c2 0x2444429883f16ce 0x2dc0eb876b11de 0x75c3b588ef1866) (w 0x28a05bc007016e 0xa542d080110316 0x28e24080090ce6 0x16840088a150c09)))) (q (q (q (w 0x34c3398331018b 0x11841fe8886818f 0x114c1bf82eb05d2 0x212c05186311562) (w 0x1dac47788d3136a 0x186c3b488cd1696 0x214c3fc88271096 0x28e05b80b30092)) (q (w 0x20343fc80491729 0x28e00380b70146 0x2ada05bcadd0d59 0x16ec318802108aa) (w 0x28245b18219083e 0x1f9c51b88271696 0x212c429883f0ff2 0x23bc46687190e8a))) (q (q (w 0x18743b587690ee6 0x2d41a980a30166 0x18c40708ad48043 0xa0406240b3816a) (w 0xa9c10580c10316 0x2d600486730022 0x1924568890b016d 0xbc10c88cd0e32)) (q (w 0x1dac3b488cd0e32 0x214c3fc87e70c3a 0x28c01085131096 0x1f02010c0070172) (w 0xbe050881d0ad6 0x18d2050c0d70041 0x443fc880d05c2 0x8601080050142))))) (q (q (q (q (w 0x1a050c0470f3d 0x22409e40218042 0x4440ba40a38012 0x8430e876b11de) (w 0x1dac4778030816f 0x30600280248063 0x2420e82490351 0x5bc14b80c2818b)) (q (w 0x59400440c38012 0x346477850a819b 0x5c42b881f3116d 0x1de40f38113027e) (w 0x242e48537019a 0x2b4456e8bce819b 0x8206cc7e70432 0x172413b40cd819a))) (q (q (w 0x224c64a8c4a81b7 0x3760048b6b02e6 0x26d206fc9110179 0x37c30d40e194ae) (w 0xec2b481ac81d3 0x14dc2cb85990366 0x19cc0698aa918ca 0x1724066829501d2)) (q (w 0x8406d8a5701ae 0x36201dc009016e 0x1da438c88cd0a86 0x15fc3fc88530c36) (w 0x2dc06d8a570076 0x27201dc02101ae 0x4fc589803700da 0x15c4592894d04e6)))) (q (q (q (w 0x2450885c90a6e 0x2dc01d85a101c2 0x28640ba80b90042 0xee00880d08043) (w 0x1a036c36f00f1 0x59c50340218042 0x2fa407281130036 0x1e6004829702de)) (q (w 0x311a041c5cd0105 0x10140f680ff05ca 0x82c301843900de 0x5d204ec0090106) (w 0x2742dc8c750ef6 0x25401b84470106 0xcbc23d81bd08ee 0x4e24480130af2))) (q (q (w 0x20e22385cd0c05 0x20c2d0893d03f9 0x1dec46681fc8107 0x20fc041809582ea) (w 0x1c1410585790026 0x5d410e825e8027 0x7d407f80291382 0xeb421a8c95166a)) (q (w 0x2dac047816308ee 0x88c19781bd0e0a 0xd4c05d80670012 0x1da4466876b11de) (w 0x2f400983990c32 0x4c1cc86191222 0x33c0738a108027 0x17340c180bf0412)))))) (q (q (q (q (q (w 0x23bc382817702ea 0xa6009817f0ed6 0x19e22b80df0c31 0xa2041c3e11049) (w 0x97a009c01300ce 0x2403a81e914d2 0x28a40f5803e8053 0x2458d81710c26)) (q (w 0x1940148779004e 0x32c1028769119a 0x24009802108fe 0x39c5088bde8053) (w 0x60c06782090002 0x8ba01ac03502ee 0x28b201fc53d1682 0x196067822101ce))) (q (q (w 0x19e0b88b55045d 0x2ecc309853d17c1 0x39c3188a1105b2 0x19c06782210002) (w 0x2a431b40018012 0xed40b684770622 0x14fc006803500ca 0x137400080270012)) (q (w 0x233447780291206 0xe6430c876b0ed2 0x23bc0ba88530912 0x12241cc86190ed6) (w 0x9e13f87e68003 0xa63f2827f0f45 0x11c23f808310a5 0x26424480010732)))) (q (q (q (w 0x600980211456 0xfe033803f00c9 0x11dc0468c870359 0xd401f800d076a) (w 0x13740ba8a370b72 0x1da446688531206 0x18643b588ef08fe 0x845188489005e)) (q (w 0x1f92006c0010026 0x3201ac7bd04fa 0x186405780350866 0x45188489005e) (w 0x1efa000c0210026 0x522006c7a50526 0x4024820b018e 0x2d41cc81488027))) (q (q (w 0x66c24284810036 0x9c050401b8002 0x121423c84810732 0x401080130036) (w 0x5fc00e88708003 0x600380010042 0x840bd804f0731 0x62000c0070002)) (q (w 0x2f9a009c039051e 0x23c52b894f09ba 0x15c051833116d6 0x402b800d0012) (w 0x2092006c8530042 0x1daa00dc003048a 0xb200ec61901d6 0x30c5f480790772))))) (q (q (q (q (w 0x23dc06e40278012 0x7bc1dc874f011e 0x40108027015a 0x352006c009001a) (w 0x325459a817700de 0xf5c3098603199a 0x99c034813f1286 0xcc2e983b3129a)) (q (w 0x22013c0090ae2 0x13744db402d84f6 0xec409f84770b72 0x92c205402d805a) (w 0x9ac01688b9027e 0x15c404f80270042 0xb6004820b0912 0xbe00481690519))) (q (q (w 0x9ac017802d000d 0x22e43b7402d8042 0xce046808b199a 0x2c6c59283b100f5) (w 0x82c013802d0c26 0x84135802f0066 0x121442980090ae2 0x111430140278002)) (q (w 0x9c515402d8ba6 0x102013c021001a 0x50a00cc01904fa 0x5d42e4806502e2) (w 0x240c21988ef09ba 0x2bc52b86190ed6 0x1224000826b00c2 0x9c01a80191462)))) (q (q (q (w 0x12140048021001a 0x3401080271462 0x6602d80088003 0x8400680010831) (w 0x522006c3330003 0x1c1cc80278022 0x1224000800500da 0x36010800d1456)) (q (w 0x401083331135 0x17440c9400d801a 0xec00340358012 0xd41cc86190ed6) (w 0x12240068001000a 0x6010800d0832 0x1dac2448a570c31 0x3400080131942))) (q (q (w 0x8400681910042 0xbf4112809a8003 0x137404b400d8012 0x4e0008853129e) (w 0x4c023801b1061 0x1dac48888ef02ea 0x325412340138c32 0x24112813f0066)) (q (w 0xe6445c802f0ac6 0xaa4091832d0026 0xcac24480991916 0x6e004800105fa) (w 0xaf42d0877b0c59 0x254010c0f901b6 0x4c41f83990036 0xcb464584890132))))))))) (q (q (q (q (q (q (w 0x417e82a90246 0x4a00dc0070012 0x2642448a57090a 0x400d832d1916) (w 0x2ca009c0070012 0x1daa00dc8d311de 0x172017c6190126 0xcec4a7803709ba)) (q (w 0x10da019c00100be 0x17fc06785b909ba 0x402f85ab02da 0x416c83070896) (w 0x16ac0fb40358012 0x6c41c1853f060e 0x164400c82628073 0x164c00cc59502e2))) (q (q (w 0x24341a780cf0212 0x89401a85d90546 0xe4004800100be 0xd6004800100be) (w 0x5d43c08911087d 0x419c80328077 0xfe29983990067 0xe640b7808913dd)) (q (w 0xab400082250ac6 0xfc01340418012 0xfe244804110a6 0x33c08485b90031) (w 0xa8c486834f0c8e 0x17c112802f0bb2 0x18643b488cd0002 0x17c01c40198012)))) (q (q (q (w 0x1684342402f8012 0xe6430e80550ed6 0x401780190832 0x11e01d803980c6) (w 0x4c244803f10a6 0x5b40c2403f890a 0x65c024c2290156 0x241128cb500be)) (q (w 0xfe01f8006809f 0x10402ac47f0039 0x15e244803f0132 0x5a00ec0990039) (w 0x214c02b803f0026 0x7202dc49900af 0x1064143401d8922 0x26400e8041104e))) (q (q (w 0x15c02d84910026 0x5d200ec007007e 0x18643b588ef0066 0x40178018807f) (w 0x1064338457004a 0x12244298a57007d 0xe4005403f803a 0x214c01f804110ce)) (q (w 0x15400e84890026 0x7404c848914ae 0x17c024400b890a 0x1a00ec009044a) (w 0x65c00e400b8016 0x419e803a803b 0x1c00580050026 0x4e14b80088017))))) (q (q (q (q (w 0x2201cc2a70011 0xc14004403b85fa 0x1261128008807f 0x2202ac24d0011) (w 0x24dc004405780ee 0x176499800880b7 0x22030c3070011 0x32d40044065810e)) (q (w 0x1a603a800880cf 0x22036c0710011 0x3f4004406f8bb2 0x1d6169800880e3) (w 0x2203bc1510011 0x21400440798506 0x2600f800880f7 0xac02b81dd0645))) (q (q (w 0x29402f806100d2 0x2c024804f00ce 0xf200fc0110002 0x1a403b80790722) (w 0x12401d803900e2 0x214a015c00100ce 0x7e00f861b00fe 0x7c0c8802b0021)) (q (w 0x52400880050016 0xae0068000803f 0x1dac0e383fd0035 0xb1430c8c9d137e) (w 0xac00dc4530002 0xf600f882706a6 0xf40058a2b1369 0x1f201ec001064e)))) (q (q (q (w 0x82c65481211422 0xc9c515404f80b6 0x401e80150016 0x23bc00d862c807b) (w 0xda00dc6190ed6 0x15e19d83390102 0xbc02b801910a5 0x66000803d00be)) (q (w 0x6c0978b4d1619 0x14416c8054805f 0x23bc4138ad50c62 0x4c30c876b11a6) (w 0x6400f80010092 0x18b40e3802e8027 0x234c47788270c62 0x640098c3f0ed6))) (q (q (w 0x15fc01e801f0016 0x6c1ad4013804e 0x209a00cc82706a6 0xdd40584027803e) (w 0x1a0438d86c715b6 0x2b5431683fd0046 0xbcc46988ef0e46 0x32744df876b05ea)) (q (w 0x416286190036 0x15fc013801b88a6 0x52011c01306b6 0x4011833d009a) (w 0x7c00980190016 0x3423c80bc8027 0xc9c51881d71222 0x66009800b0002)))))) (q (q (q (q (q (w 0x1bc02981ab0121 0x29402f80610546 0x10a4118401f8092 0x285402585ff014e) (w 0x3c0648a1108f6 0x86c3bb806b166a 0x400f804914ea 0x564032400f80c6)) (q (w 0xb6403d8763036a 0x1240bc8b710b42 0x2c03980ad0002 0x64009800f0026) (w 0x6c413400f88f2 0x342bf800f0033 0xcc020401b8002 0x6400d88530026))) (q (q (w 0x10a007c00f0afe 0x28c430f87711146 0x3c009800b064e 0x2b400a40198002) (w 0x3c009800b0032 0x28c401881d6801f 0x4c0058001067a 0x1d400780050022)) (q (w 0xb4654400f8002 0x15c4034820b00da 0x2009c0010092 0xc9c000401580ea) (w 0x23bc00781748033 0x3e00386190ed6 0x12402f810f0039 0x19cc01d804e8037)))) (q (q (q (w 0x7401f801a803f 0x7622982ba8037 0x32a011c00b0321 0x7c006832701be) (w 0x2c000800f08ae 0x2c0228174801b 0x3400c8007003f 0xda006c001065a)) (q (w 0xcec19c8a15095a 0x9e00785630002 0x168401380170069 0x18743b588ef0c5a) (w 0x1c1cc856300c6 0x214c0068023001e 0x18743b588ef02ea 0x5e0068023000e))) (q (q (w 0x18c4316801d0201 0x15fc00d8003025e 0x1dac47788d30002 0x120400b40038c3a) (w 0x8c060800f0732 0x4c006c007001a 0x5600a800c8027 0x268c00bc00b0f49)) (q (w 0x760ba87811222 0x4e009880d002a 0x17402a80e30011 0x401d800b0092) (w 0xe400980098056 0x8e088800c802b 0x1dec10282bd0051 0x540118175004a))))) (q (q (q (w 0xc9c01d800b018a 0x2200ac001001a 0x8441f40098072 0x7c006800100b2) (w 0x419380150012 0x18c01a40098026 0x3e400d8533008e 0x3400785630002)) (q (w 0x7440640158012 0x5600480150037 0x5c3af8003107d 0x14cc026880d104e) (w 0x2c006801301f2 0x2400d80150012 0xcf402680248007 0x4001832d000a))) (q (w 0x8c52b40018016 0x2d9a001c001001e 0xc00880191462 0x2d9a002c0010016) (w 0xc0088005015a 0x89c00380010016 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H2 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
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
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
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
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1298 := (m.upC 25 1 [24, 27, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1359 := (m.upC 26 1 [24, 30, 18] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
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
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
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
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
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
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3359 := (m.bitC 3 5 (by decide))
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
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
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
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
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
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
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
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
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
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4088,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u120 Z1196 120),(R u70 Z1938 70),(R u120 Z2907 120)⟩,⟨Z477,Z1386,(R u108 (R u107 Z2254 107) 108),Z3323⟩,⟨(R u95 (R u71 Z720 71) 95),Z1510,Z2418,Z3598⟩,⟨Z972,(R u65 Z1685 65),Z2703,Z3876⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4112,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1235 57),(R u7 Z1976 7),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨(R Z550 u44 44),Z1409,Z2289,Z3380⟩,⟨Z781,Z1530,(R u108 Z2467 108),Z3696⟩,⟨Z1022,Z1752,Z2753,Z4023⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4141,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1294 u58 58),(R (R Z2034 u8 8) u56 56),(R (R Z3209 u122 122) u125 125)⟩,⟨Z610,Z1426,Z2360,Z3441⟩,⟨Z845,(R u95 Z1576 95),(R Z2537 u114 114),Z3759⟩,⟨(R u6 Z1069 6),(R Z1823 u44 44),Z2821,Z4042⟩⟩,⟨⟨(R Z442 u2 2),(R u95 Z1354 95),(R (R (R Z2138 u44 44) u46 46) u58 58),(R u120 Z3299 120)⟩,⟨(R u6 Z650 6),Z1485,Z2385,Z3550⟩,⟨Z913,(R u95 Z1614 95),(R Z2646 u123 123),Z3837⟩,⟨(R u7 Z1126 7),Z1880,Z2846,Z4066⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4093,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u120 Z1204 120),(R u70 Z1946 70),(R u120 Z2911 120)⟩,⟨Z503,Z1390,(R u108 (R u107 Z2258 107) 108),Z3335⟩,⟨(R u95 (R u71 Z729 71) 95),Z1514,Z2422,Z3616⟩,⟨Z977,Z1698,Z2713,Z3881⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4117,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1252 121),(R u71 Z1993 71),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u108 Z557 108),Z1413,(R (R Z2301 u46 46) u61 61),Z3386⟩,⟨(R u1 Z795 1),(R u95 Z1562 95),Z2485,Z3710⟩,⟨Z1037,Z1778,(R u120 Z2781 120),Z4027⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4146,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1312,(R u120 Z2045 120),(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64)⟩,⟨Z618,(R (R Z1451 u31 31) u61 61),Z2365,Z3469⟩,⟨Z872,(R u95 Z1582 95),Z2607,Z3784⟩,⟨(R u70 Z1086 70),Z1828,(R u120 Z2833 120),Z4048⟩⟩,⟨⟨Z450,(R Z1372 u123 123),(R u108 Z2154 108),(R u120 Z3304 120)⟩,⟨(R u70 Z670 70),Z1490,Z2396,Z3569⟩,⟨Z928,(R u95 Z1620 95),Z2657,Z3858⟩,⟨(R u71 Z1148 71),Z1890,Z2858,Z4071⟩⟩⟩,⟨⟨⟨⟨Z161,Z4099,Z161,Z161⟩,(R u57 Z1220 57),(R u70 Z1951 70),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u107 Z513 107),Z1394,(R u108 Z2262 108),Z3351⟩,⟨Z749,Z1519,Z2432,Z3641⟩,⟨Z998,Z1724,Z2736,Z3886⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4122,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1260 121),(R u71 Z2000 71),(R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64)⟩,⟨Z574,Z1417,(R (R Z2325 u105 105) u125 125),Z3415⟩,⟨(R u65 Z821 65),(R u95 Z1566 95),(R u57 Z2503 57),Z3733⟩,⟨Z1048,(R u107 Z1786 107),Z2788,Z4032⟩⟩,⟨⟨⟨Z421,(R (R Z4151 u50 50) u114 114),Z421,Z421⟩,(R Z1320 u122 122),(R Z2059 u72 72),(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z627 u69 69),(R u95 Z1457 95),Z2372,Z3509⟩,⟨(R (R Z894 u66 66) u114 114),(R u95 Z1586 95),(R Z2618 u59 59),Z3810⟩,⟨(R u70 Z1097 70),(R u108 Z1834 108),(R u120 Z2837 120),Z4055⟩⟩,⟨⟨Z457,Z1378,(R u108 (R u107 Z2201 107) 108),(R u120 Z3308 120)⟩,⟨(R u70 Z677 70),Z1494,(R u107 Z2409 107),Z3575⟩,⟨Z937,Z1639,(R u120 Z2680 120),Z3862⟩,⟨(R u71 Z1155 71),(R Z1901 u69 69),(R u120 Z2890 120),Z4077⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4105,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u57 Z1229 57),(R u7 Z1967 7),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z527,Z1404,(R u108 Z2267 108),Z3373⟩,⟨Z758,Z1525,(R (R Z2459 u46 46) u64 64),Z3661⟩,⟨Z1002,(R (R Z1744 u66 66) u114 114),(R Z2748 u125 125),Z4018⟩⟩,⟨⟨⟨Z368,Z4137,Z368,Z368⟩,Z1275,Z2005,(R (R Z3205 u122 122) u125 125)⟩,⟨Z599,Z1421,Z2356,Z3432⟩,⟨(R u65 Z832 65),(R u95 Z1571 95),(R u121 Z2528 121),Z3754⟩,⟨(R u6 Z1060 6),Z1800,Z2806,Z4037⟩⟩,⟨⟨⟨Z433,Z4160,Z433,Z433⟩,(R (R Z1344 u31 31) u59 59),(R u57 Z2081 57),(R u120 Z3295 120)⟩,⟨(R u6 Z635 6),Z1481,Z2378,Z3522⟩,⟨Z902,(R (R Z1610 u31 31) u64 64),(R Z2641 u123 123),Z3824⟩,⟨(R u70 Z1103 70),Z1852,(R u120 Z2841 120),Z4061⟩⟩,⟨⟨(R Z468 u66 66),Z1382,(R u108 (R u107 Z2250 107) 108),Z3318⟩,⟨(R u7 Z695 7),Z1500,(R u107 Z2413 107),Z3589⟩,⟨(R Z947 u67 67),(R u65 Z1673 65),(R u120 Z2692 120),Z3868⟩,⟨Z1174,(R u6 Z1918 6),(R u120 Z2899 120),(R (R Z4083 u50 50) u114 114)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z4089,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u120 Z1198 120),(R u70 Z1940 70),(R u120 Z2908 120)⟩,⟨Z480,Z1387,(R u108 (R u107 Z2255 107) 108),Z3328⟩,⟨(R u71 Z723 71),Z1511,(R u107 Z2419 107),Z3602⟩,⟨Z973,(R Z1687 u105 105),Z2704,Z3878⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4114,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u121 Z1246 121),(R u7 Z1978 7),(R u108 Z3095 108)⟩,⟨(R Z551 u44 44),Z1410,(R (R Z2297 u46 46) u61 61),Z3382⟩,⟨Z784,Z1531,(R u108 Z2472 108),Z3703⟩,⟨(R Z1027 u5 5),(R (R Z1768 u3 3) u43 43),Z2761,Z4024⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4142,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1296,(R (R Z2035 u8 8) u56 56),Z3211⟩,⟨Z612,Z1427,Z2361,Z3443⟩,⟨Z847,(R u95 Z1578 95),Z2594,Z3760⟩,⟨(R u6 Z1073 6),(R Z1824 u44 44),Z2823,Z4045⟩⟩,⟨⟨(R Z443 u2 2),(R u95 Z1359 95),(R (R (R Z2140 u44 44) u46 46) u58 58),Z3300⟩,⟨(R u70 Z664 70),Z1486,Z2386,Z3563⟩,⟨Z916,(R u95 Z1615 95),Z2647,Z3840⟩,⟨(R u7 Z1129 7),Z1881,Z2847,Z4068⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4094,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u120 Z1207 120),(R u70 Z1947 70),(R u57 Z2926 57)⟩,⟨(R u107 Z504 107),Z1391,(R u108 (R u107 Z2259 107) 108),Z3337⟩,⟨(R u95 (R u71 Z732 71) 95),Z1516,Z2424,Z3619⟩,⟨Z988,Z1704,Z2729,Z3882⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4118,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u121 Z1255 121),(R u71 Z1994 71),Z3158⟩,⟨(R u108 Z562 108),Z1414,Z2304,Z3388⟩,⟨(R u1 Z798 1),(R u95 Z1563 95),Z2488,Z3712⟩,⟨Z1039,(R u107 Z1780 107),(R u120 Z2782 120),Z4029⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4147 u50 50) u114 114),(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1317 u122 122),(R u120 Z2049 120),(R (R (R Z3237 u31 31) u59 59) u61 61)⟩,⟨Z619,(R (R Z1452 u31 31) u61 61),Z2367,Z3472⟩,⟨Z873,(R u95 Z1583 95),Z2613,Z3786⟩,⟨(R u70 Z1089 70),(R u108 Z1830 108),(R u120 Z2834 120),Z4049⟩⟩,⟨⟨Z451,Z1375,(R u108 Z2156 108),(R u120 Z3305 120)⟩,⟨(R u70 Z673 70),Z1491,Z2398,Z3570⟩,⟨Z929,(R u95 Z1622 95),Z2667,Z3859⟩,⟨(R u95 (R u71 Z1150 71) 95),Z1892,(R u120 Z2886 120),Z4074⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4100,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u57 Z1223 57),Z1952,(R u121 Z2943 121)⟩,⟨(R u107 Z516 107),Z1395,(R u108 Z2263 108),Z3353⟩,⟨Z751,Z1520,Z2435,Z3645⟩,⟨Z999,Z1730,Z2742,Z4015⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4132,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1261 121),(R u71 Z2002 71),(R (R (R Z3183 u46 46) u58 58) u61 61)⟩,⟨Z580,Z1418,(R Z2326 u125 125),Z3417⟩,⟨(R u65 Z824 65),(R u95 Z1567 95),(R u57 Z2505 57),Z3735⟩,⟨(R Z1051 u69 69),(R u107 Z1789 107),(R u120 Z2793 120),Z4033⟩⟩,⟨⟨⟨Z424,(R (R Z4152 u50 50) u114 114),Z424,Z424⟩,(R Z1321 u122 122),(R u57 Z2070 57),Z3291⟩,⟨(R Z628 u69 69),(R u95 Z1466 95),Z2374,Z3510⟩,⟨(R (R Z895 u66 66) u114 114),Z1587,Z2623,Z3816⟩,⟨(R u70 Z1099 70),Z1837,(R u120 Z2838 120),(R (R Z4056 u50 50) u114 114)⟩⟩,⟨⟨Z459,Z1379,(R u108 (R u107 Z2203 107) 108),(R u120 Z3310 120)⟩,⟨(R u70 Z679 70),Z1496,Z2410,Z3577⟩,⟨Z939,(R u1 Z1644 1),Z2683,Z3863⟩,⟨(R u95 (R u71 Z1156 71) 95),Z1905,(R u120 Z2896 120),Z4078⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z4106 u50 50) u114 114),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u57 Z1231 57),(R u7 Z1968 7),(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨Z528,Z1405,(R u108 Z2269 108),Z3375⟩,⟨(R Z760 u8 8),Z1526,(R (R Z2460 u44 44) u64 64),Z3670⟩,⟨Z1003,(R (R Z1745 u66 66) u114 114),(R Z2750 u125 125),Z4019⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4138,(R u1 Z370 1),(R u1 Z370 1)⟩,(R Z1291 u58 58),Z2011,(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z601 u5 5),Z1422,Z2357,Z3433⟩,⟨(R u65 Z834 65),(R u95 Z1572 95),(R u121 Z2529 121),Z3756⟩,⟨(R u6 Z1063 6),Z1806,Z2817,Z4039⟩⟩,⟨⟨⟨Z434,Z4165,Z434,Z434⟩,(R (R Z1345 u31 31) u59 59),(R u57 Z2083 57),Z3296⟩,⟨(R u6 Z638 6),Z1482,Z2381,Z3524⟩,⟨Z903,(R (R Z1611 u31 31) u64 64),(R Z2642 u123 123),Z3830⟩,⟨Z1105,Z1860,Z2843,Z4062⟩⟩,⟨⟨(R Z469 u66 66),Z1383,(R u108 (R u107 Z2251 107) 108),Z3319⟩,⟨(R u7 Z697 7),Z1502,(R u107 Z2414 107),Z3591⟩,⟨(R Z950 u67 67),(R u65 Z1676 65),Z2693,Z3873⟩,⟨(R (R Z1186 u8 8) u56 56),(R u6 Z1921 6),(R u120 Z2902 120),Z4084⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4090,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1200,(R u70 Z1941 70),(R u120 Z2909 120)⟩,⟨(R (R Z496 u3 3) u43 43),Z1388,(R u108 (R u107 Z2256 107) 108),Z3331⟩,⟨(R u95 (R u71 Z726 71) 95),Z1512,(R u107 Z2420 107),Z3613⟩,⟨Z975,Z1693,Z2706,Z3879⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4115,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1249 121),(R u71 Z1988 71),(R u108 Z3097 108)⟩,⟨(R Z552 u44 44),Z1411,(R (R Z2299 u46 46) u61 61),Z3384⟩,⟨(R Z787 u72 72),Z1533,Z2476,Z3707⟩,⟨Z1032,Z1775,Z2762,(R (R Z4025 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4144,(R u1 Z383 1),(R u1 Z383 1)⟩,Z1298,(R u120 Z2040 120),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z613,Z1428,Z2362,Z3445⟩,⟨Z856,(R u95 Z1579 95),Z2595,Z3762⟩,⟨(R u6 Z1076 6),(R Z1825 u44 44),Z2824,Z4046⟩⟩,⟨⟨(R Z446 u2 2),(R u95 Z1360 95),(R (R Z2141 u44 44) u58 58),(R u120 Z3301 120)⟩,⟨(R u70 Z667 70),Z1487,Z2390,Z3564⟩,⟨(R Z921 u3 3),(R u95 Z1617 95),Z2655,Z3841⟩,⟨(R u95 (R u71 Z1144 71) 95),Z1886,Z2849,Z4069⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R (R Z4095 u50 50) u114 114),(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1210 u72 72),(R u70 Z1949 70),(R u57 Z2927 57)⟩,⟨(R u107 Z507 107),Z1392,(R u108 Z2260 108),Z3339⟩,⟨Z739,Z1517,(R u107 Z2425 107),Z3620⟩,⟨Z989,(R (R Z1716 u2 2) u50 50),Z2732,Z3883⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4120,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u121 Z1257 121),(R u71 Z1997 71),(R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64)⟩,⟨(R u108 Z563 108),Z1415,Z2311,Z3390⟩,⟨(R u1 Z804 1),(R u95 Z1564 95),(R u57 Z2499 57),Z3713⟩,⟨Z1043,(R u107 Z1783 107),(R u120 Z2783 120),Z4030⟩⟩,⟨⟨⟨(R u65 Z411 65),(R (R Z4148 u50 50) u114 114),(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1318 u122 122),(R u120 Z2051 120),(R u95 Z3246 95)⟩,⟨Z622,(R (R Z1454 u31 31) u61 61),Z2369,Z3489⟩,⟨Z876,(R u95 Z1584 95),(R Z2615 u59 59),Z3787⟩,⟨(R u70 Z1091 70),Z1832,(R u120 Z2835 120),Z4050⟩⟩,⟨⟨Z453,Z1376,(R u108 Z2158 108),Z3306⟩,⟨(R u70 Z674 70),Z1492,(R Z2404 u43 43),Z3572⟩,⟨Z931,(R u95 Z1623 95),(R u120 Z2678 120),Z3860⟩,⟨(R u71 Z1152 71),Z1895,(R u120 Z2887 120),Z4075⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z4101,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u57 Z1225 57),Z1958,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R u107 Z519 107),Z1402,(R u108 Z2264 108),Z3359⟩,⟨Z752,Z1522,(R (R (R Z2456 u44 44) u46 46) u64 64),Z3653⟩,⟨Z1000,(R (R Z1742 u66 66) u114 114),Z2745,Z4016⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4133 u50 50) u114 114),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1263,(R u71 Z2003 71),(R (R (R Z3184 u46 46) u58 58) u64 64)⟩,⟨Z590,Z1419,(R (R Z2327 u105 105) u125 125),Z3424⟩,⟨(R u65 Z828 65),(R u95 Z1569 95),(R u57 Z2506 57),Z3737⟩,⟨(R Z1053 u69 69),(R Z1795 u67 67),(R u120 Z2794 120),Z4035⟩⟩,⟨⟨⟨Z425,Z4156,Z425,Z425⟩,Z1322,(R u57 Z2072 57),(R u120 Z3292 120)⟩,⟨(R Z630 u69 69),(R u95 Z1468 95),Z2376,Z3512⟩,⟨Z898,Z1601,Z2624,Z3817⟩,⟨(R u70 Z1100 70),(R u108 Z1839 108),(R u120 Z2839 120),Z4057⟩⟩,⟨⟨Z463,Z1380,(R u108 (R u107 Z2205 107) 108),Z3313⟩,⟨Z682,Z1497,Z2411,Z3578⟩,⟨Z942,(R u1 Z1647 1),(R u120 Z2690 120),Z3864⟩,⟨Z1163,(R u6 Z1912 6),(R u120 Z2897 120),Z4079⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4107,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u57 Z1232 57),(R u7 Z1973 7),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨Z539,Z1406,(R u108 Z2275 108),Z3376⟩,⟨Z775,Z1528,(R (R (R Z2461 u44 44) u46 46) u64 64),Z3689⟩,⟨Z1004,Z1746,(R Z2751 u125 125),Z4020⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4139,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1292 u58 58),Z2016,(R (R Z3207 u122 122) u125 125)⟩,⟨(R Z602 u5 5),Z1423,Z2358,Z3434⟩,⟨(R u65 Z835 65),(R u95 Z1573 95),(R u121 Z2531 121),Z3757⟩,⟨(R u6 Z1065 6),Z1811,Z2819,Z4040⟩⟩,⟨⟨⟨Z437,Z4167,Z437,Z437⟩,(R (R Z1347 u31 31) u59 59),(R Z2086 u43 43),Z3297⟩,⟨(R u6 Z641 6),Z1483,Z2382,Z3545⟩,⟨Z905,(R (R Z1612 u31 31) u64 64),(R Z2644 u123 123),Z3833⟩,⟨Z1110,Z1869,Z2844,Z4063⟩⟩,⟨⟨(R Z473 u66 66),Z1384,(R u108 (R u107 Z2252 107) 108),Z3320⟩,⟨(R u7 Z701 7),Z1508,(R u107 Z2415 107),Z3593⟩,⟨Z951,(R u65 Z1679 65),(R Z2697 u114 114),Z3874⟩,⟨(R (R Z1187 u8 8) u56 56),(R u6 Z1924 6),(R u120 Z2903 120),Z4085⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4091,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R u120 Z1202 120),(R u70 Z1944 70),(R u120 Z2910 120)⟩,⟨(R (R Z500 u3 3) u43 43),Z1389,(R u108 (R u107 Z2257 107) 108),Z3333⟩,⟨(R u71 Z727 71),Z1513,(R u107 Z2421 107),Z3615⟩,⟨Z976,Z1695,Z2710,Z3880⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z4116 u50 50) u114 114),(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1251 121),(R u71 Z1991 71),(R u108 Z3098 108)⟩,⟨(R Z553 u44 44),Z1412,(R (R Z2300 u46 46) u61 61),Z3385⟩,⟨(R Z790 u72 72),(R u95 Z1561 95),(R u108 Z2478 108),Z3708⟩,⟨Z1034,(R u107 Z1777 107),(R (R Z2776 u50 50) u56 56),Z4026⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4145,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1303,(R u120 Z2043 120),(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64)⟩,⟨Z616,(R (R Z1450 u31 31) u61 61),Z2363,Z3446⟩,⟨(R (R Z868 u2 2) u50 50),(R u95 Z1581 95),Z2601,Z3763⟩,⟨(R u6 Z1077 6),(R u108 Z1827 108),(R Z2829 u56 56),Z4047⟩⟩,⟨⟨Z448,(R u95 Z1365 95),(R (R (R Z2143 u44 44) u46 46) u58 58),Z3303⟩,⟨(R u70 Z668 70),Z1488,Z2392,Z3566⟩,⟨Z926,(R u95 Z1618 95),Z2656,Z3854⟩,⟨(R u71 Z1146 71),Z1889,Z2850,(R (R Z4070 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4096,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1216,(R u70 Z1950 70),(R u57 Z2928 57)⟩,⟨(R u107 Z510 107),Z1393,(R u108 Z2261 108),Z3341⟩,⟨Z746,Z1518,(R u107 Z2427 107),Z3635⟩,⟨Z992,Z1721,Z2733,Z3885⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4121,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u121 Z1258 121),(R u71 Z1999 71),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u108 Z569 108),Z1416,(R (R Z2323 u105 105) u125 125),Z3413⟩,⟨(R u1 Z811 1),(R u95 Z1565 95),(R u57 Z2502 57),Z3715⟩,⟨Z1045,Z1784,Z2787,Z4031⟩⟩,⟨⟨⟨(R Z417 u105 105),(R (R Z4150 u50 50) u114 114),(R Z417 u105 105),(R Z417 u105 105)⟩,(R Z1319 u122 122),(R u120 Z2054 120),(R u95 Z3247 95)⟩,⟨Z625,(R u95 Z1456 95),Z2371,Z3498⟩,⟨Z882,(R u95 Z1585 95),(R Z2616 u59 59),Z3789⟩,⟨(R u70 Z1093 70),(R u108 Z1833 108),(R u120 Z2836 120),Z4051⟩⟩,⟨⟨Z454,Z1377,(R (R Z2168 u105 105) u122 122),(R u120 Z3307 120)⟩,⟨(R u70 Z676 70),Z1493,(R Z2408 u43 43),Z3574⟩,⟨Z933,Z1624,(R u120 Z2679 120),Z3861⟩,⟨(R u95 (R u71 Z1153 71) 95),(R Z1900 u69 69),(R u120 Z2888 120),Z4076⟩⟩⟩,⟨⟨⟨⟨Z187,Z4104,Z187,Z187⟩,(R u57 Z1226 57),(R u7 Z1962 7),Z3052⟩,⟨(R Z521 u67 67),Z1403,(R u108 Z2265 108),Z3372⟩,⟨Z755,Z1523,(R (R (R Z2458 u44 44) u46 46) u64 64),Z3656⟩,⟨Z1001,(R (R Z1743 u66 66) u114 114),(R Z2747 u125 125),Z4017⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4134,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1269,(R u71 Z2004 71),Z3198⟩,⟨Z596,Z1420,(R (R Z2328 u105 105) u125 125),Z3425⟩,⟨(R u65 Z830 65),(R u95 Z1570 95),(R u121 Z2525 121),Z3753⟩,⟨Z1057,Z1799,(R Z2804 u114 114),Z4036⟩⟩,⟨⟨⟨Z431,Z4157,Z431,Z431⟩,Z1336,(R u57 Z2074 57),Z3294⟩,⟨Z633,(R Z1479 u125 125),Z2377,Z3519⟩,⟨Z900,(R (R Z1609 u31 31) u64 64),Z2639,Z3823⟩,⟨(R u70 Z1102 70),Z1848,(R u120 Z2840 120),Z4060⟩⟩,⟨⟨Z466,Z1381,(R (R u107 (R Z2222 u105 105) 107) u123 123),Z3317⟩,⟨Z686,Z1499,Z2412,Z3579⟩,⟨(R Z945 u67 67),(R u1 Z1650 1),(R u120 Z2691 120),Z3866⟩,⟨Z1168,(R u6 Z1915 6),(R u120 Z2898 120),Z4082⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4111,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1234 57),(R u7 Z1974 7),(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨(R Z549 u44 44),Z1408,Z2276,Z3378⟩,⟨Z777,Z1529,(R u108 Z2466 108),Z3690⟩,⟨Z1013,Z1749,(R Z2752 u125 125),Z4021⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z4140 u50 50) u114 114),(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1293 u58 58),Z2022,(R Z3208 u125 125)⟩,⟨Z607,Z1424,Z2359,Z3437⟩,⟨(R u65 Z837 65),(R u95 Z1575 95),(R u121 Z2532 121),Z3758⟩,⟨(R u6 Z1067 6),Z1815,Z2820,(R (R Z4041 u50 50) u114 114)⟩⟩,⟨⟨Z440,(R u95 Z1353 95),Z2117,(R u120 Z3298 120)⟩,⟨(R u6 Z647 6),Z1484,Z2384,Z3546⟩,⟨Z907,(R Z1613 u64 64),(R Z2645 u123 123),Z3835⟩,⟨(R u7 Z1120 7),(R Z1875 u5 5),Z2845,Z4064⟩⟩,⟨⟨Z474,Z1385,(R u108 (R u107 Z2253 107) 108),Z3321⟩,⟨(R u7 Z704 7),Z1509,Z2416,Z3596⟩,⟨Z957,(R u65 Z1682 65),Z2700,Z3875⟩,⟨Z1191,(R u70 Z1935 70),(R u120 Z2906 120),Z4087⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
