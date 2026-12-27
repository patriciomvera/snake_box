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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 109963645616186) (lf 286739) (lf 286739)) (lf 35737416622121) (lf 893005) (lf 131407411994799)) (node (node (lf 100615582834835) (lf 139654620758136) (lf 100615582834835) (lf 100615582834835)) (lf 12282388631) (lf 1843353) (lf 141304358969537)) (node (lf 53330676293663) (lf 68723839311917) (lf 1843297) (lf 3211569)) (node (lf 89464347826477860678582308) (lf 13356277955) (lf 1925227) (lf 3416479))) (node (node (node (lf 630813) (lf 131954281152576) (lf 630813) (lf 630813)) (lf 132504104607917) (lf 14027448519) (lf 132507192074449)) (node (lf 12416393365) (lf 31339638497305) (lf 52232909905947) (lf 9482761497348356702400)) (node (lf 2886000675) (lf 139101174472861) (lf 15504007363) (lf 3522881)) (node (lf 10994520702001000833058) (lf 116561924366530) (lf 1062978719843958954) (lf 119856968712216))) (node (node (node (lf 3422724115) (lf 131955623329876) (lf 3422724115) (lf 3422724115)) (lf 12148170915) (lf 12396716465226540220488) (lf 2039929)) (node (lf 981886983952629915) (lf 106115288703129) (lf 8389402709) (lf 3244301)) (node (lf 95119098552483) (lf 17114292407) (lf 131407143297191) (lf 3375457)) (node (lf 3288703013) (lf 1646665) (lf 139104396091597) (lf 1376296))) (node (node (node (lf 10182981046451145187346) (lf 1884262) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 103916265447573) (lf 12470404363979179180050) (lf 17181941948)) (node (lf 1302559) (lf 12550824091) (lf 15101321435) (lf 3195163)) (node (lf 96218610196643) (lf 11806208974138999439392) (lf 66527500509225) (lf 3482023)) (node (lf 1433647) (lf 12175256455500821782594) (lf 69826438324303) (lf 128654940913716)))) (node (node (node (node (lf 1597587) (lf 126456320278586) (lf 1597587) (lf 1597587)) (lf 62126769446957) (lf 14027432133) (lf 140203773452463)) (node (lf 10671546515) (lf 35737953558581) (lf 15101239497) (lf 141304224751857)) (node (lf 10625756967207516225564) (lf 95507501207548606221221916) (lf 17248821471) (lf 3424565)) (node (lf 128105521160359) (lf 15235342531) (lf 13355938164705535475786) (lf 3408255))) (node (node (node (lf 1679533) (lf 123158724870216) (lf 1679533) (lf 1679533)) (lf 1466419) (lf 14966972619) (lf 141303419314353)) (node (lf 50031738740763) (lf 66524816023593) (lf 14698496154) (lf 3219847)) (node (lf 12013838499) (lf 9298023808194401632412) (lf 1053968771877191842) (lf 3375433)) (node (lf 129205167038635) (lf 1468216364308684866) (lf 62129722712109) (lf 128653061865496))) (node (node (node (lf 10403094675) (lf 123159932829786) (lf 10403094675) (lf 10403094675)) (lf 12282388627) (lf 132505178595529) (lf 206716307046456)) (node (lf 1946378261) (lf 136902151184553) (lf 8389304397) (lf 3211535)) (node (lf 94569275629730) (lf 17114259615) (lf 1071984270166769830) (lf 3359079)) (node (lf 7315234853) (lf 12101532530700077023240) (lf 1080994218401956012) (lf 136350717116456))) (node (node (node (lf 99516339658901) (lf 2064508) (lf 99516339658901) (lf 99516339658901)) (lf 846777897163571348) (lf 1531270608053633044) (lf 210015244632158)) (node (lf 2080595991) (lf 35738222026805) (lf 15101321423) (lf 3178789)) (node (lf 127005338443943) (lf 12953526449) (lf 136904835915977) (lf 3252619)) (node (lf 7449468971) (lf 120410416439491) (lf 110620845065368920025317422) (lf 102266795671606)))) (node (node (node (node (lf 40134926082057) (lf 138550948364346) (lf 40134926082057) (lf 40134926082057)) (lf 11216124835161333678124) (lf 1695823) (lf 9372022478413690945710)) (node (lf 1253401) (lf 35737953558569) (lf 16711950537) (lf 141304224686273)) (node (lf 123708011454621) (lf 103916399665309) (lf 1859683) (lf 3359035)) (node (lf 8560118009301034123428) (lf 46734143692867) (lf 130307900334283) (lf 3539327))) (node (node (node (lf 148439304618014) (lf 131954818023496) (lf 148439304618014) (lf 148439304618014)) (lf 3557187603) (lf 16040845519) (lf 9445818464107209818288)) (node (lf 120407194837147) (lf 101717107974313) (lf 8389402715) (lf 3416479)) (node (lf 15235080355) (lf 17114341563) (lf 13208364209916567371846) (lf 3195219)) (node (lf 129205167022243) (lf 13893181639) (lf 68727060930605) (lf 139648178307096))) (node (node (node (lf 12013756563) (lf 136354072559706) (lf 12013756563) (lf 12013756563)) (lf 33538661720085) (lf 1008921229322191048) (lf 17249018041)) (node (lf 237589) (lf 1531963) (lf 53332690034767) (lf 3326223)) (node (lf 30239321546787) (lf 1144019870952046750) (lf 62129454243913) (lf 3391851)) (node (lf 15906218155) (lf 15638012103) (lf 62129856929895) (lf 102266661453876))) (node (node (node (lf 954848893111279762) (lf 136354877866086) (lf 954848893111279762) (lf 954848893111279762)) (lf 1499191) (lf 1826967) (lf 17249067247)) (node (lf 10805829783) (lf 33539064504365) (lf 140202833862815) (lf 3211559)) (node (lf 127005875364007) (lf 17248559265) (lf 136905372803241) (lf 3449251)) (node (lf 16040468655) (lf 1053955576194228418) (lf 132507192090799) (lf 1490998)))) (node (node (node (node (lf 11275534473) (lf 123158187999296) (lf 11275534473) (lf 11275534473)) (lf 132503030849705) (lf 6375989323) (lf 13577312605488242360368)) (node (lf 10330428900450345582600) (lf 66524279136281) (lf 1794139) (lf 141303419248833)) (node (lf 1335331) (lf 106115557138605) (lf 7181459523) (lf 3350935)) (node (lf 8560118009301034107016) (lf 117111747289283) (lf 129207851638955) (lf 102264782405656))) (node (node (node (lf 13825851550) (lf 123159530176596) (lf 13825851550) (lf 13825851550)) (lf 3959840803) (lf 62128917192783) (lf 679987)) (node (lf 120407194820755) (lf 106115288719513) (lf 6107602973) (lf 3383707)) (node (lf 29139809902627) (lf 17114341551) (lf 128108608643271) (lf 3244383)) (node (lf 3288703019) (lf 127007486173379) (lf 132507057873101) (lf 109962437656616))) (node (node (node (lf 46732801122323) (lf 128657893703776) (lf 46732801122323) (lf 46732801122323)) (lf 11363464594523139899412) (lf 5704933443) (lf 8389500989)) (node (lf 12684861595) (lf 1414163272302936090) (lf 69825498701855) (lf 3227927)) (node (lf 56628540153895) (lf 35738221944865) (lf 57731273269289) (lf 3309935)) (node (lf 12684992677) (lf 8560226109437932765320) (lf 62129856897071) (lf 119858847760436))) (node (node (node (lf 30238247673875) (lf 138554169589866) (lf 30238247673875) (lf 30238247673875)) (lf 1396146674501730326) (lf 2040021) (lf 141304359002353)) (node (lf 14966579355) (lf 68723570860061) (lf 140202699612367) (lf 3195179)) (node (lf 1384489) (lf 141300197630113) (lf 1117024664621465768) (lf 3187075)) (node (lf 1433767) (lf 663629) (lf 140203907735759) (lf 136351656640566))))) (node (node (node (node (node (lf 548899) (lf 116560715481146) (lf 548899) (lf 548899)) (lf 62125695688745) (lf 14027432139) (lf 140203773485263)) (node (node (lf 10268893331) (lf 139654889193596) (lf 10268893331) (lf 10268893331)) (lf 12282290327) (lf 2040009) (lf 141304358904033)) (node (lf 35736342732825) (lf 68723839311901) (lf 6510338081) (lf 3309873)) (node (lf 89464347826474012186542088) (lf 13624713411) (lf 61030211084331) (lf 3441021))) (node (node (node (lf 147339658756124) (lf 136352327729216) (lf 147339658756124) (lf 147339658756124)) (lf 132504104607913) (lf 14966989007) (lf 141303419347177)) (node (lf 6789122479188201341064) (lf 66524279119913) (lf 14899962058) (lf 3162371)) (node (lf 6644129827) (lf 139100905971885) (lf 15504007331) (lf 3342661)) (node (lf 10994736874783114616866) (lf 116561924391109) (lf 1071985919098699946) (lf 123155503644696))) (node (node (node (lf 1812127763) (lf 136353669906516) (lf 1812127763) (lf 1812127763)) (lf 12148170899) (lf 12396716473473078771788) (lf 25233924200)) (node (lf 981886983952621714) (lf 136902151184565) (lf 6510256157) (lf 3260685)) (node (lf 99517145063587) (lf 17114292399) (lf 1071984270166999238) (lf 3490145)) (node (lf 4094042157) (lf 44535120453701) (lf 139104396091565) (lf 126455112319016))) (node (node (node (lf 99516071190675) (lf 1917034) (lf 99516071190675) (lf 99516071190675)) (lf 101716973625493) (lf 1744981) (lf 140754468831420)) (node (lf 2214846491) (lf 12550758555) (lf 123710025195727) (lf 3244315)) (node (lf 100616656707747) (lf 12953559217) (lf 136905372803303) (lf 3359091)) (node (lf 3288719403) (lf 120410416455883) (lf 69826438324271) (lf 131953475846196)))) (node (node (node (node (lf 1597603) (lf 128655343566906) (lf 1597603) (lf 1597603)) (lf 62126769446953) (lf 15906513101) (lf 8855513644349823500462)) (node (lf 12282159251) (lf 31339772813353) (lf 15101239449) (lf 141304224751841)) (node (lf 106113677910173) (lf 106115557187765) (lf 17248821457) (lf 3359031)) (node (lf 97318121808009) (lf 15235375299) (lf 13355938164705535475754) (lf 3441023))) (node (node (node (lf 13691617436) (lf 1638472) (lf 13691617436) (lf 13691617436)) (lf 3691421747) (lf 16040714443) (lf 9445818464107210014928)) (node (lf 50031738707987) (lf 66524816023577) (lf 122060489179290) (lf 3227907)) (node (lf 15235063971) (lf 12953542839) (lf 1892455) (lf 3457353)) (node (lf 102816082649251) (lf 1468229558850871362) (lf 68726792478797) (lf 131951596797976))) (node (node (node (lf 12013707411) (lf 1785946) (lf 12013707411) (lf 12013707411)) (lf 12550824099) (lf 132506252353743) (lf 206716307046456)) (node (lf 4093878299) (lf 9150449853405433594024) (lf 8389304349) (lf 3244303)) (node (lf 98967590576290) (lf 864793395251757214) (lf 1071983720075411622) (lf 3424615)) (node (lf 7315365933) (lf 12101532530700077006856) (lf 1135037413930401964) (lf 138549740404776))) (node (node (node (lf 117110136316053) (lf 2080894) (lf 117110136316053) (lf 117110136316053)) (lf 828761849185206420) (lf 14295802005) (lf 25636626542)) (node (lf 6375596059) (lf 35738222026797) (lf 17114603743) (lf 3227941)) (node (lf 127005875314855) (lf 17248559289) (lf 136904835915945) (lf 3375481)) (node (lf 7449468967) (lf 129206509461699) (lf 132507192090855) (lf 105565330604086)))) (node (node (node (node (lf 145138219417609) (lf 109964048269376) (lf 145138219417609) (lf 145138219417609)) (lf 11216124835161333661736) (lf 5436465223) (lf 1974385)) (node (lf 10330428900450345598996) (lf 35737953558553) (lf 15101141145) (lf 141304224555201)) (node (lf 123708011454617) (lf 139100906021045) (lf 7181492323) (lf 3391803)) (node (lf 8560081976655523119240) (lf 46734412161093) (lf 130307900334251) (lf 92369177608216))) (node (node (node (lf 1433759) (lf 136352864600136) (lf 1433759) (lf 1433759)) (lf 3959873587) (lf 8781650092566125297862) (lf 9445818464106941382832)) (node (lf 102814874558611) (lf 101717107974297) (lf 6510305309) (lf 3449251)) (node (lf 15235113123) (lf 12953510063) (lf 13208364209916567371814) (lf 3391829)) (node (lf 837765199746654370) (lf 127007486189767) (lf 13429734148749316948012) (lf 98967321215016))) (node (node (node (lf 801725406134829203) (lf 139652607492186) (lf 801725406134829203) (lf 801725406134829203)) (lf 11363464596172608782372) (lf 1080978823360118984) (lf 16712016057)) (node (lf 499741) (lf 11584825526706189451290) (lf 69825498701915) (lf 3195157)) (node (lf 56627600613411) (lf 1144019870683611294) (lf 62129454243881) (lf 3309933)) (node (lf 11879686309) (lf 13490512009) (lf 69826572574827) (lf 105565196386356))) (node (node (node (lf 954862087519248530) (lf 138553901154406) (lf 954862087519248530) (lf 954862087519248530)) (lf 1396146674501828646) (lf 14899789974) (lf 17249067231)) (node (lf 1319071) (lf 33539064504349) (lf 14967070927) (lf 3227943)) (node (lf 819750800968704162) (lf 141300197728441) (lf 132506789159081) (lf 3473785)) (node (lf 11745452199) (lf 1053962173398221003) (lf 140203907735783) (lf 126456051843126)))) (node (node (node (node (lf 13423018121) (lf 1572928) (lf 13423018121) (lf 13423018121)) (lf 132504104607919) (lf 6375989319) (lf 13577312604388730732592)) (node (lf 10268893333) (lf 35737953542185) (lf 6376087627) (lf 9482770506747171700960)) (node (lf 2617548835) (lf 106115557138589) (lf 7181459491) (lf 3375425)) (node (lf 1400875) (lf 117111747322053) (lf 1071986469458690250) (lf 105563317338136))) (node (node (node (lf 1204243) (lf 1736788) (lf 1204243) (lf 1204243)) (lf 3959840787) (lf 53331750395977) (lf 203416228479026)) (node (lf 120409073901723) (lf 101717107875993) (lf 8389353549) (lf 3227913)) (node (lf 29140078370853) (lf 17114341535) (lf 128108608643239) (lf 3277151)) (node (lf 3020251173) (lf 15503777987) (lf 132507057873069) (lf 116559507521576))) (node (node (node (lf 29139004497941) (lf 131956428636256) (lf 29139004497941) (lf 29139004497941)) (lf 11363464596172608667668) (lf 5704933395) (lf 208915598770236)) (node (lf 12684894365) (lf 11584825526706189451290) (lf 69825364451407) (lf 3424537)) (node (lf 56628540137507) (lf 1441187618913452080) (lf 66528037642313) (lf 3375473)) (node (lf 15906218149) (lf 1663051) (lf 69826572574799) (lf 123157382692916))) (node (node (node (lf 30238650343447) (lf 136355548954736) (lf 30238650343447) (lf 30238650343447)) (lf 1396146124410372118) (lf 1745049) (lf 141304359002337)) (node (lf 1302679) (lf 35738221977645) (lf 140202699612319) (lf 3260715)) (node (lf 26940786663433) (lf 9445602263833815416992) (lf 1080992019110232232) (lf 3219847)) (node (lf 16040452263) (lf 7315529805) (lf 140203907735727) (lf 138550679928886))))) (node (node (node (node (node (lf 141841429446674) (lf 123157785346106) (lf 141841429446674) (lf 141841429446674)) (lf 62126769446959) (lf 13758980293) (lf 140203773485231)) (node (lf 10671562903) (lf 828762948696850582) (lf 1646745) (lf 141304358904001)) (node (lf 53330676293661) (lf 68723570810925) (lf 1585320401457250336) (lf 3375413)) (node (lf 89464347826477860678582280) (lf 15235326147) (lf 59930565173291) (lf 3359103))) (node (node (node (lf 1417373) (lf 138551351017536) (lf 1417373) (lf 1417373)) (lf 864788446912544936) (lf 16040730831) (lf 132507057856721)) (node (lf 1269787) (lf 66524279119897) (lf 14899962010) (lf 3187075)) (node (lf 11208532131) (lf 139100905971869) (lf 15772442819) (lf 3227975)) (node (lf 129204361732267) (lf 1630279) (lf 1941613) (lf 1245208))) (node (node (node (lf 5570224147) (lf 138552693194836) (lf 5570224147) (lf 5570224147)) (lf 12550856883) (lf 114912858317001) (lf 206716307046456)) (node (lf 1286173) (lf 101716973658265) (lf 8389402701) (lf 3293453)) (node (lf 99517413499043) (lf 17114292383) (lf 1071984270166999206) (lf 3514795)) (node (lf 7315267629) (lf 12101532530700077023300) (lf 1135039063399416012) (lf 128654135607336))) (node (node (node (lf 99516339626131) (lf 1966192) (lf 99516339626131) (lf 99516339626131)) (lf 103915996881045) (lf 5704933397) (lf 16980476092)) (node (lf 2214846487) (lf 846779546229620890) (lf 140202833862875) (lf 3277083)) (node (lf 127004935774371) (lf 12953559201) (lf 132506789404873) (lf 3391859)) (node (lf 3288719399) (lf 120410282221763) (lf 69826438291535) (lf 136351522422836)))) (node (node (node (node (lf 13020446866) (lf 131953878499386) (lf 13020446866) (lf 13020446866)) (lf 11215908654132681343016) (lf 15906480325) (lf 9372026984762365821102)) (node (lf 12282224791) (lf 31339772813337) (lf 16711852233) (lf 141304224751809)) (node (lf 123708011454623) (lf 139101174472891) (lf 17248821409) (lf 3408183)) (node (lf 128104984289445) (lf 1017924579749298371) (lf 13355938164705535279146) (lf 3473791))) (node (node (node (lf 385055) (lf 126457259802696) (lf 385055) (lf 385055)) (lf 3959857203) (lf 14966972615) (lf 9445818464107210014896)) (node (lf 10404368998033204142098) (lf 66524279021593) (lf 6510305365) (lf 3326211)) (node (lf 11476983971) (lf 12953542831) (lf 61029942616163) (lf 3162443)) (node (lf 129204361715875) (lf 13490512067) (lf 68726792478765) (lf 136349643374616))) (node (node (node (lf 10403111059) (lf 126458467762266) (lf 10403111059) (lf 10403111059)) (lf 12550824083) (lf 132506252353741) (lf 17249018089)) (node (lf 237595) (lf 9150449853405433594008) (lf 12839366270349736509468) (lf 3260687)) (node (lf 98967590600869) (lf 1144019870952112302) (lf 1908841) (lf 3457383)) (node (lf 11611234469) (lf 128106595147973) (lf 1135039063399170220) (lf 139649252048936))) (node (node (node (lf 117110136348821) (lf 128658296356966) (lf 117110136348821) (lf 117110136348821)) (lf 846776247694688404) (lf 14295793812) (lf 25636626526)) (node (lf 6375596055) (lf 35738222026781) (lf 15101321375) (lf 3309861)) (node (lf 127005338427555) (lf 12953460897) (lf 128108608430249) (lf 3408249)) (node (lf 11879702695) (lf 129207314800843) (lf 140203907735787) (lf 116560447045686)))) (node (node (node (node (lf 145140366901257) (lf 116561118134336) (lf 145140366901257) (lf 145140366901257)) (lf 106114751783085) (lf 6376005711) (lf 13577312605488510992464)) (node (lf 10330428896601853558792) (lf 66524816023607) (lf 16711950489) (lf 141303956250817)) (node (lf 1008911880453079196) (lf 139100906021037) (lf 6913024067) (lf 3440955)) (node (lf 8560118005452542083208) (lf 1459208065542299714) (lf 130307900137643) (lf 98966247473176))) (node (node (node (lf 1695903) (lf 138551887888456) (lf 1695903) (lf 1695903)) (lf 3691405347) (lf 53331750412361) (lf 9445818463007429755056)) (node (lf 120407060603027) (lf 136901614297269) (lf 6107603021) (lf 3482023)) (node (lf 8338730055520019054755) (lf 12953510047) (lf 13208337187768711561254) (lf 3178845)) (node (lf 1053937981860438178) (lf 15503794375) (lf 13429788191944845393964) (lf 100066832859176))) (node (node (node (lf 1220629) (lf 1835104) (lf 1220629) (lf 1220629)) (lf 11363464596172608782356) (lf 1080987069898670284) (lf 140754200363192)) (node (lf 10805813403) (lf 1414163272303001642) (lf 53332690034719) (lf 3227925)) (node (lf 30239724216359) (lf 1144016572148727966) (lf 66527500755017) (lf 3342701)) (node (lf 12685025453) (lf 128107132035269) (lf 69826572574823) (lf 109963242962996))) (node (node (node (lf 954862087519273109) (lf 131957099724906) (lf 954862087519273109) (lf 954862087519273109)) (lf 1396146674501828630) (lf 1843413) (lf 140754603065566)) (node (lf 10671579287) (lf 68723570860085) (lf 17114587355) (lf 3457321)) (node (lf 1035923583082487970) (lf 141300197728433) (lf 136904835670185) (lf 3506553)) (node (lf 1433771) (lf 1679437) (lf 132507192058063) (lf 128655075131446)))) (node (node (node (node (lf 13423149193) (lf 126456722931776) (lf 13423149193) (lf 13423149193)) (lf 106114751766697) (lf 7449862223) (lf 141303419363565)) (node (lf 10268893321) (lf 35737953542169) (lf 6376087579) (lf 9482770506747171569856)) (node (lf 2885984291) (lf 139101174472885) (lf 13060772241828601151522) (lf 3408193)) (node (lf 58827831877675) (lf 112163609419970) (lf 1071986469458690218) (lf 109961363914776))) (node (node (node (lf 1543675923) (lf 126458065109076) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 62128917192781) (lf 1859763)) (node (lf 120409073868947) (lf 136901614297257) (lf 8389353501) (lf 3178765)) (node (lf 1315075283132653602) (lf 12550856879) (lf 131407277777063) (lf 3318163)) (node (lf 4094009387) (lf 15503843527) (lf 139104127639757) (lf 119858042454056))) (node (node (node (lf 46732801155093) (lf 136354475212896) (lf 46732801155093) (lf 46732801155093)) (lf 101716973740181) (lf 6107586627) (lf 17181941996)) (node (lf 12684861589) (lf 1414162721943142426) (lf 69825364451359) (lf 3490073)) (node (lf 56628540203047) (lf 1441187618913452064) (lf 66528037642281) (lf 3441009)) (node (lf 15906349229) (lf 58829979623499) (lf 69826572574767) (lf 1474612))) (node (node (node (lf 1252017190694215698) (lf 138554572243056) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 12416639127) (lf 1843401) (lf 141304359002305)) (node (lf 1826975) (lf 35738221977629) (lf 17114587343) (lf 3309867)) (node (lf 57727649128485) (lf 4765294659) (lf 1117020816129196200) (lf 3375485)) (node (lf 1958063) (lf 630853) (lf 140203773485287) (lf 139650191573046))))) (node (node (node (node (node (lf 1335443) (lf 1523770) (lf 1335443) (lf 1335443)) (lf 35737416605737) (lf 15906480331) (lf 140203773452495)) (node (lf 12282175639) (lf 1515577) (lf 2039961) (lf 141304358772929)) (node (lf 53330676293657) (lf 68723570810909) (lf 15101321425) (lf 3391797)) (node (lf 89464347826477860678565896) (lf 13624729795) (lf 61030076801067) (lf 3383707))) (node (node (node (lf 1679517) (lf 119860189937736) (lf 1679517) (lf 1679517)) (lf 1080969475564880044) (lf 13893198023) (lf 132507057856689)) (node (lf 50031738724379) (lf 35737953443865) (lf 122060489179290) (lf 3195139)) (node (lf 11476967587) (lf 7084401006900703232156) (lf 15772442787) (lf 3342663)) (node (lf 129204227498147) (lf 56630151028807) (lf 68727060930667) (lf 126454038577176))) (node (node (node (lf 10134659219) (lf 139652204838996) (lf 10134659219) (lf 10134659219)) (lf 12282388643) (lf 123709085573321) (lf 25233924152)) (node (lf 2214830107) (lf 136901614280873) (lf 8389402653) (lf 3162383)) (node (lf 99517413531813) (lf 17114259631) (lf 1044962122311188646) (lf 3309923)) (node (lf 4094009381) (lf 12101532526851584983048) (lf 1135039063399415980) (lf 131952670539816))) (node (node (node (lf 117110136283283) (lf 2031736) (lf 117110136283283) (lf 117110136283283)) (lf 846777897163571364) (lf 5704818709) (lf 2089087)) (node (lf 6375612447) (lf 1548349) (lf 123710025195679) (lf 3277089)) (node (lf 100617059377319) (lf 17248559293) (lf 132506789404841) (lf 3424627)) (node (lf 7449485359) (lf 129207314784459) (lf 69826438291503) (lf 138550545711156)))) (node (node (node (node (lf 1122313) (lf 136351925076026) (lf 1122313) (lf 1122313)) (lf 11216124826914795126824) (lf 1062963875027697860) (lf 9372026984762097385646)) (node (lf 819742003801809042) (lf 66524279136309) (lf 16711852185) (lf 141304224686305)) (node (lf 106113677893785) (lf 103916399665325) (lf 1153045214564843680) (lf 3424567)) (node (lf 6789194545579406164104) (lf 1613893) (lf 131407546245323) (lf 3506559))) (node (node (node (lf 647199) (lf 128656283091016) (lf 647199) (lf 647199)) (lf 3557187619) (lf 16040714439) (lf 8892402629997261095088)) (node (lf 87421711769747) (lf 106115288719541) (lf 6510305357) (lf 3350935)) (node (lf 12013854883) (lf 12953542815) (lf 61029808365607) (lf 3211601)) (node (lf 129205167055019) (lf 127007083520195) (lf 68727060930637) (lf 138548666662936))) (node (node (node (lf 12013723795) (lf 131956025983066) (lf 12013723795) (lf 12013723795)) (lf 1482805) (lf 132506252353737) (lf 141303956185273)) (node (lf 270365) (lf 9150449853405433495704) (lf 1826911) (lf 3293455)) (node (lf 1368103) (lf 1144019870952112286) (lf 66528037642343) (lf 3359083)) (node (lf 12684992683) (lf 114912455614601) (lf 1957999) (lf 100067638165556))) (node (node (node (lf 810733705035423890) (lf 131956831289446) (lf 810733705035423890) (lf 810733705035423890)) (lf 846777897163456660) (lf 1827015) (lf 141304358887647)) (node (lf 10805829787) (lf 68723839311931) (lf 140202833862863) (lf 3162407)) (node (lf 127005875298467) (lf 17248559281) (lf 136905372803273) (lf 3424633)) (node (lf 1450159) (lf 129207314768067) (lf 132507192090831) (lf 123157516910646)))) (node (node (node (node (lf 110512261243017) (lf 119859653066816) (lf 110512261243017) (lf 110512261243017)) (lf 106114751783081) (lf 7449747535) (lf 13577312605488510992432)) (node (lf 10330428900450345598984) (lf 66524279136297) (lf 1117015867118911640) (lf 141303956119745)) (node (lf 1008911880453079192) (lf 139100906021021) (lf 6913024035) (lf 3277117)) (node (lf 8560118009301034123400) (lf 117111478853827) (lf 131407411962059) (lf 100065759117336))) (node (node (node (lf 1695919) (lf 119860995244116) (lf 1695919) (lf 1695919)) (lf 3691405331) (lf 62127843434569) (lf 811059)) (node (lf 120409073885339) (lf 106115288719529) (lf 8389353557) (lf 3547567)) (node (lf 1351717) (lf 17114341559) (lf 13208364209916567142438) (lf 3277149)) (node (lf 1417261) (lf 13893165251) (lf 139104396091627) (lf 105564391079976))) (node (node (node (lf 29138736029715) (lf 126458870415456) (lf 29138736029715) (lf 29138736029715)) (lf 11363446580124630417428) (lf 6107603027) (lf 2072701)) (node (lf 10537361557) (lf 1414163272303001626) (lf 69825498701903) (lf 3277077)) (node (lf 56628003282983) (lf 1581121) (lf 66527500754985) (lf 3285391)) (node (lf 15906250925) (lf 15638012101) (lf 62129856897103) (lf 116560312827956))) (node (node (node (lf 1237015) (lf 136355146301546) (lf 1237015) (lf 1237015)) (lf 11437233557518980268054) (lf 1745097) (lf 141304359002361)) (node (lf 1302683) (lf 68723570860077) (lf 14967070879) (lf 3162411)) (node (lf 1035927981531652258) (lf 141300197695649) (lf 1117024664621465800) (lf 3539321)) (node (lf 16040452267) (lf 630859) (lf 132507192058031) (lf 131953610063926)))) (node (node (node (node (lf 368669) (lf 128655746220096) (lf 368669) (lf 368669)) (lf 132503030833321) (lf 14027448523) (lf 141303419363561)) (node (lf 12416393367) (lf 66524816023605) (lf 6107586587) (lf 9482770504547611443392)) (node (lf 6644080675) (lf 139101174472877) (lf 15772475619) (lf 3440961)) (node (lf 58827831861283) (lf 116561655931074) (lf 1071986469458493610) (lf 116558433779736))) (node (node (node (lf 1812111379) (lf 128657088397396) (lf 1812111379) (lf 1812111379)) (lf 12550840499) (lf 62128917192777) (lf 1851570)) (node (lf 837756402579759250) (lf 106115288703145) (lf 6510256205) (lf 3195149)) (node (lf 1315079681447600162) (lf 12550856863) (lf 128108608413863) (lf 3342687)) (node (lf 7315234859) (lf 1035941177416278210) (lf 139104127639725) (lf 123156577386536))) (node (node (node (lf 46732801187861) (lf 139653010145376) (lf 46732801187861) (lf 46732801187861)) (lf 99517816152213) (lf 6107586579) (lf 140754468831420)) (node (lf 846764701413228692) (lf 12685107355) (lf 12913153249393756454942) (lf 3162395)) (node (lf 10847144907794660253730) (lf 1441187618644951072) (lf 62129453998121) (lf 3457393)) (node (lf 8707709976289488486564) (lf 58829979607107) (lf 69826438324327) (lf 126455917625396))) (node (node (node (lf 1252030385236402194) (lf 138555109113976) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 12282388647) (lf 2040033) (lf 141304358969585)) (node (lf 35736342749209) (lf 68723839311925) (lf 17114587295) (lf 3178801)) (node (lf 89462576903014139050622984) (lf 6644342851) (lf 1117024664621220008) (lf 3391869)) (node (lf 1450033) (lf 7315497029) (lf 131407411994831) (lf 105565599039546))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x219c430854f10c9 0xa3c14a87d2910b 0x1fac14f87ce910f 0x153c3214887910e) (w 0x222e0a1826a9113 0x1912446c16b0a8d 0xa54410488f8a9e 0x224632186470a9e)) (q (w 0x224e1c283830b35 0x1b2244ac6c90061 0x1401886a70ef6 0xe3244bc15b02ba) (w 0xbfc32d489987d2 0x223631e888c9137 0xfb444ec4f90945 0x16fc2de802a913f))) (q (q (w 0x14d629a88569143 0x1dac385c7870e15 0x1af2452c2731147 0x1401186a30ef2) (w 0x1494293800c914f 0x14941f785a09153 0x22b635180049157 0x1afa457c5d10a65)) (q (w 0x22c601186a98d52 0xf9c01548b38d92 0x22de0fc8134916b 0x22e6125824d0019) (w 0x22ee18b83150055 0x18fa45ec3171141 0x56413948bf8a3e 0x230e05e84a49183)))) (q (q (q (w 0x1db23a6c7610e99 0x19e433a48c58f02 0xe2464c5f9118f 0x1972465c3450686) (w 0x19fc33a48cd880e 0x23460fe8038919f 0x168a3a7c7870e9d 0x17d401c48d38bd6)) (q (w 0x5942b5854691ab 0x234621788d091af 0x94a18cc3190055 0x1bea46cc22d05ea) (w 0xad414246fb8eae 0x231438348db847a 0x1c963b48724918b 0x195246ec3b50a8d))) (q (q (w 0x1e2a46fc2c30d2a 0x1dcc32548e18ee2 0x1972471c6f50d6a 0x1ae438848e58cfa) (w 0x1bca388c2d50d73 0x1d843b946f38ed2 0x13d423948e78e56 0x1dbc3b8875c91d3)) (q (w 0x23b63c3878491d7 0x23c633588ef8ed6 0x191a399c7810e65 0xc7c01548f391de) (w 0x23de2fd803891eb 0x1ac447cc76d0c8d 0x23ee17482d48d63 0xdea358c6b10e0d))))) (q (q (q (q (w 0x13dc23948fd8446 0x60e471818291ff 0x1952471c4d30cd9 0x1e043bf42c38586) (w 0x240e1dd84729203 0x15ac482c2c90ca9 0x13cc1f684aa920f 0x1ad635a86f49213)) (q (w 0x191c37ac8ef0cd9 0x1b863bd86e09217 0x243601880ad0d92 0x19aa487c4fd0071) (w 0xd4a488c66d083a 0x1dc438f491381fa 0x1de436f49158ede 0x1dbe359876e8dbf))) (q (q (w 0x23c2470c8e10cd5 0x1b7248bc88f0baa 0x24663ba86dd8e8a 0x1c1a48dc5c30055) (w 0x105c33447078f02 0x247626b8505082f 0xe248fc7070e39 0x23b43a0492183f2)) (q (w 0x248e1da85428e83 0x13f4492c6070ce9 0x24a60b58544924f 0xd4248dc5c11235) (w 0x1794334492b83f2 0x24be18e8660925b 0x1c2416b86b30e29 0x1d243c387288d67)))) (q (q (q (w 0x1d2621f85048e53 0x1b42498c2f505ad 0x1cfc357c0310d5e 0x8fc18582668da3) (w 0x24ce2e0802a8e7f 0x105a47ec2bf11f9 0xc8c4994415882a 0x23b43be4417864a)) (q (w 0x24d60a782849267 0x1db249bc51f0a85 0x5bc14249398e66 0x24f62fa85429277) (w 0x1caa49fc8f10c85 0x1dbc321472b8ec2 0x58c14249418f16 0x251614a86469287))) (q (q (w 0x23524a3c21d0331 0xecc2a148d58bee 0x252e18e82689293 0xa844a6c0110131) (w 0x25461908660929f 0x19742e185c10056 0x20ac2af87c08b87 0x11fc42a495390ca)) (q (w 0x255e046803892ab 0x151249ec3bd1279 0x23d24acc5f702da 0x5ac0cb48f58642) (w 0x23a4aec2b712b7 0x1a442e1404f809e 0xe0c20283a08b87 0x1cb63bc872c92bf)))))) (q (q (q (q (q (w 0x25861ef83dd114d 0x17a4367873d0eb1 0x17412a45e98062 0x22b24b1c22d0eb3) (w 0xa9432346a58d4a 0x259635e8022915b 0xa7c11682e904a5 0x16e02d825492cf)) (q (w 0x9d24b4c5df0cd5 0x22cc018496b8456 0x1a9e3bd86a69167 0x1c3a378c0050de2) (w 0x9d2470c27311c2 0x116c453496d9146 0x1694332496f88b2 0x25ce156864a92e3))) (q (q (w 0x14ca4bac2af06f5 0x10fc30d49778bbe 0x25ee21f861492f3 0x14c24bec23304e9) (w 0x1adc390497f8bbe 0x1c86358825a8d6f 0x151a4c0c3f10945 0x5bc2a5498382de)) (q (w 0xf8439686bc930b 0xb1c32a43e18046 0x1cb617386648d7b 0x185a4c3c5d30cd1) (w 0x158432449898416 0x1c00485289317 0x263e1558646931b 0x1d2a4c8c51f0b35)))) (q (q (q (w 0x1c3a3a5c78b0ee2 0x564299470f8ee2 0x265602e82569327 0xb3a4cbc98d0c7d) (w 0x94a165c2cb00d6 0x144c29849998456 0x1e1c3ad499b8ba2 0x1d143a1475b8f0a)) (q (w 0x1b2e36580308e87 0x18fa3a2c76d0c91 0x1d843af47858486 0x1d8647786448ebf) (w 0x19b24cec1650a89 0x23bc33447618ec2 0x19d24d0c643133f 0x18fa4d1c6790be6))) (q (q (w 0x23c23949a59172 0x2fa4d3c0090776 0x1dc23949a980a2 0x16662cc84aa9357) (w 0x18fa36dc7710db5 0x17f433a49ad848a 0x26c6105861a935f 0x94a4d9c6770ce9)) (q (w 0xcc435049b5845a 0x11e441d49b78cea 0x26ee1c183f09373 0x12a2363c7790d8d) (w 0x3ec23949bd81b2 0x270619c8038937f 0x270e116822b0fd1 0xaa4e2c3470071))))) (q (q (q (q (w 0xcec01c49c781b2 0x272e27f80389393 0x273623789210a91 0xe44e7c0f70949) (w 0x1d963b2863a93a3 0xa444e9c23304e5 0x102e205845093ab 0x9ac13380dd00e1)) (q (w 0x276607e835093af 0x276e0138029064d 0x20a24eec8c504a5 0x24c08387bf0022) (w 0x148c4c14829812a 0xd3c019834c9307 0x364466802a869b 0x129425181dd069f))) (q (q (w 0x17224f0c66113bf 0xb5a4f1c027004a 0x1b1c37f49e58466 0xa42e349e78062) (w 0x113c31945c58b8a 0xfac1c645c78d32 0x27ae00d819893d3 0x26824f6c1250295)) (q (w 0x177c33449a189a6 0x1e043bf865a93df 0x12406b80728eff 0x8c354870080e7) (w 0x133c23946a9841a 0x1a9e35380048e03 0x196a13bc9ab04ed 0x1cf436249f18b4e)))) (q (q (q (w 0x34412a46c58046 0x27d626c866c93e7 0x8a4fbc1eb04e5 0x196c1838305098a) (w 0x27ee0e881b493f3 0x94a363c6c70061 0x16ec01549fd8382 0x17bc01c49ff8b72)) (q (w 0x1dfc3b64a018be2 0x16b42d580228eff 0x1b243bd86bf13f2 0x1afe26385e10062) (w 0x1c22364c7810ea1 0x165425447098ee2 0x1d463b786468b2b 0x1dfc32349f98f06))) (q (q (w 0x28163a085049407 0x281e31684250c69 0xd72504c3bd0a95 0x1ba2505c107053a) (w 0x1409e86a30ef2 0x26ea351c5150a2e 0x148c46b49bb880a 0x234e28f88d291af)) (q (w 0x265a4acc52312b1 0x1aac002499780a2 0x1635680048d57 0x8a356c6c30045) (w 0x1b3401840238d82 0xc636780308d83 0x1472230c73108c1 0x1d8c31d451d8e8e))))))) (q (q (q (q (q (q (w 0x18ee3b3863a8d87 0x1c4a361c7870d85 0x1e043b246cd8f02 0x18ee3b8863a8d9f) (w 0x1bda377c7790ddd 0x1dec36946f78ef2 0x1be63bd86f88da7 0x1aea230c77b08c1)) (q (w 0x1da436a46bb8ed2 0x1b663b486d88dab 0x1aaa375c7690dd5 0x1d5c35646ab8ed2) (w 0x1b063ab86c08d5b 0x12018c73d0061 0x92400640058e32 0x41c15383608e27))) (q (q (w 0x166c0e885a28e33 0xa46148835a83a3 0x9ac13481d90291 0x1cf62ae86448e63) (w 0x1d1e2cd81d10b99 0x1d1a3abc027017d 0x212a3b1c3830732 0x1d9e42a87658962)) (q (w 0x218a3b4c0bf0951 0x4ac13347718b4e 0x219a3bcc2410c7e 0x14842a1477b8aba) (w 0x1e1e292863e8f03 0x283629382410c7d 0x323b8c77110c9 0x28462918a0f8a42)))) (q (q (q (w 0x1622509c0f9017d 0x144c4bb4a158ba2 0x1eac4d8879292ef 0x285e291800c9363) (w 0x286621684290719 0x7462d181d10365 0x167250dc0370852 0x152a50ec1b113fe)) (q (w 0x440c34a1f82da 0xa5c3c94187855a 0xab43cb4a218532 0x9a2510ca210f6a) (w 0x22ca511c06d0636 0x272a512c43d0872 0x6942cf4a2789fa 0x1ecc14787b49453))) (q (q (w 0xa5c15187ce9457 0xa8c3e94a2b9456 0xa7c3d947d38f6e 0x22523e9c7d30552) (w 0x1b3c3c44a2d8dc2 0x28c636c86ca945f 0x1984519c3211141 0x8b43674a358cba)) (q (w 0xe540028722946f 0x1c8e05588a6872b 0x114251cc2030c31 0x14640d144218842) (w 0xd6a51dc6f70d4a 0x1e4251ec20b0536 0x5644bb4a3f8d6e 0xbc409d82529483))))) (q (q (q (q (w 0x2916105835a9487 0x28f63e48a3d10f5 0xd6a523c2a30c8d 0x19120bec96702fa) (w 0x11743674a49933e 0x1d82526c5191497 0x15844154a4f8546 0x293e23b8a4f14a3)) (q (w 0x293c529c4d31095 0x295623c8866949f 0x293e3e0886b149e 0x1d8252bc37d0755) (w 0x117c35547618552 0x215452787dc94b3 0x296e24387a4949f 0x1a9252ec4ad1075))) (q (q (w 0x212a52fc45908b6 0x4ec4b74a6194ba 0x1754335496f8272 0x290e1168a4294c7) (w 0x12fc4584a658546 0x293c53044c38986 0xe0c4de4a4f90aa 0x1234206839d0056)) (q (w 0x284a246c1dd08da 0x23342548a138092 0x278424680dd0056 0xb44330865d03ba) (w 0x19844ef865c891b 0x18436a86ca93bf 0xd7401f80c70402 0x95416b835b1416)))) (q (q (q (w 0x24360f4890c818f 0x293c434848d1075 0x2986267866c891b 0x284c2364a6793be) (w 0x23d4466840d0952 0x1e2c3a887d30642 0xb443e489df14ce 0x219a509c6610cba)) (q (w 0x2782534c78b0ea2 0x1974534866d099e 0x29a6151886693c3 0x31a4f0ca1313c2) (w 0x20ea063c22d05d2 0x31a4f0c86b13c2 0x1ddc38386cd0d6e 0x441e540c78eda))) (q (q (w 0xb6c01f80ac9427 0x29ae37086f90346 0x21a2230c4610d9d 0x1236527848d13c2) (w 0xfc05681e31459 0xb5c16a825506b6 0x1e2c384822d05d2 0x1e4435b87890d9a)) (q (w 0x2786375813c83c7 0xbcc516c05f04a9 0x4041ae4a6d845a 0x69c2ce4a6f85d2) (w 0x247c12a41a78a4e 0x18ea48fc05d1416 0x68c35584590a32 0x2b437186e50df6)))))) (q (q (q (q (q (w 0x804103813900b2 0x26d412a82d705aa 0x29b411682e906b6 0x80c51242078e12) (w 0x246c43286170c2a 0x274c3f842038b4a 0x1b9425f86ac8df7 0x95416b8059015a)) (q (w 0x29b4116866105ce 0x1e2c3c486cd0e12 0x206a538c4990cd2 0x1b343c886b7040e) (w 0x206a103c78b0f12 0x29ce3c886b714de 0x11944b28a3b0c75 0x95416a8059097e))) (q (q (w 0x1b3409c866105ce 0x290c536822d0f12 0x19a4016878b0e12 0x95c02e8a5a8c77) (w 0x1c245218a710c76 0x1f0411686690f16 0x12640f1881a8c77 0x78e3c5870914da)) (q (w 0x170c101848312a5 0x29b40f1865d12a2 0x1e2c3c687090ebe 0x4ec31d84d709b2) (w 0x19820f1c66b0f82 0x1c244da820385ce 0x78e0f1866b0f16 0x218a103c499040d)))) (q (q (q (w 0x228431dc8650ba6 0x254632e89510b86 0x299c4a88a73040d 0x296a0f1c1e30f82) (w 0x78e0f187c10542 0x1b3416b890d05a9 0x27dc518807c840f 0x81c386407d84ea)) (q (w 0x29b412a805900fa 0x10c16b4207845a 0x1c2c35c827500fa 0x81e11682070e0a) (w 0x191a4a8c4c31129 0x29416b4a3b91e2 0x296e33184a505ce 0xdfc16a825108d1))) (q (q (w 0x178c2f381e90a3a 0x25bc36288950d9e 0x4e411684bf0986 0x29b436687330276) (w 0x1364335876d0e0e 0x1dac476866d09ae 0x946433813b8c8e 0x12921bfc1e91165)) (q (w 0x1aec00a451d814a 0x60405685610dc6 0x7a40f5817f05ba 0x136426b895103ce) (w 0x1ad4366866b0cda 0x29b43b588ed0ee6 0x95c02e80591486 0x8b4323876d0e0e))))) (q (q (q (q (w 0x1f041288867002b 0xe20bfc1e30932 0x13cc01c4181877a 0x1cce0c0847304a3) (w 0x1f040bf81e314d1 0x78e123871282ff 0x21aa389c2e9123d 0x5fe2468a4f02fe)) (q (w 0x13cc246c3330071 0x25be09681b2923f 0x5fe42a817f10d1 0x1f7a527c5651245) (w 0x1f72533c7e30baa 0x161c0d1417f82fe 0x6fc388870494d3 0x130442a47119486))) (q (q (w 0x2992539c17f14e3 0x1b9405646b18d62 0x290c12a86ad007e 0x4e44534a65845a) (w 0x16ca53ac9b51486 0x68a53bc6c50ea6 0x8b43884a798b0a 0x178c2ee85b28e23)) (q (w 0x1b3453282d68b67 0x19ac3c587890e12 0x1b1444a87530b66 0x196c26287111162) (w 0x135c26c822d05ea 0x19ac02b890c8b67 0x23b412a82d705aa 0x1e0c3be87090d72)))) (q (q (q (w 0x136411682f50b66 0x44220475389ae 0x68c2d38505012e 0xbc07480e300c2) (w 0x1cbc37b86d7005a 0x1ab409c803f14ca 0xb5c16a88b112ca 0x1b343a189b504aa)) (q (w 0x1e243c786db0e12 0x1c442d9866d0f16 0x8b417a865b098a 0x182071c499005f) (w 0x2b437186d50ea6 0xb5c336803f09b2 0x1c2435c88ed04aa 0x38c220c7830efa))) (q (q (w 0x38e24c822d05ea 0x131c22084c7005d 0xbe24c822d05ea 0x2952220c47b0f59) (w 0xbe41d802f0546 0xb5433581c906fd 0x1c1c36688ed136a 0xdfe116876d0ed6)) (q (w 0x191c2d9c4790f91 0xbd432d84c506fe 0xdfe26b84d9098e 0xb54335803f1219) (w 0x1ae4476825505ae 0xdfc3c1877d0e12 0x8b417a84d909ae 0x2784011437f898e)))))))) (q (q (q (q (q (q (q (w 0x6ec08e84c50dc7 0x1c2436689b505aa 0xdfc336878b0f12 0xdfe11682f5098e) (w 0xa94388c47b0f25 0xbc3dd837f0b66 0xbe539849902fe 0xdfe26686ad0e6d)) (q (w 0xbe435802f10a9 0x3a607480430159 0x1e942d9c4851055 0xbc3b2817e8e6f) (w 0xb5c24e866c805f 0x1db43b586cd11da 0xbe017885482ff 0xbbc24ec10706b9))) (q (q (w 0x1e3e20184508ea7 0x564452c8a50c89 0x8ec05649e18aae 0x1f7216cc2d505b2) (w 0x177451c402f805e 0x196c0df82d49473 0x1a443d54a5585ee 0x1ac2539c7af0f36)) (q (w 0x4ec00a46b18546 0x66c2ce40158546 0x1c1c09d825694f7 0xa8411688ad0eda) (w 0x8b4389413b80ba 0x8b4179805a8e27 0x29f624c801480b7 0x21c15c83710145)))) (q (q (q (w 0x1c6c14d835c8573 0x208c17482d70d72 0x1cc242801d0572 0x8b43d684a5014a) (w 0x1ae628184cf14fa 0x1a4444a85dd10f5 0xba417888230986 0x1fe4145866b040e)) (q (w 0x135c26c801510fe 0xae2103c4990d72 0x68a145c485003a 0x54444a82b98df2) (w 0x274c4fb82dd0ba6 0x210414587ed0cd6 0x205405280730d22 0x31c25286cd0e16))) (q (q (w 0x1ac4523876d0ed6 0x2114421879f0546 0x1364267822d040e 0x1acc521420789ae) (w 0x177444a84c305e2 0x1c4c411869110f6 0x21fc25280a50cd6 0x1364267822d0276)) (q (w 0x22c209dc2a109ae 0x4ec41d46b38802 0x7a44a8413b840e 0x81e16e82d7037a) (w 0x191c3e9828b1455 0x19ac10387150ede 0x19aa145c4d709b2 0x22b43b686cd040e))))) (q (q (q (q (w 0x294039828b0f26 0x4ec3e487bb094a 0x8b426784d909ae 0x4ee17989f280e7) (w 0x1ce01780730cd9 0x1ef441b801510a1 0x56039866d09a6 0xb5402c80eb1219)) (q (w 0x1ce116825505ae 0x29ca00ac01510a9 0x1a4440d420788f6 0xbce23d87a08517) (w 0x95a09dc22d0275 0x68c000813900c2 0x1b4c37c82070ba6 0x19ac16e81e9112a))) (q (q (w 0x1364231822d018e 0x133c25280a509ae 0x1c1c09d86cd0d62 0x1c441518a470eda) (w 0x54269802f05e6 0x95e4508664840f 0x11b404580d700dd 0xf2c1d2838f08e6)) (q (w 0x1584008843b0792 0x1a4441842f38122 0x5641d546b99026 0xf2c3fb818506fa) (w 0x10ec17982110792 0xa2c45887250e06 0x133c44a86cb0062 0x158415284d709b2)))) (q (q (q (w 0x1182108c6b90022 0x68c00080030246 0x8442e988950df2 0x1364269846308ee) (w 0x32001c1e909ae 0xc2524211816a 0xb7416b82e9099e 0x133c11684a5014a)) (q (w 0xa94383805b0d9a 0xf2452b83ca8007 0x11dc39288270022 0x17542ee8a250d96) (w 0x205c348884f0aba 0x1ac43358003018e 0x134c00a8463005e 0x1cac35a84d709b2))) (q (q (w 0x1db4383805b0ee6 0xe10382a50c8e 0x8343e3855b0c35 0x1c0c2d286910876) (w 0xc433287b71162 0x7a417382e9112a 0x19ac16e82d7037a 0x129423b80a50f72)) (q (w 0x8b401780030f7a 0x136426984cf002a 0x1dcc3af86cd09ae 0x191c3b6870700b6) (w 0xe4348207054a 0x282c16b86cd0e39 0x11b2063c22d05d2 0x1994450839d01ae)))))) (q (q (q (q (q (w 0xf9c1f7847711ea 0x1a4443d85d310ee 0x19ac22080c71046 0x214425184a5014a) (w 0x133c269800310fe 0x1ba001c015005e 0x218a00ac0d70092 0x20aa063c861126e)) (q (w 0x5c42a5420788ee 0xeae1f7800c85e7 0x19b221dc3f90a09 0x3e425440038006) (w 0x11861cb800c8883 0x1ac62ff86010071 0x91c35cc5270c7d 0xe00188548da7))) (q (q (w 0x291a0bec2e902f9 0x1f04001878b0ede 0x1c0e1748a0a8007 0x219a388c6f70345) (w 0xeec00640038006 0x1eee19981808e4b 0x212c263846301c5 0x130441d80030962)) (q (w 0x1f02001c7c10006 0x215400180e38546 0x1b54030400390ce 0x110622084a28dab) (w 0xe723dec42707e1 0x225241bc381079a 0x134c2ee85d314d6 0x2444064813901d6)))) (q (q (q (w 0x290c16b866d0cd6 0x1b344768255136a 0x1c7c38e871b0e12 0xba414d820b06b6) (w 0x1a3434488651036 0xc0178869045a 0xa74389402f8f82 0x21de2ea88608e27)) (q (w 0x11e4001490d90ca 0x27ce23d87a48007 0x1d62512c4c11075 0xc5124a2b8542) (w 0x174c15c4003805e 0x4e407581e9112a 0x2152017c9110cd6 0x48c53c40038006))) (q (q (w 0xae6001886a8247 0xffe21e83ff0c29 0x1f7221ec6bb0045 0x10141ce42b98572) (w 0x14ca523c3830d77 0x12320a9c51702a6 0x41c1af448d866a 0x3252bc2a70a2f)) (q (w 0x16c432d4a6b8116 0x1d4a53cc2f714e7 0x1a4c4344753854e 0x21f4151873c94fb) (w 0x5f44104a7f90fe 0xba451e417d90f6 0x15740be4a3d9046 0x28f415186450546))))) (q (q (q (q (w 0x1dbc35b8a7f0d26 0x19b43c587910e12 0x2a061748a4482fb 0x2a0e3bb86b71036) (w 0xbc16a4a858542 0x23b452189b505ae 0x1c7438d87090d9a 0x208c51e82e90e3e)) (q (w 0x1dec5428645005f 0x1c26432822d0542 0x219a249c4930f35 0x2a04249471b8e7a) (w 0x1c2438d87770d6e 0xa6c411449390ca 0x29f4249829b8546 0x1eba0bec2b902fa))) (q (q (w 0x1bd453f44938902 0x105420d83c88e13 0x1b0437381088e37 0x211402e894f01ce) (w 0x1c6c33585dd08ea 0x1574280801100b6 0x1b7438484930546 0x1dd4383872b11da)) (q (w 0x20d43b687730ed6 0x21fc43e805b94fe 0x1d82084c3570d26 0x21ec41088310ac2) (w 0x1b9e37a873c8927 0x1c265408a3f0cd9 0x124c38486e71045 0x293405644938536)))) (q (q (q (w 0x1a9c37e86e50346 0x7a401886c1112a 0x4e4075803f0192 0xb5c16a89110cd6) (w 0x23b4521896704aa 0x1db43b587070d9a 0x20c417485610c8a 0xa6c116887b1042)) (q (w 0x137c25a88b08193 0x4e636088950e76 0x3240178a830e79 0x42414d802f8926) (w 0x32611682b902fa 0x1cda084ca3510c5 0x144c367417d8782 0x124e23e82b883d3))) (q (q (w 0x1b9e43382a30dcd 0x1e92384c5dd0cd5 0x174c335471b8902 0x1dac47681090e6f) (w 0x42643382a30e7a 0x2194084805b10fd 0x124c06482b906ae 0xa6c116802e80b7)) (q (w 0xe2017c49300b6 0x1f0202dc4ed09d2 0x11fc15c402f805e 0x1b4426f402f805e) (w 0x4260ee83268193 0xd6a14dc29d0eb1 0x29c0304493840a 0x1b9c43246d18156))))))) (q (q (q (q (q (q (w 0xb542c1866a8dcf 0x5fc0758a648e77 0x196c09d85af05ae 0x1db448087070d9a) (w 0xbd411682a30e7a 0xbc373886510ce 0x1c543c5873a805f 0xae423f802e81d7)) (q (w 0x5fe08f813c805f 0x6ee08e81bb0345 0x17445688c504a9 0x1c560dd82d48dcf) (w 0x18c239dc02f0f81 0x11d441d47598442 0x1ebe32288668ec3 0x24b2422c5eb0a89))) (q (q (w 0x18f40e848c589b6 0x22be28988ae83a3 0x15e02b823104a9 0x253e0b582bd0329) (w 0x186251ec0f5011d 0x27ea521c20b0aba 0x19124fdc2e503ea 0x29f630a8a6591d6)) (q (w 0xaa53fc0b70951 0xf22540c323064a 0x942e547298e52 0x1ac1344a83804e) (w 0x2a1e21484a8950b 0x152a544c5ff03a1 0x82c148427f84fe 0x2a2e11181988523)))) (q (q (q (w 0x2322546c0fb0145 0x6bc2ce4a8f89de 0x2a4e4fb866a9523 0x19a254ac2f51405) (w 0x19d254bc5db09ae 0xa943734a998cf6 0x2a76361876a9537 0xc2635687170611)) (q (w 0x29ca03dc07b04e9 0x3b43364717860a 0x17843634a7384ea 0x1b9e17f86e6953f) (w 0x191c550c91506b9 0x28b617e8a2c9547 0x14c2552c2ff06b5 0x10f4009441b8836))) (q (q (w 0x10f60e0835a8027 0x57a129c2fb04a6 0x10fc30c46f18de2 0x104c2214aa78416) (w 0x7960f2835a8827 0x11ca554c1f902e9 0x39c3364aab8506 0x128c218859a81cf)) (q (w 0x253e2b5894e955b 0x24a20ac4150885 0x112c3154443820e 0x24d603b8934955f) (w 0x445098413078d 0x147c3008a90878f 0x11a649c84688827 0x197249cc6931469))))) (q (q (q (q (w 0x4840af4ab18cf6 0x2ad628f854a9567 0xa3c11589dd0c89 0x2ade0e681b293bb) (w 0x89a55cc0d9017d 0x2a7432141d583aa 0x2af6206839c9577 0x9ca55fc2091165)) (q (w 0x1292560c22b0512 0x159c2e64a87950e 0x150c2a581731587 0x8fc0e88407070e) (w 0x147c120800d047a 0x79c44a4ac58486 0x2b1e335891101ce 0x904564c2430019))) (q (q (w 0x140e2818aa29597 0x249c551c3391391 0x5a42a24acd8cfa 0x1982568c567159f) (w 0x246a569c8a1064a 0xc5e330865d062e 0x296256ac23f1509 0xd4306445d88ba)) (q (w 0xf6252cc1fd06aa 0x76c45b4ad78032 0xc4401548b78a4e 0x8fc1338311861e) (w 0x2b6e0d885a095b3 0x1aea56ecaa90509 0x88c31646bb9126 0x2b7e1c28abc9127)))) (q (q (q (w 0x12a2570c3850739 0x15444bd4ae3817a 0x2b9e1c283a095cb 0xb92050c0a100e9) (w 0x19ec3304ae9817a 0x2bb60e2835a95d7 0x15fa577c389077d 0x6262a585430312)) (q (w 0x128a578c55b0c85 0xbbc32d4af387de 0x2bde2f3866a95eb 0x2afa12dc05d04b5) (w 0xa5413c4abf840a 0x2be62e7866a84f3 0x2bee25e84bb1161 0x197257ec0cf06b9))) (q (q (w 0xe1c1df4aff8b6e 0x6644f681969603 0x7140e5836093db 0x2c1633e834a9607) (w 0x24ba583c12513ad 0x1c5834b098cfa 0x2c2e0d8859c960f 0x522586c3130cc9)) (q (w 0xbd432d4b0f824e 0x2c4e26b892c9623 0x2c5602e828d04a9 0xa12037c00700dd) (w 0x2c5e11e80870566 0x19824ccc2891331 0x252401c4b19861a 0x28f60268a3c9293)))))) (q (q (q (q (q (w 0x2c0255bc127156d 0x7cc4b74b01884e 0x48e0df812292df 0x2b6a0dfc5fd1569) (w 0x148c50f4adb8a4e 0x2b462fb8ad0943f 0x61a4bfc51312fd 0x10c450d41878ac2)) (q (w 0x1d8e1c287629437 0xa373c2ab0dcd 0x93c39d40038cce 0xbe333802e8e77) (w 0x1cea001c24f0005 0x5e4017473b8cce 0x2c6e0fd8038805f 0x234258ec3491389))) (q (q (w 0x7f43054b1f81f6 0x2c8e30186749643 0xa742214b2589fa 0x257c251444380ba) (w 0x107c2018454964f 0x2ca602680be88ab 0x2cae3e882330f9d 0x14a596c1710a89)) (q (w 0x2bd2597c0890172 0x9ea598c66b1266 0x107c3c7427b8466 0x5b60b680388f1f) (w 0x15f2044c0890019 0x15cc31a4b3387ae 0x2cde2fc8674966b 0x25940f281210e21)))) (q (q (q (w 0xb5420080cd0b4e 0x2bd453c89d305ae 0x1b3448082ef0466 0x1adc3b5870b0eda) (w 0x10e430a47118eee 0x7f407e80388873 0x2cee0f7862e9673 0x273a59ec0b705c9)) (q (w 0x3d45944b3f81fa 0x23762b688dc9653 0x19725a0c68d1469 0x7d40d94ad395a6) (w 0x166c2cf85271687 0x166c0fb81b2968b 0x12241ce4b478b42 0x7ec0b94b4988da))) (q (q (w 0x2d36023808e9697 0x1fcc3fc88890fed 0x2d3e21584a28ff3 0xa142a38b1f0a89) (w 0x11cc242808e963f 0x2d4e450859c96a3 0x2d560ee81db04dd 0x2d5e14a87110c89)) (q (w 0x15a5acc40d08d9 0x2a744474057853a 0x2a76116829f053b 0x15225adc1430019) (w 0x15942fa8b5d8766 0x116422d889696bf 0x2174256885088b3 0x1f042ab886088b7))))) (q (q (q (q (w 0x2d0e1718b4296c3 0x2bb221ec1c70879 0x24442f441cb8396 0x1a3c18b4aed8cd6) (w 0x99c165826c96c7 0x2d9633c83168597 0x270214ec5130539 0x270633a80fd09de)) (q (w 0x22520d6c1ad0071 0x19b448884dd15f6 0x1c243b6890114f2 0x25ea57dc76b11da) (w 0x105c32e4b678b4a 0x50c13344178cc2 0x2dae1058a5696d3 0x2db617483411011))) (q (q (w 0x2dbe15582990fd5 0x2dbc3cd82950f2d 0x2b1c06786b296df 0x2a941ae889b038a) (w 0xbfc38f87830f16 0x128c05b88b48d67 0xc6c18c471f894a 0xc6e0b582848633)) (q (w 0x2a7a45ac06904d1 0x4cc0d94a9f8bc6 0x19d2099c59f0b36 0x28c06a81150a1a) (w 0x143648a864a822b 0x19d248aca2708e5 0x5c44a44aa58d42 0x440c14b718a8a)))) (q (q (q (w 0x246404a4183855a 0x25615680110c96 0x275c03880250291 0x6540e982269233) (w 0x147416b49d7832e 0x15742868b6a8a3b 0x157601e807e8a1b 0x2dae0b8818108e5)) (q (w 0x2dce11e82b10635 0x148c01c86071411 0xfbc5a34b7582de 0x1bae375802296ef) (w 0x18cc31581d70449 0x2dee508854a96f3 0x2ce25bec08b08e5 0x22c5084b398862))) (q (q (w 0x2dfe15b831a8117 0x1eea5c0c3bb0a95 0x41c42f47bb866a 0xcf419f80389707) (w 0x325c3c3bd170b 0x243c5be4b899702 0x2d763038b5c921f 0x2e2e01c83b71229)) (q (w 0x13fe5be84ff121d 0x2d72487c4ef1531 0xebc4464b5d8ada 0x249c58e4b8d8ada) (w 0x2e46141854a971f 0x60400685211716 0xd1c1a4867116ea 0xd1c1a4818096eb))))))))) (q (q (q (q (q (q (q (q (w 0x2dd45c7418196fa 0x18244e541818302 0x2e3a4e5c18109fa 0x1f020c0c1810ce6) (w 0x13ac4d14a5194a2 0x2e2e33c841696eb 0x29125c7c95f07b1 0x29c3914b938552)) (q (w 0x1c8e0418472814f 0x25e25cac57f0a91 0x41c0094a6594ca 0x51c1374013820a) (w 0xaa41058a64972f 0xc6445a4a658ab6 0x26ec25448b58056 0x159c0cb4a87950e))) (q (q (w 0xc4459e4b998446 0x2e6e27b8038967b 0x27825cec3f906fd 0xb140384b9f8456) (w 0x128a5d0c26704da 0xc3434f4ba389e6 0x18fa5d2c6650cba 0x25043364ba78a46)) (q (w 0x2eae1eb839c9753 0x2eb65d1800b07c6 0x21825d7c24b0c7d 0x2da25d8c8630a26) (w 0x190c4334bb3858e 0x19ac3c58bb58ede 0x218c2ef8860976f 0x19aa5dbcbb71773)))) (q (q (q (w 0x1dac4768bbb9772 0x21ac43387d30c8a 0xdac1b48630977b 0x2efe538883a86d3) (w 0x2a925e0c2af04cd 0x11a43214aa5866e 0x152c097863e88d3 0x24c61168930825f)) (q (w 0x35c05f4bc3900e 0x2f1e15c8806978b 0x2f2631884e10d39 0x18c25e5c66d10d5) (w 0x1c3b44bcd8d32 0xe844af8441004e 0xbc3f243a18016 0x7f40fa859c8ed3))) (q (q (w 0x25a43a58a408fcb 0x1f0443088630fe2 0x15d45e7c86b1483 0x219c5d4886a8aeb) (w 0x19125e8c4cf0a9a 0xd0c5e84bd396de 0x287c2ba80fd0072 0x2ce401c8343067a)) (q (w 0x2b6c1e684a301fa 0x2c2a6895f073e 0x4d21d0c3a1175a 0x9c5d541ab8356) (w 0x2c0038a87017e 0x149c3f243cd8066 0x21a21e6c3cd0aeb 0x28fc3a94adb8ee2))))) (q (q (q (q (w 0x28fe5db886a8ea7 0xe25e8c20b1035 0xf365d68b3f079a 0x2f5643586f517a5) (w 0xf345ebc24b174d 0xe742048bc897b3 0x15342b98bbc9793 0xb145994bbd9792)) (q (w 0x5040ef4ad595aa 0x2f3c2bb839b0056 0x219c5ea8ad5177a 0x7f4005854d17b2) (w 0xd0c19681ef03ea 0x2dc59f8039067a 0x2eb44dd84a3099e 0xe8454382df0cca))) (q (q (w 0x193c3bc4141879a 0x18c4204839c95ab 0x5140ef4b338ade 0x2ecc2bd839b0056) (w 0x2e9c0058ad51666 0x206c17f87dc828b 0x1e24480865b05ff 0xe6e3b8886b0cda)) (q (w 0x15345e7857110d2 0x7f40a08ba7028a 0xcf419681ef03ea 0x128c26780b70496) (w 0x2a1c16f86651376 0xe8459f80390686 0xe42ba83cd175a 0xca20a0cbad167e)))) (q (q (q (w 0x1d5a0a2c0270052 0xe7e1cf83a30012 0x18fa1d0c7710cb5 0x2f121e6c00d070a) (w 0xf5c1cf45758092 0xe7e4af80330952 0xe22bdc2af0e61 0x1d5e4af84411746)) (q (w 0x1d5a56ac23d1295 0x1dbc3d7439f873e 0x1d5e435866d0f16 0xf3605e82e10799) (w 0xe7c4af81410952 0x1ebe05e800c873f 0x2cce20283831755 0x10242284ba38946))) (q (q (w 0x13d45d143d587aa 0x18c4326869c8813 0x159c51f4bab87aa 0x19341b38269178e) (w 0x15341ea863106d2 0xe845da878286d3 0x1e0e15f826905ce 0x26ee01b89bb0945)) (q (w 0x21543d287530cd9 0x201c40d886b0f82 0x141c28486308ea7 0x26ec01b8bab175b) (w 0x10241a881fd03de 0xa1c3ab4bab967e 0x2e545b9839a9767 0x21a41eb846f08e2)))))) (q (q (q (q (q (w 0x1d4c434439b899e 0x133c1cd848f0ad6 0x11dc23c85768737 0x19c006439b8736) (w 0x2eac270839a891f 0xd340fe81f91376 0x10241cf8b3f06a2 0x1d4e52384a28737)) (q (w 0x15344358bb70aca 0x2e542b78752972b 0x102459f833304a2 0xa3c3f842518736) (w 0x11c006456f8fba 0x18f42a58a3e8ea7 0x1a54235846f06d2 0x7bc4dd83d50c62))) (q (q (w 0xd5401b81fd03f2 0xe7c59f854d04a2 0x26ea1b4c39b0812 0xda4128835509c2) (w 0x9aa128c409167e 0x2cfc48f4369847a 0x63a48fcba307ab 0x2ecc3c180290296)) (q (w 0x6c2a5863d15c2 0x11bc23d85770afe 0x153443483d708d6 0x133c0f781f914b2) (w 0x11e459f891f06aa 0x94448f83551376 0x2cfc0a084090736 0x12743d64251873e)))) (q (q (q (w 0x1adc325882310ba 0x19b43c587910ede 0x11ec142828710d6 0x14241a8834d03f2) (w 0x291c25184cf0ce6 0x2ca41eb864d00a2 0xb9c06c8367017e 0x9443328a870cba)) (q (w 0x9461cf8b3f0a9a 0x9440a083cd150d 0xe6e01b834a84a3 0xf3611682e905ad) (w 0x1f22204c31904d9 0x19ce40788810ed2 0x1da623984871479 0x1e0e01c842915c5))) (q (q (w 0x1eb60fe8a291689 0x2b9c3e4c0291689 0xe42518a1b0862 0x203e4af84410f5a) (w 0x208e3f882990f49 0x7f43d683d70d75 0x1f241ce491f84a2 0x2b845a346bb8d76)) (q (w 0x12a405f8027004a 0x203c59f8461148e 0x1aea3e4c14104a2 0x2401c843107ae) (w 0x94459f8ba30f92 0xfb401c46bb923e 0xb8c25447c98946 0x203e59c82e38b3e))))) (q (q (q (q (w 0x3248fc2950c89 0x286e57989bb9186 0x28a635d82510282 0x9440fe8b3305c5) (w 0x291c40742e38d76 0x1e0c128814108c2 0x2cfc35d8a2905c6 0xc441364141873e)) (q (w 0xb8e07b80be84a3 0x9a21cfc03706a9 0x14c0064461855e 0x1e0e18c82688d77) (w 0x14a407c7850019 0x3ec07b800d0492 0x15ee11e857a8493 0x1432514c2b306d1))) (q (q (w 0x7f433a450d8556 0x2a1e1588368947f 0x20f21cfc035073d 0x8b454d4ae192d2) (w 0x20fc570884695cf 0xe40fe854a95c3 0x2cce07e84f31242 0x2b2631f8a0d1591)) (q (w 0x183a4f0c29713c1 0x3ec01c4b958862 0x94611f82509747 0x21d25d5c4e30865) (w 0x21b25d9c86f0bbe 0x2ece5d985d50ba6 0x2f325dac23d0c7d 0x15d25dbc5f70436)))) (q (q (q (w 0x27943f84bbd81f2 0x2caa5e4c6cd100e 0x69c00649c39386 0x128c5de84a89657) (w 0x2e4595802a979f 0x6b42ce40b98162 0xbd416d4b2b8a4e 0x2f661208ba697ab)) (q (w 0x99a5edcbbf10d1 0x5a42a54bdd828e 0x147c5644bdf8c12 0x21945ab881a9593) (w 0x4d25f0c8070fe2 0x19ac435416182c2 0x16825f2c8ed17c7 0x128a0fbc59b03ee))) (q (q (w 0x2f443e04be789c2 0x2fa6068846897a3 0x20525f5c05d08d1 0x200c42087ed0e22) (w 0x18640e2861497db 0x8f41588266838b 0x69410a81de97df 0x8561f68aac834b)) (q (w 0x3bc30f86210a1d 0x3be27384a50172 0x284a30fc04d0019 0x5644ea462191ce) (w 0x27561d2897e91cf 0x284e25484411351 0x2ab643e84c110b5 0x1cc25f8ca0d091d))))))) (q (q (q (q (q (q (w 0xad41b4863f0256 0x2e9c3984bf3847a 0x166c0fb860e97eb 0x6ae0d580388c1f) (w 0xe25fbc1f70071 0x130441f4bf98826 0x269650889a497f7 0x18fa5fecba70019)) (q (w 0x2ab44204bff847e 0x300611587f0955b 0x92c291816d0355 0x6ae126863e82db) (w 0x1f023e9c7d30c89 0x2fda4c9c7f11326 0x18c210ac441042a 0x29025fbc4230862))) (q (q (w 0x2192520c86b0a9a 0x2fec42c45d38ba6 0x300e218860c97f7 0x19725cdc4f31735) (w 0x10fc41a4c058d1a 0x301e2b483a2906b 0x302601c80bb0955 0x1fec3f382a9173d)) (q (w 0x21cc3e5887f104a 0xb940fa81b490ff 0x302e1f48038973f 0x166a606c3e90019) (w 0x11ca607c3ed0bde 0x17c45484c119602 0xb0616088b49523 0xe3245ac3db0945)))) (q (q (q (w 0x93457443ad875a 0x304e2fc863095d3 0x305617083e90955 0x227260bc4f9166d) (w 0xe34006489d981a 0x30663648588981b 0x1e5260dcbb30cd5 0xb523cac2a3055a)) (q (w 0x129260ec2f5045a 0x1b42364c1f816a 0x308e1e884729843 0x2592040c0810019) (w 0x1faa612c4cb0992 0x1ed63fb87b51726 0x202a5c9c06708d9 0x1e4a2efc8090bbe))) (q (q (w 0x25a3c9c2a90556 0x23b44b44c2780ee 0x1534614c6430ed6 0x2c3a615c86310c2) (w 0x39c2824b0f839a 0x30be23e8bbe985b 0x21a2618c32b0fe1 0x1a3c57f4c33985e)) (q (w 0xb9407b8038986b 0x149c1258c0f1522 0xc544558ae9001a 0xc562db871f0352) (w 0x149400683d116f9 0x1fc411e863f141a 0xae42e1881b11ce 0x30cc61a8315100e))))) (q (q (q (q (w 0x1f04321876b0e16 0x30ac2be854d10c2 0xc0c57e43d1899e 0x22c2181c7770d6e) (w 0x135c26c8895098e 0x24e03b80929157 0x2ea257eca810cc9 0xf461e88c338a9a)) (q (w 0xf461e884770af9 0x2e4c23680b91789 0xeb205cc4a515e6 0xe21d6c52507de) (w 0x30de1968bc5865e 0x30e627b81af0071 0x77a1e8c3d110cd 0xc3c10f81a9028e))) (q (q (w 0x149c548803883bf 0x8fc59e802a9877 0x303c5488c08967b 0x30ea548c52507de) (w 0x128c00680bb07da 0x133c54888c3094a 0x2a442dd871e9523 0x43447e471f899e)) (q (w 0x2a1c1a64a918d32 0x30260a384a50092 0xc6454881a50f91 0x69a0d2c1470052) (w 0x2d220d3c00d15f2 0x129457980ef0aea 0x30240d340ef8052 0x29da0d2caf3034a)))) (q (q (q (w 0x1f7458884cb0992 0x1dac48088ed034a 0x3bc41d86430eda 0x6dc2c086130a9a) (w 0x2be405c40ef900e 0x131453b40b98052 0x2f6c05c87dd1622 0x1dac48088ed098e)) (q (w 0x3bc42a86430eda 0x15340db8869100e 0x160426783d10c26 0x23f205cc1410e3e) (w 0x17c459540ef8d32 0x14945bb41a58072 0x303c0d241a78016 0x2c405a800d0a4e))) (q (q (w 0x129425183e70056 0x1c7c05c81a7099e 0x143c06a84a48163 0x2d6434883b14e2) (w 0x35c05cca4708d9 0x27fc05a84a50946 0x15cc05886230c4a 0x99a058c4cf07a2)) (q (w 0x2d61878147047e 0x218a06ac54d0c85 0x2c40d2c8611852 0x16ec0ef40b18a9a) (w 0x30cc0588866834f 0xa7c1ad40b190ce 0xf3414541df85d2 0x8b425280a514b6)))))) (q (q (q (q (q (w 0x128c1f38afd0fba 0x133c18a88070b6e 0x1534321876d0d9a 0x219c61988670162) (w 0x6aa058c8671856 0x51c0c7428b931a 0x1c0384315857e 0x17c6594847287a3)) (q (w 0x246a312c24b05c9 0x1a44331837b021e 0x2c6058886a8e3f 0x222209ac5270269) (w 0x21943e4c5d511e2 0x2c6058886710c2 0x21aa4b5c28f12d5 0x165459e40b18162))) (q (q (w 0xeac5e74595816e 0x22842df859500ca 0x90418e86650b7a 0xeae18e826704de) (w 0x2ae22cac9970019 0x26362528c23009a 0x191245ec8bd0cc1 0x175449f4a5b91e2)) (q (w 0x7044da4a9190c2 0x18c00641c185e2 0x2d26041800c967b 0x129227dc4fb139d) (w 0x13d433a4b7789ea 0x303e27c88ca9813 0x166605e859915d1 0x85629283ef0429)))) (q (q (q (w 0x143a574c57508d9 0x308c6084c298222 0x2945e187dc9857 0xf343f34bc3894a) (w 0x2f0c3f3c8251022 0x1db436684a5014a 0x2f0e058867901aa 0x1f0440d88e70fe1)) (q (w 0x12945c982e29867 0x2f0c31181411842 0x2c433c868317b6 0x12aa171c0b109ea) (w 0x13d407d80f71856 0x305c2fd80390c47 0x2c41718bc39812 0x21e65fd887885c7))) (q (q (w 0x2740958131031d 0x18fc047889d013e 0xd0c1708c2b0072 0xd041a284a50946) (w 0x18a42be80b11186 0x11dc5ed42e185c6 0xb8405886790d06 0xb8a170c0b109ea)) (q (w 0x23dc33a4629981e 0xb841718345182e 0xb8605886290162 0x2f0a171c2330d9d) (w 0xb8605882e10d0a 0x2bd416a85a514f5 0x18a617789010d9a 0x1292170c2e110cd))))) (q (q (q (q (w 0x3dc2ba48f795d2 0x1292574c4a508da 0x12145528bc3947a 0x2c461184a30856) (w 0x15dc23e82e10aee 0x2a8c3504c0985c2 0x2a8e1708c090162 0x9ba3c1c2bf0f05)) (q (w 0x308a607c2bf0286 0x1fc2615c4a501ea 0x201c40d8b57163a 0x3024170854d10ca) (w 0x2a8e0588aa30d0e 0x2d5e40382ef1035 0xe2551caa310d1 0x30260fe8623169e))) (q (q (w 0x30240588aa30ce9 0x144c50a4aa38162 0x302602684a4942b 0x303261dc481011d) (w 0x32606c42f0856 0xeb46118a0d1812 0xf3440d43ad87ae 0x12940528c3d8fba)) (q (w 0x3543b686cd100e 0x3561708577075a 0x1f741d6c29f1035 0x310614f87dc987f) (w 0x2c406a867d0ce9 0x30ac55c40d59546 0x163c31f866500a2 0x2a8c25284a30b2e)))) (q (q (q (w 0x14606a82e10aee 0xe6a06ac1d9138d 0x278c332439b806a 0x308c3118b29131a) (w 0xa543fa4597894a 0x165c0584623903e 0xb8402885771546 0x1e94221881a80a3)) (q (w 0x2c822cbc8550fba 0x2a644c6c4a30856 0x216408387a8938f 0x1fdc47387c69533) (w 0xfc2551c86f1042 0x110c3cc4c238856 0x201440187d10ffe 0x14602888668fa3))) (q (q (w 0x19d2615c44d0631 0x2ee4435498d931a 0x311611988069887 0x21a45df847f00a1) (w 0x31264b48862988f 0x11e40284c4b91da 0x1d4c3984c47988e 0x1ca63948530989b)) (q (w 0x313e43285d510d5 0x2c042938b7d0019 0x314657984a30c7e 0x12942518b010ed1) (w 0x12e025807098a7 0x99a62ac689082d 0x12e0ed8b550096 0x311c326c64d13bd)))))))) (q (q (q (q (q (q (q (w 0x101c251405180a2 0x1a2c330865d1502 0x215438987a4988f 0x206c40387dd1076) (w 0x1c262cc48718af 0x35206bc04901ae 0x35c134826b028a 0x314c11e8c5081ab)) (q (w 0x3ec60884aa98a3 0x17ec241803901ee 0x19fe33f8c17119e 0x45a467c47f17b5) (w 0x1682608c0df01e6 0x1ee20fbc1f7156e 0x1f1a2a9c8310aa6 0x154e2a985590aa2))) (q (q (w 0x1566467868913bd 0x315a60bc9df119d 0x233c60b868b0d1a 0x316e20385c8982f) (w 0x14a262ec48318a5 0xda431f81430716 0x317415a823d17e6 0x305c25284a301ae)) (q (w 0xfb42294369890e 0x36c253850f0922 0x19744ed88a101b2 0x2d043458c470cc2) (w 0x36c5a08c5881b7 0x36e467855906d2 0xda406d848318a1 0xda601f82d681b7)))) (q (q (q (w 0x2252229c8c91639 0x79429944a78bae 0xabc56a41e58bb2 0x28762938a1c8ab3) (w 0x261256ac371125d 0x8b45ea49858a46 0xc5610e831497ab 0x128a399c1710e65)) (q (w 0x14845994c1789ea 0xbe127802e9667 0x22da4fdc23f13f5 0x158404a48b78362) (w 0x4be291812e812b 0x4525cfc23f173d 0x107403941158aea 0x311e347841680e7))) (q (q (w 0x22da599c3bb1665 0x15840c148b78496 0x1afe2f186be8307 0x265e25489971571) (w 0x102e319840b0c59 0xa6e40d829b0f49 0x6640ca81ed02ed 0x18ce4ff8bcc83db)) (q (w 0xc5a5e6c0bb0949 0x4042824c518d12 0x317e102835e98bb 0x15c634a85711209) (w 0xfbc10a8a7f1141 0x18fc125824d001a 0x22ec1f38ae2842b 0x22f645e865c920b))))) (q (q (q (q (w 0x24241728c390b31 0x18f445480bd120a 0xe8a10ac869042a 0x21c4a14599881a) (w 0x24160f881969153 0x852484c1db0299 0x27ba10ac83b14e2 0x19aa3a0c5050e82)) (q (w 0x2184431897f0e96 0x261c3ad8aa68e97 0x2194431882b0f82 0x250e40d895310aa) (w 0x340b1864d13ad 0x120c00d84a30716 0xaf419e89ad090e 0x23a326c33d1736))) (q (q (w 0x25fe243847301f6 0x219441585510e95 0x25fa2a8cbb310c2 0x120c1458551074a) (w 0x41c21f87408aa3 0x219443187a51056 0x11ca3a0c81b10aa 0x1d741d286db184e)) (q (w 0xa9c21f8aa70e52 0x1e944158011020e 0x206c42a88650f82 0x2ecc4308bb112a6) (w 0x1ca626787408db7 0x2184243864d0db6 0x854145848310d6 0x121c39485508c9b)))) (q (q (q (w 0x21ac326848310c2 0x157c4164215842a 0x15462a9886f0f86 0x281210ac21517b5) (w 0x19ac2a9c107087e 0x17543d2881b1056 0x154c3d3455f90ca 0x2074336886f105a)) (q (w 0x36c267886b0abe 0x85642a8215090e 0x20543cf82930fd9 0x154e374813c8527) (w 0x203210ac4830429 0x92c35c455f9546 0x1ae63b484aa8c9b 0x1b6e10a8c5117b5))) (q (q (w 0x3162394c1f505c9 0x31545ed46db8db6 0x1efa10ac2150db6 0x201440c87ef11ce) (w 0x8640b381968db7 0x314c19582148433 0xcb401c47418906 0x85427b874b89e6)) (q (w 0xa3614689948ebb 0x2823a0c75d0e81 0xe4029872901ba 0x168a029c24d017a) (w 0x942e640a183f6 0xf5406d424d804e 0x9621eac2150e82 0x2d045ed475d80ba)))))) (q (q (q (q (q (w 0x316c4cb497f842a 0x1a346028661063e 0x36c27b821517b6 0x237a4cbc97f0e82) (w 0x15c41ea8bc71482 0x25fc3a08215132e 0x234421586b8842b 0x22f41a283411642)) (q (w 0x2f6c27a86771366 0x19fc10a84f501b6 0xd7206dc21509ea 0x8ac58a421581ce) (w 0x19fe499865a87ab 0x162a35cc22b145d 0x11fc06d47418a26 0x1514217854681b7))) (q (q (w 0x10ac21385429267 0x151c58d854292ff 0x218c2e9886a932f 0x28164618a108ba7) (w 0x5a42a34a2f81b6 0x7ec3064a418ad6 0x1f720fdc5470a86 0x302c2514aa39802)) (q (w 0x226258ac037006a 0x7f430648998772 0x248446885449643 0x2ece5e688d1932e) (w 0x2bcc0064c0181b6 0x2f44908b88984f 0x286c59084a50176 0x24242094a1b81b6)))) (q (q (q (w 0x2ffc5e6803902da 0x30042b58a1b01b6 0xa44c0490981b6 0x2ffc5e6816d029a) (w 0x286c484800b01b6 0x28bc06d8c010ad6 0x18fc60a800c829b 0x26120a6c14d0356)) (q (w 0x5320b6c42b084e 0x53606d8a05175e 0x53406d85631765 0x36c0a68563127a) (w 0x2f2a0a6c0db140a 0x21a432d877d11da 0x24262068c068efb 0x5340d58b330019))) (q (q (w 0x150a0d5cbaf01b6 0xe2218c42d0862 0x2c842a4495992b2 0x147c0a684f31242) (w 0x250a4c0c0db0356 0x26024a1c86b0ba6 0x2b8a4c0c14d08de 0x281634588bb119a)) (q (w 0xb9c5028adb0ef9 0x36c0d5851f099e 0x2f401c8729029a 0x36c0d5863d1422) (w 0xe23bec14d09c6 0x133c4a14a05867a 0x6ac2b5851f029a 0x26043be80db0ad2))))) (q (q (q (q (w 0x15a43a5814c8ad3 0xdc2fb89cc8ad3 0x36c2b1814d06a6 0x11c402945f78ad2) (w 0x237c32a8a1109e6 0x6ac0a685f70d2a 0x14e06d85690ac6 0x14c0a684f31409)) (q (w 0x2262029c14d01fa 0xe406d800d164e 0x284446180530686 0x36c5eb80db1186) (w 0x14c1a2805309ea 0x20344e987f6829b 0x15a630085a28357 0x5022fbc9190e61))) (q (q (w 0x265a32ac0db1212 0x2c7a3a5c97f070e 0x2b3a3bec16b057a 0x13e449248df8c02) (w 0x291c56f85a289f3 0x180e30188ca9213 0x241601c8b1b1209 0x3248cc63d0719)) (q (w 0x250e2518c0b02da 0x18fa4c0c247174d 0xe1c3c04a058a42 0x28be08387a49437) (w 0xd72567c0671421 0x5a42a44ae3820a 0x18fc5d38a0e9643 0x9c5944a0f80ce)))) (q (q (q (w 0x2ca625183f1094a 0x20ac42a8a650f81 0x29943e24b3390ce 0x148444c80389713) (w 0x2ebe2ad882a9133 0x26925d9cb6f0c8d 0xd0c46180bb1816 0x269627a84a50946)) (q (w 0x291c4d284f515d1 0x250a4d2c4f50946 0xdc1de839b16fa 0x22bc431494389ea) (w 0x1dcc3a6886110ca 0x4264f1810895d3 0x20aa080c101157d 0x291c47b4bd78aaa))) (q (q (w 0x11ec07a8a3d0682 0x128c2528b0108e6 0x66247bc4f5134a 0x20c210fc21f028e) (w 0x28d24d2c54f0aaa 0x15e456b4c018cfa 0x301e1d7838c95af 0x128a47bc47711ed)) (q (w 0x1c6440d4c0b87da 0x21543d287c117a2 0x5c10c471990ca 0x22b43d240178576) (w 0x2d843224bd18fba 0x30e62248038982b 0xcc01b851f11a1 0x20b42ad886e98a3))))))) (q (q (q (q (q (q (w 0x42432e49a5934a 0x15b459041098cc2 0x318647b883a98a7 0x22ca631cbd710c1) (w 0xa544e94c658602 0x1a8c2eb853098cf 0x29bc129803d12a2 0xa54174899904aa)) (q (w 0x15ac46f49998466 0xe1c2514c698a3e 0x307e60f8b5298d7 0x31ac2a54c6d8a3e) (w 0xbac4584c6f8a42 0xd6c0dc82d298e3 0x11545c742eb85d6 0x17ee2fd88c688ab))) (q (q (w 0x231e3f882951035 0x1db43668c3d100d 0x2cca5c7c8870c8e 0x45416e82c50b06) (w 0xf243f8800f0466 0x1cac36680a5087e 0x1db4403881b0ee6 0x1f0416281148b07)) (q (w 0x160c1e48aa7001e 0x2945c7882b087e 0x206c3b9872b0ebe 0x21544318baf0c86) (w 0xe941da849710ca 0x31bc59484a511d2 0x182419c834703f2 0xcc01b84f511ee)))) (q (q (q (w 0x65c619400f8686 0x3024047809d013e 0x21844cd83a511d2 0xcc40381f903de) (w 0x13d44c6867d00a2 0x1dac38587730e9a 0x4561a1800f110a 0x222432382951039)) (q (w 0x263433e81150ff2 0x165208ac4f5001e 0x1f840ff81930286 0x1ea454c871306be) (w 0x12941df848507a6 0x53c03b88e918d6 0x1c2c35b827304ea 0x27843b587770f8a))) (q (q (w 0x188c3fa82331112 0x2164405886d103e 0xdc47b8115107e 0x3c4c6867d00a2) (w 0x145a08ac34309ea 0x121417587ab041e 0x31ac25283bf014a 0x1dc52f88e90dfe)) (q (w 0x1adc0d5827502b6 0x1ddc36686cf0e16 0x22444f0876d0ed6 0x1fdc2898233052a) (w 0x21bc406882110ea 0x23dc08a884110b6 0x3c4c6867d03c2 0xd1c27a80370686))))) (q (q (q (q (w 0x1bf425f86c4801f 0x1f7417482d30346 0x20ec40d82eb10aa 0x1ddc35b86cd100e) (w 0x29444386430eda 0x18fc50684a50452 0x31b400680c50232 0x7d45798b530a9a)) (q (w 0x78447b851f18a2 0xd1c19c85810686 0x13d42fd800f0c0a 0x18140fa8c1e822b) (w 0x83e2c884a28357 0xf4c0cb8afd0599 0xd0c40342cd890a 0xf4c0c987b285a7))) (q (q (w 0x23a41d283bf1332 0xdc473827500ee 0x1dcc3a687f103c2 0x1ddc35b876b0e16) (w 0x206c322876d0e0e 0x4a44308855110e 0x149c31f8a0d0452 0x7e402883470672)) (q (w 0x4a627a8af303de 0x12143e1850d0f4d 0x1dc47483bf059a 0x1fcc14a823304ea) (w 0xefa175c857103a 0x9d403b88e9059a 0x206436d8233052a 0x1f021e9c0510fde)))) (q (q (q (w 0x1dc47483bf059a 0x12fe11988e704ea 0x2bbc24b808311d1 0x2bf43e7451391ee) (w 0x12fc24287970e26 0x12fe321876b0e16 0x12fe25f8afd110d 0x9d403b82cd11d1)) (q (w 0x27843db8afd110e 0xf4c25f87eb0466 0x190c3b5870b05d6 0xf9c28984f500a2) (w 0x309c0d5820f0f5a 0x7bc5798c610252 0xd1c08a888503f2 0xd0c2fd800f0672))) (q (q (w 0x219416984f5006e 0x2f6a007c4f50bf6 0xbbc28e411591ee 0x3e00781148253) (w 0x4a208ac6cd0251 0x3c43341298466 0x18244d98bda801f 0x3c27a88f701b6)) (q (w 0x6ae5d78866801f 0x1dec3e0420f90ca 0x2ff2169c865059b 0xe4c45942eb962a) (w 0x148c0b289328727 0x92c58a800c87a7 0x144e0b58b5c897f 0x82610485a90c2d)))))) (q (q (q (q (q (w 0x6420dac1cd0369 0x50c0b18bef03aa 0x1cc20e6c2b1113a 0xaa43e045178a46) (w 0x2a8c367451d9036 0x1f5c381879e8b07 0x5ca2c8c839102a 0x29e46124595825a)) (q (w 0x185426088348b53 0x190c3b9875f10aa 0x17ee4328adb0356 0x188e27a800f13a1) (w 0x125a22cc45904e5 0x12fc17546db91ee 0xbae1de88e90106 0xe6c17588c3011d))) (q (q (w 0x23a427c867d006a 0xbae27a8623077a 0xbac27f828316f5 0x3c1de860711d2) (w 0x266c43242eb8c46 0x23241d2886310c2 0x8fc13444bf89ea 0x26c4b587dd0626)) (q (w 0x12fc4748077013e 0x1dcc3b5874d0e16 0xbac44287f10c86 0x12fe27a86231192) (w 0x1b6c1d8828b16a1 0x188c01a84f5097e 0x2c144c644bf85d6 0x232401a800f097e)))) (q (q (q (w 0x12fe175862309ea 0x165c2c844f98682 0x1ddc36e86b70fa2 0x2b5c32181cd0eea) (w 0x13fc03b8087092e 0x109c20f895f11d2 0xcdc27c80510946 0x3c1758885097e)) (q (w 0x23dc31184f51192 0x250a0e6c623113e 0x13d44dd42eb806a 0xef43038899025e) (w 0x2c9c3118035001e 0x128a097c8f709ea 0x188c27a84bf884e 0x2154260887e89f3))) (q (q (w 0x4c40ca826b1076 0x2274125863f0256 0x73447b89b705c2 0x23c04d809f013a) (w 0x188c01a812f0516 0x23e27a84f911d2 0x173c2fc85fb1075 0x23dc1458b51011e)) (q (w 0x4bc0e68623006a 0x227c19884f509f2 0x15fa047c3410c46 0x2dec006854302ca) (w 0x23dc24b80831422 0x12145e1409d91d2 0x305c1f488e9013a 0x19d41cd868509f2))))) (q (q (q (q (w 0x188c04784f5169e 0x21e450a8aac813b 0x190c3b686c910c2 0x305c1ed809d110a) (w 0x1a1447b81cd15b6 0x23c5a786750736 0x188c44f84f50c46 0x1b345df87e6813b)) (q (w 0x62c1378bd10eda 0x2ae405f8a830c5e 0x129400c80a50aea 0x9f420f86db07b2) (w 0x23a460b84ff010e 0xd40078b27097e 0x302c175805111ee 0x27419b81cd154a))) (q (q (w 0x23c27a8623169e 0x249401c408f90ce 0x36c007809d89ea 0xe204fc08f11ee) (w 0x3c04f868105d6 0x23dc047814d01b6 0x23e2b586bc801f 0x3e27a89cf001d)) (q (w 0x27e007867b10d1 0x2fe0078c3b11d1 0x4ae4808b5713e1 0x203441081290fed) (w 0x207a094c00f09ca 0x4ac40587f50e22 0x2ecc3b686cd0252 0x21a4007848116de)))) (q (q (q (w 0x4a636681288257 0x1fdc094876d1289 0xd0c09541299042 0x3c33d86870d06) (w 0x2852095c867068e 0x3c27286c9116a 0x4ac51f412f8b4e 0x274095c00f09ca)) (q (w 0x2a3c01c409d89f6 0x3c272809d138e 0x27c43484fb0256 0x1edc156879a813b) (w 0xa2e2898b1c839b 0xd0405f842717cd 0x2ddc05d8039017a 0x274205ec00f0256))) (q (q (w 0x3c34384e505d6 0x263c097876c817f 0x169c57a87991012 0x203417783a0825f) (w 0x190c3b68901025e 0x9f414189d70aa2 0x6c5f3842711d2 0xe41cd848108fa)) (q (w 0x139405f805101ee 0x2ddc00786870d06 0x27409580bd1036 0x276431800f0d0e) (w 0x2f600784e50229 0x4ac00784e513a1 0x2fc5a78674817f 0x219c00784e5013a)))))))))) (q (q (q (q (w 0x53c2a68544813b 0x1c343b68273123e 0x147c2fe88070c52 0x206c6228295013e) (w 0x1fc400786871196 0x153c5f0409f813a 0x2bcc1df40bf9012 0x3c27288e908fa)) (q (w 0x223c119896c822b 0x4ae14a88731022 0x232c08a8077017e 0x3c34186870cf6) (w 0x9d405e870c817f 0xa5409580bf0466 0x19ec465811500ee 0x20c5ad40bd801e))) (q (q (w 0xa1c4438b6f0322 0x1a1c05e881a817f 0x3d425240bd801e 0x223a07ac00f09ca) (w 0x1c743b687b5017e 0x1294595861e817f 0x2fc4808af50b4a 0xe4302892103de)) (q (w 0x1fa43f982ef01ea 0xfbc05e87fb0fd6 0x139402881150946 0x1a0c343867b1196) (w 0x4a443e4051801e 0x274465809f00a2 0x3c33d86870d06 0x14604e889f163a)))) (q (q (q (w 0x23a4255847d1601 0x28fc01c80fb01ee 0x13944d7800f09ca 0x2c8c04e8051001e) (w 0x27400784e500a2 0x3e007847f10ce 0x1463c582950ea1 0x3c435409d8fe2)) (q (w 0x218c4a08986813f 0x5f204fc4cf013e 0x1e2c3b786470532 0x21ac43187f1130e) (w 0x133c007809f0356 0x7ea04fc86710ca 0x2f600784f308de 0x2b6403681db0055))) (q (q (w 0x295a05fc23f04d2 0x58c0ca40f58402 0x2e5c01541158286 0x24840cb41298632) (w 0x4ae01b8033042e 0x4be1d9844507b1 0x9ce0b48217032d 0x50c120831d1741)) (q (w 0x2c600780b084eb 0xe2170c3150055 0x25bc05042eb84e6 0xf664bf83f08143) (w 0x1b3a25fc5d317c5 0x12b442a44e58a36 0x13e641d884b09eb 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1008898684031033397),(2,224854557343762),(7,2089179),(9,29319255323512129057988617),(10,98966449619093),(11,72846340826355751168843929),(17,217708402933788),(23,1080933733517140009),(24,222656339492894),(37,586847658626514359212085313688),(39,819753549076562071),(40,210564597424183),(41,1144051209248342203),(43,11363487116369768685587),(45,15101321390),(55,810737553594581141),(57,427445830382119131187872100886601441648668),(61,11437233557518980210713),(62,6287821823396858951391669190328338),(64,873798943896707223),(68,106663500832919),(69,127008828219543),(71,1153058409308135593),(73,10330856755609555116052),(74,4464440851152175808532),(78,210568691523649),(79,9150666053128334041270),(80,71032730740510171787002023),(83,27505866598602031528951835),(88,136355080093915),(90,842274297536159913),(92,117111613096084),(94,72544183298066368863920347),(95,71636714043979869497786549),(99,1071984267951423590),(100,3542202753600092225566),(106,5111692164732180307130734076977304),(107,116558635663509),(109,136904634491092),(113,92367097372725),(115,210015244001311),(116,1270064574820999191),(117,126941897023481972852744242),(119,72846082535912671397879968),(122,11806353092075250327577),(128,279803768207655981692475416604),(132,77380587588830130530107572),(138,70124486763725866201800840),(145,1342132618984276011),(148,61662338072320388378099860),(149,8560158546096129646728),(151,70126220865768382243831944),(153,71939794188730202393526444),(154,8670771448846790983843),(156,237713202667306658816810270748),(157,1387141124581662749),(160,129758010237125),(162,1135019818925662394),(166,136903896236219),(169,13208364209916566904867),(176,68310876637340193592213667),(182,1040445327000658083),(190,1646616),(191,1315105519970877477),(192,17114652855),(193,4464440851153048338457),(195,89464975092337560468619289),(196,614090803816416128958354473145),(210,1053968765165707368),(211,8892389092256921264297),(213,136352864542825),(214,1058459173606678686),(218,1053937981793280162),(221,1342130966160039973),(223,1148547113099509926),(224,11363460092572981403693),(226,13577312605488242360365),(229,1441211808504807469),(230,7084306412612870471737),(232,71939757146614470708412578),(234,1080969476370210990),(239,11806461178467112624176),(241,13020618931),(242,59489443462254038597257619239506214959),(244,1878059875398467634),(246,574473698252265855907775398024),(251,8707921672961711882405),(253,628946084140271246017618886854),(257,17181941821),(259,1744968),(260,111225344864161332294328365),(263,136355549610089),(264,986394981894955163),(266,115464222261397151128420383),(268,72846340749794557503545480),(271,72846340749793457857699976),(292,873798943896756372),(294,138554573168797),(296,918837140468826260),(297,96725429056284504722128941),(299,139103993036956),(301,93090424327065744601022489),(313,70126220802706440843501704),(314,626461740068100451349329838226),(315,93699942266246004316979238),(316,11437526296992653033494),(317,1396148323769171990),(319,8781690634857772146867),(325,1148544912062865577),(326,93090424304546096995401753),(328,11806425149670160785449),(329,7822284278447064383545),(333,93094372344644627551658034),(334,36574175489444981374386226),(348,1144037462735388731),(352,7527140876319328665753),(353,1153058409375342773),(357,5030565002197725974164590453653668),(358,136350717059177),(361,136355549347945),(364,777511577262185825677240156188),(368,61662338058802992224895112),(369,1878054926186668087),(373,574474001295427046650863141000),(377,8781690634857772146863),(383,105565196886077),(385,1697925783357947933),(388,22971952030670855738851356),(392,112162871140533),(394,7121258459103539544200),(395,140754468872379),(396,112163139592373),(397,8523224525002509721750),(422,139650863153334),(423,9445872488058130366619),(436,11584825526706189279251),(447,3542180232303286255644),(457,210473383425532540429361463324),(458,2804229396314603143186),(461,113812339900598),(463,139651869786294),(464,1711499815500619836),(469,76473229046734372405158052),(470,105561236906037),(483,55834228730646468823211289026794692633),(486,1414166021082095642),(488,954852741670437013),(489,1044962121035882659),(490,11363577188362450542617),(492,70730720777161780380655810),(496,27203708975719462916685852),(511,111225344864159682557222981),(516,7527140876319328600212),(517,633898146676441619514552549552),(521,1062978720179380399),(522,115464812557233350773448780),(523,140754468872373),(525,108202919607636519910367311),(528,1008921229187940551),(536,1044962122311393487),(540,111225344864161882050404431),(541,1585320401457225760),(542,1441187618644926501),(544,14698496159),(545,84628386424216047893815318),(553,1148557009375445175),(554,594281344819616400200514977928),(556,6287802018472846797398943818203166),(557,1117015867520909397),(558,218259165700130),(560,7121289989799294681236),(564,4464580486933705687060),(582,13826007223),(583,959373385405841557),(585,11806425149670160793647),(590,11806353092076122865689),(595,14462756321575989264414),(607,210023768522986),(609,216060545114156),(626,1878059873988919331),(634,15033131093),(636,15034171604),(641,4464548967232731316280),(646,4464621025926280716313),(651,69823841733316148160954516),(654,105564391546937),(666,886434589627569891270956990502),(681,1747420847360221218),(684,1139516820879220884),(686,1252030385236402197),(687,767595368392479715489584840816),(692,8671010170415783207082),(695,100067638714425),(696,136905372475561),(698,102265185853589),(701,7121267470700773654676),(705,1878101112252022866),(714,819750801170038951),(716,130306356609221),(724,14316384837784073576507),(729,1253448),(737,16980517057),(738,138554573168874),(739,72846562326919315621159088),(745,139654084771951),(751,8634112156673470488634),(756,33854018603831621241389086),(760,999907981410926747),(763,524942193923226597285644402834),(769,140203773485243),(775,628946084214071732561583390922),(784,113945095781774238230585369),(786,846779545692692634),(793,596759038692803501859083255964),(797,131957099847791),(806,15772115107),(810,1121524415018467525),(825,76775940211555689762717816),(831,210564866211900),(849,3800475159739217780754),(850,213859441066002),(851,216058464321554),(852,22971951976621062603735068),(853,218257487577106),(854,220457182003228),(855,224855362748446),(856,131407411994782),(857,15495837047792538681397),(858,3481897),(859,3547457),(860,1724932538856038453),(861,7158138430403755819156),(862,1153058409375244457),(863,940872817863847750216039440414),(864,220457316237342),(865,227055728476210),(866,222656205258780),(867,213860246470686),(868,3416427),(869,217708537167902),(870,3416379),(871,229254751731762),(872,83419239239165634297397269),(873,15772082339),(874,14647093112288856678418),(876,3252503),(878,3514649),(879,3186971),(880,3219739),(881,2804103279580172009500),(883,37783396357864705432633369),(885,161083554103324),(887,3186983),(888,30830043577578349324943378),(889,3252519),(890,25301082206),(891,3186987),(892,3219755),(893,1396215944002863142),(896,13288783967),(899,3416373),(900,210015244656687),(901,3383607),(903,3449143),(906,777516413555760094553181634597),(907,1711436585461260333),(908,96722921015237595484061756),(909,1843224),(911,76473450290566917829034137),(912,4464382312605236363284),(913,122059079491731),(914,127006948999314),(916,846779546229661850),(917,3481929),(918,16980475965),(920,6789217068525479542932),(921,8523382150988729401494),(923,210015244656747),(925,1080956278068961333),(926,1693419987928547369),(927,869297544769216676),(928,13355938164705535516714),(929,3514721),(930,228706539601976),(931,76171182144862937689981130),(932,12987016787982039982112),(933,8560329705973593170078),(934,3481959),(935,3383659),(937,106663500767381),(939,1144050651774042168),(940,77380144857966262831554733),(941,3137905),(942,93090424327064095132254233),(943,3481969),(944,1843284),(945,76171182144862936817508547),(946,14630756449),(947,15034171517),(948,1121518366294982811),(951,3449209),(952,131957099831405),(956,103366442524835),(958,75264192600716638376313001),(959,207266331328572),(960,1071984270166769859),(961,7527140876319328641172),(962,15168086163),(963,15772180658),(967,123159329726664),(969,756688308402659385),(970,810731503931039785),(983,986394983572717723),(989,127006949253303),(990,1053954476615459010),(996,69827109462119),(1001,13872816333525359730792),(1010,129758144512175),(1031,124257834541218),(1041,100065759666233),(1044,5679629346612556948573374094950420),(1051,128106796474565),(1058,8892389116999288766630),(1083,126452360945775),(1090,136355549855849),(1092,206716307120231),(1093,6789217068525546659988),(1094,8560329690579088072873),(1097,77380144857966264442167465),(1098,215509513912350),(1099,31132717844420014532444178),(1101,1711436585125814325),(1104,139104127639708),(1105,3088695),(1106,4464580470988974997542),(1107,2804202360970796040210),(1108,6789226075724801400985),(1109,38388006895684299442733100),(1110,206716306628633),(1111,13208377722364784074790),(1112,216059135492124),(1113,2878034374362090684444),(1115,8744815139666842198179),(1116,13020651699),(1117,139101912670395),(1118,140754468823227),(1119,15772475570),(1120,11437445227251558137897),(1122,1720444883556851791),(1123,105565331071033),(1124,1148557009375445199),(1125,17114448059),(1126,140754468577483),(1127,16913473748),(1128,1044962122311254174),(1129,1085496718316355754),(1130,132507192058014),(1131,1121523314097201315),(1132,11363757331797856657444),(1133,1121496924677259414),(1134,1040455772226789542),(1135,8671014676765800259753),(1136,4685968421471253839910),(1137,210015244525659),(1138,140204713017537),(1141,3088753),(1142,3383679),(1143,3137913),(1144,25301082222),(1145,25703686200),(1146,139101912703165),(1148,27918278712),(1149,11584848044704527695914),(1150,77380144655277889508679840),(1151,120409812099222),(1152,3416445),(1153,127008492773526),(1154,72241877939066984071413896),(1155,1153058409308233897),(1156,8781717661403473027242),(1157,69827109306424),(1158,131956831412335),(1159,1148557009174143183),(1160,25636626511),(1161,1144036913784996014),(1162,140201021522070),(1163,572023680713678904),(1164,909835989534924979),(1165,139104396091548),(1166,14094897809208430420000),(1168,13825794206),(1169,1071984270166999241),(1170,1153061707843354831),(1171,140754603008207),(1172,8781695141208057634985),(1173,1144019870951989406),(1174,1720444883556876367),(1175,140754468479157),(1176,1414199006430928922),(1177,1044962122311262374),(1178,828762948695810071),(1179,1071985919501590726),(1180,139103993340097),(1181,8523224525002509672598),(1182,1085495069049110735),(1183,69827109437544),(1186,206716306726967),(1187,70124818809618394554597512),(1188,71939646596776409353797790),(1189,9334921797192333541524),(1190,84627500849882925092773908),(1191,9187518980837935972488),(1192,3579051199152020357150),(1193,131954818482281),(1194,2039904),(1195,113261980008599),(1196,8892375605648972603550),(1197,70126220762173494508462216),(1198,70126220802705891154796680),(1200,32342123319906909152313362),(1201,93090424327067394069930009),(1202,213310356422684),(1203,11363739320698083385380),(1204,210015244607591),(1205,1396182408629755926),(1208,16980082797),(1209,1693419987324444697),(1210,77378373745326066475860128),(1211,13208440772759567261734),(1212,111225344855152483302449200),(1213,111225344864161882050404425),(1214,1396148323836420118),(1215,1044962122311262411),(1216,15503646883),(1217,1044962120432017571),(1218,1071983718196240547),(1219,1720444884228071518),(1220,111225344864161882050142249),(1221,1693419985244192809),(1223,206716306726937),(1224,1071986469458731210),(1225,108205576227017358930927714),(1226,93090424309049696622772249),(1227,8560329705973794521246),(1229,13208377722364784074822),(1230,8781695141208057520291),(1231,207266465562718),(1232,4686017990757257584731),(1233,1148557009375518942),(1234,1080990367828877417),(1235,8523395668385687912600),(1236,837767947586076827),(1237,14899789847),(1238,15168135351),(1240,7464520996143164419003312824131608),(1241,1148557009912447198),(1242,11363464597822077575204),(1244,2039892),(1246,120410080780445),(1247,14899789983),(1248,1153061708313141441),(1249,102266796671027),(1250,140201558466718),(1252,140201558548654),(1253,140203773452471),(1254,8781695141207856496798),(1257,1396148323836420134),(1258,13208765042928055550055),(1259,594281343638898662748470952072),(1260,1144036913785028782),(1261,923343489412317364),(1262,4464580473187998277668),(1263,140754468716763),(1264,544992183452057641),(1265,131957302050973),(1266,1414163272303042586),(1267,167680758104094),(1268,8670987641972017627331),(1269,70125077064037075755761816),(1270,70124486750212318741995656),(1271,1720444883825385566),(1272,1711436585461702716),(1273,1744920),(1274,210015244525599),(1275,11437481256048577101871),(1276,25569468472),(1277,71637488735172821102379162),(1278,93089501971846011145297965),(1279,132507057873052),(1280,132507192090782),(1281,563016481123041336),(1282,15503745202),(1283,9445818463007429746864),(1284,1071983720075485350),(1285,11806353092076122841113),(1286,15772065955),(1287,1040448624059105429),(1288,15504007314),(1289,986399381552259228),(1290,13355951675504417628234),(1291,127008828309650),(1292,1017936125225369795),(1293,1071984270166810819),(1294,8892402629444485013660),(1295,1071983718196175011),(1296,819747501359702073),(1297,7859182271295569412253),(1298,14228103265),(1299,17114587310),(1300,824258248618221716),(1301,93090424327064095132295193),(1302,93090424349583742737989661),(1303,83569393803297),(1304,153387106943006),(1305,1139541013624791229),(1306,140754468823233),(1307,1878054926186668085),(1308,111225861386504544165683241),(1309,69827109437496),(1310,100065961246871),(1311,140754602934447),(1312,9187519004479382216873),(1313,111225640025578958186094633),(1314,11806425149670160793641),(1315,13624737989),(1316,4686017990757257560120),(1317,1878054926790713394),(1318,1878059874593038386),(1319,1085498367583994057),(1320,109962438058089),(1321,119855291048031),(1322,14020939695025690132525),(1324,9372026984762365657270),(1325,572023680512360504),(1326,14227873883),(1327,213860716535842),(1328,25637412991),(1329,210015244656743),(1330,36574175493945281862967337),(1331,8855473082259450224692),(1332,90069069184355891866329122),(1333,106664910143639),(1334,11363577187812761837597),(1335,96717644530287048760139807),(1336,15033409621),(1337,115463853326510728799469599),(1338,51176819464275359883681238952865660946),(1339,4132561623149539852316),(1341,1071986469458690091),(1342,36574175502958530512158776),(1343,120410080764061),(1344,139101912670389),(1345,138554371817629),(1346,7859159753297432559769),(1347,824258248953856148),(1348,581901641568073349944506171554),(1349,72846340790327503502999688),(1350,6789122482486937550984),(1351,1148557009375469775),(1352,1035897741404676200),(1353,115463853326510728799469615),(1354,4612231013359887515701),(1355,1720444884227989583),(1357,4464494904794943995929),(1358,299615645461936816831762751541),(1359,1751970081485447198),(1360,1697892797673570336),(1361,12215287859),(1363,911158025127196119508502192169),(1364,126455112851618),(1365,122059079737511),(1367,77380144857966264442429647),(1368,140204713017569),(1369,10847144907794861588519),(1370,1071985919434211494),(1371,102266259726501),(1373,544992736093814834),(1374,130305551278274),(1375,34155032438498081972142108),(1376,1396151622304178214),(1377,76171071441878296795906217),(1378,5111756551216446610158013136617644),(1379,1765621069173366817),(1380,129208120000693),(1381,13020602547),(1382,140204712976577),(1383,1040456322788008085),(1384,1085494518957334697),(1385,140754468823221),(1386,139101174407329),(1389,138554573144173),(1390,69520023853916902279889046),(1391,130307363242181),(1392,14094456515277746765908),(1393,11806353092076122865693),(1394,111225344864161881983295561),(1395,4464494904795346673689),(1396,13909926024145867178022),(1397,140204712927420),(1398,115457101750653247637798942),(1399,1035952722691031239),(1400,206716307120201),(1402,1711436585125814331),(1403,210015244574767),(1404,25637544063),(1405,13909417057456738754619),(1406,139104060276917),(1407,140754468872427),(1408,126457461932231),(1409,11806407135271382786080),(1411,64079857656643871671869592),(1412,140204712665269),(1413,8781713157805590405283),(1414,139104060137653),(1415,11476992165),(1416,1711436585125765173),(1417,1720444883556900943),(1419,100617462005913),(1420,140754468479163),(1421,131405465313438),(1422,17114448055),(1423,70126220951325229083672742),(1424,8781695141206178521257),(1425,1153061708111790287),(1426,140754603040975),(1427,122060489261253),(1429,8781713157804248031390),(1430,8781695141208057634991),(1431,986386185600532627),(1432,4686036005156035239995),(1434,77380144848943669944123561),(1435,1153061708514443471),(1436,1958111),(1437,8892402629997261095087),(1438,873797844385079445),(1439,1794207),(1440,139104932946113),(1441,94569476931739),(1442,8781713157803979784364),(1443,71335294344902343740719266),(1444,106663500783767),(1445,1076460377775333538),(1446,819742003801809045),(1449,9335124487216131555484),(1450,1067454278904684692),(1452,130306423758996),(1455,1085494517682479270),(1456,126455112474729),(1457,139104395993275),(1458,140204713058491),(1459,111229919670204060412944457),(1460,6936804533563976655011),(1461,8523395661787611512982),(1462,77077507326921327545655349),(1464,71939646596776409353871518),(1465,1040432131384615062),(1466,1148557009375518945),(1468,633898146676441610717519790248),(1470,122059079737491),(1471,8523265057399156056214),(1472,1071983720075387046),(1473,9371954865034578108441),(1474,13825958071),(1475,127006949204151),(1476,4746499831681866260926254182637633),(1477,140204713058485),(1478,8523301092793580413097),(1480,8781690634857772146839),(1481,117111143178387),(1482,9372026984762097524910),(1483,6936804533563641110676),(1484,72846303896839356083912840),(1485,14967070894),(1486,3542180232303621799964),(1487,70729097265500169176367258),(1489,13825851543),(1490,76776124715054914449703099),(1491,15503605923),(1492,69827109388382),(1493,71939388288306286689861830),(1494,8892402629996791455920),(1496,15705358435),(1498,15168102581),(1499,72846488535439421625344175),(1500,128658296529007),(1501,210022426263679),(1502,122608030015637),(1503,15034122365),(1504,7121289989799294681252),(1506,113262651203758),(1507,1144037463138140328),(1508,1878103311409184794),(1509,25637666910),(1510,122060489056415),(1511,120410080755861),(1513,13872816334623797616744),(1514,11585118260682169860122),(1515,109959283810407),(1516,15503630499),(1517,16913268948),(1518,6936804533563976687785),(1519,9408879933363896836265),(1520,72542633564371649588830312),(1521,25637666926),(1522,27718041710),(1523,15101288650),(1524,4464580486933705687069),(1525,36573843348960916988665881),(1526,7647062695875689559429310680039480),(1528,1058463023441027221),(1529,1121496924677275796),(1530,8523224523902998085780),(1531,9445818463006825767088),(1532,8707921675710759395486),(1533,1053965472335110250),(1535,15168135349),(1536,140204713009345),(1537,9372026984762365960366),(1538,139104932954305),(1539,8523413686633763471555),(1542,8818561594561559543954),(1543,7121289988698977624212),(1544,67706930294906590195810452),(1545,77380661380311125581226160),(1546,1693479915003781176),(1548,15385080012813586153546),(1549,1720507014756221055),(1550,1414199006430928938),(1552,117111143178397),(1553,1076488967493869762),(1556,9445746397715199697053),(1557,8892344068356080902325),(1558,115465402853035463007666207),(1559,14228725885),(1560,12953542710),(1562,139104396075233),(1563,13826007227),(1564,1085482422651699358),(1567,105565196853305),(1568,98964167204921),(1569,139653682085999),(1570,12482699315),(1571,139104395993269),(1572,210022425419879),(1573,227064855650407),(1574,58639691468378040452792471),(1575,139654083764327),(1577,8781690621113876734121),(1578,139104932995253),(1579,8265096213708481659032),(1580,9187487471585006665908),(1581,1080994218401947820),(1582,12986944728737795022879),(1583,11806425149669892284448),(1585,126457259958377),(1586,309508586679025420711510655004),(1587,11437526296992921608230),(1588,1121525515335098537),(1592,14499483151245609754652)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x237222dc45b1085 0x2f7401544fb82d6 0x209425b881489ff 0x146e25b883a8a27) (w 0x233a2a8c4b710d1 0x12922c8c47918aa 0x17da238c31b08e2 0x2ffa023c731008e)) (q (w 0xbb463845978a3e 0x169e23c88ce85db 0x212a2fbc787101d 0x17ee43585f9801e) (w 0x181622880290449 0x222205ac2bf0169 0x95230fc5d5133e 0x151a311c639054a))) (q (q (w 0x22c3be46299696 0x1a062b5823d16e6 0x1b6e2a187231421 0x21404189590019) (w 0x102c3028b788107 0x211c26088828c0b 0x940d48b528e07 0x1ace14f86b28e23)) (q (w 0x259426681c904b5 0x89a12dc7350802 0xc8c32f41d783ae 0xc8e2758a3e844f) (w 0x1982266cb251391 0x1b4450465f8626 0xe42778b228e27 0xa42068b468e3b)))) (q (q (q (w 0x254a1c2c3850016 0x2112391c9291246 0x16c23947318a3e 0x210c25b885080b7) (w 0x5ac2b387308e6b 0x18bc201859a8e63 0x100e2f5851f0b72 0x2d543a8cb590b99)) (q (w 0x2b543bdc567057e 0x152c41b846c8efb 0x5a43a8851f0b7a 0x159c15f8b550c02) (w 0x2fc07b83548ea3 0x28cc2de855901be 0x1df43bd8c011142 0x37a3a8c2bf0ea2))) (q (q (w 0x2c6c085c10b01ee 0xe0448485470bfe 0x3455b846d072e 0x9bc60780bf0486) (w 0x228451985bd1296 0x1dee3a882bf0a3e 0x1e0c2e685eb1589 0x1e0a2e6c2bf16aa)) (q (w 0x2d642e6477d96b2 0x147c3a888df0ef6 0x150400d81948b9b 0x101c562838d180e) (w 0x150628f88df0052 0xe5c015801b128d 0x163c2a14397881a 0x66400d83af180e))))) (q (q (q (q (w 0xe5c2a0802b043a 0x19c28f82bf001a 0x90403688a100d6 0xdea2a0c5cd04be) (w 0x11d434d458f81e6 0xfac01c858f0676 0x5a429f800d1232 0xac00d821d062a)) (q (w 0x1734036806b1142 0x159c1218241057e 0xfae18c856b0ada 0x19f41f98a190ce9) (w 0x129234dc63d001e 0xe7c1f9809f0be2 0x14fc29e89190d36 0x4a4035801b062a))) (q (q (w 0x17144f185c9001a 0x8fc12082bf07d6 0x15b42b38243047a 0x1c941c6409f8ad6) (w 0x90431e800d07d7 0x27c29fc4070486 0x1ac00d8314813f 0x2b0c3b185cd0a7a)) (q (w 0x10341ce85670b8a 0x1c4c2e643158ada 0x278c23581288a7b 0x27c20683150a7a) (w 0xe5a04fc2bf0ace 0x172409481db00d6 0xc5615f840d13c6 0x25fc306800f07e5)))) (q (q (q (w 0x5a41d78c070a86 0x8740cc81910036 0x4a40ed806b0b92 0xc544f1853f0b92) (w 0x18f400682bf0b86 0x27c2a082430482 0x1d2c30e858e843b 0x6c1d78c070a86)) (q (w 0x4a4015806b043e 0x18f400682bf0632 0x88c54182430482 0x87404f85410b8a) (w 0x1ac12f89ea843f 0x87c2038c0708da 0x3415f85c50446 0x150412182410c7a))) (q (q (w 0xe5a10fc21d013e 0x2a0c094806b04be 0x150410e821f081a 0x904121809f001a) (w 0xc6427f409f857e 0x281210ec2bf1446 0x19c0a1800d013e 0x27c15f826904ce)) (q (w 0x87e45f85c480cf 0x6c10f85671515 0x301c3be806b04ca 0x101c15f800d0a42) (w 0x19c04f821d081a 0x159c111819080cf 0x2e4c5d380668323 0x19e04f821d081a)))))) (q (q (q (q (q (w 0xfaa10fc68d0585 0x99c0a1800d0a42 0x101c5c98067063a 0xafc04f821d081a) (w 0x27e2b5821e80cf 0x147c01c874b1511 0xb0e4118646843f 0x90c006810b043d)) (q (w 0xafc1348c0f047e 0x147c46f88a1063a 0xc5607e89be8217 0xafc12f83ab09f1) (w 0x18fc085869300ce 0xed424b410b8a3e 0xb0c22d439788e6 0x2dfc25f878b0ede))) (q (q (w 0x27ec62d8753179e 0x18fc06b81db0a42 0x27c033894b04ce 0x1de434986910cfa) (w 0x269a1d5c31d057e 0x1c940fd80350862 0x18f411e82431596 0xafc08587790756)) (q (w 0x42e348867d063a 0x1a4c085856d092d 0x1ff204fc09f00ce 0x12fa085c7b10532) (w 0x24ba1d5c76b11da 0x2cf44a5409f813e 0xebe31e85210a46 0x18fa1f5c08716e5)))) (q (q (q (w 0xc54490445b84be 0x29641cf87250a96 0xfac15f845b0e7e 0x19f415f83af00c6) (w 0x1a40318275125e 0x7ea031c067013e 0x7ee3928543181a 0x246213ac20f0c85)) (q (w 0x16641218acb0e4a 0x2d541348c0f18b6 0x121418e806700c6 0x1c7a031c2bf013e) (w 0xfae18e82bf0446 0x6340c58a8d043d 0x15a20c5c37b042e 0x3dc1aa80c307de))) (q (q (w 0x62c33e80df1686 0x156411f8243001a 0x1a4160826f181e 0x16f445085bf021e) (w 0x27c1d783eb00c6 0x2152031c2bf063a 0x2f1204fc86b14a6 0x10c44cb410f877a)) (q (w 0x6360ed81488317 0x292a078c0f101bd 0x1a6461441db8a2a 0xb060d88624842f) (w 0x2152146c22b0519 0x3dc1a943af89a6 0x223418d435385ca 0xd401b835087d7))))) (q (q (q (q (w 0x2414590803888b7 0x14f627984f708de 0x282229fc6b90cd9 0x10ac2d045418bfe) (w 0x8fc172458f8b3a 0x1716345865c8b33 0x159c18d808b163d 0x13c401c408b82d6)) (q (w 0x2a9c3ad866a89e3 0x13be27784f08b9b 0x9a2032c0650019 0x2c72034c0690566) (w 0x11fc27a44f1964a 0x1876007884b0be3 0x1cca312c6290a85 0x18a658b8087066a))) (q (q (w 0x44e089869906f5 0x9a21bdc6890cb9 0x3f433a4691858e 0x1a6e290874a8d27) (w 0xc5c35cc47f18b1 0x246c3308321082e 0xc5e23c868906f6 0x20ea190ca8f1639)) (q (w 0x310c4c9437b88ae 0x1c94312441790c2 0x300a312c23d0486 0xd44d34689944e) (w 0x2372344c6890c1a 0x13f459b471382ca 0x1d4627586748e3f 0x3740ec8265064d)))) (q (q (q (w 0xcc508874a81bb 0x766215860d1846 0xf62193c3bb0f01 0x7660ec8a1b142e) (w 0x11e40078053178d 0x1a2c327804b07b3 0x17244f181dd0cc2 0x3c20381d90ad6)) (q (w 0x12e18b847901b6 0x2fd22e4c6b70e31 0xc941f280711596 0x19942e283d915fa) (w 0x193c23c80db0ad6 0x18fa1ecc04b0cba 0x30144ed85c59596 0x148c025866500a6))) (q (q (w 0xf640ec83e5001a 0xc5c007847901b6 0xf66163888a8097 0x3c0298a13174d) (w 0x193e23c80db0096 0x284c3278a050019 0x11e406d800f00a6 0x278c57e464f8096)) (q (w 0x26f43324719804e 0xc5c025864f13c6 0x23345f38bc68097 0x241c330892f11ea) (w 0x36c00780530d1a 0x12743cb464f88f2 0x215436686b713ca 0x19b43c487911036))))))) (q (q (q (q (q (q (w 0xb9c5f3886b100e 0x2945f989df099e 0x1e1428b82870952 0x19840ee8c5b179e) (w 0x424565808f0cba 0x12c004864f00a6 0xc5c23c80db001e 0x11e40298c56811f)) (q (w 0x193c047868b001e 0x236c59f892a893b 0x134238468d801e 0x14c15a868d008e) (w 0x1f02026c007001e 0x206c42a85d30b9a 0x2194435882b12a6 0x1a2c00783170906))) (q (q (w 0x1e22047c64f011e 0xb9c18b84bf1792 0x129405280490d22 0x2b2c026801b0a7a) (w 0x3c029804b0012 0x23c163856b0c9e 0x120c23c80db093a 0x9043124049890e)) (q (w 0x6a026c63d0097 0x1245ed408f8906 0x1a5c06a84a48483 0x12412182410a12) (w 0x15ac35e800f00a6 0x76206ac2c701b6 0x32120c00f07ca 0x7ea121cacb07b2)))) (q (q (q (w 0x28442c8856b164e 0x35406b82430016 0x90a0fdc00f01b6 0x764120802700e2) (w 0x36c2c8856b001e 0x9c0fd84aa804f 0x35450880bd01aa 0x9e06d856b0b22)) (q (w 0x6c0cb82c918ad 0x18340f8802700a6 0x15ac1e981650a8a 0x11fc1da800f01b6) (w 0x36c508800d11ae 0x151c0b5868880e3 0x15ac39283271482 0x36c038800b1422))) (q (q (w 0x241c06d4071801e 0x1da425240bd86de 0x36c27983bd16fa 0x2cbc01c40d580e2) (w 0x284c241801b04e6 0xa401283f100ea 0x15ac00780530296 0x24003802701b6)) (q (w 0x23c0cc40078592 0xb2405e80d5000e 0x1e03880db0ad6 0x206c2e98b31100d) (w 0x3c029886910d6 0x1e003804915b6 0x253c4ad81d30295 0xaf424189810036))))) (q (q (q (q (w 0x11fc62b40718ad6 0x15c40078053004e 0x1522003c487000e 0x128c220846f11aa) (w 0x14e35f8668804f 0x1a03ac4c50d51 0xa0c5b5400788f2 0x23e46889330862)) (q (w 0x2b72035c06b1451 0x2f631e82850262 0x237c01c85ff1291 0xd1c1a4871c81ab) (w 0x25ec4c488128297 0x209c2ea8ae483a7 0x214c427884d1092 0x2db4573880883b3))) (q (q (w 0x21c441e87a7103a 0x144c40b41f18fbe 0x1c6340807083f7 0x32004c0090185) (w 0x2bc006403b8076 0x36059800c815f 0x1a2059cb8d03c5 0x91c4544069847a)) (q (w 0x9065658c4c8187 0x87a121c64104e9 0x29b4039421f8016 0x2be05786ba80e7) (w 0x9ce29085230ea5 0x27220a5c67b0295 0x317213ac4ef124a 0xce413a42b589b2)))) (q (q (q (w 0x137433642758d0e 0x18bc34c878e857b 0xb262b382231126 0xf66147822b14e5) (w 0xfc649685e50835 0x238a20dc4d31215 0x1124315443191de 0x164456d446f8aca)) (q (w 0xa843ee82ad10ce 0x219a150c7a50f82 0x206c1548471890e 0x11c224ec2a10f82) (w 0xa843e087dd0546 0x142624382a088e3 0x14f650384850af9 0x8f429e836304cd))) (q (q (w 0x2c5c5548125091a 0xd8c1b3826686c7 0x169458b8aa9024a 0x1274150828715b6) (w 0x219c14b87f1047a 0xd8e23887c10a12 0x11a429d838f1431 0x15843178055167a)) (q (w 0x7441584230146 0x212c22b848516d6 0x2c5c043862902de 0x2b6c19a88d50b4a) (w 0xdbc1b88363091a 0x12741b38a851076 0x219c14b87f1047a 0x11c414387c10a12)))))) (q (q (q (q (q (w 0x238c42a401d8542 0x212c3b588ed0147 0x158431484810c86 0x21ac00e846f1056) (w 0x23542d28337091a 0x1fc424e8471066a 0x1f042848867052e 0x7656d83630542)) (q (w 0x1d6410bc2170055 0x85a150c699081e 0x2eac271875907c6 0x215210bc6990896) (w 0x16b445943638962 0x18ba238c86306e3 0x11ec5df449d8446 0x18d229ec7a50a13))) (q (q (w 0x14f434c81131856 0xa542b7881b0446 0x1fc42a687710b4a 0x121c43387a5050e) (w 0xef4041453d8f4a 0xd9c13440838776 0x3dc35d4547967a 0x50c0c84571967a)) (q (w 0x139611a84e48323 0x20ec2e6c4b71095 0x2344ac8a6a8bcb 0x18b2306c3bb077a) (w 0x189646a80390436 0x18a63b885a5062a 0x1a6431485f5155d 0x1892314c7710b4a)))) (q (q (q (w 0x18d634c84e909da 0x10744fb82f90271 0x19ac11980eb0cda 0x23b43858bcd100e) (w 0x191c3b5876f0bca 0x20ec07088630b5a 0x1e943dd87f10532 0x11fc240847510ce)) (q (w 0x189419d886b0a02 0x169431a8629077a 0x189209cc7710d32 0x189634c88d5155e) (w 0x212c314c4b71371 0x2892340c00f0c6b 0x1c425468988f2 0x140415c40078c52))) (q (q (w 0x1e3408007049e 0x18463168a070c21 0x2ea2314c6851825 0xf3c317468189a6) (w 0x23540f7821918a6 0x159418d80fb0072 0x8660b58b5f0166 0x13f434e836f0c5d)) (q (w 0x2dac02d846f0892 0x5c414189210906 0xed418a88d50a92 0x195c2d287710aca) (w 0x235459d803880b7 0x16e02d882a86df 0x2154003833f100d 0x23542c887dd08fe))))) (q (q (q (q (w 0xa7c51d43cf8ee2 0x1dc42f9886b0b9e 0x2352237c3cf10ce 0x262a345c771066a) (w 0x2dcc3e0801d11e2 0x1a2c40d846f0fba 0x235404685cf00b6 0x17cc43583cf10ce)) (q (w 0xe21e7c6570ee2 0x13b42748507176e 0x9fe31e827e88df 0x18aa276c4311315) (w 0x13b443385630d2a 0x9fc5bf87c1003a 0x108c279886b1096 0x11bc42a848d066e))) (q (q (w 0x1dc42d2865708e6 0x2e4213fc3cf00b6 0x9fc237ca6b0a42 0x152213fc3cf130a) (w 0xe2283c56702d6 0x11cc2748bad03de 0x261423744e9862a 0x212c276886a88df)) (q (w 0x158c3998a2710ce 0x16c047854b05e6 0x195c283801d0f82 0x13a442a8473062a) (w 0x16943b883cf08de 0x18ac344869c811f 0x14ec4908a270846 0xc5413f865702e2)))) (q (q (q (w 0x11bc274885508e6 0x23c2d28771079e 0xe427e8bca811f 0xd1c5e5427f899e) (w 0x19143b588ed04fe 0x15242a6856310ce 0x11bc23984cf011e 0x195c283801d062a)) (q (w 0x1f72047c3cf0ee2 0x9fe2c88807000e 0xbce3b8890b10ce 0xef41b7850b0c59) (w 0x100410a847086df 0x23b435b89110cb2 0x262c3b587770606 0x743e0881b00b6))) (q (q (w 0x158c43342158cae 0x8563b88567042a 0xdbc14286510d39 0x21ac10a860d0c5a) (w 0x7840b8834703de 0x1dc42d286570066 0x1eec1dd81e3079e 0x134c1794171811e)) (q (w 0xdbe23a851a85e7 0x129442582f310aa 0xeec0f18285050e 0x3dc19f80fd011a) (w 0x5c401c834910d6 0x137a07ec08f077a 0x12dc488866d0e72 0x1dac03f88ed0db2)))))))) (q (q (q (q (q (q (q (w 0x219c41d8647012a 0x120423f84750f4a 0x1fe07082710a02 0x2154302827f0d39) (w 0xec35d805500fe 0x5ac0b787c1003a 0x16c1e0877101fa 0x2341dd81e3079e)) (q (w 0xd2443580f7067e 0x195c1de81710072 0xd6a01dc08f0f76 0x8043bb86b70cb2) (w 0x1f0400e82151316 0xec2b1856710ce 0x5c401c834910d6 0x1dc432b87bb1036))) (q (q (w 0xee04783bd00b6 0x11c202dc5ab10c5 0x19b402d84d9098e 0x3ac576407f9222) (w 0x8cc539847105f2 0x23b43858911100e 0x21ac322876b0ede 0x184c0f0832d0672)) (q (w 0xec3f8852b00b6 0x1dc42b3801d0a9a 0xbe41b8408f8cae 0x1c2c07589111526) (w 0x1dac3b780e111da 0x8cc333864506aa 0x29c17c82d681d7 0x274c0aa815106e2)))) (q (q (q (w 0x1dac3668a4d0e16 0x29e2d682330eda 0x1b34054865905ad 0x1044322876d014e) (w 0x3c19d884b0072 0x8cc02d80eb10d6 0xec43187f1100e 0x1f0432b801d011e)) (q (w 0x29e2a687710ace 0x212c42a83bd042d 0x1dc42d284dd13ea 0x85c21382a081d7) (w 0x131c42a40fd8896 0x133c2d2814101fa 0x16c33585e306e2 0x23b446a866d01d6))) (q (q (w 0xe420888630ed6 0x29c198886b065e 0x195c00e808f0c8a 0x3ae2a687710ace) (w 0x112c318836d0a1d 0x133c075809f0d32 0x21ac46a80390cda 0x16940538331065e)) (q (w 0x23c322876b11da 0x1dc42b38657003a 0x178c431408f8a9a 0x148c49e8958814f) (w 0x3ae46a83270f5e 0x148c20f849d02e5 0xef449e84ab0a92 0xe446a80eb1736))))) (q (q (q (q (w 0x1dc4047803b065a 0x30e431740eb8b4a 0x3f646a822318a6 0x784387878b00fd) (w 0x3f400e817313a6 0x293c2a48523029e 0x21ac42a88d5076a 0x3ac40386570fe2)) (q (w 0x1dc40478625001e 0x1fa07ec03b0b4a 0x23b403fc70b1526 0x1f0400e898b0ed6) (w 0x1fc4403823310aa 0x1daa0a0c6570076 0x8cc42a864700fe 0x1fe01d87f1100e))) (q (q (w 0xef401c8169004d 0x1fc14c87a50db6 0x1dc446a866d099e 0x20ac0a0803b0fe2) (w 0x14f2013c00f10d6 0x190c32381518532 0xb24013878b0ede 0x3ac07e882b0282)) (q (w 0xec3f8800f10d6 0x1dc4047862511aa 0x23c31287670b4a 0x1102013c5a50ee2) (w 0x1e9431784850f1e 0x169400e82990446 0x195c01d87f10ee2 0x1fa075c027011e)))) (q (q (q (w 0x191c3b588ed065e 0x212c280802701d6 0x2e6c25240eb8962 0x21aa07ec0330176) (w 0x9e01380eb0676 0x23c013813910a9 0x190c0a8801c804f 0x195c01d87f10c8e)) (q (w 0x21ac2e788f1011f 0x9e3b880270be6 0x19b442584cf1799 0x23b41a2886b0862) (w 0x9c40d89450ed6 0x17ea075c03b0fe2 0xa5403f81398962 0x25143b588ed0a02))) (q (q (w 0xec3f880271036 0x506007876480ff 0xe413c83bd1355 0x133c23881e103d6) (w 0x19b4181866b1222 0x3ac0a0886b13ea 0x1dac476870b00fe 0x1fc414a805b128a)) (q (w 0x1fe013881b0076 0x5ec1e4837d0795 0x1cbc0af84150ac2 0x259445886ef0d4a) (w 0x54623e882a81d7 0x9e411b823501d6 0x39c0768a7306be 0x16c3b8861308e2)))))) (q (q (q (q (q (w 0x1fc42a82950a56 0x1dcc395866d1222 0x1ddc35b876b0e16 0x1fc4013881b128a) (w 0x29e33580a70076 0x29c3bb86b70395 0x206c3f88295128a 0x1fc402880270076)) (q (w 0x146013881b0076 0x23a053c9450fe1 0x1fc414a80510606 0x9e013881b0076) (w 0xee1a184ef0ce9 0x146007836f1095 0x1fc013886b10aa 0x9c23f8866804f))) (q (q (w 0x1c2c887dc80ff 0x1e3b8802710ce 0x1e003807f10a9 0x12c442584790299) (w 0x1fc42a802710ce 0x21aa003c007100e 0x1c7c4e4402795f2 0x112c314407f8672)) (q (w 0x3ae0038860811f 0x55643580070349 0x5520afc44f1669 0x1694111815f17ae) (w 0x5563b8869901d6 0x169431681fd0c21 0x57e00387710d32 0xe406280e11165)))) (q (q (q (w 0x724226844b0056 0x31457c862a818b 0x86c0c3818502ae 0x15f40af81ff0442) (w 0x16c2d283c10022 0x1e943b886990c82 0xfc435a87c10902 0x21ac075876b11da)) (q (w 0x19143b9874d1762 0x1c5b08657003a 0x1fc2062c15502a2 0x440c28159066e) (w 0x7fc11187c1003a 0x1dcc35a8771018a 0x12043d2882b0c86 0x3ac23e8bd70cae))) (q (q (w 0x7404789c8803b 0x1dc42d280c50672 0x1fe342807e803b 0x1214161408f8ee2) (w 0x546625876a818b 0x190c047886b01d6 0x55623b8bbe811f 0x2f5c047401d803a)) (q (w 0x20ea00ec0eb003a 0x1e9400785cd08f6 0x20ec06d85cc811f 0x11e400e8867000e) (w 0x36a00ec01d10ce 0x55e31a800708f2 0x1fc20afc2b31509 0xd241d3847102ba))))) (q (q (q (q (w 0xc0c298853301c2 0xc8c38f85cf0072 0x192c3b9874d0cea 0x16c275808f0556) (w 0x7440d80eb1762 0x1c0ab886718c6 0x50442a86830782 0x11d442a405b8ee2)) (q (w 0x219c63181a4811f 0x21ac1e0800702ae 0x1e942d9800780b6 0x54400e881b131e) (w 0x122428d401d81d6 0x74435800f1096 0x4e2003c0071056 0x1e0038855003a))) (q (q (w 0x1e003815710cd 0x26b200ec52114d5 0x18242a5405b8a3e 0x3ae1cd834b1242) (w 0x4e648786931389 0x129a0a8c1fd1745 0xeec2e241578bb2 0xd0c513415d8a72)) (q (w 0x24d40c141718cea 0x136c5244173812a 0xda4030417b8bb6 0x6162b0897280c3) (w 0x129425484290071 0x246207ec0fd0e52 0x12c1f783bb0caa 0x12e28f863f1596)))) (q (q (q (w 0x174a0d2c2f507a9 0x174441741e1801e 0x174443141eb905a 0x21a2100c86510c2) (w 0x11fc10ac8550eca 0xd1c51341e183c2 0x174c0f089b3042f 0x19dc08442358b9e)) (q (w 0x289c19c867702e2 0x7842e785d31366 0x123c30e883a8213 0x287c2b586530a2e) (w 0x57407585210c7a 0x5c411a86930212 0x26cc51383390cee 0x8040f085cf0ba6))) (q (q (w 0x1a4c49389cc81d7 0x174c084c6771366 0x85410080eb0b9e 0x3ae2e9847f001e) (w 0x212c084836310d1 0x57624782688213 0x25a0e7c1cf0b3d 0x2ba04bc107054e)) (q (w 0x23ac30d40af8112 0x8f45e041e18c86 0x1ff414b87cc842b 0x9ac3c3848e846b) (w 0x2c5a0a3c147047a 0x28044e042379552 0x1604003426b8676 0x4dc4a787c084f3))))))) (q (q (q (q (q (q (w 0x1d74515801b0fe2 0x12543d28491034a 0x36c38382f5045a 0x11e45df883b0bca) (w 0x9fe01680ac834b 0xa860e486eb02fd 0x127c22e811d17a9 0xbe6007876685e7)) (q (w 0x218c17c868304d5 0x144453d8c1c84d7 0xc8e366822d0d9e 0x1d42198c48b0f49) (w 0xbcc011433b8d06 0x11d417c434386fe 0x7242328342868b 0xa7c4b382550276))) (q (q (w 0x1c1c11683450e6a 0x140400781a50d9a 0xbd4588840105f2 0x11d40fd43439202) (w 0xbe400786570686 0x16942f6832283f7 0x1c0fd89011622 0x9aa0fdc9011622)) (q (w 0x240458881fb04f2 0xbd448083a103f7 0x9ac34384cc84d7 0x219a135c2f90672) (w 0xa843674279834a 0x213c25b88408647 0xb40dd8c1c8673 0x14540c081f0805b)))) (q (q (q (w 0x5fc39e8a7517da 0x127c36886cf0122 0xfc01680ad096e 0xd1419c89f11262) (w 0x1b9436b86ed0dfa 0x4ec0e486ad0d8a 0x9e41d688d904aa 0x7ec1358b110802)) (q (w 0x8b412782d1001e 0x1b34383890105ea 0xbcc191402d834a 0x2c4420086cd045a) (w 0x18201fc901097a 0xfc4da8259054a 0x1ab401186d7005e 0x12dc25e8735108e))) (q (q (w 0x1b34383822d0932 0x184c58884010e2e 0x240417a81a5005a 0x24c413f8122807f) (w 0x119402c86cf183a 0x1b5c37e8061015b 0x34435686c50dca 0x8b44da8259054a)) (q (w 0x100438b86cd0e0e 0x48e48082f51622 0x2c44366822d0159 0xb52056c9010996) (w 0x7c609e81bb823a 0x1bb405682550546 0x16a436286df0dee 0x1b34383822d0996))))) (q (q (q (q (w 0x2c4417a84010e2e 0x7c20fdc1231202 0x1b3411686c50dda 0x2c4417a84010e2e) (w 0x33449841f19202 0x211c017826b83e2 0x184c366812303f6 0x9620fdc03f005a)) (q (w 0x8b401781f1015a 0x220401f82f50e0e 0x16a437b86df0996 0x7ec01686131086) (w 0x9aa01fc901034a 0x2b613c81230d9a 0xae409d850106fd 0x9e405681790546))) (q (q (w 0x100438b8707049e 0x118c480802d1622 0xbc43540ad807e 0x1bb411686cf02fe) (w 0x12f43628931093e 0x184c38b8b110802 0x2b43668901005a 0x18415288668247)) (q (w 0x26d412c86ad0dae 0x118c05684bd0246 0x2c4438b8401007e 0x1c1c48082f5045a) (w 0x29da01fc1a50d9a 0x100401f86cd14aa 0x1c1c17a825901a2 0x240458880070b02)))) (q (q (q (w 0x161460e4061845a 0x2c44366822d0d9e 0x127c1bf40ad9202 0x4ec53b80ad08ca) (w 0x8b4151893104aa 0x100401f86cd0e0e 0x240458881c905ea 0x297c1bf403f80c2)) (q (w 0x3074498811d093e 0x140401f82a10d9e 0x7244b286cd045a 0x1844808b110802) (w 0x72420086e2807f 0x6ec03089011622 0x8b401f800302f2 0xe17a80610d9a))) (q (q (w 0x8b400180cd05ad 0x21ac13c86cd05ea 0x18840c24003805a 0xfe1f788b8805b) (w 0x872030c2bf0e7d 0x8f423040ad9596 0xc1518744819b 0x48e384820c81a3)) (q (w 0x4ee11e831d1781 0x422087c10f08e5 0x15ac2fe847f001e 0x2c7c13982688213) (w 0x8f40b582b116e6 0x30e15d80c282ff 0x61619a88d516e1 0x13ec1f589830039)))))) (q (q (q (q (q (w 0x761da856d056e 0x3a20d2c55b12f5 0x32e16a82dd0196 0x3a632082d30c91) (w 0x279416e81bd14d1 0x11402186fd0d9e 0x29cc20e807d0062 0x19ac336897d1526)) (q (w 0x1f2018c6cd0466 0xeac32440018002 0x15b428f80d48087 0x3564428756808b) (w 0x2b8a0ddc17713ad 0x9840cc41f185fa 0x6c409a41fb84ca 0x6c65b08642826b))) (q (q (w 0x1ca2106c0d306fd 0x50c03042598622 0xaac550864a80c3 0x2cb401c4265820e) (w 0x1f1a135c93d11aa 0x1e4c325898b0ab6 0x147c2ff85a284f3 0xa861628b9684ff)) (q (w 0x2a1a0afc23d02bd 0x73c5a242a38286 0x25c2ae8098839f 0x198a04bc107054e) (w 0xedc30740998b82 0x176c44a42a7870e 0xc045818a02858b 0x2cc0b58b1e85e7)))) (q (q (q (w 0xc7403186648167 0xc8e1db89e880c7 0xce65a085c3041d 0x187a1a1cc0110d5) (w 0x27e4308499013e 0x1f6c3ea8a670349 0xdd41b989ec8693 0x300404f434b863e)) (q (w 0x2f1a04fc9390686 0x2d0449c80b10696 0x245a058ca351802 0x21443ec87a1054a) (w 0x704091434b909a 0x175421f882c8383 0x1bfc0e086170c36 0x1c244fa8a970d8e))) (q (q (w 0x692017c02f10aa 0x1e743d381c18baa 0x219401782a50f46 0x23b43b9875f0e0e) (w 0xbe321876d0ed6 0x203440281c11011 0xd243f141c19002 0x1dcc3af81c1005e)) (q (w 0x19942d288670c86 0x24e42e183570162 0x11ec00d8b410672 0x27b4339402f8686) (w 0x199418f83730aee 0x25ec30c85a503fe 0x1754334878d0ebe 0x21c442884d3087e))))) (q (q (q (q (w 0x6c42e887b1066 0x2c404f834a8163 0xd0c2e1847b005e 0x28d46008b410672) (w 0xbe2e188651272 0x2dc53f803f01f9 0x27c432403f84ae 0x2d045d285a503b2)) (q (w 0x1dcc3af803f1802 0xce4017830d0c86 0x2e9204fc5c31272 0x19a43c6875f16ce) (w 0x21c442885d509a6 0x27c42e887b1066 0xd0c017830d007e 0x2d0419c89390b86))) (q (q (w 0xdac511402f9802 0x2e9411f8a351142 0x300449c8b410b86 0xbc18e8664807f) (w 0x35451e8700813f 0xa1c1bb838101be 0x1024137846d1596 0x2e5423940b180da)) (q (w 0x37c0958a3d03a2 0x65c050817681ab 0xafc10e80d506f2 0xe041c1800b031a) (w 0x2c42368adf073a 0x11ec03685770036 0x16f42df806d0ab2 0xc7401f809f1142)))) (q (q (q (w 0x2d0451a8c01005e 0x25ec3dc402f8b86 0x28c404b403f83a6 0x5d2008c01101ea) (w 0x7cc2ca4097824a 0x2860b18134813f 0xf7c1ee819d114d 0x1b0c2c4858b0472)) (q (w 0xcac40340b18e9e 0x11ca07ac2b901ab 0xc5401c40fd88de 0x4ae517881a824b) (w 0x145a09ac47f14e1 0x5d62918521167a 0x19b20cbc44b0919 0xa540cec8f30a06))) (q (q (w 0x8c01e86d48383 0x1c2c129896b1416 0x9543bb86b70ed6 0xa54115876d0e0e) (w 0x44449082e0807b 0x1a6418c88fd01e6 0x732079c44b089a 0x10b458e41cd8f26)) (q (w 0x74e4d185f30a0e 0x22fa0eccbf71191 0x1e2c33641f3847a 0xb8656585f683ff) (w 0x2c6367823b0161 0x2c7a18ac5eb0c5d 0xed423942838506 0xce6003889a863f))))))))) (q (q (q (q (q (q (q (q (w 0x44a0d0c11d0341 0x1b1c2d441138446 0x10641f043438e12 0x162c2c6851907ee) (w 0x8ae1158a928693 0x25f403d8079112d 0x1ba4105813c80f3 0xe4406786a506c2)) (q (w 0x18e4117823108d2 0xbf4516805f0e42 0x1adc3b68707003e 0x7e14f86450eee) (w 0x52202fc3bd08dd 0x8fc1368269057e 0x14541d4407b8616 0x2292067c5330a6e))) (q (q (w 0x15042a1814f0a9a 0x147c61b85ff077a 0x5ac2a0848c827b 0x26ac4b541498a3e) (w 0x32a136c76b0e16 0x23b402942fd9566 0x14e3b6876b1202 0x14e02984d71129)) (q (w 0xc21a5c2310d55 0x648882330002 0x1b8445881b905b1 0x13fa018cac706b2) (w 0x6e611e8a8100d2 0xb66263843b12c9 0x2442218077072d 0x21c5c3847286b3)))) (q (q (q (w 0xda62938b0a86bf 0xdbe2a785d70871 0x8f41428b0715b9 0xd4c2158b8486e3) (w 0xd4e3f285a10b3a 0xd8462f82fb1165 0x212a144cabf0512 0x11fc27c42fb895a)) (q (w 0x1aea0a6c14d06c3 0x297442a42df85be 0x164c00682e486e7 0x11e40a6400d8a4a) (w 0x2fe18880be829b 0x9143c3864d14d5 0x18fc31e800c86eb 0x5c63018170801b))) (q (q (w 0x5d2093c1270369 0x12c1b041758c7a 0xbea0dac4790097 0xa4c13d807711fe) (w 0x87c3c588e10e1e 0x2b2c335814f0776 0x1fc443589d70452 0x1c40848c690c7e)) (q (w 0x147c0da82c70ad6 0x11e44aa814d100e 0x169c18b84830036 0x1c402484f880e3) (w 0x121c23c85a708fe 0x147c19385c48093 0x1c62e7831701d6 0x3ac23c856b0095))))) (q (q (q (q (w 0x169c0248071062e 0x12e08281008093 0x36c42585f11371 0x1ae2024c04908f2) (w 0x12623c8049029a 0x4d4434864f09f1 0x11e423f80491076 0x11ca038c8670093)) (q (w 0x17b419d40db9692 0x21a433c8afe81d7 0x3e075800f0ece 0x3ae23684771579) (w 0x5f2080ca271555 0x31043234109931e 0x536046893a826b 0x5820dac51f15dd))) (q (q (w 0x12444241618286 0x9ee0248578843f 0x15da149c0490afd 0x12424b42c78092) (w 0xc5e02486a085f7 0xb3a19dc0490d3d 0x1240c442cf8092 0xd860248ba48313)) (q (w 0xb32165c0490595 0x1240d542cd8092 0x83e024820e8357 0xb4a1bbc049072d) (w 0x1241ac42d38092 0xd6614c87a68093 0x159c494863d0115 0xde6255884a8117)))) (q (q (q (w 0xeec5c08b3908e5 0x5ac18d863d03c6 0x235404541e3810e 0xdf62b780708117) (w 0x4e21bfc5230e25 0xaec0f141398cf6 0xaee28f856883c7 0x4a200bc573002d)) (q (w 0x10141c24129857e 0x45615881148707 0xc8a1c2c5211701 0x92c05043238a4a) (w 0x6e615981b88143 0xb20a6c2470299 0xab44a6402d8ac2 0x92e1408282848f))) (q (q (w 0x1c2140cbe100e1 0x15940c242838586 0x76633c81d8830b 0x8aa153c525054d) (w 0xf9c425422b851e 0xe5e1f7884a851f 0x212a1cec3e31095 0xfb442543a989e6)) (q (w 0xf06270884a875b 0x212a1e5c4e31095 0x13dc42543cf89ce 0xf761f2884a87ab) (w 0x212a05dc0bb1095 0xfa442540b7816e 0x846108884a87c3 0x212a1f1c7af1095)))))) (q (q (q (q (q (w 0x128c42543e5894a 0xfa6254884a87cf 0xfca060c4990181 0x126400443eb8932) (w 0x92e13e824a8013 0xa9a00fc55b003d 0xac40a342a78776 0x48e0918212828f)) (q (w 0x5fa0fcc1f9162d 0x2d5401585cb064a 0x84e15887310432 0xfb630b83fb0c31) (w 0xfbe291816f163d 0x86410985c10289 0xe41208269067a 0x92c07d852104e6))) (q (q (w 0x8f41f7828516be 0x12bc02541458aca 0x22ca025c43f0a0a 0x1d2426a84d10966) (w 0xf241e283ff0026 0x186410281c51486 0x12cc55f4013887e 0xe9c02584d50802)) (q (w 0x10fc30a86190026 0x1db4058876a8027 0x2c610b84528097 0x21a20e2c1f30fb9) (w 0x7160e28205800e 0xacc040831b02e9 0x2062918521047a 0x2c741de81010a95)))) (q (q (q (w 0x89c1124213868e 0x74e0e9867903b2 0x14343d280810425 0x243c40d87c110aa) (w 0x1c419b8b1d0c0e 0x2dca0ecc7dd038a 0x2c7430381d900be 0xd1c0e988650fba)) (q (w 0x1f740e28337163a 0x2c4102405f8b4a 0x2cf415041c5801e 0xbec0e78b45046e) (w 0x29ac23983b1084e 0x8f4369863f0a4a 0x52c5138b1d0682 0x2d120e7c4f10ce2))) (q (q (w 0x19c421380c1004a 0x11cc07b8b1d0682 0x1b4c5f88a6b0d76 0x17e427881cf0f0e) (w 0x992012ca27047a 0x73e3d5885b0e5a 0x804430801310a9 0x1d7c3958743039e)) (q (w 0x169413c87730eea 0x2bf20e7c82b043e 0xec422a8433088a 0x9ec00c81cf08ee) (w 0x1c440d85a50bf2 0x73e58e83370272 0xe2c219844505f5 0x289c31f85290712))))) (q (q (q (q (w 0x74c1e882a283a7 0x14a20e9cb1d047a 0x45423681010702 0xb1c00d81fb13ae) (w 0x7540e9863f08ee 0xac43328a81064a 0x9419b823d039e 0x40651381390b4a)) (q (w 0x12140a78ae90485 0x87c0808115962e 0x4062d2802500e2 0x456038821f0229) (w 0xa8c13c85c90eed 0xb9c1cc846b0a52 0x20ac57e8665081e 0x2ac41b9863f08ee))) (q (q (w 0x182c212842b022a 0x9440d80710202 0x169411e85f9066e 0x13c419b8316804b) (w 0x21a40128adb00a2 0x71402f87dd004a 0x2a444a4025868e 0x14616a82dd05da)) (q (w 0x17e1f38bbd07d1 0xdda054c0f90181 0x406290808114d6 0x4561ea83a90071) (w 0x7161bb80770885 0x73e4fa89111129 0x49e2cc8729024d 0x7fa0e9c3db07cd)))) (q (q (q (w 0x35c09341d989a6 0x7fe1c387bc83f7 0x81605d83cf07c9 0x84e29083bb0719) (w 0xfa210bc3e307c9 0xa3c1f34219816e 0xeb41e583e6844b 0xac05b83e4844f)) (q (w 0x92e1d6859a8483 0x69657888eb0349 0x6b601c81ad0575 0x92a132c4cf07cd) (w 0x1b6a125c51f0bfe 0x177416242798846 0xa861d68c3684f7 0x30da151c51f0b36))) (q (q (w 0x6b2159c2a30bfe 0x2d1c1f483e701f2 0xb920d6c24b051e 0xaee31e852507c6) (w 0x267213cc3bd04f1 0x14942cd42c58a46 0xb244c8431b872e 0xc6c50e83e28593)) (q (w 0x67c16e4347816e 0xf9c07c89a8833f 0x17c13742dd87d2 0x14940ae405f83ee) (w 0x123a0aec63d0a4e 0x18ca0fbcacb16d2 0xf9a1b6c11106da 0x1bc0754387875a))))))) (q (q (q (q (q (q (w 0xf8405b80bf042e 0x4541f383e5073a 0x30dc1968b1906d6 0x15d405c406f86c2) (w 0x133c1f383e501ee 0x1be333806f0cda 0x7741f3834f07c9 0x7b2075c65d0cc2)) (q (w 0x20aa0eec00b04ba 0x215443082010026 0x1cac3a1881b10ca 0x192c3b987750ebe) (w 0x80400941ed843e 0x1cac3ba87430ebe 0x218410f864b0ee6 0x17e442a882b10ca))) (q (q (w 0x16945588ada8027 0x7a4020896084bb 0x1db422b84b908d2 0x162c09087610c96) (w 0x22bc104825d142a 0x219443188610402 0x1dcc364875f0e9a 0x87c2fc864b0eda)) (q (w 0xf2009c0131762 0xa7c3bb86b703e2 0x1060818abe807b 0x63c07d81ef06a1) (w 0x66207dc163050a 0x1e92081c01b058e 0x752090c81b0556 0xb1c081819502ce)))) (q (q (q (w 0x11ec09041038036 0x246c19d416380e2 0x8f40a180fa82cf 0x2b7c567846c81f7) (w 0xac0c48b54831f 0x63c2068abd0702 0x50c006418988da 0x2fc03682cf04a2)) (q (w 0x8fc58682570b7a 0x3c4027400d8626 0x2af4610404f947a 0x59a05fc66504ae) (w 0x3c6236806d08ea 0x23b433688e304c9 0x215443586470ed6 0x198433280f1148e))) (q (q (w 0x2152078c07102c6 0x3c20b3c86b0836 0x4c40bb40f188ea 0x232a0bbc1d70326) (w 0x50c0dd4193806e 0x6320bbc17704c6 0x5dc16782cb0ef2 0x2b7c163846d0326)) (q (w 0x11ec31f801b031e 0x3c45c58665047e 0x101c1cd83ea831f 0x17e45ec848f0426) (w 0x219409587488327 0x1dd43a181959056 0x666107864b10aa 0xcc5778b4d08e5))))) (q (q (q (q (w 0xde00d8177006e 0x18fc565825f03b9 0xfa01bc01b006e 0x133c01b855f0402) (w 0x64c16388550332 0x1c2c3b9875f08da 0x83c23d864b0ed6 0x1dc4be40378b4a)) (q (w 0x7b40c4866f08e6 0x201c1c087f108d6 0x1dac3858037157a 0x1c40b1818f0c96) (w 0x1c643308aeb0bf2 0x3c43328b8b041e 0x1e940958092806f 0xac40fb838908e6))) (q (q (w 0x192c3ba86dd02be 0x443e3409380aa 0x1f0a008c7ab1062 0xfc4cd81eb14ca) (w 0x266c40e40118022 0x21d2008c0111042 0xfe417881f1712 0x9f43bc818d04cd)) (q (w 0xfc00883a508e6 0x133c26a84d10126 0x1b743af82710bf2 0x18fc3bb86b70eea) (w 0x1d3411e818110aa 0x83c0af864b0ee6 0x2b7c23681950b4a 0x1dd43a1863f10aa)))) (q (q (q (w 0xdc11e815f0c96 0x2e2c5758665041e 0x46038816301e2 0xcc08b800901bd) (w 0xe0431f804f122a 0x2fc006846d0a4a 0x2bac2fc825700da 0x242928bb48013)) (q (w 0x44078847b017e 0x1e7421f87aa8013 0xd40da400d9362 0x4605480c108e6) (w 0x9fa004c4770011 0xc4c1a6403382da 0x4ac1ae40378012 0x192c3bb86b710aa))) (q (q (w 0x11dc173881b041e 0x2e2c004807102c6 0x10201bc475006e 0xfe1ad835d01fe) (w 0x41c08280310f31 0x244407381e70192 0x1ec2018c66d0cd6 0xd7401880419706)) (q (w 0x1b3447686b706b6 0xc63b6876b0eee 0x11d432383f505ce 0xc4c540816300e2) (w 0x102027c81b0012 0x23b435b835d0146 0x1aea020c76b0eee 0x2fc431f8a6b0022)))))) (q (q (q (q (q (w 0xc9418986d30f0e 0x13442824011847a 0xb9c0204093886a 0x58c23a80710c8e) (w 0x10640d8009009e 0x13e169828b043d 0x2f403b88290019 0x15406e82610206)) (q (w 0x206c009838f08da 0x1dd43af86dd10aa 0x18fc10786470ee6 0x11dc01280110302) (w 0x1042fc8b8b08ea 0x58c1278037047a 0x11ec004831300e2 0x11b452383e88013))) (q (q (w 0xd1c05d8a00801b 0x4e14783e90023 0xf9c23d80150171 0x30fc485401587ca) (w 0x2400a84cf004b 0x11d41d7886b00e2 0x21ac0388009004a 0x12cc144402588ee)) (q (w 0x65404984d5095e 0x2154432881b0256 0xd043f840379056 0x1f742fc847b006e) (w 0x1ddc35b87750e86 0x2423a8c3f0c8a 0x11dc0128b65041e 0x12bc01e403780e2)))) (q (q (q (w 0x201c3f882e90c8e 0x118c0c0881b10aa 0xdc01287dd0bf2 0xf60048475187e) (w 0x1b34367849f0799 0x12145eb4041845a 0x1043b686450506 0x2ec440d880710c2)) (q (w 0x1f7401b8c3f007a 0x24e01280090bf2 0x87c32280410ed9 0x17e45d880930162) (w 0xdc403803d187e 0x2401287dd1036 0x1a9452285528083 0x47424f82da8127))) (q (q (w 0x1b2c0e4836e8153 0x117c054845d0126 0xba41168a9d03ca 0x16d2049c85514de) (w 0x1d540ab861707da 0x1a8c00286a70416 0x15c4f94005823e 0x10f44b382e9000a)) (q (w 0x1adc4b38a6f0126 0x1b340ed875f0e9a 0x1db43b987770e0e 0x3c10f88650c8a) (w 0x218411680410b02 0xf440d8855100e 0x17e423a8657187e 0xdc00480250fba))))) (q (q (q (q (w 0x8bc1a5400580e2 0x232c303803a8013 0xde002883a804b 0xee3b588ed0e6d) (w 0x21ac432882b15e2 0xf041f3403d90c6 0xf601e80708083 0x95a02bc2ed007d)) (q (w 0xf9414780b71176 0x24e15e83c10082 0xac10b80b70581 0xf9c14783971176) (w 0x5ac14940a98782 0x21842c080c7156a 0x1404064866c8163 0x7c12988b08173))) (q (q (w 0x12d45ff87dd1546 0x1db438387110152 0x7e57887770d6e 0x2e400084b500ad) (w 0x173c3f8801f100e 0x218428f85dd0bb6 0x1c2c476876d0baa 0x2bc43bb86b70ed6)) (q (w 0xfc38d401f84f6 0x201c05c84b505da 0x7c05883bd170a 0x21842ee85db0b9e) (w 0x1adc3b588ed0baa 0x20ec4158af10eee 0x219413d8005007a 0xfe155871a803f)))) (q (q (q (w 0x25f43ee81f30fe1 0x19b405280ed079a 0x24c1e0880707ca 0x1c2c01f801f057a) (w 0x1db43b586cd11da 0x1754415886115e2 0x2bc200fc865007a 0x219400f882b11e2)) (q (w 0xf61e78038803f 0x1c4435801f1035 0x1cc335401f88fa 0x147c2b680b2807f) (w 0x1ce1da893680af 0x1a8a049c3b51569 0x311c00f40a58156 0x2c65b1801e8153))) (q (q (w 0x2ce23984811479 0x1041f2847d1602 0x276c04c40b98782 0x2640ff80b28133) (w 0x311c1e0804107ca 0x12840cf40998d1e 0x8cc36586cf08ba 0x1b3441f88030bc6)) (q (w 0x115c62286ce8167 0x12d402840b38166 0x2bb42c3883b100e 0xaf405986371526) (w 0x1c2c335866d1222 0x1db43b586cd11da 0x184c40d82950a56 0x311c3f8837d0c8e)))))))) (q (q (q (q (q (q (w 0x7c4358099000a 0xb8c2ef40518162 0x23b4570866b08ae 0x1f204cc76d0ed6) (w 0x137412a866b00b2 0x1c343c4870509b6 0x1b3c361853f05d2 0x263c22b87dd100e)) (q (w 0xdf45d880991076 0x14054881b1386 0x1fc402880b90162 0x1c400f8c3510d6) (w 0x1a3c1e080ea80a3 0x1e94174896280b3 0x1db438388070fba 0x1f60f18c3f0c8e))) (q (q (w 0x8b451b858705a9 0x201c3ee866b05d2 0x1dac36688ed10c6 0x1f452887d30eda) (w 0x206c23e883b08ae 0x145b180590152 0x7a028c051003e 0x28dc403405980b2)) (q (w 0x115c5d881350eda 0x14054883b0fba 0x206c058805900a2 0x7e00f8c3510d6) (w 0x8b4174871512cd 0x1c202cc7dd00a3 0x424121401f803e 0x206c25f878b0ede)))) (q (q (q (w 0x215204cc07100fb 0x153439140a9803e 0xf1415a83928163 0x83c41583a5087e) (w 0x7c40a780930a96 0x1f745518ac104a6 0x1adc3f8829515a6 0x1c1c395870b0e86)) (q (w 0x1dcc3b587750eee 0x147c19d80a70eda 0x173c05480370132 0x7c43585dd0bb6) (w 0xd7c403409390ca 0x12437c87a500a2 0x177426784d904f6 0x1b7456987dd0cda))) (q (q (w 0x1db43ba87070d9a 0x173c04980b10c86 0x7c19d886b000a 0x219404c851f0b02) (w 0x1e92049c0a9006e 0x19aa058c35f038a 0x15a049c86b0126 0x191c05382d3050e)) (q (w 0x1e2c3b782430c86 0x24e40d80990126 0x26400f833b15a5 0x21ac049890c8133) (w 0x21ac04c8c3f14b6 0x24e0388093043e 0xc4c48d80b713f5 0x18fa04ccbd9161a))))) (q (q (q (q (w 0x2ce5ec823d0202 0x403b809106ed 0x1dac476870b12fa 0x1dac5f280778eda) (w 0x201c3f88295128a 0x24c00f80990166 0x94c4a84099800a 0x1c1c3bb86b71546)) (q (w 0x2ce323876d0fba 0x2cc05881e3178d 0x133c2f180490f4a 0x1b743ee84d909ae) (w 0x19ac41d86470eea 0x30fc323876b11da 0x7c00288630132 0x206c05484d9099e))) (q (q (w 0x2662428c628093 0x2c64c786430f4a 0x206c0248c4311e2 0x19b2024c01f075e) (w 0x12437a409d813a 0x30fc0408bb48167 0x2cc4c786470f4a 0x12640d8049013a)) (q (w 0x206c02480b30161 0x190a024c07110d6 0x14b43f88c671146 0x89457e409d8a5e) (w 0x16dc059c4cf0163 0x23b433680930092 0x29e40d80a70ed6 0x104c1b48913042d)))) (q (q (q (w 0x24c2db85eb0636 0x23ec3ed40b98092 0x77c3e740bd900a 0x2bb44fb81e70fd2) (w 0x30fc33580bd13ea 0x136403b40bd9386 0x133c40c87eb0ffe 0x2e4335866d017a)) (q (w 0x17ac28f859d0336 0x16dc2c086130a56 0x1db436680930092 0x1adc3b5870b11da) (w 0x29c61f86470eee 0x85a05cc005003e 0x173c267831b06d2 0x23b42db866b0cda))) (q (q (w 0x29c61f86470ed6 0x1f3a05ec0490126 0x27402886cf08b2 0x179c44a88070df2) (w 0x19ac4fa891110c2 0x23b43b686cd0e0e 0x270c323876b0e16 0x20ec40d8c3f10aa)) (q (w 0x1405380b9017a 0x21ac0248581003e 0xac1d6821880a3 0xb9419f81a90072) (w 0x4c19e82451176 0xae204ec5b70022 0x19b2053c73103e6 0x191c3b588ed0166)))))) (q (q (q (q (q (w 0x2c62db80b08167 0x2c426780991751 0x7cc05982ab0f4e 0x24c02480510b6e) (w 0x27405388068133 0xba401f866c814f 0x23b405387df1012 0x1db43b587070d9a)) (q (w 0x7c04c8c3f0c8e 0x24c0248051013a 0x16dc059401f806e 0x280407c83e8807f) (w 0x2ea463180170266 0xa414780b1099e 0xaac3e087a50372 0x2742db803f0552))) (q (q (w 0x14ac049804900a2 0x1be402c4017803e 0x23b44038af7039e 0x1db43b587070d9a) (w 0x2a400f8017026a 0x124028809d0b02 0x1c440d886b0126 0x20ec25680a8802f)) (q (w 0x197a00bc017000a 0x2ac378401f8cf6 0x8cc249829105ae 0x1c2c35b8c670406) (w 0x1ddc36684e5149a 0x191c14e876d0ed6 0x218c3f882950466 0xdc22b881b10ca)))) (q (q (q (w 0x19ec00f88070bf2 0x190a01fc017188e 0x4e2024c243009e 0xf0c1ca404f9396) (w 0x2fa411d823907be 0x162430a899b0042 0x87c430804b0d9e 0x1d7c3a6804f1762)) (q (w 0x1243b687730d92 0x219441d886308ae 0x201c01f81390b9e 0x311c2fc8005003e) (w 0x2b4c00b8ab10b4a 0xdca00fc0170cf6 0x7c00b85f9000a 0x19ec012401f80e2))) (q (q (w 0x206c174829a8043 0x1924240876d0e0e 0xdc5ba847d041e 0x7c4e187dd187e) (w 0x8600b8021100e 0x160a012c26d0fd9 0x1db4012803f88ae 0x232c10f842f0c92)) (q (w 0x30fc2fc800516ca 0x845d8801f0fba 0x5c33d875109d6 0x12623e8c62804b) (w 0x115c367876d0c92 0x2ec401289c31076 0x5c61f85f9000a 0x22f2012c021003e))))) (q (q (w 0x2941e6404b8cf6 0x201c460825312ce 0x14640d87f110c2 0x14402cc37b0d9d) (w 0x1c2c35b804b1386 0x1dac3bb87070d9a 0x3c10f86490eda 0x30fc2fc8005004a)) (w 0x8400f80170fba 0x43 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,69293757928318546660364353312410288152),(1,229256563482677),(2,16980287680),(3,15704498285),(4,218257487732787),(6,959376682128670810),(7,17114734827),(8,8892393622245230207066),(9,8892393622246438428762),(10,999916228687855706),(11,17047724224),(14,1040442027794686121),(15,16980115637),(16,1139534413669253241),(17,217708402933788),(19,25637667055),(22,4464472393944639283225),(23,9335110973667598205121),(24,62645021588056846293557597888940834872),(25,8671010159969147633827),(27,16980115540),(29,207266465587307),(30,1013432525530710106),(31,15385404311568571392085),(32,15101149274),(33,9372026982006002614328),(34,1058472919515340958),(35,524942193923226597285644402839),(36,126458937679977),(38,1044962119291134120),(39,1148557008704381111),(41,7951638009809082923635990128345118),(43,8671010156670679965865),(44,1878117599423455282),(45,129208119943351),(47,4787230566592020488392077798187098),(48,869297544567791779),(49,1139537712271237289),(50,873797844385112213),(51,8744797139563191902377),(52,846777347407585433),(53,959367338091905177),(55,63475768842638383365868798407141744730),(56,120),(57,1071985919501590729),(58,309514328633874666590551998492),(59,513184195318962953021770301744278032277534),(60,51509674117993261778587186935177207833),(61,7121285485099551572116),(62,1144046262452486265),(63,17114734785),(64,1040456320774742169),(65,8892375605648502759575),(68,106663500832919),(69,8892371076209278525598),(71,1744992),(74,4464440851152175808532),(75,1035923583082487973),(79,100067035119783),(80,8670811988390464225443),(81,210021754331227),(86,7859231816389833957545),(87,7158138430404091420820),(90,869297544567824553),(91,102814874558554),(93,102815008776282),(96,837756402579759195),(97,100616656674969),(98,206721676394617),(100,3542202753600092225566),(101,94911081208762367813697559),(102,869298094457921684),(103,886463599641382996312943296550),(104,4612231011160864235561),(106,12953509946),(107,116558635663509),(109,999907981947846809),(113,92367097372725),(116,1693485412561920056),(119,72846082535912671397879968),(121,72846082607973014214877320),(122,9371954901876137689256),(125,5152207464524449711865793783029896),(126,1071983719806976183),(133,9371765728147974070329),(135,8523395667286511960214),(137,72846082535912671599206553),(138,14966702170),(144,105563317805113),(145,115463631965586241928658984),(146,13826048174),(147,70729097265500169579045018),(148,7527140876318724554900),(151,70126220865768382243831944),(157,1139516820879220900),(158,581901641051496926143844900914),(160,17113784417),(162,596756921818091947263264202918),(163,71032251039593113505308834),(164,1058472918978584745),(165,1148557008972816567),(166,1040432681274597535),(168,16040706199),(169,13208364209916566904867),(170,15034032253),(174,8670992148869508694197),(176,68310987331318183577854115),(179,1144037458775334968),(182,1040445327000658083),(184,140754603040955),(185,3732416506927949220889058504548372),(186,8523418180336443785369),(189,38387859393794252613476408),(190,1646616),(191,8560329685081529950377),(192,17114652855),(193,4464440851153048338457),(194,8892371099300230865079),(195,89464975092337560468619289),(197,8560329705974935371934),(198,130303403532450),(200,596756921522908011636685324451),(203,1085491219281748151),(206,4686017983607814455352),(208,10994520702001000833061),(210,4464621033075992436809),(211,8892389092256921264297),(213,13422698601),(214,584378731458015537498424705114),(216,206723622436985),(223,1148547113099509926),(224,4686017983607814455351),(229,1441211808504807469),(230,864783497633407033),(232,71939757146614470708412578),(233,14898905163),(236,230905965453403),(237,1878057675569782834),(240,4464621031976212234288),(241,127005875314841),(249,129208119910581),(251,64382458077957500022628501),(252,100617462079641),(253,4746608790657561299860752776233109),(256,131957100691567),(258,123707608784986),(259,1744968),(262,3542180232303286394924),(263,16107765865),(264,873787398689087578),(265,127007150604483),(266,869298094457921700),(267,999905782454829146),(268,111063225049178),(270,7859231815839272812713),(271,16108011625),(274,129207516110938),(275,129207717453914),(277,115463853326546462927396911),(282,9371765736944067092537),(283,8486326532155280474265),(288,999911280013049946),(289,206724293787769),(291,84629271813875194875027476),(292,873798943896756372),(293,1062978720179544154),(294,138554573168797),(299,139103993036956),(300,7527113854721564467354),(301,64473805047626290654893049240438931481),(309,8892375605650314944670),(313,127008827957397),(314,140203236532417),(315,93699942266246004316979238),(316,8781695141206916980889),(317,1765480880501809182),(320,8855301948775836131432),(326,11363577185613537116185),(327,129206375243866),(329,131957033337000),(336,1058457525815828570),(337,71939794188746145781997658),(339,9372026983113165430979),(345,8707921675709886980186),(348,1144037462735388731),(349,71032767570948473843105882),(350,210015244476447),(353,206720401080441),(354,1071984270166532259),(356,596759038729742038647629684905),(358,11275214953),(361,16107503721),(364,117278791573450207514689568),(366,909829391323988058),(367,58639875962840374909780116),(368,1058470170266607778),(373,574474001295427046650863141000),(377,96718677800160054162595872),(380,17114595453),(381,123159531028632),(382,427443507701435880969120881308097438867479),(383,105565196886077),(385,1697925783357947933),(388,22971952030670855738851356),(392,112162871140533),(394,72846488553457669969150128),(395,1157563658807279808),(396,112163139592373),(397,1071986469458436186),(399,127008492822678),(400,1148557009375469751),(401,129206509404355),(403,130857454854339),(408,15101239320),(412,1711496509650378805),(417,7748821341412801958693169382514718),(418,17114505341),(420,7342504655975492637847589910560796),(425,5152316418058797682647630043562154),(428,8486186887577053110327),(433,15033409627),(436,1071986469458370723),(438,72846562340430114973032609),(440,569516497928940579173858214038),(442,129205167120535),(444,122059347935322),(446,12215287865),(447,127007083274403),(449,1058458625595957434),(450,130857387450534),(451,129207516127322),(459,129206240960602),(463,139651869786294),(464,1711499815500619836),(468,14966972506),(469,207274989453546),(470,129206509461594),(471,123153825914971),(480,15101321306),(483,55834228730646468823211289026794692633),(487,123710024704090),(488,954852741670437013),(489,1044962121035882659),(490,14966579290),(492,115463853326546462927396895),(494,112713566543962),(496,113813078171738),(497,873801142919979098),(498,14899429466),(499,14899822682),(500,13557252186),(513,8892389116999288594608),(517,633898146676441619514552549552),(521,1062978720179380399),(523,886441843551989960257565425762),(528,1008921229187940551),(536,207266465456219),(557,139651869835450),(567,1071983718196240535),(582,13826007223),(583,959373385405841557),(607,210023768522986),(609,216060545114156),(634,15033131093),(644,15033639037),(649,1135023667215556672),(653,14228103259),(654,105564391546937),(666,886434589627569891270956990502),(675,636359820216208745114195214489),(680,16912179285),(684,1139516820879220884),(696,58639580774394002616295574),(698,102265185853589),(701,7121267470700773654676),(711,1062978719843999914),(715,129208119943349),(716,846779546430947482),(737,16980517057),(738,15168192693),(739,72846562326919315621159088),(745,139654084771951),(756,33854018603831621241389086),(764,2089050),(765,1032282),(785,93091752596224042141425684),(786,72846488539946320928448670),(797,131957099847791),(831,210564866211900),(832,572023680109650011),(845,1044962120767660190),(850,213859441066002),(852,22971951976621062603735068),(855,224855362748446),(856,131407411994782),(857,15495837047796296851509),(858,3481897),(859,3547457),(861,7158138430403755819156),(863,940872817863847750216039440414),(864,220457316237342),(866,222656205258780),(867,213860246470686),(868,3416427),(869,217708537167902),(870,3416379),(873,15772082339),(877,8781695141207789322393),(878,3514649),(880,3219739),(883,37783396357864705432633369),(889,3252519),(890,25301082206),(892,3219755),(893,1396215944002863142),(897,1144052858045317217),(899,3416373),(900,210015244656687),(901,3383607),(907,1711436585461260333),(909,1843224),(916,846779546229661850),(917,3481929),(920,1085496718316200105),(925,1080956278068961333),(927,869297544769216676),(928,13355938164705535516714),(929,3514721),(931,76171182144862937689981130),(934,3481959),(936,140754603065569),(937,106663500767381),(940,77380144857966262831554733),(943,3481969),(951,3449209),(959,207266331328572),(960,1071984270166769859),(963,15772180658),(970,810731503931039785),(989,127006949253303),(996,69827109462119),(1010,129758144512175),(1041,100065759666233),(1083,126452360945775),(1098,215509513912350),(1101,1711436585125814325),(1109,38388006895684299442733100),(1110,206716306628633),(1112,216059135492124),(1113,2878034374362090684444),(1115,8744815139666842198179),(1122,1720444883556851791),(1123,105565331071033),(1128,1044962122311254174),(1129,1085496718316355754),(1130,132507192058014),(1137,210015244525659),(1138,140204713017537),(1142,3383679),(1144,25301082222),(1148,27918278712),(1152,3416445),(1153,127008492773526),(1157,69827109306424),(1160,25636626511),(1163,572023680713678904),(1166,14094897809208430420000),(1168,13825794206),(1179,1071985919501590726),(1180,139103993340097),(1182,1085495069049110735),(1183,69827109437544),(1189,9334921797192333541524),(1195,113261980008599),(1197,70126220762173494508462216),(1198,70126220802705891154796680),(1202,213310356422684),(1204,210015244607591),(1208,16980082797),(1210,77378373745326066475860128),(1211,13208440772759567261734),(1212,111225344855152483302449200),(1214,1396148323836420118),(1215,1044962122311262411),(1219,1720444884228071518),(1221,1693419985244192809),(1225,108205576227017358930927714),(1226,93090424309049696622772249),(1232,4686017990757257584731),(1234,1080990367828877417),(1238,15168135351),(1249,102266796671027),(1257,1396148323836420134),(1258,13208765042928055550055),(1260,1144036913785028782),(1262,4464580473187998277668),(1264,544992183452057641),(1267,167680758104094),(1271,1720444883825385566),(1274,210015244525599),(1276,25569468472),(1278,93089501971846011145297965),(1279,132507057873052),(1281,563016481123041336),(1286,15772065955),(1287,1040448624059105429),(1296,819747501359702073),(1298,14228103265),(1299,17114587310),(1308,111225861386504544165683241),(1310,100065961246871),(1316,4686017990757257560120),(1320,109962438058089),(1322,14020939695025690132525),(1325,572023680512360504),(1326,14227873883),(1327,213860716535842),(1328,25637412991),(1329,210015244656743),(1333,106664910143639),(1337,115463853326510728799469599),(1339,4132561623149539852316),(1342,36574175502958530512158776),(1345,138554371817629),(1352,1035897741404676200),(1353,115463853326510728799469615),(1354,4612231013359887515701),(1355,1720444884227989583),(1357,4464494904794943995929),(1359,1751970081485447198),(1361,12215287859),(1373,544992736093814834),(1378,5111756551216446610158013136617644),(1380,129208120000693),(1381,13020602547),(1382,140204712976577),(1384,1085494518957334697),(1389,138554573144173),(1398,115457101750653247637798942),(1400,206716307120201),(1402,1711436585125814331),(1403,210015244574767),(1405,13909417057456738754619),(1408,126457461932231),(1412,140204712665269),(1415,11476992165),(1417,1720444883556900943),(1419,100617462005913),(1420,140754468479163),(1429,8781713157804248031390),(1438,873797844385079445),(1444,106663500783767),(1446,819742003801809045),(1456,126455112474729),(1461,8523395661787611512982),(1465,1040432131384615062),(1471,8523265057399156056214),(1484,72846303896839356083912840),(1486,3542180232303621799964),(1487,70729097265500169176367258),(1492,69827109388382),(1496,15705358435),(1499,72846488535439421625344175),(1500,128658296529007),(1501,210022426263679),(1503,15034122365),(1507,1144037463138140328),(1513,13872816334623797616744),(1515,109959283810407),(1516,15503630499),(1517,16913268948),(1519,9408879933363896836265),(1521,25637666926),(1525,36573843348960916988665881),(1528,1058463023441027221),(1532,8707921675710759395486),(1533,1053965472335110250),(1536,140204713009345),(1537,9372026984762365960366),(1543,7121289988698977624212),(1544,67706930294906590195810452),(1546,1693479915003781176),(1548,15385080012813586153546),(1549,1720507014756221055),(1558,115465402853035463007666207),(1559,14228725885),(1560,12953542710),(1563,13826007227),(1567,105565196853305),(1569,139653682085999),(1572,210022425419879),(1575,139654083764327),(1585,126457259958377),(1586,309508586679025420711510655004)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (w 0x17e400280590ed9 0x201c116804f1762 0x1f74010814b0682 0x87c3248017003e) (w 0x30fc0108321009e 0x13d40388017003e 0x1600b85f9006e 0x31412140179272)) (q (w 0x7e25f878b0ede 0x218c010c03b0c85 0x74107402590ca 0x7c002802505a6) (w 0x7410f8020803b 0x76435886510c6 0x7200fc47d041d 0x1e543e04017802e))) (q (q (w 0xeac411864a803b 0x18c0174021841e 0x30da010c0050042 0xdf448540258646) (w 0x5c025c3af006f 0x191c3b588ed00de 0x5c002802106fa 0xa8410c402188ee)) (q (w 0x13e002830d04ae 0x242c33584cf00ed 0xe32028c76b11da 0x1202cc397054e) (w 0x7ec4a5406f80c6 0x1418e823f0e7e 0x5c01082fa80ef 0x1ce2b680728127)))) (q (q (q (w 0xe1c1f280bb0071 0x1ce2e780728133 0x28f4044839706f1 0x1161bf831f008a) (w 0x1dac476887717c5 0x114432837d0c8e 0x24c0258037099e 0x1dac47684bf002e)) (q (w 0x87a01bc37d0c8e 0x12e0028ba900c6 0xa64087891710ad 0x133c42d87ef0f46) (w 0x2d34027804b09a6 0x252c06b8729065e 0x5c010823f00ee 0x1401b82bf063a))) (q (q (w 0x12e37a82c28043 0x298c335807310ad 0x298c42b406389a6 0x25f411982fc80e7) (w 0x1b943f88a6313a6 0x1c2436586c10de6 0x1cc26b84d9100e 0x1fc4531835880e7)) (q (w 0xdc0bc806f00e6 0x18c385876d0d9a 0x12c161876b11da 0x219400b80930042) (w 0x841d582c28043 0x841698ba88043 0x5c1d7804e806f 0x174c52d4037806e))))) (q (q (q (q (w 0xdc0108a2105a6 0xa4c1eb8212806f 0x18fc565804d072e 0x2184471804b8a3e) (w 0x192c3b5891711da 0xb4c00b8bc710aa 0x18e01b80211442 0x2784269804b10dd)) (q (w 0x203411982b91216 0x18c3fb87c710b6 0xdc0108a21002e 0x841698a210086) (w 0xde08a80988043 0x13c42a847b14b9 0x90a027c021002e 0x13c2e9848511e2))) (q (q (w 0x1364028404f8042 0x11ec24282431216 0x841be891710c2 0x13c403801710aa) (w 0xa5c3e040518fe2 0x298c000886100de 0x1364476870b17c6 0x90c5d4876d0ed6)) (q (w 0x2440288485041e 0x201c00b88550042 0x8643287f1009e 0x12027c32b0009) (w 0xba028c0210292 0x14028802f88ee 0x8400b800501ea 0x134c23b801480a3)))) (q (q (q (w 0x1444318987099e 0x1f74456876b11da 0x5600b88550f4a 0x225454d82f10985) (w 0x1c244fa822d152e 0x146456876b11da 0x20ec028804f100d 0x5442a87a50fba)) (q (w 0x8200ac021002e 0x87c5484051809e 0x201c15c81e300c7 0x8400a801700a2) (w 0x1d344ea8472802b 0x190c4d08773022a 0x163c019818c80a3 0xce246851f161e))) (q (q (w 0x11a017c02f0009 0x8f40178371141a 0x2c5a017c005055e 0x95a023c1f9012e) (w 0x84002831d00d2 0x140a4806280d3 0xcc01740638042 0x5409d806900c6)) (q (w 0x24fa017c021000a 0x1d4c1dc854b0b9e 0x2dcc246816b04e6 0xf92019c17f0a9a) (w 0x14408a808d0aea 0x13c10f85591342 0x218443180050666 0x50c42a85d30066)))))) (q (q (q (q (q (w 0x4ec2ac831d002e 0xbc0108005002a 0xab401d864a8043 0xb4c3d288630f82) (w 0x692010c02f0042 0xc74242882b12e2 0x8442a85d3000a 0x219400b8015005e)) (q (w 0x2034000866a802b 0x62a00bc7f713ea 0x1142b683b507aa 0x5443540218a3e) (w 0x270c17389fc802b 0x79c58c86610d52 0x69425781e10966 0x1c1c0028357087e))) (q (q (w 0xbe1be86470eda 0xce00a8acd0009 0x1f7433e802f0bf1 0x23942d2882b000a) (w 0x11dc00a8005043e 0x11d4019817910aa 0xee6008004805f 0x2ec42fc803f1075)) (q (w 0x87c322876d0076 0xbc019801506fa 0xcdc002402f90ca 0xbe00a802f007f) (w 0x264a01dc03b0029 0x1dcc3a688610402 0xbc07182d301d2 0xcc01d8bb10fba)))) (q (q (q (w 0x12017c015007e 0x1c401780151612 0x78c00d895a802b 0x170c002402f856e) (w 0x23c41614005802a 0x2ec420b40159772 0x88c2b3895c8067 0xfe00288688077)) (q (w 0x1440d833910d1 0x2a5406a82fe808b 0x1e9400382a51406 0x21a2027c00510d2) (w 0x16c00288070006 0x7452886490eda 0x1f7423e804f0e62 0x19a40d08348803b))) (q (q (w 0x1b144b28a9f0dfa 0x132414683d90456 0x1c1c36488ed0e16 0x1db43b58305060e) (w 0x191c54a8a03096e 0x21ac3d287f1000e 0x741be886910c6 0x85a027c0050fba)) (q (w 0x201a028c3e7072e 0x2a6c40d82f5027a 0x1e943f88aa30dce 0x741be804f10d2) (w 0x1c441d80050fba 0x1a0c2f98750803b 0x280a00ec481003a 0x1a94011830504b6))))) (q (q (q (q (w 0xe4411782310012 0x132c2648beb1576 0xa94321876d0e0e 0x25dc02888628013) (w 0x259452f81190236 0x18e43118995060a 0x1402e82a510d2 0x2dc4ff80108047)) (q (w 0x245d883e50023 0x15441e084c90046 0x1c1c26588610a02 0xc40387730e9a) (w 0x318c41586430eda 0x11f438d800510d2 0x2600e87dd10d6 0x2400ec5510bf1))) (q (q (w 0x2f6c038883b000a 0xa940be4009800a 0xcd404540238fba 0xacc003404f856e) (w 0x10dc0bd8a7d0b4a 0x1c241ec88b304f6 0x201c385832b0fe2 0x1c5c26488b10006)) (q (w 0x1dac476876d1202 0x20ac265886515e2 0x21a423e820f0fba 0x16e002800910d6) (w 0x201c02d832b06f9 0x2194578876d0006 0x2423e88691056 0x218202dc0050fba)))) (q (q (q (w 0x8c432886b122e 0x23c2011c00900b6 0x21ac4308af1189e 0x8c02ec82b10ca) (w 0x72011c00900b6 0x1aca00ec023000a 0x206c43486450ede 0x17ea011c01f000a)) (q (w 0x144348023096e 0x2400e87dd187e 0x145ed40099076 0x245c43540098012) (w 0x260048070803b 0xaf4011ca9f0cd5 0x23b423a80a280b7 0x108449b40638ed6))) (q (q (w 0x1c18a85eb0806 0x11d400440698b4a 0x1ce434836300df 0xf3c04c4077800a) (w 0x22615184130d62 0x1a045c32d006d 0xcc2044c5a50112 0x8345ce83fd005a)) (q (w 0x22432d8305060e 0x3443b688071202 0x12244158a511316 0x1f0443484630a02) (w 0xf64618402d800a 0x23b435f866a8113 0x19143b689010ed6 0x218c044800510d2))))))) (q (q (q (q (q (q (w 0x1dac476870b0116 0x2942044c8550c8a 0xae4403808908ee 0x2403b87dd005a) (w 0x2261cb85a2805b 0x22c458805310c5 0x1c2c4fa822b098a 0xc1c3b5880711da)) (q (w 0x280c3238a95060a 0x1bc42a847700d2 0x159c111804f0fe2 0x24016886910ca) (w 0xb600280770fba 0x104c1b4803d042d 0xf62f5824b0636 0x201a029c24b17f1))) (q (q (w 0x16940038003007a 0x1f743238a030eda 0xf6002886905fe 0xbfc01e819d10a9) (w 0xb443488651036 0xb6435800500ee 0x29f201ec363007d 0xe841838b9d0ba6)) (q (w 0x184c004846315b6 0x19143b689010e2e 0x1d1a034c005059a 0x206c10683f50542) (w 0x14c2d2889b0cb6 0x1cec40382050d62 0x1db448087170c26 0x147c28082cd0c8a)))) (q (q (q (w 0x118c2808069000a 0x2403b802d0fba 0x13646164069807e 0x3840294093887e) (w 0x25e2d285af1166 0x28e426280931165 0x2a5c23b882b087e 0x1a43e08855098e)) (q (w 0x1d7c47687430e2e 0x1dcc3b587751202 0x2416686450eda 0x1a601f802d0fba) (w 0x176c0918a7313cd 0x8341d040938bba 0x1db41fc89010e2e 0x184c56d864514fa))) (q (q (w 0x11f40d54099800a 0x2423185d30132 0x1dc01686130fba 0x186a04cc501007e) (w 0x1fc45518a7d0126 0x206c183832b173a 0x14c2d2889b0cb6 0x1c2c38b8807040a)) (q (w 0x2404001875f11da 0x19143b687730ed6 0xfc01687dd08c6 0x1dc280806902f2) (w 0x184c00f80990012 0x694103401f805a 0x184c56d88550ba6 0x1d44bc4053800a))))) (q (q (q (q (w 0x20ac38480971136 0x131c4038a9708ee 0xc3af88ed0e2e 0x1db43b9876b1202) (w 0x6aa03ac8550c8a 0x7c029807508ee 0x1dc01f806902f2 0x21ac01687dd0012)) (q (w 0x53c5138276803f 0xb628f81bf17be 0x1400f80730bf1 0x14e19e8036803f) (w 0x30dc08a83ad06f1 0x4a034c0110e52 0x131445940138b72 0x1c2c53984c700e7))) (q (q (w 0x1dac4768b1315ee 0x1d600288690c8a 0xc1432d81c913b9 0x1f743f88aa300ea) (w 0x1db4480801f10c2 0xcac00288690c8a 0x1f743b68003100e 0x1443588690c8a)) (q (w 0x1d423b8bd680eb 0x7c43088550012 0x70402987f0803f 0x144348003100e) (w 0x21ac47c8901008a 0xbfc3ee881b10aa 0x12c40028869003e 0x1bc002886910aa)))) (q (q (q (w 0x1db424d8c188007 0xa00fc6451492 0x1bc002886905f2 0x11600287ca8007) (w 0xc5a029c0050651 0x143fd406f800a 0x1de0028a8280eb 0x2b6a049c0051589)) (q (w 0x143814097800a 0x27600285128133 0x1c2002c0050499 0x12ec4b240038006) (w 0x155c2aa87b88147 0x72c4b48a76814b 0x1b240e98588814f 0x1adc0538af48153))) (q (q (w 0x1e92053c90111da 0x2423d8003054a 0xec424640038fba 0xe00180708013) (w 0x2ae10282270071 0x16c430b81c30cb5 0x12c425b88388163 0x2de0d180ca8167)) (q (w 0x90205cc4cf0151 0x5c205ec3c1044a 0x93c001406f80de 0x1aec06c8052817f) (w 0x2fc40ae8a6b028e 0x8f43c3863f0da6 0x21aa029c0030562 0x894062c8611892)))))) (q (q (q (q (q (w 0x8f410e8333022a 0x32e40d80c78006 0x19143b588ed06c6 0x1a068c47718c6) (w 0xd5c4038af500a6 0x19143b6890101a2 0x15ea029c47718c6 0x8f43698787091e)) (q (w 0x1aa068c0c50006 0x2152023c003008e 0x206a035c86b03b2 0x30543b588ed01a2) (w 0x1b1c16c40d580a6 0xbbc01840d99156 0x201c4808af50802 0x14c60a876d008e))) (q (q (w 0xc601f836301aa 0x295437086f9016d 0x274c4be889502b6 0x2bdc58989f50466) (w 0x240443088550fe2 0x1dac38588ed0d9a 0x21ac2c086450eda 0x5600a886a80a7)) (q (w 0xc623d803100a6 0xc4029c47718c5 0x11d401f880702ce 0x40ed80788063) (w 0x1fc45f1823313a6 0x10ca000c2bd118a 0xc45df4079875a 0x312206ac03f016f)))) (q (q (q (w 0xcd401c84b7044e 0xccc322876b11da 0x124435883b10c2 0x29a06ec0d50062) (w 0x1dac3bb83030992 0x12448b86450eda 0x21ac40d88071076 0x35401880dd10c2)) (q (w 0x29cc0644031807e 0x1c2c3368a931222 0x4053c23311da 0x1db43b588ed0e16) (w 0x21ac40387f10c8e 0xc405b850110c2 0x133c1c34001807e 0x2c2018c48d0cda))) (q (q (w 0x15843e140b18baa 0x17a052c0a5105a 0x280a02fc003072e 0x1c403881b05de) (w 0x32657a809c816f 0x206ac4b70f3d 0x11d401f88550282 0x37e28d85f881bb)) (q (w 0x601f80dd0002 0x20600180810309 0x4ba06ec17f0005 0x8840158039081a) (w 0x18942e380770436 0x552070c56511aa 0xac40a240e388fa 0x2102073c00302d6))))) (q (q (q (q (w 0x3a6403884715f6 0xa628f80290359 0x201a06ec56d01b9 0x7cc00140eb8df6) (w 0xc158805681db 0x159c04f88d280af 0xb841c28327072e 0x17ac28f80ed141a)) (q (w 0x29cc57640ed8006 0x1fc4078c2331526 0x3b6076800081eb 0x92207cc5eb0591) (w 0x2c5c0b78921167a 0x17c05640ff8006 0xafc28f80290632 0xe0c1d140298006))) (q (q (w 0xa02cc5f900b2 0x2a5c1a1405f9592 0x20ec048801713ea 0x23b443582fb10aa) (w 0x1db4480876b0e16 0x5e071820f0c8a 0x147c014805900bd 0xa600080ed01c6)) (q (w 0x17e43f880a710d5 0x13431f40598a02 0x147c014804d8526 0xc00080ed01c6) (w 0xc033804a8053 0x21ac01880168097 0xa4025880711da 0x17e410786450ed6)))) (q (q (q (w 0x5e07680e30002 0x5c113848d00b1 0x83c322876b100e 0x1fda00bc0ed01c6) (w 0x1f944ab402981e2 0xa04001851f16e6 0x5c000824b041e 0xa00bc0ed01c6)) (q (w 0x428f8017009a 0xb7200bc0ed01c6 0x2f6431f82e1072e 0x5c00280030a3e) (w 0x1142002c00101da 0x11d449e83150806 0x5e28f85670446 0x1674170809f0709))) (q (q (w 0xc28f8bd903e6 0x12e3b7806a8063 0x14ac3f780f11009 0x1dac476870b0002) (w 0x16632284310c8a 0x38c00b85eb0061 0x12c442f40178002 0x2944066847500b2)) (q (w 0x27fc033831900da 0x160407180170b72 0x403f8613000a 0x12c32240178006) (w 0x5340b68b2a8063 0x147c2cd859d0366 0x1a640cb8759176e 0x17ac00282af0062)))))))) (q (q (q (q (q (q (q (w 0x407c8a5100fe 0x1fb202cc00301c6 0x14ac423880301e2 0x14ac07a405f8002) (w 0x1dac38588ed0c26 0x1604403886b0c8a 0x38c07c8a5100b2 0x9aa02cc00100fe)) (q (w 0x4444ba83350c4e 0x1cc452880310d32 0x1fc002851f01c6 0x16e418c89ff0002) (w 0x2ba018c00300b2 0xc9c049803900ca 0x159c568893d058a 0x16ec4ff85eb0a3e))) (q (q (w 0x1c2c02f40658006 0x17e3b584b711da 0xc40328a510c8a 0x1604071801700b2) (w 0x403f8613000a 0x201c57d8028802f 0x1604000852b10d6 0x1dac38588ed000a)) (q (w 0x524071820f0c8a 0x1fc2014c0170002 0xb8411483bb005a 0x1c2c014863f17b2) (w 0x83c28f86450ed6 0x40a480e3002e 0x428f804d0006 0x5e00180e3002e)))) (q (q (q (w 0xa623a83630009 0x1604398805f0c8d 0x40078613000a 0x79c2f4402d8052) (w 0x19ac336835b083a 0x14ac15e809d0cb2 0x23b430985810002 0x3243bb86b70ed6)) (q (w 0x1db44808029100e 0x38c0168a510c8a 0x211a016c005002e 0x14014802d096e) (w 0x11d40744029801e 0x19140028363096e 0x1601480e3041e 0x38c10781810501))) (q (q (w 0x140008029002e 0x1dac38580ea800b 0xec5cc814f0c8e 0x38c00d8001057e) (w 0x5cc3d240178006 0x4dc02a882b0f82 0x8f41578215019a 0x3c43fa40298006)) (q (w 0x17842f18072805b 0x1fc45f180a713ea 0x34c000852b005a 0x19143b5870b11da) (w 0x21ac016c2f7000a 0x5c52888070052 0x38c32d82e708f6 0x27e43098005000e))))) (q (q (q (q (w 0x5c23a8166802f 0x4341cf82ea802f 0x2efc08980ef0036 0x38c0178a0305ce) (w 0xafc00b8005000e 0xc11180010ace 0x23543dd80fc8053 0x1a640cb850f021a)) (q (w 0xb432d402f8782 0x1c322876d1202 0x184c5df802f000a 0xa4528880710d6) (w 0x146c00080e3002e 0x1405b4017802e 0x28a00bc0170053 0x10a016c05b0602))) (q (q (w 0x5c00280e3041e 0x413a8362800b 0x601480050bf2 0xfa002c02312c9) (w 0x3ec53540018002 0x2dcc0f183850036 0x5e00182b102d6 0x12014c5ef00f1)) (q (w 0x2fec26282f713ea 0x1c263865b0132 0x4a41e88752800b 0x10cc03b840707c2) (w 0xc01482230c5e 0xa421583e68053 0x11cc04680390892 0x15cc1998477022a)))) (q (q (q (w 0x2ca004c4850012 0x14d2004c00908ee 0x894014cbb1000a 0x2cf435d82110252) (w 0x53c23983a5076e 0x123458b80870186 0xc11e8333022a 0x24041ab80cb05f6)) (q (w 0x23b43b9874d0eda 0x2463186430ed6 0x190c3b7806b100e 0xa2004c00918c6) (w 0x24043a688ed0b46 0x10bc3b687730ed6 0x11cc32183a51602 0x53c098812d014a))) (q (q (w 0x123411b8485022a 0x11c0fc8b17010e 0xa60018009100e 0xbe3df82ad0f45) (w 0x12341d483870009 0x1dac48088ed01a2 0xa401781b10eda 0xa600488070002)) (q (w 0xbe5b0804b0c85 0xa2018c6811071 0x892004c009005e 0xa6001821d14c2) (w 0x18f40e881f50111 0x9c0018acb072e 0x23b400a8029141a 0x11ec161810b0ed6)))))) (q (q (q (q (q (w 0x5600180090002 0x36a014c3a9070d 0xbe1f383971602 0x11cc18c809b181d) (w 0xa41f383bf051e 0x133c01780030016 0x121463186430dea 0x54403800510d6)) (q (w 0x1dac476876d1202 0x21542428c630c86 0x5614c87f08017 0x12dc23d803110d5) (w 0x208c242800b18c6 0x2892005c0090002 0x240008a2108f6 0x1fba004c8550016))) (q (q (w 0x1f02005c7bf052e 0x2eea014c7a5055a 0x190c3b588ed044e 0x11d428d848d0092) (w 0x310a017c86b0012 0xd5433581fd06da 0x1dac476850f021a 0x3cc63186990c86)) (q (w 0x42c00180090036 0x41e0848108fa 0x35200dc02f0012 0x6c2408475002a) (w 0x560048001005e 0x5401784811441 0x2601f80090002 0x11cc07b8b0106f1)))) (q (q (q (w 0x7e4043811506a2 0x4840018009090a 0x1e8a00ac0090002 0x11ec40d82ab0962) (w 0x2efc00a80090002 0x12040904015807e 0x560008009002a 0x2400a88c70001)) (q (w 0x2ea42678b6a8013 0xcd458b808714a2 0xa4001804f0102 0x21ac0008009009e) (w 0x5c22d8150802b 0x5e00180e716e6 0x2764043890301fd 0x5c0e681f908b6))) (q (q (w 0xc00a80090002 0xea403b80c0802b 0x18bc5a48b3d0d76 0xc9c49b86db0c7a) (w 0xef449e827907a6 0xc2b380350bea 0x6e2b88002802f 0xeec23980b307a9)) (q (w 0x151c205401b8036 0xa1c00d88d5064e 0x12142b380170002 0x64200dc0030446) (w 0xfa017c00302ca 0x4143802f0036 0x2d2446a87808037 0x492018c0850106))))) (q (q (q (q (w 0x18f45658ad10776 0xc411180170036 0x159c0008287005e 0x24240847b0006) (w 0x5e00080151046 0x6e022829700e9 0xc6000847b1441 0x141f383970b89)) (q (w 0x10c448088ed099e 0x190c3b6876b0dea 0x8d44038a510062 0x1214004828702ea) (w 0x5c005801b1442 0x12040018001002a 0x5400080171442 0x160008015118e))) (q (q (w 0x264308c4f0cd5 0x14005c48500b9 0x27d41a18864802b 0x104423b883b007e) (w 0x1dac4768901091a 0x87c321876d100e 0x5e002886b10aa 0x1dac47680c705f5)) (q (w 0x2694321876f03b2 0x5c002886b10aa 0x400a8823002a 0x19ac33f803e802b) (w 0x25c17385490b9e 0x15c06e856d0766 0x11ba00bc48d02d6 0x19ac2e780318f76)))) (q (q (q (w 0x83c321876b11da 0x21ac11e8b7f002e 0x560018015000a 0x44118509007d) (w 0x2bec4324015802a 0x5c1138c1a802f 0x87c321876b11da 0x201c246803f10d6)) (q (w 0x190a00bc015000a 0x2c41140358efe 0x2e00b80050002 0x143a00bc4810029) (w 0xd9c1b285491806 0x3742b683b3088e 0xccc246816b00ae 0x2dfc01380308077))) (q (q (w 0x1dac4768003047a 0x1400a803b0486 0x5c411400b8016 0xa2005c0010016) (w 0x56005800108f6 0x26002800910d5 0x240ba87bb0a85 0x4143866b0b9e)) (q (w 0x23b4005829310d6 0x1424282430ed6 0x2efc00d40178006 0x540058001002e) (w 0x120400580010052 0x2e00580010052 0x190c3b588ed0011 0x231c0f18005043e))))))) (q (q (q (q (q (q (w 0x2c09080010016 0x4005851d0002 0x208a004c337000b 0x26004800108f6) (w 0xfc00480df0009 0x2e01e85f88013 0x240908481000a 0x8fc03440018002)) (q (w 0x282002c0030616 0x1422004c0030286 0xa3c12c40158902 0x8fc00883e90156) (w 0x5401f40178006 0x6e1588002802b 0xa014c2bf0005 0xc2c00140318286))) (q (q (w 0x10e18780028077 0xa022c23f0005 0x9bc001404784d2 0x12e05f813e8093) (w 0xa026c06d0005 0xc44001404f8e7e 0x15e5b9800280ab 0xa02ccb9f0005)) (q (w 0x2fc184405d834e 0x19605a800280bf 0xa033c21d0005 0x2f6400140698b32) (w 0x186030800280db 0xa039c5970005 0x2fc4001407580f6 0x1e60b0800280ef)))) (q (q (q (w 0xa03dc1f70005 0x49c001407f82ba 0xe50780028103 0x18fa041c5270575) (w 0x20c1a94085808a 0x25c05e81a90086 0x21e2fc80450b4a 0x4402a8729006d)) (q (w 0x3042044c0450026 0x154033802b009a 0x5c02e80130022 0x21940008015008a) (w 0xe640124013800e 0x184033807500f6 0x174022803b0052 0x1dc16f40258002))) (q (q (w 0x26b41ba852500fe 0x26022801b0012 0x4c322806310d5 0x48401280068027) (w 0x4e43280150026 0x1ba012c06500e9 0x1dc0128475001e 0x11431f85250a4e)) (q (w 0x3c432402b8002 0x72007c0070026 0x4004802b1046 0x3c4308007002a) (w 0xf9c1d48c36801f 0x4022806707ba 0x7623a803c8027 0x184012807b0026))))) (q (q (q (q (w 0x4e000803b0052 0x231415e8af718c9 0x196c430886b1036 0x240447684bb097a) (w 0x2245e9876d0ed6 0x3c00a80010012 0x2ee405440098026 0x190c3b685fb10c6)) (q (w 0x2ec4007833d022a 0x31242fd40258002 0x2f4c3b588ed10c2 0x960098015004a) (w 0x218c5dc8121003d 0x7e5d8801510d6 0x3c0098009004a 0x21843e4886a8013))) (q (q (w 0x23a004c00910ca 0xd14004400f8962 0x1dac47680c48013 0x2009c01517a6) (w 0x20ec25b80258116 0x2ee43a0402b8012 0x6f4430886b10c6 0x2404364865b00be)) (q (w 0x19143b684cb0992 0xf6003800105a2 0xf400a832b1045 0x4004883b0056) (w 0x5c5df402b86ae 0x146a00bc0010012 0x5e00b803d8012 0x1360008087177d)))) (q (q (q (w 0xf04041807900a1 0x130401b8855035e 0x114026803505ce 0x5c004883b0002) (w 0x2441d84b70056 0xf8c0188048802f 0xf9c1f283e101ae 0xb9c41d84b7022a)) (q (w 0xcfc19e8039006a 0x2400a80010036 0x4a004c017000e 0x2600480170056) (w 0x26004803d0bf1 0x4e00083630111 0x6a4034401788ea 0x4400980bd0086))) (q (q (w 0x4600b851b0002 0x21ba009c4c501b1 0x24740098af70e12 0x21ac08389f505e6) (w 0x206c00a87a510aa 0x1d0c35b84750027 0x1dac3ba877711da 0x14200bc1cd182a)) (q (w 0x20c1a98037116e 0x2f41e080430352 0x1adc01281cd0026 0x1dd43bb88ed0e86) (w 0x2402286430ed6 0x4e00a80110002 0x54c067804b0305 0x219462781590162)))))) (q (q (q (q (q (w 0x1abc37487270f82 0xaf44628af70d8e 0x24043f887a510c2 0x23b43b9874d0ebe) (w 0x288460a876d0ed6 0x2400a80010656 0x5c43580110026 0x146c0088009002a)) (q (w 0x1d3401940118026 0xcac51086490ee6 0x40088009002a 0x2ee405c89ee8027) (w 0x1c430886b10c6 0x1db43b588ed1762 0x5400981cd0c92 0x7a004c0110012))) (q (q (w 0x2400880070026 0x2400e85f88013 0x2600485f90a36 0x32008c00100e6) (w 0xc036852107c6 0x1ac001c045010a 0x4321876f08ee 0x12006c4750012)) (q (w 0x34000883b096e 0x15141dc8920800b 0xf8c46a85210f02 0x17c0db80590176) (w 0x20ec01784b70992 0xd5c16885670052 0xd406980010076 0x2efa009c009000e)))) (q (q (q (w 0x61c4154017801a 0x71c07087a50f82 0x20ec264805f0386 0x41688017040a) (w 0x34c3b986b506ae 0x2400380350c86 0x3400280130032 0x16006851b002a)) (q (w 0xa009c0730001 0x24001c00108ee 0x2064016885e802f 0x23b425884bd10b2) (w 0x1432180350ed6 0x11d400b8011000e 0x23541628216802f 0xf0402082050d36))) (q (q (w 0x660008bbf0ace 0x2efa00dc009002e 0x394011401d802e 0xf1c2338095048e) (w 0x1e943e088631056 0x1cac309847d10d6 0x1b743b588ed0ee6 0x2594458872f0eea)) (q (w 0x1400d881b0602 0x140441d84c901a6 0x5c3218035003a 0x6e0088007002a) (w 0x211c41f805b12c9 0x12ec04e84b70602 0x1dac47680d30036 0x1c00b8643006a))))) (q (q (q (q (w 0x11ba002c0050022 0xcfc01c83bd004e 0x23b40008057067a 0x4600486430ed6) (w 0x3441d84b70115 0x18ec30b40178002 0x17c0e1886b10ca 0x1c1d080d30992)) (q (w 0xb441ab883b002e 0x1dcc3af89010002 0x1400686430eda 0x404382fa800f) (w 0xe141f14017802a 0x5a40d780790e52 0xd417380370c02 0x540228021002e))) (q (q (w 0x146c004851f0002 0x440038005001a 0x1dac4768005097e 0x25fc46840078c86) (w 0xf9434d83e30a46 0xf0402082050526 0x1c0008bbf08fa 0x146c004800d000a)) (q (w 0x11d40058005801a 0xfc00285f90a36 0xfc5df8053000b 0x1e0028c6308fa) (w 0x1a001c00f0006 0x35c04040098026 0x54022804f008e 0x62000c0010076)))) (q (w 0xc28d80070006 0x1423b820e800f 0xa4000400b800e 0x2403e800b0012) (w 0x2c28d4001800e 0x30ba000c0010bf2 0x40028a510006 0x71007e)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1.H3 := by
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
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
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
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
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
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
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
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
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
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
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1191 := (m.upC 23 1 [22, 21, 31] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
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
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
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
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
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
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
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
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2776 := (m.lowC 53 0 [52, 55, 49, 37, 21] (by decide))
  have Z2778 := (m.lowC 53 0 [52, 49, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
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
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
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
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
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
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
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
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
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
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4116 := (m.pairC 41 0 49 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4147 := (m.pairC 49 0 50 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h46 h50 h58 h59 h61 h64 h95 h105 h107 h108 h114 h122 h123 h125
  have u46 := posOk (f:=f) (i:=46) ((cell (p:=z) (x:=45) (s:=0) (by decide) (by decide)).mpr h46)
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
  have u110 := (R u46 Z2329 46)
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
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4078,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1168,(R u46 (R u6 Z1925 6) 46),Z2845⟩,⟨⟨Z503,Z4166,Z503,Z503⟩,(R u95 Z1360 95),(R u108 (R u107 Z2256 107) 108),Z3297⟩,⟨Z749,Z1496,Z2435,Z3546⟩,⟨Z973,(R u65 Z1670 65),Z2700,Z3875⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4098,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1204,(R u71 Z1991 71),Z2891⟩,⟨(R u108 Z569 108),Z1389,Z2289,Z3316⟩,⟨(R u1 Z804 1),Z1523,(R u121 Z2528 121),Z3619⟩,⟨(R Z1025 u5 5),(R (R Z1744 u66 66) u114 114),(R Z2751 u125 125),Z4023⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4119,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u121 Z1251 121),(R Z2034 u8 8),Z3052⟩,⟨(R Z630 u69 69),Z1413,(R u46 Z2341 46),Z3375⟩,⟨Z872,(R u95 Z1573 95),Z2639,Z3758⟩,⟨(R u6 Z1069 6),Z1799,Z2793,(R (R Z4041 u50 50) u114 114)⟩⟩,⟨⟨⟨(R Z443 u2 2),(R (R Z4147 u50 50) u114 114),(R Z443 u2 2),(R Z443 u2 2)⟩,Z1307,(R Z2086 u43 43),(R (R (R Z3207 u110 110) u122 122) u125 125)⟩,⟨Z686,(R u95 Z1466 95),(R u107 Z2409 107),Z3443⟩,⟨Z925,(R Z1613 u64 64),Z2667,Z3830⟩,⟨Z1110,(R Z1874 u5 5),Z2820,Z4058⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4084,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1178,(R u70 Z1944 70),Z2850⟩,⟨(R u107 Z513 107),Z1376,(R u108 Z2260 108),Z3301⟩,⟨(R Z763 u8 8),Z1502,(R u108 Z2467 108),Z3566⟩,⟨Z986,(R u65 Z1682 65),(R Z2721 u61 61),Z3882⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4105,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1216,(R u71 Z1999 71),Z2903⟩,⟨Z596,Z1393,(R (R (R Z2327 u105 105) u110 110) u125 125),Z3320⟩,⟨(R u65 Z826 65),Z1531,(R Z2537 u114 114),Z3652⟩,⟨Z1039,(R (R Z1768 u3 3) u43 43),Z2757,Z4027⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4132,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1258 121),Z2043,(R (R (R Z3076 u44 44) u58 58) u59 59)⟩,⟨(R u6 Z638 6),Z1419,(R u46 Z2346 46),Z3384⟩,⟨(R (R Z894 u66 66) u114 114),(R u95 Z1579 95),(R Z2645 u123 123),Z3784⟩,⟨(R u6 Z1076 6),(R Z1824 u44 44),(R Z2802 u114 114),Z4045⟩⟩,⟨⟨⟨Z459,(R (R Z4151 u50 50) u114 114),Z459,Z459⟩,(R Z1318 u122 122),(R (R Z2141 u44 44) u58 58),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z697 7),Z1482,(R u107 Z2413 107),Z3488⟩,⟨Z931,(R u95 Z1618 95),Z2681,Z3854⟩,⟨(R u7 Z1126 7),Z1889,Z2829,Z4063⟩⟩⟩,⟨⟨⟨⟨Z161,Z4088,Z161,Z161⟩,(R Z1187 u8 8),Z1958,Z2858⟩,⟨Z527,Z1380,(R u108 Z2266 108),Z3305⟩,⟨Z781,Z1513,Z2488,Z3589⟩,⟨Z999,Z1695,Z2732,Z3886⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4109,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u57 Z1226 57),(R u71 Z2004 71),Z2909⟩,⟨Z610,Z1403,(R u46 Z2332 46),Z3331⟩,⟨(R u65 Z834 65),(R u95 Z1564 95),(R Z2615 u59 59),Z3699⟩,⟨Z1048,(R u107 Z1777 107),Z2768,Z4031⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4137,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1286,(R Z2059 u72 72),(R u108 Z3097 108)⟩,⟨(R u46 (R u6 Z651 6) 46),Z1428,Z2384,Z3390⟩,⟨Z900,(R u95 Z1584 95),Z2653,Z3803⟩,⟨(R u70 Z1093 70),(R u108 Z1833 108),Z2807,Z4049⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4155,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1322,(R u108 (R u107 Z2203 107) 108),(R u95 Z3246 95)⟩,⟨(R u71 Z717 71),Z1486,Z2418,Z3500⟩,⟨Z942,(R u95 Z1623 95),Z2691,Z3861⟩,⟨(R u71 Z1146 71),(R Z1901 u69 69),Z2836,(R (R Z4070 u50 50) u114 114)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z4094,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1196,(R u7 Z1973 7),(R Z2884 u64 64)⟩,⟨(R Z553 u44 44),Z1385,Z2276,Z3310⟩,⟨Z792,Z1518,(R u57 Z2505 57),Z3613⟩,⟨Z1003,Z1724,Z2745,Z4018⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4115,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u57 Z1234 57),Z2019,(R u57 Z2928 57)⟩,⟨Z619,Z1407,(R u46 Z2336 46),Z3341⟩,⟨Z847,(R u95 Z1569 95),Z2623,Z3753⟩,⟨(R u6 Z1060 6),Z1784,Z2782,Z4036⟩⟩,⟨⟨⟨Z431,Z4142,Z431,Z431⟩,(R Z1294 u58 58),(R u57 Z2072 57),(R u46 Z3178 46)⟩,⟨(R u70 Z667 70),(R (R Z1452 u31 31) u61 61),Z2392,Z3425⟩,⟨Z907,Z1601,Z2657,Z3824⟩,⟨(R u70 Z1100 70),Z1848,Z2813,Z4054⟩⟩,⟨⟨⟨Z477,Z4160,Z477,Z477⟩,(R (R Z1347 u31 31) u59 59),(R u108 (R u107 Z2252 107) 108),Z3292⟩,⟨(R u71 Z727 71),Z1491,Z2422,Z3519⟩,⟨Z951,Z1633,(R Z2695 u114 114),Z3866⟩,⟨(R u95 (R u71 Z1153 71) 95),(R u46 (R u6 Z1920 6) 46),Z2840,Z4074⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4079,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1170,(R u70 Z1935 70),Z2846⟩,⟨⟨(R u107 Z504 107),Z4167,(R u107 Z504 107),(R u107 Z504 107)⟩,(R u95 Z1365 95),(R u108 (R u107 Z2257 107) 108),Z3298⟩,⟨Z751,Z1497,(R u46 Z2439 46),Z3550⟩,⟨Z975,(R u65 Z1673 65),Z2704,Z3876⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4099,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1207,(R u71 Z1993 71),Z2896⟩,⟨Z574,Z1390,(R (R (R Z2323 u105 105) u110 110) u125 125),Z3317⟩,⟨(R u1 Z811 1),Z1525,(R u121 Z2529 121),Z3641⟩,⟨(R Z1027 u5 5),(R (R Z1745 u66 66) u114 114),(R Z2752 u125 125),Z4024⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4120,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u121 Z1252 121),(R Z2035 u8 8),(R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R Z632 u69 69),Z1414,(R u46 Z2342 46),Z3376⟩,⟨Z873,(R u95 Z1575 95),(R Z2641 u123 123),Z3762⟩,⟨(R u6 Z1071 6),Z1800,Z2794,Z4042⟩⟩,⟨⟨⟨Z450,(R (R Z4148 u50 50) u114 114),Z450,Z450⟩,Z1309,Z2117,(R (R Z3208 u110 110) u125 125)⟩,⟨(R u7 Z688 7),(R u95 Z1468 95),Z2410,Z3445⟩,⟨Z926,(R u95 Z1615 95),Z2678,Z3833⟩,⟨(R u7 Z1113 7),Z1880,Z2821,Z4059⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4085,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1181,(R u70 Z1947 70),Z2855⟩,⟨(R u107 Z516 107),Z1377,(R u108 Z2262 108),Z3302⟩,⟨Z768,Z1508,(R u108 Z2478 108),Z3572⟩,⟨Z989,(R u65 Z1685 65),(R Z2722 u61 61),Z3883⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R Z4106 u50 50) u114 114),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u57 Z1220 57),(R u71 Z2000 71),Z2906⟩,⟨Z599,Z1394,(R (R Z2328 u105 105) u125 125),Z3321⟩,⟨(R u65 Z828 65),(R u95 Z1561 95),Z2594,Z3656⟩,⟨Z1041,(R (R Z1772 u3 3) u43 43),Z2761,Z4028⟩⟩,⟨⟨⟨(R u65 Z402 65),(R (R Z4133 u50 50) u114 114),(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1260 121),Z2045,(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨(R u6 Z641 6),Z1423,(R u46 Z2348 46),Z3385⟩,⟨(R (R Z896 u66 66) u114 114),(R u95 Z1581 95),(R Z2646 u123 123),Z3787⟩,⟨(R u6 Z1077 6),(R Z1825 u44 44),(R Z2804 u114 114),Z4046⟩⟩,⟨⟨⟨Z463,(R (R Z4152 u50 50) u114 114),Z463,Z463⟩,(R Z1319 u122 122),(R u108 Z2158 108),(R (R (R (R Z3233 u31 31) u59 59) u61 61) u64 64)⟩,⟨(R u7 Z701 7),Z1483,(R u107 Z2414 107),Z3491⟩,⟨Z933,(R u95 Z1620 95),Z2682,Z3858⟩,⟨(R u7 Z1129 7),Z1890,Z2833,Z4064⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z4090,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R Z1189 u8 8),(R u7 Z1965 7),Z2859⟩,⟨(R Z550 u44 44),Z1381,(R u108 Z2267 108),Z3306⟩,⟨Z784,Z1514,(R u57 Z2499 57),Z3591⟩,⟨Z1000,Z1704,Z2733,Z4015⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4110,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1229 57),Z2005,Z2910⟩,⟨Z612,Z1404,(R u46 Z2333 46),Z3333⟩,⟨(R u65 Z837 65),(R u95 Z1565 95),(R Z2616 u59 59),Z3708⟩,⟨(R Z1051 u69 69),Z1778,(R Z2776 u50 50),Z4032⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4139,(R Z417 u105 105),(R Z417 u105 105)⟩,(R Z1291 u58 58),(R Z2060 u72 72),(R u108 Z3098 108)⟩,⟨(R u46 (R u6 Z653 6) 46),(R Z1449 u31 31),Z2385,Z3413⟩,⟨Z902,(R u95 Z1585 95),Z2654,Z3816⟩,⟨(R u70 Z1095 70),(R u108 Z1834 108),Z2808,Z4050⟩⟩,⟨⟨⟨(R Z472 u66 66),Z4156,(R Z472 u66 66),(R Z472 u66 66)⟩,(R (R Z1344 u31 31) u59 59),(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u95 Z3247 95)⟩,⟨(R u95 (R u71 Z720 71) 95),Z1487,(R u107 Z2419 107),Z3501⟩,⟨(R Z945 u67 67),Z1626,Z2692,Z3862⟩,⟨(R u71 Z1148 71),(R Z1902 u69 69),Z2837,Z4071⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R (R Z4095 u50 50) u114 114),(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1198,(R u7 Z1976 7),(R Z2885 u64 64)⟩,⟨(R u108 Z557 108),Z1386,(R u46 Z2278 46),Z3311⟩,⟨(R u1 Z795 1),Z1519,(R u57 Z2506 57),Z3614⟩,⟨Z1004,Z1730,(R Z2747 u125 125),Z4019⟩⟩,⟨⟨⟨Z368,(R (R Z4116 u50 50) u114 114),Z368,Z368⟩,(R u57 Z1235 57),Z2022,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨Z622,Z1409,(R u46 Z2337 46),Z3353⟩,⟨Z856,(R u95 Z1570 95),Z2624,Z3754⟩,⟨(R u6 Z1063 6),(R u107 Z1786 107),Z2783,Z4037⟩⟩,⟨⟨⟨Z433,Z4143,Z433,Z433⟩,(R Z1295 u58 58),(R u57 Z2074 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u70 Z673 70),(R Z1453 u61 61),Z2396,Z3434⟩,⟨Z913,(R (R Z1609 u31 31) u64 64),Z2664,Z3826⟩,⟨(R u70 Z1102 70),Z1852,Z2814,Z4055⟩⟩,⟨⟨⟨Z480,Z4162,Z480,Z480⟩,(R (R Z1348 u31 31) u59 59),(R u108 (R u107 Z2253 107) 108),Z3293⟩,⟨(R u95 (R u71 Z729 71) 95),Z1492,Z2424,Z3522⟩,⟨Z957,Z1639,(R Z2696 u114 114),Z3868⟩,⟨(R u71 Z1155 71),(R u6 Z1921 6),Z2841,Z4075⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4082,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1172,(R u70 Z1938 70),Z2847⟩,⟨(R u107 Z507 107),(R Z1372 u123 123),(R u108 (R u107 Z2258 107) 108),Z3299⟩,⟨Z755,Z1499,(R (R Z2460 u44 44) u64 64),Z3563⟩,⟨Z976,(R u65 Z1676 65),Z2707,Z3880⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4100,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1210 u72 72),(R u71 Z1994 71),Z2897⟩,⟨Z580,Z1391,(R (R (R Z2325 u105 105) u110 110) u125 125),Z3318⟩,⟨(R u65 Z821 65),Z1526,(R u121 Z2531 121),Z3645⟩,⟨Z1034,Z1746,Z2753,(R (R Z4025 u50 50) u114 114)⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4121,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u121 Z1255 121),Z2038,(R (R (R Z3074 u58 58) u59 59) u64 64)⟩,⟨Z633,Z1415,(R u46 Z2343 46),Z3378⟩,⟨Z876,(R u95 Z1576 95),(R Z2642 u123 123),Z3763⟩,⟨(R u6 Z1073 6),(R Z1820 u44 44),(R Z2800 u114 114),Z4043⟩⟩,⟨⟨⟨Z453,(R (R Z4149 u50 50) u114 114),Z453,Z453⟩,Z1312,(R u46 Z2124 46),(R (R (R Z3209 u110 110) u122 122) u125 125)⟩,⟨(R u7 Z691 7),(R Z1479 u125 125),Z2411,Z3446⟩,⟨Z928,(R u95 Z1616 95),Z2679,Z3835⟩,⟨(R u7 Z1116 7),Z1883,Z2823,Z4060⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4086,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1184 u8 8),(R u70 Z1950 70),Z2856⟩,⟨(R u107 Z519 107),Z1378,(R u108 Z2263 108),Z3303⟩,⟨Z775,Z1511,(R u108 Z2480 108),Z3574⟩,⟨Z990,(R Z1687 u105 105),(R Z2724 u61 61),Z3884⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4107,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u57 Z1223 57),(R u71 Z2002 71),Z2907⟩,⟨(R Z602 u5 5),Z1395,(R u46 Z2330 46),Z3327⟩,⟨(R u65 Z830 65),(R u95 Z1562 95),Z2595,Z3661⟩,⟨Z1043,(R u107 Z1774 107),Z2762,Z4029⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4134,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1261 121),Z2051,(R u108 Z3095 108)⟩,⟨(R u46 (R u6 Z642 6) 46),Z1424,(R u46 Z2351 46),Z3386⟩,⟨(R (R Z897 u66 66) u114 114),(R u95 Z1582 95),Z2647,Z3789⟩,⟨(R u70 Z1089 70),Z1828,(R Z2805 u114 114),Z4047⟩⟩,⟨⟨⟨Z466,Z4153,Z466,Z466⟩,(R Z1320 u122 122),(R (R (R Z2168 u105 105) u110 110) u122 122),(R (R (R (R Z3234 u31 31) u59 59) u61 61) u64 64)⟩,⟨(R u7 Z704 7),Z1484,(R u107 Z2415 107),Z3495⟩,⟨Z937,(R u95 Z1621 95),Z2683,Z3859⟩,⟨(R u71 Z1142 71),Z1892,Z2834,Z4066⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z4091,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1191,(R u7 Z1967 7),(R Z2880 u64 64)⟩,⟨(R Z551 u44 44),Z1382,(R u108 Z2268 108),Z3308⟩,⟨(R Z789 u72 72),Z1516,(R u57 Z2502 57),Z3593⟩,⟨Z1001,(R (R Z1716 u2 2) u50 50),Z2736,Z4016⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4111,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1231 57),Z2016,Z2911⟩,⟨Z613,Z1405,(R u46 Z2334 46),Z3335⟩,⟨Z840,(R u95 Z1566 95),(R Z2618 u59 59),Z3742⟩,⟨(R Z1053 u69 69),(R u107 Z1780 107),(R Z2778 u50 50),Z4033⟩⟩,⟨⟨⟨Z421,(R (R Z4140 u50 50) u114 114),Z421,Z421⟩,(R Z1292 u58 58),(R Z2061 u72 72),(R (R Z3100 u122 122) u123 123)⟩,⟨(R u70 Z661 70),(R (R Z1450 u31 31) u61 61),Z2386,Z3415⟩,⟨Z903,(R u95 Z1586 95),Z2655,Z3817⟩,⟨(R u70 Z1097 70),Z1837,Z2811,Z4051⟩⟩,⟨⟨⟨(R Z473 u66 66),Z4158,(R Z473 u66 66),(R Z473 u66 66)⟩,(R (R Z1345 u31 31) u59 59),(R u108 (R u107 Z2250 107) 108),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u71 Z723 71),Z1488,(R u107 Z2420 107),Z3512⟩,⟨(R Z947 u67 67),Z1628,Z2693,Z3863⟩,⟨(R u95 (R u71 Z1150 71) 95),Z1905,Z2838,Z4072⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4096,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1200,(R u7 Z1978 7),Z2887⟩,⟨(R u108 Z562 108),Z1387,(R u46 Z2280 46),Z3313⟩,⟨(R u1 Z798 1),Z1520,(R Z2511 u50 50),Z3615⟩,⟨Z1013,(R (R Z1742 u66 66) u114 114),(R Z2748 u125 125),Z4020⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4117,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1246 121),Z2025,(R u121 Z2943 121)⟩,⟨Z625,Z1410,(R u46 Z2339 46),Z3372⟩,⟨(R (R Z868 u2 2) u50 50),(R u95 Z1571 95),Z2627,Z3756⟩,⟨(R u6 Z1065 6),(R u107 Z1789 107),Z2787,Z4039⟩⟩,⟨⟨⟨Z437,Z4144,Z437,Z437⟩,Z1298,(R u57 Z2081 57),(R (R (R Z3205 u110 110) u122 122) u125 125)⟩,⟨(R u70 Z676 70),(R (R Z1454 u31 31) u61 61),Z2398,Z3437⟩,⟨Z916,(R (R Z1610 u31 31) u64 64),Z2665,Z3828⟩,⟨(R u70 Z1103 70),Z1860,Z2815,(R (R Z4056 u50 50) u114 114)⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),Z4163,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,(R u95 Z1354 95),(R u108 (R u107 Z2254 107) 108),Z3294⟩,⟨(R u95 (R u71 Z732 71) 95),Z1493,(R u107 Z2425 107),Z3524⟩,⟨Z964,(R u1 Z1644 1),(R Z2697 u114 114),Z3873⟩,⟨(R u95 (R u71 Z1156 71) 95),(R u46 (R u6 Z1923 6) 46),Z2843,Z4076⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),(R (R Z4083 u50 50) u114 114),(R u65 Z31 65),(R u65 Z31 65)⟩,Z1174,(R u70 Z1941 70),Z2849⟩,⟨(R u107 Z510 107),Z1375,(R u108 (R u107 Z2259 107) 108),Z3300⟩,⟨Z758,Z1500,(R u108 Z2466 108),Z3564⟩,⟨Z977,(R u65 Z1679 65),Z2713,Z3881⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4104,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1213 u72 72),(R u71 Z1997 71),Z2898⟩,⟨Z590,Z1392,(R (R Z2326 u110 110) u125 125),Z3319⟩,⟨(R u65 Z824 65),Z1528,(R u121 Z2532 121),Z3651⟩,⟨Z1037,Z1752,Z2755,Z4026⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4122,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1257 121),Z2042,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u6 Z635 6),Z1416,(R u46 Z2345 46),Z3382⟩,⟨Z882,(R u95 Z1578 95),(R Z2644 u123 123),Z3773⟩,⟨(R u6 Z1074 6),(R Z1823 u44 44),(R Z2801 u114 114),Z4044⟩⟩,⟨⟨⟨Z457,(R (R Z4150 u50 50) u114 114),Z457,Z457⟩,(R Z1317 u122 122),(R u46 Z2135 46),Z3211⟩,⟨(R u7 Z695 7),Z1481,Z2412,Z3472⟩,⟨Z929,(R u95 Z1617 95),Z2680,Z3837⟩,⟨(R u7 Z1120 7),Z1886,Z2824,Z4061⟩⟩⟩,⟨⟨⟨⟨Z141,Z4087,Z141,Z141⟩,(R Z1186 u8 8),(R Z1952 u110 110),Z2857⟩,⟨(R Z521 u67 67),Z1379,(R u108 Z2265 108),Z3304⟩,⟨Z777,Z1512,(R Z2485 u110 110),Z3575⟩,⟨Z998,Z1693,Z2729,Z3885⟩⟩,⟨⟨⟨(R u7 Z296 7),Z4108,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u57 Z1225 57),(R u71 Z2003 71),Z2908⟩,⟨Z607,Z1402,(R u46 Z2331 46),Z3328⟩,⟨(R u65 Z832 65),(R u95 Z1563 95),Z2607,Z3690⟩,⟨Z1045,Z1775,Z2767,Z4030⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4136,(R u65 Z408 65),(R u65 Z408 65)⟩,Z1269,Z2054,Z3096⟩,⟨(R u46 (R u6 Z648 6) 46),Z1426,Z2382,Z3388⟩,⟨Z898,(R u95 Z1583 95),Z2652,Z3801⟩,⟨(R u70 Z1091 70),Z1832,Z2806,Z4048⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4154,(R Z468 u66 66),(R Z468 u66 66)⟩,(R Z1321 u122 122),(R u108 (R u107 Z2201 107) 108),Z3245⟩,⟨(R u71 Z714 71),Z1485,Z2416,Z3498⟩,⟨Z939,(R u95 Z1622 95),Z2690,Z3860⟩,⟨(R u95 (R u71 Z1144 71) 95),Z1895,Z2835,Z4069⟩⟩⟩,⟨⟨⟨⟨Z187,Z4093,Z187,Z187⟩,Z1194,(R u7 Z1968 7),(R Z2881 u64 64)⟩,⟨(R Z552 u44 44),Z1384,(R u108 Z2275 108),Z3309⟩,⟨(R Z790 u72 72),Z1517,(R u57 Z2503 57),Z3602⟩,⟨Z1002,Z1721,Z2738,Z4017⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4114,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1232 57),Z2017,(R u57 Z2927 57)⟩,⟨Z616,Z1406,(R u46 Z2335 46),Z3339⟩,⟨Z845,(R u95 Z1567 95),(R Z2619 u59 59),Z3746⟩,⟨Z1057,(R u107 Z1783 107),Z2781,Z4035⟩⟩,⟨⟨⟨Z424,Z4141,Z424,Z424⟩,(R Z1293 u58 58),(R u57 Z2070 57),Z3158⟩,⟨(R u70 Z664 70),(R (R Z1451 u31 31) u61 61),Z2390,Z3417⟩,⟨Z905,Z1587,Z2656,Z3823⟩,⟨(R u70 Z1099 70),(R u108 Z1839 108),Z2812,Z4052⟩⟩,⟨⟨⟨Z474,Z4159,Z474,Z474⟩,(R Z1346 u59 59),(R u108 (R u107 Z2251 107) 108),Z3291⟩,⟨(R u95 (R u71 Z726 71) 95),Z1490,(R u107 Z2421 107),Z3517⟩,⟨(R Z950 u67 67),Z1632,(R Z2694 u114 114),Z3864⟩,⟨(R u71 Z1152 71),(R u46 (R u6 Z1914 6) 46),Z2839,Z4073⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4097,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1202,(R u71 Z1988 71),Z2890⟩,⟨(R u108 Z563 108),Z1388,(R u46 Z2283 46),Z3315⟩,⟨(R u1 Z802 1),Z1522,(R u121 Z2525 121),Z3616⟩,⟨Z1022,(R (R Z1743 u66 66) u114 114),(R Z2750 u125 125),Z4021⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4118,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1249 121),Z2028,(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨(R Z627 u69 69),Z1412,(R u46 Z2340 46),Z3373⟩,⟨(R (R Z870 u2 2) u50 50),(R u95 Z1572 95),Z2630,Z3757⟩,⟨(R u6 Z1067 6),(R Z1795 u67 67),Z2788,Z4040⟩⟩,⟨⟨⟨Z440,Z4146,Z440,Z440⟩,Z1303,(R u57 Z2083 57),(R (R Z3206 u122 122) u125 125)⟩,⟨(R Z682 u110 110),(R u95 Z1457 95),(R Z2404 u43 43),Z3441⟩,⟨(R Z921 u3 3),(R (R Z1612 u31 31) u64 64),Z2666,Z3829⟩,⟨Z1105,Z1869,Z2817,Z4057⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u43 43),Z4165,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,(R u95 Z1359 95),(R u108 (R u107 Z2255 107) 108),Z3295⟩,⟨Z745,Z1494,(R u107 Z2427 107),Z3545⟩,⟨Z972,(R u1 Z1650 1),(R Z2699 u114 114),Z3874⟩,⟨Z1163,(R u6 Z1924 6),Z2844,Z4077⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
