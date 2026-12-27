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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 14631370824) (lf 286739) (lf 286739)) (lf 132504104607919) (lf 62128917192781) (lf 140754603065534)) (node (lf 1237015) (lf 136901614297269) (lf 9150593986187843240088) (lf 3457321)) (node (lf 12819112095) (lf 105015911309487) (lf 1892579) (lf 3359079)) (node (lf 101716705222823) (lf 1035945575865450695) (lf 132507192090831) (lf 1916945))) (node (node (node (lf 92369178460297) (lf 131955757547606) (lf 92369178460297) (lf 92369178460297)) (lf 1387141674337476628) (lf 14430150867) (lf 3162371)) (node (lf 1253401) (lf 136901614182553) (lf 123709890978005) (lf 3277117)) (node (lf 106113677910169) (lf 11806208975238511067168) (lf 1071984270166999206) (lf 3252619)) (node (lf 129205167055019) (lf 8560226109437932765320) (lf 1974385) (lf 98967321215016))) (node (node (node (lf 1433759) (lf 2081002) (lf 1433759) (lf 1433759)) (lf 1396146674501730326) (lf 990910679573217476) (lf 3244301)) (node (lf 7969714099905612644488) (lf 35738221977629) (lf 15101255839) (lf 3490121)) (node (lf 99517413531813) (lf 9445602264933327044768) (lf 1080992019110232232) (lf 3539325)) (node (lf 15906218149) (lf 7315497029) (lf 9445818464107210014896) (lf 14631206964))) (node (node (lf 29138736029715) (lf 31339772715033) (lf 119311441764505) (lf 3408153)) (node (lf 10805813403) (lf 864795044787617948) (lf 53332555735073) (lf 3539287)) (node (lf 127005875364007) (lf 14295834821) (lf 7584194605) (lf 11275477032)) (node (lf 16040452267) (lf 12322920481182758551622) (lf 141303956185305) (lf 14362820694)))) (node (node (node (node (lf 303109) (lf 17047289928) (lf 303109) (lf 303109)) (lf 132504104607913) (lf 114912858317001) (lf 141304358904033)) (node (lf 47830836387863) (lf 101717107875993) (lf 14698569883) (lf 3375413)) (node (lf 12819095703) (lf 140200551866527) (lf 23891640356) (lf 3506535)) (node (lf 128104984289445) (lf 44535120453641) (lf 132507192058031) (lf 2080785))) (node (node (node (lf 1286289) (lf 1917146) (lf 1286289) (lf 1286289)) (lf 99517816152213) (lf 1761491) (lf 3350935)) (node (lf 10330428896601853558792) (lf 9150449853405433495704) (lf 121510733455517) (lf 3408193)) (node (lf 8264866511433774596240) (lf 141300197744829) (lf 136905372803303) (lf 3449251)) (node (lf 1417261) (lf 1663051) (lf 13577312605488510795824) (lf 116559507521576))) (node (node (lf 1187857) (lf 855785096552530070) (lf 990909030104334484) (lf 3162383)) (node (lf 7969822190145161560200) (lf 4094074925) (lf 17114554583) (lf 3342673)) (node (lf 1368103) (lf 1859781) (lf 130307900137643) (lf 14227767301)) (node (lf 3288719399) (lf 15906480331) (lf 9445818463007429755056) (lf 131953475846196))) (node (node (lf 46731190542357) (lf 35737953542169) (lf 123709622493385) (lf 3522841)) (node (lf 12684894365) (lf 35738356211759) (lf 193520556703776) (lf 3375457)) (node (lf 126456052433063) (lf 1630279) (lf 132507057873069) (lf 1523857)) (node (lf 8781505959783715651750) (lf 16040730831) (lf 140754200363224) (lf 1917114)))) (node (node (node (node (lf 319495) (lf 126458065109076) (lf 319495) (lf 319495)) (lf 12550840499) (lf 132506252353743) (lf 141303956250817)) (node (lf 84022336846697872777953286) (lf 106115288703129) (lf 53332555767885) (lf 3506485)) (node (lf 53328528793625) (lf 9371810785588483047582) (lf 1892455) (lf 3309935)) (node (lf 8560118009301034123428) (lf 1477224663142154248) (lf 131407411994831) (lf 100065759117336))) (node (node (node (lf 1679517) (lf 15705309280) (lf 1679517) (lf 1679517)) (lf 846777897163571348) (lf 186923151433796) (lf 3514795)) (node (lf 101715094462613) (lf 102816351084699) (lf 995415378645057692) (lf 3178821)) (node (lf 1351717) (lf 106115557105825) (lf 136904835915945) (lf 3187075)) (node (lf 7315234853) (lf 129207314784459) (lf 141303419347177) (lf 131952670539816))) (node (node (lf 663569) (lf 1515577) (lf 22951944214) (lf 3293455)) (node (lf 120409073901723) (lf 106115557187757) (lf 17114521807) (lf 3473749)) (node (lf 56628003266595) (lf 1859787) (lf 1071986469458690218) (lf 1187847)) (node (lf 7449468967) (lf 14832738501) (lf 15168323762) (lf 105565330604086))) (node (node (lf 83418980732527781374738436) (lf 66524279119897) (lf 119311307448473) (lf 3195173)) (node (lf 14832607389) (lf 106115691405487) (lf 15101272273) (lf 3490145)) (node (lf 26940786647049) (lf 56630687948871) (lf 131957301805228) (lf 14227767313)) (node (lf 62126769446953) (lf 1695943) (lf 1153058409375531192) (lf 117660629778496)))) (node (node (node (node (lf 79790579942186610048679940) (lf 17047388244) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 33538930286629) (lf 132506252353737) (lf 1157564758855909568)) (node (lf 118209782210711) (lf 136901614280857) (lf 6510321693) (lf 3424567)) (node (lf 53330676293661) (lf 35738356162593) (lf 131407277777095) (lf 3441009)) (node (lf 8560118009301034107016) (lf 128107132035269) (lf 140203773452495) (lf 117657945423896))) (node (node (node (lf 9961593105864873607174) (lf 15705358438) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1499191) (lf 121510599237843) (lf 3211529)) (node (lf 101715094446217) (lf 846779546229620890) (lf 17114603739) (lf 3375433)) (node (lf 3020234789) (lf 7121298999747529801888) (lf 132506789159081) (lf 3416479)) (node (lf 15906218155) (lf 5436448837) (lf 141303419314385) (lf 12483723316))) (node (node (lf 1712273) (lf 66524279136309) (lf 972895731106496662) (lf 3227925)) (node (lf 2214830101) (lf 106115557138605) (lf 1144037465285902494) (lf 3408215)) (node (lf 88859811120685952419553286) (lf 5704851525) (lf 1941613) (lf 1785863)) (node (lf 12819243183) (lf 1695823) (lf 25233924152) (lf 17047142454))) (node (node (lf 117110136348821) (lf 66524279021593) (lf 136904298930329) (lf 3326247)) (node (lf 4228128799) (lf 106115691372703) (lf 141302345474209) (lf 3424613)) (node (lf 10920724719606218129416) (lf 118211393167559) (lf 1648379043718676526) (lf 1786001)) (node (lf 106114751783085) (lf 53331750412361) (lf 208914457788476) (lf 136352327729216))))) (node (node (node (node (node (lf 1161947396767268868) (lf 123158724870216) (lf 1161947396767268868) (lf 1161947396767268868)) (lf 106114751766697) (lf 62128917192777) (lf 141304358969585)) (node (lf 30238247673875) (lf 106115288719529) (lf 9150593986187843141784) (lf 3178801)) (node (lf 1319071) (lf 105015911309471) (lf 1925347) (lf 3408231)) (node (lf 97318121824393) (lf 1646665) (lf 132507192090799) (lf 1917073))) (node (node (node (lf 109961364504713) (lf 17047404630) (lf 109961364504713) (lf 109961364504713)) (lf 1387139475112755220) (lf 14698586323) (lf 3187075)) (node (lf 18143619768341) (lf 7084382990303170461848) (lf 123709890977997) (lf 3277119)) (node (lf 106113677893785) (lf 11806208974138999439392) (lf 1044962122311188646) (lf 3375481)) (node (lf 102266259734699) (lf 8560262138234951729288) (lf 62129856716849) (lf 100066832859176))) (node (node (node (lf 1695903) (lf 136355548954736) (lf 1695903) (lf 1695903)) (lf 11437260579666835849238) (lf 8117540287063797563540) (lf 3260685)) (node (lf 7969822190145161576596) (lf 4362575925) (lf 17114603727) (lf 3440975)) (node (lf 11544101029) (lf 9445602263833815416992) (lf 1117020816129196200) (lf 3383707)) (node (lf 15906349229) (lf 7315628109) (lf 8892402629997261095088) (lf 123157382692916))) (node (node (lf 46730922074131) (lf 66524279136297) (lf 136903762043081) (lf 3424537)) (node (lf 10537361557) (lf 851282596235411612) (lf 193520556802128) (lf 3195229)) (node (lf 100067236446375) (lf 14295867589) (lf 893005) (lf 12080783412)) (node (lf 12819226791) (lf 14027448523) (lf 141303956185273) (lf 1786042)))) (node (node (node (node (lf 565253) (lf 117661971955796) (lf 565253) (lf 565253)) (lf 7084346957107568115856) (lf 132505178595533) (lf 141304358904001)) (node (lf 47832447000599) (lf 136901614297257) (lf 14698504347) (lf 3391797)) (node (lf 1302679) (lf 140200551833775) (lf 23891312676) (lf 3539303)) (node (lf 128105521160357) (lf 44535120437257) (lf 140203907735759) (lf 2080913))) (node (node (node (lf 1417361) (lf 16107913328) (lf 1417361) (lf 1417361)) (lf 103916265447573) (lf 1794259) (lf 3416479)) (node (lf 10330428900450345598984) (lf 103916399648923) (lf 123709890928845) (lf 3440961)) (node (lf 8265006124671624773776) (lf 106115691389105) (lf 132506789404873) (lf 3473785)) (node (lf 3288703013) (lf 129206509478091) (lf 1657386792661942320) (lf 117659019165736))) (node (node (lf 139273) (lf 828762948696850582) (lf 990910679573102740) (lf 3211535)) (node (lf 1269787) (lf 4094074909) (lf 14698602655) (lf 3375445)) (node (lf 30239321546787) (lf 1663175) (lf 131407411962027) (lf 1785861)) (node (lf 4228259887) (lf 14027432133) (lf 1859795) (lf 136351522422836))) (node (node (lf 46732801155093) (lf 66524816023605) (lf 136904298930389) (lf 3211553)) (node (lf 14832378013) (lf 35738356211743) (lf 1585320401323032608) (lf 3408225)) (node (lf 1384489) (lf 47834058006599) (lf 131957302051020) (lf 12885426193)) (node (lf 1450033) (lf 13893198023) (lf 140754200363192) (lf 16107651184)))) (node (node (node (node (lf 581639) (lf 15705210964) (lf 581639) (lf 581639)) (lf 12550856883) (lf 123709085556937) (lf 141303956119745)) (node (lf 100615985504407) (lf 136902151184565) (lf 6510321749) (lf 3522869)) (node (lf 53330676293663) (lf 9371806279240076607646) (lf 196819964190790) (lf 3342703)) (node (lf 8560081976655523119240) (lf 1477224663142137864) (lf 131407411994799) (lf 12483493912))) (node (node (node (lf 1679533) (lf 131956428636256) (lf 1679533) (lf 1679533)) (lf 828761849185206420) (lf 186923151433748) (lf 3547567)) (node (lf 119307280507029) (lf 855787295844221098) (lf 1008927826794610844) (lf 3195205)) (node (lf 2751766563) (lf 141300197728433) (lf 128108608430249) (lf 3219847)) (node (lf 11879686315) (lf 129207314800843) (lf 132507057856689) (lf 136350717116456))) (node (node (lf 1187977) (lf 35737953558581) (lf 188022327394326) (lf 3326223)) (node (lf 102265185861787) (lf 106115557187741) (lf 17114521759) (lf 3490133)) (node (lf 56628540137507) (lf 1017928978064261316) (lf 1071986469458493610) (lf 1523719)) (node (lf 7449600047) (lf 15906480325) (lf 2039929) (lf 116560447045686))) (node (node (lf 99516339658901) (lf 35737953443865) (lf 136903762026649) (lf 3227941)) (node (lf 8117414157133615939732) (lf 106115691405471) (lf 15101272225) (lf 3514795)) (node (lf 10920724719606218145828) (lf 13893181639) (lf 1957999) (lf 14228267092)) (node (lf 91880723694654925561987088) (lf 16040714439) (lf 893021) (lf 14631305280)))) (node (node (node (node (lf 79791760533807327459983364) (lf 14631485526) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 31339638464533) (lf 8265082710607389065360) (lf 1157564758855778496)) (node (lf 100066162573463) (lf 106115288604825) (lf 6241820749) (lf 3473719)) (node (lf 53330676293657) (lf 35738222010417) (lf 128108608413863) (lf 3457393)) (node (lf 102816082665643) (lf 128107668906181) (lf 140203773452463) (lf 14630977560))) (node (node (node (lf 1302673) (lf 17047535718) (lf 1302673) (lf 1302673)) (lf 34638307581975) (lf 121510599237829) (lf 3227913)) (node (lf 119307280490633) (lf 855786745484361882) (lf 15101288607) (lf 3408201)) (node (lf 3557105701) (lf 9445602264933595545776) (lf 136904835670185) (lf 3441021)) (node (lf 11879686309) (lf 6241787981) (lf 141303419314353) (lf 105565196386356))) (node (node (lf 1543675923) (lf 35737953558569) (lf 123709622509781) (lf 3277077)) (node (lf 6241394717) (lf 106115557138589) (lf 1144037465285836958) (lf 3424599)) (node (lf 100617059377319) (lf 5704884293) (lf 925805) (lf 1916935)) (node (lf 16040468655) (lf 5436465223) (lf 25233924152) (lf 12886425664))) (node (node (lf 98966516727957) (lf 106115288719541) (lf 136903761928345) (lf 3375401)) (node (lf 4228112407) (lf 140200686117047) (lf 123709622460577) (lf 3457381)) (node (lf 97318121824421) (lf 127007486189767) (lf 1648378493358686254) (lf 15033171985)) (node (lf 132503030849709) (lf 62127843434569) (lf 17249067247) (lf 17047224384))))) (node (node (node (node (node (lf 73733) (lf 15705112648) (lf 73733) (lf 73733)) (lf 132503030833321) (lf 101553310987325458780586000) (lf 141304358969569)) (node (lf 47830433718291) (lf 106115288719513) (lf 14832853195) (lf 3211569)) (node (lf 10671579287) (lf 140200551866551) (lf 7315431461) (lf 3424615)) (node (lf 128105521160359) (lf 44535120453701) (lf 140203907735783) (lf 16107315312))) (node (node (node (lf 109962438246537) (lf 15034171488) (lf 109962438246537) (lf 109962438246537)) (lf 101716973740181) (lf 1745107) (lf 3195139)) (node (lf 18143619768329) (lf 9150449853405433594024) (lf 123709890977949) (lf 3350935)) (node (lf 123708011454617) (lf 106115691421873) (lf 1071984270166769830) (lf 3408249)) (node (lf 128654538801323) (lf 8560262142083443769480) (lf 1657386792662171728) (lf 12483625000))) (node (node (node (lf 1695919) (lf 17047617648) (lf 1695919) (lf 1695919)) (lf 105015642742935) (lf 990910679573217428) (lf 3293453)) (node (lf 7969822186296669536392) (lf 4362575917) (lf 17114603679) (lf 3178833)) (node (lf 12080971941) (lf 1630405) (lf 1117024664621220008) (lf 1187845)) (node (lf 8707709976289488486564) (lf 14027432139) (lf 9445818464107209818288) (lf 126455917625396))) (node (node (lf 46732801122323) (lf 66524279136281) (lf 119311441666201) (lf 3473689)) (node (lf 12684861595) (lf 864795044384964764) (lf 193520556802080) (lf 3277149)) (node (lf 126455515512999) (lf 117111747322053) (lf 892973) (lf 12215001142)) (node (lf 16040452263) (lf 14027448519) (lf 141303956054201) (lf 15033909344)))) (node (node (node (node (lf 73735) (lf 14631469140) (lf 73735) (lf 73735)) (lf 8855234388183685070992) (lf 123709085573321) (lf 141304358772929)) (node (lf 47832446984211) (lf 136901614297241) (lf 990912328639266970) (lf 3424565)) (node (lf 1564831) (lf 140200551833759) (lf 195720318058532) (lf 3162479)) (node (lf 128104447385737) (lf 1477224663142154308) (lf 140203907735727) (lf 92369177608216))) (node (node (node (lf 1679505) (lf 16644784248) (lf 1679505) (lf 1679505)) (lf 103915996881045) (lf 1744981) (lf 3449251)) (node (lf 10330428900450345582600) (lf 105015911276699) (lf 123709890928797) (lf 3522881)) (node (lf 8265006124671624741008) (lf 141300197744825) (lf 132506789404841) (lf 3506553)) (node (lf 7315267629) (lf 14698520779) (lf 1657386792527724592) (lf 14631108648))) (node (node (lf 270353) (lf 855785096552431766) (lf 1761367) (lf 3244303)) (node (lf 120407194837147) (lf 11658630518499183001628) (lf 17114554575) (lf 3391829)) (node (lf 30239724216359) (lf 1728711) (lf 129207851638955) (lf 1916933)) (node (lf 7449485359) (lf 14832771277) (lf 1859763) (lf 17047126068))) (node (node (lf 46732801187861) (lf 31339638497305) (lf 123709622493337) (lf 3277089)) (node (lf 12684861589) (lf 1432179870104141854) (lf 15101305049) (lf 3440993)) (node (lf 26940786663461) (lf 56630151028807) (lf 131957302050988) (lf 12886089792)) (node (lf 62126769446959) (lf 1695947) (lf 140754200232120) (lf 16644522104)))) (node (node (node (node (lf 1122313) (lf 131955623329876) (lf 1122313) (lf 1122313)) (lf 102266796671155) (lf 132505178579145) (lf 141303419248833)) (node (lf 118208171548823) (lf 101716973658265) (lf 53332555767837) (lf 3359031)) (node (lf 35736342732825) (lf 1581121) (lf 196819964190758) (lf 3375473)) (node (lf 8560118005452542083208) (lf 119311039013063) (lf 140203773485263) (lf 105563317338136))) (node (node (node (lf 112161730035856) (lf 136354475212896) (lf 112161730035856) (lf 112161730035856)) (lf 846776247694688404) (lf 186922681532436) (lf 3383707)) (node (lf 119307817394327) (lf 855787295844221082) (lf 15101288663) (lf 3227973)) (node (lf 3020202019) (lf 141300197728417) (lf 136905372803273) (lf 3375485)) (node (lf 11611234469) (lf 15772377291) (lf 141303419347121) (lf 17047027752))) (node (node (lf 1319057) (lf 31339772813353) (lf 188022327394326) (lf 3522835)) (node (lf 119857371906203) (lf 103916399665325) (lf 1144037465285902542) (lf 3539285)) (node (lf 56628540203047) (lf 1613893) (lf 1062978719843958954) (lf 12885426183)) (node (lf 11879702699) (lf 15906611405) (lf 3080313) (lf 14631223350))) (node (node (lf 117108525703317) (lf 66524816023593) (lf 136904298930377) (lf 3162407)) (node (lf 1302559) (lf 140200686117051) (lf 17248821457) (lf 3375461)) (node (lf 10920724715757726105608) (lf 14430052551) (lf 62129856897103) (lf 14362484822)) (node (lf 91882494582086001678942224) (lf 1958095) (lf 892989) (lf 123158187999296)))) (node (node (node (node (lf 79791760605864921497911300) (lf 123159664394326) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 33538661720085) (lf 8855446076609906966672) (lf 1157564758318907584)) (node (lf 117658348617879) (lf 136902151184553) (lf 6241820701) (lf 3506487)) (node (lf 87045020344130017658339344) (lf 11806208975238779568176) (lf 131407143297191) (lf 3482023)) (node (lf 129204361732267) (lf 8560262142083443769540) (lf 8855513644349823500462) (lf 15704719384))) (node (node (node (lf 1433745) (lf 16108044400) (lf 1433745) (lf 1433745)) (lf 1396149973103861798) (lf 121510599237781) (lf 3178765)) (node (lf 119309428007061) (lf 1548349) (lf 15101255887) (lf 3424585)) (node (lf 3557138469) (lf 9445602264933595545760) (lf 1117024664621465800) (lf 3473789)) (node (lf 15906250925) (lf 7315529805) (lf 132506789224625) (lf 109963242962996))) (node (node (lf 1234000593027235859) (lf 35737953558553) (lf 119311441764553) (lf 3277079)) (node (lf 4093878293) (lf 864795044787683500) (lf 1144037465017401502) (lf 3473751)) (node (lf 127005338443943) (lf 11953868503918762827780) (lf 7584194605) (lf 2080775)) (node (lf 11745452199) (lf 7449747535) (lf 25233924152) (lf 13423296584))) (node (node (lf 116558702772373) (lf 101717107974313) (lf 9150593986187843240136) (lf 3408169)) (node (lf 10805829787) (lf 140200686117039) (lf 9445746396616225063072) (lf 3506533)) (node (lf 101716168335525) (lf 127008023060679) (lf 132507192090855) (lf 15033573472)) (node (lf 106114751783081) (lf 62128917192783) (lf 17249067199) (lf 116561655005256))))) (node (node (node (node (node (lf 172037) (lf 136352864600136) (lf 172037) (lf 172037)) (lf 132504104607917) (lf 101553901283135817486237712) (lf 141304358969537)) (node (lf 30238650343447) (lf 136902151184567) (lf 14832853147) (lf 3309873)) (node (lf 1302683) (lf 140200551866543) (lf 23891640388) (lf 3457383)) (node (lf 128104447402121) (lf 40136939708425) (lf 132507192058063) (lf 16644186232))) (node (node (node (lf 9887797121271134814212) (lf 15436824678) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 103915996995733) (lf 14698602707) (lf 3219847)) (node (lf 10330428900450345598996) (lf 9150449853405433594008) (lf 121510733455565) (lf 3375425)) (node (lf 7084274890716363292816) (lf 106115691421857) (lf 1071983720075411622) (lf 3424633)) (node (lf 128655344107691) (lf 8560262142083443753096) (lf 1657386792662171696) (lf 105564391079976))) (node (node (node (lf 113261375897744) (lf 17047683192) (lf 113261375897744) (lf 113261375897744)) (lf 855785096552530086) (lf 972894631594852500) (lf 3326221)) (node (lf 7969822190145161576584) (lf 4362575901) (lf 14698602703) (lf 3211601)) (node (lf 12081004709) (lf 1663173) (lf 130307900334251) (lf 1523717)) (node (lf 1433647) (lf 14832738507) (lf 9445818464106941382832) (lf 15704948788))) (node (node (lf 29139004497941) (lf 35737953542185) (lf 136903762043033) (lf 3490073)) (node (lf 10805813397) (lf 1564735) (lf 1585320401323032608) (lf 3318163)) (node (lf 1035927981531660455) (lf 116561924391109) (lf 132507057873101) (lf 1523729)) (node (lf 16040583343) (lf 1712335) (lf 136904835801273) (lf 15436562534)))) (node (node (node (node (lf 188423) (lf 123159530176596) (lf 188423) (lf 188423)) (lf 12282405043) (lf 132505178595529) (lf 141303956250849)) (node (lf 47832447049751) (lf 106115288703145) (lf 1810525) (lf 3473717)) (node (lf 1318945) (lf 7084410014100092207262) (lf 195720318058532) (lf 3285391)) (node (lf 6789194545579406164104) (lf 1477220814650114056) (lf 140203773485287) (lf 98966247473176))) (node (node (node (lf 1417373) (lf 2080986) (lf 1417373) (lf 1417373)) (lf 846777897163571364) (lf 51132995510293) (lf 3482023)) (node (lf 88520954929301) (lf 105015911211163) (lf 1008927827197264028) (lf 3547567)) (node (lf 2617548835) (lf 141300197728441) (lf 136904835915977) (lf 3539321)) (node (lf 4094009381) (lf 15772262603) (lf 141303419363561) (lf 15704850472))) (node (node (lf 401425) (lf 855784546461073558) (lf 22951944262) (lf 3260687)) (node (lf 120409073885339) (lf 106115557187765) (lf 17114554527) (lf 3424597)) (node (lf 56628540153895) (lf 1859783) (lf 1071986469458690250) (lf 2080773)) (node (lf 4228243495) (lf 15906513101) (lf 1728691) (lf 12483739702))) (node (node (lf 83417800140907063963435012) (lf 66524279119913) (lf 136903762026697) (lf 3178789)) (node (lf 14832345237) (lf 106115691405495) (lf 17248821469) (lf 3473761)) (node (lf 22542605918217) (lf 56630687899719) (lf 130307833036972) (lf 13422960712)) (node (lf 62126769446957) (lf 16040714443) (lf 136904768684216) (lf 2080954)))) (node (node (node (node (lf 40134926082057) (lf 136353669906516) (lf 40134926082057) (lf 40134926082057)) (lf 1482805) (lf 132506252353741) (lf 1157564758855909600)) (node (lf 118209782161559) (lf 136901614280873) (lf 6510321741) (lf 3408183)) (node (lf 53328528777241) (lf 35738356260913) (lf 196819494158374) (lf 3408241)) (node (lf 8560118009301034123400) (lf 114912455614601) (lf 140203773485231) (lf 116558433779736))) (node (node (node (lf 647215) (lf 17047486560) (lf 647215) (lf 647215)) (lf 846777897163456660) (lf 1531274456545656852) (lf 3178761)) (node (lf 119307817394325) (lf 855787295844155546) (lf 15101288655) (lf 3342661)) (node (lf 3557072931) (lf 141300197630113) (lf 136905372803241) (lf 3391869)) (node (lf 12684992683) (lf 1679437) (lf 132507057660081) (lf 100067638165556))) (node (node (lf 1450129) (lf 31339772813337) (lf 14430036119) (lf 3195157)) (node (lf 1286173) (lf 103916399665309) (lf 1008926177661403294) (lf 3359063)) (node (lf 88859811084653856798556166) (lf 5167980613) (lf 1071985919098699946) (lf 14227767303)) (node (lf 11879702695) (lf 8707854109071898132676) (lf 25233924152) (lf 15704965174))) (node (node (lf 117110136316053) (lf 66524816023577) (lf 123709622395033) (lf 3227943)) (node (lf 2214846487) (lf 106115691372719) (lf 15101206689) (lf 3391845)) (node (lf 10920724719606218145800) (lf 15503794375) (lf 62129856897071) (lf 1785873)) (node (lf 97318524526761) (lf 1712209) (lf 761917) (lf 15705047104)))) (node (node (node (node (lf 110512261243017) (lf 15705227350) (lf 110512261243017) (lf 110512261243017)) (lf 1387141674337476644) (lf 8855446076609906933904) (lf 1157561459784024256)) (node (lf 117659959279767) (lf 136902151184537) (lf 12839366271999003951132) (lf 3522871)) (node (lf 123705863954589) (lf 11806208975238779568160) (lf 1071984270166999238) (lf 3506545)) (node (lf 129205167038635) (lf 7969930299079227113608) (lf 9372026984762097385646) (lf 17046896664))) (node (node (node (lf 1695889) (lf 16644915320) (lf 1695889) (lf 1695889)) (lf 1396149973103861782) (lf 121510330671253) (lf 3195149)) (node (lf 6789122479188201341064) (lf 35738221977645) (lf 17114603735) (lf 3457353)) (node (lf 88253503491431971867082756) (lf 9445602264933595480224) (lf 1117024664621465768) (lf 3506557)) (node (lf 12684992677) (lf 6241755205) (lf 9445818464107210014928) (lf 116560312827956))) (node (node (lf 1220629) (lf 66524816023607) (lf 136903762043093) (lf 3375385)) (node (lf 6241361941) (lf 864795044787683484) (lf 1843297) (lf 3490135)) (node (lf 127005875314855) (lf 13758963909) (lf 7584194637) (lf 10201735192)) (node (lf 12819226795) (lf 7449731143) (lf 25233924152) (lf 14228602964))) (node (node (lf 116560313417877) (lf 101717107974297) (lf 8265118743802991411352) (lf 3424553)) (node (lf 10805829783) (lf 140200686117023) (lf 15772475619) (lf 3539301)) (node (lf 128104447402149) (lf 15503909063) (lf 140203907735787) (lf 15436226662)) (node (lf 132503030849705) (lf 53331750395977) (lf 17114718399) (lf 117661166649416))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x212612c825f0f75 0x21243e8826b0f6d 0x213603b82329097 0x111a2eec25f0bb9) (w 0x57c291484f80ee 0x214e04b845890a3 0x21561a483470a9d 0xe242bc62d0e75)) (q (w 0x1ccc32548598c96 0x216e00180390c4a 0x200a42ec15302aa 0x1734428480386b2) (w 0x84416782b490a3 0x2186380851290bf 0x1b5c31a87230ba9 0x2196098850890c7))) (q (q (w 0x18f2433c7430d29 0x21a601386210e62 0xed42aa486b8006 0x1884001486d8a06) (w 0x189e313863e8c43 0x192e325886f804e 0x21c62cb8595008d 0x3441da8557106e)) (q (w 0x21ce28188250efa 0x155c0e183c90069 0xed441248758aa2 0x20dc267882490ef) (w 0x21c443b855690f3 0x21c63be883710f2 0xc1c02384cd1049 0x173415d877d0612)))) (q (q (q (w 0x21c641b887310e2 0x21a6001813d10d1 0x1b2a430c63510c1 0x19421948738c6a) (w 0x18ac366843290ef 0x21ee27f85d090f3 0x21f626784cd008d 0x684412877d106e)) (q (w 0x151c2e8487190e2 0x200e401880e8a8f 0x1b5a43fc3d50a9d 0x1144219887390e6) (w 0x220e045806b1103 0x10c2442c14f0479 0x22c11f488786b2 0x222e31786fa9113))) (q (q (w 0xad2446c72b0a0e 0x17c219488f85e6 0x224e38e87069123 0x2176047808d10b9) (w 0x1bdc44ac7390e49 0x22661e4848c912f 0x11a438c8711061 0x15f42ab489b83ce)) (q (w 0x166c1f98046913b 0xfce1f9889a913f 0x157e2af8561004d 0x1c0244dc3590a15) (w 0xa0412548a18e86 0x225434548a3841e 0x17aa452c5db112b 0x113a453c2930c22))))) (q (q (q (q (w 0x1cac2ef48a986e2 0x1b02455c6bf0c5e 0x1bdc28546c18c62 0x22be14385ec915b) (w 0x19da458c7230bbd 0x18ac45646778e42 0x242ed88ad8e4a 0x1ca438c48b38016)) (q (w 0x225c2ed48b58e4e 0x22e6445868e916f 0xa5c2f748bb8a16 0x22fe39c86cc917b) (w 0x1bcc34848c18d76 0x231611186d31187 0x231e37d871d0da1 0x18c436948c9886a))) (q (q (w 0x83c13e824a9197 0x233e39285d8919b 0x65a468c6cd0c56 0x1a4a469c29d0412) (w 0x229410f46938c66 0x235e104834291ab 0x2366107827b0491 0x116246dc2f510bd)) (q (w 0xa4c2f548dd8842 0x2c003843491bf 0x238e22f85ec91c3 0x17ba472c1e302c9) (w 0x1ce439b48e788be 0x1802475c72511d3 0xa742f548ed8b0a 0x1a02478c53111df)))) (q (q (q (w 0xa0412446818c5e 0x224c28a48f3841e 0x84c12448f58e56 0x23e6104834091ef) (w 0x84c124832f0569 0x23f62ad850891f7 0xc4247fc4d1008d 0x14ec45e4901821a)) (q (w 0x18b439385d69207 0x241e3168726920b 0x242634a87430d4d 0x199a485c5350bd1) (w 0x243e396890d8de6 0x1aec488c7390ded 0x245639c868a9227 0x18c6318872d0bb1))) (q (q (w 0x17a248bc2810bd9 0x18b437649198a52 0x24760f180469237 0x19f248fc37d0a3d) (w 0xc1415a49219222 0x57c29049238426 0x249e17788f6924b 0x1b3a494c36f0a2d)) (q (w 0x215c346492b90ae 0x24b617d88d890af 0x19fa497c8c91135 0x1c0428b467f8e52) (w 0xe4a458c8b10c6a 0x1ce4375493189c2 0x140c2e849338d9a 0x24de2e68550926b)))))) (q (q (q (q (q (w 0x194a49cc40309d1 0x8ba314c0390c52 0x235a329c211059e 0xa3c47c48d7851e) (w 0x24ee21f823491f3 0x1a8a49ec36f0a25 0x1bd2351c64f0e1e 0x6fc119493f9142)) (q (w 0x250e3a186d69283 0x113a36dc7290db5 0x142a4a2c6350dae 0x1bee368862f0df6) (w 0x17b24a3c2990bd5 0x22fc39249498532 0x2536108887a9297 0x1afa4a7c72b0ba9))) (q (q (w 0x241c2ea46bf8e3a 0x18ac39285d492a3 0x10d621a86cd12a7 0x17624aac8970ba9) (w 0x118446e495784d6 0x25661bd851e91bb 0x256e14d8125018d 0x25762c5840f0b8d)) (q (w 0x257e1f783e30b8d 0x2586411845f1031 0x258e13680170159 0xb402c856f0b91) (w 0x16242e349658056 0x148c2c4816292cf 0x25ae1bf89698a3e 0x65a4b6c283048d)))) (q (q (q (w 0xbc16e496f82be 0x22e428442dd85be 0x141c463843085bf 0x254c39b48c786b2) (w 0x1d9417d834092a7 0x25ce1b7844e92e3 0x141a310c6230c41 0xd64283462392aa)) (q (w 0x25de035843292eb 0x1d924bcc9750edd 0xcfa4bdc19702be 0x9c42ec497d85ea) (w 0x2606264877492ff 0x9a4c1c13b1135 0x25c43b6463d8c7a 0x15c02a826b04b2))) (q (q (w 0x44c175832092e3 0x16944308714930b 0xc8a4c3c36f0806 0x170a4c4c1af0356) (w 0xb401585850ade 0x114a4c5c05900ae 0x192c01c498d8116 0x13a24c7c1190c97)) (q (w 0x1ccc31249918b46 0x45403380a68c4b 0x1dbc1ac87729327 0x21aa4cac46308be) (w 0x1d14024806300d2 0x1f411b49978ea2 0x53c28b49998052 0x267612885de9337))))) (q (q (q (q (w 0x267e24783550891 0x141a0b7c16f0151 0x14543bf49a186ae 0x26962b985149347) (w 0x63a4d3c27b0685 0x26a602b805302be 0x15c029828b0331 0x26b620185ac9357)) (q (w 0x14224d7c4030b49 0x1ab24d8c62d0df2 0x9dc2ed46338c66 0x18ac37b85088d5b) (w 0x26d62ec87251367 0x25ea4aac9550a11 0x15c029825104ca 0x26de14b85ea92f7))) (q (q (w 0x25ba4dcc9430d11 0x25be02b80530516 0x169a4ddc5730a25 0x26e411049bd83e2) (w 0x22c03584511373 0x114431886de937f 0x270604584508c63 0x270e01d802901a9)) (q (w 0x1c8a468c8d10865 0x9fc06449c59286 0x14c01d809d013e 0x46c27249c780aa) (w 0x18d437484e49393 0x22c08d84510dae 0x27360f881769397 0x139448dc91b0e4d)))) (q (q (q (w 0x273e13b811b0bb2 0x94413b80c70ebd 0x10c24e8c05500a6 0xd64439c44f10e6) (w 0x1bcc34e49d386de 0x54c28a46df8dbe 0x12cc25c84b093ab 0x12c63c5802d0052)) (q (w 0x275e3af8097018d 0x275a4ecc4ff0a9d 0x154029825104e2 0x276e03588d093af) (w 0x4ec10f88b91135 0x1c1639487049137 0x138a34cc7290d31 0x53c28a49dd8806))) (q (q (w 0x278629d876113bf 0x246e4ee891b0ba9 0x221a4f1c5590a0d 0x1bac366c62b0d9a) (w 0x14a42e349e593ba 0x27a6233894893cf 0xa401684bf095d 0x1a6c11e49eb8992)) (q (w 0x1422317c7070c5e 0xd54223469b8276 0xa9403b82a893db 0x27c62b9860093df) (w 0x26ea4f6c05f13d9 0x10fc1cf49bb86d2 0x27d6298876093e7 0x31a4fbc13b043d))))))) (q (q (q (q (q (q (w 0xa1c30e49f9851a 0x23a437549fb8bde 0x27ae4f5878a93fb 0x322482c9050e75) (w 0x1d7c23089ff80ee 0x94412c82650ec6 0xce2500c05500a6 0xad2501c2e7057a)) (q (w 0x156c3c24a058422 0x28263a18714940f 0x4ec3a08693043d 0x1df448d876e9417) (w 0x283e2bf8782941b 0x2412508c2fb0c02 0x15fc2e2490584a2 0x17e4509c5590f06))) (q (q (w 0x90250ac05900ae 0x22c3bf8a17829e 0x18043b0875f0b0a 0x1e1c34a829d053e) (w 0x285439a89050c6a 0xd0419f8251057a 0x28443b2805700aa 0x284617a8768920b)) (q (w 0xb9c3174905920a 0x96c1b786010a2e 0x1dfc3b0876f029e 0x171c29485370a6a) (w 0x1ba2317c05900ae 0x283c3174a199286 0x259602b89648c5f 0x108c24385470571)))) (q (q (q (w 0x1da43c187790422 0x285415e82c30ec6 0x1754392862b0e6e 0x18bc3c38a0f0b8a) (w 0x24143b6805900ae 0x12c44f587750f16 0xc143004547891e 0x151c3b28a0f0ed2)) (q (w 0x20422845478f16 0x241610782490c5f 0x285617289230ed1 0x1c8c31a86d7120a) (w 0x1dd401580290baa 0xa413f8a14920b 0x121c2fe89050056 0x1d7c01d803f09ae))) (q (q (w 0x13bc3be89eb139e 0x1e1c305876d091e 0x24163c585470c06 0x1da42a785cd0569) (w 0x28562fc85590f06 0xa43b182e50586 0x69250dc76d0056 0xaec2e88a1d8a06)) (q (w 0x1cdc50d87690422 0x97c2ec87250c56 0x121424389050eca 0x135c3c3876d0846) (w 0x17f42fd86030c16 0xec015854709de 0x12c4247803f007a 0x50a2a3c78b13d6))))) (q (q (q (q (w 0x8440648235052a 0xaf4161876300ee 0x1d7c238855b0bf2 0x1df448d89cf0ede) (w 0x14c01587790972 0x151c3c284b100aa 0x24163c5848f0ed2 0x271a50dc4230ba1)) (q (w 0x9dc4e8875f00ee 0x17643b7875f08e2 0x12e43be891b139e 0x1e2c258848f0ef2) (w 0x1c944f585470f0a 0x271e48287370c56 0x1c944e389570ec5 0x241648287370c56))) (q (q (w 0x23ee171862f11f5 0x17f426b8339090e 0x9644b8876509de 0xec015802904a2) (w 0x1e2c02b8055007e 0x24143b689eb0eea 0x175439186350dae 0x23ec19c49c78ec6)) (q (w 0x15401580290682 0x88247dc2fb00ae 0x248c15e84510146 0x1da447d82850ebe) (w 0x27cc06048fb8ec6 0x2041b4875f08e2 0x14c228844f1382 0x1dd4258805900aa)))) (q (q (q (w 0x1dbc47d876513d6 0x135c48d84e5090e 0x1e1401f803b0efa 0x1b5c4f587750a8e) (w 0x1bb434587230c6a 0x18ac4e387270c5a 0x1e2c24785d50e4a 0x1de247dc9050eda)) (q (w 0x23ee47d84b10942 0x32427684711419 0x15402980770522 0x151c3c284b1091e) (w 0x13b647d89050eda 0x1c8c31a86d71381 0x1dd4276875f0baa 0x27449649c793d6))) (q (q (w 0x23ec27689c70eca 0x27ac01d89050eda 0xa1c1a044ed8f16 0x181c02b805505f6) (w 0x24162ad85f891f7 0xaf42a38785091e 0xaf43b187611416 0xcfc1288293053a)) (q (w 0x181c02b80550682 0x28443c584ed0f0e 0x272c3be49c78f16 0x2746239846b0ebe) (w 0xdbc2fc89450e69 0x14ec3bf876f0ab6 0x8ec22849f38a62 0x19f43548173063a)))))) (q (q (q (q (q (w 0x1a2c31a862b0dae 0x7c409d821f0d12 0xb0c12989f30ec2 0x15cc2ad85a68477) (w 0xc741738a0b8c02 0x1cdc31586a90e2e 0x1d8412d81f1120a 0x27043af49f393e6)) (q (w 0x174450e82b8941b 0x8443bc8423090e 0x1d8c4f982bd0ed2 0x1e1401e802b0476) (w 0x1e2c4e3876d0a8e 0x27ac3ba84ed0f0e 0x17a24f9c48f0962 0x12c424789f313a2))) (q (q (w 0x271c3b684ed0f0e 0x11524e8c9eb0eea 0xe9406083690102 0x17c3b7875f08de) (w 0x139411084030236 0x1b5c375868d09c6 0x1cec31a862b0c5a 0x8ec50a87350e6e)) (q (w 0x1d8c17282c304a6 0x154029802b0052 0x27fa11dc76d00b2 0x1dbc3af846f0532) (w 0x138c27284030236 0x27fa315c05500a6 0x154029829908e6 0x18d436b8a0d0c5b)))) (q (q (q (w 0x1db411d862b0dd2 0x1df426b8485090e 0x274427785fd0bf6 0x1dd4247803f0076) (w 0x151c3c2878b13d6 0x271c25884ed0f0e 0x248c24389c28477 0xac01482e50ed2)) (q (w 0x8ec3b289c70f16 0xaec2a581a489df 0xb842e883050c02 0x10e426b8231090e) (w 0xa448b846b087a 0xfc01e803b0056 0x271c3c584b113d6 0x83c27687870502))) (q (q (w 0x10e611d876509de 0x10e42fe809d11e5 0x8ec3b284ef0c5a 0x27ac3c584ed0f0e) (w 0x141a11dc03b0962 0x23ac2fc44398ab6 0x1e0a276c5d70963 0x1bcc37844ef8a06)) (q (w 0x9e44bd87608a8f 0x1c7438385128a97 0xdbc315c44f0dba 0x18d632680388c5b) (w 0x882326c58f0f05 0x10c2369c6d31186 0xe32378c5d51296 0x1c6a39ac36f0806))))) (q (q (q (q (w 0x23ae2d588c38e3a 0x252e50089d70ec9 0x15642e1857d0f05 0x1b724bdc05900ae) (w 0xd6421b49c39126 0x271e2ad8974886f 0x34a4e8c7390dee 0x275e01d80290426)) (q (w 0x27ae01d802901a5 0x16922a6c54d0575 0x1abc34f49f38ab6 0x1af639486bc8d3f) (w 0x17b2500c6111231 0x1ca43314a0d8c0e 0x285639486f88cc7 0x1b3a50ec2130ba1))) (q (q (w 0x1be428346cf8e52 0x16b237cc72906aa 0x23042184a1f83e2 0x100c1b78359071a) (w 0x1bee37d84309183 0x244327870f0cb9 0x1cc438640918072 0x1c361da854e8cbb)) (q (w 0x24fe289893f0a0d 0x2886416846f1001 0x87a49fc36f127d 0x1cc43244a239172) (w 0x4ec511869a8c93 0x289626980469447 0x289e210845f0889 0x28a609d83590df5)))) (q (q (q (w 0x1802515c4631215 0x28be2c68a2d860e 0x2002489c913071d 0x26da518c50706b2) (w 0xf3c20d4a338a6e 0xbe40498248946b 0x8bc076807c946f 0x180c2f44a398466)) (q (w 0xcbc19482469477 0x28f60af82468653 0x15b251fc6071031 0x20322b5c56b0066) (w 0x24a4405456d8992 0x1c7438381490ada 0x57440885df0e56 0xce2520c8190f52))) (q (q (w 0x9643df8a43859e 0x39443a4a4584a2 0x114243ac2bb0566 0x175439187430dae) (w 0xa0c523c9270102 0xfd408580469493 0x134440c4a4b8c02 0x2643b9815b008e)) (q (w 0xa0c1098247124e 0x292a524ca491016 0x14ec2f84a4d8c0e 0x1c065048700949f) (w 0x292440b8a4d1031 0x249c109824702b6 0xe7a504c7730506 0x31a524c35507ee)))))))) (q (q (q (q (q (q (q (w 0x293600f812508ee 0x294607e80e10251 0x63a529c4270ba1 0x4c40f58a558292) (w 0x1c1c28485a70a2a 0x1ce438e86f70e36 0x202a52bc7250e56 0x4c40c84a598ada)) (q (w 0x206252ec21f14b7 0xccc52e4a5994b2 0x82440a4a5d857a 0x298629d85ee94bf) (w 0x11a531c56d1031 0x134c47f4a6587ea 0xd04169812894cf 0x12fc51281fd0676))) (q (q (w 0x289630083f509a6 0xbb601c86a305d9 0x902351c5750aee 0x11ec2f74a698292) (w 0x4f410887be94d7 0x19040ee80270566 0x1ad4406872110fa 0x1004272835d0932)) (q (w 0x63c52b89910b5a 0x1c6c3b887490ee6 0x1ca4376872b0e3a 0x142409885070e4e) (w 0x1c9439c86f70ab6 0x22c13280aa9323 0x295e00a801f0f2e 0x43c3068991101d)))) (q (q (q (w 0x43c52b88190672 0x14cc40883830672 0x1bcc3338539102a 0x14ec40b85d50e5a) (w 0x264650487d314b2 0x190439086b506b9 0x4f406f8a6d804e 0x87c1db85070bf2)) (q (w 0x291401a855b0442 0xb4c19a82d10f7e 0x1a2c4c882bd059e 0x1c9439c86f70e6e) (w 0x14e440b88150baa 0x1dc43a487730a76 0x1cde50487d30706 0x1bdc30588fd1029))) (q (q (w 0x4c440c87250e72 0x1bcc3338a570332 0x28fc40b85d50e5a 0x1f4c52c8339021e) (w 0x1e5a37bc7371412 0x664120801f0116 0x87c52e81310292 0x1ce43a1868b0d2a)) (q (w 0x29142ea87250e46 0xcd43df8a3f102e 0x1cdc37b82bd059e 0xcd650487d314b2) (w 0x1bde3b9887d1019 0x1cde00f847b018d 0xcd40fe86f71031 0x1bde00f80be866b))))) (q (q (q (q (w 0x29aa4c8c0e300fd 0x1a8c28a4a5d8a76 0x2054120823d011e 0x14cc29c81491022) (w 0x87c0988199031e 0x1d0c34587070d2a 0x1cac39187390e3a 0x205c12c85d50e4a)) (q (w 0xaf416787bf14ba 0xc543b887570676 0xcd450487d314b2 0x11ec2f84a6f803e) (w 0x292c40c4a718a76 0x1142525c3350ee6 0x16ac28a83fd10ba 0x1d243ab86010ae6))) (q (q (w 0x1c1c38d88190ee2 0x1d0c36b872b0e3a 0x205c40785d50e46 0x18042c7881290bb) (w 0x2174539c8111032 0x20545388a4b149a 0x29bc0f5820903fa 0xcd450487d314b2)) (q (w 0x293629d85ea9497 0x90452b813114a9 0x1a2c34a8667043e 0x1cb439c87430de6) (w 0x205c2ed87250e46 0x43c3df8257149a 0xcec1a082bd059e 0x292c3cb808b066a)))) (q (q (q (w 0x292e50487d314b2 0x299252ac3351499 0x217440c8601098a 0x29cc50487d30ee6) (w 0x8240fe881514aa 0xcd452c8a4b03d6 0x1ace39986b2866b 0x21760e581c90479)) (q (w 0xaca35ac7210d69 0x182c40c4937926e 0x189c3424a4b902a 0x29560f98627804e) (w 0xa6c3cb89c114b1 0x175c39187430dae 0xa7440b8a090fa6 0xa19ac33504a2))) (q (q (w 0x23a436c40038c4a 0x90436f84548c4b 0x18b252bc08b04ae 0x204440c86010ae6) (w 0x202c19a87fd0a62 0xd0252cca3f14c6 0x28fc4774a638206 0xf3c2e34a3f94b2)) (q (w 0x6844094a598b82 0x7f45228a4103d2 0x13a4087880d10fa 0x1bb4201816b0ee6) (w 0x1ff42ea87270e52 0x1f4c51f8817066a 0x24f44084a419412 0x15cc409858f148b)))))) (q (q (q (q (q (w 0x1c1c2b6880b1482 0x203c2ea872b0e3a 0x205c19a87fd0c1a 0x1b9c322456d947e) (w 0x15b440c4645804e 0x4441b582ec8adb 0x882176c4e908aa 0x8f2520c0670596)) (q (w 0x292a0e9c1d303a2 0x1bb4274456d8ada 0x1754525c7270e52 0x130c4074a658806) (w 0x43c40a804714ca 0xcf407e820903fa 0x1dcc167885f0676 0x205c2b683350ffa))) (q (q (w 0x43c2744a6f947e 0x100c4d681eb0682 0x29d62bf860094e7 0x15b453988151026) (w 0x1bb4395871d0e36 0x9642eb87270e52 0x28243e98a6f0f7e 0xcd43fe8a3f102e)) (q (w 0x23fa53bc55b14e7 0xd045128121145e 0xfdc27448ff8412 0x16145224a258b8a) (w 0x23fc4058a250ae6 0x20541048341021e 0x1dcc539855914ee 0x1c1c2b683350ffa)))) (q (q (q (w 0x1ca4376872b0e3a 0x1efc12c85d70e4e 0x205c50487d314de 0x29a40c748ff947e) (w 0x1e5c01181310116 0xd0415e8125043e 0x297a512c7730676 0x202c51281eb1416)) (q (w 0x1a5447f880f097e 0x1c743a1868b0e36 0x1c9439587230e72 0x29bc3df82590bae) (w 0x1f4c51f8817066a 0x157a47fc56d1412 0x1a14399863f1482 0x16ac0d6885d03e6))) (q (q (w 0x1dc43a484030b4a 0x299a0d6c797062a 0xe2422a455f945e 0xe2619f810f0156) (w 0x4c40c9852d1489 0xbb41c482bd043e 0x8fc12081cf0292 0x8242af880b0116)) (q (w 0x1dc43ab81ad102a 0x1dcc011831502d6 0x1a2c128856d13e2 0x1c1c38d87250e72) (w 0x1ca4376872b0e3a 0x1d0c36b86950e4e 0x1cb437986670e46 0x1efc50487d312fe))))) (q (q (q (q (w 0x23fc14d8797051e 0x205c19a87fd1032 0x270440541ad947e 0x1b5c0d6880f097e) (w 0x1efc4bf87230e86 0x23fc14d828f0f2e 0x28243e98a3f102e 0x192401c41ad9032)) (q (w 0x159c2b4803485db 0xe2608382b4866b 0x87c22ac7290d19 0x15b62a4848c8abf) (w 0x22222d5c01f0191 0xbd440c463f84ae 0x13fc29341ad835a 0xfd41f385c68c93))) (q (q (w 0x1a2e204839e8ccf 0xb92346c01f018d 0x1a5607884b30066 0x1b5e08d8269063d) (w 0x692379c2131479 0x15452847078282 0x4ae02a812a8e37 0x4b2094c0550251)) (q (w 0x154093412d80aa 0x82e02b820a824f 0x1072106c0570419 0x16420d441d80b2) (w 0x107e02c841e8837 0x28d238ec53112dd 0xa4c329472780b2 0x1be003806e8e53)))) (q (q (q (w 0x101a00ec0050039 0x1400c440780a2 0x6e002801a8033 0xd72202c0510809) (w 0x440ac435d8016 0x55e008815682b3 0x7ca09fc009027d 0x1c03841f3809e)) (q (w 0x476026811c80e3 0x22720fac04f03e9 0x9444b8473989fe 0x1d261428a368e87) (w 0x29c239bc2a10e6d 0x9a44c947978542 0x203e13889da8ffb 0x9a321c643004d))) (q (q (w 0x191c01346418c82 0x191e3278038804f 0x17201cc6510071 0x1b0c1f0405d8caa) (w 0x193e357866887c3 0x19d202ec6af00b9 0x1ccc32b46518e62 0x195e39986708cab)) (q (w 0x18ea334c7330dc5 0x1c8432c463b8e42 0x19c639086728cb3 0x191a321c70f0c85) (w 0x1b9c01c46478e1e 0x19ce35286788073 0x72013c6a5004d 0x3400c401d801a))))))) (q (q (q (q (q (q (w 0x6e006801a8033 0x6200ec04b0039 0x12c00d40198096 0x12e280896a8037) (w 0xc8a33ac1390a11 0x155a33cc11b04e6 0xd4a352c54f0372 0x14bc2f746af876a)) (q (w 0x50a371c46f0d87 0x1b9e1198231037e 0x121425486a50069 0x153c35285708e1f) (w 0x1cc61a383630e43 0x1c3e11d84a70e1d 0x1cce22380ef0881 0x22263cd808b0fa9))) (q (q (w 0x1e4244ec7870069 0x1e3247fc27304b6 0x1e3647f87a304ba 0x147a012c0530049) (w 0x42c04f47a38a02 0x1b7e36f824091ff 0x42c04e496b88a2 0x25c6212893492df)) (q (w 0x16be2d785b10a9d 0x135626c804309a9 0x167c26cc04109b9 0x266c3ec499387ea) (w 0xe424edc7b51076 0x20f2504c403002e 0x41c0694a0b8ab6 0x28d61f3841e944b)))) (q (q (q (w 0x28de1f883ed06a5 0x68a51fc52b0a3d 0xfb4522c5570d4a 0xcd42a74a51808a) (w 0x29a6081812894bf 0x29be03c82db0461 0x29c620083fd0c95 0x29ce1f383f10749)) (q (w 0x154a53bc34508b1 0x9bc3dd4a79833a 0x9ac3d047a78f4e 0x10c23d3c7a704ea) (w 0x29ee24887bb86b6 0x17b253ec6430cd9 0x1de40234a7f853e 0x2a0623d85ec8ef3))) (q (q (w 0x2a0e028804d09d1 0x29fa542c52f0bd1 0xa342f64a7f88e6 0x17aa544c473150f) (w 0x17341244a8b8a52 0x2a3e0f889ac951b 0x2a462278a1913b9 0x2012549c9450e45)) (q (w 0x19e254ac83d0806 0x25c1244a9783e2 0x2a6e1ff84e29533 0x245428589ed0445) (w 0x2a7609d89ed9222 0x25da54fc45f0bd1 0x21ba462c06b118a 0x17b2248c4950922))))) (q (q (q (q (w 0x15f428f4aa188ce 0x2a9609d88d49547 0x882553c0170725 0xa7c5504aa980da) (w 0x2aae1ac850e9543 0x5d2369c6d30865 0x24c44b14aad8036 0x1ac00b8359110e)) (q (w 0x2434465868f0d7e 0x12444bb46918d22 0x234403180029263 0x247a248c8590922) (w 0x173429049638a56 0x23741a28440955f 0xfe427448dd812e 0x2ace02d84509563))) (q (q (w 0x2a6a46ec46111b9 0x190c3724a9b892e 0xdac1c846e5893e 0x124c4064ab587f2) (w 0x2ae63b18046956f 0x19d255dc3c50835 0x38c03d4abd8aca 0x2b0609d8174957f)) (q (w 0x1392561c1610a4d 0x19b21ddc4e90776 0x1232323c11d0c8e 0x2afc246466d820e) (w 0x4742008a7c958b 0x29f627284e301ee 0x2b1e24a806d0865 0xd4a564c65900e1)))) (q (q (q (w 0x119c4fc4acb86d2 0x11ec36149f9812e 0x2b364a186b88d87 0x20ba028c05114e1) (w 0x215c1104a718846 0x2b3e230844490af 0x2b46210845d0881 0x2b4e08c80df09c9)) (q (w 0xf0620083c10b49 0x1902566cacd0719 0x19d44374ad58c76 0x9cc08d83208ceb) (w 0x7340e8817695af 0x2b6629485ee83a3 0x114a56dc0270d91 0x1692007c013001e))) (q (q (w 0x12f40234add8e2e 0x128422244bd8982 0x184c45744c18846 0x25fc44a822095bf) (w 0x81c2e2489580d6 0x2b861aa844092ff 0x1482571c46b115d 0x17345224ae58afa)) (q (w 0xb0c134855e948b 0x2b9e03082208abf 0x2ba60af828b0329 0x2bae11f81cf0481) (w 0x18c576c49311a1 0x2bbe140824680c7 0x272551c4ff1545 0x4dc4344af1861a)))))) (q (q (q (q (q (w 0x2bce43887e490d3 0x49a57ac3050565 0xed424641278206 0xbac1764af7957e) (w 0xc8a575c23f15d6 0x1c5a08ac2c7022a 0x2b842834af99222 0x4ec4d84ae18b96)) (q (w 0x169445a85d69363 0x8f407d86a2916b 0x228443385150482 0x288c0a786f50586) (w 0x6dc15d46a38d36 0x22c3cf4afb856a 0x22ee45d821e95fb 0x2bfe39d8a150a0d))) (q (q (w 0x1232580c36f1319 0xdc442d4b03819e 0x2c1e29a83a6960b 0x5dc05583190485) (w 0x1b84340864f0d3e 0xdbc00b898d0dba 0x145a0bbc14f0116 0x193e22983199386)) (q (w 0x1b86018802f0add 0x1422584c0770461 0xb142fc4b0b827a 0x40c0954b0d8aca) (w 0x2c461ad886a961f 0x21dc09e813700da 0x27f42fc4b138862 0x180258ac2c309d6)))) (q (q (q (w 0x2c661738b178b1e 0x46c4bb893309c9 0x31407f812a9637 0xb0c4fb4b1d8192) (w 0x2c7e161889a93ef 0x17b20b9c1f102e5 0x2c8e2338b218542 0x1a4609d86910445)) (q (w 0x2c960868107056d 0x88a593c13b1369 0x6842a84b29885e 0x7b40e985a69657) (w 0x22561388894965b 0x175a597c1db0419 0x1a8416648f591ea 0x219c1204b318c86))) (q (q (w 0x1a7e34f82409667 0x114a59ac4230891 0x2ce62ec8b37938a 0x17c259dc1630a41) (w 0x1a4259ec6110a6a 0x124c369469180d6 0x17ba59fc2c300d6 0x3fc04f4b418a62)) (q (w 0x27164e289729687 0xc42160c2c11551 0x6842ab4aa983ce 0x2d1e0d082ba968b) (w 0xc725a4c15d0a49 0xafe15f821f0356 0xc725a5c60f1231 0x4bc10f4b4d8392))))) (q (q (q (q (w 0x2d360e78b4c969f 0x2d4630582fb0c01 0x153a5a9c097124d 0x14c45744b5587ea) (w 0x2d5e249843095d3 0x17b25acc36f0c9d 0x1bc25adc46b0c0a 0x5240ca4b5d8be6)) (q (w 0x26604c824e96bf 0x260a5b0c2c311a9 0x272464c3591192 0xb2446a4983820a) (w 0x13fc2c98b2a96c7 0x13de27b839e96cb 0x17c2571c61315c5 0x1ac4644b678a6e))) (q (q (w 0x2da623a8a849193 0x2dae29a84750bd1 0x9325b6c08b014d 0x88a5b7c2fb0506) (w 0xbbc3794b71826e 0x4cc43546f38506 0x5c40544b738272 0x2dde044845096eb)) (q (w 0x17e2434c35b10d1 0x163c2934b798586 0x96446a4b7b89fe 0x2dfe0da81a296fb) (w 0x1a8a5c0c47100f5 0x29fc03d46a384aa 0x1e0a5c1c5cf0892 0x27c445a4b858e72)))) (q (q (q (w 0x227419c88490c3e 0x110403d8473017a 0x2a4424987730892 0x173c5c287850806) (w 0x1540158029005a 0x212610884df00ae 0x21242ac85550f05 0xac415687650b9a)) (q (w 0x12344f589d70556 0xdfc3b784d70eea 0xec01f85cf06ee 0xd141b484df0476) (w 0x108c3bc42ad8696 0xf401d803f1093 0x275e1078970913b 0x1ac43108b710ec6))) (q (q (w 0x1d144e783bf06ba 0x1c9448a842d0ea2 0x28426f84830706 0x1d94042844d0ba6) (w 0x243402f80a70116 0x1e0c08d85d90e5a 0x1ac61aa84410892 0x192a4f5c13d16c5)) (q (w 0x179c0c74b6383de 0x2e1602b80530326 0xe8a5c3c0ed00f5 0x12542724b89869a) (w 0x94c11e4b8b8232 0x2e2c4998432971b 0x1e406a493380da 0x2d741608868971f))))))))) (q (q (q (q (q (q (q (q (w 0xb0c5bc887711aa 0x245447488bf04d6 0x2d761bb851e8583 0x2e00580090a1d) (w 0x149c0b1852d0ae1 0x29141e4834b0a3e 0x143e27f820f0422 0x23c204dc10b0135)) (q (w 0xbf430048f18c0e 0x148a5c9c59b1723 0x158c4d04b9586ee 0x2e5e0ae85209343) (w 0x38406a4b998a5a 0xf5407880349737 0x108422f8440973b 0xa5c14c8020973f))) (q (q (w 0x2e8e31487129743 0xd25d2c1c30069 0x2e925d3c2d505ae 0x2e96119822f01da) (w 0x92e12588e50491 0x239645f84931625 0xbb409986371559 0x14541b781d3160a)) (q (w 0x3ec39588930d02 0x904046808b047a 0x17aa0e9c72310ce 0xce2556c5370516) (w 0xad4070814302f6 0xbbc13d8237048e 0x38c42f4b13805e 0x290a589c2ef1626)))) (q (q (q (w 0xe9a521c05700aa 0x11125d4c3a5068a 0x2a4c2ec4bab80ee 0x2eb604f80c69527) (w 0x1de25d7c3691545 0xf401d803f0972 0xbd41714bb18f16 0x244436c4bb38682)) (q (w 0x26f438089e0976b 0x1db43b085410eca 0x168414982970502 0x1544be49e18efe) (w 0xb0c10f497d80ae 0x16402b8a12976f 0x2ee624988c69427 0xd642d28af90a0d))) (q (q (w 0x17840cc4af98806 0x156c3114bbb8bca 0x2b6e56d8406977b 0xb0c1104bbf81b2) (w 0x27164e285d49783 0x17525e1c2cb11a9 0x61412448ad915a 0x4440554bc5849e)) (q (w 0x740564bc7810e 0x2f2e1418a3c9793 0x1ae25e6c42b0ba1 0x1da24a2c36f128a) (w 0x16144f34bcf860a 0x23da4f3c05900ae 0x59412648f7860a 0x15840f785a697a3))))) (q (q (q (q (w 0x2d8e0f68b6297a7 0x7d25eac2ef1485 0x1dc3b146278c4e 0x63a5ebc05f0442) (w 0x294a5ecc53102d2 0x9d42eb4bdb8426 0x1e14294897a97bb 0x83c5774bdf8ab6)) (q (w 0x2f862778a1c95df 0x22b25f1c269167d 0xef42754be58276 0xd6c3784be78786) (w 0x2c1c1a283a497d3 0x2fae2398ad8960f 0x5e455385051359 0x1bbc33f86bd1186))) (q (q (w 0x7c420184e90dda 0x5e600b82730236 0x111233fc20f0ba1 0x4c44aa4bed884a) (w 0x2f5613d8bd497df 0x8fa5f8c5d50f0d 0x3240408bd71406 0x15c02a8053018e)) (q (w 0xa0c17783389407 0x1e1a5f9c05700aa 0x9943b6876111e2 0x149a5fac25d04c2) (w 0xddc277878b0c9a 0x83c51e4bf78292 0x1d843b6876305f6 0x94413c827704e2)))) (q (q (q (w 0x17c15e8230947b 0x243431980a7063e 0x176408d872d0e5e 0x91c17382fb0eda) (w 0x524466827d0102 0x1e2c51e8bb10efa 0x2742138be0919b 0x1da415e82b501aa)) (q (w 0x28401d8029063e 0x2f3c5d8877d0236 0x4f42854be18f16 0x13a41dd838b0c82) (w 0x2ec43be80490e8a 0x2f840e781590cee 0x93c04080ab0ffa 0x24342a38633179e))) (q (q (w 0x1c94396872f1222 0x524288811b0bbe 0x1dbc11c8bb10efa 0x2ae43c58a3d17ee) (w 0xf401d8761119a 0xbec4b64159807e 0x5243c581590eda 0x84c3b441598ec2)) (q (w 0x93a0acc159039f 0x2ac04081cf179e 0x46c2ef872d121a 0x28f45d8877d0292) (w 0x1dbc0ac80170f16 0x2f6c04e43bb97ee 0xec01482b501aa 0x1e2c17d824f09de)))))) (q (q (q (q (q (w 0x23b450385088cef 0x24443b48677065e 0x9ec55c813b0142 0x5243c582fb048e) (w 0xf401d83bb0eda 0x28f44678159007e 0xd1429343bb8f16 0x1a443b984490c9a)) (q (w 0x173c1078ab900f6 0xfc51e81590776 0x13bc01e803b0052 0x1e2c0508bb10efa) (w 0x2fdc3b781490476 0x1c642ad8a1e82b3 0x1e1420183910d7a 0x149c29083690a52))) (q (q (w 0x2ec43be814909de 0x5c3c588fb0eda 0x5643c3871d0ec2 0x1e2c3268bf70ede) (w 0xeee326878a82b3 0x176400b89f50f0d 0x2fd435e89070722 0xda429081590eca)) (q (w 0x13bc3c583bb0a4e 0x2fdc3b784030292 0x25c233bcbb10efa 0x5b45558773055a) (w 0x1dbc20185270b5a 0x14c43b08bb10efa 0x1e2c0a484ef0a42 0x1aec488878317be)))) (q (q (q (w 0x14c43b080170722 0xeec29383690a42 0x1dbc201814909de 0x1c645d8877d17ee) (w 0x15ea0b6c7850cee 0x29427442ad9746 0xab2052cbb10efa 0x142233bc7510092)) (q (w 0xdfc3ba412f825e 0x17643918943131a 0x2fd40b687870d23 0x149c1b481590eca) (w 0x1e2c0a484ef0776 0x1aee1a5854e82db 0x44408b867510b1 0x24443a880490e8a))) (q (q (w 0x2ec43be85db0e4a 0x21c041885a8ceb 0x1af63a880490e8a 0x1db42ac860b0b89) (w 0x1af4055811b0cea 0x24341c883f907fe 0x176c395872d0d7e 0x1e1c0a5814d002e)) (q (w 0x5b429685290ec2 0xeec293852106d2 0x524277805900ae 0x2ec43be8bf70ede) (w 0x1e2c0ac876517ea 0x53630189e68297 0x1a420acc87b0f05 0x1d8a0b6c36904f2))))) (q (q (q (q (w 0x5d444e813b0cfe 0x13bc2ed872b0d02 0xe3a1ddc3590ee6 0x5b43b283bb1156) (w 0x5c13c814b06d2 0x83c212815882db 0x25d409d87730ec6 0x1d842e285590a12)) (q (w 0x1e2c2c285c70a5a 0x22dc0b1805700b2 0x1d8413c816d0a4e 0x15c01e85c70a5a) (w 0x1e1c2c284ef00b2 0x221a0acc78b029a 0x2ec43be816d8926 0x844212887a8777))) (q (q (w 0xeec3b987690f06 0x5c0ba813b0ec6 0x1a0439288bf0296 0x1db413b85df0e56) (w 0x1e2c0a687870c16 0x262428443bb82b2 0x19fe44e887a8ceb 0x143c33f816d0ee5)) (q (w 0x14240988199054e 0x170c4c5892512f6 0x22fc1dd87610a5a 0x9dc2ef87251222) (w 0x1e1c0ac860b0eda 0xf40158585029a 0x13bc02c805700a6 0x2ec43be878b0142)))) (q (q (q (w 0x147c35d8782829b 0x1cac46185a50ae6 0x100c277854b0bbe 0xb42b88bb10efa) (w 0x5343c2855b0056 0xf7c5e3867682b3 0xeee5d8877d0722 0x151c1dd80a50481)) (q (w 0x1cb435f8867121a 0x2fd42ec872b0e46 0x100c0a585110f16 0x5343c28bb10efa) (w 0x149c22b809c814b 0x13bc01d815f16de 0x734052414b8b1e 0x1cac46188b50b5a))) (q (q (w 0x52c3b28bf50bb2 0x1df420180a10f16 0x15143c2855b1762 0x174c1c1814d02b2) (w 0x151c27440a58f06 0x9dc52585de8297 0x100c052876d0236 0x2ec43be814d0f0a)) (q (w 0x566508878a814b 0x1e2c3038b170f05 0x566052878702b2 0xeee5d881790ef9) (w 0x163c2a7834b0a3d 0x14c42b8878309de 0x5643b683bb0ec2 0x5343c280a50f0e))))))) (q (q (q (q (q (q (w 0xb63c5802b005a 0x1ec299820f02c5 0x25c4224851f0c92 0xa4212836106ee) (w 0x8ec05084ef007a 0x1e2c2c7802d0ede 0x13bc5ae40a58f06 0xb43b7852f029b)) (q (w 0x5320acc78b0c9a 0xb43b7878b0c9a 0x23440348b72829b 0x2d5c1ad895500c6) (w 0x1243a284930ab6 0x22fc05287730ea2 0x14ac3c285d90e4a 0x534299876104f2))) (q (q (w 0x5643c3802d0ede 0x1dd2016cbb10efa 0x2961b48063889e 0x124431c81111791) (w 0x1a6c284813d1262 0x22fc3a880490e8a 0x1ac5b8872d121a 0x1df42ea8725122a)) (q (w 0xff40e4814d9762 0x230c4ba85a50b4e 0x175439588930a2a 0xb43bf8bb10efa) (w 0xb401e816882b3 0x1dcc03d8bec88af 0x2e1429d876f06b2 0x15c02980290326)))) (q (q (q (w 0x115e14584568923 0x152e09887290ed1 0xdbc28b814b0e11 0x26543b787750806) (w 0x17ac2f681490a76 0x15c0298297031e 0x24120a5cbb10efa 0xaf44cb84331256)) (q (w 0x1dcc4cc835b0926 0x17ac2f6854108de 0xb40508bb10efa 0xda432746498b42) (w 0x179c3ba83a10116 0x1dfc02c8053132a 0x2b5a326c355005a 0x180438582e70c66))) (q (q (w 0x27841b485730a2e 0x1dbc32683a7073e 0xa043b2814f0776 0x7c455e81330c92) (w 0x1db408d814b0ec2 0x1df402c80530a96 0xd5447e81311762 0xb43bf855b0a0e)) (q (w 0x2904435414b8f16 0x1d1413482c315ce 0x1db21ddc7510092 0x22741dd85d11706) (w 0xdbc28b8703122a 0x1dbc23f87751342 0x17ac2f6853b132a 0x1d84248814908ae))))) (q (q (q (q (w 0x2ae434d813d026e 0xa401f823b0296 0x284277803d0076 0xd5447e81311762) (w 0xb43bf855b0a0e 0x1a142bb81f28297 0x100c4d6886f116a 0x1df402487451342)) (q (w 0xd7222bc55b1762 0x141c2bb8575029a 0x1244f580270d6e 0x24541388a410e8a) (w 0xb43bf85d50e4a 0x5641ae414d8ab6 0x1d1401386b7029a 0x27ac2ad85070092))) (q (q (w 0x1c9448a82711482 0xaf44be40278baa 0x9c1df85f90ed2 0x141c3c5876d08ae) (w 0x1a6c4f5872b1186 0x24541388a410ab6 0x1dfc2ea872511d2 0xf401d8ab9005a)) (q (w 0x125c1dd414d807e 0x27ac09b814d16f2 0xec01f8ab904e2 0x23a42ad88fd007a) (w 0x1df42ea8725122a 0x29943be414d9762 0x1ac43ba41599762 0x1dcc3bc8ad10846)))) (q (q (q (w 0xec01f848f0926 0xd545d8877d007a 0x5643b789cf04ee 0x1df42ad85070236) (w 0x5660a587871762 0x24b422bc9c10ec9 0x28401d8775013a 0x152e2ea87231286)) (q (w 0x5643b687790992 0xfc0a58787029a 0x52e3c5803d0076 0xe0c013854b0ec5) (w 0x108c22084c90906 0x124c24b87730ef2 0xf401d803f091e 0xd545d8877d0142))) (q (q (w 0x181c3c3855b0a0e 0x115a013c14b0f16 0x26343b2414d97e6 0x1d8c3b78bd506de) (w 0x1d8429f813b0742 0x14c3ba80a5029a 0x250c1aa85a100b2 0x1dfc3c385d50e46)) (q (w 0x1de43b484c9005a 0x23a401385f9057a 0x181c3c385d50e4a 0x1e2c01e803b007e) (w 0x52c2ad850711fa 0x1dbc1ba839e804f 0x26545cf87731772 0x2ec43be805900a6)))))) (q (q (q (q (q (w 0x28e20a6c23b06aa 0x115e2e78159913a 0xe843b281770edd 0x9cc22b85e30502) (w 0x5de050805900a6 0x5dc3b0829702b1 0x1dca0acc5cf0142 0x14ec3b78359113a)) (q (w 0x1dbc0458b5882ef 0x5dc4d583a10eca 0x1a6c3b084910292 0xec01f81591572) (w 0x28402c8053007a 0x8ec3b683550262 0x9c30f814d0eea 0x23f4283814b0b42))) (q (q (w 0x2ec4016877f0ab6 0x8443b4414d869a 0x5de09d876302b3 0x115e02b80531775) (w 0x2ee43b7853b074d 0x1d8422b84410ee6 0x8ec0a685d102ee 0x14c0a580270c3e)) (q (w 0x1df42d084ef00b2 0xd5447e81311762 0xb32013c55b0a0e 0x1a432186a1139e) (w 0xd6c0d7843312ee 0x1d1428485070bf2 0x23a445f84930092 0x2ec43be85d50e4a)))) (q (q (q (w 0x1a603488d08297 0x273c3b6414d84ee 0x1e1c0a58a130c16 0x124c01387850f16) (w 0x52e3b98bb10efa 0x15c2e3857f12c9 0x25e20bbc78b00b2 0x180c50981770a6a)) (q (w 0x9c3c2878b0296 0xbd4300414b8ee6 0x12462bf860b059b 0x21bc0e5868503e9) (w 0x7d22a5c31f0646 0x192618f83230396 0x4ec1618a410a95 0x159408d80490e8a))) (q (q (w 0x1c9448a82770ac6 0x1df42ea872f0c66 0x284c30187871762 0x193601387850f16) (w 0x1d8c4b882110345 0xac2ac85510c9a 0x15fc0a584ef007a 0x9c3c2878b0f06)) (q (w 0x1cfc2a384e48c9b 0x19de5d8877d16f2 0x192435584550775 0x125c24c886f0d0a) (w 0x4dc13482c30cee 0x56455c813b027a 0x1d1401f864d0ba2 0x13bc024803d0076))))) (q (q (q (q (w 0x22745d8877d0236 0x26321ddc0270296 0xb3c4be464d86e2 0x1e1430586778ed2) (w 0x1e2c1dd876d004e 0x25f415e8ae68cff 0x290431e87690c42 0x9c44d08725122a)) (q (w 0x14e43c3876f0baa 0x4f409b87610a6e 0x5dc33f8ab90276 0xfc1dd876d0c16) (w 0x12401e803b0e8a 0x9c3c2878b0ea2 0x1e2c509850882ef 0x1db413b8b608777))) (q (q (w 0x1a4610885d08cff 0x13bc33f8763113a 0xeec30586030f0e 0x1e2c0bb80270f0a) (w 0x15fc2a881a30296 0x1e1c4aa85590f06 0x1e140bb83bb0c06 0x13bc01e802b004e)) (q (w 0x21243b940278f16 0xf401d803f0926 0x1de20a5cbb10efa 0x5640bbc5d10856) (w 0x13bc01e803b007e 0x17c22b84448777 0x8843b087730262 0x288c59f814b043e)))) (q (q (q (w 0x2ae413482c316f2 0x1e143b6855b0776 0x1e1c11d86030c0e 0xf401d803f0baa) (w 0x1a4c3c58bb10efa 0x222c39e872b0dfe 0x156c35143bb804e 0xa743c2876108af)) (q (w 0x1d941a086010afe 0xb8c47d82f50f06 0x124015802905ca 0xeec3a8805700aa) (w 0x222c39585d50f0e 0x1e2c016877f004e 0xfc01e803b1572 0x15cc582886085c7))) (q (q (w 0x17c51386010eea 0xb9c0e582eb026e 0x2b9c10f82210ee6 0xb0c59f86d70646) (w 0x1d144be876d0236 0x1a4c37a87510092 0x8ec1dd86ff0c66 0x222c39585d50f0e)) (q (w 0x1df4016877f004e 0x2ae4171878b1762 0xb601f803d0076 0x1e2c2ad8a130f09) (w 0x1d9412b802c8477 0x174410882131572 0xfc2fc814b0ed2 0x1cf4277803d0076)))))))) (q (q (q (q (q (q (q (w 0xeec11d80271116 0x25f44e4876c805b 0x1bf42a385f70ed2 0x1e2c5d8877d004e) (w 0x9e01682bd0776 0x16aa016cbd70891 0xb8e14a847100ee 0x1a6a1ddc8bf0861)) (q (w 0xd0a33fc9110476 0x15401580291766 0x19fc467402980ae 0x1d7c014829b0ec2) (w 0xec55c8743004e 0x19fe3c5803f007a 0x16c23084510ee9 0xd5402f80710886))) (q (q (w 0x141c11087730cb6 0x125c24c814b0c86 0x2de409e848f0926 0x23a448a89430a12) (w 0x175439287231222 0x1d0c33f876d0586 0xec3a2803f1572 0x1d7c3c58049007a)) (q (w 0x2ec43be823b004e 0x1dfc4d286008cff 0x5243c589a9060a 0x1a860298057031e) (w 0x17c03b8aed0ee5 0x1d941208081017e 0x4c40c781490d42 0x15c02a80530a12)))) (q (q (q (w 0xa545d8877d0476 0x219c3b480270ebe 0x1cac39189111126 0x1a82351c5df0e4a) (w 0x1cac449876917de 0x1a8c12f87650baa 0x8ec013875f052a 0x5242b989a28d43)) (q (w 0xc141238601162e 0x2c6411e46a38f16 0x18a0b3c14902ce 0x163c29383690992) (w 0x74c4c0406389de 0x53c28a88b107be 0x1d940b380630efe 0xfc3c187790d46))) (q (q (w 0x12401e803b0e8a 0x1a843b082750ea2 0x250c433872b1126 0x1da4108878b0e46) (w 0x74c4c087788d47 0xf401d8745007e 0xf7c3c587510092 0x53c39588930a2a)) (q (w 0x18a0e9c14f1162 0x1dfc3c1877902ce 0x1a8c13f876503a6 0x1d7c01e803b007e) (w 0x1a843b08275004e 0x1e2c391894310ce 0x1a843b082750bbe 0x1e2c33f86770eda))))) (q (q (q (q (w 0x21940cc40638f0e 0x1d7c02b8053052a 0x2cea0b3c911004e 0x1d840e9877f0b0a) (w 0xf4161876302ce 0x8e42ea872509de 0x182c3b6878704be 0xb20e9c78b00c6)) (q (w 0x52c283877306aa 0x74c2fc848f0926 0x1d7c5d8877d04be 0x24544748911004e) (w 0x182c3b685d50e4a 0xb63c3878b00c6 0x59c14481470331 0x1d7c02b80530056))) (q (q (w 0x2ebc2294167804e 0x25c3c1877502ca 0x9fc12482470102 0x1d8413a8b270ec6) (w 0x1d94109830502ce 0x1d7c01e8769005a 0x1c8c4a18725004e 0x18c305876d0baa)) (q (w 0x170a016c7870f16 0x16402b8559141e 0x16ba016c02d0f16 0xfc3c18779076a) (w 0xb4277803d0076 0x2c9c3b0402d80c6 0xb6016878482cf 0xa443b482f51485)))) (q (q (q (w 0x187c013875f0f16 0x18c5d8802d0b42 0x1d944a58a0283a7 0x9c3af88dd08c2) (w 0x88402d80708cef 0xe7a33fc2590482 0x26a429e80a508e2 0x52433b867f0eca)) (q (w 0xd5432d8199031e 0x141c3b986430ec2 0x52c098813b027a 0x123c24984970932) (w 0x219c4a185f90a12 0x1c8c48888e9122a 0xce415e8bf10e4a 0x1243a2876905ea))) (q (q (w 0x16402b805500a6 0x9c3af878b0efa 0x168430f855b0f0e 0x2ae40318bb1005a) (w 0xfc01e803b03a6 0x94414d81668093 0x187c0e98ab90092 0xfc01685a10ab6)) (q (w 0x1d7c5d8803d0076 0xb60318787004e 0xf41508bd90331 0x9c3af805700a6) (w 0x288c3b04049805a 0x94c16181470092 0x2ae40e787650056 0xae01f803d0076)))))) (q (q (q (q (q (w 0xac3b6829f0051 0x9c3af878b0476 0x156c0154027805a 0x180c30387850eda) (w 0x564016878b004e 0xec01f8176804f 0x9e01384ef007a 0x1c2a014c60714fd)) (q (w 0xa54119402b8d3e 0x95c110402d80ee 0xc14123403b80d6 0x44c4c7403d8426) (w 0x126129821e807f 0x9c48e40538586 0x11e013804680ab 0x7740d1405792b2))) (q (q (w 0x18e1098af480b3 0x2942052c5891731 0xd24398414b87ea 0x59e026864682b3) (w 0x2c9a0bbc257137d 0x4c58241cf84de 0x8ee004886883a7 0x29f2004c00916e5)) (q (w 0x1c47244ef9506 0x9c07180348b13 0x19de0138a668c8f 0x65a33fc1e5008d) (w 0x7c0cc469f803e 0x1a8e09888fc8d43 0xd642018acd12e5 0x165c30046b186de)))) (q (q (q (w 0x59235dc30b0d6f 0x3b417246bd8516 0x1c260ad824681db 0x1c2e1f183c50839) (w 0x1f1238ecab71049 0x156c3f547318a26 0x1d1601784b28e87 0x1d9c3e7875308ad)) (q (w 0x1d463f587a50fce 0xa7c14e8021160d 0x14d420c8475167a 0x270c28a475f804e) (w 0x1e3c3d0814f1382 0xa1c14f829d0f6e 0xf8e1f18aba8ec3 0x18c23b1c2a10b55))) (q (q (w 0x14e42e446318102 0x18f459682ec8ecb 0xb140f7831c8ed3 0x53c0a9813e8edb) (w 0x1dce1fe85a48edf 0x1a7a3bac57703a5 0x33c15c469f8a72 0x1dfe29885208efb)) (q (w 0x1e0e14e861116cd 0x18043c2c1df0345 0x1e2e3c285528f0f 0x15542a781e10345) (w 0x1ede215882e8347 0x9c25584ad0069 0x1e8c0f281628957 0x1f162e684ad8a46))))) (q (q (q (q (w 0x2b6a1c4c10d0711 0x19aa424c4e315a6 0x28c08e806f0caa 0x10cc2728ab301b2) (w 0x70c0e08236823b 0xb8607882e08cab 0x93a335c027174d 0x21f2430c6010cfe)) (q (w 0x6fc0a34869804e 0x2c242e7844490fb 0x227603b80e901d6 0x22ae2108461088d) (w 0x9c25484a70069 0xd60138034916f 0x8a1f9c02707e5 0x9c0104023804e))) (q (q (w 0x227e013889e8043 0x21d219ac0270669 0x9c52f4875804e 0x12f601384bc919b) (w 0x2e82467c0271749 0x9c5ce48dd804e 0x23961778246804f 0x23ee11789ef0469)) (q (w 0x247621084231035 0x24ae16982d10069 0x142498c59b0c01 0x227c492494b930a) (w 0x25b404985cd10a2 0x21460af82fb16de 0x227e23785351475 0x1f42093c12709f9)))) (q (q (q (w 0x1e4227ec27704ca 0x13f627e879504be 0x14ec237828b0bdd 0x25663088a2a8fa3) (w 0xd202cc6a500b1 0x7124b2c2db05b2 0x8c24bac5bb0b62 0x162c023497780e6)) (q (w 0x17522c5ca2f0c02 0xbfc3004979966e 0x16642cd804692f7 0x584185824692fb) (w 0x11b425584449303 0x6ee0dd820c8957 0x5c2ef890f0151 0xbc0a1490f84f2))) (q (q (w 0x1c224c5ca3900fa 0x4a24c7c20f04fa 0xed40d142db85b6 0x19c63388640932b) (w 0x171c2df81bd0415 0x164c2c88046837b 0xbe417b80468417 0x26660f38046932f)) (q (w 0xcfa4d1c10d07ea 0xbbc15a49a594d2 0x26ae1bf85269353 0x2624dfc2c3063d) (w 0x14044d54099861a 0x110204cc09912fa 0x1ea186c4490166 0x2624e1c4470e66))))))) (q (q (q (q (q (q (w 0x17344d5409982c2 0xe8204cc1610132 0x1dc45549ab868e 0x36606c81669157) (w 0x8ca0b3c141046d 0x25944bb49e18b9a 0xf141a94977806a 0x8824f3c35f0742)) (q (w 0x112402f88a5914a 0x108c1a3848c93df 0x824296819693eb 0x281e2ad89549407) (w 0x27a088c11109c9 0x41415d4a0f820a 0x19ac3be4a118212 0x15442b383350efb))) (q (q (w 0xec44664a138422 0x84455f4a2b806a 0x28f62ea88469473 0x1ec442181cf0f91) (w 0x290e24986f09087 0x292e41b8b571031 0x20ec3e684570fb1 0x29463c4875d0f6a)) (q (w 0x1ed252fc1cf0f99 0x29963e6884717ca 0x211c40c8a43106d 0x299e1488b089487) (w 0xcae196832b0b89 0x142c3e3813b0f5d 0x2aae4b9881e94fb 0x1fa566c27b045d)))) (q (q (q (w 0x2b6e06280c701ce 0x20221cdc39b0889 0x24a6411883b1252 0x1712576c0e301a5) (w 0x77c2a84af58c2a 0x2f743fd4b0583ce 0xc1c4204b078f6a 0x2cde27e85d69633)) (q (w 0x1fa259fc2c31445 0x13340234b199632 0x2c64420810d16b3 0x2aae55588389633) (w 0xf2c20d4b5d900a 0x131c0234b618732 0x22be30888ae96cf 0x1f3249fc93f1075))) (q (q (w 0xc3a5b7c7d904b2 0x2dbc2eb4b71808a 0x29e43c54b73908e 0xd240a5478b83ce) (w 0xd1c086878b008e 0xabc246414b9632 0xabe2a785530b96 0x21123c5c3f5008d)) (q (w 0x19ac11a4b1994a2 0x175421888169707 0x1bf444588cb0e56 0x2e664b28230970b) (w 0x2e763d3878d0ff1 0x1ee25d0c595008d 0x3c411a47518ea2 0x9fc03e4ba381de))))) (q (q (q (q (w 0xd25d2c235045e 0x2c6c3cf4ba7894a 0x20dc40c87cd0ff6 0x153c1fa859e975f) (w 0x434023459f890a 0x2e0e1088b829763 0x2102446c88d0bad 0x10e44224bb389fe)) (q (w 0x2eee0cf85548873 0x21045e3c30716b1 0x2154086878a9793 0x7123c5c349160a) (w 0x512582c1df03b2 0xc040234bcf8422 0x4345e44bd58606 0x11a0a5c14b0f16))) (q (q (w 0x8042e2478b899e 0x3245a180c49793 0x2bb60838aec9687 0x2f5e3f089730fcd) (w 0x175439189430fba 0x2bb6576848c97b3 0xcea5edc623107d 0xd545ed4bdd83fa)) (q (w 0x5742934bdb9416 0xa2404e4bdf8b36 0x11c0ad8247049e 0x2f863a185f88513) (w 0x15525f2c59714f1 0x4fa5f6c54f03c2 0x2a0c3bd46718ce2 0x207c4e0879c8ef7)))) (q (q (q (w 0x2fc633f824c97df 0x8ba5f9c0e501a5 0x1fea5fac20f04fa 0x2d525fbc7cd04d6) (w 0x7e40e24b558766 0x1f9424987de83f3 0x2fee02f823497f3 0x2d5c4094bfd857a)) (q (w 0x36c1914bff9062 0x30062368baa81b7 0x2c612380b1049d 0x91a601c4931065) (w 0x2bb42224c0582c2 0x1362604c423180f 0x15fc51544d9808a 0x205c24988349457))) (q (q (w 0x20d628588ad170a 0x2e1639288bf17fd 0x21c4605c4931025 0x141c445873d0bf2) (w 0x12e44204c0d9416 0x8441678a66981f 0x304e4a18b5c9823 0x7a2601cc031029)) (q (w 0xfd42934c1582fe 0x4ec5be4c1787e2 0x20fc3e387af0fae 0x16343058bc89833) (w 0x1734245854c9793 0x29d63018a748a9b 0x11a60dc603145d 0x10ac3368b5517da)))))) (q (q (q (w 0x66c60a81c4983b 0x20144318aaa982b 0x7e60cd81f890c7 0x2102555cbcf0565) (w 0x307e1a38349183a 0x1c8c4a18bef0fad 0x308615585d097df 0x150c01a81f7182a)) (q (w 0x16341a4836106c6 0x7ec61081c49847 0x20fa612c0350336 0x4c4612835f10c6) (w 0xd241aa8c23106a 0x2aae5558974906b 0xd241b180351842 0xd1c215848d019e))) (q (q (w 0x1752610c52d11da 0x2c7c3fc4b85970a 0x201c40b87b30f96 0x1fc0608b9d170a) (w 0x174423e80250422 0x7740b08a0f1842 0x20d4295852d0a4e 0xd545e4858d161e)) (q (w 0x11c5b083450296 0x132425c866d099a 0x33c1a48c1d183e 0x2f6c2158347091a) (w 0x1ece1a38349183a 0x0 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1769933346462285828),(4,22971103372340579086237702),(5,23891640325),(7,22951944199),(12,145138219417609),(13,145140366901257),(14,145140367032329),(16,11275534473),(17,13423018121),(18,13423149193),(19,130306960498860),(20,1148554808472903833),(21,1616823056242884630),(22,7859128224800700661913),(26,13691617436),(28,14942214005766452543494),(29,11363577188362450542617),(30,1148520721666203814),(31,16118471665027722502496899308154044420),(35,13825851550),(36,11363487116369903132708),(37,8892375605649576738984),(40,2292152470062705267505270049783812),(41,1387144423049437220),(42,113262516822174),(43,71939646596776409353797790),(44,71939757254709658328064167),(46,1950072933779144723),(49,1148521271623344298),(52,4464526443736432091161),(55,10182836931263069331474),(56,10182981046451145187346),(72,1582161660512826952449269436645382),(76,9408911461311208415407),(77,12215058583),(82,1085494518957334697),(88,7010587004609114611861),(108,193137990638882247014325854214),(109,96717496956335008839499805),(118,864795044384964757),(136,1585320401322631193),(138,11806208971939439157273),(142,479174404017760615127691360377605162516503),(147,633893310309008307953239031960),(148,1008894837821505688),(149,1008911880453079196),(150,1008911880453079192),(151,195720317820963),(159,10773132750418941878306),(165,129757070532799),(166,4464526443737036070937),(171,10847144907794660253730),(172,1080994768224952517),(179,6936804533563641110676),(182,186923486978121),(183,693263348474096233524249149460),(185,89464679908407982143356964),(187,3210116307782828728345),(188,4169401049958750429209),(209,8707921672961711882412),(214,954869236425367636),(221,1080961229026295973),(222,633898146676441610717519790248),(231,66527701671977),(232,10920972421984172711944),(233,2089303612203088261587729672962052),(249,11215908654132681343016),(250,11216124826914795126824),(252,71333744647255119222907044),(261,131407411994782),(262,1080961229026328744),(285,210470662604424519479910858758),(293,8486331036855090610326),(324,64685132263725575643144350),(342,33551454981403058062360582),(343,589330793994158900944882360507),(351,96725429056287803458363437),(352,8458064414020683719204644927356932),(358,1153061708312879291),(365,67706967192911531851628696),(366,105565801365684),(367,20737523748),(368,995401083450245292),(369,7859218298442515480729),(374,14351918195407746891782),(390,8117526774614708134039),(396,188573156950054),(404,9482495752530923241638),(405,72846562344924367744917689),(410,132507057873052),(430,1459212463857270853),(452,103366643826847),(461,70428046519326764470673556),(477,229254349103172),(480,13577312605487772573765),(496,15495760461860801429574),(497,123159329726664),(505,131404995747998),(514,12396644407632502292552),(515,12396716465226540220488),(525,1008921229322191048),(526,1080987069898670284),(527,1080987069898670280),(538,66526158290964),(539,1531274456545697812),(540,195730117361732),(554,3449141),(555,34155954681119577668190214),(584,1148550411902787771),(597,8301994215350193037460),(598,8560329705973257519272),(600,207265190346812),(606,15101255854),(608,1013430327178862740),(618,139653010899158),(620,139653010866351),(630,544994934714236984),(631,58488323967009686323121741706379321348),(635,68010047252095123510796424),(638,864791194214801465),(647,589331096225663323305812541612),(675,3514721),(677,3568271690894264748228015965825468779053842436),(678,8670992152169050259643),(687,1896051180807946265),(693,16108069098),(694,71637525772793750729613466),(708,1032471312351318007676605169670),(709,9445881516148173267102),(719,5152326321881675633144492145205422),(725,65289410679062857581273236),(727,9482711950605160300746),(750,206716306726967),(784,1751918947952803844),(785,8121057348),(786,3121495),(787,2271818057305997054198241195851780),(788,15089787958356128956422),(789,60480052453446),(790,60480052453449),(791,22952468567),(792,83021248782392),(793,3547457),(794,14610172612439680614406),(797,3252489),(798,14315015698961427202052),(799,11437373172956055117849),(800,14610163604140780027908),(801,14794631044877875544068),(802,14942204997467551956996),(803,112161730027669),(804,6491123774564741343056225133461536),(805,1582216129875072045039775274549252),(806,12618036865013010325529),(807,463918595072901142),(808,3186983),(809,869297544769216676),(810,1067454278904684692),(811,3219749),(812,3252501),(814,3187055),(817,3449113),(819,1153054011328946352),(820,3219805),(821,112162871140533),(822,990912328639266975),(824,1541591888941272553707278082113540),(825,3350823),(826,107606204348333668304265248),(827,17114521774),(828,96717644530287597978984473),(831,131405465313438),(832,3481897),(837,65289632134584929007206536),(838,65289410679062857581273238),(840,124258908332213),(841,3547445),(842,8265136757100646998196),(844,3449143),(845,195720317935657),(847,72845197051658138817970329),(848,70125113957525223174865049),(849,23892107377),(850,1071985919098699949),(854,206716306726937),(855,8670987648569892716740),(856,4169428084752130941001),(857,3219781),(858,3252549),(859,1153061708111528111),(861,1153061708111470767),(862,9187514478338759835815),(863,3481929),(864,3514697),(865,1121523314298650777),(870,229254349103177),(871,3449173),(873,3394583748519991353364),(875,96717644530288698296016921),(877,3449175),(879,1544765462204956694),(880,15906717853),(881,1121523315104096440),(882,237712598167494355054963589124),(883,828761849185239188),(888,66526628192324),(889,1040437629345521833),(891,60755311598650549368701076),(892,28254445676),(893,50583239688228),(896,3023207),(898,3449191),(899,8633891473697612832933),(900,7010591510958326538409),(901,131956429430987),(902,1071986469458690267),(903,8781708649257825427669),(909,123156108107928),(910,123159933780061),(912,8855509141299683492042),(915,1067476271016558792),(916,1121502422638174372),(920,13208904683653763219508),(921,972894631594852509),(922,99136086636484344456749124),(923,9187383865151929393302),(924,1085496718316355754),(929,16107651181),(930,1008927826794610861),(932,869295345343127705),(936,8855473085561676660904),(943,1121528813467541697),(944,616552477061021798442956677172),(945,75263602169766953224446100),(946,77380144848943669944123561),(948,2256065416017525220485614090073118354050607751473861279748),(950,11806425149670295011373),(951,88255385108873683681992741),(953,13577312605488510935119),(954,18777597042969886889139085033091497988),(956,119860593279134),(957,23624155153),(958,66196215737755668879589533),(959,9187550532427431878822),(961,1121528812863496361),(962,105015844110507),(963,9445881514498637267115),(965,140202431070382),(966,819747501359243321),(971,1153058407294771353),(977,130857454854342),(979,864790095776915513),(985,74962108728769473894981819),(987,2080979),(989,186923151433805),(994,8560329690579020964008),(1000,1121513418693992617),(1022,10330469444392132485142),(1025,1008922878186094661),(1031,544986138151395353),(1057,9150666023437828227180),(1060,3925083617560525877059177296163810429431316484),(1061,864791196093849657),(1062,7859141737249454194841),(1063,7969952822025031950489),(1064,77077581330120440196440217),(1065,7969961829224420925593),(1066,130857723322565),(1067,1715904447135522836),(1068,14462598659850004201478),(1069,193132550029958606017521565700),(1070,1396146674501820463),(1071,869299194237984922),(1072,633902376736029476273035395222),(1073,1053968771004825721),(1074,23892107372),(1075,3383607),(1076,17114554542),(1077,188180185409898270404082974724),(1078,129758144454826),(1079,14499483139698522718212),(1080,15033917536),(1081,414379000178720836),(1082,71939757254703061325463722),(1083,1531274456545533971),(1084,229254349103124),(1085,129208120131762),(1086,12685050021),(1087,8781708649257825312970),(1088,414379000178327572),(1089,3394592769463074332697),(1090,11437445230550160171049),(1091,186923151433801),(1092,981884784526155799),(1093,3481957),(1094,66527701794872),(1095,7121289991998116454554),(1096,186926976696405),(1097,3481959),(1098,544982288182976537),(1099,3088741),(1100,8744747603266966757530),(1101,3136275288292529184809),(1102,65289853400927223747420313),(1103,1148554810352115913),(1104,3383655),(1105,1121496924677259414),(1106,544968544019193876),(1107,1121528813937238197),(1108,188023401275471),(1109,968391031027835033),(1110,8120729636),(1111,1121528812863496375),(1112,544992184458739750),(1113,8120631301),(1114,4464621033075992297528),(1115,121510733455532),(1116,2924853),(1117,306277763768557604),(1118,1121523865061073065),(1119,3416405),(1120,34155954870292205582065737),(1121,3481969),(1122,3394583746320766631961),(1123,59379802611785),(1124,382846104058011673),(1125,3514709),(1126,8892402629447102578844),(1127,8744675526429528965284),(1128,544986138151419924),(1129,75264524646595421894131848),(1130,544968544019193892),(1131,77380144655277889508679840),(1132,869299193969549462),(1133,1148524020402397338),(1134,136901614280841),(1135,1153058409375342773),(1136,22817710085),(1137,1153058408234655928),(1138,7121285486749557342374),(1139,1121523864994226360),(1140,3416445),(1141,1914091971422060592),(1142,1153061708514517182),(1143,1153058409375342761),(1144,1148554809680863401),(1145,1121500773102297238),(1146,544996034964029478),(1147,1148520721666203798),(1148,77380144655278989020307616),(1149,5030565002197725974164590453653668),(1150,23891681316),(1151,14362787991),(1152,1144019871287656622),(1153,1121515067961417897),(1154,208914793332796),(1155,3449209),(1156,2629943),(1157,1153058409979510985),(1158,3514649),(1159,4464440851152175808532),(1160,3416421),(1161,1607825203843858440),(1162,3416373),(1163,1153058408301519029),(1164,1153058409979633880),(1165,544997683829112905),(1166,14295916630),(1167,8781695141208057897161),(1168,2924841),(1169,1148521271623344282),(1170,8781695141208057634985),(1171,869297544769233046),(1172,13209012797539591192614),(1173,112163139592379),(1174,1148524020133961878),(1175,382846105064603668),(1176,1153061707843092655),(1177,3579082728198977789981),(1178,15772303538),(1179,71939794188723605458084010),(1180,1585329197751541792),(1181,66801010733996155004666020),(1182,1612349146651091017),(1183,76775275543258197465309252),(1184,6973698021711395790996),(1185,3383639),(1186,180876575694921),(1187,1153058409375244441),(1188,1153058408301502617),(1189,29231292870764793461557929665670218224916441907204),(1190,1058472920119468213),(1191,3473529),(1192,3448953),(1193,3121273),(1194,8121057316),(1195,206716306726965),(1196,1121528812796453057),(1197,68010047216050380687458440),(1198,77380661380308926490812592),(1199,9445818460806728736944),(1200,1144051209113092180),(1201,8892402627248079429833),(1202,112163139592373),(1203,77380144830941916288123055),(1204,72846340961487381033566376),(1205,391843957598109718),(1206,7121298996998348021926),(1207,14362542231),(1208,15772328114),(1209,188023401275465),(1210,77682376290325531360313508),(1211,61662338072320388982210713),(1212,66526292525078),(1213,1153061708312879263),(1214,140203773452446),(1215,77380144857966262831554733),(1216,9408879910273146044591),(1217,117658147291287),(1218,96717644530285399425548319),(1219,34156213174254881401921609),(1220,11806208971939237896224),(1221,64079857656643871738888341),(1222,1540278906014588953),(1223,855784546662473897),(1224,116560313409685),(1225,9372026984762097533142),(1226,8707921672962852733100),(1227,113262651236535),(1228,131405465510046),(1229,1612345296145539113),(1230,25234448505),(1231,959382179283705925),(1232,23891386441),(1233,1958079),(1234,633893007081312119729127915672),(1235,77378373745326066475860128),(1236,7121289991998452154522),(1237,8560226110537645736072),(1238,13577312604388260913200),(1239,13577312605488510935113),(1240,231454445838377),(1241,27985281060),(1242,66527701696548),(1243,1153058409375244457),(1244,1544767661295443988),(1245,196828622020711),(1246,13577312605488510672937),(1247,11806208975238511108128),(1248,188022327271449),(1249,7969952822025031942296),(1250,66527366406217),(1251,195720653742153),(1252,1585320401322909721),(1253,3579082729298489434137),(1254,89464679908407982143356936),(1255,544988887400325145),(1256,229255758389321),(1257,463921344993206345),(1258,1612349146650828835),(1259,129206911951029),(1260,1071986469458731210),(1261,13209012797537443446854),(1262,1585329197751697481),(1263,1612349146650828841),(1264,1022418282630906004),(1265,23892697156),(1266,508960090381525065),(1267,70126036411838444030443656),(1268,1153058408234393753),(1269,66524212011053),(1270,126038486647647107098779684),(1271,544758000333977082968624529461),(1272,140754602672239),(1273,202317723713616),(1274,990912328840552602),(1275,1387144423116546089),(1276,9187446923243293974664),(1277,636377956169790530427052294327),(1278,3121505),(1279,65289853400927223680278664),(1280,1121528813870317761),(1281,72846303896839356083912840),(1282,855787295844245658),(1283,8121098276),(1284,99136086609449551411879961),(1285,16108044397),(1286,1148554808674230456),(1287,117659959255191),(1288,842270998262964375),(1289,596759038692808011505621967018),(1290,3449189),(1291,11437445227251558064150),(1292,2892119),(1293,124259512524978),(1294,124258908332215),(1295,13577312604387119996969),(1296,981904030073552968),(1297,486421748863377449),(1298,12483526811),(1299,1121517267924459668),(1300,414377899861647401),(1301,77077913389546309835653276),(1302,1153061708312830127),(1303,1153061708514156719),(1304,1603401327533981781),(1305,1153058409979224233),(1306,131956429430984),(1307,124258908496068),(1308,842271547012087957),(1309,1148554810352271576),(1310,25235013880),(1311,8892402627248079315142),(1312,1387139475112697881),(1313,1144050659828072516),(1314,8781708636061336756398),(1315,7121285486749556875351),(1316,7969898772228406386757),(1317,1531363526316818500),(1318,1153058407294894249),(1319,9445854480807251869865),(1320,9371981917426386534513),(1321,124259512541362),(1322,1541621601013594069809542570573828),(1323,3210048751039504760857),(1324,9445818464106941358256),(1325,8560118009301034123301),(1326,1121506820483260569),(1327,1144013269519663145),(1328,1121515067961442473),(1329,9445602264933327044767),(1330,1144050656874922052),(1331,7859182273494592667801),(1332,123156108116120),(1333,1121523864054464665),(1334,207996898847158483316971274244),(1335,7859182271295569412253),(1336,17047396563),(1337,1044953874698936456),(1338,1148554810352296126),(1339,972895731106488470),(1340,8781713157803979694253),(1341,186923486978125),(1342,1603410122285318212),(1343,1153058408100274329),(1344,1153058407294894233),(1345,23623114769),(1346,1153058409308422345),(1347,1153058408301519001),(1348,1153058408100192409),(1349,1153058409979633848),(1350,1022421581367271574),(1351,111225344855148633401073705),(1352,4169401060405587550278),(1353,66526292525112),(1354,1080992566851936337),(1355,96718234970215894344867865),(1356,7932955736791659724953),(1357,193520556679241),(1358,126038486647647107098779689),(1359,1153058409375523029),(1360,1153058408234492057),(1361,1085496718383702214),(1362,544968544019193897),(1363,12101424440460393652249),(1364,9372022455321329320094),(1365,5213176025664354454326649908707496),(1366,1153058409979240617),(1367,1071984270166614182),(1368,1585320400450560032),(1369,188022326992915),(1370,12101501009351378804744),(1371,119860995301469),(1372,927840490963058740),(1373,1008921229322182856),(1374,23891124265),(1375,98966449619093),(1376,10920724722354997215240),(1377,8781690634857772146863),(1378,66499000698575873895497877),(1379,1531277205324603421),(1380,14647093112288856678418),(1381,1017928978064244807),(1382,7121289989799294681252),(1383,8117535783464169840788),(1384,990910129817329860),(1385,1585320399510675477),(1386,9777116656828877504516),(1387,96717644530288697490612249),(1388,1121528813870317752),(1389,65289816507438526035574920),(1390,1873559574775955536),(1391,1121520016770474167),(1392,13135104218557390168172),(1393,1121520016569147575),(1394,8892389116999288766630),(1395,11363464596172608577555),(1396,9187518980837935972488),(1397,7890624882221308542132586534797318),(1398,8117553796212875280533),(1399,1121500773102297254),(1400,9408803352927771230359),(1401,1835104),(1402,72846562344933714600403120),(1403,71032509456155675412594837),(1404,4169459615997507575881),(1405,855786745484386458),(1406,1143997874074738711),(1407,25569361988),(1408,12618036865012607672345),(1409,8117553796212875288733),(1410,8707723493685574607012),(1411,1693493110754312313),(1412,7859159753297432559769),(1413,195720317935661),(1414,208913383825453),(1415,123158188531868),(1416,1724175665335251888982071854546948),(1417,58337607614451320251367581),(1418,32644576212320437915787296),(1419,1153061708111863998),(1420,9372026979811073622184),(1421,3579082728198977789977),(1422,554662426678488025538321612936),(1424,1153058408301404313),(1425,1153058408234295449),(1426,103366643761311),(1427,544994932298260521),(1428,93090719587568061665157156),(1429,8781713157805590405295),(1430,911217564834510601242796285999),(1431,1080995314088116392),(1432,188186231035228624215785734148),(1433,1860017436120891414),(1434,990912328840544404),(1435,1693459025222631545),(1436,544983388365717526),(1437,71939646596776408078729384),(1438,9187564034978299257016),(1439,486424497642446889),(1440,1121523315305283753),(1441,65289890294415920385392776),(1442,8781708649256550097071),(1443,8670825501388973662362),(1444,8781695141206178521257),(1445,1121528813870391512),(1446,11806208974138999431207),(1447,11363464596172608692259),(1448,1148550412104114359),(1449,7932969249239876427929),(1450,1062978719844098255),(1451,186923486978116),(1452,140202430808222),(1453,1148554809278374072),(1454,1540359730857951432),(1455,8560118005452407636007),(1456,1049461872507076805),(1457,18776927656597554358921924727409786884),(1458,1062978720179380399),(1459,120410953072798),(1460,1153058409308496073),(1461,1153058409979584713),(1462,84628017358724685541613588),(1463,1144014372990820409),(1464,7637816842660053696670),(1465,1693493114512523444),(1466,693263348769253145902856716308),(1467,188022327074841),(1468,1711427238203236405),(1469,1148547113099509926),(1470,544968543952085028),(1471,102266259726501),(1472,8006846305223574782101),(1473,918837140468826260),(1474,1053965472335077444),(1475,103915929665685),(1476,8560262143732711194760),(1477,1585320400853147677),(1478,11437274093764252966950),(1479,8043739782374401204373),(1480,1153061708312879279),(1481,1153061707843117231),(1482,1044962122311213222),(1483,8781695141208057569449),(1484,7527140877968797483156),(1485,119857573249179),(1486,74960485185585412803067961),(1487,1121517267924459716),(1488,1148549312391004318),(1489,995395035397914781),(1490,64080005239605310608670876),(1491,1013431426891743404),(1492,1044953874766045320),(1493,8117540287063797440665),(1494,534854781291855223646099546248),(1495,76775054641742660672618588),(1496,13825990830),(1497,17047544035),(1498,2924887),(1499,1387144423116546084),(1500,59380138156105),(1501,8707921672961711890605),(1502,8121098308),(1503,18610835009308336381578962550992797700),(1504,1387144423116546068),(1505,544966344794472477),(1506,8597038522895112151190),(1507,1148538314322043038),(1508,9408924974858399916207),(1509,8523265061247782371497),(1510,15168397490),(1511,102816351060133),(1512,69520245219352135603650710),(1513,1657386792661819437),(1514,113262516986039),(1515,1540357530760724553),(1516,1035945575462682745),(1517,136355549888709),(1518,77378373754336014710988969),(1519,9408879933363896836265),(1520,1711499812279124028),(1521,436895897461628953),(1522,9408902456310104449197),(1523,1585326998728319008),(1524,66526628192333),(1525,9187564043225441697945),(1526,1062978719843958959),(1527,1697985716741914776),(1528,72240918636317558076326038),(1529,103916332368027),(1530,846777347407683748),(1531,1144019870548959289),(1532,123159530913885),(1533,846776247694688277),(1534,815249400095285269),(1535,1531352531200540740),(1536,8302025742199402438809),(1537,1080987070099226717),(1538,8523251547150365376687),(1539,66499000725603520987349178),(1540,8117553799512148492474),(1541,128657088323677),(1542,72544183262027123865976892),(1543,15705317595),(1544,959372836052836505),(1545,1860115304401256648),(1546,39549320100205198233345256197312585897),(1547,127008761307302),(1548,9150639002940381397052),(1549,1148554810351902895),(1550,8707921672962920112330),(1551,1144044062489927877)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1846902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x149a3e5c1d70a4d 0x1fa23fcc1dd03c2 0x1ecc403c349183a 0x2fb442047b3868e) (w 0x20d660d8046902f 0x19b44208b1f899a 0xd1c1a48c1d0856 0x16340234c218f66)) (q (w 0x133426786011847 0x307461087e8984b 0xd2610c3470692 0x1e720fcc92b03f2) (w 0x1ebc3e388131192 0x75419d4c27900a 0x76c3e54c298566 0x17441558bcf038a))) (q (q (w 0x303a3e5c19b0a82 0x2f3e1a38349183a 0x84416782931851 0x302e60588309857) (w 0x5142a0835f03f1 0x18ac1b78804985b 0x30b429d881f1072 0x11c61589310ae6)) (q (w 0x133426486070c02 0x30743d9814b183e 0x33c3368c210692 0x1ece1a3842b091a) (w 0x1f1c3eb80530fed 0x4c428386ff0d26 0xac43e581f7038a 0x174401a82110556)))) (q (q (q (w 0xd841b18a0b143a 0x7de1a4834506aa 0x141c37e88cb17fd 0x11c0fb8a0b06aa) (w 0x30743d98c1f099a 0x33c3368c210692 0x2f3c1a3842b091a 0x12dc25d804683ef)) (q (w 0x1f2e2658b668f67 0x7de0fb8347100d 0x181c19f8b2f0c01 0x232e2398baa900f) (w 0x21b445b819f0fdd 0x2d5402384cf165f 0x7dc242834917da 0x2f3c2678a42979f))) (q (q (w 0x2d545f687b3008e 0xd240fb848506aa 0x17525e7c8411487 0x61c41f80c917de) (w 0xadc15e8c19030a 0x7ec0cd8b0f03d2 0x21a45b0858d1792 0x10ec5218bcf099a)) (q (w 0x844250843f0952 0x121c45b8afb0426 0x21020c2c14b03ee 0x61652181850992) (w 0x21040c3cbdf10d1 0xd140c2853d0a8a 0x1fa41b08a430692 0x290c60741859486))))) (q (q (q (q (w 0x2d845c2883e96c3 0x6160c28a4306aa 0x13342678931008d 0x14d459783669487) (w 0x21040fb818507a2 0x2cbc3018c24965f 0x1eca597c1850296 0x7dc2428349102e)) (q (w 0x264c42a884096c3 0xce242acb61165e 0x1e7a4c9c33f0bc6 0x20243fd87b502f2) (w 0x3044c98845106e 0x6cc26e810b0206 0x52c4368b55036e 0xd2421f843b165e))) (q (q (w 0x61442a8531004a 0x2d840fb88b706c2 0x167c420443f9082 0x10fc1a483670a5e) (w 0x7dc1e88b6109b2 0x17e221fcb2f030a 0xadc15e8a0b15fe 0x2eec1aa80470336)) (q (w 0x1fa22cfcafb0b9a 0x123c2cf804717ca 0x13340a58487090a 0x10fc0fb88b7099e) (w 0xb0c3fb459f965e 0xad41088c0d0f8e 0x11c4038bed0fd2 0x3c41a483670a76)))) (q (q (q (w 0x167c259802f01d6 0x121c24283d106aa 0x61425c8b2f03ee 0x10fc26784cd0296) (w 0x7c447586ee81d7 0x1eac3f889dd0806 0x52e410881d0ffe 0x1f2a0c2c92b056d)) (q (w 0x13242428349102e 0xd9a075c1f701d6 0x6dc2aa41f787a2 0x167e29a8366887f) (w 0x21b2377c52f06cd 0x1bc440947f1833e 0x6fc1724807907e 0xae40ef81a4902f))) (q (q (w 0xcc3a24855940a 0x23ae57d88b68e8b 0x120a4c9c4a71705 0x2bfe220844900ee) (w 0x2e9a597c4a10881 0x160c5954b618946 0x25de14889769657 0x22dc2248b810881)) (q (w 0xdd41a94b838846 0x2e9e45b8448970b 0xad2205c40b0b89 0xc240234bc9890e) (w 0xb545d24bcf860e 0x84c4d44ba5805e 0x6e60dc82b29353 0x30361da87b70919)))))) (q (q (q (q (q (w 0x3002607c92b1351 0x2e9a60fc4230942 0x213a5d3c42300f2 0x3086238884f8846) (w 0x20f44188a950b49 0x116e22d8440984b 0x30b61ad85630a0d 0x3aa617c1b50285)) (q (w 0x2cba618c35513c6 0xf5a597c42308d2 0x4428b4c338762 0x128c1eb40118026) (w 0xd2251c5670762 0xf0c2834c35833e 0x1abe28186ae8787 0x30de2b380eb0945))) (q (q (w 0x2f9c27583b90a0d 0x151c39289110236 0x33c61a4be78e5a 0x144a61ac2b50566) (w 0x129c1eb4c3987b6 0x159c1d8841506ca 0x8443358c349877 0x2e9c03c839a987b)) (q (w 0x30321cdc8b70846 0x73c3d24c0d819e 0x225c6184c3f8f72 0x140c1da8b84912f) (w 0x101c08984e6970b 0x140c3864c4190b2 0xf6c3638c408e1b 0x712620c4e310de)))) (q (q (q (w 0xb54102819f0282 0x128e20b84a29887 0x1df6108877d0069 0x311628183b50d49) (w 0xed41a989bb1199 0x185446b4c478a06 0x2656281899491af 0x3bc5d1818b0461)) (q (w 0x62e108822e81df 0x310a5d1c2d50282 0x105c61b4c438ad2 0xbbc4958c34882f) (w 0x12a42464c378426 0x108c1da8c47019e 0xed445b8b029893 0x1c34581c569066a))) (q (q (w 0x5040c74c4b8846 0xbc419f4c4d851e 0x160c53c4c4f9256 0x225c1cf4a79866a) (w 0x49412880210bb6 0x13ce19f833b09e6 0xad244bc0eb07ad 0x22e40244c5183be)) (q (w 0x254442340498a16 0x2ca609d8b2892a3 0x30c4624cc491081 0x1c9439589111126) (w 0x2352629c83b0baa 0x1ed40e7813b0bea 0x1f3436688090a72 0x1b3642385d50e4a))))) (q (q (q (q (w 0x2eaa62ac8871011 0x33c53c4c5788e2 0x68415c877d0916 0xb0253cc211082e) (w 0x1e243e68a651652 0x211c13a875d0e9e 0x29e2532c9150f6a 0x210420b8a650cd6)) (q (w 0x12dc25d80471032 0x2c1c39287fb165e 0xf7461c4a65908e 0x29e643786c7080e) (w 0x30b42498b8b09c6 0x2ca63a787891032 0x125c24c8a7909d1 0x1f3253cc9cf0236))) (q (q (w 0x29e43cf8c2113ee 0x2af453288371652 0x244448a88931862 0x9d437687250e56) (w 0x16843fd8951160e 0x20ec423874f0f12 0x25462a183830f6a 0xda4395889313b5)) (q (w 0x30a4279899d04f6 0x11c1788211059e 0x2bd2279c4b70976 0x8042ac88410b06) (w 0x1ed42798a5e933b 0x10640238201133a 0x211c25b84bb0c2a 0x208a279c9510a86)))) (q (q (q (w 0x90c26380f7023a 0xbc4131814f008e 0x26a450287d905ce 0xb3c1c48217062a) (w 0x33c623411d8422 0x1c9445f811d0912 0x250c433872b1126 0x175439685470e46)) (q (w 0x1f3413786cc823b 0x30c42728841023a 0x1c9439689110a8e 0x211c40c84930baa) (w 0x2f0c536411d9076 0x20dc629811c8913 0x1ed4423895109e6 0x2714423411d8fde))) (q (q (w 0x202441d84b51046 0x154a279c11d0a72 0x31222e2c5c51576 0x211c2ea872b1126) (w 0x1c9445f816d1032 0x20ec40488370baa 0x244461887ef108e 0x14e427985d50e4a)) (q (w 0x2e1208ec847023a 0x13ce420816d884e 0x39e07380e90461 0x110403c8399024d) (w 0x12842118c1f0982 0x108c5c2412788d2 0x1b3612c823e8733 0x13ca4a8c3611155))))))) (q (q (q (q (q (q (w 0x47429e89111862 0x271632987ee933b 0x10bc37249f7851e 0x2de445283bf01be) (w 0x1e243fd8bf70586 0x203a217c7cd0e9e 0x1c9244ac8950bee 0x13dc063499d933a)) (q (w 0x1144227808106d2 0x13de14a8477003e 0x22d20a6c49d0299 0xbb43638577080a) (w 0x1dd2363c63d10de 0x2143638bd3026a 0x534228844f0112 0x22a427b879f04ee))) (q (q (w 0x18640938819185a 0x14f41c1853f0ff6 0x1d743a78789108e 0x1cac46184df0ab6) (w 0x23f461887231286 0x47442287251222 0x27dc4ce88231076 0x244447e81310a7e)) (q (w 0x21608e88450e4a 0xc44528c0f16dd 0x10cc4c8807f0bee 0x1fe02f87cd085a) (w 0x32403f8b2f1031 0xa6c0928477003e 0x26a44e087d880ff 0x17c55f88a5057a)))) (q (q (q (w 0x108c25084690886 0x1e7c13888951032 0x4f43f7842f00fe 0x267441180850f9a) (w 0x250c21c88fd1862 0x1c8c48888bf11d2 0x211c29f853d0e4a 0x137c08e88450ab6)) (q (w 0x8da03fc8470baa 0x124c48282bd1122 0x195445b40859032 0x30c461080848113) (w 0x4c448888bf11d2 0xa542ea8a070e4a 0x2114423853d0a7e 0x21603f8837023a))) (q (q (w 0x2b52093c493139d 0x24145f3801d058e 0x2b4402f848f015a 0x49c40c845d088e) (w 0x1d3c3c48383084e 0x18cc33a872d121a 0x46c2ad82770e5e 0x1754392891111d2)) (q (w 0xaf40f68322829b 0x1f6431b8bf505da 0x2b45b68b77003a 0x763ae878902d6) (w 0x7402f89931669 0x208c09388191152 0x18cc61887ef029a 0x4c44888943121a))))) (q (q (q (q (w 0x1c94391872d0e5e 0x46c2ea8277140e 0x14fc0b580850f3e 0x20ec423853d0706) (w 0x1fc41b811d108a 0x21635a835c803b 0x124c24b849914d9 0x2444474843916f2)) (q (w 0x255c4da8725027a 0x1fec00e87cd17ee 0x1e24423853d0706 0x474422855b0e9e) (w 0x271200ec07f106e 0x211c1478a070262 0x8742fc4127908a 0x1c9445f88e90866))) (q (q (w 0x156c24985d5140e 0xd4c1b4844e829b 0x208c2118503076a 0x250c61888410732) (w 0x206439287231222 0x7409387cd029a 0x1fc41b853f0a7a 0x175408e8847108a)) (q (w 0x15b43be401d908e 0x8ec283407f819e 0x2bb459a411d8a12 0x196032823a824f) (w 0x169a0a8c1510a29 0x230c2bb85150392 0x12e400e41c99126 0x2af445488488477)))) (q (q (q (w 0x3ba1ccca831166 0x217a077c0f10b9a 0xd2213c2f5090e 0x16e4300442f8fe2) (w 0xd41d88c33055e 0x1c32157c0eb0afe 0x11a234c01d0afe 0x10ac35744f785fa)) (q (w 0x8d403982a88a7b 0x33c4918143119e 0x15a419a821105ae 0x1e1c2ab42a98ace) (w 0x186628183b50adb 0x186231bcbf90bf1 0x11a42d885690552 0x2f1a154c01d0afe))) (q (q (w 0x195661e86198612 0x155a357c18d046d 0x3bc30084850f0a 0x15a419a85b10afe) (w 0x1ad61da8aec81df 0x1abc06246c78856 0x140c2ab46af852a 0x1abc09680f30916)) (q (w 0x1e1426784510102 0x1b1c26487e10c02 0x19540778637057a 0x1564154853908fa) (w 0x23a42b38569066a 0x175439189430e4a 0x15fc23485b10992 0x13da077c01d0476)))))) (q (q (q (q (q (w 0x15fc2678601099a 0x7423485b101de 0x3ce281870e81df 0x8ee00e812d8afe) (w 0x108c154c6b50891 0x3ac3f8823b08d3 0xe6c01a423b81de 0x150c61d823b0737)) (q (w 0x8944b8423b81de 0x11f603b8023031e 0x11f411a83b51489 0x2fd40e2819d02d2) (w 0x6dc436447d8282 0x814621857f08fa 0xabc09341b7806a 0x6dc01983b1094e))) (q (q (w 0x14e40758423003a 0x11f60178ba6836f 0x3bc075823b036e 0xd241a3856c836f) (w 0x159c254847d00fe 0x6dc2d883350ad2 0x742bf80ef0846 0x25d40ce886880ff)) (q (w 0x743f882dd028a 0x133c582804681df 0xb7407784cd0c02 0x743f8857f028a) (w 0x30d42e685ae81df 0x67600e85fd090a 0x28ac2e685fd1791 0x67600e819d0062)))) (q (q (q (w 0x13340dbcbcf0c01 0x2d8434a819d0477 0x11a0cec01d0afe 0x173415d42dd8342) (w 0x17f416e856d8aa2 0x7426784cd0afe 0xabc06784cd036e 0x3bc00e857f033a)) (q (w 0x1fc077899500fe 0x676248801c81df 0x25fc20784f70c01 0x26542bf860b099e) (w 0x742a180ef033a 0x6760d0886881df 0x6de2bf8695126e 0xabc067819d0ad9))) (q (q (w 0x18243f885fd036e 0x742bf823b0afe 0x67600e849100fe 0x6de28183b51839) (w 0x250c3ee84c917ad 0x14e400e85d50e46 0x6da077c19d01de 0x11a0cec7f1116e)) (q (w 0x133445b848517ca 0x7407781b7099e 0x8ee0ff804681df 0x30fa157c60b1721) (w 0x156403f8bd90a72 0x1fe077801d0992 0x16c403f8a2f10d1 0x2db203fc01d01de))))) (q (q (q (q (w 0x20c43ce87d70236 0x1fc3f440ef8fee 0x13de185860085bb 0x3062077c0ef103d) (w 0x1c8a2b6c7f70586 0x158c24446559826 0x2af4244cb270276 0x1e043a687af14fa)) (q (w 0x14e43d389110f8e 0x175439286550706 0x74264807f085a 0x204c60582c08ac7) (w 0x1f1c3ad874d0fee 0x1c9439685470ef6 0x182403f85630baa 0x121c4754563803a))) (q (q (w 0x19ac0cd8aaa8d5f 0x2bfc1eb85390736 0x17441a880470d5e 0x3ac2dc86090846) (w 0x132426784cd0b62 0x16e6108801d0bfa 0x30b413a83990865 0x204c3d7881f1816)) (q (w 0x244441c87f71062 0x1c8c4a18725117e 0x14e42ea872d0a8e 0x158c2dc88630706) (w 0x168400e86090992 0x11a1ccc2dd00fe 0x133416e8563945e 0xb7600e8399099e)))) (q (q (q (w 0x162a1ccc08f03a5 0x14e432a458b860a 0x7403f84c90baa 0x29f413784888b73) (w 0x2af43a687810f8e 0x175439289110f5e 0x195624583d68913 0x16f410384270736)) (q (w 0x217c38d833f0b66 0xbd424482cf1822 0x16e42a183830fd2 0x175439289111862) (w 0x7416e860b085a 0xb7600e84b900fe 0x2af42728bbf09c5 0xd6429c88a90f5e))) (q (q (w 0x2ffc5ae8c2d0866 0x204c40f88311816 0x168441c87810e9a 0x250c39288bf1222) (w 0x175439685470e46 0x7416e84c900fe 0x123203fc01d0972 0x1fc3f642dd891e)) (q (w 0x21a42c68c4a8737 0x2cac2a68552884f 0x12260d0858d060e 0x20fc24485b1145d) (w 0x1fc00e839b10d2 0xb3c60889a480ff 0x2cd403a84828737 0x140c2a744898e66)))))))) (q (q (q (q (q (q (q (w 0xbf417f80468a87 0x16ce10183388a9b 0x2cc22dcc3b110fd 0xa3c5cc45bd81ba) (w 0x1b1e1b4853c8d6b 0x1c360808109018d 0x2f1238dc6c70a25 0x1dd60238093041e)) (q (w 0x2721d9c3b30e41 0xefc1e1478784fe 0x1e9e0218b708787 0x1e7243fc4330fbd) (w 0x192448c8310236 0x1b6219806580da 0x90244ac8a10d4d 0x24d2459c08b04c2))) (q (q (w 0x4c449748b5841e 0xd64118822f00be 0x23ae21588b4919f 0x1c0a497c479150d) (w 0x11cc5a1493793da 0x1424abc0770532 0x24145868577058e 0x1cec4c289bd143e)) (q (w 0x96c0f886ab0e32 0x202c2ad8bb892eb 0x1ffe410881d0ffe 0x1c064de870113bd) (w 0x202e40c83591011 0x108c250846b0881 0x20861498a0c903b 0x5a21eac3d50ae1)))) (q (q (q (w 0x2be441b497f83c6 0x1ed24c2c8091032 0x264e3e688091452 0x1fec3cf8be30f99) (w 0x267615085ee932b 0x270203ec0e300f9 0x26a63f089a58db6 0x124c4d486ed09c9)) (q (w 0x1e524d4c7db0236 0x2d7a3cac25304ae 0x1c142af85170262 0x27b614085ea938b) (w 0x15565f68b7f0aa9 0x1e3e3ca825d0f1d 0x11e43cac2a10be1 0x1d8e23d876288f3))) (q (q (w 0x20224fbc6070bd5 0x208c41d88371182 0x21aa460c819108a 0x15d442c486b826e) (w 0x15dc5a685149453 0x5462bb81509457 0xc8a52fc11309c9 0x138a026c04d009e)) (q (w 0xa6c350404f87fa 0x21640a886208d43 0x9a0a8c86f0c7a 0x3f45cd40278386) (w 0x29961558bf281fb 0x2c4a3c7c3150f1d 0x80c6264a79841e 0x2a1e1788c2a94fb))))) (q (q (q (q (w 0x26224ac4951265 0x84442a40998b36 0x24ce1788c2890ab 0x19d23b0c2930ec1) (w 0x2a0c42445658aca 0x2e00587688ceb 0x11c0ef834b0aad 0x134426980550a4e)) (q (w 0x1da62c784ff162e 0x1dd2424c2d714f1 0x156c4ba4775931e 0x1e003867492eb) (w 0x288a33ac55d1615 0x1e5c2e087a50ab2 0x94c4e987dd0a6a 0x18040ec830b0f9e))) (q (q (w 0x133c30180470b1a 0x2c6c3c982c3099a 0x1f6c5fc87ef0fca 0x47253cc7e10fbe) (w 0x1cec50a86cf10ee 0x1d9c3a9874317c2 0x1f6c5fc84950586 0x125653c87df0fca)) (q (w 0x29e629a847b1475 0x1cda3c8c2690f21 0x29cc26e810b0206 0x40e23d801f0a76) (w 0x1cde301858d0c01 0x11ec59e4a8385fa 0x165c3f44aab853e 0x181c023854d0c02)))) (q (q (q (w 0x1ada2a6c4cf099a 0x15343f746b785fa 0x12563f384950a9b 0x17062e387270b81) (w 0x199c26e810d14c5 0x199e308829d0412 0x17a2393c55b1089 0x12e43f74a638a76)) (q (w 0x1e5224ac4951577 0xa7452747958a6e 0x125624a87ec949f 0x11c55ec30b0e6d) (w 0x293614b8a4c95a3 0x1fbc53c89d30fb9 0x1f6c5fc89cb0f26 0x1f3c3f087df0fca))) (q (q (w 0x11ec4d4879294f3 0x1f7c35887dd1206 0x1ac63f287eb0fc2 0x113c099805b0731) (w 0x1b6c47e887f08a2 0x2fe44ba8a150d9e 0x1f943b387470ea6 0x71c35887a50fc2)) (q (w 0x1f6c26684cf008e 0x1fbc53c87eb0f9e 0x13342678ad08733 0x10ac45a87e88d63) (w 0x1f9c24a87b90732 0x12561ed80068733 0xe663f6854d0731 0x6640ca81d702d1)))))) (q (q (q (q (q (w 0x21fe2678b1e8a9b 0x87a4d4c5d30732 0x1b3c22a8a4b00ca 0x124c36987890eba) (w 0x18aa53cc819106e 0xef400383dd07b6 0x17e458689d309c6 0x1b4c53c86ed0e76)) (q (w 0xb0c249882304a6 0x29aa369c819106e 0x540ca4a6b8a6a 0x1afc494838f0292) (w 0x1b4409885371142 0x221c37d89930d96 0x29ac404836f06b2 0x1e7c36987d9051a))) (q (q (w 0x20dc3fd849317c6 0x168441d88191046 0x1bee2818bcc8da7 0x1bea369c9a90da5) (w 0x1b4c3e64a6b8426 0x1af412746d39352 0xf5235ec2130492 0x18cc02649a98e8a)) (q (w 0x23f408e87410436 0x136161855b120a 0x1b3c21c806d11f9 0x156c2fc873b142a) (w 0x1fec42284930586 0x20dc40c875d0f12 0x86e2b9871a823b 0x140c21cc3b50aad)))) (q (q (q (w 0x1e2c38dc5970342 0xe644098a79899a 0x1c6c0234ad18ba6 0x2bd653c883c95ab) (w 0x2b1c43b800f0099 0x1b6c3678a150866 0x14ec4ce404d8926 0x1e6457cc47b133b)) (q (w 0x2f8c02687ff0f56 0x21c42ad8a150d36 0x1dac249806c809b 0x141c02687f50eaa) (w 0x156c50a86cf11fa 0x1d5653c87f6809b 0x1cec579849316f2 0xe6457a855b009a))) (q (q (w 0x4743698ad10ba6 0x133c55c404d8da6 0x1f343e3871b099a 0x1362e98399009a) (w 0x2de208ec1ed0b4d 0x100424b84e313fa 0x1dae1b78a088da7 0x21523ccc2c3152d)) (q (w 0x1eae3358035019e 0x22623fac4931395 0x1bea3ffc57107aa 0xe6402688558422) (w 0x68450948998ba6 0x226442049fd8b06 0x284426682889413 0xe6418288f30422))))) (q (q (q (q (w 0x6d45d242898ba6 0xc144c78289034a 0x6962e983990422 0x1f5a144c8c71009) (w 0x28463fb879d1396 0x302c144890308f6 0x21c402688991416 0x23f2144c5d30732)) (q (w 0x2a5e21986d11116 0x226450481a50511 0x226440941a5809a 0x302c44041a5834a) (w 0x226410886e700be 0x23cc0408281034a 0x174c1cc8a09060a 0x1cec2fc41a5809a))) (q (q (w 0xa2660584330d9e 0x2192440c4931421 0x17c39d8233142a 0x2a5a144c2890bf2) (w 0x8bc118813100be 0xa262498289057a 0x84414482991101 0x694418883d1416)) (q (w 0x22642e98399009a 0x28ca026c8991026 0x21fc50441a58c06 0x13602685d30732) (w 0x2824144ca79103d 0x1362e98399009a 0x1e7a432c2870079 0xa7452e88819106)))) (q (q (q (w 0x1f3458c88c10fb2 0x124c2e9839914d6 0x29e402688371032 0x210444cc5d30732) (w 0x18b423d88049183 0xcec1a082d30252 0xbd43008573141a 0x220c3ce462d8c0e)) (q (w 0xa7c3b084930fae 0xbd430085730c5a 0x1f4a316c8390c0e 0x1efc40a87a908ae) (w 0x20443b88757035a 0x1d5c31688308eaf 0x19fc2ce886503b6 0xbd42678601099a))) (q (q (w 0xe6444c88c10c0e 0x21122cec04d0ba6 0x1b44445862d91fa 0x1ca409884930866) (w 0x844167823100be 0x20dc14985d30732 0x1d5e026859d1032 0x6ea3b0c8551081)) (q (w 0x27dc543833b0312 0xa4c3ab860705ea 0xe642ce8729059e 0xe620c4c04d0ba6) (w 0x23ba2cec5d314d6 0x1e7a3abc6110a6e 0x9544c988c51556 0x1f343da87d90276))))))) (q (q (q (q (q (q (w 0x167402684930eae 0x174c1cc88710312 0xe6443f88411032 0x1fc22cec1890ba6) (w 0x1d5c0a187718ad2 0x1c1c61741438e52 0x2aac46788088e0f 0x50c38382b900fa)) (q (w 0x6243088a870e52 0xe6410882cf0462 0x167402682930ba6 0x30bc15941439032) (w 0x50c17a81a50e0f 0x16741088729059e 0x1342e983990312 0x4a20a1c823009b))) (q (q (w 0x6261a0833b01d2 0xe6402682890285 0xa34125404d8ba6 0x1320a1c213012e) (w 0xb92144c61d1646 0x265441b42e58386 0x2c62144c2890b3b 0x134144859d0286)) (q (w 0x1e820a1c8551032 0x1c22144c25304b6 0x1eba2cec2130602 0x20f4402879d02f2) (w 0xd241d147099062 0x224454a84e88f43 0x50c42047a99062 0x1e940bc87928287)))) (q (q (q (w 0x15447941798fba 0x1ea43fb47bf9146 0x50e0a187ee8fa7 0xe941d183cb0839) (w 0x205636484069023 0x153242aca6b1081 0x160c5a24865828e 0x220e28183b50f96)) (q (w 0xae20a1c04d0286 0x50c420489998a2 0x56c0cb41438fde 0x23162318a609183) (w 0x2112467c169032d 0x155c2ac8573130a 0x68428183b510da 0xa7446288ef808e))) (q (q (w 0x50c3ab84cb098e 0x23ba4c2c841009a 0x220c02684c70996 0x84458c44c7809a) (w 0x25644c288550df6 0x21040a1804d098e 0xc401785708287 0x80417b8188898f)) (q (w 0x50e0a187ee8313 0x50a373c98b0dcd 0x231a026c04d0992 0x8c0cc41438ab6) (w 0x25cc5da89c69107 0x20ec4118809108a 0xa745ee48c79032 0x26160ec85c691df))))) (q (q (q (q (w 0x262e29b860f0bd1 0xacc0c980cf102d 0x1140f0867f0576 0x160c42048178082) (w 0x64c0e081469327 0x13c42e385c90cfe 0x12dc29b860f0bd2 0x11c01181ff0976)) (q (w 0x14dc23c84b70976 0x1726463804d0c1e 0x65c27881e50b8d 0x7fc2e482970be2) (w 0x8c25b84bb008e 0x134307853708f2 0xa2444d4479918e 0x1f643e687b50586))) (q (q (w 0x172640c88090ff6 0x17222f8c7b30099 0xd9c29e45c98602 0x173c1a9489b8ace) (w 0xf4c15989958b9a 0x1b842b782e50792 0x16fc0ea81fb1136 0x167c29e456f8b8e)) (q (w 0x15bc20bc841082e 0xe04463804d0c1e 0x17a22b7c5f1008a 0x183c2b784f1082e) (w 0x1141c088c7009a 0x17c423c85c90be2 0x11e62f888c71326 0x17c4420850313f9)))) (q (q (q (w 0x17a223cc8c708f2 0x29642e38c4f09f6 0xe0420b82010c1e 0x11e42f8804d008a) (w 0x231c2f88993118e 0x267220bc04d1576 0x105c58c804d08ea 0xb0c0bb447990aa)) (q (w 0x208c3fd87cd0f3e 0x215423c87d91032 0x261418841778ec2 0x183c48544799552) (w 0x13420b847502ee 0x184c5278b1882ef 0x105c0bb847515be 0x75415944fb809a))) (q (q (w 0x49403e82b88adf 0x6ec1a18231185e 0x1ca41678293150e 0x11d452784fb0422) (w 0x1340bb8613082e 0x13420b81770ebe 0x13425a804d1576 0x6ee3c7879082ef)) (q (w 0x1360bb84b90099 0x5de1f783eb0a3d 0xfae291867f0a3d 0x1e7a1f7c3770f89) (w 0x20243e687b51192 0x1a5415b44179032 0x167e1a583ea89f7 0xfac02a83f30a41)))))) (q (q (q (q (q (w 0x16fe14f86c287e7 0x15422e4c3b50e41 0x1e7a2f8c19f0ad2 0x208c3e687d90c7e) (w 0x1ca650e81628dc3 0xfd428f85310856 0x1340228c1707e2 0x7740f085208ebf)) (q (w 0x13c427a85e88ec3 0x76c0eb852089e3 0x164c0d0843883af 0x1343d988410f1f) (w 0xd9c0818bae8f23 0x14f4336848f07a2 0x1343e284cb076a 0x1b6445f8c548207))) (q (q (w 0x11fc150814b089e 0x2064081836906ee 0xed4336848f0996 0x13430e85e90bd6) (w 0x153c15a85730426 0xed433689a90d2a 0x1e4434880d1021a 0xdfc1f541039082)) (q (w 0x134081814b89ba 0x14f2081c7910ebe 0x26a42a780eb0a32 0x1e3c02383b50cda) (w 0x1d7c08187911082 0x1bba081c7b7009a 0x2a44404436787a6 0x1a564118837108a)))) (q (q (q (w 0x1bbe1f883f50a3d 0x2de23afc78f008d 0x1fec3e6844f0c4a 0x153c24785591046) (w 0x1d7c26583b50cda 0x21042be8aa306d2 0x14a4377842b0d22 0x1eca081c04d0206)) (q (w 0x52a312c04d0f1e 0x1ca460b414b8dde 0x1e3c023878f0a62 0x13442086250296) (w 0x22043ec414b8856 0x16fc0d688230f9a 0xd4c1e88c0f02c6 0x132c02083770a46))) (q (q (w 0x19b424780d110be 0x52c0268103021a 0x19b20d6c841076a 0x7de1da835303ee) (w 0x16fe0a581ad1082 0xd2c336848f0d29 0x12ec0d685bf06d2 0x153a0d6c14b0996)) (q (w 0x19b428c874507aa 0x6b429783b503ee 0x52c420804d0976 0x15f459d41ad8856) (w 0x199c0208a1d1082 0x6b429481030996 0x10ac0a584bb009a 0x170a081c04d1766))))) (q (q (q (q (w 0x12e4081414b804e 0x7de1e6841c835b 0x3021e6cadb184d 0x30606789910256) (w 0x1e8a095c5e5017d 0x11c28cc59b06ee 0x16fe08184cd009a 0x26440608b0f0255)) (q (w 0x13ec24640c1819e 0x4ac0608c268257 0x1d84348815d004a 0x1804280834b0a42) (w 0xc1c38d842b0f46 0x133402680470b36 0x40c26485bf013e 0xa6436140c1835a))) (q (q (w 0x178c34883cc8257 0x10ac49885010bc2 0x133402383070e36 0x3042978531004a) (w 0x40c264809f009a 0x6b638487f68183 0x13430382f51485 0x140429043cd8206)) (q (w 0x1334023859b02c2 0xf340608103009a 0x26042f1893089f7 0x13427d84cd008e) (w 0xf3406083050426 0x30608184cf0206 0x3aa1e6c5930aad 0x167a1b3c04d06ce)))) (q (q (q (w 0x16441d9417782ee 0x13ee2c98b968767 0x984045802b1335 0x2f42015c36f029e) (w 0x11a2cfc2fb050e 0x16fe26784cd1506 0xd8423788211385 0x244434d46258052)) (q (w 0x1f5c4ef87c70e06 0x199e50587af1072 0x15cc312854111be 0x181c02382fd0c02) (w 0x16fe21185bf099e 0x7f41a080e914d1 0xa7430382fd11de 0x16fc14e8b5b008e))) (q (q (w 0x2fc2074c4cf0052 0xa1c264860112de 0x16fe267860705f6 0x16fc07486b7008d) (w 0x133426780290c0e 0x16fe2b580ea81d3 0x1896488840315b9 0x133c0748b9316b1)) (q (w 0x11bc53140e98c0e 0xe7c0fb84408d2b 0x6b4237881101d6 0xd3c21180210ad6) (w 0x2e1c0758b34835b 0x1a6e0ed81e7102e 0x1a6c4db88970cd5 0x1abc15982bb0916))))))))) (q (q (q (q (q (q (q (q (w 0x6b4011841f0fd2 0x7842b580e90b9a 0x3a40d6869503ce 0x107e5c382b6835b) (w 0x199e3f482110ccd 0x1bfc3498bb70fed 0x121c22483550a1a 0x21f401782b700f6)) (q (w 0x64c1288131028e 0x282c01184230bd6 0x63c43e82b680f7 0x270c1a985e70916) (w 0x1f1c2b5807b01d6 0x3a433387e90422 0x1ee01184230ba2 0xe0403d82130fd1))) (q (q (w 0x19fc0ed81e10992 0x1744020857303ce 0x111a03dc423035a 0x15ac07589c3044a) (w 0x1ec23785e90bda 0x1ee21181ad0ba2 0x17a421185bf088d 0xe7c019841c835b)) (q (w 0x15ac2a080eb1706 0x884398450d869e 0x17e439d84550e0a 0xda410a82b7057a) (w 0x129c243841d073e 0x15ac0758441091e 0x14342e885411416 0x25242f48b210846)))) (q (q (q (w 0x2e402f82511512 0x11cc0d680750bda 0x15cc0f381e100f6 0x180418387e880f7) (w 0x28bc3f4407b80f6 0xc3a03dc4b900f6 0x26fa05cc601099e 0x1e2a0d6c23f1212)) (q (w 0xa5c5d1407b80f6 0x14362398b20842b 0x155a03dc4cd00f5 0x1ee2333c3470692) (w 0xac3c9467f96f2 0x1f843e787a50fba 0x199c22084730fce 0x7642e28569116e))) (q (q (w 0x3a421180b903be 0x15fc30084c9099a 0x1ac403d84b9113e 0x8ec2e040b990fe) (w 0x133c25c80b90a6e 0x1ec266889f0afe 0x77c333853c8173 0x3a426785ff061e)) (q (w 0x1e9c1c0807b0477 0x70449d45c581d2 0x17341a7839f004e 0x1214387841d0aa6) (w 0x110234dc8b7094e 0xc3c0ef869b02b2 0x171423784cf0bfe 0x1ec05c80e90f4e))))) (q (q (q (q (w 0x165c023469b8846 0x180426684cf0d63 0x237454080208e13 0x1ec384869b0b8a) (w 0x2e43a845c58992 0x25c205cc4b90b8a 0x29e405c45c58422 0x1aec43440b980f6)) (q (w 0x2e603d80b90d37 0x8ec384c6b10c01 0x293426684cf0702 0x8ee26480b900f6) (w 0x1cec22a8bc10f71 0x17c3ed867f0e53 0x199c2208447091e 0xed412885530ab2))) (q (q (w 0x21b2398c4230bda 0x179c0c981470382 0x8c11d80b900f6 0x1ee40dd82228327) (w 0x17c28486ff0d26 0x51c0e080eb0892 0x64c2f5818f0262 0x8c11d80b90846)) (q (w 0x63c2ac886c831f 0x76411d873101e6 0xc3c3d3805503be 0x1ec2ff80e9099e) (w 0x2e434a80e90fb6 0x133c38480b90a1a 0x1ee205cc07b099a 0x63e39d8455176e)))) (q (q (q (w 0x26340c9ca1909d1 0x6ee08d836f0806 0x2e211dca7900f5 0x1ee03d823b0d36) (w 0x1e4a05cc46f1205 0x1f9c3e787dd0376 0x25aa11dcaf30fc2 0x11bc48187a5029e)) (q (w 0x2624435430f8116 0x63c319806700c2 0x26e2030c7410e52 0x123c22289c100be) (w 0xb0c36980610cfe 0x97408d830f0f72 0x1f843f387cf0f26 0x11bc3a387530ece))) (q (q (w 0x1fac3a18af30476 0x181407487db0846 0x18603d84c90c06 0x63e548848f180d) (w 0xa6442780eb0bdd 0x1dc14c808908e6 0x22623984231756 0x1fac3ee836f031d)) (q (w 0x108c1da87e10fce 0x1d420c7c7e908e6 0x11cc579818f133a 0x181426480610112) (w 0x2632030c07b0c06 0x18141b787a91432 0x201440f879d0c06 0x13a20c7c07b0fae)))))) (q (q (q (q (q (w 0x20e211dc4030dd6 0x63e0308a79031e 0xc3e5058a230f5d 0x123c02f885716f1) (w 0x17bc0758441088e 0x11cc211830f0542 0x94c161856b1416 0xc3e04487c70fae)) (q (w 0x179e4cd813b126d 0x180c1878a7900c1 0x3a43aa807b031e 0x123c570418f80c2) (w 0x1a5c34c891112ea 0x1e7440f808b0482 0x53c418874d0eb6 0x1e343eb846f0f5e))) (q (q (w 0x2e42e8883d1072 0xc3e50584230422 0x19fe02f848f0889 0x22443e38b6d16f2) (w 0x243439e879d103e 0x1f5c28386fd1116 0x94450589c306aa 0xc3c4e180eb0bde)) (q (w 0xc3e211856b08de 0xa243e48b3f0f61 0x1ebc22b87c68513 0x1f5c144875b0f02) (w 0xc3c044899d1072 0x181453c846f1416 0x63c030807b0c06 0x18603080e90eaa)))) (q (q (q (w 0xb0c5bc825310ad 0x1862648060831f 0x83c4518af1048d 0x25bc12542898502) (w 0x92c0ad88688497 0x18410782810512 0x1ebc1348a228497 0xa261618a0b0f3a)) (q (w 0x11c0ad896f0499 0xa2c26684cf0bfa 0x18412587c70512 0x3a403d86030fee) (w 0x91c2e68352849b 0x12141c0804702b6 0x110426684cf0bfa 0xa342f7854101d6))) (q (q (w 0x108c2b5824d08e6 0x93603d860300c2 0x17ec1c081590a79 0x93403d8603099a) (w 0xa2621189c2849b 0x270a187c2130d5d 0x93423784230496 0x17f418787e88497)) (q (w 0x108c2f780eb0882 0x15ac030824d08de 0x93a34bc07b0c06 0xd84125469b9306) (w 0x1841268697051a 0x108c079844080c3 0x18423785fb06c2 0x186264807b049a))))) (q (q (q (q (w 0x1ef203dc305061d 0x1ec3f4424b93ba 0x17bc2b580eb0882 0x184211847315b2) (w 0x25bc3df89c2849b 0x1a5e21184cd099e 0x1b4e434830b1261 0x2abc60247098bc2)) (q (w 0x17f42fd804702c2 0x133426787090bd6 0x1a5e030824d0d2e 0x2b64394c5bf0bdd) (w 0xfac2fe8a8c8e63 0x260c38483450bd6 0x10ec4fa866d099a 0x93434b83470e62))) (q (q (w 0x1b4a126c42300c2 0xa3403082890bca 0x166c56142898502 0xa241a2834910d2) (w 0x49a126c24d00c2 0x1a9455e88b702b2 0x21ec50e83b5148a 0x108c12684ff0b1e)) (q (w 0x1404348412780c2 0x945878bac849b 0x11cc5a08733099e 0x49c03080e90846) (w 0x14043bf428996b6 0x17ac2fd804702ba 0x8444e146978a62 0x17b422085fd0d5e)))) (q (q (q (w 0x151c3e946a58846 0x71415e85f90e7e 0x15ac505848f116e 0x1b4c56284488da7) (w 0x14040bb876103ae 0x21a418389310bc2 0x1840a284cf01d2 0x108c5ad824d0846)) (q (w 0x18426684cf0d2e 0x133c41a82890d4a 0x180c5454145899a 0x5160a287e8849b) (w 0xc1c52185e10f45 0xd1403088690b36 0x514030824d0e52 0x1f6c0bc8af28513))) (q (q (w 0x133412686970fd6 0x11cc21d866d0512 0x3a421183470e52 0x514030824d16b6) (w 0x5e65168046828b 0xa260bc859b10d1 0x133c26680610bca 0xb5444c88688877)) (q (w 0x270a112c2a3044a 0x111c0748225052e 0x108c2208487116e 0x1f0c12587c881d3) (w 0x1cfc22a85470442 0xadc15e85f90e76 0x1abc02385cd0ec2 0x94403085e30bfa))))))) (q (q (q (q (q (q (w 0x282c26784cd028a 0x290a112c487091e 0x3a404482250c32 0x10ec220844700be) (w 0x18440e8145024e 0x133c0bc40e98846 0x3a430184cd0b0a 0x14041f940e980c2)) (q (w 0x49e2668601099e 0x1742074c0e90fd1 0x161409341458a02 0xfaa093c6030a52) (w 0x133426783450a02 0x3a42df8061044b 0xaa2074c061024e 0x108c2c784ff0e1e))) (q (q (w 0x49e0748a7900c2 0x11c1a287f90ccd 0x163c26684cf024e 0x132403080e909fe) (w 0x10741bb839c81d3 0xd842118441094e 0x16641bd87a2824f 0x17a4302889f024e)) (q (w 0x3a423780610a5e 0x20c448d880480c3 0x187c14440e9907e 0x18426684cf0972) (w 0x6140cd8868824f 0xbd445b84a7090e 0x123453283388497 0x14040bb85d103ae)))) (q (q (q (w 0x120c05e80b710d2 0x108c2678b350882 0x92c17a80610972 0x52c15b4127824e) (w 0x121c0cd81fb0836 0x22920a5c8b7094e 0x1fdc3e3824b8586 0x2cd402f883f1096)) (q (w 0x2c2144c42315fe 0xa24241821302c2 0x17f40a58b350882 0x16140bc80470c16) (w 0x133426784b9024e 0x11a058c0610846 0x894058412781a2 0x66c0c2861e8163))) (q (q (w 0x5e645b84a7090e 0x24ac0fe8c150069 0x33c2b5861f07ae 0x14045ef834b091a) (w 0x2c42a2859b146a 0x108c183893102f2 0x89643480610972 0x8941a28349030d)) (q (w 0x61e05880610a8a 0x123428d82b103d1 0x3062112c50106a6 0x149c0ee82b7057a) (w 0x1744112848b0696 0x108c57f8501143a 0x23b42dd85b101d6 0x1614030861910d2))))) (q (q (q (q (w 0x61c25c80b10a5a 0x3ac28d8352844b 0x66c0fd85b103d2 0x140430c886911da) (w 0x89445b84850b0a 0x2c605881870846 0x2c20c3c56d0f8d 0x8963f480b194f2)) (q (w 0x2fa144c60b1725 0x2bfc152848301c2 0x58422180d3141e 0x1484576848d068a) (w 0x108c28081770f46 0x5f40e240d3804a 0x2892070c2030672 0xed42e4848d0062))) (q (q (w 0x163c38780b10846 0x2c5a0b0c22509fe 0x13fc1e685af03be 0x2940698177876a) (w 0x21a438781610512 0x13fc0588061099e 0x2c625c82250b1e 0x175439588c31849)) (q (w 0x132405840d3907e 0x66c24480348163 0xd4c24583ad030a 0x2c426683810846) (w 0x18425c861f0992 0x1843008bdb10d2 0x12e450580d282c3 0x18430c81610ae6)))) (q (q (q (w 0x7e432a82b481a7 0x27bc09887f7057a 0x1f1c12c82230496 0x1f5c2ea8725122a) (w 0x1d4124856b107e 0x17c241830d017a 0x108c57f8b350882 0x186425c8a350992)) (q (w 0x34c43485cd00c2 0x138a069c06117b6 0x21c43968547152a 0x34c247883f0baa) (w 0x34e3f480610972 0x5860198865030d 0x8140cc81c10b85 0x106c611818702fb))) (q (q (w 0x23dc0b0803502c2 0xc3403a80bd0176 0x133459a84410906 0x34c058807f099e) (w 0x1324030842315fe 0xb940dc40758972 0x7ec2e085c30bfa 0x7ec4f185c28177)) (q (w 0xd8c20d803510d2 0x176439289111846 0x12e426784cd1096 0x34c058806100fe) (w 0x2ec01a40bd86aa 0x11c2fd83630836 0x133405e82130b16 0x18403f84b9099e)))))) (q (q (q (q (q (w 0x2ee06780d30162 0x2ec10883490ba1 0x1d603a89f50846 0x133403a860b0ac5) (w 0x18441f80d3099e 0xc1c0a540758fd2 0x2ee25c84cd0b1a 0x1fa205ec077046d)) (q (w 0x1fc03a88690176 0x1d606980b100c2 0x2ee10281410331 0x1fb2069c27f0491) (w 0x586434814b8e36 0x13242678ad517b1 0x2c603a84cd0162 0x184058816100e9))) (q (q (w 0x2c61df838c80eb 0x2cd20b0c9431601 0x61e21184411702 0x6e6183861f0c01) (w 0xc45c141c580c2 0x7e603a83650066 0x33c2ea8c0f17dd 0x108c220818708e2)) (q (w 0x7e403a83610992 0x13f407741c5838a 0x1cb4486861f10c2 0x22c5ba41f98baa) (w 0x1f5c3d78a070b5a 0xa3c41e881f0f3a 0x7541fb833904a2 0xb3c24582b307ae)))) (q (q (q (w 0x24340fc885f125a 0x1754395872d1186 0x4a459a896f00be 0x133c266803106ca) (w 0x844505856b060e 0x1324211807518ae 0x66c3d5422580c2 0x844112866b0566)) (q (w 0x1fa44348307038a 0x8961bb8352838b 0xa8e1df83b909c5 0x18418381790c01) (w 0xa96280822482f3 0x21a40e281790fd1 0x11c455f841e82f3 0x7162118441166a))) (q (q (w 0x5e40f080750bfe 0xaa603a83610fd2 0xadc42582bd09d9 0x129c247830f030a) (w 0xaa450587e9090e 0x7860bc81e10bfe 0x1fa4108839b03f1 0x133459a805f12de)) (q (w 0x11f461081db0bfe 0x1d40bc85fb099e 0x76e0f084c900c2 0x1fa40fcc2110d5d) (w 0x7840bc85ff03b6 0x20fc434807506c2 0x9745b6417980c2 0x108c0a241db8236))))) (q (q (q (q (w 0xd8403a41458422 0xaa614d868c83c3 0x2b540bcc4b902f1 0x5e2158c4cf099a) (w 0x3ca158c2b108d2 0xac40bc88690b2e 0x243407740f383c2 0x20fc59b80ef8e5a)) (q (w 0xa9c03f8191173a 0x7540ee860b147e 0xc1c0e289230c02 0x11c4079858d00c2) (w 0x2cd402f80750882 0xd2c0a387e90846 0x2e1c071848d06a2 0x61c59a8471005e))) (q (q (w 0x132403a84230882 0x20fc458883881c7 0xe5c4e180c704a2 0x1fc1b485c3072a) (w 0xa941a980270292 0x23fc15b81e90b9a 0xc1c03d819b0d5e 0x132403a80610846)) (q (w 0x7ec24284870b1a 0x1fa407980e3116e 0xabc07184a9161e 0xd8443480f30b1a) (w 0x13f4077407b80ea 0xaca063c83f166e 0x924127822b03ba 0x17c1838211018e)))) (q (q (q (w 0x13244b780610fd2 0x1ec59a80751842 0xd04115833e80c3 0x184305820105fa) (w 0x308409480f3166a 0x1ec23e84cf00ea 0x1fa418381f880c3 0xd84434807b00c2)) (q (w 0x14ac03f406180ea 0x3cc213806080f7 0x184096806108d2 0x18603a836101e6) (w 0x18203ac4ff00ad 0x14cc5a440618972 0x1fa42cd81b880ff 0x204c0a68830818f))) (q (q (w 0x20fc030883d0f8e 0x157409a895481c7 0x23c046815103a6 0x1204010881081df) (w 0x9244c7827f0a7e 0x3bc3eb820f0616 0x20e45c588a914f6 0x20441e88310fee)) (q (w 0x113c228800f06d2 0x1334431881311c2 0x1c9445f80e3038e 0x1c8c4a1872b1126) (w 0x175439685470ef6 0x207c03080c70992 0x1fa2063c83f0992 0x31e06380610182)))))))) (q (q (q (q (q (q (w 0xaea03dc07b0a31 0x149c1a981dd0916 0x201a071c42b0a02 0x204c4028c0b06b2) (w 0x113c3f040ef80c2 0x3ba079c7231286 0x132443180c700f6 0x2c34620407b907e)) (q (w 0x1fdc6058b8b185a 0x113c007877b1062 0x23a44a1854711c2 0x1c8c3968911117e) (w 0x175440981c70e4a 0x31c03d83830b42 0x20fc264881f00c2 0xbb4162863c80f7))) (q (q (w 0x3be2498b8b14be 0x14942e0839512cd 0x14a40f181d91232 0x1ec02687370c06) (w 0x133403080c70b1a 0x31e030881280f7 0x3a641e8c0b01d1 0x13ba071c21101c5)) (q (w 0x2b1c13789eb101e 0x1f1c41884930f5e 0x282c07580e31086 0x1cb42a383150ad6) (w 0x114439288bf11c2 0x250c227836900fe 0xbf407485190e46 0x18403d859b0512)))) (q (q (q (w 0x1fa441f85d5018e 0x36203fc4c9103e 0x1394051837101ee 0x151c2198451089e) (w 0x1c8c39688bf1286 0x20e460585d50e4a 0x31c18a875b1062 0x1fc030807b038e)) (q (w 0x1fe41f84c9103e 0x1fc02686071725 0x1fb203dc06100f6 0x2dec1b480f30baa) (w 0x1c6c30f8b1703c6 0x2a8a03fc07b0992 0x3cc2ea40c782ee 0x31c1b4871b0992))) (q (q (w 0x1c6c03f87ed00f6 0x2acc048407f80f6 0x3bc2b08636818f 0x297c27182a300a2) (w 0x1fac5fc8b8b16ae 0x1dec071c8e10fca 0x4c3f083710fb6 0x3cc45f88e90a8e)) (q (w 0x1f7c2ea87250e5a 0x2052009c1c70fce 0x297c27186290546 0x151c1b8836f16ae) (w 0x1c9439680f3117e 0x1f9c5fc87cf0bba 0x71c3f287530ece 0x1f7c3f087db0b42))))) (q (q (q (q (w 0x1ec38d87de81d3 0x297c06340ef80c2 0x151c1b8843308a2 0x1cb407988bf1286) (w 0x1d9c3a987250e46 0x17543f28bf9139e 0x3a411c80ef0fce 0x1c6c03f83990026)) (q (w 0x18426481c700f6 0x132403d871b0fc2 0x4e03d871b0fb6 0xda45bd81dd0871) (w 0x165c3918943089e 0x1f842ea807b09fe 0x52c03d84c90e36 0x23c06c407f80f6))) (q (q (w 0x11444e084e506e2 0x250c2a38433089e 0x1c94391872d117e 0x1d4c3f387cf0baa) (w 0x2bcc18a81c70926 0x18403f83990026 0x3bc03d871b0992 0x1ec38d84c90fc2)) (q (w 0x3dc05180908027 0x13943f38ab306e2 0x113c228800f0ef6 0x22fc4a185470866) (w 0x124c39287230e5a 0xe640e38af30baa 0x1c6c264806100fe 0x1ec009823901de)))) (q (q (q (w 0x1ec38d84c90fc2 0x165c0ef8438801f 0x4e030804d09fe 0xfac29789e50fb9) (w 0x13c071407f8fd6 0x1b6c45f88e90dda 0x1fc1b4844f0db2 0x1fac3ed87e117f2)) (q (w 0x3bc3f287530ece 0x4c39b8b170c0e 0x1c6c007804d09fe 0x133426781c700f6) (w 0x3e43480610992 0x93a009c70b1355 0x13e10782470f0e 0x1142030c657027d))) (q (q (w 0x34a03dc621011a 0x8f203fc20f0126 0xf2046c15505d2 0x1ec31e408f8292) (w 0x24628185b880f7 0x3a051c58d09ed 0x1c5c2d6400f8972 0x3e407b823e818f)) (q (w 0x1a6435586d681b3 0x38e3e686e10f3e 0x3a641781450205 0x3be41781030fdd) (w 0xa64239889d0191 0xa4c53740c980f2 0x3e609086f681e7 0x40e28087b70ba1)))))) (q (q (q (q (w 0x2fc19c81090625 0x5040bd80350246 0x8444f38965046e 0x40c14d801f0b9e) (w 0x147c29181e502be 0x40e299850106ee 0x4b642389791045 0x4b20a5c081136e)) (q (w 0x2040a583370ec6 0x10404f414b86d2 0x5de107815582d2 0x56c0bcc373008d) (w 0x65c0bb81550e92 0xdd414d801f0296 0x25940b380348297 0xe8c09183cb02cf))) (q (q (w 0xa6c00f85ab074a 0x65c02a833882ef 0x61e022804103fa 0x65c19c824502d1) (w 0x24443164169830e 0x61e42385d50e4a 0x14e420a814b0741 0x11ec1af8187003e)) (q (w 0x5a44b281310166 0x7c10485390d42 0x61a0a5c0b50536 0x52e23d814b0262) (w 0x52c11b82cf0fdd 0x2f820a5c29b0166 0x64647481878e3a 0x175441641b98e4a)))) (q (q (w 0x14e40dcc1b9038b 0xbfc02a41d3801e 0x182c4ae869f11f2 0xb3c0e981b90412) (w 0x11c423b847b057a 0x52c007829b016a 0x74e00787e28373 0x5ec02741d58296)) (w 0x281419c8a0f020a 0x6e411b81d505ea 0x1194059829b0296 0x4f816a))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1769933346462285828),(3,58488303684600083188104291203078782997),(4,22971103372340579086237702),(5,2256099855298882340245098690839372538149239665133755695110),(7,2089179),(8,24025817095),(9,72544109475045882166034568),(12,145138219417609),(13,145140366901257),(14,1144050660432199899),(16,11275534473),(17,13423018121),(18,13423149193),(19,15906611389),(20,1148554808472903833),(21,3800421132487614603289),(22,7859128224800700661913),(26,13691617436),(28,14942214005766452543494),(29,11363577188362450542617),(30,1148520721666203814),(31,16118471665027722502496899308154044420),(35,13825851550),(36,2509049960989318357028),(37,8892375605649576738984),(38,136904634491092),(39,569518009713449431962792173719),(40,2292152470062705267505270049783812),(41,1387144423049437220),(42,113262516822174),(43,71939646596776409353797790),(44,71939757254709658328064167),(46,1950072933779144723),(48,14499375053308271304738),(49,1148521271623344298),(50,25692219556204164505796614),(52,4464526443736432091161),(54,841827035144166993446876348422),(55,10182836931263069331474),(56,10182981046451145187346),(58,71939757281747200017547422),(61,56826261577624181586828754441673424900),(62,116558635663509),(63,855784546662342809),(66,1787975236655317061),(68,1121516718034165913),(70,11437445232199427612719),(71,1148520721666203687),(72,1071985918763294925),(76,1148544913002389679),(77,12215058583),(81,1153061708514123951),(82,1085494518957334697),(88,12101482991104444407878),(92,1121513418693976233),(93,72846340749793457857699976),(94,7859159753297432445081),(96,136903896236219),(99,1873559574641508400),(100,9187437914944326279304),(105,7010587006259187359894),(108,1396146674501689375),(109,96717496956335008839499805),(112,4787126568747871563520468321624224),(113,5152261932677104735372895576375356),(115,828761849185181853),(116,1144051210053443765),(117,129758010237125),(118,864795044384964757),(119,17047691476),(121,9187437921543006863517),(124,497710233252682291250711412884),(126,14631051419),(129,628943362839516336360061608084),(136,1585320401322631193),(138,11806208971939439157273),(142,13577312605488510672943),(147,986401580642582683),(148,1008894837821505688),(149,1121523314298626201),(150,1144050659155820566),(151,195720317820963),(159,10773132750418941878306),(161,62128581681225),(162,1040451924741546165),(166,544997683829055541),(168,3991987215282222468380440972380517469918380036),(170,1035945574254567575),(171,10847144907794660253730),(172,1080994768224952517),(176,15237474523479364001817),(179,61662338072320388378099860),(180,38552277309873081665281131877202321544),(182,1058466323385360580),(183,693263348474096233524249149460),(185,89464679908407982143356964),(187,4706053878899987038217068958916756),(188,110514274680990),(190,596759038582046463027678879880),(194,7527140881267734954138),(195,114856808309471329708884028),(196,5192893613340730352217631873024152),(197,846779546632364196),(199,3984911086824800559124),(200,126039372140906649574916156),(201,188572754378784),(206,1062978719374287035),(209,8707921672961711882412),(210,1148554810351853737),(214,19647332217234683332919318),(219,129758144463067),(221,279805582297411222432221945881),(222,633898146676441610717519790248),(226,25234964698),(228,1914091971288031279),(231,66527701671977),(232,10920972421984172711944),(233,2089146),(235,1044962122311016623),(237,84628386433223247282774036),(249,11215908654132681343016),(250,11216124826914795126824),(251,1080987070704001230),(261,131407411994782),(262,1080961229026328744),(266,1121499123700572329),(269,13208945246294295216231),(274,8523413691031877132484),(285,1873559573903253536),(293,544971292798263316),(294,1148554810352263352),(324,1148550411634352303),(337,193520556679237),(340,65289410719595254227607702),(342,33551454981403058062360582),(351,96725429056287803458363437),(352,8458064414020683719204644927356932),(358,1153061708312879291),(365,67706967192911531851628696),(366,986403780672307293),(367,20737523748),(368,995401083450245292),(369,7859218298442515480729),(374,14351918195407746891782),(396,188573156950054),(404,9482495752530923241638),(405,72846562344924367744917689),(410,132507057873052),(430,1459212463857270853),(435,1121524415018467525),(452,103366643826847),(473,72544220187048167406690508),(477,229254349103172),(480,13577312605487772573765),(481,23891517517),(486,8671010170415783207082),(490,131957301944492),(496,15495760461860801429574),(497,123159329726664),(503,8560329692228288405672),(514,12396644407632502292552),(515,12396716465226540220488),(517,77380144857966262764544176),(523,9371900862528698515608),(525,1008921229322191048),(535,8707921669113555411100),(538,66526158290964),(539,1531274456545697812),(540,1071985919098839210),(543,8707921672961711906989),(554,3449141),(555,34155954681119577668190214),(557,8302025743299115630788),(572,5192925804921125459596042520936606),(574,986405429537317021),(584,1148550411902787771),(586,479136183784243882383644718249893215698965),(593,8892389113150192591044),(597,8301994215350193037460),(598,8560329705973257519272),(600,207265190346812),(606,15101255854),(608,1013430327178862740),(611,16108069021),(618,139653010899158),(620,139653010866351),(632,136904768757969),(633,1144034716305400004),(637,8671014676765800259753),(646,1153058408100077721),(647,589331096225663323305812541612),(670,129207314727108),(673,130857723322570),(675,3514721),(677,3568271690894264748228015965825468779053842436),(678,70126183868684796863742088),(682,8707921672961711882405),(687,1896051180807946265),(690,13135522968099845677088),(693,16108069098),(695,7010609527555859292335),(708,1032471312351318007676605169670),(709,9445881516147971907742),(718,842274297670394025),(719,631424684154186520116147323030),(725,65289410679062857581273236),(729,58337681405931763935813792),(734,188186231035228624215315972100),(736,633898146676441619514552549552),(738,129206911983797),(750,206716306726967),(755,4381527900317902257899693077340201),(760,8892402629447102455981),(784,1751918947952803844),(785,8121057348),(786,13171484235866900799561),(787,2271818057305997054198241195851780),(788,15089787958356128956422),(789,60480052453446),(791,22952468567),(792,83021248782392),(793,3547457),(794,14610172612439680614406),(797,3252489),(798,14315015698961427202052),(799,11437373172956055117849),(800,14610163604140780027908),(801,14794631044877875544068),(802,14942204997467551956996),(803,112161730027669),(804,6491123774564741343056225133461536),(805,1582216129875072045039775274549252),(806,12618036865013010325529),(807,463918595072901142),(808,3186983),(809,869297544769216676),(811,3219749),(812,3252501),(814,3187055),(817,3449113),(819,130857655902378),(820,3219805),(821,112162871140533),(822,990912328639266975),(824,1541591888941272553707278082113540),(825,3350823),(826,195720653479981),(827,17114521774),(828,96717644530287597978984473),(831,972894631594008597),(832,3481897),(837,65289632134584929007206536),(840,124258908332213),(841,3547445),(842,1153058408100339881),(844,3449143),(845,64684541936387269961408664),(848,70125113998057619821199513),(849,23892107377),(854,206716306726937),(856,1148549312391266462),(857,3219781),(858,7527140876319328641172),(859,1153061708111552687),(861,1153061708111470767),(862,75264118629071318339141782),(863,3481929),(864,3514697),(865,1121523314298650777),(867,129207314710599),(870,11437526295343385714710),(871,3449173),(875,96717644530288698296016921),(877,3449175),(879,1544765462204956694),(880,93701122929993593388204094),(881,1121523315104096440),(882,237712598167494355054963589124),(883,7822248249102035124376),(887,127558852821199),(888,66526628192324),(889,1040437629345521833),(891,60755311598650549368701076),(892,28254445676),(893,15772377266),(896,34156213174254879254175785),(898,3449191),(899,7010609527555859218597),(902,7969853728537095381128),(903,8781708649257825427669),(910,123159933780061),(912,8855509141299683492042),(915,17047617645),(921,972894631594852509),(922,99136086636484344456749124),(924,1085496718316355754),(939,136905372475561),(946,77380144848943669944123561),(948,1153061708111864023),(949,812122821726079749789688602649),(950,11806425149670295011373),(951,88255385108873683681992741),(952,1085496717510926509),(953,13577312605488510935119),(954,70427529906895064424325273),(956,119860593279134),(958,8080592741425252499626),(961,1121528812863496361),(962,105015844110507),(970,9445854494552153727129),(971,1153058407294771353),(972,96718234970215893875105817),(976,8560311686077391356040),(977,130857454854342),(985,15101288622),(987,2080979),(989,186923151433805),(997,14698602670),(1000,1121513418693992617),(1016,1062978719374074029),(1018,3579060210200840953881),(1020,1040455772025512107),(1022,10330469444392132485142),(1023,8855504628902889095322),(1025,1008922878186094661),(1029,139652205445189),(1038,1121520016971964612),(1060,869297544702107805),(1062,7859141737249454194841),(1064,77077581330120440196440217),(1065,7969961829224420925593),(1068,14462598659850004201478),(1069,193132550029958606017521565700),(1070,1396146674501820463),(1071,869299194237984922),(1075,3383607),(1079,14499483139698522718212),(1080,15033917536),(1081,414379000178720836),(1082,71939757254703061325463722),(1083,1531274456545533971),(1084,229254349103124),(1085,129208120131762),(1089,70125077064037075755761816),(1090,11437445230550160171049),(1091,186923151433801),(1092,981884784526155799),(1093,3481957),(1094,66527701794872),(1095,7121289991998116454554),(1097,3481959),(1098,2941249),(1102,65289853400927223747420313),(1104,3383655),(1105,1121496924677259414),(1107,1121528813937238197),(1108,188023401275471),(1109,968391031027835033),(1110,8120729636),(1111,1121528812863496375),(1113,11437373169106824773657),(1114,129206710624437),(1115,121510733455532),(1116,2924853),(1117,306277763768557604),(1118,1121523865061073065),(1119,3416405),(1120,70124486763723117825433736),(1121,3481969),(1122,1121514518205628585),(1125,9187469457737460916377),(1126,8892402629447102578844),(1127,574473698252265859756737241224),(1128,544986138151419924),(1129,75264524646595421894131848),(1130,544968544019193892),(1131,72846082535912671397879968),(1132,869299193969549462),(1133,1148524020402397338),(1137,1153058408234655928),(1138,7121285486749557342374),(1139,1121523864994226360),(1140,3416445),(1141,129207314604213),(1142,1153061708514517182),(1144,1148554809680863401),(1145,1121500773102297238),(1146,544996034964029478),(1148,77380144655278989020307616),(1149,5030565002197725974164590453653668),(1150,23891681316),(1152,1144019871287656622),(1153,1121515067961417897),(1154,208914793332796),(1155,3449209),(1157,1153058409979510985),(1158,3514649),(1159,4464440851152175808532),(1160,3416421),(1161,1607825203843858440),(1162,3416373),(1163,1153058408301519029),(1165,544997683829112905),(1166,14295916630),(1167,8781695141208057897161),(1168,2924841),(1169,1148521271623344282),(1170,8781695141208057634985),(1171,869297544769233046),(1172,13209012797539591192614),(1173,112163139592379),(1174,1148524020133961878),(1175,1153058408905498777),(1177,77378373745328265700458671),(1178,15772303538),(1180,1585329197751541792),(1182,1612349146651091017),(1183,76775275543258197465309252),(1184,6973698021711395790996),(1185,3383639),(1186,180876575694921),(1187,1153058409375244441),(1189,29231292870764793461557929665670218224916441907204),(1190,1058472920119468213),(1191,3473529),(1192,968391031363379353),(1193,3121273),(1194,8121057316),(1195,75263528436841002149552264),(1196,1121528812796453057),(1197,68010047216050380687458440),(1199,9445818460806728736944),(1200,1144051209113092180),(1201,8892402627248079429833),(1202,112163139592373),(1203,77380144830941916288123055),(1204,72846340961487381033566376),(1205,391843957598109718),(1206,7121298996998348021926),(1208,15772328114),(1209,188023401275465),(1210,69786761946038263904615441868477480964),(1211,7527140876319328665753),(1212,66526292525078),(1213,1153061708312879263),(1214,140203773452446),(1215,126456656478375),(1219,34156213174254881401921609),(1220,11806208971939237896224),(1221,1121528813467664553),(1226,111063963566259),(1227,113262651236535),(1228,131405465510046),(1230,1121515067961319577),(1231,959382179283705925),(1232,23891386441),(1233,1958079),(1234,231453036568601),(1235,77378373745326066475860128),(1238,13577312604388260913200),(1239,13577312605488510935113),(1240,231454445838377),(1241,27985281060),(1242,66527701696548),(1243,1153058409375244457),(1245,196828622020711),(1246,13577312605488510672937),(1247,11806208975238511108128),(1248,188022327271449),(1249,7969952822025031942296),(1250,69955329252822261589978158852947222553),(1251,195720653742153),(1252,1585320401322909721),(1253,3579082729298489434137),(1254,89464679908407982143356936),(1255,544988887400325145),(1256,229255758389321),(1257,463921344993206345),(1258,1612349146650828835),(1259,129206911951029),(1260,1071986469458731210),(1261,13209012797537443446854),(1262,1585329197751697481),(1264,1022418282630906004),(1268,1153058408234393753),(1269,66524212011053),(1270,1153058409375260853),(1272,140754602672239),(1273,202317723713616),(1274,990912328840552602),(1275,1148554809747972280),(1276,9187446923243293974664),(1277,636377956169790530427052294327),(1279,65289853400927223680278664),(1280,1121528813870317761),(1281,72846303896839356083912840),(1282,855787295844245658),(1283,8121098276),(1285,16108044397),(1289,596759038692808011505621967018),(1290,3449189),(1291,11437445227251558064150),(1293,124259512524978),(1294,124258908332215),(1295,13577312604387119996969),(1296,981904030073552968),(1299,1121517267924459668),(1300,970579147049783329211019296774),(1301,886461786363329514319882158127),(1303,1153061708514156719),(1304,1603401327533981781),(1305,1153058409979224233),(1307,124258908496068),(1308,842271547012087957),(1309,1148554810352271576),(1310,25235013880),(1311,8892402627248079315142),(1312,1387139475112697881),(1315,7121285486749556875351),(1316,7969898772228406386757),(1317,1531363526316818500),(1319,9445854480807251943593),(1320,9371981917426386534513),(1321,124259512541362),(1322,1541621601013594069809542570573828),(1323,3210048751039504760857),(1325,8560118009301034123301),(1327,1585320401322909727),(1328,1121515067961442473),(1331,7859182273494592667801),(1333,129207314636983),(1334,207996898847158483316971274244),(1336,17047396563),(1337,1044953874698936456),(1338,1148554810352296126),(1339,972895731106488470),(1342,7121258459103539544200),(1343,1153058408100274329),(1345,1148554810351952047),(1346,1153058409308422345),(1348,1153058408100192409),(1351,111225344855148633401073705),(1352,4169401060405587550278),(1353,66526292525112),(1356,7932955736791659724953),(1357,193520556679241),(1358,126038486647647107098779689),(1359,1153058409375523029),(1360,1153058408234492057),(1361,1085496718383702214),(1362,544968544019193897),(1363,12101424440460393652249),(1365,1121528811856863385),(1366,1153058409979240617),(1368,1585320400450560032),(1369,188022326992915),(1370,12101501009351378804744),(1371,119860995301469),(1374,1148554810351870127),(1375,98966449619093),(1376,10920724722354997215240),(1379,1531277205324603421),(1380,14647093112288856678418),(1381,1017928978064244807),(1382,7121289989799294681252),(1383,8117535783464169840788),(1385,1585320399510675477),(1387,96717644530288697490612249),(1393,1121520016569147575),(1394,8892389116999288766630),(1395,11363464596172608577555),(1396,9187518980837935972488),(1397,7890624882221308542132586534797318),(1398,8117553796212875280533),(1399,1121500773102297254),(1401,1835104),(1403,71032509456155675412594837),(1404,136902687924377),(1405,855786745484386458),(1406,1143997874074738711),(1407,5030592245342030360152408197726389),(1408,12618036865012607672345),(1409,72846525446938669354729659),(1412,7859159753297432559769),(1414,208913383825453),(1415,123158188531868),(1416,1724175665335251888982071854546948),(1418,32644576212320437915787296),(1419,1153061708111863998),(1420,9372026979811073622184),(1422,554662426678488025538321612936),(1424,1153058408301404313),(1426,103366643761311),(1430,911217564834510601242796285999),(1431,1013430326977437892),(1432,188186231035228624215785734148),(1433,1860017436120891414),(1434,990912328840544404),(1436,544983388365717526),(1439,486424497642446889),(1440,1121523315305283753),(1443,8670825501388973662362),(1445,1121528813870391512),(1447,11363464596172608692259),(1448,1148550412104114359),(1449,7932969249239876427929),(1450,1062978719844098255),(1451,186923486978116),(1456,123709890977964),(1457,18776927656597554358921924727409786884),(1458,1062978720179380399),(1459,120410953072798),(1460,1153058409308496073),(1461,1153058409979584713),(1462,84628017358724685541613588),(1463,1144014372990820409),(1465,1693493114512523444),(1468,1711427238203236405),(1469,1148547113099509926),(1470,544968543952085028),(1476,8560262143732711194760),(1478,11437274093764252966950),(1479,8043739782374401204373),(1482,1044962122311213222),(1487,1121517267924459716),(1488,1148549312391004318),(1492,1044953874766045320),(1493,8117540287063797440665),(1494,534854781291855223646099546248),(1496,13825990830),(1500,59380138156105),(1501,8707921672961711890605),(1502,8121098308),(1504,1387144423116546068),(1509,8523265061247782371497),(1513,1657386792661819437),(1514,113262516986039),(1524,66526628192333),(1525,9187564043225441697945),(1530,846777347407683748),(1533,846776247694688277),(1534,815249400095285269),(1536,8302025742199402438809),(1537,1080987070099226717),(1540,8117553799512148492474),(1542,9372004456317861716125),(1544,959372836052836505),(1547,127008761307302),(1549,1148554810351902895),(1551,1013430326977274009),(1552,8080633281519486935193),(1559,11476992165),(1560,195728707903685),(1563,8670956115125022974135),(1564,1612349146651041871),(1565,8892389109851255054537),(1566,8670956115124821647541),(1570,130857656082605),(1579,8117526774615043907737)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1846902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x27a0a5c5011729 0x52c0bd833905fe 0x214414d80b508ca 0x1fa205ac04f0a66) (w 0x574085897d00ea 0x52a03ac533032e 0x2d4167807502f6 0x13c299829b003e)) (q (w 0xccc58b87e880eb 0x8dc35082cf064a 0x14cc059829b00ea 0x10241d04075809e) (w 0x5740fe8196816b 0x13c03a81028297 0x16cc01a404f8166 0xe8c1e5807592ca))) (q (q (w 0x16ac1bb8073074a 0x7c02781090242 0x27a059c5330536 0xfa43d08925123e) (w 0x2cc023837b074a 0xa6c00f85330296 0x80c0b440b3809e 0x40e1af8965006a)) (q (w 0x11c04f81fd1181 0x40c1d1837306ea 0xa6c00f8073015e 0x5520aec0b3009e) (w 0x7f40cb815b06ea 0x5dc059829b003e 0x5740bb8179009e 0x15543f44155809e)))) (q (q (q (w 0xd2c01a83cf056a 0x8a40a0822d069e 0x424081854d0746 0x24c00f8ba9020a) (w 0x4842d580730166 0x40e027829b02aa 0x22fc406871d0865 0x55641685d50e4a)) (q (w 0x13aa00ec00f0039 0xda438e8b571492 0x151c39288bf12f2 0x20b440d85d50e5a) (w 0x43c092880d15e6 0x7c0858bad02b7 0x7402780810536 0x57605981030a76))) (q (q (w 0x5741718121013d 0x1ad41e88c5682bb 0x13c03b8425088e 0x7c0ad85aa82d3) (w 0x7402780810536 0x5a405981030a76 0x5520adc15d041e 0x2cc081853b003a)) (q (w 0x17c0ae820f02d2 0x130c3ba417782b6 0xda4096817985f6 0x5dc29d8081073e) (w 0x7c027810302ba 0x11c17b8074825b 0x211a0dcc40d0826 0xd540bc8819086a))))) (q (q (q (q (w 0x2bc0bb81b9025a 0x5a40ad805f00e6 0xa6c0ae8093041e 0x1d2049c1030a76) (w 0xa6c2d5807306be 0xd7c0b3412d809e 0xa6c09680af0246 0x1cc0578074825b)) (q (w 0x48c0b340758536 0x13c14d80750b56 0x300c273883280eb 0x26cc37587170b4a) (w 0x4c40bf81e90ae6 0x2be08780af13c2 0x1cec48385d5107d 0x2bc19c82bd030e))) (q (q (w 0x140c42f8a0b034e 0x354023835303fa 0xcc2098409078a 0xe7c1fb80750062) (w 0x7c09683750852 0x7429c804f0536 0x2cc0498951012a 0x25da03ac1030a76)) (q (w 0xbf453e84db0826 0xe7c1f3804700aa 0x13c00f85cd0692 0x2cc081853b003a) (w 0x2be0498375012a 0xa6c03981230b55 0x20bc17a87e8825b 0x40c29d80b3003a)))) (q (q (q (w 0x1344023415b80ea 0xd7c345415d85fa 0x84415c819f006a 0x11c1898379059e) (w 0xdd4057835282d3 0x29f401a835f075e 0x574214816903c6 0x4b406a8097003e)) (q (w 0x40c29d801d009e 0x56c04980950166 0x3c26e404f80ea 0x10a422c407589ae) (w 0xaa4090895b00ea 0x1d41ba801f009e 0xaa4090801f12b6 0x1c742724093809e))) (q (q (w 0x2bcc0e2872d0a8e 0x29cc299853b003a 0x31403b895b0126 0xaa4087801f0536) (w 0x80c3504093809e 0xd7c1d040958282 0x2ec01a801f082a 0x233a057c29b003e)) (q (w 0x10ca059c29b003e 0x175439288bf0926 0x3c40c8847106e 0x11c423b847b02aa) (w 0x48c37b40c58126 0x40e027829b00e6 0x1bdc11b83310d41 0x1d2087c04f0536)))))) (q (q (q (q (q (w 0x2364091c0b3008a 0x24c2328477064e 0x13c14d86f70242 0x31402f810f02f6) (w 0x13c4968122825b 0x48e049846508ee 0x10542e185671081 0xcec059861703ca)) (q (w 0x48c081816711b2 0x484087817b025a 0xa6c062805f0dee 0x24c23d8477009e) (w 0x2d61b980b4821f 0x7c1af810f00aa 0x1bdc090810302ce 0x13c14d80c500be))) (q (q (w 0xd7c05a804680ab 0x1540cb81fd016b 0x4840818167003e 0xa6c062805f0dee) (w 0x236c3f14055809e 0x15400e80fd105e 0x17c37b809308f6 0x76027829b018a)) (q (w 0x15600e85330129 0x20f42d481910e2d 0x7ac0d182bd1416 0x14cc3508653045e) (w 0x11dc02a801d0536 0x185a04ac09308e2 0x5ec19c834305fe 0x148c2b98095045a)))) (q (q (q (w 0x8944ca842b0f46 0x52c23d8501016a 0xfdc23b80130536 0x7429983a1079e) (w 0x40c02a8035003e 0x2d407c8093016e 0x7c299814b009e 0x15401a801d0536)) (q (w 0x741af83770206 0x4e0818055006a 0x14cc0098377015d 0x1a82009c103003a) (w 0x760098209028e 0x5f2027caa31081 0xbfc027851d072a 0x6d40df80e10e1a))) (q (q (w 0x11c090801d0382 0x52c1048a030d42 0x1d200ec01f0536 0x14c42f5404f8216) (w 0x24e308890a80ab 0x10b42398afd12c1 0x2be5c48446812b 0x311205ac6db1601)) (q (w 0x270a05bc53d1376 0x108453b40c58842 0x2f043e640e188be 0x3b415a40f98ff6) (w 0x14dc45e40ed95f6 0x40e0eb896681fb 0x40a087c8891035 0x1614290816309e2))))) (q (q (q (q (w 0x1fba081c60f0a52 0x40c4b4834d0d22 0x183c4f689b70a02 0x30441741038a52) (w 0x3bc007871c8243 0x109422441238206 0x52e07487ee825b 0x2ad42b28aeb0c79)) (q (w 0x244435f88670d56 0x1984332865f0cc6 0x5c08d808b0156 0x1e6c3f987ad1036) (w 0x1d643a587d50eee 0x174c24c84971442 0xf9c03a4155801e 0x23b40adc1bd0612))) (q (q (w 0x2a7c0aa87e51836 0x28ec2c282510532 0x48c0a5824d0c06 0x5560818529114e) (w 0x3a40aa81a50fdd 0x20ba074c155034a 0x286c0748281049a 0x3a410781230a02)) (q (w 0x9340a287ee81d3 0x3ba091c24d105e 0x12ba091c123049a 0x26943764145805e) (w 0x306c0ad860082ab 0x1f643e786030b0a 0x229c08d84e502aa 0xa0407481030a52)))) (q (q (q (w 0x3a62268123052e 0x3a43fd800f0fe5 0x1e6a074c529114e 0x48c14c879f001e) (w 0x1da441440e981d2 0x3a400786031036 0x1fbc4a688408247 0x48c07788230842)) (q (w 0x3a60818af301d2 0x22ac5d583d1095d 0x108423980c90112 0x1ddc00787888207) (w 0x20a42bf8b508247 0x3c3ea87f31056 0x1ed41b785e682ab 0x1e0c41188091076))) (q (q (w 0xa7c5508aab17d6 0xd20adc61108e6 0x140c1e88347087e 0x293a0aec02701e2) (w 0x11120b3c61308ea 0x12c42ea4169923a 0x5e6249881882ef 0x22dc27f857d0be1)) (q (w 0x18720bdc82f1082 0x2c840bec5ef0a6e 0x5f42f6417f8542 0x61e105843882fb) (w 0x646220848506a5 0x234a0cbc5291545 0x3c07741a38a6e 0x1c9448886a2834f))))))) (q (q (q (q (q (q (w 0x46c27541b58baa 0x181c35b86768373 0x75e219880c83ab 0x141a0eec2810461) (w 0x130c02341e19172 0x7a645b8c5683c7 0x12320fcc27f1531 0xeca0fdcaed1472)) (q (w 0x19b403a8b5507a6 0x22745874201868e 0x82e23882e3052a 0x58a112c4ff1199) (w 0x11460b86ef0a5a 0x8ae27f8ae48453 0x1ce2116c37b147d 0x12441f68c1700b2))) (q (q (w 0x233a02cc4ff0b0e 0x14dc2398aad0046 0x57c296822a848b 0xa9627f80a484df) (w 0xa9402384bb105d 0x14b42be85c70822 0x153c1a58aa2854b 0x1e7a153c57d09fe)) (q (w 0x17c040808b017e 0x2fe3ec80f90482 0xaa616b850f0711 0xaa405f84bd1045) (w 0x219c1538335023e 0x17743928723122a 0x97c0a4857d0fde 0x60c42387d90ff6)))) (q (q (q (w 0x7fc102852d0302 0x2fe13782a50412 0x148208fcb61105d 0x15f429684ff017e) (w 0x11c25b882e817f 0xa940ff80bf0303 0x16d429682a6817f 0x15f427a85c28307)) (q (w 0x336066848c83ff 0x147c0c0834b105e 0x2940ff83350afa 0x47c296818309fe) (w 0x14b40ff85690f6e 0x153a05fc0bf0306 0x13fc2b385c3078a 0x22c59c411f8afa))) (q (q (w 0x258c3cf882304ca 0xf9420d8181803a 0x211c2e1851f06d2 0x9bc3ec857d09fe) (w 0x14b4104811f017e 0x211c1168180823f 0x147c1b4826f0fb2 0x606296857d09fe)) (q (w 0x33445b880b1495 0x20bc45f80470696 0x10ac11485d50e4a 0x29428f8181105e) (w 0x9bc2be84ff108e 0x47c2b483350a5a 0x1bda052c0bf0c36 0x1f343cf829500e6))))) (q (q (q (q (w 0xc7419082c30236 0x1ce17381090202 0x153c066c3b5105d 0x211a080c4ff0afa) (w 0x1edc16e411f8bb2 0x43423c41818bf2 0x60416187cd187a 0x29429685b7019a)) (q (w 0x23a441780cf0ace 0x1fec12f811f0e4a 0x156413787d9108e 0x17020c1c101066a) (w 0x30f418880730086 0x6840c082c30f9a 0x20bc06787fb0aae 0x14b40c180cd106e))) (q (q (w 0x1cbc3198567014a 0x97c08f872511d2 0x9bc3ec88470ff6 0x156405f84ff0afa) (w 0x189a021c101066a 0x2de44f5885d092e 0x1d3c2a48a130f9a 0xcd406b85a10f12)) (q (w 0x23a4417872310ce 0x211c12f811f0e4a 0x156441b84ff0afa 0x1f344808c3c80e7) (w 0x155c0d081810586 0x20bc067804300e6 0x97c08f872511d2 0x13fc423816b0ff6)))) (q (q (q (w 0x2fc13787d90afa 0x40419a85670ab2 0x5e4211848c8087 0x1ce41784e3091e) (w 0xadc4b182e70dc1 0x15241f1801d1426 0x20bc067807312be 0x1c8c39688670a8e)) (q (w 0xcd441b826f09fe 0x171c1fb85671256 0x1754296857d0412 0x29405f88470086) (w 0x11a00ec7ef0202 0x10e3c281df05e6 0x6e2039c0e70251 0x221c40040a58806))) (q (q (w 0x3360fb8ba8817f 0x56462288b7173d 0x4061808b4681cf 0x5ca08fc88908a5) (w 0x2ec2094c8fd1242 0x24d20b9c601145e 0x1f20c0c2110852 0x30e42d2407d92e2)) (q (w 0x160c02341838aea 0x14d430e41b98b02 0x2ab20efc5ef0bda 0x211c3ec87fb0c22) (w 0x7de138825704d2 0x1aac0a381a90a95 0x5ac10b81310abe 0x145a0a3c11b0586)))))) (q (q (q (q (q (w 0x5241b78323112a 0x6640ca883b03d6 0x1e243a7814715d2 0x168408d82c30516) (w 0x25843e8880903ee 0x10b429b828b0bde 0x126424b86110ff6 0x51e556860f106e)) (q (w 0x19220cac26f1081 0x2c340e582ed0d06 0x1b5c1918ab114be 0x271435586ed0e76) (w 0x65441d836f028e 0x20dc4b082c30236 0x202401185ef0ff6 0x1f4414586110c1e))) (q (q (w 0x10b43c4875d155a 0x7dc2d080a102d6 0x131402341478a6e 0x7de1fa807483d7) (w 0x1ed20f5c4c303d5 0x15bc10641ff801e 0x6cc15942058426 0x6ce1098339040a)) (q (w 0x622051c0a303d5 0x181c16641898082 0xdbc18c8972840b 0x83c1bf84ac841b) (w 0xa562ca86b08453 0xa96414800f1081 0x2022153c37f0f45 0x1fec41b87b5151e)))) (q (q (q (w 0x11cc1508b408553 0xac614e861c855f 0xae622f8a9f0bde 0x170216ac45f01f9) (w 0x8242378245008a 0x14dc14e87830c22 0x77e23781de85af 0x191a16ec0771639)) (q (w 0x110422289f506ca 0x214a171c423116e 0xb96214846706fe 0x1fe407581870ad5) (w 0x132c1bf8b670322 0x119c14f85ef0a02 0x40c27c89fe81d7 0x40e14c84671756))) (q (q (w 0xcf20c3c00f1055 0x61c422419185ea 0x53c12a8ac0830f 0xbfe12a8a9c85ef) (w 0x27a204bc09701c1 0x255c070c4210206 0x164402b4103804a 0x20da02bc4fb008e)) (q (w 0x165c0f5417982f2 0x78a180c6050c02 0xc040f1c309060e 0x183435d81ea8603) (w 0x11402080748617 0xc362c789d88083 0x4020fcc20f03f1 0x108c0f441018426))))) (q (q (q (q (w 0x8962be822483d3 0x82a0bdc17b0fdd 0x173c0fd420b8026 0xc3e249817683f7) (w 0x1742008c01102a1 0xe142184151884a 0x142409b80028623 0x1a624e80688627)) (q (w 0xa0e17d82830675 0xa0c47c80ff05b5 0x82430582fb125a 0xa0e45a82a481ff) (w 0x45650f81151295 0x1fba16dc3c317d1 0x11cc2f741d383a6 0xc9e3018aac8633))) (q (q (w 0x272198c46f1509 0x83c12388a30212 0x11ac5a5409d8502 0x14bc4fd8a848213) (w 0x13941de803e848f 0x41406a403f89c6 0xbbc493885f020b 0xb32199c84904f6)) (q (w 0x1b9a166c60b0b0a 0x81c4d3807315c6 0x1ce308820f05b2 0x102a103c355146d) (w 0x11a16cc965064a 0x2a0c33b41d983b2 0x82420c8764864b 0x306c33b43378c2a)))) (q (q (q (w 0x524040864e867f 0x208c41d8aef11e6 0x2d441fa804e8683 0x184414381890b3e) (w 0x14c449241898a52 0x74c18082a48693 0x78e0f186008603 0x20ba1a5c5771451)) (q (w 0x20ba1a6c301096a 0x180c417434f8602 0x77610781dc86bf 0x30f42b384a7036d) (w 0xdd650d80c086c7 0x16b40d581cd14a9 0x17c43c41ab8b4a 0xdfc1b3899486f3))) (q (q (w 0x13fc5298229076a 0x11cc06482dc8453 0xa4c4fb40c98532 0x208c45987d885bb) (w 0xa36146831886cf 0x2a9c052805f133d 0x24343608547015a 0x9cc00b811b0806)) (q (w 0x183c5b5437b8e3e 0xe065ea82b286ff 0x14a1cac375105d 0x1ed409d855b05be) (w 0x184c16fc7fb108a 0xdfe1bf87d916d2 0x1f340e982110729 0xdfe1bf82a509fe)))))))) (q (q (q (q (q (q (q (w 0x1fbc417821306e9 0xdfe15284ff06fe 0x99c422855b167d 0x20721cac7b50ff6) (w 0xdfc417804d06c2 0x164c49e883a86ff 0x22840d086670ae6 0x141c25d86f5008e)) (q (w 0x20741a683551046 0x1fbc41780c1096e 0x24fa060c2a51012 0x68433385730b26) (w 0x3021cbc3551012 0x1f62060c37f0ab6 0x1e7a1ccc8230056 0x1f644048a7f0056))) (q (q (w 0xe76489850a8737 0xe741aa881d105d 0x208c1b7813b002e 0xe7642281091076) (w 0x1fec381891500a5 0x24bc3ec839b13b6 0x208c1b7839d0f3e 0x183c3e6813b069a)) (q (w 0x211407781091076 0xdfc40487b50182 0x1e7c1a683988737 0x20ec1cd89170206) (w 0x183c077810908d6 0xdfc40480c1108a 0x60442040c18f6a 0xd1406241098fde)))) (q (q (q (w 0x1162084c10908be 0x26e210845f0136 0x9cc055437f8212 0x28743f742738236) (w 0x239c152854109fe 0x108422f8287115e 0x20dc49c8844850f 0x21045358c088737)) (q (w 0x123c4178b9f068e 0x9cc33186ed09ca 0x20414387fb0236 0x10841bf810908b2) (w 0x5c060883708be 0x3bc3da88090f3e 0x13411482a48213 0x9ce21680ee8453))) (q (q (w 0x276c16183870091 0x19f438187fb05ee 0x61c09d82ff02b6 0x119c404883b14a2) (w 0x1ed43ec82550842 0x9cc40c80e10f9a 0x12a143c0250212 0xc543ec82df0a52)) (q (w 0x9cc40c80e10f9a 0x12e14380250212 0x1fec0ad80eb105d 0x95421082870096) (w 0x3843e687b50fb2 0x9408482731032 0x2c3c30885408097 0xa3404b89f90e66))))) (q (q (q (q (w 0x10840258a8905ca 0x42423382731032 0x25c2012c0250182 0xa943f7804b8426) (w 0x386026882e812f 0x22da04bc09701dd 0x1102075c1b71776 0x42621184ff0402)) (q (w 0x16442c98b25008d 0x22dc0138721033e 0xed40758109094e 0x1fbc58c84ff105e) (w 0x3bc0818473004a 0x3ae15280c1012e 0x11cc14f86110bd9 0x20ec0a789288213))) (q (q (w 0x108c1aa844102f6 0x1a3c449882f0092 0x4243fd82c300a6 0x40c3e680eb0276) (w 0x25c3ec80ef08e6 0x20ea04bc0250f6a 0x3ae50088af0732 0x1ed43fd837b0551)) (q (w 0x1422081c809106e 0x4262ad813b0dfa 0xe4c1c883550d8d 0x100c41781090d82) (w 0x42600b8837108a 0xda41b781971075 0x5ee10987ee82b7 0x5d433d886706ce)))) (q (q (q (w 0x14a42e8822b0292 0x202400b802509fe 0x4ec04b879f04da 0x29ac3f741758f6a) (w 0x5d441d8399032f 0x9406081090846 0x20243da80970f3e 0x85c20b82a5105e)) (q (w 0x108c1414109812e 0x20ec1cc882f02eb 0x1ed404b879f1012 0x9408487cd01de) (w 0x156c538810284ab 0x3bc12a80e9108a 0x4243e680970f3e 0xeac1eb41038182))) (q (q (w 0x1cc0ee8035087a 0xbe419a858105b2 0x3ac1a082a5132e 0x21141fb83550c22) (w 0x5c3b58391071e 0x384079882306de 0xe6410788370526 0x40c3cf814b1076)) (q (w 0x20240608025012e 0x5e08487cd0f6a 0x228449481490139 0x20ec1cc80170d72) (w 0x1e7c08487cd0296 0x1ed44048025012e 0x20bc0ba804c802f 0x22c130896a804b)))))) (q (q (q (q (q (w 0x943ec8823029e 0x1ce3da883b0f3e 0x1cc3f78c1101dd 0x53c01287d880e7) (w 0x39a012c83b0f6a 0x5b204bc5150ae6 0x25c38189111862 0x17bc41d882f0452)) (q (w 0x118c4ac82a50526 0x96012801700e6 0x30414081df01dd 0x452039c025002e) (w 0x1c5435381390aee 0x156c59981290e02 0x22c12d814f03e2 0x1342378ba8812f))) (q (q (w 0x66c093409d8a6a 0x39e15982b505c6 0x151c0ed867f09d5 0xb9c121869d121a) (w 0x1054207866b01ce 0x25c422809d07ee 0x13423784230fde 0x1e7c08d808b105e)) (q (w 0x20dc3a7875d0042 0x20ec0a780170182 0x1ed403987d904b6 0x9641180250ff6) (w 0x7a403b89411611 0x944178299009a 0x6041524025802e 0x1fba012c7ef004a)))) (q (q (q (w 0xfba012c0250422 0xdd43f74073841e 0x20bc297807309fe 0x9601282a5002e) (w 0x30412383770959 0xa9427f80170a5e 0x5c0e9812108de 0x1cc1bb8aa280e7)) (q (w 0x1ce15280170a5e 0x20bc0e98a6b14a1 0x24c152884500e6 0x5c01280ef08de) (w 0x941ca87cc8127 0xda41d140978126 0x224c17b89db002a 0x12434783550d02))) (q (q (w 0x1ed409d87d900a6 0x11a00ac2c31076 0x103c07681010606 0x84c05783a7157e) (w 0x1241aa88ba8093 0xb0c23782670276 0x14d414687cd0ff6 0xa3401082a50fde)) (q (w 0x1fec04b8535002a 0x1cc077846f0126 0x5c3da80250f9a 0x1e7c08d839a802b) (w 0x20dc3e68211005a 0x208a00bc1310ff6 0x16c3cf846108a2 0x18f4225862115ce))))) (q (q (q (q (w 0x4dc247849900be 0x9ac1618b790496 0x156c3c4874f0eba 0xd5c503801703de) (w 0x1fbc5de83551016 0x1fec2ad89ad0552 0x1c9448a88e90706 0x1c8c4a1872b1186)) (q (w 0x21142ea872d0a8e 0x211a00bc847106e 0x159453640218c46 0x30843cf82770236) (w 0xd5440487890e9e 0x9624b84990926 0x943e6867514d9 0x5e42498499092e))) (q (q (w 0x244441b87890e9e 0x175439786330e4a 0x273c3cf40258ff6 0x10ca024c3551842) (w 0x844024881917f6 0x17e409887cd057a 0x84012895516f2 0x22fc47487ef105e)) (q (w 0x211c41b85d50e4a 0x5c40487270ff6 0x19b403a4017908a 0x1e243a78a6c8043) (w 0x141c1518383085a 0x962ad8955027a 0x12616584990bf1 0x1244888025108d)))) (q (q (q (w 0x21142ad88e90f9a 0x1cb42a38725106e 0xd542794025947a 0x5ba039c55b0a0e) (w 0x1ed43ec83670116 0x944147827b00be 0xb3c1088653046a 0x24e09888230fde)) (q (w 0x141c1aa8c210f3e 0x1cc2ad882f140e 0x219c4888847004a 0x20bc396890d0e46) (w 0x211400b8a3d0e4a 0x2bfc247891a804b 0x108c488850706aa 0x202441b8725105e))) (q (q (w 0x156c51e8847004a 0x45c0044073908a 0x5c448780ad0106 0x9ec02f87b50fb2) (w 0x194c11a8251051e 0x1e243ae82cf0422 0x22ac3cf87ef0262 0x281c28389a106aa)) (q (w 0x244403988450ab6 0x26b4392872d121a 0x211c0128809106e 0x5c51e872b1186) (w 0x6aa004c8450ab6 0x12450381cf1342 0x202420180090f9a 0x20dc3c4874f004a))))))) (q (q (q (q (q (q (w 0x24442ad8847062a 0x1cac461872511d2 0x264228017147a 0x6bc219814d0b79) (w 0x5e4187895505b6 0x244445f80091032 0x1d3c2ad8a3d0e4a 0x211c42288370f12)) (q (w 0x2b32004c017062a 0x2b1c5884017841e 0x1ce068888e804b 0x17ac30e8c370fdd) (w 0xa9414584a70942 0x20e0d3800f002a 0x13404bc9710549 0x3c00a80830a62))) (q (q (w 0x1f32041c00f02f6 0x1e7c01181470176 0x13445b828d0fa2 0xa2c0418537032a) (w 0x2102026c00f002a 0x3c45b87ef0ee2 0x1fc43f74083834e 0x1b8c01181990382)) (q (w 0x14c445b829d0406 0x3c00a82a5034e 0x20242018b14813b 0x46c4db83310f9a) (w 0x14c404e87fb0c3a 0x128441b8015091e 0x20c42281a70ab6 0x2a04ec00f0f3e)))) (q (q (q (w 0xbac50a86991186 0x1cf403383fd0802 0x63c58a81ad0e76 0x1fbc10a87cd16f2) (w 0x6a400a875d0116 0x19e08d825d0ab6 0x5f41a282970189 0x19c4b088230136)) (q (w 0x10b43ec80150ff6 0x19e422879f106e 0x138c3768705016d 0x202404d8403068a) (w 0x20ec41b82a5118a 0x274033829d108a 0x20c0d388b70942 0x54091848f009a))) (q (q (w 0xdbc548408b801e 0x20242378a60815f 0xa740458823015e 0x48c04e883b00ce) (w 0x22dc00a804d091e 0x21140d384a1106e 0x332033c00f0106 0x14ec00f80b3008a)) (q (w 0x7c4ee8808803f 0x20dc4228015091e 0x2de43fd82030ff6 0x13424786ed0e76) (w 0x11cc2ad84a1116e 0x19c15780890f9a 0x20c4228015034e 0x2dc45b401f801e))))) (q (q (q (q (w 0x285428383550e0a 0xabc41d855b003e 0xa940d38067108a 0x7e00780150106) (w 0x1bc2022c355016d 0x1c9445f8877004a 0x11bc44140258baa 0x14dc14e820908e6)) (q (w 0x1654027404d8f06 0x7aa027c6010b3e 0x2e82033c60105fa 0x1adc3068067098a) (w 0x79c12240838c1a 0x20bc00f8b348113 0x2114201838d06aa 0xcea045c05f106e))) (q (q (w 0x184410482d70112 0x88c10f82bd0116 0x11fc0b086890d72 0x5414e838306de) (w 0x113441d879f04ae 0x10b423789611012 0x2cd2044c7d901c2 0x20bc00f842315ee)) (q (w 0xa94201838d06aa 0x85c00a804d108a 0x292026c36f106e 0x21bc0fa83ff0162) (w 0xbac01c88590d0e 0x874071832305d2 0x76c3fe89891562 0x4c402687fb0236)))) (q (q (q (w 0x5ac3a7875d0f12 0x95c41b8217002a 0xe61b787d90f3e 0xe404480530ff5) (w 0x1a9c344865f0d72 0x258440481610dd2 0x10b422f846f012a 0xe641d879f0fb2)) (q (w 0x1fbc1b184d91201 0x3bc417845f054a 0x83c37d8840809b 0xe6a026c82f009a) (w 0x23ac3ec80b50dda 0x2584417804d054a 0x20ec2378809085a 0x11cc3cf87fb0236))) (q (q (w 0x20ba026c83701de 0xe4044c2a5032e 0x3bc239804d0f9a 0x230c0d588fc8073) (w 0x1b7424b84991222 0x156c5808a910db2 0x211420180890fb2 0x540b5874f0f12)) (q (w 0xdbc239879f106e 0x258423788091076 0xe418a80ef085a 0xb5c0f28244809b) (w 0x13430882090346 0x8c00a8039053a 0x8e077846f08e6 0xed40fd40398296)))))) (q (q (q (q (q (w 0x108c2e88201166a 0xa9427f882f003e 0x3bc239802308be 0x56c0a48a56809b) (w 0x51c3ec82a50456 0x14c401c87cd009a 0x25843cf88090046 0x3bc216847308de)) (q (w 0x3f457b4023802a 0x5401180a1003e 0x7c0118423088a 0xe40bf879e8073) (w 0x20bc01180150f06 0x189201cc0ef1082 0x11040ac8c310ae6 0x20242ad882f003e))) (q (q (w 0x5415c84210a76 0xa944228023106e 0x2022026c0ef0072 0x1bf4360873506c2) (w 0x108c22083550a0e 0x3bc0118837003e 0x156c41d804d1046 0x7e4178039108a)) (q (w 0x14c45a082b10bd1 0x540118039003e 0xe5c2ac81b6803f 0x19b425a80471046) (w 0xa941a384b71812 0x207421184a108d6 0x262c00a4023803e 0xd3a01cc01f08d6)))) (q (q (q (w 0x8e077801f0046 0x7c23a89030f99 0x3e2026c0150046 0x207402f835503c2) (w 0x85c23a882f0982 0x1343e887d904a6 0x156c00f81670ff6 0x540118039108a)) (q (w 0xcdc422401581de 0x1e7a00fc5590ab6 0x1f645b78265183e 0x5442382510b3a) (w 0x141c1aa8b2e8047 0x8c2eb87251222 0x12ec00f84b7008e 0x20bc3f78015108e))) (q (q (w 0x2dc45b8020803f 0xed429e889306e6 0x2dcc395836102da 0x86211801506c6) (w 0x25fc4888a5b0a11 0x171c3928559065a 0x11c20785d50b86 0x8417982f10372)) (q (w 0x30ec00e8c371076 0x7c00485390412 0x21043f78015108e 0xcd4004401d905e) (w 0x141c1aa8b2f08fa 0x9e42eb87251222 0x73c3e68c110f3e 0x54423801d0f6a))))) (q (q (q (q (w 0x2104417819d0ab2 0x128422d401d8fde 0x1e41aa83350012 0x243411a85070126) (w 0x1cb4098891110ce 0x177c4aa87250e46 0xb3c108879f04f2 0x108c0e787cd1822)) (q (w 0x21043f7819d0ab2 0x7e00a8847105e 0x2b2010c28f0ca5 0x87442c80a901ee) (w 0x6ac2fc83fb0716 0x29044f586e510de 0x8c110403984e2 0x112c19c805f057a))) (q (q (w 0x1284236829b024a 0x612026c1fd05e2 0x21142518335019e 0x1f34026879f0072) (w 0x268409883550042 0x230c48685090a0e 0x1cb448888e9122a 0x1d743c487250e56)) (q (w 0x156421683150e9e 0x202400a8847033a 0x137c00f87b5003a 0x11c17881a1038e) (w 0x20bc25d8841096e 0x8c2eb401d8fde 0x12ec25b8047003a 0x54423882f0fde)))) (q (q (q (w 0x2200ec01f0f6a 0x108c0ce801d1606 0x20bc42087ef002a 0x2cc409b8024803b) (w 0x1bc4187835b035e 0x156419a80d712aa 0x211c3a7875d0f12 0x17d45be401f802a)) (q (w 0x1c9448885890a12 0xcac11840238baa 0x1cc02181b9081e 0x1f34108877d187a) (w 0x1d743c4880b0046 0xbc18a8009003e 0xc461b87d905a6 0x1bc442087ef105e))) (q (q (w 0x1c9445f843300be 0x5442388370baa 0x8e00e81791032 0x242012c3b1085d) (w 0x6dc41d84b30436 0x244178025044a 0x1cac1aa8893002a 0x7c01185d50de2)) (q (w 0x211c41b800902f2 0x21043f78315002a 0x2d8200fc01d1032 0x140c1da81b71776) (w 0x20bc2528c0c8047 0x68417882b2804b 0x17dc03640318f66 0x245428380650442))))))))) (q (q (q (q (q (q (q (q (w 0x1c944da8911117e 0x8443e68b7316de 0x1d743c480310426 0x7c2ac801d1032) (w 0x211c41788410fde 0xaac37d401d802a 0x1edc00e82d10ffe 0x1fbc00f8025066a)) (q (w 0x7c011882f1082 0x763f78841105e 0x5200fc361088d 0x84c47240238602) (w 0xb40a084aa804b 0x6b2018c42500ee 0x34325403984a6 0x1eea002c123000a))) (q (q (w 0x163c153400d8936 0x1f5436f811e8087 0x1f52026c81b021e 0x1e6c02687f304ba) (w 0x14840a48043001e 0x13fc1a4851f06d2 0x136298858f11e2 0x1bb4036c9dd1001)) (q (w 0x113c43986db1006 0x163c28f8369001e 0x206c007880d09fe 0xc04361800f0e3a) (w 0x9340c38043055e 0x10e02685310542 0x206a026c513104d 0x24cc33b4073889e)))) (q (q (q (w 0x1d6203cc2cf0422 0x1eb2044c75d001e 0x22e00981ff0026 0x13141a181d90679) (w 0x1dc00f40918c1a 0x131404f401f8b9e 0x89c0484093897e 0x24c03380c307ea)) (q (w 0x1f52033c1250522 0x1f640458263001e 0x299a045c08b04c6 0x15544144091803e) (w 0x112c2e58027078e 0x2444b28365088e 0x1dc608801f0466 0x7e007829108e2))) (q (q (w 0x18340e982cf0321 0x8da048c291024a 0xb3c10882f50e0e 0x234402f809383a6) (w 0x244007871d101a 0x7400f80130522 0x13fc02b401f8116 0x13fc41440578a66)) (q (w 0x236c0e9408b801e 0xebc2b8802f01aa 0x1fe441483cd0aa2 0x134c2cd82890116) (w 0xbe1be800f0cee 0x18f2045c10703ed 0x48c43740918246 0x2760918640812b))))) (q (q (q (q (w 0x190a04fc1230c89 0x48c31440a98246 0x22417640b18112 0x48c31a40b38246) (w 0x48c42c40b78112 0x22400140bb8112 0x14604480508007 0x306044812310b5)) (q (w 0x115a061c1230dc9 0xb02066c0890246 0x1622068c1230112 0x2a06bc0890246) (w 0x2cc2005c1230112 0x22403240e18246 0x2244ba40658246 0x2240918b6281c7))) (q (q (w 0x3ae0918a5481cf 0x1ea008c1230021 0x19c203dc0890246 0x22415640ed8246) (w 0x22418940f38246 0x224091834a81f3 0x224091803e81fb 0x22609181aa807f)) (q (w 0x40641389731001 0x248a081c5770239 0x512083c3050d36 0x108456740338066) (w 0x4560a7820c8213 0x5208ec21102a1 0x47e44282e714ea 0x21c204dc3450135)))) (q (q (q (w 0x6840a680470986 0x20bc50282b70f82 0x5da090c8290fc6 0x4860908123857a) (w 0x96402382071119 0x1f043ea85cd0342 0x281449182b5056e 0x2034212882f0246)) (q (w 0x1f8c41481870242 0x48e0c989728243 0x1adc18082fb009d 0x42c35e404f83aa) (w 0x42e1828abd0b16 0x206a093ca211019 0xa744fb4115822a 0x156c5bc80150fe6))) (q (q (w 0xc9c3ea41299056 0x1fcc16180150076 0x1a4c39d81290eae 0x10cc01dc6d50d9e) (w 0x20aa094c53b00d6 0x1b444458757138e 0x1ac0948801086e 0x14dc482882a8273)) (q (w 0x1b3c39d803b0586 0x200421b81390fe6 0x20aa01dc06b0252 0x694417406b8286) (w 0xec3e081431056 0x5402182a48253 0x1b6c31788f28273 0x1f5437681d3060a)))))) (q (q (q (q (q (w 0x27dc3f987f51392 0x118c412881b002a 0x200429d890308ea 0xec3e082970252) (w 0x2ee457c88008077 0x209401d879b0ab6 0xd7c41541298046 0x52094c129027b)) (q (w 0x10c08041418c06 0x10c436589431052 0x1e5c40083591036 0x5401d879b0252) (w 0x119c3ca806a8287 0x4a43cb88010286 0x20aa01dc03b0f36 0x11ac412806b815e))) (q (q (w 0x17b4519881b104e 0x200414b88e300aa 0x15601d880d0172 0x2e440080af1049) (w 0x20a2057c03b101a 0xc5430e80438086 0x2bc41380550253 0x181c00a40af9056)) (q (w 0x15405781438fe6 0x1541af80231036 0x4c415e818a815f 0x23a447e89050fc6) (w 0x51637686eb142a 0xf4425780f1046d 0x22ac03b88cb031a 0x514052879b0192)))) (q (q (q (w 0x209400a86070fe6 0x10841a688e71056 0x200402a80af05aa 0xec40682970172) (w 0x2e7c39984ae80ab 0x3f2057c42108be 0x24f40898119012a 0x298205cc23b1342)) (q (w 0x3262e988011442 0xcc1ea83c70a85 0x15cc40d8b9f015e 0x1d2c4d780b91052) (w 0x5418088250ab6 0x60c05d40339056 0x2b9c36b800305d6 0x1f44128879b0faa))) (q (q (w 0x200451080c9133a 0x40c09b83550066 0x18cc33a88fd0a0e 0x285422a87051186) (w 0x1cec39e874111d2 0x20943f982c316f2 0x1d2c00a83010c0e 0x1f0401d880d0ba6)) (q (w 0xe415855b00aa 0x137c0018129104d 0x8c41240038286 0xc62001c0030047) (w 0x50400140338542 0x11ac4e588248007 0x17a43f987d51036 0x14dc3ab8aad153e))))) (q (q (q (q (w 0x2034001850d0f36 0x2c5c41440af8076 0x2d431f882705ce 0x29400a86ed0d32) (w 0xa2c41287f30faa 0x17ac40d846b053a 0x1543e08a9f0bd2 0x2bc415850d0f36)) (q (w 0x203400186951002 0xa2c04d40a58076 0x143422f88e3018a 0x2d4035881a816b) (w 0x14c441380af00aa 0xc34a8801014a 0xe011803b101a 0x1a4c3f982691781))) (q (q (w 0x141c00a86ff0c0e 0xd5402f813d0ab6 0xc2478b9f144e 0x2ac32680048077) (w 0x285433186db0cea 0x1442ba89f280ab 0x1c6419181ef01ce 0xba417580550d56)) (q (w 0x1d2c3ea810f0072 0x9a408d881b0142 0x52410640558586 0xa2c06481d3007a) (w 0x1fcc24b849900aa 0xd7c41580150c0e 0x8c01d881b0006 0xec09c88268077)))) (q (q (q (w 0x10e021882e8077 0x6943f981bb1055 0x1f54011882f0c0e 0xa5c0648043104e) (w 0x2e7a021c03b0f82 0x10c40d80558136 0x10e0508003091e 0x1f04021820f012d)) (q (w 0x14055403b8076 0xba417585651562 0x1bd437486a70cbe 0x43c08d81610072) (w 0x1fcc24b84991036 0xc29b8757153e 0x1a5440080230142 0x209c3ea82570076))) (q (q (w 0x1ba427440398272 0x46c20187d502c2 0x45c28280888087 0x1ae12b8b6d0446) (w 0xd54035805f0259 0x197c35c83c30e6a 0x10c37a87150d12 0x100c02a881b02c2)) (q (w 0x1d2c3ea80391056 0x284001848f02d6 0x200409c88270046 0xe63e0803b0d2a) (w 0x261a021c30503a5 0x5402189f10ab6 0x2ab4471882b1036 0x200401180390516))))))) (q (q (q (q (q (q (w 0x4e4413803b0d2a 0x10e4c3882a8073 0x48a02ac2f503a5 0x27c402a87f30236) (w 0x100c00a855b0086 0x28cc471882b1036 0x4e44138039052e 0x8c01d86951002)) (q (w 0x2e7c4b9881a8073 0x285436d850706aa 0x2da01dc55b0dda 0xe4408980190c76) (w 0x100c1b784e9128a 0x10e0ac8b9e8033 0xec02180191035 0x15cc15285770aea))) (q (q (w 0xabc413848f02d6 0x181c3f982a10192 0x14dc415850d0006 0x6601c879b0066) (w 0x206c38c86f9173d 0x156c00c8987135e 0xa840648003091e 0x14dc41582af104e)) (q (w 0x5401c879b0066 0xc0407740198046 0xe00c80030e3a 0x206c08a87f5024d) (w 0x1e6c3ea81d3067e 0x174c4a389ed0bd2 0xc0441280030f5a 0x3a4413882f0c06)))) (q (q (q (w 0x42c08a87d48033 0xc3d68a2f0cee 0x3a4413882f0c06 0x74c00c85351002) (w 0x20bc19280198fe6 0x62401587d48047 0x1eb405080231036 0x3a441383010006)) (q (w 0x6416e85351002 0x274c40d4023905e 0xa44f4880d0e3a 0x14d440080230f36) (w 0x3a4413801905ba 0x6641786030602 0x20bc414849103a5 0x209c433811e8047))) (q (q (w 0x6f402985290d12 0x5cc18283e70faa 0x15fc30081d3145e 0x99c09d882f0c06) (w 0x643e080230fe6 0x6615280030f5a 0x236c03c808b0409 0xa614986070602)) (q (w 0xa64119805f03ad 0x14243e081310422 0xc3d68a151362 0x74c00c882b0ab6) (w 0xae41783010e3a 0x30bc07180630fa9 0xa64095822f104e 0x17e43e082bd0422))))) (q (q (q (q (w 0x1eb43a5873b16f2 0x20bc18088250006 0x1fcc00c882b0ab6 0x1b3c015403383a6) (w 0x20bc180871d0066 0xd641dd87168057 0x200201cc55b135a 0x203438e80390056)) (q (w 0x7c44178301104a 0x20ac00187ad0fe6 0xa64426402b8032 0x14243e081310422) (w 0xc3d68a151362 0x74c00c882b0ab6 0x275c3e040398056 0xc8c12d82670faa))) (q (q (w 0x13842fb802b054a 0x7c44d688010066 0xe438c8a1f104a 0x20ac2ad882f0602) (w 0xc3d687f30032 0xa92015c0390d56 0x26c43e081d30b8a 0xc3d6855b0d56)) (q (w 0x10ca019c0191056 0x203438e85f917fa 0x1f0409882110066 0x1b3c4d888e90a12) (w 0x1eb435586a9142a 0x156c41783010006 0xce0e980191056 0xacc617807d0469)))) (q (q (q (w 0xaf41738211056a 0x1e6433c8ad70f82 0x74c015879b0066 0xc3d687f303e2) (w 0x64180882b104a 0x1f52015c82f054a 0x163c413804f019a 0x20ac00187ad040a)) (q (w 0x20bc01586070032 0x74a001c1d3054a 0xac00187c10052 0x78c4174003905e) (w 0x20bc1bc80928033 0x203438e85d50e4a 0x26d2014c003105a 0x2f2015c13b0ab6))) (q (q (w 0x2f4c3b740338522 0x39408240398a2a 0x10e05886c88077 0x8fa027c0990ced) (w 0x165c33b405580b6 0x27402d8ac880d7 0x219c15f86cd0dae 0x88439786330e46)) (q (w 0x16e12f8725122a 0xbbc19e86150365 0x1e6092827f059e 0x20bc54984bf1035) (w 0x36a03ec71d07be 0x15fc00c408b858e 0x6641788290c12 0x219c17580d9063d)))))) (q (q (q (q (q (w 0x24e39786330e46 0x2ec2d283db0099 0x101204bc51101fa 0x16b405986c5138e) (w 0x2545e981ef0aea 0x1d2c55b8093012e 0x2444406849d0936 0x1cac46181031126)) (q (w 0xc41685d70e4a 0xc0e240998ab6 0x9f42ce81ea8137 0x1fcc00f8a30814b) (w 0x99412f87c10f36 0x2444001882d04b2 0x3407040ab8472 0x85c00f879b00d2))) (q (q (w 0x200445f82390e96 0x20b42eb872513a2 0x1a63f981af0006 0x1f0410e85f711a1) (w 0x1a6001882d00d2 0x17c057c5f70865 0xaf4098827f046e 0x20b42ea8725117e)) (q (w 0x1bc05740b18006 0x2a432d80ed0002 0x15ea037c00d035e 0x27341ee81d1029e) (w 0x6c03789bd143e 0x24404a865d0c72 0x7c05587f3058e 0x200400680b10faa)))) (q (q (q (w 0x22fc4e888c30d02 0x156c2ea87250e56 0x6bc001882d0e96 0x20ba006c0a1042e) (w 0x1f8a00dc8290616 0xf0407540198032 0x3dc273406f8b4e 0x3d409080cb00ba)) (q (w 0x1a141e180b301f2 0x7cc07585a30d06 0x17648881cf0b42 0xee4042c0850139) (w 0x1bc02e85ad135a 0x224c0e485470306 0x1cac396872f1186 0x86410e85d70e4a))) (q (q (w 0x73c16482cb0e96 0xc4168825029a 0x20bc3f987e305ea 0x176001882d12aa) (w 0xaf400680331019 0x374070406f8262 0x203438e835b0866 0x134c08740a18e96)) (q (w 0x8d43d68b8f142e 0x994108802111b6 0x20b43f980170faa 0x1f8c00bc79b0006) (w 0x22fc433806f0142 0x1c943918131035e 0x1743e085d5140e 0xc41682bd0fe6))))) (q (q (q (q (w 0xf0c2754021905e 0x1f52002c051000a 0x3d40438b8f1246 0x46c05680a7000a) (w 0x94402f80770f36 0x8443a5822f046a 0x1e6c08880ba800b 0x1c741ad800d012a)) (q (w 0x151c0c18005101a 0x230c44981c9121a 0x1c94395872d1222 0x20b415e874b0baa) (w 0xb1c41788250006 0xb0c3e087e3058a 0x20b44aa81310042 0xc447d40058006))) (q (q (w 0xc5415e800d101a 0x4c400187e30422 0x7c40978156801b 0xbac3398321047a) (w 0x15ec079871301b2 0x244412f855b165a 0x219c39588c30e4a 0x177439786330e46)) (q (w 0x176097823c8043 0x8600180211059 0x156c4de8a1f07ba 0x20b42ee872b1186) (w 0x7ac30f406f8006 0x21d458b81a1014f 0x55c11e82e70153 0x84409f866f0ca2)))) (q (q (q (w 0x2c5a055c4ff042e 0x16c26f82e70c3e 0x19406f83c30186 0x1f04161824b16f2) (w 0x168428485070156 0x24443f1825f062a 0x1c8c433872511d2 0xdc2b9806f104e)) (q (w 0x7bc3a5882f1052 0x156c01083dd0b5a 0x20b42ee872b1186 0x171403e40378006) (w 0xc5c09b89050f82 0x16b401b805d0a12 0x156c01083dd1052 0x23a448887e304be))) (q (q (w 0x219c39588c30e4a 0xc41685dd0e46 0x13fc2c780a88043 0x20bc3e088290422) (w 0x17428482e7026e 0x1c94488825f062a 0x20b42ee872310ce 0x163c05540378006)) (q (w 0xc542848829105e 0x219c392891104be 0x7b45e9806f0e46 0x230c01085a7006e) (w 0x1f8c41385dd0e56 0x1684001882d0ab6 0x37c02880c2806f 0x92c5bc809300ca)))))))) (q (q (q (q (q (w 0xdc1dc87c10586 0x27cc0f685090a0e 0x156c0108bd30b4e 0x23a4488874b04be) (w 0x177439588c30e4a 0x2a010c003105a 0x97c33a824b01be 0x1c8c43387251222)) (q (w 0x230c2ad88930306 0x127a005c5dd0e56 0x10b4191808b09c2 0x2c01c80990b46) (w 0x24c04b86570cd2 0x224c461825f0bee 0x1cac0e4872f0c66 0x8428383b90a12))) (q (q (w 0x20b42ee87251222 0x2ea01bc55b0006 0x3b404a888505d6 0x24145868b79058e) (w 0x97c3a583b9006e 0x724391886711d2 0x230c44981830a0e 0x244401085090e56)) (q (w 0x20b42ad85dd0e4a 0xb1c07640378006 0xe62ad890516f2 0x24c04b800b00c1) (w 0x23a412f80390bee 0x1cac0e488931186 0x177439289110a12 0x21c059400b8ab6)))) (q (q (q (w 0x3411f866f0f36 0x1418b87c1027e 0x2c1e1890516f2 0xdc50f85ad03de) (w 0x23a412f82390e96 0x141c0e4872310ce 0x1cac46188930306 0x1c9448880210a12)) (q (w 0xc416855b0bba 0x1745fa87d48017 0x1c94391891110ce 0x20b418d83170bae) (w 0x4c415e855b0006 0x26a006c1330f5a 0x342d68719120e 0xc6c063400d8ab6))) (q (q (w 0x3428489b51222 0x362ad8003105a 0x20b400689531209 0x4dc4da400d8006) (w 0x1e6a01bc55b04d6 0x1cac21286ad1802 0x125c445880d104a 0x3424783c30936)) (q (w 0xc41680370f82 0xc4a7882c801b 0x167405386008073 0x43a02ec27d060a) (w 0x12640168825097e 0x3ec18b80110132 0x1f5412f8241047a 0x219c3f1821100ba))))) (q (w 0x16843a5809b0e46 0x224c0c1882f062a 0xdc3e080010262 0x222c2848135025e) (w 0x287c3d685ad001a 0xe446185a50ae6 0x62ad8003105a 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,65890626597079842659246115),(1,2040026),(2,67707889187801509581594685),(3,58488303684600083188104291203078782997),(4,139654621692128),(5,981846845536264226),(7,2089179),(9,905329640121639065),(10,2081017),(11,421992508546422051767246465895888117882944),(12,16175079642),(13,123709689438391),(14,2080961),(15,7416460412427028340857),(16,981846848019374135),(17,16175022273),(18,869297544769233062),(19,15906611389),(20,67707889633704607372189864),(21,544997681077329961),(22,7859128224800700661913),(23,9408879927316784357557),(24,8301994199407677218969),(25,7859182273494592553113),(26,13691617436),(28,3473626),(29,119859452272791),(30,1148520721666203814),(31,7139678080733797880010188656050180),(32,15034138799),(33,185272944148510),(34,13208927223096604942405),(35,13825851550),(36,1711427238538682397),(37,129206911983799),(38,1612415125066465350),(39,140203236450487),(40,279803768318201326599764410372),(41,1387144423049437220),(42,11437260579666835709971),(43,1058472919515340958),(44,9408924974310187720897),(45,4203855182707205555881144170591536161208107012),(49,1148521271623344298),(51,5192928275964910388528224274899097),(52,539776012419064669575842291749),(53,140203773485271),(54,12987489722569037979740),(56,10182981046451145187346),(57,188031119835206),(58,123159665295518),(60,68009198638809090744451225),(61,846777283811929547590445793284),(63,855784546662342809),(65,140203504967873),(66,25390246441303525795528708),(68,61146779985810572598560814346715496452),(70,11437445232199427612719),(71,1148520721666203687),(72,1747438439814627332),(73,13909137798541888380959),(74,1769956437951479812),(76,4422090214328676005920019862454327),(77,3080410),(78,1783467236833591300),(79,1823999633479925764),(80,6896573928273446693773325870989356),(81,1153061708514468023),(82,9408852890324649287849),(89,213860246470686),(93,215509513912350),(95,1531343733495922773),(96,2877899259775260180484),(102,508963386433118249),(104,126034981221268828499386372),(105,7010587006259187359894),(107,15385021453370422239253),(126,1765473183786131486),(127,631422266081186361973753061528),(128,1540357531029274711),(131,631414104503711368321770504344),(132,990910129816936596),(142,124259109658805),(166,544997683829055541),(170,140195249258550),(174,129207448936637),(180,990910679572709462),(194,7527140881267734954138),(218,11073953905),(219,129758144463067),(233,186),(245,17114603694),(249,11215908654132681343016),(251,131406673658014),(252,968378385771700377),(259,124258908495941),(261,8265100722255575720089),(278,8892402627248079364297),(311,1085496718316200105),(324,1148550411634352303),(330,140203773485214),(337,193520556679237),(338,234),(358,1148550411634352315),(368,995401083450245292),(390,1148547663124029642),(391,544994935049986108),(392,12544200348022893781063),(404,9482495752530923241638),(409,981890834189705397),(410,132507057873052),(430,1459212463857270853),(448,7600905337914900496554),(452,103366643826847),(477,229254349103172),(481,23891517517),(486,8671010170415783207082),(496,15495760461860801429574),(515,12396716465226540220488),(584,1148550411902787771),(586,479136183784243882383644718249893215698965),(611,16108069021),(618,139653010899158),(675,3514721),(750,206716306726967),(789,60480052453446),(791,22952468567),(792,83021248782392),(793,3547457),(809,869297544769216676),(812,3252501),(819,130857655902378),(821,112162871140533),(826,195720653479981),(827,17114521774),(849,23892107377),(857,3219781),(888,66526628192324),(889,1040437629345521833),(903,8781708649257825427669),(910,123159933780061),(912,8855509141299683492042),(950,11806425149670295011373),(953,13577312605488510935119),(956,119860593279134),(985,15101288622),(997,14698602670),(1070,1396146674501820463),(1075,3383607),(1082,71939757254703061325463722),(1085,129208120131762),(1093,3481957),(1097,3481959),(1108,188023401275471),(1109,968391031027835033),(1110,8120729636),(1115,121510733455532),(1119,3416405),(1121,3481969),(1128,544986138151419924),(1130,544968544019193892),(1131,72846082535912671397879968),(1132,869299193969549462),(1140,3416445),(1146,544996034964029478),(1150,23891681316),(1154,208914793332796),(1155,3449209),(1160,3416421),(1162,3416373),(1171,869297544769233046),(1185,3383639),(1190,1058472920119468213),(1194,8121057316),(1206,7121298996998348021926),(1208,15772328114),(1209,188023401275465),(1213,1153061708312879263),(1228,131405465510046),(1233,1958079),(1238,13577312604388260913200),(1242,66527701696548),(1247,11806208975238511108128),(1248,188022327271449),(1255,544988887400325145),(1258,1612349146650828835),(1262,1585329197751697481),(1269,66524212011053),(1273,202317723713616),(1283,8121098276),(1301,886461786363329514319882158127),(1311,8892402627248079315142),(1315,7121285486749556875351),(1327,1585320401322909727),(1357,193520556679241),(1362,544968544019193897),(1369,188022326992915),(1381,1017928978064244807),(1385,1585320399510675477),(1405,855786745484386458),(1412,7859159753297432559769),(1414,208913383825453),(1419,1153061708111863998),(1426,103366643761311),(1447,11363464596172608692259),(1449,7932969249239876427929),(1456,123709890977964),(1458,1062978720179380399),(1463,1144014372990820409),(1468,1711427238203236405),(1469,1148547113099509926),(1478,11437274093764252966950),(1501,8707921672961711890605),(1502,8121098308),(1509,8523265061247782371497),(1513,1657386792661819437),(1544,959372836052836505),(1570,130857656082605)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1846902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0xc5c04a83b90b59 0xe141ae400d858e 0x2641e18001085a 0x3f4359800d120a) (w 0x219c09a823d05d6 0x14244ea851711d2 0x54c39287230a0e 0x175c44588c31126)) (q (w 0x156c01c80210016 0xc416825f0e96 0x94452387e28003 0x9643ea826b0fe6) (w 0x2e001882d1036 0x1f8a006c01b0fa9 0x1fcc128800b16a6 0x1e6c12c87d504d6))) (q (q (w 0x1f04001882d04e2 0x460da86528017 0x2c1288003105a 0x82c3cd401b8fc6) (w 0x6c3f9803784ee 0xe60058003105a 0xde00180371059 0x55400982650f35)) (q (w 0xc41680370fe6 0xde005882f0072 0x20b413b80110fe5 0x4600582510006) (w 0xe60058c110fc5 0x2c01c80ff105d 0x145c047882e8073 0x112440d82e106de)))) (q (q (q (w 0x4c445683551156 0x2c240168425037e 0x1fcc13b879b00ee 0x20a413788270072) (w 0x9442ea872b1126 0xc41680371002 0xb201bc00b041e 0x7ca016c00b0d46)) (q (w 0x156c4f989ad039a 0xedc04f86870806 0x1e6c00887e28073 0x17543928911005a) (w 0x20b410780371056 0x74a008c00b0006 0xb63f9879b1822 0x443ea825f04ca))) (q (q (w 0x46001800b105a 0xb3c17a860b0675 0x20ac10487e3105e 0xde00582510ab6) (w 0x25541dd81af0141 0x85c3f98037061e 0x1c9445f871d0016 0x44406882d0baa)) (q (w 0x206a008c8250006 0xc140fc82490c5e 0x1e6c3f1820f105e 0x4412f82770faa) (w 0x9442ea87231286 0x46001882d0016 0x9943f980130f35 0x4e001882d04be))))) (q (q (q (q (w 0x9d43f9802d0051 0x20b400887ad04f2 0x4600582510006 0x1e6c3f980790fa9) (w 0x1eb413c827504c6 0x20aa014c003105a 0x200446b8359177a 0x20ba016c125059e)) (q (w 0x2c0088029014a 0x4c01687f2806f 0x20b401b87d504be 0x2c00880290006) (w 0x99400687f28027 0x20b4009879b04ee 0x360e980110006 0x1eb423680670061))) (q (q (w 0x1f5413282630f36 0x1824001882d0146 0x1e6c10780308027 0x97c13b87ad0faa) (w 0xa6001882d04ea 0xa43f98013105d 0x2c008800d101a 0xb62ad882a8027)) (q (w 0x2034014801b0fe5 0x20ac0058011001a 0x27043cd400b8026 0x20a2006c81b0faa) (w 0x20a2008c82f0106 0x4e41781eb0b2e 0x74a00dc1eb105d 0x6e00d882f060e)))) (q (q (q (w 0x84c1c0803b0575 0x1f54000882a8053 0x21d2000c0110fe6 0x20a40d080118a06) (w 0x6c00987e30426 0x64000882f03d6 0xbec31888d88003 0x2c027881b105a)) (q (w 0x25c441440138006 0x6e3f182130033 0x273c04080d30f35 0x209400d871d08a2) (w 0x176439189431036 0x20b4000804f0016 0x1f8c18282130006 0x2a943d6401b8fe6))) (q (q (w 0x84c005824f02be 0x1f0416187e3060a 0xc41687f30036 0x176439189430c5e) (w 0x206c001882d0016 0x4ec503401b809e 0xb3441580130f82 0xc1400d8bcb0f5a)) (q (w 0xc41687e30426 0x18c0d086768027 0x1f0401587ac8037 0x94199896d04a2) (w 0x20b441582ef0426 0xccc0e940258006 0x21ec10881d28057 0x1b2018c829084a)))))) (q (q (q (q (q (w 0x1cb42a38825005e 0xc416800b0bb2 0xbe00080310e3a 0x344ee801f1001) (w 0x1c8c4a18825005e 0xac2ec872d0a8e 0x1c74001882d0016 0x3641780010062)) (q (w 0x182c02c897b0ef1 0x20ac2be882f0512 0xc3a006c829001a 0x20942ad88fd00d2) (w 0x2c001882d0002 0x20340198016803f 0x23f400f882f0262 0x24443ea8315059e))) (q (q (w 0x176439188670e4a 0xc416800b0056 0x141a006c00d104e 0x343f14005800a) (w 0x1f02006c0231056 0x10200bc00d019a 0x93c19781650036 0xbbc3008213124e)) (q (w 0xca414281068037 0x84c0208165007a 0x13440d08028803f 0x180400d801f0cee) (w 0x14440008573105e 0x20a447a87d505de 0x5c001882d0016 0x1684012401b8f5a)))) (q (q (q (w 0x5243d680170faa 0x156c02440178036 0x141a00dc001104a 0x2242018675010a) (w 0x87c2ad85f9092e 0x244418a88250e96 0x10b439588c3122a 0x23a400b816b0036)) (q (w 0x2c00085d70e4a 0x343e08003105a 0x1c944888004802f 0xc41680010bae) (w 0x1600b85f50016 0x2094002814d1019 0x20b400687c10002 0x124441440058006))) (q (q (w 0x1f8c41780051056 0x58c5bd8828800b 0x5e00288270026 0x15c39080391001) (w 0x5ac024882909fe 0x20ac00b89eb0ab6 0x23a446187e3059a 0xfc41f687250e56)) (q (w 0x1040fb80750bb2 0xc54412874b09aa 0x209c416800d0f82 0xc000800b000a) (w 0x3541e48184802f 0x6845b283cd098e 0x1f8c166882909fe 0x209c00b867705fa))))) (q (q (q (q (w 0x1ea00bc82f000a 0x26d428381370546 0x20ac4f5855b0092 0x20bc26982cd1036) (w 0x1d2c3d686f30faa 0x14413882d104a 0x23a448880170016 0x1cb42a387231286)) (q (w 0x404d87250fc6 0x5e00687c10006 0x20b41668a071055 0x4ec3f18005104e) (w 0xc00687c1002e 0x15e41f04005905e 0xfe440d85a106d6 0x2ec38886770c3e))) (q (q (w 0xba404f80950c02 0x16c04981b105ce 0x2d943ea83a900a6 0x209c009858f061a) (w 0xb0c3f1882f0e96 0x24542ac89071052 0x1fcc13585d90e4a 0x20b40008825000a)) (q (w 0x40440d400d8006 0x5e28883830cee 0x6842a983510aa1 0x125200dc8290fc6) (w 0x138c22785a1077a 0xfa00fc6010c3e 0x8e271844f07b6 0x1c8c4a1801f105d)))) (q (q (q (w 0x2454110872d0a8e 0xe0c16188d50362 0x176439288e916f2 0x20b400088250016) (w 0x7e00287f30006 0x7c012c6771035 0x2de42ac801b105e 0x2c2ec872511d2)) (q (w 0x143f98003105a 0xf645a780c0803f 0x44c42e8b8d00aa 0x26fc18e87d50ef2) (w 0x7c17383050612 0x20bc3f1874b0036 0x1cbc319872310ce 0x2de42ac89150442))) (q (q (w 0x20942ec872511d2 0x2c001882d0002 0x7e00287f30586 0x20bc414857f0059) (w 0x176439288e916f2 0x1fcc0058003105a 0x5c0064029800a 0x20bc54d8ad301ae)) (q (w 0x1cb42a387231286 0xb0c46a89150442 0x156400d801f1002 0x176439288e916f2) (w 0x20b400088250016 0xa400287f30006 0x1d2c4f58090801b 0x12640058003105a))))))) (q (q (q (q (q (q (w 0x4412800d092e 0xc4f5882c802f 0x2acc012401b8016 0x46c0598071038e) (w 0x1c8c4a1882f0226 0x176439289150442 0xb0c0058003105a 0x5c24980050fe6)) (q (w 0x126400d809d0cb2 0x4412800d092e 0x12c3ea401f8e96 0x26fc0e580b30126) (w 0x1f8c00b801f0646 0x176439786330586 0x20b400580050fe6 0x4006871d0006))) (q (q (w 0x1dcc41540179052 0x20bc41485730afe 0x20942ec872b1186 0xc416800b0002) (w 0x7e00b800d0be6 0xdb4400845d02d1 0x224c454804d1036 0x17c39189430e56)) (q (w 0x176439289150442 0xb0c0058003105a 0x1c7424780050fe6 0x209c00b8001001a) (w 0x46c084879a804b 0x9440d83dd09d2 0x1c8c4a188271152 0x88402f872d0a8e)))) (q (q (q (w 0x20942ec8725122a 0xb0c0058003105a 0x1c7424780050fe6 0x9600b8001001a) (w 0x11c0d086670891 0x2acc4e080708053 0x196401484d31036 0x4c3ea801b013a)) (q (w 0x5c1ec801f004a 0x124c24c8497084a 0x17c006848f0e3a 0x1c8c48a89430442) (w 0x1d2c16185d90e4a 0x441280050fe6 0x1f8c0058003105a 0x1f8a006c82f1052))) (q (q (w 0x13fc00687c1023a 0x25343e040179052 0x6e41487e3001a 0xda41888a3f1001) (w 0x2c5c30f84e300e6 0x13fc3f184d30612 0x22fc38e88290b1e 0x151c39189430e4a)) (q (w 0x5c40685dd0e5a 0x143f98001104a 0x20b441780130faa 0x8b405f401f8006) (w 0x84415402589fe 0x14440208047004a 0x22fc38e88290b1e 0x5c40685dd0e4a))))) (q (q (q (q (w 0x1f5400287f30002 0xc416882f0026 0x4e00d8429003e 0x1a00bc4d1105d) (w 0x206c4b982a3161a 0x4c41383d9002e 0x250c47488d10b42 0x10c439685470e46)) (q (w 0x2c2ec8725117e 0x441280050fe6 0x42003c003105a 0x20bc41481a1060e) (w 0x1f8c00687c10422 0x4400380468023 0x1f041088018800f 0x1c40687e3001a))) (q (q (w 0x4640468050800f 0x1394271876d0faa 0x219c2a3863314be 0x1cb439782e7060a) (w 0x187c2eb86010e46 0x1fcc3a580071056 0x20b40008825000a 0x20bc3f1800b0006)) (q (w 0x1c72003c013104e 0x844414800112e2 0x463f1800d0f82 0x1f54203808d0085) (w 0x113c271807f06e2 0x151c3cd83b712e6 0x19ac2d088671286 0x187c391872d139e)))) (q (q (q (w 0x206c30085d90712 0x1c07a84d30612 0x441280050fe6 0x20bc0058003105a) (w 0x1f8c00687c10422 0x1e0088013104e 0x17e45e98a2b0045 0x151c319881b057a)) (q (w 0x23a446188931286 0x1cb4397806b0712 0x175c392872b0e46 0x15cc2bf82951056) (w 0x1fcc3a58011000e 0x20b40008825000a 0x20bc414800b0006 0x1f8c00687c10422))) (q (q (w 0x211a000c013104e 0x3c00a4003802a 0x11428340058002 0x1c9439589111126) (w 0xadc5928998800f 0x140c0cf8bbb0386 0x1bc2005cc4507ea 0x68440c8047040e)) (q (w 0x268c08685570e1e 0x123424785030fde 0x3c001842b076a 0x15f4315883a801b) (w 0x2441183690ae6 0x2d843e583530a9e 0x2bec0d0815d004e 0x140c3f782bb056a)))))) (q (q (q (w 0x3c21583b5091a 0x1fea006c005001a 0x22dc40c801d01a2 0x1c943e6874f091e) (w 0x84c1088b6f0bb6 0xed424687ef001a 0x3600780030856 0x1fbc00683b50015)) (q (w 0xf4c565400b801e 0x1c44980350a26 0x10ac1da85030e56 0x20ec2b985d50ab2) (w 0x1ecc0d083cd0aae 0x121c0db83350012 0x2c1da8503019e 0x1400780030fde))) (w 0x2a50002 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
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
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2144 := (m.upC 41 1 [40, 43, 45] (by decide))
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
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2252 := (m.upC 43 1 [42, 41, 59] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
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
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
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
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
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
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2859 := (m.sepC 55 (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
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
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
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
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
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
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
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
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3873 := (m.bitC 61 0 (by decide))
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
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
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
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
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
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
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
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
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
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
  have u47 := (R u111 Z2382 111)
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
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R Z4104 u45 45),(R u1 Z15 1),(R u1 Z15 1)⟩,Z1198,Z2025,(R (R Z3259 u123 123) u125 125)⟩,⟨Z474,Z1405,Z2272,Z3512⟩,⟨(R u71 Z720 71),Z1571,(R u121 (R u97 Z2528 97) 121),Z3784⟩,⟨Z982,(R Z1797 u67 67),Z2835,(R Z4005 u53 53)⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z4128,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,(R (R Z1292 u25 25) u58 58),(R u121 Z2093 121),Z3317⟩,⟨Z527,Z1421,Z2356,Z3602⟩,⟨Z771,(R Z1612 u64 64),(R Z2642 u123 123),Z3854⟩,⟨Z1045,Z1848,Z2859,Z4032⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z4161 u53 53) u63 63),(R u71 Z311 71),(R u71 Z311 71)⟩,(R (R Z1346 u25 25) u59 59),(R Z2164 u122 122),Z3375⟩,⟨Z575,Z1493,(R u111 Z2415 111),Z3658⟩,⟨Z882,Z1638,(R Z2696 u114 114),Z3879⟩,⟨(R u70 Z1102 70),(R u6 Z1924 6),Z2907,(R Z4054 u45 45)⟩⟩,⟨⟨Z424,Z1383,Z2253,Z3433⟩,⟨(R u70 Z661 70),(R Z1531 u126 126),Z2450,Z3724⟩,⟨Z942,(R u97 Z1721 97),(R u62 Z2768 62),Z3982⟩,⟨(R u71 Z1152 71),(R Z1979 u47 47),Z3095,(R Z4080 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z4112 u63 63),(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1207,Z2038,Z3298⟩,⟨Z481,Z1409,(R u111 Z2315 111),Z3563⟩,⟨(R u71 Z729 71),Z1576,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3791⟩,⟨Z990,Z1806,Z2839,(R Z4013 u63 63)⟩⟩,⟨⟨⟨(R u70 Z271 70),(R (R Z4135 u45 45) u53 53),(R u70 Z271 70),(R u70 Z271 70)⟩,Z1303,(R u121 (R u97 Z2104 97) 121),Z3328⟩,⟨(R Z551 u44 44),Z1426,Z2362,Z3615⟩,⟨Z787,Z1617,Z2678,Z3861⟩,⟨Z1057,Z1852,(R Z2883 u64 64),Z4037⟩⟩,⟨⟨Z315,(R Z1371 u123 123),(R Z2168 u122 122),Z3382⟩,⟨Z579,(R u62 Z1499 62),(R u111 Z2420 111),Z3696⟩,⟨Z898,(R u97 (R u65 Z1676 65) 97),Z2736,Z3917⟩,⟨(R u7 Z1116 7),(R u70 Z1941 70),Z2911,Z4059⟩⟩,⟨⟨Z434,Z1387,Z2260,Z3439⟩,⟨(R u70 Z673 70),Z1539,(R (R (R Z2460 u44 44) u47 47) u64 64),Z3758⟩,⟨(R (R Z950 u67 67) u81 81),Z1746,Z2783,(R Z3988 u29 29)⟩,⟨Z1158,(R u71 Z1994 71),(R (R Z3099 u122 122) u123 123),(R (R Z4085 u29 29) u53 53)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4117,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u121 Z1249 121),Z2045,Z3308⟩,⟨Z495,Z1413,Z2340,Z3569⟩,⟨Z746,Z1585,Z2594,Z3824⟩,⟨Z999,(R (R Z1824 u44 44) u52 52),Z2844,Z4017⟩⟩,⟨⟨⟨(R u70 Z278 70),(R Z4142 u53 53),(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1318 u122 122),(R (R (R Z2138 u41 41) u44 44) u58 58),Z3337⟩,⟨Z556,Z1471,(R Z2380 u126 126),Z3632⟩,⟨Z845,Z1627,Z2682,Z3866⟩,⟨(R u6 Z1076 6),Z1886,Z2896,Z4044⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1375,(R (R (R (R Z2193 u41 41) u44 44) u47 47) u59 59),Z3388⟩,⟨Z622,Z1509,(R u111 Z2425 111),Z3712⟩,⟨Z911,(R u97 (R u65 Z1685 65) 97),(R Z2748 u125 125),Z3940⟩,⟨(R u7 Z1129 7),(R u70 Z1949 70),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z4064⟩⟩,⟨⟨Z443,Z1391,Z2264,Z3489⟩,⟨(R u70 Z679 70),Z1562,(R u111 Z2466 111),Z3762⟩,⟨Z963,Z1763,(R (R Z2805 u114 114) u126 126),Z3993⟩,⟨Z1181,(R u111 (R u71 Z2002 71) 111),(R Z3103 u123 123),Z4092⟩⟩⟩,⟨⟨⟨⟨Z162,(R Z4122 u63 63),Z162,Z162⟩,Z1280,Z2054,(R Z3312 u126 126)⟩,⟨Z519,Z1417,(R u62 Z2345 62),Z3575⟩,⟨Z755,Z1595,Z2626,Z3828⟩,⟨Z1003,Z1837,Z2849,Z4022⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),(R Z4153 u53 53),(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1322,Z2144,Z3352⟩,⟨Z567,(R Z1479 u125 125),(R u111 Z2411 111),Z3652⟩,⟨(R u50 Z858 50),Z1634,Z2692,Z3875⟩,⟨(R u70 Z1093 70),(R u6 Z1918 6),Z2902,(R Z4049 u29 29)⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1379,(R Z2220 u123 123),Z3415⟩,⟨(R u6 Z644 6),Z1518,(R u111 Z2431 111),Z3718⟩,⟨Z923,(R u50 Z1707 50),Z2753,(R Z3961 u45 45)⟩,⟨(R u71 Z1144 71),Z1958,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),(R Z4076 u63 63)⟩⟩,⟨⟨Z466,Z1395,Z2268,Z3506⟩,⟨(R u7 Z694 7),Z1566,Z2477,Z3778⟩,⟨(R Z977 u52 52),Z1777,(R (R Z2828 u53 53) u63 63),(R Z3998 u45 45)⟩,⟨Z1191,Z2016,(R (R u62 (R Z3184 u58 58) 62) u64 64),Z4099⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u33 33),Z4105,(R (R (R u1 Z18 1) u5 5) u33 33),(R (R (R u1 Z18 1) u5 5) u33 33)⟩,Z1200,Z2028,Z3295⟩,⟨Z477,Z1406,Z2274,Z3545⟩,⟨(R u111 (R u71 Z721 71) 111),Z1572,(R u121 (R u97 Z2531 97) 121),Z3786⟩,⟨Z983,Z1799,Z2836,(R Z4006 u53 53)⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),(R Z4131 u63 63),(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,(R (R Z1293 u25 25) u58 58),(R u121 Z2096 121),Z3318⟩,⟨Z528,Z1422,Z2357,Z3610⟩,⟨Z777,(R Z1613 u64 64),(R Z2644 u123 123),Z3858⟩,⟨(R (R Z1051 u69 69) u81 81),Z1849,Z2869,Z4033⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4162,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1347 u59 59),Z2165,Z3376⟩,⟨Z576,(R u62 Z1494 62),(R u111 Z2416 111),Z3683⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),Z1639,(R Z2697 u114 114),Z3881⟩,⟨(R u70 Z1103 70),(R u6 Z1925 6),Z2908,Z4055⟩⟩,⟨⟨Z425,Z1384,Z2257,Z3434⟩,⟨(R u70 Z664 70),(R Z1532 u126 126),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3743⟩,⟨(R (R Z945 u67 67) u81 81),(R u97 Z1724 97),(R u62 (R u50 Z2770 50) 62),Z3984⟩,⟨(R u71 Z1153 71),(R u71 Z1988 71),Z3096,(R (R Z4081 u29 29) u45 45)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4113,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1210,Z2040,Z3299⟩,⟨Z484,Z1410,(R u111 Z2317 111),Z3564⟩,⟨(R u111 (R u71 Z730 71) 111),Z1578,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3792⟩,⟨Z992,Z1812,Z2840,(R Z4014 u63 63)⟩⟩,⟨⟨⟨(R u70 Z272 70),(R Z4136 u45 45),(R u70 Z272 70),(R u70 Z272 70)⟩,Z1307,(R u121 (R u97 Z2107 97) 121),Z3331⟩,⟨(R Z552 u44 44),Z1460,Z2366,Z3616⟩,⟨Z789,Z1618,Z2679,Z3862⟩,⟨(R u6 Z1069 6),Z1881,(R (R Z2884 u52 52) u64 64),Z4038⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R Z1372 u123 123),(R Z2169 u122 122),Z3384⟩,⟨Z580,(R u62 Z1500 62),(R u111 Z2421 111),Z3707⟩,⟨Z900,(R u97 (R u65 Z1679 65) 97),Z2739,(R Z3921 u45 45)⟩,⟨(R u7 Z1118 7),(R u70 Z1944 70),(R u121 Z2942 121),Z4060⟩⟩,⟨⟨Z437,Z1388,Z2261,Z3470⟩,⟨(R u70 Z674 70),Z1540,(R (R Z2461 u44 44) u64 64),Z3759⟩,⟨Z951,Z1751,(R (R Z2800 u114 114) u126 126),Z3989⟩,⟨Z1163,(R u71 Z1997 71),(R (R Z3100 u122 122) u123 123),(R Z4086 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),(R Z4118 u53 53),(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u121 Z1255 121),Z2048,Z3309⟩,⟨Z506,Z1414,(R u62 Z2341 62),Z3570⟩,⟨Z749,Z1586,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3825⟩,⟨Z1000,(R (R Z1825 u44 44) u52 52),Z2845,(R Z4018 u29 29)⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4143,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1319 u122 122),(R (R (R Z2140 u41 41) u44 44) u58 58),Z3339⟩,⟨Z557,(R Z1476 u125 125),(R Z2381 u126 126),Z3633⟩,⟨(R u50 Z849 50),Z1628,Z2683,Z3868⟩,⟨(R u70 Z1086 70),Z1892,Z2898,Z4045⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1376,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3390⟩,⟨(R (R Z627 u69 69) u73 73),Z1510,(R u111 Z2427 111),Z3713⟩,⟨Z913,(R u97 Z1687 97),(R Z2750 u125 125),(R Z3951 u29 29)⟩,⟨(R u7 Z1130 7),(R u70 Z1950 70),Z3052,Z4066⟩⟩,⟨⟨Z459,Z1392,Z2265,Z3491⟩,⟨Z682,Z1563,(R u111 Z2468 111),Z3763⟩,⟨(R Z973 u52 52),(R u97 Z1773 97),Z2806,Z3994⟩,⟨Z1184,(R u71 Z2003 71),(R u62 (R u61 Z3166 61) 62),(R Z4093 u45 45)⟩⟩⟩,⟨⟨⟨⟨Z163,(R Z4123 u45 45),Z163,Z163⟩,Z1283,Z2059,(R Z3313 u126 126)⟩,⟨(R (R Z521 u67 67) u73 73),Z1418,(R u62 Z2346 62),Z3577⟩,⟨Z758,Z1598,Z2630,Z3829⟩,⟨Z1032,Z1839,Z2850,(R Z4023 u45 45)⟩⟩,⟨⟨⟨(R u71 Z301 71),(R Z4157 u63 63),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1339,Z2154,Z3353⟩,⟨Z568,(R Z1480 u125 125),(R u111 Z2412 111),Z3653⟩,⟨(R u50 Z860 50),Z1635,Z2693,Z3876⟩,⟨(R u70 Z1095 70),(R u6 Z1920 6),Z2903,Z4050⟩⟩,⟨⟨(R u1 Z370 1),Z1380,Z2250,Z3417⟩,⟨(R u6 Z648 6),Z1519,(R u111 Z2432 111),Z3719⟩,⟨Z929,(R u50 Z1710 50),(R u62 (R u50 Z2764 50) 62),(R Z3969 u53 53)⟩,⟨(R u71 Z1146 71),(R u7 Z1965 7),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),(R Z4077 u29 29)⟩⟩,⟨⟨(R (R Z468 u66 66) u73 73),Z1402,Z2269,Z3508⟩,⟨(R u7 Z703 7),Z1567,Z2479,Z3780⟩,⟨Z978,Z1778,(R (R Z2832 u53 53) u63 63),Z3999⟩,⟨Z1193,Z2017,(R u111 Z3245 111),(R Z4101 u63 63)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),(R Z4108 u53 53),(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1202,Z2033,Z3296⟩,⟨Z478,Z1407,(R u111 Z2304 111),Z3546⟩,⟨(R u71 Z723 71),Z1573,(R u50 Z2560 50),Z3787⟩,⟨Z986,Z1800,Z2837,Z4008⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),(R Z4132 u45 45),(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1298,(R u121 (R u97 Z2098 97) 121),Z3319⟩,⟨Z532,Z1423,Z2359,Z3613⟩,⟨Z784,Z1615,(R Z2645 u123 123),Z3859⟩,⟨(R (R Z1053 u69 69) u81 81),Z1850,(R (R Z2880 u52 52) u64 64),(R Z4034 u29 29)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4164 u63 63),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1365,(R Z2166 u122 122),Z3378⟩,⟨Z577,(R u62 Z1496 62),(R u111 Z2418 111),Z3689⟩,⟨(R (R (R Z895 u66 66) u81 81) u114 114),(R u97 (R u65 Z1670 65) 97),(R Z2699 u114 114),Z3900⟩,⟨Z1105,(R u70 Z1935 70),Z2909,Z4057⟩⟩,⟨⟨Z431,Z1385,Z2258,Z3436⟩,⟨(R u70 Z667 70),(R Z1533 u126 126),(R (R (R Z2458 u44 44) u47 47) u64 64),Z3746⟩,⟨(R (R Z947 u67 67) u81 81),Z1730,(R u62 (R u50 Z2771 50) 62),Z3986⟩,⟨(R u71 Z1155 71),(R u71 Z1991 71),Z3097,(R Z4082 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4114 u45 45),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1212,Z2042,Z3300⟩,⟨Z490,Z1411,(R Z2327 u125 125),Z3566⟩,⟨(R u111 (R u71 Z732 71) 111),Z1579,(R (R u50 (R Z2566 u49 49) 50) u58 58),Z3818⟩,⟨Z993,(R (R Z1820 u44 44) u52 52),Z2841,Z4015⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4137 u45 45),(R u70 Z273 70),(R u70 Z273 70)⟩,Z1312,Z2117,Z3333⟩,⟨(R Z553 u44 44),Z1466,Z2368,Z3619⟩,⟨Z790,Z1620,Z2680,Z3863⟩,⟨(R u6 Z1073 6),(R u97 Z1883 97),(R (R Z2885 u52 52) u64 64),(R Z4039 u45 45)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R Z1373 u123 123),Z2170,Z3385⟩,⟨Z610,(R Z1502 u29 29),(R u111 Z2422 111),Z3708⟩,⟨Z903,(R u97 (R u65 Z1681 65) 97),Z2745,(R Z3929 u53 53)⟩,⟨(R u7 Z1120 7),(R u70 Z1946 70),(R u121 Z2943 121),(R Z4062 u63 63)⟩⟩,⟨⟨Z440,Z1389,Z2262,Z3472⟩,⟨(R u70 Z676 70),(R (R Z1558 u29 29) u63 63),(R u111 Z2462 111),Z3760⟩,⟨Z952,Z1752,(R (R Z2801 u114 114) u126 126),Z3990⟩,⟨Z1172,(R u111 (R u71 Z1999 71) 111),(R (R Z3101 u122 122) u123 123),(R Z4087 u29 29)⟩⟩⟩,⟨⟨⟨⟨Z141,Z4119,Z141,Z141⟩,(R (R Z1263 u73 73) u81 81),Z2049,Z3310⟩,⟨Z507,Z1415,Z2342,Z3572⟩,⟨Z751,Z1587,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3826⟩,⟨Z1001,Z1830,Z2846,Z4019⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z4144,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,(R Z1320 u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),Z3341⟩,⟨Z560,(R Z1477 u125 125),(R u111 Z2409 111),Z3635⟩,⟨(R u50 Z852 50),Z1629,Z2690,Z3873⟩,⟨(R u70 Z1089 70),(R u97 Z1895 97),Z2900,(R Z4047 u63 63)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1377,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3410⟩,⟨(R (R Z628 u69 69) u73 73),Z1512,(R u111 Z2429 111),Z3715⟩,⟨Z916,Z1693,(R Z2751 u125 125),Z3953⟩,⟨(R u71 Z1139 71),(R u70 Z1951 70),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),(R Z4068 u45 45)⟩⟩,⟨⟨Z460,Z1393,Z2266,Z3498⟩,⟨Z686,Z1564,(R u111 Z2469 111),Z3775⟩,⟨(R Z975 u52 52),(R u97 Z1774 97),Z2812,Z3996⟩,⟨Z1186,(R u111 (R u71 Z2004 71) 111),(R u62 (R u61 Z3167 61) 62),Z4094⟩⟩⟩,⟨⟨⟨⟨Z164,Z4124,Z164,Z164⟩,Z1286,Z2061,(R Z3314 u126 126)⟩,⟨(R (R Z522 u67 67) u73 73),Z1419,(R u62 Z2348 62),Z3578⟩,⟨Z760,(R Z1609 u64 64),Z2639,Z3830⟩,⟨Z1034,Z1846,Z2855,(R Z4027 u53 53)⟩⟩,⟨⟨⟨(R u71 Z302 71),(R Z4158 u53 53),(R u71 Z302 71),(R u71 Z302 71)⟩,(R (R Z1344 u25 25) u59 59),Z2156,Z3372⟩,⟨Z569,Z1481,(R u111 Z2413 111),Z3654⟩,⟨(R u50 Z863 50),Z1636,(R Z2694 u114 114),Z3877⟩,⟨(R u70 Z1099 70),(R u6 Z1921 6),Z2904,Z4051⟩⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z1381,Z2251,Z3427⟩,⟨(R u6 Z650 6),(R Z1529 u126 126),(R u111 Z2433 111),Z3721⟩,⟨Z931,(R Z1715 u33 33),(R u50 Z2766 50),(R Z3977 u63 63)⟩,⟨(R u71 Z1148 71),(R u7 Z1968 7),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),(R Z4078 u29 29)⟩⟩,⟨⟨(R (R Z469 u66 66) u73 73),Z1403,Z2270,Z3509⟩,⟨(R u71 Z714 71),Z1569,Z2487,Z3782⟩,⟨Z979,Z1780,Z2833,Z4000⟩,⟨Z1194,Z2019,(R u111 Z3247 111),Z4102⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4110,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1204,Z2034,Z3297⟩,⟨Z480,Z1408,(R u111 Z2306 111),Z3550⟩,⟨(R u111 (R u71 Z727 71) 111),Z1575,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3789⟩,⟨Z987,Z1803,Z2838,Z4010⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),(R Z4134 u45 45),(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1301,(R u121 Z2102 121),Z3320⟩,⟨(R Z550 u44 44),Z1424,Z2360,Z3614⟩,⟨Z786,Z1616,(R Z2646 u123 123),Z3860⟩,⟨(R (R Z1055 u69 69) u81 81),Z1851,(R (R Z2881 u52 52) u64 64),Z4035⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R Z4166 u63 63),(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,(R Z1370 u123 123),(R Z2167 u122 122),Z3380⟩,⟨Z578,(R u62 Z1497 62),(R u111 Z2419 111),Z3690⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),(R u97 (R u65 Z1673 65) 97),Z2733,(R Z3911 u29 29)⟩,⟨Z1110,(R u70 Z1940 70),Z2910,(R Z4058 u53 53)⟩⟩,⟨⟨Z433,Z1386,Z2259,Z3437⟩,⟨(R u70 Z670 70),Z1534,(R (R Z2459 u47 47) u64 64),Z3756⟩,⟨(R Z949 u67 67),(R (R Z1745 u66 66) u114 114),Z2782,(R Z3987 u29 29)⟩,⟨(R u71 Z1156 71),(R u111 (R u71 Z1993 71) 111),Z3098,(R Z4084 u29 29)⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4115,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u121 Z1246 121),Z2043,Z3307⟩,⟨Z493,Z1412,Z2329,Z3568⟩,⟨Z739,Z1581,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3823⟩,⟨Z998,(R (R Z1823 u44 44) u52 52),Z2843,Z4016⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R Z4139 u45 45) u63 63),(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1317 u122 122),Z2135,Z3335⟩,⟨Z554,Z1468,(R Z2379 u126 126),Z3620⟩,⟨(R u1 Z795 1),Z1626,Z2681,Z3864⟩,⟨(R u6 Z1074 6),(R u97 Z1884 97),Z2890,(R Z4043 u53 53)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R Z1374 u123 123),(R (R (R (R Z2191 u41 41) u44 44) u47 47) u59 59),Z3386⟩,⟨Z616,Z1508,(R u111 Z2424 111),Z3710⟩,⟨Z907,(R u97 (R u65 Z1682 65) 97),(R Z2747 u125 125),(R Z3937 u63 63)⟩,⟨(R u7 Z1127 7),(R u70 Z1947 70),(R u121 Z2944 121),(R Z4063 u29 29)⟩⟩,⟨⟨Z442,Z1390,Z2263,Z3488⟩,⟨(R u70 Z677 70),Z1561,(R u111 Z2464 111),Z3761⟩,⟨Z954,Z1754,(R (R Z2804 u114 114) u126 126),Z3992⟩,⟨Z1178,(R u71 Z2000 71),(R (R Z3102 u122 122) u123 123),(R (R Z4089 u29 29) u63 63)⟩⟩⟩,⟨⟨⟨⟨Z161,Z4120,Z161,Z161⟩,Z1269,Z2051,(R Z3311 u126 126)⟩,⟨Z510,Z1416,(R u62 Z2343 62),Z3574⟩,⟨Z752,Z1589,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3827⟩,⟨Z1002,Z1832,Z2847,Z4021⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z4146 u63 63),(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1321 u122 122),(R (R Z2143 u44 44) u58 58),Z3351⟩,⟨Z566,(R Z1478 u125 125),(R u111 Z2410 111),Z3641⟩,⟨(R u50 Z854 50),Z1633,Z2691,Z3874⟩,⟨(R u70 Z1091 70),Z1905,Z2901,Z4048⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1378,(R u111 Z2214 111),Z3413⟩,⟨Z633,Z1513,(R u111 Z2430 111),Z3716⟩,⟨Z921,(R u50 Z1705 50),(R Z2752 u125 125),Z3957⟩,⟨(R u71 Z1142 71),Z1952,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R Z4072 u53 53)⟩⟩,⟨⟨Z463,Z1394,Z2267,Z3501⟩,⟨(R u7 Z691 7),Z1565,(R u111 Z2470 111),Z3776⟩,⟨(R Z976 u52 52),(R u97 Z1775 97),Z2813,(R Z3997 u45 45)⟩,⟨Z1190,Z2011,(R u62 (R u61 Z3168 61) 62),(R Z4097 u53 53)⟩⟩⟩,⟨⟨⟨⟨Z187,(R Z4127 u53 53),Z187,Z187⟩,(R (R Z1291 u25 25) u58 58),Z2062,(R Z3316 u126 126)⟩,⟨(R (R Z526 u67 67) u73 73),Z1420,(R Z2351 u45 45),Z3579⟩,⟨Z769,(R Z1610 u64 64),(R Z2641 u123 123),Z3831⟩,⟨Z1039,Z1847,Z2857,(R Z4031 u63 63)⟩⟩,⟨⟨⟨(R u71 Z303 71),(R Z4159 u53 53),(R u71 Z303 71),(R u71 Z303 71)⟩,(R (R Z1345 u25 25) u59 59),Z2161,Z3373⟩,⟨Z574,Z1492,(R u111 Z2414 111),Z3656⟩,⟨Z866,Z1637,(R Z2695 u114 114),Z3878⟩,⟨(R u70 Z1100 70),(R u6 Z1923 6),Z2906,Z4052⟩⟩,⟨⟨Z421,Z1382,Z2252,Z3432⟩,⟨(R u6 Z651 6),(R Z1530 u126 126),Z2435,Z3722⟩,⟨Z933,(R u97 Z1720 97),(R u62 Z2767 62),Z3980⟩,⟨(R u71 Z1150 71),(R u7 Z1977 7),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),(R Z4079 u29 29)⟩⟩,⟨⟨(R (R Z472 u66 66) u73 73),Z1404,Z2271,Z3510⟩,⟨(R u71 Z717 71),Z1570,(R u121 Z2525 121),Z3783⟩,⟨Z981,(R u97 Z1786 97),Z2834,Z4004⟩,⟨Z1196,Z2022,(R u111 Z3257 111),Z4103⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
