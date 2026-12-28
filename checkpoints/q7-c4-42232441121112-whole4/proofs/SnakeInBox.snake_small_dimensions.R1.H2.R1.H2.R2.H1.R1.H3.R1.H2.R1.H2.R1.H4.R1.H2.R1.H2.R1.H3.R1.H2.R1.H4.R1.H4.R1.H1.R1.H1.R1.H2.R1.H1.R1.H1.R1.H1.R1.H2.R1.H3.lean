import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1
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
private def s2451806 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3211601) (lf 286739) (lf 286739)) (lf 102816082649251) (lf 8560262138234951729288) (lf 13355938164705535279146)) (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 3557187619) (lf 132506252353743) (lf 131407411994831)) (node (node (lf 4093911069) (lf 123157516910646) (lf 4093911069) (lf 4093911069)) (lf 33539064487963) (lf 9150593986187843141784) (lf 17249050813)) (node (node (lf 99517413531813) (lf 131956428636256) (lf 99517413531813) (lf 99517413531813)) (lf 13624729795) (lf 1843297) (lf 3375385))) (node (node (node (lf 630829) (lf 3277149) (lf 630829) (lf 630829)) (lf 7315365933) (lf 981897982156300482) (lf 68726792478765)) (node (node (lf 118209782145171) (lf 100065759117336) (lf 118209782145171) (lf 118209782145171)) (lf 11363464594523139899412) (lf 6107586579) (lf 132507192074449)) (node (node (lf 2214846491) (lf 138550948364346) (lf 2214846491) (lf 2214846491)) (lf 68723570860085) (lf 51133398294605) (lf 141304359002353)) (node (node (lf 96218610196643) (lf 138555109113976) (lf 96218610196643) (lf 96218610196643)) (lf 112163609419970) (lf 811043) (lf 3375401))) (node (node (node (lf 3422724115) (lf 3457383) (lf 3422724115) (lf 3422724115)) (lf 3154468903) (lf 14832738501) (lf 1135039063399416012)) (node (node (lf 101715094462601) (lf 1376296) (lf 101715094462601) (lf 101715094462601)) (lf 104465954168982) (lf 121510330671253) (lf 679987)) (node (node (lf 1318945) (lf 123158724870216) (lf 1318945) (lf 1318945)) (lf 1135011022429847708) (lf 139103322218715) (lf 3227907)) (node (lf 31338833174565) (lf 127007486189767) (lf 1612349146651181094) (lf 3522869))) (node (node (node (lf 29139004497941) (lf 3482023) (lf 29139004497941) (lf 29139004497941)) (lf 1450033) (lf 16040714443) (lf 69826438324271)) (node (node (lf 102815008792731) (lf 116560312827956) (lf 102815008792731) (lf 102815008792731)) (lf 101717107974297) (lf 119311441764505) (lf 17249018073)) (node (node (lf 11208532131) (lf 119861129461846) (lf 11208532131) (lf 11208532131)) (lf 140200551866527) (lf 15101255887) (lf 3260685)) (node (lf 8560118009301034123428) (lf 114912455614661) (lf 128108608430249) (lf 3350935)))) (node (node (node (node (lf 1597587) (lf 3391829) (lf 1597587) (lf 1597587)) (lf 837765199746654370) (lf 58829979623499) (lf 130857723322570)) (node (node (lf 47832447000599) (lf 3441021) (lf 47832447000599) (lf 47832447000599)) (lf 3691405331) (lf 132506252353737) (lf 140203773452495)) (node (node (lf 10805813403) (lf 136351656640566) (lf 10805813403) (lf 10805813403)) (lf 11584825526706189451290) (lf 1558296054712647706) (lf 2089087)) (node (node (lf 98967590600869) (lf 128658296356966) (lf 98967590600869) (lf 98967590600869)) (lf 46734412128323) (lf 1585320401323032608) (lf 3244315))) (node (node (node (lf 1679533) (lf 3440993) (lf 1679533) (lf 1679533)) (lf 15906218155) (lf 7315497035) (lf 68727060930637)) (node (node (lf 963870386419859607) (lf 116558433779736) (lf 963870386419859607) (lf 963870386419859607)) (lf 12685058197) (lf 51132995624981) (lf 141303419347121)) (node (node (lf 4228112411) (lf 1753174) (lf 4228112411) (lf 4228112411)) (lf 68723570810909) (lf 68725718605853) (lf 141304358904033)) (node (lf 127005338443943) (lf 1630279) (lf 7181459523) (lf 3522857))) (node (node (node (lf 5570224147) (lf 3178861) (lf 5570224147) (lf 5570224147)) (lf 7449600047) (lf 1695823) (lf 1135039063399170220)) (node (node (lf 6789122479188201341064) (lf 119858042454056) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1515577) (lf 1761367) (lf 2039989)) (node (node (lf 88521357631641) (lf 136352864600136) (lf 88521357631641) (lf 88521357631641)) (lf 34638576148511) (lf 121510733455517) (lf 3416479)) (node (lf 10920724719606218129416) (lf 127008023109831) (lf 128108608413863) (lf 3506487))) (node (node (node (lf 10182836931263069331474) (lf 3473779) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 1369155862660497452) (lf 1712209) (lf 110621361578709332567638062)) (node (node (lf 120409073885339) (lf 126455917625396) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297241) (lf 136903762043081) (lf 16711884985)) (node (node (lf 1351717) (lf 131955757547606) (lf 1351717) (lf 1351717)) (lf 1144019321196298414) (lf 17114603679) (lf 3211535)) (node (lf 8560118009301034107016) (lf 128107132035271) (lf 136904835670185) (lf 3227973)))) (node (node (node (node (lf 145138219417609) (lf 3359063) (lf 145138219417609) (lf 145138219417609)) (lf 1417261) (lf 129206509478091) (lf 130857655943338)) (node (node (lf 10256632915856673923090) (lf 3359103) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 31339638579237) (lf 5839167571) (lf 9372026984762097385646)) (node (node (lf 10805813397) (lf 109963645616186) (lf 10805813397) (lf 10805813397)) (lf 104466222637226) (lf 14832853147) (lf 210015244632126)) (node (node (lf 56628003282983) (lf 139653412798566) (lf 56628003282983) (lf 56628003282983)) (lf 5167980613) (lf 17248821465) (lf 3277089))) (node (node (node (lf 148439304618014) (lf 3391845) (lf 148439304618014) (lf 148439304618014)) (lf 12684992677) (lf 6241755205) (lf 110016824881924623630434348)) (node (node (lf 18143619751945) (lf 128653061865496) (lf 18143619751945) (lf 18143619751945)) (lf 34638307680279) (lf 1531274456545771540) (lf 9445818464107210014928)) (node (node (lf 12819112095) (lf 1917034) (lf 12819112095) (lf 12819112095)) (lf 103916399665309) (lf 68725987057741) (lf 1157564759124410592)) (node (lf 127005875298467) (lf 56630687899719) (lf 6644342821) (lf 3178801))) (node (node (node (lf 10403094675) (lf 3342701) (lf 10403094675) (lf 10403094675)) (lf 16040468655) (lf 5302214727) (lf 62129856929871)) (node (node (lf 7969822190145161576584) (lf 131952670539816) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524279136297) (lf 1540278906820018198) (lf 138555109834932)) (node (node (lf 123156108132508) (lf 119860995244116) (lf 123156108132508) (lf 123156108132508)) (lf 69823216672815) (lf 139103322218653) (lf 3547567)) (node (lf 128105521160359) (lf 1035945575865442498) (lf 127558852591782) (lf 3391803))) (node (node (node (lf 117108257235091) (lf 3375481) (lf 117108257235091) (lf 117108257235091)) (lf 132503030849705) (lf 62127843418185) (lf 132507192090831)) (node (node (lf 120409073868947) (lf 138550545711156) (lf 120409073868947) (lf 120409073868947)) (lf 833265998702641304) (lf 123709622493337) (lf 2072701)) (node (node (lf 3557072931) (lf 123159932829786) (lf 3557072931) (lf 3557072931)) (lf 1597507) (lf 17114554575) (lf 3326223)) (node (lf 10994736874783114616866) (lf 128107132035269) (lf 1117020816129196200) (lf 3375433)))) (node (node (node (node (lf 11275534473) (lf 3490135) (lf 11275534473) (lf 11275534473)) (lf 4094042157) (lf 120410416439491) (lf 8389501035)) (node (node (lf 100615985504407) (lf 3473791) (lf 100615985504407) (lf 100615985504407)) (lf 29140480991253) (lf 6107619411) (lf 1657386792662171696)) (node (node (lf 14832345237) (lf 126456320278586) (lf 14832345237) (lf 14832345237)) (lf 104466155389082) (lf 1810525) (lf 17249067199)) (node (node (lf 56628540203047) (lf 139653681234026) (lf 56628540203047) (lf 56628540203047)) (lf 112713432342723) (lf 9445746396616225063072) (lf 3227941))) (node (node (node (lf 13825851550) (lf 3539301) (lf 13825851550) (lf 13825851550)) (lf 1433647) (lf 13758980293) (lf 139104127639757)) (node (node (lf 101715094462613) (lf 139648178307096) (lf 101715094462613) (lf 101715094462613)) (lf 11437233557518980268054) (lf 14832836821) (lf 9445818464106941382832)) (node (node (lf 1302683) (lf 2080894) (lf 1302683) (lf 1302683)) (lf 139100905971869) (lf 105180088500219139439820828) (lf 3162371)) (node (lf 1035927981128999074) (lf 12027736546106405347394) (lf 195719646969892) (lf 3391797))) (node (node (node (lf 29138736029715) (lf 3375473) (lf 29138736029715) (lf 29138736029715)) (lf 12819226791) (lf 14027448519) (lf 69826572574799)) (node (node (lf 50031738740763) (lf 100067638165556) (lf 50031738740763) (lf 50031738740763)) (lf 66524279119897) (lf 14430036119) (lf 25233924152)) (node (node (lf 3422855203) (lf 131955623329876) (lf 3422855203) (lf 3422855203)) (lf 105015911309487) (lf 15101288663) (lf 3227913)) (node (lf 128105521160357) (lf 1477224663142154308) (lf 132506789404873) (lf 3277117))) (node (node (node (lf 117108525703317) (lf 3473785) (lf 117108525703317) (lf 117108525703317)) (lf 131953275027624) (lf 12396716465226540220488) (lf 132507192058031)) (node (node (lf 2214830107) (lf 109963377180726) (lf 2214830107) (lf 2214830107)) (lf 1116994424494424216) (lf 136904298930329) (lf 208915598639164)) (node (node (lf 3557138469) (lf 138553095848026) (lf 3557138469) (lf 3557138469)) (lf 5033746499) (lf 1008926177661403294) (lf 3277077)) (node (lf 129204361732267) (lf 119311039013001) (lf 61030076801099) (lf 3195211))))) (node (node (node (node (node (lf 548899) (lf 3342673) (lf 548899) (lf 548899)) (lf 129204361715875) (lf 8560262142083443769480) (lf 13355929156955920744490)) (node (node (lf 30238247673875) (lf 3375485) (lf 30238247673875) (lf 30238247673875)) (lf 3557187603) (lf 123709085556937) (lf 131407411994799)) (node (node (lf 4093878293) (lf 126456051843126) (lf 4093878293) (lf 4093878293)) (lf 34638576115739) (lf 1794139) (lf 16980484285)) (node (node (lf 94569275629730) (lf 136354475212896) (lf 94569275629730) (lf 94569275629730)) (lf 111063963566275) (lf 193520556802128) (lf 3490073))) (node (node (node (lf 147339658756124) (lf 3318163) (lf 147339658756124) (lf 147339658756124)) (lf 11879686315) (lf 1053955576194228418) (lf 8389533805)) (node (node (lf 118209782210711) (lf 102264782405656) (lf 118209782210711) (lf 118209782210711)) (lf 11363464596172608667668) (lf 102157552558725185994768402) (lf 141303419347177)) (node (node (lf 2214846487) (lf 139650460008506) (lf 2214846487) (lf 2214846487)) (lf 68723570860077) (lf 68725718605909) (lf 141304359002337)) (node (node (lf 100616656707747) (lf 139654620758136) (lf 100616656707747) (lf 100616656707747)) (lf 116561655931074) (lf 7181492323) (lf 3408169))) (node (node (node (lf 5570207763) (lf 3359083) (lf 5570207763) (lf 5570207763)) (lf 4228243499) (lf 15906480325) (lf 1135039063399415980)) (node (node (lf 119307280507017) (lf 109962437656616) (lf 119307280507017) (lf 119307280507017)) (lf 101167352037526) (lf 14832803989) (lf 203416228479026)) (node (node (lf 53328528793625) (lf 126457259802696) (lf 53328528793625) (lf 53328528793625)) (lf 1135011022027194524) (lf 123709890977949) (lf 3293443)) (node (lf 10920724719606218145828) (lf 127008023060679) (lf 1612345298024710182) (lf 3359031))) (node (node (node (lf 46731190542357) (lf 3359091) (lf 46731190542357) (lf 46731190542357)) (lf 62125695688745) (lf 1695943) (lf 69826438291535)) (node (node (lf 120407194837147) (lf 117659824472116) (lf 120407194837147) (lf 120407194837147)) (lf 136901614297269) (lf 123709622509769) (lf 17249018041)) (node (node (lf 11476967587) (lf 123159664394326) (lf 11476967587) (lf 11476967587)) (lf 140200551833775) (lf 17114603735) (lf 3293453)) (node (lf 8560081976655523119240) (lf 128106595147973) (lf 136905372803273) (lf 3547567)))) (node (node (node (node (lf 1597603) (lf 3424597) (lf 1597603) (lf 1597603)) (lf 1053937981860438178) (lf 58829979607107) (lf 130857723322538)) (node (node (lf 47830836371475) (lf 3473789) (lf 47830836371475) (lf 47830836371475)) (lf 3959840803) (lf 1008921229322191048) (lf 140203773452463)) (node (node (lf 10537361557) (lf 138550679928886) (lf 10537361557) (lf 10537361557)) (lf 105016045559963) (lf 1558296054712582170) (lf 25636626542)) (node (node (lf 1368103) (lf 131956831289446) (lf 1368103) (lf 1368103)) (lf 5167947843) (lf 15101305041) (lf 3277083))) (node (node (node (lf 13691617436) (lf 3490145) (lf 13691617436) (lf 13691617436)) (lf 11879686309) (lf 5436448837) (lf 68727060930605)) (node (node (lf 963870386419851410) (lf 119856968712216) (lf 963870386419851410) (lf 963870386419851410)) (lf 846777897163456660) (lf 46734814781461) (lf 141303419314385)) (node (node (lf 4228112407) (lf 1785946) (lf 4228112407) (lf 4228112407)) (lf 11658617006051033448476) (lf 53332555767885) (lf 141304224686305)) (node (lf 127005875314855) (lf 47833655337027) (lf 7181459491) (lf 3162411))) (node (node (node (lf 5570256915) (lf 3195245) (lf 5570256915) (lf 5570256915)) (lf 11879702699) (lf 5436465227) (lf 1957999)) (node (node (lf 7969714099905612644488) (lf 123156577386536) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 31339772813353) (lf 47834326425623) (lf 2072789)) (node (node (lf 123705863954585) (lf 138551887888456) (lf 123705863954585) (lf 123705863954585)) (lf 69823216705591) (lf 139103053766861) (lf 3449251)) (node (lf 128104447402149) (lf 963883583378350274) (lf 131407143297191) (lf 3522871))) (node (node (node (lf 10182981046451145187346) (lf 3506547) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 1369155862660481064) (lf 53331750412361) (lf 110621361574202983892762670)) (node (node (lf 102815008776339) (lf 128654940913716) (lf 102815008776339) (lf 102815008776339)) (lf 101716973658265) (lf 119311441666201) (lf 141303956185273)) (node (node (lf 29139809902627) (lf 136353804124246) (lf 29139809902627) (lf 29139809902627)) (lf 1144019321196298398) (lf 14698602703) (lf 3244303)) (node (lf 1400875) (lf 114912455614601) (lf 1117024664621465800) (lf 3342661)))) (node (node (node (node (lf 145140366901257) (lf 3408215) (lf 145140366901257) (lf 145140366901257)) (lf 3020251173) (lf 120410282221763) (lf 1941613)) (node (node (lf 87421443301523) (lf 3383707) (lf 87421443301523) (lf 87421443301523)) (lf 31339638579221) (lf 6107603027) (lf 9372022478413690945710)) (node (node (lf 12684894365) (lf 116560715481146) (lf 12684894365) (lf 12684894365)) (lf 104466222637210) (lf 121510733373595) (lf 210015244632126)) (node (node (lf 56628540153895) (lf 131957099724906) (lf 56628540153895) (lf 56628540153895)) (lf 5704851525) (lf 17248821457) (lf 3359011))) (node (node (node (lf 1433759) (lf 3424613) (lf 1433759) (lf 1433759)) (lf 15906218149) (lf 7315497029) (lf 139104396091627)) (node (node (lf 84626873552489231146975240) (lf 131951596797976) (lf 84626873552489231146975240) (lf 84626873552489231146975240)) (lf 30239992635415) (lf 1531270608053633044) (lf 9445818464107210014896)) (node (node (lf 1319071) (lf 1966192) (lf 1319071) (lf 1319071)) (lf 139100906021037) (lf 68725987057693) (lf 1157564759124345056)) (node (lf 127005875364007) (lf 56630687883331) (lf 7315431461) (lf 3211569))) (node (node (node (lf 10403111059) (lf 3162479) (lf 10403111059) (lf 10403111059)) (lf 11745452199) (lf 7449731147) (lf 69826572574823)) (node (node (lf 7969822190145161560200) (lf 136350717116456) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 66524279136281) (lf 188022327394326) (lf 2039929)) (node (node (lf 123156108132504) (lf 123159530176596) (lf 123156108132504) (lf 123156108132504)) (lf 69823216672799) (lf 9298167940976811278492) (lf 3383707)) (node (lf 128104447402121) (lf 1646665) (lf 1071984270166769830) (lf 3440955))) (node (node (node (lf 99516339626131) (lf 3408249) (lf 99516339626131) (lf 99516339626131)) (lf 132503030833321) (lf 62128917192781) (lf 132507192090799)) (node (node (lf 837756402579759250) (lf 139650057355316) (lf 837756402579759250) (lf 837756402579759250)) (lf 1116994424628740264) (lf 119311307448473) (lf 68726792364093)) (node (node (lf 29140078370853) (lf 128657491050586) (lf 29140078370853) (lf 29140078370853)) (lf 4765294659) (lf 17114554527) (lf 3490067)) (node (lf 10994736881380318609451) (lf 114912455598217) (lf 1117024664621220008) (lf 3408201)))) (node (node (node (node (lf 13423018121) (lf 3359067) (lf 13423018121) (lf 13423018121)) (lf 7315267629) (lf 129206509461699) (lf 7315742797)) (node (node (lf 118208171548823) (lf 3506559) (lf 118208171548823) (lf 118208171548823)) (lf 11363464596172608782372) (lf 5839151171) (lf 1657386792661942320)) (node (node (lf 14832607389) (lf 128655343566906) (lf 14832607389) (lf 14832607389)) (lf 1548349) (lf 53332555817045) (lf 17114718399)) (node (node (lf 10846928735012546469922) (lf 136355548954736) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 117111478853827) (lf 843875) (lf 3211559))) (node (node (node (lf 1204243) (lf 3359079) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 15906480331) (lf 139104127639725)) (node (node (lf 88520954929289) (lf 98967321215016) (lf 88520954929289) (lf 88520954929289)) (lf 105015777091735) (lf 14564368581) (lf 9445818463007429755056)) (node (node (lf 12819095703) (lf 116561655005256) (lf 12819095703) (lf 12819095703)) (lf 851282596235411612) (lf 105181121517887267174711324) (lf 3187075)) (node (lf 1035927981531652258) (lf 113812943986883) (lf 195720318058532) (lf 3424565))) (node (node (node (lf 46730922074131) (lf 3408241) (lf 46730922074131) (lf 46730922074131)) (lf 16040452263) (lf 1712335) (lf 69826572574767)) (node (node (lf 50031738707987) (lf 102266661453876) (lf 50031738707987) (lf 50031738707987)) (lf 66524279021593) (lf 118761685827734) (lf 25233924152)) (node (node (lf 2886000675) (lf 136353669906516) (lf 2886000675) (lf 2886000675)) (lf 105015911309471) (lf 15101288655) (lf 3178765)) (node (lf 128104447385737) (lf 1477220814650114056) (lf 132506789404841) (lf 3162431))) (node (node (node (lf 117110136316053) (lf 3506553) (lf 117110136316053) (lf 117110136316053)) (lf 131953275011240) (lf 12396716473473078771788) (lf 140203907735759)) (node (node (lf 1946378261) (lf 116560447045686) (lf 1946378261) (lf 1946378261)) (lf 1531963) (lf 136903761928345) (lf 1711436585126035516)) (node (node (lf 10773132750418941878306) (lf 139652607492186) (lf 10773132750418941878306) (lf 10773132750418941878306)) (lf 6644392003) (lf 1144037465285836958) (lf 3227927)) (node (lf 102815948431523) (lf 8560262142083443769540) (lf 61030076801067) (lf 3260747))))) (node (node (node (node (node (lf 141841429446674) (lf 3227987) (lf 141841429446674) (lf 141841429446674)) (lf 129205167055019) (lf 8560262142083443753096) (lf 13355938164155175485482)) (node (node (lf 30238650343447) (lf 3391869) (lf 30238650343447) (lf 30238650343447)) (lf 3959873587) (lf 132505178579145) (lf 140203773485263)) (node (node (lf 6241361941) (lf 128655075131446) (lf 6241361941) (lf 6241361941)) (lf 11584834534455804051498) (lf 51133398278171) (lf 16980353213)) (node (node (lf 98967322140834) (lf 138553498501216) (lf 98967322140834) (lf 98967322140834)) (lf 1613893) (lf 193520556802080) (lf 3162395))) (node (node (node (lf 1417373) (lf 3375457) (lf 1417373) (lf 1417373)) (lf 11611234469) (lf 1679437) (lf 7584194637)) (node (node (lf 819742003801809042) (lf 1245208) (lf 819742003801809042) (lf 819742003801809042)) (lf 12685090997) (lf 1744981) (lf 132507057856721)) (node (node (lf 4228128799) (lf 1638472) (lf 4228128799) (lf 4228128799)) (lf 68723570860061) (lf 51133398294557) (lf 141304358969585)) (node (node (lf 127004935774371) (lf 139654889193596) (lf 127004935774371) (lf 127004935774371)) (lf 116561924366530) (lf 6913024067) (lf 3424553))) (node (node (node (lf 1812127763) (lf 3391851) (lf 1812127763) (lf 1812127763)) (lf 4228243495) (lf 15906611405) (lf 1080994218401956012)) (node (node (lf 101715094446217) (lf 116559507521576) (lf 101715094446217) (lf 101715094446217)) (lf 855785096552431766) (lf 14295802005) (lf 2072825)) (node (node (lf 1297054836638056472) (lf 128656283091016) (lf 1297054836638056472) (lf 1297054836638056472)) (lf 1564735) (lf 121510733455565) (lf 3326211)) (node (lf 10920688686960707141640) (lf 127007486173379) (lf 131407277777095) (lf 3408183))) (node (node (node (lf 46732801155093) (lf 3391859) (lf 46732801155093) (lf 46732801155093)) (lf 62125695672361) (lf 16040714439) (lf 69826438291503)) (node (node (lf 102814874558611) (lf 119858847760436) (lf 102814874558611) (lf 102814874558611)) (lf 101717107875993) (lf 136904298930391) (lf 16712016089)) (node (node (lf 11476983971) (lf 126458199326806) (lf 11476983971) (lf 11476983971)) (lf 140200551833759) (lf 15101255839) (lf 3326221)) (node (lf 8560118005452542083208) (lf 110514274869385) (lf 136905372803241) (lf 3178821)))) (node (node (node (node (lf 13020446866) (lf 3473749) (lf 13020446866) (lf 13020446866)) (lf 1053944578930204834) (lf 12175256455500821782594) (lf 1071986469458493610)) (node (node (lf 47832446984211) (lf 3506557) (lf 47832446984211) (lf 47832446984211)) (lf 3959840787) (lf 1080987069898670284) (lf 8855513644349823500462)) (node (node (lf 12684861595) (lf 139650191573046) (lf 12684861595) (lf 12684861595)) (lf 103916399583387) (lf 1558295504352788506) (lf 210015244632126)) (node (node (lf 30239321546787) (lf 136354877866086) (lf 30239321546787) (lf 30239321546787)) (lf 5704818755) (lf 17248821469) (lf 3178785))) (node (node (node (lf 385055) (lf 3514795) (lf 385055) (lf 385055)) (lf 12685025453) (lf 6241787981) (lf 8389501005)) (node (node (lf 1253401) (lf 123155503644696) (lf 1253401) (lf 1253401)) (lf 1499191) (lf 51132995510293) (lf 141303419314353)) (node (node (lf 10805829787) (lf 1835104) (lf 10805829787) (lf 10805829787)) (lf 11658900734477227884572) (lf 68725987057749) (lf 141303956250849)) (node (lf 100617059360931) (lf 47834058006599) (lf 7315677253) (lf 3195179))) (node (node (node (lf 82814444134824463330082835) (lf 3244397) (lf 82814444134824463330082835) (lf 82814444134824463330082835)) (lf 11879702695) (lf 5436465223) (lf 62129856929895)) (node (node (lf 7969822190145161576596) (lf 126455112319016) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 31339772813337) (lf 188022327492678) (lf 2072757)) (node (node (lf 123705863938201) (lf 139651399532616) (lf 123705863938201) (lf 123705863938201)) (lf 69823216705583) (lf 139103053766813) (lf 3482023)) (node (lf 101716705222823) (lf 1035941177416278210) (lf 130857454854342) (lf 3178809))) (node (node (node (lf 86321931657363) (lf 3539315) (lf 86321931657363) (lf 86321931657363)) (lf 97318524526761) (lf 62128917192783) (lf 132507192090855)) (node (node (lf 120407194820755) (lf 131953475846196) (lf 120407194820755) (lf 120407194820755)) (lf 136901614280857) (lf 136903762043033) (lf 141303956054201)) (node (node (lf 2751766563) (lf 138552827412566) (lf 2751766563) (lf 2751766563)) (lf 1144019321196232862) (lf 17114554583) (lf 3260687)) (node (lf 58827831861283) (lf 128107668906183) (lf 1117024664621465768) (lf 3211591)))) (node (node (node (node (lf 145140367032329) (lf 3424599) (lf 145140367032329) (lf 145140367032329)) (lf 7315234859) (lf 129206375243971) (lf 7584194667)) (node (node (lf 100615582834835) (lf 3408255) (lf 100615582834835) (lf 100615582834835)) (lf 33538661834789) (lf 5704933443) (lf 1974385)) (node (node (lf 14832378013) (lf 117660227125306) (lf 14832378013) (lf 14832378013)) (lf 855787295844155546) (lf 14698504347) (lf 17249067247)) (node (node (lf 56628003266595) (lf 136355146301546) (lf 56628003266595) (lf 56628003266595)) (lf 5704884293) (lf 15101206689) (lf 3391779))) (node (node (node (lf 1695903) (lf 3457381) (lf 1695903) (lf 1695903)) (lf 15906349229) (lf 7315628109) (lf 132507057873101)) (node (node (lf 10330428896601853558792) (lf 136349643374616) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 11437260579666835947558) (lf 12544200348022960848916) (lf 8892402629997261095088)) (node (node (lf 10671579287) (lf 2031736) (lf 10671579287) (lf 10671579287)) (lf 139100906021021) (lf 68725718556749) (lf 1157564758855909600)) (node (lf 819750800968704162) (lf 56630687948871) (lf 195720318304324) (lf 3309873))) (node (node (node (lf 84672462880915) (lf 3285391) (lf 84672462880915) (lf 84672462880915)) (lf 12819226795) (lf 7449731143) (lf 62129856897103)) (node (node (lf 1269787) (lf 138549740404776) (lf 1269787) (lf 1269787)) (lf 31339638497305) (lf 1540278906820018198) (lf 3080313)) (node (node (lf 2617548835) (lf 126458065109076) (lf 2617548835) (lf 2617548835)) (lf 11732412989545260630046) (lf 9298154428528259072156) (lf 3178761)) (node (lf 128104984289445) (lf 44535120453701) (lf 130857387475110) (lf 3522875))) (node (node (node (lf 117108525670547) (lf 3424633) (lf 117108525670547) (lf 117108525670547)) (lf 97318457409704) (lf 62128917192777) (lf 140203907735783)) (node (node (lf 981871590655615122) (lf 102266795671606) (lf 981871590655615122) (lf 981871590655615122)) (lf 1116994424628740248) (lf 136904298930377) (lf 208915598770268)) (node (node (lf 3020234789) (lf 131956025983066) (lf 3020234789) (lf 3020234789)) (lf 5033730115) (lf 17114521807) (lf 3195157)) (node (lf 96218878664867) (lf 128107668906181) (lf 1925227) (lf 3457353)))) (node (node (node (node (lf 13423149193) (lf 3391835) (lf 13423149193) (lf 13423149193)) (lf 4094009381) (lf 129207314800843) (lf 7315742765)) (node (node (lf 118209782161559) (lf 92369177608216) (lf 118209782161559) (lf 118209782161559)) (lf 11363464596172608782356) (lf 5839151123) (lf 1657386792527724592)) (node (node (lf 8117414157133615939732) (lf 131953878499386) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 33539064504365) (lf 68725987057755) (lf 140754603065534)) (node (node (lf 10847144907794660253730) (lf 138554572243056) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 117111747289283) (lf 876643) (lf 3227943))) (node (node (node (lf 1543675923) (lf 3408231) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 14027432133) (lf 139104396091597)) (node (node (lf 101715631349911) (lf 100066832859176) (lf 101715631349911) (lf 101715631349911)) (lf 105015642742935) (lf 14564368533) (lf 811091)) (node (node (lf 1302679) (lf 117661166649416) (lf 1302679) (lf 1302679)) (lf 1135011022429913260) (lf 123709890978005) (lf 3195139)) (node (lf 1384489) (lf 118210990497987) (lf 1892455) (lf 3473717))) (node (node (node (lf 29139004465171) (lf 3441009) (lf 29139004465171) (lf 29139004465171)) (lf 16040583343) (lf 13893198023) (lf 69826438324327)) (node (node (lf 10404224882845128286226) (lf 1474612) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11511308765289750265880) (lf 123709622509781) (lf 25233924152)) (node (node (lf 6644129827) (lf 138552693194836) (lf 6644129827) (lf 6644129827)) (lf 140200551866551) (lf 17114603739) (lf 3195149)) (node (lf 101716705222793) (lf 1477224663142154248) (lf 136904835915977) (lf 3277119))) (node (node (node (lf 810733705035423890) (lf 3539321) (lf 810733705035423890) (lf 810733705035423890)) (lf 3691421747) (lf 123709085573321) (lf 140203907735727)) (node (node (lf 4093878299) (lf 117659958689846) (lf 4093878299) (lf 4093878299)) (lf 34638710399019) (lf 9150593986187843240136) (lf 17249050861)) (node (node (lf 95119098552483) (lf 126458870415456) (lf 95119098552483) (lf 95119098552483)) (lf 13356277955) (lf 1144037465017401502) (lf 3277079)) (node (lf 129204227498147) (lf 7969930299079227113608) (lf 13355938164705535475786) (lf 3342667))))) (node (node (node (node (node (lf 1335443) (lf 3375445) (lf 1335443) (lf 1335443)) (lf 129205167022243) (lf 1663051) (lf 130307900137643)) (node (node (lf 47830836387863) (lf 3416479) (lf 47830836387863) (lf 47830836387863)) (lf 3691405347) (lf 132506252353741) (lf 140203773485231)) (node (node (lf 6241624093) (lf 131953610063926) (lf 6241624093) (lf 6241624093)) (lf 11584834534455804051482) (lf 1558296054712647754) (lf 1153060608667254972)) (node (node (lf 98967590576290) (lf 139653010145376) (lf 98967590576290) (lf 98967590576290)) (lf 4899512387) (lf 193520556703776) (lf 3195163))) (node (node (node (lf 1679517) (lf 3408225) (lf 1679517) (lf 1679517)) (lf 12684992683) (lf 5167996997) (lf 7584194605)) (node (node (lf 963857191877664914) (lf 109961363914776) (lf 963857191877664914) (lf 963857191877664914)) (lf 12685058213) (lf 51132995625029) (lf 141303419347153)) (node (node (lf 2080595991) (lf 1736788) (lf 2080595991) (lf 2080595991)) (lf 68723570810925) (lf 68725718605901) (lf 141304358969569)) (node (lf 100617059377319) (lf 116561924391109) (lf 6913024035) (lf 3457321))) (node (node (node (lf 3422740499) (lf 3441003) (lf 3422740499) (lf 3422740499)) (lf 7449468967) (lf 8707854109071898132676) (lf 1135037413930401964)) (node (node (lf 101715631349897) (lf 117659019165736) (lf 101715631349897) (lf 101715631349897)) (lf 104465886920854) (lf 990910679573102740) (lf 2040021)) (node (node (lf 1297089471455674396) (lf 131954818023496) (lf 1297089471455674396) (lf 1297089471455674396)) (lf 34638576148527) (lf 139103053766869) (lf 3350935)) (node (lf 10920724715757726105608) (lf 127008023044291) (lf 131407277777063) (lf 3424567))) (node (node (node (lf 46732801187861) (lf 3424627) (lf 46732801187861) (lf 46732801187861)) (lf 1369121227842879528) (lf 1958095) (lf 110620845065368920025317422)) (node (node (lf 120407060603027) (lf 123157382692916) (lf 120407060603027) (lf 120407060603027)) (lf 136901614297257) (lf 123709622509721) (lf 16712016057)) (node (node (lf 93469629776035) (lf 128657222615126) (lf 93469629776035) (lf 93469629776035)) (lf 860289795624386718) (lf 17114603727) (lf 3162383)) (node (lf 8560118009301034123400) (lf 119311039013063) (lf 132506789159081) (lf 3195205)))) (node (node (node (node (lf 40134926082057) (lf 3490133) (lf 40134926082057) (lf 40134926082057)) (lf 1053944579064422562) (lf 12175328513094859710530) (lf 129758144315562)) (node (node (lf 47832447049751) (lf 3539325) (lf 47832447049751) (lf 47832447049751)) (lf 1482805) (lf 1080987069898670280) (lf 9372026984762365821102)) (node (node (lf 14832345243) (lf 1523770) (lf 14832345243) (lf 14832345243)) (lf 105015911211163) (lf 14832853195) (lf 25636626494)) (node (node (lf 56627600613411) (lf 138553901154406) (lf 56627600613411) (lf 56627600613411)) (lf 46734412161093) (lf 15101272273) (lf 3211553))) (node (node (node (lf 647199) (lf 3375461) (lf 647199) (lf 647199)) (lf 15906250925) (lf 7315529805) (lf 8389500973)) (node (node (lf 18143619768341) (lf 126454038577176) (lf 18143619768341) (lf 18143619768341)) (lf 31339772698647) (lf 1531274456545771588) (lf 141303419117745)) (node (node (lf 10805829783) (lf 1884262) (lf 10805829783) (lf 10805829783)) (lf 103916399665325) (lf 53332555767837) (lf 1157564759124410608)) (node (lf 127005338427555) (lf 56630151028807) (lf 7315677221) (lf 3309867))) (node (node (node (lf 10134659219) (lf 3309933) (lf 10134659219) (lf 10134659219)) (lf 12819243183) (lf 7449747535) (lf 69826572574827)) (node (node (lf 7969822186296669536392) (lf 128654135607336) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 66524279136309) (lf 188022327492630) (lf 1745077)) (node (node (lf 88521290514584) (lf 117661971955796) (lf 88521290514584) (lf 88521290514584)) (lf 69823216705567) (lf 139103322218701) (lf 3514795)) (node (lf 97318121824393) (lf 1035945575865450695) (lf 130857454854310) (lf 3359035))) (node (node (node (lf 99516071190675) (lf 3252619) (lf 99516071190675) (lf 99516071190675)) (lf 132503030849709) (lf 53331750395977) (lf 140203907735787)) (node (node (lf 120409073901723) (lf 136351522422836) (lf 120409073901723) (lf 120409073901723)) (lf 136901614182553) (lf 123709622493385) (lf 1153058409375531192)) (node (node (lf 29140078338083) (lf 139652339056726) (lf 29140078338083) (lf 29140078338083)) (lf 1144019320927797406) (lf 14698602655) (lf 3293455)) (node (lf 10994520702001000833058) (lf 119310502125705) (lf 1080992019110232232) (lf 3342663)))) (node (node (node (node (lf 110512261243017) (lf 3473751) (lf 110512261243017) (lf 110512261243017)) (lf 3288703013) (lf 129207314784459) (lf 68727060930667)) (node (node (lf 118207768879251) (lf 3441023) (lf 118207768879251) (lf 118207768879251)) (lf 33538661834773) (lf 5704933395) (lf 1657386792662171728)) (node (node (lf 12684861589) (lf 123157785346106) (lf 12684861589) (lf 12684861589)) (lf 103366643761306) (lf 120960977551514) (lf 141304358887615)) (node (node (lf 56628540137507) (lf 138554169589866) (lf 56628540137507) (lf 56628540137507)) (lf 11953868503918762827842) (lf 17248821409) (lf 3178789))) (node (node (node (lf 1695919) (lf 3506533) (lf 1695919) (lf 1695919)) (lf 8707709976289488486564) (lf 14027432139) (lf 132507057873069)) (node (node (lf 84122774184073) (lf 138548666662936) (lf 84122774184073) (lf 84122774184073)) (lf 11437260579666835947542) (lf 1531274456545656852) (lf 9445818464107209818288)) (node (node (lf 12819095707) (lf 2064508) (lf 12819095707) (lf 12819095707)) (lf 139100905971885) (lf 68725718556701) (lf 1157563659344281824)) (node (lf 1035923583082487970) (lf 12027664488512367419458) (lf 195720318304292) (lf 3375413))) (node (node (node (lf 1220629) (lf 3309935) (lf 1220629) (lf 1220629)) (lf 16040452267) (lf 14027448523) (lf 62129856897071)) (node (node (lf 50031738724379) (lf 139649252048936) (lf 50031738724379) (lf 50031738724379)) (lf 66524279119913) (lf 14564384967) (lf 25233924152)) (node (node (lf 2885984291) (lf 128657088397396) (lf 2885984291) (lf 2885984291)) (lf 11732696719070832476190) (lf 9298167940976408625308) (lf 3211529)) (node (lf 101716168319113) (lf 44535120437257) (lf 136905372803303) (lf 3178813))) (node (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (lf 131953275027628) (lf 12396644407632502292552) (lf 132507192058063)) (node (node (lf 1286173) (lf 1490998) (lf 1286173) (lf 1286173)) (lf 1116994424628641944) (lf 123709622395033) (lf 208915598770236)) (node (node (lf 3557105701) (lf 136354072559706) (lf 3557105701) (lf 3557105701)) (lf 5570601027) (lf 17114521759) (lf 3227925)) (node (lf 102816082665643) (lf 128106595131529) (lf 59930565173291) (lf 3162443)))) (node (node (node (node (lf 630813) (lf 3440987) (lf 630813) (lf 630813)) (lf 7315234853) (lf 129207314768067) (lf 68726792478797)) (node (node (lf 118208171532435) (lf 98966247473176) (lf 118208171532435) (lf 118208171532435)) (lf 11363446580124630417428) (lf 6107586627) (lf 141303419363561)) (node (node (lf 1302559) (lf 136351925076026) (lf 1302559) (lf 1302559)) (lf 33539064504349) (lf 53332555816989) (lf 141304359002361)) (node (node (lf 10847144912193109418018) (lf 139654083887216) (lf 10847144912193109418018) (lf 10847144912193109418018)) (lf 117111747322053) (lf 811075) (lf 3309863))) (node (node (node (lf 1812111379) (lf 3424615) (lf 1812111379) (lf 1812111379)) (lf 7449485359) (lf 15906513101) (lf 139104396091565)) (node (node (lf 119307817394327) (lf 102265856147496) (lf 119307817394327) (lf 119307817394327)) (lf 104465954168998) (lf 14832804037) (lf 811059)) (node (node (lf 1564831) (lf 119860189937736) (lf 1564831) (lf 1564831)) (lf 1135011022429913244) (lf 123709890977997) (lf 3219847)) (node (lf 26940786663461) (lf 127007083520195) (lf 1612349146651181126) (lf 3506485))) (node (node (node (lf 46732801122323) (lf 3457393) (lf 46732801122323) (lf 46732801122323)) (lf 8781505959783715651750) (lf 1695947) (lf 69826438324303)) (node (node (lf 10404368998033204142098) (lf 109963242962996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101717107974313) (lf 119311441764553) (lf 17249018089)) (node (node (lf 87650737709102135901454371) (lf 139652204838996) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 140200551866543) (lf 15101288607) (lf 3244301)) (node (lf 6789194545579406164104) (lf 1477224663142137864) (lf 136904835915945) (lf 3309887))) (node (node (node (lf 954862087519248530) (lf 3187075) (lf 954862087519248530) (lf 954862087519248530)) (lf 3959857203) (lf 132505178595529) (lf 140203773485287)) (node (node (lf 6241361947) (lf 119858981978166) (lf 6241361947) (lf 6241361947)) (lf 33539064487979) (lf 9150593986187843240088) (lf 17249050845)) (node (node (lf 99517145063587) (lf 128657893703776) (lf 99517145063587) (lf 99517145063587)) (lf 13624713411) (lf 1144034166482518174) (lf 3326231)) (node (lf 129205167038635) (lf 8560226109437932765320) (lf 13355938164705535475754) (lf 3178833))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x23dc4d3c2cf11b9 0x26ae04e84da9353 0x21c24d6c37f0c11 0x1b0c36b88631126) (w 0x26c63a58888935f 0x1da401849b38dea 0x1cf44408768936b 0x6644dbc0050062)) (q (w 0x10641c14199832e 0x26e61c989408833 0xaa4ddc34b0e19 0x1ffa31cc63b0c72) (w 0x26fe3fb89bd90fe 0x27063a988710da9 0x26f43b349c39022 0x271644987c2937b))) (q (q (w 0x21fc3ad49c790e2 0x144e4c0230e72 0x17c4e6c0671397 0x274620f860e939f) (w 0x170239cc7390009 0x1cfc3ae49d38c9a 0x1da44ebc02313ab 0x276e0b4816693b3)) (q (w 0x184411a843b0055 0xcd431c49dd8c16 0x27862a5802a93bf 0x272600281791391) (w 0xe24f1c753100d 0x279e2b989e58ae2 0x20424dcc9b912a5 0x64c15a49e393c6)))) (q (q (q (w 0x27ae04482b693d3 0x16d44f6c74d1069 0x21024f8c87913df 0x2340cc49f390c2) (w 0x221c4394199811e 0xe24fbc83113eb 0xc524fcc36106be 0x10ec28b49fb83ee)) (q (w 0x27fe326897c93fb 0xe2302c59d0c09 0x224c4214a0184ba 0x17f2501c8831087) (w 0x17fa502c59d0c32 0x1842503c59d0c2a 0x119401c4a09840e 0x11945004a0b8d16))) (q (q (w 0x1cf42cf8004941b 0x124c361473f8e7e 0x28462cd85b6941f 0x20ea509c3930b71) (w 0xc8414d4a159126 0x27d43dc4a1784fe 0x136a50cc6db13eb 0xed426644df89be)) (q (w 0x287643c86dc9437 0x137a50fc8310b71 0x21c436e4a218786 0x1f3a512c7531447) (w 0x21bc3ce47cf8ea6 0x289e2cd85b88f3b 0x1b6c43987491062 0x28ae28e86f89453))))) (q (q (q (q (w 0x217643a887710b9 0x21c2516c9f70db5 0x224c4484a2f942a 0x1ef2519c8711463) (w 0x221c4044a3593da 0x1efa3f9c7f3146f 0x20323dfc80f105a 0x12cc51cc83510c2)) (q (w 0x287e3a48a1e9477 0xb0a51ec74f101d 0x28cc36c4a3f85be 0x290e33e80389483) (w 0x1d24522c8730db1 0x1d443e04a479012 0x292650c829a8f83 0x71a525c7491079))) (q (q (w 0x1e863e187530f42 0x21cc3e1c8871109 0x293e36e86f9149b 0x218a528c6750e39) (w 0x294e36187b71126 0x12ca3d3c74d0f4d 0x22443874a558922 0x19643854a578ea6)) (q (w 0x133422a870a94b3 0x2976519870e94b7 0x188c5084a5f8db2 0x1e1e440878694c3) (w 0x1b5a531c13f06dd 0x1e12532c74b10ea 0x1d2c43a478590fe 0x1e0e416878294cf)))) (q (q (q (w 0x20c2534c63f0055 0x29043854a6b910e 0x1ee644387b89483 0x29b63a7887b0db1) (w 0x1c2a3ebc7d70659 0xea42df4a6f889e 0x1be43a7888c94e3 0x1d2c414474f901e)) (q (w 0x29ce12c8038901f 0x224251fc1ab147d 0xf0c2e64a759382 0x29e61ae831294ef) (w 0x170253dc1ab0b9d 0x170a53ec59b0ca6 0x166c2df4a7f8b36 0x202a541c6531503))) (q (q (w 0x26c43dd4a859362 0x18f631e8a68950f 0x22443a9882f0b71 0x2a2654386f894d3) (w 0x1e92545ca31105d 0x198c38547a590ee 0x1d463a887a8951b 0x288c3a9883b14fd)) (q (w 0x2a3e07883188f53 0x1bd2548c27d053d 0x1b042594a938c46 0x2a5e24c8508952b) (w 0x1fc641d88930fe1 0x161a54cca8b0e15 0xc841834a9b88ea 0xc43a38770953b)))))) (q (q (q (q (q (w 0x1dc631186f68e8f 0x168c54fc3b10b7d 0x1db442a87dc9543 0x2a8e01883550fbb) (w 0x2042552ca15105d 0x278c26648119126 0x205643b8814954f 0x1c4a554ca311105)) (q (w 0x20bc32987531122 0x1d3441a85b88e27 0x28dc439474d901a 0x2aae1d485d4906b) (w 0x2902556c18b0ba9 0x19dc2e64aaf8c96 0x1fd643087f49563 0x1b52559ca750e1d))) (q (q (w 0x2ade3a48ab590e6 0x1ac255cc4b31012 0x1b5255dc6bb04a2 0x17642e74abd93ee) (w 0x2b0627084da957f 0x1732561c6bd1425 0x15344f04ac58782 0x2b1e33c86b893c3)) (q (w 0x6d2564c4410749 0x2b2e2e685d10cf2 0x173a558c3c91561 0x2b3e33c8acd835e) (w 0xcf2568c1ab03cd 0xe9219ec33f004a 0x1fda19fc37f0872 0x10244e547f790fe)))) (q (q (q (w 0x208c42b440b8816 0x2b4e01886670ede 0x28e62da8a39095d 0x1bd455bcab71109) (w 0x2b5e4d9883295ab 0x2b6e1c98ad98b6a 0x2b7643d8a3d0961 0x133256fc6190de9)) (q (w 0x1cec39c4ae18762 0x1cee51d85b48e73 0x16d2571cabd0b69 0x1942584ae58726) (w 0x21d2574c49115cf 0xb6436c4aeb9366 0x1d6e3ad802295db 0x20ea577c1ab058d))) (q (q (w 0x19452a49c19382 0x2bce04482b895e3 0x1cf24ecc9d90061 0x18542da473d9102) (w 0x1b0a57bc59d15eb 0x186437b4af9850a 0x186c1ca85b495f7 0x125c4e5461b8b3a)) (q (w 0x170a57ec52f092a 0x14b437a4aff8326 0x2c0e24d87389603 0x17021c8c3910b69) (w 0x11d434e4b058cba 0x2c2623a8696960f 0x1a624d8c9b11065 0x26c457d41bf837e))))) (q (q (q (q (w 0x1d2c41985b69617 0x193c3854b0d9112 0x2c4632e85be961f 0x16da589c82f0b6d) (w 0x20c42db4b158b3a 0x20c636c88730e92 0x175258bc1b10ba1 0x12444d74b198362)) (q (w 0x2c7655e85b69637 0x12c20a1c1430b0d 0x2af45094b1f8922 0x2c8e1a2870e9643) (w 0x16fa592c8110f6d 0x12442574b278c96 0x2cae1c984ae9653 0x2062592cb250539))) (q (q (w 0x133a536c4cf14da 0x20444384b2d8112 0x2cc60bb829e965f 0x21d2553caa7163d) (w 0x278c257480f901e 0x12441d88393099a 0x204c443886490eb 0x1d4c43186c29667)) (q (w 0x206441687c88ea7 0x166c0cb85c08f93 0x2cde04e80d0966b 0x19456ecadd0db5) (w 0x2cee43b883e9673 0x21dc3e34b3d912e 0x170452588648f8f 0x160a525c1930d86)))) (q (q (q (w 0x19414f4b3f88ea 0x2cfc40786d49683 0x2d1630985b49687 0x20263a488091655) (w 0x20fc3a588970e15 0x20fe329870a8e97 0x28425a3ca750e15 0x1ec17b4b4982ee)) (q (w 0x274560407b85e6 0x2b061d48b2685ef 0x2c9e32685a30b7d 0x1be45a5c7c3104d) (w 0x194c5a34b4d8b0a 0x29965328888969f 0x1c2a5a8caeb0dad 0x2d5637a8b539552))) (q (q (w 0x21625abc6910c11 0x1a5c44888599126 0x2bfe2cd8afe9123 0x1b5c5acc62315d5) (w 0x1d2444286f496b7 0x2d7619086f88e93 0xa6a5afc8890df1 0x2042694a899512)) (q (w 0x2d8e31185b496c3 0x1bd2501ca030bfd 0x20b44154b658c2e 0x2d9e32e8b469057) (w 0x1db442a87910289 0x21042df4b698062 0x133440b884190c2 0x1b525b6c3b116d7))))))) (q (q (q (q (q (q (w 0x1dac0184b5996b2 0xadc0cc82b48ed7 0x1b54404887296df 0x2dc630a8b149013) (w 0x12ba5b9c3b11501 0xf6241ac6d5106a 0x217a5bac3b108ea 0x289441d485f90c2)) (q (w 0x28961c983d890c3 0xe4c25b4b7788ea 0x2dee311869696f3 0x16123e5c7e30f95) (w 0x210444c4b7d8202 0x20ce43b88329083 0x202a586cb0d0de9 0xe4c4d9c4af1366))) (q (q (w 0x202e43b880a96ff 0x2c7a5bfc62316fd 0x189c2db4b81815e 0x1d363a684ae9707) (w 0x1df25c2c27f0535 0xc4048876d10aa 0x214e43f88528efb 0x2cce3618b330999)) (q (w 0x2a962df8aa50b69 0x21a25c3c37f0845 0x21fc3b349ef93de 0x166c2ce89888ecf) (w 0x2e2e2bb80389713 0x27be1c989ef141d 0x283e13f827d11e9 0x2caa5c6c3630071)))) (q (q (q (w 0x2e464928b8f8926 0x2e4e2bb85750071 0x2e56138867d0d71 0x1c725cbc3931249) (w 0x2e6e33e8b9986be 0x218e449886315f1 0x1b0a57cc3d50b05 0x124c51c486590ca)) (q (w 0x10fc2454a398726 0x193430b8696973b 0x4fc1b64b9f88ea 0x9c014833a9743) (w 0x7640eb84049747 0x153c2a8802a83af 0x15461ad8a0c8a9f 0x2e9635f88410e19))) (q (q (w 0x1c3a5d3c8911375 0x2df437c4ba986a6 0x2df644488290a66 0xec436a8b2f09a5) (w 0xdac01983689757 0x9c012864486d3 0x19160d882c686d7 0xafa5d6c9bb11ed)) (q (w 0x167c1cb4baf8356 0x190a5d8c5b70b76 0x2772320c6410052 0x190e18c8311021a) (w 0x25425d9c59b0b81 0x216441d4bb58932 0x11a41fe483b8d2e 0x62c0ef48598752))))) (q (q (q (q (w 0x26f40184bb784c2 0x197438549bd88f2 0x17a427486ee9773 0xc43ee83569777) (w 0x1bda1abc6550cae 0x1bda32ac887110a 0x147437a47dd9552 0x5c27d80d0977b)) (q (w 0x2f060b28310977f 0x3225e1c44f0d39 0x58c0c34bc5802e 0x144085807e978f) (w 0x17a427d86ee9793 0x2f3630a89569797 0xc423f3c8810fcd 0x8ec15a4bcf840a))) (q (q (w 0x22043d98267047a 0x1fa25e8c0230eba 0x27543d947e990de 0x124eac2670046) (w 0x1f24269473d8e7a 0x9f404482cd0572 0x11d4448870a8f93 0x1acc21f86b89123)) (q (w 0x2f5628e895097a7 0x1dc25ebc6170ded 0x16d2442c887110a 0x12642664bd98d7a) (w 0x8c411876297b7 0x2f76082829c8ec7 0x2f7e12482470569 0xca419385310045)))) (q (q (q (w 0x1be25f0c6f70dea 0x2f962998be38652 0xc25f3c2290415 0x41437c47678ece) (w 0x2fae0ff831097d3 0x2fb631a86370055 0xc4a5f7c499129d 0x19544394bf18272)) (q (w 0x2fce0fb825e8cab 0x2f84310861f0045 0xc43b488810eba 0x21123aecbe50cbe) (w 0x21dc3dd4769910e 0x21163fb840c8f77 0x1b625f0c01701a5 0xb344f546558caa))) (q (q (w 0x2fde00b840297eb 0x2fe620e86810c11 0x2fee233845b0d71 0x155c5fec0290685) (w 0x88c13b4bff8236 0x2e1e21c8b869803 0x2efa5e3c225178d 0xbbc5e54bbf85de)) (q (w 0x300e3268aa09797 0x2a9259cc2d91671 0x188c5864aa58b36 0xd5e3298356961b) (w 0x124f7c59d13dd 0x1d0c00247418e82 0x163a280048e87 0x8a3a2c7610045)))))) (q (q (q (q (q (w 0x1d94011475f8ebe 0x1d863b680308047 0x132018c76f0061 0x1e4c0af404d8ee6) (w 0x57e3ca815e8ecb 0x1b0a251c8050945 0x219c361476d90d2 0x1dce43586c28edf)) (q (w 0x2062361c86d0d85 0x20b40264793905a 0x1e563f187d4809b 0x1d923eac8931035) (w 0x221c3e847659126 0x1f8e443881c8fa3 0x21920afc88702bd 0x21dc3b74805910e))) (q (q (w 0x1eae43f87aa8edf 0x1dd23edc87f0fb5 0x22043d647759102 0x1fe644087f88f5b) (w 0x1d6240cc8811095 0x21bc3bb475990de 0x1dee437877a8eef 0x1d023ccc86f0f31)) (q (w 0x21bc251474190de 0x1fee42a87fa8947 0x1d823a2c8550e89 0x208c3a1476190aa) (w 0xc641180308e87 0x123bfc7e10efd 0x1f8401140058fc2 0x1f861258c008047)))) (q (q (q (w 0x184240dc1751421 0xe0a40ec6090452 0x20740154823883e 0x285a416c50f0a92) (w 0x2074324484b82ee 0x132c15c48558c12 0x219601380f28997 0x212c433ca870ded)) (q (w 0x17ca434c3210c46 0x21ae2e785d507da 0xb02436c2230c15 0x1514416486f8142) (w 0x21de42588d8905b 0x25fa43fc2530071 0x4f4055488193fe 0x224e09e80a6910f))) (q (q (w 0x27fe34f86a30c11 0x1a44600c0330af9 0x2bfc4864c0588ce 0x1c3a57fc8d71322) (w 0x18644c94c078696 0x16742da4c098c46 0x303630c85b49817 0x302c4cc4c0f9712)) (q (w 0x304e09c80f29823 0x241260ac64d0bf9 0x305e6038907161e 0x304460cc6191331) (w 0x306e60388f69823 0x243a60ec34b11ed 0x29426d4c1f9836 0x2c162d18b049843))))) (q (q (q (q (w 0x123a611c46307a1 0x4f4054448f88b6 0x30962ec85cc8153 0x117c308881d0411) (w 0x2fb4304481d806e 0x81c5f6860a984f 0x30ae0d785d49853 0x30b612b825b02cd)) (q (w 0x30be4c3851d12f5 0x30c616d800f0391 0x2272619c6191209 0x228261ac2d305a2) (w 0x30d661a88bd05b6 0x190a61bc08909a5 0x118c2014c39840e 0x7e43064c3b88b6))) (q (q (w 0x30fe14282b4987b 0x22ee45d82cf1179 0x22ec16882d711b1 0x299c620c6d71177) (w 0xb5c46e4c43912e 0x12642674c459182 0x31262d089b6988f 0x3122625c7871369)) (q (w 0x166c4b24c498b3e 0x313e2cd8804989b 0x12ba628c59b12a9 0x31562958c53872a) (w 0x17c18e87390eb6 0x2e142cf85a100ce 0x28dc3dc8805053e 0x143f74c5784fe)))) (q (q (q (w 0x316e2288c598772 0x51420787fb0f21 0x1e463a287908ff7 0x17c62c4c5d828a) (w 0x166c2578b1f0726 0x225262cc5a10b3e 0x1daa62fcc07100a 0x168462d4c618ef6)) (q (w 0x3e406e4c638b36 0x1e2207cc123008a 0x374632c2810e82 0x133c6318127100a) (w 0x312c06e4c67899a 0x31a613f88049897 0x1f8c2848c670a0d 0x31ae022850c98cf))) (q (q (w 0x24e2636c7770ebd 0x31c644a8c6f8e1e 0x2012639c0af0b09 0xb5c36b4c758b3a) (w 0xd3c1a689d898ef 0x98e131869a98f3 0x1a6e49786531265 0x1c2a63dc4650795)) (q (w 0xd2c15b4c7d912a 0x19428d84b098ff 0x320e34d870a9903 0x2512642c7f70eb5) (w 0x2c12643c99308ea 0x5cc14d4c898326 0x2741604c8b863a 0x119c09e857a991b)))))))) (q (q (q (q (q (q (q (w 0x160a647ca2114ee 0x63c4db4c9188de 0xd3c3874c938322 0x1b5c5198c06992b) (w 0x325e62286d69467 0x2146318802310a1 0x227264cc4a10e81 0x124c4934c9b80ca)) (q (w 0x2caa64fc805193b 0x22ca595c4930a36 0x14ac6484ca1967e 0x125424b87389947) (w 0x1af425585b8994b 0x322a653c29f0957 0x32a616b8c8b84fe 0x32ae297852b13ad))) (q (q (w 0x314a656c66d0b99 0x117c5c34caf8a42 0x32ce36289369963 0x2e1265ac1770b75) (w 0x24d265bc1771432 0x1b2c4934cb985ae 0x32f600783de9977 0x7c4184803f01bd)) (q (w 0x24da3c3c7870f5a 0x19c14e4cbf9976 0x133a660c27f063e 0x7f43054cc38922) (w 0x33160bb88c083fb 0x24ca663c59d12cd 0x16ea664c9310c9e 0x1b6449a4ccb8726)))) (q (q (q (w 0x29bc2c14ccd94ce 0x12541c484ae999f 0x125c02f8adc8713 0x5dc6538c5699a3) (w 0x21cc3dc8a6b04fe 0x1b1446089350db2 0xe24668874098af 0x1dac4da875b1956)) (q (w 0xe5425b4cd38ece 0x1d9c4da875b1956 0x21cc51b8cd299ab 0x91c0e14cd38db2) (w 0x2b0c257423f847e 0x67c0e14ac38726 0x33662ce899499af 0x265266dc3930965))) (q (q (w 0xf2401c4cdd8c9e 0x13ac1e184da99bf 0x338e2b5803899c3 0x339662b86c51971) (w 0x234a670c09d19c1 0x1b1462b8ce5188a 0x2c4e3a98b1298af 0x71a672c49112dd)) (q (w 0x32fa0e3c18f0026 0x22543874c5798ae 0x49c3c480de997f 0x59410441278e82) (w 0x125424b873c8f13 0x315e62b893699cf 0x33a64c0864f12fd 0x1cfa62bcc571259))))) (q (q (q (q (w 0xf0c2ea473f8b42 0x1d6c1c4873c99d7 0x33b62ec8a768713 0x26d262bcc5711b9) (w 0xe2666787670712 0x322c14e816b00be 0x9fc1908b851982 0x1eec405834d069e)) (q (w 0x20ac4418a311112 0x32e42968b5d111a 0x37c0f8830899df 0x1d4c3c287ab0b52) (w 0x12a43ad875f0e82 0xa7421a816b00be 0x1bdc6548b851982 0x1f0c3dc87d116ba))) (q (q (w 0x9fc190887310e2 0x260c16b86d705ae 0xd341a7850319de 0x14b455b8b5c8b53) (w 0x16a62d488cb11a6 0x2224677c7bb1095 0x14b4679cb5d19e3 0x1cfc255876e99eb)) (q (w 0x17c4198ccf136a 0x9fc19081770542 0x22243dd834d069e 0x223441588831462) (w 0xe22255c52d16ba 0x17c518817102f2 0x9fc5c28cc1053a 0x339a1c4c34d069e)))) (q (q (q (w 0x2b9c1508cf782e2 0x26d43e682dd00ca 0x1b4c13f8ccf0ece 0x28c441584ab0712) (w 0x220c446880b0f76 0xc842968b5d1112 0xb761a6834b069e 0xe2627d85dd0ddd)) (q (w 0x315c2d482dd1259 0x125c02f84b085bb 0x16a603382a08957 0x2d743e6ca571105) (w 0xa8267dc52d19f3 0x33bc44b4cfd80be 0x33ec4964cff8e1e 0xb7649c8c5705ba))) (q (q (w 0x1d1401f878b01bd 0x33ee13f8c8b053a 0x9a4000817719ad 0x1e2c546865901be) (w 0x1d143cd87b3136a 0x1142674cd793ae 0x1d743854045893a 0x1d8c18487af03e2)) (q (w 0x2e146458cfb02d6 0xd341a7827f0642 0x1f4c5ae853117ca 0x335c1844c8b912e) (w 0x140c13f860b03d6 0x184c1a6834b069e 0x225c385864b0fa6 0x1c2c3ae89950c5e)))))) (q (q (q (q (q (w 0x2f941a6834f0db2 0xc8437b8b5d0a62 0x21f43de87a7112e 0x33bc2818c8b0f82) (w 0x1dbc2fd83088f7b 0x1e1c0358043007e 0x17ee3b089b50ef2 0x249a3c3ccf10f79)) (q (w 0x17dc0f847bd8d8e 0x14c462e85868fa7 0x1e1a43ecccf14de 0x21fc30547878f7a) (w 0xb7465c878698bb 0x4035478798ae 0x17ee3b085fb0ef2 0x21f64eb887d1369))) (q (q (w 0x322e01e849d099d 0x1e1e16e87bd0f0d 0x134c26680490121 0x32462988c908093) (w 0x1aa3c3c7871181 0xfc0354c6d98da 0x1d7c3bb81770542 0x2f9437b8531042a)) (q (w 0x1f0c13f832116ba 0x1eec3e88307060a 0xb543878897112a 0x230413f832119fe) (w 0xb7616e8c570f0e 0x14e43c3c7451041 0x24e416e892c8a73 0xb5c36389a285bb)))) (q (q (q (w 0x335e28e8cf89043 0x2d74677c51d1255 0x315c42587c1111e 0x33c6460892d05ba) (w 0x1fea5eac52d17a9 0x12bc2c285830856 0x17e41bd80d70ff7 0x1dbc283850908a6)) (q (w 0x202c1a7827f0926 0x20ac495870b124e 0x220c44687d51462 0x33ee5ea8b5d1112) (w 0x33ec3638cb919e1 0x33c416a82dd18ae 0x114c06d8c4899f7 0x28c428385090e16))) (q (q (w 0x2224441876f0faa 0x254c291849316ba 0x33ec4b889830d8e 0x9fc62b834f069a) (w 0x33ee67882d705ba 0x33e267fcaa916b9 0x335c4bb86c717aa 0x1c3c2918cfe92ef)) (q (w 0x25c44c186c712a6 0x315c16b8cfb12ee 0x25de4608cf105ba 0x1e343fd85ab0e71) (w 0x16142c181450896 0x35c06d80d906f6 0xb543b785070a12 0x261c13f8cf50926))))) (q (q (q (q (w 0x1f54444880b12f6 0x2d74446882b1106 0x30bc67940d9985e 0x3644af882111ae) (w 0x315c16e897711ae 0xb7621b848a81b3 0xc0c2298c490edd 0x1f54284850701b6)) (q (w 0x1bda181c8891106 0x16ae191844b8c5e 0x333c191842f13b1 0xd3c37c86f50b06) (w 0x4723c6c70f069a 0x36446e47fb80ea 0x20861428c7e81b3 0x26d24bbc62f1035))) (q (q (w 0x98a4bdc34f069a 0x1ee459842638cb6 0xc7c5ee4b3190e6 0x2cc65988c7697bb) (w 0x30fa5eec27f17b9 0x271e0c986d7138e 0x1f2617c0e70019 0xafa624c10b00a2)) (q (w 0x20405a4c57835a 0x31de0d985d4816b 0x161263fc41f0019 0x145a66bc587085a) (w 0x103c2864cf18272 0x33d606b850899e7 0x33e634086830071 0x29d449a4cfb8baa)))) (q (q (q (w 0x514239879099ff 0x5162c285830246 0x2c7a28fc51f19e9 0xe823c8c52f00ce) (w 0x145a67ac37d07c6 0x166c3b74d019826 0x34162ee8a769a07 0x542683c4910999)) (q (w 0x342606780d10222 0x160a3b8c3210ee1 0x1a62685cb5d1696 0x1332686c2650c56) (w 0x21045464d0f8936 0xa721d7c663075e 0x221444a4841950e 0x5dc67e873e910b))) (q (q (w 0x2216442870e950f 0x26420aec15d0fa5 0xeac68747d38b36 0x1d663ac875e8757) (w 0x1f9c4eb81751761 0xdfc21c83a099fb 0x2d2e5a586f49a23 0x2842689c52d1525)) (q (w 0x6fe53e8623037e 0x20544058b811985 0x18ae31586f69703 0x32443ad4d158646) (w 0x1be268bc82916fa 0x346e2998d19864a 0x34762df86bd0999 0x189465a4d1f8762))))))) (q (q (q (q (q (q (w 0xc7c2d44d21872a 0x8c40145a984fe 0x2012692c4771a47 0x193c3864d278b46) (w 0x31e469089269a53 0x196465b831f0d96 0x28c4654870f0e16 0x21cc4388a6b0f72)) (q (w 0x24d465c89330dae 0xe4c57b431f926e 0x348632d870c996f 0x217c34b4d2b869a) (w 0x34be4f6876c9a5b 0x2bdc698ca8b161d 0x15942b080389a67 0x34de3ff84769a6b))) (q (q (w 0x262218fc31f1181 0x34e63858b0f0ca6 0x12ca69dc3b11275 0x5dc5b84d3d8f7e) (w 0xe0422e83ca96e3 0xc7e659831e9a7f 0x336a6a0c73f0ea5 0x26d266dc49100ca)) (q (w 0x12444624d419a82 0x351651e87729a87 0x36e06d80d700d5 0x141a3cac795111d) (w 0x31e2447c8830faa 0x7126a3c5270a52 0x9941cb869d07ae 0x1740cf85fb0042)))) (q (q (q (w 0x1dac3f3873f0f3a 0x9fc15087a5136a 0x167c2d08cb50f76 0x17641981770b6e) (w 0xc0c06d843119e5 0x26d402e87750ff2 0x1f543e7888b10be 0x1eec13f82a11106)) (q (w 0x16dc2cf86bd196a 0x188c444883302ee 0xd341a5834f0642 0x194c587886905aa) (w 0x220c518870b0cb2 0x188c54385b680bb 0xd341a789b502ee 0xc8444487bb1066))) (q (q (w 0x28c4385865904fe 0x24cc3b8805d1106 0xc7c1908933110a 0x36e2488a6c80bb) (w 0x7c20e2c62311a1 0xa72109c1570426 0xc0e0328aed13ea 0x142218fc05d1181)) (q (w 0x19b42e745fb8926 0x1f9e2d189d28f4b 0x22160d582e703c9 0x1efe14e87bf0961) (w 0x27524e9c3210a46 0x874218823b020e 0x6fc37a86f70d32 0x217c50885b514fa))))) (q (q (q (q (w 0x22644198b3b0f86 0x166c3118897112a 0xb8c15f41bf8ca6 0x194c0df870a93eb) (w 0x16841408804837f 0x112e193844a94db 0x1dba4e4c1711391 0x16d2543c5a10502)) (q (w 0xd741884aed9a5e 0x1664099814e99e7 0x11dc67e8800829f 0x16746978b7099fb) (w 0x3526535885a9a5f 0x56e120815b03dd 0xae415a812b06ad 0x20bc50a89c50b82))) (q (q (w 0x9f42cd8b490326 0xc4c11383188483 0xc64113834286af 0x353640287c49a97) (w 0x22246a7c8330b69 0x354e24485989aa3 0x100a6aac37d07a1 0x3a428b4d578912)) (q (w 0x32062498c809ab3 0xcde19b83390055 0xce61d983b5136d 0x191a4dbc5e30809) (w 0x2c526adc027004a 0x4cc0a84b1582f2 0x357e22f85169abb 0x278e59689e315cd)))) (q (q (q (w 0x1d4c4414d618922 0xe541c689ca9ac7 0x5c46b3c0671acb 0x2cfa6b4c4ab02f2) (w 0x19fc38e4b4b9696 0x33c09781509ad7 0x2c94596412f81a6 0xa72592c49100ca)) (q (w 0x16844e5486790ce 0x1af42594d6d8b3e 0xa7c35e8d3c9adf 0x34f60bb83931426) (w 0x35c62cf85a10e71 0x1e5e652879702f5 0x20c26b9c1771061 0x35d616b81770b3a))) (q (q (w 0x28dc40285ad095d 0x35e63368cec9aef 0x35de3e18d770de9 0x182a6bdc499135d) (w 0x2f7c3864d7d840a 0x2adc37b4d7f86a2 0x41c0818b1e9b03 0x10ac2168b289b07)) (q (w 0x361e24984b09b0b 0x292a6c4c2d90605 0x1952525c64d0b46 0x1d4c4384d8b8636) (w 0x1d143ec832a9b1b 0x363e5978b2c8657 0x26ba6c8c08f099d 0x2adc37c4d938b3a)))))) (q (q (q (q (q (w 0x365e1ba840c9b2b 0x14d437a4d9988a6 0x36762cd8b329b37 0xcb619687450fb1) (w 0xd143ecc0d50625 0xada6cfc70f0a12 0x18aa042c353010a 0x94c105462b864e)) (q (w 0x10c437a4da18622 0x36963168cb51b47 0x1d9a6d3c4530a19 0x6d42ea4da98cbe) (w 0x36b667389b49b57 0x278a586c1771619 0xe343a049e38926 0x2cbe5978ae09b5f))) (q (q (w 0xc5a1d6c3ad0999 0xd7c18c4db18416 0x9741b74db3840a 0x36de10286109b6b) (w 0x32a6dcc2050631 0x14b45ae4dbb9aba 0x36fe0d485d29b7b 0x370624985230961)) (q (w 0x330a6e1c5230df1 0x35bc5724dc58112 0x113423d4d6f8726 0x37260db82c69b8f) (w 0xb1a6e5c2831009 0x9640db4dcd8316 0x374612782769b9f 0x18226e9c1250e1d)))) (q (q (q (w 0x139c26d4dd588ce 0x177c44244e7813a 0x10743388608910b 0x37662968b289baf) (w 0x426edc35d0e39 0x1abc0f44ddd8eaa 0x377e23483fe8d5f 0x37861c3859f0b71)) (q (w 0x284a6f1c65d0e19 0x34f60bb8d3d0d7e 0x18619480610545 0x1be26f2c0a3058d) (w 0x37342e04de78a52 0x37a604082c69b9b 0x34f26f5c3b117b5 0x29ea51dc3931476))) (q (q (w 0x4d40534ded8bb6 0x32f46e383da9bdf 0x1c8438e4cbd801e 0x35f63418d7c9b8f) (w 0x28ea6f8c0a30581 0x37ce2488a3b80ca 0x37d60b88281053d 0x16dc3a082210ebd)) (q (w 0xa8c35f82831b06 0x5dc6fa838d053e 0x272a6fbc4910966 0x37ee0ba8df982da) (w 0x37f60c8823f0b81 0x26d40e1821b13ad 0x206c6fc4dff9926 0x37f46ff4df99422))))) (q (q (q (q (w 0x37e62cd8dfb1bf2 0x27261ca838d1391 0x29226ffc67f0ba9 0x822524c2cf04fa) (w 0x192c2ea4225844a 0x380e08680f29c03 0x1b52702c4f30195 0x381e2ce8d8d9b1a)) (q (w 0x21e2704cabd15ed 0x35a458f4d2d9a5a 0x90616582409ad3 0x382e08d810f0629) (w 0x1f2687c3731a1d 0x14ac2c14e0d822e 0x9f46ce4e0f88e6 0xad43258aac9b3b))) (q (q (w 0x2bda556c34b1376 0x2762708c6d713ee 0x160c2c2846b0202 0x1f6c3ad446b9922) (w 0x1f6e190832706aa 0x173a1c8c62d0721 0x38562ed8e138352 0x312a70bc493135d)) (q (w 0x1434283812901fe 0x4a412489bc9897 0x17ec3878ccf0b06 0x28c441583950726) (w 0x21ec5a388350fc6 0x386636a887310e2 0x1cfc06e828b1009 0x1dac4da878b0e82)))) (q (q (q (w 0xfc07d82490ec2 0x17ec38784530252 0x34d23b0c7e30a0e 0x17641e185cd0cf2) (w 0x326624f8c989c37 0x1a1c48181bf1219 0x641ff4e1d8d06 0x38862d788049c3f)) (q (w 0x347650a88111a39 0x1be431483250eb5 0x8f46904e238dea 0xcbc198802a9a43) (w 0x3896103860e8663 0x373e1618dcf0581 0x17f2265c6c10995 0x1e7c0cd4e278c2a))) (q (q (w 0xe043044e298062 0x35542024e2b87a2 0x13c0554d558806 0x2b6a716c0d301a2) (w 0x35242da4adb8a5a 0x38be23a83930d2e 0x2db2718c0f10a2d 0x148c37a4e338922)) (q (w 0x26ce30b89b29c6b 0x11e271bc62315b1 0x2cbc36a4d239a46 0xca45f482a2965f) (w 0x1bd25f4c7b90f86 0x18b437a4e398a4e 0x38f6190829c9c77 0x16da71fc77700d1))))))))) (q (q (q (q (q (q (q (q (w 0x3c418b4e418c32 0x1b544fb85b89c87 0xb1c0e882c09c8b 0xc0c0328a949c8f) (w 0x185458e430385b2 0x20445188a5a952b 0x196c1a8870c94b7 0x392e23b869c9c93)) (q (w 0x20d2726c1650631 0xe3c2574e4f8922 0x14dc37c438f8a6a 0x1d263a488129ca3) (w 0x133a729c2c90ca9 0x395e3878e558256 0x59a72cc6270eb5 0x162272dc1b10312))) (q (q (w 0x13322c4c435085e 0x1d26248852d0e92 0xe926e7c0a71b9d 0x2f642574e5d86fa) (w 0x397e59e871097b3 0xae25fac27d17e9 0x29ac2da47a18f42 0x2c72730c8730b36)) (q (w 0x9145d94e6382d2 0x2afa732c6650e1a 0x167454a4abf8cea 0x399e00583ca952b) (w 0x5562d081550b6d 0x39a61c9852d1c6d 0x1012735c27d0571 0x188c1204e6d8bd2)))) (q (q (q (w 0x39be003807e8483 0x2f62738c1a3057d 0x182a5ecca3714d6 0x1de40354e73840e) (w 0xa7401e806a9ceb 0xff273bc2cf0572 0x28d45c24a7194e2 0x39e61658177196a)) (q (w 0x2b6a73dc49116fd 0x132c5964adb8b36 0x39f619086f68997 0x39fe03282cd0539) (w 0x2d42433c32110cd 0x240794e818a5a 0x27417082c29d07 0x3a1e1ae82be9d0b))) (q (q (w 0x160a744ca371651 0xd2c61f4e8b8a3a 0x3a362968a4e987f 0x37ba747c07100a9) (w 0x2b1401c4def80a6 0xd943448038958b 0x58c1124e9186c6 0x1e261298788844b)) (q (w 0x38520aec21502b9 0x168c58842158cf2 0x2076233881c9623 0x316a1bdc37b18c5) (w 0x16747134c5b86f2 0x2c961668b2498c7 0x3626b9c2d71ae5 0x9fc4e94e158e12))))) (q (q (q (q (w 0x1f6e19487da93a7 0x2c52633c49918cd 0x17d46074b158c3a 0x2c9613e8b24981f) (w 0x274a70ac28f1c29 0x6f402e49d38926 0x31662488c5880bb 0x1bd2556c2851559)) (q (w 0x96c01c4e2797aa 0x3a561b28b8c9d27 0x302274bc13b1419 0xe9274cc6130c12) (w 0x3a6e2008403087a 0x3a761b186870e39 0x2dba74fc1eb0c21 0x1b0c1da83b30f96))) (q (q (w 0x6da3e5c4911666 0x2dbe173831902ca 0x7fc750c1170685 0x3a9610286429d47) (w 0x54c0888017019d 0x69c15f4ea782a2 0x115c21b848c9d53 0x3ab610083109d57)) (q (w 0x2732757c00d06be 0xe24e6c49502e2 0x148c4b84eaf9d5e 0x38da5eacbd512a6) (w 0x25544ac8eb18b36 0x3ad62cd85b49d67 0x188c4994eb7925e 0x3ca75dc6f51d73)))) (q (q (q (w 0x188c48e4ebd80a6 0x3b0631188ec9d7f 0x22f2761c0250aad 0x5dc45f487790ee) (w 0x246412088f49d8b 0x1bd2763c91d117e 0x3b2e2488ec99ac6 0x3b362cd852d0c46)) (q (w 0x24b449989271252 0x1b2446e4ecf925e 0x236c14288d89da3 0x178c27a83fa9da7) (w 0x3b5e1d88aa49dab 0x303276cc41f0795 0x1a2c01c4c0d8b3a 0x3b7623385691db7))) (q (q (w 0x2b4a76fc1af02cd 0x1c2c283824908a6 0x3b8651887d50e1e 0x2a92771c55b0071) (w 0x3b961d88aa58cba 0x1356387812b09a9 0x29ca773c3430621 0x4fc2e785cd08c6)) (q (w 0x3bae5a98ade9dd3 0x792776c1b30b9d 0x14b456c4eef834a 0x15b44724ef18b3a) (w 0x3bce248849311c6 0xb0277ac22304e9 0x23b277bc13d027e 0x23a44798ef9837e)))))) (q (q (q (q (q (w 0x3bee34186870ce6 0x2dfa049c0930019 0x115c16e4efd8d7a 0x3bfe0ee801888af) (w 0x40c1da862f1a45 0x1bd437c8583072a 0x20ac5948b1f099a 0x226c40588150f86)) (q (w 0x21d42488897112a 0x2b3c006489b8a5a 0x27c0064f018072 0x3c0e13786b6813f) (w 0x152782c5e70d75 0x13344714f0780ea 0x3c2e1428c749e13 0xc5a786c65d11d5))) (q (q (w 0x166c5724f0f81d2 0x3af609a8ebc9e23 0x146c24986531c31 0x240534e19968e) (w 0xcc01b83cb1e27 0x3c5e05082c69e2b 0x82a78cc5df0b9d 0x108220dc00b0836)) (q (w 0x20fa78dc45d0702 0x82241fc9f31132 0x19bc6134f1d84aa 0x182412b82089e3f) (w 0x151428b42098c1e 0x194c72f8a7c9e43 0x1c4459e8bb29cbf 0x40c3b387d69e47)))) (q (q (q (w 0xa7c22a812b0432 0xae46fe81c30536 0x1f045d985c3056a 0x20e450a89c50ea2) (w 0x166c0bb85b9105e 0x2fc23a8c2cb0326 0x3a5c2e747d7827e 0x182a41cc2c30ba2)) (q (w 0x13ec00c4bf18c72 0x37f62ee83ff07f6 0x25f274bc52d15bd 0xb1a792c9010326) (w 0xe2793c71d1d26 0xb946464f298ae6 0x3cb611881869e57 0xb1a720c59d1c81))) (q (q (w 0xaa797c2bf017a 0x2cda798c5490a8a 0xf042e94b3785ca 0x3cd62ec86771e67) (w 0x5e450882210535 0x40c219875e9e6f 0x3ce614d829f0b72 0xc4c0ff80e90055)) (q (w 0x8841954f3b8622 0x3cfe33880389e7b 0x3d06304860f04ae 0x19c47a1c6730071) (w 0x3d1e23380389e8b 0x280a7a4c71d04ae 0x3d2e2ce8afb0c32 0xaa7a6c1390071))))) (q (q (q (q (w 0x1c727a7c3350666 0x168c4d74f518d16 0x3d5610180389ea7 0x388a7abc01907f9) (w 0xd3c68a8d470ece 0x28c46958a5d14b2 0x351e43988710f86 0x1da43b782ff0bfd)) (q (w 0x174217fc897112a 0x2c1263dc5cf18f6 0x212a3a5c65d0e96 0x23da7accb71146a) (w 0x2faa169c8a505a6 0xb9c00c4beb8666 0x146c56e4f5b85d2 0x1a8c11b4add8926))) (q (q (w 0x6ac1614f5d8d5a 0x1c7433d80389ebf 0x19846d44f619736 0x3d8e13886b49b53) (w 0xaac064811302a1 0x3d9e3448eda9ecb 0x6cc7b4c363057d 0x116622c83ca9ed7)) (q (w 0x3db62e781b31589 0x25127b7c7c31779 0x3aa27b8c94b15f6 0x8ac13b4f7385be) (w 0x2eba7bac1e703ca 0x107c1044f7785be 0x1e663cc875e9ef3 0x1ae4358822f04e9)))) (q (q (q (w 0x19dc33c80389ef7 0x119c09f8a009efb 0x3dfe12786b69403 0xe27c0c3c70ba9) (w 0x37927c1c35906b6 0x3e040064de586ca 0x37966f28f171ece 0x3278bc0a31ecd)) (q (w 0x274c49b4f85878e 0xb124e9c065121e 0x1a247994f878132 0x3e260d382c49e67) (w 0xb1a7c5c1710e71 0xc845eb4f8d834e 0x3e4633e8dc69f1f 0xe27c9c78501b9))) (q (q (w 0x1e541834f9581de 0x17527cbc3211cfa 0x15dc76d4f99857a 0x2e3438e4edb8aea) (w 0x15d42bb8edb171b 0x379426c8c2a9db7 0x1c545c581b3058e 0x37962ba8edb0e32)) (q (w 0xc643eb82270415 0x25417c4edb8272 0x3e7619f83fe9f37 0xa72777c17f1ddd) (w 0x2e1c28b4a199432 0x1f142654f9f9abe 0x273425744cb9026 0x273650984ab096e))))))) (q (q (q (q (q (q (w 0xe4c5358a370c36 0x3e8e3118b1c9f43 0xd1e1a383491369 0x2aa1a4c8611765) (w 0xdba7d2c13500a6 0x4d418c4fa784b2 0xcc47874fa98276 0xac20b8c269f57)) (q (w 0x3ebe21685389f5b 0x38427d8c3350055 0x236447688eb134e 0x14b449649a791de) (w 0x3ed637a89271f67 0x2fd44b54fb78f86 0x21cc36a8909116a 0x30247db4bf58f8a))) (q (q (w 0x3ee629689b29f6f 0x3eee4b48af712cd 0x3ef641a89b31329 0x28c44f6870f1821) (w 0x25627dfc807101a 0x3f064af89571a66 0x26744d28d33132d 0x59c0d88fa69f87)) (q (w 0x3f1e2ce8e449f8b 0x17527e4c9931336 0x1c3a7e2cfc502c2 0x262c4b489811136) (w 0x68c7d34fcb933e 0x1b427e6c03502ce 0x3f362f68fcd02fe 0x3f147e687350e0d)))) (q (q (q (w 0x156c233830f0616 0x16ea7e2c0350a2e 0x2a544cb4fcd9812 0x3f127e8c9a11f9f) (w 0x2c19f83a307c6 0x34a44d14fc58ae2 0x28c443c86d5132a 0x2242694c82f13da)) (q (w 0x34a47e648918c9e 0x5a47e48fd11f92 0x17ac2f981a502ce 0x3f3654585b49f93) (w 0x264c2ce8fd18e1e 0x337434c4fd3933e 0x2264533885f0daa 0x34a4608870f112e))) (q (q (w 0x16ea44cc23704c2 0x226644c81691a52 0x337644b88330b75 0x3f4c60483451131) (w 0xac7e183451812 0xe147128fc9073e 0x3a41878571068a 0x3f146af830b0d96)) (q (w 0x266c6ba88ec9133 0x2262694c99311a2 0x20d244ccd5f0a2a 0x3ee44c14d5f8a5a) (w 0x257a7dcc99512b6 0x266a7e2c9871bb2 0x3f2c4ac4fb99f72 0x34e47e2896e9f93))))) (q (q (q (q (w 0x3f2444a8fbf1f8b 0x1d2c4c74fbf9f6e 0x3efc7e4c9a5132e 0xd140b3818b0d8a) (w 0x3efc36481889f7f 0x15ac7128517061e 0x34c42da4fbf8ab6 0x26744d289970c2a)) (q (w 0x17742f48fbe9f97 0xe9419f83a30052 0x22642b8800b070a 0x262c1d889469f7f) (w 0x263c41f8c029fa7 0x3f564d2896d132e 0x264447982411219 0x9f43a8424191ae))) (q (q (w 0x263c46a890b11e2 0x25a47e98aa48ea3 0x30244cf898b1326 0x30446a48b9e954b) (w 0x261c4a689991322 0x2e7c7e68d38973f 0x2e7e5c48c09154a 0x35264a58fd51339)) (q (w 0x226644c86c71f7d 0x9d47dfc7310d6d 0x1b5460789949fa7 0x225c7eac83314ce) (w 0x5dc7224fd78e1e 0x3f6e4d188d71fb3 0x3f764c68fd91199 0x19744678fd91329)))) (q (q (q (w 0x23747ed8fdd1e46 0xd140c58fd30d9a 0x39144d14f239712 0x3f5c72289a09fb3) (w 0x6243668fd99fb2 0x119c791816702d2 0x145c187855b0ae2 0x38945c48037068a)) (q (w 0x3f6e7ed88f29e47 0x10f42ec85e71e45 0xe9419f83a30052 0x3c8e44c800b070a) (w 0x261a7eec6d51319 0x268c4d2895f1abe 0x3c8c2f183a29abf 0x2fd244cc8990016))) (q (q (w 0x304250fc169143e 0x268c4d286d513ee 0x378c5458c0e97eb 0x378e4ca898d1342) (w 0x2682791cc0f1261 0x1b547efc995181a 0x1b2c1c28e251fc3 0x1c3c44b883314ce)) (q (w 0xe142b88bf5068a 0x2264365845f1c4a 0x23ac0bb88ce9fc7 0x2e247f2c5b9181e) (w 0x1c3a7f4c8331fcf 0x3f8a7f4cfe9112e 0xdb244cc8990d8e 0x226401b80350ae2)))))) (q (q (q (q (q (w 0x245424889129133 0x255c3a589549fc7 0x23b457888b29fd7 0x3c944654af192b2) (w 0x3ef62968fbc9e4b 0x3fb64ac849112d1 0x1fa7f7c5a30b81 0x3fc606780d10222)) (q (w 0x2a727f9caf7132d 0x30242da4a9d84fe 0x3fce7f9899c9feb 0x3fde5358ff59fea) (w 0x24827fcc0d9123d 0x42c0794ffb81b2 0x24640df891c8217 0x3fec7fec0d91246))) (q (q (w 0x396e2f08e5a9ff7 0x3ffe01a803706d9 0x4fc00380f30a2d 0x2bb414288f6a003) (w 0x1c3c36b89a2a007 0x20bc4f68a3110f2 0x31be5188c6ea00b 0x401e5c485b9105e)) (q (w 0x3f626f1cde31345 0x3f62804cb8902d2 0x29a43874fd99712 0xcfc0139000a017) (w 0x23ba800c00b074a 0x954305500d80ba 0x2e24722500f84ba 0x20bc50a87e6a023)))) (q (q (q (w 0x267c4868c110326 0x235c4d289911332 0x26647e389a2a027 0x405e36a8934a02b) (w 0x5a480a8cff0e1d 0x406610085dd02ce 0xd1471289db200d 0x406e185851693b7)) (q (w 0x24d480ec2d30dad 0x80453989daa03f 0x276e09f803906be 0x30244cb86151339) (w 0x225c4198ff4a043 0x2e248098ff58e1e 0xd7c80c89daa047 0x389409f803914e6))) (q (q (w 0xd141c2833f0746 0x276e80088990016 0x964800c20102cd 0x2e2450f8166a033) (w 0x30ac36786c711ba 0xfd41fb83e30196 0x15b401380ab0742 0x3e7c079810b0212)) (q (w 0x2c0038345070a 0x96412e803313b6 0x403c44c8e9504aa 0x265c699899c943f) (w 0x9c0798f9ea04b 0xcc00580070742 0x409c1f18c2aa04f 0x402c80a502784ba))))) (q (q (q (q (w 0xb3c708500b9712 0x40a64cc899f121a 0x287c1a283852015 0x9540b38169204e) (w 0x403c4ed86c704b2 0x135e26b83ca943f 0x226409f8a1f0071 0x1c3c5458e40943f)) (q (w 0x4072805c9a3132a 0x1b3c0c44a5d94ba 0x3a6466e50278bb6 0x5a449c90250e1e) (w 0xe141d08029204e 0x2e1c12e800b068a 0xe480c835f0d96 0x287c44c89db027e))) (q (q (w 0x1c3c621900a99bb 0x178449c86cf204a 0x40640b48cdd0bb2 0x1b2c1ac8345070a) (w 0x276c09f803906be 0x3042621ca1f1132 0x4074802887114ae 0x29744d24cdd85a6)) (q (w 0x3f5c49c4a5d99ba 0xd146218937070a 0x226409f803906be 0x287e50f89db0d96) (w 0x310e3a88fe91271 0x33766048fd11271 0x267438786151f99 0x3a6666e89a5132e)))) (q (q (q (w 0x310e5c48c430bca 0x403c4ed86c7143d 0x226644c813f0072 0x276e1f1837d0745) (w 0xd0601380290681 0xe9a50fc43d0d6d 0x21927e8c3f1087a 0x21961d183a70012)) (q (w 0x21cc5358fe7126d 0x378c7ebcc450dae 0x402e60889a49fd3 0x402616f900903bd) (w 0x261a80cc1bf1335 0x26944c88c1915b6 0x1bda812c95f129a 0x2bd44ce50279812))) (q (q (w 0x3fd4812502b932e 0x42c0694ff59712 0xb241618053014e 0x165c44b8a670dae) (w 0x24e4398870f0ab2 0xd1438c8de306d2 0xe1435b85d90bc6 0x93c12c825d1fa2)) (q (w 0xcc43283f707ea 0x40b64ed85d4a04b 0x26844b584911f71 0x3fdc4394fb992b6) (w 0x40c67dc902f8daa 0x40ce1c2902d1712 0x3b447638a0f1f2d 0x292a763c0d51812)))))))) (q (q (q (q (q (q (q (w 0x23544b682850922 0x25744c7899d1216 0x17a47638921132e 0x15742b690330bba) (w 0x96412e834506c6 0x1b42525c03310ca 0xe142ea85ed2012 0x21941fb89db068a)) (q (w 0x3b1e1b4833f0a2e 0x3b1c2ee8b891d31 0x96412e8345070a 0x292c0198865049e) (w 0x42a525c33f0a2e 0x40a4479405180a2 0x1244697410b9346 0x145c8128a4a9d33))) (q (q (w 0x3a0c1d24a4b867e 0x1c1c3668ba3021a 0x3a0e01987191747 0x36448f8ec51c89) (w 0x4340c182ab11ba 0x136c15d8ebd004a 0x179c3958b890afa 0x3b1e02886b70bb2)) (q (w 0x40264cc8af7133d 0x266a812c9a3157a 0x299c36a899515ea 0x409438788971066) (w 0x3b1c8168b8915eb 0x3f444ed8345070a 0x93c12c825d006e 0x3a0c1b4886507ea)))) (q (q (q (w 0xcfc44c85171496 0x292e52586c50066 0x26544d08e971305 0x299c3e186d512b6) (w 0x2fd43878897112a 0x16747344e838ab6 0x25344d2899f130e 0xdb2763c95f1332)) (q (w 0x2792814c13f13ca 0x292c814502d827e 0x299c36b8fde9497 0x4014805870f112e) (w 0x38b452e89349fbf 0x1cea802c2c9003a 0x26944b78c190922 0x33402b89271566))) (q (q (w 0x176c5c48de314ba 0x3e947ef82c9200a 0x1cc42ac85910b2e 0x336239dc6b70dbe) (w 0x1c3c44b8a670daa 0x310a52ec93915ea 0x1cec52e85d50d92 0x33662ec90068e77)) (q (w 0x29742ee85e92045 0xac11b816919b2 0x276c1c2873b0732 0x26a449a473b9fa2) (w 0x31be637887094bb 0x1b1452e89350dae 0x3a4006873b0d9a 0xd6428b80f10616))))) (q (q (q (q (w 0x9641af8255049e 0x4fc44c834504ba 0x1cee52582fb067e 0xe266cc9f7181d) (w 0x4fc1a283851d06 0x9d435b5005a05a 0xe401484670dbe 0x3f442f185e5074e)) (q (w 0x401639d9005027e 0x145c803c0f10019 0x31c281ac33f2067 0xe42ad8fc31f6e) (w 0x40b409f8345070a 0x36ae2ef8daa98e3 0x31c639d900518e1 0x3f6a7dbd01b0e0d))) (q (q (w 0x297a7edc9990b3a 0x32e46f94a5f988a 0x2524469896b116a 0x32c7ed8a5f12b6) (w 0x176c2ea801d057a 0x197471942bd868a 0x26544a48a5f92d6 0x21c436a8fdd12b6)) (q (w 0xaf45c4893914ae 0x276c1a2838509fa 0xac0c28236857b 0x237415e83990bce) (w 0xc2c0748bc902a2 0xe428b856b061e 0x1ab4395836f206a 0x1cec09f88990d3e)))) (q (q (q (w 0x31c47db87190d9a 0x1cd215eca4b067e 0x3edc38c813f1dc6 0xcfc638873b057a) (w 0x31c47db86df1496 0x122a15ec33f1496 0x247239dc3f1087a 0x292e48d891f1c22)) (q (w 0x292c49b8c091f2d 0x1b3c4d38a0f14ba 0x295e36380d5070a 0x295a638c6c70bd5) (w 0xd1412783630d6e 0x1c642ae873b0072 0x3e7c09b85710e36 0x19744c74a57857a))) (q (q (w 0x35d2802c9971f6f 0x247c45f88db0c32 0x406e06c891b1242 0x23aa816c879202d) (w 0x16d460586bf1f2e 0x3024525902d13da 0xb0c51f82c9126e 0x17541be800d00a6)) (q (w 0x3541c285eb0be6 0x40de02980a6a06b 0x1cc281cc37d0795 0x40ee39d86b70d8e) (w 0x40f62ec90390ba9 0x24a44928bab125d 0xb0c7f480810bce 0x3f7c16483690d9e)))))) (q (q (q (q (q (w 0xe1481e83451bc6 0xdc81d855904b2 0x295c1b6825d049e 0x24ba7f4c2bd027e) (w 0x1b1c7f4503b8cba 0xf8c81a4fe9857a 0x246a81acf9f0baa 0x24dc66e80d90b3a)) (q (w 0xe1481a86c90bbe 0x286050800ca06b 0x31c41f1839b09be 0x137e01b857d206a) (w 0x3372638c3e32071 0xe147e185d51712 0x137c2ac803718e2 0xda412e82591fd2))) (q (q (w 0x4fc44c834506da 0x3f1a26fca57057a 0x295e48f88db1d8a 0x225c4198a671fc1) (w 0x264266ecbf50e1e 0x25bc4a68c191dae 0x18647724ed7934a 0x26844a4896b131a)) (q (w 0x3c344744ee5932a 0x266c7c788ee9e1b 0x3e3e48f89951342 0x24727f0c0d91495) (w 0x236a7f4c91b1a66 0x1b2c26f50359d8a 0xe1466e44df857a 0xd743638345207b)))) (q (q (q (w 0x41061af89e4a07f 0x176c821c6cf0309 0x60452e8fdea08b 0x5a47ec90450be6) (w 0x410e2f290429fb3 0x410c2f781811885 0xac11b8fd90baa 0x341be839b073a)) (q (w 0xdbc6da8fa7049e 0xd141c2903f2082 0x3a418782fb027e 0x3e7c078830b0d96) (w 0xaf615e84df1132 0x34a185c03706cd 0x24ca187c0cb0576 0x24a4492892f1806))) (q (q (w 0x245459688a286cf 0x185c48e44df9fc6 0x2cf458848a39236 0x168c3268b6a965b) (w 0x25bc4c883b10922 0x310e4cc894d133e 0x269446a805d11e1 0x4034469405d9242)) (q (w 0x31047ecc91f1346 0x3e5e13f8f96a01b 0x242c4c78c8911a9 0x117c7184c89932e) (w 0x974304503f8072 0x268480c898ca087 0x403c15e50199346 0xdb409f89e5208b))))) (q (q (q (q (w 0x32823d045027e 0x1822824c25d135a 0x4fc71890491e8e 0x411c15e8899067e) (w 0x906120899ea093 0x412e6888a010c11 0x2264825839b0019 0x411c822903f057a)) (q (w 0x40aa15ed049027e 0x226653587c30dea 0x40847dc901d10e6 0x202c5948928a08b) (w 0x1ef637a88890f7a 0x25744b684912005 0x408482287bd1242 0x4545c486b70196))) (q (q (w 0x175412780ab0232 0x29cc01c8e950aae 0x1c6c2b685710aba 0x2428c813f0e32) (w 0x25b472789a0822b 0x2e2456c47bd92ba 0x3022801d02115b3 0x15642ea8ad91f7e)) (q (w 0x93c12c825d0a32 0x1bd43e690249f7f 0x15f42c686b72042 0x4fc28c83451f7e) (w 0x3efe127825d006e 0x1d2c7ef81c11c89 0x17642f3898f11aa 0x26944d08fc30b3a)))) (q (q (q (w 0x7061a28fbf132e 0x26748158713131d 0x177449c8b892006 0x14641a281c10bc6) (w 0x17748018fc28e27 0xe474185e30e97 0xe1408a813f0e26 0x3f444ed8519068a)) (q (w 0xe9c1fb83f51592 0x25aa08ac2bd0882 0x1c4e36a895b1652 0x20dc4f68a3d10f2) (w 0x5a436285b91f7f 0x17545c48705046e 0xe45398255049e 0x146438d856d0ae2))) (q (q (w 0x1ada382c13f13c2 0x29a469c46ff8dfe 0x77c0b48933202a 0x2e2412784db0576) (w 0x4fc01b857d0baa 0x17b41b4825d04b2 0x96412785d50dfe 0x4fc1b6854104ba)) (q (w 0xfdc08a86c50e0a 0x276c7e883a707ea 0x45615e8441070a 0xaee4d08e371335) (w 0xda681689ed181d 0xaf237fd0211131 0x45608a8705897e 0x302a44cc5d51711))))))) (q (q (q (q (q (q (w 0x9747bf4a69957a 0x28c4387900a9a73 0x1bd444488831066 0xe27bfd0211f86) (w 0x311449a5003a086 0x1a163428038a02b 0x2372822c0550019 0x1e5418250478642)) (q (w 0x410c814479596ba 0x45608a82bd0a1e 0x32523ca471651 0x3f8c41a502982ce) (w 0x41267ec80d91226 0x25b44c78c031339 0x23aa825c9971296 0x41365ae88ed16ca))) (q (q (w 0x228e82688a30de9 0x248a826c5430055 0x411c3ca504f81b2 0x182423386908f2b) (w 0x4ec01c50518a1e 0x183c20e8690a0a7 0x415680781ff0c16 0x1b5a82bcac90579)) (q (w 0x415a4f8d02113e2 0x338a82bc2bd097e 0x41665318ce386b6 0x269282dc5e70741) (w 0x325b1c99f16c6 0xd844f2505d9d1e 0xe282fc35f13cb 0x4fc1a28e830382)))) (q (q (q (w 0x403c79f89ac8383 0xe9c1c2813f0382 0x3f4482f82bd0882 0x3a0e08a905706fa) (w 0x8dc0b490111269 0x373a79fc255049e 0x1b3403f830f05f2 0x2c004835b02a2)) (q (w 0x417c79f905906de 0x415c1c2813f0666 0x179c2ec83f707ea 0x15342a08441074e) (w 0x3a0c08a82bd13c2 0xc3c0ff860e861f 0x45415e8e8313c2 0xc3e382905706fe))) (q (q (w 0xaea0e0d0410381 0x70215dc9950b3a 0xe9c7e8837d070a 0x415c09f82bd0882) (w 0x2bdc4cd41c1822a 0x3efc7dd8e4f132a 0x255a6e7cfc10e0b 0x3efc382895915ee)) (q (w 0x373a741c56d0e0b 0xc5a671c35919c6 0xccc1b782550a22 0x7047418ce313c2) (w 0x45428c8385027e 0x3d1a0e0c2bd061e 0x338e80789ad027e 0x7042a390411efd))))) (q (q (q (q (w 0x14641a28385061e 0x415c671813f057a 0xd646d841c1822a 0x36c65788968861f) (w 0x373e12a824f046d 0xe92741c5e30741 0x408a79fc441097e 0xac074811b061e)) (q (w 0x3222187c34513c2 0x2e2456c86ff107a 0x3b8c1ac90132042 0xc3c01286c50aae) (w 0x178c2f485dd2082 0x110428c8385074e 0x4fc00581c1057a 0x12fc08a905719c6))) (q (q (w 0x19744c94115857a 0x193c4c441c19316 0x24c20e0c1c10ca6 0x411c57d42bd95be) (w 0xc3e444893114ae 0x247c469884b11dd 0xc3c3dd8a671882 0x5dc7e3430fa02a)) (q (w 0x26844cb88d511e2 0x97c0d986cf061e 0x3cc0038039041a 0x1c8435685730ae2) (w 0x1c7401380291e42 0x19d468883a10746 0xc3e1c285d90bb6 0x25b41d882d30f51)))) (q (q (q (w 0x295e4a5898f1342 0x2b664ab8e8d12fd 0xe141b4c3691261 0x2b22187c30f126e) (w 0x4541874ce38a7a 0x3a362a38ac8861f 0x4541878f9113cd 0x3b8e0bb88f0861f)) (q (w 0x247c484834b1bc5 0x1f0c15e89369bc7 0x1b547bfc8731e8f 0x406e367901aa023) (w 0x246c81a859d0b71 0x24146198c0aa047 0x3036606891a9867 0x265c485865d1375))) (q (q (w 0x2b7a820c921131e 0x26644d2900b1362 0x30cc1a58c0ca0af 0x24841a5890a981b) (w 0x2a345be8c78a0b3 0x303c48d898912fe 0x39142da821f200a 0x29ac518870f0e16)) (q (w 0x1b54439887114ce 0x1c3a772cee51712 0x29ac5189041181a 0x378c36a887310e2) (w 0x1974607898e9bc7 0x29ac518870b1262 0x2fd2820c87310e2 0x3e346f150619bc6)))))) (q (q (q (q (q (w 0x176c772856b0072 0x3c8475e81392036 0xe8c5fa8027084a 0x378e1c28d110742) (w 0x3b9601b84671fa5 0x3af409c84db0afa 0xcfc28b80270052 0x1b5a831cac9074a)) (q (w 0x406c8315041a082 0xfd41f183f10bce 0x378e18781151bc6 0xe480dc1b3058d) (w 0x1c2a831c5171d7a 0x97c3258ed719fe 0x1c13881a7041a 0x17c428b8c130072))) (q (q (w 0x2e1c2af838520c6 0x287267fc5590ab6 0x235c48689ed05a2 0x303250ec9a32016) (w 0x1b5c82c887314d6 0x1b3c45d4ed79fbe 0x2a2c6054fdf9dae 0x26844848619180e)) (q (w 0x3f7c805c91f132a 0x418250eca1d1fbf 0xa467f8a1d0bb6 0xe141d083a3004e) (w 0xc3c6f18ce3022a 0x303c7db870a943b 0x21cc4388a6b1462 0xb241558c4499ff)))) (q (q (q (w 0x1c0c183412082 0xa40138c1300a2 0x24e45c383a50a2e 0xe14671855f0ab6) (w 0x41043678c448683 0xd0649c8341070a 0x2634607865d1531 0x24e41a089951342)) (q (w 0x28742ec85e7070a 0xcfa1a0c30f1bc6 0x1b2c1d14a1d8d96 0xecc2664a998682) (w 0x378e09c805099c7 0x136c2be80371b91 0x304c00381391d7a 0xcfc28b83a5004e))) (q (q (w 0xd1a6e4ce8d0d96 0xad40b6873d08aa 0x16e424a8aff1766 0x29ac40289f3138a) (w 0x1b6c439887910e2 0x257c142819305a2 0x268c4c888d7121a 0x3af426d43479246)) (q (w 0x29ac06c902291af 0x2bfe45d86db10e6 0x283c165834b0f95 0x24244c6896b12b6) (w 0x2bfc477891f11a6 0x37241a388d70d9a 0x179c1f18115070a 0x176401d830f1712))))) (q (q (q (q (w 0xcfc28b80271826 0x2a641fa86cb074a 0x22f2187c3411d1a 0x1cac5d1434782ee) (w 0xcfc28b8139061e 0xc3e1a08e8d0d96 0x17646b58d1113fd 0x1f2e5078ed28683)) (q (w 0x25b44c78ae11295 0x19bc688860891af 0x3cbc0a94a99861e 0x2bfe012811d0f12) (w 0x3eb45d1c1f90071 0x1b3c262833d15fe 0x27fc305833f0a2a 0x15c4337871d0ae6))) (q (q (w 0x2bfe08a830f0aba 0x326e4c0750019 0x212c46e4ed383fa 0x289c48c4f2f9182) (w 0x29ac3dc8f2f206a 0x24d445d8c4110e6 0x24dc304833f0d9e 0x2a642f3866f070a)) (q (w 0x2bfc08a830f0682 0x143c61e80388683 0x19bc5648f310ae6 0xd0618783410ae2) (w 0x34442f8866d0c11 0x2bfe6f185169533 0x28a26f1ced30055 0x247c81a8919188a)))) (q (q (q (w 0x31145204a2981b2 0x36448f89231e5f 0x408e137825e9f6f 0xb1c15f8f9b0019) (w 0x39c2cb811c9f37 0x7e435b802b0e62 0xcf401c800d0496 0xcfc7aa86cf098a)) (q (w 0x1824305841d082e 0x3b46f145979e8a 0x3b4c7e94de381c6 0x378c09e855f00aa) (w 0x378e67884170066 0x378c325855f1f6d 0x33c419f86cf098a 0xc3c54c83f10b2e))) (q (q (w 0x1c10443418682 0x10e428b8c1307e3 0xd0482d80270052 0x182a1a0cf3f061e) (w 0x13c00645979eaa 0x378e19083089533 0x243a6e3c66f1b8d 0x33c47a04ed381b2)) (q (w 0x3a3418786cb067e 0x1cdc38e430f8682 0x2fd406c8fe88683 0x3f7e7ef810a9f6f) (w 0x2e242ae8ae31f71 0xe141d185e10ada 0x3f343854ae3a042 0x39f44734fcd8382)))))))))) (q (q (q (q (q (w 0x411c7298934a0b3 0x3032729cbaf1eee 0x6fc4994a8b9516 0x24bc82dc937181b) (w 0x41068208934a0c3 0x2ebc39782e5029d 0x2fd45a3900a8e5f 0x6a42ea864b0e5e)) (q (w 0x156c2ac803918e2 0x1cbe2f583850abe 0x264c4ab8fbd12fd 0x3fcc2da8c0b0d7a) (w 0x3ee436a887314d6 0x3ef681083850aba 0x21cc32a8a6b1fe5 0x3fce8108c411176))) (q (q (w 0x234c4848e7911dd 0x8dc18d8ff3123e 0x340c280e70056 0x30ac129824d0366) (w 0x40844f3868b0baa 0x3ef4367839f1f3e 0x1c1273cc3850ada 0x3ece7e08fc31f66)) (q (w 0x3b5c16480cf1869 0x156c01c901b2016 0x3af426d90251f66 0x9c28b8aff19e2) (w 0x3b5e1c283a5067e 0x95c0128e5b0019 0x406c2ea8ebd00a6 0x156c7ef80390366)))) (q (q (q (w 0x1b3c7cf81391f6e 0x4541c28e791dae 0xf8c1fb83f50bda 0x175272dc30f0be6) (w 0x40da73cc68b0352 0x69c15f82c705ca 0x3e3c7ea88889daf 0x3e3e5c4902f1342)) (q (w 0x15b44f38c711cf2 0xe1457186cf0ae2 0x246c73e88ea95c7 0x3af426d8fb29f6f) (w 0x276c01383f50a2e 0xe141d283a3067e 0x394c47b4fb39e7e 0x2fd466e8fe90696))) (q (q (w 0xe147e190210bd6 0x394e4d88e7c99bb 0x1b3c66e85e11f1d 0x33761c28ae31f66) (w 0x70457a8a8b0e15 0x17848128f731712 0x3f0c1d186d10072 0x10f43974a8b870a)) (q (w 0xe2397c3a1004e 0x3f340854f739dae 0x1cbc2f08b891ee6 0x145c54584bb0d9e) (w 0x157c2ad8559170e 0x3cfc72d8ae319ba 0xc3c8108115070a 0x33c47aa82088217))))) (q (q (q (q (w 0xe9419f80290c1e 0x28b2397cbf91592 0x236c75f85bb05ae 0x3647ec88bf206a) (w 0x31746ff405d80ba 0x2fe46b585730e2a 0x2a2c367805c9517 0x17cc2f683e30e5e)) (q (w 0x42c1878115070a 0x3c843418f4c80bb 0x1cbc68883a10c12 0x23a2397c5e117f2) (w 0x2b8e48c898b0ee2 0x182a076c0ed0019 0x23b262ec68703f2 0x1a4266ec91d16ba))) (q (q (w 0x5447024e5b8066 0x3d360be81669e43 0x327a4c7371e91 0x6840b34f8f8b2e) (w 0x3f7e3438c3c9f67 0x402e798850f0072 0xd0281ac6870071 0x42c08a89e70d0e)) (q (w 0x3bec4785037861e 0x1f4e3e98b629df7 0x21c45358a310e16 0x41843e94b6390e6) (w 0x1b543e9c87314d6 0x17439790372032 0x176085830f070a 0xe4397cc5d0055)))) (q (q (q (w 0x418e12985d4a06f 0x31c401c86830c16 0x42c02e85590ab6 0x182412b860ea0cb) (w 0xb243e986d6a0cf 0x94c1258bc703be 0x242c70e89068fa7 0xb2415f8efb059e)) (q (w 0x192c12d8b630dae 0xcfc36787d30c16 0xe480c838520ce 0x41942f585ed07ee) (w 0x1742ae81150ab6 0x1742af830f0216 0x22c40328df680bb 0x2bc457b8957119e))) (q (q (w 0x29ac51b87b91f76 0x266a085c6d510e6 0x234c4b5895b1d32 0x40544d3810b132a) (w 0x97c0d986cd0f96 0x54461580cb041a 0x17843458ebd04f6 0xa421283f507ee)) (q (w 0xe941d18039004e 0x2bfc3658c71070a 0x15c42b68b870a2e 0x174746830f022a) (w 0x217 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,224854557343762),(17,224855228514332),(24,222656339492894),(34,188022327042067),(36,103373414358607431060406296),(38,129660319644891343849947155),(40,102265185853589),(46,623996741908560427471821357242),(48,93091900048575592447320089),(61,9150544428997608276117),(66,93696436745360302324047897),(73,873787398823288983),(79,968380583385489559),(80,968380584794800279),(84,117659959230615),(90,10330856755609085313032),(108,1144037462735388731),(109,544983389372350486),(118,986394981894971547),(124,1270046982970499095),(133,2843682612137612557953714527112444934169772190),(138,1062977619862528191),(147,27203266064684668397215762),(151,67707815720607179921850504),(161,1585320400517324825),(162,871543943390394532459675058199),(167,77379554481080115716653208),(170,195720317820963),(173,1342104577746755623),(174,1342132618984276011),(175,126034132481866612198375459),(204,31133049939862585220587543),(223,69827377897575),(224,1080992568865448047),(226,1080956277935153192),(227,6004246906154133564720970079690776),(235,65289669010055928265121957),(254,1071986469458256035),(260,8707921659766498492578),(265,1342130966160039973),(266,132506654728361),(274,102266259726501),(287,10920972421984172711972),(288,5152326320066331323638861588832314),(305,13577375657530682105897),(349,76171477301774759427276868),(350,208922913775708),(361,100065759666233),(366,1008921229322182856),(379,968391031162069145),(383,948295319537619351837998555195),(385,102763159162152673310318617),(389,932350138709885086),(391,614091105974093059671572627642),(399,1080956278068961333),(405,2804179850670448672796),(406,4575134837390646280220),(408,112162871140533),(411,139101912670389),(412,31133049908326391303356434),(414,138551150198964),(415,14228742341),(416,77078319276470424458494142),(419,819747494782476325),(420,544996034964029478),(427,104466155413658),(435,13208949747144808005739),(436,1117021365884395588),(437,131957302050973),(445,445897599628140562),(452,9445854489053589078169),(455,12544348966810664149065),(456,1603350193397932105),(469,188022327418947),(470,1540278906820091977),(471,572013784102199369),(504,8707921659766498492563),(517,32342123319906909152313362),(524,986402131136774339),(525,7637866384454172639403),(549,208915598319661),(555,123159329726664),(556,963885232645791938),(565,7139717694815054989658788267917342),(583,131956429430984),(593,119989208398040966321684498),(597,1531274456545533971),(613,125731495293176623191605273),(618,115465033918148490453106719),(619,977394382260461762),(623,103371053738379727910420535),(627,1013428126947401881),(655,12765583798204147130397),(668,29017651170518961221894172),(679,139103322218668),(680,1076469725167837367),(708,1585326998728319008),(715,8781713157804248031390),(724,11363577187812560371741),(725,208915598368813),(765,1558296054712672282),(770,1630363545428901930),(781,195720251088973),(789,1711436585461260333),(796,139104127639708),(798,139104396091548),(800,138554573168874),(801,1071985916682657962),(802,1040435979809480854),(810,563016481123041336),(834,1148549312391004318),(845,131956831412335),(855,636374026533547846395690778760),(865,237501088940082),(895,126039814934830801083924548),(898,74962256307222364193259588),(905,113651571946755634477367364),(919,9408902456310238666908),(924,213859441066002),(925,1049461872507076805),(926,216058464321554),(927,26374594578),(928,218257487577106),(929,222655534088210),(930,220457182003228),(931,224855362748446),(932,4612172460519297032262),(933,5152356036371811881477617094459460),(934,3615976216347537866788),(935,187475121897532),(936,623991299749885082857206480954),(937,227055728476210),(940,145690391314460),(941,213310356422684),(942,7707630123940640769769795096002590),(943,217708402933788),(944,69293757475227655877804570514475728917),(945,222656205258780),(946,124825206662251983023669283),(947,213860246470686),(948,3416427),(949,217708537167902),(950,233103042428978),(951,231453774987314),(952,1711436585461309493),(953,235302065684530),(954,3219733),(955,3252501),(957,3252503),(958,23576045938027306682605586),(959,3350807),(961,3514649),(962,3186971),(963,191869879681052),(964,102266125508775),(966,7748821409414953153042148835680284),(968,12544222867120810532893),(969,3514711),(970,445696196469080021303998955562),(971,25692736060538478311809058),(972,161083554103324),(974,3252519),(976,138665908974841367788668502024),(978,1085496718383702182),(979,3481897),(980,544992184458739750),(981,3186987),(982,3219755),(988,3416373),(989,3449141),(990,76171477184669074756173892),(991,227806659927713056307292815380),(992,3547445),(993,3416445),(995,3449143),(996,3210048751039504760857),(997,102266796671027),(998,25569517630),(999,3383611),(1000,3416379),(1002,3383643),(1003,12617998495),(1004,104466222637083),(1005,309507981736482249234144673822),(1006,210564866211900),(1008,16107577515),(1009,3416411),(1011,1612350796187099174),(1012,3252549),(1016,2941257),(1017,2793801),(1018,3481929),(1019,3187019),(1020,3219787),(1021,66498779238544706291056787),(1026,229254751731762),(1028,544986138151632969),(1029,3449173),(1031,3088737),(1032,3383639),(1034,3449175),(1036,3219821),(1037,1603340847884378153),(1038,129206509322402),(1040,11437553315291949621270),(1041,1058466322244468931),(1045,3514721),(1046,1071985918763294933),(1048,544994935116857380),(1049,3449189),(1050,544986138151632964),(1052,8560329686730864517286),(1053,1616854396015837264),(1055,197370860937319),(1056,14056689230934203318292),(1057,3383659),(1058,14351972256198548873282),(1061,11363757331797856657449),(1064,37480832969676653955743772),(1065,3187055),(1066,9298240007917838893258),(1068,7969898771128894758983),(1070,3088753),(1071,3481969),(1072,24093073464),(1073,1860040527677186103),(1074,7822320315492702863515),(1075,37782916625420250870333460),(1076,4612194957624632320041),(1077,74962256325246108887744678),(1078,1071986469458288813),(1079,968378385838825619),(1082,463921344993206345),(1083,762626076966171254961583095862),(1086,520009945263184042463282894520155323465752),(1087,113261174644894),(1088,8634112177563251892320),(1090,9187518980837935972488),(1091,117659959222418),(1095,1715922041670615114),(1096,4685981960860928319561),(1097,117657945956498),(1100,1071985367463542883),(1101,115759259418578960490618965),(1105,114856808354489731648561244),(1117,819754099503210553),(1131,103372455772009519513567314),(1211,1603350193733214249),(1213,1765480878152605755),(1235,74962256307204769859534900),(1236,100067638714425),(1237,972895730301067417),(1238,1071986469458452675),(1239,544989436484976690),(1240,3121509),(1241,37783101309053563436679236),(1242,215509513912350),(1243,75264524574546076341141640),(1244,1008922878186094661),(1245,1720444884026351671),(1246,33852911673072115048103966),(1247,2761035),(1248,2941049),(1249,2809977),(1250,3383607),(1251,36573806351877332951031849),(1252,3136257270044453732370),(1253,2804202360970796040210),(1254,59157542074358054042238032838201352236),(1255,25692477869176789232009237),(1256,1062978719374139562),(1257,76169189234391357053116441),(1258,2804125800877313556508),(1259,216059135492124),(1260,2878034374362090684444),(1261,128107333345477),(1262,1071985916615409820),(1263,1139541013624758459),(1264,139103053766828),(1265,27808651550417786673471513),(1266,1148538314322043054),(1267,17114554542),(1268,93695551328666912121307177),(1269,93694961032856553415655449),(1270,3481957),(1271,3984978655114875707442),(1272,76171182126785858426667064),(1273,3481959),(1274,1121500773102297254),(1275,3088741),(1276,140201558532283),(1277,7010609527555657932954),(1278,1067474072664383642),(1279,1157557611157856458),(1280,1958079),(1281,14056914439506498437162),(1282,1630371791967707210),(1283,1630365194897940522),(1284,1071985917487964323),(1285,1148549312122773662),(1286,131404995747998),(1287,102266795630643),(1288,195720318345252),(1289,1603335349118509092),(1290,3383655),(1291,11363757331797856657444),(1292,4464382312605236477972),(1293,1540287703248683087),(1294,16980205765),(1295,77380144857966262630260912),(1296,1040449725718405270),(1297,27649843256),(1298,1477227412391010374),(1299,195719982514212),(1300,628948501844300469147173978180),(1301,1711436584387829820),(1302,23958855736),(1303,3088743),(1304,3383679),(1305,572023677089415223),(1306,2924853),(1307,3416405),(1308,3984938123268387938377),(1309,25692699261632521009700889),(1310,3514709),(1311,1040432131384615062),(1312,69827109437496),(1313,1148550412171329694),(1314,27918278712),(1315,4464526444837890195512),(1316,544968543952085028),(1317,74962256307206961366515768),(1318,3121529),(1319,563016480049299512),(1320,1153061708514517182),(1321,169881123831858),(1322,1531271707766587412),(1323,5111781307900837230575773757177894),(1324,210015244656719),(1325,1860056470931521615),(1326,136351657132089),(1327,5030567458430250881180533288247369),(1328,1603350194404778020),(1329,139650796011694),(1330,25569468472),(1331,3449209),(1332,66527702114372),(1333,3416421),(1334,229253677752355),(1335,210015244394575),(1336,7261637491075828389910521844654178),(1337,113262516822174),(1338,3137657),(1339,1071984270166909129),(1340,1148521271623344282),(1341,1071984270166646953),(1342,1612358493171146790),(1343,196819494158374),(1344,196819964190790),(1345,1612358493171146822),(1346,3121493),(1347,231452701007907),(1348,37782326334113491792052260),(1349,77077728922108321519419582),(1350,210015244574799),(1351,986392784549527699),(1352,11363446581224343371796),(1353,208915598811228),(1354,66528037658660),(1355,1558296054712688666),(1356,106663500767381),(1357,1585329197751541792),(1358,11585118262331840045082),(1359,13208364209366475923529),(1360,13208364211565834723401),(1361,2877975834164675854366),(1362,5152326321277028183824546329919556),(1363,3394592769464886411284),(1364,3137917),(1365,130857387212871),(1366,945879890288338208386951086135),(1367,131400163336248),(1368,1085495069049020623),(1369,8523817022),(1370,3407993),(1371,3121273),(1372,544982289659494420),(1373,9445818463007429755055),(1374,2924665),(1375,1148550411634417830),(1376,1612420071593664610),(1377,13135613054937746448420),(1378,8781695141206379839646),(1379,77380144830941916288123055),(1380,121510263562434),(1381,72846340961471986796920994),(1382,1071984270166581411),(1383,1085495069048692899),(1384,70126220762173494508462216),(1385,33854018603831621241389086),(1386,68727597793372),(1387,196271215050844),(1388,579423646053438891620412391480),(1389,4612172463818503004233),(1390,4464548965035050205204),(1391,208915598762076),(1392,1540287703248683081),(1393,114856808336475333139079270),(1394,1603340847549161545),(1395,12544200348022960726041),(1396,12544200349122673680409),(1397,207266331328604),(1398,486442641329258546),(1399,1040435979809530006),(1400,841871770085465683438064033860),(1401,93694961005834405559975961),(1402,76775940211582072538038334),(1403,195720653922372),(1404,12986944727637813682245),(1405,208915598762044),(1406,29319882602904070622904354),(1407,990912328102264981),(1408,1711436585126076501),(1409,1751948089373245458),(1410,1612358492768493606),(1411,13577312604388260913200),(1412,13577312605488510935113),(1413,196271215042620),(1414,4612194979067524980777),(1415,210015244656747),(1416,1612358492768493638),(1417,486442641329111076),(1418,195720250826797),(1419,1044962120432017571),(1420,1071983718196240547),(1421,4464553466435654320178),(1422,66527702040612),(1423,1531274456680013844),(1424,544989436686442532),(1425,25637150847),(1426,3210116307782828728345),(1427,1612350796187099206),(1428,1531274456680013892),(1429,1531277205727518793),(1430,1724948483452756038),(1431,544992185599803465),(1432,4464364296557258154004),(1433,441400597741617202),(1434,1612349146650828835),(1435,65289927183393321821347976),(1436,4464526443738177118233),(1437,3449191),(1438,3137895),(1439,1585329197751697481),(1440,93090424309049696622772249),(1441,544997683829112905),(1442,195728975347780),(1443,8523817070),(1444,1603340847884443689),(1445,4612194984565418983497),(1446,563003285909766176),(1447,69827109462119),(1448,563016481123303480),(1449,25569517678),(1450,572025879535648860),(1451,628946084214071732560241180846),(1452,68727597834332),(1453,563016481458847800),(1454,1711436584052023349),(1455,230905831194684),(1456,188026622500934),(1458,1711436585461702748),(1459,69827109412967),(1460,2877899259225504448536),(1461,4058747620859629420614),(1462,4058747620859629420617),(1463,5050889501158213557734320394002586),(1464,1603343596931948585),(1465,1612349146651091017),(1466,99136086636484344456749124),(1467,12101573072443377524806),(1468,1531274456545697812),(1469,1657393389933281360),(1470,230905831235613),(1471,4612194975768520573001),(1472,15532572889063620878361),(1473,1603343596327903268),(1474,11363464597822077575204),(1475,128656686538949),(1476,15705358435),(1477,140202162634926),(1478,9445881514499979534494),(1479,1531274456948449353),(1480,1531333830643507285),(1481,17114521774),(1482,77380661380308926557708457),(1483,13422469189),(1484,1153061708312830127),(1485,1153061708514156719),(1486,1067476271016558792),(1487,5152326321277028228868244218290244),(1488,139650796044462),(1489,1058459173740961950),(1490,4685968447310783823923),(1491,38387564232380472663433271),(1492,210015244181535),(1493,544992185599729686),(1494,1720475121737383995),(1495,1040435979876753577),(1496,107606351922296704683540516),(1497,196819964190758),(1498,981901272838471763),(1499,6789163017631221293095),(1500,210015244607591),(1501,9445854480257496055977),(1502,1711436585126076507),(1503,9187383865151929393302),(1504,855787295844130979),(1505,13577312606038266601520),(1506,60755311598650549368701076),(1507,12080996517),(1508,116560313409685),(1509,1153058407294771353),(1510,1053958868621434964),(1511,1058450378654703791),(1512,6287735160944980050885271418634268),(1513,9445818464106941358256),(1514,1008926177526521949),(1515,1711436585461702716),(1516,1878060424416108612),(1517,188022595969094),(1518,11363613216609780801565),(1519,11437481256048577101871),(1520,65289410679062857581273236),(1521,1711436584051974173),(1522,1711436584387518493),(1523,1067481766225600674),(1524,15385147538217070002205),(1525,1139539911093215405),(1526,132507057873052),(1527,963886874597425235),(1528,1139541563380416668),(1529,71938096872088344611627174),(1530,9372081032905695936580),(1531,70125667467947571359850649),(1532,1062978720179642575),(1533,1153054011328946352),(1534,1135019818724262044),(1535,9298167940976408502452),(1536,1144037465017401519),(1537,13208377722364716834889),(1538,9372026984762097533142),(1539,210015244214327),(1540,131957099831405),(1541,195720318378052),(1542,131949919182951),(1543,1603407919570575428),(1544,13135225823437870047300),(1545,102265051635858),(1546,109411956125732189210689610),(1547,14094393464879741657147),(1548,1144042956669296749),(1549,210018935758907),(1550,100064081469499),(1551,210019204644991),(1552,65289927250954462923260050),(1553,126458200121538),(1554,1085498367583789254),(1555,1085498367852232860),(1556,8892402629444485013660),(1557,1071983718196175011),(1558,131403384914083),(1559,986394981894955163),(1560,89464975092337560468619289),(1561,13135135722857952739382),(1562,819747501359702073),(1563,1540278906014588953),(1564,1071985916682657955),(1565,1044953874698936456),(1566,8781713157803979694253),(1567,11437553315291949621286),(1568,1693453527530406009),(1569,628946084140262229470769823829),(1570,98967321780281),(1571,188022595969046),(1572,98966449619093),(1573,7017939052736485233372188291481618),(1574,126458199302230),(1575,229255087276082),(1576,126458065084500),(1577,1531274456545771597),(1578,1531277205324841037),(1579,855785096552505507),(1580,841829151022686818468096434229),(1581,3763473600595984924690),(1582,1148547663123570861),(1583,4685914392569645031474),(1584,153387106943006),(1585,1630365194897940554),(1586,1274554981986754578),(1587,567647814387152177130372306195458646310930),(1588,1878054926186668085),(1589,12765556771658043416595),(1590,25390246315180194898550802),(1591,25302122558),(1592,1049456374747553989),(1593,12986944727634592063509),(1594,229255355711538),(1595,1071983718196240559),(1596,38386272807148185243189276),(1597,8560329699376322068646),(1598,27918327918),(1599,1058466322579734674),(1600,12544222869319833788441),(1601,210022828916863),(1602,181974275031068),(1603,8855491107651666583633),(1604,886441239089080152942978261116),(1605,188022326992915),(1606,968378385838825625),(1607,628943666177915516372429480137),(1608,1585335794821341257),(1609,31132717844412317951049746),(1610,210015244214303),(1611,206720266993785),(1612,218259165700130),(1613,6198790602642570936341),(1614,14227824723),(1615,1878117599423455282),(1616,106394327247843223807795224),(1617,1585320400853246025),(1618,213860716535842),(1619,881506398395621404264207106084),(1620,11363739317399145783337),(1621,1769967986112372780),(1622,1085496718383702214),(1623,1531273906789957709),(1624,15705137349),(1625,2039932),(1626,1603340845535633449),(1627,1603343596932210761),(1628,136343267483689),(1629,2072660),(1630,6815701749346197538292087801585689),(1631,27918327870),(1632,11363577187812761837597),(1633,188022327517206),(1634,11274723365),(1635,128657222557782),(1636,131957099847791),(1637,1603340846676647972),(1638,28254863416),(1639,14094897809208430526543),(1640,4464526443736432287763),(1641,164712784203381060304669810682378391371804),(1642,6896259451301740873991538648252436),(1643,193520556679200),(1644,1697983511745355844),(1645,12544177830024219893785),(1646,114856808138313647308800092),(1647,1040449724778659998),(1648,1040449724912951449),(1649,1540287703248683075),(1650,1144031961552691283),(1651,216059739791394),(1652,8855491120847215517792),(1653,1071983719337238694),(1654,1085498367583903945),(1655,119855156830301),(1656,120960977551519),(1657,1148521271623344298),(1658,128106796474565),(1659,1769961388371255333),(1660,131407411994782),(1661,1058472919313989790),(1662,59152836550375828698353982977071194140),(1663,13909980065135460180036),(1664,8117553791813754781842),(1665,231454110531634),(1666,1121527164602867913),(1667,188022327517254),(1668,67707815720608279433494664),(1669,4612122918174146912309),(1670,13577366650333440614441),(1671,188022327386179),(1672,13624737989),(1673,1711436585461620821),(1674,1711436585461309485),(1675,15497012487297430003756),(1676,1711436584052023325),(1677,1711436584387567645),(1678,1860047126156468294),(1679,13209409048328652120137),(1680,1720444884227596335),(1681,33852911673072115048087580),(1682,29017208394613598349262876),(1683,1878059875398467634),(1684,74962256307203669542961260),(1685,1720444884227678255),(1686,1697919189308506192),(1687,4169446090902021226537),(1688,196271349309547),(1689,69826572542020),(1690,15101255854),(1691,14315105791298295660616),(1692,9445818463005819003055),(1693,7822320263809011974215),(1694,107597534220988089853354004),(1695,117661368910023),(1696,124824616492546812467724306),(1697,954855485818429480),(1698,187473309876274),(1699,13909417057456738754619),(1700,628949711139100025438351196284),(1701,76169337249752793627197594),(1702,170980635459634),(1703,231454446207044),(1704,209464213651524),(1705,77380144799410672119652512),(1706,574473699433001613256558190728),(1707,72846340934460285912662152),(1708,990912328102273181),(1709,138554371817629),(1710,15033704604),(1711,628949711434202884719919120452),(1712,3394592769463074332697),(1713,209463542431794),(1714,3136257265096450080786),(1715,25692219556208013668950034),(1716,102762089260012943863881765),(1717,1153061708111863998),(1718,445898147504554002),(1719,13135613063733839470612),(1720,26106159122),(1721,544994935116832809),(1722,544994935720812585),(1723,15385147558010427162674),(1724,1085496718316462281),(1725,4464553468634811793458),(1726,1062978720179380399),(1727,115463853326510728799469615),(1728,68727597793340),(1729,1531271707766530077),(1730,1531271707766693965),(1731,1531274456948449300),(1732,4464494904794943995929),(1733,851249057170817080),(1734,66527030820914),(1735,1697904893777862681),(1736,1540278906819895327),(1737,544994384287301682),(1738,68727597662268),(1739,12175256455500821782597),(1740,12175351037690066329669),(1741,1711436585125978189),(1742,3800421137436423675957),(1743,945890769034245210116815806546),(1744,70729171056983362176868514),(1745,1711436585125912645),(1746,14021128846211247677481),(1747,12765646848598930481178),(1748,1751970081485447198),(1749,616566079247609626062098907298),(1750,3136320334183736295454),(1751,1787975785941057554),(1752,841871770159396790316825444420),(1753,1148547110146531482),(1754,1144045709810909342),(1755,1071985917487964335),(1756,1058450378587496602),(1757,67707815594504740886708360),(1758,14020088499304699224117),(1759,8781695141206178521257),(1760,1531292598890307604),(1761,1711436583985127484),(1762,1540278907021221913),(1763,1148557009375551678),(1764,959373384130732181),(1765,1878054926186618899),(1766,108205871442498523329519714),(1767,8707723493685574607012),(1768,131954214576300),(1769,210015244001311),(1770,129758144356554),(1771,1085497268340744399),(1772,12544348973408069525572),(1773,1153061708312830135),(1774,213307940339721),(1775,8560194582591139020881),(1776,195717969240100),(1777,94905288791508336031121434),(1778,140203236450487),(1779,1711436583984922653),(1780,104465886920727),(1781,1540287703517159497),(1782,1085498367583641769),(1783,117658147291287),(1784,968378385838825631),(1785,26297272851904277854363673),(1786,1387139475112747028),(1788,3992318001811002084079546990054010034137038866),(1789,2804202359321729925138),(1790,75264155603631956639121576),(1791,1148547113099509926),(1792,127006881923183),(1793,851282594758877330),(1794,64382716206256697879199880),(1795,66527634800690),(1796,66528037658692),(1797,995399983804268701),(1798,851279295821291666),(1799,1585329197751640141),(1800,544997684500004920),(1801,1071984270166581417),(1802,1008898684031033397),(1803,4464553468634677575730),(1804,4686017986908497076309),(1805,1085494518890553545),(1807,70125372288515545213763736),(1808,1878060973500547109),(1809,117279824591127131208507436),(1810,1062978718233223331),(1811,14020507397294648033377),(1812,23576045938032805247467550),(1813,71939794188745597435625671),(1814,534854781291855223646099546248),(1815,34156213174252132622835785),(1816,990912328102273171),(1817,4058747620859629445193),(1818,1711436585126027349),(1819,563012082405703748),(1820,1711436585126027341),(1821,208915598639181),(1822,93091900062088041737895956),(1823,14646948997100780822546),(1824,195721459228708),(1825,986391685037899923),(1826,66527030706212),(1827,1049443179064270998),(1828,1720444884227645487),(1829,7464758664006353824778966415245360),(1830,855786744746107034),(1831,544986138285875268),(1832,1711436583582269469),(1833,1607853793696243765),(1834,1540278906819960863),(1835,14094852773211485650975),(1836,1747458785142210588),(1837,9372026984762097385631),(1838,116561924382917),(1839,572019281995743270),(1840,207265190436932),(1841,90717830348898),(1842,1720571878760570927),(1843,963883583378350243),(1844,4612194979067860787273),(1845,11437233557519181594646),(1846,75263602201309745218134152),(1847,954862087989067925),(1848,855785096552456355),(1849,1071986469458370723),(1850,14757773576731113988114),(1851,3457034779509113417258725193698165168256811032),(1852,1148544911861473449),(1853,4612194975768654815305),(1854,1711436585125765173),(1855,93090424327065194845323289),(1856,4612231013362437890104),(1857,9187564044324349452482),(1858,968374537346662553),(1859,1148520721666203814),(1860,1878051627987542084),(1861,1585335794821455952),(1862,1139532216458059970),(1863,959351393294139539),(1864,1148549312122708151),(1865,131405465313438),(1866,140201558532279),(1867,1711436585058967637),(1869,70125667485961969869537416),(1870,1153061708111470767),(1871,130857655943211),(1872,1135011022027194517),(1873,76170997456719427486965909),(1874,1071985916682657967),(1875,554662427010529426012456075414),(1876,855785096552505513),(1877,131956429430987),(1878,855787295844196515),(1879,77076621932792672576323730),(1880,563012082741248068),(1881,72544035633983503530098756),(1882,195720318345284),(1883,195728505667652),(1884,16107151469),(1885,208923316428892),(1886,102265051635863),(1887,1080966173539803194),(1888,1080962875004919860),(1889,9298167940976408625325),(1890,837761893560393765),(1891,628949711139100022139682095230),(1892,4612172461069388365874),(1893,37782916801080429829070898),(1894,37783101291041913840508978),(1895,72544035688075635379380274),(1896,2039860),(1897,1144037463138140328),(1898,75264524615078472987492548),(1899,64684541936385620895318171),(1900,71032472540147332377280711),(1901,8633932013241286017183),(1902,140203773452513),(1903,1040427732599865507),(1904,8376949636931952490051028109639710),(1905,1135006070465699877),(1906,42208100647482305159695230099508265128),(1907,76169337240741745545003164),(1908,130857454854335),(1909,572025879535640668),(1910,1071984270166646959),(1911,70126220762172394527023240),(1912,4612172466017526259780),(1913,1148516866730909748),(1914,97318457401512),(1915,12349530271),(1916,8855247873140889280564),(1918,4612194979617281056841),(1919,101716705083529),(1920,72846340961476385648656530),(1921,77380144857966262831407277),(1922,77380144848943669944123561),(1923,959353042628690067),(1924,12618536815699140591668),(1925,1878059873988993079),(1926,8634112153374935605300),(1927,986391685037899933),(1928,1603340847884705865),(1929,963877533245440151),(1930,7896107292886314451095),(1931,9408915964910835785879),(1932,1121527164602491046),(1933,119860459299015),(1934,860289794953273506),(1935,1148550411902861468),(1936,4543787174429062056369364139147400),(1937,1603410125640409156),(1938,8486511180289757937703),(1939,77380661222659848177696918),(1940,140202431070382),(1941,968378385771602073),(1942,103915929772194),(1943,810740300427239534),(1944,121510733455532),(1945,9408884439712907468966),(1946,1085494517682479270),(1947,107605761603952953134563373),(1948,65804007091776246747602191854824947748),(1949,8670956115124821655739),(1950,4021732515179359797276),(1951,14832672962),(1952,1085497268340605086),(1953,1085498917608079518),(1954,132507192090782),(1955,229265087742044),(1956,631425591512845709465120759966),(1957,563010433741979690),(1958,779216205366214819),(1959,139101912670395),(1960,1153061707843092655),(1961,4464594007628192350258),(1962,1058459173606678686),(1963,65289669010057028514939032),(1964,37783101309035419548426281),(1965,136901614297225),(1966,77682376290325531360313508),(1967,1040432681274646678),(1968,9445881516148173267102),(1969,72846562344937562890952873),(1970,4543715367862375776176357885771912),(1971,140203773452446),(1972,1148519072331587750),(1973,1148544910922014895),(1974,8781695141206379913374),(1975,1878069771338784859),(1976,14020660531781639405628),(1977,64685132263725575039074459),(1978,72544109294885952004866184),(1979,1040435979809628329),(1980,71335294313373298058428578),(1981,77380144857964063808143528),(1982,132507192058014),(1983,207274855186524),(1984,1071983719337189542),(1985,113262516986039),(1986,1040449724778561682),(1987,7010591510957521100953),(1988,7010591510958125162646),(1989,1751936542487912466),(1990,855784546259771542),(1991,71939794188732401953521810),(1992,1148557009375183023),(1993,14351828114618972332050),(1994,986401580642582683),(1995,4612172441275964235802),(1996,8781690619464139595927),(1997,614076899398386931573699428514),(1998,70125519893996081396629640),(1999,1053963273782206618),(2000,1032474335145658056943226757164),(2001,563016481458896932),(2002,117659959255191),(2003,1144019320927740062),(2004,102815747006615),(2005,8080592741425252483229),(2006,8892402629446632571036),(2007,29017651170518961557438492),(2008,1139522868595876012),(2009,788223404620939427),(2010,1711491017931202668),(2011,114856586777384762794147946),(2012,5111781310923889757479282345443396),(2013,13135162773048992120900),(2014,5172638445673232096990211344072901),(2015,13172092278998179741764),(2016,9372026982012109357124),(2017,9372081028507649409092),(2018,520007953997326295884044390680134662627396),(2019,66527634685988),(2020,9372081025208846090278),(2021,76776087785534663959527492),(2022,72544183289001987084664900),(2023,9298212923640260730916),(2024,128107333427397),(2025,345768760504175044473129028698399252512936),(2026,15533275531429326856260),(2027,76170960747875015693639748),(2028,76775940211555689762717816),(2029,76775940184530792657961028),(2030,206724830904422),(2031,9408902456310104449197),(2032,42208019498034733861370114360411193400),(2033,963886880972759098),(2034,881484038617951225741583335492),(2035,107603032057855374236033092),(2036,8855491099956494237754),(2037,8634112170967121428518),(2038,1080981572541087827),(2039,1612349146919657510),(2040,534854176828936405283429826696),(2041,5111761502067953802405595924955196),(2042,42208100627673148689583893414104563774),(2043,15385719596536963022916),(2044,76775940139498095724789880),(2045,628949711139082007739427618984),(2046,628946083992661239888824565885),(2047,139651869827258),(2048,842269348727128227),(2049,8707921661966595645598),(2050,9298212981914779746415),(2051,986394983572717723),(2052,13135225826743652696132),(2053,631420755329866333891818274974),(2054,931007685482817522414038450344),(2055,129758144225455),(2056,138554169565276),(2057,5152356033651507408373378666446916),(2058,136351522816057),(2059,3080440),(2061,1040435979809579158),(2062,206720401080441),(2063,206724830511256),(2064,138554573144173),(2065,72846562137740641601667238),(2066,9372063014109139943492),(2067,1711499815500619836),(2068,873791797339652242),(2069,107603696185707707914534980),(2070,3473656),(2071,9298240005711164358724),(2072,5111781310923889757479282345263172),(2073,8117553791814291906722),(2074,1148549312391266462),(2075,77077728922094576617111708),(2076,963883583378350277),(2077,126452360929387),(2078,9372081032905696518206),(2079,8117553783566612283539),(2080,76171477274750963109363768),(2081,1062978718233256111),(2082,873787398487720084),(2083,98964435607611),(2084,345768095727875777970202977918452018937924),(2085,886441239310459122617369034876),(2086,1013431426891743404),(2087,9371954898027645567102),(2088,628946084214071732561247953070),(2089,113262516879511),(2090,5152326321881675633140641840980141),(2091,9372081025201866506308),(2092,114856217815451453128179771),(2093,138554572267623),(2094,7859186762798756733078),(2095,140202430947515),(2096,138554573111423),(2097,1071983718196175019),(2099,129758144315567)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451806,get4 s2451806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x6d416082c91fc1 0xdc23385d50d9a 0x3af400384db0afa 0xfd42f0851701e6) (w 0xe8c19f89db004e 0xc3c08a8385074a 0x42e085805d1d1a 0x9ee4828d33120d)) (q (w 0x42e02e86cb0215 0x2c6c3e9ce1112ad 0x29ac51b8fbb15e2 0x32c49a86d510e6) (w 0x2e240a88a5d15e3 0x2c9445a4b638f96 0x3dcc3668b62964b 0x1b2c1c285710ada))) (q (q (w 0x37347ee4b639d7a 0xd2c59d8a6704f6 0x7043858fe9112e 0x2d8c5c4902515ea) (w 0x9c28b8aff1d7a 0xfdc36583a5067e 0x42c2f585ed07ea 0x3a341878115070a)) (q (w 0x305c525410b80ba 0x3f6443888bb1462 0x1b3480d9025201a 0xe401385e11d7a) (w 0x292e1c283a50746 0x2bd413d834b1fd1 0x17b45c48f73204a 0x145c3658a4b15eb)))) (q (q (q (w 0x15742ad8559170e 0xc3c08a83850216 0x3ca085c05d1d1a 0x9c014851707e2) (w 0x1b2c74683a5067e 0x23d2085c10b00ba 0x371445c430f89be 0x306c4b7895f121a)) (q (w 0xc3e5188811061e 0x24d418788712039 0x42c50e8cf0861f 0x3202ec05d1d1a) (w 0xfc601c810b9856 0x20d226fc5f71261 0x5ea2fbcab9020a 0x14b44a7417b8f32))) (q (q (w 0x30bc81b479992c6 0x292e17980c8943b 0xec46ec87f307b1 0x90c0f843d988ea) (w 0x2e1a0f8c309060e 0x24a2121c5170ae2 0x249c49b892d1bb2 0x182c74990288fe7)) (q (w 0x373620e8dd496c7 0x24726eacf5502cd 0x33944af4df7961e 0x326afcd5f19cb) (w 0xc7c4754e1d80a6 0xc7c4764e8d9236 0x37dc48d4e99923a 0xb241554c17982e))))) (q (q (q (q (w 0x3af681d89309bef 0x255a56ccad9132d 0x265c4b3897f1bb2 0x25546ec897c9df7) (w 0x3bec32e898f12ca 0x21c451b8a310e16 0x168c7194fd990e6 0x25244ad896b0cba)) (q (w 0x3f647ee86d5132a 0xafc05c82c69fb3 0x25bc6728ae08173 0x3f7636a88711022) (w 0x25b27f0cc090de9 0xe27f4c95d1c9e 0x3f84825500d8132 0x40a6823890ea033))) (q (q (w 0x26744c28b751295 0x1be25bac98f12da 0x14b44c05037a052 0x1e644b65065933a) (w 0x24741ec8914a0d3 0x248448b89191226 0x14b449b43d99222 0x41ae2ae8927125a)) (q (w 0x2ca44b28eb112d1 0x3ac681b88891016 0x5dc836c4910e99 0x23544b688f10b36) (w 0x2572758ceb1131e 0x41ac3648eb11d66 0xe8c2f185e90ada 0x174363805d070a)))) (q (q (q (w 0x3ace362805c9d63 0x1774835c6c70745 0x1747598eb120df 0x419c6e68b569d63) (w 0x3ace18f88dc96af 0x3e7c5c3803500a1 0x3acc487405195fe 0x257a838c939170f)) (q (w 0x1b2402e4c439886 0x178c7589070a0e7 0x41cc02e83a30bd2 0x41ce0d982bea0e3) (w 0x17602e86c720e1 0x30025cfcb9f1a91 0x419c3484c01806e 0x19bc7d64d498c12))) (q (q (w 0x3d443448f28a0e3 0x41d62ae87370e3a 0xe2800d0010071 0x68401c5077a0ce) (w 0x5fc2ad9079a002 0x157c71885ed001a 0x276283dc05d067e 0x18bc5d4907d9cca)) (q (w 0x303c2da8c331312 0x27cc5188a5b1912 0x21e443885f714d6 0x249c49486d510e6) (w 0x24a42488b89126a 0x40040c581ad1fd6 0x24e42ad800d0072 0x15742af85591c62)))))) (q (q (q (q (q (w 0x41ec1d185e71e82 0x1b341d284250abe 0x32261c2805d067e 0x24c432e8afb131d) (w 0x27b4518888b0e16 0xc6c49c85b9105e 0x5a40c181630622 0x3d046448feb9712)) (q (w 0x157c83d85e70aba 0xe8c08a833f070a 0xe94014805d0d9a 0x33c42b590789913) (w 0x38940bf8b892062 0x38c41c285ed001a 0x322402e86cd067e 0x26541698ad89e83))) (q (q (w 0x3f544448afa95b3 0x22dc2488d8e9fab 0x2574485896d0daa 0x3d9456c8fd51342) (w 0x6b405582a9054a 0x2b6618d80392002 0x256c4d0852d1305 0x363e2dc8e451f7e)) (q (w 0xc446c7816915b1 0x15cc2b680390402 0x38945c483f70ae2 0x38c464483a3001a) (w 0x17419f83850d9a 0x1a4c7e94ad9822a 0x4002349c0350066 0x1ada7b2c039035a)))) (q (q (q (w 0xe48008c2d049a 0x389434987311dca 0x226c38546938d9a 0x3fac349489b8cba) (w 0xe940068e250052 0x1a4e36683851c62 0x1a4a585cb0b181d 0x32247a085e715b2)) (q (w 0x3f441d18115067e 0x35f401c469380ba 0x4004153831095b3 0xa9e01c81af0402) (w 0x38c42af855b001a 0x1a4c02e8115067e 0x1b3408a90749913 0x3b961d186930bb2))) (q (q (w 0x1a3c18c81650ba9 0x3d0601a803301de 0x16744398a371df5 0x3f567dc90310daa) (w 0x3d047ea856b054d 0x3224772800d1c4a 0x1b341c286930bb2 0x17408a833f1c62)) (q (w 0x255a153c9db0746 0x409c49b46938a5a 0x40842da89ed1116 0x1b241534c899712) (w 0x186449842a79592 0x265a772c6551593 0x3d0661a8ee51f8e 0xa9a7e9cfd30be5))))) (q (q (q (q (w 0x81c18c42a78d9e 0x3fae83289589fab 0x23544788d75132d 0x3b8e77188d49aeb) (w 0x1a32818c1cb04bd 0x419638e8571185a 0x1fc65ba87f12095 0x280e30b8a0317ad)) (q (w 0xfc25bac1fb02cd 0x15c400690010b8e 0x40040d780388b8f 0x24e46998932a003) (w 0x26546c488b0a097 0x269c13d827d2096 0x544179893901a6 0x175458c8bc10636))) (q (q (w 0x40047e0855b08ce 0x1fc0c485c7001a 0xfdc2f08e3119e2 0x276c013802907ea) (w 0xe141d283a3067e 0x9ee02e82a7022a 0x31c401c868b07e1 0x24d22e3c56d0ae2)) (q (w 0x8c45ba81b11fe6 0x7ec188831b0666 0xe142f9839f0056 0x409a5bacf9f01d2) (w 0x119c2ea4b5396a6 0x192c5a94d8988c6 0x754188825f0636 0x362401c90010402)))) (q (q (q (w 0x6943658bf51f86 0x3c42e3800d16ea 0xe1413d8f9f01de 0x75602e82a7022a) (w 0x15b4638810b13cd 0x344471885710cea 0x2243d0410b8bb2 0x9f40bb82cb001e)) (q (w 0x23bc4698949116a 0x5dc524400f92d6 0x265447588cf120a 0x302c30c8ee284f7) (w 0x21cc53585c79f8e 0x10f47e947a18daa 0x40042ad8677006e 0x341d080290312))) (q (q (w 0xa9c2ed8e310216 0x7542ec8d1119e2 0x17641d186cb00ba 0x131402a410b83aa) (w 0x38c481f833f027a 0x1746be800d01e2 0x3bc18c41d58216 0x7541038b538072)) (q (w 0x4540858bf91afa 0x3f646af410b80ba 0x40ca0eac56b0ab6 0x3f1e02e8b759962) (w 0x3f4e4ca8b0b1341 0x9b40ef82c913e2 0x3ef41cf802b02fa 0x6840748b89070a))))))) (q (q (q (q (q (q (w 0xe410083110636 0x27c612180ef0ae2 0x1f4c1818e111161 0x1b5c4398a371b62) (w 0x2424592896a8fa7 0x297406587d312b6 0x3dcc3e9cfa5134e 0xac0a8839f00fe)) (q (w 0xc4418d89f10666 0x15c42ae80390402 0x17ac1fa83f70ada 0xa9c08a83850bda) (w 0x3bc7e380070216 0x269e02e824301d2 0x6b43a88b0b04f5 0xc6c1a1826f04be))) (q (q (w 0x279c33e82010622 0x90c07482fb070a 0x27c47c8803893e3 0x42c15381150ae2) (w 0x17412180ef1f8e 0x9c412f49f1934e 0xe433e82010342 0x3bc4d389f10ae2)) (q (w 0x3f1c02e81150486 0x27c652e8a40934f 0x3044592c1c10e15 0x222444188331462) (w 0x3f1e7eb89349b63 0x3f6618d8fd71fa5 0x3fce4cc8b0b1349 0xd0a825c64b168d)))) (q (q (q (w 0x1974467507581d2 0x3c342dc8177119a 0x21cc5358b891e5e 0x3f6c49a9079992e) (w 0x41fe0d0825ea0f7 0x28c4840cebd0e15 0x24d4841c6d510e2 0x42e08589a71272)) (q (w 0x15cc0788db3207d 0x421609e8054934f 0x421e28b830d0c1d 0x45c0069085207d) (w 0xc640ff82050056 0x421684385151faa 0x3f52844c5150625 0x172845ce250a2a))) (q (q (w 0x422c81981152112 0x422608a805d0216 0x422484384392109 0x42e085805d022a) (w 0x40cc08586c7067d 0x10e608a805d2116 0x3f12819c5e320d5 0x20bc41b8a31147a)) (q (w 0x36c437a8feb1fca 0x2e242f4839f1f96 0x156c2ea9021173e 0xe423184670ad6) (w 0xc440fd82010056 0xe148198b751782 0x32c428b80e919e2 0x34756803883f7))))) (q (q (q (q (w 0x38c467881fb0ae2 0xa9c08a86c51962 0x7ee21c810b00ba 0x145c0748bfd1d05) (w 0xa9c08581fb1962 0x40aa6d8c43900ba 0x225441987c3204e 0x3fcc0e0870b112e)) (q (w 0xe146d88e839712 0x7ec21c831b20de 0x1c945cd4db18216 0xe8c2f481889d5b) (w 0x1b7c83286c70462 0x15c401c8ead20de 0xa9c08a8b751b62 0x10e46588cf10216))) (q (q (w 0x2a7a0fdc05d03f6 0x259c4c981c1107e 0xa9e4c48999128a 0x42e08586c503f5) (w 0x3fac4838d611165 0x7ee476896912b2 0xe8e6788dcd20ed 0x7dc12b8a1f0055)) (q (w 0x20fe75e8a408873 0x287e7f98fd314ba 0x224c05d80c30b31 0x290416482c503be) (w 0x69c12f864b0d42 0x3f4c7f98a1f04e2 0x10e4188831b1e5a 0x4541c285f104e2)))) (q (q (q (w 0x145c074800b0012 0x30e085837f0746 0x7dc1378fd9046d 0xe642f3802b030a) (w 0x156c2ac80390186 0xe8c074800b070a 0x42c1bf851719e2 0x116c23386b68187)) (q (w 0x2a7e0fb83108d43 0x2dd613986a10072 0xac6d8c39d0da1 0x3a408a8b751d7b) (w 0x9cc0154b758be2 0xe140ea86a1073a 0x3f2e82586b69f8b 0x3f1401c873b04e2))) (q (q (w 0x2fd45ba831b1fa6 0xe8c07483850be2 0x42c1bf851719e2 0x179c7e340c38186) (w 0xdfc1d183850186 0x10f47e540c38216 0xc6c1988fd31fe6 0xe413884390622)) (q (w 0x4541c285f11f8a 0x88c350803896eb 0xac198831103ee 0x4540618b750732) (w 0x145c67883a301d2 0xc42061c10b06fe 0x2dd601c86a10446 0x2dd41378439046d)))))) (q (q (q (q (q (w 0x1adc12685d49f8b 0x3f1475e4fcb8cf2 0x3af27e2c00b030a 0x3d0275ec6a1045a) (w 0x3d0680a8ee51dc6 0x3d04007c00f1211 0x3e9417984c5019e 0x163c0c581b30ab2)) (q (w 0x8b435b825f0e76 0x741c2802b074e 0xe433c830d0636 0x176c08a8fc51d7a) (w 0x145c07483a30bb2 0x30c085837f19e2 0x3a408a8fc517fa 0x42c1bf851719e2))) (q (q (w 0x82a2c7c0c30bb6 0x10e25bac00b16ea 0xc445ba84398496 0xe413a86a096eb) (w 0x3af677289368d43 0x23dc7a0c2d11181 0x1a8275ecebd1f8b 0xcc4197843d1f96)) (q (w 0x30c2ed858f16ea 0x3a4678837d022a 0x42c1bf83a30a2e 0x7dc81882368187) (w 0x23c458588ea8b1f 0x260c30c8ada96eb 0x3f662488ae09f97 0x3fce4ab898912ce)))) (q (q (q (w 0x1cc2815c9451386 0xac0fb80390ab6 0x40ac67f86d4a067 0xe641ce87310ab2) (w 0x33fe18883852066 0x197441788430bfd 0x26544c68c0f0c32 0x2e241c28cff1342)) (q (w 0xe145fa831103d6 0x69c12f4cff822a 0x287c2ad80392067 0x4547e987311fae) (w 0xe1418d86ad0d3e 0x62c5858fc8943f 0x156401c902b04be 0xe641ce873103aa))) (q (q (w 0xc347e98a1f0662 0x4541c28cff0636 0x756356869f01d2 0x25fc33388531a2d) (w 0x9242e38997128a 0x299c5358a310e16 0x171e36a887310e2 0x345c3018c911089)) (q (w 0x20dc41988431056 0x18642ce8cb5105e 0x26544a488d31306 0x2fd42e388ef1342) (w 0xe4224855b207a 0x84411b81eb03ee 0xdc41c285030056 0x2292224c00b030a))))) (q (q (q (q (w 0x36c422445c79b8a 0xe9a224c5bd0d2a 0x418c10548438d9e 0x112418888430052) (w 0x3a41be800b022a 0x176c2ec86ad0d3e 0x3af449a444983aa 0x156c01c825f0366)) (q (w 0x112418d830d0e62 0x1a7c35681d50bb6 0x33c428b81150186 0x30e085837f0746) (w 0x25647f58e4f12d1 0x24c4587893283ab 0x266c6988c0a8893 0x112453a8843932a))) (q (q (w 0xe1406190211272 0x30e085837f0746 0x8da422c31b046d 0x22473b4a1f849a) (w 0x4143af87770946 0x195437c8805086a 0xf413e87b90f86 0x30cc13e8a191cd6)) (q (w 0x21c452b8a6b138a 0x1b5426280c910e6 0x3f4c5ba8a5d1f4a 0x62c0e881d3034e) (w 0x163c12f831b0662 0xac136821103ee 0x12941cd839d0be2 0x357433e8371070a)))) (q (q (q (w 0xcc436841d19712 0xac0fb826f046e 0x1b5466c902a8947 0x25247e5895a94af) (w 0x295e52b8995131a 0x1244438881111ad 0x26844b6895d0daa 0x5a4251839914ae)) (q (w 0xe145c481d11b1e 0x128e0448e6a83a3 0x12ec06987a1001d 0xcc413d82f3098a) (w 0xe141ce83110636 0x3e2ec85db003a 0x25744858dc5116d 0x1f0c4088afb12da))) (q (q (w 0x1e8636a887310e2 0x2bec46bca851bb1 0x26844ad896b1306 0xc6c06589310f42) (w 0x13f418886d10552 0x94c0d98fa5001e 0x176c00e85d50316 0x19f46ae81d10bb2)) (q (w 0xdf408a83850a06 0x157467885710072 0x3a41d180c30ada 0x3e085837f0a2e) (w 0x17ac0e8ce790be5 0xe40078fbd0736 0xdf406185710ada 0x42c1bf83a319e2)))))))) (q (q (q (q (q (q (q (w 0xe9c2f3907a801f 0x1b341d183850d96 0x30e085837f001e 0x24e4154d03b1481) (w 0x295e52e87a19262 0x295c15f82c90f41 0xc441058253126a 0x3c366800b022a)) (q (w 0x30c014837f0746 0x3f744c847a18216 0x256a585d083129a 0x268c4c6894914be) (w 0x2e242b58b0b132a 0x2c2e7f9894494bf 0x26444b78ce516d9 0x204458582a9129a))) (q (q (w 0x24d452e86d710e2 0x156435b8ed70c96 0x22e2154c2710e56 0x20fc4af88f30606) (w 0xb2436a8873146e 0x295c0d38f2b057e 0xe4154857d126a 0x17c43d0831b14be)) (q (w 0x30c21e8399073a 0x33c408a83851712 0x145c00786cd0746 0x1764061c10b06fe) (w 0x266c30a88428553 0xaa439a4303932a 0xc440fb80390ab6 0xac1d383330e0e)))) (q (q (q (w 0x3c3658cf1022a 0x42c1bf851701d2 0x1a7c6d085d48553 0x5dc462469f8e0e) (w 0x1c0435047a191c2 0x93438086b6907f 0x1a7c41f86790baa 0x2c08a80c30bb6)) (q (w 0x3f441d18cf106fa 0xa41bf800f0d96 0x1752061c10b0552 0xc44105825304ae) (w 0x175452e8aae8d3f 0x6a481283031dae 0x33c42ad85590072 0x17ac1c285f30d9a))) (q (q (w 0xaa428b83990186 0x42c1be837f0746 0x1f4a41fc00f022a 0x13f46c481ab03a6) (w 0x210e2f985eb0afa 0x402245cc9f11271 0x21c45358a310e16 0x2ebc16486d710e6)) (q (w 0x6a42ea864b1172 0x1fc421856b0072 0x35742f985eb0012 0x193c717484381d2) (w 0x27c630a88b98b3a 0x268c4a4899b1306 0xc6c41f8843132a 0x30c2f58fc10d3e))))) (q (q (q (q (w 0xe1415480290732 0x33c41be800b022a 0x3c36586cd0746 0x30e085837f0a2e) (w 0x9b438387150b1d 0x17b41cc802b0666 0xaa154cf910bd6 0xfdc1cc87d3108a)) (q (w 0x94c12681b307ea 0x17546ae85f3030a 0x3e44154868b1cf2 0x15c42b6855d0072) (w 0x2c08a83850186 0x1fc1d18cf106fa 0x3c36680090d96 0x42c1bf851701d2))) (q (q (w 0x30e6058930801f 0x21cc53589371592 0x302a154c3850daa 0x265430c902d13da) (w 0xaa61c282a91342 0x163e085837f0746 0x1a7e47d8af31151 0x3fe23e9c31b204d)) (q (w 0x17642f38fdb20f2 0x3cba41fc7210e56 0x178474c8e8d0c9e 0x1564812830315ea) (w 0x219441f87350ab6 0x210e1c28cf10a2e 0x3e9452e87cb15e1 0x21165c485ed1ee6)))) (q (q (q (w 0x24d44988e111265 0x21142ea81b314ba 0x15c42b687150072 0xfd41fb883f1086) (w 0x1c1c36586cd10ca 0x2bfc6098e030212 0x163c28b8cf10746 0x2408a8385001e)) (q (w 0x3e085837d06fe 0x265a2c7c2f90581 0x1b24773483f8b3a 0x178c36383a70052) (w 0x145c0748439022a 0xe4007872d06fe 0x210e085855f0ab6 0x1b1c422c8650a2d))) (q (q (w 0x210c1bf855f0bc6 0x3c362810b001e 0x15c475680389087 0x295e363800e90cb) (w 0x15f401b86df0d41 0x10e477346a18bca 0x15ac01c86df0d92 0x3a442181150d42)) (q (w 0xdfc67888650a2e 0x295c1d380290216 0x3c362800f0bc6 0x1a860138d008873) (w 0x178c0048a57074e 0x42c1bf8439001e 0x255c6f988b08873 0x2514467896711d6)))))) (q (q (q (q (q (w 0x302c65a88ce9087 0x295c60588ea94af 0x408444b883314af 0x297c224893894bf) (w 0x2abe2ae83850d92 0x40845c48fcd1885 0x1b1c55785e90bbe 0x15742ac8439070a)) (q (w 0x42c1bf83a3001e 0x40845c485b4955f 0xe1459288971066 0x2c1c28dab2026) (w 0x177c5cf4af186fa 0x1a4c4bf4af58bd2 0x257445c89848d27 0x23ea45cc9971296))) (q (q (w 0x725b6c9010a5a 0x224c0db80d30bba 0x1b2416082bf00fe 0x2457886e50dce) (w 0x3a43638d5d0016 0xe4233856b0a2e 0x15ac57a837f19e2 0xdfc67883850072)) (q (w 0x29412982be95eb 0x1fc1a180d30622 0x1b9437386c909b6 0x2961d3801d0052) (w 0x7dc5bac31b0621 0xe642ee802b1912 0x241c280a503ef 0xdc2be8d5d06fa)))) (q (q (q (w 0x24bc0df88b8814b 0xe6676390211266 0x1b1c05285e90bbe 0xe8c007811515ea) (w 0x145c0748cf10872 0x296557810b06fe 0x3d421b3c3671261 0x7dc2f78af58dbe)) (q (w 0x35447da41f7870a 0x177c3f88b892042 0xe436381f70bd2 0xe1405285710ada) (w 0x10e41d1800f022a 0xdfc28b80e919e2 0xe2052caaf0216 0x17be2ad81f78abe))) (q (q (w 0x245a3f8c4670d1d 0x3a3474c89111122 0x2246810904f01b2 0x2abe2b5856f0071) (w 0x3ff2448c6c91121 0x22442ee81b713ea 0xe147e1800b15e2 0xbf43b48a069123)) (q (w 0xf641538ff5112a 0x7045928aa51d06 0x17a42ef8ec71712 0x1b1c5578fc31122) (w 0xa9e1c285ef0fe2 0x211217ecb891a9d 0x1b7c2cc43d98066 0xfd428b8c130212))))) (q (q (q (q (w 0xdfc0048fd107b2 0x26723f8c6c7054e 0x3fea422d0211172 0x17a42ee88b98d92) (w 0xa9c36387f107b2 0xdfc1d1800f022a 0xa9e05284390216 0x9c1ecc6c7074d)) (q (w 0x1fca121c2431826 0x40842da8837147a 0x90c1cd85dd1712 0x294153855d0ada) (w 0xe8c0078009070a 0x1b1421c810b06fe 0xd5c798400f801e 0x11041d280a58a22))) (q (q (w 0x42e007811500ba 0x1c4a121c4bf001d 0x1c2c44b880b14ce 0x14640ff89e11abe) (w 0xb1c18742a78ae6 0xfdc2f380cb036e 0x1b341d3807f07ea 0x1fe10480250cda)) (q (w 0x14641c286cd2091 0x1fc6a483a70bc2 0xa9c10480250aae 0x15cc09e81330486) (w 0x192c2f78aaf0072 0x26b44e88dcd20ce 0x143c2208115070a 0x42c0058009001e)))) (q (q (q (w 0x3f0c56a830280ff 0x24d2104d02117ea 0x151c15442a7a022 0xaf2154c07f001e) (w 0xc3e38588950f86 0x15742ac87bd20ae 0xe1413786b70c96 0x17bc154807f0a32)) (q (w 0x150c015858b0b1a 0x25a21bfc00f0882 0x415c72789671a66 0x15641bf8fc10576) (w 0x3c28c83850aba 0x1ef215dc2a900fe 0xe141d385d906d2 0x1104154807f0a32))) (q (q (w 0x4942354369801e 0xfd632e8eea86ff 0xc4c5148df72081 0x415c2ec85e70306) (w 0xe141b4856d074e 0x2c2888519022a 0x464012807f0216 0xaa415d85570236)) (q (w 0x3bea0c1c00f0882 0x21cc51b87c316ca 0x3ee47f481d50daa 0x7542b6820883ab) (w 0x14641c282bb0306 0x60e154807f001e 0x1cec01c867d1e05 0x27842b885730e42))))))) (q (q (q (q (q (q (w 0x75600781830a82 0x41e2104c33313f5 0x24d41c289390d9a 0x11041d385d90bce) (w 0x75400781830552 0x94c50f41d580fe 0x14641c287048577 0x3c15481d500fe)) (q (w 0x28c459290088553 0xda6439887114d6 0x1b54181c3031345 0x192c63b436986d2) (w 0x28c48048c170e16 0x1b54439887114d6 0xdf41c2830306d2 0x42c557820903aa))) (q (q (w 0x3c288818313c2 0x1fc154856d022a 0x11042f183d880ff 0x172085c07f001e) (w 0x419c3a5405d86ae 0xe1429e85ef074e 0x3c28784410a32 0x1720c1c10b00fe)) (q (w 0x1760078511022a 0x26144a58b3f1339 0x82c705889083ab 0x17740128c0520a2) (w 0xe9c2ab800b0bd2 0x60c6008243074a 0x1fc0078441022a 0x41b449441838216)))) (q (q (q (w 0x8dc0b48b89124e 0x83c13c8ed3066e 0x17a42ee905106ae 0x174600800b074e) (w 0x60c4f085410a8e 0x110428c8115070a 0x42c03f800f0a22 0x20f46a8901880bb)) (q (w 0x3f7c8108b890dfe 0xd5c758839b0072 0x14442878519070a 0x3cc42b98571022a) (w 0x60e085805d001e 0x20ac44586f503a9 0x4084061883713da 0xe140c185dd1516))) (q (q (w 0x1574085800f0a32 0x15c4638811500fe 0x2ca44b640c380ba 0x28f44458fe112ba) (w 0x40842da883713da 0x177401c90671712 0x14641c280c3074e 0x42c007850f0882)) (q (w 0x1742b9857100fe 0xe9a02ec07f0d8a 0x30e121800f0882 0x60e2ab811b0625) (w 0x60e0c1820913c1 0xe40c186c51171 0x90c06185e90bba 0x15642b6856b0ade))))) (q (q (q (q (w 0x110408a810b00ba 0x3e03f800f0a22 0x255a02ec22d04bd 0x1fe4b389951c9e) (w 0x30e4a984751275 0x24e2085c01d1495 0xaec0db4115983a 0x75641988288307)) (q (w 0x2652107c59d1261 0xd0a121c98d1622 0xa476142798462 0xa040c787648553) (w 0x1ec413442bb82d6 0x8441bf43038ece 0x146479886f90b0a 0xda63398ea4866f))) (q (q (w 0x14fc826437fa01e 0x10e68078bce87b3 0x1a422abc7c317ad 0x59c20e860b04b6) (w 0x35222c5ce25040e 0x107c1c1860908ca 0xc6412f8f948dff 0x24ec29689408e27)) (q (w 0x14541c1800c8e77 0x1d9639d894a8e97 0xc5a3dec2290621 0x81c00647f18c0e) (w 0xf74215847a8fe7 0x9fc18243db87b6 0x200c1ed43dd8642 0x25400643db8e8e)))) (q (q (q (w 0x14dc29a875a88f7 0x22465d6890e8e8f 0xbfe44a82ff0aad 0x365a2abc1771c81) (w 0x8740838451190a 0x303c57d8a050862 0x225c4198eeb1c82 0x1c2c44a87690f86)) (q (w 0xe5431685b49173 0x63c1db85c29347 0x360c37c418f8006 0x3cf437c43b78a6e) (w 0x2c042968b7d0f1a 0x1f7c14583548f1b 0x133415880310672 0x2c6c248812b008e))) (q (q (w 0x2d1400743559986 0x374c2c347df870a 0x275c40189b508f2 0x14c471d49ad8046) (w 0x27ee1948e5093eb 0x1d02503c417088d 0x1fb40c78ca51b96 0x275c3ad875f071a)) (q (w 0x1f0c0bb89fb0b72 0x268c4bb887913e6 0x63e2cd887314d6 0x29ac3168da31d69) (w 0x14fc22347ed8f86 0x3250fc635082e 0x10d42da4a2993a2 0x6443328bb29497)))))) (q (q (q (q (q (w 0x18d40078a1e8323 0x8f412281c2943f 0x3cea11ec23f0e1a 0xd54494423f8662) (w 0x20445188a8d0e1e 0x27cc0c8859b10e2 0x156449386d710f2 0x11c3bd8090848b)) (q (w 0x124409588050ed6 0x1c3c2ac89291986 0x20440c88927151a 0x21e443889f31462) (w 0xb6c2cd86d510e6 0x1e32122c24505a2 0x24dc49687ed031e 0x21ec41587c314ce))) (q (q (w 0x198c518870f06aa 0x20444398a410cca 0x63e2cd86d710e2 0x31e4168c5371a31) (w 0x63a3bdc91706ab 0x63e12285f107a6 0x299c3f6878d1259 0x21cc43d882b0f86)) (q (w 0x91449b88711462 0x63e36a818f05ae 0x26b2545cd1b18f1 0x2df44bb8191151a) (w 0x1fb44f98a311056 0x21c443d8a6714d6 0x254c36a887310f2 0xf4c34a818f12ba)))) (q (q (q (w 0x63e46082450be2 0x182c125822d04e9 0x157c2ad8f430d6e 0x150439584890e0e) (w 0x2fac7d842458c66 0x12142234aa59e76 0x10bc2da4af1882e 0x1d9c3ff8479072a)) (q (w 0x2c462c285831ba6 0x12b462282a311b9 0x206c0ba8221144e 0x14ac29786cd135a) (w 0x166c34a892d1622 0x152c223481b951a 0x2c963198417090a 0x29ac3dc882b1035))) (q (q (w 0x199436a887310f6 0x1b544388a310e16 0x206e122892707a6 0x22fc01583351e75) (w 0x1b344d680d90422 0xd14588852b0a5e 0x1c2c546870f0cca 0x28c441588cb0b36)) (q (w 0x21cc438887b14d6 0x91440d88c50daa 0x3c59283d30d2a 0x420c2f8818f0c66) (w 0x1c4006418f925e 0xe7c2a28446848b 0x151631a8417090a 0x145400c80b720b9))))) (q (q (q (q (w 0x165c30483fd083e 0x15642af8f431c56 0x13bc29e855b098e 0x2de00785f10912) (w 0x3cc437c81ff16e9 0x2a2c487481b8a32 0x8fc3f68977125a 0x2a343878345126e)) (q (w 0x21c453587c31462 0x26b245fc6d510e6 0x24dc5f28da50896 0x28c4415892d11ba) (w 0x198c3328a6b0f86 0x3cbc439887110f6 0x23041e988bf192e 0x63c2a280b7117f))) (q (q (w 0x24bc34a85f12106 0x21cc5358eb6816f 0x131c3678385192e 0x184c27785990222) (w 0x24bc45f85f089df 0x1a945f68f3109de 0x1a5405b86370d46 0x17c4841818f0a8a)) (q (w 0x2de49a818f0d96 0x50e4da84790285 0x63e33183b50b7d 0x8c4eb88030285) (w 0x11e610280388287 0x3c42b583190ade 0x1c2c59e824289df 0x26344ca865d1172)))) (q (q (q (w 0x7fc0c082368487 0xf7a45fc32f04e6 0xaa217c011085e 0xd1418c49ad9f56) (w 0x252c788895c9623 0x441ef4b25931e 0x18c4032842e967b 0x1fd44268755096e)) (q (w 0x1d046528a3717b2 0x21cc43c8497092a 0x2c8436a883502e2 0x2574478859b0726) (w 0x309a217c98f1296 0x125620f83831582 0x213601c86730b2d 0x2c7bc4ac1801a))) (q (q (w 0x2d962fb8762968b 0x249a426cdd71099 0x166c4974b9f8a5a 0x2f5e225875a979f) (w 0x22fa55ecabd1649 0x28dc4e648bf8c6e 0x112a4e6c39314d6 0x3eb24d8cb151362)) (q (w 0xd1411f8bd9804e 0x28c4385870f0c96 0x2dc45f86d510e2 0x287e2438a1e97eb) (w 0x2dc602c5e71249 0x1f0c3f68354982f 0x243c49386d510e6 0x8442cd83af0e1e))))))))) (q (q (q (q (q (q (q (q (w 0x31e4487435594ea 0x29ac3f68ae50c5e 0x249c2cd86d510e6 0x29d42cd83af0e1e) (w 0x287c1aa802b01ee 0x1dea1aacc1717ea 0x166c572862f0f1a 0x1c3c3f687c314d6)) (q (w 0x244c2d58a8a8ef7 0x20ac387877b12a6 0x299c3e187ed1462 0x1b54439887110f6) (w 0x166c60b83af06aa 0x24dc4978bf5051e 0xebe14c84b286ab 0x5c43ad8ca50ea6))) (q (q (w 0x2b9410f88dd13f6 0x28dc2cd83931642 0x249c53587ed0f86 0x1b544398871124a) (w 0x32945b2477b8bce 0x10d43188849109e 0x2c840bc8171085e 0x257455e88f10726)) (q (w 0x1a542cd877b1296 0x10be2fa85e7037a 0x1dee1c886bd071d 0x199c22a844f1449) (w 0x9243bd875b10a6 0x112c4fd870b0e1e 0x28dc3e187f51462 0x21cc43c887114d6)))) (q (q (q (w 0x25544c788e90daa 0x5c40f8444f9286 0x1eb408280ff0542 0x16ac387897b18f2) (w 0x1f443f68a3116ba 0x21cc43887c30f72 0x113a3c6c27f0642 0x179c34a8355085e)) (q (w 0xd5649a85f5016e 0x131c79d8ea30c85 0x34446ac8bec885f 0xec461b444f801e) (w 0x1eb6452892911ee 0xac1ab855f1ee5 0xc6c37c853901ee 0x129428187ad1e76))) (q (q (w 0xd142ad8a1f0b02 0x1c3c3f688dd0896 0x21c4408892f0f86 0x137427886d510e6) (w 0x1c3c3258345085e 0x14f42278a1f0e16 0x1b3c53a89370bce 0x10be60b8355016e)) (q (w 0x12523d6c6cf06a9 0x3419b841f1ab2 0x36dc557433791ce 0x30e4277800d083e) (w 0x1c2c325870f068a 0x204783802a9093 0x38c45d58357082e 0xd1419b88e301e2))))) (q (q (q (q (w 0x213e5d58928866f 0x24b468b87670256 0x166c54683370896 0x1f0c40d8c390492) (w 0x1c2c325870f068a 0x206c2278849125e 0x299c3e189f31056 0x1b54439887910f6)) (q (w 0x2dc2f3870f068a 0x10bc3d68c1706aa 0x3a42a48516866f 0xd0a227c41f092a) (w 0x3cc481f813d1e0e 0x13bc1ab83131802 0xd1461c800d01e2 0x113c385870f0c96))) (q (q (w 0x21e453589f30fbe 0x263c2cd86d510e6 0x10bc3d68355066e 0x1e34487433794ea) (w 0x17d43678a8d11ba 0xd5436a892f126e 0xcde49a8a75066e 0x197438588b91659)) (q (w 0xcdc8414355928a 0x10bc12189a0885f 0x1a2121c503066e 0x16240b883df0162) (w 0x125c673801f08de 0x2b9441a84b70c62 0x1fd451b83931642 0x21cc535887b1056)))) (q (q (q (w 0x32ac2cd86d510f2 0x166c5908ae5043e 0x7e36a887314d6 0x2c648b827f11cd) (w 0xcde48a827f11c5 0x29ac4028cf70b71 0x10be61c800c87bf 0x239c058839307bd)) (q (w 0x7c49243df9282 0x25ec3ba881907be 0x21cc3788695121e 0x28c43878a8d0b36) (w 0x1b3449386d510e2 0xa6455c401f8bea 0x113e7a7870687bf 0xd145528beb17b1))) (q (q (w 0x28c4385870f0c96 0x3012237c6d510e2 0x69c6f44495909e 0xe460f8495068a) (w 0x156c2af8a750e1e 0x11bc00f846f0ab2 0x2dc49786cb0bce 0x2cf200fc9350486)) (q (w 0x7c49840b78eae 0x90e5188bb8803f 0x201200fcb67003d 0x9fc0b889cd15fa) (w 0x24d400f892e88df 0x1ee46538804803f 0x19cc61e449594d6 0x124447d449797da)))))) (q (q (q (q (q (w 0xb5c24a8a44896f 0x9fc3a9458982ee 0x1dd612a83128c63 0x1ada3c6cf0f01d2) (w 0x7c49c47ad8496 0x1adc16e860c803f 0x2066021806a8c1b 0x29ac509817908dd)) (q (w 0x25a40df896c9037 0x25640df895c9093 0x22e637a8936909f 0x25ee497801f20b5) (w 0x324e6ca311905 0x260250fc86f1ce2 0x25ec49c4a25837e 0x281a53ac6cd12f7))) (q (q (w 0x5345f04a8b8906 0x2af627b82eb00ee 0x1b5c4388a311121 0x403c15f8a5d15fb) (w 0x11842898691062e 0x8c45f8860f0c96 0x17b45e381cb03b2 0x278431d854d14ea)) (q (w 0x2a92289c01f12f6 0x278431d854b20aa 0x183c2308690954b 0x18ec3f0826d17e2) (w 0x18ec129905084db 0x2c8600f897b13c2 0x2bf616482e515f9 0x9b411b8b2103be)))) (q (q (q (w 0x17b400b8aa50d36 0x278431d854d0bd6 0x18ee289801f12f6 0x2a960c589c114f9) (w 0x5c0ef8933125e 0x28c434d88909643 0xb2417286d710e2 0x18ec199822d1642)) (q (w 0x17ac2f689e10a26 0x1d02289c97b003e 0x3ce42dc838d166a 0x244c47a859b1422) (w 0x28c45d6891911b6 0x21c453587b913e6 0xec36b887310f2 0xafc0068a5d0f96))) (q (q (w 0x10e4807821102fa 0x105c32586910056 0x27445ab8dcd17e2 0x18ee0b486390d96) (w 0x15645008c571c59 0x183c23086910abe 0x1a5a4e8c14d0c16 0x285442d85bf10b2)) (q (w 0x194c508882f14d6 0x2744309892f0b36 0x34c0058079074a 0x9c012814d030e) (w 0x2f1c0e581d90c76 0x17ac27b801702d2 0x17b44bd8a751266 0x2e8c11b41cb803e))))) (q (q (q (q (w 0x105c015855f04da 0x76631c855b16ae 0x2d8a136c78d0071 0xe40368a990406) (w 0x2242101c0d101a6 0x21c4518892f0ca6 0x80c16482e50dae 0x1bfc2ad855f04da)) (q (w 0x53427b8017001e 0x1f7c53841d983b2 0x1a5c234859b0ca6 0x21e4535885f13e6) (w 0x5c36a865310e6 0x7c2f584f70bda 0x764101c613125e 0x17ac2f689330396))) (q (q (w 0x2c720e5c97b003e 0x5a449781d98b36 0x8ec21589d484db 0x1a6434b8a7d042e) (w 0x29ac42f89f31d6a 0x1b5458e887310f2 0x17b40de859b0ca6 0x3dc499892f003e)) (q (w 0x1cd438386130c72 0x144c4bd801f0396 0x85e00f89328397 0x62c0ef82e51121) (w 0x21c44f98a3114fa 0x194c116823110f2 0x2bf4069463b8daa 0x18ec19d814d022e)))) (q (q (q (w 0x2a2c7a7892f0ca6 0x5c53a897b001e 0x85c0e585130bda 0x80c00f85eb09ee) (w 0x194c57e4203842e 0x8c411681de8a27 0x4f4275857c8c77 0x44c08b8be1178a)) (q (w 0x144c552863b0676 0x2d5c20b8f4f125e 0x5c53a897b1b9a 0x85c0e585eb0bda) (w 0x2eda101c01f0406 0x27cc34c8a7d0a26 0x194c00b887910be 0x17ac2f6826d0daa))) (q (q (w 0x184c4ef892f003e 0x25ec0e582170406 0x7045a341cb926a 0x72e49a801f0396) (w 0x2c3a101c9c11505 0x31f210bc8711462 0x225c388433b98d2 0x17ae0ff8e428a27)) (q (w 0x237452082d91149 0x72c53a89330ca6 0x1b5a00fc92f003e 0x7c49a41cb842e) (w 0xcee248833a803f 0x166c50889c90b69 0x7e00f89388c77 0x330a34bc05f1391))))))) (q (q (q (q (q (q (w 0x8ec34c4145828a 0x27cc42f86571766 0x1bfe2ae801e8477 0x7c337850f0c11) (w 0x1be037800c8e23 0x23dc48789c71181 0xff239ac345125e 0x105c78f485989fe)) (q (w 0x271e20b860892f7 0x7fc19785eb1451 0xac00f866f03fa 0x1c4400785f115e2) (w 0x19bc4e3802a8bd7 0x271c45f85ea938f 0x40fc63f45eb803e 0x36cc1b08609040e))) (q (q (w 0x94074823f135a 0x7c33785eb004e 0x317479445eb8e22 0x1c4600f90711bae) (w 0x15b461186ab10b1 0x249a42cc01f0e3a 0x20444d6c9291986 0x15404086d510e2)) (q (w 0x1dc617800d0ada 0x27462b9884c938f 0x7c2f58b45138e 0x21624e3c711004a) (w 0x642f880251e3a 0x3c37f89c713a2 0x17ac3888025168a 0x216600f866f0c16)))) (q (q (q (w 0x330c2698d3b12a9 0x1542b680811252 0x340398c2f001a 0x1b54438881113a2) (w 0x945a288590bce 0x17ae00f85eb0e22 0x3a411f8db313c9 0x1c4631a8bed047f)) (q (w 0x15404080971359 0x21c4408800d01ce 0x3c7438e485980ee 0x21644d6c41f0c22) (w 0xff42b883d090b3 0x6427f89ad074a 0x21662b686d510b2 0xb2417087350e39))) (q (q (w 0x9b603b826d0556 0x6427f8c2307f9 0x24dc37b831b04da 0x1c4442c800b074a) (w 0x2fb435286130be2 0x21cc3e186350c6e 0x17ac351856d0daa 0x7c36686ff0cde)) (q (w 0x1a960ed82aa84db 0x143c3088f551e39 0x19bc38e85710ae6 0x2bfa388c6370d46) (w 0x2552039c07318fe 0x33a39acbab1986 0x1842352c2eb0d4a 0x1a940a9811d0a2a))))) (q (q (q (q (w 0x3c742b987350102 0x1cc2b689290e3a 0x15cc5398dd480e7 0x1cc0bf85710e3a) (w 0x249459286f70636 0x179c27e823f0e22 0x18dc5f6861304da 0x21cc3e18a6b0c6a)) (q (w 0x15b436a88711022 0x1bfc33785eb0d46 0x1ce367801f0d9a 0x7c33781ff0c15) (w 0x3d740fc89e6847f 0xcf433781fd030a 0xe2136c01f047e 0x15c438e85731b9e))) (q (q (w 0x7f40c2833d04da 0x7f600f823f0cde 0x143c383822713b9 0x15c438e85732006) (w 0x19bc01281fd0e42 0x9c83841fd803e 0x15c44fc871c844f 0x19bc23c860a84db)) (q (w 0x11e600f85730ae2 0x3c722f5c0730da1 0x371c305813f109a 0x19bc0fe84790bd6) (w 0x1b420fec073003e 0x11e600f80730e42 0x89a1d1c41f0745 0x1adc306848b03f2)))) (q (q (q (w 0x15c42b9803904e2 0x11e40fe85e70dfe 0x1ada0fec01f0cde 0x27842a582730916) (w 0x11e6013897a844f 0xe8c2b885731581 0x7c11f8f31134e 0x15c4805423f83fa)) (q (w 0x7e47ae45eb8ae6 0x47427981528c1b 0x1a960738075098e 0x1514006860d0056) (w 0x6142f583a30072 0x179c2b88573109a 0xcf439481fd001e 0x7c3908073047e))) (q (q (w 0x18340fc90308dff 0x2fc02a41f98d5a 0x1d4263811d0a02 0x340fc802b01ce) (w 0x17ac1d18a070072 0x15cc2b68719109a 0xcf437f85f10ae2 0x1c8439486ab047e)) (q (w 0x3c039801f0cde 0x9c401c40bf83fa 0x17c424586b703f3 0x19bc6e7871c8c1b) (w 0x1a9483846ff867a 0xcf41d1800d0dfe 0x179c01c884d030a 0x11e4337800f0c1a)))))) (q (q (q (q (q (w 0x17ac2b9855d0ae2 0x7c03981fd017e 0x2fe0fe86cb047e 0x243c0fed0470ded) (w 0xe8e43987c3047f 0x24da23cc6d5126e 0x1cc23c45eb83fa 0x1ce05f86330c26)) (q (w 0x279a217c35f085d 0x2fc35180731736 0x3a5c4964073803e 0x2fe15e8693124e) (w 0x21cc23cc7c3126e 0x2b241d1460d8daa 0x1cc36786a58daa 0x7c39086ff926e))) (q (q (w 0x7c39087290c1a 0xd8c38e471180e6 0x18324bdc67d10b3 0x7c2ae80730dfe) (w 0x253c5b9893a8c1b 0x18fc11346ff92aa 0x3f8c570422793c2 0x18fe48c89151222)) (q (w 0x258c4718ca31035 0x21ec4158873129e 0x3e84493481b8daa 0x21cc53588dd162a) (w 0x49a4d3c9250daa 0x20140f6804b01fe 0xc6c13f8305060e 0xd143e8870711ba)))) (q (q (q (w 0x14ec58a8786824f 0x2b9407b843111c2 0x49c309863d0b6a 0x1bc440d83ab0e6a) (w 0x21c4408887314d6 0x124431841278daa 0x7b649d893d11be 0x18fc0f68127134d)) (q (w 0x1c7436a88711022 0x2c2c52182270d9a 0x17c42b685710ae6 0x20440398b890a06) (w 0x183436586d510e2 0x231a093c01f0e22 0x7b613f894f0b12 0x9fc0f68b1b124d))) (q (q (w 0x1b3448788dd188a 0x179c2b686cb1712 0x7c3068073024e 0x1b5a093c01f0aba) (w 0x1a4c4cb41ed9efe 0x170c1598752844f 0x17fc6cc86028567 0xc443ad81eb0fee)) (q (w 0x10c418d8107043a 0x303c57d86191c82 0x24c449b830595be 0x14ee53587c30ed2) (w 0x1c8438c86d510e6 0x1cc5c4801f0a06 0x290c1364073824e 0x1cc2b98571024e))))) (q (q (q (q (w 0xd747b04073803e 0x9b633e871c824f 0x375a039c0731269 0x1da4182458997da) (w 0xd5a182ca6b0f86 0xd7c7c845f18a22 0x18fe7e7899c8c1b 0x25b4485849110c5)) (q (w 0x3aea388c92112ba 0x4ec06847358f86 0x168c60a41318262 0x206e2cb8a1c8f0f) (w 0x18c2431c4ff1ead 0xcc34649a78b46 0x9fc58d49ad806a 0x27462cd88e8938f))) (q (q (w 0x22824eec4311495 0x277e47d88d915ce 0x24a2185c0350615 0x19344b449e59636) (w 0x28064b48c6312ca 0x2292503ca951239 0x287649388dd1682 0x3fb44c989a711d9)) (q (w 0x14b476549a79316 0x1a5e03386969453 0x257a502ca051261 0x259a525c9570cba) (w 0x3f9a538c96f0cba 0x1b247694a758726 0x2a2e6a188c694fb 0x24e2552c1610019)))) (q (q (q (w 0x2bc64998ac1837e 0x2bf64af83931299 0x24da585c4450c91 0xd472d4af195e2) (w 0x21a616588689643 0x2372576c39315d9 0xec44924b2584fe 0x2cf602f8d6c965b)) (q (w 0x22925a2cd45095d 0x9743424b6380ca 0x34bc460468586ca 0x166c1c98b4496cb) (w 0x2dce248892896cf 0x25b25d1cc691129 0x39a219dc9a50676 0x28944c34bad9dfa))) (q (q (w 0x24ba512c98512fa 0xb344524af195e2 0x28ee16a8a3a9767 0x22bc4a18bb78922) (w 0x23364b288e9119a 0x2f161d4846907f5 0x257a5ecceb903f9 0xbbc377484f909e)) (q (w 0x13e417686ee97eb 0x2fd627c8bf4980b 0x377a581c49d1605 0x2e244024c0f8752) (w 0x305e5e7876e982b 0x2254419846f1425 0x1894313870d112e 0x11be329859b1c5e)))))))) (q (q (q (q (q (q (w 0x7c24f2c9e51269 0x6542e04c2f807e 0x338c39c41958cae 0x358c5ae46578eb6) (w 0x1ce2619c27f0a5a 0x275c3ad89b5032a 0x30f62138d96832b 0x135a20dc0370835)) (q (w 0xa3c52e44d788c6 0x315e0d98cde9887 0x378a638c4891da9 0x169c15d4c7d84fe) (w 0x10be343842e8577 0x219a24bc025092d 0x146c2c1486784fe 0x1462608050990b))) (q (q (w 0x3b5a644c0331db5 0x9fc3ca4c918066 0x403c21d8f1a8f2b 0x175401c82550c22) (w 0x1c7409f8ca394e6 0x1c9c653c55d0ace 0x15dc6514cd98cfe 0x19fc2b68d6b0aea)) (q (w 0x322609f8c889947 0x1e52671c5811c29 0x5c7904795851e 0x33fe68a8e2299ef) (w 0x1d7217fc61705fd 0x124c3b046618cc2 0x189c0bc8a108ebb 0x340603384b08ec3)))) (q (q (q (w 0x3446033852f0961 0x2fde27b848917ed 0x346624d83b31665 0x1aca698cc331259) (w 0x2dcc6984d338bca 0x18ea5b9c90f124e 0x2dcc6594d318956 0x2e8e5d18c8296e7)) (q (w 0x15f409e8133177d 0x13ec00b85e91876 0x9b6392826c9a77 0x1ae45cecb9d0d65) (w 0x2dce5e78b729a87 0x2aea699c2711a65 0x2aee39685e30912 0x2aec5d18623133d))) (q (q (w 0x7f401c8613124a 0x1d4c3c988831fb2 0x9fc14789370ee6 0x157c49389290922) (w 0x2aee5b9855d0ab6 0x2aea5b9c4f51aa5 0x2f3c497890f0d8a 0x3e225d1c9351577)) (q (w 0x186c2064d4985ca 0xd8c1364d4f98c6 0x354e0cc87e69aa3 0x24e25d1cba31da1) (w 0x2e8c49a4d599906 0x79412681ba9747 0xa1462f41bb83d2 0x2e8c75689e698bf))))) (q (q (q (q (w 0x107c3f94d5f8da6 0x108c005820a8fe7 0x44c3c647f38fe6 0x226c498411382a2) (w 0x1543f9489b925a 0x145c1a18027022e 0x4fc5ff831906ae 0x30043eb8139027a)) (q (w 0x1b143698ba30afa 0x9f476447f39abe 0x26944868c190a5a 0x30664af898719ca) (w 0x24dc497889b124d 0x35b63e68fb49137 0x2ffc1898345126e 0x375c07486130a2e))) (q (q (w 0x1b4c5d1889b0b12 0x1fcc49c845f0d2a 0x162649486c51abe 0x30e2369c6970535) (w 0x1c3c38583450c96 0xb045b782c68fe7 0xd5c75080549137 0x1a1c7524b6f8fae)) (q (w 0xaa45854c3986be 0x358e13e8d629abf 0x20cc4058d110c75 0xa0c3118fb51112) (w 0x16244968ecf1266 0x24a449789270922 0x262461c80388b13 0x16262c489369b1f)))) (q (q (q (w 0x814217841f0c21 0x3c46d9442f8d0e 0x162446e442f885e 0x20ec60145898d8a) (w 0xc6241dc64d08ea 0x5cc0e44c0381d2 0x4e3aa875b0026 0x2d5a6cbc3570415)) (q (w 0x2c2c4fe4b57883e 0x213c4aa49fd8c92 0x16263648588909f 0x24da553c491154d) (w 0x1c2c44a87c31602 0x366614487409617 0x24da6d0c64d1261 0x286c2064da39592))) (q (q (w 0xa241438dae9b57 0x36be405876f095e 0x2b9a6d8c41d0a2d 0x210437c4d459a8a) (w 0x136c2b583cc9083 0x29cc1614db3812e 0x36ce6d9800c9b6f 0x13644118443074d)) (q (w 0x2abc5e48113019a 0x2d5c6af851719e2 0x97484543a7883e 0x3894305841d0d22) (w 0x27344414dc5840e 0x2b6c4a649cd9602 0x2b6e30989cd1322 0xbbc1d38db31b8a)))))) (q (q (q (q (w 0x1bc4512858909da 0x8d44fe43a79966 0x8148078e431603 0x3c42b5856f0072) (w 0x371e0068db389de 0x24e211ac2350685 0x28945ab8613139a 0x15ac7c14b578de2)) (q (w 0x308250fc2e7143e 0x287c2b5856f079a 0x79a50fc0070b12 0x10743488c2184a2) (w 0x162c712860b154a 0x1b9456d8207000e 0x2d5c6e38a1f0dd2 0x28942c483a70036))) (q (q (w 0x422a1d3ccb30de2 0x110c0eb458ba01e 0x59c2c58649087e 0x15bc01c81a11e9a) (w 0x36cc00682070ad6 0xe9c2748bbb16ae 0x32cc37887330b12 0x75e5ab8cb282cf)) (q (w 0x90617d89cd0481 0x15bc7b282330311 0x371430982410ad6 0x28942c481d71b8e) (w 0x59e0b38cb30de2 0x249a0ebc2310311 0x241a0b3c6c902ce 0x3aa2118c9050c2a)))) (q (q (w 0xb9c5dd424186b2 0x40840e08b0a874f 0x1b14512884f1272 0x14544fe416782ce) (w 0x403c30881df0466 0xafc12a824f04ba 0x69c161809d0036 0xb9c1d380390732)) (q (w 0x1ccc2c4856f0ad6 0x59c53e41c18d8a 0x11ba0e0c1c10733 0x24cc49288dd183a) (w 0x10fe4878927125e 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,224854557343762),(7,129758010237125),(9,64473561576999749432685049346540142616),(15,1144050660432199899),(17,224855228514332),(24,222656339492894),(34,188022327042067),(36,103373414358607431060406296),(38,129660319644891343849947155),(40,8634062631925674623125),(46,71938096881094993976311974),(48,93091900048575592447320089),(55,873797844385079445),(57,1117025214377279707),(61,9150544428997608276117),(63,74962034856220380506062916),(66,93696436745360302324047897),(73,873787398823288983),(79,968380583385489559),(80,968380584794800279),(82,995415928467865787),(84,117659959230615),(88,1008908583192756275),(90,10330856755609085313032),(91,118486831746674119514849304),(92,855784545655660693),(95,1711496516295360637),(97,8265096218101628436561),(108,1144037462735388731),(109,544983389372350486),(118,986394981894971547),(124,1270046982970499095),(133,5030532812734094794273749453684884),(137,8265127736156355829918),(138,139650191056955),(147,9445881516147971907742),(151,67707815720607179921850504),(152,7969853728537095381128),(161,58488303684595851873930635012559044633),(162,58492968678424516003266866959299608600),(167,77379554481080115716653208),(170,195720317820963),(173,1342104577746755623),(174,1342132618984276011),(175,126034132481866612198375459),(179,628948804444717296769761444027),(189,22971509232241996432949276),(193,584377218714082317750443999394),(199,13208440770560141221967),(200,1612358492499599401),(202,487303126865555190616936877163705083854866),(204,31133049939862585220587543),(221,574473698252265855907775398024),(223,69827377897575),(224,628948804444717296769761444023),(226,1080956277935153192),(227,6004246906154133564720970079690776),(229,572023680713711672),(232,631424382291846668308163641519),(234,2924897),(235,103915929796773),(236,66527702081572),(246,1135035757078741048),(248,6369414459848786694579663816376346),(251,123709756653742),(252,1085480771773603998),(253,5111761499046819989112629016854640),(254,1711466822836781115),(257,572023680713678918),(260,9334908288042316177562),(263,1917027),(265,1342130966160039973),(266,132506654728361),(267,207266465587307),(274,102266259726501),(275,9298212978621948969053),(280,1080992565644075062),(282,1135037410910306460),(285,1914091971288031279),(286,115463336817676664395079716),(287,1711470125062791276),(288,842274297670394025),(289,227057674838119),(290,959373384130699413),(305,13577375657530682105897),(310,1148554810351927471),(316,1135011022027137180),(317,74962034712087604405026876),(339,138555110015068),(340,1135030266232471725),(345,1022646675111050293410137563159),(349,15237474504785585840163),(350,208922913775708),(360,1711436583582261277),(361,100065759666233),(366,1008921229322182856),(379,968391031162069145),(382,1896144101419352132),(383,948299853193923863182257569851),(385,4132421980222996709406),(386,1032511513009239980310021292122),(389,113812272791734),(391,1053912140182569052),(399,1080956278068961333),(405,2804179850670448672796),(406,4575134837390646280220),(408,112162871140533),(411,963872586918969395),(412,31133049908326391303356434),(413,5152356025789430756703932586090549),(414,138551150198964),(415,14228742341),(416,77078319276470424458494142),(419,819747494782476325),(420,544996034964029478),(426,579425458999455465193222127688),(427,104466155413658),(435,13208949749344905117896),(436,1085496715564769455),(437,131957302050973),(445,445897599628140562),(447,1085497268340482223),(452,9445854489053589078169),(455,12544348966810664149065),(456,1603350193397932105),(460,628948804444717296769761444008),(465,1697959326180679788),(467,9445854480257496047785),(469,188022327418947),(470,1540278906820091977),(471,102761830983068566870712357),(475,14021056788617881100317),(492,123709890977964),(493,6652907677583645515864133500911624),(494,11585118262331840045098),(495,36573142359167619555549221),(504,71939609590682877617750162),(506,572025879334281308),(517,32342123319906909152313362),(524,986402131136774339),(525,932356736383549611),(535,1148547112294113455),(540,1062978717293699247),(543,4868347821374920151648222315536481),(548,210022828949631),(549,208915598319661),(551,9445872506202152861883),(555,123159329726664),(556,963885232645791938),(565,7139717694815054989658788267917342),(572,1878139598783906004),(573,873798943896707223),(583,131956429430984),(586,126034132639500296744484900),(587,1085496716369977517),(593,93694961005834405761302553),(597,1531274456545533971),(603,954863182399823926),(613,125731495293176623191605273),(618,115465033918148490453106719),(619,119310435016898),(623,128650176127019),(627,1013428126947401881),(631,8670956121172135600275),(649,230905965559870),(655,12765583798204147130397),(668,29017651170518961221894172),(669,1032518163724755029780396261466),(674,8892389109851255054537),(679,139103322218668),(680,1076469725167837367),(683,1603350194001715241),(708,9187514499781652824276),(711,74960411403112717592232086),(715,8781713157804248031390),(724,11363577187812560371741),(725,208915598368813),(739,1540314641283588151),(757,1711506408946368571),(759,15101288622),(760,995415926924337325),(763,544982289659494429),(765,1558296054712672282),(770,1630363545428901930),(774,1148557009375158447),(781,195720251088973),(789,1711436585461260333),(792,1860040527677186101),(796,139104127639708),(797,107598382906339412232339474),(798,139104396091548),(799,9298240005711365873700),(800,138554573168874),(801,1071985916682657962),(802,1040435979809480854),(810,563016481123041336),(811,6936839126394126258270625293631506),(816,940872817863847750216039440414),(834,1148549312391143607),(841,8634085149369223168093),(843,382843905034723349),(845,131956831412335),(847,6288071918720407827183591108263974),(848,8117553793464096211090),(850,1053944579466698873),(855,636374026533547846395690778760),(865,237501088940082),(873,762596756419381989147266138133),(895,108207347321670099442450516),(898,74962256307222364193259588),(904,1022614642672521157640169947234),(905,589325654989379256912983703718),(919,9408902456310238666908),(922,229264281542748),(924,213859441066002),(925,8265096218102433816648),(926,216058464321554),(927,26374594578),(928,218257487577106),(929,222655534088210),(930,220457182003228),(931,1747465381138309164),(932,4612172460519297032262),(933,8080565724774015393938),(934,3615976216347537866788),(935,187475121897532),(936,623991299749885082857206480954),(937,227055728476210),(940,145690391314460),(941,213310356422684),(942,8458710629300250961646065736499221),(943,217708402933788),(944,1603343596663513133),(945,222656205258780),(946,9298167936027800084552),(947,213860246470686),(948,3416427),(949,217708537167902),(950,233103042428978),(951,231453774987314),(952,1711436585461309493),(953,235302065684530),(954,846779546028302490),(955,3252501),(957,13135613073079688339529),(958,23576045938027306682605586),(959,3350807),(961,3514649),(962,3186971),(963,13355951675504417628234),(964,102266125508775),(966,986391685037940893),(968,12544222867120810532893),(969,3514711),(970,4612100383681926307882),(971,25692736060538478311809058),(972,8265105231898758324310),(974,3252519),(976,954862088324022309),(978,1085496718383702182),(979,3481897),(980,544992184458739750),(981,3186987),(982,77380144857966262831407275),(988,3416373),(989,3449141),(990,1067457577909444781),(991,227806659927713056307292815380),(992,3547445),(993,3416445),(995,3449143),(996,3210048751039504760857),(997,102266796671027),(998,25569517630),(999,3383611),(1000,3416379),(1001,1711499815501144189),(1002,3383643),(1003,12617998495),(1004,104466222637083),(1005,309507981736482249234144673822),(1006,210564866211900),(1007,1603409575146987618),(1008,16107577515),(1009,3416411),(1011,1612350796187099174),(1012,3252549),(1014,229256563843149),(1016,8744815148463807750298),(1017,1720504262822486143),(1018,3481929),(1019,3187019),(1020,3219787),(1021,66498779238544706291056787),(1026,229254751731762),(1028,544986138151632969),(1029,3449173),(1031,3088737),(1032,3383639),(1034,3449175),(1036,10182981076687983411221),(1037,42373970163508593561573356679871053979),(1038,129206509322402),(1040,11437553315291949621270),(1041,1058466322244468931),(1045,3514721),(1046,1071985918763294933),(1048,544994935116857380),(1049,3449189),(1050,544986138151632964),(1052,8560329686730864517286),(1053,34156139382774986936344649),(1055,138554169589859),(1056,37782326334113491792052244),(1057,4746613749671752969906445811007544),(1058,623994323983093685673897484412),(1060,9298239994716450775126),(1061,11363757331797856657449),(1062,8892393622247377756318),(1064,37480832969676653955743772),(1065,3187055),(1066,9298240007917838893258),(1068,1153061708312797359),(1070,3088753),(1071,3481969),(1072,24093073464),(1073,41210611658986027591526183109144150168),(1074,9408961006404936097950),(1075,4612172439626495467540),(1076,4612194957624565211177),(1077,74962256325246108887744678),(1078,1071986469458288813),(1079,968378385838825619),(1082,463921344993206345),(1083,762626076966171254961583095862),(1086,520009945263184042463282894520155323465752),(1087,113261174644894),(1088,8634112177563251892320),(1090,9187518980837935972488),(1091,117659959222418),(1095,1715922041670615114),(1096,1720477324451766382),(1097,117657945956498),(1100,1071985367463542883),(1101,616563659809352239834249511062),(1105,114856808354489731648561244),(1116,208924121595996),(1117,819754099503210553),(1119,8892389092256921264297),(1126,569517102982132678900369375317),(1131,14056981987452252758084),(1211,1603350193733214249),(1213,1153061708514123951),(1233,1603350193397997645),(1235,8377229448257643781238760045150267),(1236,100067638714425),(1237,972895730301067417),(1238,1080995317913796767),(1239,544989436484976690),(1240,68726657818669),(1241,37783101309053563436679236),(1242,215509513912350),(1243,75264524574546076341141640),(1244,1008922878186094661),(1245,1720444884026351671),(1246,33852911673072115048103966),(1247,2761035),(1248,2941049),(1249,2809977),(1250,3383607),(1251,36573621997040880392273973),(1252,3136257270044453732370),(1253,2804202360970796040210),(1255,25692477869176789232009237),(1256,126455917600820),(1257,76169189234391357053116441),(1258,2804125800877313556508),(1259,216059135492124),(1260,2878034374362090684444),(1261,128107333345477),(1262,195719647174733),(1263,841863306497923736609925775414),(1264,139103053766828),(1265,27808651550417786673471513),(1266,9150548884761969360946),(1267,17114554542),(1268,93695551328666912121307177),(1269,93694961032856553415655449),(1270,3481957),(1271,3984978655114875707442),(1272,4685981960310501318729),(1273,3481959),(1274,208915598680141),(1275,3088741),(1276,140201558532283),(1277,1711436583582212125),(1278,9298240007367009075354),(1279,1157557611157856458),(1280,109416642148224890116423754),(1281,37783101322572609528234026),(1282,1630431716358078538),(1283,8855274891438910292004),(1284,1071985917487964323),(1285,1148549312122773662),(1286,131404995747998),(1287,102266795630643),(1288,195720318345252),(1289,1603335349118509092),(1290,3383655),(1291,11363757331797856657444),(1292,4464382312605236477972),(1293,1540287703248683087),(1294,93095110340545198871167012),(1296,1040449725718405270),(1297,27649843256),(1299,195719982514212),(1300,37782916801083178608140338),(1301,1711436584387829820),(1302,23958855736),(1303,3088743),(1304,3383679),(1305,572023677089415223),(1306,2924853),(1307,3416405),(1308,3984938123268387938377),(1309,3136315827835799674905),(1310,3514709),(1311,1040432131384615062),(1312,69827109437496),(1313,1148550412171329694),(1314,27918278712),(1315,4464526444837890195512),(1316,544968543952085028),(1317,9371999948312939389012),(1318,3121529),(1319,563016480049299512),(1320,1153061708514517182),(1321,169881123831858),(1322,1531271707766587412),(1323,13135135721761327120452),(1324,210015244656719),(1325,1860056470931521615),(1326,136351657132089),(1327,115763945468106458602471492),(1328,1603350194404778020),(1329,139650796011694),(1330,25569468472),(1331,3449209),(1332,66527702114372),(1333,3416421),(1334,229253677752355),(1335,210015244394575),(1336,9371999949412451016790),(1337,113262516822174),(1338,881484038617951225741583229001),(1339,1071984270166909129),(1340,1148521271623344282),(1341,1071984270166646953),(1343,196819494158374),(1344,196819964190790),(1345,1612358493171146822),(1346,3121493),(1347,231452701007907),(1348,37782326334113491792052260),(1349,963886879764799528),(1350,210015244574799),(1351,986392784549527699),(1352,11363446581224343371796),(1353,208915598811228),(1354,66528037658660),(1355,1558296054712688666),(1356,106663500767381),(1357,1585329197751541792),(1358,11585118262331840045082),(1359,855787295844196525),(1360,13208364211565834723401),(1361,2877975834164675854366),(1363,414379000178720788),(1364,3137917),(1365,130857387212871),(1366,945879890288338208386951086135),(1367,14698602670),(1368,1085495069049020623),(1369,8523817022),(1370,3407993),(1371,3121273),(1372,544982289659494420),(1373,75264118759690552886116405),(1374,8301940156211544694937),(1375,1148550411634417830),(1376,139646366261351),(1377,13135613054937746448420),(1378,8781695141206379839646),(1379,77380144830941916288123055),(1380,15704498285),(1381,72846340961471986796920994),(1382,1071984270166581411),(1383,1085495069048692899),(1384,70126220762173494508462216),(1385,33854018603831621241389086),(1386,68727597793372),(1387,196271215050844),(1388,8707921675710759395486),(1390,4464548965035050205204),(1391,208915598762076),(1392,1540287703248683081),(1393,114856808336475333139079270),(1394,1603340847549161545),(1395,12544200348022960726041),(1396,12544200349122673680409),(1397,207266331328604),(1398,3984938119419493163058),(1399,1040435979809530006),(1400,139654890127590),(1401,93694961005834405559975961),(1402,9408961002007694917807),(1403,195720653922372),(1404,12986944727637813682245),(1405,208915598762044),(1406,1144030867007455301),(1407,990912328102264981),(1408,9298240007367009214618),(1409,213860850753570),(1410,1612358492768493606),(1411,13577312604388260913200),(1412,13577312605488510935113),(1414,4612194979067524980777),(1415,210015244656747),(1416,102815746965567),(1417,486442641329111076),(1418,195720250826797),(1419,1044962120432017571),(1420,1071983718196240547),(1421,4464553466435654320178),(1422,66527702040612),(1423,1531274456680013844),(1424,1144046262788341919),(1425,25637150847),(1426,12080078899),(1427,1612350796187099206),(1428,1531274456680013892),(1429,1531277205727518793),(1430,109958075703367),(1431,544992185599803465),(1432,4464364296557258154004),(1433,441400597741617202),(1434,1612349146650828835),(1435,65289927183393321821347976),(1436,4464526443738177118233),(1437,3449191),(1438,29924050324257314389065749),(1439,1585329197751697481),(1440,93090424309049696622772249),(1441,544997683829112905),(1442,3615976216347537866802),(1443,8523817070),(1444,1603340847884443689),(1445,4612194984565418983497),(1446,563003285909766176),(1447,69827109462119),(1448,563016481123303480),(1449,8080601750274177351850),(1450,572025879535648860),(1452,68727597834332),(1453,563016481458847800),(1454,1711436584052023349),(1455,230905831194684),(1456,188026622500934),(1457,83568588398613),(1458,6198614974353677656114),(1459,3800443657084633423922),(1460,2877899259225504448536),(1461,4058747620859629420614),(1462,8265096208206829166646),(1463,623979210676156372356766548115),(1464,1603343596931948585),(1465,77380440019376194557911200),(1466,104466155388989),(1467,12101573072443377524806),(1468,1531274456545697812),(1469,1657393389933281360),(1470,230905831235613),(1471,4612194975768520573001),(1472,15532572889063620878361),(1473,1603343596327903268),(1474,11363464597822077575204),(1475,1080966177231274111),(1476,15705358435),(1477,140202162634926),(1478,9445881514499979534494),(1479,1531274456948449353),(1480,1531333830643507285),(1481,17114521774),(1482,77380661380308926557708457),(1483,13422469189),(1484,1153061708312830127),(1485,1153061708514156719),(1486,5192893617573409747064864156221616),(1487,116556621946973),(1488,139650796044462),(1489,8486488679886760657016),(1490,4685968447310783823923),(1491,38387564232380472663433271),(1492,210015244181535),(1493,544992185599729686),(1494,4612194978517769429065),(1495,1040435979876753577),(1496,107606351922296704683540516),(1497,83566709366837),(1498,981901272838471763),(1499,3210116314929519992857),(1500,210015244607591),(1501,9445854480257496055977),(1502,1711436585126076507),(1503,9187383865151929393302),(1504,855787295844130979),(1505,13577312606038266601520),(1506,8560262138234816569415),(1507,12080996517),(1508,116560313409685),(1509,1153058407294771353),(1510,1053958868621434964),(1511,1884259),(1512,6287735160944980050885271418634268),(1513,9445818464106941358256),(1514,1008926177526521949),(1515,14316384837781590286364),(1516,1711499811876741179),(1517,188022595969094),(1518,11363613216609780801565),(1519,11437481256048577101871),(1520,65289410679062857581273236),(1521,1711436584051974173),(1522,1711436584387518493),(1523,1067481766225600674),(1524,15385147538217070002205),(1525,1139539911093215405),(1526,132507057873052),(1527,963886874597425235),(1528,1139541563380416668),(1529,71938096872088344611627174),(1530,9445854489604955381913),(1531,72846340934452039373889689),(1532,1062978720179642575),(1533,1153054011328946352),(1534,1135019818724262044),(1535,9298167940976408502452),(1536,139653010866351),(1537,986392784549527709),(1538,9445854489604955480217),(1539,210015244214327),(1540,131957099831405),(1541,195720318378052),(1542,131949919182951),(1543,8560194581487600410695),(1544,13135225823437870047300),(1545,102265051635858),(1546,1878129702909657138),(1547,231462633357362),(1548,42208100612814845313260423490503983157),(1549,210018935758907),(1550,100064081469499),(1551,210019204644991),(1552,72241877839982844467003528),(1553,126458200121538),(1554,1085498367583789254),(1555,1085498367852232860),(1556,8892402629444485013660),(1557,1071983718196175011),(1558,131403384914083),(1559,52178243255081260601996605983754985491),(1560,89464975092337560468619289),(1561,37782547861691507384213557),(1562,819747501359702073),(1563,1540278906014588953),(1564,140203504656559),(1565,1044953874698936456),(1566,1486237360290619461),(1567,11437553315291949621286),(1568,1693453527530406009),(1569,136351656124469),(1570,98967321780281),(1571,188022595969046),(1572,98966449619093),(1573,7017939052736485233372188291481618),(1574,126458199302230),(1575,229255087276082),(1576,126458065084500),(1577,1531274456545771597),(1578,1531277205324841037),(1579,8523364145387386757278),(1580,841829151022686818468096434229),(1581,3763473600595984924690),(1582,1148547663123570861),(1583,572011034249224247),(1584,153387106943006),(1585,1630365194897940554),(1586,1274554981986754578),(1587,567647814387152177130372306195458646310930),(1588,1878054926186668085),(1589,12765556771658043416595),(1590,25390246315180194898550802),(1591,25302122558),(1592,9187564039926101622980),(1593,12986944727634592063509),(1594,229255355711538),(1595,1071983718196240559),(1596,38386272807148185243189276),(1597,8560329699376322068646),(1598,11585118260682169860122),(1599,1058466322579734674),(1600,12544222869319833788441),(1601,210022828916863),(1602,1585320401255964752),(1603,8855491107651666583633),(1604,128655411134623),(1605,188022326992915),(1606,968378385838825625),(1607,628943666177915516372429480137),(1608,7896062248093947863195),(1609,31132717844412317951049746),(1610,210015244214303),(1611,206720266993785),(1612,218259165700130),(1613,6198790602642570936341),(1614,14227824723),(1615,1878117599423455282),(1616,106394327247843223807795224),(1617,1153061708111864023),(1618,213860716535842),(1619,9445881514501926084833),(1620,11363739317399145783337),(1621,1769967986112372780),(1622,1085496718383702214),(1623,1531273906789957709),(1624,15705137349),(1625,2039932),(1626,1603340845535633449),(1627,1603343596932210761),(1628,136343267483689),(1629,2072660),(1630,6815701749346197538292087801585689),(1631,27918327870),(1632,11363577187812761837597),(1633,188022327517206),(1634,11274723365),(1635,128657222557782),(1636,131957099847791),(1637,1603340846676647972),(1638,28254863416),(1639,14094897809208430526543),(1640,4464526443736432287763),(1641,164712784203381060304669810682378391371804),(1642,6896259451301740873991538648252436),(1643,193520556679200),(1644,1148554809949610209),(1645,12544177830024219893785),(1646,114856808138313647308800092),(1647,1040449724778659998),(1648,1040449724912951449),(1649,756674562896650293),(1650,1144031967324389459),(1651,216059739791394),(1652,8855491120847215517792),(1653,1071983719337238694),(1654,1085498367583903945),(1655,119855156830301),(1656,120960977551519),(1657,1148521271623344298),(1658,128106796474565),(1659,4543787174429467893747834472808596),(1660,131407411994782),(1661,1058472919313989790),(1662,59152836550375828698353982977071194140),(1663,14316384837784073633851),(1664,12544200348022960726045),(1665,231454110531634),(1666,1121527164602867913),(1667,188022327517254),(1668,67707815720608279433494664),(1669,4612122918174146912309),(1670,13577366650333440614441),(1671,188022327386179),(1672,12544222866021097578525),(1673,1711436585461620821),(1674,1711436585461309485),(1675,15497012487297430003756),(1676,463924643527942194),(1677,1711436584387567645),(1678,1860047126156468294),(1679,13209409048328652120137),(1680,1720444884227596335),(1681,33852911673072115048087580),(1682,29017208394613598349262876),(1683,1878059875398467634),(1684,74962256307203669542961260),(1685,1720444884227678255),(1686,1697919189308506192),(1687,4169446090902021226537),(1688,881516070650818640474148347932),(1689,77380440019383342457020585),(1690,15101255854),(1691,14315105791298295660616),(1692,9445818463005819003055),(1693,76775977033001637715976345),(1694,107597534220988089853354004),(1695,117661368910023),(1696,124824616492546812467724306),(1697,633898146676441619514552549552),(1698,29622077164319029198209049),(1699,13909417057456738754619),(1700,7010587002960048496790),(1701,76169337249752793627197594),(1702,170980635459634),(1703,60154788164160925385088920266708992066),(1704,1148554810351870127),(1705,7261382444898742603541810717843479),(1706,574473699433001613256558190728),(1707,72846340934460285912662152),(1708,210023768522982),(1709,138554371817629),(1710,15033704604),(1711,9298240007367345021140),(1712,3394592769463074332697),(1713,1715925339601297461),(1714,3136257265096450080786),(1715,25692219556208013668950034),(1716,102762089260012943863881765),(1717,1153061708111863998),(1718,8265096177970259525694),(1719,13135613063733839470612),(1720,26106159122),(1721,544994935116832809),(1722,76170960522688434302558316),(1723,15385147558010427162674),(1724,1085496718316462281),(1725,4464553468634811793458),(1726,1062978720179380399),(1727,115463853326510728799469615),(1728,68727597793340),(1729,1531271707766530077),(1730,1531271707766693965),(1731,1531274456948449300),(1732,15503843494),(1733,851249057170817080),(1734,66527030820914),(1735,77077507430550854460850278),(1736,1540278906819895327),(1737,544994384287301682),(1738,68727597662268),(1739,70729171052472615656767642),(1740,1787965339641208866),(1741,1711436585125978189),(1742,3800421137436423675957),(1743,945890769034245210116815806546),(1744,128650444660839),(1745,16913350765),(1746,14021128846211247677481),(1747,12765646848598930481178),(1748,1751970081485447198),(1749,6937401156007960296839614988640322),(1750,3136320334183736295454),(1751,127254089670637592743919671),(1752,1058466873409659034),(1754,1144045709810909342),(1755,7600918847064515002518),(1756,1058450378587496602),(1757,67707815594504740886708360),(1758,14020088499304699224117),(1759,8781695141206178521257),(1760,1531292598890307604),(1761,1711436583985127484),(1764,959373384130732181),(1768,131954214576300),(1769,210015244001311),(1770,8670897547437199876254),(1771,1085497268340744399),(1772,12544348973408069525572),(1773,1153061708312830135),(1774,213307940339721),(1776,195717969240100),(1778,140203236450487),(1779,1711436583984922653),(1781,1540287703517159497),(1782,1085498367583641769),(1783,117658147291287),(1784,968378385838825631),(1786,1387139475112747028),(1788,3992318001811002084079546990054010034137038866),(1789,2804202359321729925138),(1790,75264155603631956639121576),(1791,1148547113099509926),(1792,127006881923183),(1793,851282594758877330),(1794,64382716206256697879199880),(1795,66527634800690),(1796,66528037658692),(1798,851279295821291666),(1799,1585329197751640141),(1801,1071984270166581417),(1803,4464553468634677575730),(1804,4686017986908497076309),(1805,1085494518890553545),(1806,106663500800151),(1807,70125372288515545213763736),(1808,1878060973500547109),(1811,14020507397294648033377),(1812,23576045938032805247467550),(1814,534854781291855223646099546248),(1815,34156213174252132622835785),(1816,990912328102273171),(1817,4058747620859629445193),(1818,1711436585126027349),(1819,563012082405703748),(1820,1711436585126027341),(1822,93091900062088041737895956),(1823,14646948997100780822546),(1824,195721459228708),(1825,986391685037899923),(1826,66527030706212),(1827,1049443179064270998),(1828,1720444884227645487),(1829,7464758664006353824778966415245360),(1830,855786744746107034),(1833,1607853793696243765),(1834,1540278906819960863),(1835,14094852773211485650975),(1836,1747458785142210588),(1838,116561924382917),(1839,572019281995743270),(1840,207265190436932),(1841,90717830348898),(1842,1720571878760570927),(1843,963883583378350243),(1844,4612194979067860787273),(1846,75263602201309745218134152),(1847,954862087989067925),(1848,855785096552456355),(1849,1071986469458370723),(1850,14757773576731113988114),(1852,1148544911861473449),(1853,4612194975768654815305),(1854,1711436585125765173),(1855,93090424327065194845323289),(1856,4612231013362437890104),(1858,968374537346662553),(1859,1148520721666203814),(1860,1878051627987542084),(1861,1585335794821455952),(1863,959351393294139539),(1864,1148549312122708151),(1865,131405465313438),(1866,140201558532279),(1867,1711436585058967637),(1868,8855274923878597517424),(1869,70125667485961969869537416),(1870,1153061708111470767),(1871,130857655943211),(1872,1135011022027194517),(1874,1071985916682657967),(1875,554662427010529426012456075414),(1876,855785096552505513),(1877,131956429430987),(1878,1148554810351902895),(1879,77076621932792672576323730),(1881,1080962877890748475),(1882,195720318345284),(1883,195728505667652),(1884,16107151469),(1885,208923316428892),(1887,1080966173539803194),(1888,1080962875004919860),(1890,837761893560393765),(1891,628949711139100022139682095230),(1892,4612172461069388365874),(1894,37783101291041913840508978),(1896,2039860),(1897,1144037463138140328),(1900,71032472540147332377280711),(1902,140203773452513),(1903,1040427732599865507),(1904,8376949636931952490051028109639710),(1905,1135006073419169829),(1906,1053911040402096184),(1908,130857454854335),(1910,1071984270166646959),(1911,70126220762172394527023240),(1912,4612172466017526259780),(1913,1148516866730909748),(1914,97318457401512),(1915,12349530271),(1916,8855247873140889280564),(1919,101716705083529),(1920,72846340961476385648656530),(1922,77380144848943669944123561),(1924,12618536815699140591668),(1925,1878059873988993079),(1926,8634112153374935605300),(1927,986391685037899933),(1929,963877533245440151),(1930,7896107292886314451095),(1931,9408915964910835785879),(1932,1121527164602491046),(1933,119860459299015),(1937,1603410125640409156),(1938,8486511180289757937703),(1939,77380661222659848177696918),(1941,968378385771602073),(1942,103915929772194),(1944,121510733455532),(1945,9408884439712907468966),(1946,1085494517682479270),(1947,107605761603952953134563373),(1951,14832672962),(1952,92367097372727),(1954,132507192090782),(1955,229265087742044),(1956,631425591512845709465120759966),(1957,563010433741979690),(1958,779216205366214819),(1959,139101912670395),(1960,1153061707843092655),(1961,4464594007628192350258),(1962,1058459173606678686),(1964,37783101309035419548426281),(1965,136901614297225),(1967,1040432681274646678),(1969,72846562344937562890952873),(1970,7600900832114974679198),(1971,140203773452446),(1972,1148519072331587750),(1973,1148544910922014895),(1974,8781695141206379913374),(1975,1878069771338784859),(1976,14020660531781639405628),(1977,64685132263725575039074459),(1978,72544109294885952004866184),(1979,1040435979809628329),(1981,77380144857964063808143528),(1982,132507192058014),(1983,207274855186524),(1984,1071983719337189542),(1985,113262516986039),(1986,1040449724778561682),(1987,7010591510957521100953),(1988,7010591510958125162646),(1989,1751936542487912466),(1990,855784546259771542),(1991,71939794188732401953521810),(1992,1148557009375183023),(1993,14351828114618972332050),(1995,4612172441275964235802),(1996,8781690619464139595927),(1997,614076899398386931573699428514),(1998,70125519893996081396629640),(1999,1053963273782206618),(2001,563016481458896932),(2002,117659959255191),(2003,1144019320927740062),(2004,102815747006615),(2006,8892402629446632571036),(2007,29017651170518961557438492),(2009,788223404620939427),(2010,1711491017931202668),(2011,114856586777384762794147946),(2013,13135162773048992120900),(2015,13172092278998179741764),(2018,100066833408057),(2019,76171477274750966666952772),(2026,1058450378587398298),(2028,1540287703248707657),(2033,963886880972759098),(2034,881484038617951225741583335492),(2035,107603032057855374236033092),(2037,9298240000219713241181),(2038,1080981572541087827),(2039,1612349146919657510),(2040,534854176828936405283429826696),(2043,15385719596536963022916),(2047,139651869827258),(2048,8523323606392395554974),(2050,9298212981914779746415),(2051,986394983572717723),(2054,927842140230459543),(2055,129758144225455),(2056,138554169565276),(2058,136351522816057),(2059,3080440),(2061,1040435979809579158),(2062,206720401080441),(2063,206724830511256),(2064,138554573144173),(2065,72846562137740641601667238),(2067,1711499815500619836),(2068,102266662002749),(2071,9298240005711164358724),(2073,71938096854073946102120617),(2074,1148549312391266462),(2075,1711470125062791260),(2076,963883583378350277),(2079,8117553783566612283539),(2081,1062978718233256111),(2082,873787398487720084),(2089,113262516879511),(2092,114856217815451453128179771),(2095,140202430947515),(2096,138554573111423),(2097,1071983718196175019),(2099,129758144315567),(2100,9298167937128117018710),(2104,9408924974309382127772),(2105,1040435979876753583),(2106,76170407160909068781322395),(2110,7748766872050261587590893558546460),(2111,71938096822548198619160739),(2112,210022426263679),(2113,128658296529017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x26044a08cb712fd 0x10fe21f893888df 0x20cc0cb87971425 0x38bc44b8e5f0c4e) (w 0x249460d8c1d18be 0x194c2cd890f11ee 0x249c4978933051e 0x6f40e0843f1272)) (q (w 0x307a21fc92d02ce 0x1b14399458b9462 0x23dc410890e8d23 0x2a0c1d484db0102) (w 0x1a445dd46e5925e 0x1f1c59d86e50592 0x24cc49c8c1f112e 0x59c2c4843f09d2))) (q (q (w 0x12320b3c3990382 0x7062018401087a 0xaf21ccc16903c5 0x61c0dd443d8a5a) (w 0x1a463098d6c887f 0x1be437b8619044d 0xdfc1a286908dcb 0x15bc49b803906d2)) (q (w 0x16240b386c50ad6 0x1ba630c88ea82cf 0xfd649783f51261 0x24b449b89270a5a) (w 0x24e40b386c50f2f 0x252c1c9875082cf 0x94413a484f92ba 0xda24a0c6bb0d62)))) (q (q (q (w 0x1dd418b49cd86b2 0x1e5e3cb89388eeb 0x22543e18b9f206d 0x24e449b892d183e) (w 0x9c40d381e6943f 0x24dc348900e944b 0x1e5c1a280391272 0xb9c01c81a7057e)) (q (w 0x1b142c4856f0ad6 0xba46db8c8c8d23 0x1a447694797813a 0x24e2348c6c902ce) (w 0x2a0e5188a7d983e 0x1b243628691143d 0xc1441e416782ce 0x287e12d86108d23))) (q (q (w 0x2a9601380250c91 0x23a44798ef911e1 0x16242b6816695b7 0x1626606892e82cf) (w 0x39fa17ec39305f9 0x21244b24b0b84fa 0x12de25b88fc9093 0x9e25abc24f0d71)) (q (w 0xc6418881e301d2 0xcc01b82571d26 0x2eee11a8a9e973f 0x61a54fca9f0055) (w 0x2edc45b4c0d8466 0x25744a588f111aa 0x20cc53a4bb792da 0x30766f783189837))))) (q (q (q (q (w 0x249c8408c1b112d 0x1f743874c5f924a 0x38ca6b6c31b0fbb 0x263c4d2894b200a) (w 0x23326d9c96d12ba 0x300c13c48cd8cba 0x24a42e388f69807 0x36de2c489388b8f)) (q (w 0x77401c86730d71 0x2d5c1b746738bc6 0x8d41884b579b6a 0x95c6e3cd5b1b8b) (w 0x77401c86b90d76 0x8b483a41dd8bc6 0x1aee38983110632 0x902389cdb71965))) (q (q (w 0x17945fa4dcb85ce 0xec45384dcd8e5a 0x28544978a7f0b82 0x20be5c48a75105e) (w 0x1acc5e98bbb0c8d 0xe2538c271173e 0xd544a14a759b96 0xafc0c5882e86ab)) (q (w 0xba44668842905f 0x225c385882f0592 0x1bfa1aac3551836 0x25544ab8a4b0d22) (w 0x2e246d986c906aa 0xc1440943558d8a 0x25bc4a689991fb2 0x36cc1aa899112be)))) (q (q (q (w 0x17bc4e683591712 0x29d438986c50a06 0xd560b3855b0abe 0x12243778f5b1aa9) (w 0x1cb41aa84f50bc6 0xd560b3855b0e26 0x24dc49c8d6d1e1d 0x8141a2861317da)) (q (w 0x34ca348c36906fe 0x1b145cf8a711ab6 0x1bfe13885e50d92 0x78c69982330c8d) (w 0x2d5c7d38db5090e 0xe413886910dfe 0x1b142f28dcd0036 0x157c2ad87130e5a))) (q (q (w 0x1e322f2c35502ce 0x184c5f687dd0636 0x317c1b4837f068a 0x17942f7884f1272) (w 0x1c4c17d86c90d8a 0x7721b4c35502ce 0x7762f18b570ce6 0x31c5b985f107b1)) (q (w 0x35545ab81dd05e2 0x13d42f184890dde 0x156c2af835506d2 0x1b140b387130e5a) (w 0x7760b385590d92 0x3b440ee85591575 0x7760b3855d02ce 0xbc62e784650ba1)))))) (q (q (q (q (q (w 0xd56230845d0b99 0xda62e88e930b99 0x2d4a1eccb771289 0x11762e781af02ca) (w 0x255a230cce9130d 0x96c34744658c9e 0x23da2f2c5d10b9a 0x332c4a245ef84fa)) (q (w 0x24c430a89328be3 0x265c1138b548ce7 0x10661e284188d23 0xf664bf83d91325) (w 0x1a3a37fcbff0629 0x28342e7471384ba 0x2822417c36914e6 0x3062421c41d0d02))) (q (q (w 0x213e47989990b3a 0x24da466c02717f9 0x273644a87c30dca 0x2836006841f10a9) (w 0x17c2525cd2f1185 0x332449c45f19c82 0x173c389831094e3 0x182a0b0c16102c6)) (q (w 0x253a0b1c1ff0c6e 0x1c3449c469f8d3e 0x29d60bb88c28e27 0xe4c49e8ae9114d) (w 0x119623289589577 0x20cc4058abb14ad 0x234451d89469577 0x22ce4ac8fed1166)))) (q (q (q (w 0x295a468ce7b1249 0x2224419844915fa 0x24dc37b88831462 0x2ba65e0831b2042) (w 0x23b252fcb9714bd 0x82c72148b39166 0x3481f82a917fe 0xd4320800f0832)) (q (w 0x32154c55b006e 0x357c221903f0832 0xd41548bf910aa 0x173422f855b006e) (w 0x774364846308ce 0x6c41b78ae88553 0xd436482a91086 0x17742ef8d89006e))) (q (q (w 0x77423384630b9a 0x95c2e742a98d8a 0x32dc4a6441984a6 0x11244af899f1332) (w 0x222444188331462 0x94412685ce9087 0x24dc5ba902684a3 0x2a3c00683bf1086)) (q (w 0x20bc1b480390832 0x210e0ee82a90abe 0x8143088a8f18fd 0x7dc421894d8d06) (w 0x774154855f105e 0x2ba66cb83189087 0xaa401c80ef027e 0x20bc5478f8496a7))))) (q (q (q (q (w 0x2d4c0198c010832 0x210c15481dd0bca 0x4f409f8b6e8bcb 0x33c45ff831296a7) (w 0x4fc5a9800d083e 0x179442186c901de 0x20bc2778f8496ab 0x17945aa857d06d2)) (q (w 0x13be42182a903ba 0x17962be8f8506d1 0x249c49c8a5f0891 0x17742ef86c90893) (w 0x1dd2421c1dd09de 0x81430885151602 0x7dc52fcd7d0d06 0x7de0ee82a91086))) (q (q (w 0x182400785c51045 0x3420f8cf11abe 0x297c01c80ef16a6 0xaa427781f71086) (w 0x5820fbc1dd0d92 0x40041008a5f1806 0x11720b0c82f0072 0x3bc09f8fd50d1e)) (q (w 0x11220b0c1610066 0x17742ef803914be 0xaa436481f702c2 0x3f5422444ef83ba) (w 0x177427780ef027e 0x1b240fb81610bbe 0x13320b0c2a903ba 0x255a0fbc9691fda)))) (q (q (q (w 0x1b140b042a987b2 0x118c23385cc82c3 0x1cb46e386b287b3 0x179433c841904a2) (w 0xf6441780090072 0x106454744498bae 0x1124006803909df 0x1b241ec86c5105e)) (q (w 0x10f449644498bae 0x5846448448887b 0x253401c444983ba 0x1d2449445c5905e) (w 0x184c4938937125a 0x2d4c006841f0c12 0x3a42e2855f0ade 0x32b40b183a91f5a))) (q (q (w 0x1b1436484490cda 0x7740b085d707b2 0x17164e6870a8893 0x17144cc8f4b1349) (w 0x117418d81eb0c96 0x4fc3eb83191faa 0x2b3c01c855f01de 0x175c36283d90892)) (q (w 0xe20b0c1dd02c2 0x15740b04449959e 0x2f240a880ca8b8b 0x1bb406445e581d2) (w 0x341df85cc8d1f 0x77401c86ed8d16 0x1d92421c1610ae2 0x22244198abb196e))))))) (q (q (q (q (q (q (w 0x2edc4988ed11f6a 0x1a3a0fdd02103f6 0x3a45e485e51aba 0x1a3e37f85168bcb) (w 0x253c47d87c91151 0x1a3c2f281fb1da2 0x1b240c581a9003a 0xea41c085cf0832)) (q (w 0x10bc00685cd0e3a 0x77401c868b06be 0x15b442180ab0ae2 0x3d420fdc5c502c2) (w 0x179601c85c586be 0x15c40ee81fb0e3e 0x1a2c22e41fb82c2 0x13ba22ec03913f2))) (q (q (w 0x11740fd803906be 0x7ee0b0857103ba 0x1a3e461817711bd 0xe41e5868b1855) (w 0xd7c57a46ff8016 0x7742b881fb0072 0x1a2c77641fb82c2 0x5840ee85710072)) (q (w 0x1bac7a8476583f6 0x1d942b880391ed6 0x5840fd835d03ba 0x5842b9816110ca) (w 0x1bae341861083f7 0xda22e3c5c7124d 0x25123b2c3550702 0x193e32789671cf6)))) (q (q (q (w 0x6ac1738839175d 0x21961e583689087 0x350a4a6c6831c25 0x132c61b41f983f2) (w 0x132e44487c3102a 0x273601c8e931841 0xe252fc83314c1 0x15c42b987191d52)) (q (w 0x2b3e38f89369577 0x3d4257acdef058d 0xd8c80d4b0186c6 0x2c362ce8b0c96a7) (w 0x23740fe82cd0995 0x24a449b88f7114a 0xb344334b55921e 0x24b45848924859b))) (q (q (w 0x2dd65cc803896df 0x21925ccd03906d1 0x23d2432c5710ae6 0x1cdc2f24b9f90ee) (w 0x1b2c2b885730aba 0x18644d045e58d8e 0x122c35a4bb7932a 0xc440748235119a)) (q (w 0x1b3c20c82510632 0x2dd401c87210e32 0x15cc2ae85e50cea 0x151c39b4b758ae2) (w 0x24b458389249777 0x1b5443c885f1266 0x1cda130c261126a 0x2fcc0154b078d96))))) (q (q (q (q (w 0x145c22385c901d2 0xc625e9c00f0706 0x2f4c28a838120c6 0x294435686a30d56) (w 0x2dd433a905f13ce 0x1b3c46645e58bca 0x3c471887750846 0x17944f386cb001a)) (q (w 0x17962b985710dfe 0x279c355c35f0149 0x3b8c52445e58bca 0x279a5bac90b11e2) (w 0x17962f28bd3885e 0x2fce49b8f97121d 0x3541a0834511ba 0xf2c1c086cf0a2e))) (q (q (w 0x15c42f990211cf2 0x1b2c363868b0aba 0x34b436a4bf98bca 0x2fe401c4bfd8c2a) (w 0x252a5fcc5710ae6 0x1bd44ce89851686 0x2ffe36a88730f86 0x260c4cd8b4b1341)) (q (w 0x151c8108bff1292 0x1b1c2ae8bf90a32 0x23545b888f097f3 0x416448b4bff932e) (w 0x246c7628a069803 0x2c1c38e4a079cfa 0x15c41b4882f1416 0x2fe4363855d0ae6)))) (q (q (q (w 0x242443488ee9417 0x21a64d088d3123e 0x832583c68b1c25 0x145c12f80f3004a) (w 0x2fe600483810b92 0x8fc3798afb04f5 0x300e63b8937057a 0x15cc356871917f2)) (q (w 0x176c36386cb0cea 0x1404084810a8d5b 0x2bfc28b84c701e6 0x221c12c85d50702) (w 0x1b3c3568b010e3a 0x15c42b986ff0bca 0x1f0c00485db0cea 0x157450586d510e6))) (q (q (w 0x356c079410b8d8e 0x24d2356c00f1f3e 0x179400486ad0216 0x42e36386cb0ae6) (w 0x1f0c2ed86751805 0x1b3c49a86d510e6 0x1b1c50586cb0bca 0x279c2b8810b0796)) (q (w 0xa9e28c82a68217 0x42e36586c70216 0xbcc28081090191 0x131c0798fa50d9e) (w 0x2bfc28b837d0366 0x243b285cd0b9e 0x1794280c865003a 0xe4363855d160e)))))) (q (q (q (q (q (w 0x15cc2b886750216 0x1b2c36382a71416 0x267463189968217 0x1d963b48a05054f) (w 0x28164ca86151335 0x3d1c505cc451489 0xda260cc9351807 0x1a8450641d183a2)) (q (w 0xf2c3658009083e 0x279c2f286c703a2 0x1bfc085867f105a 0x35aa350c5710ae6) (w 0x27fe37589ff04aa 0x94c6b586a30c15 0x107c1e58dff14e6 0x14044ffc67f13fe))) (q (q (w 0x279c41686a1042a 0x179436385710ae6 0x42e2ae810b0cfe 0x14064788d7311a9) (w 0x2632085c56d0215 0x26544c1899b1076 0x266c30a894912d6 0x27cc1b345e5932a)) (q (w 0x17941b3c6d510f2 0x42c2b6855d0bcb 0x27e418846a18d8e 0x1ad241dc0390402) (w 0x283613981e90466 0x1ef23a5c74b0625 0x350c35a8719046a 0x1dd4078874a8f7b)))) (q (q (q (w 0x15c42b9883b06be 0x15c446680390e97 0x92c4f34c1b8ae6 0x1ad435887190632) (w 0x3086015864701d2 0x943de826f0071 0x290c60d848b1842 0x1b2c2b883cf0ae6)) (q (w 0x1b3c350810b00e6 0xf3e2ae856d0d8e 0x3aba3dec26f0f79 0x3ada1cec39d119a) (w 0x279c13786b50c26 0x290c1ce848b0056 0x26a436c887314d6 0x1b2c2ae85730ae2))) (q (q (w 0x1a8408586c700e6 0x1ef40154a43870a 0xe438a839d0916 0x15cc2b88a43024e) (w 0x1b1c03986cb0aba 0x1b3c07486a10216 0xf3c6588f9f1c62 0x1ba21cec6c7126a)) (q (w 0x24da1e7c9a9053a 0x1b52245c6cf0d4a 0x1a9649786a19cc2 0x24d41ce86cb0915) (w 0x1b2c808439d8d8e 0x1b1c49a839d0a32 0x8fc37983ce873b 0x1f0c3e589371e8e))))) (q (q (q (q (w 0x6040f443cf8f72 0x1b1c49a418184e6 0x122e27884c684e7 0xe2278c2e10581) (w 0x184c80746e9885e 0x1b5449b83a30072 0x1cdc5e990350e3a 0x15cc363855d0d96)) (q (w 0x24d4367839d0ae2 0x92c35a47bd8d8e 0xe4833860b05ba 0x1b5449b83a30c26) (w 0x15cc36786e900e6 0x19bc08586c70d96 0xe742b8855d0f7a 0xb7630986a48217))) (q (q (w 0x42e363810b1269 0xd021cec5a51a31 0x169636386cb06be 0x1c603884f3098d) (w 0x14ea352c78d153d 0x2ff229dc8731712 0x1e364ce898f0c9a 0x15cc2b885a50071)) (q (w 0x1ef62f68e1e8b4b 0x40ba521c3630681 0x3e2c4784a9f9712 0xc9c46d4bd38c7e) (w 0x3004299875f0646 0x1fa45e988a3204e 0x20141bb83970fca 0x1b5481788730f86)))) (q (q (q (w 0x180c4b348dba042 0x26bc3b481eb093a 0x62445d88731dbe 0x173c2f086d511b6) (w 0x1f2c81083d3035e 0xff400b85ec97a7 0x3c2260dcc2307f6 0x1f0c4088bff140e)) (q (w 0x1b54439887114d6 0xea42528bd30d7a 0x173c2f08d291856 0x2f4e3659021035e) (w 0x1094209800d1836 0x3aac20384f30052 0x8dc3e98bfe9857 0x9341298a6b0f86))) (q (q (w 0x310469485d510e6 0xff400b81850bda 0xac005838107f6 0x40843208c2b0846) (w 0x190675584f30d96 0x342f6838107f5 0x2e40d981a7035a 0x1e4755864106c6)) (q (w 0x1b1c27984c715fe 0x16942b8856d0216 0x127450089668c83 0x1b544398769100a) (w 0x345e98b8911b6 0x304c28b84070826 0x12940138029084a 0x1f4e3e586cb07a6)))))))) (q (q (q (q (q (q (q (w 0x173a500c3bf0705 0xfc40d78bd387da 0x131c5008c2b801a 0x2bcc46c4c3795fe) (w 0x271450388e3113e 0x1f2c43988710f86 0x29ac5ff489f9176 0x34a46208873113e)) (q (w 0xe042ea8e790316 0x42c3638c370846 0x40842b985710ada 0x2b8c4c74af38d96) (w 0x127423988da95c7 0x26744c2896d0f1a 0x1b544398805132e 0xca401144739712))) (q (q (w 0x1fac4b388e31362 0x14c446d8397093a 0x11cc45190271802 0x21cc3e1880506ee) (w 0x2bcc5c4902f0daa 0xf4c25287cb0fa6 0x169436590210216 0x1e36363856d0c82)) (q (w 0x2b8c50387e711d5 0x21cc43c87c313e6 0x2e2469485010daa 0xb1c80d818b034e) (w 0x1904449878d06c6 0x40842d2856d0d8e 0x2b3454f46418d96 0xe141cd86ad001a)))) (q (q (q (w 0x16942b9810b0c82 0x160c4c246418d96 0x10c421588a30f1b 0x21cc3e1902f11b6) (w 0x1f4e36a887b1056 0x175473c818b113d 0x20fc66384cd0752 0x21c440887d30d7a)) (q (w 0x227e3e590210daa 0x2a642e783ed098d 0xd8c80d81b318ee 0x1b2c1e984a5113e) (w 0x248431888f087db 0x1f4c52187ca9147 0x129403883ed1712 0x15b408583d30d8e))) (q (q (w 0x2400386cb0b4a 0x295a1f6c6410076 0x408462286d713ee 0x227c5c487d291b7) (w 0xd8c64847d38f96 0x14c46d8cf70fa6 0xe140288f9f01ce 0x1b2c320803b07da)) (q (w 0x15b408583d3094a 0x384a1f6c5a50ae6 0x10ac2c145a58bc2 0xe04611442b8862) (w 0xe436783ec8c83 0x1c721f6c5730ae2 0x1f4e363835f1776 0x21cc3e186f51ae9))))) (q (q (q (q (w 0x11ca44fc8bb0db2 0x1bd449088f104fe 0x408436a88730f86 0x11cc2d2889e88e7) (w 0x1294521902107a6 0x42c36387d30a32 0xe41f685470ada 0xfb636785730ae2)) (q (w 0x151e6c78305131d 0xe0c0068e631859 0x27cc2a385bf0752 0x140c36a887310f2) (w 0x40842b985710c96 0xc6428a868b1712 0xfb436582570e36 0x17f47db82a68b4b))) (q (q (w 0xa9e3b487c32042 0xa9c2fec4511879 0xdcc1cb87e50fee 0x1f0c4f98ae30b7e) (w 0x40bc43988790862 0xa9e5c484730daa 0xf4c25285030b4a 0x42c365864b0ada)) (q (w 0x26a2239c3ed0d16 0x21cc36b8c971ee6 0x11cc1c28f9f1fee 0x1c6c2b985710ada) (w 0xfb43458b890d96 0x11cc54782a688e7 0x15b41e984a50a06 0x42c365871b0c96)))) (q (q (q (w 0x11ce1f682570d16 0x129428180a5054d 0x15b423986cb07a6 0x1a2c085871b0c96) (w 0x15c401c86cf07da 0x2962ae82730ae6 0x9ce2b985710dd2 0x3d542cb82331dbd)) (q (w 0x107c20b800d0056 0x1c42638c3700f2 0x107c500423389e6 0x10642f0886a854f) (w 0x2bfc30884c704a6 0x31dc0d98bd287db 0x12f461580550152 0x944fe859688e7))) (q (q (w 0x24da03ec07d001a 0x26a446e890f1c7a 0x21cc3dc85a58f96 0xb3445a47d38daa) (w 0x23bc48f89a11212 0x31743098b530fa6 0x1f403a804f0056 0x105c23984c700ae)) (q (w 0x1b1c11983ed0a2a 0x1b2c2b985710ada 0x19fc4f382a704e6 0x13e367810b014a) (w 0x306a03ec3631f19 0x131c57f841f1d56 0x219c487423389e6 0x237449b8c43054f)))))) (q (q (q (q (q (w 0x1d40158c5d0c26 0x375454c800d00fa 0xfec3de81db03a6 0x105c755864107fa) (w 0x15c25e8aff083e 0x8cc36585730ae2 0x15b40858273009e 0x375203ac0a50d8e)) (q (w 0x34015817d0342 0x304c28b841f082e 0x192420f8f8e83a7 0x76e013802510aa) (w 0x64755864107fd 0x304c0e985170bda 0x9547a441d383b6 0x2a402a85150c22))) (q (q (w 0x1a1c363856d0ae6 0x1cdc74e41db814a 0x1d40e981db059b 0x1b2c2b985710d0e) (w 0x15b4139804f0466 0x279c363810b014a 0x1a1c416404f8d9e 0x13e02780a513ce)) (q (w 0x266a03ac2f503c1 0xb6425141d390d2 0x25b445b88f11216 0x341f18acc83b7) (w 0x15c433f83f113ce 0xb742cb42338ae6 0xe6c1c28935001a 0x8cc2b98571206a)))) (q (q (q (w 0x42c052804f0736 0x394c75a42338d8e 0x23bc48f89a1131a 0x266c4d0862304e7) (w 0x7160e288d485bb 0x71477181771d81 0x17520e2c6a11c8a 0xf8e539882f19ea)) (q (w 0xfb600784190c15 0x271415c8b9f1215 0x1f2c43988710f72 0x22ec251c6d707e3) (w 0x62c0d481b303a6 0x1924117822904be 0x35520e9c3e307da 0x1f7c0e28229802e))) (q (q (w 0x29ac3e18ae30b36 0xb741c286d510e6 0xe7c24680a9070a 0x74c16686cb0976) (w 0x215428a80550102 0x10bc34386cb098a 0x15b42b885730072 0x13c1cf80a50d8e)) (q (w 0x13e36782330216 0x24bc6218e610dad 0x157402740a584e6 0x7161389032809f) (w 0x280455f81af0019 0x27cc2e1854683a7 0x8ce36b887310f2 0x9e40f182738316))))) (q (q (q (q (w 0x5c6aa84850d4a 0x15c4085850304e2 0x12f41af86cb0ae6 0x1b1c039856d00f2) (w 0xb364d48b89009e 0x1d7c4758173119d 0xe5c29987e9060a 0x2e247f285b7057a)) (q (w 0x184c28087c314d6 0x21cc5c48425088e 0xc3402e4173992e 0xfac0b986a50056) (w 0x1ec1198e2d1e4a 0x140c4d482cd0372 0x15c408583d3094a 0xd7c027867d0d96))) (q (q (w 0x1e425e85730226 0x2e24363856d0a2a 0x3114139405d8752 0x140c02e8f730172) (w 0xd7c36585730ae2 0xe0c1d48b890ada 0x24d428a800b06e2 0xc145ba405d8d8e)) (q (w 0x325c4398b8904f6 0x9e400b8f6500f7 0x308c41d84010636 0x1cc49a805d001a) (w 0x1b1c281851503a6 0x15b402786cb0216 0x12f41af85730ae2 0x352c3ba405d80f2)))) (q (q (q (w 0xd7c365807900ba 0x3124706877480bb 0xe040e9405d80ba 0x44e33e8c2b184a) (w 0x408a139ca0d087d 0x3a4352802b061a 0x6e41198f2502e6 0xea41f383ef04e6)) (q (w 0x140c00583710706 0x15cc2b883d3094a 0x1cc1af867d0d96 0xbd428a8b89009e) (w 0x42c27982d30d8e 0x1aec0d0807a82e7 0x3441d82010636 0x19f4365850302e6))) (q (q (w 0x131c08986c706be 0x13c2b8857300ba 0x3dcc2c741738216 0x15cc2b886c702e6) (w 0x131c279889306be 0x5ce2b6810b00ba 0x1f0c13d8afb16e9 0xbd480e81bb10e6)) (q (w 0x94c61082c707f2 0xc6c4668201178e 0x5cc3ba83570632 0x224c1af867d0d96) (w 0x44c039856d09e6 0x15c42b9805d098e 0x24d402786c70216 0x6bc376405d8d8e))))))) (q (q (q (q (q (q (w 0x282a089cabf0bb2 0x19042008017079e 0x13cc263805715fe 0x7845e3825e82e7) (w 0x1d140a18e74835f 0x115479b81050a72 0x23743d485c113ba 0x29ac0ed82bd125e)) (q (w 0x26a443c89f30f86 0x10c4158871138a 0x20143dc887b0b4a 0x2e243e5901d10e6) (w 0xfe438c8b948287 0x19f413881e7035e 0x16cc379829a8373 0x3d1c7f3823f11ba))) (q (q (w 0x50c0c581b9126e 0x1ee42d28057098e 0x40744398a6b0f86 0x1f2c4d4817305ea) (w 0x42c1e984a50a06 0x15b411c86cb0d2a 0x50e02786c700e6 0x104c35381830055)) (q (w 0x340d383fb030a 0x1e405c8641035a 0x5ce27984c715fe 0x224c0c1c07d0b1d) (w 0x1b1c1b1871d02e6 0xcf433e856d0216 0x24d20b9c04f0d96 0x1cc02e81730286)))) (q (q (q (w 0x13c363810b0226 0x33dc17980cc80bb 0x13cc6ae88870986 0xb9400b8a248227) (w 0x44c7bf901c82e7 0x224c03e41138a32 0x1464601811302e6 0x15243658573126a)) (q (w 0x74c36380730ada 0x42c027805d0a1e 0xfcc716405d93ce 0x6b40d086b505e6) (w 0x357435d800f04de 0x3a410082350686 0x1b2c363835f1076 0x19f42b985710ada))) (q (q (w 0x44e08584f3009e 0x334702801705e5 0x3f1a0dcc4f3110e 0x2b3408481b902e6) (w 0x44c02886ad1826 0x1b1c36585730ada 0x34027867d070a 0x1747cf810b0736)) (q (w 0x22d42658afa80a3 0x1ec4ca896b1212 0x6b40d090150ea2 0x9e435d90010316) (w 0x20ec07482010636 0x1b2c28182fb06be 0x19f41c285730ae2 0x3e7c363856d009e))))) (q (q (q (q (w 0x21cc5358f2280f7 0xb1a089c937203a 0x24d20d0c363035a 0x2b340d081138226) (w 0x144449807b0d5a 0x1b1c36585730ada 0x34027867d070a 0x14602e810b0736)) (q (w 0x1ee1b181ad04bd 0x6e47a38873203d 0x9bc0fa807b1aba 0x14642a48f310982) (w 0x15b433e800d00a2 0xe6c363804f0d96 0x15c401c810b00ba 0xaf43c640518ae6))) (q (q (w 0x21cc43d87c31056 0x146367805080bb 0xd7c18988cd0845 0x2436580f11c62) (w 0x184c1f386b4835b 0x76c02b823f098e 0x1ee44e2818b0b4a 0x176461282510f86)) (q (w 0x50c4398871157e 0x13c365867d203a 0xe40d6810b00e2 0x15b42b880510ae6) (w 0x60a0a1c6c7126a 0x71400c418386c6 0x1cc611820d07fe 0x108c2398029090a)))) (q (q (q (w 0x37bc54c8517098e 0x1b1c0a183630306 0x19f400480070ada 0x6b40858071009e) (w 0x15c402885730072 0x134c44f896a80e3 0x3d1c11b88130c26 0x106410a83a9030a)) (q (w 0xcf413785d9184a 0x100400b8c188287 0x2540a180731846 0x1b1c33e856d0216) (w 0x13c3658f310a32 0x15cc01c80090d56 0x20425c80070ae2 0x1c428884c300aa))) (q (q (w 0x6cc55f414380a2 0x247c68589a0830b 0xb2436c898311de 0x11a40d381af00ba) (w 0x308c20083fb0032 0x2a41b1818500e6 0x12e426180550286 0x1b2c33e856d0216)) (q (w 0x1aac28885190d8e 0x1c4798826f0012 0x15c42b980510072 0x1b5a02ec6cf009e) (w 0x24d428080718746 0x31dc35a8b890c26 0xf941f982c905e6 0x38140668cf707ee)))))) (q (q (q (q (q (w 0x2a61cf802b04de 0x2d52039c5d900e5 0x62c1f086b50c26 0x44c33e8abf184a) (w 0x357425d80a90306 0xe1433e856d00e6 0x14c6588aff0d8e 0xac13786cb035a)) (q (w 0x1741cf8f9f01ce 0x15cc02880390216 0x78a028c04f0ae2 0x12fc02e40a9802e) (w 0x3cca028c6cf00a2 0x1ba4028405d8356 0x182a089c5730ae2 0x41c20a1c6a90496))) (q (q (w 0x131c03c8bed18ba 0x616027810b09e6 0x24da0d6c0e70ff5 0x14548338613047e) (w 0x1ee42d28057023a 0xcf436a88730f86 0x6b40538183126a 0x44c19e856d0d8e)) (q (w 0x1440c281530d96 0x2fb439741838ae6 0x1442a28183030b 0x15c401c804f0216) (w 0x125c4f341838ae6 0x1440c18f310a1e 0xe8c6204183809e 0x3d5483f807b126e)))) (q (q (q (w 0x15cc2b8866f001a 0x42c1cd804f0d96 0x97c0c584a280f7 0x25430381e91352) (w 0x145c04080bb017a 0x39c0d68055030e 0x1cc309807b000e 0x1b2c089833d0d8e)) (q (w 0x50c0c184c50e32 0x15140c280250cde 0x1ee02780510216 0xfc441585871e49) (w 0x78c4d48c4110f6 0x21fc0a08081012a 0x11a41f9811d1d1e 0x182c1f6800d030e))) (q (q (w 0x1ec42686b51036 0x1b1c2b9857100e6 0x1b2c089833d0736 0x19bc0a18183098a) (w 0x42c2a28185004a 0x1b1c49a804f00a2 0x14547aa861080f7 0x54c0d6811d001a)) (q (w 0x19bc262818500f6 0x15cc2b880510a8a 0xcf408581830736 0x1ee02786cb0226) (w 0x237477486130149 0x1ec74e871d201e 0x1b1c03980510cde 0x44c0858183070a))))) (q (q (q (q (w 0x125a039c04f0d96 0x279c0398f310a1e 0x15743678051009e 0xd7c37e871c809f) (w 0x1ce7a786a480a3 0x1dd203dc46f12a5 0x1cc22385150e02 0x123c028800f00e7)) (q (w 0xd7c1a0835f0e3a 0x32dc3478a9480a3 0x21c453589c50d3e 0x24d480a86d510e6) (w 0x10643808310812b 0x1441af871d0e6e 0x822028c56d0bca 0x144052c9e10a22))) (q (q (w 0x1461af871d0e6e 0x2ee30085fd1815 0x15b4028868b0bc9 0xaa430a81f680a3) (w 0x21e443887f51022 0x39c36a8a0481cf 0xea41e58bf904c2 0x13c2f981a90baa)) (q (w 0x15cc37f868b00a2 0x24c2073c5710ada 0xbcc7f888b3012a 0x6cc00487cb0156) (w 0x13f42e788650316 0x15cc3458051009e 0x2562b68b07003a 0x3cc701836b0e0d)))) (q (q (q (w 0xf2c1c080090a2e 0x15c42b6857303a2 0x14404a80e70e32 0x32da04ac04f0da2) (w 0x260c4ad8b3f03aa 0x39e4a489951336 0x24f2061c0c312b1 0x28dc5a18b1d1ad2)) (q (w 0x251a079c6d510e6 0x3cc46f410b95ca 0x21cc535810b1686 0x2be40fb40f38daa) (w 0x1674079410b928e 0x321c061810b0c2a 0x2044415807b0b06 0x21cc438887b14d6))) (q (q (w 0x146407386d50e0a 0x256027856d012a 0x14404a83671745 0x232a028c04f0ada) (w 0x2564bf88e716e2 0x1ce05286fd00e5 0x178404a858308d2 0x21ec415887314d6)) (q (w 0x13c38283850daa 0xd7c38e87370ada 0x2a52052c0510d16 0x1bb2073c8e31392) (w 0x15c4052845d09de 0x2961af80510ae6 0x6a426683a90ba5 0x258c04a84910bc2))))))))) (q (q (q (q (q (q (q (q (w 0x21c4408887314d6 0x1cc1f4874a81e7 0x1c741c2835f0e02 0x1ce704835f0d16) (w 0x39e25384cd01cd 0xea40738d071f75 0xec54782530ba6 0x15c4039845d0dda)) (q (w 0x29ac1af868b0ae6 0x1b54438881110e6 0x13c2b689270a5e 0x39e2f08dbe80e7) (w 0x249c07980731261 0x1c7439b8051014a 0x15b436a835f0d16 0x1ce49a8933009e))) (q (q (w 0x2dc47628a8b0c61 0x29ac438859d152a 0x341c49440a590e6 0x174c085c3a901e7) (w 0x204405285e10352 0x29649886d510e2 0x20140408b530f95 0x238c779859d1986)) (q (w 0x1a2c49380a511d6 0x1b54438881110e6 0x44e2ce8630814b 0x3fb44c988ed123a) (w 0x15b436a8871014a 0x2960398051009e 0x2ccc46983a901cd 0x1244345859d1a5e)))) (q (q (q (w 0x247c4ad827f12d6 0x2944ca899b11de 0x144027856d00e6 0x2ff44df847680e7) (w 0x25f44408a1b1a9e 0x124457b838d0c36 0x7bc32880ba814b 0x22c3d587f719aa)) (q (w 0x2943c889c90eb6 0x28dc6838cc30d2e 0xbec43888110ed2 0x185430d8b1515ee) (w 0x5c436a887314d6 0x2964938929152a 0x27640458a6d0e71 0xed462a83b30eb6))) (q (q (w 0x12446838cc30ec2 0x25fc4b389890f22 0x28dc53580a512ae 0x1b54438881110e6) (w 0x22e11c893311ba 0x1e6c046819b0fcd 0x18c465589c91232 0x330c6b4892d1a22)) (q (w 0x24a40b888110922 0x2a5457b8b71162a 0x21cc51b8a6b10e2 0x249c36a887913e6) (w 0x29646e89311712 0x22c05289a71239 0x22e11c86d510e2 0x29639b8f271215))))) (q (q (q (q (w 0xf4c02785030115 0x1462b6807300a2 0x62c0cc82c71211 0x20f466187e70102) (w 0x2dac1d983b51026 0x1ce32684910b46 0x1cda028c0511269 0x1a2c1af871d0d9a)) (q (w 0x2ee02789268117 0x2d4c47b8f0b121d 0x21cc2488cc30102 0x2ec36a88711022) (w 0x15b449480510116 0x354a045c9351262 0x263c052811d9436 0xd7c18286cd0102))) (q (q (w 0x1442b985710a06 0x23d2052c08b1712 0x1e1a08ec919023a 0x1448187fd1b56) (w 0x201414682850516 0x1002002c769023a 0xb842f684ff0032 0x141b182c100fa)) (q (w 0x2bdc1c2838d014a 0x2e24281861b0c2a 0xd9c43c89f314d6 0x341c1d488730922) (w 0x1444938cc30102 0x15b436a88711022 0x2672002c08b009e 0x144c08e970d9a)))) (q (q (q (w 0x14449388730f86 0x24a4498804f0daa 0x1b344d040058ada 0x1cc3e189831d2e) (w 0x266c4ca8ba306be 0x13c2b6896b12b6 0x22c0028051131a 0x1462ef8b06800b)) (q (w 0x2bb2039c1a91e31 0x22e3e584910c2a 0x2963e58b6511b9 0x237a045c59d0115) (w 0x12443e5808b1496 0x27b444585ea8117 0x2494810890f196e 0x2c040458928823b))) (q (q (w 0x22e028811d0e3e 0x3bb449484910149 0x1a2c04585dd00a2 0x15b40fd80bb0d92) (w 0x24c4002804f03ba 0x176c58340059266 0xd7c7c886d080a3 0x40542ce89e48117)) (q (w 0x249c2b687cb1262 0x20fc45140a5809e 0x21c424887c3017e 0x306464b906910e6) (w 0x2941b18f91126a 0x14028808b124e 0x132045c04f0ada 0x2c0c645808d0512)))))) (q (q (q (q (q (w 0xc4c68b8dfb01aa 0x8740b683910756 0x29ac4088b7d0636 0x21ec5338655163a) (w 0x167430c887310e2 0x257447d8f410db2 0x253c4ab893b118a 0xc62026c95b12a6)) (q (w 0x17541c182530a2a 0xe4c7b840a5801a 0xc4c02b831b1572 0xea405280f100aa) (w 0x20446618d070102 0x1b5443988710f86 0x3efc60540558922 0x26845db83930a5a))) (q (q (w 0x3c02a89831292 0x15cc37f867d0d46 0xd7c7c8804d1736 0x15b42b8800500a2) (w 0x235c74b400f809e 0x260c4a489a10726 0x19f40078b9900aa 0x3e4402685730dfe)) (q (w 0x15c4002805106be 0x15b4494804f0ada 0x89c1c9807e801f 0x3e44026800f128a) (w 0x15b4002805106be 0x3bc44ca400f809e 0x25244d08bb70726 0x3c5463b404d9306)))) (q (q (q (w 0x22c5a982e10cfa 0x1400781b31d0e 0x2d4c388400f8ada 0x2fc661883f0102) (w 0x21c43e188111252 0x249c02686d510e6 0x1b34027856d001e 0x11e4409400f8116)) (q (w 0x3092026c9291a0e 0x3ca026c04d0752 0x132028c8711022 0x1b3400789270cfa) (w 0x13c2b680050116 0x1b541af853a801f 0x14306800f0a06 0x9fc60a404d926a))) (q (q (w 0x15643988e91232 0x1fe4738631122d 0x22e487863111b9 0x21c402a80a58b46) (w 0x13436689270922 0x1b64498804f001e 0x1c8436688591352 0x1345d180050cfa)) (q (w 0x156007856d009e 0x1fc078c52d206d 0x265a03fc5a31146 0x25fc48d88eb1b7a) (w 0x21c43e1892f00fe 0x2aec42c407f90e6 0x325c36c82c91352 0x19f4493849100fe))))) (q (q (q (q (w 0x15b40268ba3000a 0x1fe0278055001e 0xb0404382e1116d 0x1c4414583630672) (w 0x11c04082391242 0x48c0578b6881e7 0x16145be8b1f023b 0x201449680f30a5a)) (q (w 0x28dc24882390b46 0x24bc6618931076a 0x299c02888111056 0x1b54439887110f6) (w 0x2e8c02a807f124e 0x3c2b6804f009a 0x3ba2007c56d1252 0x3c0ee826d0bae))) (q (q (w 0x1602780050cfa 0x3e661811d0b09 0x37fc12986fd0c15 0x20443438d070752) (w 0x35ac494800510e2 0x37fa026c0050ada 0x15b402682590216 0x2ec4388811000a)) (q (w 0x249a026c9350daa 0x37fc1d4901700a2 0x13439b8d6b04b2 0x136002804f0ada) (w 0x15b46568c2513fd 0x15634385730ae2 0x2ec03fc0510da9 0x1402a83a90ada)))) (q (q (q (w 0x2e8a026c04d126a 0x15b4002842f00fe 0x169c3a94055809e 0xa14046808f0672) (w 0x23dc49784911986 0x8e448780551252 0x2e8c36a88711022 0x13c002842f0ada)) (q (w 0x14217890e80ab 0x2ae41c2882280ff 0x204401d8c8b001a 0x3ce24886d510e2) (w 0x42e1648f891889 0x195c3ab816b038d 0x35244608ca913ae 0x48c0438cd7114a))) (q (q (w 0x20ac43c87a70f72 0x1e447ec849110f6 0x330c0408873146e 0x50636a88711022) (w 0x2ce45a0816f1955 0x5044da877d0672 0x2040d0810b01e6 0x330c1da827f0752)) (q (w 0x24bc46e84911a0e 0x1b3403f892d1252 0x204402a82ad06c6 0x1b5443988710f72) (w 0x13c0268ba30472 0x2ec002842f0ada 0xed40078b1e80ab 0x28dc408882b16fa))))))) (q (q (q (q (q (q (w 0x21c443d8a6700a2 0x24b4296892910e6 0x2ec49786d5126e 0x8e40268ba300aa) (w 0x13c2b68005085e 0x1614226811c801f 0x2c7c6838cc30b06 0x28dc408882b16fa)) (q (w 0x21cc438887b14ce 0x177476c404d8a5a 0x9544178dff0c22 0x15cc2b8856d04b2) (w 0x14602781dd0d0e 0x35aa02ac5df1299 0x13c0ee8051159e 0x234203fc005001e))) (q (q (w 0x204a079c3690bba 0x3cc1d48d071aee 0x24cc47b852d050a 0x2ec4878491125a) (w 0x3c0ee805104da 0x15c42b98005085e 0x15b4494807f009e 0x6cc36f85ce80ff)) (q (w 0x7740288d6b0d0e 0x14007807f009e 0x3aac7ce400593ce 0x13e65b8924801f) (w 0x14636a887314d6 0x2c6a03fcb771249 0x13c49840bb84fa 0x3ce1c98ab8809f)))) (q (q (q (w 0x24a448784910225 0x237449886d910e2 0x234267410b924e 0x26427841138e72) (w 0x21c4366808a823b 0x44c3ad41418daa 0x2ee16780ba8227 0xa1448d41438b3a)) (q (w 0x3fbc4cb4153920a 0x5b60b281b482d7 0x5be68a874719fd 0x60e06f81570611) (w 0x28dc3dc86d3095d 0x24b403f8932830b 0x25745ac895880ff 0x66e3c984d08333))) (q (q (w 0x24c44f5859d1a99 0xe041e541ad9252 0x6e67038930835f 0x22920e3c6291b35) (w 0x120e8c8c105b6 0x21b435940058aba 0x7ec48741d38c6e 0x229414281ac83ab)) (q (w 0x1449c41ad91ee 0x49409182b683b7 0x307c5549036824b 0x10408189ca83c3) (w 0x160c1c28c0e83eb 0x20444158b2917b6 0x21cc438887b146e 0x1d7c64c853883ef))))) (q (q (q (q (w 0x277414a8329100a 0x1f0c2ce8adf15f6 0x29ac7208171162a 0xa0c02c829e8413) (w 0x68c0f2420d85b2 0x21244b7423382fe 0x124c2488960846f 0x7e002801e8473)) (q (w 0x266c4c687e71329 0x15e4002857c847f 0x287a130c13d04bf 0x177c421426d8f12) (w 0x9ce13e8e1684df 0x25e44c2851b12b9 0x189472c427997aa 0xaa62b7892a84f7))) (q (q (w 0xade1ab8ea10625 0x2640a480770191 0xb361288ac680ef 0x24dc16ec523124d) (w 0xbd611c8bb485e7 0x2502182c6771ef5 0xe4c4a54309890e 0x45608a890e861b)) (q (w 0x8e617a8239129d 0x6b649484910359 0xf2c22c80370609 0xd14188811485eb) (w 0xc4409b8db4860b 0x6b4487433d862e 0x33940028238835b 0xd9e67789368683)))) (q (q (q (w 0x242a1b5c37d1595 0x3cd401c438396da 0xe7e74488128723 0x220a1d1c1fb1255) (w 0x1046bb43cb8b16 0xa5c6b88804879f 0x1d143bc83cf00d2 0x88408184330eb6)) (q (w 0x124c6e186f5095e 0x24aa034c7c3146e 0x1d743854297800a 0x136a1e7c4b1071a) (w 0xf641f0c369027a 0x13a41f1c3c30bba 0x136409e836887cf 0x94433c8b9c87d3))) (q (q (w 0x25c78043eb859a 0x14b44d240978136 0x46c2aa43ed92be 0x940ff8bf087df) (w 0x13d42f18d5687e3 0x12242f3840287e7 0x78e11181e287ef 0x9da111c6311445)) (q (w 0x10ac257422f845e 0x40c110832c87f3 0x2ef2196c29f0536 0x1f546cf43fb8c46) (w 0x5c73644019462 0x10be1c988a68847 0x1c7221fc03706dd 0x370a22cc30b08ce)))))) (q (q (q (q (q (w 0x159c01c445d9112 0x1c2c124870e88df 0x2cdc0998ea688e7 0xe223cc017013a) (w 0x1761b1836500ba 0x1cf467383730965 0x121614b893886e7 0x37d414d810318d9)) (q (w 0x24a2246c1710002 0x225a247c92714aa 0x5c1fb44979a06 0x11cc23543f789ee) (w 0x128e1708c8c88d7 0xe203ac0a900e9 0x15d42bb83c301ce 0x12e600289608153))) (q (q (w 0x1bba25dc3c11849 0x28d469e44bd89da 0x5dc165827d1682 0x176c3d244bf80ca) (w 0x121c35844c18356 0x38c28b44c38c6a 0x1ad421b860881c7 0x2ef221bc66d0c6a)) (q (w 0x1bd44d244c594ca 0x13be06185828997 0xf821b4c3d906d1 0x13f61e384f18ac2) (w 0x5f60be81e31e99 0x78e7ba80331399 0x13fe28e888f1779 0xd36332834d0e19)))) (q (q (q (w 0x140e71a8a851b81 0x254c4a880c31d15 0x14465e482b68a1f 0x3512297cae71149) (w 0x124c495453b84fa 0x29ac51b8d308a8b 0x157613e8b668a8f 0x237447b8d611149)) (q (w 0x4dc1b7456d9252 0x251a09bc3170622 0xa6425a436f971e 0x20cc405876f1426) (w 0x252c0df89428ae3 0x39a449f4573928e 0x124c4b8897512f2 0x13bc4a945798d7a))) (q (q (w 0x15f61ac8db889df 0x182c308843b0841 0x1c3455481fc8843 0x10ee1ad890e83fb) (w 0xe2e39e838b13ad 0x67221fc035087d 0x1bd22c5c59b0b42 0x2c63d458f911e)) (q (w 0x16961728f868b2f 0xe20cdc19b0ee5 0xe22d3c463027a 0x119c12f45b38ad2) (w 0x16ce2b385b28b83 0x2e2a2f2c13f04bd 0x22a22f5c5751d3a 0x13dc2cc442f885e))))) (q (q (q (q (w 0x17f62e0871c8bdb 0x181e36a880f1535 0x142418d80d50629 0xc563e187e30df2) (w 0x183646f8cb711c1 0x17741e1846707c1 0x934359461589d2 0x1f2c60b461b84b6)) (q (w 0x15162a289268c4b 0x22944608a3b1249 0x190609f871c8c6f 0x239445584bf12a1) (w 0x12fe47f893f1192 0x116440e84631631 0x35ac33f813f04be 0x31dc0d786ea88b3))) (q (q (w 0x3c4496464984aa 0x23aa078c937124e 0x194645889731902 0x255a32bcbb311b9) (w 0x32dc45346518ca2 0xdbe28d8c8106de 0x24aa306c60d11d9 0x249c45288dd13a6)) (q (w 0x1946328897e8cf3 0x340a297c52f124d 0x194217468f84fa 0x230234fc4b1095e) (w 0x3d2351c8dd05aa 0x33cc18c833500a6 0x26b43468f2704ae 0x14e1ae871d08ce)))) (q (q (q (w 0x2e9a352c3c70b99 0x257c06188fb08ca 0x27c447c40c392b2 0x119647d89071202) (w 0x245c48e89f11221 0x54c23282851226 0x2f34061891282a7 0x119623289048187)) (q (w 0x258c4b389f112d1 0xcec47846a7927a 0xcee41f895d1242 0x332408a81fd121d) (w 0x9bc49c9021126e 0x77400281610d8a 0x124404541fd8d92 0x24c42ce89271252))) (q (q (w 0x1aa649b80bf1106 0x1aae2e781cd0d71 0x1bbc355855f1ef9 0x1aa427a872d0912) (w 0x7742ef800502c2 0x7f636286c903fa 0x249c47b8bb30359 0x61a0d6c8dd022a)) (q (w 0x221456885970456 0x6c0d682e70356 0x177c002816103fa 0x2fa0c3c6c903ba) (w 0x24e40d6c9370f9a 0x140b081150d8a 0x7740c3826f0ab2 0x25fc17f89ba830f)))))))) (q (q (q (q (q (q (w 0x124423089171302 0x25620fec6a71452 0x54c23281fd0186 0x255c32786908187) (w 0x30c2ce8993044e 0x30e76388452042 0x30a0a9c61514ed 0x5843628733097a)) (q (w 0x163428b40c3800a 0x1d945f9840701aa 0x40847688891112a 0x7f600281150d8a) (w 0x5840618bf51272 0xbbc0ee85df000a 0xbfe0ee826f030e 0xbbc230c0991ebd))) (q (q (w 0x1f0c05f833a88cb 0xcee4278891112a 0x1b247be84650ade 0x1b1432582ff1b9a) (w 0x61c0ee800502c2 0x213c08a81ac85ff 0x1b143648005035b 0x157c002856f02c2)) (q (w 0x1455881ac88cb 0x156c06186c90d8a 0x61c17784650072 0x140b081dd0bbe) (w 0x177c17f807314f6 0x157c69d40c383ba 0x177c0a98005158a 0xcec6e681fc835b)))) (q (q (q (w 0x1b245e581610d8a 0x54c002893904de 0x7742ef81870186 0x192c03981ac82c3) (w 0x7740c380c302c2 0x23da061c6c700e7 0x3df42e941618cae 0x183c78d800e830f)) (q (w 0x93413b822f0052 0x3e0f481e50fc2 0x20ba0d6c51b1471 0x136432241e9827e) (w 0x4fc3cb41fd9f0a 0x8be27689ab0792 0x26ac117886f03f9 0x2c4a0fec2e909da))) (q (q (w 0x542117c27d02ee 0x344067813100f2 0xbc33340798582 0x159c749402f805a) (w 0xd74393871d0ad2 0x2a3418142ff9d0e 0x22540e18ba90322 0x6460c987a3107a)) (q (w 0x64e24c84970e1d 0x40608081070b09 0x21c40268a3108e5 0x1bd425385b4809b) (w 0x1a0456243038d7a 0x124452d433b8072 0x5c17881e288cb 0x23dc4928a7b0356))))) (q (q (q (q (w 0xfb61f6898685e3 0xd861b0835f08dd 0x11be74e836508dd 0x125e4538ca11159) (w 0x29ca253c2f31255 0x1c05544bd86ca 0x29e00380a68157 0x3d2003c00701e9)) (q (w 0xec00640098012 0x1b6036800c8077 0x32075c0eb0019 0x19fc304400d81ca) (w 0x3d6005836a81cb 0x1c72029c00500a5 0xf54257436b8e3e 0x16d40b8838a87ab))) (q (q (w 0x16ca1c5c73f0b6e 0x12522cbc7231d3a 0xa7a24ac6bd0d82 0x11e22e9c28300be) (w 0x370223cc2e509d6 0x1612034ca3700d2 0x3804385460f9ba6 0x4fc2bd461589b2)) (q (w 0x32340ee84db08c6 0xba40fe84ed013a 0x1fb483e457b8d8e 0x291c21986f48c9f) (w 0x1b6443987c30a6a 0x244c75f8e348caf 0x189c0ba8cca8ccf 0x1a465188ba88c4f)))) (q (q (q (w 0x29b2353c7cb135d 0x2d2a24ac171092a 0x117c2f246178c2e 0x1aa665184588bcb) (w 0x359a355c12b0e1d 0x1ab658f84af0956 0x1bda35cc27d135d 0x201453086bb852a)) (q (w 0x1b4e2cd8a6b0f86 0x1ba619581031b81 0x19b43d281d30f11 0x1b5452689fa8ddb) (w 0xe2c65a80b68dfb 0x860108435085a 0x1c7205bc839057d 0x5e42dd442d88de))) (q (q (w 0x22237c75b04f6 0x1a37fce1d026a 0x1ac237fc6ff026a 0x3d7a380c5d908fe) (w 0xf2404b4705813a 0x26c1b44097878e 0xb94382471189b6 0x7ec0398ed28e5f)) (q (w 0x1a23a3c0050d92 0x116c01c40698a46 0x19d452886b106ca 0xd962eb87251602) (w 0x1d2e29184931011 0x2a9a3a8c6e30581 0xc6c3ec47578a46 0x1ca45cd85b28ebb)))))) (q (q (q (q (w 0x9f45298b0a8ecb 0x1e1e2948be28ee7 0x3e4a3c4c4891e09 0x48c023875b0602) (w 0x4042c288050a12 0x8843f18499099e 0x1f0c408882b0df2 0x1474439887110f6)) (q (w 0x121c220814e808f 0x3ab45c94027804e 0x170c12385be8203 0x1bc23d80ce829f) (w 0x13dc5fb840506fa 0x8ce00b82330912 0x21e24c8087099d 0x126427f85f91d91))) (q (q (w 0x2ea433042478a3a 0x29ea220c889112e 0x17142d945c38bbe 0x16ca2fcc7270b8b) (w 0x307479346619ea2 0x15a42d9856704ae 0xbfc38e856305d2 0x25ca17fc72706ba)) (q (w 0x15a64bc89751eb2 0x408424c820f045d 0x33642fc890f0ad2 0x1c9c38e420f800a) (w 0x3ba42eb820e845f 0x83e46e822f0d8a 0x83e10782cb11b9 0x83c117c5631251)))) (q (q (q (w 0x233c4f788c8841f 0x177c81088c51186 0x1c7477485d70bba 0x1c9c00286c70d8a) (w 0x27ba107c20f19b2 0x23e447f89050462 0x2c042eb85dd11f6 0x1b1c38e85b31dd2)) (q (w 0x83c66c8727000a 0x159c3208b8c841f 0x243c592820e8ad3 0x1c9c2b4420f8bf2) (w 0xd861b0871c8bf3 0x1c9c1b085f90f95 0x184c8218ac88bf3 0x148c28386fb080e))) (q (w 0x207c44489271256 0xc8438483410ede 0x16cc5e78005121e 0x3b442b18cb30e3a) (w 0xd8410785f90d8e 0x107c6c90e4e 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(2,2089179),(3,981874339568910491),(4,981891931754954907),(6,873801142919995547),(7,326710123022550797907673054995044709466248),(9,64473561576999749432685049346540142616),(15,136355080093915),(16,59157298673058875914757690298940456978),(17,224855228514332),(19,77380144799408472358166680),(23,13503521126143666995231),(24,222656339492894),(29,13020446739),(34,188022327042067),(35,933444572574871298600235360332),(36,103373414358607431060406296),(38,13909417057455664980053),(39,1603410123627044949),(40,900786453511757909),(41,633902378470248627224138178743),(42,1121525515335098537),(46,77077581330124838779936937),(48,93091900048575592447320089),(52,1878069770197835800),(54,873787398689071253),(55,873797844385079445),(56,6862999512080477683768),(57,1121524964774281385),(58,5030612046639080542809119111037092),(59,55617340025842873998188680),(60,554662427453251291477529772168),(61,107603253436822849469349984),(62,1148518522038853782),(63,12102145099422759559238),(66,93696436745360302324047897),(67,1540281106178498585),(69,1860088912765796434),(73,873787398823288983),(74,107603032030833776471711840),(75,72846340961481333786484887),(79,968380583385489559),(80,968380584794800279),(82,15237848373378008539218),(83,963859941059395735),(84,9408911461311208562857),(85,963870386755453079),(88,1008908583192756275),(90,10330856755609085313032),(91,1044962119492493478),(92,855784545655660693),(93,4464553466435654311989),(95,1711496516295360637),(97,136904902926505),(108,1144037462735388731),(109,544983389372350486),(113,990912328102043805),(114,1148547663124029642),(115,8781690621113876734121),(117,873801142920011931),(118,986394981894971547),(120,14020660526284887507124),(121,544982289659535380),(122,72846340961471437913637032),(124,1270046982970499095),(128,1148554810352132283),(133,70730056608784742072918072),(137,6936799510801490445624709250039836),(138,139650460467263),(142,855784546662342809),(146,11437233557518980227103),(147,9445881516147971907742),(151,67707815720607179921850504),(152,7969853728537095381128),(155,9371792768990950310058),(160,1139512968427094098),(161,4464593998832300646453),(162,58492968678424516003266866959299608600),(167,1612345298024710191),(169,1121523866067984585),(170,195720317820963),(173,1342104577746755623),(174,1342132618984276011),(175,126034132481866612198375459),(176,100067638968377),(177,1085498367852109997),(179,1121522766086627540),(181,108208159068432950658654246),(182,819750801170038951),(183,14316384837784073576507),(185,72846340826355751168843929),(189,22971509232241996432949276),(190,8560068465856640999560),(192,72846340749793457857699976),(193,427441509965115563361383630296997228150802),(194,8457992611382674279842311079084053),(195,8892375605648435757214),(199,13208440770560141221967),(200,8437796865742796613672500627578916),(201,4685936915517463314482),(202,487303126865555190616936877163705083854866),(204,9298239993616536404052),(205,3615953696699328118806),(208,1148518522038804630),(214,3984938126017167007817),(215,963883583579685063),(220,128650981294130),(221,574473698252265855907775398024),(223,69827377897575),(224,594281344819634416248291901576),(226,72846562137745039782396073),(227,1711436585461522509),(229,572023680713711672),(232,92369178271801),(233,9445818464107142906029),(234,136903896236090),(235,103915929796773),(236,66527702081572),(237,1794174),(238,136904634491092),(240,6863008549516704981084),(241,594283460734921598935651106952),(244,127558852657343),(246,1135035757078741048),(248,6369414459848786694579663816376346),(250,22972025817643301749407765),(251,7647042885508448553198579452928085),(252,5192893617573409747063214485872798),(253,136903896236219),(254,1121523315238166681),(257,572023680713678918),(260,15385147566257502584885),(262,11363739314099469885459),(263,140204444598497),(265,1342130966160039973),(266,132506654728361),(267,207266465587307),(273,4464553463685130420277),(274,102266259726501),(275,9298212978621948969053),(276,4706088545755149215797724698714265),(279,17114603606),(280,1080992565644075062),(281,4888635186667774761822311968743577),(282,1135037410910306460),(283,9372081028507381710934),(284,119861130461267),(285,1914091971288031279),(286,115463336817676664395079716),(287,108208011521562439939194918),(288,842274297670394025),(289,227057674838119),(290,959373384130699413),(291,309518561497818033098192511026),(296,127558852419759),(303,123159665295518),(304,123159665295511),(305,13577375657530682105897),(310,8670879544034544943271),(311,136904701305001),(313,36573622015055278700421173),(316,1135030266031145053),(317,213312839983132),(331,2089050),(339,6862751804750760943636),(340,14429708378),(345,1022646675111050293410137563159),(347,9298014799895232462997),(349,15237474504785585840163),(350,208922913775708),(358,9445818460808339390639),(360,1711436583582261277),(361,100065759666233),(366,116556621914203),(376,594281345077744697747962396726),(377,138552692940891),(378,5192893615759984079113828429217960),(379,968391031162069145),(382,15533212478827332804681),(383,1148554809278161079),(385,14021128846213328314451),(386,1144017671660322879),(388,633898146602654643769402818728),(389,113812272791734),(390,1135017065582338117),(391,1053912140182569052),(394,1032499423640286808381344931922),(399,1080956278068961333),(405,2804179850670448672796),(406,6247289200000490015721345511735332),(408,112162871140533),(411,963872586918969395),(412,31133049908326391303356434),(413,8671014676764122529950),(414,9372022453122037629098),(415,14228742341),(416,117661972283475),(419,819747494782476325),(420,544996034964029478),(422,1720444883556589615),(426,127558852665547),(427,104466155413658),(432,1153061708313141435),(434,9408961006406077309111),(435,138553095626845),(436,127558852591774),(437,1148557009912447166),(439,59157542425965668668418956558481399861),(441,118789505945952442181124114),(445,445897599628140562),(447,1085497268340482223),(449,9298167936026592124982),(452,9445854489053589078169),(453,118790096345335697382801426),(455,12544348966810664149065),(456,8892371085554523357342),(460,8560081976655522889765),(462,56630687850546),(463,1544785255562125380),(465,136903426269274),(467,9445854480257496047785),(469,188022327418947),(470,1540278906820091977),(471,102761830983068566870712357),(475,14021056788617881100317),(485,209469448831103),(487,8458710693676141151935427995385925),(490,102762089251004096147169351),(492,15571149007),(493,6652907677583645515864133500911624),(494,11585118262331840045098),(495,36573142359167619555549221),(496,8560329700476840427718),(497,1121523315305537737),(499,136904701567177),(500,1044962121573056663),(501,633898146455076187030410559663),(502,9372081019710080008285),(503,9298154428528259072189),(504,1139541563380555949),(505,9187564039926101622920),(506,1053968765165740124),(507,8892344063958369771673),(508,106398016348957236963983437),(509,1711436585461620827),(512,124828527693225132561227858),(517,32342123319906909152313362),(524,127558852403371),(525,932356736383549611),(528,8781708644858772078762),(529,75263602201309745218134169),(533,193520556679237),(534,9445881514501926035639),(535,954873082366435352),(539,8892389116999288594608),(540,1062978717293699247),(541,105015642677306),(542,1711496516294647893),(543,139651869827254),(544,1039908021006678172207969394741),(548,8892375605648972603550),(549,208915598319661),(551,9445872506202152861883),(555,123159329726664),(556,77380661353286780111732922),(558,1891580569079947324),(560,8523224525001905660057),(562,1860056470931546191),(565,63477776521384770808578285148565766174),(567,117278939093348055045808156),(569,25636626479),(572,8265109729454964678809),(573,873798943896707223),(578,1032282),(581,8302025742198462685332),(582,6247190154822971281194417232568344),(583,1531341535277776916),(586,1878047777616207907),(587,106394327572159025853988888),(593,968378385771700377),(595,138553096568925),(597,1531274456545533971),(603,963886880704323638),(604,140202094575702),(605,1085498367583838409),(606,1148531167496429735),(607,539805937576382758785601699930),(608,1085496718316200105),(609,77380144857965714686615757),(610,4612231013362437939256),(613,14020669548871533035612),(618,115465033918148490453106719),(619,119310435016898),(623,128650176127019),(627,1013428126947401881),(631,106394327572165626144981076),(632,8560329705424709935302),(638,8560329705424709935299),(639,4612172460519565443146),(640,76168968220261088685293666),(641,563009333156814868),(647,871582331471207837581767057492),(648,9298113880736772030613),(649,230905965559870),(655,12765583798204147130397),(663,12544740816812556042293),(668,29017651170518961221894172),(669,29622077164319029332451353),(674,14631469139),(675,126034501655466357584994332),(679,139103322218668),(680,1076469725167837367),(683,1603350194001715241),(686,31133234438837317008810037),(692,1153061708313141431),(694,7896026217646117322837),(696,1042375135155454510495603130421),(697,9298240003517442941000),(700,76171182081803195312152659),(701,9372067508911399690393),(702,1058448729051619482),(708,131956831412349),(709,1324112719359836199),(711,4612172457770786373706),(715,1148557008972816567),(722,7010586999661312336025),(723,13356089495),(724,11363577187812560371741),(725,208915598368813),(729,17114603694),(736,131406673658014),(737,1121527164602605737),(738,1153061707843379387),(739,1540348734533451928),(745,11363577186163292930067),(754,123159665270975),(757,1153061708111732919),(758,77379554481075717200412825),(759,12214247475),(760,107603031922717144818294820),(763,544982289659494429),(765,1558296054712672282),(766,9445881506803935068318),(770,1630363545428901930),(771,544997683828957216),(774,107603253337730461379420212),(775,14094897809208430526495),(778,14094352922036661313663),(779,4612194984015663169609),(781,9445818463007429484711),(786,15533194440244534345810),(787,13134590733973237112873),(789,1711436585461260333),(792,1860040527677186101),(795,7379454317789807525941),(796,139104127639708),(797,107598382906339412232339474),(798,139104396091548),(799,9298240005711365873700),(801,1071985916682657962),(802,1040435979809480854),(804,4827795387310923906688518142222511),(807,69293758047160790948467864244087668764),(808,841869957139629289039084060778),(810,563016481123041336),(811,4612231001816760426552),(816,1153061707843379390),(819,114856808255410536155144250),(825,16108044397),(828,76170370371003163035762744),(834,1148549312391143607),(839,1896072073475186741),(840,227057674412063),(841,8634085149369223168093),(843,382843905034723349),(845,131956831412335),(847,841863307161880389488084664373),(848,66527702081604),(849,98967321255961),(850,1071984270166909123),(851,56221766037637546858135608),(852,9445881512852390150330),(853,210015243984919),(854,841827035218026043279745056802),(855,636374026533547846395690778760),(860,4464553463684929085493),(861,14020088505349865627685),(865,237501088940082),(873,126035128889809657284673589),(882,114857251076368393546211388),(884,6896328777757587974243245244186668),(885,1058472919582498986),(886,77380144844453266469634219),(894,563016479579480093),(895,119857237680279),(896,77380144857966264375173321),(898,8523364137141049565337),(904,8560329700476840362137),(905,210023767457854),(919,1040449723704877209),(922,229264281542748),(924,213859441066002),(925,8265096218102433816648),(926,216058464321554),(927,26374594578),(928,218257487577106),(929,222655534088210),(930,220457182003228),(931,1121524965109883092),(932,4612172460519297032262),(933,563016479982395465),(934,3615976216347537866788),(935,187475121897532),(936,1157562006184059030),(937,227055728476210),(939,4612095893827939254292),(940,145690391314460),(941,213310356422684),(942,104466154496027),(943,217708402933788),(944,1603343596663513133),(945,222656205258780),(946,140203907621051),(947,213860246470686),(948,3416427),(949,217708537167902),(950,233103042428978),(951,231453774987314),(952,1711436585461309493),(953,29621818896379103888711705),(954,103366643802266),(955,3252501),(957,13135613073079688339529),(958,23576045938027306682605586),(959,3350807),(961,3514649),(962,3186971),(963,1711436583984865309),(964,77380144848953015792959657),(968,12544222867120810532893),(970,4612100383681926307882),(971,9187446935889221238937),(972,8265105231898758324310),(974,3252519),(976,954862088324022309),(978,1085496718383702182),(979,3481897),(981,3186987),(982,77380144857966262831407275),(988,3416373),(989,3449141),(991,227806659927713056307292815380),(992,3547445),(993,3416445),(995,3449143),(996,3210048751039504760857),(997,102266796671027),(999,3383611),(1000,3416379),(1002,3383643),(1003,12617998495),(1005,309507981736482249234144673822),(1006,572025879401054268),(1009,3416411),(1012,3252549),(1014,229256563843149),(1016,8744815148463807750298),(1017,1720504262822486143),(1018,3481929),(1019,3187019),(1020,3219787),(1026,229254751731762),(1029,3449173),(1032,3383639),(1034,3449175),(1036,10182981076687983411221),(1040,11437553315291949621270),(1045,3514721),(1047,1044962120968954014),(1048,544994935116857380),(1049,3449189),(1050,544986138151632964),(1052,8560329686730864517286),(1055,138554169589859),(1056,37782326334113491792052244),(1061,11363757331797856657449),(1064,37480832969676653955743772),(1065,3187055),(1066,9298240007917838893258),(1068,1153061708312797359),(1070,3088753),(1071,3481969),(1072,24093073464),(1073,41210611658986027591526183109144150168),(1078,1071986469458288813),(1082,463921344993206345),(1083,762626076966171254961583095862),(1086,520009945263184042463282894520155323465752),(1095,1715922041670615114),(1096,1720477324451766382),(1100,1071985367463542883),(1101,616563659809352239834249511062),(1116,208924121595996),(1119,8892389092256921264297),(1126,138552223965364),(1184,77380144848956864553386152),(1190,1058473471284469929),(1211,1603350193733214249),(1213,1153061708514123951),(1233,1603350193397997645),(1236,100067638714425),(1241,37783101309053563436679236),(1242,215509513912350),(1243,75264524574546076341141640),(1244,1008922878186094661),(1246,33852911673072115048103966),(1248,2941049),(1249,2809977),(1250,3383607),(1251,36573621997040880392273973),(1252,3136257270044453732370),(1255,25692477869176789232009237),(1256,126455917600820),(1258,2804125800877313556508),(1259,216059135492124),(1260,2878034374362090684444),(1261,128107333345477),(1262,195719647174733),(1263,841863306497923736609925775414),(1265,27808651550417786673471513),(1268,93695551328666912121307177),(1270,3481957),(1273,3481959),(1274,208915598680141),(1276,140201558532283),(1277,1711436583582212125),(1280,1040442578087477443),(1281,37783101322572609528234026),(1284,1071985917487964323),(1287,102266795630643),(1288,195720318345252),(1289,1603335349118509092),(1290,3383655),(1291,11363757331797856657444),(1292,4464382312605236477972),(1294,93095110340545198871167012),(1296,1040449725718405270),(1298,72846340749794557503545480),(1299,195719982514212),(1301,1711436584387829820),(1302,23958855736),(1303,3088743),(1304,3383679),(1305,572023677089415223),(1307,3416405),(1310,3514709),(1311,1040432131384615062),(1312,69827109437496),(1314,27918278712),(1316,544968543952085028),(1319,563016480049299512),(1320,1153061708514517182),(1323,13135135721761327120452),(1324,210015244656719),(1325,1860056470931521615),(1326,136351657132089),(1327,1896084170183860260),(1328,1603350194404778020),(1329,139650796011694),(1331,3449209),(1332,66527702114372),(1333,3416421),(1334,229253677752355),(1335,210015244394575),(1336,139654084771951),(1337,113262516822174),(1338,900812289283104805),(1340,1148521271623344282),(1341,1071984270166646953),(1342,210023768080566),(1343,196819494158374),(1344,196819964190790),(1345,227066198311094),(1347,231452701007907),(1348,37782326334113491792052260),(1350,210015244574799),(1352,11363446581224343371796),(1353,208915598811228),(1354,66528037658660),(1355,1558296054712688666),(1358,11585118262331840045082),(1360,13208364211565834723401),(1361,2877975834164675854366),(1362,138554573168797),(1365,130857387212871),(1366,945879890288338208386951086135),(1367,14698602670),(1368,1085495069049020623),(1369,8523817022),(1370,3407993),(1371,3121273),(1372,544982289659494420),(1374,8301940156211544694937),(1376,139646366261351),(1377,13135613054937746448420),(1378,8781695141206379839646),(1379,77380144830941916288123055),(1380,15704498285),(1382,1071984270166581411),(1384,70126220762173494508462216),(1385,33854018603831621241389086),(1386,68727597793372),(1387,196271215050844),(1388,8707921675710759395486),(1389,9372081028507381432372),(1390,4464548965035050205204),(1392,1540287703248683081),(1394,1603340847549161545),(1395,12544200348022960726041),(1396,8633932013241286017178),(1397,207266331328604),(1399,1040435979809530006),(1400,139654890127590),(1402,7896062248093343768728),(1405,208915598762044),(1406,1144030867007455301),(1409,213860850753570),(1410,1612358492768493606),(1412,13577312605488510935113),(1414,4612194984015327305769),(1415,210015244656747),(1416,102815746965567),(1418,195720250826797),(1419,1044962120432017571),(1422,66527702040612),(1423,1531274456680013844),(1424,1144046262788341919),(1425,25637150847),(1427,1612350796187099206),(1428,1531274456680013892),(1429,1531277205727518793),(1430,109958075703367),(1431,544992185599803465),(1432,4464364296557258154004),(1434,1612349146650828835),(1437,3449191),(1438,29924050324257314389065749),(1439,1585329197751697481),(1441,544997683829112905),(1442,3615976216347537866802),(1443,8523817070),(1444,1603340847884443689),(1446,563003285909766176),(1447,69827109462119),(1448,563016481123303480),(1451,633902075796035822704527851678),(1452,68727597834332),(1453,563016481458847800),(1454,1711436584052023349),(1455,230905831194684),(1456,188026622500934),(1457,83568588398613),(1459,3800443657084633423922),(1460,2877899259225504448536),(1462,8265096208206829166646),(1463,13577812554525507960940),(1465,77380440019376194557911200),(1468,1531274456545697812),(1469,1657393389933281360),(1471,4612194975768520573001),(1472,15532572889063620878361),(1473,1603343596327903268),(1474,11363464597822077575204),(1475,1080966177231274111),(1476,15705358435),(1479,1531274456948449353),(1480,1531333830643507285),(1481,17114521774),(1483,13422469189),(1485,1153061708514156719),(1488,139650796044462),(1490,4685968447310783823923),(1492,210015244181535),(1493,544992185599729686),(1494,4612194978517769429065),(1495,1040435979876753577),(1496,107606351922296704683540516),(1500,210015244607591),(1502,1711436585126076507),(1503,9187383865151929393302),(1504,855787295844130979),(1505,13577312606038266601520),(1506,8560262138234816569415),(1507,12080996517),(1509,1153058407294771353),(1511,1884259),(1512,6287735160944980050885271418634268),(1514,1008926177526521949),(1515,14316384837781590286364),(1516,1711499811876741179),(1517,188022595969094),(1518,11363613216609780801565),(1519,11437481256048577101871),(1520,65289410679062857581273236),(1522,1711436584387518493),(1523,1067481766225600674),(1524,15385147538217070002205),(1525,1139539911093215405),(1526,132507057873052),(1527,963886874597425235),(1531,72846340934452039373889689),(1533,1153054011328946352),(1538,9445854489604955480217),(1539,210015244214327),(1540,131957099831405),(1541,195720318378052),(1542,130304208838818),(1544,13135225823437870047300),(1546,1878129702909657138),(1547,231462633357362),(1551,210019204644991),(1553,126458200121538),(1555,1085498367852232860),(1556,8892402629444485013660),(1559,52178243255081260601996605983754985491),(1560,89464975092337560468619289),(1561,37782547861691507384213557),(1562,819747501359702073),(1564,140203504656559),(1565,1044953874698936456),(1566,1486237360290619461),(1567,11437553315291949621286),(1569,136351656124469),(1570,98967321780281),(1571,188022595969046),(1572,98966449619093),(1573,7017939052736485233372188291481618),(1574,126458199302230),(1575,229255087276082),(1576,126458065084500),(1577,1531274456545771597),(1578,1531277205324841037),(1579,8523364145387386757278),(1580,841829151022686818468096434229),(1581,3763473600595984924690),(1584,153387106943006),(1586,1274554981986754578),(1587,567647814387152177130372306195458646310930),(1588,1878054926186668085),(1589,12765556771658043416595),(1591,25302122558),(1592,9187564039926101622980),(1593,12986944727634592063509),(1594,229255355711538),(1595,1071983718196240559),(1596,38386272807148185243189276),(1598,11585118260682169860122),(1600,12544222869319833788441),(1601,210022828916863),(1602,1585320401255964752),(1604,128655411134623),(1605,188022326992915),(1606,968378385838825625),(1607,628943666177915516372429480137),(1609,31132717844412317951049746),(1610,210015244214303),(1612,218259165700130),(1613,6198790602642570936341),(1614,14227824723),(1615,1878117599423455282),(1618,213860716535842),(1619,9445881514501926084833),(1620,11363739317399145783337),(1622,1085496718383702214),(1623,1531273906789957709),(1625,2039932),(1626,1603340845535633449),(1628,136343267483689),(1629,2072660),(1630,6815701749346197538292087801585689),(1631,27918327870),(1632,11363577187812761837597),(1633,188022327517206),(1634,11274723365),(1636,131957099847791),(1637,1603340846676647972),(1638,28254863416),(1639,14094897809208430526543),(1640,4464526443736432287763),(1641,164712784203381060304669810682378391371804),(1645,12544177830024219893785),(1646,114856808138313647308800092),(1647,1040449724778659998),(1648,1040449724912951449),(1649,756674562896650293),(1651,216059739791394),(1653,1071983719337238694),(1654,1085498367583903945),(1657,1148521271623344298),(1660,131407411994782),(1661,1058472919313989790),(1662,59152836550375828698353982977071194140),(1664,12544200348022960726045),(1666,1121527164602867913),(1667,188022327517254),(1668,67707815720608279433494664),(1669,4612122918174146912309),(1670,13577366650333440614441),(1671,188022327386179),(1672,12544222866021097578525),(1673,1711436585461620821),(1674,1711436585461309485),(1675,15497012487297430003756),(1677,1711436584387567645),(1678,1860047126156468294),(1679,13209409048328652120137),(1680,1720444884227596335),(1681,33852911673072115048087580),(1682,29017208394613598349262876),(1683,1878059875398467634),(1685,1720444884227678255),(1690,15101255854),(1691,14315105791298295660616),(1692,9445818463005819003055),(1694,107597534220988089853354004),(1695,117661368910023),(1696,124824616492546812467724306),(1699,13909417057456738754619),(1700,7010587002960048496790),(1704,1148554810351870127),(1706,574473699433001613256558190728),(1708,210023768522982),(1709,138554371817629),(1710,15033704604),(1713,1715925339601297461),(1714,3136257265096450080786),(1719,13135613063733839470612),(1720,26106159122),(1721,544994935116832809),(1723,15385147558010427162674),(1724,1085496718316462281),(1725,4464553468634811793458),(1726,1062978720179380399),(1727,115463853326510728799469615),(1728,68727597793340),(1729,1531271707766530077),(1730,1531271707766693965),(1731,1531274456948449300),(1732,15503843494),(1733,851249057170817080),(1734,66527030820914),(1736,1540278906819895327),(1737,544994384287301682),(1738,68727597662268),(1740,1787965339641208866),(1742,3800421137436423675957),(1743,945890769034245210116815806546),(1744,128650444660839),(1745,16913350765),(1746,14021128846211247677481),(1747,12765646848598930481178),(1748,1751970081485447198),(1750,3136320334183736295454),(1751,127254089670637592743919671),(1752,1058466873409659034),(1755,139654084739197),(1757,67707815594504740886708360),(1758,14020088499304699224117),(1760,1531292598890307604),(1761,1711436583985127484),(1762,76171071248199321952534684),(1764,959373384130732181),(1766,1121528813467279513),(1768,131954214576300),(1769,210015244001311),(1770,8670897547437199876254),(1771,1085497268340744399),(1772,12544348973408069525572),(1773,1153061708312830135),(1774,213307940339721),(1776,195717969240100),(1778,140203236450487),(1779,1711436583984922653),(1781,1540287703517159497),(1782,1085498367583641769),(1784,968378385838825631),(1788,3992318001811002084079546990054010034137038866),(1790,75264155603631956639121576),(1791,1148547113099509926),(1799,1585329197751640141),(1803,4464553468634677575730),(1804,4686017986908497076309),(1805,1085494518890553545),(1808,1878060973500547109),(1811,14020507397294648033377),(1812,23576045938032805247467550),(1818,1711436585126027349),(1819,563012082405703748),(1820,1711436585126027341),(1823,14646948997100780822546),(1824,195721459228708),(1826,66527030706212),(1827,1049443179064270998),(1828,1720444884227645487),(1829,7464758664006353824778966415245360),(1830,855786744746107034),(1834,1540278906819960863),(1835,14094852773211485650975),(1838,116561924382917),(1842,1720571878760570927),(1843,963883583378350243),(1847,954862087989067925),(1848,855785096552456355),(1849,1071986469458370723),(1853,4612194975768654815305),(1854,1711436585125765173),(1856,4612231013362437890104),(1858,968374537346662553),(1859,1148520721666203814),(1861,1585335794821455952),(1864,1148549312122708151),(1865,131405465313438),(1866,140201558532279),(1868,8855274923878597517424),(1869,70125667485961969869537416),(1871,130857655943211),(1874,1071985916682657967),(1881,1080962877890748475),(1884,16107151469),(1885,208923316428892),(1887,1080966173539803194),(1892,4612172461069388365874),(1894,37783101291041913840508978),(1896,2039860),(1902,140203773452513),(1904,8376949636931952490051028109639710),(1906,1053911040402096184),(1908,130857454854335),(1910,1071984270166646959),(1911,70126220762172394527023240),(1914,97318457401512),(1915,12349530271),(1919,101716705083529),(1926,8634112153374935605300),(1929,963877533245440151),(1930,7896107292886314451095),(1931,9408915964910835785879),(1933,119860459299015),(1939,77380661222659848177696918),(1941,968378385771602073),(1942,103915929772194),(1951,14832672962),(1954,132507192090782),(1959,139101912670395),(1961,4464594007628192350258),(1965,136901614297225),(1967,1040432681274646678),(1969,72846562344937562890952873),(1970,7600900832114974679198),(1971,140203773452446),(1972,1148519072331587750),(1974,8781695141206379913374),(1975,1878069771338784859),(1978,72544109294885952004866184),(1979,1040435979809628329),(1981,77380144857964063808143528),(1982,132507192058014),(1984,1071983719337189542),(1985,113262516986039),(1996,8781690619464139595927),(1997,614076899398386931573699428514),(2001,563016481458896932),(2003,1144019320927740062),(2004,102815747006615),(2007,29017651170518961557438492),(2009,788223404620939427),(2010,1711491017931202668),(2018,100066833408057),(2026,1058450378587398298),(2028,1540287703248707657),(2033,963886880972759098),(2037,9298240000219713241181),(2047,139651869827258),(2048,8523323606392395554974),(2051,986394983572717723),(2054,927842140230459543),(2055,129758144225455),(2062,206720401080441),(2063,206724830511256),(2064,138554573144173),(2067,1711499815500619836),(2068,102266662002749),(2082,873787398487720084),(2089,113262516879511),(2096,138554573111423),(2105,1040435979876753583),(2112,210022426263679),(2113,128658296529017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x243a2fcc25d20a5 0x190618d83210622 0x23ec06a85230bf5 0x243c17f831911fe) (w 0x1dbc3ea827f04fa 0x190437b88891106 0x3b4465983412042 0x1438486c70d8a)) (q (w 0x95c33e871b0ac6 0x16cc343868b1712 0xbfe49c820f841e 0x2e4a2e2c7230b89) (w 0x35721afc71d06be 0x311a088c0cf0222 0x3bd435a467d98e6 0x1964520468b8832))) (q (q (w 0x1e3636381fa8e4f 0x123c2fb85211679 0x1af40bc85b10d5a 0x1b544398a370b42) (w 0xbc23c9c9270992 0xa6c52485e10592 0x3594654831d1182 0x1afc032805f114a)) (q (w 0x16a42cd892f0b42 0x178453d429b924a 0xa7c4d48c4505e3 0x16ec66589250536) (w 0xa3c2cd892f0d7e 0x35c402f848e8537 0x16a414d827b0b5a 0x29ac51b87b90f26)))) (q (q (q (w 0x249c26486d510e6 0x24c42cd892f0cfe 0x24cc002892b0b3a 0x202c62c84cc84f7) (w 0x342c444881308da 0x24dc19086f91aee 0x24b422c851b0e3e 0x24cc13d8935041e)) (q (w 0x1afc35e82fb0992 0x24c42cd892f124e 0x9ee002892b0b3a 0xa6e0358001185d) (w 0xada18ec4991b19 0x178456844599892 0x1bb4336860a891f 0x30e0618bd48b53))) (q (q (w 0x59c0618055155d 0x15e425840c397aa 0x2234405882b0a1e 0x302a0b3c6f11112) (w 0x117c30845ad8726 0x1774326892e88bf 0x24ba376c9331262 0x249a38fc9331b42)) (q (w 0x16740d687938d9e 0x24b4810892b124a 0x2c3446e41ad8dda 0x1bb64608367126e) (w 0x24cc0d687a9925a 0x6b6498871f0bbe 0x6b60d6820f14e1 0x76a044c089188d))))) (q (q (q (q (w 0x6b636281ad1992 0x1ea23dec0a109b5 0x24c44998005041e 0x332449c82ef05da) (w 0x32044ae42ed8d8a 0x25e44c288f1116e 0x27b451e888b0dea 0x2523d4c279106e)) (q (w 0x1ea449889330dda 0x83c36386c92042 0xbb43628a71000a 0x202c44488b8812b) (w 0x15e62bc869e8ddb 0x2a430686ed124e 0x192c81087a9012a 0x9e417689310e3e))) (q (q (w 0x83c36280050d8e 0x135a04ac6c914e2 0x34140d685cd0d4a 0x249a054c71f0c96) (w 0x12fc03d865106de 0x9e481087a90dda 0x1ec08880d080f7 0xfa462b81a9003a)) (q (w 0x1410785771726 0xf2468285cf0d8e 0x1b14364864b0b9a 0x6b4054871f1da2) (w 0x1ee6648939012a 0x24da04acee90e39 0x9e449889250c2e 0x254c4dc89b28153)))) (q (q (q (w 0x9e4054898512fe 0xd0453880051266 0x1b1403d86c71992 0x44624c89288153) (w 0xa1c40a8c5b0999 0x91c27f88890512 0x2dfc4a74247977a 0xdaa144c93d12da)) (q (w 0xe7c68342ed83d2 0x2b143718ef686d7 0x91a1b7c0951dda 0x24c41e985bd0932) (w 0x2a438f892b11ee 0x91e66481db1966 0x91c325836f1271 0x6b4664871f0152))) (q (q (w 0x2a66598c09125a 0x17602e82e7175d 0xbfc054807b1251 0x1b1c1d2407b9992) (w 0xfcc202837d004e 0x1cb42f184f50032 0x189428940278912 0x11144a040a9822a)) (q (w 0x192c05442478052 0xcc3eb8f7b1272 0x3752054c2390afe 0xe45ab8fd504da) (w 0x2a41de8565208a 0x43c4a081891ab6 0x3c6c1f78555004a 0x3014362820f03ba)))))) (q (q (q (q (q (w 0x30406286c705d2 0x16641238c7108c6 0x1bbc01389b7018e 0x178c396848909ea) (w 0x946ad8940818b 0xe4336855f0aaa 0x91c06282cd1ef6 0x26dc063859908c6)) (q (w 0x1bbc24486c518e2 0x9c27a85e30e5a 0x119c7bd40c58d8e 0x30426d80a9006e) (w 0xdf40ee83f307de 0x1b141078f3f01ea 0x9c1748c050912 0x13d42f1872d0dde))) (q (q (w 0xfca054c0c50d8e 0x2a45b980c71cba 0x13d42f1872d0dde 0x9e06286c7004e) (w 0x9c01484431281 0x178c3968489018a 0x2a67c18310804f 0xcf409b82590b9d)) (q (w 0xc8442040c18622 0x1a2c30540c5921e 0xfec52f8888818f 0x160c5e28d0681eb) (w 0x1cfa087cb29070a 0x62671b84b5007e 0x624213838d081d 0x196409489b50ff2)))) (q (q (q (w 0x202c385870f08e6 0x1bd44418a311112 0x268a0c4c5090c46 0x171a123c62d15ae) (w 0xf2c75d426d902a 0x41cc80682c085ff 0x38c20f9044867b 0x1d4a071c11b022e)) (q (w 0x1a7208bc5a10516 0x160a08dc6d510ba 0x14a4527436f88da 0xe966e68bd8873f) (w 0x1e821dec7c30ee1 0x285c147884b1936 0xf2e190827f053a 0x1f0c37884a716b9))) (q (q (w 0x24a466d88a487e7 0x13d427284f9124a 0x23041d288a4884f 0xb2414e884b00ca) (w 0x175c39684270dde 0x3c449387711266 0x1bc413f828f05f6 0x1ee43e18a370642)) (q (w 0x37a078c3f303ba 0x1dc4499429d805a 0x1b1c07843a58f86 0x7a61ec81e887e7) (w 0x1f0c1908a2b1259 0x25c41b386f8884f 0x1f0c19086f1084e 0x55c63e4427800a))))) (q (q (q (q (w 0x6d2222c5051932 0x120424482511cce 0x1ac435985cf0b9a 0x24ac24c822e84a3) (w 0x3052117c427000a 0x137a236c66f0cea 0x184c1a283dd201e 0x11b440285b30e3a)) (q (w 0x1ca43e18e7d045e 0xe9413f87d1084e 0x84e10983dc845f 0x1f4413f84451c41) (w 0x1f0c19086f91cfa 0x2a7414e815c874b 0x201406f812907ba 0x1f4413f84a900be))) (q (q (w 0x27ec19086f91cfa 0xa6c0f885230f86 0x1d8c3c587790f5e 0x9fc2258a6d0e8a) (w 0x41473e84350fa2 0xa843e183210df2 0x2b242fa87b90642 0x57613f87c31cfa)) (q (w 0x57402c8d7117ad 0x41473e8435100a 0xc8415087c30df2 0x1d1202cc7b904fe) (w 0x39f421a87790896 0x5763e183210df2 0x57403582d91269 0xfcc02c84a90086)))) (q (q (q (w 0x1f0c37c8105170a 0x1ee413f83210542 0x16605090448087 0x32406684f70039) (w 0x14a41d2875e80d7 0x87c19086f9086a 0x33602187c31cfa 0x1ebc24e849b0e85)) (q (w 0x2bec2d781f1100a 0x57610f87d10f86 0x37c01681290425 0x9fc57d81f10096) (w 0x1ebc3a2878b0fa2 0xc8437c84350ec6 0x10c3e18e7d043e 0x12e62b85ce805b))) (q (q (w 0x24d206fc5050059 0x55c06f41f187e6 0x10c3e883dd153a 0x37e3e183210df2) (w 0x33401680010305 0x1e2c40280df069e 0x1f4413f87450b5e 0x1be421a8043043e)) (q (w 0x63e18e7d0642 0x2294646815d1251 0xb64621834502ae 0x2f741838c7d0592) (w 0x1ee413f800101fe 0x1be473e80430fa2 0x7c43e1832107e6 0x131a000c22f1272))))))) (q (q (q (q (q (q (w 0x2f6c4b6402d870a 0x3484133404392f2 0x74c1258274819b 0x18cc06fc60b0d66) (w 0x2b245a840ff8cda 0x60e0008a4482bb 0x252006c00d0055 0x1d6400a41d38cea)) (q (w 0x84e29a8c5283e3 0xbb2007c017001d 0x24ca125c5cd08c6 0x1f24768429b87f6) (w 0x62c2e683a91252 0x19fc02a85cf1726 0x39214ec8a50bbe 0x141c2038bbd0c26))) (q (q (w 0x23da176c7c30fc6 0xa7633f85c3053a 0x190a183c7250129 0xcec0078131178e) (w 0x1fc27743a5802e 0x205c40a87f51052 0x19fc2e683a9099a 0x1c241a0800504f2)) (q (w 0xd0400282790512 0x25437083a50e12 0x2e4c10780050d92 0x24cc363824b00aa) (w 0x177c33f82ef060e 0xc341b5407f853a 0xc3613c896d12ba 0xa24444827b0edd)))) (q (q (q (w 0x83c13c830d1d76 0x243c3848341000a 0x3034305427b941e 0x9ec0078289978e) (w 0x24cc03f8ed10d92 0xa7436382ef060e 0xea40d28b930496 0x19fc2e185cd0b9e)) (q (w 0x1542ef8005041e 0x108c11286ae801f 0x309c5f6833f0c16 0x5240a585110e66) (w 0x6940498bbf019e 0x1b24362800f0b9e 0xcec0988bcb0d8e 0xbbc27d85df00aa))) (q (q (w 0x172c0f1407f802e 0xefc1e0807f0cda 0x1fe17785df002e 0x13b437785650e65) (w 0x129c54941e38d8a 0x24da021c043044b 0x10c0fd890f07e6 0x225c44a88150f86)) (q (w 0x24cc01c81e30e16 0x24e4325866d0d02 0xea436286c71da2 0x78e0f18cde8087) (w 0x24da125c225126d 0x92c0fd890f0ee2 0x9ee36286c71da2 0x39ec3b3853708dd))))) (q (q (q (q (w 0x135414ec38f0726 0x23f425b88fb11f2 0x12445d4829c860f 0xc1c4948927124a) (w 0x1c2c32d8659126e 0x20cc40588151462 0x78c13d88891106 0x1b1c76889391266)) (q (w 0xdaa0f1c3a90d8a 0x249449683930a5a 0x1b1c49b8929124e 0x10dc78d429d8d8a) (w 0x34403681cf184e 0x26c09c8133208a 0x1a9466f84ed0ade 0x6940f18dcd053a))) (q (q (w 0xbbc03f80430b9e 0x9bc00780550bbe 0x283c06240438752 0x4e482280570a22) (w 0x1b2476886c51dd2 0x1b1c13c89370d8e 0x159433686c902c2 0x6942b786c5013e)) (q (w 0xe413785df0f4a 0x15c420406d80aa 0x24dc81490450186 0x5840fd80ed141e) (w 0x19424b407f813e 0x22340b3882b0a1e 0x26e13c89371526 0x30c54482770731)))) (q (q (q (w 0x24dc81481a502fa 0x26c0fd807f141e 0x6c0b08ed100aa 0x1b1c49985df02a6) (w 0x159413786c50d92 0xf1c1e4803900da 0x89202ac04300aa 0x22543e183f303aa)) (q (w 0x1b649989370e16 0xfcc3e28c3f11ed 0x222203fc90f126e 0x1fc3c6824b04da) (w 0x1b432585cf0316 0x1b60b089391266 0x23ec47f80650ead 0x278a04dc8fd1142))) (q (q (w 0x24a4493892b094e 0x1e3449b809b114a 0x1b43d2818b00fe 0xea4021816100aa) (w 0x1b2476889390bbe 0x1b1400786c704de 0x22543e1827a8087 0x32b449989390e16)) (q (w 0x10c2e6864b001e 0x9e42bc40438bbe 0x38420a802a80ab 0x1b610381ff01d6) (w 0x192203fc59b0175 0x26e7ff836d04ba 0x1c3c23982b11a81 0x330c0468a3108ca)))))) (q (q (q (q (q (w 0x93c528409f9022 0x366205dc5d9158e 0x25ec5c940c3850e 0x1c748078b92818b) (w 0x3ae0328d3c81c3 0x17841e184eb0e21 0x54e7be8f6c81db 0x28c43ea8b0f0311)) (q (w 0x188c2c786f51106 0x2d6a0b0c5230926 0x59e4af899f0a46 0x9d20bec66f0859) (w 0x9a0c4c6b71a72 0x10e409b41a59b9a 0x73e15984d0826f 0x756310861f0eb5))) (q (q (w 0xd0a0f1c27d068d 0xd5c1898ae901c6 0x14e2071c0ef0066 0xcc43ba4225820e) (w 0x9763b38d368497 0x29e2136c7f91369 0xdb213bc35d15ea 0x9b4207427b9642)) (q (w 0x9ee342827a84db 0x28842ec867707d1 0x24c065429d99da 0x20440e740938296) (w 0x97a0e7c6c1142a 0x1822158c0370066 0x226a159c71d0bca 0x3544093813d0272)))) (q (q (q (w 0x19644da412786ba 0x3ae16a80ea860f 0x342119c5e70465 0x30ec130825f0266) (w 0x79411581e685ab 0x4b409a80d083cb 0xf0423f8402825b 0x8dc1fd84b8826b)) (q (w 0x2aa115c96d12d2 0x5c5f080cf0292 0x33e16b8b308157 0x5261e1856f06d1) (w 0x66c41e82af14fd 0x8de31189808337 0x280a157c10d0dfd 0x266c4c685a30c9a))) (q (q (w 0x2dba186c9a1132a 0xcee46e83bd10b6 0x74a19fc72514a1 0x5b20e9c7250bae) (w 0xefc210816d84a6 0x19fc2e785cd0782 0xe5c2dc4347800a 0xe3e53789bc86d3)) (q (w 0x35c21ccc26f03b9 0xf3c59443a59916 0x204c40a8a37112e 0x9f42498c74877b) (w 0x3e00783468783 0x222453082950df5 0x2034405875313da 0xd1e2cd8623100e))))) (q (q (q (q (w 0xf1e496852d0ad9 0x225453e43cf851e 0x3b44252890f01e2 0x229429d88f687d3) (w 0x6ea1f9c4930a5a 0xfcc17780170512 0xa3c2f4892f0b36 0x24e4840870b0c96)) (q (w 0x24ac76890810fe6 0x24e425283e903f6 0x23da144c3e7125a 0xa2444b892f0d1e) (w 0x24ac2498ed107ce 0xa2625283e903f6 0x3cb46068bc7026d 0x10fc18a41378376))) (q (q (w 0x81c74d889507a2 0x129409b800b0fe6 0xbbc00b83f50926 0x17a429683cf09f6) (w 0x7ec4958ed1051e 0x24b449c84a507d2 0x2ac1a141378512 0x367c1ab8ae90a22)) (q (w 0x28c43ea812d0262 0xaf409a88830072 0x2f2c0218733042a 0xf3c27d82ef002e) (w 0x24ac2498289026e 0x3b4414783e903f6 0x1bc4252852d0bd2 0x316a055c92d1272)))) (q (q (q (w 0x2224096c05f150e 0xaf427f88dd0a06 0x341c1d48cad1592 0x12440fd892b077a) (w 0x14b4364892903c2 0x4c62de8939094a 0x23743a4812d0a05 0xfec311888909fe)) (q (w 0x24a4499892b0472 0x4c417f86c903f6 0x24b449c84a50a5a 0xf9c2ee85bd07a6) (w 0x24ac0b08932825b 0x24e425281dd0263 0x5dc4028190826f 0x23dc460827d0596))) (q (q (w 0x1dba0b0c59b064e 0x5846e188890bde 0x24bc2cd849311ba 0x12940ee892b0d92) (w 0x4b409b86951272 0x202c5c840ab8156 0x40a2096c52d112e 0x129437c81fb0d92)) (q (w 0x4dc096892a826f 0x4b629688950f86 0x1be4090822108d5 0x222428485850dea) (w 0x28dc40587d5104e 0x124c4928b8f100e 0x4b609689390a5a 0x1b243a3804301b1)))))))) (q (q (q (q (q (q (q (w 0x24ac0fd890f03ba 0x24b425280ab025a 0x4b603d830e8157 0x37209bcb8f11f1) (w 0x225207dc03f01f6 0x24ca0c8c52d0e6a 0x196455141e19a26 0x1c3c38584730252)) (q (w 0x24ac49984930a12 0xab429682fb03f6 0x1f5449c84a50322 0x24b405581e11106) (w 0x19645b48b4c840f 0xe64495870b0a3e 0x64469580d9192a 0x1f5449c84a50d92))) (q (q (w 0x81c48783211106 0x22244058ae71266 0x14b476880ab03c2 0xe644954191925a) (w 0x64411cc49301b2 0x12943648207121e 0x129411c41918156 0x166c77042078d92)) (q (w 0xe645c4892b0bea 0x36464a875304de 0x3b4413f86c91272 0x36f444a8883040e) (w 0x24b429684a501e2 0x3b440c886950156 0x4a42298aa2840f 0x8e623985070a12)))) (q (q (q (w 0x2a3428481291545 0x28c43ea870f08e6 0xa261de810e84df 0x249449484fb0bc6) (w 0x20942978b8f0af6 0xab4497826f100e 0x7ec49584931da2 0xbfe49c84a5121e)) (q (w 0x1f5438782390e15 0x13ec14442399462 0x2e3c2bd89251252 0x8e440388250a5e) (w 0x24ac24982ff0bae 0x3b44103890f03f6 0x24b449c84a50a5a 0x2ae0c880ab055a))) (q (q (w 0x12f2093c725024d 0x27464682c30aea 0x3c9a0c8c0ab05d2 0x15d42bb8e950ea2) (w 0x7043768054840f 0x15d45c984d91aa2 0x1b9c7ad85eb1592 0x14b425286f10dc6)) (q (w 0x81c7688005125a 0x202c02a42398156 0x1b7c6e181c11112 0x3a4c00c864110b2) (w 0x354415f81a704a6 0x15d45c984d91d2a 0x1449584a50de2 0x2ac10380a31da2))))) (q (q (q (q (w 0x2b2437640198472 0x1b8427485eb0d3e 0x12943788ed10032 0x24ac249892d0a5a) (w 0x660c880ab000a 0x14b44998bad1249 0x3d20c8c92d00ab 0x24bc46e88c102ee)) (q (w 0x14495892d1266 0x3d449742078156 0x1d3c5c842399266 0x14495892d0a5a) (w 0x19e2144c0ab2052 0x178c37782c905d2 0x1425286f10512 0x2ac09387250d92))) (q (q (w 0xbfe77b85fc8513 0x2e240f5827b08bd 0xd8c4878c330f2a 0x14b41a2835d1d2a) (w 0x144958493125a 0x9ee0558ed10512 0x1b2414482e7040d 0x2ac13d82fe861f)) (q (w 0x65213dc30f0032 0x31344b281210ec2 0x14241b7842b06ea 0x12ac6888c470a0e) (w 0x2cec3ea882b095e 0x2234419880b102a 0x370c5a688891106 0x3b220cac4930a5a)))) (q (q (q (w 0x8e4311859b052a 0x2040ca4239925e 0x3a7c5c441958582 0x1c5c4878c3307ba) (w 0x101c0ca834506ba 0x220c3e787d50a0e 0xc3c13d82391b86 0x24b42968ed11266)) (q (w 0x64002892b0926 0x24ba0cac2890156 0x243c37c830116ce 0x14241fd8933024e) (w 0x201c40587d51112 0x124c496852d171e 0x249405580051256 0xbfa0cac19509f6))) (q (q (w 0x2d7a11cc0ab0032 0x3b44814827f182e 0x8e41ae890f0d92 0x24ac249892d0a5a) (w 0x19e211cc0ab000a 0x143788207024e 0xb240558195094a 0x49e11c82e705c6)) (q (w 0x2ac39281e11259 0x188c11d41e1824e 0x2e04661877d115e 0x24cc1b7803f0242) (w 0x12c428485851252 0x202c40a87d51056 0x22244458883111a 0x654093872503c2)))))) (q (q (q (q (q (w 0x124c496852d0032 0xab405580051256 0x177402e8dfc8033 0x2e0468388a70752) (w 0x202c2578385102a 0x11d4002892b0926 0x161405588890032 0x20ac494858308d2)) (q (w 0x176496852d111a 0x2ac02e81d31265 0x184c1b2405d8032 0xa6c49541218dea) (w 0x6402e8121000a 0x3794496852d0156 0xbfa02ec0190156 0x7f417487150e36))) (q (q (w 0x6402e871d0243 0xf6419e41278156 0xba400c81270dbe 0xcec499412780ba) (w 0x1b2404a85d7035a 0x1aa41748ac90712 0x49c1ae8719121e 0x2ac00c805d0242)) (q (w 0x20ac08789288033 0x2224446880b102a 0xf9c0078ac91c4e 0x14b425285dd09f6) (w 0x640558005125a 0x7a42eb8054801f 0x64202ac00f125a 0xcfc499405d8d2a)))) (q (q (q (w 0x3c02a80ab00ba 0xf9c0e98190801f 0x641e340558156 0x154364856c80bb) (w 0x64496852d001e 0x174c6888df8801f 0x1f0440383951b22 0x1e8c409883d13da)) (q (w 0x1b0c3a98b45076a 0x36740bb88050eda 0xb2c13e839d0b36 0x24945e588c111ee) (w 0x1c94002892b0926 0x21d44974055925e 0x24b42968ed100aa 0x24cc00c800f0156))) (q (q (w 0x358a02ac92900ba 0x23f4471822b189a 0x341c255837a80bb 0x30cc63280fa812b) (w 0x343c04a81230ede 0x141c2848b3f0b0a 0x12c46ec84ab188e 0x202c40a87d51056)) (q (w 0xfec4448883111a 0x1daa07dc4930a5a 0x8ec0e784511b22 0x220c27f88151b5e) (w 0x188c76688891116 0x236447489d107f6 0x15434a805d01f6 0x124c496852d0de2))))) (q (q (q (q (w 0x6405580051256 0x19bc0704055801e 0x1bec39286131592 0x2224080890f0642) (w 0x124c496852d0ede 0x17605580051256 0x184437d8407111d 0x1c7412a90290c26)) (q (w 0x19bc5c9835f01c2 0x1c94002892b1712 0x4060808a0e81f7 0x172087cb9b1725) (w 0x24b429680fb0202 0x2ac002892b0926 0x3b4402a800f0032 0x3d40f18ec880bb))) (q (q (w 0x14b4499859b0c46 0x144958493125a 0x17ea07dc0190156 0x9f409b41018faa) (w 0x486249880b0ede 0xfec483855d128d 0x14b42cd81211112 0x3ae476441218926)) (q (w 0x24ac249892d0a5a 0x4ba093c0ab000a 0x5c07b81bb1cde 0x5a44ef89c905de) (w 0x241c07a83471c6e 0x13a4093827d0506 0x166c07d81210bd2 0x174249852d094a)))) (q (q (q (w 0x6400780551da2 0x24b405580051256 0x3e364800f125e 0x24bc007820f1581) (w 0x3c27a83e31266 0x1cb41d380268033 0x1e3c0a380b280ab 0x27244eb81f10106)) (q (w 0x12d450e8085072a 0x201c3db87810f8a 0x1d4c40283270652 0x9f42cd80650ee6) (w 0x6f449788f7114a 0xf4c49c8581004e 0x129436485230926 0x1bbc1648ed1034a))) (q (q (w 0x83c02a84f50bc6 0x156007872d07ce 0x12940fd892b0032 0x2fec77f8c3a8033) (w 0x23341f78b7280bb 0x83c2bf87d70266 0x1bbc02e86c903f6 0x13d40d2872d0bc6)) (q (w 0xc4c552823480bb 0x192c20380d50c12 0x4b42838509068a 0x28c43ea870f0e16) (w 0x124c3788a931106 0x12940fd892b0a46 0x20e007820f1272 0x6402e81fb0261))))))) (q (q (q (q (q (q (w 0x83c49c86f1094a 0x1ec3854019801e 0x24e202ec9390086 0x320a03dc90f063e) (w 0x3c403d889500ba 0x83c00c8939121e 0x1b2446e84a5001e 0x156402a892a80bb)) (q (w 0x1ca02ac00f00ba 0x171a039c1dd0086 0x204c01382e700aa 0x178c3778ed101e2) (w 0x243c02e81a50e5a 0x3c27a84a50032 0x24ac24986370033 0x1eec35183ca804f))) (q (q (w 0x3b4425281fb121e 0x1cb42eb85a880ab 0x39f474c86131592 0x3c10789390ee2) (w 0x7ec48781dd1da2 0x154444405d894a 0x16844e7405580ba 0x3784150862f0c5a)) (q (w 0x10bc0bb8cb51426 0x1eec02a88a7113a 0xc8402e88891066 0x12940fd890f04fe) (w 0x3b440138ed10032 0x1565b18ed0804f 0x166c3a6829516cd 0x1be45cb8925125e)))) (q (q (q (w 0x148c2498ed10032 0x10c25280731256 0x2de4492405d9592 0x6402e88891016) (w 0x1294039892b0a46 0x1cc49580550a06 0x13a013c4a5004e 0x222441980190086)) (q (w 0x373449986231c6a 0x1294039892b004e 0x33434e4043801e 0xe2c4e787b308e2) (w 0x17c543859f02f2 0x12d42b88ccb00ce 0x28c402185730726 0x220c419880b10be))) (q (q (w 0x188c71a88891116 0x24ac49984930a46 0x24e40de80731b9a 0x6437884a5041e) (w 0x10e00780271da2 0x83c49c8083170d 0x13e4998043001e 0x32c02b8511054d)) (q (w 0xb3430d85950c26 0xe42e782c9012e 0x3df437784f1105e 0x129437885d71562) (w 0x10c00e84f91da2 0x1594027872d0032 0x117202ac00f004e 0x166c1c981610ae2))))) (q (q (q (q (w 0x148c249892f124a 0x24e42b0879700bb 0x640218ed1041e 0x9c2b2804f0d2a) (w 0x1540ee892b001e 0x2640684055894a 0xbf4444405f8296 0x19e56482bd124a)) (q (w 0x1ada039c05f0afd 0x166203dc60b1dea 0x2fb40a680d30232 0x3d1401b848100f6) (w 0xba402f806700e6 0x774495852300ba 0x13e4768820f1272 0x13c02a872d0d2a))) (q (q (w 0x640138043003a 0xbd202ec4a5001e 0x173c2e681b50016 0x38d41d1890e8017) (w 0x2b2444a87c301e2 0x24e4325866d0e16 0x13c02e84a51da2 0x21da033c00f041e)) (q (w 0xc1448787cb056a 0x1eec3e382350622 0x1bdc30888891ab6 0x94c17a86410702) (w 0x2c309818b04b2 0x19c12885cf0b9a 0x175c37782c905d2 0x13c396805500ba)))) (q (q (q (w 0x3b4401384f90086 0x64378800f041e 0x3e01483088017 0x2a00cc2051621) (w 0xd540d7400b8d92 0x2e0058926804f 0x20ac4388a310c1d 0x1484283402990f6)) (q (w 0xc43da40438812 0x13e3438b928063 0x176458b84fd0f79 0xb1a02ac4e30786) (w 0x38a202ecc891c9a 0x19e2cd8a7f029e 0x20ac0148ccf1545 0x195c4ec407390f6))) (q (q (w 0x20e36c887114b6 0x172042c08f01b5 0x19ec2e082610272 0x3b74029405d86ba) (w 0x14e391859706c2 0xad2047c2af0621 0x1cda04bc155050e 0x2a3432740ab8b66)) (q (w 0x32e2968d948167 0x346695876702dd 0x32069c001197d 0x1b401c84110836) (w 0x35fa006c20503fe 0xabc18c406d84fa 0x1ad206dc0a901ab 0x9c430986b30b26)))))) (q (q (q (q (q (w 0x1d9c6ee83da81e3 0x3ee12e811a81eb 0x3e8a08cc12b1985 0x5dc3ad820d1ae2) (w 0x21cc3dc87c30896 0x43400341218db2 0x1f0c2d5864e800f 0x28c468d8c95151a)) (q (w 0x21e443887c313e6 0x8145c9412790e6 0xf240c3412d99e6 0x14cc10e8112825f) (w 0x1cf2089cb510caa 0x1e440a2403d807a 0xbe017870a8263 0xe5a099c2830e81))) (q (q (w 0x16c455c41378856 0x30f430041458d7a 0x51e3d587f703de 0x24b2005c00b126d) (w 0x1b14005414d8a36 0x5565de892c8017 0x3560b280d51781 0x2a0b0cc471251)) (q (w 0x3a2c496400b8d8e 0x61e046873e82df 0x24b20a6c14d124d 0x30c3af41918a3a) (w 0x6564f488c08187 0x35920d2c00b203d 0x18e25784b100c6 0x6b610283590389)))) (q (q (q (w 0x2ae00580ab0e39 0x36305800d0c11 0x1e18880070631 0x1a244c7886102d5) (w 0xb040c58e930592 0x192c4d0835d058e 0x20440b0416b8016 0x1449586d910e2)) (q (w 0x6be7d4800682c3 0x2ba410580250dfd 0x6d60058934804b 0x37120ddc45b0d69) (w 0x97a0e2cd5b17ce 0x32245c9805d0376 0x7140e68e470eca 0xb0416f82c70346))) (q (q (w 0x9404741bb86ba 0x35cc475402595d2 0x21cc3b485ff119e 0x36a047cb890dae) (w 0x146ed8f2704ae 0x716019803706ba 0x131a0e6c2c903d9 0xf346dd855307ca)) (q (w 0x1417b84e10ac6 0x16d451681b4839f 0x164481084c7070a 0x73c15887650b1a) (w 0x23343688009048a 0xc64152810d05f2 0x68403e82530622 0x1401b8033038a))))) (q (q (q (q (w 0xd7416082c9058e 0x8fa004c00b1712 0x2c59d8a670dae 0x7ac2ff898880fb) (w 0xc6c49a8cf30692 0x1f44238889204e 0x4e4055864b02d6 0x2ba40db81bb2042)) (q (w 0xb0416482c70316 0x2c0048b8906ba 0xc6409c80068013 0xb1c002800902ca) (w 0x1704055400786ba 0x2664485b31726 0x2203ec00b0e6d 0xd7416381b30c8a))) (q (q (w 0x2b240aa4007800e 0x21cc3e189370013 0x6d400387650db2 0x1449582c10592) (w 0x3546c4400786ba 0x3794158825f004a 0x1d941ae8005027a 0x22241648ccc821b)) (q (w 0x36c12980091d0e 0xd74002892b006e 0x2d2209cc00b0eca 0x263446988ef1066) (w 0x29c0b0888905ca 0x24ac09e8b930012 0x2b2408687650102 0x9406a8e870592)))) (q (q (q (w 0xd7400389370272 0x9da053c00b000a 0x3a1c17082a51726 0x14086c02501aa) (w 0x73449a413986ba 0xdc06d82531d0e 0x29c36782790272 0x1c1ae80050eca)) (q (w 0x158c39b40a78016 0x4e600581c5014e 0x9dc2da80b90059 0x29ac3e186f70636) (w 0x2e2449a86d710e6 0x3a1c16480a72042 0xac42c8858d04a6 0xd7401b80db0272))) (q (q (w 0x1b440e28005000e 0x2e422c402d8016 0x4f62f084188173 0xb418686a1131d) (w 0xc6c46683a1027a 0x4084789827705f2 0x3a1c0f58033014e 0x94c05c84c7070a)) (q (w 0x4e415885910b1a 0x1c1ae803701b6 0x2c36881c5000a 0x6d40168500827b) (w 0xb941be8c771132 0x2e4263813d08f6 0x80405390210da2 0x16442c682531d0e))))))))) (q (q (q (q (q (q (q (q (w 0x36c12b81390562 0x14003835d006e 0x9da016c00b038a 0x4e401682e1054a) (w 0xdc06d82531d0e 0xb6003835d000a 0x141ae8007021a 0x23c04c8f668173)) (q (w 0x2c32582c905f2 0x3c5c6c58276811f 0x36e74382e50592 0x23c06d84670d19) (w 0x3a1c05390210156 0x940d781eb01aa 0x141ae8007005a 0x17fa047c1b50172))) (q (q (w 0x21cc05587690c96 0x26844cb883f0dae 0x3a1c0f582c9011e 0xb401280d5035e) (w 0xd7400280a72042 0x5f2003c00b000e 0xb4c49a40258e52 0x20140cd402d8016)) (q (w 0x166c24c8d7b0762 0x24a4142808f924a 0x24ac0da88f7121e 0x3552053c563000a) (w 0x2ae2f3801709ee 0x65205cc5e70451 0x69427b80b91f8a 0x166c40287c510e6)))) (q (q (q (w 0x12242de88f7050a 0x158c002892b0932 0xd142b389f9014e 0x243c2b18929004a) (w 0x2c49a856713f2 0x1bac1c08420814f 0x16cc53982551bfe 0xc2c4978005027e)) (q (w 0x1d9405380250cde 0x94394871c804b 0xc7449440258cde 0x36543679028814f) (w 0x144968367126e 0xc8c0fa40d5804a 0x12c41098d77071a 0x28dc08b88350196))) (q (q (w 0x21cc4388545124e 0x243c1b386d501aa 0x94002892d126e 0x356012892c8197) (w 0x1e4a06dc62d008d 0x21cc0818a371b82 0x18bc6ca86d50656 0x24dc1b388dd0c5a)) (q (w 0x2b54002892b05f6 0x32c002893706ce 0xbb4439410381aa 0xd9c49b892b0daa) (w 0x142a086c00501aa 0x39409280dd080e 0x161447b8c430f0a 0x20ac0968d170c26))))) (q (q (q (q (w 0xc9c3f18f6f138a 0x21ec533831b0652 0x1b546ca887310e2 0x12844948d79124a) (w 0x24ac08686c10932 0xd9c49b80cb05f6 0x2c081800501aa 0x11545ef866881bb)) (q (w 0x32640cb8b3514fe 0x20144f989c510a6 0x21e4438875b0ebe 0xca4193862d10e6) (w 0x9f45278b510dae 0x24ac38488f71886 0x396005859b000a 0xc6c0d68c45149d))) (q (q (w 0x436337812d1726 0x365414a80db03b1 0x43449480a70daa 0x374497859b01ca) (w 0x24dc1b38103051e 0x17d434a80cb01aa 0xaca053c0051256 0x1c84012866f01c2)) (q (w 0x29c49a40258c66 0x1732012c00b004a 0x5fc7d94027804e 0x32e00585f2814f) (w 0x268206ac00b12b5 0x2c39840db8016 0x38600582f881bb 0x3e6a072c00b1971)))) (q (q (q (w 0x2c00f41038016 0x4360058862803f 0x297203ac00b00e9 0xb94161400b8016) (w 0x34d40d3809d813a 0x7946e88bae824b 0xb0209cc1ab091e 0x18cc6eb803906b6)) (q (w 0x2fdc2318038827b 0x179c0b9801700be 0xea45b08d0882c3 0x179c05c8403006a) (w 0x11e416a4165802e 0x5862f3801702c2 0x124331866518c1 0xec443888111a3a))) (q (q (w 0x4f449840498daa 0x31a4518890f1772 0x386443988711256 0x249c248859b0daa) (w 0x124492816109e6 0x311415682c91272 0x264496811f0066 0x12600582d9114a)) (q (w 0xb240248e950581 0xb644528099006a 0x3d7c49740498016 0xb6445280990092) (w 0x126622800b0592 0x2e4c09ecc6f0da9 0x586622800b034e 0x178409c8a250721)))))) (q (q (q (q (q (w 0xea427981c082d7 0x204466184d3124e 0xdc6a488710102 0x24a47ba8dd10daa) (w 0x5c0f281e708f2 0x594279892682fb 0x11fc4e189291986 0x20404c803902cb)) (q (w 0x5f40b984790b7a 0xb240058c450586 0x5ce46e82d9114a 0xd141ad80d3121d) (w 0x1be43ae850881a7 0x38c49583670932 0x1f0c3f18001121e 0x21cc000843b126e))) (q (q (w 0x24b402489370daa 0xb6445284791252 0x2c0b981a311ba 0x3a546ac40e3988a) (w 0x2d3c499417d8016 0x28c40be82c0832b 0xb2407186d510e2 0x2c0d380390b7a)) (q (w 0x24c2071c173188a 0x54408485a31b62 0xa4c49580c90ea6 0x12cc28c814d00ae) (w 0xea41ff83851652 0x21c451b88111a0e 0x13cc493849110e6 0x1b5416480351a12)))) (q (q (q (w 0x229423c8929002e 0x3114005847f05b2 0x7da064c0e311ba 0x24e4002892b029a) (w 0x249c06486d5032a 0x38c01a8d0909e6 0x24a400b892d0592 0x2c16c88a508f2)) (q (w 0x121201ac8dd188a 0x21c44088195188e 0x24a42de81650daa 0xd404080990072) (w 0x11e41648173034e 0x2c46e82d9114a 0x5340984035988a 0x1e2064c92d124e))) (q (q (w 0x133c04080c909e6 0x28dc408882b0ec2 0x21cc438887b14d6 0x24ac49984990daa) (w 0x24a401a801f0bce 0x2c1648479002e 0x237416c88a5188a 0x1c8406240358b7a)) (q (w 0x24e4355877c80f3 0x1af424e8005029e 0x2eac6f58ae11256 0xb6400582ad0762) (w 0x2044518887913e6 0xd449286d510e2 0xd140b040c591ba 0x31140058f2b013a))))) (q (q (q (q (w 0x27646e82d9114a 0x314495866303b5 0x21e44f98deb1a3e 0x249436a88711022) (w 0x2744944035806a 0x34c49b4035806a 0x24a449c85a50092 0x37b439786751efa)) (q (w 0x24bc0d582d9114a 0x2c62288dd006a 0x11cc6e9887c8093 0x1f0c518882b0c56) (w 0x21c443d85330a62 0x1b545a1860710e6 0x5c2f08138813b 0x6ac59182c4818b))) (q (q (w 0x33e455584d28193 0x24c406480810132 0x1c1449481ab161e 0x9fc6ff81b88103) (w 0x12645ed890f0752 0x24e4002892b1d0e 0x204438289290102 0x24cc36a88711462)) (q (w 0xd449781ab0092 0xb2446e82d9114a 0x5aa01acc450016 0x24da024c1ab002e) (w 0x167400089310b2e 0x9fc36a8d8d10e6 0x24ac7438499121e 0x1c1449481ab000a)))) (q (q (q (w 0xbec04d8bae8103 0xf14504847a8193 0x33ec01c85511a7e 0x243c5d782411ebe) (w 0xf4c04081ab0192 0xb2416c88a50e0a 0x192c6f68cc88193 0xd145d740d38016)) (q (w 0x1b544388a310e1a 0x20449c80c901a6 0xd446e82d9114a 0x1184164800b188a) (w 0x311446e82d9114a 0x122040c2c90016 0x12600b84f700be 0xb2402480811249))) (q (q (w 0x229401a8c450016 0x22a024c8dd05b2 0x144958e870932 0x1b5443882431272) (w 0x24c42d181a70592 0x139c4948049125e 0xd446e82d9114a 0x2c9a002c00b188a)) (q (w 0x12449789311382 0x24aa002c0050752 0x2e940f3801f0326 0x1a6c15f8345049e) (w 0x24bc1648f691272 0x24a40d380170092 0xb644528035024a 0x7e0058c4511ba))))))) (q (q (q (q (q (q (w 0x243c49b822f1569 0x69c1648e870b2e 0x2c62288dd006a 0x22e01289388103) (w 0x12ea064c7230ad1 0x19dc38040d38cee 0x4262ec813481c7 0x8ca029c76500a5)) (q (w 0x124c021413185c2 0x36e31f80da8087 0x323a06ac19901a9 0x1bc437241358292) (w 0x52601b83ea8273 0x1efa036c2cf00d9 0x10c40104151830a 0x58620b892a8043))) (q (q (w 0x24aa0b2c41f1255 0x1074495416b8ad6 0x5f629e892a82e7 0x24aa0c2c53f1255) (w 0x150c49541938a82 0x6662ac892a832b 0x24aa0cdc55b1255 0x152c49541a18abe)) (q (w 0x69e209892a834b 0x24aa077c0ef1255 0x145449540e981d2 0x6de2a6892a835f) (w 0x24aa0dcc5491255 0x145c49541bba00e 0x1de17080768383 0x1232006ce730019)))) (q (q (q (w 0x33413541c58502 0x249c2488d8c819b 0x1b2c83041cd9252 0x81405441cf9272) (w 0x24c47a7803903a7 0x2a54241847d126e 0x2ae41c283fd14c2 0x9fc1488293121e)) (q (w 0x13dc164801700be 0x29ac49489270922 0xea427386d510e6 0xd446e82d9114a) (w 0x124497800b188a 0xea427381cc83b3 0x237416c88a503b2 0x166c499800b006a))) (q (q (w 0x36320ecc049125e 0x166c46e8e450522 0x76e1c28049125e 0x77624c8b4f0909) (w 0xe40028081039d 0x7740ed83fd08fa 0xea4273892903b2 0x17c024892f1266)) (q (w 0x13dc1648c45002e 0xd446e82d9114a 0x80c49940058016 0xeec611405f925e) (w 0x16cc02f89388103 0x73e69a892880bf 0xd4002801f00bd 0x194c49c40058092))))) (q (q (q (q (w 0x1af424c85bf052e 0x1b5443c89f3165e 0x24bc00289251266 0x494494401f8092) (w 0x2c01a801f00bf 0x237416c88a5188a 0xec42738928803f 0x14492801f0752)) (q (w 0x124497800b006a 0x1646e82d9114a 0x139c1fb8b2d1251 0x294498401f8752) (w 0xa5c01284990eca 0x3d43558baa814b 0x2b8435e8a8d029e 0x28c440880a51272))) (q (q (w 0x21e443887f513e6 0x39434a85810daa 0xb644528005003e 0x3114024892f11ba) (w 0x355200fc0350016 0xfdc27b84890102 0x7c49285e7002e 0xb6445280050992)) (q (w 0xd4622804911ba 0x311416c88a500be 0x1646e80350016 0x7e74282590945) (w 0x1262ed81ab025d 0x1cf202fc5d9016d 0x148c5754081811a 0x114284408d8daa)))) (q (q (q (w 0xee43f7877f0122 0x329a022c44d0932 0x3592048c67f0e46 0x1c8c33040a58a4a) (w 0xecc1c6836a81cb 0x49664c875e81eb 0x4be154816b0071 0x17e42248f810141)) (q (w 0x176c0d58fff0146 0x201a051cf77147e 0x1746ed41018202 0x654015405d8e42) (w 0x176c13a414f830a 0x19dc35b86b1045a 0x31da01bc0370902 0x17b20c2c0391efa))) (q (q (w 0xb1c15f80e1017a 0x2f6244872b0d9a 0x122469c8271049a 0x96c05e40e18e56) (w 0x34e407087890d6e 0x9d205ec72b0912 0x1adc358822d0bce 0x361c0c940e18912)) (q (w 0x40425741958a32 0x248206bc52501ae 0x702080c90b000e 0xc406641d981d2) (w 0x76e0b986088063 0x77636a885d1611 0x1f0c4ea82190ded 0x2d6443985330a62)))))) (q (q (q (q (q (w 0x77436a811b0cb6 0x196c13341dd88ea 0x168410e817a83c3 0xaa0f1c5b50b76) (w 0x18240b181e582c2 0x7960f2860883cf 0x2da20edc68103b5 0x39245d4870b0cb2)) (q (w 0x2ea4183870a83d3 0x196c18341eb9c92 0x7be0b2860883db 0x3a40f78c290375) (w 0x17fc32f840c83e3 0xe6c50041f58c06 0x4ec127836c83ef 0x68c73882c303be))) (q (q (w 0x444402417f82fe 0x68e54188708223 0xb9406241fb8db2 0x7c40778f44818b) (w 0x7f60b081c103e3 0x39120fbc16503ed 0xa04099420182e2 0x24cc0288cba8267)) (q (w 0x72e00281ca80a3 0x1460da80511261 0x26a0f2c63903c9 0x80e7bb8a3f0276) (w 0xe2103c493195d 0x15f401c420b8342 0x8a6248809e841f 0x124c46e85f708dd)))) (q (q (q (w 0x24a40cc86cd040e 0x249c32c87670452 0xd4c1a889330d96 0x28dc535870b11ee) (w 0x1b544388a3110e6 0x2acc36589270726 0x46410281ce845b 0x196432d8aa30c86)) (q (w 0x24cc36589270c96 0x1c2c15682fb068a 0x21c44088a31045a 0xf208ccab30daa) (w 0xeac66180f3022e 0x230201ec8110922 0x11bc31388dd1eee 0x81c24980d718f2))) (q (q (w 0x1d9c01e89290332 0x29ac34d865903da 0xd141c98873146e 0x1b544388a311a56) (w 0xd3c49986cb124e 0x46408a890f0e16 0x1b544388a311566 0x14649c8051124a)) (q (w 0x29ac51b83af1425 0x14602881b481af 0x24c205ac0650169 0x1b3449981b50396) (w 0x39c69a40f39272 0x66c01c40e78786 0x395c1148aa28233 0xbec32c865b0e1e))))) (q (q (q (q (w 0x21c44088a310922 0x1b2c49389330daa 0x1b544388a310e16 0x7320e5c1b51252) (w 0x24a41428821030e 0x61e36a8871138a 0x73e17886cd1d65 0x61c116c6cd0009)) (q (w 0x395c0f681cf11ee 0x1b544388a311022 0x24a4487869b0922 0x14436589271266) (w 0x23720c3c64b0396 0x2bbc00a88a5016a 0xf4c0de80c51eee 0x1e0c36680051d66))) (q (q (w 0x1b2c49386d510f6 0xa340e640158eaa 0x24bc2cd8a810672 0x395c1a28767002a) (w 0x45c38688911a56 0x27cc518881108ca 0x124436a887910e2 0x249c4998929121e)) (q (w 0x72c02886cb030e 0x17840d580b6802b 0x24e400a81b4816b 0xf0c63b8d34802b) (w 0x2dc3418d34816f 0x7b42e9873e816f 0x23745d481771ae6 0x5b430586cd0c26)))) (q (q (q (w 0x1a6c0738ceb1182 0x21cc3dc89330c96 0x5436b88711462 0x1b2c493805101e6) (w 0x28c438588f71272 0x39e49c86d710e2 0x24e407380b71905 0x5436b88711462)) (q (w 0x6d4116805101e6 0x1466c28d24802b 0x24a447b814311b9 0x1b2c36689271262) (w 0x39e2ce8956816f 0x121c26185db00f5 0x58c2a787071e9e 0x19b4319872b1afa))) (q (q (w 0x1b3400581fb0287 0x61e00a80b702c7 0x23e447e8fd911f5 0x9f404789288397) (w 0x192c385408f8396 0x3d3c0fe808f01c2 0x23745f5854f0e0e 0x28c43878345125e)) (q (w 0x61c36b88711022 0x1b2c39586cd0016 0x5405b863306fe 0x64c0fe844e811f) (w 0x23ca05bc6330e56 0x25bc486899100fe 0x1b340c3808f12be 0x2c36b81a30d96)))))))) (q (q (q (q (q (w 0xa6470b407f8d9a 0x167424984b30b72 0x23ec48288d90726 0x29ac0058e1b11f2) (w 0xf0446e408f946e 0x21cc04789271262 0x1b2c0cc800b0dae 0x23e00a86cd00fe)) (q (w 0x249c47b827311b9 0x23c0cc8b890016 0x58c366807f0d96 0xdfc69a408f802a) (w 0x1ae20c3c63302c7 0x24bc46e84930b36 0x2c365892711ee 0x1fc04781990d9a))) (q (q (w 0x1dd408c400b836a 0x68431e870301d2 0x40c0d3844680ff 0x6140c485c913b6) (w 0x75c243800f1eca 0x1c1c1998f4f006e 0x6847be8ded00fe 0x1b3439586cb0326)) (q (w 0x17442d382c6801f 0xde2ed81ab042a 0x37b401b835b1ef9 0x16e405286ac806f) (w 0xa0c5358a37162a 0x1b746c988730502 0x24a401b88c102ee 0x1b3446e80050926)))) (q (q (q (w 0x35c43940378b3a 0x24941c986d91c2e 0x23742ce803700aa 0x32ec24980051262) (w 0x3df2007c6cd001e 0x42a01bcded0342 0x1b343658037188a 0x88a047c199001e)) (q (w 0x1424980a58b3a 0x249c49888dd121e 0x23c00786cb0d9a 0xe2007c0150016) (w 0x1fc0d0819b017a 0x28bc550407f8326 0x24a4492865d0dba 0x1fc498892f000a))) (q (q (w 0x54366800f0016 0x144e3892880ff 0x1fc49388dd121e 0x1b340078b890d96) (w 0xe344e7407f8332 0x153c0ca84af0422 0x1494680408f8a32 0x2c543ad40bd8926)) (q (w 0x1d7a06bc0bd040e 0x56c30241038266 0xa0c582840b0f56 0x27cc58a80bd01ae) (w 0x28dc3b48805092a 0x1b6c439887914d6 0x2374002865d0926 0x1b344938931125e))))) (q (q (q (q (w 0x3c5c486cb05f6 0x124c0a040d780fe 0x2e2403f80d7124e 0x3e49c86cb001e) (w 0xa0c6b283af0b71 0x174c010885080ff 0x32a40758ccb1586 0x23044928cc102ee)) (q (w 0x28dc3dc87f511ba 0x1b6c439887914d6 0x3fc62285d9121e 0x1a5437881430982) (w 0x32ec36685f50e56 0x2e00a800b001e 0x61c27b80b91181 0x1ce445280130ce2))) (q (q (w 0x24941c6806501c2 0x121c50985b90546 0x3d3c428821b043e 0xa0c383863b0636) (w 0x1e9c10380bd011e 0x28dc3dc8a6d100a 0x1b74439887914d6 0x24bc46e80050b36)) (q (w 0x1bc405b837f0926 0x18cc2fa872b0d2a 0x24a2010ccbb0d9a 0x31a424984910332) (w 0x142cd86dd10e6 0x84497890f11ba 0x3c65d86cd0016 0x24ca005c1b5002a)))) (q (w 0x3e49c8931042e 0x27a00ac00b1259 0x21c449484910d22 0x24e436589270daa) (w 0x43 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,229256563482677),(2,12080586809),(3,1148556459149582519),(4,1711496516294647899),(5,17047724257),(6,1071986469458370715),(7,207274989453546),(9,64473561576999749432685049346540142616),(10,17047724128),(12,1058448728514576447),(15,968374537346736281),(16,1144053407935307831),(17,224855228514332),(18,17114734827),(19,8781695141207252492488),(20,1697926885017354271),(22,12215058489),(23,115465919361877774017806367),(24,945824576286716071671379591198),(26,123157382897721),(27,8892371098749266894938),(29,13020446739),(30,124836090561035787368472635),(33,1558304301049880653),(34,258939178791405305973317687078515832135516546262040599),(35,933444572574871298600235360332),(36,72846303995931193209331870),(37,71939646596770361905701022),(38,13909417057455664980053),(39,140203773485271),(40,6896256976026383625100016845422620),(41,1148557008301416631),(42,8892371098751414640823),(44,7932973750639003910292),(46,631425893486019174494327234743),(47,8892371085555194585254),(48,93091900048575592447320089),(49,841827035144225535294028587026),(51,886396200846194710691126198302),(52,1878069770197835800),(53,68008866511834724789567636),(54,115463853326546462927396911),(55,873797844385079445),(56,6862999512080477683768),(57,7748813913771533134155704107974702),(58,574464933466277670200792105124),(59,6752323569931961704584),(60,1148557009375387831),(61,633898146676459639960509989032),(62,141304157569248),(63,59157542074355938311269647907220111388),(64,14499532691390863786007),(65,172884214037657868051295385091934167220252),(66,4464503925738295451679),(67,1540281106178498585),(68,1540281106178695193),(69,16175161470),(70,563016481123295317),(72,1148557008972865761),(73,557138306830746684840423358600),(74,6937425913599893971808427834933301),(75,107605835413450544845873187),(77,5152313940969350606445128260706462),(78,314474553374970572912904806424),(80,968380584794800279),(81,628946386260969099297092444329),(82,4464593996081776754741),(83,815247751231381667),(84,927844889882189994),(85,4888630234908097343746165603377305),(88,1008908583192756275),(89,8458710699116307488826641302667292),(90,1040442027190706345),(93,77380661380308376802107567),(94,1531273906789720093),(95,1711496516295360637),(96,76775349875214034392236202),(97,2804202367019250974748),(98,8855477597407708258457),(99,596759038729742039199465996456),(100,1148557009174143159),(101,131957033337000),(102,14094681636423095124008),(103,544964695325745172),(104,7748821341412801958693169382514718),(105,132506654990537),(106,1135039061720531028),(108,1144037462735388731),(109,1135039063197188132),(110,141304291885280),(111,77380144857966264643813544),(113,9445818463007362638025),(114,1148557008704381118),(115,128657088340052),(116,102814874558554),(118,1040449724912836761),(119,102815008776282),(120,72846562326919313876131949),(121,139654957236458),(122,463921344993206339),(124,1270046982970499095),(125,20106865615956130799775266960549724190),(128,9408974513349151113270),(129,2804202365919739346972),(132,8892371093803075444872),(134,4543789653635531508164240453468312),(135,1153061708514386107),(136,1878118698935083058),(137,31240991459237570175836579869091293218212459880482),(138,139650460467263),(139,227054654545955),(140,123706736361562),(141,544997684567212080),(142,855784546662342809),(144,2535600816100924426463128978685977),(146,3357681261968605069340),(147,13909417057456067715131),(150,9408897941714421375159),(151,14429831258),(152,72846082571938719637774489),(153,218257487732787),(154,76775349875233827480838345),(155,106397426053142479339298882),(156,14020579461491594338364),(158,17046642750),(162,544989986441961492),(163,4337987688260583427149951919310364642023669794),(164,77380144830941917362061487),(166,123159530152027),(167,123709890592858),(168,1032469801194174106426063364146),(169,8892375605648637223070),(170,1711491012092592219),(174,1053911040402358328),(175,126034132481866612198375459),(176,129206375243866),(177,8892393622247780835515),(178,129206240960602),(179,628946083328137066932733698104),(181,14430101594),(182,100067035119783),(183,1585390222526079056),(185,129206509461594),(189,22971509232241996432949276),(190,123709890928730),(191,628929761796811337279447785608),(192,72846340749793457857699976),(193,563016477834674229),(194,8892371088304913178782),(199,13208440770560141221967),(200,123153691680859),(204,15101255770),(205,15101190234),(208,15100797018),(210,139103053652058),(214,72846562340409222574235817),(215,13624369242),(218,120),(219,139103053258842),(220,121510330343514),(221,873801142919979098),(223,69827377897575),(224,120959836307546),(226,762596454446163486473525157912),(227,1711436585461522509),(232,92369178271801),(233,8670897559533371449519),(234,1747465382212231196),(236,990902981246558298),(237,1062978720179544154),(238,314474553374970578961829535784),(240,91883048272674323580682280),(241,881445951772531728233001189404),(242,9335124487212507562074),(243,72846562344939210748952666),(244,115457101755128805088002072),(245,1765621069173891127),(246,1765480880501809182),(247,1071986469458436186),(248,8892393622245230207066),(250,60154260318906063223797990903155015722),(251,8671010163268890681434),(252,5192893617573409747063214485872798),(253,1144016572148293688),(254,72846488553451071154380890),(256,544989435545428003),(257,5152313940969350606442379280294057),(259,186923084324941),(260,15385147566257502584885),(261,123708883976282),(262,11363739314099469885459),(263,8670897558983346995354),(265,1531292598487629901),(274,29017651170518961222033452),(275,9298212978621948969053),(276,15237582609871226200094),(277,114857251103393289979306070),(280,1080992565644075062),(283,1080987064260730976),(286,115463336817676664395079716),(288,842274297670394025),(291,563003835665784909),(293,918837140468916378),(302,29017208394613598349279262),(303,123159665295518),(304,123159665295511),(305,13577375657530682105897),(310,32039412254177979615526942),(311,1022576859644940531926141714486),(315,77076917053675704140742808),(331,2089050),(334,1085494518219448521),(340,14429708378),(347,9298014799895232462997),(349,15237474504785585840163),(350,208922913775708),(360,1711436583582261277),(366,116556621914203),(377,138552692940891),(385,14021128846213328314451),(405,2804179850670448672796),(406,6247289200000490015721345511735332),(408,112162871140533),(411,963872586918969395),(412,31133049908326391303356434),(414,8523323608043005337753),(416,117661972283475),(422,1720444883556589615),(431,1153061708313059515),(436,881511234578519723293373120548),(441,118789505945952442181124114),(449,9298167936026592124982),(455,945824577541238800366258470942),(463,4612231004014105788445),(466,1752088278179962901),(469,188022327418947),(470,1540278906820091977),(475,14021056788617881100317),(490,102762089251004096147169351),(492,15571149007),(493,6652907677583645515864133500911624),(495,36573142359167619555549221),(496,8560329700476840427718),(502,9372081019710080008285),(504,1139541563380555949),(507,8892344063958369771673),(508,106398016348957236963983437),(509,1711436585461620827),(512,124828527693225132561227858),(542,1711496516294647893),(544,1039908021006678172207969394741),(549,208915598319661),(555,123159329726664),(562,1860056470931546191),(569,25636626479),(572,8265109729454964678809),(581,8302025742198462685332),(586,1878047777616207907),(597,1531274456545533971),(608,1085496718316200105),(610,4612231013362437939256),(613,14020669548871533035612),(618,115465033918148490453106719),(663,12544740816812556042293),(668,29017651170518961221894172),(675,126034501655466357584994332),(683,1603350194001715241),(702,1058448729051619482),(708,131956831412349),(709,1324112719359836199),(715,1148557008972816567),(725,208915598368813),(726,1603340848153141321),(729,17114603694),(736,131406673658014),(738,1148557008704381115),(739,1540348734533451928),(759,12214247475),(760,107603031922717144818294820),(764,131405465510039),(778,14094352922036661313663),(787,13134590733973237112873),(789,1711436585461260333),(792,1860040527677186101),(797,107598382906339412232339474),(807,69293758047160790948467864244087668764),(810,563016481123041336),(811,4612231001816760426552),(819,114856808255410536155144250),(825,16108044397),(830,871613154393567495822409670677),(841,8634085149369223168093),(843,382843905034723349),(845,131956831412335),(851,56221766037637546858135608),(861,14020088505349865627685),(873,126035128889809657284673589),(884,6896328777757587974243245244186668),(894,563016479579480093),(905,210023767457854),(915,572023680713482296),(919,1040449723704877209),(924,213859441066002),(925,8265096218102433816648),(927,26374594578),(930,220457182003228),(933,563016479982395465),(937,227055728476210),(941,213310356422684),(943,217708402933788),(945,222656205258780),(946,140203907621051),(947,213860246470686),(948,3416427),(949,217708537167902),(954,103366643802266),(955,3252501),(957,13135613073079688339529),(958,23576045938027306682605586),(963,1711436583984865309),(968,12544222867120810532893),(969,1482836),(972,8265105231898758324310),(974,3252519),(979,3481897),(982,77380144857966262831407275),(988,3416373),(993,3416445),(997,102266796671027),(1003,12617998495),(1005,309507981736482249234144673822),(1006,572025879401054268),(1009,3416411),(1012,3252549),(1014,229256563843149),(1016,8744815148463807750298),(1017,1720504262822486143),(1018,3481929),(1019,3187019),(1020,3219787),(1026,229254751731762),(1032,3383639),(1036,10182981076687983411221),(1045,3514721),(1048,544994935116857380),(1050,544986138151632964),(1052,8560329686730864517286),(1065,3187055),(1066,9298240007917838893258),(1071,3481969),(1078,1071986469458288813),(1086,520009945263184042463282894520155323465752),(1119,8892389092256921264297),(1190,1058473471284469929),(1211,1603350193733214249),(1233,1603350193397997645),(1242,215509513912350),(1250,3383607),(1252,3136257270044453732370),(1255,25692477869176789232009237),(1258,2804125800877313556508),(1259,216059135492124),(1260,2878034374362090684444),(1262,195719647174733),(1273,3481959),(1274,208915598680141),(1277,1711436583582212125),(1288,195720318345252),(1292,4464382312605236477972),(1294,93095110340545198871167012),(1299,195719982514212),(1304,3383679),(1305,572023677089415223),(1307,3416405),(1311,1040432131384615062),(1312,69827109437496),(1314,27918278712),(1316,544968543952085028),(1319,563016480049299512),(1323,13135135721761327120452),(1324,210015244656719),(1325,1860056470931521615),(1328,1603350194404778020),(1329,139650796011694),(1331,3449209),(1332,66527702114372),(1333,3416421),(1334,229253677752355),(1335,210015244394575),(1338,900812289283104805),(1341,1071984270166646953),(1342,210023768080566),(1343,196819494158374),(1350,210015244574799),(1352,11363446581224343371796),(1355,1558296054712688666),(1361,2877975834164675854366),(1366,945879890288338208386951086135),(1369,8523817022),(1371,3121273),(1374,8301940156211544694937),(1380,15704498285),(1382,1071984270166581411),(1385,33854018603831621241389086),(1386,68727597793372),(1388,8707921675710759395486),(1389,9372081028507381432372),(1390,4464548965035050205204),(1394,1603340847549161545),(1400,139654890127590),(1406,1144030867007455301),(1409,213860850753570),(1415,210015244656747),(1422,66527702040612),(1423,1531274456680013844),(1429,1531277205727518793),(1434,1612349146650828835),(1443,8523817070),(1444,1603340847884443689),(1448,563016481123303480),(1453,563016481458847800),(1462,8265096208206829166646),(1469,1657393389933281360),(1473,1603343596327903268),(1476,15705358435),(1488,139650796044462),(1492,210015244181535),(1493,544992185599729686),(1496,107606351922296704683540516),(1500,210015244607591),(1502,1711436585126076507),(1505,13577312606038266601520),(1511,1884259),(1512,6287735160944980050885271418634268),(1517,188022595969094),(1519,11437481256048577101871),(1522,1711436584387518493),(1524,15385147538217070002205),(1526,132507057873052),(1527,963886874597425235),(1539,210015244214327),(1541,195720318378052),(1542,130304208838818),(1544,13135225823437870047300),(1551,210019204644991),(1560,89464975092337560468619289),(1562,819747501359702073),(1564,140203504656559),(1567,11437553315291949621286),(1571,188022595969046),(1573,7017939052736485233372188291481618),(1575,229255087276082),(1576,126458065084500),(1578,1531277205324841037),(1587,567647814387152177130372306195458646310930),(1589,12765556771658043416595),(1596,38386272807148185243189276),(1600,12544222869319833788441),(1602,1585320401255964752),(1606,968378385838825625),(1609,31132717844412317951049746),(1610,210015244214303),(1612,218259165700130),(1614,14227824723),(1615,1878117599423455282),(1618,213860716535842),(1626,1603340845535633449),(1629,2072660),(1630,6815701749346197538292087801585689),(1632,11363577187812761837597),(1633,188022327517206),(1634,11274723365),(1637,1603340846676647972),(1640,4464526443736432287763),(1641,164712784203381060304669810682378391371804),(1646,114856808138313647308800092),(1648,1040449724912951449),(1649,756674562896650293),(1651,216059739791394),(1653,1071983719337238694),(1660,131407411994782),(1661,1058472919313989790),(1662,59152836550375828698353982977071194140),(1667,188022327517254),(1670,13577366650333440614441),(1671,188022327386179),(1674,1711436585461309485),(1681,33852911673072115048087580),(1683,1878059875398467634),(1685,1720444884227678255),(1690,15101255854),(1695,117661368910023),(1699,13909417057456738754619),(1714,3136257265096450080786),(1719,13135613063733839470612),(1720,26106159122),(1721,544994935116832809),(1723,15385147558010427162674),(1726,1062978720179380399),(1727,115463853326510728799469615),(1728,68727597793340),(1729,1531271707766530077),(1732,15503843494),(1734,66527030820914),(1738,68727597662268),(1745,16913350765),(1746,14021128846211247677481),(1747,12765646848598930481178),(1748,1751970081485447198),(1750,3136320334183736295454),(1755,139654084739197),(1760,1531292598890307604),(1761,1711436583985127484),(1764,959373384130732181),(1769,210015244001311),(1773,1153061708312830135),(1776,195717969240100),(1778,140203236450487),(1779,1711436583984922653),(1784,968378385838825631),(1799,1585329197751640141),(1820,1711436585126027341),(1823,14646948997100780822546),(1824,195721459228708),(1826,66527030706212),(1828,1720444884227645487),(1829,7464758664006353824778966415245360),(1834,1540278906819960863),(1835,14094852773211485650975),(1842,1720571878760570927),(1849,1071986469458370723),(1856,4612231013362437890104),(1859,1148520721666203814),(1864,1148549312122708151),(1874,1071985916682657967),(1884,16107151469),(1885,208923316428892),(1887,1080966173539803194),(1904,8376949636931952490051028109639710),(1906,1053911040402096184),(1910,1071984270166646959),(1911,70126220762172394527023240),(1926,8634112153374935605300),(1930,7896107292886314451095),(1954,132507192090782),(1959,139101912670395),(1961,4464594007628192350258),(1969,72846562344937562890952873),(1979,1040435979809628329),(1982,132507192058014),(1984,1071983719337189542),(1985,113262516986039),(1996,8781690619464139595927),(2003,1144019320927740062),(2007,29017651170518961557438492),(2010,1711491017931202668),(2018,100066833408057),(2033,963886880972759098),(2037,9298240000219713241181),(2047,139651869827258),(2048,8523323606392395554974),(2062,206720401080441),(2067,1711499815500619836),(2068,102266662002749),(2082,873787398487720084),(2112,210022426263679),(2113,128658296529017)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2451806 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcd40748775025d 0x1612032c3f103ca 0x146c05e8c8103d2 0x249c603890f00ca) (w 0x8436688dd0d96 0x28dc07989390c96 0x20ac4388a3110e6 0x5449986d510f6)) (q (w 0x8649c8b4711ee 0x70c72b826513b1 0xd446e879102ee 0x62c0d588c10d9a) (w 0x341c70783a90baa 0x21cc51b89290922 0x204451888790f4e 0x1b5443d882b10e2))) (q (q (w 0x8400a86cb124e 0x24e432d86590c96 0x2872047c9330016 0x12543978cd302f2) (w 0x3254671827f1982 0x21c451888730f72 0x27e46e89270daa 0x19428d80730e1d)) (q (w 0x1b3401a809f121e 0x192c32c865b011e 0x21c451880f31272 0x1b2c49389330daa) (w 0x8415680150016 0x1b544388a310e16 0xd452040159272 0x2c49c869b0d9a)))) (q (q (q (w 0x16da00ac1b5002a 0x1854163402182ea 0x1c3c1a2812f0366 0x201424a8ce680cb) (w 0x1b3401a88dd04fa 0x11cc5d4865f136a 0x21cc4388a310e16 0x167400586cb124e)) (q (w 0x1ce36a88f71262 0xdcc1c780af0b0d 0xa34145803d0efa 0x201462a89b51546) (w 0x124472b8cc31a0e 0x28c42398811146e 0xf40328928807b 0x20ac387870b0cbe))) (q (q (w 0x21cc438887b1462 0x1b2c49380150d2a 0x24c42ce800b125a 0x420c36a8073055a) (w 0x160c014838e807b 0x24c40a680431656 0x20ac2398927125a 0x21ec51b87e31462)) (q (w 0x2c365887310e2 0x1b5401e80150d2a 0x167430e8020807b 0x6d401e89388043) (w 0x10e29583f8807b 0x3d3c032ca630625 0x18240b081f11afa 0xf400a86330cda))))) (q (q (q (q (w 0x1b644388a31183e 0x1ce00586cd006a 0x2a3424a8dad1b19 0x1b644388a3110e6) (w 0xd441a9808f8b36 0x2374497827d0e1e 0x21c4518892711ee 0x2c36680350db2)) (q (w 0x1ce49c80730d96 0xac0b981b703b1 0xc5c1ad81ff0072 0xae2be8f4f0626) (w 0x7c401581a503f9 0x1b3406c402b8c66 0x9fc047409f8982 0xd34366803511ba))) (q (q (w 0x1b544388a31192a 0x24e4487809f125e 0x1b2c039802b124e 0x6d401e80150016) (w 0x2a341ba826c8057 0x10c257850708e6 0x1f8c5188ee11056 0x21c443d8029146e)) (q (w 0x53436a849310e6 0x2c3658927125a 0x5401e85f50d2a 0x2e0da89390056) (w 0x560648e9101c9 0x19f468783d50089 0x12c45ed8c47190a 0xa6091851b095e)))) (q (q (q (w 0x237400280a51261 0x243c36682970926 0x2c65d80910b8a 0x255413e8f528057) (w 0x240a01ec95711f6 0x9f414182310c76 0x28dc01e80bd0ea6 0x1b6c439887114d6)) (q (w 0x1a9a01ecb89000a 0x1b2c1a0803d0eca 0x237400282970e12 0xac5c486cd0016) (w 0x16ca01ec00b0ac6 0x2f3c40240439872 0x158c36d834110e6 0x1b2c01e80430f96))) (q (q (w 0x1b3400580050e12 0x327c439402b8056 0x545c482970d96 0x165c029890f04fe) (w 0x2c36688dd0056 0x6d436680050db6 0x21cc2f78804802b 0x51414f402b8db2)) (q (w 0x254283403d939e 0x24b40a689291656 0x21cc3f18a370056 0xae36c88711022) (w 0x3b410c80131181 0xe340a889cf0e72 0x9f41038a6d124a 0x2cac2978cd1095e)))))) (q (q (q (q (q (w 0x53447b8c8115ba 0x21e43d3802b125a 0x1b644398a37017a 0x237414b8927006a) (w 0xcb2009c297193a 0x166c2a386970c62 0x24bc56e84af04fa 0x81c496814d11ee)) (q (w 0x2f424987b910e2 0x1b644398a37124e 0xd446e82970026 0x5400586cb0de2) (w 0x37941a040138d9a 0xa4623402b8e12 0x249467089290b0a 0x24b40a6852f1656))) (q (q (w 0x28dc3f188111056 0x1b64439887110f6 0xab401a88dd052e 0x1b3400a802b0b7a) (w 0x32ec365800b0026 0x2cac07a8c668053 0xa0c19b89190a36 0x174402827f0162)) (q (w 0x124c01280791712 0x237451b8297017a 0xcb2015c00b0d9a 0x24cc3188b830206) (w 0x166c2a389c9071a 0x315425584af0056 0x2f4496814d125e 0x1ee44088cbb0926)))) (q (q (q (w 0x21cc4388a6b146e 0x1b2c37880290db2 0xd400588dd052e 0x6d400986cd002a) (w 0x4e2498bee8017 0x23b44c5827d189d 0x178409a4015920e 0xae0438aa28053)) (q (w 0x24da01ac65f1481 0x1a443940438016 0x28c472b8082808b 0x14e36c88711022) (w 0x1762ed894d1a69 0x1b52039c0bb0b65 0xf7c7224045808a 0x32946c682831aca))) (q (q (w 0x29ac37e89a30eb6 0x1b5443987c30896 0x1e636e8873092a 0x21e0748bed03e1) (w 0x1df40bb82d700c1 0xce432784d100ce 0x29b472b827d0506 0x112c40887b91b1a)) (q (w 0x399454688730f86 0x21e44f988711462 0xe5c10040618daa 0x8c3ad87eb0e72) (w 0x293c0828a1880cf 0x1274033408f8652 0xde426a40678936 0x1d6c3278c4b0e72))))) (q (q (q (q (w 0x43f187870e1e 0x39943e1844b0fda 0x4ac5d5409194da 0xb6400840959566) (w 0xf6c649808f0eaa 0x1b0404a864f0ece 0x18424d849d14fe 0x1f0c22587f50762)) (q (w 0x28c47328a8d10e6 0x1b5443c89f310e2 0x112c4fd807e8023 0x28dc3e18495100a) (w 0x14d4123407f94d6 0x167c109803c813f 0x1fa01ec6bd0b42 0x1b6443986bf0d82))) (q (q (w 0x1fc01e807880ff 0x28dc3dc87c30896 0x392a01ec6d910e6 0x14c3b382190ffe) (w 0x21e442f808508ca 0x392443987c30dee 0x1e636b88711462 0x1194028826300a5)) (q (w 0x21cc51b88710922 0x14636c887910be 0x237402180050079 0x1fe0058af0807b) (w 0x33c207803f0a19 0xf601e8926810b 0x26d40f68a6f16f5 0xf601e81b4814b)))) (q (q (q (w 0x395c1d6824915a5 0x28c424c870f0e16 0x87429c40af9022 0x2c608385b713ba) (w 0x2de24485d9018d 0x36a438540b98cda 0x33f205dca31015e 0x16ec34e81c907ae)) (q (w 0x21cc535821d04ca 0x1b5c43c87a710be 0x351c1fd85270656 0x1f0c37b81070e4e) (w 0x2d6c31186d710e6 0x35fc04b819c817b 0x1e6c142834b187e 0x21cc53589d70656))) (q (q (w 0x1b5c43889c51462 0x162c63582b8812f 0x1fe439f879d081e 0x167c5d480a50ed6) (w 0x390441886bd0d7e 0x1f8c5358623043a 0x271443c885f10e6 0x1b5c4388a311c92)) (q (w 0x149c04b8b5b0a4e 0x1f0c37b81070e4e 0x2d6c31186d710e6 0x16846188368812f) (w 0x70c0cf8003038a 0x2960bb823d04d2 0x6343798c991dc1 0x2940e18a491752))))))) (q (q (q (q (q (q (w 0x1e9c3dc8a6b02ee 0x18644388a3110f2 0x9a43af87e90f3e 0x1e1c31687630f6a) (w 0x18bc36b88730f86 0x29ac46080a500da 0x28c443c87a70f72 0x1ed43cf8871138a)) (q (w 0x1e1c3af87e90ec6 0x18b436b88730f86 0x129402185bd0c5e 0x2902036c8dd007a) (w 0x2a444da803f1b4e 0x8f435e8d711752 0x1ee40bb8d73014a 0x28c443c87a70fc6))) (q (q (w 0x1e7c3ad89d710e2 0x1d7c3f487630f6a 0x29ac29387c30896 0x2d4429486d710e6) (w 0x10c2de84a51182 0x24e446e803d00da 0x126472b80ba807f 0x2b4a036c8111462)) (q (w 0x1c2c52d8e5708e6 0x24a44088a310932 0xf425282090b7a 0x82449840a58b02) (w 0x1294052805d0177 0x1822052c581007a 0x11a40b740c788ae 0x24309866d0d62)))) (q (q (q (w 0x176c05280dd02aa 0x21ec3e1882b1266 0xfc46e887310e2 0xfe36b800b0086) (w 0x160436b820910e5 0x26644d2803d094a 0x29600588dd0116 0x2c4d284c5130d)) (q (w 0x267c0458ac9014a 0xfe005803f134a 0x1d7c3f48d0f026d 0x22e0838431044a) (w 0x2c0c0898e570fb5 0x2904387824902e2 0x16dc1d2829e814b 0x1d7c1d58133014a))) (q (q (w 0x1ee453582250eb6 0x112c43888111462 0x1f0c37b86f5020e 0x232a052c6d910e6) (w 0x2ec2064c9f51b4a 0x59430840d794ea 0x76c6be820a81b3 0x3960c1890e81c3)) (q (w 0x3ae3098ac901c2 0x1bdc4608da50449 0x21cc53587c30896 0x3ac079c6d716a2) (w 0x237401e84a50086 0x1eb403d40eb8b02 0x182406f85d908ae 0x184c564866d0c16))))) (q (q (q (q (w 0x24b429880a480f7 0x83443e40df9252 0x35cc4298d71005e 0x1d6c0bb8557047a) (w 0x28c441583271182 0x14cc53587b90f4e 0x21c443d86550a62 0x3cc5a8887310f2)) (q (w 0x374021807b0dae 0x23742de84a501d6 0x24cc005803d007e 0x1f740788038805f) (w 0x19b408a81a10336 0x176c8148ee50982 0x1d45668c0c81d7 0x6a413886b5006e))) (q (q (w 0x176c244819b0072 0x21ca01bc1a11efa 0x129403ac6d90176 0x3c62c080bb807a) (w 0x1745f6802703b1 0x3df401b80f101c2 0x23740be80eb0342 0x302a013c5db007a)) (q (w 0x195449489310116 0x20445358ac9057a 0x112c43d882b10e2 0xde36c88730f86) (w 0x39cc6e482612089 0x19b407181e7001a 0xc6c3f8400d83ee 0x19540dc81d901d2)))) (q (q (q (w 0xdc006861317da 0x1b644398001121e 0x3625283d3053a 0x2d4202ec0e511b9) (w 0xde564803701be 0xaa47be804903f1 0x51c3ad40498bb6 0x9f46bf844102e2)) (q (w 0x39044fa8a69006a 0x28c44e2893111ee 0xca453587c30ed2 0x21cc4388a67064e) (w 0x12436c865500ea 0x342528ac9006e 0x1ac201ac2fb007a 0x2944944037818e))) (q (q (w 0x249449687c313ea 0x4ba024c6d910e6 0xdc30980490292 0x3402e80350cda) (w 0x176c021802701ba 0xfc46e803d094a 0x2b62006c00b005e 0x34499402783b6)) (q (w 0x5dc0f0400d9272 0x11dc5d88b7b0d3a 0x1d7c3da88010fd2 0x2d6c293876313ae) (w 0x217c53587270c46 0x1f0c315878710f2 0x10c017c6d710e6 0x237401e84a507a6)))))) (q (q (q (q (q (w 0x2a8a01ac581001a 0x11cc62381ed0102 0x1c2c3878a6d1caa 0x33e402540378932) (w 0x2146b8403f8aca 0xe1c024c6bd0d7e 0x1f8c4678a571ae6 0x1e1c535875b0fee)) (q (w 0x12e36b88730f86 0x12201bc3ab006d 0x1f8c0bb8d731bc2 0x1fdc36b887314d6) (w 0xfc5d488bc8093 0x158426e83e103da 0x12406688c70d32 0x1d6c3d9804b006e))) (q (q (w 0xbc293820913ae 0x1604252862316b6 0x28c443c885f0e4e 0x1e1c00088711022) (w 0x1b5c43987c30c56 0x18a42938b50807f 0xf4065803e8093 0x3434a803511ba)) (q (w 0x81469a40358086 0x24a447b85610152 0x7b45d4890f1262 0xc6c3d980cd0d32) (w 0x1bdc104803713ae 0xf42528623005e 0x21e442f87270b02 0x443888111462)))) (q (q (q (w 0x21cc3e1862b0f0e 0x10c02488dd0dae 0xbe01a81bd001a 0xbc021819116b5) (w 0x188c079402f801a 0x3446e84a50b02 0xd6021803d005e 0x12941e98cc51761)) (q (w 0x29ac3e180c9007a 0x27201bc6d710e6 0xdc06b81dd0242 0x894194875f0fd2) (w 0x188c5ad80c90dee 0x29ac017803d094a 0x1b5c43987c30c56 0xd446e800d0086))) (q (q (w 0x10c05d88dc806b 0x400481440378b02 0x1d9c6b8811f0076 0x21543d8816502e6) (w 0x196c32c80cd02d2 0x2dec34e85bb0c96 0x8947d784250862 0x18ac37b80b10652)) (q (w 0x29ac3e1885f1462 0x1b5c439887910e2 0xf4252862316b6 0x10c006869511ba) (w 0xdc2c08035037a 0xc201bc00b005e 0x1a7452c8e570cb6 0x3ebc4b186bd16f6))))) (q (q (q (q (w 0x133a018c6230162 0x29ec09588fd1606 0x192c0f6870f03d6 0x3345d8869902e2) (w 0x275c3ad87b50fd2 0xc44fa87630ebe 0x12941e985e10052 0x1bdc194862b037a)) (q (w 0x77449240298c46 0x28c44088029125a 0x21c453587c310be 0x2d6c36b887310f2) (w 0xd401b81bd0c46 0x2374006802f0086 0x2f0c335400d807a 0x1d8c42b8bdf13aa))) (q (q (w 0xa45e886988053 0x3449c402984fa 0x18c413e8100801b 0xbe4398871100a) (w 0x24cc01287651235 0x1b5c43980010412 0x3446e803d094a 0x22018c5810086)) (q (w 0x1f0c4998297004a 0x10c00686d710e6 0x2c01740098062 0x15c24588a4805f) (w 0x35c41c280cf041a 0x5dc6b98cb50d7e 0x3a1c17282768063 0xa447b40358356)))) (q (q (q (w 0x158c01888c1006a 0x29ac38485bd121e 0x21e442f88730f72 0x1d6c36b8871138a) (w 0x1464104831b125a 0x18ac1fd87870dee 0x188c5ad80490002 0x1b5c43987c30086)) (q (w 0xa5c01e84a50012 0x2902004c00d11ba 0x3600488f31e1a 0x35cc4398209119d) (w 0x345648b890dae 0x242c0803d094a 0xac387400d8086 0x201414180908053))) (q (q (w 0x182015c59b0932 0x462cd801100ce 0x23040bb8be91252 0x1f0c2258581094a) (w 0x243a018c7ed0d2a 0x29ac5a4861302c6 0x24bc01888c10002 0x2436b8873007a)) (q (w 0x2374004800d0b12 0x1c3a006c9390086 0x16ac54687ed18f2 0xc941cf40318f86) (w 0x21c451888730062 0x8742db40358dae 0x24ba01bc62f0dee 0x6b469a403b8012)))))))) (q (q (q (q (q (q (q (w 0x47c5d48f4511ee 0x1e1c49889290c9e 0x237448782090056 0x20442c084a5006a) (w 0x21cc53587c3006e 0x21e44f9859b151a 0xae36b88711462 0x66c38780190071)) (q (w 0x243c49881a1010e 0xac46e80010412 0x28c44398581094a 0xec49c86d710e2) (w 0x36021800d007a 0x4200cc5891321 0x21cc3f687c30896 0x182008c1bf0dae))) (q (q (w 0x46008808f0d82 0x5c408381250449 0x1b4c53086f713ba 0x112c535862316b6) (w 0x166c36b88730f86 0xac2c4899e8057 0x10c0068adb0032 0x1604004803d094a)) (q (w 0xbc36e400d8016 0x166c14b896d0932 0x24bc2b1800b004a 0x66006800911ba) (w 0x1f0c50886bb0221 0xa5c522859b14d6 0x43c038402f91ba 0x1ca400c8ac9005e)))) (q (q (q (w 0x24006892f004a 0x5431186d2801b 0x10c0158932802b 0x160446e892f001a) (w 0x36004803d094a 0x462cd801112c5 0x289c10683770e71 0x9ba00cc1770576)) (q (w 0x6440c402f8a3a 0x142a00cc6c1019e 0xd624f851d081e 0xee316853116a1) (w 0x21c1b882b700b1 0x23dc402802f0266 0xbe0058001121e 0xd446081ad025d))) (q (q (w 0x7cc3f9802f0032 0x23dc32583450252 0x1c3c5dc8931121e 0x2a343f187b91482) (w 0x2ea43ad80011cca 0x28c443c89f30166 0x1ebc3af877710e2 0x1fb401187fd0ec6)) (q (w 0x1f0c2cd8a6b006e 0x6649686d710e6 0x21cc3e18be51259 0x129400c402f8dae) (w 0x2546914019805e 0x6400885871252 0x1fb401780b31ba6 0x29ac34a84a5006e))))) (q (q (q (q (w 0x21ec41588730f86 0x21e44f9859b151a 0x24dc36b88711462 0xf449c88dd0016) (w 0x2bc4004892f001a 0x25fa008c00b0012 0x1f0c5648bbd0412 0x1b5c43989370033)) (q (w 0xa5c006803d094a 0x2c008802511ba 0x57c12481f2805f 0x5c40cb8b35056a) (w 0x5448386c11932 0xc6c3d78969025a 0x1be43af8763008e 0xec5de83fb19ba))) (q (q (w 0x271443c89f30a3a 0x29ac01b800110e2 0x21cc3e187870b36 0x17d446e82970dae) (w 0x401589808003 0xa5c01e84a50032 0x1b5c439801111ba 0x24dc004800d005e)) (q (w 0x940ae40018016 0x25f428e8b5b1316 0x4414b8001131e 0x60058009001a) (w 0x1f2004c00b0c8d 0x2c06e400d8016 0x5600588548023 0x89a00cc00b1fd5)))) (q (q (q (w 0x2c06d402b8016 0xd600580d4805f 0xbca01dc00b0705 0x2c265403d8016) (w 0x11e00583ec807f 0x8aa024c00b1b45 0x2c003404b8016 0x2e027835e800f)) (q (w 0x684043819b041d 0x75471c875a809f 0x176026892880b3 0x37c2030c4890155) (w 0x14744a9406786b6 0x1d61928de680e3 0x3e42c240318062 0x46203eca97188e))) (q (q (w 0x7fc0a740818342 0x1bd42918952810b 0x14000408b977a 0x161478001836a) (w 0x24e449681270da9 0x2047c92f121e 0x23c02140918d9e 0x45c02d8062811f)) (q (w 0x16e24985231b82 0x18e00286e91b85 0x1a204ac5370655 0xb44493405b80b6) (w 0x2444878c950166 0x1f0c4f98a31006e 0x21cc43c887114d6 0x24e4497859b0dae)))))) (q (q (q (q (q (w 0x351c483409d8086 0x2a601b832a814b 0x6445a840ab800a 0x2d4205dc2971592) (w 0x24404e8297007a 0x10c04e80251592 0x1f0c16e8eba818f 0x2562064c6d710e6)) (q (w 0x32414b40cd808a 0x10c04880c7013a 0x1acc4368274813b 0x176433684c11dda) (w 0x1f0c7da8613017e 0x27404886d910e6 0x2ea05fc1fb0022 0x17a05dc0bf004a))) (q (q (w 0x17e00081ab05be 0x2fe2ec81a102a5 0xf437a8613016d 0x24402f866d017e) (w 0x12442398082816f 0xc8c4948927192a 0x1b644388a31121e 0xaf449c8655020e)) (q (w 0x1f0c02a80b71592 0x2ec04886d910e6 0x3d8c01c4055813a 0x1bc04940839efa) (w 0x3bbc08483bf0106 0x13dc175801707ee 0x20e00084890bb2 0x60420284430011)))) (q (q (q (w 0x122427b82eb002e 0x1540fd40098002 0x15601e86f4802f 0x122400b872900e5) (w 0x1e200bc09d0176 0x24547f18657076e 0x24744898ebf11ea 0x1f0c51b83d31246)) (q (w 0x1ce00b86d910e6 0x2743338aad0149 0x271451888730f86 0x6203cc16710e2) (w 0x2967da80938c46 0x1b5c43987c31d76 0x2de04880170332 0x2ee00082df0169))) (q (q (w 0x188c05fc0171265 0x24a40288926818f 0xf4c48783231182 0x1bdc0838fb50b02) (w 0x1b5c43987c316a2 0x2ec06380bf1272 0x146048809d016e 0x2de04880170191)) (q (w 0x2ab401d405180a2 0x1f0c51889c51d76 0x243c36b887310e2 0x14400b81991272) (w 0xee04e83c30122 0xf0c01d80790dad 0x24404e8051002e 0x1cc5198938802f))))) (q (q (q (q (w 0x1447da858111ee 0x5c36b88730f86 0x24b200bc0c70122 0x2dc14b403b9d02) (w 0x5b42ea4017802e 0xa5c26081fa80a3 0x1ec7da4073813a 0x664008c2970022)) (q (w 0x1cc36b88730f86 0x29f203cc09d0122 0x1b5c4388a31052e 0x440d0818480f7) (w 0x1b5c43987c30122 0x182469f81db00e6 0x2743368079002e 0x18243058d3f00a2))) (q (q (w 0x27403980170cda 0xb84452405180f2 0x5a440182ab197a 0x35bc665802300ae) (w 0x249c46083930ef6 0x418d8323124a 0x2fb403d80f7121e 0x24404e80110b02)) (q (w 0x29ac51b88790fea 0x14430986f70d2a 0x1cc36b88730f86 0x6640524011802e) (w 0x80c00040238122 0x24a4181805280a3 0x34546958107124e 0x29ac75c89330dee)))) (q (q (q (w 0x1f0c75d88711462 0x243c49c86d710e6 0x1f0c75d80230122 0x4414b86d710e6) (w 0x8e29180708023 0x24ec4af80af129d 0x15e00280bc80a7 0x1c6488874b1225)) (q (w 0x28dc2d5805b124d 0x1f0c048807110e2 0x4400b86d710e6 0x16e57e8c108023) (w 0x2494039c5ad124d 0x1e65648a6b1262 0x4400b8091148a 0x5fc05040118086))) (q (q (w 0x28fc3978f810036 0x5e00082df0356 0x249a03dcc510161 0x13636a892d009a) (w 0x1f0c5188031121d 0x66436a887310e2 0xc60478939125e 0x16ac64a83b70165)) (q (w 0x1f0c4878929124e 0x21c44f98a31146e 0x24e436a887310f2 0x10c0488031125e) (w 0x23e08a813c8063 0x14c03685ab00b1 0x1d4034894f1276 0x1b5443988710f86))))))) (q (q (q (q (q (q (w 0xc42de869500e2 0x166051800080a7 0x7e646801f1741 0x44164805903a2) (w 0x3dda02cc0010062 0x1a62ed81ab1072 0x1b3c026406d8002 0x16402189291272)) (q (w 0x4fc19e40718002 0xb242ec80d302a6 0x6c40f7806e80eb 0x1dc161806b17da) (w 0xcf404d814b0132 0x21cc03c866d0336 0x1d400e80530daa 0x24402180ad1272))) (q (q (w 0x164036807103a2 0x400882c90062 0x14e55b808a803b 0x2200ec01d011d) (w 0x176c55e808317da 0xb6c45440098002 0x14403c4059918a 0x10c028c6d510e6)) (q (w 0xc439780c50122 0x2d2018c08f003a 0xb400e807f0592 0xba035c0110062) (w 0x14478a816919f6 0x1ac00d801703be 0x17e409d836d049e 0x6ac7bb8a3f1ffe)))) (q (q (q (w 0xb400e82c900fe 0x404880110062 0x395c068890e802f 0x296c3e18a311022) (w 0x1b54248887310e2 0x249c49980431252 0x7c00e89390122 0x5c7e281d10592)) (q (w 0x14a008c0010022 0x2adc0aa40179592 0x2adc02a401b9592 0x188c00fc091003b) (w 0x23414b402f9266 0x4401280490086 0x10c0178091124e 0x17c2008c011052e))) (q (q (w 0x18a017c32b043a 0x7f2018ca370f86 0x365409c86350a32 0x1f0c008831b0662) (w 0x12600086d510e6 0x21c18983451565 0x12484080518022 0x15636a88711462)) (q (w 0x84c3af80411c7d 0xedc3178d77163e 0x25bc0238341007e 0x21cc51b87c300aa) (w 0x249c00280ad0daa 0x4367847900be 0x1063c98000807f 0x156024877500c9))))) (q (q (q (q (w 0x4404386cf007e 0x21cc3e1843d0002 0x14201fc0410daa 0x1cc01540498092) (w 0x29ac3e182bd0e76 0x18e56486d510e6 0xfc04889390092 0x440438054807f)) (q (w 0x250c0ac8d2680ab 0x2b94181817b128a 0x1ec04f8b1d006e 0xaf40838a6b1712) (w 0x360436a88730f86 0x1a2032c0051592 0x13c032800105d6 0x1b3c2c081bd0262))) (q (q (w 0x1960008011007e 0x240cc819b00c1 0x5841254009807e 0x53c030c1c10102) (w 0x1a600088bf010e 0x3632035c0e70161 0x51410e88f90186 0x17c41c9838d095a)) (q (w 0x360408381e30606 0x1ac036c0050a6a 0x21cc53587c3057a 0x16040de8d810daa) (w 0x440348ac90d9e 0xfc03280090002 0x11449340098086 0x116048803f815a)))) (q (q (q (w 0x3e0a004c0430012 0x41708c8d02d6 0x17602e892c80cb 0x24436a892700ca) (w 0xd6c08e40658022 0x2b2401d406f82a6 0xee7e2892700aa 0x4417d89dd0151)) (q (w 0x142ce86f5020e 0x244032803a80e3 0x1764037403b8012 0x24e4022803a80cb) (w 0x1be04283168077 0x182032c0650001 0xbec0544061810e 0x21cc53587c30022))) (q (q (w 0x2b246c08b890daa 0x41c0358535000a 0x440278ac91b02 0x1b544398a6b0b02) (w 0xaf418d805080e7 0x1f0c03980519b2a 0x19449c86d510e6 0x19600880910076)) (q (w 0x252030c0610001 0x249c4ee8d81006e 0x14640308ac91712 0x29ac3e1801105f6) (w 0x147e286d910e6 0x21c0378060806f 0x3654037c2bd0636 0x21cc3e18011006e)))))) (q (q (q (q (q (w 0x24c201bcfc50db2 0x1954038cac900e2 0x4428c80611592 0x1b6443987c314d6) (w 0x184c05c40739f8a 0xdc03986f5057a 0x1b6443987c30122 0xec00480651f8a)) (q (w 0x1f0c0284037808a 0xba028c6d510e6 0x14d4002801105f6 0x2b2437b810700d6) (w 0x16040088051009e 0x1b5443987c314d6 0xbc027805a805f 0x24436a887314d6))) (q (q (w 0x11401b803b0022 0x1cc0378a4e806f 0x1b5c43987c30022 0xdc01d803f1f8a) (w 0x2602180910012 0x24012801b052d 0x2400887650086 0x6e17080008013)) (q (w 0x201bc2df0001 0x3ddc000403b865e 0x13e51f8000807f 0x2028c0050655) (w 0x140bd4065823a 0x6053800080df 0x25a039c00503c5 0xa5c6db4005800a)))) (q (q (q (w 0x246db40758012 0x1dc005801680ef 0x34008809100ea 0x10a43a2400b8012) (w 0x3f43c582210a0e 0x2a5c03e86f90932 0xbec28e804b177a 0x170200bc0090022)) (q (w 0x12e1ae8ddb00ca 0x1f8c408882b002d 0x21c443d82370f86 0x2436a805310e6) (w 0x2e04880750016 0x32341a2835d0279 0x19200bc01b0022 0x9c339401b86b6))) (q (q (w 0x1343cc40538c26 0x21cc3e180530dea 0x3402589390daa 0x6c04880170012) (w 0x100200dc0110016 0x1b546ca88710636 0x44006804b1272 0x6c00980230012)) (q (w 0x1b52006c091002e 0x244004803500ba 0x19cc6be8093025e 0x44048800b0c26) (w 0x4e00482971272 0x406c81bb062d 0x360410286830636 0x3b40318001825e))))) (q (q (q (q (w 0x24400980110016 0x3e9c67580ca802f 0x8143418ea50182 0xc6c349812f0066) (w 0x1f0c51886f7161e 0x3f1436b887310e2 0x44006800b002e 0x6400982971272)) (q (w 0x249a005c0910012 0x21c45188ba90452 0x2db400587990daa 0xa5c49c8091001a) (w 0x2e022801315aa 0x188c066400d8332 0x2440068009015a 0x4c00f800c8027))) (q (q (w 0x4e0048eb8801b 0x1d2004c0091265 0x5e0098091003a 0x2c01f83590101) (w 0x24a200bc0170022 0xe4c07d400d801a 0x1440398e490432 0x160400882fb11ee)) (q (w 0x360c2328a6b0016 0x1f0c0e38d81146e 0x20445188e5710e6 0x3424886d510e2) (w 0x4c00480411272 0x4e00b81bd052e 0x343408d865b04b9 0x2304028862704ca)))) (q (q (q (w 0x2c2c0801105f6 0x119443c885f14d6 0x71c6c08a371b06 0x28c472b88730f86) (w 0x1b5443888110922 0x1040048013001a 0xa5c00486231272 0x2e02b88c48013)) (q (w 0x2602180450011 0x24bc5468e650051 0xbec49c88a51252 0x24a404480090022) (w 0x28c44088009114a 0x1b5443c887113e6 0x8842198030801b 0x1b546ca883510e6))) (q (q (w 0x124c291801105f6 0x21cc3e185230dea 0x14d405540138daa 0x29ac3e182bd0a6e) (w 0xbec36a8d8110e6 0x5e5c48ac90022 0x1a402a857d025d 0x660088091010e)) (q (w 0x24400dc013124d 0x6603f8019003b 0x4403480491271 0x1fc00c800d0122) (w 0x24400b8926801b 0xa5a006c00d002f 0x122006c00d003a 0xc5a00cc9390122))))))))) (q (q (q (q (q (w 0x6200ec03b03fe 0x7e048801b0332 0x64030801d029d 0xa200cc011010e) (w 0x20440c78e650112 0x25544a789f31462 0x21c4454895f18a2 0xbec36a801310f2)) (q (w 0x7c00c80090022 0x5e00b807f0122 0x2aa00ec9dd00a1 0x2b2437b801105f6) (w 0x14a42938b89004a 0x1f0c535829716a2 0x1c61a86d710e6 0x2b2400680090022))) (q (q (w 0x1e75c8017004a 0x2304497897700a1 0x149c294801105f6 0x7440038b510dee) (w 0x1b544398a6b0f86 0x5c14b800d0012 0x360108050800f 0x5e048801b0031)) (q (w 0x21cc3e18a6b00e2 0x17c6c08009203a 0x6600b8ac9000e 0x36460800d1261) (w 0x1fdc001815703e9 0x8744ee875b00de 0xac0238e410b3a 0x1b2001c1071592)))) (q (q (q (w 0x1ac00c805b005e 0x1da40de80030b02 0x21cc3e182bd14d6 0x2b240488d810daa) (w 0x8400e4019802e 0xbec01580030b3a 0x41c53587690022 0x1b5443987c3057a)) (q (w 0x5c56480911b02 0x1ac29a800c803b 0xbec00c801d0b02 0xaf40838a6b0022) (w 0x360436a88730f86 0xf400b8ac90122 0x1b5443987c3057a 0x1c4a006c0170122))) (q (q (w 0xe41e48f990c96 0xfc1208067068a 0x28c40088037009e 0x5e00386d510e2) (w 0x1c00882a900a5 0x1c00880010033 0x256400288fa8003 0x16f4000801312be)) (q (w 0x6f400680070122 0x600b8009005a 0x29ac3b481990005 0x1f0c15e800d204e) (w 0xf404886d510e6 0x21cc3e18001057a 0x60de80910daa 0xd6c1208d890071))))) (q (q (q (w 0x6ac0088037007e 0x1604080928007 0xc43888110b8d 0x24400486d50002) (w 0x6bc3084001800e 0x4bc34182050eea 0x3400c8d810636 0x3652001c0070022)) (q (w 0xd6c189831b000a 0x184c0298d7d01de 0x432002c011000e 0x116c23180150886) (w 0x97c2e0802702e6 0x5600880090fae 0x97c00a80cb07b1 0x20200ac0110fae))) (q (q (w 0xc6c00a819b03a6 0x4400380051b02 0x1400485c6800b 0x21c4408800d0006) (w 0xe00080910daa 0x1644af800b12b1 0x2404880030026 0x3a000c001001a)) (q (w 0x636a8001001a 0x244000801b052d 0x1b50086 0x0) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H3 := by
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
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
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
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z953 := (m.upC 19 0 [18, 17, 27] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1314 := (m.upC 25 1 [29, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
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
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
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
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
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
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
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
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2159 := (m.upC 41 1 [43, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2250 := (m.upC 43 1 [42, 41, 47] (by decide))
  have Z2251 := (m.upC 43 1 [42, 41, 35] (by decide))
  have Z2253 := (m.upC 43 1 [42, 41, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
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
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3076 := (m.lowC 59 0 [58, 57, 51, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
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
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3701 := (m.bitC 40 2 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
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
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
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
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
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
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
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
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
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
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h44 h50 h52 h58 h59 h61 h64 h96 h111 h114 h122 h123 h125
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u47 := (R u111 Z2382 111)
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have good : Claims4 f s2451806 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3690,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1041,Z1849,(R Z2724 u61 61)⟩,⟨⟨Z474,Z3868,Z474,Z474⟩,(R u57 Z1225 57),Z2045,Z2844⟩,⟨⟨(R u6 Z647 6),Z4069,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1434,Z2274,(R u122 Z3197 122)⟩,⟨⟨Z882,Z4143,Z882,Z882⟩,(R u65 Z1679 65),Z2435,Z3432⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3746,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1077 6),(R Z1900 u69 69),Z2762⟩,⟨⟨Z516,Z4017,Z516,Z516⟩,(R Z1294 u58 58),(R u57 Z2083 57),Z2891⟩,⟨⟨(R u7 Z688 7),Z4088,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1488,Z2334,Z3292⟩,⟨⟨Z925,Z4165,Z925,Z925⟩,(R (R Z1742 u66 66) u114 114),(R u57 (R u50 Z2497 50) 57),Z3508⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3789,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1122 7),(R u70 Z1949 70),(R Z2800 u114 114)⟩,⟨⟨Z561,(R (R Z4035 u32 32) u96 96),Z561,Z561⟩,(R (R Z1371 u89 89) u123 123),Z2161,(R u57 Z2928 57)⟩,⟨⟨Z739,Z4105,Z739,Z739⟩,(R Z1531 u96 96),Z2358,Z3321⟩,⟨Z953,Z1778,(R (R Z2616 u52 52) u59 59),Z3570⟩⟩,⟨⟨⟨Z433,Z3830,Z433,Z433⟩,Z1163,(R u71 Z2000 71),Z2821⟩,⟨⟨Z609,Z4052,Z609,Z609⟩,Z1404,Z2253,(R u122 Z3090 122)⟩,⟨⟨(R u65 Z821 65),Z4123,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1576,(R u111 Z2413 111),Z3376⟩,⟨Z999,Z1826,Z2683,Z3613⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3708,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1051 u69 69),Z1860,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z484,Z3876,Z484,Z484⟩,(R u57 Z1232 57),Z2054,Z2849⟩,⟨⟨(R u70 Z661 70),Z4074,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1453 u61 61),(R (R Z2299 u47 47) u61 61),Z3211⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4153,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1698,(R (R Z2461 u44 44) u64 64),Z3445⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3760,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1093 70),(R u6 Z1915 6),Z2767⟩,⟨⟨(R Z525 u67 67),Z4021,(R Z525 u67 67),(R Z525 u67 67)⟩,(R u122 Z1314 122),Z2124,Z2900⟩,⟨⟨(R u7 Z700 7),(R (R Z4092 u32 32) u96 96),(R u7 Z700 7),(R u7 Z700 7)⟩,Z1500,Z2339,Z3298⟩,⟨Z931,Z1746,(R u57 Z2505 57),Z3515⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3810,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1130 7),Z1958,(R Z2805 u114 114)⟩,⟨⟨Z574,Z4039,Z574,Z574⟩,Z1375,Z2170,(R u122 (R u121 Z2976 121) 122)⟩,⟨⟨Z766,Z4110,Z766,Z766⟩,Z1546,Z2362,Z3331⟩,⟨(R Z977 u52 52),Z1789,Z2630,Z3578⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3839,(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R Z1187 u8 8) u32 32),Z2011,Z2830⟩,⟨⟨Z616,Z4057,Z616,Z616⟩,Z1411,Z2257,(R u122 Z3094 122)⟩,⟨⟨Z845,Z4128,Z845,Z845⟩,(R Z1582 u96 96),(R u111 Z2418 111),Z3384⟩,⟨Z1003,Z1831,Z2693,Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3716,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1057,Z1881,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R Z495 u3 3),Z3880,(R Z495 u3 3),(R Z495 u3 3)⟩,Z1271,(R u57 Z2067 57),Z2857⟩,⟨⟨(R u70 Z670 70),Z4078,(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1476 u89 89) u125 125),(R u111 Z2306 111),(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨⟨Z905,Z4157,Z905,Z905⟩,(R u50 Z1705 50),(R u111 Z2467 111),Z3472⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3776,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1100 70),(R u6 Z1923 6),Z2777⟩,⟨⟨Z538,Z4027,Z538,Z538⟩,Z1334,(R (R Z2140 u44 44) u58 58),Z2906⟩,⟨⟨(R u71 Z720 71),(R (R Z4097 u32 32) u96 96),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1513,Z2343,(R Z3313 u96 96)⟩,⟨Z939,Z1754,(R u50 Z2551 50),Z3545⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3817,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1146 71),(R u7 Z1971 7),Z2809⟩,⟨⟨Z578,Z4044,Z578,Z578⟩,Z1384,(R (R Z2194 u44 44) u59 59),(R u122 (R Z2998 u114 114) 122)⟩,⟨⟨(R (R Z789 u72 72) u96 96),Z4114,(R (R Z789 u72 72) u96 96),(R (R Z789 u72 72) u96 96)⟩,Z1552,Z2371,Z3339⟩,⟨Z986,(R Z1798 u67 67),(R (R Z2644 u113 113) u123 123),Z3591⟩⟩,⟨⟨⟨Z451,Z3858,Z451,Z451⟩,Z1196,Z2023,Z2835⟩,⟨⟨Z625,Z4061,Z625,Z625⟩,(R Z1422 u96 96),Z2262,Z3158⟩,⟨⟨(R u50 Z854 50),Z4132,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1640,(R u111 Z2422 111),Z3390⟩,⟨(R Z1027 u5 5),Z1837,(R Z2697 u114 114),Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3722,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1071 6),Z1889,(R u50 Z2758 50)⟩,⟨⟨Z506,Z3884,Z506,Z506⟩,Z1277,(R u57 Z2076 57),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u70 Z677 70),Z4084,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1480 u89 89) u125 125),Z2329,(R u111 Z3247 111)⟩,⟨⟨Z916,Z4161,Z916,Z916⟩,Z1720,Z2487,Z3491⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3783,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,Z1110,(R u70 Z1938 70),Z2787⟩,⟨⟨Z556,Z4031,Z556,Z556⟩,(R Z1346 u59 59),(R u122 Z2155 122),Z2910⟩,⟨⟨(R u111 (R u71 Z727 71) 111),(R (R Z4101 u32 32) u96 96),(R u111 (R u71 Z727 71) 111),(R u111 (R u71 Z727 71) 111)⟩,Z1526,Z2351,Z3317⟩,⟨(R Z948 u67 67),(R Z1769 u3 3),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3564⟩⟩,⟨⟨⟨Z424,Z3826,Z424,Z424⟩,(R u71 Z1153 71),(R u71 Z1991 71),Z2814⟩,⟨⟨Z596,Z4048,Z596,Z596⟩,Z1391,(R u111 Z2214 111),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z800 1),Z4119,(R u1 Z800 1),(R u1 Z800 1)⟩,Z1571,(R u111 Z2409 111),Z3353⟩,⟨Z992,(R (R Z1820 u44 44) u52 52),Z2679,Z3602⟩⟩,⟨⟨⟨Z460,Z3862,Z460,Z460⟩,(R (R Z1214 u72 72) u96 96),(R Z2034 u8 8),Z2839⟩,⟨⟨(R u6 Z635 6),Z4065,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1427 u96 96),Z2268,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u50 Z863 50),Z4138,(R u50 Z863 50),(R u50 Z863 50)⟩,(R u1 Z1653 1),(R u111 Z2430 111),Z3417⟩,⟨Z1034,Z1843,Z2712,Z3663⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3696,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1043,Z1850,(R Z2725 u61 61)⟩,⟨⟨Z477,Z3873,Z477,Z477⟩,(R u57 Z1226 57),Z2048,Z2845⟩,⟨⟨(R u6 Z650 6),Z4071,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1440,Z2276,(R u122 Z3202 122)⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4144,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,(R (R Z1687 u105 105) u113 113),(R (R (R Z2456 u44 44) u47 47) u64 64),Z3437⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3756,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1086 70),(R Z1901 u69 69),(R u50 Z2764 50)⟩,⟨⟨Z519,Z4018,Z519,Z519⟩,(R Z1295 u58 58),Z2086,Z2896⟩,⟨⟨(R u7 Z691 7),Z4089,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1490,Z2335,Z3293⟩,⟨⟨Z926,Z4166,Z926,Z926⟩,(R (R Z1743 u66 66) u114 114),(R u57 Z2499 57),Z3509⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3801,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1124 7),(R u70 Z1950 70),(R Z2801 u114 114)⟩,⟨⟨Z562,Z4036,Z562,Z562⟩,(R (R Z1372 u89 89) u123 123),(R u122 Z2162 122),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z746,Z4107,Z746,Z746⟩,(R Z1533 u96 96),Z2359,Z3325⟩,⟨(R Z973 u52 52),Z1780,(R (R Z2618 u52 52) u59 59),Z3572⟩⟩,⟨⟨⟨Z434,Z3833,Z434,Z434⟩,Z1170,(R u111 (R u71 Z2002 71) 111),Z2823⟩,⟨⟨Z610,Z4053,Z610,Z610⟩,Z1405,Z2254,(R u122 Z3091 122)⟩,⟨⟨(R u65 Z824 65),Z4124,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1578,(R u111 Z2414 111),Z3378⟩,⟨Z1000,Z1828,Z2690,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3710,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1053 u69 69),Z1869,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z487,Z3877,Z487,Z487⟩,(R u57 Z1234 57),(R Z2059 u72 72),Z2850⟩,⟨⟨(R u70 Z664 70),Z4075,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1457,(R (R Z2300 u47 47) u61 61),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨Z898,Z4154,Z898,Z898⟩,(R u50 Z1699 50),(R u111 Z2463 111),Z3446⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3762,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1095 70),(R u6 Z1918 6),Z2768⟩,⟨⟨(R Z526 u67 67),Z4023,(R Z526 u67 67),(R Z526 u67 67)⟩,(R Z1316 u89 89),Z2126,Z2902⟩,⟨⟨(R u7 Z703 7),(R (R Z4093 u32 32) u96 96),(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1502 u32 32),Z2340,Z3304⟩,⟨Z933,Z1748,(R u57 Z2506 57),Z3517⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3811,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u71 Z1139 71),(R u7 Z1962 7),Z2806⟩,⟨⟨Z575,Z4040,Z575,Z575⟩,Z1377,Z2185,(R u122 (R u121 Z2978 121) 122)⟩,⟨⟨Z772,Z4111,Z772,Z772⟩,Z1547,Z2363,Z3333⟩,⟨Z981,(R Z1794 u67 67),Z2639,Z3579⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3840,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1189 u8 8) u32 32),Z2016,Z2832⟩,⟨⟨Z618,Z4058,Z618,Z618⟩,Z1415,Z2258,Z3096⟩,⟨⟨Z847,Z4129,Z847,Z847⟩,(R Z1583 u96 96),(R u111 Z2419 111),Z3385⟩,⟨Z1004,Z1832,(R Z2694 u114 114),Z3641⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3718,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1063 6),Z1883,Z2753⟩,⟨⟨Z501,Z3881,Z501,Z501⟩,Z1272,(R u57 Z2070 57),Z2858⟩,⟨⟨(R u70 Z673 70),Z4079,(R u70 Z673 70),(R u70 Z673 70)⟩,(R (R Z1477 u89 89) u125 125),Z2311,(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨⟨Z907,Z4158,Z907,Z907⟩,(R u50 Z1707 50),(R u111 Z2469 111),Z3477⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3778,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1102 70),(R u6 Z1924 6),Z2781⟩,⟨⟨Z548,Z4028,Z548,Z548⟩,Z1336,(R (R Z2141 u44 44) u58 58),Z2907⟩,⟨⟨(R u111 (R u71 Z721 71) 111),(R (R Z4098 u32 32) u96 96),(R u111 (R u71 Z721 71) 111),(R u111 (R u71 Z721 71) 111)⟩,Z1516,Z2345,(R Z3314 u96 96)⟩,⟨Z942,Z1760,(R u50 Z2560 50),Z3546⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3818,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1148 71),(R u7 Z1974 7),Z2811⟩,⟨⟨Z579,Z4045,Z579,Z579⟩,Z1385,(R (R (R Z2195 u44 44) u47 47) u59 59),Z3052⟩,⟨⟨(R (R Z790 u72 72) u96 96),Z4115,(R (R Z790 u72 72) u96 96),(R (R Z790 u72 72) u96 96)⟩,Z1553,Z2379,Z3341⟩,⟨Z987,Z1799,(R Z2645 u123 123),Z3593⟩⟩,⟨⟨⟨Z453,Z3859,Z453,Z453⟩,Z1202,Z2025,Z2836⟩,⟨⟨(R Z627 u69 69),Z4062,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1423 u96 96),Z2264,Z3178⟩,⟨⟨Z856,Z4135,Z856,Z856⟩,(R u1 Z1644 1),(R u111 Z2424 111),Z3408⟩,⟨(R Z1028 u5 5),Z1838,(R Z2699 u114 114),Z3653⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3733,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1073 6),Z1890,(R u50 Z2759 50)⟩,⟨⟨Z507,Z3885,Z507,Z507⟩,(R Z1291 u58 58),(R u57 Z2078 57),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u70 Z679 70),Z4085,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1481,Z2330,(R u111 Z3257 111)⟩,⟨⟨(R Z919 u3 3),Z4162,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1721,(R u57 (R u50 Z2490 50) 57),Z3500⟩⟩,⟨⟨⟨Z368,Z3784,Z368,Z368⟩,(R u7 Z1116 7),(R u70 Z1941 70),Z2788⟩,⟨⟨Z558,Z4032,Z558,Z558⟩,Z1354,(R u122 Z2157 122),Z2911⟩,⟨⟨(R u71 Z729 71),Z4102,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1528 u96 96),Z2354,Z3318⟩,⟨(R Z950 u67 67),Z1773,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3566⟩⟩,⟨⟨⟨Z425,Z3827,Z425,Z425⟩,(R u71 Z1155 71),(R u111 (R u71 Z1993 71) 111),Z2815⟩,⟨⟨Z599,Z4049,Z599,Z599⟩,Z1395,(R (R Z2220 u105 105) u123 123),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u1 Z804 1),Z4120,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1572,(R u111 Z2410 111),Z3372⟩,⟨Z993,(R (R Z1823 u44 44) u52 52),Z2680,Z3606⟩⟩,⟨⟨⟨Z463,Z3863,Z463,Z463⟩,(R (R Z1215 u72 72) u96 96),(R Z2035 u8 8),Z2840⟩,⟨⟨(R u6 Z638 6),Z4066,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1428,Z2269,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z866 u2 2),Z4139,(R Z866 u2 2),(R Z866 u2 2)⟩,(R u1 Z1659 1),(R u111 Z2432 111),Z3425⟩,⟨Z1035,Z1846,Z2713,Z3666⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3701,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1045,Z1851,(R Z2726 u61 61)⟩,⟨⟨Z480,Z3874,Z480,Z480⟩,(R u57 Z1229 57),Z2049,Z2846⟩,⟨⟨(R u6 Z651 6),Z4072,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1450 u61 61),Z2283,(R u122 Z3203 122)⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4145,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1693,(R (R (R Z2458 u44 44) u47 47) u64 64),Z3441⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3758,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1089 70),Z1905,(R u50 Z2765 50)⟩,⟨⟨(R Z521 u67 67),(R (R Z4019 u32 32) u96 96),(R Z521 u67 67),(R Z521 u67 67)⟩,(R u122 Z1308 122),Z2117,Z2897⟩,⟨⟨(R u7 Z694 7),(R (R Z4090 u32 32) u96 96),(R u7 Z694 7),(R u7 Z694 7)⟩,Z1491,Z2336,Z3295⟩,⟨⟨Z928,Z4167,Z928,Z928⟩,(R (R Z1744 u66 66) u114 114),(R u57 Z2502 57),Z3510⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3803,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1127 7),(R u70 Z1951 70),(R Z2802 u114 114)⟩,⟨⟨Z567,Z4037,Z567,Z567⟩,(R Z1373 u123 123),(R u122 Z2163 122),(R u122 (R u121 Z2973 121) 122)⟩,⟨⟨(R (R Z760 u8 8) u32 32),Z4108,(R (R Z760 u8 8) u32 32),(R (R Z760 u8 8) u32 32)⟩,Z1534,Z2360,Z3327⟩,⟨(R Z974 u52 52),Z1784,Z2626,Z3574⟩⟩,⟨⟨⟨Z437,Z3835,Z437,Z437⟩,Z1176,(R u71 Z2003 71),Z2824⟩,⟨⟨Z612,Z4054,Z612,Z612⟩,Z1409,Z2255,(R u122 Z3092 122)⟩,⟨⟨(R u65 Z830 65),Z4126,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1579,(R u111 Z2415 111),Z3380⟩,⟨Z1001,Z1829,Z2691,Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3712,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1055 u69 69),(R Z1874 u5 5),(R Z2750 u125 125)⟩,⟨⟨Z490,Z3878,Z490,Z490⟩,(R u57 Z1235 57),(R Z2061 u72 72),Z2855⟩,⟨⟨(R u70 Z667 70),Z4076,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1462,(R (R Z2302 u47 47) u61 61),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z900,Z4155,Z900,Z900⟩,(R u50 Z1701 50),(R u111 Z2464 111),Z3469⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3763,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1097 70),(R u6 Z1920 6),(R u50 Z2770 50)⟩,⟨⟨Z527,Z4024,Z527,Z527⟩,Z1322,Z2135,Z2903⟩,⟨⟨(R u71 Z714 71),(R (R Z4094 u32 32) u96 96),(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1505 u32 32),Z2341,Z3307⟩,⟨Z935,Z1751,(R u50 Z2547 50),Z3519⟩⟩,⟨⟨⟨Z391,Z3813,Z391,Z391⟩,(R u71 Z1142 71),(R u7 Z1965 7),Z2807⟩,⟨⟨Z576,Z4042,Z576,Z576⟩,Z1378,(R (R (R Z2191 u44 44) u47 47) u59 59),(R u122 (R u121 Z2979 121) 122)⟩,⟨⟨Z778,Z4112,Z778,Z778⟩,Z1549,Z2365,Z3335⟩,⟨Z982,(R Z1795 u67 67),(R (R Z2641 u113 113) u123 123),Z3581⟩⟩,⟨⟨⟨Z448,Z3841,Z448,Z448⟩,Z1190,Z2019,Z2833⟩,⟨⟨Z619,Z4059,Z619,Z619⟩,Z1417,Z2259,Z3097⟩,⟨⟨(R u50 Z849 50),Z4130,(R u50 Z849 50),(R u50 Z849 50)⟩,(R Z1584 u96 96),(R u111 Z2420 111),Z3386⟩,⟨Z1022,Z1833,(R Z2695 u114 114),Z3644⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3719,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1067 6),Z1884,(R u50 Z2754 50)⟩,⟨⟨Z503,Z3882,Z503,Z503⟩,Z1274,(R u57 Z2072 57),Z2859⟩,⟨⟨(R u70 Z674 70),Z4080,(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1478 u125 125),(R u111 Z2317 111),(R u111 Z3245 111)⟩,⟨⟨Z911,Z4159,Z911,Z911⟩,(R u50 Z1710 50),(R u111 Z2470 111),Z3479⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3780,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1103 70),(R u6 Z1925 6),Z2782⟩,⟨⟨(R Z551 u44 44),Z4029,(R Z551 u44 44),(R Z551 u44 44)⟩,(R Z1344 u59 59),(R Z2142 u58 58),Z2908⟩,⟨⟨(R u71 Z723 71),(R (R Z4099 u32 32) u96 96),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1517,Z2346,(R Z3315 u96 96)⟩,⟨(R Z945 u67 67),Z1763,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3550⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3823,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1150 71),(R u7 Z1977 7),Z2812⟩,⟨⟨Z580,Z4046,Z580,Z580⟩,Z1389,(R (R Z2196 u47 47) u59 59),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z795 1),Z4117,(R u1 Z795 1),(R u1 Z795 1)⟩,(R Z1555 u32 32),Z2380,Z3351⟩,⟨Z990,Z1800,(R (R Z2646 u113 113) u123 123),Z3596⟩⟩,⟨⟨⟨Z454,Z3860,Z454,Z454⟩,(R (R Z1210 u72 72) u96 96),Z2028,Z2837⟩,⟨⟨(R Z628 u69 69),Z4063,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1424 u96 96),Z2266,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u50 Z858 50),Z4136,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u1 Z1647 1),(R u111 Z2425 111),Z3413⟩,⟨Z1031,Z1839,Z2700,Z3656⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3735,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1074 6),Z1892,(R u50 Z2760 50)⟩,⟨⟨Z510,Z4015,Z510,Z510⟩,(R Z1292 u58 58),(R u57 Z2080 57),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z682,Z4086,Z682,Z682⟩,Z1486,Z2332,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z921 u3 3),Z4163,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1724,(R u57 (R u50 Z2493 50) 57),Z3501⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3786,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1118 7),(R u70 Z1944 70),Z2793⟩,⟨⟨Z559,Z4033,Z559,Z559⟩,Z1365,(R u122 Z2159 122),(R u57 Z2926 57)⟩,⟨⟨(R u111 (R u71 Z730 71) 111),Z4103,(R u111 (R u71 Z730 71) 111),(R u111 (R u71 Z730 71) 111)⟩,(R Z1529 u96 96),Z2356,Z3319⟩,⟨Z951,Z1774,Z2594,Z3568⟩⟩,⟨⟨⟨Z427,Z3828,Z427,Z427⟩,(R u71 Z1156 71),(R u71 Z1997 71),Z2817⟩,⟨⟨(R Z601 u5 5),(R (R Z4050 u32 32) u96 96),(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1400 u32 32),Z2250,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u1 Z811 1),Z4121,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1573,(R u111 Z2411 111),Z3373⟩,⟨Z994,(R (R Z1824 u44 44) u52 52),Z2681,Z3610⟩⟩,⟨⟨⟨(R Z468 u66 66),Z3864,(R Z468 u66 66),(R Z468 u66 66)⟩,(R u57 Z1220 57),Z2042,Z2841⟩,⟨⟨(R u6 Z641 6),Z4067,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1430,Z2270,(R u122 Z3195 122)⟩,⟨⟨Z872,Z4141,Z872,Z872⟩,(R u65 Z1670 65),(R u111 Z2433 111),Z3427⟩,⟨Z1037,Z1847,(R Z2721 u61 61),Z3670⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3707,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1048,Z1852,Z2736⟩,⟨⟨Z481,Z3875,Z481,Z481⟩,(R u57 Z1231 57),Z2051,Z2847⟩,⟨⟨(R u6 Z653 6),Z4073,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1451 u61 61),(R (R Z2297 u47 47) u61 61),(R Z3208 u125 125)⟩,⟨⟨(R (R Z896 u66 66) u114 114),Z4146,(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,(R u50 Z1696 50),(R (R (R Z2460 u44 44) u47 47) u64 64),Z3443⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3759,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1091 70),(R u6 Z1912 6),(R u50 Z2766 50)⟩,⟨⟨(R Z522 u67 67),Z4020,(R Z522 u67 67),(R Z522 u67 67)⟩,(R u122 Z1313 122),Z2122,Z2899⟩,⟨⟨(R u7 Z697 7),(R (R Z4091 u32 32) u96 96),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1499,Z2337,Z3296⟩,⟨Z929,(R (R Z1745 u66 66) u114 114),(R u57 Z2503 57),Z3512⟩⟩,⟨⟨⟨(R u1 Z382 1),Z3805,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1129 7),Z1952,(R Z2804 u114 114)⟩,⟨⟨Z570,Z4038,Z570,Z570⟩,(R (R Z1374 u89 89) u123 123),(R Z2165 u105 105),(R u122 (R u121 Z2975 121) 122)⟩,⟨⟨(R (R Z763 u8 8) u32 32),Z4109,(R (R Z763 u8 8) u32 32),(R (R Z763 u8 8) u32 32)⟩,Z1545,Z2361,Z3328⟩,⟨(R Z975 u52 52),Z1786,Z2627,Z3575⟩⟩,⟨⟨⟨Z440,Z3837,Z440,Z440⟩,(R (R Z1184 u8 8) u32 32),(R u111 (R u71 Z2004 71) 111),Z2829⟩,⟨⟨Z613,Z4055,Z613,Z613⟩,Z1410,Z2256,(R u122 Z3093 122)⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4127,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R Z1581 u96 96),(R u111 Z2416 111),Z3382⟩,⟨Z1002,Z1830,Z2692,Z3633⟩⟩⟩,⟨⟨⟨⟨Z161,Z3713,Z161,Z161⟩,(R Z1056 u69 69),(R Z1875 u5 5),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z493,Z3879,Z493,Z493⟩,Z1269,(R Z2062 u72 72),Z2856⟩,⟨⟨(R u70 Z668 70),(R (R Z4077 u32 32) u96 96),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1468,(R u111 Z2304 111),(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨⟨Z902,Z4156,Z902,Z902⟩,Z1704,(R u111 Z2466 111),Z3470⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3775,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1099 70),(R u6 Z1921 6),(R u50 Z2771 50)⟩,⟨⟨Z528,Z4026,Z528,Z528⟩,Z1330,(R (R Z2138 u44 44) u58 58),Z2905⟩,⟨⟨(R u71 Z717 71),(R (R Z4096 u32 32) u96 96),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1512,Z2342,(R Z3312 u96 96)⟩,⟨Z937,Z1752,(R u50 Z2548 50),Z3524⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3816,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u71 Z1144 71),(R u7 Z1968 7),Z2808⟩,⟨⟨Z577,Z4043,Z577,Z577⟩,Z1379,(R (R (R Z2193 u44 44) u47 47) u59 59),(R u122 (R u121 Z2982 121) 122)⟩,⟨⟨(R (R Z786 u72 72) u96 96),Z4113,(R (R Z786 u72 72) u96 96),(R (R Z786 u72 72) u96 96)⟩,Z1550,Z2369,Z3337⟩,⟨Z983,(R Z1797 u67 67),(R (R Z2642 u113 113) u123 123),Z3589⟩⟩,⟨⟨⟨Z450,Z3854,Z450,Z450⟩,Z1193,Z2022,Z2834⟩,⟨⟨Z622,Z4060,Z622,Z622⟩,Z1421,Z2260,(R Z3103 u123 123)⟩,⟨⟨Z850,Z4131,Z850,Z850⟩,(R Z1585 u96 96),(R u111 Z2421 111),Z3388⟩,⟨(R Z1025 u5 5),Z1834,(R Z2696 u114 114),Z3651⟩⟩⟩,⟨⟨⟨⟨Z187,Z3721,Z187,Z187⟩,(R u6 Z1069 6),Z1886,Z2755⟩,⟨⟨Z504,Z3883,Z504,Z504⟩,Z1275,(R u57 Z2074 57),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨(R u70 Z676 70),Z4082,(R u70 Z676 70),(R u70 Z676 70)⟩,(R (R Z1479 u89 89) u125 125),(R (R Z2327 u105 105) u125 125),Z3246⟩,⟨⟨Z913,Z4160,Z913,Z913⟩,(R Z1715 u2 2),(R u111 Z2471 111),Z3488⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3782,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1105,(R u70 Z1935 70),Z2783⟩,⟨⟨Z555,Z4030,Z555,Z555⟩,(R Z1345 u59 59),(R (R Z2143 u44 44) u58 58),Z2909⟩,⟨⟨(R u71 Z726 71),(R (R Z4100 u32 32) u96 96),(R u71 Z726 71),(R u71 Z726 71)⟩,Z1525,Z2348,(R Z3316 u96 96)⟩,⟨(R Z947 u67 67),(R Z1768 u3 3),(R (R (R u50 Z2563 50) u52 52) u58 58),Z3563⟩⟩,⟨⟨⟨Z421,Z3824,Z421,Z421⟩,(R u71 Z1152 71),(R u71 Z1988 71),Z2813⟩,⟨⟨Z590,Z4047,Z590,Z590⟩,Z1390,(R u111 Z2201 111),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u1 Z798 1),Z4118,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1558 u32 32),Z2381,Z3352⟩,⟨Z991,Z1812,Z2678,Z3598⟩⟩,⟨⟨⟨Z459,Z3861,Z459,Z459⟩,(R (R Z1213 u72 72) u96 96),(R Z2033 u8 8),Z2838⟩,⟨⟨Z633,(R (R Z4064 u32 32) u96 96),Z633,Z633⟩,(R Z1426 u96 96),Z2267,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u50 Z860 50),Z4137,(R u50 Z860 50),(R u50 Z860 50)⟩,(R u1 Z1649 1),(R u111 Z2427 111),Z3415⟩,⟨Z1032,Z1841,Z2707,Z3661⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3737,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1076 6),Z1895,Z2761⟩,⟨⟨Z513,Z4016,Z513,Z513⟩,(R Z1293 u58 58),(R u57 Z2081 57),Z2890⟩,⟨⟨Z686,Z4087,Z686,Z686⟩,Z1487,Z2333,Z3291⟩,⟨⟨(R Z924 u3 3),Z4164,(R Z924 u3 3),(R Z924 u3 3)⟩,Z1730,(R u57 (R u50 Z2496 50) 57),Z3505⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3787,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1120 7),(R u70 Z1947 70),Z2794⟩,⟨⟨Z560,Z4034,Z560,Z560⟩,(R (R Z1370 u89 89) u123 123),(R u122 Z2160 122),(R u57 Z2927 57)⟩,⟨⟨(R u111 (R u71 Z732 71) 111),Z4104,(R u111 (R u71 Z732 71) 111),(R u111 (R u71 Z732 71) 111)⟩,(R Z1530 u96 96),Z2357,Z3320⟩,⟨Z952,Z1775,(R (R Z2615 u52 52) u59 59),Z3569⟩⟩,⟨⟨⟨Z431,Z3829,Z431,Z431⟩,Z1158,(R u111 (R u71 Z1999 71) 111),Z2820⟩,⟨⟨(R Z602 u5 5),Z4051,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1403,Z2251,(R u122 Z3089 122)⟩,⟨⟨Z814,Z4122,Z814,Z814⟩,Z1575,(R u111 Z2412 111),Z3375⟩,⟨Z998,(R (R Z1825 u44 44) u52 52),Z2682,Z3611⟩⟩,⟨⟨⟨(R Z472 u66 66),Z3866,(R Z472 u66 66),(R Z472 u66 66)⟩,(R u57 Z1223 57),Z2043,Z2843⟩,⟨⟨(R u6 Z642 6),Z4068,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1433,Z2272,(R u122 Z3196 122)⟩,⟨⟨Z873,Z4142,Z873,Z873⟩,(R u65 Z1673 65),(R u111 Z2434 111),Z3430⟩,⟨Z1039,Z1848,(R Z2722 u61 61),Z3689⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
