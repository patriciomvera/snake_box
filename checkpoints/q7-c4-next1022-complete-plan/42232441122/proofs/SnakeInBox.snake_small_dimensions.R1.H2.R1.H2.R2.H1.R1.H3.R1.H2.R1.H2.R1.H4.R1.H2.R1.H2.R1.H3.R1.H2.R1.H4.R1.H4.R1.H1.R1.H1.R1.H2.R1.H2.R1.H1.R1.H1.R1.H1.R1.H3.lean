import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1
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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3457393) (lf 286725) (lf 286725)) (lf 4228259887) (lf 119310502109321) (lf 1071986469458493610)) (node (node (lf 14295441557) (lf 1786001) (lf 14295441557) (lf 14295441557)) (lf 1396146674501730326) (lf 132505178595529) (lf 9445818463007429755056)) (node (node (lf 14832345243) (lf 14362820694) (lf 14832345243) (lf 14832345243)) (lf 855787295844221082) (lf 9150593986187843240136) (lf 3227913)) (node (lf 88858040197222780681601030) (lf 141300197744801) (lf 1585320401457250336) (lf 3490115))) (node (node (node (lf 110512261243017) (lf 3441021) (lf 110512261243017) (lf 110512261243017)) (lf 1450033) (lf 128656686547147) (lf 131957301805228)) (node (node (lf 12282175639) (lf 105563317338136) (lf 12282175639) (lf 12282175639)) (lf 35737953558553) (lf 51132995510293) (lf 140754200363224)) (node (node (lf 10805829783) (lf 17047224384) (lf 10805829783) (lf 10805829783)) (lf 103916399665325) (lf 53332555767885) (lf 3277077)) (node (lf 10920688686960707141640) (lf 46734412128323) (lf 9445746397716005126304) (lf 3178833))) (node (node (node (lf 1695889) (lf 14362001413) (lf 1695889) (lf 1695889)) (lf 132504104607913) (lf 15906611405) (lf 140203773485287)) (node (node (lf 10330428900450345598984) (lf 126455112319016) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 101717107974313) (lf 52232641372183) (lf 1153061708313116862)) (node (node (lf 53330676293657) (lf 17047388244) (lf 53330676293657) (lf 53330676293657)) (lf 106115691405471) (lf 995415378645057692) (lf 3375401)) (node (lf 8560118009301034123428) (lf 56630687899719) (lf 128108608643239) (lf 3195229))) (node (node (node (lf 1466517) (lf 16107044871) (lf 1466517) (lf 1466517)) (lf 1387141674337476628) (lf 16040714443) (lf 1657386792527724592)) (node (node (lf 120409073885339) (lf 136351522422836) (lf 120409073885339) (lf 120409073885339)) (lf 136902151184553) (lf 119311441764505) (lf 1157564758318907584)) (node (node (lf 3020234789) (lf 131956428636256) (lf 3020234789) (lf 3020234789)) (lf 1581121) (lf 122610245099679) (lf 3408183)) (node (lf 4094009381) (lf 1477224663142154308) (lf 136904835670185) (lf 3457381)))) (node (node (node (node (lf 172037) (lf 3375481) (lf 172037) (lf 172037)) (lf 7449600047) (lf 8560262142083443769540) (lf 925805)) (node (node (lf 99516339658901) (lf 15436226662) (lf 99516339658901) (lf 99516339658901)) (lf 105015642742935) (lf 132506252353741) (lf 15168323762)) (node (node (lf 12684861589) (lf 1917114) (lf 12684861589) (lf 12684861589)) (lf 1548349) (lf 9150593986187708924056) (lf 3260685)) (node (lf 127005338443943) (lf 141300197728417) (lf 123710025179345) (lf 3342661))) (node (node (node (lf 9887797121271134814212) (lf 3383707) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 62126769446953) (lf 7315529805) (lf 1648379043718676526)) (node (node (lf 118209782161559) (lf 126454038577176) (lf 118209782161559) (lf 118209782161559)) (lf 66524279136281) (lf 1531274456545656852) (lf 1153058409375531192)) (node (node (lf 12819095707) (lf 123158724870216) (lf 12819095707) (lf 12819095707)) (lf 864795044787683500) (lf 6510321693) (lf 3424537)) (node (lf 97318121824421) (lf 5704851525) (lf 15705358563) (lf 3375445))) (node (node (node (lf 113261375897744) (lf 1916933) (lf 113261375897744) (lf 113261375897744)) (lf 8855301943827497287824) (lf 6376005711) (lf 140203773485231)) (node (node (lf 101715094462601) (lf 17047027752) (lf 101715094462601) (lf 101715094462601)) (lf 106115288719513) (lf 1540282755446259734) (lf 141304358969569)) (node (node (lf 106113677893785) (lf 15705227350) (lf 106113677893785) (lf 106113677893785)) (lf 140200686117047) (lf 53332690001951) (lf 3506473)) (node (lf 8560118009301034107016) (lf 118211393167559) (lf 1044962122311188646) (lf 3277151))) (node (node (node (lf 1728663) (lf 11275477032) (lf 1728663) (lf 1728663)) (lf 103916265447573) (lf 8781650092566125297862) (lf 132507192074417)) (node (node (lf 14698373275) (lf 116560447045686) (lf 14698373275) (lf 14698373275)) (lf 9150449853405433594024) (lf 119311441666201) (lf 3195139)) (node (node (lf 99517413531813) (lf 131956831289446) (lf 99517413531813) (lf 99517413531813)) (lf 35738221944865) (lf 140202699579551) (lf 3522871)) (node (lf 11611234469) (lf 1477224663142137864) (lf 1117020816129196200) (lf 3408231)))) (node (node (node (node (lf 188423) (lf 3473785) (lf 188423) (lf 188423)) (lf 16040468655) (lf 8560262142083443769480) (lf 7584194605)) (node (node (lf 954862087519273109) (lf 16107315312) (lf 954862087519273109) (lf 954862087519273109)) (lf 855785096552431766) (lf 8855446076609772716176) (lf 25233924152)) (node (node (lf 1302559) (lf 109964048269376) (lf 1302559) (lf 1302559)) (lf 4362575917) (lf 121510733373595) (lf 3211535)) (node (lf 126455515512999) (lf 9445602264933595545760) (lf 123709890961617) (lf 3408201))) (node (node (node (lf 1417373) (lf 10200743941) (lf 1417373) (lf 1417373)) (lf 97318524526761) (lf 13758980293) (lf 140203907735787)) (node (node (lf 118209782210711) (lf 17046896664) (lf 118209782210711) (lf 118209782210711)) (lf 31339638497305) (lf 121510330671253) (lf 208914457788476)) (node (node (lf 14966841503) (lf 17047289928) (lf 14966841503) (lf 14966841503)) (lf 864795044384964764) (lf 123709890978005) (lf 3211553)) (node (lf 128105521160359) (lf 116561924391109) (lf 23891312676) (lf 3490133))) (node (node (node (lf 401425) (lf 1187847) (lf 401425) (lf 401425)) (lf 12550856883) (lf 7449862223) (lf 9372026984762097385646)) (node (node (lf 7969714099905612644488) (lf 109963242962996) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 136901614297241) (lf 999917878962176198) (lf 141304358772929)) (node (node (lf 8264866511433774596240) (lf 15034171488) (lf 8264866511433774596240) (lf 8264866511433774596240)) (lf 105015911309471) (lf 123710025195727) (lf 3326257)) (node (lf 129205167055019) (lf 117661570236615) (lf 132506789404873) (lf 3408225))) (node (node (node (lf 1220629) (lf 1523857) (lf 1220629) (lf 1220629)) (lf 828761849185206420) (lf 53331750395977) (lf 141303419314385)) (node (node (lf 4093911069) (lf 126456051843126) (lf 4093911069) (lf 4093911069)) (lf 105016045559979) (lf 123709622493337) (lf 3416479)) (node (node (lf 1368103) (lf 16644915320) (lf 1368103) (lf 1368103)) (lf 11806208974138999439392) (lf 9371954918370892693662) (lf 3350935)) (node (lf 12685025453) (lf 110514274869385) (lf 130307900334251) (lf 3539303)))) (node (node (node (node (lf 40134926082057) (lf 3219847) (lf 40134926082057) (lf 40134926082057)) (lf 12819226791) (lf 120410416455883) (lf 132507057873069)) (node (node (lf 47832447000599) (lf 92369177608216) (lf 47832447000599) (lf 47832447000599)) (lf 31339772813353) (lf 14698602707) (lf 141303956185305)) (node (node (lf 4228112407) (lf 126456722931776) (lf 4228112407) (lf 4228112407)) (lf 11658630518499183001628) (lf 999920078253801626) (lf 3326223)) (node (lf 22542605918217) (lf 4765294659) (lf 141302345375905) (lf 3539273))) (node (node (node (lf 647215) (lf 1523717) (lf 647215) (lf 647215)) (lf 132504104607919) (lf 14832771277) (lf 132507192058063)) (node (node (lf 18143619768329) (lf 105564391079976) (lf 18143619768329) (lf 18143619768329)) (lf 66524816023593) (lf 972894631594852500) (lf 140203773386943)) (node (node (lf 53330676293663) (lf 126458065109076) (lf 53330676293663) (lf 53330676293663)) (lf 1432179870104141854) (lf 121510733455517) (lf 3227941)) (node (lf 128105521160357) (lf 1630279) (lf 196819964190758) (lf 3424599))) (node (node (node (lf 1450129) (lf 14362001415) (lf 1450129) (lf 1450129)) (lf 33538930286629) (lf 14966989007) (lf 62129856716849)) (node (node (lf 7969822190145161560200) (lf 123157382692916) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 101716973658265) (lf 999917328870719638) (lf 141303419248833)) (node (node (lf 1351717) (lf 16644784248) (lf 1351717) (lf 1351717)) (lf 140200551833775) (lf 140202833862863) (lf 3473717)) (node (lf 1417261) (lf 1646665) (lf 128108608430249) (lf 3514795))) (node (node (node (lf 46732801187861) (lf 14227767313) (lf 46732801187861) (lf 46732801187861)) (lf 31339772698647) (lf 101553901283135817486237712) (lf 9445818464107210014896)) (node (node (lf 6241624093) (lf 17047142454) (lf 6241624093) (lf 6241624093)) (lf 105015911276715) (lf 136904298930377) (lf 3547567)) (node (node (lf 56628540153895) (lf 17047683192) (lf 56628540153895) (lf 56628540153895)) (lf 106115691389105) (lf 53332689952801) (lf 3473729)) (node (lf 15906349229) (lf 128106595147913) (lf 131407411765419) (lf 3342703))))) (node (node (node (node (node (lf 548899) (lf 3482023) (lf 548899) (lf 548899)) (lf 7449485359) (lf 128106595131529) (lf 1062978719843958954)) (node (node (lf 12147990677) (lf 15033171985) (lf 12147990677) (lf 12147990677)) (lf 11437260579666835849238) (lf 132506252353743) (lf 1859795)) (node (node (lf 10805813397) (lf 1786042) (lf 10805813397) (lf 10805813397)) (lf 855787295844155546) (lf 8265118743802991411352) (lf 3178765)) (node (lf 88859811084653856798556166) (lf 141300197728441) (lf 1585320401323032608) (lf 3178821))) (node (node (node (lf 92369178460297) (lf 3473789) (lf 92369178460297) (lf 92369178460297)) (lf 35737416622121) (lf 1679437) (lf 1957999)) (node (node (lf 14429659287) (lf 116558433779736) (lf 14429659287) (lf 14429659287)) (lf 66524816023607) (lf 186923151433796) (lf 140754200363192)) (node (node (lf 12819112095) (lf 116561655005256) (lf 12819112095) (lf 12819112095)) (lf 103916399665309) (lf 6510321749) (lf 3277079)) (node (lf 10920724715757726105608) (lf 5167947843) (lf 9445746397715736690848) (lf 3211601))) (node (node (node (lf 1433759) (lf 1785861) (lf 1433759) (lf 1433759)) (lf 7084346957107568115856) (lf 8707854109071898132676) (lf 131407411994831)) (node (node (lf 10330428900450345582600) (lf 15704850472) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 101717107974297) (lf 188022797295686) (lf 1153061708313116862)) (node (node (lf 87045020344130017658339344) (lf 14631485526) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 140200686117051) (lf 1008927826794610844) (lf 3408169)) (node (lf 8560081976655523119240) (lf 56630687883331) (lf 131407277777095) (lf 3277149))) (node (node (node (lf 1728661) (lf 16643981319) (lf 1728661) (lf 1728661)) (lf 1387139475112755220) (lf 14966972615) (lf 132507192107241)) (node (node (lf 12550660251) (lf 17047126068) (lf 12550660251) (lf 12550660251)) (lf 136902151184537) (lf 123709622509769) (lf 1157561459784024256)) (node (node (lf 3557105701) (lf 136354475212896) (lf 3557105701) (lf 3557105701)) (lf 35738356260913) (lf 140202699612367) (lf 3424567)) (node (lf 7315234853) (lf 12101424440460528091144) (lf 1117024664621465800) (lf 3506533)))) (node (node (node (node (lf 303109) (lf 3408249) (lf 303109) (lf 303109)) (lf 11879702699) (lf 7969930299079227113608) (lf 7584194637)) (node (node (lf 117108525703317) (lf 1916945) (lf 117108525703317) (lf 117108525703317)) (lf 855785096552530086) (lf 132506252353737) (lf 2039929)) (node (node (lf 14832345237) (lf 16107651184) (lf 14832345237) (lf 14832345237)) (lf 35738221977645) (lf 122610379350219) (lf 3293453)) (node (lf 127005875314855) (lf 141300197630113) (lf 141302345490649) (lf 3162439))) (node (node (node (lf 1286289) (lf 57349) (lf 1286289) (lf 1286289)) (lf 91880723694654925561987088) (lf 6241755205) (lf 1648379043718479918)) (node (node (lf 12282224791) (lf 15704719384) (lf 12282224791) (lf 12282224791)) (lf 35737953542185) (lf 121510599237843) (lf 893021)) (node (node (lf 14966579355) (lf 126457259802696) (lf 14966579355) (lf 14966579355)) (lf 864795044787683484) (lf 6241820749) (lf 3473689)) (node (lf 101716168335525) (lf 5704884293) (lf 7315431461) (lf 3391829))) (node (node (node (lf 1187857) (lf 16107044869) (lf 1187857) (lf 1187857)) (lf 12282405043) (lf 7449747535) (lf 140203773452495)) (node (node (lf 119307280507017) (lf 100067638165556) (lf 119307280507017) (lf 119307280507017)) (lf 136902151184567) (lf 122610110881991) (lf 141304358969537)) (node (node (lf 123708011454621) (lf 131955757547606) (lf 123708011454621) (lf 123708011454621)) (lf 140200686117039) (lf 1576312652513787934) (lf 3178801)) (node (lf 102816082665643) (lf 127007486189767) (lf 1071984270166769830) (lf 3318163))) (node (node (node (lf 1466523) (lf 12080783412) (lf 1466523) (lf 1466523)) (lf 103915996881045) (lf 1712209) (lf 141303419347177)) (node (node (lf 981886983952629915) (lf 117659958689846) (lf 981886983952629915) (lf 981886983952629915)) (lf 9150449853405433594008) (lf 136903762043033) (lf 3219847)) (node (node (lf 11544101029) (lf 136354877866086) (lf 11544101029) (lf 11544101029)) (lf 11806208975238779568176) (lf 9371954918371161194702) (lf 3277117)) (node (lf 12684992683) (lf 114912455614661) (lf 1117024664621220008) (lf 3424615)))) (node (node (node (node (lf 319495) (lf 3506553) (lf 319495) (lf 319495)) (lf 11745452199) (lf 8560262142083443753096) (lf 893005)) (node (node (lf 1237015) (lf 16644186232) (lf 1237015) (lf 1237015)) (lf 855784546461073558) (lf 14430150867) (lf 25233924152)) (node (node (lf 2214846487) (lf 116561118134336) (lf 2214846487) (lf 2214846487)) (lf 4362575901) (lf 122610245001371) (lf 3244303)) (node (lf 126456052433063) (lf 9445602264933595480224) (lf 141302345474265) (lf 3424585))) (node (node (node (lf 1679517) (lf 11274616837) (lf 1679517) (lf 1679517)) (lf 132503030849709) (lf 14832738507) (lf 132507192090831)) (node (node (lf 963870386419859607) (lf 98967321215016) (lf 963870386419859607) (lf 963870386419859607)) (lf 66524279119913) (lf 990910679573217476) (lf 141304358887647)) (node (node (lf 8191210140627843104918) (lf 117661971955796) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1564735) (lf 123709890977997) (lf 3277089)) (node (lf 128104447402121) (lf 13691846853) (lf 195720318058532) (lf 3539285))) (node (node (node (lf 663569) (lf 1523719) (lf 663569) (lf 663569)) (lf 1499315) (lf 100949364644900102929465414) (lf 9372022478413690945710)) (node (node (lf 7969822190145161576596) (lf 116560312827956) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288703145) (lf 999917878962176150) (lf 141303956250849)) (node (node (lf 8265006124671624773776) (lf 15436824678) (lf 8265006124671624773776) (lf 8265006124671624773776)) (lf 140200551866551) (lf 140202833862875) (lf 3375413)) (node (lf 102266259734699) (lf 126457663258823) (lf 132506789404841) (lf 3440993))) (node (node (node (lf 29139004497941) (lf 12885426193) (lf 29139004497941) (lf 29139004497941)) (lf 846776247694688404) (lf 62128917192781) (lf 141303419314353)) (node (node (lf 6241394717) (lf 15704965174) (lf 6241394717) (lf 6241394717)) (lf 105016045559963) (lf 136903762026697) (lf 3449251)) (node (node (lf 56627600613411) (lf 2081002) (lf 56627600613411) (lf 56627600613411)) (lf 106115691421881) (lf 1843297) (lf 3375425)) (node (lf 15906250925) (lf 119311039013063) (lf 130307900137643) (lf 3211631)))) (node (node (node (node (lf 79790579942186610048679940) (lf 3375485) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 16040452263) (lf 129207314784459) (lf 131957302051020)) (node (node (lf 47832447049751) (lf 98966247473176) (lf 47832447049751) (lf 47832447049751)) (lf 31339772813337) (lf 1761491) (lf 141303956185273)) (node (node (lf 6375596055) (lf 15705047104) (lf 6375596055) (lf 6375596055)) (lf 106115557187765) (lf 990912328639266970) (lf 3178773)) (node (lf 26940786647049) (lf 1450199766641705027) (lf 9445746397716005191888) (lf 3195211))) (node (node (node (lf 9961593105864873607174) (lf 12885426181) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751766697) (lf 15906513101) (lf 132507192058031)) (node (node (lf 31338296188951) (lf 116559507521576) (lf 31338296188951) (lf 31338296188951)) (lf 66524816023577) (lf 990909030104334484) (lf 140754603065566)) (node (node (lf 35736342732825) (lf 15705210964) (lf 35736342732825) (lf 35736342732825)) (lf 1432179319744348190) (lf 123709890928845) (lf 3162407)) (node (lf 128104447385737) (lf 47833655337027) (lf 196819494158374) (lf 3473751))) (node (node (node (lf 1712273) (lf 1785863) (lf 1712273) (lf 1712273)) (lf 31339638464533) (lf 16040730831) (lf 1657386792662171728)) (node (node (lf 120407194837147) (lf 126455917625396) (lf 120407194837147) (lf 120407194837147)) (lf 136901614280873) (lf 123709622509781) (lf 1157564758855909600)) (node (node (lf 2751766563) (lf 2080986) (lf 2751766563) (lf 2751766563)) (lf 140200551833759) (lf 140202833862815) (lf 3506485)) (node (lf 3288703013) (lf 44535120453701) (lf 136905372803273) (lf 3375461))) (node (node (node (lf 10182836931263069331460) (lf 14228267092) (lf 10182836931263069331460) (lf 10182836931263069331460)) (lf 34638307581975) (lf 114912858317001) (lf 8892402629997261095088)) (node (node (lf 10805813403) (lf 12886425664) (lf 10805813403) (lf 10805813403)) (lf 105015911276699) (lf 123709622395033) (lf 3383707)) (node (lf 56628003266595) (lf 141300197744825) (lf 53332555735073) (lf 3506497)) (node (lf 8707709976289488486564) (lf 119311039013061) (lf 129207851638955) (lf 3375473))))) (node (node (node (node (node (lf 1161964990027055108) (lf 3506545) (lf 1161964990027055108) (lf 1161964990027055108)) (lf 4228243495) (lf 128107668971721) (lf 1071985919098699946)) (node (node (lf 14295474325) (lf 15033573472) (lf 14295474325) (lf 14295474325)) (lf 105015777091751) (lf 123709085556937) (lf 1859763)) (node (node (lf 12684894365) (lf 15033909344) (lf 12684894365) (lf 12684894365)) (lf 846779546229620890) (lf 9150593986187843240088) (lf 3195149)) (node (lf 88859811120685952352403462) (lf 106115557105825) (lf 123710025212121) (lf 3195205))) (node (node (node (lf 109961364504713) (lf 3506557) (lf 109961364504713) (lf 109961364504713)) (lf 62126769446959) (lf 5436448837) (lf 62129856897103)) (node (node (lf 100615985504407) (lf 117657945423896) (lf 100615985504407) (lf 100615985504407)) (lf 31339772715033) (lf 186923151433748) (lf 140754200232120)) (node (node (lf 14966595743) (lf 117661166649416) (lf 14966595743) (lf 14966595743)) (lf 106115557138605) (lf 53332555767837) (lf 3375385)) (node (lf 10920724719606218145800) (lf 5704818755) (lf 9445746396616225063072) (lf 3244369))) (node (node (node (lf 1695903) (lf 15033171973) (lf 1695903) (lf 1695903)) (lf 8855234388183685070992) (lf 1695823) (lf 131407411994799)) (node (node (lf 119307280507029) (lf 131952670539816) (lf 119307280507029) (lf 119307280507029)) (lf 136901614297269) (lf 188022797295638) (lf 140203706269886)) (node (node (lf 87046200935750735069642768) (lf 123159664394326) (lf 87046200935750735069642768) (lf 87046200935750735069642768)) (lf 106115691372719) (lf 1826911) (lf 3424553)) (node (lf 8560118005452542083208) (lf 56630687948871) (lf 1071984270166999238) (lf 3162463))) (node (node (node (lf 1269911) (lf 2080775) (lf 1269911) (lf 1269911)) (lf 11363464596172608667668) (lf 16040714439) (lf 141303419363561)) (node (node (lf 14698143899) (lf 12483739702) (lf 14698143899) (lf 14698143899)) (lf 136901614182553) (lf 136904298930391) (lf 3162371)) (node (node (lf 3557138469) (lf 17047486560) (lf 3557138469) (lf 3557138469)) (lf 35738356162593) (lf 140202699612319) (lf 3473719)) (node (lf 7315365933) (lf 1477220814650114056) (lf 1117024664621465768) (lf 3539301)))) (node (node (node (node (lf 565253) (lf 3424633) (lf 565253) (lf 565253)) (lf 11879702695) (lf 8560226109437932765320) (lf 7584194605)) (node (node (lf 117110136316053) (lf 1917073) (lf 117110136316053) (lf 117110136316053)) (lf 855785096552530070) (lf 8265082710607389065360) (lf 3080313)) (node (node (lf 14832607389) (lf 16644522104) (lf 14832607389) (lf 14832607389)) (lf 35738221977629) (lf 122610379350171) (lf 3326221)) (node (lf 127005875364007) (lf 7121298999747529801888) (lf 123710025179297) (lf 3227975))) (node (node (node (lf 1417361) (lf 139269) (lf 1417361) (lf 1417361)) (lf 91882494582086001678942224) (lf 7315628109) (lf 1648378493358686254)) (node (node (lf 14429708439) (lf 131951596797976) (lf 14429708439) (lf 14429708439)) (lf 35737953542169) (lf 121510599237829) (lf 892989)) (node (node (lf 12819095703) (lf 15705112648) (lf 12819095703) (lf 12819095703)) (lf 864795044787617948) (lf 6241820701) (lf 3490073)) (node (lf 128104447402149) (lf 97926090784102505085681668) (lf 23891640388) (lf 3424597))) (node (node (node (lf 139273) (lf 16643981317) (lf 139273) (lf 139273)) (lf 12550840499) (lf 6375989319) (lf 140203773452463)) (node (node (lf 101715631349897) (lf 12483723316) (lf 101715631349897) (lf 101715631349897)) (lf 101717107875993) (lf 122610110881943) (lf 141304358904033)) (node (node (lf 123708011454617) (lf 136353804124246) (lf 123708011454617) (lf 123708011454617)) (lf 140200686117023) (lf 1576312102153994270) (lf 3211569)) (node (lf 129204361732267) (lf 127008023060679) (lf 1071983720075411622) (lf 3342687))) (node (node (node (lf 1728667) (lf 12215001142) (lf 1728667) (lf 1728667)) (lf 846777897163571364) (lf 53331750412361) (lf 132507057856721)) (node (node (lf 1286173) (lf 14631223350) (lf 1286173) (lf 1286173)) (lf 9150449853405433495704) (lf 123709622493385) (lf 3227907)) (node (node (lf 12080971941) (lf 17047535718) (lf 12080971941) (lf 12080971941)) (lf 11806208975238779568160) (lf 8265145767599913156766) (lf 3277119)) (node (lf 15906218155) (lf 119310502125765) (lf 131407546245323) (lf 3457383)))) (node (node (node (node (lf 581639) (lf 3539321) (lf 581639) (lf 581639)) (lf 12819226795) (lf 1663051) (lf 892973)) (node (node (lf 30238650343447) (lf 2080785) (lf 30238650343447) (lf 30238650343447)) (lf 1515577) (lf 14698586323) (lf 25233924152)) (node (node (lf 4228128799) (lf 14631305280) (lf 4228128799) (lf 4228128799)) (lf 4094074925) (lf 999920078253867210) (lf 3260687)) (node (lf 1384489) (lf 9445602264933327044768) (lf 141302345474257) (lf 3457353))) (node (node (node (lf 1679533) (lf 12080021509) (lf 1679533) (lf 1679533)) (lf 106114751783081) (lf 15906480331) (lf 132507192090799)) (node (node (lf 1253401) (lf 100066832859176) (lf 1253401) (lf 1253401)) (lf 66524279119897) (lf 8117540287063797563540) (lf 141304358887615)) (node (node (lf 1318945) (lf 14631469140) (lf 1318945) (lf 1318945)) (lf 35738356211759) (lf 123709890977949) (lf 3178789)) (node (lf 97318121808009) (lf 14228717765) (lf 1892455) (lf 3359063))) (node (node (node (lf 1187977) (lf 12885426183) (lf 1187977) (lf 1187977)) (lf 1532083) (lf 14027448523) (lf 1974385)) (node (node (lf 7969822186296669536392) (lf 117659824472116) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 106115288703129) (lf 972895731106496662) (lf 141303956250817)) (node (node (lf 8265006124671624741008) (lf 1917146) (lf 8265006124671624741008) (lf 8265006124671624741008)) (lf 140200551866543) (lf 123710025195679) (lf 3391797)) (node (lf 128654538801323) (lf 126458200129735) (lf 136904835915977) (lf 3473761))) (node (node (node (lf 46731190542357) (lf 12886089792) (lf 46731190542357) (lf 46731190542357)) (lf 846777897163456660) (lf 62128917192777) (lf 132506789224625)) (node (node (lf 4093878293) (lf 131953610063926) (lf 4093878293) (lf 4093878293)) (lf 103916399648923) (lf 119311307448473) (lf 3482023)) (node (node (lf 30239724216359) (lf 136355548954736) (lf 30239724216359) (lf 30239724216359)) (lf 106115691421873) (lf 53332690051153) (lf 3408193)) (node (lf 12684992677) (lf 128107132035271) (lf 131407411962059) (lf 3285391)))) (node (node (node (node (lf 79791760533807327459983364) (lf 3391869) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 16040583343) (lf 129207314800843) (lf 131957302050988)) (node (node (lf 10256632915856673923078) (lf 100065759117336) (lf 10256632915856673923078) (lf 10256632915856673923078)) (lf 66524279136309) (lf 1794259) (lf 141303956054201)) (node (node (lf 6375858207) (lf 131954281152576) (lf 6375858207) (lf 6375858207)) (lf 106115557187757) (lf 999919527894007962) (lf 3195157)) (node (lf 89462576903014139050622984) (lf 1613893) (lf 8302034753247350751392) (lf 3342667))) (node (node (node (lf 1302673) (lf 13422362629) (lf 1302673) (lf 1302673)) (lf 132503030833321) (lf 14832738501) (lf 140203907735759)) (node (node (lf 10330428900450345598996) (lf 117659019165736) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524279021593) (lf 990910679573102740) (lf 140754603065534)) (node (node (lf 53328528777241) (lf 131955623329876) (lf 53328528777241) (lf 53328528777241)) (lf 106115691405495) (lf 123709890928797) (lf 3227943)) (node (lf 101716705222793) (lf 47834058006599) (lf 131407277777123) (lf 3490135))) (node (node (node (lf 1237141) (lf 15435874311) (lf 1237141) (lf 1237141)) (lf 33538661720085) (lf 13893198023) (lf 1657386792662171696)) (node (node (lf 12550643867) (lf 15704948788) (lf 12550643867) (lf 12550643867)) (lf 136901614280857) (lf 119311441764553) (lf 1157564758855909568)) (node (node (lf 3020202019) (lf 126458870415456) (lf 3020202019) (lf 3020202019)) (lf 7084410014100092207262) (lf 122610245099727) (lf 3522869)) (node (lf 4094042157) (lf 40136939708425) (lf 136905372803241) (lf 3391845))) (node (node (node (lf 10182981046451145187332) (lf 14362484822) (lf 10182981046451145187332) (lf 10182981046451145187332)) (lf 1396149973103861798) (lf 132505178595533) (lf 9445818464107209818288)) (node (node (lf 10537361557) (lf 13423296584) (lf 10537361557) (lf 10537361557)) (lf 105015911211163) (lf 136904298930329) (lf 3178761)) (node (lf 56628540137507) (lf 106115691323553) (lf 1585320401457348688) (lf 3522881)) (node (lf 1433647) (lf 128107132035269) (lf 1071986469458690250) (lf 3408241))))) (node (node (node (node (node (lf 73733) (lf 3252619) (lf 73733) (lf 73733)) (lf 7449468967) (lf 128107668906121) (lf 1941613)) (node (node (lf 14295670933) (lf 15435874321) (lf 14295670933) (lf 14295670933)) (lf 105015777091735) (lf 132505178579145) (lf 1728691)) (node (node (lf 14832378013) (lf 15436562534) (lf 14832378013) (lf 14832378013)) (lf 855786745484361882) (lf 9150593986187843141784) (lf 3244301)) (node (lf 100617059377319) (lf 141300197728433) (lf 141302345490653) (lf 3227973))) (node (node (node (lf 109962438246537) (lf 3539325) (lf 109962438246537) (lf 109962438246537)) (lf 62126769446957) (lf 6241787981) (lf 62129856897071)) (node (node (lf 118208171548823) (lf 14630977560) (lf 118208171548823) (lf 118208171548823)) (lf 66524279136297) (lf 186922681532436) (lf 136904768684216)) (node (node (lf 10671579287) (lf 14631370824) (lf 10671579287) (lf 10671579287)) (lf 106115557138589) (lf 6510321741) (lf 3408153)) (node (lf 10920724719606218129416) (lf 5167980613) (lf 15772475619) (lf 3342673))) (node (node (node (lf 1695919) (lf 15435874309) (lf 1695919) (lf 1695919)) (lf 8855301943827497320592) (lf 5436465223) (lf 140203773485263)) (node (node (lf 119307817394327) (lf 136350717116456) (lf 119307817394327) (lf 119307817394327)) (lf 106115288719529) (lf 188022327394326) (lf 141304358969585)) (node (node (lf 106113677910169) (lf 126458199326806) (lf 106113677910169) (lf 106113677910169)) (lf 106115691372703) (lf 53332690001999) (lf 3457321)) (node (lf 8560118009301034123400) (lf 98530627489893313900199942) (lf 1071984270166999206) (lf 3211615))) (node (node (node (lf 1466519) (lf 10201735192) (lf 1466519) (lf 1466519)) (lf 103916265447603) (lf 16040845519) (lf 132507192074449)) (node (node (lf 120409073901723) (lf 105565330604086) (lf 120409073901723) (lf 120409073901723)) (lf 7084382990303170461848) (lf 136903762043081) (lf 3187075)) (node (node (lf 88253503491431971867082756) (lf 15705358438) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 35738222010417) (lf 140202699579599) (lf 3506487)) (node (lf 11879686315) (lf 1477224663142154248) (lf 1080992019110232232) (lf 3359079)))) (node (node (node (node (lf 73735) (lf 3449251) (lf 73735) (lf 73735)) (lf 12819243183) (lf 8560262138234951729288) (lf 7584194637)) (node (node (lf 117110136348821) (lf 16107044881) (lf 117110136348821) (lf 117110136348821)) (lf 828762948696850582) (lf 8855446076609906966672) (lf 25233924152)) (node (node (lf 8117414157133615939732) (lf 2080954) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4362575925) (lf 121510733439179) (lf 3162383)) (node (lf 100067236446375) (lf 9445602264933595545776) (lf 123710025113761) (lf 3375433))) (node (node (node (lf 1679505) (lf 1187845) (lf 1679505) (lf 1679505)) (lf 91882494649641645491191824) (lf 14027432139) (lf 132507192090855)) (node (node (lf 14429905047) (lf 136349643374616) (lf 14429905047) (lf 14429905047)) (lf 66524816023605) (lf 121510599237781) (lf 761917)) (node (node (lf 14966579351) (lf 131954818023496) (lf 14966579351) (lf 14966579351)) (lf 851282596235411612) (lf 12839366271999003951132) (lf 3522841)) (node (lf 101716168335497) (lf 117111747322053) (lf 23891640356) (lf 3473749))) (node (node (node (lf 270353) (lf 2080773) (lf 270353) (lf 270353)) (lf 1482931) (lf 7449731143) (lf 8855513644349823500462)) (node (node (lf 6789122479188201341064) (lf 105565196386356) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 136901614297257) (lf 122609976533143) (lf 141304358904001)) (node (node (lf 7084274890716363292816) (lf 17047404630) (lf 7084274890716363292816) (lf 7084274890716363292816)) (lf 105015911309487) (lf 123710025195735) (lf 3309873)) (node (lf 129205167038635) (lf 127008023109831) (lf 136905372803303) (lf 3375457))) (node (node (node (lf 945853788618670228) (lf 1523729) (lf 945853788618670228) (lf 945853788618670228)) (lf 846777897163571348) (lf 62128917192783) (lf 132507057856689)) (node (node (lf 2214830101) (lf 123157516910646) (lf 2214830101) (lf 2214830101)) (lf 105016045559987) (lf 136904298930389) (lf 3350935)) (node (node (lf 12081004709) (lf 16108044400) (lf 12081004709) (lf 12081004709)) (lf 11806208975238511067168) (lf 9371954918371161194654) (lf 3309887)) (node (lf 11879686309) (lf 128106595147973) (lf 130307900334283) (lf 3506535)))) (node (node (node (node (lf 1122313) (lf 3187075) (lf 1122313) (lf 1122313)) (lf 16040452267) (lf 181424653697099) (lf 132507057873101)) (node (node (lf 47830836387863) (lf 2080913) (lf 47830836387863) (lf 47830836387863)) (lf 35737953558581) (lf 1745107) (lf 25233924152)) (node (node (lf 6375612447) (lf 123158187999296) (lf 6375612447) (lf 6375612447)) (lf 4094074909) (lf 999920078253867162) (lf 3293455)) (node (lf 26940786663461) (lf 9445602263833815416992) (lf 141302345474209) (lf 3490121))) (node (node (node (lf 112161730035856) (lf 12214255621) (lf 112161730035856) (lf 112161730035856)) (lf 132503030849705) (lf 14027432133) (lf 140203907735783)) (node (node (lf 18143619768341) (lf 12483625000) (lf 18143619768341) (lf 18143619768341)) (lf 35737953443865) (lf 990910679573217428) (lf 141304358756543)) (node (node (lf 53328528793625) (lf 123159530176596) (lf 53328528793625) (lf 53328528793625)) (lf 35738356211743) (lf 121510733455565) (lf 3195173)) (node (lf 128104984289445) (lf 14228750533) (lf 196819964190790) (lf 3408215))) (node (node (node (lf 1319057) (lf 14227767303) (lf 1319057) (lf 1319057)) (lf 1482805) (lf 14027448519) (lf 62129856946257)) (node (node (lf 7969822190145161576584) (lf 14631206964) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 136902151184565) (lf 999917878962077846) (lf 141303956119745)) (node (node (lf 2617548835) (lf 16107913328) (lf 2617548835) (lf 2617548835)) (lf 140200551866527) (lf 140202833862871) (lf 3424565)) (node (lf 128655344124075) (lf 126458200178887) (lf 136904835915945) (lf 3490145))) (node (node (node (lf 46732801155093) (lf 13422960712) (lf 46732801155093) (lf 46732801155093)) (lf 1499191) (lf 101553310987325458780586000) (lf 9445818464107210014928)) (node (node (lf 6241361941) (lf 136351656640566) (lf 6241361941) (lf 6241361941)) (lf 103916399583387) (lf 136903762026649) (lf 3514795)) (node (node (lf 56628003282983) (lf 17047617648) (lf 56628003282983) (lf 56628003282983)) (lf 141300197744829) (lf 53332690051105) (lf 3440961)) (node (lf 15906218149) (lf 128107668906183) (lf 131407411962027) (lf 3309935)))) (node (node (node (node (lf 79791760605864921497911300) (lf 3416479) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 8781505959783715651750) (lf 119860593524939) (lf 130307833036972)) (node (node (lf 10671562903) (lf 12483493912) (lf 10671562903) (lf 10671562903)) (lf 35737953558569) (lf 1744981) (lf 136904835801273)) (node (node (lf 10805829787) (lf 136352327729216) (lf 10805829787) (lf 10805829787)) (lf 106115557187741) (lf 1810525) (lf 3227925)) (node (lf 10920724719606218145828) (lf 4899512387) (lf 9445746397716005191840) (lf 3440975))) (node (node (node (lf 1433745) (lf 14227767301) (lf 1433745) (lf 1433745)) (lf 132504104607917) (lf 15906480325) (lf 140203907735727)) (node (node (lf 10330428896601853558792) (lf 14631108648) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106115288719541) (lf 1761367) (lf 140754602934462)) (node (node (lf 53330676293661) (lf 136353669906516) (lf 53330676293661) (lf 53330676293661)) (lf 106115691405487) (lf 1008927827197264028) (lf 3326247)) (node (lf 6789194545579406164104) (lf 56630151028807) (lf 128108608643271) (lf 3539287))) (node (node (node (lf 1269909) (lf 1916935) (lf 1269909) (lf 1269909)) (lf 1387141674337476644) (lf 14966972619) (lf 1657386792661942320)) (node (node (lf 14698127515) (lf 131953475846196) (lf 14698127515) (lf 14698127515)) (lf 106115288604825) (lf 136903762043093) (lf 1157564758855778496)) (node (node (lf 3557072931) (lf 15705309280) (lf 3557072931) (lf 3557072931)) (lf 9371810785588483047582) (lf 140202699612375) (lf 3359031)) (node (lf 7315267629) (lf 44535120453641) (lf 132506789159081) (lf 3424613))) (node (node (node (lf 12147957909) (lf 1785873) (lf 12147957909) (lf 12147957909)) (lf 1396149973103861782) (lf 123709085573321) (lf 9445818464106941382832)) (node (node (lf 12684861595) (lf 14228602964) (lf 12684861595) (lf 12684861595)) (lf 855787295844221098) (lf 136903761928345) (lf 3211529)) (node (lf 56628540203047) (lf 141300197744817) (lf 1585320401457348640) (lf 3547567)) (node (lf 3288719399) (lf 128107668906181) (lf 1071986469458690218) (lf 3441009))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25ee14e82a3119d 0x25ec47382af1195 0x25fe15788e692fb 0x1a524c0c08d04e1) (w 0x23425c46958546 0x261605484d49307 0xea4c3c6f31041 0x206438849898e22)) (q (w 0x262e002803b0dd2 0x24a24c6c17d02fe 0xf3426849298752 0x93418d8300931f) (w 0x10742b185149323 0x26563f385b69327 0x1ed437d88090d19 0x16ba4ccc4c3132f))) (q (q (w 0x20a43af499b82b2 0x1a4c13e8809133b 0x1b9440b8702933f 0x268e00289a18052) (w 0x1c12372c6e50009 0x269601486eb8dd6 0x191c02447118e22 0x3a44a849a78c92)) (q (w 0x7e421a80369353 0xc1a4d5c5ff0c0a 0x26a41ab89ad84aa 0xd544d649af92ca) (w 0x26a44a8841d0092 0x25944d789a70c0a 0x10744a849af910a 0x25941ab83550092)))) (q (q (q (w 0x26bc3428307110a 0x158c28e49b19352 0xd5c1aa804912a2 0x1a141838683110a) (w 0x25944d889a9135e 0x140b289a0935f 0x265637d89949343 0x12924d8c6fb0f51)) (q (w 0x1a224d9c6f10f56 0x17dc35e49b58b4e 0x1bc43aa8260936f 0x15942b180489373) (w 0x254444289651377 0x1a224dec9af03a2 0x14744a849bf8be2 0x24a449b49bd937a))) (q (q (w 0x270622085fc9253 0x1ed24d4c9a91379 0x131425289b19362 0x270e04c8077137b) (w 0x128a4e2c17904f9 0x26413f49c78752 0x272e37a87e09393 0x25424e6c8110b5a)) (q (w 0xc024d4c9a9093a 0x3a428b49cf8682 0x25944a889bb13a3 0x274e4d781d1110a) (w 0x275618081310a2d 0x9541ab810d0601 0x12401b89d301d2 0x254420e841b093a))))) (q (q (q (q (w 0x7440e7888512ca 0x1a224d4c9a9135e 0x15a436249af892e 0x1c425249d386ae) (w 0x276640187ec93af 0x202a4edc09b1319 0x277e3ee89dd903e 0x27861ab83550091)) (q (w 0x145a4f1c1cb0605 0x146a17ac68705ea 0x26a44af49e5886a 0x10d40f680369353) (w 0x27a636386ba93cf 0x27ae232821d0091 0x27b624984df09a5 0xa24f7c325006d))) (q (q (w 0x1a924f8c60f0c22 0x16c24f9c6c909fa 0x20a43f349f58752 0x98c2dd875313ef) (w 0x13524fcc29902f2 0x175427385c90d06 0x111c1f449fb879a 0xb1414749fd87ca)) (q (w 0x1c4fe49ff8496 0x27743aa49fd801a 0x1352500c69313bb 0xf92501c49309ba) (w 0x281e41e8a058782 0x1e3638988070f19 0x282616b86d50d45 0xf1426184510b6d)))) (q (q (q (w 0x1e5e37b87969417 0x98c41a4a0d87ca 0x1f742d84a0f85ae 0x284e16586a49423) (w 0x2856005800904c5 0x20d250bc8090d2d 0x283c3514a15942a 0x286e16586a29433)) (q (w 0x1c4c39ec8070e79 0x4415803b030a 0x1b244274001905a 0x20ae3788a10830b) (w 0x2c349882d9016 0x157c26c4a11801a 0x203440787fe943b 0x16dc4fb8808943f))) (q (q (w 0x288e220853e9443 0x16c4512c9cb0eb1 0x1a9a514c263144f 0x207c3d54a2b85b6) (w 0x1d6a517c791145b 0x98c3d88a318fb2 0x28d6365884e9467 0x28de3f088030f5d)) (q (w 0x1bdc3d84a39894e 0x1bc440586909477 0x9040e34a3d8f56 0x1be43ae4a3f85c2) (w 0x290629885168ebb 0x2902521ca0104bd 0x9041cb4a41892a 0x291e2b084d8948b)))))) (q (q (q (q (q (w 0x124c26d855709a5 0x92c15f828c9493 0x29361a189909497 0x129a527c82b0e85) (w 0xf4a528c00d0012 0x135c22b86a107ea 0x139436485570b46 0x294e26f86a487eb)) (q (w 0x292c52ac2190321 0x137c3534a5793fe 0x296e40f881c94b3 0x18dc35e4a5d9016) (w 0x298617086a294bf 0x68c4194a638bae 0x299e1a1883894cb 0x1574534c41d0a39))) (q (q (w 0x29b637a874694d7 0x29be12582c50519 0x16e2538c4a7107d 0x19f2539c81113b2) (w 0xa3253ac63d0906 0xd4c4274a7784a2 0x9041ca4a799072 0xa341c1830094f7)) (q (w 0x17744254a7d84a2 0x2a0630485ae94ff 0x211c11485cf1095 0x2c0038179034e) (w 0x2a162b380489507 0x28aa543c13106bd 0x20343474a898bc2 0x5e44194a8b8de6)))) (q (q (q (w 0x2a3e42385e1151b 0x173c2ee8a8d108d 0x2a46379880c951b 0x27ee0b889fb151d) (w 0x2a3e3af88290ee5 0x1cb2549c5db0d41 0x207c3ee4a958fb2 0x1a8254cc791152f)) (q (w 0x1a924fdc4e713f6 0x153c2694a0f941e 0xfa423a884a9537 0x2a360068007151a) (w 0x286600580091431 0x1a4254ec81f0ea9 0x283a54fc6f71026 0x1a92507c00b0012))) (q (q (w 0x17845324aa185ae 0x1a92532c00b000e 0xee42db4aa3858a 0x2a9e2e786a0954b) (w 0x1f4a554c77506d9 0x1eb42c18aab8de6 0x122556c4a908ea 0xf342e24aaf8432)) (q (w 0x2ace32586ba9563 0x2a5c3a14ab58ace 0x8a452781a6956f 0x176c419883b1096) (w 0x1a9435082cf0596 0x293e006800b000e 0x2ae612883530601 0x29da55dc18b0b8d))))) (q (q (q (q (w 0x281c4234a77867a 0x340038a630bc2 0x2af61e085ba940f 0x62c2f08847107a) (w 0x28343f74abf82e2 0x1d5a3f7cabf0782 0xd245254a0d930e 0x3400585b0957f)) (q (w 0x2b0e37887dd1583 0x1d12562c68d1016 0x1f9c2dd4745901e 0xc1a50bca170df6) (w 0x2adc5604ac781d2 0x2b2e2a285809593 0x293c53289fb106d 0x1d1c3ca83e5107a))) (q (q (w 0x13541dc800d000e 0xfd24fdc6a10926 0x1aec4f585c30246 0x155c26b86a10d7e) (w 0x1d6450743f5905e 0x129a2e1c9fb0dea 0x98c3ad86f70f62 0x2c00485c3107e)) (q (w 0x170e5508835001a 0xfa4419847514fd 0x2c0038a8d0346 0x283e3c88743001a) (w 0x29bc50a4a199432 0x1bdc3ad8a19106e 0x29443d587b10de2 0x118c0988048942b)))) (q (q (q (w 0x61c24d84d509a6 0x20d44198a6f13fe 0xa8415682b7106e 0x28d441d4a19905e) (w 0x207c3e84a199432 0x148c5564a7f8f56 0x3400486c71096 0x2ab614a86a4951b)) (q (w 0x2b04566ca9907d1 0x2b3e2ee884b08ea 0x1c15b88330d46 0x13944228295001a) (w 0x2b4655684e7107a 0x20cc52b82a5106d 0x11d442585dd0b9e 0x1eac378879107d2))) (q (q (w 0x2400385230952 0x20fc2728845001a 0x2ab4273883d09be 0xa543518ad11076) (w 0xac4567883294af 0x1c3518a57106a 0x13944228295001a 0x295e55684e7107a)) (q (w 0x5040618ac30e4d 0x2112556c009000e 0x20ec5568ac3830a 0x27ec5384aad946a) (w 0x1cac37886f50f56 0x27ee00680090e4e 0x30c0a085c31075 0x2ab4004800713f6))))))) (q (q (q (q (q (q (w 0x2854533884e8b87 0x1c9c06181411076 0x20f425387ab0de2 0x170c26f84e7107e) (w 0x2ab40068009000e 0x27ee24c8a9a8b87 0x211427283f5109d 0x14721facaad0b86)) (q (w 0x285620e85c381d2 0x20fc41e8a8d109d 0x139426f84e7108a 0x2ec52b83f51432) (w 0x2ee049884107ea 0x21fac6850bfd 0x68c0d382230782 0x20f441989fd07ca))) (q (q (w 0x2c3528a4f059e 0x1e543a38837001a 0x24061872b0dea 0x284c41d4001800e) (w 0x641b80010447 0x1d1e37a87e11581 0x241b482650eb2 0xc3c13243698016)) (q (w 0x69c3a186f10eaa 0x1a94167883306d2 0x20d40058009000e 0x20dc00082231546) (w 0x20f43f788468003 0x340038a890bae 0xda623a85808447 0x1a8c503882b0f21)))) (q (q (q (w 0x29ba3f7c00d0016 0x50456149fd94f2 0x1d5437887270186 0x27f441a82ad04c6) (w 0x240038a351076 0x29dc41c4a078016 0x21140a0883b0596 0x30c528883f09de)) (q (w 0x1bc437b87270f62 0x98c00087550eb6 0x281c0058009000e 0x641b89fd106a) (w 0xac441d87ef1065 0x20d40008295055a 0x25c41b8a0713fa 0x604980bb0132))) (q (q (w 0x2ee01d86ef0e31 0xc6c13646ef8f9a 0x205c3e24719849a 0x1fbe1698a448f8b) (w 0x9ca4fec2d314f5 0x3a40374a078962 0x291612680871433 0x1db2527c3c10b6d)) (q (w 0x21323b6c7150fea 0x54a000c001158a 0x34c25b8569020e 0x13ac046849313da) (w 0x29924f9c2dd13e6 0x27dc3ed4a579592 0x299e0fa827094cb 0x20da53cca830345))))) (q (q (q (q (w 0x5c40bc8a7b93fe 0x175452b8833108e 0x2a5c5074a579512 0x283e544883d1582) (w 0x11d43d68aab0af9 0x20fc41e8a510a46 0x1ed2541c4f709fe 0x26c42614a8d9052)) (q (w 0x1d1e3a387ae9537 0x203c3dc4aad94a2 0x2b0e51282648f73 0x9ec564c30f06d5) (w 0x1b1c4258229033a 0x29e20cec00b000e 0x27a253cc00b000e 0x48c0a94acf8c62))) (q (q (w 0x9c06b80d50206 0x2b0453285ba95a3 0x2a24423883d0782 0x9e414f88330bae) (w 0x211e27586a684f3 0x2b4e37d87b50985 0x2b5627b8aad107d 0x1d0c3ba819d109d)) (q (w 0x20cc13187550de2 0xb441728835106e 0x20c4005800905ba 0x213451a883b0002) (w 0x11d426083e2833b 0x1c363884b1506 0x13f442284ff107a 0x1bc43c884eb1082)))) (q (q (q (w 0x13dc41f84a70f56 0x240008831109a 0xf8e353884f001a 0x13dc5384a83909a) (w 0x6760ce8a8295af 0x24c41789f3109d 0x27ce42680011062 0x1ebc37a87e10b61)) (q (w 0x244f98a7095b3 0x213451a8747001a 0x283c0d98a7a93e7 0x20fc04680d5004e) (w 0x340048a57094e 0x44188093105e 0x1a6c34c8185108a 0x676426819d0e8e))) (q (q (w 0x240ce8a291069 0x1a8a0cec00d0016 0x1ec456b41b385ba 0x98c3ad86f70d42) (w 0x2c00481b3106a 0xb743524747801a 0x20ec53c8832941f 0xb4417182e5106e)) (q (w 0x1d5437886a50e86 0x2b54507883504c6 0x67400580090e8e 0x67642680011062) (w 0x1d0c4ff81710341 0xa7c11486f1106e 0x2b04419884b0fba 0x2c0038a890bb6)))))) (q (q (q (q (q (w 0x27fc1118ad08343 0x210413c883714de 0x2a0c34c81a113e6 0x44188093105e) (w 0x28d441d819d052a 0xf8a0d0c84d030a 0x88e426819d052a 0x212c2d884751599)) (q (w 0x88c2f085dd107a 0x68441a82ab1066 0x674006800b000e 0x6144228a351076) (w 0x2b543524185909a 0x21340ce8295030a 0x202a0c2c0011062 0xee42e6419d945a))) (q (q (w 0x88e12689b48343 0x1e5213cc8110d19 0x2a4434643e39006 0x1bc4405868c8e8f) (w 0x61656281848f2b 0x1a32419c21b038d 0xabc348483593be 0x20ee2e885c6906f)) (q (w 0x168a41ec3cb0b89 0xd2435f484189f6 0x18f4240867e908b 0xd2c31f86c293e7) (w 0x134c1f984d88d87 0x253c26f89409453 0x221427285a2946b 0x295e02b805b10fa)))) (q (q (q (w 0xeda538c63b0cfd 0x10f41d84a79887a 0x29ee163828a8763 0x145a541c18b038d) (w 0xc41944ac5892a 0x10c41db43298656 0x2b3651285ae8657 0x128a535c49914d5)) (q (w 0x2b461d485ad146e 0x9823cac7951039 0xd241ca4ad580ee 0xf042614ad790da) (w 0x1b9637386e495b7 0x16b2373ca390b59 0xea42d64add906a 0x2b8603b84a495bf))) (q (q (w 0x1a42571c3430725 0x157c43e4ae5856a 0x2ba60b189f495cf 0x16e2381c7030051) (w 0x129a575c62302e2 0x2b5c43a4aed80ee 0x16402b82af053a 0x4e419b836e95af)) (q (w 0x196c4ca87fa95df 0xa024cac3c108ea 0x76c1b84af18132 0x2642634af383c2) (w 0x1c46388803a95eb 0x2b2c3624af7827e 0xdc257cc6230cb2 0x20643744afb8282))))) (q (q (q (q (w 0x4ec03980bc8dd3 0x2bfe184826c95fb 0x2212580c3a9094d 0x5e42dd4b038a46) (w 0x2c1e14a8696960b 0x2c2628f839d0975 0xf920ccc199017d 0x16b21ddc39f0776)) (q (w 0x188c2dc4b0b874e 0x2c3e23a8660961b 0x1f7a588c4750cb5 0x1f7c2d74987930e) (w 0x1be43be4b138de6 0x1df62d486888df3 0x147258ac2bb0d25 0x1f742d74b178842))) (q (q (w 0x2c66348880b0de2 0x160258dc8350b5d 0xb6c3514b1d826e 0x20d641a89f4963f) (w 0x1514590c6230d75 0x2c9654687529647 0x1682593c6230b6d 0x8a432e4b298aa6)) (q (w 0x2c9659282609657 0x2cb604c8077098a 0x2a7e2628a9f0f79 0x1292597c0990989) (w 0x2a344044b31947a 0x2cd60a0857e9667 0x1ed437d87cf0afd 0x2cde04c8141098a)))) (q (q (q (w 0x203254dca9b0949 0x1a442bf8aab9556 0x219a59cc2bb0282 0x15414a82bb01ae) (w 0xedc2064b3b80ae 0x154020802f07ae 0x26c42514b3d80b6 0xf041d489b18986)) (q (w 0x1ef43ec8766967f 0x2c3c37b88049683 0x2d0e0be85b88def 0xac2a185530a81) (w 0x17f25a2c897005e 0x1dc5984b478b4e 0x97c51289f49693 0x203c3f549f582c6))) (q (q (w 0x1d8e40787628fd7 0x16e25a5c4750af9 0x17844348b4d82f2 0x2d4627386a6969f) (w 0x2aae5a58aab0d19 0x16b23c6c78d0075 0x1eac4e34b538c0e 0x2d2c3e88b558de2)) (q (w 0x2d662758a0e96af 0xac01785570a7d 0x1d9413e4b5b8abe 0x16ba37ac7ed0dea) (w 0xe7425c4b5d82c6 0xba404682ec96bf 0x2d8e043827296c3 0x1f5a5b2c6230d79)))))))) (q (q (q (q (q (q (q (w 0x1c45af46f78dee 0x2d9e199827c96bf 0x97a5b4c4b10815 0x296c3e84b6b82c6) (w 0x2d6e5ad889696db 0x362545ca8b1041 0x219c2708b6f811a 0xa5414e82a910d6)) (q (w 0xc025b8c05700aa 0x19442fe4b73849a 0x2dde41487fa96eb 0x58c413875d04bd) (w 0x2dee4fb881a96f3 0x2df64428aab10ed 0x1af45bfc6311119 0xa545454b818692))) (q (q (w 0x2234318867c9707 0x1643588b858c0e 0x5e41404b8780b6 0x219c31b80991112) (w 0xb8417186bd10d2 0x2e0c37d88930ebe 0xa541848b871036 0x16402b83950726)) (q (w 0x21c25c0cb8110da 0x2e065c08b838686 0x1af42dd83330de9 0x21dc0bc829f0782) (w 0x17742ed888910d2 0x16c02c867f0b9e 0x2e2654687ce8deb 0xc1237acb7f0de9)))) (q (q (q (w 0x93424a850d137e 0x21ac438888d1102 0x20745c38309061e 0x19f4346880b0de2) (w 0x16437a889316fe 0x225c5c0887500b6 0x147c5a28b5b10fa 0x21c41a986bc8deb)) (q (w 0x225c37a886d16fe 0x26fe04984c48deb 0x21c25c0c24b051a 0x2e045c3c3311572) (w 0x1a3440486fb0f6a 0x2e0643e802d0056 0xb401582c3170d 0x15b428686b71702))) (q (q (w 0x2ce4433803d0082 0x147c2c3888516b6 0x1b1c44986cf10ea 0x2e062a288970dea) (w 0x21c42fe86850601 0x2e1e3588607111a 0xac4358331061e 0x1ba5c5c875005a)) (q (w 0x21c412684c50126 0x1ed440e8b8b011a 0x202440586fb0de2 0x2e0443682a30d22) (w 0x142c2868b3910ce 0x15b44498875092a 0x1acc36386cf110a 0xf437a85870d6e))))) (q (q (q (q (w 0x2d142a2851f0082 0x1bd644b8b5b10fa 0x36413982d902d5 0xc3c435808d049a) (w 0x13d430486b10612 0x2aac59c887710ce 0xb44408553110a 0x2d142a2805700aa)) (q (w 0x147c43886f51122 0x12543444b81912e 0x21b405088669717 0x13d415182bb1676) (w 0x2ce4348887710ce 0x22042a988851556 0x225c5a285450a3e 0x1bc440586f51122))) (q (q (w 0x29f259dcb81103a 0x143453ec32f137e 0x161c35b856d071a 0xa5414e8ad710da) (w 0x10401e802d0056 0x225c2a2805900ae 0x2cec43a8b5b10fa 0x1a3440486fb0f6a)) (q (w 0x29f41c64ad790d6 0x15c016802b072a 0x98253ec34900b2 0x2ae418484c5016e) (w 0x21c453e82c910ce 0x2da40684a7d90d6 0x24c1dc886709ea 0x15426284c3165e)))) (q (q (q (w 0x2d142a2805b00ae 0x29f44368b5b10fa 0x2aac2bf850d10ee 0x10401e88850ada) (w 0x21f437a88910a8a 0x202437d87b516b6 0x203437987d30eaa 0x1a3440586f115ae)) (q (w 0x2cec43a88970a3e 0x2b5e298888094fb 0x2df253eca7d168a 0xb5406c858509ea) (w 0x147c02b8055011a 0x1bd44488b450a8a 0x161653e8b3b10ea 0x2da61a4899110e1))) (q (q (w 0x1ed45bec545165d 0x219c34688090df6 0x16165ad887d0b0a 0x21b455f806516d1) (w 0x2cec43a8a7d0b0a 0xb2c1ca4585912e 0x1b2c02c80570692 0x2cee30486b094fb)) (q (w 0xc2437a88910a3e 0x21ac4348b7916d3 0xa5416b82e10612 0x16402b83950726) (w 0x225c2c288930d96 0x22125bcc8971706 0x13dc2778867166e 0x1ac4569881a9703)))))) (q (q (q (q (q (w 0x222443b86090782 0x13125c6c5d70bc2 0x1dd40cf836b04f6 0x1bec37887b50e86) (w 0x58c12f87530eaa 0xa5c5c688690452 0x182432e427b861e 0xccc5c7c6bd0c46)) (q (w 0x1bc43ba87fd06d6 0xa7c1148b3b103a 0x283a5c6cb8d10d2 0x50443b886709e6) (w 0x2e462be857f08ea 0x283c5c9cb2f10cd 0x1f445c8888509de 0x2d142a2851f0f6e))) (q (q (w 0x1bd44488b5b10fa 0x2de443a85851126 0x18244cd82729723 0x2e4437887dd010e) (w 0x2e341848871049a 0x1bd4448827b10d6 0x224c44b8b7910ea 0x2d145ad887d0b0a)) (q (w 0x1a825c6c51f0a8a 0x151428f8b8d1702 0x21d42c28893168a 0x2e065ad887d16f2) (w 0xee45c6c0930991 0x219c279841101a2 0x11d40a0807110ee 0x1d5c2be857f04c2)))) (q (q (q (w 0x1bc437987b50fa2 0x206c40e88210df6 0xc3c14b827b170e 0xb4015886b0662) (w 0x21d402d805700aa 0x13cc16e8b6e84f7 0x11d40a0887710ce 0x15c02a857d0afe)) (q (w 0xb7427b8b6e9037 0x2e4c5c3c05700aa 0x206c3e786fb0f6a 0x142c286887504f6) (w 0x1adc35988850ada 0x10401e8b810b0e 0x2d6c43e85450a3e 0x224c37a8891112e))) (q (q (w 0x9ee5bc8b450b0a 0x1a2417f89b703a9 0x14fc2c3803f005a 0x9441a9850d00da) (w 0xac19888711572 0x2de444b802f005a 0x7524dbc27b10da 0xd4c35e83070bee)) (q (w 0x9bc286832d0d12 0x13bc25784ab0ada 0xf4016802b1546 0x2d145ad8041007e) (w 0x224c1628b79112e 0x21b44db824b0b0a 0x20745b444ab84f6 0x1f4404386f104de))))) (q (q (q (q (w 0x12ac2c388851036 0x21b44db82c50496 0x224c5bc887504f6 0x2d1437a88910b0a) (w 0x108213dc51f0a8a 0x3a428e83070bf2 0x14fc24a86c50957 0x104017802b0a86)) (q (w 0x18242d6458584f6 0xac24e85408deb 0x2b5c2a084ab005e 0x104017802b0d8a) (w 0x207459d44ab84f6 0x12ac2c245418de2 0x24c13f44ab84aa 0x206e52e86b08b0b))) (q (q (w 0x1bcc038875704c1 0x26de31886c48de7 0x16b252ec2550d11 0x102c43b4ad7873a) (w 0x2d6e0748b16968b 0x1bc415081411551 0x1ac45c3881d10ce 0x17ec18283090662)) (q (w 0x2234074851d0c12 0x147c01688910dc6 0x1254442887504f6 0x1a14015802f0a86) (w 0x21c2c2806e8de3 0x14742fd83050662 0x9ec016802b01d2 0x1bec3af8685092a)))) (q (q (q (w 0xbc2a1888d1012 0x1a3c43a82a30056 0x1bc44f488930546 0x21d435a833304f6) (w 0x12ac1a9886d0686 0xac2a1849514ba 0x127452e4585805e 0x1ac418483048de3)) (q (w 0x3a428e86090bf6 0x1a0c13d851f111a 0x1bc454586fb8d0a 0x1b3444988910546) (w 0xd0c43a85850d92 0x12ae255835310da 0x22022c2c493131d 0x1f643eb44ab8956))) (q (q (w 0x200c3f685b68de3 0xf043ebc4c30f76 0x1c4e389803a9517 0x2aa613f89db04f9) (w 0x98251eca3d0945 0x13423d8c7b11462 0x93c3444a318926 0x1a340ce84a296d3)) (q (w 0xf0423a83e0833b 0x2e06401880096f3 0x1045c3c3d70821 0x1eea5c8c05b00aa) (w 0xccc13f4b9393b2 0x19c0328300972b 0x2e661d483e0972f 0x9ec2694b9b88ea))))))) (q (q (q (q (q (q (w 0x28825cec8810932 0x1b442d14a218772 0x2dc4151854310ea 0x16c02b802b005e) (w 0x2e543624b9f84f6 0x20a4311875f172b 0x2e7c34788091442 0x126413d84d1112e)) (q (w 0x21b45ce80931102 0x225c3208b949443 0x2e56446809310da 0x1c45cfc3a90951) (w 0xaa443d886701b2 0x1d7c5ca829516e2 0x202440f88290f56 0x21b402b80551016))) (q (q (w 0x126426883cd10ee 0x2e7451088890d1a 0x2886440827b0a3e 0x12645b8c0af09a5) (w 0x2886510827b1102 0x1f745cac60915bd 0x1a344058b9d903e 0x2e8e32086ba9743)) (q (w 0x150c2718ba110ed 0x21ec510802b005e 0x225c59386ba9743 0x2e9e2fd8306974b) (w 0x196a5d4c5fb0609 0x1b143118bab8c12 0x225c5c1827b175b 0x1f4c2c1814110ea)))) (q (q (q (w 0x2034401880f1002 0x219c28f868d1022 0x137443b847509c2 0x2e8429888851442) (w 0x12ac4384a219102 0x2e8613d86bb1707 0x2e8258bc065162d 0x2886510889116fe)) (q (w 0x1da25d0c2a304fd 0x288444b47698efe 0x161626e85849443 0x1e4a510ca2110f9) (w 0x2bc4f64793901e 0x9ec015802f0a86 0x2ebe43e8a211126 0x295c5d8c6c9112d))) (q (q (w 0x224c13d8baf0ae6 0x17ec28e4a579442 0x1b2c255835c975f 0x14742fa86c50d76) (w 0x19444b8689162e 0xf4020802f00ce 0x12642698a57007e 0x2884449827b10fa)) (q (w 0x1b545534a579102 0x2ed636586a49767 0x150a5dbc25510e1 0xac01784df09ca) (w 0x295c510889310fa 0x295e0b189f89443 0x1f7a394c80f0e51 0x9443444bb9901e))))) (q (q (q (q (w 0x2ef63648ba29777 0x225a3d6c80f0f59 0x2ef613d888d177a 0x150c24a8bb70d11) (w 0x169c440802b005e 0x16b25decbbd111a 0x1f7e407839d0fbe 0x224443485dd0cfd)) (q (w 0xf945ca86230032 0x1f9c3c887e10b6e 0x1ebc414881f1006 0xea425187a90f56) (w 0x225a3c8c05b00b2 0x1e423d5c6230d76 0x13e443388770782 0x150c5d885a309fa))) (q (q (w 0xac017851f10f6 0x222413d805b00ae 0x160a3c8ca21177a 0x1eec1f384c70172) (w 0x20a440187cf0f1e 0x2e9205cc7e70fda 0x2e0c44b47e18782 0x147c05c87e1174b)) (q (w 0x11d427b886704f6 0xf044408531110a 0x1e4427988771442 0x297205ccbbd1112) (w 0x1e4424a88710df6 0xf045a246fb9102 0x1e4602d80550772 0x1fa440f881d0df5)))) (q (q (q (w 0x1bee5de88890b6e 0x8a443a8a7d112d 0x1ff45a7865d10da 0x1f74414881f0fce) (w 0x1e441ce85ad0fb6 0x178443486090df6 0x222405c84bf1722 0x1bea05cca21177a)) (q (w 0x222405c88770782 0x1eaa05cca21177a 0x2e613d80b9174a 0x27a237dc2290cc1) (w 0x224413d889716fe 0x28bc25140b98172 0x11d41e083a907c2 0x1eae56c84a28f23))) (q (q (w 0x27438a87f50e45 0xd0c371409d8076 0x16b2391c6c50d76 0x249a3f0c5b714ca) (w 0x1f82532c95909e6 0x289412f47e18782 0x1c3e40b870e95b3 0x13625a2c4210a31)) (q (w 0x2b645ae4b7f825a 0x15a435f4ad982c6 0x9824f0c04913c2 0x12da5c8c7e50eba) (w 0x1afa5d2c49309be 0xea43d54bbd86b6 0xd5435e4bbf82c6 0x2a641f24bc18c7e)))))) (q (q (q (q (q (w 0x2f0e2ee8b1e9533 0xa325e2c43b0919 0x1a821a3c347014a 0xddc1454bc78d8e) (w 0x111c2614bc98706 0x19ea5e5c5470b02 0x2f361e8845708ca 0x2f3e096813113d9)) (q (w 0x25025e8c18b0515 0x65c2d74bd38d96 0x65e31186090cba 0xf1c3a588170f15) (w 0xe6422381db0456 0x16b42db865b0cba 0x176449c86090b5e 0x21e442b81971176))) (q (q (w 0x1b3c49e86231246 0x127428b41979226 0x1e2c07389a68f17 0x147c49a88ff1276) (w 0x1df25eac87b0d62 0xd430e406d80da 0x157c49a461b8c36 0x8645ebc6c50c3b)) (q (w 0x2af44994bd98436 0x200c3f6817117b2 0x62449c86971022 0xe3234bc9411176) (w 0xa5414e88d30636 0xbfc07f89aa97b3 0x15142624bdb860e 0x2c3658686c497bb)))) (q (q (q (w 0x20a43f687b517ba 0x1a3440888091006 0x24e40b88a770126 0xb1c128828b0316) (w 0x4bc0244bdf9282 0x2f8635e86bf08ce 0x24cc16380af14ed 0x1b2c5f04bdf97be)) (q (w 0x2f962f086a897c7 0x1f9a5f3cbd30d51 0x2dde32d87e796ee 0x2f7c49f8be31281) (w 0x29dc128828b030e 0x102a5efc87b058e 0x35a5f1c39d08d6 0x2fa6010814d09f6))) (q (q (w 0x2fae08f80fb02a1 0x24cc2f084e717cd 0x2f5e3118bd697cf 0x8845f6c171037d) (w 0x2fc62af86c497df 0x21ec49d8935134e 0x16e40ac8bee934f 0x20043f685af0cba)) (q (w 0x204440f88030fba 0x29c4d34bef9016 0x2fd64e989a697e7 0x7fc0b881970381) (w 0x188c32e85b90442 0x1fb42d7815917ea 0x207c40187dd1002 0xaa4347880b1022))))) (q (q (q (q (w 0x24f43048bf31146 0x24cc1ec83610d9e 0x2f7c4748be7127e 0x2f9e30e86be832f) (w 0x2e5a0cbc933032e 0x5640e04bf38712 0x65c4a04bf784be 0xc241c38bf6832f)) (q (w 0x2fe6120893c97ef 0x25025fdc5e10d4d 0x35c0a38933134e 0x65c49984e90042) (w 0x19743118bf497fb 0x204440188010442 0xe325ffc6090d1e 0x4ca600c30117d6))) (q (q (w 0xe244d3856901c6 0x38e368887b1802 0x228c1548bff04aa 0x24f449f8bdf11d2) (w 0x119c02441338bbe 0x4ce0998940934f 0x2ffe4e98a850d89 0x88411a865d0c46)) (q (w 0x5c45eb85b89803 0x16bc0ac8c010382 0x21ec367893d0c12 0x2004405881f0fba) (w 0x1a3c40888030fda 0x2f7c47488a30552 0x2f4c0998941127e 0x4ce5fe81971266)))) (q (q (q (w 0xe3c1ca831f02a1 0x15a42ab89e1046a 0x65e35e86bf08ce 0x21ec5fe81331282) (w 0x1db419c41339266 0x189431383398076 0x278411a883297af 0x1afc0cb85670042)) (q (w 0x1acc26848338d7a 0x71c0c4849b17fe 0x17641e684e90042 0x1acc1848bd497fb) (w 0x18245f98bf5071a 0x13625f9c6cf127a 0x1a1434385c50d66 0x207c40e8bf301c6))) (q (q (w 0x228c154868f1016 0x21ec365893f17fa 0x17641e68bdf11d2 0x250449981331272) (w 0x103c21b83b681c7 0x5c41404bf38822 0x38c1c38b9697fb 0x25043598bfe9803)) (q (w 0x38c11a8c0109b2 0x24e41e6849b10f6 0x2502071c9330266 0x4cc49c85d91066) (w 0x38e49980e310f6 0x234a099c4ff0d4d 0xa417f8165049a 0x201c4dd87070426))))))))) (q (q (q (q (q (q (q (q (w 0xeb42948787126a 0xf0c2a284730afe 0x2be42dd86c50cc2 0x6fc5f781710c46) (w 0x200443c883f10f6 0x1f4c40888030fda 0x5642d6880d101e 0x207c3ee86090b5e)) (q (w 0xaa406043cd9016 0x5c01088a30132 0x1b441e689369067 0x20cc4a0838d026a) (w 0x24e41ec838d026a 0x1cb42ef893d0bb2 0x24fc34688130fb2 0x2f7c47480e30bc2))) (q (q (w 0xf0c57a807c879b 0x201c3908787075a 0xa438487070fea 0x16b4358816501ee) (w 0x1824130825f0846 0xc744698bd9006e 0xc2418d831f0712 0x20743aa87b5079a)) (q (w 0x202440f88290fba 0x24fc49e868d1016 0x17642f085df1272 0xf6443c883f10f6) (w 0xf365ef88e901c6 0x1f743678a811279 0x5644a0880b103e 0x1f6439688330392)))) (q (q (q (w 0x2f4c49f868d1026 0x23a4071838d026a 0x228a3eec3cd17be 0x72414080210132) (w 0x97c5fb815902e2 0x207c41487550ebe 0x2f64346880b1012 0xe244698bd3127e)) (q (w 0xf343ee83090636 0xe265ef88e901c6 0x188c36289bb1269 0x200443d86090cba) (w 0x1a344a088111006 0x8d41108bd3127e 0xe261c48241127a 0x4ca1e6c021019d))) (q (q (w 0x2f5c2dc47dd8bc2 0x24f4140827d0136 0x17642ef81711272 0x97c0ac81c9037e) (w 0x20a43aa87ed0ebe 0x2044404881f1006 0x24fc14e868d1016 0xc2418d88d30fba)) (q (w 0xd8443c8857071e 0xe245ef88e901c6 0x13fc3544af98042 0x2f844a04bef8bc2) (w 0x13125f0c38910f6 0x16dc23783c313b6 0x188c2a2865f0b72 0x20fc42b86bd0d7e))))) (q (q (q (q (w 0x1fb4400894110f2 0x20a43da88111006 0x24fc49b868d1012 0x1af4320893a97ef) (w 0x2fdc5ffc9391282 0x24f45f78be117d2 0x2be41108241046a 0xe245ef88e901c6)) (q (w 0x2f862f086a295f3 0xa04419815917d9 0x1d543af872d04be 0x204c40f88290fb2) (w 0x24fc349880b1012 0x4d4469829b17c2 0xe3c1ca83090636 0x2be445180990712))) (q (q (w 0x20ce5ef88e901c6 0x269a57cc38917c1 0x250435e86bf0ab6 0x2f7c474887b17ee) (w 0x8d449e8af917fe 0x38c41982210482 0x20643c240e38712 0x8040ff827c8713)) (q (w 0x20643a6822b0f0b 0xc5423980290e0a 0x2f5432e865b062e 0x18245fa86230d66) (w 0x21e441f86d1126e 0x207c40e8361032a 0x204440188011016 0x1a3c40488290ebe)))) (q (q (q (w 0x2f7c47482d311a6 0x250414a82e1127e 0x1e1a419c93301c6 0xeb43838787900e) (w 0xfd417f49a78052 0x24f4367894087eb 0x1b12419c83315f3 0x188c4a08be996fa)) (q (w 0xa4375874c97db 0xc5c18a86eb8456 0x197432d8bd508e6 0x24f449b86b30c12) (w 0x20fc36786d117d2 0x2fb44a0836110f2 0x264140827f040a 0xb7c45181951066))) (q (q (w 0x2004405881f103a 0x1ed43af88111006 0x234c34788091052 0x24fc5ef88e905a6) (w 0x2076071829505c2 0x1afa419cbe71265 0x1ba40024b7d96fa 0x1db63b6803a8dd3)) (q (w 0x202441487b516f9 0x20744a088330d26 0xb8449f82df1146 0x2f7c47480e3052a) (w 0x25045e98be681c7 0x188c2a28a8a903b 0x24e44a086bd0d7e 0x24cc07189230bae)))))) (q (q (q (q (q (w 0x298240ecbd3103a 0x19fa40ec81d17a6 0x2eb221dc6790876 0x200c40084750c3a) (w 0x248c49b868d1022 0x187640e893f01c6 0x1a5c10f81d11275 0x24d44dd823517b2)) (q (w 0x1b142a28581026a 0x1f4c23a819510f6 0x248c346880d101e 0x23a440e893f01c6) (w 0x293c49c469797be 0x188c49d86411067 0x1fb430e89330d2e 0x24dc34688111006))) (q (q (w 0x24fc07189230da2 0x1a1c180461d903a 0xa43e5870a8d2f 0x187630e89408e17) (w 0xce25d6c609161d 0x16042648137077a 0x15242a3833897a7 0xc5c130433997a6)) (q (w 0x81c13e4bd380e6 0x187457c4bd58412 0x188c2a286c08c3b 0x20043e9865f0b02) (w 0x20444068803101e 0x1afa57cc4750d1a 0x12457c89370ab2 0x90411a8135127a)))) (q (q (q (w 0xe3c1c8811f0442 0x248c43d831b1322 0x207449f861d01c6 0x1b0409a8aca95f3) (w 0x196c1108623072a 0x1af2565c475161e 0x24f449d8bd98c62 0x200c400861d1596)) (q (w 0x203440787d31022 0x2be4469829d0d1e 0x207449f8bdf11d2 0x1824565c0e31246) (w 0x1afc5e08a8497cf 0x9041ca8197028e 0x15142358580832f 0x20ca542c6c10cfa))) (q (q (w 0x24cc54286230c6e 0x9041ca8135032e 0x2b2c3038be7127a 0x1874071892310f6) (w 0x1f4c40888030fda 0xa74347880d101e 0x2f7c4748af911a6 0x1afa0cbc81d127e)) (q (w 0x2ff40df4a858aae 0x228c01281590132 0xe54184814d04be 0x2fe2565c87b071e) (w 0x24cc5658221171e 0x1d7c0cb8937150a 0x200c41487551002 0x202c4088809103e))))) (q (q (q (q (w 0x2be4469829d0d1e 0x23a440e893f01c6 0x27c20cbc61d17be 0x1d3440c870517a6) (w 0x197c0ef87850456 0x21e441f84750cb6 0x2782382c8a306c2 0x20fe35f8bc10ace)) (q (w 0x3042a283df0991 0xf7e1c981350d7e 0x5640e185d31065 0xce41ef830904be) (w 0x9fc140820502e2 0x90441f89330132 0x21e442b8705127a 0x21ec0128361032a))) (q (q (w 0x1d5414a861d16ca 0x1fb4400880b103e 0x203c3e988111006 0x20a43da875f101a) (w 0x204c3ec872d1012 0x234c5ef88e915ca 0x65c16f88a305a6 0x24fc07189231282)) (q (w 0x2df449940e3903a 0x1ed40718937150a 0x234c57288091052 0x65c16f82d31146) (w 0x2f7c474881d127e 0x752071c9410c3a 0x1c3c01d419783da 0x185c30c80368673)))) (q (q (q (w 0x1876095830087bf 0x97c382c80f0ead 0x1cb601080d88e1f 0x25023aac29b1391) (w 0x1342071c0e30686 0x107423447578932 0x1ed659788a28ebf 0x10742d386430bf9)) (q (w 0x19e422d86808fdb 0x200e20e85149003 0x150c406c0350661 0xab41b6480f821a) (w 0x5a40ea481d8282 0x20a62188420903f 0x54a419c05717d5 0x164123415380ae))) (q (q (w 0x54602b8150848f 0x53a0aac05702a9 0x164124414f80ae 0x90e02c82428493) (w 0x123a122c0590489 0x16c246448f80b6 0x124602d8490891b 0x1c6241fc05b1789)) (q (w 0x7a40b749e185ae 0x1ee004807a93e3 0x11e200fc007003d 0x1c00d447980a6) (w 0x76003801c8037 0xeb223bc05308ed 0x541e343ad801a 0x6060098180878f))))))) (q (q (q (q (q (q (w 0x59a0c1c0130305 0x14411541678016 0x1f6004807c8457 0x50a0a2c04f0289) (w 0x1441164143809e 0x8be028822e845b 0xd1a361c6cf0d85 0xb945f742c98592)) (q (w 0x2b2e1568afc868f 0x2d2257cc49d16b5 0x127458b4afd856a 0x1b6035806c962f) (w 0x276a4c6c0131319 0x1bb400249db8022 0x1bb63848028800b 0xa2383c7070051))) (q (q (w 0x1c5401d40298e1a 0xee38b803a8e13 0x114a1cdc7810735 0x1f643de44538f3e) (w 0xe6e3ec839a8e1b 0x1cea38ac77f0e5d 0x206438e4717902e 0x1cbe40c87368e3b)) (q (w 0x1f0239bc8190f35 0x201c380473b9032 0x1c7e403871e8e03 0x1239cc8070e71) (w 0x1fd43764005900e 0x1c263fa87088ddb 0x1cfa01dc7cb0075 0x1dc43a8473f8ee2)))) (q (q (q (w 0xa63b880288ea3 0x6a00fc00f003d 0x3c00e401b801e 0x7e026801e803b) (w 0x7200dc04d0035 0x5842d7401d809a 0x50415b8370809b 0x17f40f686048ee3)) (q (w 0x1e062ea86a68eff 0xecc259479b89e6 0x125420d850b0f3f 0x9bc0fa816a8f7b) (w 0x1f2e04387c184e2 0x142c29c877f006d 0x17f43bf86208fb3 0x1f2e12787ca8feb))) (q (q (w 0x1f62403c0af0519 0x26ba3ecc27b0a6e 0x42c2594817849e 0x26447648198972) (w 0xa7c44e4b49914e 0xa8444c4b5b856e 0x9a44ccb5b116a 0x2d04140402780aa)) (q (w 0x17f25adc4c51683 0x15aa5bec6650cd6 0x15c22b5c56f008a 0x2c1447c456f8086) (w 0xf9a5c7c8c912da 0x25ba5e2c4750032 0x118c1eb4bdf8c12 0x2fa609780b297cf))))) (q (q (q (q (w 0x74a5f5c5d10b89 0x17f25f6c6050efe 0x4940a84bef87be 0x2fde04c84c897eb) (w 0x2fe6047832704dd 0x2ff61fd83ff0cf5 0x2ffe239846f0e21 0x300622c84630821)) (q (w 0x22d2601c1cd0c01 0x232a45ac8b3053a 0x22d645a82a70566 0xacc4674c058d1e) (w 0xabc45948cf9172 0x128a467c8cf0572 0x14862908c078756 0x1a92604c6ed0e65))) (q (q (w 0x22040244c0b85c6 0x303e27f86a4981b 0x3046029804f0b01 0x302a609c5d50d41) (w 0xb443524c0b89ee 0x1a8a60bc4f7182b 0x1a141464c198b9e 0x30761148b0e9837)) (q (w 0x2d2a38dc71b00f9 0x202260fc4c31712 0x11d44964c2195a6 0x8a43b84c2392de) (w 0x309e054828c984b 0x15f2614c22906d5 0x5cc4c54c2b88e2 0x2a4269417382ee)))) (q (q (q (w 0x16c45af8262985b 0x58c5afca97153a 0x30c626f86a0985f 0x28ce03b8a3315c1) (w 0x1712619c4eb0d49 0x117c4144c358c5e 0x30e60b18a42986f 0x182e30584730cb5)) (q (w 0x6921f4c01907d1 0x1e41304c3b8032 0x30fe2738412987b 0x128a619c2e31865) (w 0x81c0cf43a18742 0x1ec42524c418406 0x7600e81a29887 0x311638183a10dd1))) (q (q (w 0x2622558c5d11561 0x15fa622c339188a 0x1a142e34c47822a 0x1c00080be9893) (w 0x13dc45240018012 0x94c1464c4b89be 0x313e2368580989b 0x1f0a615c5271855)) (q (w 0x26223e1c52f0dda 0x302628c11d0a8e 0xf9a629c119022a 0x24d262ac46d077a) (w 0x21ac0244c578a46 0x316e217848c98b3 0x43a4cfc179133d 0x18540264c5d810a)))))) (q (q (q (q (q (w 0x317e3058702809b 0x1732630c1630345 0x109c2bf4c63831a 0x1c243994c658b02) (w 0x146a634c14318cf 0x4ac0374c6b8256 0x31be00c83e498db 0x30220d0c1710341)) (q (w 0x15f4089814308e6 0x94c3444c098afe 0x1e42524c71893a 0x1c7c03e4c738a4a) (w 0x31ae635851498eb 0x1e0263bc3ef0765 0x2ac146478189fe 0x31ee546878e98f3))) (q (q (w 0x256a5ffc05317fd 0x28341304c7d892a 0x319e6338144941b 0x12ca63fc4e1096d) (w 0x15fa640c49309ba 0x160a641c13f01ee 0xf82642c57d022e 0x1c043834c7b98f6)) (q (w 0x322602f84ba990f 0xdba645c4310765 0x1a9a646c2b70282 0x138c4c74c8f8b9e) (w 0x324601487a6931f 0x324e00a8011098d 0x325602b805b0b45 0x169264bc493096d)))) (q (q (q (w 0x325402b805b04f6 0x16c51085a0992b 0x14432f4a2180ae 0x14c425b405380a6) (w 0x14ec63b465f892a 0x2b5264ccba50972 0x1b5c5094ad5855a 0x2b944ee82609937)) (q (w 0x8fc33e49dd80ee 0x32762778a1295cb 0x327e26a846307a5 0x2fb2650c62f0b8d) (w 0x2fe44f74bed8d0a 0xc3c156870e93df 0x62c16781c48e1f 0x9fc10282809947))) (q (q (w 0x159c32586c4994b 0x32a6162828a994f 0x268261ac5a71869 0x26a448249a182be) (w 0x32b61a982fe9957 0xce2657c125029d 0x32c613f8ca5066e 0x4ee189813b06e1)) (q (w 0x2c4a659c0610d11 0x287c3474cb582c6 0x4645eb4cb78cb6 0x26742dc828104fa) (w 0x5e43ed830f13ee 0xc1a5ebcb5d15b2 0x1d8265cc30103d6 0x26445849b99372))))) (q (q (q (q (w 0x289e513825e9977 0x16b265ec54717ed 0x2bd265fc8211772 0x1ec42534cc18782) (w 0xf144c544a780ee 0x176c209498b8786 0x3041b282829987 0x29b438a8769034a)) (q (w 0x6457a87bb0f7e 0x6960bc80990782 0x131c1b2cb930b75 0xcc018861e8f7f) (w 0x331e046826e998b 0x325a664c1650b5d 0xc443584c9789b6 0x4940a94ccb8c2a))) (q (q (w 0x3336094835c824b 0x268a667c45f0a35 0x1e4668c3ab074a 0x334e251816502be) (w 0x33561a186cb0d7d 0xc3c2c18b6d0d61 0x33662ea83d099af 0x15fa66dc6410d79)) (q (w 0x33760a08ae114fe 0x36406a812102a5 0x2c4c3bb836a99bf 0x1672589c1630452) (w 0x2daa670c5a10d32 0xc3c4fa4b6b861e 0x3396114819e99c7 0x13ac673c2e50d49)))) (q (q (q (w 0x172431d818e99d3 0x1b5c550463b8b8a 0x1ddc5488b1499d7 0x2f72676c14106da) (w 0x58c58c4bdd951a 0x33c63178ab099df 0x17fa679c4a104c5 0x154c35f4cf583a2)) (q (w 0x8945ea865c99ef 0x13a627484d299f3 0x3e467dc0f50949 0x3cc07784a481f3) (w 0x128a67ec0f906da 0x277267fc425084e 0x84412249dd856a 0x29ce539868e9a03))) (q (q (w 0xd34368855b0d7d 0x34162b286be9a07 0xc66376876b0631 0x13123b5c99d0501) (w 0x15246234d078136 0x34263b48280988f 0x131a685c4950975 0x343e3488d0d9666)) (q (w 0x1aa2688c18f0b99 0x2b82689c6d50bb6 0x313a3d8c0770f62 0x148c6214c4f8a8e) (w 0x1a9a68ac30f00ee 0x2ccc56d4d178bae 0x346636686ba9667 0xc1a61ec30d1879)))))))) (q (q (q (q (q (q (q (w 0xd7a68dc1d106aa 0x321c00d4d1d843a 0x34860e883069a3f 0x1b8a691c5d30b8d) (w 0x6242e54d258c62 0x97c0ed836a9a4f 0x1b4c553430b8616 0x34ae199836c9a53)) (q (w 0x11e256fc60715bd 0xdaa696c5830892 0x55c12f4d2f83fe 0x34be1028d2e9a63) (w 0x34ce36783490d79 0x1b1269ac21b0321 0x2a453b4d3786a6 0x1b1433286be9a73))) (q (q (w 0x191c2b186c49a77 0x34fe23385fc9a7b 0xc6c4874d418a2a 0x328e2eb8ca29a87) (w 0x351620e86330bf9 0x1a926a3c5230945 0x6726a4c4ef0d92 0x5c40e24d4b8d56)) (q (w 0x353e1cf85b09a9b 0x99618b807304c9 0x31be1e083a918dd 0xcea68cc5531a31) (w 0xc3c521476d8eda 0xea451c8ae89aa3 0x2ba618a8a429473 0x1bec3b8844b08ed)))) (q (q (q (w 0x33d26a9c2291656 0x102a6aac5a70c8a 0x1b5c64e458f8b1e 0x355e2ee86a8993b) (w 0x304a51cc0771471 0x13e43504d5989f2 0x2f26aec5db1ab7 0x57c1314d5f8132)) (q (w 0x5840ad89a29ac3 0x2f26b2c5af1ac7 0x359e04b84c5022e 0x5de0bb8c410b71) (w 0x26240cf81df1349 0x113426241df82e6 0x5dc0ef444d898e 0x26820efcd631aca))) (q (q (w 0x1ac24d0c3ab074a 0xb6c0b54c41861e 0x17326b4c26f04e6 0x290a6b5c5a70c82) (w 0x41c0a84d6d853a 0x35c60f481d29adf 0x342676c2bb19d9 0x2a5c2d64d7389ea)) (q (w 0x35de21f83b29aeb 0xc0a5ebc29917ad 0x2ca26bcc10d0202 0x2b12594c05b00ae) (w 0xe642614d7b9912 0x35fe043886a9afb 0xeb43c186e51ac2 0x151459c842b1afa))))) (q (q (q (q (w 0x127c428882f1af6 0x2024546880b153a 0x2d42b9850707b2 0x1a4403884bf0d16) (w 0x30341ce84b30976 0x1e0e01f803d0082 0x1c42574c16515d1 0x1a7c0df4d61844e)) (q (w 0x360602c80550386 0x360e016802f0c41 0x251a1d8c3ff0761 0x14942bf4947938a) (w 0xa5c13e4d85827e 0x361453f84a49b0f 0x333c5624a7f80f2 0x30f44d04ccf892a))) (q (q (w 0xc3c6208a431a96 0x30f654e8a5b055e 0x36006800b0b65 0x8aa2d9c6cb14c5) (w 0xd2c35e4a638e9e 0x1afa6c4c64d1a97 0x36362b48d8b869a 0x171a585c6131615)) (q (w 0x13b42cd4d8f8312 0x43401b4d918916 0x137c2594d938882 0x365e07285169b2b) (w 0x19726cac4931b29 0x3666114868f143e 0x366e16d82dd0045 0xda6cec0bb0ff1)))) (q (q (q (w 0xc8c01b4d9f83f2 0x9341368da18642 0x9b40848d9e9b47 0x29541464d9f84e2) (w 0x148c6694da5851e 0x1bf400e4cd3945a 0x2f544c5833902b6 0x276453685b90782)) (q (w 0x26413e81191022 0x76404899d0502 0x17746d3c2cf0d45 0x36ae04684b69b53) (w 0x35a610cc210d21 0x30326d6c0d900ba 0x169c4464daf8aa6 0x21f42ab8a209b63))) (q (q (w 0x36ce54b87b69443 0x323429185410ee9 0x219c25b822910f6 0xb6c16e826910d2) (w 0xccc1b988750662 0x2e4341802d0056 0xc2464a88850d4a 0x2cac3f38b4e86e7)) (q (w 0x21d443485e710da 0x195416b82db058a 0x2f5c43445419112 0xcc453e82e110da) (w 0x2224304854118b2 0xdcc35e86230b7a 0xf4016802b0082 0x1a84428804b007e)))))) (q (q (q (q (q (w 0x15c57143738d4a 0xc3c12f405780b2 0x1d7402b887515c7 0x58c43885af0fca) (w 0x1e7c43d40578c12 0x178443a88671a2a 0x15c43482e105ca 0x1a8405c8683005e)) (q (w 0x325444286a5052a 0x1c4061405786e6 0x2c3c3ff8d690e52 0x1a1401688770032) (w 0x9f23cfc8690c12 0xccc6468773133a 0x15040bc86230d7a 0x5043cf85d51112))) (q (q (w 0x21a4433886d0452 0xb6c16e82c510ea 0x182402b886b05ae 0x221435282950d42) (w 0x2e1202bc373192a 0x2b421b9c05b00b2 0x21ec1b985418a46 0x176c43b83b30966)) (q (w 0x1a0c01780571122 0x325444286a10172 0x2bfc4354057912e 0x29f653e88748f3f) (w 0x146a57fc1930385 0x19428b4b4f81d2 0x1ac40ac879e970b 0x2a5c52d85af16ba)))) (q (q (q (w 0x354c4334db58d0a 0x1f043d2831300fe 0xe9443580051aca 0x16bc2d68b5d02b6) (w 0x1a14428804b105e 0x31043cf47a590d2 0x1e944e588230d62 0x1ff437d847302d6)) (q (w 0x22142918db50eea 0x225c36586c910ea 0x104c34d85e110d2 0x16c02a802d07b2) (w 0x127c1db80570d0a 0x22123cfc609005e 0x22223d2c5411762 0x1e9443b4bb19b62))) (q (q (w 0x1e7e02b86090f3e 0x22446a9c6c7112d 0x15a3cfc0570f3e 0x2e442d64d539aa6) (w 0x21d41568609061e 0x219c62c88970d96 0xf40208081010e 0x1c41ce8057007e)) (q (w 0x12cc6a98891096e 0x1a0c05c879f10f6 0x13fc279809080af 0x1c4580887a8f3f) (w 0xac12b879f10ee 0x646c088689603 0x11d42dd83e702e2 0x21f443388850782))))) (q (q (q (q (w 0x2c0426f84f709de 0x22240b7879f10ee 0xb4015888d0b4e 0x1f6c4fb825700ae) (w 0xae3f187971476 0x1a0c27983b30975 0x1f8c51d8aec8f3f 0xac3cf887b0752)) (q (w 0x2c0601780b900ae 0x219c27e8d471109 0x1f8c51d83a91602 0x15c015879f10f6) (w 0x2b82580c02f0172 0x13e443388850a46 0x21ec580887709fe 0x1f8c51d802b0f3e))) (q (q (w 0xae02b80b9005e 0x1784434860916b9 0x2c0602b84f3167a 0xc5c2dd8b7b0d61) (w 0x221438381710a52 0x21a427780051b02 0x21ec0b2815f073e 0x2e5454085ad16ba)) (q (w 0x21dc1e086091616 0xb4417816f1602 0x95c02b88510096 0x214643e88890056) (w 0x137c43b8b9510f5 0x22342d3885109ce 0x1502015c0570056 0x137c43d88518c12)))) (q (q (q (w 0x139c43b84e5110a 0x50453e4b0180ae 0x1edc597857f10da 0x17d428a4a7d8fa2) (w 0x151435d8c0d0c9e 0x17844348db514fa 0xf4020869f0d32 0x219c05c8683007e)) (q (w 0x13e4442852309fe 0x2cf402b84f310f6 0x29f643e805709e6 0x15044428b291819) (w 0xfc01e80410f4a 0x225c53e88770172 0x19545808db10c12 0x2ca604384ba8f4b))) (q (q (w 0x29f41d987a510f6 0x2c046d88609112e 0x1a0c017802b10d6 0x225a015c6550172) (w 0xac44887a58c62 0x1b4c5818ad090d7 0x16433d867f0c0e 0x224444687a500b6)) (q (w 0x31bc4334a7d8056 0x221427284fd10fa 0x16b43f185410f2e 0x164435867d0c0e) (w 0xea46d8888900b6 0x177443480570d32 0x2234015889114fa 0x139c2ed8b3c90d7))))))) (q (q (q (q (q (w 0x15c43d886b10ee 0x21ae6d8802b1122 0x16c02c87a50cf5 0x17bc28d8c0c8f4b) (w 0x1e7c446805f0d06 0x21ac01780b900ae 0x29f6020803f007a 0x36940b189f910d9)) (q (w 0x1e9434f85dd10d2 0x21c02e8c5914fa 0x21dc038888d0782 0x137c279879f10fa) (w 0x22446d8888910d6 0xf4020802f0056 0x15c05c8685007e 0x19ec35986808057))) (q (q (w 0x2b7202bc05b00b2 0x224c1ce80b98c12 0x1b3464a479f8056 0x16c40b18d7e8f4b) (w 0x12dc346880b152e 0x15c2ef83ff10d2 0xedc1d9879f1122 0xac4498683005e)) (q (w 0x157c606479f873a 0x21ae01e803f0082 0x21c40748ba90a35 0x1043588309181a) (w 0x1a14341803f007a 0xa415a8ae890db 0x21c3c4886718b2 0x21ec1d684bb09ea)))) (q (q (q (w 0x20bc02085230a52 0x1a0c025803f007a 0x10ac1ec802b1126 0x29f66d7888493f3) (w 0x16b46be886d13f2 0x2a5c52d8a8d111a 0x1824346880b1012 0x151401f803d0082)) (q (w 0xac449886b10fa 0x2234304886c9603 0x2b6c5d84b038f2a 0x21f43468809151a) (w 0x224c580887710d6 0x29f2580c5450056 0xfc01e80410a46 0x12cc43d8b0314fb))) (q (q (w 0xac44986831602 0x2c0e64884789603 0x33fc5058b3d81de 0x30342af887d094a) (w 0x1bc4026857d0afe 0x2a5c51689d9151a 0x202c40888091026 0xf441780410d1a)) (q (w 0x224c2a2804b007e 0x1046d7404b8056 0x21d2417c03f007a 0x18c459c867d0d9e) (w 0x12cc27a888d10ce 0x20bc442804b10f6 0x1514341805b00b2 0x174444485df10d2))))) (q (q (q (q (w 0x2c04448805710ee 0x12e01588930f3e 0x21d40b187830b61 0x2a5c04386cf18b2) (w 0x18c415e880b0cfa 0x223443388850d1a 0x12cc25d84f509da 0x21ac53e887d10f6)) (q (w 0x21dc2ef88690096 0x16401f803d0082 0xac449868300b6 0x1e7c580889100ae) (w 0x15e18782608097 0x2a3456d8ae71819 0xf4020868d1012 0xac4498545007e))) (q (q (w 0x141a025c04b1762 0x12cc25d80598102 0xecc2a0887b10d6 0x12c3038683005e) (w 0x1e0e015888507b2 0x2ccc346479f8d9a 0x224c3c18a21105f 0x1e0e3cf85450056)) (q (w 0xb401785a70c3d 0x13b44fc88848f3f 0x29f443e887b1afa 0x16b4436839d10d6) (w 0x202454b8a5b151a 0x181c2a2868d1016 0x21dc30f802b1126 0x1e7c6c188890f06)))) (q (q (q (w 0x219e025802f005a 0xedc434c05f096d 0xf5c2b6840b0a36 0x15401e8041005e) (w 0x1e94435868300b6 0x21dc30f85ef10ce 0x1e7c4448d830f06 0x225c016802f0096)) (q (w 0xbe18b8a42805b 0x3034438868313a1 0xb401f803d0082 0x12e38f807a805b) (w 0x18244488b8306e5 0x3a41824055805a 0x12ac35d85f700b7 0x1ac41848871111a))) (q (w 0x225c4058a5b00aa 0x9ec28f86850d1a 0xac449802d1102 0xb6199881c8057) (w 0xdc202ac82d0d19 0x74c302427b8452 0x1124228865a86e7 0x893))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,153935386189829),(2,1787965338231554052),(6,23891640325),(13,145138219417609),(14,4203830680715130546740887322179568127218597892),(15,145140367032329),(19,13423149193),(20,15089778950057228369924),(21,1859729),(22,96721112662291393035018265),(23,544966344794472477),(29,14942214005766452543494),(37,1787957641247653909),(38,23891124265),(41,202317723713553),(42,8120729636),(43,1387144423116546068),(44,74961665934850811890303125),(45,986391685037965482),(54,15705358491),(61,1243022086335823893),(62,1243039678521868309),(78,193134968324319696343904944134),(92,8121098308),(93,15089787958356128956422),(113,954869236425367636),(124,186922681475101),(146,1008928924963709084),(153,1121523864054464665),(157,11806208971939439157273),(161,10625612834976808796184),(162,10625756950164884652056),(167,864779649745649816),(168,1008894837821505688),(169,1008911880453079196),(170,1008911880453079192),(179,10773132750418941878306),(185,2089281327771039405301755927379972),(187,108209781791902498289950756),(192,10846928735012546469922),(193,10847144907794660253730),(194,188421),(203,130307832791211),(204,693263348474096233524249149460),(206,66526628192324),(208,1071983720074371111),(210,255041944922882354341159968793),(217,1153058409375244441),(239,267919925828286292564210884137143912035537898486939652),(273,1058472920119468213),(277,11215908654132681343016),(278,11216124826914795126824),(279,11216124835161333678124),(289,864788446912544936),(290,1080961229026328744),(291,1080969475564880044),(292,1080969475564880040),(306,11363446580123690835993),(316,3473529),(317,96718234826097957221507104),(356,869295345343127705),(378,8191345281054270775475),(389,96725429056287803458363437),(396,188186231035228624215785734148),(404,105565801365684),(405,14228742341),(412,14351918195407746891782),(419,1153058407294771353),(434,188573156950054),(436,12987016787982039982112),(441,71939757254709658328088748),(452,3219781),(461,1932084926770348099),(464,1531274456545730627),(470,11953868503918762827842),(472,1049460223776555205),(477,1477228511432826888),(483,12027664488512367419458),(486,60755311598650549368701076),(495,1085497818096042128),(497,3481929),(500,12101424440460393652249),(506,71939794188723605458084010),(541,9445818464106941358256),(548,1657386792527847503),(550,188022327468054),(553,126941269766614630185648198),(571,12396644407632502292552),(572,12396716465226540220488),(582,1008921229322191048),(583,1080987069898670284),(584,1080987069898653896),(595,3136252770294392332313),(628,8191322758109136625814),(656,186923486978125),(672,59380138156105),(693,1144037465621479638),(695,9371954918370892693679),(706,1040453574143418569),(711,557140423262763411513529344136),(729,1148554809680863401),(737,999919527894007995),(773,1657386792662081613),(781,16108069098),(782,8228103644170304241823),(797,72846340961487381033566376),(815,1013430327178862740),(842,206716306726967),(843,950363987597811866),(865,1148550411030372527),(882,1751936541212590084),(883,59379332710420),(884,1769950939722072068),(885,1541621601013594069809542570573828),(886,14794631044877875544068),(887,12949965645805820968966),(888,3514721),(889,1896097360766238773),(890,23891681348),(891,13023910282176974364720),(892,3547457),(893,13577312604387119996969),(896,3252489),(897,14315015698961427202052),(898,3449141),(899,14610163604140780027908),(900,14794640053176776130566),(901,14942204997467551956996),(902,3514711),(903,1896051180807946265),(904,1582216129875072045039775274549252),(905,14610172612439680614406),(906,3547417),(907,3186983),(908,869297544769216676),(909,1747442836787363861),(910,3219733),(911,3252501),(913,77078171666487937311948987),(916,3449113),(918,65289410679062857581273236),(919,3219749),(923,3219787),(924,3252517),(925,3219805),(926,3252519),(927,3350823),(930,3449129),(931,3448953),(936,3350833),(938,11437373172956055117849),(939,999919528296767686),(942,3547445),(943,71939757236704607144108230),(945,3449143),(948,3547447),(949,1860017436120891414),(950,23576378015458226969116678),(952,96717644530287597978984473),(958,128658297209010),(959,1071985919098699949),(960,1121523314298650777),(962,1396146674501820463),(963,3252549),(965,122060556427418),(966,12064521930267762491398),(968,34155954870292205582065737),(969,3449161),(970,3121273),(971,3514697),(973,1121523315104096440),(981,50583239688228),(982,3449173),(984,3394583748519991353369),(986,103370979681136873533243447),(988,3449175),(990,71032620136623418419798216),(991,463918595072901142),(992,828761849185239188),(993,237712598167494355054963589124),(994,3187039),(997,117110337872040),(1003,495452590168531014),(1004,71939757254721205549359317),(1006,1121506820483260569),(1007,28254445676),(1008,4058770141606545268804),(1011,3023207),(1013,3449191),(1014,1062978720179642575),(1015,77380144655277889508679840),(1018,8855509141299683492042),(1024,9445818463007429746864),(1025,8670969634721743126735),(1027,968378385838825650),(1030,923343489412268188),(1031,8265136757100646998196),(1035,15168348341),(1036,972894631594852509),(1037,207265190346812),(1038,96717644530288698296016921),(1039,8633891473697612832933),(1044,128656686538949),(1045,27984953380),(1047,544992186069606473),(1049,123156108107928),(1050,66526158331940),(1051,206716306726965),(1053,8892402627248079315110),(1054,8781695141208057831625),(1055,1067476271016558792),(1056,77379554490082916455153817),(1058,1153061707239137463),(1059,1121523864993988761),(1064,62128917225545),(1076,990910679573217435),(1100,819747501359243321),(1114,819754099503210553),(1127,864790095776915513),(1172,1008922878186094661),(1187,767592345487157418819263586345),(1213,864790092622274615),(1214,864791196093849657),(1215,7084369445960928378933),(1216,7859141737249454194841),(1217,7969952822025031950489),(1218,7969961829224420925593),(1219,3121509),(1220,14462598659850004201478),(1221,2089303612203088261587729538662404),(1222,255039224581488759049782689796),(1223,8523409194030192017609),(1224,869299194237984922),(1225,9408897944465281007823),(1226,34156213174254881401921609),(1227,2809977),(1228,66526762426438),(1229,23892107372),(1230,3383607),(1231,4464575970687949660201),(1232,210470662604424519479776559108),(1233,188186834870868059434057252868),(1234,14499483139698522718212),(1235,1703910595355922394420617379184644),(1236,15033917536),(1237,71939757254702510428618896),(1238,104466155389082),(1239,15168348338),(1240,3468402264857574424644),(1241,229254349103124),(1242,129208120131762),(1243,1148550411903025342),(1244,1400652473219588116),(1245,1148540515224240272),(1246,3468402264857574031380),(1247,188026622558295),(1248,8781708649257825312970),(1249,28413151353713248679927833),(1250,11437445230550160171049),(1251,186923151433801),(1252,11437373172956122243097),(1253,3481957),(1254,25300926532),(1255,7121289991998116454554),(1256,999920078253867195),(1257,1148548761293119647),(1258,544759813722670512407171031194),(1259,186926976696405),(1260,3481959),(1261,2089303614319446410256819423412228),(1262,544982288182976537),(1263,3088741),(1264,1121502422638174372),(1265,7010609527555657932954),(1266,8744747603266966757530),(1267,1067464723593920656),(1268,1148554810352320734),(1269,1076469725167599760),(1270,1121518367436087446),(1271,527424119073666837143614800016),(1272,12080996517),(1273,77380661380308926490812592),(1274,3136275288292529184809),(1275,3383655),(1277,1013430327178879126),(1278,77380144655278989020307616),(1279,1121496924677259414),(1280,20737630264),(1281,968391031363518614),(1282,12101528030948740333576),(1283,66801010733996155004666020),(1284,1121528813937238197),(1285,1612476689999913039),(1286,1715904447135522836),(1287,1153058408301502617),(1288,8120631301),(1289,1153058408301600951),(1290,8670969634171383308475),(1291,544992184458739750),(1292,8080619763022815215764),(1293,1153058409375342775),(1294,9408825884121859932310),(1295,3088753),(1297,1067476271821963420),(1298,2924853),(1299,306277763768557604),(1300,8191322758109673889942),(1301,1121523865061073065),(1302,3416405),(1303,2793801),(1304,999917878962200774),(1305,3394583746320766631961),(1306,1144051209113092180),(1307,2924885),(1308,382846104058011673),(1309,3514709),(1310,544986138151518264),(1311,75264524646595421894131848),(1312,1013431976647631002),(1313,544968544019193892),(1314,8080633286466685280406),(1315,8080642293666678038678),(1316,1148541614467752086),(1317,869299193969549462),(1318,1148524020402397338),(1319,1612349146651091017),(1320,22817710085),(1321,1153058408234655928),(1322,126456656363687),(1323,3800344561398210437140),(1324,1121523864994226360),(1325,3416445),(1326,15168323771),(1327,1153061708514517182),(1328,1153058409375342761),(1329,14905257468874591666216),(1330,981904030073552968),(1331,6973698021711395790996),(1332,8670969634171383308442),(1333,1058466323385409690),(1334,3481897),(1335,1121500773102297238),(1336,77380144830941916288123055),(1337,544996034964029478),(1338,77380661380311126722076848),(1339,869297544769233046),(1340,14832795845),(1341,7121298996998348021926),(1343,29319919527918514207105053),(1344,23891681316),(1345,70126220762173494508462216),(1346,1153061707440644286),(1347,9371950397727291392174),(1348,1121515067961417897),(1349,495452590168531017),(1350,3383639),(1351,2629943),(1352,3449209),(1353,1153058409979510985),(1354,3514649),(1355,3416421),(1356,1607825203843858440),(1357,3468402264857574424596),(1358,3416373),(1359,544987237797265430),(1360,1153058408301600949),(1361,1153058408301519029),(1362,196825936937063),(1363,1153058409979633880),(1364,421967250557172199599835668075926960259076),(1365,4464621025928227291209),(1366,696325),(1367,927846537807249552),(1368,8892402627248079429833),(1369,1153061707843354831),(1370,1153061707843297487),(1371,2924841),(1372,1148521271623344282),(1373,8781695141208057634985),(1374,1612345297286537254),(1375,1148524020133961878),(1376,2916357),(1377,13171245515396144726036),(1378,999920078253891738),(1379,986392784549593258),(1380,11806208975238511108144),(1381,10330469444392132485142),(1382,20737523748),(1383,1148554810352296158),(1384,59379802611785),(1385,227055460081734),(1386,11363577191111565156377),(1387,23892369516),(1388,486421748863377449),(1389,1540287703718486089),(1390,8121057348),(1391,195728975241289),(1392,1531274456545533977),(1393,1387144423116546084),(1394,77380144857966262831554733),(1396,66524212011053),(1397,196828621758567),(1398,1531270607113986073),(1399,96717644530285399425548319),(1400,11437373169657520111641),(1401,11806208971939237896224),(1402,1540278906014588953),(1403,132042519879907102740454599140095184388100),(1404,8634076146023695745211),(1405,96717644530287598515912729),(1406,544986138151395353),(1407,574473698178451860764287598728),(1409,2271830445472209030954462866440196),(1410,1612345296145539113),(1411,25234448505),(1412,959382179283705925),(1413,23891386441),(1414,13209017296739560644646),(1415,13577312604388260913200),(1416,13577312605488510935113),(1417,279807092273981522863165186089),(1418,206716306726937),(1419,8634076146023695745175),(1420,66527701696548),(1421,8121057316),(1422,12986944728737794744345),(1423,1153058409375244457),(1424,140754602934383),(1425,140754602025055),(1426,1544767661295443988),(1427,196828621234246),(1428,990909030104334517),(1429,13577312605488510672937),(1430,232759024658444849163868217369),(1431,1540282755446136857),(1432,544986138151419924),(1434,12986944728738600329241),(1435,29319919527919613718749209),(1436,4464548966684787482649),(1437,208914793332796),(1438,18610835009308336381578962550992797700),(1439,3800452668132514504777),(1440,1544765462204956694),(1441,1612349146650828835),(1442,70730351792736862132076698),(1443,1071986469458731210),(1444,981884784526155799),(1445,12987016787982040137801),(1446,1612349146650828841),(1447,990912328639267003),(1448,1121523864994128056),(1449,23892697156),(1450,229254349103177),(1451,4169401061505434820681),(1452,1153058408234393753),(1453,3468379729814993813526),(1454,195720317935657),(1455,126038486647647107098779684),(1456,74961259993875254596665493),(1457,959370086871089316),(1458,140754602672239),(1459,1396220891603853350),(1460,15168323765),(1461,1387144423116546089),(1462,3121505),(1463,65289853400927223680278664),(1464,999917878962176183),(1465,855787295844245658),(1466,5152326321881675633144491138433198),(1467,1616854396015837264),(1468,99136086636484344456749124),(1470,9482711950605160300746),(1471,8191322758108935610527),(1472,3481969),(1474,999920078253867159),(1475,574473699433001613256558190728),(1476,2892119),(1477,124259512524978),(1478,1540314091997552710),(1479,13209012797537443446854),(1481,2941271),(1482,195720653742153),(1483,104466222637207),(1484,1477227412391010374),(1485,12101573072443377524806),(1486,229255758389321),(1487,1531274456545697812),(1488,11437526296993122934806),(1489,1153061708111864030),(1490,1121517267924459668),(1491,71032767638504118662086810),(1493,202317723713616),(1494,1657386791789469744),(1495,71032767724088456044175514),(1497,1121528813870317761),(1498,1148554808674230456),(1499,1466513),(1500,3449189),(1501,124258908332215),(1502,1153061707239055519),(1503,414377899861647401),(1504,1153061708514156719),(1505,1153058409979224233),(1506,99136086609449551411879961),(1507,1148554810352271576),(1508,9482495752530923241638),(1509,12988048112296238112800),(1510,72846488539936973401940144),(1511,1121514519010992287),(1512,8523251547150365376681),(1513,1387139475112697881),(1514,1396176911138742319),(1515,279807093675902543418401882118),(1516,1153061708514549950),(1517,589330491430527478378198810768),(1518,227064117125142),(1519,16108044397),(1520,1153058407294894249),(1521,7969898772228406386757),(1522,9445854480807251869865),(1523,126458804224199),(1524,1004420376862851223),(1525,8892402627248079315142),(1526,8781708636061336756398),(1527,72846562340430664325890192),(1528,1148548761561784510),(1529,8560262144282467025032),(1530,1008928922883293336),(1531,12617996332615760011289),(1532,7859182271295569412253),(1533,1121515067961442473),(1534,72846562344929316084162736),(1535,2292152470062705267505270049783812),(1536,8560293671679284551816),(1537,8781713157803979694253),(1538,1693453527530406009),(1539,186923151433805),(1540,3925084978690034160290931742350579551728435204),(1541,1153058408100274329),(1542,119860593279134),(1543,1153058407294894233),(1544,193520556818449),(1545,1153058409308422345),(1546,1153058408301519001),(1547,1153058408100192409),(1548,1153058409979633848),(1549,1022421581367271574),(1550,111225344855148633401073705),(1551,34155733495852522185236550),(1552,544987237797380152),(1553,1080992566851936337),(1554,96718234970215894344867865),(1555,7932955736791659724953),(1556,96718234826099057001693225),(1557,1585320401457225801),(1558,8191327264458147291289),(1559,126038486647647107098779689),(1560,1153058409375523029),(1561,1153058408234492057),(1562,1085496718383702214),(1563,128657827389637),(1564,544968544019193897),(1565,89463204128345290686382105),(1566,8458064414020683719204644927356932),(1567,75264192528649149941842056),(1568,1711427238203236405),(1569,3394583748519991353364),(1570,3791251921785862436483225660886240854745858052),(1571,12986944727638753140767),(1572,1071984270166614182),(1573,1121515618521759768),(1574,104465954168982),(1575,12986944724889437282336),(1576,970574310756137012088499470342),(1577,10330460438842279403528),(1578,12101501009351378804744),(1579,119860995301469),(1580,927840490963058740),(1581,1008921229322182856),(1582,8117526762517664342170),(1583,7870486084241975289056704531136516),(1584,10920724722354997215240),(1585,8781690634857772146863),(1586,1585320401457225760),(1587,1947304454500553425822304321011718),(1588,1582186419313723367543556622385158),(1589,990912328639266975),(1590,8228193710663414235284),(1592,15168397495),(1593,1531277205324603421),(1594,1787975233433698325),(1595,128106796474565),(1596,855785096552530079),(1597,1544778657552711748),(1598,17047396563),(1599,8117535783464169840788),(1600,990910129817329860),(1601,12986944728736788094997),(1602,1585320401323032607),(1603,9777116656828877504516),(1604,990909030104334491),(1605,13624737989),(1606,96717644530288697490612249),(1607,1121528813870317752),(1609,22951944199),(1611,1013430876867567764),(1612,5050896939377620237924734133133460),(1613,1121520016770474167),(1614,1121520016569147575),(1615,69521462848593783112138902),(1616,8892389116999288766630),(1617,9187518980837935972488),(1618,1396146674501804054),(1619,1148544913002586302),(1620,9187334333254019203238),(1621,1835104),(1622,9408686257138436554922),(1623,1004408280825692312),(1624,7890624882221308542132586534797318),(1625,15168323733),(1626,231454445838377),(1627,4464621033075992297528),(1628,855786745484386458),(1629,1143997874074738711),(1630,103366736637257697078992921),(1631,25569361988),(1632,12618036865012607672345),(1633,75264524574546076341141640),(1634,15906717853),(1635,7859159753297432559769),(1636,195720317935661),(1637,208913383825453),(1638,7084410014100092207259),(1639,990912328840634522),(1640,210470662272369615354122518532),(1641,8458004990781997118886749549936644),(1642,1148554809076883643),(1643,32644576212320437915787296),(1644,9187528014428490023111),(1645,1153061708111863998),(1646,29319919527918514207105049),(1647,554662426678488025538321612936),(1648,75264229467180991491211424),(1649,3136275291041308254249),(1650,89464679908407982143356964),(1651,1153058408301404313),(1652,1153058408234295449),(1653,1121520016770474165),(1654,4464548950739855573017),(1655,544994932298260521),(1656,8892389116449197318345),(1657,93090719587568061665157156),(1658,8781713157805590405295),(1659,1153061707440677054),(1660,911217564834510601242796285999),(1661,1531274456545599517),(1662,102770500966292360578662429),(1663,186922681638989),(1664,1080995314088116392),(1665,140202833617055),(1666,1153061707037786271),(1667,1540282755446136863),(1668,1950089428668301334),(1669,990912328840544404),(1670,207263780880406),(1671,544983388365717526),(1672,71939609680754869359984808),(1673,9187564034978299257016),(1674,3579051192005865938969),(1675,1121523315305283753),(1676,1148550412104376539),(1677,9408897926320587399322),(1678,9372022455321329320094),(1679,188180185631259202587132502020),(1680,8670825501388973662362),(1681,8892402627248079052966),(1682,77682892866741631346016448),(1683,8781695141206178521257),(1684,1121528813870391512),(1685,11806776430441095692320),(1686,7140240110045289810226628444880928),(1687,11806208974138999431207),(1688,11363464596172608692259),(1689,1148550412104114359),(1690,131407075934375),(1691,1148548761762881719),(1692,7932969249239876427929),(1693,1148550411768807614),(1694,1148547112294277310),(1695,8707921672963121340618),(1696,584378731273521082861757259978),(1697,139650930286773),(1698,8892393622247847977167),(1699,186923486978116),(1700,1148554809278374072),(1701,1153061708312879279),(1702,8560118005452407636007),(1703,195717969240100),(1704,544971292798263332),(1706,1062978720179380399),(1707,9445854494552153850025),(1708,1153058409308496073),(1709,1153058409375604937),(1710,1153058409979584713),(1711,84628017358724685541613588),(1712,153820591362847165308878712191096675418116),(1713,188186834760201105790682054660),(1714,7220805236920506040623262607654916),(1715,103373488145576027773673492),(1716,9187325324955051458708),(1717,1148547113099509926),(1718,544968543952085028),(1719,1008927823371681944),(1720,102266259726501),(1721,64382716206256697879199880),(1722,27985281092),(1723,15906439365),(1724,995399983804268701),(1725,8191345281055881576644),(1726,1540282755446251587),(1730,12986944728738130567197),(1731,11437274093764252966950),(1732,1153061707843117231),(1733,1153061707239137439),(1734,1153061706769375391),(1735,8781695141208057569449),(1736,77380144799411771899814089),(1737,1067474620406661264),(1738,1121517267924459716),(1739,999920078253867167),(1740,36574175502958527894716457),(1741,1121498024188706953),(1742,13540261456164526620678),(1743,71636381912510701283606672),(1744,918838240383246480),(1745,7527113856371033145488),(1746,8486331036855090610326),(1747,1153058409375260841),(1748,1153058409979240617),(1749,8117540287063797440665),(1750,972878685320454280),(1753,2924887)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1846902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x152a255c24d04e5 0x12744e845f78dde 0x1e0e1638bd08ddf 0x1e3a3cfccb51041) (w 0xa423d2c3c115a6 0x89c32e42918322 0x8946b0482d8c22 0x47608e898c90cf)) (q (w 0x1a3a435c0f306d9 0x92c654486d8572 0x21d61568d1490e3 0x160a43bc16300a9) (w 0x67243dc42d0852 0x13dc647487d8756 0xfa42d58b0e9103 0x1d143c98b81034e))) (q (q (w 0x11d42c087d30faa 0x6415b81410452 0x22161d98d948f27 0x20ea444cad70975) (w 0xd2453d483b8c6e 0x22466ce862c911b 0x16ba449c1570b5d 0x18425d489795e6)) (q (w 0x27e6313822a93a3 0x1a22510c4951651 0x1d45984a7d8936 0x1af256bc2bb15a7) (w 0x18c43678ae78686 0x8043a6822c9603 0x2cce1b68371134a 0xdb41b882010459)))) (q (q (q (w 0x2e0e1e28cbc96f7 0x9343444b918672 0x1a2424e8c0c9753 0x2f5e3048bd69763) (w 0xb6427a808d0e59 0x324651684a298df 0x9d250ec4991439 0x5642548c9580e2)) (q (w 0x13d425b44a98752 0x32f63cf8c409953 0xfc01e80411761 0x302a015cbb70056) (w 0x34243f8403d8d96 0x7840ee819e807f 0x67e16c82708083 0xa6c13041dd811a))) (q (q (w 0xd4c14547f180ee 0xabc6a84bb184a2 0x2bde09c8af6976f 0xc3c684c29704bd) (w 0x28f62918a3c9a2b 0x1ba557c02b155d 0xac0244d518102 0xf4a41ec83d0093)) (q (w 0x84c0e94d5388ba 0x32b61288cac9ac3 0x2cb2634c04f18d1 0xacc6774b2d8536) (w 0x5ce00981729aff 0x6924c5c0151315 0x2c4d041a5853e 0x358e0058d629343))))) (q (q (q (q (w 0x3022589c2ab1625 0x246694c099822 0xac07e803699a7 0x201e129880681fb) (w 0x22a645488751231 0x122460ccb51181 0x840e34d818436 0x367601081c89b07)) (q (w 0x1aea6d7c1591501 0x4b44f54db18d92 0x36de10781c69b6b 0x193a4dcc9b91391) (w 0x31ec56d4db9843a 0x31ee1e083a908ea 0x1aea6ddc6490d79 0x36fe2b38dbd8c8e))) (q (q (w 0x6426e0c3591b75 0x4241984dc3859e 0x371e0c3828a9b8b 0x1454080843d0a85) (w 0x123a6e4c32b0a3a 0x150a217c455085e 0x147428a81010872 0x8840e04dcb885e)) (q (w 0x25426e6c15902e2 0x22a44ae4dcf98ae 0x36d435d48a991b6 0x23ea46dc02b0d7e) (w 0x242a6e8c8cd1882 0xc42a14dd38c12 0x375e096835c9bab 0x2f5a6ecc163116d)))) (q (q (q (w 0x241c43788e510a6 0x10826edc90b116e 0xea43f04ddd8866 0x8c53c8cc29bbf) (w 0x344c2cd82e305c2 0x3786015848b09f2 0x5e45978b930b71 0xb84465889b1166)) (q (w 0x13425c9c2cb05c6 0x79c1214de389ca 0x1cb26f3c6791bcb 0x6f40114de985ca) (w 0x1ba0decb870056 0x24c54f4deb825a 0x37b631e86ba953f 0x37be3818cf90671))) (q (q (w 0x296c189886b0d61 0x21ae40a86f91016 0x37c6188822706d5 0x37ce0bc817d02cd) (w 0x37d6383873904fa 0x262a6fbc46f0cb5 0xaa44654df98c4e 0x20405180d29bf7)) (q (w 0x360e2ef8d829bfb 0xc126ffc3c909a1 0x19343624e0181c2 0x381605782929c07) (w 0x31b2703c45d083d 0x31b63428683025e 0x355e17086d51aad 0x74a704c10b04dd)))))) (q (q (q (q (q (w 0x180435e8e0b842a 0xa8c5544e0d8c62 0x383e70586009553 0x180c2fe821703a5) (w 0x384e24e895a9c23 0xda70ac5370a35 0x14f6015853b0a7a 0x1b1230ec1310c39)) (q (w 0x385e1aa82ff042e 0x386602e849b09a5 0x386e28e80651439 0x387e2308e1d8932) (w 0xa3c2e48db50b8d 0x320c5814db58056 0x1c743984b038afa 0x3bc05b814300f6))) (q (q (w 0x9d20a1c4a50afe 0xcb238ec1f903ee 0x27bc0fa8731821a 0x27be0158cc704e2) (w 0x2fa26d0c02b1b41 0xac4dd44cf899e 0x38860fb82729377 0x12da4f7c08d13dd)) (q (w 0x4140838cc70d0e 0x138425c4e23811a 0x14dc01b4e258926 0x172a713c02b0a72) (w 0xac4d54e298796 0xde01580369357 0x924f5c02b13d5 0xac01140258056)))) (q (q (q (w 0x279e01589e68047 0x2f6a1efc02b07bd 0xac5f74bdb8056 0x368e0158da297df) (w 0x366a6cfc02b1b3d 0xac6c94d9b8056 0x364e0408ca88057 0x38ae31986350091)) (q (w 0x122716c2fd1c15 0xcf41454e2f88ce 0x9b45b082729c63 0x124c24a894296c3) (w 0xc7c18e80369c67 0x38de32686bc9c6b 0x380a71ccaef17fd 0x176c5e34e3b86b2))) (q (q (w 0x32bc2cd4e3d89e6 0xaa447345a58b4a 0xa8c44e4caf8576 0x1a9a657ccaf1142) (w 0x38fe2f084f3059e 0x8a720c4df1461 0x179a721c2d1059e 0x283e0d98a0f09fe)) (q (w 0x1a0c302877f1ac1 0x38420d80369c8b 0x12545628e478a2a 0x391e72385169c93) (w 0x392e1938325006d 0x3936339866b03f5 0x122727c18b051d 0x39465e086bd0c7a))))) (q (q (q (q (w 0x1af2686cd0d0d19 0x148c4e14e53869a 0x18d411b867a9cab 0x396637186ba9caf) (w 0x192c72dc64d0091 0x6341ac828a9cbb 0x13c429e84b69cbf 0x398622b83d08a7b)) (q (w 0x371a731c1ef0489 0x1b12732c24b0582 0x7bc1234e678c8e 0x1afa123c1c7038a) (w 0xc9c0a84e698dc6 0x92c1608e4e9cd7 0x39b61e780489c9f 0x39be12582c117a1))) (q (q (w 0x90a39cc7390e0d 0x39c633f867703e6 0xc02739c20f0cf9 0x9c0684e75867a) (w 0xc3c1b64e77859a 0x348e31b8d229cf3 0xa4a714c64b1c51 0xa4a73dc35b0156)) (q (w 0x13746ff4e7d830e 0x1240c68e049bff 0x38162b4856704a6 0x39fe1ad855b0d89) (w 0x3a062b485670091 0x30a2741c32b0819 0x2347124c298572 0x3be0778c689c4b)))) (q (q (q (w 0x347a742c74b0455 0x9d268fc13f0282 0x13846d54e8782d2 0x2b426c4e899c66) (w 0x1a141384e8b8936 0x3a3e32086c49d1b 0x982420c48b1081 0x12ec0388a019402)) (q (w 0x333c414851a9d23 0x4643c64e93892a 0xa0413e8bd5078e 0x113c404899d003a) (w 0x5e440889d90b72 0xf1e3048b1a803b 0x4dc2bf811b0181 0xcc01a832e826f))) (q (q (w 0x1e3610c835e865f 0x49e0968127060d 0x2fba5eacda11c01 0x9f25f7c0370836) (w 0x1d544a64e01931a 0x202c34688f7115e 0x1a344bc4e958ec2 0x25d46bf88de9d2f)) (q (w 0x148c0ce48df918a 0x25946a3894092eb 0x238c5eb88f89d33 0x225443288c912da) (w 0x3a7616d826c9d37 0x232274fcd7f11c5 0x21de471897910ee 0x25e44a0897512c9))))))) (q (q (q (q (q (q (w 0x20ae4158e9492eb 0x19f274ac2d5198d 0x230a1bcc37b06f2 0x3a862d888dd02c6) (w 0x3962751cadb1291 0x2a5c7504ea58692 0x3aa61ff84b69d4f 0x24c2755c15900a9)) (q (w 0x2af64a7896d157a 0x3ab609881290a31 0x17fa757c6d90cf9 0x227a758c21d042a) (w 0x3ace48688ff13ba 0x21b6464886d1241 0x1a3a75ac35512e5 0x4a45624eb7995e))) (q (q (w 0x132c1e84eb98262 0x3aee1878ad88997 0x3af601980350659 0x158c75fc49d0a29) (w 0x25fe4bd897e9d83 0x25fc47b8297123d 0x25fe75a890891ef 0xcac7568ec10091)) (q (w 0x34462eb8d109d6b 0x25fe4bf8eb512e5 0x24b4751cea312cd 0x3b0e0b681fa9d6b) (w 0x1b3c0b6832903f5 0x9ba762c6730bbe 0xc3c5894ec785b2 0x3b262ae80489627)))) (q (q (q (w 0x238a765c6d51425 0x2332766c8f9053a 0x92c1384ecf9bb2 0x24240748e929da3) (w 0x11c1ae497f92fe 0x34414380d89da7 0x2404597889e850f 0x600088309dab)) (q (w 0x21419481fb006d 0x251c45e4831810e 0x19426c48eb91d6 0x3b5e1278b62928f) (w 0x3b364bc8ecd0d1d 0x117c76cc49d169d 0x300c7074edb8092 0xd47084edd843a))) (q (q (w 0x3b7e01a8e0e9c23 0x127428a8467076e 0xcac7568edd0092 0x15441588e09d5b) (w 0x20c40ac816d0bc2 0x85419983590696 0x21c24a8d93041e 0x3b8650088e29057)) (q (w 0x174501882b121d 0x106c1ff83ef096e 0x12541ce8edd1916 0x3aa2415c97f1d5a) (w 0x145428b8c8b00be 0x3b7c1d94ee3892a 0x119c02f8ea91916 0x12547718049199e))))) (q (q (q (q (w 0x20ac4bf8ead1d72 0x1e2e094878a9057 0x200e24e88030091 0x180434182fd0a35) (w 0x17543284ead8bfa 0xcac76c4edf8bb6 0x1bbc4154ee59056 0x1b742ef88769dcf)) (q (w 0x3bae74d89769dd3 0x169477485db0bc2 0x1740428a030ae2 0xff46c98da1096e) (w 0x322c18283ff07de 0x3ab434280e90836 0x8541a78eb11aaa 0x11c10e833f06aa))) (q (q (w 0x1254415897f073a 0x3b6c7738ee51d72 0x3b9475c882b1dce 0x25fe6d082729057) (w 0x204434684a3127d 0x24fe3f189cb1476 0x11409488290a39 0x28ee032851c9407)) (q (w 0x39ca772c6d515c9 0x392c1374e73843a 0x3ba621e83b29dcf 0xd6c776c3590091) (w 0x24344cf88b69ddf 0x1f2c14a88e5120e 0x854107867d1d8a 0x177c2e886310666)))) (q (q (q (w 0x243476780549de3 0x233c44c891e9de7 0xbb43e58ef29deb 0xd746eb812301a2) (w 0x27a42ef8eef1de2 0x1b3c5724ef18c62 0x12c4713875f1de2 0x31dc1ce8631076e)) (q (w 0xff420183ff087a 0x3bc641589091dd2 0x122779c75f0091 0x3bce7798ef78c8e) (w 0x33b277cc35b06b2 0x24344668efb861e 0x205c48288fb113e 0x4a4068851d0bea))) (q (q (w 0x8741ae8dd70246 0x125419986e30d76 0x376c4664efd8a62 0x1aec34d87cb1bb7) (w 0x14742fa88169dff 0x48c09480d105ce 0x1ad41ae8dd70d4a 0x17842ea8eff043a)) (q (w 0x1ad624a8ef91dfa 0x1ad41a6834b1de5 0xffc21e8c771de2 0x29e425883fd0806) (w 0x243c41589091dd2 0x3bc62b180488d6b 0x142c76e890f0262 0x1ad6484882b0d6a)))))) (q (q (q (q (q (w 0x23fa779c2c31da1 0x87435d4ef9833a 0x3b461608ed09dfb 0x3bfe085810d04e5) (w 0x267a780c535006d 0x12b41d84f03854e 0xbe417781fa8763 0xbe6096804885df)) (q (w 0x17fc301841d0ca1 0x20aa782ceb1039e 0x9344bf4f0794f2 0x1d5e2af875692ff) (w 0x1a34753cea71015 0x27343474f0992e2 0x237447b897117be 0x180420e8048939b))) (q (q (w 0x177c78481cf0c62 0x158c323875e9e13 0x2734786c0491e17 0xd544bf8f09139b) (w 0x3c3e1a983570686 0xc1417680651ae5 0x3c241268f1184de 0x5a47884f098bbe)) (q (w 0x27340f481f5049a 0x3c3c0fa81e91e12 0x31dc1d9840307fa 0x389c258843d073a) (w 0xd5c0a9835306aa 0x14c435a83430a72 0x16a4e6c82b1e0e 0x3684784c97f03d2)))) (q (q (q (w 0x3c467138f0f849a 0x124715841d0c01 0xd444b981cf1e27 0x17fc33482ee9e2b) (w 0x1ba177c1cf0d12 0x5b41774f178d0a 0x39c0988a031e2e 0x3c4478a835f025a)) (q (w 0x125435a86df1ce6 0x3c1c71384b10a62 0x10f41d983fd139a 0x3a9c60242ef9056) (w 0x73c7614e7392e2 0x9347844e739ce6 0xcf418e823f1ce6 0x1ad421e839d05de))) (q (q (w 0x20ac7838e270962 0x39ce2d3897285df 0x25cc753c5a714b9 0xbbc24a85e51e13) (w 0xbbe35a8f07139a 0xeca501c1311405 0x3bec4584f158bbe 0x25944bc892111c6)) (q (w 0x54c78882871df7 0x14c429c833306a2 0x3c4637a8976850f 0x3c3c766880b152e) (w 0x35ba143ce27050e 0xc141cb806501aa 0x3c140fd86850372 0xc7411d8973039e))))) (q (q (q (q (w 0x100c2ec82870682 0xec435a839d0766 0x3c5436d8e270962 0x14c44e6843d05de) (w 0x180a143c82b1e0e 0x24fc2d642ef839e 0x83c0fd439797be 0x176c1d943b1842a)) (q (w 0x24fe126877c8db7 0x32fc46e8c411235 0x2f7c49f89730686 0xedc1d984950baa) (w 0x1b6c35a851f073a 0x24fe415843d050e 0x27361aa83571e19 0x87476f84670b85))) (q (q (w 0xd3c0244cbf8c02 0x36847758edf86a2 0x32fc20e8511060a 0x73c4e68f050d0a) (w 0x389c1fe85e10baa 0x31dc1db83b3092a 0x10f414386db0d6a 0x11a2143c93f1056)) (q (w 0x151428e46b58aa2 0x20ae2988a788db7 0x24fe2a986cd0b36 0x14524e6c2390cf9) (w 0x32fe64583b3087a 0x232a783c4db13f5 0xa4a4bdc97b11ee 0x322c5be4f15831a)))) (q (q (q (w 0x3c662e885a719b6 0x240478dcadb120d 0x202454688fd1e3b 0x157c4868f1f8d1a) (w 0x242478c8cbf0a8a 0x21425b4f19850e 0xa4a790c033076e 0x146c1098f2380ca)) (q (w 0x3c9619580490c02 0x146c04385fb1d89 0xebc25b803700be 0x264c3448f211e4a) (w 0x18c435e8f1907fe 0xa1c4848d3b0aca 0x17c1394f2584a6 0x3af428d816b1e4f))) (q (q (w 0x3ca61db832b006a 0x3ca4795c087096d 0x227c72a88fe9e53 0x2334655890111ca) (w 0x3b142fd851a9cab 0xebc25b803700be 0x3ca41748dad1caa 0x100c3448f21024a)) (q (w 0xff449f83ef0eae 0x3c642ef8f2507fe 0x34ec2a286310d7a 0x12da1f7c2871212) (w 0x1a145be832b00c2 0x242431886bd07de 0xfbe78c83ff050e 0xa1c1f786cf0d79)))))))) (q (q (q (q (q (q (q (w 0x1221f7c9090c62 0x24fe2b2850b1806 0x34ea72ac6311a76 0x29e4713893f050e) (w 0xecc1fe8f0b0c62 0x24241f7843d18ee 0x24fe02f851a87df 0x2b14762c12f00dd)) (q (w 0xfbc4874f1981ca 0xedc1958e1087df 0x24241f78683092a 0x38460f5827287df) (w 0x25c2790c4611051 0x23dc46e4f2595ba 0x3cb611a838e9e53 0x9b2518c54f1461))) (q (q (w 0x3c8428a4f2f82d2 0x6242e64f318d8a 0x2f7c7924f338c9a 0x147407280489e4b) (w 0x7342ff4f358bea 0x1bd44854f378c92 0x3ce66e986b08deb 0x1bd279dc80b14b6)) (q (w 0x3cf6346880b152e 0x35cc06a82df02a5 0x3cf679e890c9e7f 0x300a1f7c3ef073a) (w 0x142c0248f418c92 0x22727a2ce271e87 0x180a7a3c29d056a 0x25727a4c5fd042e)))) (q (q (q (w 0x3b544724f4b8a46 0x23e459788b09dab 0x1ce639c81669e9b 0x220a759ceb31199) (w 0x2b6c49148839822 0x33a491c9391266 0x18c43604f4f85d2 0x3d4e79b80369ea3)) (q (w 0xf046a38a2f07c1 0x36c01b4a2f88ea 0x282c0bf803a81b7 0x20a27aacc930b72) (w 0x3d5e28b851b0ac6 0x3d6620e85510a29 0x3d6e12582c104d9 0x3d7647182af1241))) (q (q (w 0x350269fc41d1a7d 0x148c47f4d41883a 0x12645234f5f920a 0x3d863cb8804948f) (w 0xc247b1c07104e5 0x257c6a3893a9ecb 0x3ce07983709ecf 0x122278c4f11b55)) (q (w 0x1b2467b4f69814a 0x1a1c035851a99ef 0x3db629189609ed7 0x24027a5cf4b1271) (w 0x241c47f890b145e 0x1a22517c8fd120a 0x24fc6b44f6f893a 0x3dac01a8f6f0d06))))) (q (q (q (q (w 0x33dc7af4d699d7a 0x3b3c3d588fe9ee3 0x5426b4cf711ad2 0x34041c7839305c6) (w 0x1afc35e832f0aca 0x17846b486cb1542 0xcc01a83ff0bb6 0x29e41db83b50656)) (q (w 0xa1c1f78cf7073a 0x1af434d87ca865f 0x2a5c3fe8b2b0c46 0x242c6e988fb0b5a) (w 0xb143e04d01916e 0xe746804d698496 0x12547954d018bc2 0x3dac49f826e9ee3))) (q (q (w 0x179c21e8ebd05b6 0x12546808c8b0766 0x3dce31f80489a03 0x34ec35e85650ac6) (w 0xaac5614f758d8e 0x233447d8a81061e 0x1c445b8ecf1216 0x3dd46808495096e)) (q (w 0x3102561c5e107fe 0x233447d8a81130e 0x147c767890b1ba6 0xcbc7ba8d011586) (w 0x261e1f785e1050e 0x1924561c6990d79 0x24fc02484b700da 0x10f470a85650ac6)))) (q (q (q (w 0x125464583b3197e 0xb5c1658dda9a03 0xffc2f08987176a 0xfbc1978f751a02) (w 0x16f4561432f850e 0x3dac49f8689096e 0xecc1da843d092a 0xa1c19785d51916)) (q (w 0x35045ba432f87de 0x17c74943ef9e92 0xcbe197890e930f 0x12da561c18d0515) (w 0x340624a8b75927e 0x19422b7c0470add 0x2fba6a0c5fd1e92 0x155428c4bef8c62))) (q (q (w 0x148c49d4f6b81ce 0x208c35889a91eeb 0x3dde5ef85ad1396 0x3a527bcc7150fc9) (w 0x197a7bdc24d0636 0x3ad27bec4ef010e 0x9ec4614f7f951a 0x87a13dc96f1236)) (q (w 0x69445841ad835a 0x24c44a788f91242 0x35b27c0c96d1192 0x237446188f302c6) (w 0x38401b4f8392e2 0x3e1628a85170862 0xcbc3778c371db1 0x18fc36789cc9f0f)))))) (q (q (q (q (q (w 0x3e2656d894e939b 0xcba7c5c2430cf9 0x346c76d4f8d8dde 0x3e3e2b2825501d2) (w 0xbde28d82f70c05 0x144c7c8c2550601 0x3e3419782871db2 0x42478c8eda9f27)) (q (w 0xc1c0e781d1006e 0xcac17b851304aa 0x2e9a17bc2f70862 0x3b64218c6850a26) (w 0x3e1c7c6849d05ee 0xbde7c98287065e 0x2f025d3c6c717b1 0x265c7514bd98d8e))) (q (q (w 0x61c10f4997925a 0x3c6610681fa9d47 0x17322f5cf330bd5 0x87a7c3c213042e) (w 0x6c611a838d0362 0x3e3617f820b071d 0x3e4e126831b05ae 0x36aa7bacf7512bd)) (q (w 0x95465c4f9589ee 0x3e662868e271f2f 0xc0a78cc2131e31 0x3a41804f9b9c6a) (w 0x3e7e0748cb89f3b 0xcbc7cbc0e91f2d 0xa1e17b8e27050e 0x1ad2197c16904e1)))) (q (q (q (w 0x67449d4fa18906 0x9c7a74fa392e2 0x3c6678c81909e9f 0xbdc21e8287076d) (w 0xbde7478908850f 0xda7d2c1f50661 0x8540ea4fa795ca 0x36847d4cb73060a)) (q (w 0x37527d5c51d0866 0x32e47134dd5806a 0x3ebe29b897e9f5b 0x12cc25d808d0a0d) (w 0x3ec629884b28a0f 0x3c027d9cd5309b1 0x18d467a4f018a66 0x1684202859e99eb))) (q (q (w 0x10cc2a1459f9e02 0x389c780810d1f6b 0x1bbc65c83010a3a 0x17425c4fb781d2) (w 0x3a47d586ee9f73 0x389c25d4fab849a 0x3ef612a805a9f77 0x3efe180850d1a75)) (q (w 0x1bba7e0c5631bd9 0x108476c4edb9db6 0x3f161aa80489f87 0x389c5624fc786ae) (w 0x39d61288e749f93 0x146434385f30609 0xa9c47245f39c8e 0x14c42784fcb916e))))) (q (q (q (q (w 0x45c0604fcd892a 0x23c7dd41178236 0x389c6444fbb892a 0x40428e4c899f92) (w 0x13641fb84d29f9f 0x260e24a89829fa3 0x15545a24fd389ea 0x308c32d4b45808a)) (q (w 0x3642611c96f12be 0x3ec0a74d918a62 0x160a08fc11f1fab 0x184c2d64fd7827e) (w 0x7a40b54fd98756 0xe745a982869fb7 0x12542768fb096a7 0x3f7620d84429f63))) (q (q (w 0x3f7e00a80130b75 0x185c20d85330885 0x3f8e0e780369fc3 0x2f2216c42d0b59) (w 0x11e42c14fe58126 0x3fa67ec89a49fcf 0x3fae30b82871fc1 0x21ec2c184250b59)) (q (w 0x1bc44058a970282 0x3847f1487b9026 0x3e9a7f1c30105fe 0x745824fa787be) (w 0x106c24384429fdb 0x3fc622385b69fdf 0x368412683331fc5 0x1441b74ff386de)))) (q (q (q (w 0x14dc2214ff5809e 0x185c20d8487075e 0x9346d08fe29fef 0x3eec0478ea89ff3) (w 0x22da754ce27092a 0x2d4a7fdc8cd1afe 0x389c72449df93be 0x3ff66be83ac9c93)) (q (w 0x1e9c4c484791639 0x3eda58ec029134a 0x7440244fff84aa 0x3edc53583070ac2) (w 0x400624c80e904aa 0x400e0738cb91f91 0x8f40e7816903f5 0x12247f050058642))) (q (q (w 0x1a0c28782ee9fc3 0x9345ea803685df 0x368408582748a1f 0x106c3014bd5806e) (w 0x37ac02450078a1e 0x1bba6f5c2551f6e 0x42c01b50098a62 0x17cc08285a0a017)) (q (w 0x3c9a806c0e11e02 0x1b643f7500f849e 0x32560ac8c94a023 0x42c77f81b904dd) (w 0x404e126826c8373 0x401280ac32102d2 0x12247f550058c32 0xcf471a8fe29fd7))))))) (q (q (q (q (q (q (w 0x106c76c501784a2 0x406e2988a20a033 0x300a80ec5a914b9 0x102a80fc3df0c6a) (w 0xa54011869313be 0xe4c1c7858d029a 0x110c33184688b1b 0x85418044698832)) (q (w 0x16c45128d088d27 0x40860e78fbc93bf 0x7447de50239e02 0x42c7da50258092) (w 0x4b424e806f0a3a 0x30f4471824d16e6 0x22544a0868d1016 0x39c28f8865109e))) (q (q (w 0x3ed48108fc89f6b 0x12742e14fb581ce 0x4094814c41d204f 0x25e27dad0231f6a) (w 0x3ed448747478e8e 0x1bbc490897912e6 0x177c4644fb5921e 0x271c12f893102c6)) (q (w 0x1a3c4058a2d153a 0x170a815c8e31eba 0x40ac6d084331c26 0x250437783090a3e) (w 0x18d46f5502b92f2 0x147420e848d0cfa 0x58c46485df01d2 0x1b7c500825f00e2)))) (q (q (q (w 0x186401a84950a62 0x202c54e89731c92 0x3d7437789790d1e 0x39240f8832111c6) (w 0xc244b989792056 0x33ca7dacfb5121e 0x4e47f34cf382c6 0x1c0c4d283390f46)) (q (w 0x408e81189729fcf 0xafc47c801d171d 0x1294038816b04ea 0x213c44a8a3d074a) (w 0x2764516831b10ca 0x202c464851f1022 0x39d200ec96d0d1a 0x72815c31b01d2))) (q (q (w 0x3ed44bc85e907b2 0x24c41d48a3c803b 0x764bc801d0bbe 0x177c49884a91069) (w 0x7414a82a71192 0x202c516902b11f2 0x408c4b28dd50d1a 0x3ed418d89790a3e)) (q (w 0x16a00ec6ef1282 0x16e7138973039e 0x93418d801d0dde 0x1ab4521401d9f6a) (w 0x177c4648d7f02c6 0x202c4718b551262 0x24c2254c9790d1a 0x28b446485df138e))))) (q (q (q (q (w 0x1a34254880b0566 0x147c00e88e312f2 0xc7618e9020803b 0x744a08e2712e6) (w 0x36aa00ec6ef1f6a 0x74487483589ea 0x144c070901e803b 0x3fac0e883050a1e)) (q (w 0x33cc61e4a3d849a 0x213c44a88e310ee 0x23244bc82b910ca 0x368451e4877953a) (w 0x25044b98feb10ee 0x3ec42a885550092 0x25e4436880b1242 0x11e42258ff090ef))) (q (q (w 0x15f451ec9a50f46 0x25047ec85231b0a 0x2d562a2884f112a 0x149c2948a3d0b01) (w 0x238a51ecb390282 0x28f44588fd316d6 0x13443b896516aa 0x2a5c54e89d916a6)) (q (w 0xae43e9880b1022 0x1954490874710da 0x25b44bc884f112a 0xf64464801d0a8a) (w 0x27645c747478bd2 0x2c1c15f83b91022 0x93418d8f8d0b1a 0x15442aa8049067e)))) (q (q (q (w 0x25cc31a8eae8b1b 0x3a7a436c2390c0e 0x8e443688c90b1a 0x155436c848b0092) (w 0x17a400e89790aa2 0x44c0a1458d8e8e 0xccc15381790506 0x151473a8b7311f2)) (q (w 0x3a418d825706c2 0x20244ce880b145a 0x21b634688130de2 0x21b447182b30951) (w 0x1a3440986f10afe 0x25b44bc89410a46 0x2882254c01d0a8a 0x16c4058a9716a6))) (q (q (w 0x16e126831b0d1a 0x21b62ae85612049 0x35f443bc02f134d 0x2a342d8886d129e) (w 0x38d44058809152e 0x3fdc34786130c2a 0x25cc0b182b31afe 0x12a424f805b11c6)) (q (w 0x22543a3858d12ca 0x742a28979109e 0x243c2f483d91192 0x25e42a2882e80b7) (w 0x24c44b6854f129e 0x12a602d801d0bbe 0x16364a083a912e9 0x22c459c851f1441)))))) (q (q (q (q (q (w 0x25e44b2858d1c4a 0x25ca3a3c5451262 0x1d1c2838e27200a 0x24c4490858d092a) (w 0x316c30047478bbe 0x14e4748482f8cfa 0x18d40e8882f07be 0x15742b08049046e)) (q (w 0x3e241878973092a 0x2a343a388e31eba 0x163436f8b531012 0x202c4b68a971242) (w 0x24c425489790d1a 0x742a2805b0bbe 0x40044b944a9921e 0x15742b08049067e))) (q (q (w 0x202454685451f12 0x25e44b689310d1a 0x16c2ef84a9121e 0x3684810401d803a) (w 0x1bbc299805b9e02 0x14cc242859a8953 0x12a62548972890b 0x12cc04783fd0b49)) (q (w 0x14c424a8fcd0cbe 0xc8481043fd89da 0x169614e827e8b1b 0x13ec3a3c0211b59) (w 0x12d24bac2df029a 0x12a448749a780be 0x1c6448744a98a9e 0x1f0a583c2d3147b)))) (q (q (q (w 0x280421580f70942 0x24847ae830f1882 0x2d56471884f112a 0x138c16f814d0e8d) (w 0x196c4fc86608e8f 0x1f344d28751084a 0x1abc57e47518f8e 0x269c52047c793ba)) (q (w 0x22c43e389410a62 0x238c0b28b550e8e 0x12642a784e30952 0x18244bc85e30bca) (w 0x2a047888a5b0ae6 0x2a5c5a9801d12ee 0x12146d144a99016 0x35a242c4fb05b2))) (q (q (w 0x130c04983b90b1e 0x842428545098a 0x45a242c2d909f6 0x1f1437f854b003e) (w 0x2b5a08bc703134a 0x4d42cf458f8a5a 0x151408b81d915e6 0x32da2cfc57307b2)) (q (w 0xce43d1862708ee 0x37e23a3c703134a 0x25c3a3882d02ba 0x163c2cf84c50986) (w 0x282c24288b10576 0xff448789411fb2 0x17940ca89210dba 0x22544bc85e307b2))))) (q (q (q (q (w 0x15cc3048865109e 0x2a3440889d91702 0x1be44098a951012 0x2a040ac8b53102a) (w 0x744bb880b152e 0x2c1c254894f12da 0x2a5c54081590bca 0x25e00e89771016)) (q (w 0x152c73a8b2f11f1 0x17c5008d670612 0x14c427684b500e2 0x282c3a88941092a) (w 0x22c415a8bd30f8e 0x243c5aa836112ea 0x253c04b88e302ca 0x3c445408b530952))) (q (q (w 0x2e044ec8a8d152a 0x204c54b8a5b153a 0x178c40588111012 0x22544bc85e5032a) (w 0x25dc304896d109e 0x25e43468573003a 0xff64eb8274812f 0x25042918b3b0612)) (q (w 0x12a638e8e26890b 0x296c5a98fd30909 0x202c0ac8a97145a 0x179416c868d078e) (w 0x744bb89790bc6 0x4da242c09712ca 0x1c042a6854b803e 0x1c0c38384490f8a)))) (q (q (q (w 0x148c2c78fd91672 0x321a2cfc2bb0c12 0x2cec43d801f0626 0x3204038851f0186) (w 0x167c4a084dd0972 0x22541ec84bf0932 0x2a544088b81109e 0x1be444b88130de2)) (q (w 0x50430482bb102a 0x1a344058a9714b6 0x37bc16088f88b3f 0x1c4184854904ea) (w 0x12945058b3b1672 0x2254291858f1fb2 0xf1c0ac8865109e 0x20444ec8b81145a))) (q (q (w 0x225c4048a8d133a 0x182415d88150df2 0x202c54b8a5b0282 0x8941b8458f8d1a) (w 0x1bf47ad83390612 0x357c6b3801f11f2 0x219444a81950186 0x1c47d78d0a8dbb)) (q (w 0x163c4a08a0b0dba 0x2d4c487859f129e 0x27645468a950df2 0x204c40a8159152e) (w 0xf1c40588111012 0x22c40a0868d0576 0xf642f28195090a 0x25dc4b689790bc6))))))))) (q (q (q (q (q (q (q (q (w 0x121604b8965003a 0x130c2dd820518a1 0x13741cc8efb129e 0x1e1c25a83ad09ea) (w 0x1c1c4d28071092a 0x149c2948a011282 0x2d4c620851f0a46 0x296c4ec8a8d1e22)) (q (w 0x20444048165152e 0x20dc1878b191016 0x248424288e31eba 0x22544bc85e307b2) (w 0x18244b68865109e 0x25c4b2801d12ee 0xf1c0ac8a3c890b 0x163e4bb897905a6))) (q (q (w 0x296c252825d0d61 0x1a341e3880b145a 0x39222cfc6090a46 0x263414046dd8efe) (w 0x12238ecd0f0786 0x29ac3a3c341067e 0x3b6a3a8c0e92002 0x8540e783411c4e)) (q (w 0x9540748fbd0602 0x38d420d8e148f47 0x243c4b980e90f46 0x167c4a087a3892a) (w 0x2594242858f11c6 0x17944bc8977012e 0x1254654401d803a 0x125427a84b2812f)))) (q (q (q (w 0x233415a889e890b 0x16bc4d085ac8b1f 0x1f1e49f8d0a8f8b 0x189c32b8c851311) (w 0x5ee0bd85b88f9b 0x189c2dc81ff0cb9 0x25a41bc9d91702 0xbf41ae40978116)) (q (w 0x18c468c497581ca 0x3f424eec01d13af 0x14724fcc55f0146 0x2c0a51ec6b71c5a) (w 0x3044508804d1416 0x2b5e2b280489423 0x28f4583cd3d1a76 0x1a0c20d860103a2))) (q (q (w 0x18c477f8bef0a86 0x37540b5824d003a 0x3e2a5aac5df13ba 0x18c42a184871782) (w 0x2dae1268eff1baa 0x177c6ea816b16aa 0x9ca5aac01d13ba 0xcb4342816b00fe)) (q (w 0x3bfa5e9cdd517de 0x9ca642c68502d6 0x42c086816b049e 0x22e25e9cdd517a6) (w 0x2f4a45cc8e7133e 0x177c4ee801d16aa 0x267e282840a91cf 0x28f469d8bf117ce))))) (q (q (q (q (w 0x150c341841b0c02 0xa1c00e863117de 0x19c42ef80231baa 0x2f5455c82ec96ab) (w 0x2d540198101021a 0x375400e816b16d6 0x106c70641018bbe 0x742a18b5517a7)) (q (w 0x382c69d4b559baa 0x32142ff85fd0a16 0x177c473810116aa 0x27746ea801d0c62) (w 0x239e7e080488203 0x7445838357147a 0x150c341841b0c02 0x2c1e6ea863117de))) (q (q (w 0x934583810d0371 0x43434281b8960f 0x6741d488fc8373 0x7408085e9160e) (w 0x2b5a080c9dd0a3e 0x3edc0e88b559a7a 0x1a0c20d8601147a 0x37543188bef0a86)) (q (w 0x5ac5b58eff049a 0x742ef88ff049a 0x2dae08089dd1baa 0x3f045eac3570091) (w 0x32de5e086bd1953 0x2dac2f48b0711fd 0x4064ee801d0202 0xd0c360850d1321)))) (q (q (q (w 0x37545e98542960f 0x142c70586c096d7 0x1fbc64285ff0bfa 0x2c1c5b5810d020e) (w 0x18c40808dd50d9e 0xda080c9dd003a 0xa1c2f48fef0b1a 0x19c435e458d8202)) (q (w 0xdc20d8fdd1d5a 0x16325b5c2870c62 0x40400e8b6b200a 0x346c1ab8eda8b1b) (w 0x163401980e11ff2 0x1636080801d049a 0x33f47f38177116d 0x22e45058fd91fea))) (q (q (w 0x324c5288907120a 0x34662918caa99e7 0x3fd467e8d65116d 0x22e47ec83a50b56) (w 0x346477c890719e6 0x28b452886f1152e 0x2c0c0a148b99926 0x282c7ec8883098a)) (q (w 0x241c4828c470a8a 0xccc68c8d3b094a 0xb0c4808a511172 0x27e403f87c1052a) (w 0x95c32a86830d0a 0x202c5168a9707b2 0x2a3440889d914da 0x1be440986f11012)))))) (q (q (q (q (q (w 0x27742f4868d102a 0x159428b4143803a 0x22e624e900f0092 0x17fc79b81eb03d2) (w 0x16340a18c479a8a 0x17a47f7803703b2 0x7431882870202 0x3a320a1c58d11fe)) (q (w 0x22e2679c2d900fe 0x35142ff8f3703d6 0x22e6318816919e6 0x1a1420d893f1d8d) (w 0x2fbc01b832d0d06 0x40400e81431172 0x15943c541438b1a 0x2f9c338899e9173))) (q (q (w 0x7469d86bd17e2 0x15142af8ed4933f 0x1f04546805f0a2e 0xd6475b82ed1012) (w 0x264c4cf88b90092 0x40414386830d0a 0x7431889dd0b1a 0x311a4cfc5e90046)) (q (w 0x271c47e4c478c62 0x1a344058a2d1a32 0x244c67688a299e7 0xec41848cf3126e) (w 0x228e19988b90092 0x15940248e651da9 0x1d5c4518d3b0a8a 0x177c0b483d30a12)))) (q (q (q (w 0x311c341899f1326 0x2024546858d0202 0x744ee81430d1a 0x3f743388e0c8287) (w 0x740a180370836 0x50e2c68101050e 0x24c451c4c51201 0x145c03785450abe)) (q (w 0x20c06f849d049e 0x50c3468809151a 0x406080801d0b1a 0x1af40a1c34b0091) (w 0x16367e086cf1ca6 0x40449bc6310d9e 0x15943604101803a 0x2f4c01b499f869a))) (q (q (w 0x9cc04482ec97a7 0x38455c816b1b3e 0x18641ef824d0646 0xe947f64c478c2e) (w 0x23fc45b88e519db 0x2b042d68fdf10de 0x27644058a97120e 0x122679c68f1022)) (q (w 0x1af47e08d1986b6 0x9d414a8cf31b82 0x33ce318810b021a 0x24c05185451145) (w 0x93c06f806f0a2e 0x2244048a8d093a 0x35962af86ba9147 0xf5a679c16b19e5))))) (q (q (q (q (w 0xedc205849d1326 0x1a3445180230a0a 0x15fc48243b79aca 0x359e7af86b09147) (w 0xf646238cf3076d 0xf7c33686070bd2 0x40433586170c32 0xede00e89dd0c62)) (q (w 0x3847fc8d1b1951 0x6ec13a466d849a 0x142c7058604988f 0x18c40dc86bd0d76) (w 0x6e630c83df0cd6 0x311e16c8c4701a9 0x311c0aa80df021d 0x15142b284c50126))) (q (q (w 0x20c6b289010d76 0x19b40dc8d670612 0x181c1db85df0a02 0x202c52d861707be) (w 0x35943468809151a 0x277431881010cd6 0x18c42c641b9803a 0x74080866b0372)) (q (w 0xd641fb8f0c8203 0xbb425c824f1cf6 0x7452a87cb010e 0x6e62f48fd3092a) (w 0x39521dbc5651e85 0x7414381b91a7a 0x3f041db41b98ce2 0x18c451081b90d76)))) (q (q (q (w 0x6e600e8101050e 0x12e21dbcea9006d 0x2b9420283f7810e 0x3fdc1db81b90d9e) (w 0x125400e86310bd2 0x3b5a0dcc2870202 0x9fc472440582d2 0x19b6404899d0b1b)) (q (w 0x3b440498333195e 0x21c03789b7033e 0x1804342850b0a22 0x125420281eb1356) (w 0x28840b490050c62 0x14dc3e34405806e 0x125400e84050836 0xc47dd4405850e))) (q (q (w 0x9d404681508f8f 0x5a4192901b0fde 0x2f4a192c2d30f8e 0x267c1928e2716d6) (w 0x1a343e384050d9e 0x40431882870372 0x3aa46bb41b9803a 0x6e41ef86190f8e)) (q (w 0x10c469d41018202 0x180420e8fc70373 0x7431881cf0bfe 0x34ec3c58802864b) (w 0x39340e689bb080b 0x3754192832902da 0x1223f7c01d13ae 0x1aec35e85650762))))))) (q (q (q (q (q (q (w 0x5b419487ef1f82 0x1fbe00e83250c62 0x10744ebc49d0a39 0x277600e8d3b1f8e) (w 0x142c7f1868516f9 0xdc07089dd0d6e 0x28f47df4a55803a 0x2fbc30086830d0a)) (q (w 0x18c452a80330836 0x3c044078cb7003a 0xc1a51ec01d0c62 0x277252ac5ff0d0a) (w 0x2dac070801d1f1e 0x4043f7801d147a 0x23345db88fa8fdf 0x1fbc51ececf13bb))) (q (q (w 0x2c0400e47ef8202 0x7449b87ee95cb 0x3a45d78fbc8fdf 0x95434489378d06) (w 0x1adc76d880f093a 0x2dae366835506ae 0xfd40e889bb1a75 0x34ea5bec631101e)) (q (w 0x1b345b58b7d1f1e 0x40400e8631196e 0x16325b5c01d1602 0x4b4789835912f6) (w 0x1a14085806f0126 0x106c28885ff006e 0x37547078e0b093a 0x1a34404899d0c62)))) (q (q (q (w 0x2724472458d8666 0x14040dd80d1113e 0x54c50e81fb1202 0x17c06f8065006e) (w 0xd641e9851712f6 0x1014023849d042a 0x20244ce83291172 0xa1c7ee83330d1a)) (q (w 0x1b34339858d0ce2 0x4043f785df16d6 0x3c72202c01d0d6e 0x101469d85450abe) (w 0x1a344048a8d11fa 0x2dac3f785df003a 0x140631886ba880b 0x23f428085451e35))) (q (q (w 0x1a344048a8d1202 0x35945b587ef0bbe 0x101600e8631080a 0x29d40a1c1430d81) (w 0x18c4367899f0aa6 0xcc01a8bd28b1b 0x14042b1848c94eb 0x19f453a858d16fb)) (q (w 0x2dac20286cf0482 0x7431887ef0bbe 0x389c7c78e46880b 0x101424a801d064a) (w 0x147402f84b8864b 0xc942ef8a3c8b1b 0x17c68547ef8202 0x15942b18f44947b))))) (q (q (q (q (w 0x2ebe0e68e4c96d7 0x12d408784f502a9 0x2392087c0df010a 0x16bc35688cd1ada) (w 0x5644db8359152e 0x1a344058329175e 0x389c1928101003a 0x55c4ee44b5880a)) (q (w 0x18ac3fc873f0302 0x9dc2db85bb040e 0x147469e8975120e 0x3c2c20e83b90c02) (w 0x18c432a8049088a 0x1a3440889d9092a 0x347c502890082af 0x21bc1998e791d16))) (q (q (w 0xabc1e985ab1a76 0x277446688fb1882 0x24144838ac11616 0x1be440883e3152e) (w 0x202c52d88fd102a 0x55c02281d90d1a 0x65428f8e27096a 0x19c419287ef0bd2)) (q (w 0x7408084050d9a 0x101424a82871af6 0x2ebc0e681ac82af 0x21468541ad8ce6) (w 0x1240d68037096b 0x159435b8b6b1fba 0x1fbc2f481570ac6 0x18c433883250652)))) (q (q (q (w 0x10141438101003a 0x6b600e850102af 0x19f4338c2370091 0x1af2339c5e9091a) (w 0xec619486310762 0x12541d8810f17a5 0x177c024816d0652 0x29d431882870ce6)) (q (w 0x2dac2b285530ac6 0x4042028157035a 0x50a087c325003a 0x2df42408f43133e) (w 0x14c429c8e271f4e 0x1b3c53a8631133e 0x1b3c6a54143803a 0x12540a189930092))) (q (q (w 0x43c367899f080a 0x43c572801d0c62 0x3c7c2ef8ffa821f 0x181c08086bb0a8a) (w 0x74318866b1aca 0x3f1435e4101821e 0x1aec2b285630287 0x43c33581010c62)) (q (w 0x3f447d94101803a 0x55e0a08d5e821f 0x246c4af88ab11e6 0xc960808908835b) (w 0x4b4094810f0a39 0xec6024810f8abe 0x35947e08d3b0c7e 0xd6435e44058abe)))))) (q (q (q (q (q (w 0x101624c84048ce7 0x1fbe49d89c71259 0x2c2c6c3817f15ed 0x257c49688f31cf2) (w 0x222c42f88491236 0x1be44bac96711ba 0x202440a8a97133a 0x7644bd868f1016)) (q (w 0x38624dbc049088a 0x26dc0b4897f095e 0x2fc469b833306aa 0x389c2f4801d13a6) (w 0x282c4ba49b78a6e 0x25ec19989671292 0x1b343328d371a76 0x20444058a9713b2))) (q (q (w 0x1be44048a8d133a 0x6b44a44975902a 0xa5416c8071035b 0x368480a897f1eb6) (w 0x204c54a897502d2 0x14dc0ec89b70d1a 0x1b3419281011c4e 0x25d62f48665003a)) (q (w 0x1a344058a2d0fdd 0x1bbc080851f12ea 0xc3c7c147ef864a 0x34dc4bac8dd1236) (w 0xc9433287ef0bbe 0x1f2a4bdc01d0202 0x19ac1438fd305da 0xbb62ef86651a6e)))) (q (q (q (w 0x3dd47d182a319d9 0x246c49d88c311e6 0x259c445885f1092 0xbb4346881113b2) (w 0x1fbc1ec85df12f6 0x1b3419281011a6e 0x2022176c01d0cca 0x184c43b46659efe)) (q (w 0x13467781631afa 0x212446189491d42 0x233c54b88dd1116 0x2a3433283d90bbe) (w 0x127c346880b1012 0xbb42af85450202 0x3dd461e47ef803a 0x217c424891b1276))) (q (q (w 0x204c378888311ba 0x4043f7868d1016 0x7417685450d9a 0x21de2868fac8fdf) (w 0x233e12684950ef9 0x3f6415c8a110949 0x24ec46189491eea 0x2a5c4b3891b12be)) (q (w 0x20444ec880b145a 0x204c3788809151a 0x265c1ec85df0d1a 0x15142af87ef119e) (w 0x195400e86cd05da 0x293a176c3250202 0x1fbe40889d91642 0x233e1928bc10091))))) (q (q (q (q (w 0xea45cc85751f45 0x24b44a48eb50782 0x25ee4b3895f1276 0xd5c7e08f730d75) (w 0x7417683251a76 0x15942b188ce936f 0xbb600e82ed136e 0x3942467c09b1315)) (q (w 0x151433249b786a6 0x188c48483430d82 0x259c2ef892d149e 0x2524346881113b2) (w 0xbb43678101080a 0x18ac2db4665803a 0x1e241d683991416 0x184c4d280290fe6))) (q (q (w 0x58c6bf802f02ee 0x222c46e8ea10566 0x20444ec8a6d1092 0x230c0268809151a) (w 0x259c346880b152e 0xedc28984428053 0x19d411f86c1160e 0x20cc1c9866f0cd2)) (q (w 0xa418d8f7b1322 0x17a41ec89090686 0x202c54b8b530cca 0x252424f86550d1a) (w 0x7417686cf080a 0x1fbc34640298202 0xa42a98d91125a 0x101408089671292)))) (q (q (q (w 0xa600e82ed0d9e 0x1b0447986231699 0x2cf42be402f908a 0x13401785450afe) (w 0xea42ef8a0b1186 0x3d9c4bd8fd9094a 0x24ec4a4895f1eea 0x19544b3888b1092)) (q (w 0x202c5168a970d9e 0x2a3440889d907c6 0x1a3440986f11012 0xa436784050202) (w 0xbb400e83250686 0x230c2ef892c8053 0x20444ec802f149e 0x188c4b389490d1a))) (q (q (w 0xc941a186cf0d82 0x101408080290aa6 0xa600e82ed0d9e 0x3b8a017c3df1a89) (w 0xa448641019dd2 0x35143418a1482ef 0xd5c024866b12e2 0x74014817706aa)) (q (w 0xc9620e86dc85db 0x10740178fcf1325 0x1241768fc0805f 0x740bb835506ae) (w 0x3e3a176c01d1a76 0xe4e4dd83551f32 0xd5467a81b90c01 0x2f020dcc1d10c7e)))))))) (q (q (q (q (q (q (q (w 0x26ec4b881b90cd6 0xa400e817705da 0x5de51e8ac48053 0xcb20dcc4330a39) (w 0x12747ff42ed81fe 0x6fa221c357076f 0x180425c89f1080e 0x12e2289c495050e)) (q (w 0x7dc0df84070806 0xddc0c9826f0a26 0x8ec3628ea506f6 0x389c035805f0dc6) (w 0x12544c9851d0a62 0x191c02385e30bca 0x1f121bbc41d003a 0x100e47f88fb10d6))) (q (q (w 0x2a5c6e9886f119a 0x163c20144079016 0x374c429886f119a 0x344346880b152e) (w 0x164c2cb827307f2 0x19402f86d10d6a 0x14741998dd50b2a 0x74c0f586c51326)) (q (w 0x180434186851ae2 0x191c02385e30bfa 0xa41bb841d003a 0x101c14a828e83a7) (w 0x27642dd8fdf02e2 0x7dc139868d1022 0x3c04032805f03f2 0x107434189930a3a)))) (q (q (q (w 0x94c19983b90dc6 0xfe6023804506ba 0x241a201c4411d7d 0x1b8c23f8f0b07f2) (w 0x1fd436283770bc6 0x191c01481d30806 0x37521fcc01d083a 0x1a0c4c983f90da2)) (q (w 0x74c20187f50c42 0x74323841d06ee 0xec20e9c9090052 0x2b402443778696) (w 0xfe65f886490763 0xdde24a8fd106ee 0xd2c203c34d0091 0x5da2f4c6e30a27))) (q (q (w 0x48462645fd9dc6 0x1472332c2c7071a 0x2a04485466981ca 0x19a42fc81fb02b2) (w 0x2a5c713823b092a 0x202c52d8f390612 0x3d5453146698a3e 0x2404472817f0cba)) (q (w 0x181c2dc890b10de 0x3ce418486650cd2 0x296c5c089d9151a 0x1a3440588111012) (w 0x4443118361032a 0x389c11d81d90a3e 0x199636286490092 0x12433280e51589))))) (q (q (q (q (w 0x241c1bb86c50c92 0x178c0e986e30bd2 0xdde00e80290bca 0x17f2332c2530515) (w 0x24241bb86698a62 0x742f486c486ef 0x19be20d89c08bd3 0x17a233ac0f50631)) (q (w 0x3b9a2f4c02903a6 0x78418c46b585a6 0x2a04305859f0dbb 0x242c437890511fe) (w 0x3ce467d86231072 0x1b8c1b088ff1ebe 0x202c52d8a2d152e 0x17a434688111702))) (q (q (w 0x23922f4c02906ee 0x20244ce88fb1742 0x1e244fc8eb68f13 0x3f44049804906b2) (w 0x178c00e8499021e 0x3bb23f7c3330052 0xe9455488e51cfe 0x374c48085ad1416)) (q (w 0x20e443788ff11f6 0x202c54b83331fbe 0x2a344ce881113b2 0x35a3f9c6c51012) (w 0x1a32419c123025a 0xa436287ef0fe6 0x17a4368837703a6 0x14b479c47ef803a)))) (q (q (q (w 0x198411383631bde 0xcdc05d87a708ee 0x282c15183a51552 0x239441b8fd90b5a) (w 0x23fc47d8dd31202 0x3f7c41c890b10de 0x2e044058a5b152e 0x2a344ce881113b2)) (q (w 0x7ac19647f39012 0x2a943ab41eb9356 0xcb640889d909c6 0x5c402482531cf5) (w 0x1fcc32486230b72 0xf6440889d9065a 0x1fbc34686230ae6 0xddc0e980290bc6))) (q (q (w 0x242400e85e90da2 0x387c02441d3920e 0x87424c810f13d6 0xdde3238908865b) (w 0x23941e283c313b5 0x16e42db886f1202 0x1e244ec8185120e 0xd341ad868d1022)) (q (w 0x188c19983770092 0x1afc35d832d043a 0x1fd20c2c01d03a6 0x87468c41d3883a) (w 0xcb435f45e38d7e 0x17a675286c4865b 0xc623c4c41d0efd 0x10cc28b47ef90de)))))) (q (q (q (q (q (w 0x1fce0328b170a3a 0x14524bdc4651c3d 0x7e413949ab8b26 0x114021864e9383) (w 0x10b6215842c93b7 0x3fe0fa80ff006d 0x3b4a4eec3590d89 0x55c44f49f1808a)) (q (w 0x241447d88e51202 0x246c15188f282af 0x257c0a088aa93f3 0x25244e488aa940b) (w 0x285623084209423 0x26820c2c1851219 0x28f625289a180f2 0xa02531c9f70ee5))) (q (q (w 0x36e253ac099054a 0x276c4cf4aa592f6 0x1aec55286be933f 0x14cc20c8ebe93b7) (w 0x13446a98a3a954b 0x139424c89fb158b 0x35a402e8da495cb 0x134a583c2c50496)) (q (w 0x3052562c499158a 0x2d7c3f44b1789fa 0x2cf626f8ac49643 0x243a5afc2dd0f95) (w 0x6145b5c909159e 0x2e66365884496fb 0x1aec1a5834d1ded 0x2ffa5d0c6cb0d7e)))) (q (q (q (w 0x2cec66586270626 0x20845778b2b0df6 0xa7c11487770ffe 0x188c5b386c495df) (w 0x2bbc3b187eb169a 0x5e45d088fb053e 0x24147af8b0711ca 0x22dc48788531ba6)) (q (w 0x2df40c288391216 0x2494428893296cf 0x28ba492c94b128a 0x178447f88fd0752) (w 0x24245be818516ce 0x2cac3f38b4c96cf 0x22dc47d88e50fcf 0x1aec311890b1ba6))) (q (q (w 0x243c3648ceb1546 0x2df40c285e709f2 0x377c47e4baf96ce 0x242c30488ff1202) (w 0x1b2435d8bd38c46 0x2df45d785e1121e 0x9ca5b3cb67030a 0x24c25d7c1ef03e2)) (q (w 0x1f025f7c9410752 0x236c34d8c1580ba 0x139c7e884d1049e 0x12640c28b7d0bce) (w 0x36fc10e8048988f 0x1afc4ed86bb021e 0x1784087cac50d32 0x12640c28b7d188e))))) (q (q (q (q (w 0x276a5b3cb67121e 0x276e0c28ac50d32 0x125429884ef0965 0x13cc24a83f6988f) (w 0xfde5be81850bce 0x7e4626c1f71dad 0xebc65bc6211953 0x2df42f383f7050e)) (q (w 0xcbc71343f796ce 0xb6c510824f010e 0x125465f432f830a 0x6142f0832f19d7) (w 0xa4a197cb6707ee 0x18821fbcf191dba 0x354c4a344418882 0x2d9e24c85170a2a))) (q (q (w 0x1824482854111f9 0x2332676c8ff1216 0x3d7c45b88fb197a 0x33b42f0890b0c12) (w 0x37046df8d18997b 0x276c56286990d7e 0x2bc7e849db830a 0x23324edc49913b6)) (q (w 0x182445b88fb1626 0x1aec5e985e11216 0x32f467b86c90666 0xcbc5be8b9913b6) (w 0x36c2589c90f030a 0xea451787e10c46 0x182448088ff11fa 0x243c0c28b7d1216)))) (q (q (q (w 0x28be2f08dda8fc3 0x2c4c5be87e1030a 0x43c0c247e1865e 0x1f84087ca2f0932) (w 0x2df40c2890f1626 0x2df448547e1865e 0x40420e858c945f 0x1a641ac835b0092)) (q (w 0x188c35d86c51212 0x2ddc5274101892a 0x241423a81010b1b 0x2404304866911fa) (w 0x28bc0c287e1121e 0x2c4e5d089088203 0x2cec25c86f31041 0x1a642fe851f1dd2))) (q (q (w 0x17f618784950d76 0xa5c2fe86230b19 0x241423a8b1311f6 0x19a447288fd119a) (w 0xcbc08089010c12 0x28bc0c287e1121e 0x23ec1558eba8203 0x18245cc88b7119a)) (q (w 0x4042f0890f1216 0x376c0c28b7d065e 0xcbc0c281010bc2 0x276c087410196fa) (w 0x2df40c28101121e 0x3d841f34101865e 0x4060808906821f 0x238c4988bbf1191))))))) (q (q (q (q (w 0x127450a851c830b 0x238a2fec06d065f 0x19a649088b110ea 0xbb2379c2e50d4d) (w 0x3a341378d6902d2 0x92c28b868900be 0x9c475e80fe85db 0x147207fc05f04de)) (q (w 0x124094812d1f66 0x227a3f0c49909ce 0x150443a88fd0266 0x23fc6e988fb119a) (w 0x276e6558b6b0202 0x2146485885111f9 0x23ec4668875113d 0xb941688dda942b))) (q (q (w 0x276c65588ff142a 0xe9408e49db96d6 0x9fc5e58b2f023b 0x1ee437885ad0502) (w 0x20844128bb90ec6 0x240404c886f1072 0x2cbc226811c942b 0x1ee42d6828104fe)) (q (w 0x21bc41c8bb90ec6 0x1d9208ec9010132 0x1c0c5ff8cb1106e 0x15fc23784730a92) (w 0xc4c08e87d30b06 0xa8450a8f391996 0x21bc41c85230132 0x5044858dd310a6)))) (w 0x8ec90111f6 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,153941828894725),(2,1787965338231554052),(6,23891640325),(13,145138219417609),(14,1144050660432199899),(15,145140367032329),(17,11275534473),(18,13423018121),(19,13423149193),(20,1117025214377279707),(21,130306960498860),(22,96721112662291393035018265),(23,631422266487163371826093637839),(27,13691617436),(29,14942214005766452543494),(30,1148554808472903833),(31,1616823056242884630),(32,10920747242002669969446),(36,13825851550),(37,1787957641247653909),(38,23891124265),(41,202317723713553),(42,8120729636),(43,1387144423116546068),(44,74961665934850811890303125),(45,71032693932608561176076469),(54,15705358491),(61,1243022086335823893),(62,1243039678521868309),(75,8117553797862075375769),(78,193134968324319696343904944134),(92,8121098308),(93,15089787958356128956422),(109,986400480124199067),(113,954869236425367636),(119,193137990638882247014325854214),(121,96717496956335008839499805),(124,186922681475101),(126,112161730027669),(127,7084387495002376650907),(128,1049465171914481850),(135,1661872247864344584),(139,25577349218380591483032207502624218130492153790468),(142,4868308201248517038726711110721561),(143,105563922063512),(146,1008928924963709084),(147,842270998262964375),(153,1121523864054464665),(155,871594416043363449824990142472),(157,11806208971939439157273),(161,9445881514499979567262),(162,10625756950164884652056),(167,864779649745649816),(168,1008894837821505688),(169,1008911880453079196),(170,1008911880453079192),(171,5679629350844683305944946932383764),(179,10773132750418941878306),(185,255039224581425708654999502852),(187,999920078253891780),(189,1612349146650763299),(192,10846928735012546469922),(193,10847144907794660253730),(194,9371846808337247862869),(203,130307832791211),(204,693263348474096233524249149460),(206,66526628192324),(207,6678523088336269287572),(208,1071983720074371111),(210,31133049917344037327937561),(214,5679654112668595246347858836127764),(216,4827790424065085954034364730122400),(217,1153058409375244441),(220,8191349784655307579546),(222,38552277366826182375814960732941197464),(233,72544330885527008173482188),(238,7859128224800700661913),(239,267919925828286292564210884137143912035537898486939652),(245,71939757254704160971374748),(273,1058472920119468213),(277,11215908654132681343016),(278,11216124826914795126824),(279,11216124835161333678124),(289,864788446912544936),(290,1080961229026328744),(291,594281343638898662748470952072),(292,1080969475564880040),(306,11363446580123690835993),(316,3473529),(317,792354169325761263673450889248),(323,129758010237125),(328,69520245219352135603650710),(356,869295345343127705),(374,41376724608497330937653637297338769589),(375,71335294322393693130547373),(378,8191345281054270775475),(379,1148544913472209082),(380,113262516879511),(389,96725429056287803458363437),(396,188186231035228624215785734148),(398,1058466321908850861),(402,589330491430671611160809824443),(404,105565801365684),(405,14228742341),(406,633902377953708265763319275735),(407,8818597631606459564186),(412,14351918195407746891782),(419,1153058407294771353),(434,188573156950054),(436,12987016787982039982112),(441,71939757254709658328088748),(443,140203773255866),(444,72846562344924367744917689),(452,3219781),(457,9408897946114548474043),(459,9150666053127594803268),(461,1932084926770348099),(464,1531274456545730627),(470,11953868503918762827842),(472,118211325837463),(475,122060489081019),(477,1477228511432826888),(483,8121098276),(486,60755311598650549368701076),(495,132507057873052),(497,3481929),(500,12101424440460393652249),(503,42207857228854686786719679103767298250),(506,71939794188723605458084010),(507,21559769801284989779434011737609948336825671385238),(508,77077691956553783096885399),(510,102765631471777042886525013),(513,1067475172176011466),(514,77380661380309477790277847),(515,1148531167630713006),(534,23891517517),(535,131956429430987),(536,71032767728592055201939643),(541,9445818464106941358256),(544,131957301944492),(545,1148539965468532895),(548,1657386792527847503),(550,188022327468054),(553,126941269766614630185648198),(564,40047719724170117953834380880804102340),(571,12396644407632502292552),(572,12396716465226540220488),(578,8117553797862075695257),(582,1008921229322191048),(583,1080987069898670284),(584,1080987069898653896),(595,3136252770294392332313),(596,71637009259452786955165844),(597,846779546430898324),(602,990912328840544413),(613,1004422027741298887),(615,1004412130525642903),(628,8191322758109136625814),(632,8302025742199402438809),(640,1153061708514549982),(643,5030592245342030360152408197726389),(647,8080592741425252499626),(649,140201558548671),(656,186923486978125),(670,8301994215350193037460),(672,59380138156105),(677,58491711542886981463817855311657820185),(693,1144037465621479638),(695,1144037465621446831),(706,1040453574143418569),(710,34156213174254880730775625),(711,837768496938950713),(719,544997683829055541),(722,11437526295343385714710),(729,1148554809680863401),(737,999919527894007995),(753,9445881515050809278647),(756,77078171666487937311948983),(757,5172628539734807906794770336891055),(761,4807512974987410561600737579991194),(763,29017724903431166723489798),(766,8818597636004707524812),(773,1657386792662081613),(781,16108069098),(782,1004406083547447455),(797,72846340961487381033566376),(815,1013430327178862740),(818,104465954168998),(820,9371810779539155198037),(822,13909682801167412166678),(823,8781708649257825427661),(824,1085480771773603998),(825,1153061708312797359),(826,188186231035228624215315972100),(841,6936818042713390014618),(842,206716306726967),(843,950363987597811866),(858,7527140876319328641172),(865,1148550411030372527),(877,986403780672307295),(878,188186231035228620367495036932),(882,1751936541212590084),(883,59379332710420),(884,1769950939722072068),(885,1541621601013594069809542570573828),(886,14794631044877875544068),(887,122060556427451),(888,3514721),(889,1121523865060974745),(890,195729177395268),(891,13023910282176974364720),(892,3547457),(893,13577312604387119996969),(896,3252489),(897,14315015698961427202052),(898,3449141),(899,14610163604140780027908),(900,14794640053176776130566),(901,14942204997467551956996),(902,3514711),(903,1896051180807946265),(904,1582216129875072045039775274549252),(905,14610172612439680614406),(906,3547417),(907,3186983),(908,869297544769216676),(909,1747442836787363861),(910,421970241644703555866239658667576685363204),(911,3252501),(913,77078171666487937311948987),(916,3449113),(918,65289410679062857581273236),(919,3219749),(920,995401083450245292),(923,3219787),(924,1541591888941272553707278082113540),(925,3219805),(926,3252519),(927,3350823),(930,3449129),(931,113262651236539),(936,1058466323385295035),(938,11437373172956055117849),(939,1148538315999994054),(942,3547445),(943,71939757236704607144108230),(945,3449143),(948,3547447),(949,1860017436120891414),(950,23576378015458226969116678),(952,96717644530287597978984473),(958,128658297209010),(959,1071985919098699949),(960,1121523314298650777),(961,8523265061247782371497),(962,1396146674501820463),(963,3252549),(964,8781708649257691111597),(965,999920078253711519),(966,9371810785588482990238),(968,34155954870292205582065737),(969,34155733495842075348115481),(970,3121273),(971,3514697),(973,1121523315104096440),(975,209464213282857),(977,139652675313857),(978,1481740908562669641),(981,50583239688228),(982,3449173),(984,3394583748519991353369),(986,103370979681136873533243447),(988,3449175),(990,71032620136623418419798216),(991,463918595072901142),(992,828761849185239188),(993,237712598167494355054963589124),(994,107598382825257025075806214),(995,986405429537317021),(997,117110337872040),(998,533621239656033187857368314968307694436358),(1003,495452590168531014),(1004,71939757254721205549359317),(1006,1121506820483260569),(1007,28254445676),(1008,5050889510830800850404853612535982),(1011,34156213174254879254175785),(1013,3449191),(1014,1062978720179642575),(1015,460536666566192129819141177348),(1016,11363577188362450542617),(1017,8634076146023964197015),(1018,8855509141299683492042),(1024,9445818463007429746864),(1025,8670969634721742831774),(1027,118210252177591),(1030,923343489412268188),(1031,8265136757100646998196),(1035,15168348341),(1036,972894631594852509),(1037,207265190346812),(1038,96717644530288698296016921),(1039,8633891473697612832933),(1044,128656686538949),(1045,123709890977989),(1046,1657386792661819437),(1047,42540184515162581979670905412962877610),(1048,4787176090580830979885349832261781),(1049,7969853728537095381128),(1050,8117526774615043907737),(1051,1914091971288031279),(1053,9408924972110828871846),(1054,71939646596776409353797790),(1055,1067476271016558792),(1056,77380144799411770624311449),(1058,1153061707239137463),(1059,1121523864993988761),(1064,1080973874214740053),(1075,18776927656597554358921924727409786884),(1076,990910679573217435),(1077,13909331456075047043101),(1078,8670974137771346067643),(1080,1121500773102297254),(1082,436895897461628953),(1083,67405768890801585246396594),(1085,13909281931323559649305),(1086,66526628192333),(1088,9187564043225441697945),(1089,193529079644177),(1090,9187469458837174059208),(1092,13135072689511304691820),(1094,9408708772937214533798),(1096,33551454981403058062360582),(1097,195720317820963),(1099,107606204348333668304265248),(1100,819747501359243321),(1105,12987516736468945698848),(1108,69521499633976294127747157),(1114,819754099503210553),(1116,1148538865956937887),(1120,15533194430343963000885),(1127,2089303612203420357026451332136964),(1133,1153061707239186583),(1135,9150666023437828227180),(1139,9445881516150119317662),(1141,767592345487589822659620749368),(1147,9150449851756030926901),(1169,103371644043211582743494740),(1170,8855446079359088656470),(1172,1008922878186094661),(1179,8670992153819391426747),(1183,990912328639266965),(1187,999917328870719643),(1210,9150639008438073852072),(1213,9408915959963302158543),(1214,864791196093849657),(1215,918837140468826260),(1216,7859141737249454194841),(1217,8080646798915438813337),(1218,7969961829224420925593),(1219,8634067138824910708885),(1220,14462598659850004201478),(1221,255041944849009797557095890948),(1222,255039224581488759049782689796),(1223,8523409194030192017609),(1224,869299194237984922),(1225,9408897944465281007823),(1226,34156213174254881401921609),(1227,8634112172071532306526),(1228,66526762426438),(1229,23892107372),(1230,3383607),(1231,633902377990606257510164209823),(1232,25692219556204164505796614),(1233,188186834870868059434057252868),(1234,14499483139698522718212),(1235,8117540287063797563547),(1236,15033917536),(1237,77681785944992622136934602),(1238,104466155389082),(1239,15168348338),(1240,3468402264857574424644),(1241,229254349103124),(1242,129208120131762),(1243,9445881516147971907742),(1244,215420307399721715249061240852),(1245,140202699612334),(1246,3468402264857574031380),(1247,188026622558295),(1248,8744571940339027574932),(1249,28413151353713248679927833),(1250,11437445230550160171049),(1251,186923151433801),(1252,11437373172956122243097),(1253,3481957),(1254,9408924974858399916207),(1255,7121289991998116454554),(1256,990909030104334515),(1257,1148548761293119647),(1258,544759813722670512407171031194),(1259,122060489179290),(1260,3481959),(1261,5050889511435374449682159504933044),(1262,1148548761762848943),(1263,2509049960989318357028),(1264,1121502422638174372),(1265,7010609527555657932954),(1266,8744747603266966757530),(1267,130305752391836),(1268,1148554810352320734),(1269,131404995747998),(1270,1121518367436087446),(1271,547233880191141913280371900569),(1272,932350688801276086),(1273,77380661380308926490812592),(1274,3136275288292529184809),(1275,3383655),(1276,1053947878135767097),(1277,1013430327178879126),(1278,77380144655278989020307616),(1279,1121496924677259414),(1280,544968544019193876),(1281,8634062630276407222431),(1282,1053965468308086817),(1283,66801010733996155004666020),(1284,1121528813937238197),(1285,1612476689999913039),(1286,1715904447135522836),(1287,77380440014875341092094105),(1288,93700385060214144412090423),(1289,1153058408301600951),(1291,544992184458739750),(1292,8080619763022815215764),(1293,1153058409375342775),(1294,1148538315932745878),(1295,3088753),(1296,990912328840544437),(1297,1067476271821963420),(1298,2924853),(1299,306277763768557604),(1300,8191322758109673889942),(1301,1121523865061073065),(1302,3416405),(1304,8302021240249378316486),(1305,3394583746320766631961),(1306,1144051209113092180),(1307,2924885),(1308,382846104058011673),(1309,999919527894007959),(1310,841827035144166993446876348422),(1311,75264524646595421894131848),(1312,1013431976647631002),(1313,544968544019193892),(1314,8080633286466685280406),(1315,986406529182982294),(1316,1148541614467752086),(1317,869299193969549462),(1318,1148524020402397338),(1319,1612349146651091017),(1320,22817710085),(1321,1153058408234655928),(1322,71939794188723605390835866),(1323,3800344561398210437140),(1324,1121523864994226360),(1325,3416445),(1326,15168323771),(1327,1153061708514517182),(1328,1153058409375342761),(1329,2941249),(1330,981904030073552968),(1331,6973698021711395790996),(1332,8670969634171383308442),(1333,1058466323385409690),(1334,3481897),(1335,1121500773102297238),(1336,77380144830941916288123055),(1337,544996034964029478),(1338,11437373169106824773657),(1339,869297544769233046),(1340,14832795845),(1341,7121298996998348021926),(1342,15168364722),(1343,29319919527918514207105053),(1344,23891681316),(1345,70126220762173494508462216),(1346,1153061707440644286),(1347,9371950397727291392174),(1348,1121515067961417897),(1349,495452590168531017),(1350,3383639),(1351,2629943),(1352,3449209),(1353,1153058409979510985),(1354,3514649),(1355,3416421),(1356,1607825203843858440),(1357,3468402264857574424596),(1358,3416373),(1359,680110070495371320),(1360,1153058408301600949),(1361,1153058408301519029),(1362,1013431976647581901),(1363,1153058409979633880),(1364,3456780219553411529659257967432839583640895492),(1365,4464621025928227291209),(1366,696325),(1367,113262516822174),(1368,8892402627248079429833),(1369,1153061707843354831),(1370,1153061707843297487),(1371,2924841),(1372,1148521271623344282),(1373,8781695141208057634985),(1374,13209012797539591192614),(1375,1148524020133961878),(1376,2916357),(1377,8523251547150365376687),(1378,8486502193434690511048),(1379,986392784549593258),(1380,11806208975238511108144),(1381,10330469444392132485142),(1382,20737523748),(1383,1148554810352296158),(1384,59379802611785),(1385,4464526443736432091161),(1386,11363577191111565156377),(1387,1148540515224502446),(1388,486421748863377449),(1389,1540287703718486089),(1390,8121057348),(1391,195728975241289),(1392,1531274456545533977),(1393,1387144423116546084),(1394,75264118786716549166850248),(1395,1153061708312879291),(1396,66524212011053),(1397,196828621758567),(1398,1531270607113986073),(1399,571693153963372362717492920211564558073860),(1400,11437373169657520111641),(1401,11806208971939237896224),(1402,1540278906014588953),(1403,16118471665027722502496899308154044420),(1404,8634076146023695745211),(1405,96717644530287598515912729),(1406,544986138151395353),(1407,574473698178451860764287598728),(1408,1148550411902787771),(1409,32154284995056160575826414059606857065925531795460),(1410,1612345296145539113),(1411,1121522763334852776),(1412,959382179283705925),(1413,23891386441),(1414,13209017296739560644646),(1415,13577312604388260913200),(1416,13577312605488510935113),(1417,1148554809076883642),(1418,206716306726937),(1419,1153058408905498777),(1420,66527701696548),(1421,8121057316),(1422,263407902679500065110980416622110185215707926830825476),(1423,1153058409375244457),(1424,108509062263234984065540132),(1425,140754602025055),(1426,1544767661295443988),(1427,196828621234246),(1428,990909030104334517),(1429,13577312605488510672937),(1430,28412966877251568434323481),(1431,1540282755446136857),(1432,544986138151419924),(1433,3568271690894264748228015965825468779053842436),(1434,12986944728738600329241),(1435,29319919527919613718749209),(1436,4464548966684787482649),(1437,208914793332796),(1438,75264118773204100748845256),(1439,3800452668132514504777),(1440,1544765462204956694),(1441,1612349146650828835),(1442,70730462473201304254800026),(1443,1071986469458731210),(1444,981884784526155799),(1445,12987016787982040137801),(1446,1612349146650828841),(1447,990912328639267003),(1448,1121523864994128056),(1449,195728707903685),(1450,9408897946114548285614),(1451,4169401061505434820681),(1452,1153058408234393753),(1453,3468379729814993813526),(1454,195720317935657),(1455,1121513417351692441),(1456,5030565002197725974164590453653668),(1457,959370086871089316),(1458,140754602672239),(1459,8486502193984647651528),(1460,15168323765),(1461,136905372713146),(1462,3121505),(1463,65289853400927223680278664),(1464,999917878962176183),(1465,855787295844245658),(1466,8117553799512148558026),(1468,99136086636484344456749124),(1469,6491123774564741343056225133461536),(1471,8191322758108935610527),(1472,3481969),(1473,103366958043226976517808153),(1474,999920078253867159),(1475,574473699433001613256558190728),(1476,2892119),(1477,124259512524978),(1478,1540314091997552710),(1479,13209012797537443446854),(1480,529536189515128430142486870003925446164486),(1481,5050797892083890572844701569441844),(1482,195720653742153),(1483,104466222637207),(1484,1148554809076883639),(1485,12101573072443377524806),(1486,229255758389321),(1487,1531274456545697812),(1488,1148554809949536449),(1489,1153061708111864030),(1490,1121517267924459668),(1491,1148554810352296126),(1492,124258908332213),(1493,202317723713616),(1494,1657386791789469744),(1495,815249400968618132),(1496,1148520721666203814),(1497,1121528813870317761),(1498,1148554808674230456),(1499,66524815990820),(1500,3449189),(1501,124258908332215),(1502,1153061707239055519),(1504,1153061708514156719),(1505,1153058409979224233),(1506,99136086609449551411879961),(1507,1148554810352271576),(1508,9482495752530923241638),(1509,12988048112296238112800),(1510,72846488539936973401940144),(1511,1121514519010992287),(1512,8523251547150365376681),(1514,1148531167496462510),(1515,34155954681119577668190214),(1516,1148554810351902895),(1517,71939757254703061325463722),(1518,227064117125142),(1519,16108044397),(1520,1153058407294894249),(1521,7969898772228406386757),(1522,9445854480807251869865),(1523,126458804224199),(1524,1004420376862851223),(1525,8892402627248079315142),(1526,8781708636061336756398),(1527,139652205445189),(1528,1148548761561784510),(1529,8560262144282467025032),(1530,1008928922883293336),(1531,12617996332615760011289),(1532,7859182271295569412253),(1533,1121515067961442473),(1534,72846562344929316084162736),(1535,2292152470062705267505270049783812),(1536,8560293671679284551816),(1537,8781713157803979694253),(1538,1693453527530406009),(1539,186923151433805),(1540,479136349937748310582389128704904730435588),(1541,1153058408100274329),(1542,119860593279134),(1543,1153058407294894233),(1544,193520556818449),(1545,1153058409308422345),(1546,828761849185239191),(1547,1153058408100192409),(1548,1153058409979633848),(1549,1022421581367271574),(1550,111225344855148633401073705),(1551,34155733495852522185236550),(1552,544987237797380152),(1553,111230030895666736187424876),(1554,96718234970215894344867865),(1555,7932955736791659724953),(1556,96718530190178667869995049),(1557,1585320401457225801),(1558,8191327264458147291289),(1559,126038486647647107098779689),(1560,1153058409375523029),(1561,1153058408234492057),(1562,1085496718383702214),(1563,128657827389637),(1564,544968544019193897),(1565,89463204128345290686382105),(1566,8458064414020683719204644927356932),(1567,75264192528649149941842056),(1568,1711427238203236405),(1569,3394583748519991353364),(1570,3791251921785862436483225660886240854745858052),(1571,1121520016971964612),(1572,1071984270166614182),(1573,1121515618521759768),(1574,1067470222293115053),(1575,12986944724889437282336),(1576,970574310756137012088499470342),(1577,10330460438842279403528),(1578,12101501009351378804744),(1579,119860995301469),(1580,927840490963058740),(1581,1008921229322182856),(1582,8117526762517664342170),(1583,7870486084241975289056704531136516),(1584,10920724722354997215240),(1585,8781690634857772146863),(1586,1585320401457225760),(1587,1947304454500553425822304321011718),(1588,193137990638882247014594314246),(1589,990912328639266975),(1590,124809536331924),(1591,7859218298442515480729),(1592,15168397495),(1593,1531277205324603421),(1594,1787975233433698325),(1595,128106796474565),(1596,855785096552530079),(1597,34155954870293305093693513),(1598,17047396563),(1599,8117535783464169840788),(1600,990910129817329860),(1601,12986944728736788094997),(1602,8375817204499131728029),(1603,9777116656828877504516),(1604,8191340774157517881516),(1605,13624737989),(1606,96717644530288697490612249),(1607,1121528813870317752),(1608,229254349103172),(1609,22951944199),(1610,846777897162416149),(1611,1013430876867567764),(1612,5050896939377620237924734133133460),(1613,1121520016770474167),(1614,1121520016569147575),(1615,69521462848593783112138902),(1616,8892389116999288766630),(1617,9187518980837935972488),(1618,1396146674501804054),(1619,1148544913002586302),(1620,130306423562413),(1621,1835104),(1622,1148521271623344298),(1623,864791194214801465),(1624,7890624882221308542132586534797318),(1625,15168323733),(1626,231454445838377),(1627,1080994216992669877),(1628,855786745484386458),(1629,1143997874074738711),(1631,999919527893991621),(1632,12618036865012607672345),(1633,75264524574546076341141640),(1634,15906717853),(1635,7859159753297432559769),(1636,195720317935661),(1637,208913383825453),(1638,7084410014100092207259),(1639,990912328840634522),(1640,210470662272369615354122518532),(1641,1032471312351318007676605169670),(1642,1148554809076883643),(1643,32644576212320437915787296),(1644,9187528014428490023111),(1645,1153061708111863998),(1646,29319919527918514207105049),(1647,554662426678488025538321612936),(1648,75264229467180991491211424),(1649,3136275291041308254249),(1650,89464679908407982143356964),(1651,1153058408301404313),(1652,1153058408234295449),(1653,999919528095318213),(1655,544994932298260521),(1656,8892389116449197318345),(1659,1148554809278423230),(1660,911217564834510601242796285999),(1662,102770500966292360578662429),(1663,186922681638989),(1664,990912329042010314),(1665,140202833617055),(1666,1153061707037786271),(1667,1540282755446136863),(1668,11363487116369903132708),(1669,990912328840544404),(1670,66526292525078),(1671,544983388365717526),(1672,616566079247609641456335503534),(1673,9187564034978299257016),(1674,1387144423049437220),(1675,1121523315305283753),(1676,1148531167496429742),(1677,9408897926320587399322),(1678,9372022455321329320094),(1680,8670825501388973662362),(1681,9408924972110828609702),(1682,77682892866741631346016448),(1683,8781695141206178521257),(1684,1121528813870391512),(1685,11806776430441095692320),(1686,7140240110045289810226628444880928),(1687,11806208974138999431207),(1688,11363464596172608692259),(1689,1148550412104114359),(1690,131407075934375),(1691,1148548761762881719),(1692,7932969249239876427929),(1693,1148550411768807614),(1694,1148547112294277310),(1695,8707921672963121438927),(1696,628946084214071732561583390922),(1697,139650930286773),(1699,186923486978116),(1700,1148554809278374072),(1702,8560118005452407636007),(1703,195717969240100),(1704,7859258829188887683222),(1705,126457461932231),(1706,1062978720179380399),(1707,1121528812863496361),(1708,1153058409308496073),(1709,1153058409375604937),(1710,1153058409979584713),(1711,84628017358724685541613588),(1712,102266125508775),(1713,22972025727563611546714118),(1714,1153061708313092311),(1715,14020534418896505897020),(1717,1148547113099509926),(1718,544968543952085028),(1719,1008927823371681944),(1720,102266259726501),(1721,64382716206256697879199880),(1722,27985281092),(1723,15906439365),(1724,995399983804268701),(1725,8191345281055881576644),(1726,1540282755446251587),(1727,66527701671977),(1728,131405465313438),(1729,72845197051658138817970329),(1730,12986944728738130567197),(1731,11437274093764252966950),(1732,1153061707843117231),(1733,1153061707239137439),(1734,1153061706769375391),(1735,8781695141208057569449),(1736,77380144799411771832705225),(1737,990909030104375449),(1738,1121517267924459716),(1739,999920078253867167),(1740,36574175502958527894716457),(1741,136901614280841),(1742,70125113957525223174865049),(1744,112162871140533),(1745,918837140670292132),(1746,8486331036855090610326),(1747,1153058409375260841),(1748,1153058409979240617),(1749,8117540287063797440665),(1750,972878685320454280),(1751,23892107377),(1753,2924887),(1754,574474002033287802400930152614),(1755,70124745022643199228035208),(1757,1153061708111528111),(1758,1153061708111790287),(1759,1153061708111732943),(1760,1153061708111470767),(1761,9187514478338759835815),(1762,864795044384964757),(1763,7010591510958326538409),(1764,8265141264549907415237),(1765,72543814318142300389785809),(1766,8560118005444689322021),(1767,123159933780061),(1768,14020390289414376226908),(1769,16107651181),(1770,123160135106733),(1771,7084410014100092207255),(1772,102265856106533),(1773,8855473085561676660904),(1774,128657693196491),(1775,4058770141606545367113),(1776,633900564638729786918658711745),(1777,9187491980683735875782),(1778,864788446912536744),(1779,5192893617573557357036902855041192),(1780,75263602169766953224446100),(1781,549711573879893098299791720596),(1782,1153061708514443471),(1783,2256065416017525220485614090073118354050607751473861279748),(1784,11806425149670295011373),(1785,88255385108873683681992741),(1786,3456755714736341621603019487393064056269176836),(1787,13577312605488510935119),(1789,6715425557287482589209),(1790,7969961830872748654745),(1791,8191322759759008489673),(1792,51509674117993261889267651376092151812),(1793,1148544913472209071),(1794,9408879931715770368183),(1795,119860459299015),(1796,8154307658476785385629),(1797,105015844110507),(1799,71939794188730202729169068),(1800,6678523090535762395284),(1801,2080979),(1803,9408839380075791401135),(1805,77077212341207866917077190),(1806,9408839397120100876486),(1808,8744603467186022228116),(1809,65289853400927223747420313),(1810,968391031027835033),(1811,121510733455532),(1812,9408884439712907468966),(1813,132507192090782),(1815,131406606221470),(1816,7121285486749557342374),(1817,14295916630),(1818,112163139592379),(1819,1153061707843092655),(1820,29231292870764793461557929665670218224916441907204),(1821,1148544913472151727),(1822,1148554810352115913),(1823,1121513418693992617),(1824,1121518367436087494),(1825,136901614297225),(1826,8781708641010212880551),(1827,71032583247640519694049452),(1828,8670969634171584471212),(1829,112163139592373),(1831,1040432131384615062),(1835,72846488553457668425375913),(1836,77078171666487937311948992),(1837,1148549312122831006),(1838,140203773452446),(1839,9408879910273146044591),(1840,117661771563207),(1841,1080961229026295973),(1842,855784546662473897),(1843,1148547112495603902),(1844,77078171666480240596091070),(1845,67706967192911531851628696),(1846,1040449724778659998),(1847,1040435979809628329),(1848,633898146676441610717519790248),(1849,17047544035),(1851,534850550088384564190698979476),(1852,11806208975238511108128),(1854,7010587004609718722710),(1855,1148548761964175519),(1856,140202699579566),(1857,70125519893996081396629640),(1858,14314961658515886014504),(1859,6936804533563641110676),(1860,8117535783462223683670),(1861,122060220711071),(1862,1022418282630906004),(1863,1148547113099706558),(1864,544758000333977082968624529461),(1865,8634067138824910708890),(1866,7859182273494592667801),(1867,25235013880),(1868,1531363526316818500),(1869,9371981917426386534513),(1870,9187325324955051434148),(1873,71938096854073946102120617),(1875,129208120131771),(1877,11073953860),(1880,1062978719843868847),(1881,9150539925947602370620),(1883,1693459025222631545),(1884,990912328840503455),(1885,486424497642446889),(1886,112712828297402),(1888,1148538865957069002),(1889,71333560143779537660231848),(1890,8228193710663414268052),(1891,6936791021115222990996),(1892,1004423127856693406),(1893,1121528812863496375),(1894,1693493114512523444),(1895,102266662354981),(1896,824258248953856148),(1899,117110606307492),(1900,120960977551547),(1901,990912327095533726),(1902,8707921659766834151599),(1903,113262516986039),(1904,9371756703901859381268),(1906,75264524673640661775818925),(1908,14832697541),(1909,9372026979811073622184),(1911,140201558532279),(1912,1148540515224240286),(1913,824258248618221716),(1914,74960485185585412803067961),(1915,1148549312391004318),(1918,1153061707239121071),(1920,123709890977964),(1921,544992183921860649),(1922,42207857228854686786719678552132247725),(1923,1013430327111753878),(1924,139653480595643),(1925,9408897943914786971846),(1927,8080592741425252507796),(1928,195730117361732),(1929,72846488553450519318053022),(1930,8523251546600273993878),(1931,1022432574470013076),(1932,71335109706308876678520996),(1935,8486466154190297047134),(1936,131407344656581),(1937,855784546461073563),(1938,136355549888580),(1939,846776247694688411),(1940,9150639008438073851961),(1941,990910679573217461),(1942,77378373754336014710988969),(1943,6936804533563976687785),(1944,631420150387336677060953809086),(1945,9408879933363896836265),(1946,591806371546135859857825841326),(1948,1711499812279124028),(1949,1697989013397012540),(1950,136355549495364),(1951,304928894237698004548296326711805285138568),(1952,9408902456310104449197),(1955,819738703185780789),(1956,1062978719843958959),(1957,1035951073825439837),(1958,12618716960788444856407),(1959,41210124826677110246065858751696650388),(1960,9445881516151193452734),(1961,77077728922105571733528732),(1963,77077655067571434596901018),(1964,8670983145520625238223),(1965,846777347407683748),(1966,1144019870548959289),(1967,123159530913885),(1969,846776247694688277),(1970,815249400095285269),(1971,1531352531200540740),(1972,927842140230459543),(1973,8302025745497400500383),(1974,1080987063388184661),(1975,15168397490),(1976,990912329042010293),(1977,1148550412171329694),(1978,128657894572125),(1979,72544183262027123865976892),(1980,2924825),(1981,959372836052836505),(1982,1121520016971964597),(1984,628943061087708309864794357912),(1986,67103500542408131735937196),(1987,1040455772025512107),(1990,633883637795520634162293129391),(1991,9408897946114615632059),(1992,104466222637210),(1993,77380439803184168775884975),(1994,9187469457737460916377),(1995,120409275457709),(1996,8228243272802927886523),(1997,7527140881267734954138),(1998,986392784616775858),(1999,986392784549593261),(2000,72846562295390820097409222),(2001,1117021364676165700),(2002,864795044384907420),(2004,70729097265500169579102362),(2005,70730351788228313427124396),(2008,1013430326977437892),(2012,972894631594852503),(2014,120409141239978),(2016,1153061708514418895),(2017,8634067138824441004219),(2018,1148531167496462494),(2019,140201558532283),(2020,999919528095088794),(2021,837769597524320313),(2022,1013430326977274009),(2025,8080633281519486935193),(2026,864779649745641624),(2027,12986944727638283395101),(2028,23891451981),(2029,11476992165),(2030,71335294317890093301997764),(2031,24025817095),(2032,8892389113150192591044),(2033,71032472495102539003814066),(2034,10330856755609555116052),(2035,263407902679497342852045049120144949721053499408564228),(2036,118790096241747957077114884),(2037,8892389117548641870029),(2040,1612349146651041871),(2041,53173886739932892382396287346805178400),(2042,1441187619047669777),(2043,8892389109851255054537),(2044,8670956115124821647541),(2046,846848913330968638203718336581),(2048,1058466323385270459),(2049,67103463621887390765170847),(2050,8892389092256921264297),(2051,584378731273516561667997401258),(2052,1013431976647631035),(2053,121509726486677),(2054,42540103378093202111635124928386531485),(2056,72846082535912671397879968),(2057,846779546632364196),(2058,842274297536159913),(2059,8670956115125022974135),(2060,1058466873409642683),(2062,128658297209019),(2063,8892389100502855819420),(2064,1058466321573306541),(2066,8670956116224199057566),(2067,122060489179323),(2068,1058467972921286843)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1846902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10cc3988e090a85 0xbb407f851d1baa 0x474472824b093a 0x227c2a088fd16a2) (w 0x276c0808b6b1ba6 0x23f207fc90711fe 0x148c492890b0f22 0x13ac27f88ff120e)) (q (w 0x4043538b6b01fe 0x47447240ff9956 0x2142176c8ff113e 0x12646e48dcb187e) (w 0xb746cd810105da 0x276c07f82c511fe 0x2c4c483890516d6 0xa6c45040ff921e))) (q (q (w 0x5646a642ed852e 0x1d963f5870f0b76 0x3fc08086d30d45 0x19fc30c865290a3) (w 0x11402181bd0d02 0x166c0838f01029e 0x6f6369848b0b46 0x166c066882b1985)) (q (w 0x2106369848b1082 0xb6c5168aed1199 0x69457a88b70f6e 0x3dca0d2c3a90782) (w 0x33dc4f48fc10246 0x13e424581bd0b46 0x40444f81a511fa 0x23ec48089070da6)))) (q (q (q (w 0x22dc67188fc834b 0xb741728841119a 0x23ec47281a509fa 0x3fc42888ff052a) (w 0x28e46ad88fc834b 0xb4446688b7113e 0x4040d282c5059e 0x3fc42888ff0da6)) (q (w 0x41c090814e834b 0x122c42085a30b36 0x126427284d315ca 0x214407f86d3034a) (w 0x227c51c88fc834b 0xb8417188cd116e 0x23fc0d28de105ae 0x69607f86d310a2))) (q (q (w 0x6f62ca882b0825 0x1a822cac2c50d45 0x23f427c890f0d92 0x1b2435d86231bbe) (w 0x241c6e9890f1202 0x23fc0d280ff0202 0x243c36488da834b 0x12646f184e509a6)) (q (w 0x1b1207fc0ff034a 0xf5c23281a593e2 0x35c4301482b8822 0xa8444d48419e92) (w 0xb94354485185da 0x16847ea85189143 0x236e27e88a08a33 0x26e24edc4ff1bd1))))) (q (q (q (q (w 0x1a8a4dcc0770536 0x1ed44994a158d96 0x3f0431f87e08f6b 0x12323f0c6bb0d7e) (w 0x24c2499c6811002 0x253c4b689650f22 0x2dc2517c94112ee 0xb940994ae589ce)) (q (w 0x18fc31e8f6895db 0x2eda589c6c5051a 0x5fc2dc4b5199a6 0x130c2a3841696d7) (w 0x26221cdc70d0736 0x34bc2dc44178c4a 0x189c0bd4b718c4e 0x152409c857e82f7))) (q (q (w 0x1e42928c4296ef 0x13c028837080f3 0x2df6237857c80a3 0x1b925dfc2df1b39) (w 0x2694381898902f6 0xae0fc802a82f7 0x23da265c4630995 0xd8442846e584ae)) (q (w 0x23de2708dfc90a3 0x3a225e9c4971aa1 0x125c6c94c3f897e 0x28c626d8a30997b) (w 0x407a671cf8f0ddd 0x14e404b4ced8062 0x33ce2af8e1c812f 0x3c5a67ace7701a5)))) (q (q (q (w 0x4c43c54cfb8d06 0x261e25889868f17 0xba68fc33f1f25 0xc4642402f8ac6) (w 0x14962928a7e990b 0x3ea253fc6d51bc1 0xcfc7c64d2f849a 0x1fbe41c87ee9a8b)) (q (w 0x40320dec5930379 0x13d479f4d4b8062 0x35460748dea9a9b 0x225a5c9c2d71725) (w 0x304458148978c2a 0x2c766088b1c9607 0x3802006c00d1bdd 0x381a608c27f0136))) (q (q (w 0x8543028eb1086a 0x35a655785cd0092 0x169c2ac86bd0262 0x190436486bb0aa6) (w 0x1aec2b48d689b27 0x35942d38cdb156a 0xd647024ab58c82 0x36762b08ec89ad3)) (q (w 0x33ba6ccc2b91b31 0x846a64cef8556 0x2bbe3048aee9a9b 0x2432004c0091605) (w 0x18346644b0381fe 0x367e2ee86789993 0x19e445b860715b1 0x2cfc47e85db068e)))))) (q (q (q (q (q (w 0x83c1ac88e5052e 0x1b1c024863f0d7a 0x227c18785630aca 0x243c482854519ba) (w 0x240447f88fb1ebe 0x20845dc87c495b3 0x21bc4298dd31e72 0x23ec7af8525061e)) (q (w 0x151456c88ff120a 0x176c27f8bc68a4b 0x33762f08da695b3 0x2c0a44ec2ad1139) (w 0x18fc35e45258a4a 0x36c61a58da78d8e 0x344e17184ff1a25 0x144c35e86491211))) (q (q (w 0x15942b186cb0092 0x36ee1a58dba9b73 0x2c0c2928db9121d 0x20fc33c4525920e) (w 0x8dc6cf483f8cfe 0x372630489769b3f 0x2b564908ad51161 0x122c6ab8023170d)) (q (w 0x1784350448b89f2 0x377e2a9890e9b97 0x2282292cb030a4a 0xb845f248a18bba) (w 0x1496292890c9607 0x369a5f2ce65160d 0x37a60248de186b2 0x1adc02481870cc9)))) (q (q (q (w 0x337666e82cf0ccb 0x37ae024835917c9 0x23f25f0c2db17c1 0x243c2a28ad9167e) (w 0x15147af8b37113e 0x23fc48288fb01fe 0x227a56cc8e51202 0x23f454484ff023a)) (q (w 0x242c48088ff18f6 0x56c467411d920a 0x1ee454084c50986 0x214c7af8aef1772) (w 0x2404482886f1072 0x1240fe811d116e 0x3fc2a285630aca 0x2b6448588e511f6))) (q (q (w 0x15946f4411d921e 0x15946f548cf8ac6 0x47448780ff0ac6 0x4764838525119a) (w 0x3fa292c4470011 0x243408e890f1b72 0x92c60a828c823b 0x8340c94ad99cca)) (q (w 0x3fa106c1c9038a 0x2f5435f4c7b9bbe 0x2b5c3638bd917ab 0x36e65ec86c71f82) (w 0x97a6efc68b023a 0x1eb43828e991342 0x148c621889510ca 0x1f5a6f4c94112ca))))) (q (q (q (q (w 0x10a4004844b088e 0x97a3ebcb3f0afa 0x361c3b08a9d19a6 0x151c19c817f066a) (w 0x332c3eb86130e06 0x1f4c4108b770d62 0xa5c62180791bd2 0x2254432884f129e)) (q (w 0x25044b2830f0a46 0x4ce2ed813280f3 0xf940b880170389 0x17744fb83e3157a) (w 0x6143d487af02b2 0xf041d489c70f56 0x23e416881331262 0x148c43a88b100f2))) (q (q (w 0x25044a789651242 0x238c6ef865512da 0x370c14940799bbe 0x3b6a099c251051a) (w 0x375422047ab8a3e 0x223c4d08d088faf 0x1be402848f591ea 0x2a043e2882704b6)) (q (w 0x14618786091676 0x1eb47888a3d1501 0x182435888211772 0x24844bb8523061e) (w 0x25944a08865112a 0x23a457687b48f8b 0x15944918cdd0bc2 0x4747e383b70a8a)))) (q (q (q (w 0xbf430047b58d16 0x3b0428e8dd50882 0x34f420e8647093a 0x1ed445d49238ac6) (w 0x1ed630487b9196a 0x208459d851f19c5 0xc3c49d89230f6a 0x1a2c08e8913127a)) (q (w 0x152415581de8f6b 0x1784262844d118a 0xd4c14686a70126 0x24bc16884ff04a2) (w 0xe941d488ad11ea 0x21d429084a518e6 0x1c143dc87eb1a8e 0x212c5dc87ad0e8a))) (q (q (w 0x77e187888f10c2 0x2952226c565076d 0x19240e8874581d2 0x248c7e3844d0092) (w 0x2084358896f0c0e 0x24747b6830f03be 0x1420efc94b12c2 0x2ee42528c731926)) (q (w 0x14629187b90f5a 0x13fc226c5e10de5 0x249445e88a50de7 0x2ee45ae887500a2) (w 0x28f2028c9a90c12 0x245c42a88730a46 0x1eb454085ad00a2 0x110a028c6091772))))))) (q (q (q (q (q (q (w 0x248c812884b8aca 0x1ac462083091236 0x1444108cab0a46 0x2302028c1df0c12) (w 0x23c416886a70bc2 0x26844958d0909fe 0x351c45484a50752 0x1ac441087ad0e0a)) (q (w 0x3d2c4b4830f0c12 0x2174443895d1232 0x1ed4345811d00a2 0x3a468d405180f2) (w 0x212c02441df84aa 0x248c42ac1df0f6b 0x1e402887c490bb 0x248c4258c5880a3))) (q (q (w 0x14447188dd03be 0x14603c868b023a 0x5400880130f7d 0x1efe112865c80f3) (w 0x2c723e2c5a918e1 0x2692430c14118ca 0x341402448739fae 0x2db462048759f8e)) (q (w 0x221e23985270afa 0x223e294852710cd 0x1afa452c5490b01 0x16da454c56506ae) (w 0xf045e248ad8786 0xcd4112836e917b 0x23161878c249183 0x1ed2478ccb903a9)))) (q (q (q (w 0x34ba47ac1df1a7a 0x244e6d0803701c2 0x1ba48cc523166d 0x9ba065c07f0196) (w 0x1474178841b2016 0x12741268e47076e 0x11044f2492581d2 0x106c6d0492b8c42)) (q (w 0x15c46a0861d125f 0x24ac80389251a7e 0xb6c0b4849d01d2 0x2576345811d049a) (w 0x7dc0fa8f0505fd 0x9344ae816b1fb6 0x35024aec68b023a 0x3a4495851d1a7e))) (q (q (w 0x3684190841b093a 0x20c337803692c3 0xd7c022878b0ca2 0xc145b981cf03a2) (w 0x25744b0827300be 0x474028824d18e2 0x148c51740838d16 0x19464a0896517c2)) (q (w 0x3f6c0b581f51f79 0x25865468f4c92bb 0x129428e87a90a8a 0x3a346d180710836) (w 0x2fa428e49698d06 0x3684134841b00de 0xd7a4f2c0e9049a 0x24dc5b9856f0c3a))))) (q (q (q (q (w 0x2574291896913ca 0x3a43288b07141e 0x1a0c4b286e11282 0x474028824d0106) (w 0x1a2c08e885d0d16 0x1fc04f806e8107 0x1bc5f48d508ca3 0x24924b4c0e9093a)) (q (w 0x25a41358fbd0c3a 0x127412680450ca2 0x25843d4492581d2 0x9347b74961894a) (w 0x2796028868b023a 0x283e1a880ab14dd 0x19ec17881a910e1 0x38ac2ee802b1e26))) (q (q (w 0x107428e84591db6 0x21c6507804901d2 0x17433d81a913fd 0x21c47de826f0be2) (w 0x38ac2ee82db049a 0x1a0c20e851d08b2 0x17c6507804901d2 0x17430082f114dd)) (q (w 0x17c474e8e8d0056 0x9340248edb083a 0x17c65078e2b05b6 0x4742f8834f17c9) (w 0x25844a045f18d16 0x147428f854510e3 0x100430b841b1fba 0x8346d18071090e)))) (q (q (q (w 0x194449289690a06 0x1a9c8028683008a 0x17c407482db0bba 0x144126808313ca) (w 0x24c2200c68b023a 0x6d4206896d167e 0x32c0388960836b 0x25040da820d1d1a)) (q (w 0x11f42a28be70cf6 0xc0428f8a790056 0x12476d8ff9076e 0x1a0c2008e2b06be) (w 0x3a416d85dd0d4e 0x93404189e50be2 0x32e345811d00a2 0x74428e841b0a1d))) (q (q (w 0x401407480cb0ade 0x144041868b023a 0x1472065c9e50d06 0x3a43418937125e) (w 0x3b6428f8870836b 0x4c4636843100e2 0x3a4341824d0ca2 0x3e02200c1b50a8a)) (q (w 0x1a6c0138c1501ae 0x19ec0a985db0d32 0x321401582430cfa 0x3b6c65c830108b2) (w 0x6d4074835f0092 0x32c58384011c56 0x474028824d13ca 0x6d42b780830d16)))))) (q (q (q (q (q (w 0x144345811d13ca 0x1a2c08e80831b72 0xc1a065c9730107 0x4741a9824d00da) (w 0x3e7c0ea44018d16 0x9341a98e650802 0x24b2200c68b023a 0x373432e447d95a2)) (q (w 0x1fac5c08a810b72 0x1ac441088231772 0x1be469586c48be3 0xa8459b88270a8a) (w 0x22ac50288f30d62 0x13fc2f886231236 0xb6c23e85e11512 0xc247ba896f12ce))) (q (q (w 0x14404180cb17be 0x11f6345811d1352 0x9bc0b4805f1a5d 0x934200847d1d3a) (w 0x20c345811d0196 0x24ea200c05105b6 0x26f2200c4010106 0x86c69b85451eea)) (q (w 0x9343e0819100e2 0xb145d884010106 0x32c1a98a6f0126 0x11f6028868b023a) (w 0x17c63d688210d61 0x9ea30bcf75094a 0x209c37c891b140a 0x185c7bb84a10d62)))) (q (q (q (w 0x3fa44c4427b97be 0x151c2a486271772 0xc4c59b87e715de 0x222c46188f30622) (w 0x148c03c891b1156 0x2ee44cd4079955a 0x1ac4038882104e2 0x28dc25246178c2e)) (q (w 0x9bc0ac80711502 0x148c30b830904da 0xb7403c827a8c2f 0x2f7c1268617052a) (w 0x11f44b3895f12de 0x20c345811d00a2 0x146041893b0802 0x32a03cc6c71785))) (q (q (w 0x144345811d1b72 0x2172041c94f00a3 0x14404189491b72 0x2ec2028c68b023a) (w 0x127428d40838596 0x17c457040cb883a 0x2845cb88b10612 0x25dc3048a77067a)) (q (w 0x259429182cb11c6 0xc5441b871084f7 0x15243d783ab062e 0x2b843738c430a8e) (w 0x22c403b829b1386 0x23e430482e10fba 0x219444a8977145e 0x238c4b68eeb109e))))) (q (q (q (q (w 0x148c345811d04f6 0x9ee02889651282 0x1006345811d10ba 0x54454584ff1259) (w 0x2ed41c78395063e 0x1b2c1a186bd0c46 0x23cc4e188aa88fb 0x11f41718b930a46)) (q (w 0x1b2c1a186bd0c46 0xd0c35f854512ce 0x2f5c474447d8d96 0x38c469893d1176) (w 0x38e49c887910ae 0x844071847d12bd 0x158c6c0864f0106 0xd0c35f899f0d7a))) (q (q (w 0x474200827b0d96 0x25da041c0510d16 0x1ebc4e580e39502 0x27840ac8523094a) (w 0x93418d826f00e2 0x259416b868b023a 0x9ee02880831282 0x347c1c781b71cc5)) (q (w 0x9ec3658343142a 0x20c4f0831b05ae 0x20e028868b023a 0x284c2ed80a10a05) (w 0xb2c14686d51436 0x4740288251067a 0x177453041b78d16 0x344c458427b8daa)))) (q (q (q (w 0x58c14c81851466 0x9ec47188c911f2 0x20c0db80510a46 0x2504345811d1352) (w 0x20c345811d1b72 0x9ec810816a836f 0x3f6a200c31b13c2 0x17c182447d903e)) (q (w 0x2784200847d0be3 0x9bc04186d51a3e 0x1a2c08e824d0636 0x20e0db805105ae) (w 0x253a0dbcfdb05fd 0x4140a844018106 0x25220a8c395071e 0x20c200834311ea))) (q (q (w 0x146345811d00a2 0x29ac041caaf051d 0x201c07480af06a2 0x372a200c251059e) (w 0xb446d2461789ce 0x142327c2510152 0xcc2373c6e119d2 0x19a44b247dd83f2)) (q (w 0x215e10881c6903f 0x1452373c6e7103d 0x217624c84d11aa6 0x1b9c40f864f1dd5) (w 0x1802373c94100a2 0x3684190841b1256 0x12468e81d11f7a 0x6d453585611dbe)))))))) (q (q (q (q (q (q (q (w 0x934344900101d2 0x1b9e02884990dce 0x1bc18081090121 0x126432780af069e) (w 0xa5c13f464f81d2 0xa5c14f88b2903f 0x9441a78dc690e3 0x22ac3c988c290f3)) (q (w 0x22ae4af896f125a 0x145a373c6e712e5 0x227a45dc51d1bba 0x234e47e88b70f26) (w 0x1784423c2e5108d 0x1b9e373890e91d3 0x10442078437091d 0x134c1e487f2924b))) (q (q (w 0x11e2495c49909a2 0x6d434449378f4e 0x24f612684991273 0x251e24c89470a39) (w 0x144334c8470cd1 0x1b9c2ee89651282 0x3a4135806e92c3 0x1334012886d041a)) (q (w 0xb6c4238401127a 0x25cc4b0824d1456 0x1b9c2ee80510932 0x139c515866884d7) (w 0x144373826b0bba 0x2502135c9651282 0xc3c49882ab13ea 0x9ac49088c911c6)))) (q (q (q (w 0x133649786008803 0x38ac0e886071f7a 0x259449880490a82 0x24f42ae85611282) (w 0x100602884010dce 0x1a0433b82110485 0x100620089728423 0x1264572864f1b39)) (q (w 0x9ac162825100a2 0x139c37385db0d4e 0x23e2327c0510802 0x25b446488e314ae) (w 0x135403783b900e2 0x126412a80e90146 0x1a9c327826b05ce 0x100427386e70bb6))) (q (q (w 0x1a4c182426b80a2 0x12403782690cd3 0x3a40da8561099e 0x133e24c824d0d12) (w 0xb745f983c912e6 0x1a9c327826b1b36 0x10042ed805109ce 0x1774423426b8dce)) (q (w 0x9ae135890e8803 0x148c44f81411145 0xb440418c268ac3 0x1d4413540838152) (w 0x139c5fd426b80a2 0x1a4e0c981c68c9f 0x174800833f1aa1 0x134426983c90932))))) (q (q (q (q (w 0x25ca373c4e70932 0x222c388426b84d6 0x542423c84910be 0x243a0a8c239068a) (w 0xd4c1db423984d6 0x1fac3ff8c2284d7 0x10cc4a383b90b6e 0x85c4b38d790a86)) (q (w 0x77c5f88bdf0c46 0x212c5b3804906aa 0x14411c855f01fe 0x1264491901c868b) (w 0x8e42af80ff068a 0xd0c35f434580a2 0x10143f086a090db 0x8e42af83450d8e))) (q (q (w 0xd541db434580a2 0xf2442580490fc3 0x3fc1a284e70eae 0x14602882390abe) (w 0x3b7a11cc351076d 0x3a41db851d083a 0x1d5e3048ad0868b 0x1bbc28f893112ee)) (q (w 0x940e448a39282 0x24be4dc88b09247 0x25dc56d8db31729 0x25044b6894f1262) (w 0x1a82451c8a30a8a 0x24f627e8ce70bce 0x31ea4a3c2e11e59 0x1a5a451c0511146)))) (q (q (q (w 0x47c0a78517020a 0x24bc471411f8b42 0xc244a0894f11f2 0x1a042c8878a8d2f) (w 0x1e2a497c0510da6 0x1a84497823d1e02 0x14445186d30bba 0x1a5c2f9492f876e)) (q (w 0x36a449786191e02 0x39c36985dd11b6 0x14445183b70666 0x7b43ee83048d2f) (w 0x177436986a0925f 0x12242c88b4492c3 0x19fc0f98f0092d3 0x25844b485a10cee))) (q (q (w 0xedc09186970ca6 0x144369804501ce 0x2bfa0f9c8a30bba 0x3c0411e880103ee) (w 0xd7c0248483023e 0x236c0128da903e6 0x14445186d30bba 0x14445186d31786)) (q (w 0x70c0708fa4823f 0x85c6c0830705fe 0xc0a0f9c043008e 0x85c0f9859105ea) (w 0x17743698d9f0d02 0xac4f141f3846e 0x7ce0f986ef1e02 0x367c17ac63512e5)))))) (q (q (q (q (q (w 0x25ca2c8c0510da6 0x7cc070859107be 0x177446d80250d42 0x228c08f80510da6) (w 0x238c1d489de83e7 0x2504498892111f2 0x187c07085f30612 0x5640fb8f01006e)) (q (w 0x1e346cf843b0386 0x946d481f31a3a 0x14436985dd11b6 0x228c08f82370086) (w 0x71c3c683b683e7 0x10c11b81f305b6 0x236c0128da9023e 0x14445186d30bba))) (q (q (w 0x70c0fb816e823f 0x162433f86811b02 0x15442ee86d30d42 0x12401282370aaa) (w 0x236c08f85510aaa 0x228c02886d30bba 0x162410d867e83e7 0x7cc16d86a9038e)) (q (w 0x15442aa8049046e 0x177446d8025023e 0x47e45180510da6 0x90c0f381f105fd) (w 0x1b4c27e86a083e7 0x25ca2c4c8a300a2 0x1242418e710c66 0x14408f86d30472)))) (q (q (q (w 0xb9c35145919146 0x14436985890b22 0x187a2c4c11f1146 0x379c0f68f010be6) (w 0x39c42448da1060a 0x3f8402d4591849a 0x164432983b50f16 0xedc1af804501ce)) (q (w 0x14436985890b2a 0x1221dac11f1146 0xf7a2c4c5510aaa 0xf547d045919a96) (w 0xc3c43889f48be7 0x248447c88e31192 0xeda31ac9411262 0x17ca340c0510b12))) (q (q (w 0x53c1828ce10a22 0x33140cb87dd0be7 0x1b4c58b82510b22 0x17ca0cbc4830472) (w 0x90c0f8803103ce 0x12424181970cfa 0x1b4c1288b170472 0x16241da863500a2)) (q (w 0x65e02888a3023e 0x146428f81851281 0x2c5c11c804908c2 0xed40cb86670da6) (w 0x144451811f0b12 0x2441778d50830b 0x168c29a8f0109fa 0x114091865319c2))))) (q (q (q (q (w 0x199c331818506be 0xed43698681032e 0x24602888a30b12 0x368433e90210485) (w 0x3daa0c2cfeb0b22 0x19f41918f0113ce 0x7cc5b98cb9060e 0x2be20cbc0e7049a)) (q (w 0x65c0918ce10a66 0xeda0cbc6d3008a 0x6140cb824386be 0x73c57c41858da6) (w 0x39c37783051e02 0x120c0248da1049a 0x16241da81850912 0x228c08f8091160e))) (q (q (w 0x16c670418580a2 0xedc32981231fd6 0x6141218667008a 0x16241da8091160e) (w 0x16e08f88a300a2 0x26b2048c34f0c69 0x7443a283df01c2 0x16c451818592e6)) (q (w 0xbd402d811f0122 0x2dca048c05b1146 0x36847de411f81d2 0x65a121c43b032f) (w 0x85412189731fd6 0x24402d8185041e 0xbd402888a30da6 0xda02dc8a300b6)))) (q (q (q (w 0x16841ea814b08d2 0x1b4c77282871e02 0x61434040918906 0x228c34082f51146) (w 0xdf478085a08297 0x120c2a8867f047e 0x25cc31985910122 0xcfc02485890906)) (q (w 0x144369814b0682 0x14463d805b1146 0x24612a8ac680b7 0xeda0a5c5550471) (w 0x52e0a580490aa2 0x25cc12881d1158d 0x11320a5c0510296 0x16c775805109f2))) (q (q (w 0x16646d641858296 0x8446d82e5170e 0x45a0cbc4f90bc2 0x2e0454a8cc90892) (w 0x14b43ac875b1396 0x1ec43f88b2d0756 0x2144304830f094e 0x25dc49088e31162)) (q (w 0x6544a7884f112a 0x15cc1ec894111f2 0x52c0c2805100b6 0xd1208bc14b1dd6) (w 0x1242a88973093a 0x14408b834f06a2 0xd7c02381968297 0x13e401082e51066))))))) (q (q (q (q (q (q (w 0x22c418789b8830b 0x253c49088f911c6 0x52c08b83331282 0x65c0c28eea832f) (w 0x14402d81170296 0x3c042aa8e46822f 0x52e7588f0506be 0x14402d84f91511)) (q (w 0x2c1c08b4185822e 0x14cc80c4185830a 0x47c6d08973032f 0x52a08fc11700a2) (w 0x1334334414b893a 0x15540248d1d042a 0x52c07481b50aa2 0x4084310414b849a))) (q (q (w 0x1440a581971b42 0x65e0f68fbc8297 0x61408f814b12e5 0x1b4c5494117822e) (w 0x14402d84f9022e 0x2c0c64d8eea822f 0x14402d84f90dae 0x82c17f411f822e)) (q (w 0x9bc7ed85f08297 0x278418d82d7030b 0x2c0c08f81b5849a 0x45c36b805b09f2) (w 0x154453f411f80a2 0x47c68985db0916 0x31ec028805b022e 0x354c2e1405b80a2)))) (q (q (q (w 0x153c07f84991bc6 0x2b5208bc05100b6 0x9fc1848761153a 0x354417683330cd2) (w 0x400412a80e90146 0x12641a2805d11f2 0x45c1e4901d0126 0x134c6f1894111c6)) (q (w 0x153c07f849909ca 0x24e208bc05100b6 0x126408b8973049a 0x14402d854f01fe) (w 0x2b14373892a822f 0x153c27280ff022e 0x102202dc05100b6 0xb3c43c411788ba))) (q (q (w 0x214444e411f8092 0x146429985fc8473 0x3f1c323846108b6 0x33dc1ab8cd5127a) (w 0x154c07f86c90d76 0x3fc6dc805100b6 0x90e028805b0aa6 0xa1c0a780cd0815)) (q (w 0x166c2d1861b0a6a 0x176c7e3847f0c8e 0x90c27c86a10d4a 0x1b2435d89eb19aa) (w 0x154c07f8cf706ae 0x1712028c05b00a2 0x171202dc46108ba 0x22c2066c5c91b02))))) (q (q (q (q (w 0x24c447188c91472 0x190c4b940ff9282 0x2abc4f585c68487 0x6e457c42ed819a) (w 0x3ef20dcc6ef01d2 0x37542a181d5021a 0x23bc6c388d885df 0xcc40642f5922e)) (q (w 0xcfe7098a5c8647 0xd160e786190bfd 0x238c47c87551161 0x39cc19f43b5929e) (w 0x85c2e3433f80a2 0x23c4183443b8426 0xc8c4078fc288b7 0x120e015867a88d3))) (q (q (w 0x3f12244c6d51435 0x1442a986c91566 0x123a245c33f19ee 0xd5470144a78872) (w 0x107420c82ee899b 0x3a437780490a3a 0x14419f84cd093a 0x2a6a27ec48b05df)) (q (w 0x1bc03889491eea 0x3a412a849d0166 0x14ce16e87808a33 0xf4429985191275) (w 0x84c23485cb0772 0x19341aa81df0122 0x95407480490cd2 0x157c2a2848b00a2)))) (q (q (q (w 0x146619f84fd0ac6 0x9c403f88ab1235 0x77c71b869b08d2 0x1244ae866906aa) (w 0x175c2ea825501d2 0x13f42a285630a32 0x13f619f80510916 0xd0c66a8e371de1)) (q (w 0x146619f80510d96 0x397c0ef82c508d1 0xbbc18085630092 0x13f4128835301d2) (w 0xcfc02885190916 0x1b1c5ec88e685df 0xcfc425833f05de 0xb3c6da8bd085df))) (q (q (w 0xf44066448b8316 0x146632181d289fb 0x362a2a8c6451b1d 0x2c122aac6cb0aca) (w 0x5e41528099007e 0xb2c148403f8782 0x36c402442918692 0x16262aa86cb1f82)) (q (w 0x23743f48a9716b9 0x230c4b388f3169a 0x4145fa459197be 0x251c11a86bf072a) (w 0x41617086cb0696 0x1241cac56314d1 0x186c14345999b76 0x41431185908b43)))))) (q (q (q (q (q (w 0x22ec1a585530d7a 0x205c2c4803d0092 0x1a24035859918e2 0x41624a86cb0aaa) (w 0x333c35d8537065d 0x1ac2cc81050ac6 0x125434485550d96 0x1246dd85a8820b)) (q (w 0x41608285550d96 0x158c66a83770d75 0x2aca082c6cb020a 0x362402483778ac6) (w 0x4163658555020a 0x155624a8f571a15 0x24222c4c4f31b95 0x87410b85918122))) (q (q (w 0x1af41aa89088b33 0x35dc14345998b32 0x1af42b2835c8b47 0x2a3c73c45c993d2) (w 0x21d448445f184fe 0x101461845998b32 0x17ce16d9014880b 0x1df2310c4f719cd)) (q (w 0x118428e890905f6 0x16642b186bf0d76 0x310446642fb892a 0x23f401f889e8b33) (w 0x241c48088e5116e 0x35dc25984f70c67 0x83c41786191c4e 0x41424a85c9042a)))) (q (q (q (w 0x18c435e84051f82 0xbec56785531c7a 0x36e417d8acf119e 0x50404c85f0880b) (w 0x1774338883e8b93 0x2b3c2b28553080a 0xbec7e08e3d0c62 0x1a140fb89c0880b)) (q (w 0x142c3ec84af0c02 0x35dc30046359c4e 0x18d451086539916 0x159435c835d042a) (w 0x12bc67d4635820a 0x375c0bb8b690252 0x1aec3248cbf06ba 0x12542f386a10c6a))) (q (q (w 0x198e20282fb020a 0x102c01581f7140d 0x123c300868507ae 0x389c29b850b0fb2) (w 0x1ae41ae82151e56 0x13cc35081010aca 0x101408289f10cc6 0x122333c49505f6)) (q (w 0x34f42b286718c92 0x1aea33ec6bf0d7a 0xcb6618855f065a 0x198c6cd8c0f0045) (w 0xcb417d867d0cce 0x198c2028dda8cc7 0x154c08086a08cc7 0x3f1a331c66309de))))) (q (q (q (q (w 0x191c7e346678ac6 0x19f433386ba8cfb 0xbec33188f50ccf 0x19f61ad8ef08cc7) (w 0xd6c33e8ef70d75 0x2d5435f467d9b82 0xbec3318dc10cfa 0x19f633886bc8cc7)) (q (w 0x4042b185650c6a 0x2f8416d8b1f0d4a 0x233231ac66305f6 0x1a06410870500ae) (w 0x1c434bc8fb0b32 0x35dc25984b90a3e 0x1ef414a86010c0e 0x3c5a354c4950d4a))) (q (q (w 0x125428687d9095e 0x16bc7bc81568dcf 0xd41d984bb00e2 0x1a7c0e1815902de) (w 0xcb43318495052a 0x1a7e0128635020a 0x1d74466823904c5 0x12ec03885af0fca)) (q (w 0x5640b781f7050e 0x125434f86a3037e 0x374c01286350cc6 0x154c20286a90dce) (w 0x2abc10a820f0c6a 0xd741968be913e2 0xbec35c81050aca 0x198c2c4810511f6)))) (q (q (q (w 0x159433e86630c42 0x23320dfc2fb0ac6 0x2eb448242399592 0x1de45c0890b11fa) (w 0x2b8c46642398472 0x1662196c8210e0a 0xcb433ec90b0c12 0x8e411081fb02b2)) (q (w 0x17e428f88fb0652 0x147428b8fc90bda 0xd7427782950252 0xccc32486a10d46) (w 0x6fc35f86bb0202 0xbec08284950c6a 0x6fe3318589080a 0x2fdc11ccb890b01))) (q (q (w 0x10160a083c108ea 0xbec47a866705f5 0x1a8c4dd81008c6b 0x18d40df8dc1059e) (w 0x2a220dfc2fb0cc6 0x101444f42fb89e6 0x240448388e511fa 0x5e45ad44059956)) (q (w 0x2642798a89116e 0x16b46be89a28c6b 0x1be40398af302be 0x1a041968bb90f72) (w 0x2c92196c821104e 0x147c25b8b2f00e2 0xc3c443832d0b32 0xa840a08635119a))))))))) (q (q (q (q (q (q (q (q (w 0x240448388e5113e 0x13cc41c885310de 0x242c6e98cab080a 0x1b2408288fb092a) (w 0x6fc2af85450d8e 0x307c28f8b74865b 0x260c14386a6880b 0xb7425484f705ba)) (q (w 0x13dc24a8dab011a 0x18d604084b88953 0x242c47e83c10809 0x12543de8901120e) (w 0x101648484f70a8a 0x32ac202844d1bb5 0x87a202c4a909ee 0xcb2331c1cd0462))) (q (q (w 0x1b1c364855f080a 0x2abc6db432d837e 0x91a202c9f106ba 0xb6c20280430326) (w 0x172446646678202 0x172648088e5113e 0x10161998405052a 0x2334187881d113d)) (q (w 0x166434fc8270df2 0x101409485170a3e 0x40424a83330cce 0x360442b44059ba6) (w 0x1b428e46678092 0x4043338d3d08c2 0x265447e46678d8a 0x1b143118901120e)))) (q (q (q (w 0x4146e98633080a 0x1b1c4858025065a 0x6fc3648905037e 0x34f2202c10511f6) (w 0x14dc247863393e2 0x2424415842f0a2a 0x1b2408284950046 0xcb408081bf0d8e)) (q (w 0x389c43446a989e6 0x17f23a2c4951f92 0x3022fec745006a 0x2640a085ad1ef2) (w 0xe7448088e5113e 0x123c4928409002e 0x1b142fe8d3d07ae 0x1d1401a85c90666))) (q (q (w 0xa546e986a905f6 0x40420284f30d4e 0x6fc36486c7065a 0x23ec0df86c91956) (w 0x1d8c5774405820a 0x241c47288b704fe 0xccc485883910a6 0x93c34485f50d8a)) (q (w 0x1726353829505ce 0x1c425c839d0de9 0x19f441086811772 0x27b404985c905f6) (w 0x32ac26f86a7052a 0x24ac28b851f11f6 0x27b459e80651476 0x41424a840509be))))) (q (q (q (q (w 0x4040df86c70d92 0x12a46ed4405865a 0x1a9c17281bf0d8e 0x1014196810109ee) (w 0x10162a286ee865b 0x160c5878549111d 0x1f443fe8c4f0b02 0x168c25945c988ea)) (q (w 0xe5607483948bfb 0x2c82340ca0d1881 0x12da354cb0502c6 0x40e0a98103020e) (w 0x41e038851f096d 0xe5237ac4952039 0x212c0248395892a 0x1bd43bec1df0ec3))) (q (q (w 0xa5c506432d865a 0x2cf23c6c30f1882 0x159433247b18abe 0x407448446658ac6) (w 0x125464447dd892a 0x20361a988f49003 0x34040c386631c4d 0x1adc35987bd0092)) (q (w 0x179c08085630aca 0x1b1c27b82d10d4e 0x198e0df832d101a 0x20ae2f386650201) (w 0x3bbc333825318f1 0xd424883d51e16 0x198c01286c91002 0x6fc3638495101a)))) (q (q (q (w 0x122333cceb065a 0x28ec05585f513ba 0x3c2c1298c711b4a 0x200401a849107aa) (w 0x1f743648ceb0cce 0x6fc363832d092a 0x24145a588fc8157 0x181c6e888250de2)) (q (w 0x147c713890b1e32 0x3694145805d1a16 0x199e194816d04a6 0x146c03282531b49) (w 0x2c1c3338c8b095a 0x2ac2a286b70cca 0x1b24082882b0d4e 0xcb40df880d0d8e))) (q (q (w 0x922055c7dd092a 0x17ec36281fb06b2 0x31c428e85f50bde 0xca436384b900be) (w 0x12540df832d101a 0x1a7465f8745020a 0xb1424a82cf02da 0x22da2fdc1bf065a)) (q (w 0x22ca332cc410f3e 0x236444d88d10f26 0xfdc30388fb0cca 0xecc25c804900ba) (w 0x14dc3ec890b0d0a 0x1ef4680851f1c4e 0x15142b185650d66 0xb140b683290bf6)))))) (q (q (q (q (q (w 0x198c05582cf0d3a 0x203436386c9020a 0x125419687dd037e 0x34dc69a8bb08157) (w 0x16a45dd43f78202 0x17ee19684951212 0x12e4129805d0519 0x20845dc8b528cc7)) (q (w 0x23ec14386071882 0x17bc680851f119a 0x1adc331828718e2 0x13cc08286a707ee) (w 0x38fc2fd8b07101a 0x6fc19680ab092a 0x198e1eb892487ef 0x2414332c141113d))) (q (q (w 0x3ce441386f906da 0xccc46688fb061e 0x198c4c98d3d0a3e 0xa54168869b1c86) (w 0x17ec4068b0707ee 0x125405584f31c7e 0x6fc36386c9020a 0x2b943d880ab865a)) (q (w 0x125419680ab0abe 0x21dc2de86c48157 0x12541a98bbb04a2 0xa1c25989090156) (w 0x13dc64786a70c36 0x116a0dfc0ab092a 0x9441468e5f00ca 0x1704147432d86a6)))) (q (q (q (w 0x12e41298c7100ba 0xa3e05584950d4e 0xfde1bb85e30d75 0x91a22dc0ab0d32) (w 0x75c76142478316 0x1f2c19488010b7b 0x1b1c30d82470492 0x41471d845b0d46)) (q (w 0xd6471b445b8156 0x1a642f1c0490b83 0x2b0a2fdc5650ac6 0x1acc024818d1892) (w 0x15942fd86a30d6e 0x94147845b0ac6 0x6fe05581bf065a 0x323c147c5a10d4d))) (q (q (w 0x33435b8c1a865b 0x1942fd83d10d46 0x3a4c28a8c6b1d82 0x6fc645832d095a) (w 0xeda0dfc4950156 0xcb624a84b310ee 0x1a741bb88a90bc5 0x2ac1a98251065a)) (q (w 0x92430d8830865b 0xcbc02389e903ae 0x75e08284951176 0x159402483591e29) (w 0x94c02e81d70ac6 0x12cc25c853700be 0x75e24a80ab02da 0x170456b83f70155))))) (q (q (q (q (w 0xcb40eb869d06ee 0x75e16282cf0156 0xcb61d985371db1 0x1a742e043f79916) (w 0xecc29b8d010092 0x322c65f85630aca 0x6fc055849503ae 0x6fc2d38c70837f)) (q (w 0x40c6d641bf8156 0x296c62088dc8207 0x188c48d8c230ffa 0x147c08188330d8a) (w 0x345c2598bdf004e 0x125427b84a9191e 0x40e6a480ab020a 0x75e46e830f0d01))) (q (q (w 0x2f7c0df891b1132 0x1c4259851f020a 0x345c3e584950972 0x116e08180ab191e) (w 0x2cc37784af00dd 0x125412a80e90886 0x17061bb81b88887 0x206401381251b59)) (q (w 0x125427b81031a2e 0x40e6a480ab020a 0x40c22d81bf0885 0x178e31b89e888b7) (w 0x624265c4cb0b95 0x345c35186b30092 0x32e419845fb8bae 0x1bc3348355010a)))) (q (q (q (w 0x125412a80e90092 0x2fa42b28563020a 0x15942fd87cb037e 0x40c22d80ab0ac6) (w 0x116e3638c188207 0x24220d2c64b0349 0x12b476c41038206 0x2ac22d828f1916)) (q (w 0x234c65546678206 0x17ec2a2890b11f6 0x199c28a856308b6 0xa3c27b84ad18d6) (w 0x352408284951916 0x40e08180ab08b6 0x25fc19081e90609 0x396c0a141e9849a))) (q (q (w 0x158c055869d051f 0x21c17345fb8aca 0x1a8435b8f988ccf 0x2ac08286670bae) (w 0x20424a84b30972 0x40c0df85fb0972 0x1a742e045fb892a 0x170605584950206)) (q (w 0x246a340c13f06d9 0x6fc33382db03ae 0x4145ef8103052a 0x12cc25c80710a3e) (w 0x20424a85fb0b82 0x12542fd85c10972 0x18dc454814283af 0x2ac0eb86c71f82))))))) (q (q (q (q (q (q (w 0xd7410c84ca83af 0x132e35d86bd0aca 0x2f1a0ebc1d71211 0x1b1c2e786370996) (w 0x17ee29b83b28b83 0x132a1fbc3f703ad 0x340434e80490c9a 0x4142b185650bf6)) (q (w 0xfdc64581bf0156 0x32fc08181d70b42 0xfdc2e081d7092a 0x40e0df80ab020a) (w 0x75e2b1856509f9 0x2ac1fbc4951d4d 0x169c3ec89d08997 0x2ac24a89b50c82))) (q (q (w 0x86468844fd8206 0x6941e88d6b0b8a 0x168632085a71d1e 0xf447c38d770bfd) (w 0x158c2b284fd0092 0x169c32084cb0b42 0x2ac08281bf0206 0x1fcc03389b48207)) (q (w 0x157c4f68e41079e 0x40e05584950206 0x3a443b8e930965 0x175435086b704aa) (w 0x1254055810309e6 0x12540dc41bf8996 0x103c258806e89fb 0x11340d780e90166)))) (q (q (q (w 0x34dc0c786850dde 0x192c1e58e29107a 0x6fc26684fd008a 0x17543cd84950996) (w 0x6be08184f30156 0x1a7c33e41bf9212 0x48c06888fb1956 0x1f647478333155e)) (q (w 0x12e425b83f10a3e 0xf2c030881700ce 0x19044da85c50b8e 0x4140d781bf0b4e) (w 0x1a8436484951c7a 0x40c27980ab0baa 0x19c2af858480cf 0x24b2033c0ab0206))) (q (q (w 0x2ae4b8895f1556 0x15942a986e3051d 0x3e62068c0670ac6 0x16425941038686) (w 0x41624a8d0b00b3 0x34408180670aa6 0x1234241830281a3 0x14dc28681cb0466)) (q (w 0xc3c50041039c4e 0x6fe246867a835f 0x12435b81030209 0x154c06886370286) (w 0x34603385630aca 0x1c8c081c64b0371 0x12540a1c067020b 0x12540688142851f))))) (q (q (q (q (w 0x192c80180488287 0x133469b835304a2 0x34480481428607 0x19ec0fc81968287) (w 0x11742e5818f047a 0x65e074851d08aa 0x1bbc02484951c4e 0x50c31b86c506ae)) (q (w 0x34606884cd0606 0x32fc0688c370659 0x1b8a068c49501a2 0x14dc28681cb1f36) (w 0x1642aa41439c4e 0xd5471b814301d2 0x26ec0338553092a 0x41202cc0d10b46))) (q (q (w 0x40240338059092a 0x141c191405980b2 0x3b6414386690842 0x1b3c335825501d2) (w 0x26ec03384951782 0x158c2a980d100b2 0x50e1aa8f98820b 0x158c2b281050092)) (q (w 0x25d404381e8820b 0x389c29b85c30a22 0xc0c69d83430dde 0x34402c85d3020a) (w 0x1661fb8067092a 0x34635e81b10dc5 0x233202cc0591211 0x41647d88b719de)))) (q (q (q (w 0x1b8a0d8c6cf1b11 0x380c196c6bb0696 0xca42de43f18c9a 0xe340d581fa87ef) (w 0x17ac06641ab8476 0x169c4dd806707a2 0x120e2b1856500b2 0x84c66d866b0bfd)) (q (w 0x169c1e88d6b155e 0x120c0eb84cb8c82 0x169c2b185651376 0x101c37141d780b2) (w 0x19c713878907e2 0x190435d8e8f0b4e 0x63a241c177080f 0x2abc10c85d306b6))) (q (q (w 0xbc1e88d6b0b8a 0x75c7478cbf0906 0x16432085a7092a 0xf445578d6a83af) (w 0x29044c98e8f0252 0x1640eb85310aa6 0x1945204059892a 0x1c8a0ebc55f1e0e)) (q (w 0x40c2af84fd80ce 0x1640eb855f092a 0x39445d41039212 0x7a42e9897483af) (w 0x145c7e48537032e 0xf3c26c806500ba 0x133418189d30092 0x1b3c033855f092a)))))) (q (q (q (q (q (w 0x40c02c86371aca 0x274c02441039212 0x169c2af84cd064a 0x136c4d341978c82) (w 0x32fc24185311482 0x40c02c855f092a 0x1ab46ec8a4283d3 0x2434082c105119a)) (q (w 0x174c17488f71dea 0x19ec40b835b0246 0x17fc75881e70092 0x389c29b83df091a) (w 0x19c65f81770a72 0x157c74781970c82 0x169c24a802f0d9a 0x40c55a81e90d9e))) (q (q (w 0x125480e805980b2 0x65e36786be8207 0x18f40f4c0e70091 0x94469b8cb90c7e) (w 0x79c0f88fbc8607 0xcbc28e84550cf6 0x65a192c0e90372 0x5a40e441978686)) (q (w 0xd4c181432f847a 0x40e08189088607 0x12222ac2c30519 0x77c486448383be) (w 0x18040f3867a89b7 0x15142418f1e8aab 0x158c02c855f0aca 0xe4c48645858206)))) (q (q (q (w 0x161603381030b0a 0x39622d0c42b07c1 0x19c2c281030c92 0x16f41a586c48b7b) (w 0x16f62c281030c92 0x1ed227ec58509f9 0x16f408184fd0c8e 0x1b8c2c286ba89fb)) (q (w 0x40c77b85c180ce 0x293c48045c38b7a 0x188c346881113b2 0x16427e85c1120e) (w 0x291a2f5c4fd11fa 0x17ac35f812d07a6 0x1b8c2e086470b86 0x1614081805900ce))) (q (q (w 0xf542488f0a8b83 0x16424a89930a6e 0xd3436245c38206 0x17042c285bd0092) (w 0x13f448345c38b86 0x293c4a245eb80b2 0x2e0423a8baa8bf7 0x252a333c68d1022)) (q (w 0x27642fd8667149e 0x23f4311868d1022 0x170e27e85c30bd6 0xdec0c981c71bb5) (w 0x17a45f886bb06fe 0x170408085bd00ce 0x161456284e1004a 0x13862e1805909fa))))) (q (q (q (q (w 0x242c23a8dd30cb5 0x2e0447e8623120a 0x13842e0c68d1022 0x32945c844e189fa) (w 0x1f2a2f5c0990552 0x12bc035837b0d6a 0x29ac69e86e30a6e 0x241a035cdbf1326)) (q (w 0x1ac02445fb80b2 0x16424a8ac500ce 0x1b8a035c1030b0a 0x199e5f886bb069a) (w 0x13f42e1806b0b82 0x161403385bd09c2 0x13863be810280d7 0x18c41ca8fc70d89))) (q (q (w 0x16f6081858509fb 0x316c30c823d0cf5 0x170624a851d1f92 0x170e03585bd0bf5) (w 0x14e429b83df037d 0x12541078cbf02ee 0x17ee65f8176837f 0x6fc3624619892a)) (q (w 0x12408186310b0a 0x1ac02c80670052 0x16642d583e08cfb 0x240447d83c1176e) (w 0x1b3c23588fd119a 0x147c1ea8fc11e16 0x296c1f1867d1326 0x170c346880b1022)))) (q (q (q (w 0x1ac2de8059092a 0x25f408245998206 0xd34094835b0b82 0x16f42cc80450b0a) (w 0x18c402c80670052 0x1614362810300d6 0x416081806b0c62 0x18c45f881bf0091)) (q (w 0x15520dfc1030b0a 0x389c67983df08ae 0x12544c9841d0a72 0x4b450e44578c62) (w 0x2fc422b83d3037e 0xa40818631020a 0x416035805900ce 0x2fb40438d711c21))) (q (q (w 0x6fe023841d0c02 0x14e471383df0cfa 0x40c31885850c32 0x115e082806b0b7a) (w 0x19ec0f881ef1dad 0x389c29b83df091a 0x12540228d970a72 0x18c4014810508ae)) (q (w 0x40c02c806700d6 0x14c42fd40598b0a 0x1662c28059092a 0x2432035ca8d1981) (w 0x166033805909c2 0x3a42081c5d90381 0x2f2408188dd116a 0x84c10583090706)))))))) (q (q (q (q (q (q (w 0x95407480910cd2 0x125401a83af02de 0x19c35e8fc30dc6 0x40e1aa856300b2) (w 0x4161aa86e30d79 0x2882081c1030de9 0x244a22bc059075e 0x115c6d082ff0396)) (q (w 0x26ec1aa8103049a 0x1794011840c8207 0x40e081890888af 0x10ae21584250af9) (w 0x159402481431211 0x40e08181438ac6 0x40c10b86b90b21 0x85e12688768207))) (q (q (w 0x15942b181030091 0x357a081c06712e2 0xa3a246c1410542 0x110a081c6f50206) (w 0xa3e02c84dd09ea 0x22ea081c1031211 0x93c137444388ba 0x1aec725837b09c3)) (q (w 0x3cc47908a0306ba 0x3ec408145858a2a 0x2c644b8459180b2 0xbcc79481fb02b2) (w 0x2f7c30d8d3705fa 0x841248f3107ee 0x3ec0a780371f9a 0x166c2ce84110da2)))) (q (q (q (w 0x114023847f08ba 0xebc7908829050e 0x290428a861b0b22 0x40c298855309da) (w 0x3ee02c8067092a 0x40e54a897d02ad 0x24340a7c68d1026 0x158c24180fa82af)) (q (w 0x1844da42498aca 0xa1e07d84951a16 0x226c46a8b2f1195 0x37ec44d43f79d22) (w 0x6ac18483f71e8e 0x8c40a7834b043e 0x6ae1ac8e7c829f 0x1a344048a8d029d))) (q (q (w 0x7342f781ab121a 0x1745fa80370d12 0x151422b808500c2 0x16425984f500ce) (w 0x2f9c217841b00e2 0x92424a8d0b127e 0x3ec324855f050e 0x2234371414f9376)) (q (w 0x53a0d5c1871b82 0x13d431a414f9442 0x8c602c8495043f 0x2382143c6490dcd) (w 0x1a5c1fbc6e512fa 0x1c420480d10696 0x6ac5f4806f050e 0x1a142d383d708ae))))) (q (q (q (q (w 0x3d043ec86070056 0x35bc4dd8649039a 0x157c07d8059092a 0x389c28f82490aca) (w 0x14dc247850b0a1a 0x8c40338563029e 0x3d040158c4c81a3 0x12407d850b1c4e)) (q (w 0x158c2b2814f01a2 0x1b120a7c17701a3 0x19c0d5c649065a 0x16dc483423181f6) (w 0x926346881113b2 0xcb63118287921a 0x227c472858f15e1 0x1a34404899d1202))) (q (q (w 0x17ac18b8c5e8813 0x2334480889f11ca 0x242c79c80531072 0x26745468907120a) (w 0x20444048a5b1702 0x243423fc68d1016 0x227c3aa88e48907 0x20244ce88cd1202)) (q (w 0x1b14199890d0d1a 0x163e07d876100ce 0x16410f82310bd2 0x164603380d1092a) (w 0x14742fa8c710905 0x12400a811101ca 0x147c3118647050e 0x8c43b08e2703b2)))) (q (q (q (w 0x101c24a8059043e 0x19c07d80d1029e 0xec4269421f8b22 0x125410f8dff09ba) (w 0x87e068823100b2 0x12540ef83951aa1 0xa1e0158e208463 0x3cec1cac68d1219)) (q (w 0xec60b48ed70612 0x115e24783d708ad 0xec422b8647037d 0x12e426e8231050e) (w 0x87c7e9824f010e 0x147c7138537080e 0x19c24a80d1029e 0x16c2068c0fb00b2))) (q (q (w 0x30144058a971d9e 0x36e06d8fc8829f 0x87e1f683ff0b89 0x241444f8afb11f5) (w 0x18410f84b68463 0x12542d389b50fb2 0x1594024864900b2 0x19c79e40618ac6)) (q (w 0x158c2b2804903be 0x87e068839d01f6 0x2abc1768c770b99 0x169c32089931d72) (w 0x3ec24a84071d1e 0x3ea1f6c059075e 0xffe033821f0356 0x124069841d1475)))))) (q (q (w 0x1b8c1a6837b0702 0x13d404086c50d76 0x3ec02c8067092a 0xdee1ff821f0b1e) (w 0x84204801308fd 0x147c2568663029e 0x39406d851703b2 0x188c32380490222)) (w 0x4041d7849506f6 0x16407d877d121a 0x34410f83ed073a 0x9c3ff00ce)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,153941828894725),(2,1787965338231554052),(4,479136183784248837468421668702466146140181),(6,2256099855298882340245098690839372538149239665133755695110),(9,631421963849848568951348838580),(13,145138219417609),(14,1144050660432199899),(15,145140367032329),(17,11275534473),(18,13423018121),(19,13423149193),(20,1117025214377279707),(21,15906611389),(22,96721112662291393035018265),(23,77077913389546309835964623),(27,13691617436),(29,14942214005766452543494),(30,1148554808472903833),(31,3800421132487614603289),(32,10920747242002669969446),(36,13825851550),(37,1787957641247653909),(38,23891124265),(40,136904634491092),(41,202317723713553),(42,8120729636),(43,1387144423116546068),(44,140202431127752),(45,1044962122311262411),(48,77077692010601377544446149),(51,140204444442837),(53,15237474523479364001817),(54,15705358491),(60,1148554810351853737),(61,1243022086335823893),(62,1243039678521868309),(65,75263565298804501731590297),(72,120409275457706),(75,986405429872664729),(78,193134968324319696343904944134),(85,74962034901249780179779676),(92,8121098308),(93,15089787958356128956422),(101,1058466873409659034),(102,8560329705973794521246),(104,9408920464662441140420),(109,8191340774157115031711),(113,195730117361700),(119,193137990638882247014325854214),(121,96717496956335008839499805),(124,186922681475101),(125,1148549862080078037),(126,112161730027669),(127,9371900862528698515608),(128,1049465171914481850),(129,71284395063613703775134427167415279636),(130,631424382291869182457472835759),(131,972894631594008597),(135,1661872247864344584),(139,70125667467950870230540484),(142,69521499755592179791642744),(143,9187406393047214530718),(146,1008928924963709084),(147,842270998262964375),(153,75264118629071318339141782),(155,871594416043363449824990142472),(157,11806208971939439157273),(161,9408893442515055370453),(162,10625756950164884652056),(165,7010609527555859292335),(168,5192893613340730352217631873024152),(169,1008911880453079196),(170,1008911880453079192),(171,5030592243527829852378636771065876),(179,10773132750418941878306),(185,255039224581425708654999502852),(187,999920078253891780),(189,3991987215282222468387090580906244691059589124),(192,10846928735012546469922),(193,10847144907794660253730),(194,56826413432932987768733861),(203,1148550411030372539),(204,693263348474096233524249149460),(206,66526628192324),(207,6678523088336269287572),(208,1071983720074371111),(210,77077544396107593316516022),(213,77078171666486288044507311),(214,5679654112668595246347858836127764),(215,544971292798263316),(216,1148550411634352303),(217,1153058409375244441),(218,1121502422638174376),(219,7010609527555859218597),(220,8634076146023964197051),(222,77682044212921552598540424),(223,4827797864400112796033479557423277),(233,72544330885527008173482188),(235,8634076146023964197023),(238,7859128224800700661913),(239,1148547112294113455),(244,986401580642582683),(245,71939757254704160971374748),(249,58035449946521208748359848),(262,70126183868684796863742088),(264,633898146602654634422681567400),(267,67405768890801585246396597),(271,9408920464662709625045),(273,1058472920119468213),(277,11215908654132681343016),(278,11216124826914795126824),(279,11216124835161333678124),(280,792349332072929272571292483632),(284,1544788004810915872),(289,139654017638607),(290,1080961229026328744),(291,4868352778877179779426981237825672),(292,1035930176997670982),(306,11363446580123690835993),(309,1148539965468532919),(316,3473529),(317,136905372475561),(323,8744752085973725454484),(327,77077212341208966629908662),(328,631424684154186520116147323030),(356,869295345343127705),(374,8560329705973794463902),(375,136903896236219),(378,767590531287203668070379274278),(379,1148544913472209082),(380,113262516879511),(381,1121513418693976233),(385,77077913330995664241746093),(389,96725429056287803458363437),(396,188186231035228624215785734148),(398,1058466321908850861),(401,112712828297396),(402,40047780601113116739883628895019688109),(404,105565801365684),(405,14228742341),(406,1117024114663964742),(407,72846340749793457857699976),(412,14351918195407746891782),(415,1144051209248342203),(418,8892402629447102455981),(419,1153058407294771353),(434,188573156950054),(436,12987016787982039982112),(441,71939757254709658328088748),(443,1153061707843330255),(444,72846562344924367744917689),(452,3219781),(457,9408897946114548474043),(458,25234964666),(459,9150666053127594803268),(461,1062252293666034688023736123459),(464,1531274456545730627),(470,11953868503918762827842),(472,614090802893876238548821418076),(474,93701122929993593388204094),(475,122060489081019),(477,1477228511432826888),(483,8121098276),(486,60755311598650549368701076),(495,132507057873052),(497,3481929),(500,12101424440460393652249),(502,631421964108125508379868831941),(503,42207857228854686786719679103767298250),(504,77078171666484089021251759),(506,71939794188723605458084010),(507,1116998272919437369),(508,77077691956553783096885399),(510,102765631471777042886525013),(511,9408920464662441140399),(512,1121528812796190873),(513,1067475172176011466),(514,120960977428575),(523,970579147049783329211019296774),(533,1585320401457225797),(534,23891517517),(535,131956429430987),(536,71032767728592055201939643),(541,1044962122311000235),(544,131957301944492),(545,70730351788228314501013658),(548,1657386792527847503),(550,1121515067961319577),(553,126941269766614630185648198),(554,7010587006259187359894),(557,1148554810352263352),(564,4746638510588601700802100813324468),(571,12396644407632502292552),(572,12396716465226540220488),(574,1053941830285353125),(578,8117553797862075695257),(580,1121528813937238199),(581,75264192600716638376313001),(582,84628386433223247282774036),(584,1080987069898653896),(595,1080987070704001230),(596,1121516718034165913),(597,846779546430898324),(602,990912328840544413),(613,42374031008260920417861948323201933470),(614,1148544913472184495),(615,39050514756261587397442264636648235160),(621,9408956499506773745784),(624,103366442524820),(628,8191322758109136625814),(632,8302025742199402438809),(638,77077913389544110812733627),(640,1153061708514549982),(643,5030592245342030360152408197726389),(647,8080592741425252499626),(649,140201558548671),(652,72544220187048167406690508),(656,186923486978125),(658,3925083617560566476542217004375316941005750293),(665,1121523314298626201),(670,8301994215350193037460),(672,59380138156105),(677,58491711542886981463817855311657820185),(680,8671014676765800259753),(682,596759038729742039197922443437),(688,871577494365679528658703392833),(693,1144037465621479638),(695,1144037465621446831),(706,23295291834356793379823927121136504418264040194196),(708,1153058408100339881),(710,34156213174254880730775625),(714,1153058409375260853),(719,544997683829055541),(720,12101482991104444407878),(721,128107803115717),(722,11437526295343385714710),(729,1148554809680863401),(740,566248636092622488998591976605337516032004),(753,1148554810352263390),(756,77078171666487937311948983),(760,19647332217234683332919318),(761,1121499123700572329),(763,29017724903431166723489798),(766,70428046546351661575192776),(773,1657386792662081613),(779,1153058408234557609),(782,1004406083547447455),(784,1153058408100077721),(793,77077691956549384110817462),(794,972894631594852505),(797,72846340961487381033566376),(807,1121514518205628585),(808,7748447760357772181657),(809,1071985917353828522),(815,1013430327178862740),(817,4868352778576129060276274009284744),(818,837753100084715553),(819,5172628539734992342708112292765855),(820,846779546229661850),(822,13909682801167412166678),(823,8781708649257825427661),(824,1148549312391266462),(825,1153061708312797359),(826,188186231035228624215315972100),(832,96717644530288698296041501),(841,574473698252265859756737241224),(842,206716306726967),(852,4381527900317902257899693077340201),(858,7527140876319328641172),(865,1148550411030372527),(877,986403780672307295),(878,188186231035228620367495036932),(884,1769950939722072068),(885,1541621601013594069809542570573828),(886,14794631044877875544068),(887,122060556427451),(888,3514721),(889,136902687924377),(891,13023910282176974364720),(892,3547457),(893,13577312604387119996969),(896,3252489),(897,14315015698961427202052),(898,3449141),(899,14610163604140780027908),(900,14794640053176776130566),(901,14942204997467551956996),(902,3514711),(903,1896051180807946265),(904,1582216129875072045039775274549252),(905,14610172612439680614406),(906,3547417),(907,3186983),(908,869297544769216676),(909,1747442836787363861),(910,421970241644703555866239658667576685363204),(911,3252501),(913,77078171666487937311948987),(916,3449113),(918,65289410679062857581273236),(919,3219749),(920,995401083450245292),(923,3219787),(924,1541591888941272553707278082113540),(925,3219805),(926,3252519),(927,3350823),(931,113262651236539),(936,1058466323385295035),(938,11437373172956055117849),(939,62128581681225),(942,3547445),(943,71939757236704607144108230),(945,3449143),(946,69955329252822261589978158852947222553),(948,3547447),(949,1860017436120891414),(950,23576378015458226969116678),(952,96717644530287597978984473),(958,1148547112294326459),(959,1071985919098699949),(960,1121523314298650777),(961,8523265061247782371497),(962,1396146674501820463),(963,3252549),(965,120960977461407),(966,3984911086824800559124),(968,34155954870292205582065737),(970,3121273),(971,3514697),(973,1121523315104096440),(977,139652675313857),(978,1481740908562669641),(981,986391134409572445),(982,3449173),(986,1148538315328676014),(988,3449175),(991,13577312605488510672943),(992,828761849185239188),(993,237712598167494355054963589124),(994,128658297282743),(995,986405429537317021),(997,117110337872040),(998,533621239656033187857368314968307694436358),(1003,1080994217731006676),(1007,28254445676),(1008,1148539965468532911),(1011,34156213174254879254175785),(1013,3449191),(1014,1062978720179642575),(1015,56217854805443375222063132),(1016,11363577188362450542617),(1018,8855509141299683492042),(1025,8670969634721742831774),(1027,118210252177591),(1030,1148547112294113463),(1031,8265136757100646998196),(1035,15168348341),(1037,207265190346812),(1038,96717644530288698296016921),(1039,11437274093764252966934),(1044,128656686538949),(1046,1657386792661819437),(1049,7969853728537095381128),(1050,8117526774615043907737),(1051,1914091971288031279),(1053,9408924972110828871846),(1054,71939646596776409353797790),(1055,633898146676441619514552549552),(1056,8707921672961711882405),(1058,1153061707239137463),(1059,70725038481830168810995740),(1061,140202430914719),(1066,1148547112294269115),(1070,69521425973122233628549320),(1072,32154284995056160291857821002506717350914097725444),(1075,18776927656597554358921924727409786884),(1077,13909331456075047043101),(1078,1153061707239137467),(1081,65305464941302653511425022172462186500),(1082,9445881504054619103406),(1083,67405768890801585246396594),(1084,842274297670394025),(1085,13909281931323559649305),(1086,66526628192333),(1088,9187564043225441697945),(1089,193529079644177),(1090,9187469458837174059208),(1092,13135072689511304691820),(1094,9408708772937214533798),(1096,33551454981403058062360582),(1097,195720317820963),(1099,13135522968099845677088),(1104,9445854494552153727129),(1106,12986944724889504055327),(1108,1153061707037761695),(1110,1612349146651091011),(1116,1148538865956937887),(1118,812122821726079749789688602649),(1120,96718234826095758131191840),(1122,96718234970215893875105817),(1135,9150666023437828227180),(1140,1121514518205505689),(1141,767592345487589822659620749368),(1164,29319919505400516070268953),(1169,70125077064037075755761816),(1170,594281344819634416248291901576),(1172,1008922878186094661),(1173,8634076146024366923977),(1175,586841613960504781871015755930),(1177,633898146602654643219580125360),(1179,15053047611840715653192),(1183,990912328639266965),(1198,120409073975461),(1200,1121528813467664553),(1213,9408915959963302158543),(1214,864791196093849657),(1215,918837140468826260),(1216,7859141737249454194841),(1218,7969961829224420925593),(1219,1053962723623739541),(1220,14462598659850004201478),(1221,255041944849009797557095890948),(1222,255039224581488759049782689796),(1223,8523409194030192017609),(1224,869299194237984922),(1225,9408897944465281007823),(1226,34156213174254881401921609),(1227,8634112172071532306526),(1228,66526762426438),(1230,3383607),(1232,25692219556204164505796614),(1233,188186834870868059434057252868),(1234,14499483139698522718212),(1236,15033917536),(1237,77681785944992622136934602),(1239,15168348338),(1240,3468402264857574424644),(1241,229254349103124),(1242,129208120131762),(1243,9445881516147971907742),(1245,140202699612334),(1247,188026622558295),(1250,11437445230550160171049),(1251,186923151433801),(1252,11437373172956122243097),(1253,3481957),(1254,9408924974858399916207),(1255,7121289991998116454554),(1257,1148548761293119647),(1258,544759813722670512407171031194),(1259,122060489179290),(1260,3481959),(1261,9187383865151929393300),(1262,1148548761762848943),(1263,2509049960989318357028),(1268,1148554810352320734),(1269,131404995747998),(1270,1121518367436087446),(1271,547233880191141913280371900569),(1272,932350688801276086),(1273,77380661380308926490812592),(1275,3383655),(1276,1053947878135767097),(1277,1013430327178879126),(1278,77380144655278989020307616),(1279,1121496924677259414),(1280,544968544019193876),(1284,1121528813937238197),(1285,1612476689999913039),(1288,93700385060214144412090423),(1290,1148554809747972280),(1291,544992184458739750),(1292,8080619763022815215764),(1294,1148538315932745878),(1295,3088753),(1296,990912328840544437),(1297,1067476271821963420),(1298,2924853),(1299,306277763768557604),(1300,8191322758109673889942),(1301,1121523865061073065),(1302,3416405),(1304,1013430327111753926),(1306,1144051209113092180),(1311,75264524646595421894131848),(1312,1013431976647631002),(1313,544968544019193892),(1314,8080633286466685280406),(1316,1148541614467752086),(1317,869299193969549462),(1318,1148524020402397338),(1319,1612349146651091017),(1320,22817710085),(1321,1153058408234655928),(1324,1121523864994226360),(1325,3416445),(1326,15168323771),(1327,1153061708514517182),(1329,2941249),(1330,981904030073552968),(1331,6973698021711395790996),(1333,1058466323385409690),(1334,3481897),(1335,1121500773102297238),(1336,77380144830941916288123055),(1337,544996034964029478),(1338,11437373169106824773657),(1339,869297544769233046),(1341,7121298996998348021926),(1342,15168364722),(1344,23891681316),(1345,70126220762173494508462216),(1346,1153061707440644286),(1347,9371950397727291392174),(1348,1121515067961417897),(1350,3383639),(1352,3449209),(1353,1153058409979510985),(1354,3514649),(1355,3416421),(1356,1607825203843858440),(1358,3416373),(1359,680110070495371320),(1360,1153058408301600949),(1361,1153058408301519029),(1362,1013431976647581901),(1363,1153058409979633880),(1364,3456780219553411529659257967432839583640895492),(1365,4464621025928227291209),(1367,113262516822174),(1368,8892402627248079429833),(1369,1153061707843354831),(1370,1153061708111864023),(1371,2924841),(1372,1148521271623344282),(1373,8781695141208057634985),(1374,13209012797539591192614),(1375,1148524020133961878),(1376,2916357),(1378,8486502193434690511048),(1381,10330469444392132485142),(1382,20737523748),(1383,1148554810352296158),(1385,4464526443736432091161),(1388,855785096552554671),(1389,1540287703718486089),(1390,8121057348),(1391,195728975241289),(1395,1153061708312879291),(1396,66524212011053),(1397,196828621758567),(1399,69786761946038263904615441868477480964),(1401,11806208971939237896224),(1402,1540278906014588953),(1403,16118471665027722502496899308154044420),(1406,544986138151395353),(1408,1148550411902787771),(1409,9445854480807251943593),(1411,1121522763334852776),(1412,959382179283705925),(1413,23891386441),(1414,13209017296739560644646),(1415,13577312604388260913200),(1416,13577312605488510935113),(1417,631422266007385875429922848921),(1418,206716306726937),(1419,1153058408905498777),(1420,66527701696548),(1421,8121057316),(1423,1153058409375244457),(1425,140754602025055),(1427,196828621234246),(1428,990909030104334517),(1429,13577312605488510672937),(1431,1540282755446136857),(1432,544986138151419924),(1433,3568271690894264748228015965825468779053842436),(1434,12986944728738600329241),(1435,29319919527919613718749209),(1436,4464548966684787482649),(1437,208914793332796),(1439,3800452668132514504777),(1440,1544765462204956694),(1441,1612349146650828835),(1443,1071986469458731210),(1444,981884784526155799),(1445,12987016787982040137801),(1447,990912328639267003),(1448,8458064415531840993722931731365894),(1451,4169401061505434820681),(1452,1153058408234393753),(1453,3468379729814993813526),(1454,195720317935657),(1455,1121513417351692441),(1456,5030565002197725974164590453653668),(1457,959370086871089316),(1458,140754602672239),(1460,15168323765),(1461,1612349146650828847),(1463,65289853400927223680278664),(1464,886461786363329514319882158127),(1465,855787295844245658),(1467,12986944727638753157151),(1468,99136086636484344456749124),(1469,6491123774564741343056225133461536),(1470,12987016787982040137807),(1471,8191322758108935610527),(1472,3481969),(1473,103366958043226976517808153),(1474,999920078253867159),(1475,574473699433001613256558190728),(1477,124259512524978),(1478,1540314091997552710),(1479,13209012797537443446854),(1482,195720653742153),(1484,1148554809076883639),(1485,12101573072443377524806),(1486,229255758389321),(1487,1531274456545697812),(1488,1148554809949536449),(1489,1153061708111864030),(1490,1121517267924459668),(1491,1148554810352296126),(1492,124258908332213),(1493,202317723713616),(1495,815249400968618132),(1496,1148520721666203814),(1497,1121528813870317761),(1500,3449189),(1501,124258908332215),(1502,1153061707239055519),(1503,70125113998057619821199513),(1504,1153061708514156719),(1505,1153058409979224233),(1507,1148554810352271576),(1508,9482495752530923241638),(1509,12988048112296238112800),(1510,72846488539936973401940144),(1511,1121514519010992287),(1512,8523251547150365376681),(1513,959364587500806294),(1514,9445881505703886545070),(1515,34155954681119577668190214),(1516,1148554810351902895),(1517,71939757254703061325463722),(1518,227064117125142),(1519,16108044397),(1521,7969898772228406386757),(1524,1004420376862851223),(1525,8892402627248079315142),(1526,8781708636061336756398),(1527,139652205445189),(1528,1148548761561784510),(1529,8560262144282467025032),(1531,12617996332615760011289),(1532,7859182271295569412253),(1533,1121515067961442473),(1534,72846562344929316084162736),(1535,2292152470062705267505270049783812),(1536,8560293671679284551816),(1537,8781713157803979694253),(1539,186923151433805),(1540,479136349937748310582389128704904730435588),(1541,1153058408100274329),(1542,119860593279134),(1544,51509674140279809521464314950674677764),(1545,1153058409308422345),(1546,828761849185239191),(1547,1153058408100192409),(1550,111225344855148633401073705),(1551,34155733495852522185236550),(1552,544987237797380152),(1555,7932955736791659724953),(1556,96718530190178667869995049),(1557,1585320401457225801),(1558,8191327264458147291289),(1559,126038486647647107098779689),(1560,1153058409375523029),(1561,1153058408234492057),(1562,1085496718383702214),(1563,128657827389637),(1564,544968544019193897),(1565,89463204128345290686382105),(1566,8458064414020683719204644927356932),(1567,990910129817165977),(1568,1711427238203236405),(1570,3791251921785862436483225660886240854745858052),(1571,1121520016971964612),(1573,1121515618521759768),(1575,12986944724889437282336),(1576,970574310756137012088499470342),(1577,10330460438842279403528),(1578,12101501009351378804744),(1579,119860995301469),(1581,1008921229322182856),(1582,8117526762517664342170),(1584,10920724722354997215240),(1585,8781690634857772146863),(1587,1947304454500553425822304321011718),(1588,193137990638882247014594314246),(1591,7859218298442515480729),(1592,15168397495),(1593,1531277205324603421),(1594,1787975233433698325),(1595,128106796474565),(1598,17047396563),(1599,8117535783464169840788),(1600,990910129817329860),(1601,12986944728736788094997),(1603,9777116656828877504516),(1605,13624737989),(1606,96717644530288697490612249),(1607,1121528813870317752),(1608,229254349103172),(1609,22951944199),(1610,846777897162416149),(1611,1013430876867567764),(1612,5050896939377620237924734133133460),(1614,1121520016569147575),(1615,69521462848593783112138902),(1616,8892389116999288766630),(1617,9187518980837935972488),(1619,1148544913002586302),(1620,130306423562413),(1621,1835104),(1622,1148521271623344298),(1623,864791194214801465),(1624,7890624882221308542132586534797318),(1625,15168323733),(1626,231454445838377),(1627,1080994216992669877),(1628,855786745484386458),(1629,1143997874074738711),(1630,120960574890137),(1632,12618036865012607672345),(1633,75264524574546076341141640),(1635,7859159753297432559769),(1636,195720653479981),(1637,208913383825453),(1638,7084410014100092207259),(1639,990912328840634522),(1640,210470662272369615354122518532),(1641,1032471312351318007676605169670),(1643,32644576212320437915787296),(1644,9187528014428490023111),(1645,1153061708111863998),(1647,554662426678488025538321612936),(1650,89464679908407982143356964),(1651,1153058408301404313),(1654,1085496716369977517),(1655,544994932902240297),(1656,8892389116449197318345),(1658,65289373781066162262687892),(1660,911217564834510601242796285999),(1662,102770500966292360578662429),(1663,186922681638989),(1664,990912329042010314),(1665,140202833617055),(1667,1540282755446136863),(1669,990912328840544404),(1670,66526292525078),(1671,544983388365717526),(1672,616566079247609641456335503534),(1673,1121528811856863385),(1674,1387144423049437220),(1675,1121523315305283753),(1676,1148531167496429742),(1680,8670825501388973662362),(1681,9408924972110828609702),(1682,77682892866741631346016448),(1683,8781695141206178521257),(1684,1121528813870391512),(1686,7140240110045289810226628444880928),(1688,11363464596172608692259),(1689,1148550412104114359),(1691,1148548761762881719),(1692,7932969249239876427929),(1694,1148547112294277310),(1697,139650930286773),(1698,77378373745328265700458671),(1699,186923486978116),(1702,4543787174429467893747834472808596),(1703,195717969240100),(1705,126457461932231),(1706,1062978720179380399),(1707,1121528812863496361),(1708,1153058409308496073),(1709,1153058409375604937),(1710,1153058409979584713),(1711,84628017358724685541613588),(1712,102266125508775),(1713,22972025727563611546714118),(1715,14020534418896505897020),(1716,9408879931715770310831),(1717,1148547113099509926),(1718,544968543952085028),(1721,64382716206256697879199880),(1722,27985281092),(1723,15906439365),(1724,995399983804268701),(1725,8191345281055881576644),(1726,1540282755446251587),(1727,66527701671977),(1729,72845197051658138817970329),(1730,12986944728738130567197),(1731,11437274093764252966950),(1732,1153061707843117231),(1734,1153061706769375391),(1736,77380144799411771832705225),(1737,1148554809949610209),(1738,1121517267924459716),(1739,999920078253867167),(1740,4464621033075992174633),(1742,122610245099694),(1744,112162871140533),(1746,8486331036855090610326),(1747,1148554810351927471),(1748,1153058409979240617),(1749,8117540287063797440665),(1750,972878685320454280),(1751,23892107377),(1752,1148554810351952047),(1757,1153061708111552687),(1758,1153061708111790287),(1759,1153061708111732943),(1760,1153061708111470767),(1762,864795044384964757),(1764,17047617645),(1767,123159933780061),(1769,16107651181),(1770,123160135106733),(1771,7084410014100092207255),(1776,1148554810351870127),(1778,864788446912536744),(1782,1153061708514443471),(1784,11806425149670295011373),(1785,88255385108873683681992741),(1786,3456755714736341621603019487393064056269176836),(1787,13577312605488510935119),(1791,8191322759759008489673),(1793,1148544913472209071),(1795,119860459299015),(1797,105015844110507),(1799,71939794188730202729169068),(1801,2080979),(1803,9408839380075791401135),(1805,77077212341207866917077190),(1809,65289853400927223747420313),(1810,968391031027835033),(1811,121510733455532),(1812,9408884439712907468966),(1813,132507192090782),(1815,131406606221470),(1816,7121285486749557342374),(1817,14295916630),(1818,112163139592379),(1820,29231292870764793461557929665670218224916441907204),(1823,1121513418693992617),(1824,1121518367436087494),(1826,8781708641010212880551),(1827,71032583247640519694049452),(1828,8670969634171584471212),(1829,112163139592373),(1831,1040432131384615062),(1835,72846488553457668425375913),(1838,140203773452446),(1840,117661771563207),(1842,855784546662473897),(1843,1148547112495603902),(1844,77078171666480240596091070),(1845,67706967192911531851628696),(1846,1040449724778659998),(1847,1040435979809628329),(1848,633898146676441610717519790248),(1849,17047544035),(1852,11806208975238511108128),(1855,1148548761964175519),(1856,140202699579566),(1857,70125519893996081396629640),(1858,14314961658515886014504),(1859,6936804533563641110676),(1861,122060220711071),(1862,1022418282630906004),(1863,1148547113099706558),(1865,8634067138824910708890),(1866,7859182273494592667801),(1867,25235013880),(1869,9371981917426386534513),(1873,71938096854073946102120617),(1875,129208120131771),(1877,11073953860),(1880,1062978719843868847),(1881,9150539925947602370620),(1883,1693459025222631545),(1885,486424497642446889),(1886,112712828297402),(1890,8228193710663414268052),(1891,6936791021115222990996),(1893,1121528812863496375),(1894,1693493114512523444),(1896,824258248953856148),(1900,120960977551547),(1901,990912327095533726),(1902,8707921659766834151599),(1904,9371756703901859381268),(1908,14832697541),(1909,9372026979811073622184),(1913,824258248618221716),(1915,1148549312391004318),(1918,1153061707239121071),(1920,123709890977964),(1921,544992183921860649),(1924,139653480595643),(1927,8080592741425252507796),(1936,131407344656581),(1937,855784546461073563),(1938,136355549888580),(1939,846776247694688411),(1943,6936804533563976687785),(1944,631420150387336677060953809086),(1945,9408879933363896836265),(1946,591806371546135859857825841326),(1948,1711499812279124028),(1959,41210124826677110246065858751696650388),(1960,9445881516151193452734),(1961,77077728922105571733528732),(1964,8670983145520625238223),(1965,846777347407683748),(1966,1144019870548959289),(1967,123159530913885),(1969,846776247694688277),(1970,815249400095285269),(1971,1531352531200540740),(1973,8302025745497400500383),(1976,990912329042010293),(1978,128657894572125),(1981,959372836052836505),(1982,1121520016971964597),(1986,67103500542408131735937196),(1992,104466222637210),(1994,9187469457737460916377),(1995,120409275457709),(1998,986392784616775858),(2001,1117021364676165700),(2005,70730351788228313427124396),(2012,972894631594852503),(2014,120409141239978),(2016,1153061708514418895),(2018,1148531167496462494),(2021,837769597524320313),(2025,8080633281519486935193),(2028,23891451981),(2029,11476992165),(2031,24025817095),(2033,71032472495102539003814066),(2034,10330856755609555116052),(2035,263407902679497342852045049120144949721053499408564228),(2040,1612349146651041871),(2041,53173886739932892382396287346805178400),(2042,1441187619047669777),(2043,8892389109851255054537),(2044,8670956115124821647541),(2046,846848913330968638203718336581),(2056,72846082535912671397879968),(2057,846779546632364196),(2059,8670956115125022974135),(2062,128658297209019),(2064,1058466321573306541),(2067,122060489179323),(2068,1058467972921286843)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1846902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17a463886471e69 0x19c24a83ff0026 0x122009c21f01f6 0x137426980ad0356) (w 0x19c24a80131bfe 0x4e10f80fb00b2 0x200c32381bf1c4d 0xec4011414f8092)) (q (w 0x147c25680ad0cc6 0x36c28b865100de 0xffc0a7804501ca 0x21c3be8101196e) (w 0x4c10f83ed049e 0x19c24a80d1075e 0x197a009c0fb00b2 0x16452084ed00be))) (q (q (w 0x6b2009c0130aa6 0x25c475b8813152a 0x36e11b8ea281a3 0x3ee6a682e901a5) (w 0x34c6b9802105d1 0x53e1aa821681a7 0x172a0d6c6911219 0xc8a0dfc6370ba2)) (q (w 0x10842438435139a 0x3b6412a83550602 0x85e009805901d2 0x242210fc3f30cf5) (w 0x158c2b28049042e 0x87c0df41438286 0x2fa43e285d1031a 0x12e403782870466)))) (q (q (q (w 0x21c7e98e270a1a 0x12540a1824f1442 0x12431f855f00b2 0x63600985630aca) (w 0x19ea014c5d10051 0x53c48441bf83da 0x8cc6548bfc829f 0x3a4c68080df006e)) (q (w 0x30dc0a1814f075e 0x1594024818d0c7e 0x50e02c80130ac6 0x13d407d414f82ee) (w 0x137449540fb82a6 0x120408b417780b2 0x6361ab86c4822f 0x6e407481170a39))) (q (q (w 0x4c02c8495051e 0x53c71381178606 0x19c02c80130052 0x14720a7c9090286) (w 0x75c02441ed8886 0x85e36786ba83af 0x20244ce8a1111e5 0x1bba10fc97d1d6e)) (q (w 0x24bc19242378286 0x4c24a806504aa 0xccc10f8970850f 0xa1c07d81770d8a) (w 0x14e471384b1031a 0x50c0148d37046e 0x53c1d780670026 0x18f40dc40fb80b2))))) (q (q (q (q (w 0x50c009849501f6 0x65c00940fb9212 0x19dc11f861e82ef 0x3c84414848113e6) (w 0x5dc484418d8d9e 0x1b1207dc14301f6 0x125428b80e71f8a 0x3cbc14a80d082ef)) (q (w 0x103401b8da10046 0x5dc240841908ba 0x145403380130052 0x16464087c7106a) (w 0x9346858071092a 0x24240a18d3701f6 0x18f40f4890881a3 0x145c00980d10c7e))) (q (q (w 0x1f02068c4950286 0x38a4798824b050a 0x11c1d785851c9e 0x16428a882900ca) (w 0x1b44c384950a2e 0x125428b80d1046e 0x19c02c80130052 0x45a036c0fb0286)) (q (w 0x50c03380130052 0x242402c806d1c4e 0x45e768802281a3 0x3442588f0f1211) (w 0x3ec0368e270a6e 0x8fc4f981d680db 0xebc0c685151c4e 0x1b436186cf029e)))) (q (q (q (w 0x19c24a80290286 0xe4c036c01300b2 0xdc04284ba81a3 0x162042c4950466) (w 0x37c62e40fb890a 0x53e03881568287 0x7ec0b684bb01b6 0x12d41ef8037039a)) (q (w 0x19c24a808501f6 0x1640368ff70c62 0x4c06883290abe 0x15942b180490d6e) (w 0x37040a784ba810b 0x19c036849501f6 0x12404280d10abe 0x26ea042c5650ac6))) (q (q (w 0x214713850b19da 0x50a042c01300da 0x8cc01b809702aa 0x3aac0fd40979fee) (w 0x3fdc1ef8037039a 0x2140688329073a 0x50c02c801300da 0x5540688329012e)) (q (w 0x164009806d197a 0x344033890d0aca 0x25e1ef8f52810b 0xf7c01b82330cf1) (w 0x36e2858cec81a3 0x26ec04280fb9c4e 0x2ff2042c06d0026 0x53e1ef80370466)))))) (q (q (q (q (q (w 0x1a4440a86f90461 0x13241e2886082af 0x2ee43dc86f1009a 0x231c3b887770ef6) (w 0x253448f88af12d6 0x55c426886312c6 0x2ff456c8221052a 0x17bc0498be91cae)) (q (w 0x37c184851b00de 0xfec0a780ed0286 0x21c40b8061096e 0xf6435b8a21049e) (w 0xa47fb86310caa 0x77c0fe85450026 0x554033855f00da 0x12540428059106a))) (q (q (w 0x83c35e404d8aca 0x1f1c25b83fb0cfe 0x125402680d1011e 0x4c0148ff70c62) (w 0x1b4042806700b2 0x26ec036801301f6 0x4c3678dba809b 0x21611f867880c3)) (q (w 0x1b402680611375 0x18624a8d7b009b 0x11c74785a705d9 0x37c0a740d18086) (w 0x17c7fb8495096e 0x13428b806d0c62 0x1640308013092a 0x204c038810280c3)))) (q (q (q (w 0x24340598eb700de 0xa5433681ac81f7 0x2045e9872d0126 0x3ee207dc0fb09ea) (w 0x137426884d307d6 0x7ec07d816c8207 0x1c7447240fb8652 0x160c2a48547009e)) (q (w 0x24144758ac10afa 0x2a5c4ce86f1120e 0x1a3c40588091026 0x31bc4f78295121a) (w 0x21c03780930166 0x11ac199810301f6 0x1a14288867b0d8a 0x25c67681cd0466))) (q (q (w 0x14e471383df02a6 0x277406880610a3e 0x125402181df0d86 0xa40368ff70c62) (w 0x13403380590026 0x1346cb8048809f 0x12540368993009e 0x25e27e801280c3)) (q (w 0x1552059c5a71079 0xf7c0248481083a 0x1843188e270a72 0x1640098029009e) (w 0x34a07dc06d00ce 0x2392069c4f50102 0x19b444f89010132 0x375c4be80d31d6e))))) (q (q (q (q (w 0x1b14199812306b6 0x137405684d281a7 0x25c07d890d01a6 0x1340338059092a) (w 0x4c0368631009e 0x1bc09686c4809f 0x3ec072824f010e 0x18c40268495009e)) (q (w 0x212026c01300da 0x389c1ef804d0d9e 0x19c01480610a72 0x4c036863100b2) (w 0x154c3668d90809b 0x4e02c8013009a 0x412026c5d91a4d 0x257a027c9090c9a))) (q (q (w 0x25bc46e893b0b3e 0x2c6a02cc9710026 0x5ec4c5860d02ba 0x2492030c3c30136) (w 0xb0c2f285050046 0x92c1ac828d1cca 0x282c290806111e6 0x257c48d89671b0a)) (q (w 0x324c1dc809312de 0x24ec52884c3098a 0x1640fe8563132e 0x20444ec880b145a) (w 0x1bc44418809151a 0x13c2af868d1026 0x157c4a480130a8a 0xbbc484404f92e2)))) (q (q (q (w 0x13e02780598026 0x3a412a84690cd1 0x1862b189090026 0x24b47ba83a91f45) (w 0x3b62033c0131276 0x121c33d802b086a 0x2445b9820b1b42 0x1b631f835501d2)) (q (w 0x202454684c31201 0xa40368908810b 0x186027806100ce 0x2ddc19c83110e05) (w 0x29c2033c5231b0a 0x2a9c2e5883f07e6 0x1b1c2e78219041e 0x18fc03080511b4e))) (q (q (w 0x13e2b18013009e 0x2aa030c0131275 0x2642036c96f1eea 0x2bf4604409181d2) (w 0x230c63982b315d2 0x237c46e895f0a46 0x1bc41b08bdf0122 0x202c5168a511026)) (q (w 0x130c1dc804d098a 0x1b42a28809151a 0x19340d8834b0a8a 0x1a340308013009e) (w 0x157c4a4890912e2 0xf1408980ee809b 0x1314261857f016e 0x28b454686f1094a))))))) (q (q (q (q (q (q (w 0x1a3440588091026 0x217c4af89671eea 0x7f42a2806106c2 0x25240268013009e) (w 0x3622026c9710abe 0x13c02680510d96 0x2141ca404d8026 0x336c10c8d6b0772)) (q (w 0x157c0ef85450dc6 0x4c47f404f809a 0x30d45f584ca80db 0x19242b285630abe) (w 0x21434640918b4e 0xee40ef855f0a8a 0x13c486804d0122 0x359a027c04d03be))) (q (q (w 0x10ac5ff80670c22 0x36146a38b770afa 0x2944482890b1ebe 0xf1447d888300cf) (w 0x296c37880151202 0x202c4098085145a 0x7f448388ff0d1a 0x2ec21589368123)) (q (w 0xf046a38b770afa 0x21451686f1078a 0x239434a880b1026 0x214c43789071ebe) (w 0x23ec32a81fd120a 0x23fa04bc8ff1202 0x2ae009804d03be 0xf142628b770139)))) (q (q (q (w 0x204c0428a8d0de2 0x2ce443788531012 0x241c34689051ebe 0x474048809704ee) (w 0x7f402681df009e 0x240400985450abe 0x23ec2af804d03be 0x2ffa027c04d03be)) (q (w 0x15f404d80f90082 0x23947e588b71ace 0x2944482890b1ebe 0x5c410985ff0c0e) (w 0x324c1dc8d6b1e66 0x2a3437884c3098a 0x204c5168a5b14da 0x151440588111012))) (q (q (w 0x4c32481df03fa 0x1342d3804f0362 0x2662020c68d0156 0x15140208c630772) (w 0x240402685a70c92 0x136c026855f03be 0x26c0774041809a 0x1314597857f078a)) (q (w 0x2a3437884a50986 0x202c4048813145a 0x214c48388e50d1a 0x32ac1b081fd0a46) (w 0x10408e804f0a8a 0x1340ef855f0026 0x77c2af89010156 0x2dc04e404f809a))))) (q (q (q (q (w 0x15fc48383c50226 0x130c2628c931106 0x28b454686f1094a 0x148c40588091026) (w 0x7f42a28cab0d1a 0x157c0098041023a 0x13c13b80ab03be 0x77c2af8901009a)) (q (w 0x33646b54041809a 0x157c10c82ed009f 0x1442d385650ac6 0x175c2a840858026) (w 0x2d5c47e40918b4e 0x27648580cd0baa 0x296c3e98b7d00cd 0x130c3db87b9145a))) (q (q (w 0x24047af809d0772 0x214c437890b11f6 0x336c36580ab120a 0x1442d380851b4e) (w 0x7f402681df0082 0x15142af85630aca 0x158c2b280490026 0x1362178e828083)) (q (w 0x59a033c3a50735 0x19c4c640858e5e 0x19e2a484c10b76 0x169c068883b0995) (w 0x380c10c8043008e 0x1041f884cd1212 0x1524683409d897e 0x2b60ef80608157)))) (q (q (q (w 0x2de7ba8b3b12dd 0x1b72066c3551cd1 0x1ac458d859f01f2 0x3d9c7ba896f0756) (w 0x26a406683611116 0x202c5168a5b14a2 0x77c0098bdf0d1a 0x2c6a056c0ad0082)) (q (w 0x3e438181e503c2 0x1a344058a2d14a2 0x10431f86c4819b 0x1b4056c0ad06aa) (w 0x167c0f087ee81a7 0x2422072cfd91502 0x3be02080ad0356 0x1c7207dc7f70c55))) (q (q (w 0xa8c3ce806780ce 0x276443788e50176 0x2944409899d1022 0x2a3464985490a8e) (w 0x28b46a383ab1012 0x32ac47d868d1016 0x277404b89070207 0x34c077863f0d86)) (q (w 0x2b425f801303fa 0x25c204bc09d0082 0x27404b811d03be 0x1f8204bc013097e) (w 0x2e6c468409d8082 0x34e5cd8910815b 0x6ac077c09d1211 0x19ac75841058082)))))) (q (q (q (q (q (w 0x199208ec5a701a2 0x11ac51485830146 0x11c76e867b18b6 0x50e482820f0932) (w 0x181c4358df51635 0x3f646658c3d0286 0x3d7c47d88e50546 0x40441c885310de)) (q (w 0x1aec08e8013120e 0x1b0c5f8833300da 0x2a5c020864913ba 0x20244ce880b14b6) (w 0x25c48088130de2 0x1a3404e80ef020a 0x1b1431f86e2812f 0xd54486409d8d7e))) (q (q (w 0x27604b8041013a 0xd2c362864912e1 0x25e0208097013a 0x11c077804f01a1) (w 0x25c0288e030432 0x134a027c0410026 0x3ac434c87d7170a 0x126407785a701a2)) (q (w 0x19344f486bb009e 0x4c04b80511c06 0x343442c404f8082 0x130a04bc0150022) (w 0x131c42c409d8a8e 0x1152008c0150022 0x219a00ac24b014a 0x294432e865b19fe)))) (q (q (q (w 0x219c1b5405380a6 0x5fc19a827c814b 0x2761e2809c81a3 0x21d2077c1711761) (w 0x1b8c0208ab3009e 0x47632a8909020b 0xc447ec8837108d 0x246c05b8b770626)) (q (w 0x24ec4b38a0b1eea 0x2a5c32a8bdf1352 0x20444ec880b14b6 0x204c3788809151a) (w 0x2524009811d0d1a 0x272403d40b79212 0x148466586ed0e42 0x47667e8a5b145a))) (q (q (w 0x23cc4fc84a5187a 0x222c4af8f751236 0x28b44ce86f914a2 0x25c4058809102a) (w 0x18dc36283330d1a 0x4c08280610082 0x1ed204bc9091292 0x1cdc0334105809e)) (q (w 0x2764409833518a2 0x2a34055899d1022 0x28b4290888b1012 0x47415186911016) (w 0x148466583a90012 0x351c598888b187a 0x296c50589a90a46 0x2a344ce881113b2))))) (q (q (q (q (w 0x1be440986f11012 0x202c5168a51102a 0x2a3400882a30d22 0x259c15186911012) (w 0x2dc030891b11e6 0xd5c1804011812e 0x444a4406781ce 0x18f43da40119212)) (q (w 0x34dc1a986bf0dc6 0x2424008804f0082 0x25e1ad80148023 0x85a008c01112e1) (w 0x19c02440b78c6e 0x25bc2cf88dc80cf 0x50e02080b71352 0x50c18d824d00cd))) (q (q (w 0x2dc02787230c96 0x242403080410022 0xeac0f0884680c3 0x3d405588371502) (w 0x259c358809d11e6 0x28b452d8a8d094a 0x202c4088809152e 0x19545ef868d072e)) (q (w 0x18449d89a90a46 0x65c4b740618026 0x2524020801100c2 0xd241db40619212) (w 0x242400880610082 0x40a4082401192e2 0x3a3a030c0110082 0x63c6b540679a32)))) (q (q (q (w 0x2ae2e885d307a2 0x20244ce827d11c9 0x47205bc97d0d22 0x2cc4516899d0df2) (w 0xa8c4058809102a 0x21bc7af88e50d2a 0x95c082c9051072 0x171c47d8171016e)) (q (w 0x1b8c47f89010156 0x12435d8333069a 0x10474786410b4e 0x4c0308011009e) (w 0x26940818d848157 0x2d4408283351312 0x1bc41d58ccb013a 0x204c0ce8a5b151a))) (q (q (w 0x444598880b1012 0x239402482a30d2a 0x20e4429886f1ebe 0x241c47d88ff120a) (w 0x3d4072409d9202 0x296c54b8f391216 0x3d42072c68d1016 0x39425241038d9e)) (q (w 0x189c5b540e59ebe 0x3960728caa820b 0x28b4036811d86c2 0x274081868d1016) (w 0x104008804f00c2 0x27428980ab0026 0x4c030804f0156 0x1b1469286be813b)))))))) (q (q (q (q (q (q (q (w 0x4404e8d190157 0x4720a1c041009e 0x1a3440588ff145a 0x2740a183490206) (w 0x18400880130082 0x28b4072806c813b 0x1aec367868d1016 0x10431983610c8e)) (q (w 0x4c0088061013a 0xbe24e802e81cb 0x375406f83df1c1d 0x191c00989930a3a) (w 0x1a0c01740df883a 0x3941a486e301be 0x2743238d3d0d76 0x243403080110082))) (q (q (w 0x12640dc401180c2 0xbe48480110082 0x18648b80d31239 0x348a04ec0a709d1) (w 0x2da405b8f4f02e2 0x142420d85430216 0x2ac4269851d0a2e 0x4b409181290cce)) (q (w 0x169c0338333069a 0x212c0098e8f0c82 0x13c00884990092 0x3f9a053c02f0082) (w 0x285c6658451040e 0x21bc47d856110f6 0x227c378890510a6 0x2a54000880b14b6)))) (q (q (q (w 0x199c32a82491026 0x241c1ec851f0772 0x274657806d1d6e 0x29c0968a1d07a6) (w 0x106c2a180ed1096 0x2ac09485170a3a 0x1040278049005e 0x2c9c00980110932)) (q (w 0x241c75b881113b2 0x28741dc83d3013a 0x12442580ab025a 0x10402780110932) (w 0x3a2a000c0a7005e 0x2fc431182490772 0x212c0538001069a 0x44020804f0092))) (q (q (w 0xd6c1968bf08003 0x40588a1d0772 0x13c024884b014e 0x27c45f840018022) (w 0x203c7de402f92f6 0x1bbc6ea81d51f56 0xd0c02780410026 0x4424c8001194e)) (q (w 0x1b60088499203a 0x1b404ec0e914d5 0x2424036c0010022 0x37542208e0e814f) (w 0x4c053841d1326 0xbc3678bf10932 0x4036897b0d76 0x2422017c0410022))))) (q (q (q (q (w 0xbc24c85e901be 0x44000897b17e2 0x25c4000c06d0082 0xbc04e87b4805f) (w 0x44868011009e 0x2c7a008c0590003 0x1b2c0d2402f8bae 0x4c177805106ee)) (q (w 0xf4468885c480b3 0x19042d3804f00b2 0x402080510022 0x100c28c40598026) (w 0x169c033841d0fda 0x1f5c6b085fe80db 0x171c45c809d9baa 0xd742d380590baa))) (q (q (w 0x1aec36585e300da 0x1440088e8f0c82 0x4177804f0082 0x1a642e340598026) (w 0x126428b84d3013a 0x1b46668dd700b2 0x3a3c2f182ef009e 0x190435d86cb0b4e)) (q (w 0x10400980510022 0x18fc33940018002 0x1062b28bbc8023 0x242400085530fc1) (w 0x7b42c984d0809f 0x126400085530a2e 0x27677e8a8480b3 0x8a40ba8c6706dd)))) (q (q (q (w 0x1660748058814f 0xa0a05bc04f0f69 0x3b6a069cd0f0342 0x26c42340df808a) (w 0x2f7c1d5827f19f2 0x37c28f84a312de 0x267437c8cfd1be2 0x202440a8a2d1702)) (q (w 0x27e434a880b1022 0x25bc47989491236 0x1b34009804f1276 0xccc69b84450da2) (w 0x192c00085530d8a 0x26c65840df816e 0x217c4248703108e 0xd8c60840e59116))) (q (q (w 0x39467f83a10cc2 0x212435883130622 0x1143d58cf91116 0x202c52d8a2d088a) (w 0x20244ce88111702 0x396009893b0d1a 0x154c072826b11e5 0x246c5ef89490002)) (q (w 0x4366896f0da2 0x2ec45758d368207 0x2764081829513f2 0x37c4b3868d1022) (w 0x1b440278553016e 0x25c47240b78002 0x25e02488cd113e 0x242205bc0b71211)))))) (q (q (q (q (q (w 0x1afa02cc0b700b2 0x2f7c07240b786a6 0x25244b3896f0546 0x154c05b88f31f82) (w 0x22a402483770002 0x246a06fc059009e 0x42a980df10da 0x118470d40df80b2)) (q (w 0x2a1435d804913d6 0x154c45480df0932 0x13e02c804f0002 0x2422020c0410091) (w 0x1982027c971009e 0x29c45b40598ffa 0xf4426185d90892 0x374c43585c70772))) (q (q (w 0x5c46498ff51ad6 0x34c13e89c90136 0x2e044ce8a8d0df2 0x1a444088809102a) (w 0xccc2d386410ae6 0xa8c00085531d1e 0x1b3442a88fb1202 0x2394000804f0da2)) (q (w 0x3ac2053c04f10aa 0x164c28b8ccd15be 0x267413f809313f6 0x1a544058809152e) (w 0xccc2d386d111fa 0x263c47f82a31d1e 0x4c00085530932 0x4368885511f6)))) (q (q (q (w 0x13c42a80a711ca 0x436688551216 0x14b438140a7809e 0x3f640668b3b02ba) (w 0x17dc261898b1502 0x15cc19b83350672 0x282c4058a5b152e 0x2a34437883910a6)) (q (w 0x20444ec89011012 0x241c47f82a30d1e 0xf0c2fb84c2819b 0x9fc608817f0136) (w 0x241c50580cd04fa 0x20e4429886f1202 0x267440889d90ae6 0xa8c3478809151a))) (q (q (w 0xf4a066c8e511f6 0x44fd8a1d09c6 0x9fc19983f881a7 0x20244ce82a30126) (w 0x33406982a30d1e 0x4c00086d110aa 0x4368885511f6 0x29c485885511ca)) (q (w 0x4366804f10aa 0x3a3c1ac8066814f 0x16e4102876c80cf 0x192402481111416) (w 0x214c19986c50c46 0x2a3440889d910de 0x277206fc68d1012 0x1ab405240e58c92))))) (q (q (q (q (w 0x33f450580530c1e 0x44443788531072 0x2a344058a2d0092 0x2e0440a86f91012) (w 0x14e346881113b2 0x14c15782bb012d 0x12406f8e7f0c46 0x9dc47f8901120e)) (q (w 0x203400980e500ce 0x42a9804f014e 0x34c058804880a7 0x42a980e500ce) (w 0x1b4402988fa80cf 0x29c0338001101a 0x29c406890b009e 0x14e00086cd009e))) (q (q (w 0x10740008553204d 0x34f4036835c80cf 0x19c02280010aa6 0x26ac67a406d808e) (w 0x70401082891c8a 0x22dc11082cd0392 0x3acc0ac8071026a 0x98473c8c2906d6)) (q (w 0x1074466830f04be 0x191c69e835d0666 0x11c03380450aa6 0x4c00080530da2) (w 0x3bcc08b4097809e 0x147447e805f037a 0x1a0c5ca81590a2a 0x1b346e981d30b5e)))) (q (q (q (w 0x34f41ae8aa5083a 0x11c02285530c8e 0x19c47f80010da2 0xabc04b40a58026) (w 0x2a7437c80a5119a 0x1a344058815152e 0x1b34368806d0202 0x14c03380010aa6)) (q (w 0x436888fb009e 0x242c027805300ce 0x4366805300ce 0x138c6a94053809e) (w 0x4a44fd8a1d0a3a 0x2a1404e8049025a 0x1b600085530932 0x122020cdc10081))) (q (q (w 0x1040668dbb1a06 0x154c5d1885500da 0x13c02980130002 0x2154280890a8083) (w 0x14c02080010aa6 0x154c0298dbd009e 0x13a020c04f0002 0x14e020890d10aa)) (q (w 0x10402980671219 0x364c4844041809e 0x104009805105de 0x44c13f40018002) (w 0x1ddc40e4013822a 0x238c1da88b10ec6 0x256c043833e8083 0x256c19f890e809f))))))) (q (q (q (q (q (q (w 0x13dc71180d880a7 0xf32033c08f05ba 0x9ba036c09f028e 0x23e16f824f1a86) (w 0x25e4bc8d0d129d 0x25a04ec093163e 0x24c04e838b13b6 0x11c1eb40978772)) (q (w 0x71c050809d8326 0x28c16f8021012e 0x392c7438036812f 0x10442078149086e) (w 0x29616f80210e5a 0x8d40e38aaf0719 0x64a053c0470086 0x29c0e3838d0512))) (q (q (w 0x6741f78dce814f 0x2c64a089791e4a 0x19ec0e3821b0325 0x10f403480b10482) (w 0x10341ce832b087e 0x202c54b80e280d3 0x1a2058c9790d1a 0x2c42ef8487012e)) (q (w 0x13fc16f80210142 0x56427a80c509f6 0xf7c715867a80d3 0x1a424385a900da) (w 0x2efc0538e4b064e 0xb7c01082410bbe 0x2c2034c0c7018a 0x1a627f806902b2)))) (q (q (q (w 0x3140348d4304e9 0x373c79c406985be 0x256204bc80b14b6 0x25e04b80a78d1a) (w 0x2aba066c0010bbe 0x27cc6c189fd069a 0x33404b82410d9e 0x13ec27f83090636)) (q (w 0x416f80c709ea 0xb7c06284e100d2 0x38a404f804880d3 0x31416f84e0812f) (w 0x39740598908818f 0xd3409782f68167 0x17640e381890166 0x8d40d480968167))) (q (q (w 0x84063831b0166 0x25e03485d905be 0xdd41c38cdb1211 0x25c13a8bbf0636) (w 0x1a42ec80c505be 0x1032034c0c5011e 0x71a047c3cb08f6 0x2fca04bc189046a)) (q (w 0x1241e580a5011a 0x842ec8097013e 0x27204fc06905be 0x8d40e381870146) (w 0x29404f82df0042 0x1b04058409d80d2 0x71c120838b06fa 0x284106819302b2))))) (q (q (q (q (w 0x2740248c0108ca 0x17439680a51512 0x27c03482df0042 0x51c02e872c813b) (w 0x27603482df013a 0x72052cdcf0949 0x2f8c2c1401d8002 0x34341dc8dcf1a8e)) (q (w 0x204c378880b145a 0x32ac4ac89430d1a 0x36b409a814d126a 0x1a404982df0042) (w 0x27c04e85e1003a 0x10f412786b4813b 0x23424b84b9106a 0x1a60518069013a))) (q (q (w 0x2762b680010ae1 0x27e0b4823b177d 0x352051c6011211 0x1a416f802100fe) (w 0x28b405289348163 0x2964ac868d1016 0x2ce16f80210d25 0x202c51685230949)) (q (w 0x25044bc89650d1a 0x13ec27f80a50002 0xf32052c0b109ea 0x1a416f80890292) (w 0x31603f80ce8113 0x31e4ad8a4d1205 0x385c024864708f9 0xc6c17f82750d8a)))) (q (q (q (w 0x3ac2a2895b0686 0x1bc46e780c70afe 0x32ac4ac868d1026 0x2ca066c24f003a) (w 0x29dc70b86bf0716 0x15144ad83430636 0x1bc4063857f01d6 0x25646e7868d1026)) (q (w 0x51c066824f1956 0x13d404483cd026a 0x2c427f84fb00d2 0x31e16f80a500e2) (w 0x127403780e9121d 0x93c03480c70002 0x27a052c0a500e2 0x9ba04fc0a50bb2))) (q (q (w 0x1fc27040c7870a 0x192c12140cd85be 0x25c03f806d0092 0x8405285d905be) (w 0x33418d8d610146 0x13421f80c7038e 0x1241e683cb011e 0x13ec127807f00da)) (q (w 0x8416f85d9012e 0x27c01b8069014a 0x13605884f50112 0x23c31c843f0cf5) (w 0x51c062406d890e 0x134120806d0092 0x176404b809f006e 0x840348089014a)))))) (q (q (q (q (q (w 0x4bc04e404d85be 0x169c2eb848a80d3 0x2262eb86a280db 0x28d2047c6d51525) (w 0x25e24f84f71976 0x330204fc4970971 0x327c4f640a38f72 0x124c25c805d014b)) (q (w 0x137c24980a48163 0x3167978036814b 0x31e490805711c5 0x33603887770e0a) (w 0xa541708071018d 0x1c0a067c4df0d4e 0x11b42948339112e 0x16042bf8337066a))) (q (q (w 0xc3c0a0881d1856 0x24c445888e311f2 0x219444a892112ca 0xa5417080cd109e) (w 0x1d644e584df0d4e 0x336067875b0de2 0x3342a2805d13d9 0x33e77484b8819b)) (q (w 0x137c24980cd096e 0x32e46e28300819b 0x3660c3888c81a7 0x28aa06fc05d0149) (w 0x139435040e38bba 0x18e473840eb8da6 0x44e5a489428207 0x172c2ad821906b9)))) (q (q (q (w 0x243c31b89e90d7a 0x173c36985951412 0x2f640c785ca822f 0x45c4b985cf0c6e) (w 0x1b4c58f8595186a 0x11c08141178b9e 0x13e408b83d11cc2 0x2c7c50480eb0d42)) (q (w 0x256a075c5cf0da6 0x46e7410385de 0x476075811780a6 0x48e10884370765) (w 0x47428f8d0b12b5 0xd45d789328287 0x99c0a18d770246 0x173c50486a304d2))) (q (q (w 0x48e08e84f301d6 0x474091869d0f95 0x7dc5e6863a8247 0x2ca20a1c16b03de) (w 0x1a0c0b580350766 0x13cc2e7851f0286 0x12aa0a1c11d09be 0x48c0a1890f009e)) (q (w 0x48c7b8895a8247 0x1c0a091c51f023a 0x1ddc62a88971962 0x1ca454b83e3133a) (w 0x304393872b0e4a 0x250c00c81410132 0x21fc4538915117e 0x299442d884311da))))) (q (q (q (q (w 0x434585290a4e 0xd5c22c809c8287 0x297c0a3c9e91ce2 0x30c40a1890517b2) (w 0x2f1c31b829505ba 0x474091845b0d8e 0x48e07585cf1412 0x243c2b584951489)) (q (w 0x1e465585231282 0x50e5f480eb0246 0x5260918079121d 0x13c4ad8f851a15) (w 0x17cc28f814f892e 0x5541778dce82ab 0x48c03c81430292 0x13dc08b414381d6))) (q (q (w 0x173c51580eb0286 0x137c08b41438246 0x173c0918a2b0286 0x39cc245411781d6) (w 0x48e2e7845b0496 0x4743e58117058a 0x1f2a08bc117058a 0x2cdc458411d8246)) (q (w 0x28244a7892111f2 0x22042e7845b022e 0x47608e8c8f09be 0x389c2a2814f121d) (w 0xcbc22d811d12b6 0x1e6c01285cf0f96 0x4760758cab1102 0x47608e845b00a5)))) (q (q (q (w 0x2cba091c0310a7d 0x1af20a1c7d30f72 0x1b1c31b8bd9028e 0x15fc0a188f911ca) (w 0x3ac2e78a090282 0x47416d82c5022e 0x448a4117897e 0x173c50481171242)) (q (w 0x22c400088a6822f 0x45e08b811d05ba 0x1b1c4a18ab512a9 0x25ca0a1c1170002) (w 0x253c249890f0446 0x45e08b814300a6 0x25747d5803512fd 0x243c0278ba90b4e))) (q (q (w 0x178c0298c7d12b6 0x47416d81170a8a 0x14fa027c0eb1956 0x12a47128dab087a) (w 0x3ae24984f700ce 0x45e43f80011129 0x255c4aa86311a65 0x50e00088ed122a)) (q (w 0x25b446483c10d51 0x22046ab894f1262 0x13dc1718c331a26 0x13e458141478daa) (w 0x38cc25b41498dae 0x55640d868c829f 0xd120abc5231281 0x25cc71385a70c5e))))))))) (q (q (q (q (q (q (q (q (w 0x10f45d2416d92b6 0x177437041758972 0xb9467381778d4e 0x62616d811c830f) (w 0x30d20bbc1770d49 0x177451f418d8b9e 0x65e00080528327 0x1a344058a971b5d)) (q (w 0x6960a085828343 0x36fc0d4cd8d0091 0x24d20d5c6cb1b76 0x139c1e941ad894a) (w 0x11c1af41b189a6 0x6f651285ac8373 0x71e02485591b79 0x309a0e6ce271069))) (q (q (w 0x388c09241d38586 0x49627a8c6f05b2 0x1bea0eac5a71941 0xf2c5f541d7884e) (w 0x36a4012869283bf 0x7520f2c5dd09ee 0x17120f6c18b0ba6 0x392c06241ef8bda)) (q (w 0x2dfa062c2d317f2 0xd0402441fb8262 0x7ba0fece0b042a 0x7be2d384351c0e) (w 0x169c023864306e5 0x7de0fb816a840b 0x692103c05112b5 0x24844bb81a588ea)))) (q (q (q (w 0x271c493420b92ca 0x8462538b86841b 0xc1417f812906bd 0x3c60788c688427) (w 0x856045810d096d 0x12e210bc34f1a41 0x368413484b7087a 0x29da10fc6830433)) (q (w 0x2d242634231858e 0x2a0455b8ce48467 0x2f040988048846b 0x181211bc6bb0d7a) (w 0x134c26b868308ba 0x159c3238dbf0d3a 0x84c09480650092 0x134a094c2ff060a))) (q (q (w 0xd7c2b38dbf0d3a 0x6c40fd423f808a 0xc0411f80490262 0x9cc24d805d00be) (w 0x93416281291fb6 0x6141364129836a 0x19a2094c24d0252 0x300a0c2c24d00be)) (q (w 0x7dc2678035083e 0x6c602384d502d6 0x17fc3028435083d 0x107a0dac6830932) (w 0x137c01a8c0305de 0x6d40d8816b03ee 0x1940c2827304de 0x19a417f834f043a))))) (q (q (q (q (w 0x616126804703a2 0x61409485a714f9 0x9341824129849a 0x1ba41d189a4830b) (w 0x11602281b88363 0x6d63128ff10cb5 0x1a9c35285db0dc1 0x248436a8da88373)) (q (w 0xa6c156897911f2 0x76459941f7856a 0x564387877702de 0x504187819504ae) (w 0xdc453185ba82df 0x25b411081710782 0x5bc65181c9038a 0xc3c1678895109e))) (q (q (w 0x24c40fb86550282 0xb3c3538a351c7e 0x1b54490849f0bba 0x1b4c4b285290a4e) (w 0x7b44b9416f9b52 0xce43a58b7a838b 0x313c5bb8ccb0402 0x1f4c410881d06e2)) (q (w 0xf040b787650eee 0xc3c0a081c512da 0x1a9c4908965146a 0x1b543698931004a) (w 0x21946d48e3f059e 0x2d40ca849f112a 0x5be2ee81f70caa 0x1220fbc2550cd1)))) (q (q (q (w 0x119c04e41fb8ab6 0x7ee2ac81fa847f 0x692121c5590091 0x340c12142498dee) (w 0x44644243908a 0x9440a5824484cf 0x52c0f382fe8297 0x19da0a5c251071a)) (q (w 0x90a0f3c67b070e 0x10c0a840118022 0x9163658ae682a3 0x2b6a134c2db04dd) (w 0x19c2135c3c106ca 0x159c6f642858c8e 0x25540008972850f 0x232460e89308513))) (q (q (w 0x345a147c92112ca 0x39ba166c4f705ca 0x1b8216cca8306fe 0x30c435382df85c2) (w 0x137c07142e989be 0x794023883e85db 0x355c36a824109e6 0x6e217bc5dd05c2)) (q (w 0x23466f430389e6 0x3a4c1d780fc864b 0x125471384b3096e 0x4c4129808281fb) (w 0x13ac4c283cf185a 0x20e24d82d1100e 0x36ac075859716dd 0x255a075c2dd09d6)))))) (q (q (q (q (q (w 0xd0c1c843278002 0x20cc04581528653 0x22e14680d701aa 0x318206ac32712ed) (w 0x30ba06bc1790532 0x2a405241538532 0x124c0758b588153 0x124321883c81d7)) (q (w 0x55c4b243278aa2 0x1af432481fa82af 0x71a195c6c90d7e 0x1b24195835706aa) (w 0xcae7408bd4838f 0x90e3688dc10485 0x11c021809d01c9 0xcb63208b4681cb))) (q (q (w 0x85a0e9c24b03a5 0x12540e6421784a2 0x5b60b6890e839b 0x3052092c04d0249) (w 0x148c0aa433f849e 0x5ee7ef817a868b 0x6c21a6c3db0945 0xd3e2d785ad02be)) (q (w 0x2b4a1acc0011205 0xb1c1c7435b8a5a 0x48473542c78692 0xd2455f82c713fa) (w 0x38e2090c2410d9e 0xce209dc6fb0276 0x21f2163c4510406 0xd64487435d885a)))) (q (q (q (w 0xd9627b86a686b3 0x2921b9c6c71b51 0x94c03640af815e 0xdd62798c1280db) (w 0x1f321bbc4ef1a51 0xdee312865710e6 0x15f42bf842915ed 0x29dc032899086fb)) (q (w 0x2b9a1c0c2bf067a 0x36921c2c6cf0c6e 0x47608e824b182a 0xe1e231845d0a29) (w 0x6a66d882870351 0x3321c5c01d0ced 0x3362ee82ed0802 0x1b1c5ec82870655))) (q (q (w 0xcae31e8bd4850f 0x2e64699846700d1 0x1b5416581510522 0x175c55d41518b9e) (w 0xd640e38288871b 0x1aec1aa81fa838f 0x87417c43938d7a 0xe56313841685f3)) (q (w 0x153c42e853100a1 0xe5e27281c712b6 0xe6e0e3853112b5 0xe6e1cd8087192d) (w 0xe8602e83b30971 0x124c06f85bf1965 0x139464c43a39862 0xe8e61883a30926))))) (q (q (q (q (w 0x28c41d8c1c712b5 0x27ec4ad43a38746 0x13940e38c9700ba 0x14ec1d089ec876b) (w 0x13941d183b50b0e 0x1b1c4ad43a38926 0x1af41aa8e80876b 0x379433d43c38d76)) (q (w 0x14dc5a743cb8876 0xf3624a8ff90836 0xbba1e7c3c117ed 0x80c37543d79716) (w 0x76e32d866103b6 0x27521f5c0711365 0x117c02443ed81ce 0xfb433485170a36))) (q (q (w 0x82e105893087db 0x333c024878b0861 0x1bbc07482170a36 0xc921f7c4951776) (w 0x19e16e84f700ce 0x2e92192c2d71429 0x33e24984df019e 0x23e21f8c25507ad)) (q (w 0xd921f9c94f14ea 0x1c458443f985a2 0x1bc406183e9034a 0x50423a8a950f2e) (w 0x13321f4c2b70032 0xfee0238043013a 0x1fa21f4c3e91009 0x2c444b243ff82a6)))) (q (q (q (w 0x1b4c6ae440192ee 0x101e1eb895a8807 0x3452204c2571dd5 0x23240b18609159a) (w 0x356436b892112ee 0x101a201c40311f2 0x169c4718359049a 0xf5a201c4030512)) (q (w 0x100c487895b04a2 0x10241ebc2890b4e 0x100c64e82068807 0x100e6ad85db07ae) (w 0xaac4bb86091d75 0x100c203c8c91242 0x2d8a201cd5b0bb6 0x205c10fc24d043e))) (q (q (w 0x56448786a5040e 0x25dc490829f046a 0x25b455188f902f2 0x238c1eb84f91192) (w 0x10266ad85db0806 0x238c20484f91541 0x3df402844038806 0x1b4c20388e312b6)) (q (w 0xf5e1eb84030dae 0x188c3228a4f12d9 0x1244fb81d10ca6 0x253c2d68f6b0fb6) (w 0x311c1d1839d1916 0xbbc24a85311eb2 0xa24498890f12b6 0x23e2177c3d70c12))))))) (q (q (q (q (q (q (w 0x22c21d1c94f007e 0x23e44988c0b007e 0xddc1eb83968807 0x1026177897700a6) (w 0x256a206ca990b61 0x64206839d188e 0x25b44a783c102c6 0x3452206c97706ee)) (q (w 0x2e3c49087e9153a 0x22c458b88f90806 0x10244a783c1081a 0x25b436988e302c6) (w 0xbbc4bb805306ee 0x100e1eb89311192 0x2d7c45883970745 0x13bc4b684031546))) (q (q (w 0x25dc369805306ee 0x23241eb893105de 0x3684094897285df 0x31dc0584377921e) (w 0x137c6478a59072f 0x2ecc1ff8b8e87af 0xddc47183d705ce 0x232447c849309be)) (q (w 0x15145a542e78772 0x1c405f809309a6 0x1c543ea83b30972 0x11d41f3879907c6) (w 0x25941dc82e712ee 0x137c498801905de 0x22c447c82a50926 0xe8426a42e79192)))) (q (q (q (w 0x22121bbc49309be 0xb9e1bb82e70a3e 0x2e94645893f12b5 0xe86249851f1b2a) (w 0x15145d98b4b12ed 0x24c0a084d31242 0x1c543ea80bf0186 0x1e641f1807101be)) (q (w 0xe7421e83e5174a 0x137c4b289311162 0x256a1ebc3b90926 0xe841eb8d950a6e) (w 0xa94498801905de 0xb9c46488b111f2 0x135402e81748743 0x124c26f82e70742))) (q (q (w 0x5d626f80b080bb 0x94e12989b50511 0x5d602e849302ea 0x94e02e849304a5) (w 0xade0a082b70181 0xb2c76585e714b1 0x1e6438a82b71242 0x94c052809307ca)) (q (w 0x25941dc8175073a 0x24c4458801905de 0x5d602e84df1192 0x169c129cbbb121d) (w 0x3b2c52c82890bce 0xb2e24984df0596 0xb9e4b2836912ed 0x36541b4cc8b1a01))))) (q (q (q (q (w 0x1f4c2bf851f12b6 0x24840a082b70e52 0x390404985450596 0x124c02e817509aa) (w 0x64177896509be 0x14c46489311162 0x5d624f805280bb 0x2e3c18783dd13bd)) (q (w 0x1d0c3f4892101ae 0x3540b18153028e 0x13ac498896d1d36 0x232447c82990926) (w 0x5d44a080eb11c6 0x3c22075c02700ba 0x3ac0ba89410926 0x20c05440eb921e))) (q (q (w 0x1740ba894101d6 0x1b542f383f880bb 0x12541294083982e 0xa2404185a712b6) (w 0x944050808a8107 0xbbc27b8083121e 0x9e02982d1004e 0x3bac2d383f112b5)) (q (w 0x9c0298b5f121e 0x1b5435240838512 0x2af2045c4f705c6 0x12cc0b6896d02f2) (w 0x256c4ef8495073a 0xc3c68a875913b2 0x20c0b1808b1242 0x14c27b8b5f11c6)))) (q (q (q (w 0x174464802711f2 0x24841f4828e804f 0x20e49889651192 0x18240b187e30b5d) (w 0x25b42d383f08117 0xd640458797117a 0x22e4b2897712b6 0xee41e0818d12d9)) (q (w 0x3ae128890e8153 0x68c3a0899d07e6 0x173c34481d502e2 0x24c400c805d0b4e) (w 0x58c01388b10562 0x4dc0b941479192 0xfbc4fb851f0b76 0x2d741d1890f0fb6))) (q (q (w 0x213c24a814712da 0x22c05482b1112a 0xeec62a86f1152a 0x253c17789650f2e) (w 0x9c458801900ba 0x4de4ad89311192 0x1744a78adb12d9 0xf2c2ff41479262)) (q (w 0x169c2e7862f0912 0x22c45fb88f9028e 0x1744a780a9004e 0x95450c41479262) (w 0x3041ac80710126 0x31f44ad85790186 0x11ac09b8607028e 0x2a543cb870d07ce)))))) (q (q (q (q (q (w 0x2a4158801912ca 0xbbc01388b10116 0x24c402e894f1192 0xc3c69880048153) (w 0x1c1c385874f045e 0x2d740ff86130c2a 0x353c0d381a304ca 0x2a43f187490eb6)) (q (w 0x21940b1808b0caa 0x253c1778895109e 0xac4498801900ba 0xa2446480271162) (w 0x16013825701fe 0x24c44b68b070745 0x238c46480271162 0x20a00cc05d000a))) (q (q (w 0x13c4bb860918fa 0x9c45880530032 0x66177800511c6 0x256c24a8ba9121d) (w 0x20e02982890b4e 0x253c45e811d12ed 0x25b41d1896505ae 0x9c00c88b10106)) (q (w 0x232449882ef00ba 0x27fa045c00511c6 0x27dc55e8171067e 0x25b41d1808b0f1e) (w 0x238c00c82d70106 0x17401388b1000a 0x2d6a002c8c91262 0x660bc8099054a)))) (q (q (q (w 0x404724831b2041 0xa244ad80190a8a 0x13cc4a782d70d4e 0x22c458388f9040e) (w 0x6600288c912da 0x644878f7b00a5 0x256c3a8890e8033 0x6600c80278512)) (q (w 0xbbc162830300a5 0x4ea02ec019000a 0x1fec3b981610c4e 0x18243b582350fce) (w 0x26414f81790452 0x84c0df8e268117 0xe1c2328da103e6 0x10441d78047008a))) (q (q (w 0x12542798cc3170e 0x7a2022c5db00a2 0xbfc18080fd0396 0x41c2c140a99fc6) (w 0x1d9c54a86f1091a 0x368405483330506 0x11423584870902 0x1254487808b12ee)) (q (w 0x2644ad805109e6 0x219401188b10282 0x141778965109e 0x23e414f896d02f2) (w 0x6449088c900ba 0x299c6634045929e 0xb7402881cd011a 0x12e41d78da080bb))))) (q (q (q (q (w 0x256a045c08d198e 0x116002804500ba 0x17627382dd0371 0xa2424982190251) (w 0x11402e84e70372 0x81c17780050032 0x66041824f121e 0x40c24b8ea70511)) (q (w 0x14dc1f7404586b2 0x256c1ac8e9b202e 0x23c1448977008a 0x1400c805309e6) (w 0x6420388e280bb 0xee4207408380ba 0x276406b8b8f002e 0x277c3ac839d14da))) (q (q (w 0x23240b188f91a2a 0x12200bc30f12da 0x1204069821706a2 0x94404f841300be) (w 0x23c1ce8a26811f 0xc3c27982ab02c6 0x243c2ed88e31242 0x5c1fc80230512)) (q (w 0x17449080830bb6 0x238c022805309e6 0x1600288c90032 0x5e24e810900dd) (w 0x25b200cc60919dd 0x147c20240458bb2 0x22c40a0820b05ce 0x2594471824d03ba)))) (q (q (q (w 0x1760ac83d91242 0x31040af85291345 0x182444a884f10ca 0xe9c1e3805d044e) (w 0x243c05c8bef073e 0x18244ad8b0f051e 0x202c52d83d91242 0x204c37888111702)) (q (w 0x25e44b289770d1a 0x20e28f84bc80bb 0x35f2047cadd12f1 0x7c1d686fb0aea) (w 0x30c38387010f0e 0x5044a78071112e 0x22c464084bb0576 0x24c444a884f1fa6))) (q (q (w 0x14a4291851f073a 0x219a04fc4950a4e 0x20745e5837118a6 0x137403e894f0282) (w 0x1c7c038801f097a 0x332438381af0e02 0x238c7ae830f0032 0x148c2948527013e)) (q (w 0x213c432851f02ae 0x2a5c4988965112a 0x2a344088b811016 0x204c3788a951012) (w 0x248434688150df2 0x219c7f94019873a 0x1094724811b006a 0x160c2a28449017a)))))))) (q (q (q (q (q (w 0xa540a08b3900e2 0x3f4c13688b104e6 0xe7444a884f10ca 0x3d8c252409f849a) (w 0xc4c126809f1282 0x25cc0ac88e30612 0x6458d8c410d62 0x1be4487895b011e)) (q (w 0x296c5c08a950de2 0x20444098815145a 0x25e44b2868d1016 0x1744988dc91242) (w 0x287c330401992ee 0x15d47fe405d8d1a 0x149c38381db0f0e 0x22c40228bbe811f))) (q (q (w 0x2ffc061823b106e 0x15142a485791c92 0x1e1c00f83ad1afa 0x219438381db0e02) (w 0x2e041b08895109e 0x5640ca83d9093e 0xb1c1018e84808b 0x182c215805d0a92)) (q (w 0x97412c8045084a 0x21942d6808f0d62 0x243c4ad8b8106c2 0xf6458d8165032a) (w 0x213c44a8609093e 0xc5c29486b0808b 0x9c022894e80bb 0x2c6c0b188c912e6)))) (q (q (q (w 0x238c02e8a9712f2 0x25944bb860914b6 0x202454688111016 0x3a5c40986f1152a) (w 0x87c52e40278032 0xf1c0ac890f0e32 0x662022c49509ba 0x232447c83f30132)) (q (w 0xa5416982bf00e2 0xc6c126871904e6 0x23e0ac894f121e 0x16b41ce8fd31162) (w 0x114304895b078e 0x267454b8979004e 0x256c4098a951012 0x25dc00c8e971016))) (q (q (w 0x11242a480f0804f 0x2aac3588583011e 0x16b41ce85070a3e 0xd84432894f078e) (w 0x2a54404899d152e 0x256c24a88130de2 0x80c23a880b14b6 0x24c42008965161e)) (q (w 0x20445c08979004e 0x25dc30480191d2e 0x30c09e8d62808b 0xb4c03888c90336) (w 0x93438c8273052a 0x56444a88650636 0xe7c71288b1121e 0xf1c2d68b0b073a))))) (q (q (q (w 0x2a5c02289770c12 0x2c3c4058813152a 0x25e4013893112ca 0x6474b88111702) (w 0x76a022c9770c12 0x1741e38d7f1616 0x24c423a804511c6 0x259444a884f004e)) (q (w 0x2a5c304897906c2 0x20445c0880b14b6 0x9e4bb80191d2e 0x784252859f0ce9) (w 0x55c1a28b1b06ba 0x2a5c51680271282 0x213c3048e971016 0x25e44bb8965112a))) (q (w 0x334200cc01906c2 0x174c00e402798e6 0x23e07389ce808b 0x1b8404fd017121d) (w 0xb3c29b85310d46 0x2a600080050512 0x4002806d00a1 0x36c2890152))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,2089179),(2,17047691432),(4,479136183784248837468421668702466146140181),(6,2256099855298882340245098690839372538149239665133755695110),(8,9445881516150522126519),(9,1396146674501689375),(10,855784546662342809),(11,8080525182481428856982),(12,139654621692128),(13,145138219417609),(14,136355080093915),(15,145140367032329),(17,11275534473),(18,13423018121),(19,56494157425061141414898970920992423940),(20,1117025214377189577),(21,15906611389),(22,96721112662291393035018265),(23,1153058409308135593),(27,13691617436),(29,14942214005766452543494),(30,1148554808472903833),(31,3800421132487614603289),(32,5152261932677104735372895576375356),(34,1117025214377189545),(36,13825851550),(37,1787957641247653909),(38,905329640121639065),(39,136905372786869),(40,136904634491092),(41,17047691476),(42,8120729636),(43,1387144423116546068),(44,1873559574641508400),(45,1044962122311262411),(46,1711427238538682397),(48,812161209585428508590482178112),(51,75263897371727973898723464),(52,1008928926440472727),(53,15237474523479364001817),(54,9187559540176107298999),(60,1148554810351853737),(61,1243022086335823893),(62,1243039678521868309),(65,972894630654935133),(66,14499375053308271304738),(68,1153058409308160169),(69,4381527900321518346729673752723609),(71,8080543202379509940383),(72,1121525515335098537),(75,9372067505062973726743),(78,1008928926440472734),(79,9372004455767099318455),(81,15532622428658716827673),(82,9187514494833447731350),(83,25234964698),(85,77078171643962242459238590),(86,812149118703527018417911021620),(87,9187514494833447731383),(88,75264118746180303827042500),(89,4706088541220902511881684694409369),(91,1153061707239088311),(92,8121098308),(93,15089787958356128956422),(98,7859231815839272812713),(99,11364338369275632222228),(101,1058466873409659034),(102,5152348606313134148576962541961385),(103,1121514519011066004),(104,11437445232199427612719),(106,1966192),(108,9408708772937214582953),(109,72846451605920278902071469),(111,9187514494833447731349),(113,1121528812863398057),(114,9408897946663968497839),(117,17047150771),(119,1148520721666203687),(121,96717496956335008839499805),(124,186922681475101),(125,1819515829558558766),(128,1049465171914481850),(130,1612350795918270511),(135,1661872247864344584),(137,981902378725998615),(139,17),(143,9187406393047214530718),(144,631422266081186361973753061528),(145,1008927827197264045),(146,67708074105653341940162713),(147,842270998262964375),(153,75264118629071318339141782),(161,140195249258550),(162,10625756950164884652056),(164,1121520015763841193),(165,4868256207162478308274349630881952),(167,990910679572709462),(168,42374193282393029844395479020101501080),(170,66527701991484),(171,139653010849885),(179,10773132750418941878306),(183,628948804481534201180170133529),(187,76775977033002736623747241),(189,487303126865505672410533518177031822639108),(192,10846928735012546469922),(193,10847144907794660253730),(194,846779546430947482),(195,76775977033002736623624345),(196,1121528813870031017),(201,9187564022331767832712),(203,16711901396),(206,66526628192324),(207,6678523088336269287572),(208,11073953905),(210,106389641527147772022104089),(212,9445881520549642559681),(213,1148554809949479105),(214,1531343734301229076),(215,544971292798263316),(216,973041726472163864691983040516),(217,1153058409375244441),(218,13578415989046484197455),(219,7010609527555859218597),(222,20737523780),(226,1144046812006899881),(227,17114800353),(233,968378385771700377),(235,111225344855146434646253609),(237,500914421643760210727410191128293347033092),(238,7859128224800700661913),(239,8892402627248079364297),(242,348490520837040024583248503992748384567465),(243,72846562344937562891100349),(245,71939757254704160971374748),(246,1085496718316200105),(247,8744815164409612288203),(251,103366643802266),(253,140202833862830),(254,927847638929604779),(258,8671010159970422833324),(259,139654688719060),(262,1531343733495922773),(264,39881545962095649446259689018793468040),(266,7969952822024561991833),(267,1058448729051619482),(271,68614510215939585574609060),(273,1058472920119468213),(277,11215908654132681343016),(278,11216124826914795126824),(280,869297544702009494),(281,12618554831201859461190),(283,9445881516151394648251),(284,1544788004810915872),(287,1076483471210889374),(289,1148547112696815799),(290,1148554810150625467),(291,4868352778877179779426981237825672),(292,279807093454708258716827123737),(307,14698217512),(308,9187325324955051434132),(309,463922444504735782),(316,3473529),(317,136905372475561),(322,140203773485214),(323,1148554810352132283),(324,234),(328,631424684154186520116147323030),(355,117572131562575955409108998),(356,869295345343127705),(358,1121523315103834265),(364,5213153742139295070122232398553224),(367,77682855977757632571580585),(371,106394844153063874006425632),(372,628948804444726303968747757737),(374,9187564034429348651177),(378,767590531287203668070379274278),(379,616566986126437288467179774121),(380,131405465510039),(381,1121513418693976233),(389,96725429056287803458363437),(396,188186231035228624215785734148),(398,1058466321908850861),(401,112712828297396),(402,1148554809747972277),(403,71032952232065437472727198),(404,77380661164111953778901152),(405,77380661380312775788028078),(406,1148547663124029642),(407,72846340749793457857699976),(412,14351918195407746891782),(418,544994935049986108),(419,1153058407294771353),(422,12544200348022893781063),(423,7971868420186030350007576702271492),(428,186),(429,544982287914344473),(434,1121523864859771033),(436,8117553799512148476101),(441,1148554810351870121),(442,1153058409308397769),(443,9187446939738921566406),(444,72846562344924367744917689),(445,32154296164487064914356187696188737569495300751364),(446,3925079534172163425279748343569838729288794116),(448,106115422937269),(450,1148550411634352315),(452,3219781),(453,633900262407333437754310353104),(454,9187550532427431993513),(457,1153061708313141435),(458,118478899786350502980222982),(459,5050896940888777512443020198871239),(461,1121520016703529141),(470,11953868503918762827842),(472,16711950554),(474,141303956250842),(475,122060489081019),(481,1153061708313059515),(483,8121098276),(486,8670956120072623972533),(487,103366958029716177233043481),(495,132507057873052),(497,3481929),(501,229258174365781),(502,66499000698568177784078490),(503,8670960626972329730231),(506,71939794188723605458084010),(507,1116998272919437369),(508,1121523864859762841),(509,9408879932265459048623),(510,102765631471777042886525013),(533,1585320401457225797),(534,23891517517),(536,71032767728592055201939643),(550,1121515067961319577),(553,126941269766614630185648198),(554,7010587006259187359894),(557,1148554810352263352),(571,12396644407632502292552),(572,12396716465226540220488),(582,84628386433223247282774036),(584,1080987069898653896),(596,1121516718034165913),(632,8302025742199402438809),(647,8080592741425252499626),(656,186923486978125),(658,3925083617560566476542217004375316941005750293),(665,1121523314298626201),(670,8301994215350193037460),(672,59380138156105),(677,58491711542886981463817855311657820185),(693,1144037465621479638),(695,1144037465621446831),(708,1153058408100339881),(710,34156213174254880730775625),(714,1153058409375260853),(719,544997683829055541),(720,12101482991104444407878),(721,128107803115717),(722,11437526295343385714710),(729,1148554809680863401),(740,566248636092622488998591976605337516032004),(760,19647332217234683332919318),(761,1121499123700572329),(766,70428046546351661575192776),(779,1153058408234557609),(782,1004406083547447455),(784,1153058408100077721),(794,972894631594852505),(807,1121514518205628585),(809,1071985917353828522),(815,1013430327178862740),(823,8781708649257825427661),(825,1153061708312797359),(832,96717644530288698296041501),(842,206716306726967),(877,986403780672307295),(886,14794631044877875544068),(887,122060556427451),(888,3514721),(889,136902687924377),(892,3547457),(893,13577312604387119996969),(896,3252489),(897,14315015698961427202052),(898,3449141),(899,14610163604140780027908),(900,14794640053176776130566),(901,14942204997467551956996),(904,1582216129875072045039775274549252),(905,14610172612439680614406),(907,3186983),(908,869297544769216676),(909,1747442836787363861),(911,3252501),(916,3449113),(919,3219749),(920,995401083450245292),(924,1541591888941272553707278082113540),(925,3219805),(926,3252519),(927,3350823),(931,113262651236539),(938,11437373172956055117849),(939,62128581681225),(942,3547445),(943,71939757236704607144108230),(945,3449143),(948,3547447),(952,96717644530287597978984473),(959,1071985919098699949),(960,1121523314298650777),(961,8523265061247782371497),(962,1396146674501820463),(963,3252549),(965,120960977461407),(966,3984911086824800559124),(968,34155954870292205582065737),(970,3121273),(971,3514697),(973,1121523315104096440),(977,139652675313857),(978,1481740908562669641),(982,3449173),(988,3449175),(991,13577312605488510672943),(993,237712598167494355054963589124),(1007,28254445676),(1013,3449191),(1016,11363577188362450542617),(1018,8855509141299683492042),(1031,8265136757100646998196),(1035,15168348341),(1038,96717644530288698296016921),(1039,11437274093764252966934),(1046,1657386792661819437),(1050,8117526774615043907737),(1051,1914091971288031279),(1056,8707921672961711882405),(1075,18776927656597554358921924727409786884),(1077,13909331456075047043101),(1078,1153061707239137467),(1083,67405768890801585246396594),(1084,842274297670394025),(1092,13135072689511304691820),(1096,33551454981403058062360582),(1097,195720317820963),(1099,13135522968099845677088),(1104,9445854494552153727129),(1106,12986944724889504055327),(1110,1612349146651091011),(1120,96718234826095758131191840),(1122,96718234970215893875105817),(1140,1121514518205505689),(1164,29319919505400516070268953),(1169,70125077064037075755761816),(1172,1008922878186094661),(1200,1121528813467664553),(1216,7859141737249454194841),(1220,14462598659850004201478),(1221,255041944849009797557095890948),(1226,34156213174254881401921609),(1230,3383607),(1232,25692219556204164505796614),(1233,188186834870868059434057252868),(1234,14499483139698522718212),(1236,15033917536),(1239,15168348338),(1240,3468402264857574424644),(1243,9445881516147971907742),(1247,188026622558295),(1250,11437445230550160171049),(1251,186923151433801),(1253,3481957),(1257,1148548761293119647),(1259,122060489179290),(1260,3481959),(1270,1121518367436087446),(1275,3383655),(1279,1121496924677259414),(1280,544968544019193876),(1285,1612476689999913039),(1290,1148554809747972280),(1297,1067476271821963420),(1302,3416405),(1306,1144051209113092180),(1313,544968544019193892),(1316,1148541614467752086),(1317,869299193969549462),(1318,1148524020402397338),(1319,1612349146651091017),(1321,1153058408234655928),(1324,1121523864994226360),(1325,3416445),(1326,15168323771),(1330,981904030073552968),(1334,3481897),(1335,1121500773102297238),(1337,544996034964029478),(1339,869297544769233046),(1341,7121298996998348021926),(1344,23891681316),(1345,70126220762173494508462216),(1347,9371950397727291392174),(1348,1121515067961417897),(1350,3383639),(1352,3449209),(1354,3514649),(1355,3416421),(1358,3416373),(1359,680110070495371320),(1364,3456780219553411529659257967432839583640895492),(1367,113262516822174),(1372,1148521271623344282),(1378,8486502193434690511048),(1381,10330469444392132485142),(1383,1148554810352296158),(1389,1540287703718486089),(1396,66524212011053),(1399,69786761946038263904615441868477480964),(1401,11806208971939237896224),(1402,1540278906014588953),(1408,1148550411902787771),(1411,1121522763334852776),(1413,23891386441),(1414,13209017296739560644646),(1415,13577312604388260913200),(1416,13577312605488510935113),(1417,631422266007385875429922848921),(1418,206716306726937),(1420,66527701696548),(1421,8121057316),(1423,1153058409375244457),(1425,140754602025055),(1429,13577312605488510672937),(1431,1540282755446136857),(1432,544986138151419924),(1434,12986944728738600329241),(1435,29319919527919613718749209),(1436,4464548966684787482649),(1437,208914793332796),(1439,3800452668132514504777),(1440,1544765462204956694),(1441,1612349146650828835),(1444,981884784526155799),(1445,12987016787982040137801),(1452,1153058408234393753),(1456,5030565002197725974164590453653668),(1457,959370086871089316),(1458,140754602672239),(1464,886461786363329514319882158127),(1467,12986944727638753157151),(1468,99136086636484344456749124),(1472,3481969),(1473,103366958043226976517808153),(1478,1540314091997552710),(1482,195720653742153),(1486,229255758389321),(1487,1531274456545697812),(1488,1148554809949536449),(1490,1121517267924459668),(1491,1148554810352296126),(1492,124258908332213),(1493,202317723713616),(1496,1148520721666203814),(1500,3449189),(1504,1153061708514156719),(1505,1153058409979224233),(1508,9482495752530923241638),(1511,1121514519010992287),(1512,8523251547150365376681),(1515,34155954681119577668190214),(1516,1148554810351902895),(1517,71939757254703061325463722),(1518,227064117125142),(1525,8892402627248079315142),(1526,8781708636061336756398),(1527,139652205445189),(1533,1121515067961442473),(1535,2292152470062705267505270049783812),(1539,186923151433805),(1542,119860593279134),(1551,34155733495852522185236550),(1552,544987237797380152),(1557,1585320401457225801),(1560,1153058409375523029),(1564,544968544019193897),(1565,89463204128345290686382105),(1567,990910129817165977),(1568,1711427238203236405),(1570,3791251921785862436483225660886240854745858052),(1571,1121520016971964612),(1573,1121515618521759768),(1575,12986944724889437282336),(1579,119860995301469),(1591,7859218298442515480729),(1594,1787975233433698325),(1595,128106796474565),(1599,8117535783464169840788),(1601,12986944728736788094997),(1603,9777116656828877504516),(1606,96717644530288697490612249),(1608,229254349103172),(1610,846777897162416149),(1622,1148521271623344298),(1626,231454445838377),(1628,855786745484386458),(1635,7859159753297432559769),(1636,195720653479981),(1637,208913383825453),(1641,1032471312351318007676605169670),(1643,32644576212320437915787296),(1645,1153061708111863998),(1656,8892389116449197318345),(1660,911217564834510601242796285999),(1665,140202833617055),(1669,990912328840544404),(1674,1387144423049437220),(1675,1121523315305283753),(1686,7140240110045289810226628444880928),(1688,11363464596172608692259),(1691,1148548761762881719),(1692,7932969249239876427929),(1698,77378373745328265700458671),(1702,4543787174429467893747834472808596),(1706,1062978720179380399),(1707,1121528812863496361),(1711,84628017358724685541613588),(1712,102266125508775),(1713,22972025727563611546714118),(1716,9408879931715770310831),(1717,1148547113099509926),(1718,544968543952085028),(1722,27985281092),(1723,15906439365),(1724,995399983804268701),(1726,1540282755446251587),(1727,66527701671977),(1731,11437274093764252966950),(1738,1121517267924459716),(1740,4464621033075992174633),(1742,122610245099694),(1744,112162871140533),(1748,1153058409979240617),(1751,23892107377),(1757,1153061708111552687),(1767,123159933780061),(1776,1148554810351870127),(1784,11806425149670295011373),(1785,88255385108873683681992741),(1787,13577312605488510935119),(1795,119860459299015),(1801,2080979),(1810,968391031027835033),(1811,121510733455532),(1813,132507192090782),(1815,131406606221470),(1816,7121285486749557342374),(1818,112163139592379),(1823,1121513418693992617),(1827,71032583247640519694049452),(1829,112163139592373),(1843,1148547112495603902),(1846,1040449724778659998),(1847,1040435979809628329),(1848,633898146676441610717519790248),(1852,11806208975238511108128),(1856,140202699579566),(1858,14314961658515886014504),(1862,1022418282630906004),(1863,1148547113099706558),(1866,7859182273494592667801),(1875,129208120131771),(1880,1062978719843868847),(1886,112712828297402),(1890,8228193710663414268052),(1891,6936791021115222990996),(1894,1693493114512523444),(1896,824258248953856148),(1900,120960977551547),(1904,9371756703901859381268),(1915,1148549312391004318),(1920,123709890977964),(1921,544992183921860649),(1937,855784546461073563),(1939,846776247694688411),(1965,846777347407683748),(1966,1144019870548959289),(1970,815249400095285269),(1981,959372836052836505),(1992,104466222637210),(1994,9187469457737460916377),(1995,120409275457709),(1998,986392784616775858),(2028,23891451981),(2029,11476992165),(2034,10330856755609555116052),(2044,8670956115124821647541),(2046,846848913330968638203718336581),(2056,72846082535912671397879968),(2057,846779546632364196),(2059,8670956115125022974135),(2064,1058466321573306541)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1846902 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x14dc257809f02ed 0x1b42eb80510a62 0x400282cf0512 0x47c093806e813f) (w 0x4043af81cf01d2 0x265460f86230a8a 0x33c51a83d50782 0x147c1d9809f0972)) (q (w 0x389c24f896d1262 0x14dc2488289092a 0x182429889650bc2 0x1403685d700a2) (w 0x4075800112ee 0x5bc19788e280db 0xfe471f88b1004a 0x17740e280511c4e))) (q (q (w 0x400282cf00da 0x7d4810897280a3 0xd9401281c9121e 0x4002823d0bba) (w 0x243c1998f9680db 0x2640a085f1013f 0xb9416d88b111c6 0x9ec490806d052a)) (q (w 0x253c4b28e2711f2 0x1442988005019a 0x1774353406d8002 0x2a6000800509e6) (w 0x259425f809f0081 0x355c49088e3061e 0x14c405482e505b6 0x400280511c4e)))) (q (q (q (w 0x27b204fc06d09e6 0x389c43b8cb900ca 0xa2406d89ec817b 0x2f3c1af85f10126) (w 0x389c12a80bd0666 0x27c4a7890f0002 0xb6c45888e30282 0x2484054829505ca)) (q (w 0x1403684f31aae 0x14c44b2805111f2 0x243a036c1970002 0x940e481f52042) (w 0x389c170823b0f36 0x1414481970bae 0x11d466b409f8002 0x2c7c1ba88e31262))) (q (q (w 0x27c49086e10282 0x2594002851f0bae 0x25dc0cb86090a62 0x27e00088b100da) (w 0x2ee43b18b810019 0x1cc2378473066e 0x335c2f888211046 0x17cc4718c410f1a)) (q (w 0x144328099121e 0x504150860903b2 0x185c1cb83768133 0x26451a894f05d2) (w 0x23e400289210dc2 0x25dc4588965093e 0xddc2ae83d28133 0xb8426f864f158a))))) (q (q (q (q (w 0x14dc298809f0132 0x14403681971c4e 0x400281170a3e 0x1ffc3dc8af48153) (w 0xce43a5822b161e 0x189c3128c1f0a92 0x2f623a858d0782 0x152431382c71d09)) (q (w 0x30e2be865b0cc2 0x2f449884f317f5 0xd8417080a9129e 0x22c404f896d0132) (w 0x65428f8865022e 0x14dc002805111f2 0x14c44b28e2703b2 0x1b44bb81970c12))) (q (q (w 0x11c10840998002 0x862f080210166 0x8449884750185 0x65428f8865097e) (w 0x25b44b28977000a 0x194c31a40219242 0x23a44988b110c46 0x73c11d8021129e)) (q (w 0x2084620890f1242 0x147c08b87d30ffe 0x76424a828900a2 0x182429889651c4e) (w 0xb3425488e309ee 0x25dc00281970132 0x18d2010c00100da 0x845dc85ad073a)))) (q (q (q (w 0x13dc24a89770c12 0x403681970132 0x28b4013819c8043 0x248a013c68d1016) (w 0xb8412084f709e6 0x1a2028cd570bba 0x1b635e82910c8e 0x1af435d834b03f5)) (q (w 0x2646818ef68133 0x2663688dbb0da2 0x342a04fc21d03c9 0xf841ce895b0042) (w 0x1c44b2897708ea 0xbdc04f838e8153 0xc2405486d50482 0x1d4c3c7826304be))) (q (q (w 0xf641e0850300d6 0x22c414d800505c2 0x28d449884bf12da 0x23e4103849f09e6) (w 0x2ce12a83ec813f 0x8424a8d0b00be 0x984184890f12b6 0x2a423a83e1073a)) (q (w 0x2594002805112ee 0x1461e088b10536 0x8b423885a10349 0xec4c4874f134a) (w 0x1041b88335066e 0x2b2c5798c4f04ba 0x1444908141091a 0x213c432889502b2)))))) (q (q (q (q (q (w 0x259412b8005032a 0xf0447c88b10536 0x27c68a89208083 0x1d4c392878f0082) (w 0x24c403587cf0ee6 0x137c2798097146a 0x25b445888f9093e 0xf342b78a868083)) (q (w 0x137c144890f1c8e 0xcbc4ad84950042 0x13cc27b802505b6 0x14600285dd00a6) (w 0x9a46858ebd0765 0x92c4b983ef010e 0x256c010800500a2 0x342a028c05309e6))) (q (q (w 0x25e2ca80870b46 0x17cc723854505cd 0x23e4051890f0fa6 0x14414486e1012e) (w 0x144ad8021092a 0x13cc498849f146a 0x22c4490814112da 0x1464b2805309ee)) (q (w 0x256c01083ef121d 0x238c02080978512 0x14602984f700a2 0x31204bc09700a5) (w 0x125428a824f0836 0x2e040ed8a80813f 0x1eec2938529152e 0x15141e78c1f0f6e)))) (q (q (q (w 0x18244ad8021013e 0x25c47c804111c6 0x22544bb828908ea 0x25940028195109e) (w 0x25b41e084f71162 0x127c51a84f31262 0x106028836100a6 0x64c17b821b03c9)) (q (w 0xb8402086d50482 0x13dc012800500a2 0x243a020c05309e6 0x169c4ad849514ba) (w 0x10602980410512 0x29743ba802d0861 0xc3c28d80c7153a 0x38c471805f0dde))) (q (q (w 0xa84038802112ca 0x140208d571242 0x10424a84b711f2 0x22c2016c02107de) (w 0x146ab802d030e 0x25cc4ad890f0082 0x842fe402d80a6 0xba424985e112b6)) (q (w 0x14c0168041000a 0x248417086a680a3 0x253c4b288b1091a 0x1042f084b700e2) (w 0x140298e3f11f2 0x1e5c5bc89310102 0xe742d687e3152a 0x8424a84b3096e))))) (q (q (q (q (w 0x253c029804112ca 0x25dc304896d00a2 0x1a82010c95b005a 0x842eb8d1705be) (w 0x860028041005a 0x311c29884ef06d1 0x2584002402d8042 0xec2020c02109de)) (q (w 0xb60298021005a 0x8427c8a8911c5 0x31a028c005005a 0x311c038839d037a) (w 0x95c27c895b0cbe 0x14471f88f9052e 0x182401081491242 0x14016804112ee))) (q (q (w 0x1e8c4ad400580a6 0xc640af80268043 0x6741a283ab03c2 0x181c1ef80ed1636) (w 0x25e44278865112a 0x1ab46b64027800a 0x202c54b8cd30b5e 0xde4137402d8d1a)) (q (w 0x23c0fe8e2b0902 0x238c126850f1ff2 0x219444a8bef005a 0xc41b08019004e) (w 0xcc80b88f9063e 0x6744b9890f12b6 0x202c51684a500e2 0x144bc89650d1a)))) (q (q (q (w 0xc601081571282 0x106c71a9021006d 0x79c1bf8f9c8067 0xeda020c67b0cee) (w 0x38ac1a080e71d8a 0x384c2a184870082 0x644ad80331db2 0xb44714041800a)) (q (w 0x104128824d11f2 0x28b401484a500e2 0x1a340ce880b17de 0x640ab80270062) (w 0x25e4432889512ca 0x25cc4878361000a 0x86010894112b6 0x38418f8e130165))) (q (q (w 0x3c02013c95b0a6a 0x9c0198ed9063a 0x243c4b9895b0042 0x9e696857e8043) (w 0xf4422e877f0409 0x12014c6890936 0x944718402d838e 0x7740b4853c8063)) (q (w 0x17c2019c497011a 0x3c3884041852e 0x7a007c117000e 0x7e08b8007190e) (w 0xd62028c52b180d 0x19042e28e6d13a6 0xd46b040818b4e 0x2fb40f78e070bfe))))))) (q (q (q (q (q (q (w 0x171c2e280010d12 0x8ca047c5a70c82 0x250c08988ed1682 0x245415088ec812f) (w 0x20400088a7012e 0xee42e381710122 0x16cc2d3838d0b8a 0x2cea04bc5d70c82)) (q (w 0x2d2c493409f861e 0x26c43dc89290fa6 0xea449340a98986 0x18404f80ac8167) (w 0x26741f1882105ea 0x128c3d487af0f5a 0xbc40318ec70166 0x16c302825514ba))) (q (q (w 0x3a3c19983570092 0xee400080a90a8a 0x19042e381710b8a 0x250c00089350b4e) (w 0x71c3c080011b9e 0x169c1c68081059a 0x116c06a80910b66 0x25c2eb864105ca)) (q (w 0xa4343808e80b7 0x19042e280910f02 0x25c17285d70b4e 0x16dc4a9402980b6) (w 0x186261894280b7 0x9344368d451d01 0x442d40638636 0x13445f408190ca)))) (q (q (q (w 0x23b2047c04d04ce 0x23e404782a70002 0x23e2047c08f054e 0x3a52048c8ed0002) (w 0x21044aa4097849e 0x12f4341802b0866 0x25c72583af0972 0x2347bd824f04e2)) (q (w 0x25e00082d509ea 0x1b441ac831b0651 0x9d204fc2d5029a 0xc6c1268343036e) (w 0x2cc403880a986b2 0x27c0008dcf126a 0x8404b804d05aa 0x169c193408f811e))) (q (q (w 0x4ac11f40978bb2 0x2b608b8702813f 0x1c1a059c1171349 0x45c38540bd822e) (w 0x31608b86ec8187 0xee04081170075 0x31e04081170e11 0x2ee04081170175)) (q (w 0x33608b80810671 0x33e04081170e25 0x34e04081171311 0x311206ac08117fd) (w 0x1f0a06bc081022e 0x45c5eb40db822e 0x45c4c540e18102 0x20408b8d6281c7))))) (q (q (q (q (w 0x20408b8cd281d7 0x45c040800c81db 0x20408b8aa8801b 0x3f608b831881e3) (w 0x3fe08b80811341 0x219a080c08115dd 0x5ea081c081022e 0x2042e44107822e)) (q (w 0x45c4d1411b822e 0x45c39c411d8102 0x45c0408890823f 0x45c04081b08253) (w 0x45c040834e8257 0x20408b8394826f 0x20408b837c8277 0x45c040837a828f))) (q (q (w 0x45e08b81da8103 0x1a020a4c0cd0159 0x2b6c4934153861a 0x189c3df415792a6) (w 0x596000800482c3 0x32e418080170661 0x3c8c55c401781ce 0xd409140e786a6)) (q (w 0x48e2498c7e806b 0x26ba0b4c17904d5 0x2e9c002416d849a 0x2920b7c9c50666) (w 0x2965d280711fca 0x5ce21e8c7706ed 0x5d6067873d0301 0x10e02380430139)))) (q (q (q (w 0x240c7c8830902a9 0x21ac09b8df282ab 0x18ac3048b191be2 0x34c05d872f0ff2) (w 0x3c404d817f115a 0x267437c827f04fa 0x202440a8a9713b2 0xa8c34a880b1022)) (q (w 0x3c611c8ada8137 0x36ec0e3834900d9 0x4bc099406d8356 0x4ce1a98de1136e) (w 0x250a0bbca651269 0xcac35d416982d2 0x28520bdc35917b2 0x3104002891505c2))) (q (q (w 0x23b20bfc9570c12 0xc3c00287f106e6 0x20840bf827b122a 0x5fe3d987ad0eba) (w 0x61e2f08077094a 0x272c13d8b9512ad 0x61c4938b9f0f5e 0x2cec4ab418d80ee)) (q (w 0x20840bf830f0bba 0x2e7c0c689150f5a 0x1de03b8187124e 0x256a0bfc75712ad) (w 0x235c3ab895700f2 0xa4144418780ee 0x414071418d800a 0x41c476823302ba)))))) (q (q (q (q (q (w 0x56403880751da2 0x16bc7ec84a5074a 0x1eb43dc87eb0b5a 0x182405a88431772) (w 0x35203ac5470a92 0x58459d8ccb0626 0x1f4c3ff88210b06 0x504421854900ea)) (q (w 0x26fc53740758c12 0x1f4c1ac83530f72 0x1d448c8b3511da 0x24544ab818d12a6) (w 0x250c0028a1500f2 0x2a2427c84e712a2 0xb6c0c389270bc2 0x250a03ac07711ae))) (q (q (w 0x1bcc49340778f22 0x1d445386090a82 0x255a071c02d12a2 0x38e0718105876a) (w 0x55a0c3c6c70009 0x5ec0c9c0290a8a 0x208459d895712aa 0x128c3d487ad151a)) (q (w 0xd1c49383a91286 0x1403a88a701c6 0x22840bf4197861e 0xd1c493819709d6) (w 0x5fe03a88a701c6 0x245400281ab0511 0x64c436419782fe 0x1ea4546835912aa)))) (q (q (q (w 0xea40cb89430946 0x229c0718347124e 0x5fc48a800500ea 0x254c03b895682ff) (w 0x235c0178bc316b2 0x38c1a3892702fe 0x1d4453802d12a2 0x307c5918994805f)) (q (w 0x255c00283c10c12 0x13bc03bc95100eb 0x1a945e1894312a6 0x249c16d8a530112) (w 0x226017893505f6 0x88454b8daf0391 0x940a082490236 0x210c27b8699114e))) (q (q (w 0x1824365891505b6 0x24d417d8927000a 0x2ca071c089005e 0x296c5858b3b0626) (w 0x92408d8227152e 0x7aa0bfc6090282 0x3a3424b824d042a 0x2340dd819f04ea)) (q (w 0x1a9c0bf88a700ce 0x2554311813b01c6 0x182460f858d0a92 0xf0400286cb122a) (w 0x11d404482db1086 0x24d417d892712a2 0xa44aa40e3805e 0x5fe1b086e10053))))) (q (q (q (q (w 0x255c07189530112 0x2454365800481c7 0x250c04480e30327 0x38e04483b5005a) (w 0x240c0ac83092025 0x2ee452d8a811676 0x9d20cbc7d30fa2 0x6ec21e853f021a)) (q (w 0x19c712808d1f2a 0x24540cb81a5114e 0x255c4a880050d96 0xbb4249839b14b2) (w 0xbec493808901c6 0x19e017893505b6 0x4e409f80b30275 0x182408d8b0b149e))) (q (q (w 0x249c5328bfa8113 0x124c31a40e38d16 0x2244538c4b1286 0x71c4a88843034a) (w 0x34a044c957000a 0x1cc0958337036a 0x229c4768057103a 0x38c2268e3f052a)) (q (w 0xe74044892714ca 0x2a042d6816102be 0x2e0437886f91992 0x296c5dc87050fd6) (w 0x20844118825104e 0x254448a830f1882 0x210c00281c70d96 0x235c01789350d16)))) (q (q (q (w 0x1ce4ab860900ce 0x15cc039817f12a5 0xb44a840738326 0xd92039c073005b) (w 0x61c039408985ca 0x5ec2a28b3680e7 0x250c277895b12a2 0x30c4350891511da)) (q (w 0x229c2ee827b1b52 0xbc49a80730c42 0xccc66d89548237 0x1d8c051875512a6) (w 0x23b40d280050fa6 0xb841678951122a 0x1a84351894309de 0x229c03388d71862))) (q (q (w 0x249c08d89570c42 0xbc49a80730b12 0x2c40b980a48257 0x2962eb858909be) (w 0x1ca405280751285 0xab40d281410fa6 0x46c4ab806711ae 0x249c09585d712a6)) (q (w 0x1cc31088a70b12 0x250a033c02f126a 0x24541708a5300ee 0x249c08d857300ce) (w 0xbc49a80730b12 0xb409585d712a6 0x24541568056805f 0x143f286cb0eba)))))))) (q (q (q (q (q (q (q (w 0x1c408286090b5a 0x147c6ca8ba5073a 0x2e0c0074057805e 0x1ca43dc8cc90182) (w 0x18945d540679772 0xdc4113810301aa 0xcdc03387770ffe 0x23b40898041066a)) (q (w 0x5044a180b51086 0x9aa033c30f055a 0xd4c36281710a8a 0x26541ac86231762) (w 0x182403382cf01c6 0x1b2c48a85270a52 0xbc1da8957000a 0x15e01680571286))) (q (q (w 0x15e02b818d12a5 0x40a014c02912b5 0x1ffc6278b0f114a 0x28c23a86090fa6) (w 0x1e448a89570282 0x149c294895b0d96 0x23b4016802f1086 0xb6c071802912a6)) (q (w 0x2e92033c05711ae 0x19c4a1807381be 0xbec017851f0052 0x2ba014c05711ae) (w 0x21c46b406785f6 0x2e344ff407580ae 0x16ec1f081710aea 0x1f8c4fb8a8d0f2e)))) (q (q (q (w 0x12ec1ce85b10fb6 0x1d4768849702b2 0x254c03389430782 0xb6c071802f0a3e) (w 0xa4016805711ae 0x2a0c107824680cf 0x6242eb8e6f05b2 0xbec012802900ce)) (q (w 0x2d402b88d705b6 0x313c00780c0804b 0x1c9419a8337112e 0x1043ed87cf0ee6) (w 0x250c089814100d6 0x30c448a85270a52 0x2d401785dd04f6 0x942c48927005a))) (q (q (w 0x6344a988ed0536 0x3042a4800e8053 0x313c2c088c11596 0x1dcc3928cc9085a) (w 0x2d2403587db0f9e 0x11d4476829b016a 0x16ac08b400f8282 0xa6c6af8263027a)) (q (w 0x1c424b84ba8083 0x10b45bc839d0082 0x1fec3a987250f1e 0x250c035800f0fb6) (w 0xa44ab847500e6 0x147c0ca884311da 0x6344a9802d005e 0x235c0128589124e))))) (q (q (q (q (w 0xa61a98358801f 0xa45b286091329 0x294c4ab8943000a 0xb400782cf1b52) (w 0x254c0128589124e 0x26544ab400f831a 0x1061a183588053 0x10448a814101e1)) (q (w 0x188c5b286bb0a8a 0x11d400286090052 0x2f0c52989571286 0x6344a9800f05b6) (w 0xb40128589124e 0x250c2a48ada801f 0x2c3c1ce81031b2a 0x2ee43dc8b810b5a))) (q (q (w 0x182442187d30faa 0x6c38080ce804b 0x16043d283e70272 0x43a014c4750782) (w 0x40c37e8b0f0036 0xf040148549019a 0x189401280731286 0x147c0ca88430c4e)) (q (w 0x11d416689530de6 0x1b2c48a82e501c6 0x182401785290a4e 0x2242ee89570c42) (w 0x365200dc00f114e 0x2c444a187ff0fbe 0x147c304801b132a 0x254c17280e3005e)))) (q (q (q (w 0x2242ee8957059a 0xb4002800f114e 0x373c0e38052801f 0x5da007c00f005e) (w 0x15144a181691232 0x23b41ac817b050e 0x6cc2ca86a1114e 0x254400788bf0d16)) (q (w 0x254c4ad86c7038e 0x5a4476401b809e 0x5ec2a28e810266 0x1b1c00788bf1782) (w 0x249c027895312b6 0x24541ac801b0bb6 0x6c36381a88037 0xfc476402592b6))) (q (q (w 0x2d4012894302a2 0x254c0e3800f117e 0xc942ed8927009e 0x2e82012c95b0036) (w 0x250c59f82890a8a 0xf45ac89351b9e 0x176c4938025114e 0x13c4a9801b064a)) (q (w 0x6e4ad86c7038e 0x256c4aa8b0106b1 0x254c4ce816e804b 0x39c468a85cf0ea6) (w 0x8dc1a9845911da 0x2b3c35e83591782 0x58c4ad86c70c62 0x235c01289150556)))))) (q (q (q (q (q (w 0xa2400788bf0036 0x18c04f82448037 0x1b2c0e38a4d10da 0x5645b1402985ae) (w 0xb612683090b5e 0xb7413880710359 0x16bc46b8159049a 0x3c45f8bb9196a)) (q (w 0xd6400d89570c12 0xbe4ad81c71b9e 0x3f6c0808cad11d9 0xb74299826d12a6) (w 0x1ac446b8309049a 0x22fc42188211882 0x256c0e38951001e 0x245400d89570c12))) (q (q (w 0x1eb4017403d86b2 0x256c0e38dcf007a 0xea464887fc805f 0x249a01fc609161e) (w 0x24d46e7803f005e 0x8a44ad81c712a2 0x255c00788bf122a 0xb744c0402f8036)) (q (w 0x16bc46b8159049a 0x3c45f8bb9196a 0xd6400d89570c12 0x2c1c46b403f805e) (w 0xa7c155879b11da 0x1abc0178371052a 0x2c3c493803d0af6 0x1ffc37d89510452)))) (q (q (q (w 0x18244ad81c7007e 0x22fc48a801b12ae 0xbe01f8777001e 0x15d42618d951285) (w 0x102c35883b90a3e 0xd643458a65005a 0x296c3dc802f0046 0xe7465a88d70eea)) (q (w 0x11ac3bb8bb90b5a 0x2e0458789270df6 0x71c4a886090ef2 0x22fc48a822912b6) (w 0x8e00d8957001e 0x373c3588f650949 0x5641268023126a 0x32d452d85af11ae))) (q (q (w 0x1ddc3ba8bb90f5a 0x256c0e3800f117e 0xd6400d89570c12 0xbfc7ed8f268047) (w 0xc24199824d0602 0x23143b88c8d11ae 0xd6401788a70046 0x3c45f89150452)) (q (w 0x6c0e3895712a2 0x384476402392b6 0x914320895300da 0x6c4ab800f117e) (w 0x256c0118ba10d96 0xd62007c3590512 0x8c00788d70052 0xe4c4ad400f92b6))))) (q (q (q (q (w 0x256c1f580a88037 0x24d46e7868d1016 0x2c62011c00f12b2 0x37ca014c1630c12) (w 0x14fa016c5b9105a 0x7446bc86010866 0x1e9a017c00106aa 0x35a4740403d8176)) (q (w 0x1063248e80807f 0xc2c40e8c750179 0x2a7413088150df2 0x52a027c2a31016) (w 0xc6c19e83910db2 0x30ea029c14d0586 0x1abc1b54057857a 0x3a3c2ab894280c7))) (q (q (w 0x254c4ad8c2112aa 0x373c2288625089e 0x5140bc805680cf 0xdc423b81290676) (w 0x2b430883110df6 0x3343b787330f4e 0x19c01d80c70176 0x29b45c0822918ae)) (q (w 0x1a3c40a86f91022 0x15e10483330572 0x1e003800b034d 0xdc2005c60f03ad) (w 0x1be402b81150d5e 0x8a45368007102a 0x1a3c4088b810016 0xc4c07940078572)))) (q (q (q (w 0x1c3558b2a8017 0x1be400588111702 0xae4114868f102a 0x8a440a86f900c6) (w 0x982003c2b90d1e 0x18c400d40578d5e 0x6e4ad89550d9a 0x2a7402b84a11ae9)) (q (w 0xdb202bc9350d56 0x20244ce83370026 0x16a031c8150df2 0x4ec069865b088e) (w 0x2e5423b406b8b6a 0x189433080cd0f42 0x1ac059882d044e 0x14ac4218c5700c6))) (q (q (w 0x276454b89350a5a 0x202c4088b8102c2 0x182400789590d1e 0x1ce42180b280db) (w 0x254a03ac267117d 0x29a03bc96d0002 0x2c3403b4079801e 0xa2c5e881fb02e2)) (q (w 0x9341a982c110f2 0x14b407c8b3a80ef 0x235c15780568113 0x1ac44a8895b00ee) (w 0x20444ec849f068a 0x1a344058a5b1206 0x15e45f800f12b2 0x1abc2528c951635))))))) (q (q (q (q (q (q (w 0xc2418788d70582 0x202c51688bf00ae 0x3c4ac86090d1a 0x2c6c1d280ea80af) (w 0x127c02b80070946 0x296c516808900a2 0x2564304868d1016 0x14407e4007801e)) (q (w 0x95c04788a706b6 0x249c51682771086 0x2564347880b173a 0x15e48a81e1001e) (w 0x235c12e86af1661 0x15e007895900ae 0x1c4044c6af0949 0xc240ac82c304ea))) (q (q (w 0x2564346880b145a 0x1ec044409f801e 0x1440f080c50e42 0x27c04789150626) (w 0x202c5168b9d124e 0x3c4ac88430d1a 0x256a028c0b504ae 0x240a03dc9550486)) (q (w 0xe74041401b8036 0x2a5c52d85ad0d62 0x97412d868f1016 0x1d32041c60900e2) (w 0x2a5c6bf822b026e 0x229c04a80be8113 0x17c2dd8d4d0302 0xeb41cc806501ba)))) (q (q (q (w 0x1abc38b878702aa 0x7c05680bd0222 0x2c3c21280d5124e 0x20dc54a80890cc2) (w 0x20444098b8113b2 0x57c12e868f1016 0xc5418b884304b2 0x167c49a8d7f117e)) (q (w 0xd0c007895912a2 0x2c6c4ad89151206 0x3f200fc00f12b2 0x373c1d584a501ea) (w 0x2d8a044c843126a 0x224481808f849a 0x202c0ac81e1145a 0x7c46b868d078e))) (q (q (w 0x7e00789590612 0x34c15d80eb0a95 0xe9405988a70dfe 0x373c5ca83ab00a2) (w 0x1bc40da808f126a 0x2e044ec8837152a 0x202c4088813152e 0x256418488430d1a)) (q (w 0xc441898951001e 0x7c18788d71206 0x3c4ac8b1b02b2 0x24d40198b60803f) (w 0x9341b0830900a2 0x1460ac800f1206 0x9f411488930305 0x4c19b873f06de))))) (q (q (q (q (w 0x33e431681290ff2 0x202c54b82a30c12 0x20244ce88111702 0x4e34a88150df2) (w 0x256204fc89304f9 0x112c009c00f0026 0x2e043048b2b0df6 0x3c4ac86951022)) (q (w 0x2960fd86e28147 0x1b145ed8cdb03a2 0x60c13e8333014f 0x9340b387350e2e) (w 0x336a054c5a704ae 0x13c2b983330dc6 0x3fc07b842d01b6 0x235c18781af1882))) (q (q (w 0x19542d785ad0152 0x2a5c48182a306c2 0x20244ce880b14b6 0xe431180a312a6) (w 0x89c421895b12aa 0x1824009844b0cc2 0x256434a88111702 0x205c0334039801e)) (q (w 0xd8c0af8b3b11ae 0xe404f85af0666 0x112c4aa86610b4e 0x2a5c15186090026) (w 0x20445c0880b14b6 0x256434a8809133a 0x29a009c953001e 0x255412685a70c82)))) (q (q (q (w 0xccc0af895b11ae 0xa8c1b0809f0b5e 0x20244ce880b152e 0xe600789590d2a) (w 0x25544ad86410151 0x2a5c15183610b5e 0x28c404899d1016 0x197401c8225105a)) (q (w 0x1a544088b810026 0x2564304890312a6 0x36a01cc655001e 0x18c07f80f701aa) (w 0x235c18781af1882 0x16bc2d68039084a 0x20b432e8bab044a 0x210c15186090026))) (q (q (w 0x2e044058a5b152e 0x3c4ac86951022 0x6bc07b800c8027 0x202c54b82a31992) (w 0x27640da8809133a 0x1a544088b810c12 0x2c2bd852e801b 0x1b432c849f06e2)) (q (w 0x1cbc39d800d005a 0xa8c357806300d6 0x205437c89d91702 0x10942d78811106e) (w 0x202c54b80130b5a 0x182400789590d2a 0x271419b80d28017 0x3104189811f0166)))))) (q (q (q (q (q (w 0x10940058b3b1996 0x267452d82a31086 0x6d42d688371012 0x16bc4088b8113b2) (w 0x1a544058a970026 0x2e00789590c12 0x2cec6208313023d 0x34042402d8c12)) (q (w 0xb4357806300d6 0x27645c08a5b0546 0x2a5c2d78811106e 0x3630486951016) (w 0x1cd445380950199 0x235c0b3805104fe 0x2cec620801f06c6 0x1984113800d085a))) (q (q (w 0x9dc421800b0df6 0x20244ce8a5b0546 0x27640da85ad106e 0x4c2d788111702) (w 0x182434a880b152e 0x23b2005c00f12b2 0x2a5c4ce809f1eb6 0xd8c347880b1012)) (q (w 0x1824007895906ce 0x56c45f81590612 0x1ffc5488078801b 0x36304800d0cc2) (w 0x2c6454b836700b1 0x3c4ac800d0b5e 0x1e5459d400d8c12 0x360078959001a)))) (q (q (q (w 0x1824157815f1631 0x2c5427888a6805b 0x24d44a88811092e 0x10b429585271396) (w 0xb446b800d0a3e 0x2562006c00f12b2 0x1af201cc00f04f2 0x34dc1a98879014a)) (q (w 0x292408940518582 0x1b429481dd12a2 0x24c08c8363020e 0x23b4151828104fa) (w 0x2674481824d00a2 0x195442180791012 0x27640da895b06c2 0xb446b800302b2))) (q (q (w 0x272c2d7815d1126 0x1bec45f8661001a 0xe45c0865b0c46 0x36304800f12b2) (w 0xd8c05984250cc1 0xf6c1d6402d8626 0x1b4216800d093e 0x4ec1c4802d1676)) (q (w 0x26740ae827d066e 0x16bc5a185bb14b6 0x5f440588090b5a 0x272c5c089d90006) (w 0xe4009800b0d1e 0x256415188430c12 0x2f747334003801e 0x1a3404980491012))))) (q (q (q (q (w 0x94406c8a770592 0xa54481895b067a 0xacc45f82af122a 0xad4453829d11da) (w 0x255400789591286 0x3603d88ec8017 0xa540058d391205 0xa7447682af122a)) (q (w 0x3c4ac82b5114e 0x68438c400b91ae 0xa540078959005b 0x2da028c9030016) (w 0xaec47688a7024a 0x14448a86e30546 0x2c00789590caa 0x2c4a02cc95b1206))) (q (q (w 0x23b44538353024a 0x3c4ac82a30576 0x229a033c24d052a 0x24540a1804d0552) (w 0x3c4ac895700ce 0x2c481895b00b2 0xaec016891480b3 0x2c14a800f12b2)) (q (w 0x2c7bd8902805b 0x19c090895a80cf 0x3bc4ad40678016 0x250c39883c10b76) (w 0x1541ce8e250976 0x77424b81f502b2 0xaec453808d198e 0x7b44a98067122a)))) (q (q (q (w 0x1a3440889d912aa 0x256402c8927052a 0x156005824b001e 0x1660058daf03b9) (w 0x2eac58782030455 0x30c3a784750c12 0xb448140678846 0x202c54b8059114e)) (q (w 0x92c02a89570d1a 0xb6005800f12b2 0x24544538f7b06b1 0x23b415182a900ab) (w 0x3c0058959005a 0xd0c367838e805b 0x904481895b0636 0x2c14a860912ae))) (q (q (w 0x32440f0808880b3 0x245402c83451636 0x28b46e7800b04ae 0x24d44ac868d1016) (w 0x1664a8800f005a 0x2c6c184815907f9 0x1a344058a2d068a 0x15144df894280d7)) (q (w 0xd4c58981d3051a 0x1ac304895712b6 0x23b445389030496 0x2a3402c82a30576) (w 0x2c14a868d1012 0x254401689351b9e 0x229a016c00f12b2 0xa8c1548915009a))))))))) (q (q (q (q (q (q (q (w 0x8a026c00f12b2 0xaf415c891500aa 0x3c4ac802d117e 0x23b2011c00b052a) (w 0xa9c453891500a6 0x256445f82bd0572 0x2e44ab402d801e 0xc6c49390110752)) (q (w 0x1dc4ad4053829a 0x2564346881113b2 0x2c011802d001e 0x134029891480ab) (w 0x256402a88ed0546 0x2c011802d001e 0xaa40068914805b 0x256401688a70576))) (q (q (w 0x361ac8023001e 0x229c45f824f0065 0x4447682a9054e 0x46366800f12b2) (w 0x23b4453824b0065 0xae415182bb117e 0x256a016c00f12b2 0x24d401689150022)) (q (w 0x460058023001a 0x2452019c60912ad 0x3449a802d00a2 0x444ab800b0046) (w 0x256c04c89548017 0x460988e2e801b 0x19244aa4023843a 0x256a016c95b03f6)))) (q (q (q (w 0xd541ac404d83f6 0xc1a026c04d12b6 0x255a028c25100ca 0x3448a88ed0006) (w 0x156339895a80a7 0x1c02f84b71269 0x85c0e88bdb0d06 0x161c481825112aa)) (q (w 0x13401680550b16 0x7ec006891512ae 0x1e00d805312b6 0x23b4001801b12ad) (w 0x2552001c00d122a 0xb64818d370c82 0x136001800712b6 0x29cc088889302e9))) (q (q (w 0x34dc31182851b32 0x20dc4ad81b51206 0xe44e58b8113b2 0x9dc003800b0c12) (w 0x254c4ab800d122a 0x6c4aa800f12b2 0x292a001c003009a 0x15144ac8349153e)) (q (w 0x2c016803f1286 0x169c40b4007801e 0x1154453400d92aa 0x373c2628b390126) (w 0x250c2a28951001a 0x2c3488809151a 0x2564001802d007e 0x240c1a98251001e))))) (q (q (q (q (w 0x30e445f400d922a 0x94400582930316 0x235c187890306a6 0x3c4ac8915001a) (w 0x1a444048a8d137e 0x250c00789590016 0x360168545007e 0x1c46b8163078d)) (q (w 0x1e0c45f838512ae 0x240c1288353001a 0x3a02003c00f12b2 0x366568d3703a2) (w 0x7440178d791445 0x6e1e186b71d02 0xa5446b8029117d 0x944018838114f6))) (q (q (w 0x3c4ac8957067a 0xb661f88a68053 0xf7a017c38106b1 0xc60c2860101ba) (w 0x182454080570689 0x3c4ac800312a2 0x23c49a40398016 0xc6c540803902b2)) (q (w 0x202c54b88ed06c2 0x2564005802f0d22 0x7c2d6402f801e 0x255c0178902803f) (w 0x38446b4025804a 0x34021402f804a 0x29dc14983830322 0xcf435e8d3704a2)))) (q (q (q (w 0x6445e480e68073 0x14201fc25101ca 0xe401f8e8103a2 0x188c4ad8d370d7a) (w 0x23b419e85b50006 0x2564005895514e6 0xe645f802f001e 0xbc47686550051)) (q (w 0xa601c8171117e 0xc4a8860900b9 0x1e1c7fe8942805f 0x16b404180bd09ba) (w 0x11d42ba89271992 0x18243588527022e 0x25444218a0104be 0x2e0454e8a9706c2))) (q (q (w 0x127c4048a8d1022 0x296c0148195005e 0x2c001868f1016 0x9446b800f12b2) (w 0x202c54b801e8053 0x3c4ac80030d1e 0x7e01486ad0016 0x254400f859f1269)) (q (w 0x256401288d70006 0x2c044aa401f801e 0x240c4ad801f12ae 0x63c6b58954803f) (w 0xa600f8953000e 0x25c3fa8067124d 0x65402e89550b4e 0x255c0148ae90c12)))))) (q (q (q (q (q (w 0x296c5c08903070a 0x118c22f880b1022 0x10c11f809d0d22 0xd844a888430ad6) (w 0x254c4ac802511ae 0x3c001800b003e 0x126c75389548053 0x7c4a980291206)) (q (w 0x10ac6be811c8053 0x17458c85ad02be 0x250c4ab8ae90c12 0x210c4ad8569070a) (w 0x7c4a9895912a2 0x2a5c01485450016 0x1bc44048a8d14b6 0x1e440589031026))) (q (q (w 0x9446b800f0006 0x256c1a18e8e804b 0x7c4a980251206 0x18a4229401f92aa) (w 0x11b44a18655077a 0x1fdc2a28e810dc6 0x2cc05586bd01a6 0x78c19983350186)) (q (w 0x105468a804f00c6 0x19041968d5511da 0x256c4218953000e 0x2a444aa830f1206) (w 0x1a444058a9d0c0e 0x254400f8915055e 0x9600789590006 0x151474081571285)))) (q (q (q (w 0x107a014c5b507b2 0xd541fa86010646 0x240c00f804703a2 0x1492017c95b12aa) (w 0x15f426186550852 0x2ac35e85450dc6 0x130c22381468073 0xe44ad403f8afa)) (q (w 0x204c3788809151a 0x290c0f18a9d04c2 0x296c62083d9061e 0x254400586911016) (w 0x245400789590006 0x2aa01cc955003e 0x255401c89431d02 0x3104303802f12b6))) (q (q (w 0x2c348880b14b6 0x245400789590006 0x1c6a01cc257003e 0x111469880d7019a) (w 0x303409c87851b0e 0x54c1b5881d11da 0xccc1a983571cf2 0x240c421802f0072)) (q (w 0x2674516825712b6 0x98440a86f91012 0x31040f18607153a 0x290c348880b14b6) (w 0x3c4ac800312a2 0x7c48a830f0016 0x255431880328073 0x202c52d8c4112b6))))) (q (q (q (q (w 0x2c00789590d22 0x250a019c01f122a 0x1242be89d30a8e 0x256c481844508da) (w 0x254434888130de2 0x3c4ac800b0006 0xec07d8a4e8087 0x254c37180d10caa)) (q (w 0x34dc74786c111da 0x7c48a8003001e 0x20444ec89550016 0xd5c0888809133a) (w 0x256c48189d31286 0x2b6c1a68024809b 0x30ac641857d0986 0x274c4a1804d0a8a))) (q (q (w 0x2a34516895b1206 0x98440986f11012 0x249c021830f153a 0x3104303802f0072) (w 0x2c348880b14b6 0x3c4ac800312a2 0xcc12b801f122a 0x34469b88ec809b)) (q (w 0x51c07680250052 0x240c4218c2b1906 0x2024546899d12b6 0x2a7413088130de2) (w 0x10c1878a4303c6 0x181c0178039124e 0x1a444058a5b1882 0x256400189510016)))) (q (q (q (w 0x95c00f8915001e 0x183c04040258066 0x1fdc2a68a4f0c56 0x344063803b0f92) (w 0x361c0b88d6a8053 0x3a3c196833308ba 0x23b4031802912a6 0x303401285451a6e)) (q (w 0xe44938043009a 0x181c0f18033005e 0x255448188431882 0xc3c521825712b6) (w 0x20444ec880b14b6 0x204c3788809133a 0x254400f89150d22 0x3c4ac800b0006))) (q (q (w 0x1e1419b8148804b 0xdc473c8af311da 0x210c2a285771a6e 0xc3c521895b1206) (w 0x205437c8809133a 0x2c00f89150d22 0x149c294800f12b2 0xa60018951004a)) (q (w 0x25644218ae90159 0x149c294800b001e 0xce0018951004a 0x2c0078ae912b1) (w 0x9840a0807c8073 0x2564348880b153a 0x2454187800b001e 0x2f438f8523003e))))))) (q (q (q (q (q (q (w 0x9429385290072 0xee421800312a2 0x85c0fc80dd0661 0x250c740800d005e) (w 0x46447684c51a6e 0x39e410080cd00c6 0xa4019803b06e2 0xc3c12b895b1206)) (q (w 0x205437c8809151a 0x2c00f89150d22 0x364aa800f12b2 0x255c08881030cb9) (w 0x343118631050a 0x2e044ad89551086 0x7c48a86911022 0x14a400789590016))) (q (q (w 0x1aac00189510a4e 0x37dc4ab400d804a 0x256c4aa86230c62 0x254434888111702) (w 0x3c4ac800b0006 0xa600680250d56 0xefc49384dd029d 0x2764505805b1286)) (q (w 0x1c44048a8d1022 0x1a444058a9d04c2 0xc3c005800f12b2 0x373c28f801f122a) (w 0x254c0068003004a 0x50409188a6805f 0x250c22584510b02 0x27644a98a0b005e)))) (q (q (q (w 0x1bc44048a8d1022 0x2a7413080711026 0x25644a886911016 0x2454187800b001e) (w 0x946e7851f003e 0x12ea017c00d0006 0x2746aa8cf11aee 0x1f2019c5a70092)) (q (w 0xcc4e98943165e 0x1b8c01c80bd0e3e 0xccc0558cdb0a8a 0xbc00388ed009e) (w 0x125c00684450052 0x373c29185290a4e 0x98403880250a3e 0x202c4048a9d151a))) (q (q (w 0x2454421830f0d22 0x25640018951003e 0x2554481800b001e 0x5b4481400d92b6) (w 0x25542d3800d11ae 0x3411188d6804b 0x249a014c9551206 0x1841dc834d17d6)) (q (w 0x336c2a286e30afa 0x240c4e983570156 0x373c4aa86410b4e 0x2024546880b145a) (w 0x24d434a88130de2 0x24540018951004a 0x256c00388ed003e 0x832017c00f12b2))))) (q (q (q (q (w 0x255a019c5a703be 0xfec02480330026 0x255432085b51206 0x1a544058a2d1b9e) (w 0x24540018025126a 0x256c00388ed003e 0x126c017800f12b2 0xf2410640078052)) (q (w 0x9fc24d809309b2 0x34dc73388ed0666 0x256c4aa89030ace 0x20244ce880b145a) (w 0x2c00789590d22 0x9c09f80728027 0x28b44e38ccb0a42 0x204c378880b14b6))) (q (q (w 0x2c00789590d22 0x7c48a800312a2 0x34406687a101a6 0x267432a800712a6) (w 0x204c3788b771012 0x2c00789590d22 0x7c48a800312a2 0x10ac6658008804b)) (q (w 0x23b469b854515b6 0x11140098943004a 0x1c4a9895b1206 0x2a3452d8b310caa) (w 0x128c40986f11012 0x2c348880b145a 0xc4a8801f122a 0x2f2009c00f12b2)))) (q (q (q (w 0x14846418b390096 0xd5436285451996 0x240c006895b1086 0x202c52d8a2d1662) (w 0x256434888130de2 0xc4a8800b001e 0x122012c01f122a 0xc2009c0250026)) (q (w 0x1bc22e82f305fa 0x26c049894309b2 0x399c476833304fe 0x256c00588431a6e) (w 0x1e4404899d049a 0x3446b89551206 0x7c48a800712a6 0x96222800f12b2))) (q (q (w 0x22c01a816b043d 0x55c27a883518de 0x240c126857f026a 0x2a3424b800d11ae) (w 0x1e440986f11012 0x256459c88a7000e 0x24540018951001e 0x15147408943003e)) (q (w 0x2ea44ad8047004a 0x3446b8087092e 0x6c01640259206 0x1b142a2809d1672) (w 0x24d40128c0d06aa 0x254400789590026 0x255400f89150006 0x240c00688d712b6)))))) (q (q (q (q (q (w 0x4fc06880d48027 0x15fc2be8df111da 0x267437886f916ee 0x250c19983530a8a) (w 0x1aec4048813102a 0x1b8c34783c30d7a 0x2454421801312ae 0x25640018951003e)) (q (w 0x256c481800b001e 0x2222009c00712a6 0x125c4058a97010e 0x147c6e786ab00f2) (w 0x6e00688d70006 0x23b423c80d10079 0x130c2be8015078a 0x1bc4453842315b6))) (q (q (w 0x368432a899d151a 0x1b8c40488131672 0x1af434885450c3a 0x274c1ab89430156) (w 0x7c48a80130222 0x3c4ac800312a2 0x9344ad89550016 0x254c481800d11ae)) (q (w 0xfa009c01b000e 0xc24358882d16e2 0x2a3437886f91286 0x187452d8b8113b2) (w 0x204c40a85450082 0x1afc40588111012 0x255c37183570d1e 0x4c3118631050a)))) (q (q (q (w 0x7c48a88430036 0x3c4ac800312a2 0x9344ad89550016 0x254c481800d11ae) (w 0x144bc4003800e 0x1e0868330800b 0x19da005c1650005 0x1bc36f810b07be)) (q (w 0x243c12880450462 0x36005895b093a 0x180c34180110a39 0x32e4182821d03f2) (w 0xaec458400f839e 0x203c4908b3100fe 0x1bc03880211282 0x7446ce897900d2))) (q (q (w 0x389c01183070602 0x127476c851f1e02 0x243c12a800f08ce 0x3e4eb800b0002) (w 0x460008ee10009 0xfdc24e806f00e2 0xc246d0804906a2 0xc14758874705f2)) (q (w 0x17d42fc85ed060e 0x954007841b083a 0x3e0058001121e 0x10e4050800d0031) (w 0x1d445888f91e02 0xae415d82a31db2 0xc846d089210836 0x14007890f0636))))) (q (q (q (q (w 0x3d72006c00b0002 0x4002800d0042 0x4e0008020801b 0x267410b85a50121) (w 0x24c09388090092 0xccc037841d0d1e 0x73c65c80710c02 0x954003802b0022)) (q (w 0x4c00680050612 0x4471890f001e 0x3240374007893a 0x7040e1807105d6) (w 0x25b47818075035e 0x1e2c55785a7003a 0x7d40fc85ff0666 0x9540e78cb903e2))) (q (q (w 0x44718921000a 0x2c04880cb093a 0x1da440a8ecc8023 0x7441838333103e) (w 0x1bc049812f0092 0x24400880370212 0x4471892104aa 0x2c06586ef093a)) (q (w 0x4c409780168023 0x32c00882170092 0x3412a80070dde 0x243c00780130646) (w 0x169c1c540078002 0x10e433786df0032 0x106c76c802b1e02 0x4c00383211b42)))) (w 0x2c0078001121e 0xf 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,2089179),(1,218),(2,2080888),(3,129207314653338),(4,479136183784248837468421668702466146140181),(5,249),(12,139654621692128),(16,2080961),(36,13825851550),(206,66526628192324),(251,103366643802266),(324,234),(502,66499000698568177784078490),(877,986403780672307295),(888,3514721),(1236,15033917536),(1302,3416405),(1325,3416445),(1637,208913383825453),(1811,121510733455532),(1920,123709890977964)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s1846902 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (w 0x111420e86db0011 0x1c4037812d0092 0x296c37884a51996 0x204c1d483ab145a) (w 0x1954346819d1016 0x1400c89411242 0x389c28f830103ee 0x12741f68f011352)) (q (w 0x9540038305039e 0x840058001121e 0x448780e90002 0x2890006) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready5 : (runProg 6 (evenMask 217) (bank4,get4 bank4 0) prog5).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H3 := by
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
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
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
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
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
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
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
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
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
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1598 := (m.upC 31 0 [29, 27, 23] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1840 := (m.upC 35 1 [33, 43, 3] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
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
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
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
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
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
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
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
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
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
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
  have Z2408 := (m.lowC 46 0 [44, 42, 38, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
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
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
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
  have Z2828 := (m.lowC 54 0 [55, 52, 50, 62, 22] (by decide))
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
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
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
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3683 := (m.bitC 38 2 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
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
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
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
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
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
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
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
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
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
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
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
  intro h44 h50 h52 h58 h59 h61 h62 h64 h73 h81 h97 h114 h122 h123 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := posOk (f:=f) (i:=62) ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mpr h62)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := posOk (f:=f) (i:=73) ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mpr h73)
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u66 := (R u73 (R u65 Z21 65) 73)
  have u67 := (R u73 (R u65 Z25 65) 73)
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u9 := (R u73 Z368 73)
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
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3829,(R u1 Z6 1),(R u1 Z6 1)⟩,(R u7 Z1118 7),Z1840,(R Z2750 u125 125)⟩,⟨⟨(R u73 Z451 73),(R Z3998 u45 45),(R u73 Z451 73),(R u73 Z451 73)⟩,(R (R Z1346 u25 25) u59 59),Z2043,Z2911⟩,⟨⟨(R u70 Z668 70),(R Z4080 u29 29),(R u70 Z668 70),(R u70 Z668 70)⟩,(R Z1477 u125 125),Z2270,Z3353⟩,⟨Z919,Z1623,(R (R Z2460 u44 44) u64 64),Z3629⟩⟩,⟨⟨⟨Z187,Z3876,Z187,Z187⟩,Z1163,(R (R Z1901 u69 69) u97 97),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨(R u73 Z503 73),Z4019,(R u73 Z503 73),(R u73 Z503 73)⟩,Z1381,Z2135,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z717 71),(R Z4101 u63 63),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1512,Z2340,Z3417⟩,⟨(R Z974 u52 52),Z1698,Z2485,Z3689⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3919,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1207,(R u70 Z1951 70),Z2843⟩,⟨⟨(R Z552 u44 44),Z4042,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1403,Z2188,(R Z3261 u125 125)⟩,⟨⟨Z758,(R Z4122 u63 63),Z758,Z758⟩,Z1563,(R Z2380 u126 126),Z3508⟩,⟨Z999,Z1754,Z2624,Z3743⟩⟩,⟨⟨⟨(R u73 (R u65 Z402 65) 73),Z3971,(R u73 (R u65 Z402 65) 73),(R u73 (R u65 Z402 65) 73)⟩,(R (R Z1292 u25 25) u58 58),(R u71 Z2000 71),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z616,Z4060,Z616,Z616⟩,Z1419,Z2253,(R Z3314 u126 126)⟩,⟨⟨(R u50 Z858 50),Z4143,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1587,Z2421,Z3574⟩,⟨(R u6 Z1074 6),(R (R Z1820 u44 44) u52 52),Z2693,Z3780⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3858,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u7 Z1130 7),Z1846,(R u62 (R u50 Z2764 50) 62)⟩,⟨⟨Z459,Z4004,Z459,Z459⟩,Z1365,Z2051,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z676 70),(R (R Z4085 u29 29) u53 53),(R u70 Z676 70),(R u70 Z676 70)⟩,Z1481,Z2275,Z3376⟩,⟨Z931,Z1629,Z2466,Z3641⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3881,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1181,(R u6 Z1921 6),(R (R Z2828 u53 53) u63 63)⟩,⟨⟨Z510,Z4026,Z510,Z510⟩,Z1385,(R (R Z2143 u44 44) u58 58),(R Z3103 u123 123)⟩,⟨⟨(R u71 Z726 71),Z4105,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1529 u126 126),(R u62 Z2345 62),Z3434⟩,⟨Z978,(R u50 Z1707 50),(R (R (R Z2537 u81 81) u97 97) u114 114),Z3707⟩⟩,⟨⟨⟨(R u71 (R (R Z314 u67 67) u69 69) 71),(R Z3929 u53 53),(R u71 (R (R Z314 u67 67) u69 69) 71),(R u71 (R (R Z314 u67 67) u69 69) 71)⟩,Z1214,(R u7 Z1967 7),Z2847⟩,⟨⟨Z561,(R Z4047 u63 63),Z561,Z561⟩,Z1407,(R (R Z2195 u44 44) u59 59),Z3296⟩,⟨⟨Z777,(R Z4127 u53 53),Z777,Z777⟩,Z1567,Z2389,Z3514⟩,⟨Z1003,Z1777,(R Z2644 u123 123),Z3754⟩⟩,⟨⟨⟨(R u73 (R u65 Z409 65) 73),Z3982,(R u73 (R u65 Z409 65) 73),(R u73 (R u65 Z409 65) 73)⟩,Z1307,Z2005,Z2892⟩,⟨⟨(R u73 Z625 73),Z4066,(R u73 Z625 73),(R u73 Z625 73)⟩,Z1423,Z2258,Z3319⟩,⟨⟨Z882,Z4154,Z882,Z882⟩,Z1601,Z2427,Z3579⟩,⟨(R u70 Z1089 70),(R (R Z1825 u44 44) u52 52),(R Z2697 u114 114),Z3786⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3862,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u71 Z1146 71),Z1850,(R u62 Z2768 62)⟩,⟨⟨(R Z473 u66 66),Z4008,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1373 u123 123),Z2063,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨⟨Z686,Z4090,Z686,Z686⟩,(R u62 Z1496 62),Z2311,Z3384⟩,⟨(R (R Z947 u67 67) u81 81),Z1636,Z2472,Z3653⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3903,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1190,(R u70 Z1938 70),Z2834⟩,⟨⟨Z519,(R Z4031 u63 63),Z519,Z519⟩,Z1389,Z2161,(R (R u62 (R Z3184 u58 58) 62) u64 64)⟩,⟨⟨(R u71 Z732 71),(R Z4112 u63 63),(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1533 u126 126),Z2356,Z3470⟩,⟨Z986,(R (R Z1741 u66 66) u97 97),(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3713⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z3940,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 Z1255 121),(R u7 Z1978 7),Z2857⟩,⟨⟨Z575,Z4051,Z575,Z575⟩,Z1411,(R Z2217 u123 123),Z3300⟩,⟨⟨Z787,(R Z4132 u45 45),Z787,Z787⟩,Z1572,Z2410,Z3551⟩,⟨Z1045,(R (R Z1794 u67 67) u97 97),Z2679,Z3759⟩⟩,⟨⟨⟨Z421,(R Z3988 u29 29),Z421,Z421⟩,(R Z1319 u122 122),Z2022,Z2902⟩,⟨⟨(R u6 Z647 6),Z4071,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1456,Z2262,Z3331⟩,⟨⟨Z898,(R Z4159 u53 53),Z898,Z898⟩,(R Z1613 u64 64),Z2433,Z3613⟩,⟨(R u70 Z1097 70),Z1829,Z2733,Z3792⟩⟩⟩,⟨⟨⟨⟨Z161,Z3868,Z161,Z161⟩,(R u71 Z1153 71),Z1880,Z2783⟩,⟨⟨Z484,Z4015,Z484,Z484⟩,Z1377,(R u121 Z2102 121),Z3095⟩,⟨⟨(R u7 Z703 7),Z4096,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1502 u29 29),(R Z2326 u125 125),Z3390⟩,⟨Z954,(R u1 Z1644 1),Z2481,Z3660⟩⟩,⟨⟨⟨(R u7 Z297 7),(R Z3911 u29 29),(R u7 Z297 7),(R u7 Z297 7)⟩,Z1198,(R u70 Z1946 70),Z2838⟩,⟨⟨Z532,Z4035,Z532,Z532⟩,Z1393,(R Z2167 u122 122),Z3257⟩,⟨⟨Z749,Z4117,Z749,Z749⟩,(R (R Z1558 u29 29) u63 63),Z2362,Z3491⟩,⟨Z992,Z1746,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3719⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),Z3959,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1280,(R u71 Z1993 71),Z2869⟩,⟨⟨Z579,Z4055,Z579,Z579⟩,Z1415,(R Z2222 u123 123),Z3310⟩,⟨⟨Z845,(R Z4137 u45 45),Z845,Z845⟩,Z1578,Z2416,Z3568⟩,⟨Z1057,Z1799,Z2683,Z3763⟩⟩,⟨⟨⟨Z440,Z3993,Z440,Z440⟩,Z1330,Z2034,Z2907⟩,⟨⟨(R u6 Z653 6),(R Z4076 u63 63),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1465,Z2266,Z3339⟩,⟨⟨Z907,(R Z4166 u63 63),Z907,Z907⟩,Z1618,Z2444,Z3617⟩,⟨(R u70 Z1103 70),Z1835,Z2742,Z3825⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3830,(R u1 Z17 1),(R u1 Z17 1)⟩,(R u7 Z1120 7),Z1841,(R Z2751 u125 125)⟩,⟨⟨(R u73 Z453 73),Z3999,(R u73 Z453 73),(R u73 Z453 73)⟩,(R Z1347 u59 59),Z2045,(R u121 Z2942 121)⟩,⟨⟨(R u70 Z670 70),(R (R Z4081 u29 29) u45 45),(R u70 Z670 70),(R u70 Z670 70)⟩,(R Z1478 u125 125),Z2271,Z3372⟩,⟨Z921,Z1626,(R (R Z2461 u44 44) u64 64),Z3632⟩⟩,⟨⟨⟨(R (R Z188 u66 66) u67 67),Z3877,(R (R Z188 u66 66) u67 67),(R (R Z188 u66 66) u67 67)⟩,Z1168,Z1905,Z2806⟩,⟨⟨(R u73 Z504 73),Z4021,(R u73 Z504 73),(R u73 Z504 73)⟩,Z1382,(R (R (R Z2138 u41 41) u44 44) u58 58),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z720 71),Z4102,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1513,(R u62 Z2341 62),Z3427⟩,⟨(R Z975 u52 52),(R u50 Z1699 50),Z2486,Z3690⟩⟩,⟨⟨⟨(R u71 Z311 71),(R Z3921 u45 45),(R u71 Z311 71),(R u71 Z311 71)⟩,Z1210,Z1952,Z2844⟩,⟨⟨(R Z553 u44 44),(R Z4043 u53 53),(R Z553 u44 44),(R Z553 u44 44)⟩,Z1404,(R (R (R Z2191 u41 41) u44 44) u59 59),(R Z3262 u123 123)⟩,⟨⟨Z760,(R Z4123 u45 45),Z760,Z760⟩,Z1564,(R Z2381 u126 126),Z3509⟩,⟨Z1000,Z1760,Z2626,Z3746⟩⟩,⟨⟨⟨(R u73 (R u65 Z403 65) 73),Z3973,(R u73 (R u65 Z403 65) 73),(R u73 (R u65 Z403 65) 73)⟩,(R (R Z1293 u25 25) u58 58),(R u71 Z2002 71),Z2886⟩,⟨⟨(R u73 Z618 73),(R Z4062 u63 63),(R u73 Z618 73),(R u73 Z618 73)⟩,Z1420,Z2254,(R Z3316 u126 126)⟩,⟨⟨(R u50 Z860 50),Z4144,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1589,Z2422,Z3575⟩,⟨(R u6 Z1076 6),(R Z1821 u44 44),(R Z2694 u114 114),Z3782⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3859,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u71 Z1139 71),Z1847,(R u50 Z2765 50)⟩,⟨⟨Z460,(R Z4005 u53 53),Z460,Z460⟩,(R Z1370 u123 123),Z2054,Z3052⟩,⟨⟨(R u70 Z677 70),(R Z4086 u29 29),(R u70 Z677 70),(R u70 Z677 70)⟩,Z1492,Z2304,Z3378⟩,⟨Z933,Z1633,Z2467,Z3642⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3895,(R u70 Z271 70),(R u70 Z271 70)⟩,Z1184,(R u6 Z1923 6),(R (R Z2830 u53 53) u63 63)⟩,⟨⟨(R u73 Z512 73),(R Z4027 u53 53),(R u73 Z512 73),(R u73 Z512 73)⟩,Z1386,Z2144,(R u62 (R u61 Z3166 61) 62)⟩,⟨⟨(R u71 Z727 71),Z4107,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1530 u126 126),(R u62 Z2346 62),Z3436⟩,⟨Z979,(R u50 Z1710 50),(R u50 Z2560 50),Z3708⟩⟩,⟨⟨⟨Z315,Z3931,Z315,Z315⟩,(R u121 Z1246 121),(R u7 Z1968 7),Z2849⟩,⟨⟨Z562,Z4048,Z562,Z562⟩,Z1408,Z2201,Z3297⟩,⟨⟨Z781,Z4128,Z781,Z781⟩,Z1569,(R (R Z2406 u45 45) u63 63),Z3545⟩,⟨Z1032,Z1778,(R Z2645 u123 123),Z3756⟩⟩,⟨⟨⟨(R u73 (R u65 Z411 65) 73),Z3984,(R u73 (R u65 Z411 65) 73),(R u73 (R u65 Z411 65) 73)⟩,Z1312,Z2011,Z2896⟩,⟨⟨(R Z630 u69 69),Z4067,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1424,Z2259,Z3320⟩,⟨⟨(R (R (R Z894 u66 66) u81 81) u114 114),Z4155,(R (R (R Z894 u66 66) u81 81) u114 114),(R (R (R Z894 u66 66) u81 81) u114 114)⟩,(R Z1609 u64 64),Z2429,Z3602⟩,⟨(R u70 Z1091 70),Z1826,(R Z2699 u114 114),Z3787⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3863,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u71 Z1148 71),Z1851,(R u62 (R u50 Z2770 50) 62)⟩,⟨⟨Z474,Z4010,Z474,Z474⟩,(R Z1374 u123 123),(R u121 Z2093 121),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨⟨(R u7 Z691 7),Z4091,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u62 Z1497 62),Z2317,Z3385⟩,⟨(R (R Z950 u67 67) u81 81),Z1637,Z2473,Z3654⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3905,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1193,(R u70 Z1940 70),Z2835⟩,⟨⟨(R Z525 u67 67),Z4032,(R Z525 u67 67),(R Z525 u67 67)⟩,Z1390,(R Z2164 u122 122),Z3245⟩,⟨⟨Z735,Z4113,Z735,Z735⟩,Z1534,Z2357,Z3472⟩,⟨Z987,(R (R (R Z1742 u66 66) u97 97) u114 114),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3715⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),(R Z3951 u29 29),(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 (R u73 Z1258 73) 121),Z1979,Z2858⟩,⟨⟨Z576,Z4052,Z576,Z576⟩,Z1412,(R Z2219 u123 123),Z3307⟩,⟨⟨Z789,(R Z4134 u45 45),Z789,Z789⟩,Z1573,Z2411,Z3563⟩,⟨(R (R Z1051 u69 69) u81 81),(R (R Z1795 u67 67) u97 97),Z2680,Z3760⟩⟩,⟨⟨⟨Z433,Z3989,Z433,Z433⟩,(R Z1320 u122 122),Z2025,Z2903⟩,⟨⟨(R u6 Z648 6),(R Z4072 u53 53),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1457,Z2263,Z3333⟩,⟨⟨Z902,(R (R Z4161 u53 53) u63 63),Z902,Z902⟩,Z1614,Z2435,Z3614⟩,⟨(R u70 Z1099 70),Z1830,Z2736,Z3820⟩⟩⟩,⟨⟨⟨⟨Z162,Z3873,Z162,Z162⟩,(R u71 Z1155 71),Z1886,(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z493,Z4016,Z493,Z493⟩,Z1378,(R u121 (R u73 Z2106 73) 121),Z3096⟩,⟨⟨(R u7 Z704 7),(R Z4097 u53 53),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1508,(R Z2327 u125 125),Z3412⟩,⟨Z963,(R (R Z1661 u41 41) u49 49),Z2482,Z3663⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3913,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1200,(R u70 Z1947 70),Z2839⟩,⟨⟨Z533,Z4037,Z533,Z533⟩,Z1394,(R Z2168 u122 122),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z751,(R Z4118 u53 53),Z751,Z751⟩,(R (R Z1560 u29 29) u63 63),Z2366,Z3498⟩,⟨Z993,Z1748,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3721⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),(R Z3961 u45 45),(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1283,(R u71 Z1994 71),(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z610,Z4057,Z610,Z610⟩,Z1416,Z2250,(R Z3311 u126 126)⟩,⟨⟨(R u50 Z849 50),(R (R Z4139 u45 45) u63 63),(R u50 Z849 50),(R u50 Z849 50)⟩,Z1579,Z2418,Z3569⟩,⟨(R u6 Z1069 6),Z1800,Z2690,Z3775⟩⟩,⟨⟨⟨(R Z442 u9 9),Z3994,(R Z442 u9 9),(R Z442 u9 9)⟩,Z1339,Z2038,Z2908⟩,⟨⟨(R u70 Z661 70),(R Z4077 u29 29),(R u70 Z661 70),(R u70 Z661 70)⟩,Z1466,Z2267,Z3341⟩,⟨Z911,Z1620,Z2450,Z3618⟩,⟨Z1105,Z1836,Z2745,Z3826⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R u1 Z18 1) u5 5) u9 9),Z3831,(R (R (R u1 Z18 1) u5 5) u9 9),(R (R (R u1 Z18 1) u5 5) u9 9)⟩,(R u7 Z1127 7),Z1842,(R Z2752 u125 125)⟩,⟨⟨(R u73 Z454 73),Z4000,(R u73 Z454 73),(R u73 Z454 73)⟩,Z1353,Z2048,(R u121 Z2943 121)⟩,⟨⟨(R u70 Z673 70),(R Z4082 u29 29),(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1479 u125 125),Z2272,Z3373⟩,⟨Z924,Z1627,Z2462,Z3633⟩⟩,⟨⟨⟨(R (R Z189 u66 66) u67 67),Z3878,(R (R Z189 u66 66) u67 67),(R (R Z189 u66 66) u67 67)⟩,Z1172,(R u6 Z1918 6),Z2812⟩,⟨⟨Z506,Z4022,Z506,Z506⟩,Z1383,(R (R (R Z2140 u41 41) u44 44) u58 58),(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z721 71),Z4103,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1518,Z2342,Z3432⟩,⟨(R Z976 u52 52),(R u50 Z1701 50),Z2487,Z3691⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3923,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1212,Z1958,Z2845⟩,⟨⟨Z557,Z4044,Z557,Z557⟩,Z1405,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z761,Z4124,Z761,Z761⟩,Z1565,Z2382,Z3510⟩,⟨Z1001,Z1763,(R Z2641 u123 123),Z3750⟩⟩,⟨⟨⟨(R u73 (R u65 Z405 65) 73),(R Z3977 u63 63),(R u73 (R u65 Z405 65) 73),(R u73 (R u65 Z405 65) 73)⟩,(R Z1295 u58 58),(R u71 Z2003 71),Z2890⟩,⟨⟨(R u73 Z619 73),(R Z4063 u29 29),(R u73 Z619 73),(R u73 Z619 73)⟩,Z1421,Z2255,Z3317⟩,⟨⟨(R u50 Z863 50),(R Z4146 u63 63),(R u50 Z863 50),(R u50 Z863 50)⟩,Z1595,Z2424,Z3577⟩,⟨(R u6 Z1077 6),(R (R Z1823 u44 44) u52 52),(R Z2695 u114 114),Z3783⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3860,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u71 Z1142 71),Z1848,(R u50 Z2766 50)⟩,⟨⟨Z463,(R Z4006 u53 53),Z463,Z463⟩,(R Z1371 u123 123),Z2059,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨(R u70 Z679 70),(R Z4087 u29 29),(R u70 Z679 70),(R u70 Z679 70)⟩,Z1493,Z2306,Z3380⟩,⟨Z942,Z1634,Z2468,Z3645⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3899,(R u70 Z272 70),(R u70 Z272 70)⟩,Z1186,(R u6 Z1925 6),(R (R Z2832 u53 53) u63 63)⟩,⟨⟨(R u73 Z513 73),Z4028,(R u73 Z513 73),(R u73 Z513 73)⟩,Z1387,Z2154,(R u62 (R u61 Z3167 61) 62)⟩,⟨⟨(R u71 Z729 71),(R Z4108 u53 53),(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1531 u126 126),(R u62 Z2348 62),Z3437⟩,⟨Z981,Z1715,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3710⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z3933,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u121 Z1249 121),(R u7 Z1976 7),Z2850⟩,⟨⟨Z570,(R Z4049 u29 29),Z570,Z570⟩,Z1409,Z2203,Z3298⟩,⟨⟨Z784,Z4129,Z784,Z784⟩,Z1570,(R (R Z2408 u45 45) u63 63),Z3546⟩,⟨Z1034,Z1780,(R Z2646 u123 123),Z3757⟩⟩,⟨⟨⟨(R u73 (R u65 Z412 65) 73),Z3986,(R u73 (R u65 Z412 65) 73),(R u73 (R u65 Z412 65) 73)⟩,(R Z1317 u122 122),Z2016,Z2897⟩,⟨⟨Z633,(R Z4068 u45 45),Z633,Z633⟩,Z1426,Z2260,Z3321⟩,⟨⟨(R (R (R Z895 u66 66) u81 81) u114 114),(R Z4157 u63 63),(R (R (R Z895 u66 66) u81 81) u114 114),(R (R (R Z895 u66 66) u81 81) u114 114)⟩,(R Z1610 u64 64),Z2430,Z3610⟩,⟨(R u70 Z1093 70),Z1827,Z2729,Z3789⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3864,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u71 Z1150 71),Z1852,(R u62 (R u50 Z2771 50) 62)⟩,⟨⟨Z480,(R Z4013 u63 63),Z480,Z480⟩,Z1375,(R u121 Z2096 121),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨⟨(R u7 Z694 7),(R Z4093 u45 45),(R u7 Z694 7),(R u7 Z694 7)⟩,(R u62 Z1499 62),(R Z2323 u125 125),Z3386⟩,⟨Z951,Z1638,Z2475,Z3656⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3907,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1194,(R u70 Z1941 70),Z2836⟩,⟨⟨Z527,Z4033,Z527,Z527⟩,Z1391,Z2165,Z3246⟩,⟨⟨Z739,(R Z4114 u45 45),Z739,Z739⟩,Z1539,Z2359,Z3488⟩,⟨Z989,(R (R (R Z1743 u66 66) u97 97) u114 114),Z2594,Z3716⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z3953,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 (R u73 Z1261 73) 121),(R u71 Z1988 71),Z2859⟩,⟨⟨Z577,Z4053,Z577,Z577⟩,Z1413,(R Z2220 u123 123),Z3308⟩,⟨⟨Z790,(R (R Z4135 u45 45) u53 53),Z790,Z790⟩,Z1575,Z2412,Z3564⟩,⟨(R (R Z1053 u69 69) u81 81),(R (R Z1796 u67 67) u97 97),Z2681,Z3761⟩⟩,⟨⟨⟨Z434,Z3990,Z434,Z434⟩,(R Z1321 u122 122),Z2028,Z2904⟩,⟨⟨(R u6 Z650 6),Z4073,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1460,Z2264,Z3335⟩,⟨⟨Z903,Z4162,Z903,Z903⟩,Z1615,Z2437,Z3615⟩,⟨(R u70 Z1100 70),Z1831,Z2738,Z3823⟩⟩⟩,⟨⟨⟨⟨Z163,Z3874,Z163,Z163⟩,(R u71 Z1156 71),Z1892,(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R Z495 u9 9),Z4017,(R Z495 u9 9),(R Z495 u9 9)⟩,Z1379,(R u121 (R u73 Z2109 73) 121),Z3097⟩,⟨⟨(R u7 Z706 7),Z4098,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1509,(R Z2328 u125 125),Z3413⟩,⟨Z972,Z1693,Z2483,Z3670⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3915,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1202,(R u70 Z1949 70),Z2840⟩,⟨⟨(R Z550 u44 44),Z4038,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1395,(R Z2169 u122 122),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z752,Z4119,Z752,Z752⟩,Z1561,Z2368,Z3501⟩,⟨Z994,Z1751,Z2621,Z3722⟩⟩,⟨⟨⟨(R u73 (R u65 Z396 65) 73),Z3967,(R u73 (R u65 Z396 65) 73),(R u73 (R u65 Z396 65) 73)⟩,Z1286,(R u71 Z1997 71),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨(R u73 Z612 73),(R Z4058 u53 53),(R u73 Z612 73),(R u73 Z612 73)⟩,Z1417,Z2251,(R Z3312 u126 126)⟩,⟨⟨(R u50 Z852 50),Z4141,(R u50 Z852 50),(R u50 Z852 50)⟩,Z1581,Z2419,Z3570⟩,⟨(R u6 Z1071 6),Z1803,Z2691,Z3776⟩⟩,⟨⟨⟨(R Z443 u9 9),Z3996,(R Z443 u9 9),(R Z443 u9 9)⟩,(R (R Z1344 u25 25) u59 59),Z2040,Z2909⟩,⟨⟨(R u70 Z664 70),(R Z4078 u29 29),(R u70 Z664 70),(R u70 Z664 70)⟩,Z1468,Z2268,Z3351⟩,⟨Z913,Z1621,(R (R Z2456 u44 44) u64 64),Z3619⟩,⟨Z1110,Z1837,(R Z2747 u125 125),Z3827⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3854,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u7 Z1129 7),Z1845,Z2753⟩,⟨⟨(R u73 Z457 73),Z4003,(R u73 Z457 73),(R u73 Z457 73)⟩,Z1354,Z2049,(R u121 Z2944 121)⟩,⟨⟨(R u70 Z674 70),(R Z4084 u29 29),(R u70 Z674 70),(R u70 Z674 70)⟩,(R Z1480 u125 125),Z2274,Z3375⟩,⟨Z929,Z1628,Z2464,Z3635⟩⟩,⟨⟨⟨(R (R Z190 u66 66) u67 67),Z3879,(R (R Z190 u66 66) u67 67),(R (R Z190 u66 66) u67 67)⟩,Z1178,(R u6 Z1920 6),Z2813⟩,⟨⟨Z507,(R Z4023 u45 45),Z507,Z507⟩,Z1384,(R (R (R Z2141 u41 41) u44 44) u58 58),(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z723 71),(R Z4104 u45 45),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1519,(R u62 Z2343 62),Z3433⟩,⟨(R Z977 u52 52),(R u50 Z1705 50),(R u121 Z2525 121),Z3696⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3927,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1213,(R u7 Z1965 7),Z2846⟩,⟨⟨Z560,Z4045,Z560,Z560⟩,Z1406,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3295⟩,⟨⟨Z771,Z4126,Z771,Z771⟩,Z1566,Z2387,Z3512⟩,⟨Z1002,Z1768,(R Z2642 u123 123),Z3752⟩⟩,⟨⟨⟨(R u73 (R u65 Z408 65) 73),Z3980,(R u73 (R u65 Z408 65) 73),(R u73 (R u65 Z408 65) 73)⟩,Z1296,(R u71 Z2004 71),Z2891⟩,⟨⟨Z622,Z4064,Z622,Z622⟩,Z1422,Z2257,Z3318⟩,⟨⟨Z866,(R Z4153 u53 53),Z866,Z866⟩,Z1598,Z2425,Z3578⟩,⟨(R u70 Z1086 70),(R (R Z1824 u44 44) u52 52),(R Z2696 u114 114),Z3784⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3861,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u71 Z1144 71),Z1849,(R u62 Z2767 62)⟩,⟨⟨Z466,Z4007,Z466,Z466⟩,(R Z1372 u123 123),Z2061,(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨⟨Z682,(R (R Z4089 u29 29) u63 63),Z682,Z682⟩,(R u62 Z1494 62),Z2307,Z3382⟩,⟨(R (R Z945 u67 67) u81 81),Z1635,Z2470,Z3652⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3900,(R u70 Z273 70),(R u70 Z273 70)⟩,Z1187,(R u70 Z1935 70),Z2833⟩,⟨⟨(R u73 Z516 73),Z4029,(R u73 Z516 73),(R u73 Z516 73)⟩,Z1388,Z2156,(R u62 (R u61 Z3168 61) 62)⟩,⟨⟨(R u71 Z730 71),Z4109,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1532 u126 126),(R Z2351 u45 45),Z3439⟩,⟨Z985,Z1730,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3712⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),(R Z3937 u63 63),(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 (R u73 Z1252 73) 121),(R u7 Z1977 7),Z2855⟩,⟨⟨Z574,Z4050,Z574,Z574⟩,Z1410,Z2214,Z3299⟩,⟨⟨Z786,(R Z4131 u63 63),Z786,Z786⟩,Z1571,Z2409,Z3550⟩,⟨Z1039,Z1789,Z2678,Z3758⟩⟩,⟨⟨⟨(R u73 Z417 73),(R Z3987 u29 29),(R u73 Z417 73),(R u73 Z417 73)⟩,(R Z1318 u122 122),Z2019,Z2898⟩,⟨⟨(R u6 Z644 6),Z4069,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1455,Z2261,Z3328⟩,⟨⟨(R (R (R Z896 u66 66) u81 81) u114 114),(R Z4158 u53 53),(R (R (R Z896 u66 66) u81 81) u114 114),(R (R (R Z896 u66 66) u81 81) u114 114)⟩,(R Z1612 u64 64),Z2431,Z3611⟩,⟨(R u70 Z1095 70),Z1828,Z2732,Z3791⟩⟩⟩,⟨⟨⟨⟨Z141,Z3866,Z141,Z141⟩,(R u71 Z1152 71),(R (R (R Z1876 u5 5) u45 45) u53 53),Z2782⟩,⟨⟨Z481,(R Z4014 u63 63),Z481,Z481⟩,Z1376,(R u121 (R u73 Z2100 73) 121),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨⟨(R u7 Z695 7),Z4094,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u62 Z1500 62),(R Z2325 u125 125),Z3388⟩,⟨Z952,Z1639,Z2477,Z3658⟩⟩,⟨⟨⟨(R u70 (R (R Z280 u66 66) u69 69) 70),Z3909,(R u70 (R (R Z280 u66 66) u69 69) 70),(R u70 (R (R Z280 u66 66) u69 69) 70)⟩,Z1196,(R u70 Z1944 70),Z2837⟩,⟨⟨Z528,(R Z4034 u29 29),Z528,Z528⟩,Z1392,(R Z2166 u122 122),Z3247⟩,⟨⟨Z746,Z4115,Z746,Z746⟩,Z1540,Z2360,Z3489⟩,⟨Z990,(R (R (R Z1744 u66 66) u97 97) u114 114),(R (R (R Z2615 u49 49) u52 52) u59 59),Z3718⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z3957,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1269,(R u71 Z1991 71),Z2862⟩,⟨⟨Z578,(R Z4054 u45 45),Z578,Z578⟩,Z1414,(R Z2221 u123 123),Z3309⟩,⟨⟨(R u1 Z795 1),(R Z4136 u45 45),(R u1 Z795 1),(R u1 Z795 1)⟩,Z1576,Z2414,Z3566⟩,⟨(R (R Z1056 u69 69) u81 81),(R (R Z1798 u67 67) u97 97),Z2682,Z3762⟩⟩,⟨⟨⟨Z437,Z3992,Z437,Z437⟩,Z1322,Z2033,Z2906⟩,⟨⟨(R u6 Z651 6),Z4074,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1462,Z2265,Z3337⟩,⟨⟨Z905,(R Z4164 u63 63),Z905,Z905⟩,Z1617,Z2439,Z3616⟩,⟨(R u70 Z1102 70),Z1833,Z2739,Z3824⟩⟩⟩,⟨⟨⟨⟨Z164,Z3875,Z164,Z164⟩,Z1158,(R (R Z1900 u69 69) u97 97),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R u73 Z501 73),(R Z4018 u29 29),(R u73 Z501 73),(R u73 Z501 73)⟩,Z1380,Z2117,Z3098⟩,⟨⟨(R u71 Z714 71),Z4099,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1510,Z2329,Z3415⟩,⟨(R Z973 u52 52),(R u50 Z1696 50),Z2484,Z3683⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3917,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1204,(R u70 Z1950 70),Z2841⟩,⟨⟨(R Z551 u44 44),(R Z4039 u45 45),(R Z551 u44 44),(R Z551 u44 44)⟩,Z1402,Z2170,(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z755,Z4120,Z755,Z755⟩,Z1562,(R Z2379 u126 126),Z3506⟩,⟨Z998,Z1752,Z2623,Z3724⟩⟩,⟨⟨⟨(R u73 (R u65 Z399 65) 73),(R Z3969 u53 53),(R u73 (R u65 Z399 65) 73),(R u73 (R u65 Z399 65) 73)⟩,(R (R Z1291 u25 25) u58 58),(R u71 Z1999 71),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨(R u73 Z613 73),Z4059,(R u73 Z613 73),(R u73 Z613 73)⟩,Z1418,Z2252,(R Z3313 u126 126)⟩,⟨⟨(R u50 Z854 50),(R Z4142 u53 53),(R u50 Z854 50),(R u50 Z854 50)⟩,Z1585,Z2420,Z3572⟩,⟨(R u6 Z1073 6),Z1806,Z2692,Z3778⟩⟩,⟨⟨⟨(R u73 Z450 73),(R Z3997 u45 45),(R u73 Z450 73),(R u73 Z450 73)⟩,(R (R Z1345 u25 25) u59 59),Z2042,Z2910⟩,⟨⟨(R u70 Z667 70),(R Z4079 u29 29),(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1476 u125 125),Z2269,Z3352⟩,⟨Z916,Z1622,(R (R Z2458 u44 44) u64 64),Z3620⟩,⟨(R u7 Z1116 7),Z1839,(R Z2748 u125 125),Z3828⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
