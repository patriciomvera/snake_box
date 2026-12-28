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
private def s1643516 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 105015911211163) (lf 61030076801099) (lf 109963377180726)) (node (lf 50031738740763) (lf 118210990497987) (lf 1657386792662171696) (lf 50031738740763)) (node (lf 1368103) (lf 16040714443) (lf 3211535) (lf 1368103)) (node (lf 4228243495) (lf 794717) (lf 3424613) (lf 4228243495))) (node (node (lf 148439304618014) (lf 69823216705591) (lf 925805) (lf 1638472)) (node (lf 6241624093) (lf 1477220814650114056) (lf 203416228479026) (lf 6241624093)) (node (lf 1035923583082487970) (lf 132506252353737) (lf 3211569) (lf 1035923583082487970)) (node (lf 1369121227842879528) (lf 69825364451415) (lf 3457393) (lf 1369121227842879528))) (node (node (lf 237589) (lf 1144019321196232862) (lf 62129856897071) (lf 123159664394326)) (node (lf 6375858207) (lf 120410416439491) (lf 69826438225983) (lf 6375858207)) (node (lf 102816082665643) (lf 1761367) (lf 3350935) (lf 102816082665643)) (node (lf 3959840787) (lf 811075) (lf 3473789) (lf 3959840787))) (node (node (lf 118209782210711) (lf 5167980613) (lf 140203773485287) (lf 131957099724906)) (node (lf 2886000675) (lf 14832771277) (lf 3219847) (lf 2886000675)) (node (lf 7315365933) (lf 15101272217) (lf 3359063) (lf 7315365933)) (node (lf 855785096552431766) (lf 13208364209366475784230) (lf 123155503644696) (lf 855785096552431766)))) (node (node (node (lf 13020446866) (lf 103366643761306) (lf 130307900137643) (lf 126456051843126)) (node (lf 87421711769747) (lf 127008023060679) (lf 141303419363505) (lf 87421711769747)) (node (lf 56628003266595) (lf 53331750412361) (lf 3326223) (lf 56628003266595)) (node (lf 11879702695) (lf 761885) (lf 3408231) (lf 11879702695))) (node (node (lf 13825851550) (lf 11732412989545260630046) (lf 892973) (lf 1884262)) (node (lf 14832345243) (lf 128107132035269) (lf 1908953) (lf 14832345243)) (node (lf 10920724719606218145828) (lf 712787) (lf 3473717) (lf 10920724719606218145828)) (node (lf 97318457409704) (lf 53332555735073) (lf 3424627) (lf 97318457409704))) (node (node (lf 30238247673875) (lf 5033746499) (lf 69826438291535) (lf 139652339056726)) (node (lf 10671579287) (lf 1053955576194228418) (lf 141304358887615) (lf 10671579287)) (node (lf 102816082649251) (lf 1540282755446259734) (lf 3424585) (lf 102816082649251)) (node (lf 1387141674337452052) (lf 7181459491) (lf 3383707) (lf 1387141674337452052))) (node (node (lf 18143619768341) (lf 112163609419970) (lf 140203773485231) (lf 18143619768341)) (node (lf 93469629776035) (lf 15906611405) (lf 3416479) (lf 93469629776035)) (node (lf 15906218155) (lf 12765570287955625001034) (lf 3490135) (lf 15906218155)) (node (lf 3825655833) (lf 127558852591782) (lf 139648178307096) (lf 3825655833)))) (node (node (node (lf 11275534473) (lf 499771) (lf 1071986469458493610) (lf 1523770)) (node (lf 120407194820755) (lf 127008023109831) (lf 9445818464107210014896) (lf 120407194820755)) (node (lf 100617059377319) (lf 62128917192777) (lf 3244315) (lf 100617059377319)) (node (lf 12819226795) (lf 123160135041180) (lf 3359083) (lf 12819226795))) (node (node (lf 10403111059) (lf 140200551866551) (lf 131957302050988) (lf 117661166649416)) (node (lf 14832345237) (lf 8560262138234951729288) (lf 17248886969) (lf 14832345237)) (node (lf 101716705222793) (lf 6107619411) (lf 3408183) (lf 101716705222793)) (node (lf 450611) (lf 1153045214430691536) (lf 3252619) (lf 450611))) (node (node (lf 10256632915856673923090) (lf 13624729795) (lf 140203907735787) (lf 139652607492186)) (node (lf 1297054836638056472) (lf 5436448837) (lf 17114710206) (lf 1297054836638056472)) (node (lf 837765199746654370) (lf 118761685827734) (lf 3260747) (lf 837765199746654370)) (node (lf 11437260579666835947558) (lf 195719646969892) (lf 3506559) (lf 11437260579666835947558))) (node (node (lf 101715631349897) (lf 56629748359235) (lf 9372026984762366017710) (lf 101715631349897)) (node (lf 3020234789) (lf 5302214727) (lf 3547567) (lf 3020234789)) (node (lf 12684992677) (lf 14765744282) (lf 3375457) (lf 12684992677)) (node (lf 12416639129) (lf 132506789404841) (lf 109962437656616) (lf 12416639129)))) (node (node (node (lf 1417373) (lf 12685099180) (lf 7584194667) (lf 126456320278586)) (node (lf 1286173) (lf 1035945575865442498) (lf 9445818463007429755056) (lf 1286173)) (node (lf 127005338427555) (lf 123709085573321) (lf 3277089) (lf 127005338427555)) (node (lf 16040583343) (lf 69825498701911) (lf 3309935) (lf 16040583343))) (node (node (lf 1946329107) (lf 140200551833759) (lf 62129856929895) (lf 128656283091016)) (node (lf 4228112411) (lf 12175328513094859710530) (lf 25502253116) (lf 4228112411)) (node (lf 8560118009301034123400) (lf 186923151409172) (lf 3359035) (lf 8560118009301034123400)) (node (lf 3959873587) (lf 1153045214162190496) (lf 3375485) (lf 3959873587))) (node (node (lf 118208171548823) (lf 4899512387) (lf 132507192058063) (lf 139653010145376)) (node (lf 123705863938201) (lf 13758980293) (lf 141304291786976) (lf 123705863938201)) (node (lf 3020251173) (lf 14564384969) (lf 3391829) (lf 3020251173)) (node (lf 105015642742935) (lf 1612349146651181126) (lf 1245208) (lf 105015642742935))) (node (node (lf 7969822190145161576584) (lf 56630687948871) (lf 9372022478413690945710) (lf 7969822190145161576584)) (node (lf 94569275629730) (lf 14027448523) (lf 3195149) (lf 94569275629730)) (node (lf 3288719399) (lf 6510321755) (lf 3490145) (lf 3288719399)) (node (lf 33539064487963) (lf 16175145129) (lf 131952670539816) (lf 33539064487963))))) (node (node (node (node (lf 1335443) (lf 104466222637226) (lf 13355938164705535475786) (lf 117659958689846)) (node (lf 50031738707987) (lf 127007083520195) (lf 1657386792527724592) (lf 50031738707987)) (node (lf 56627600613411) (lf 16040714439) (lf 3244303) (lf 56627600613411)) (node (lf 7449468967) (lf 6510321693) (lf 3457381) (lf 7449468967))) (node (node (lf 1433759) (lf 69823216705583) (lf 7584194637) (lf 1753174)) (node (lf 10805813403) (lf 1477224663142137864) (lf 2105577) (lf 10805813403)) (node (lf 1035927981531652258) (lf 1008921229322191048) (lf 3375413) (lf 1035927981531652258)) (node (lf 1369155862660497452) (lf 69825364418591) (lf 3482023) (lf 1369155862660497452))) (node (node (lf 10470203538) (lf 1144019320927797406) (lf 69826572574799) (lf 126458199326806)) (node (lf 10805829787) (lf 129207314800843) (lf 210015244632158) (lf 10805829787)) (node (lf 102815948431523) (lf 1540282755446358086) (lf 3547567) (lf 102815948431523)) (node (lf 4094058533) (lf 811043) (lf 3506557) (lf 4094058533))) (node (node (lf 819742003801809042) (lf 5167980613) (lf 131407411994831) (lf 139653681234026)) (node (lf 11208532131) (lf 15906513101) (lf 3227907) (lf 11208532131)) (node (lf 11879686315) (lf 14564270233) (lf 3408215) (lf 11879686315)) (node (lf 104465886920854) (lf 131407143297191) (lf 126454038577176) (lf 104465886920854)))) (node (node (node (lf 40134926082057) (lf 104466155389082) (lf 131407411765419) (lf 128655075131446)) (node (lf 120407194837147) (lf 118211393151171) (lf 141303419314385) (lf 120407194837147)) (node (lf 96218610196643) (lf 62128917192783) (lf 3277079) (lf 96218610196643)) (node (lf 12819243183) (lf 123709890977997) (lf 3424615) (lf 12819243183))) (node (node (lf 1812111379) (lf 11732696719070832476190) (lf 132507057873101) (lf 1917034)) (node (lf 10805813397) (lf 128107668906181) (lf 1908921) (lf 10805813397)) (node (lf 97318121824421) (lf 745555) (lf 3506485) (lf 97318121824421)) (node (lf 131953275027628) (lf 1585320401457348688) (lf 3473779) (lf 131953275027628))) (node (node (lf 30238650343447) (lf 6644392003) (lf 69826438291503) (lf 123159932829786)) (node (lf 12819095707) (lf 1053962173398212802) (lf 17181958382) (lf 12819095707)) (node (lf 129204361715875) (lf 12617996332616565440534) (lf 3457353) (lf 129204361715875)) (node (lf 1387139474911428628) (lf 7315677253) (lf 3408255) (lf 1387139474911428628))) (node (node (lf 13745439023113) (lf 13691822274) (lf 140203773452495) (lf 13745439023113)) (node (lf 1351717) (lf 5436465227) (lf 3449251) (lf 1351717)) (node (lf 11879686309) (lf 12765570287955625000986) (lf 3359067) (lf 11879686309)) (node (lf 3825541145) (lf 1071984270166769830) (lf 100066832859176) (lf 3825541145)))) (node (node (node (lf 13423018121) (lf 4094124077) (lf 129758144315562) (lf 109963645616186)) (node (lf 120409073901723) (lf 963883583378350274) (lf 8892402629997261095088) (lf 120409073901723)) (node (lf 127005338443943) (lf 12396644407632502292552) (lf 3277083) (lf 127005338443943)) (node (lf 16040452267) (lf 53332690034775) (lf 3391851) (lf 16040452267))) (node (node (lf 84672462880915) (lf 140200551866543) (lf 130307833036972) (lf 119860189937736)) (node (lf 14832607389) (lf 8560262142083443769480) (lf 17248755897) (lf 14832607389)) (node (lf 8560118009301034123428) (lf 5839151171) (lf 3424567) (lf 8560118009301034123428)) (node (lf 483379) (lf 1013430876934635680) (lf 3449251) (lf 483379))) (node (node (lf 87421443301523) (lf 111063963566275) (lf 132507192090831) (lf 126458870415456)) (node (lf 1297089471455674396) (lf 6241787981) (lf 17249067249) (lf 1297089471455674396)) (node (lf 1053937981860438178) (lf 14430027926) (lf 3178833) (lf 1053937981860438178)) (node (lf 11437260579666835947542) (lf 1603340847549022244) (lf 92369177608216) (lf 11437260579666835947542))) (node (node (lf 7969714099905612644488) (lf 56630151028807) (lf 8855513644349823500462) (lf 7969714099905612644488)) (node (lf 335909) (lf 7449731147) (lf 3383707) (lf 335909)) (node (lf 15906218149) (lf 120960977551514) (lf 3408225) (lf 15906218149)) (node (lf 12416524441) (lf 15638257865) (lf 117659019165736) (lf 12416524441)))) (node (node (node (lf 1679517) (lf 12685099164) (lf 7584194667) (lf 128655343566906)) (node (lf 1946378261) (lf 1646665) (lf 811091) (lf 1946378261)) (node (lf 127005875298467) (lf 132505178595529) (lf 3408169) (lf 127005875298467)) (node (lf 8781505959783715651750) (lf 53332690001951) (lf 3375473) (lf 8781505959783715651750))) (node (node (lf 172051) (lf 860289795624386718) (lf 69826572574827) (lf 131954818023496)) (node (lf 6375596059) (lf 120410416455883) (lf 25502122044) (lf 6375596059)) (node (lf 8560118009301034107016) (lf 186922480205844) (lf 3440955) (lf 8560118009301034107016)) (node (lf 3691405347) (lf 9445746396616225063072) (lf 3391869) (lf 3691405347))) (node (node (lf 118209782161559) (lf 5167947843) (lf 132507192058031) (lf 128658296356966)) (node (lf 88521290514584) (lf 14832738507) (lf 3162371) (lf 88521290514584)) (node (lf 4094042157) (lf 14564384921) (lf 3424597) (lf 4094042157)) (node (lf 104465954168998) (lf 1612349146651181094) (lf 109961363914776) (lf 104465954168998))) (node (node (lf 7969822190145161560200) (lf 12027664488512367419458) (lf 1974385) (lf 7969822190145161560200)) (node (lf 11275640994) (lf 14027448519) (lf 3244301) (lf 11275640994)) (node (lf 4228259887) (lf 6510321755) (lf 3514795) (lf 4228259887)) (node (lf 11584834534455804051498) (lf 132506789159081) (lf 139649252048936) (lf 11584834534455804051498))))) (node (node (node (node (lf 1597587) (lf 104466222637210) (lf 13355938164705535475754) (lf 119858981978166)) (node (lf 10404224882845128286226) (lf 118211393167559) (lf 141303419363561) (lf 10404224882845128286226)) (node (lf 56628003282983) (lf 1071971074416656582) (lf 3260687) (lf 56628003282983)) (node (lf 7449600047) (lf 6510321741) (lf 3506533) (lf 7449600047))) (node (node (lf 1695903) (lf 69823216705567) (lf 7584194605) (lf 1785946)) (node (lf 10537361557) (lf 128106595147973) (lf 2105561) (lf 10537361557)) (node (lf 1384489) (lf 1080978823360118984) (lf 3391797) (lf 1384489)) (node (lf 132503030849705) (lf 1843297) (lf 3359091) (lf 132503030849705))) (node (node (lf 10470228117) (lf 4765294659) (lf 69826572574767) (lf 128657222615126)) (node (lf 10805829783) (lf 129207314768067) (lf 210015244632126) (lf 10805829783)) (node (lf 129204227498147) (lf 1540282755446358038) (lf 3342663) (lf 129204227498147)) (node (lf 3422855189) (lf 7181492323) (lf 3539325) (lf 3422855189))) (node (node (lf 963857191877664914) (lf 598085) (lf 131407411994799) (lf 139654083887216)) (node (lf 11476967587) (lf 14832738501) (lf 3326211) (lf 11476967587)) (node (lf 11611234469) (lf 1794139) (lf 3424599) (lf 11611234469)) (node (lf 1515577) (lf 130857454854342) (lf 128653061865496) (lf 1515577)))) (node (node (node (lf 145140367032329) (lf 1548349) (lf 130857723322570) (lf 131953610063926)) (node (lf 120407060603027) (lf 127007486173379) (lf 141303419117745) (lf 120407060603027)) (node (lf 100616656707747) (lf 53331750395977) (lf 3375385) (lf 100616656707747)) (node (lf 16040468655) (lf 123709890977949) (lf 3457383) (lf 16040468655))) (node (node (lf 10134659219) (lf 105015911309487) (lf 132507057873069) (lf 1966192)) (node (lf 14832378013) (lf 8560262142083443769540) (lf 1777849) (lf 14832378013)) (node (lf 101716705222823) (lf 680003) (lf 3522869) (lf 101716705222823)) (node (lf 131953275027624) (lf 1585320401457348640) (lf 3506547) (lf 131953275027624))) (node (node (lf 47832447000599) (lf 13356277955) (lf 110620845065368920025317422) (lf 126458467762266)) (node (lf 12819095703) (lf 5436448843) (lf 140754603065534) (lf 12819095703)) (node (lf 129205167055019) (lf 14497276102) (lf 3490121) (lf 129205167055019)) (node (lf 1387141673934684180) (lf 195720318304324) (lf 3441023) (lf 1387141673934684180))) (node (node (lf 84626873552489231146975240) (lf 13691846853) (lf 140203773452463) (lf 84626873552489231146975240)) (node (lf 2751766563) (lf 6376005711) (lf 3482023) (lf 2751766563)) (node (lf 12685025453) (lf 121510733373595) (lf 3391835) (lf 12685025453)) (node (lf 1405154423445192728) (lf 130857387475110) (lf 102265856147496) (lf 1405154423445192728)))) (node (node (node (lf 13423149193) (lf 499757) (lf 130857655943338) (lf 117660227125306)) (node (lf 120409073868947) (lf 1035941177416278210) (lf 9445818464107209818288) (lf 120409073868947)) (node (lf 127005875314855) (lf 12396716465226540220488) (lf 3178785) (lf 127005875314855)) (node (lf 12819226791) (lf 53332690034767) (lf 3457387) (lf 12819226791))) (node (node (lf 1220629) (lf 140200551866527) (lf 131957301805228) (lf 123158724870216)) (node (lf 2214846491) (lf 8560262142083443753096) (lf 140753059381432) (lf 2214846491)) (node (lf 8560081976655523119240) (lf 5570600981) (lf 3506487) (lf 8560081976655523119240)) (node (lf 417827) (lf 1153045214430691488) (lf 3187075) (lf 417827))) (node (node (lf 118207768879251) (lf 1613893) (lf 132507192090799) (lf 128657893703776)) (node (lf 88521357631641) (lf 6241755205) (lf 17249067233) (lf 88521357631641)) (node (lf 1053944579064430763) (lf 123709622509769) (lf 3342673) (lf 1053944579064430763)) (node (lf 11437233557518980268054) (lf 195720318058532) (lf 100065759117336) (lf 11437233557518980268054))) (node (node (lf 7969822190145161576596) (lf 56630687899719) (lf 9372026984762365821102) (lf 7969822190145161576596)) (node (lf 368677) (lf 6375989319) (lf 3227913) (lf 368677)) (node (lf 15906349229) (lf 14698496154) (lf 3440993) (lf 15906349229)) (node (lf 1531963) (lf 15638257833) (lf 123156577386536) (lf 1531963)))) (node (node (node (lf 1679533) (lf 12684984476) (lf 893035) (lf 131953878499386)) (node (lf 4093911069) (lf 44535120453701) (lf 811059) (lf 4093911069)) (node (lf 127005875364007) (lf 132506252353743) (lf 3260715) (lf 127005875364007)) (node (lf 1450033) (lf 69825498701903) (lf 3408241) (lf 1450033))) (node (node (lf 1946361877) (lf 1144019321196298414) (lf 69826572574823) (lf 139651399532616)) (node (lf 4228112407) (lf 120410282221763) (lf 208914457788476) (lf 4228112407)) (node (lf 1400875) (lf 1531274456344330260) (lf 3522875) (lf 1400875)) (node (lf 3691405331) (lf 843875) (lf 3416479) (lf 3691405331))) (node (node (lf 118208171532435) (lf 5167947843) (lf 140203907735759) (lf 131956831289446)) (node (lf 123156108132508) (lf 15906480331) (lf 3187075) (lf 123156108132508)) (node (lf 7315267629) (lf 15101272265) (lf 3473749) (lf 7315267629)) (node (lf 104465954168982) (lf 1612345298024710182) (lf 117657945423896) (lf 104465954168982))) (node (node (lf 1269787) (lf 12027736546106405347394) (lf 62129856946257) (lf 1269787)) (node (lf 11544076450) (lf 16040730831) (lf 3326221) (lf 11544076450)) (node (lf 7449485359) (lf 53332555816989) (lf 3375461) (lf 7449485359)) (node (lf 11584834534455804051482) (lf 15638012073) (lf 102266795671606) (lf 11584834534455804051482))))) (node (node (node (node (lf 1597603) (lf 855787295844155546) (lf 131407546245323) (lf 123157516910646)) (node (lf 10404368998033204142098) (lf 127007486189767) (lf 132507192074449) (lf 10404368998033204142098)) (node (lf 56628540153895) (lf 1712209) (lf 3293455) (lf 56628540153895)) (node (lf 11879702699) (lf 761933) (lf 3359079) (lf 11879702699))) (node (node (lf 1695919) (lf 69823216672799) (lf 893005) (lf 1835104)) (node (lf 12684861595) (lf 128107668906183) (lf 2105529) (lf 12684861595)) (node (lf 26940786663461) (lf 1080987069898670284) (lf 3424565) (lf 26940786663461)) (node (lf 132503030833321) (lf 53332690051153) (lf 3391859) (lf 132503030833321))) (node (node (lf 1237015) (lf 5033730115) (lf 69826438324327) (lf 131955757547606)) (node (lf 12819112095) (lf 981897982156300482) (lf 210015244501054) (lf 12819112095)) (node (lf 129205167038635) (lf 1540278906820018198) (lf 3408201) (lf 129205167038635)) (node (lf 1387141674337452068) (lf 6913024067) (lf 3359103) (lf 1387141674337452068))) (node (node (lf 963870386419851410) (lf 630853) (lf 140203773485263) (lf 963870386419851410)) (node (lf 11476983971) (lf 15906480325) (lf 3350935) (lf 11476983971)) (node (lf 12684992683) (lf 52233044189259) (lf 3473751) (lf 12684992683)) (node (lf 3825655849) (lf 130857454854310) (lf 131951596797976) (lf 3825655849)))) (node (node (node (lf 110512261243017) (lf 4094124061) (lf 130857723322538) (lf 139650191573046)) (node (lf 120409073885339) (lf 127008023044291) (lf 9445818464107210014928) (lf 120409073885339)) (node (lf 127004935774371) (lf 62127843418185) (lf 3490073) (lf 127004935774371)) (node (lf 11745452199) (lf 121510666272924) (lf 3506535) (lf 11745452199))) (node (node (lf 10403094675) (lf 105015911309471) (lf 131957302051020) (lf 2080894)) (node (lf 12684861589) (lf 8560226109437932765320) (lf 17248887001) (lf 12684861589)) (node (lf 101716705222821) (lf 679955) (lf 3359031) (lf 101716705222821)) (node (lf 131953275011240) (lf 141302345474209) (lf 3539315) (lf 131953275011240))) (node (node (lf 47832447049751) (lf 13624713411) (lf 132507192090855) (lf 131956025983066)) (node (lf 855771900802187414) (lf 5167996997) (lf 17181958334) (lf 855771900802187414)) (node (lf 129205167022243) (lf 14497276054) (lf 3195211) (lf 129205167022243)) (node (lf 1499191) (lf 195720318304292) (lf 3473791) (lf 1499191))) (node (node (lf 10330428900450345582600) (lf 1630279) (lf 9372026984762366017742) (lf 10330428900450345582600)) (node (lf 303139) (lf 7449747535) (lf 3514795) (lf 303139)) (node (lf 15906250925) (lf 14765744330) (lf 3318163) (lf 15906250925)) (node (lf 12416639145) (lf 16175145191) (lf 1376296) (lf 12416639145)))) (node (node (node (lf 147339658756124) (lf 499741) (lf 1941613) (lf 123157785346106)) (node (lf 837756402579759250) (lf 1035945575865450695) (lf 9445818464106941382832) (lf 837756402579759250)) (node (lf 100617059360931) (lf 12396716473473078771788) (lf 3211553) (lf 100617059360931)) (node (lf 16040452263) (lf 69825498701915) (lf 3285391) (lf 16040452263))) (node (node (lf 1677893651) (lf 140200551833775) (lf 1957999) (lf 126457259802696)) (node (lf 2214846487) (lf 1663051) (lf 25502253148) (lf 2214846487)) (node (lf 8560118005452542083208) (lf 186923151409220) (lf 3178809) (lf 8560118005452542083208)) (node (lf 417811) (lf 1153045214430625952) (lf 3219847) (lf 417811))) (node (node (lf 100615985504407) (lf 4899512387) (lf 140203907735783) (lf 131956428636256)) (node (lf 123705863954585) (lf 14027432139) (lf 17248952545) (lf 123705863954585)) (node (lf 1053944579064422562) (lf 15101272279) (lf 3375445) (lf 1053944579064422562)) (node (lf 11437260579116744491030) (lf 1892455) (lf 102264782405656) (lf 11437260579116744491030))) (node (node (lf 7969822186296669536392) (lf 56630687883331) (lf 9372026984762097385646) (lf 7969822186296669536392)) (node (lf 95119098552483) (lf 7449862223) (lf 3178765) (lf 95119098552483)) (node (lf 8707709976289488486564) (lf 1810525) (lf 3473761) (lf 8707709976289488486564)) (node (lf 33539064487979) (lf 16175145161) (lf 128654135607336) (lf 33539064487979)))) (node (node (node (lf 13691617436) (lf 1564735) (lf 7315742765) (lf 139650460008506)) (node (lf 4093878293) (lf 1477224663142154308) (lf 679987) (lf 4093878293)) (node (lf 819750800968704162) (lf 132506252353741) (lf 3178801) (lf 819750800968704162)) (node (lf 62125695672361) (lf 69825498701855) (lf 3441009) (lf 62125695672361))) (node (node (lf 204821) (lf 1144019321196298398) (lf 62129856897103) (lf 119861129461846)) (node (lf 6375596055) (lf 129207314784459) (lf 2089087) (lf 6375596055)) (node (lf 10994736874783114616866) (lf 186923151294484) (lf 3277119) (lf 10994736874783114616866)) (node (lf 3959840803) (lf 876643) (lf 3441021) (lf 3959840803))) (node (node (lf 118209782145171) (lf 565315) (lf 140203907735727) (lf 139653412798566)) (node (lf 2885984291) (lf 14027432133) (lf 3195139) (lf 2885984291)) (node (lf 4094009381) (lf 123709622395033) (lf 3490133) (lf 4094009381)) (node (lf 101167352037526) (lf 1612349146650951718) (lf 119856968712216) (lf 101167352037526))) (node (node (lf 50031738724379) (lf 113812943986883) (lf 1657386792662171728) (lf 50031738724379)) (node (lf 11544101029) (lf 13893198023) (lf 3162383) (lf 11544101029)) (node (lf 7449468971) (lf 761947) (lf 3391845) (lf 7449468971)) (node (lf 105016045559963) (lf 1925227) (lf 1490998) (lf 105016045559963))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12dc333c4eb0b7d 0x19ae28080208cd3 0x8426f85b70a01 0xb04129466d8002) (w 0x18d213fc27f0cdf 0xa241a6467184ca 0x19d611084c48ce7 0x13da297c5c90a5d)) (q (w 0x19de00b84db0b6a 0xec02086798002 0x19f616284128cf7 0x13e226dc4db0001) (w 0x19fe00b84f989c2 0x65407445018a02 0x5d416e801e8d03 0x19da341c40f082a))) (q (q (w 0x155a33bc00101ea 0x74a342c56109e6 0x13b42c14687809a 0x1a2e04a83708d13) (w 0x1632346c23509a1 0x8cc014458d8b46 0x134c265468f846a 0x1a4e0cc80288d23)) (q (w 0x100a2c8c5c90b21 0xfa234ac3bf083a 0x105234bc10f07ea 0xc0c0144699829e) (w 0x1a7618186928d37 0x138426f83c10001 0x1a7e1de83ce89c3 0x161a350c26507a1)))) (q (q (q (w 0x8440e346a38b92 0x165c28e46a58366 0x1532353c5130a3b 0x13cc29c454d89de) (w 0x171e2e485c68a73 0x151c2acc5bd0ab1 0x1aae2bd852a8d53 0x168c2ae46ad8abe)) (q (w 0x1ac619d86af8b06 0x14b2359c4ef0abd 0xb141ba44f189e2 0x1ad627485888a5b) (w 0x133235bc5bd0b75 0xb0c1ba46b988ae 0x148c2e485a48d77 0x108434f46bd8942))) (q (q (w 0x131c17b84c48d7f 0xf8622383e085ef 0x15fa287c57b0a1d 0x16f4292457f8b7a) (w 0xbbe17784c28a4b 0x157c25d84ef0b85 0x1b060ca802889df 0x132a144c28907c9)) (q (w 0xe6426346c388d6 0x1b1e08a83e68d8b 0x1b261de843d07b5 0xf62365c3bd07b9) (w 0x1b3e21e86cd877a 0x149a368c6670ab5 0x1b5625d86d38cce 0x12da36bc4490985))))) (q (q (q (q (w 0xea415146d98842 0x1b6e10881fc8753 0x139e01084e70a11 0x12e2176c2ed05dd) (w 0x9d41ec42ef8842 0x14fa36ec3c50a13 0x8a429fc5050b2e 0x1a8c2be42298042)) (q (w 0x1b8634283428dbf 0x1a422b2c5b30ac9 0x171c2dc46e388a2 0x13b42c183d08dcb) (w 0x11641f245838aba 0x152e2d1854a8dcf 0x1a82374c10d03bd 0xa1c1f246eb8936))) (q (q (w 0xd7e1af83b88ddb 0x1bbe18082f9092d 0x1be0f5800b00dd 0x1b9a378c2e504d5) (w 0x4641f346e78522 0x4e237ac45b0de7 0x6410c46f7822a 0xb6413542198436)) (q (w 0x15bc2cc421b849e 0x1136010844d0a0e 0x9941e686af066d 0xf3433485808a0f) (w 0x12da2ccc2650adf 0x9d41a146f9883a 0x136e26e84da8df7 0xce226ec2650799)))) (q (q (q (w 0x1bfe19486fd807e 0xd1a27bc4f7002d 0x14040104701809a 0x137e2db84de8a03) (w 0x1c0e1df84190799 0x12da382c1b90941 0x111c1ed47078702 0x1c2e188847e8e13)) (q (w 0x1202333c6670b01 0xe642614127824e 0x13ac2c083ce8e1b 0x111c1ec44eb8b7e) (w 0x137413286b08e1f 0x1c4e16483748e23 0xf3a38ac2c906dd 0x46c1f44717877e))) (q (q (w 0x1c6e08d83ec8e33 0x77a38ec3290671 0x10dc265471f83de 0x1c8e21d84c28e43) (w 0xcda392c329066d 0x15841a2472784ca 0x15862ab804d09e6 0x1c72394c04d0689)) (q (w 0x1a1419b46e18dc2 0xca413a82650686 0x158c2de85a68e57 0x1282382c7050e5b) (w 0x14d22d2c4f30b4a 0x162a29ac5690af6 0x16cc299458b8b66 0x1ad635a85a68a67)))))) (q (q (q (q (q (w 0x1cbe08384a107b6 0x72a398c3110755 0x3cc34f4733807e 0x13b42bb83aa8e6b) (w 0xf141ec44ed8b42 0x1adc2b945778872 0x1ce61d684bb0e6f 0x12dc39dc6e50985)) (q (w 0x1cfe37284ba8e7b 0x12da3a0c5c90b35 0x12da274c4e90b76 0x13ce2c384f30b72) (w 0x71a3a1c2110975 0x11c0e946d58daa 0x1404a87128e8b 0x1d2620d84b68e8f))) (q (q (w 0x3422bcc57b0af1 0x8428285970a32 0x140e28180208e97 0x1b3238bc4190e2d) (w 0x1aac0e446cd84ea 0x168c2d0455f8abe 0x1aae3a2834e8b43 0x1d161888265053d)) (q (w 0x103a19fc265067d 0x108426e474d886e 0x118426544dd877a 0x1401887128e9f) (w 0x15262d985488e27 0x13ce21084f30d9d 0x12da2c0c5b30b01 0x19a42ad44eb89d6)))) (q (q (q (w 0x994367c3370cd3 0x156e2d9855a8ea3 0x12f23a8c4210ea1 0x1a438e47538b7e) (w 0x160e2c1833680d3 0x142a0e3c1b3038d 0x8402885050b2e 0x1284396834280a3)) (q (w 0xf6436f83cc8a17 0x1cb612782c88dbf 0xf6227fc5b509fd 0x6cc13a84a10d6a) (w 0xef41df865a8b6b 0xa411c84ce8d6b 0x6cc0d885fc8eab 0x1d6611b80288eaf))) (q (q (w 0x1d6e07982650b05 0x1884393c32b0e4d 0x1d7e13286208ebb 0x1d8622f82330999) (w 0x141a2d3c5a70941 0xc0c2494507877a 0x131a3b1c29305f6 0x8f23b2c2270746)) (q (w 0x78a11ec23f0046 0x19d42ff423f8236 0x1da608a81da8ecf 0x10be217801d0861) (w 0x82c10180a70d05 0x10c635b859c814f 0xf6a3b5c4810972 0x1d042c3476d877a))))) (q (q (q (q (w 0xff41ac84b48b0f 0x8429f822a8e83 0x1342115c43f0882 0xdec25b443f88c2) (w 0x3c1b180788a7f 0x1dc607382028edf 0x10a3b9c0e501f9 0x12d23bac02f014a)) (q (w 0x80a3bbc3fd06c6 0x13e42904779829a 0x227cc1a1002e 0x14d41a444df89be) (w 0x6c402681e903aa 0x124417184968693 0x1dee20d84b885c7 0x16ee2de85bb05dd))) (q (q (w 0x131a3bec49b0799 0x13fc010477f873e 0x10ac216801e89ff 0x164e2de85928857) (w 0x1ea293c5b30a4d 0x168c2ca4781801e 0xb0c231840c8b2b 0x1e0e14e847e8b47)) (q (w 0x1e1624882fd0931 0x8723c3c29107d9 0x2cc1c88789803a 0x1e360b181aa8f17) (w 0x1dca16cc2d90e59 0x7cc3b7472d82ca 0x1dce0f987768edf 0x1b721f0c3c507c1)))) (q (q (q (w 0xef436f46dd8872 0x13ae21084ea8dbf 0x2115c43d0455 0x139400044e389c6) (w 0x139627d80168003 0x8200bc4fd002d 0x16ac25040218a0a 0x13f62d484a089f7)) (q (w 0x1282282c5ad0941 0x15ec2b444a18b5e 0x14f62a1853c8ad3 0x15b22a1c5c90ad5) (w 0x16f42d3456b8b7a 0x13f62d984fc8adb 0x13d22a7c5b70a9d 0x16c427144f58b62))) (q (q (w 0x15462cb855089c7 0x2010c5970041 0x150400b40018a82 0x61e0c3878c802f) (w 0x3e22a0c0f10d3d 0x5a420a40f982ca 0xb14129457b881a 0x169e07986a48b2f)) (q (w 0x10d207cc0e501f1 0x12e22d4c40d0af6 0x58c20745ab8da6 0x16be02f81dc8b5b) (w 0x16c62ef804d0c09 0x19822d9c221098d 0xf322dbc421083a 0x10741e645bd877e))))))) (q (q (q (q (q (q (w 0x16f433145c98d6a 0x1e3621c84028eef 0x1ddc3c7c41d0cc5 0x1e462d985fe8eef) (w 0x18423c9c2210bfd 0xf1438447918f22 0x1e56215840c8e13 0x1e5e32c837b0ca1)) (q (w 0x29a3ccc41d0c15 0x6e40e8479b829e 0x19241c986508f3b 0xe6431f479f8cb2) (w 0xe8432047a1872e 0x1e7e3cf87a10c96 0x1e861e083c30cd9 0x15123d1c3bd0c85))) (q (q (w 0xbc4000c27d0002 0xae42a8851884fb 0xec00042f181a2 0xef419b871d04ca) (w 0x9f2000c3c30782 0x144228cc3bd0786 0x15b2288c1b509c6 0x10f431645518366)) (q (w 0xc0c14947a58c52 0x1e963d284c28f4f 0xeaa3d4c1070e11 0x40c336430d861a) (w 0x16c1a74103820a 0x1eae01f85d28cdb 0x136a3d6c7310bcd 0xf423d7c32d065e)))) (q (q (q (w 0x72c3d8c49b066a 0x1ed622783e48f67 0xa8a3dbc0f307a9 0x1040e442a38016) (w 0xd12107c1b3041e 0x51420747b98652 0x1eee01f833e828b 0x1ef6315843b0c59)) (q (w 0xeaa3dfc26507a9 0x96c19b47c185da 0x60c094425b865a 0x1bac19b417d82fa) (w 0x99419d418384ca 0x1f0e14880288dd7 0x1aaa3e2c3290c91 0x39c0a846ab8a62))) (q (q (w 0x60c1d4806e8f8f 0x1a2401f800b04ca 0x143c35985290a96 0xcbc26f400b8a56) (w 0x10ec32a406f865a 0xf0c27041838cae 0x13dc12d84de865b 0x1f0212dc4ff0cd6)) (q (w 0x96e12d83a9873a 0x1d0c2df85270b4d 0x1ec427e44e18702 0x16041d4866b065a) (w 0x84407981cd0076 0x149c11182250366 0x15e42dc85c70b7e 0x143e1c087430b86))))) (q (q (q (q (w 0x171c07780f504b5 0x71c10781c90076 0x71e11182250366 0x1bf40e680ef00dd) (w 0x19ac29b81ed007e 0x71c0d983a909fe 0x149c2e385790a1e 0x16fc2dc85c30ab6)) (q (w 0x89410883810e86 0x13ea0e3c2230442 0x71c31341ed8b1a 0xcbc01d8338838f) (w 0xea61ad866c84b7 0x73419c80df00dd 0x19ac28980870082 0x156c1b2825b0042))) (q (q (w 0x5fc0fe85bf0a4e 0x8440d9853903f6 0x131c1ce839f098a 0xe043a185b90b8e) (w 0x5fe01d81cc80df 0x18bc0e3806f0c4d 0x71e1c2830c80df 0xc363a186e5098d)) (q (w 0x18921c2c37b072e 0x17143a1839f86f6 0x189c03785a709e2 0xea43cf450f8bde) (w 0xeac16882f08a53 0x1fc178c337075a 0xdac17984010496 0x6cc19584fd06d2)))) (q (q (q (w 0x130c1cb855b044a 0x171c2bc8625072e 0x16fc2dc85c30a86 0x7ac03783810e86) (w 0x20c3d0452b8a1e 0xda41b584c305e6 0x16e427e85430b8e 0xdfc19587430b7e)) (q (w 0x192c30385e10a52 0x6cc11282230a56 0x143c0f581e700de 0x14de37287428a57) (w 0x177c29483810619 0x14da186c3850c0a 0x178429484c706fe 0x14ac186864b0c0e))) (q (q (w 0x143c03781e703d6 0xf2426d430d8bde 0x344175851505e2 0x20412583ad0756) (w 0xda41b5807f0106 0x13f430785e90a52 0x138419581e703d6 0x156c32886590366)) (q (w 0x15e42dc85430b7e 0x17ec3cb87430b86 0xc8a040c06f061a 0x88c335408385ae) (w 0x94400440d1844a 0xbc608b81da85d7 0xa203fc07f06d5 0xdf403f430d88ca)))))) (q (q (q (q (q (w 0x934152826880ff 0xa961de84fc84d3 0xa221bec3590ce5 0xca41a1428987e6) (w 0xbbe10882ee870b 0xf263a187370755 0x722270c3330685 0x16ec2e5450f8da6)) (q (w 0x3cc0bf832c8a2b 0x145628a84c682ff 0x12da272c4f509c9 0xe0436c44f58e6e) (w 0x1084093869e8a53 0x1a43dc41278d92 0x19ca034c5650ab6 0x5c2aa435586aa))) (q (q (w 0x14ae1e2856c802f 0x131229bc2650e05 0x16ee1118555888a 0xcea328c68909f5) (w 0x3cc38b46d38d5a 0xca401f86ea8e07 0x1c5e1d086248dd7 0x1acc28247378c46)) (q (w 0x14f629e85c48d67 0x17162dc854306d1 0x3cc210817f079d 0x160411182250cd6) (w 0x6cc10885bf0a4e 0x16e42e384c30886 0x18b428a862d05de 0xe419642238422)))) (q (q (q (w 0xbb416880d10cfe 0xf3c3db81cd08fe 0x160429385a10b8e 0x16fc2e085b9033e) (w 0x3cc21084b90ed6 0x88c26082110366 0x5fc33540398c5a 0x7f42dd82f70176)) (q (w 0x149c29c85c7079e 0x12e42df85b90b02 0x8440d980f30842 0xe6111862d0072) (w 0x2ee06f8159027d 0xdaa01cc0390bdd 0x113c1f340d18656 0x4540f7813681bf))) (q (q (w 0xbd4060866a827f 0x5fe064806282b3 0xdfc0e486ad0671 0x161c240419f8422) (w 0x10840c0817b0d92 0x56c33f4181887a 0x12e40c081590142 0x171c2e084c5096e)) (q (w 0xa741e6857d0d12 0x108423f8481061e 0x5620adc43d077a 0x2840c081598cfe) (w 0x12e4262815f04c6 0x171c34f83cd096e 0x16742cd85810d6e 0x10f41de84210b3e))))) (q (q (q (q (w 0x1e0c1e6415b82b6 0x17342e785810b42 0xef4210815b0986 0x28427c415b887a) (w 0x12040af82d502f2 0x1b2409384b70972 0x1adc2d0869f079a 0x172c2e785810b16)) (q (w 0x10f41de84210b9a 0x9ec1cc8312824f 0x88e17a824505a2 0x12dc16983a70625) (w 0x88c1e686890b82 0x13fc27385530a8a 0x3041de842108fe 0xbd40ad84c50302))) (q (q (w 0x56e21e81270986 0xb54050815f02b1 0x1a7c1e684b70972 0x167c2ce85810d6e) (w 0x130c1de842102b6 0x10f409384c50302 0x13dc17684fe82b3 0x12e423f80a102be)) (q (w 0x15fc35b859f0d3e 0x13cc2c4858b05aa 0x6040ac83d90dbe 0x49c26284c30182) (w 0x28621083bd087a 0x13f2060c0ef0ced 0x7a093c3c3036a 0x5661ba80b305b6)))) (q (q (q (w 0x19441e6415b86e2 0xefc328870282bf 0x6d62bf859c8303 0x7540e880bd0455) (w 0x15f4351852f07b6 0x6c41de8735020e 0x8140b3820a8447 0x98e2b685308457)) (q (w 0xeea13dc5810799 0x93414c429d8642 0xbb619082b285a7 0xca401f855f0675) (w 0xc4e1fb82b485ef 0xcee00d80190865 0x1bf21d3c0cb0475 0x139e19487290d0a))) (q (q (w 0x1cc2279c5a50b71 0x31406e44f589ea 0xbda27cc07b00ee 0x15a438042f784ca) (w 0x16ac0e445158a0a 0x72c24d86d28a5f 0x151607982650d42 0x2e079800b0395)) (q (w 0x15642b683cb066d 0x103a1e5c6b7096e 0x8943bf4587829a 0x10e41e2872e844b) (w 0x167e13a87008b37 0x1d4a027c04f0689 0xef428545ab89fa 0x87c03e82048b9f)))))))) (q (q (q (q (q (q (q (w 0x19461cb84c706d6 0x12e113804b03a5 0x89c0e980bf098d 0x74e08f83ec817f) (w 0x2a113c0f309d5 0xe842b0400b807e 0x1bfa275c32b0dfe 0x8122afc03f0abe)) (q (w 0x54c1044561843a 0x1a160cc82428cef 0x1d0a356c18f081d 0xdfc19c46c98702) (w 0xdfc25d46d38656 0x1cbe02687b88e07 0x133a12bc2570cf1 0x4fa242c4d1090a))) (q (q (w 0x114c206413f87ea 0xe04392476b8586 0xcc41c983448eff 0x1e5e1d084c68f07) (w 0xf42246c48d0275 0x131212cc2590782 0x1274350479f888e 0x1ab22a2c0f30a8a)) (q (w 0x1512356c121032e 0x1922a2c2650d62 0x11942c346b18192 0x151601f85448b0f) (w 0x3c4076c0ed0cf1 0x4140be83da81e3 0x4a40ae867e82fb 0x3b2081c1030cd6)))) (q (q (q (w 0x40a076c69f0a82 0xef407880ed02fa 0x99c12f80c081db 0x3c61cc83aa8183) (w 0x542081c3bf0b05 0xe84261415182ca 0x5960f3822282bb 0x5f605980a9040d)) (q (w 0x173a111c24509c1 0xa0c00442458362 0xc2404e850089c3 0x2760e383ab075a) (w 0xfc40e3c11307cd 0x2140df856c8613 0x19ac28984e3065a 0x26c0c280210a06))) (q (q (w 0x131c17980b90056 0x862b5836901a2 0x34617480b3003d 0x13420bdc17b0aa9) (w 0x29a1f8c23308d2 0x101e20381730d02 0x186a271c14f0825 0x14062fe861f0f52)) (q (w 0x19a201c4190805 0xb603d8079005a 0x1662039c06700e5 0x6d41e645038702) (w 0x6d6188826508fe 0x1b3a23fc37f096d 0x10842b745418836 0x173e1bf87488aab))))) (q (q (q (q (w 0xf3a00bc0170629 0x2541044315883a 0x1a06162836e8cf3 0x9861c38261066d) (w 0xa521c3c4e90ac5 0x109427b46cf84a2 0x1ec607f80e88f43 0xb4e18982d30565)) (q (w 0xca41c083870685 0x93413543878732 0x1cfe39f84c48f83 0xa4a3bec77d066d) (w 0xe042aa47c9800e 0xff415a47cb84ca 0x59621081648f9b 0x76a3e7c0030085))) (q (q (w 0x15fc3be47d1821a 0xca43a8477d8ab2 0x140e1de85028fa7 0x1b5a3eac2110971) (w 0x7a40e4439d873a 0x84429747d7807e 0x1f6e11881da8fb3 0x1e723eec5590e49)) (q (w 0xc4358479d8442 0x1bb637680288d63 0x5fa3efc46b0051 0x3940a8417f8062) (w 0x54617f86ce81cb 0xc22367c18f0f8d 0xf14387430988b6 0x92e12585188e1f)))) (q (q (q (w 0x100a124c24904f9 0x6cc0cf427d877e 0x100e1de8598833f 0x11be237802708e1) (w 0x67a238c3ff0b91 0x7ac005419f8656 0x619480008017 0x108432284510c8d)) (q (w 0x1842ff4519883a 0xa22ccc623069e 0x3c09c45c9832e 0x1d6611c87588f8f) (w 0x1a723f0c4d50995 0x132c1a687e3819a 0x16da3f2c357069e 0x133a3f3c417081a))) (q (q (w 0x9aa3f2c4d50fca 0xac615882b305be 0x11ca3f4c2850699 0x11a426647eb8332) (w 0x1fbe23384ca8fdb 0x10523f6c2370fd9 0x2bc10e47f1827a 0x5360a680a6815f)) (q (w 0xe42088c11103b5 0xdd41b780a905ca 0xb5c19347f38436 0xb841c842d785f2) (w 0xb5c1ba836f0152 0x1fd60a48202864f 0x15523fbc0090466 0x18a431083bd04ca)))))) (q (q (q (q (q (w 0x1f9c1f8869a8ff3 0x140c31d43f18b6e 0x1a6e3fc865d0cae 0xa1414087f70051) (w 0x1e2c04b83f10d36 0x32401880a906ee 0xfc61a7837506de 0x24031875905e1)) (q (w 0xdfc325469b8052 0x103431547e78702 0xef41ec8577086e 0x15de2c5862d0c52) (w 0x1f9c25b85bf04de 0x64420a47f787e2 0x1bf23fcc46909a2 0x1fee2ec86250656))) (q (q (w 0x1ff602c855b0fce 0x9942f847ff869e 0xf341ee81010266 0x18da1eec735077a) (w 0xf74329865d0e8a 0x1fa420a872d030e 0x1fe43ff80290606 0x15242c587f7085e)) (q (w 0x9bc25b85bf0b02 0xfc43f384a70946 0x152620b857687bb 0x12dc2bbc4210c59) (w 0x3340c880288fef 0xa23fcc4d1081e 0xb743fc84690ffa 0xbfc12882cb058e)))) (q (q (q (w 0x1fdc2df834f069a 0x15241ee42cb8fce 0x9bc3fb85bf0596 0x132a165c7e7069a) (w 0x25a1eec4cf0fc6 0xdc410185498062 0x6c00e82db043a 0xa423481930592)) (q (w 0x7a401f87d888d3 0x1d5c2cc85d90c22 0x11cc205820b0aee 0x8c03080590192) (w 0xbfc1a084c908d2 0xf7416583f104a2 0xe42205c34d069e 0x3f416d84698032))) (q (q (w 0x5fc001813306e2 0x129c251869b0022 0x94417f834f07ba 0x1fe41644599869a) (w 0x3a407f801d02e6 0x166402a800f0012 0x1d6401481910316 0x102c26880cd0d82)) (q (w 0xbfc0a88251056a 0xb2c3f9832707e2 0xd341a783dd0946 0xdbc05480968597) (w 0x33411d43f186ea 0x16662d385ea8817 0x17b430c81650bf9 0x13cc25b45fd8c3a))))) (q (q (q (q (w 0x10843ecc3290d37 0x18b431183bd0702 0xb2a3fcc6290c4e 0xb6c16447fd8ce6) (w 0xfdc1ae82ac8fff 0x200e13a86de9003 0x1df42a3480584ca 0x20262368028900f)) (q (w 0x1132405c11901d1 0x130c1b4818505e6 0x11362e38543098e 0x25400f84070011) (w 0x101e16282bf011e 0xe8c26380bd0695 0xd2e0b88202817b 0x1a521d1c3590ff9))) (q (q (w 0x1cec37c47fd856e 0x203608e83e68e77 0xd3236fc2650dbd 0xe042b7480f86ae) (w 0xd640a84811877e 0x205625681389027 0x2240bc1630351 0xec240cc091047e)) (q (w 0x2240dc4a90946 0x126c3a8405380a6 0x123c17c8082903b 0xb4c09880108107) (w 0x9e421480168263 0x12ec0788267013e 0x1c9438e8343096e 0x156c2b286b70af2)))) (q (q (q (w 0xca42e685cb0ba2 0x5e1c083990e56 0x27e20b8307091d 0x22078c0cd0065) (w 0x1c92169c0290dea 0x222e8c5bf0ab6 0x1174265481f80ba 0x208e06583709043)) (q (w 0x8221fdc3fb0f8d 0x3242a447c7811e 0x209623684d08a93 0x9c149800500c9) (w 0x17c0f148278046 0x20ae1fa83e69053 0x7c1c6808b06e1 0x944163482d857e))) (q (q (w 0x2a42a4482f85fe 0xdd41a9836f1063 0x1f8c1f348338602 0x423f1c1df07d2) (w 0xfcc15782ad06c6 0x20de1c086f8906b 0xed41dc82e10649 0x100e20e84029073)) (q (w 0xc5241dc17101f9 0xa1c1f54315877e 0x51c047801e907b 0xa241fc203040a) (w 0x90a229c45308aa 0x122c1da48418236 0x52e0a580288917 0x164c27e81f70809))))))) (q (q (q (q (q (q (w 0xfa20fbc5cd0b96 0x20923d3c3e70f4e 0xafc00f4843846e 0x21161b8836f011e) (w 0x142a0efc11503bd 0x11ac40448478652 0xbee17d82929013 0x4e409b816b0355)) (q (w 0xa423587869093 0x5bc0d447878236 0xa2425c497091e 0xd4a426c45908b6) (w 0xa3c1f6484f80be 0x8b4117802890a3 0x2156428800890a7 0x2242bc0611011))) (q (q (w 0x67c3084859851e 0x11ac41e419f807e 0xa41458352907b 0x217611c802890b7) (w 0x7f242fc0930051 0x218610887d50a7a 0x218e3618759099d 0x2442d81d907d9)) (q (w 0x8e426487870f86 0x21641a941d9846e 0x7642688857047e 0x13441f1882883b3) (w 0x8e43e14787909e 0x1e1e4278787046e 0x7663c381d910c5 0xaba3c3c23909a1)))) (q (q (q (w 0x16401442af8436 0x20a61a6834f0522 0x169202ec05d06a5 0xc841af41c18382) (w 0xcdc195863e86bf 0x153428248578e4a 0x141613a8329053e 0x19a42dc37f0c99)) (q (w 0x90a431c0c90062 0xba42064865832a 0x12dc1c0862690cf 0x21ae10d836e90d3) (w 0x21b6324877f0cb1 0x21be32e82750c75 0xf4423880f30bed 0xca430a43d18d6a))) (q (q (w 0x21ce194864690e3 0x10a43ac3c507b5 0x10e03b80790156 0x1872052c0a5012d) (w 0x64420740ab8142 0x8d401448778332 0x21ee0a480e890f3 0xaa615482df04d9)) (q (w 0x197c3c785030cb1 0x16dc25c42df8c7a 0xbe01780a490fb 0x199432c83bf0f95) (w 0x22052c6630c7a 0xfd40e9487f812a 0x220607d817683a7 0x22441c4470c51))))) (q (q (q (q (w 0x9c11d48858516 0x18a436e862c910f 0x17b236ec6230c42 0x5fa280c6190a02) (w 0x22261a9834d06b6 0x25a430c1b310c1 0x2a61ba80a90196 0x1ad42b7488b800a)) (q (w 0x86c44586f08adf 0x6e40af488b90d6 0x13a62db84e8911b 0x22447c4670051) (w 0x14f40fd40338066 0xe6439e453d8e86 0x22461c6801e8e7b 0x2a600282c50151))) (q (q (w 0x11da29ec2110a79 0x224e20784130586 0x132a44ac6f110d5 0x104a44bc34d0d3a) (w 0x1be43304899828e 0x15fc2e0859d0902 0xdd22cec3cd0d12 0x93e12784130402)) (q (w 0x5da33bc22d0ced 0xdd20bbc1910316 0x16dc2b7418b811e 0x95413683f707e6) (w 0x93c43582e506ee 0x1982127c88b112a 0x196a2b7c65d088e 0x10f62b7843d0876)))) (q (q (q (w 0x16f22b7c6f90c55 0x1be2445c60b0f32 0x199e33187770cce 0x225601482f10011) (w 0x222f5c0f30bd5 0x22c048801f028a 0x226e0a5840e828b 0x57a44ec0810c21)) (q (w 0x284316489f8652 0x24400448a18c52 0x22963a1861c9147 0x3a2453c02308ed) (w 0x64c20948a981ee 0x6e42b648ab881a 0x22be1c08640915b 0x22c630086fb0c11))) (q (q (w 0x9d43bf86a9053d 0x21bc38046a98622 0x178a380c5e70c1a 0x3a2394c6430e52) (w 0x3241b9414b8296 0x22ce1c0861690df 0x18aa45ac0390c39 0x16dc25b48839106)) (q (w 0x22e602b8028916f 0x12ec45dc2110c21 0x22fe26a84ce917b 0x1852460c3810cad) (w 0x185c30c861d0d52 0xe430846a98c26 0x222c33a85009187 0x16e42c0858b0b8e)))))) (q (q (q (q (q (w 0x4740ed45018b7e 0x19643780649117 0x21be20688ab08ed 0x45c43dc87b0051) (w 0x5c38648ab8052 0x161c0144017888e 0x231620e862a8e1b 0xa2463c14f0415)) (q (w 0x130a08cc87b0232 0x1fd4014487b9106 0x1d8626987608feb 0x1762464c1410405) (w 0x64c1f6472f8e5e 0x6d2465c153031e 0x233620c83bf0876 0x17da1d9c48b0765))) (q (q (w 0x1604245c5bd0f6e 0xe0432a48cf8b7e 0x234e1c0860691a3 0x29246ac18f03b5) (w 0x1b7431548d79142 0x9ee35a827a8dbb 0x15ba032c1f100c9 0x236626185cb0d6e)) (q (w 0x9b246dc4470e75 0xfcc13648dd87ee 0x23862c486dc91bf 0x21d41ef82750c71) (w 0x180c083887491c7 0x17ce2f986430c8a 0x167243ac7930c5d 0xf6c080819b033a)))) (q (q (q (w 0x13a421e86290b12 0x11bc2db86b50cce 0x11bc18280290282 0xe34049801f1132) (w 0x93c12a87f306ea 0xaa410d826906ee 0x67643582e511ba 0x78421e85010add)) (q (w 0x4841dc84b10cce 0x9401180c310de 0xdd41c68549012e 0xddc12782550fe6) (w 0x1415582a90436 0xff446e826b000e 0x67443582e504da 0x25c45f87f2812f))) (q (q (w 0x24c1ba4097849e 0xb9446f41218052 0x48204bc09710d6 0x50c0a080090516) (w 0x8720a1c375012a 0x74234419d82e2 0x93e160802883c3 0x68e27f851f0345)) (q (w 0xd4a134c4550299 0x21dc134428b82a2 0xaa61c5889084d3 0x22155c8770ef1) (w 0x56c102427f84fe 0xb0635b877a82b7 0x8120adc22b02b5 0x254345822b02b2))))) (q (q (q (q (w 0x23c15e801e82b3 0x11da15ec37106de 0x3a4161840f032e 0x21ba182c4e3029e) (w 0xb14129840d0606 0x13a61c0863488d3 0x22280c2530011 0x6cc0fd451f829e)) (q (w 0x39c356459d8422 0x131409e874c8ccf 0x14ee29d85cd03f6 0xa9e1a982a7069d) (w 0x1ab433381171125 0x1ab63b386108ccf 0x223a6c31f003d 0xb023bcc05f0502))) (q (q (w 0xdba0fbc5cb03ee 0x1adc37c83770ffa 0x28c06d42c18b26 0x112c3b640a38186) (w 0xaa44224105820a 0x56407880288df3 0x2402a834e81e3 0x1ff61bb88bc8ef7)) (q (w 0x1dac01484551135 0x21be1de862890d7 0xd32448c2bd0011 0x226e1b7889382a2) (w 0x18d246ec1590011 0x15b231ac6310732 0x1ece2bf85250f66 0x81246fc1b30b49)))) (q (q (q (w 0x1f1c04788e58322 0x1ea43d985888f8f 0x6c41de80f303ce 0x1ebc0e084da8f53) (w 0x1ebe05086468383 0xaaa3d9c6850b51 0x1f4400448e782e2 0x28432b45af8b5e)) (q (w 0x23a60a386788fa3 0xf32475c2ab0051 0x23b61de869f0182 0x11043b681790901) (w 0xa20bcc58d0b42 0x114426544819042 0x23be153828a8edb 0x15bc46888370c4d))) (q (q (w 0xdd2478c6b7106f 0x23be06680cb11de 0x2084242845f0052 0x117c42e48f38996) (w 0x1b32242c4cb090a 0x208424247218e42 0x18c419488de890b 0x1dae215876a91eb)) (q (w 0x8ea47bc2db06e9 0x121c22f83b7018e 0x237611a88dc890f 0x219a47cc2e906dd) (w 0x1adc3fb4867857e 0x31c066807891f7 0x23fe16185a891fb 0x1e322bdc2c30af5))))))))) (q (q (q (q (q (q (q (q (w 0xb6c1b843c5878a 0xc6018871306ea 0xdba389c3031065 0x11ca3c6c2a9105a) (w 0x1402239c0250046 0x1752416c3030602 0x1a9c04348338dfa 0x221e01288868d4f)) (q (w 0x1762480c3010591 0xe043ec47338e66 0xdbc41883748fb3 0x1c4e38987ea9063) (w 0x107413281b9113d 0x1fae32186370c12 0x1c4e2658713099d 0x13ec2c685090c41))) (q (q (w 0x1df42c445098652 0x18c42f9851904ca 0x1fac32d4519886e 0x20122f9c6b50c32) (w 0x1df60dc86010f32 0x14642f985090c22 0xfe41fb848706ee 0x121421b84d30d6a)) (q (w 0x134c26588f3099e 0x22cc20e8506890f 0x127c3be861b0c26 0x141e2f986b50a12) (w 0x10dc28388af0a31 0x23cc1fc83f7090a 0x121624384d30996 0x18f2243c6950c55)))) (q (q (q (w 0x1912283c639088e 0x20c2284c649088e 0x14661a7834d02a2 0x154c18b45f386ae) (w 0x70615181c1059a 0x18ba151c26507a1 0x15f435182750e1e 0x18ac311826508e2)) (q (w 0x12141fb85f30c42 0x1abc3bb42cd8c52 0x22bc25b431790da 0x111c13d88030b7e) (w 0xe6439543d1883a 0xf44322865511a2 0x1cea18bc265062e 0x18f427485070c6a))) (q (q (w 0x178218bc3170c72 0x3842fa86170382 0x1a54202870706b6 0x15342e0834d0e12) (w 0x9cc13886a30b22 0x15f42c2868904de 0x107422384710dbe 0xc5c310862b04ca)) (q (w 0xb7c35a83f908f6 0x386166848507ee 0x18dc20e82651021 0xfdc07086530cb6) (w 0xfe444e40e1859a 0x220e0c0e10dc6 0x6e428a40e381c6 0x1b34260853a84e3))))) (q (q (q (q (w 0x57c27e8589082e 0xef40d98551108e 0x844194827504ca 0x18441fb86210c46) (w 0xfdc07081c10be6 0x18a407086e30c5e 0x9942e887f681c3 0x140a0afc63b1182)) (q (w 0x28431741c18842 0x187a166c62d04e7 0x99444640ab8156 0x23bc3f7869285bf) (w 0x12bc26787130996 0x12bc38943178a32 0x10e433143d18a32 0xba421a4405887a))) (q (q (w 0x11c607082cc888f 0x22d2242c025114d 0x2222260c62f0142 0x13a61b8836f02a2) (w 0x199431d843d0dbd 0x101436f863c887b 0x23d2202c43d0142 0x16fc2dc858109ba)) (q (w 0x10f621083bd0faa 0xef419481b309f9 0x10843ea85bf0c46 0x145631686110a07) (w 0x14ee3f687ef10b9 0x1464257854d899e 0x8dc17843d187a2 0xf7401480090962)))) (q (q (q (w 0x1841a682850502 0xf44153835900be 0x21cc2da863a854f 0xbc61de861d0c8e) (w 0x11c407082a70a29 0xf4621b87e0854f 0x57e32382f102be 0x99435483d11005)) (q (w 0x108421e86150c26 0x57e23880e102be 0xff42fe85030c59 0x57e15380e102be) (w 0x16fc2c087350bdd 0x17f431684210faa 0xa9c0af831707fa 0x38631480e108e2))) (q (q (w 0x18f42fd87c50eb5 0xa9e359833682bf 0x223a178c03f0bb1 0xa9a18bc2390332) (w 0x1ea430343d184ca 0x10f632c85f50caa 0x1a9a1e8c3bd07a1 0x1a9422580bb041e)) (q (w 0x89426281fb03fa 0x171c29c832f0f3e 0x16fc2dc852709fa 0x1e4c3ab88bd0422) (w 0xca431141fb8c5e 0x7f645e85bf09fa 0x83e30881b3077a 0x1eec2ec447186ee)))))) (q (q (q (q (q (w 0x16fc281c55b0c42 0x15461ac835b117a 0x154e314837708e2 0x2040f783bd03f5) (w 0x7ee1b2861103ca 0x38425a83770c4e 0x7322a9c5530c52 0x160429383d3066a)) (q (w 0x22f4108869b0b7e 0x105c07583d38366 0x1b0443581a50266 0x18400488950482) (w 0xf4a02fc34f00be 0x103c28e84170176 0x21c21b844b0a26 0xcbc11287670db6))) (q (q (w 0x4f427e85c70a72 0x22f429e85bf0b72 0xef40d983ff06ca 0x18bc1de805f0f26) (w 0x26402fc6110102 0x20c416d82c90722 0xd341a787e90502 0x11c425284a70a32)) (q (w 0x189c2a9837701c2 0x10dc04f40878c52 0x9943668505079a 0xca41de84fb0d12) (w 0x1884201862a813f 0x18a41c0820e8177 0x83e1c08550827b 0x6c04c805f0591)))) (q (q (q (w 0xdbc2a4825105fe 0x83c1a7834d06e2 0x4f404380e10702 0x7ea02fc6270c52) (w 0x18a4313805f0702 0x7a401f850e80bf 0x18342f388a50422 0x20743e540878eae)) (q (w 0x194c3e88658827b 0x83e166862883f7 0x1a54322405f80be 0x170427e85950652) (w 0x9441a988370b7e 0x1d5c15b82db1202 0x33411c837506e2 0x208426780290196))) (q (q (w 0x10dc37186b509a6 0xcbe02f869108be 0x32c066828b06e9 0x7f2145c3590052) (w 0x71419c41fd8702 0x127c0d9861d0d7e 0x16fc2ad858103fa 0xef41978381117a)) (q (w 0x140a0fec6270c52 0x70431043658702 0xe041b285bf114a 0xe8c28c835b0c4e) (w 0x18a40fe805f065e 0x7063ec862280bf 0x13f429783350aa9 0x1d0c04385bf0842))))) (q (q (q (q (w 0x21e3ab83bd0422 0x1d620fec1e90bb1 0xcbe26b88bf1042 0x188c2ec82f70c41) (w 0x27a17bc1b30422 0x17740f6c32903da 0x188219ac3bd0bb6 0x6cc1de862303da)) (q (w 0x12d41ab835d0c52 0x9c20f6c0e109ae 0x19242f4860f04ea 0x17a138c7c50c7a) (w 0x6e419a41ed83da 0x7ac2a243358baa 0x7b60f6861086cb 0x1624343809f0c01))) (q (q (w 0xca41de856d0a62 0x87c21b877d07a7 0x135c45f86e30d22 0x1d5c1e9440383ca) (w 0x100c138c2710f26 0xd8419a83bd03ca 0x38431184d706ba 0xcd21e9c05f03da)) (q (w 0xee41bb83210abe 0x8443ab80c7076a 0x22fc348845f0476 0x10b423c440389ae) (w 0x8c0988499092e 0x2b415480db004a 0x135c19083b90762 0x4c413883348263)))) (q (q (q (w 0x79426b80e10806 0x9343784271877a 0xec403883130566 0xcd626b832106be) (w 0x162419a809f0c41 0xca413887570ada 0x188c1de84d701c2 0x18a402f81ed07a6)) (q (w 0x79417b409f8c22 0x27c02f835d03e2 0x4c417b427183da 0x7940708271065e) (w 0x7b404f81f100be 0xd74197813084e3 0x17b42eb83650c26 0x7bc0f8827110e2))) (q (q (w 0x17c0f680e1013e 0x2b406280da813f 0x9c619a83b90762 0xd5c1a785f30642) (w 0x17c26b80e1013e 0xc1c156409f83da 0x15dc3ea41ed84de 0xb3626a82cc855b)) (q (w 0x130217bc09f0a29 0xbdc314432f83de 0xdc41bb808685ef 0xcbc260877302fe) (w 0x38425a87e503ca 0x17c1ab834f013e 0x17c04f82cd05ee 0xbdc02f85f30c52))))))) (q (q (q (q (q (q (w 0x2ac26a83dc810f 0xd5c1a780870c32 0x17c17b809f101e 0x12d419a813080bf) (w 0x12d2043c4d706ba 0x27e26b832104e2 0x1342055c0ad019d 0x7cc25a40cf910e)) (q (w 0x117c14540e186c2 0x4c626584cf1042 0x9c624c87850645 0x6d2166c43d0ca5) (w 0x189c31586210832 0xd3c3bc834c836b 0x1ca430442f786b2 0xd3c4098352865f))) (q (q (w 0xd7e35a856c866b 0xf6a1e9c86f09f9 0x1d0a084c4410212 0x100e0d9838109e6) (w 0x13dc335810909b5 0x5d406841098cfe 0x1066190880081a3 0xe8a054c0a90d01)) (q (w 0x1f9416543a38fca 0x101e20484068597 0x1f82078c09501e1 0x106c0fb440988c2) (w 0x86195802083ef 0x109621280f50d3d 0xe0e02083830671 0x9de19982770a15)))) (q (q (q (w 0x48a14ec35d0539 0x48e09d81370312 0x134c3b08879099d 0x17c199c4d31042) (w 0x1106162851e887b 0x1104164800702a5 0xe4410480b101e2 0xdd416d878b03c2)) (q (w 0x1106011809306e2 0x10ac422878b0f8d 0x18aa225c269085a 0x5e3148627002e) (w 0x18bc014844b0c46 0x10f423d805f0882 0xe040d8869a88bf 0x19643e2860f0f1e))) (q (q (w 0xb0c0c5876a88e3 0x18bc23d80168317 0x10f422f805f0316 0x10dc3cd40178c46) (w 0x10f626384c3043e 0x13ca223c1e1088d 0xe0c476445f8362 0x21a42df85810ab6)) (q (w 0x1fe431681b70842 0x18a419480170c4e 0xb1409040178c46 0x231c01188dd08f3) (w 0x218c03b449f8126 0x136e11581528983 0x1b82234c7f308d1 0x10e431544f38652))))) (q (q (q (q (w 0x141635986fc8873 0xa52285c50f0975 0x15404a83510d76 0xb0c473847686a3) (w 0xc14271840f01fe 0x143e00b82f7029e 0x1a021a8c3510011 0x1ba2234c469088e)) (q (w 0x224c271451380b6 0x146622384e88a2b 0x11a41a885130a2a 0xd4600b835b03e6) (w 0x25435d82950699 0x5d410e45138012 0x1cb441d867882eb 0x12b425488530246))) (q (q (w 0x144c0ac80950d76 0x22a4422451d8012 0x111c274814f021a 0x212228fc0170a2a) (w 0x14be2d7810d045a 0x11dc29ec18d0271 0x138c20780e30586 0x14640a78003060a)) (q (w 0x147c25684a90a5e 0xd4400984690a3a 0x111c47540e3802e 0x1a2c22083518f16) (w 0x18a28cc0950d76 0x14761a787e90882 0x1dcc3a081ef0a32 0x136400b80e306b2)))) (q (q (q (w 0x147e0b980fe81c7 0x144c28a84471135 0xd42289c01708d2 0x25435d84e900ba) (w 0x1aec14a8853002e 0x1762348159012a 0x76c161819908ed 0x53c33384e3081e)) (q (w 0xd462038028852b 0xdc41b780930586 0x7842744477888e 0x11dc182829501fe) (w 0x17400484ad002e 0x176071851308d2 0xdbc1b8806106a1 0x143c223834f0fd2))) (q (q (w 0x3fa14ac01706b2 0x5c618282ab02e2 0x111c1b7840706e1 0x147402c802902e2) (w 0xa5428c834f0fd2 0xd6428c84690012 0x176071801700ba 0x18b2071c17f06e9)) (q (w 0x1ea43154171836a 0x18bc2ff86290bde 0x446116811082ff 0x1d020d7c16d035d) (w 0x6bc0cd41b583de 0xa40a481170406 0xbdc142806110a6 0x235c0da834d069e)))))) (q (q (q (q (q (w 0x17426c846f002e 0x1fa4018851c8337 0x5c3b981af869e 0x17446b819b09b2) (w 0xdd43ff8370850b 0x66c142817e852b 0xd6446b419b80ba 0x17c00b805d0336)) (q (w 0x66e2e3879080bb 0xd341a7815101c5 0xa16075813481c7 0x15ba05dc3810175) (w 0x110401443518702 0x2212234c18b080f 0xdd411786c1012a 0xd4c19a81dd021a))) (q (q (w 0x189a19ac1ef0e3e 0x112c23440bb8176 0x11a405d862888d3 0x22241ba40bb80ba) (w 0x1fa4030802888d3 0xd640f783350222 0x112c3f4840680c3 0x17405d8359066b)) (q (w 0x236c3154407802e 0x42c1fd444b8c52 0x1540148009034a 0xd3c0f984410502) (w 0xd640d787e9069a 0x17405d840700c2 0x6c40054061802e 0x17fc31085d90bde)))) (q (q (q (w 0x6340d4400b8c4e 0x822085c499091e 0xd2c07f41af91ca 0x110442988ab0e5a) (w 0x1841ac82f70fd2 0xf82140c0bb002e 0x17fc2f7862b020e 0xd442df858b0c52)) (q (w 0xd34166826f0c5e 0xd64030805d066a 0x17614080170176 0x17a030c7910c5d) (w 0x6421a405d80ba 0xc0423440bb8036 0xb3601284408503 0x1a3411a849f08e5))) (q (q (w 0xa0414542f7804a 0x133c11982310d3a 0xb2c17b84a50996 0x4c444b84ce8503) (w 0x17c14082cd09a6 0xdc200bc01700ba 0x24c117822b0552 0x8c012847880bb)) (q (w 0x56446380088263 0x9ea140c1310126 0x34444c427b84ca 0xa2e16286810552) (w 0x190a165c1b10fad 0xca430142f78f5e 0x5240a08890866b 0x28c1b8434b8d16))))) (q (q (q (q (w 0x23c0ce43e1876e 0x17241058203026a 0xfee01180270326 0x1762203c1751191) (w 0x15b429881d5009a 0xaa415e41d58652 0x11be0b980fc886b 0x6a40b1816d0405)) (q (w 0x188c40286208353 0xd841d844738c52 0x3c400443e187c2 0x238c160858888ef) (w 0x18dc31885070c72 0x18a446288048583 0x28a23cc6210c46 0x1cbc2ff449986c2))) (q (q (w 0x101432f449f8c46 0x1042202c5b71142 0x10a208c4530856 0x2112271c00f03e6) (w 0x22274c01d0716 0xa2c0ba819d060a 0x56c0ac808f107e 0x7bc088428b89d2)) (q (w 0x83421b873e8223 0xddc104840f0c5e 0xdc410f8147085a 0xa404982810f1a) (w 0xfe4070418b8316 0x9a40c5430589ae 0x83c00b86f9085a 0x56c35881dc8317)))) (q (q (q (w 0xaa40d386ee84d3 0x125a287c37106ea 0x43413681a7105a 0xedc38f838b0552) (w 0x143c04a80a30d62 0xc140438029063a 0x83c26b83f90222 0x1422086c01700ba)) (q (w 0x18a436583db04ea 0x1ad4151857d0d46 0x7c40ed81010582 0x5c02e8029045a) (w 0x1402160c10d0316 0xc7c1b6811704da 0x12b41dc83b503c6 0xb0413480a30d62))) (q (q (w 0x56c10784d7052e 0x174014822d02b2 0xfdc043405d802e 0x45e2838636810f) (w 0x212a134c88308f1 0x135c1b7881b0602 0x57a14bc31d004e 0x17414b837704d2)) (q (w 0x21c0c586b5021a 0x10ca02ec017041e 0xfec24882e3080e 0x5cc3c2410d834a) (w 0xaa425681a70276 0xa418e83e10772 0x24c04780a3021a 0xc141fc84d702b6)))))))) (q (q (q (q (q (q (q (w 0xed40d28814821b 0x24c051824310ca 0xc141fc84d706e2 0x824049886484d3) (w 0x5cc0ba8169026a 0x69c23c84370922 0x434134838d0552 0x135c1fc83050026)) (q (w 0x5c10780870316 0x62c02e817f00ba 0x21e088802880bb 0xa8c31b811707b1) (w 0x12ec2df85810b16 0x8b4101820d0d6a 0xee418e8029010e 0x36c10784d70822))) (q (q (w 0xe341bb826f0752 0xd5c44d82a90286 0x203c0a883750126 0xa2a043c01700ba) (w 0xdd404984050f66 0xc14208817e821b 0x24c04380e3021a 0xe3415483750286)) (q (w 0xd5c44d81510716 0x17400b880f04de 0x83c1fb809e810f 0x1741ab834f010e) (w 0x11ca02ec05f002e 0x10dc34784670b6e 0x17c45f87e50996 0x21e02e801709aa)))) (q (q (q (w 0x17bc2ff81650c59 0x218c05184e30c52 0xc041dc8375012a 0x21c1ae868f0632) (w 0x135426582310fca 0x5c02f81f5117e 0x17402f833300ba 0xf9c18183e880bb)) (q (w 0xc0417f83e480bf 0xfa42e483e4810f 0xca41328102813f 0x18ac1df817081c7) (w 0x1d12086c4370207 0x44631c8265100e 0x44421d83bf02bd 0x18ec07980e28223))) (q (q (w 0x44432385f90cc2 0x4460c1865881c7 0x1e6a08bc47503a5 0x1a040048143861a) (w 0x5460ac805d0502 0x57e1fa811307d1 0xfa41f2819708e9 0x5a6140870c82cb)) (q (w 0x54445802d0015 0x57c016c4a90956 0x464004825102ca 0xa41a58203033a) (w 0x56402e815106de 0x11040ad808f01ba 0x20ac01683e682bf 0x80c014818f0326))))) (q (q (q (q (w 0x37402e815f0f16 0xb6220815b011e 0x24101819d1015 0xa40b2834b0506) (w 0x23c220815902a2 0x17401683f302b6 0x5940a484e082a3 0x1e2c0b482030052)) (q (w 0xb41f98151088e 0xb602e81590882 0x8fc0ed830100c9 0x17fa032c11b0e36) (w 0x76c00541518362 0x93c1b7415f80f6 0x18e20b8c027004a 0x111c2d1417f8f7e))) (q (q (w 0x2c00a80728307 0x21c34b80650952 0x5c41b7800905fe 0x3743ba815900ba) (w 0xb4012815b011e 0x12ac00a815e8017 0x39c02f83f50952 0x7843c5820302a6)) (q (w 0x1dd406e800b0306 0x9402e815b011e 0xdba005c02d004e 0x17400583f3010e) (w 0x1fcc13f4065805a 0x1a5c378883480e7 0x1940ac8073000e 0xfcc14386ed05fa)))) (q (q (q (w 0x9c012805d0016 0x67408c400b805a 0xafc004883f005b 0x24c1b7868b0d02) (w 0x592032c371011e 0x46442c834d0952 0xa41a58203033a 0xdc4047809300ca)) (q (w 0x1c6c00440658d16 0xa440b883011112 0x1a2c1b7837100ca 0xe44465817c80cb) (w 0x2442c825305b6 0x1e2c3fa407383c2 0x111c0b480730882 0x2c0ac87f300ca))) (q (q (w 0x12a438c40dd80ba 0xd4c039835b00c6 0x9414885a3069a 0x56422387f301ba) (w 0x2e02e800b00ca 0x195432288d10e79 0x196146866e80c7 0x1ce02e80090fe6)) (q (w 0x81a06ec2871069 0x17240a980930f16 0xfbc1f483e508b6 0x14b20afc1e100ba) (w 0x5a42158009011e 0xbac04f417182b2 0x5f61b783710126 0x62417482e10925)))))) (q (q (q (q (q (w 0x116c04783e70722 0x57c128812106ea 0xfbc0b8800902fa 0x56a0afc15900ba) (w 0x1bd401481718126 0x1741f7815f82be 0x6a40ba87628307 0x1dc4105808f07de)) (q (w 0xa34004810f01ce 0x116402f86ed07ca 0xfbc0c18025004e 0x23e005815900ba) (w 0xfbc04786e702bd 0xfb2005c05d0016 0x66423a408f832a 0x1b0434e83e682bf))) (q (q (w 0x62e1668183813e 0x11da0cbc00b00ba 0x111c1c888770162 0xdd41b882db058a) (w 0x111c33e41a98016 0x25410080090d02 0x45a0d4c00b0352 0xb2433b8251011e)) (q (w 0xdc416d81e10f16 0x65c0d4815f06ea 0x40a047c05d0016 0x21641bb862701c6) (w 0x5dc1f682bd04de 0x7fc01486c10012 0x3ec0478093012a 0x16dc005815f07ea)))) (q (q (q (w 0x65c1f981a9085e 0x147c2c3408f80ba 0x17422080290232 0x1740cb83f5011e) (w 0x740f0871481c7 0x174220811901fe 0xfd404780e3000e 0x1d1a047c05d032e)) (q (w 0x111c1b740e391ee 0x19da07dc5a30586 0x25434581e10f16 0x9412180fb00e6) (w 0x174005808f004e 0xc0417f871a81f7 0x78410087b08207 0x1a6208bc36f06ea))) (q (q (w 0xfd408b415f88c6 0x90c08d810300be 0x9c012800b00ba 0x57a047c0fb011e) (w 0x2cc33c40fb8586 0x2ce0f0839102a6 0x45e33183bf08e1 0x2c02e83ef0315)) (q (w 0xa3443f4153811e 0x116404383e506ea 0x17404783ef02a6 0x5de00d878882bf) (w 0x13142e586b706a1 0x210402f418b8c4e 0x57c37a8153004a 0x17404783ef0016))))) (q (q (q (q (w 0x254071868a8017 0x38e39f862e811f 0xddc1068683086e 0x208c10f88e902a7) (w 0x51c09882810012 0x57e00586f90032 0xb1401484650b51 0x60c0ac81978012)) (q (w 0x2c02e84e902be 0x128c1b083b882b3 0x2407880c7008a 0x6401181310502) (w 0x3442c340f18df2 0x65c34588e90052 0x13a437c832501e2 0x1740ac83f30016))) (q (q (w 0x5a40b9811881e3 0x54c10441318502 0x87c0c1809306e2 0x17437c80190262) (w 0x4c6078814f0016 0x161a0a1c2810285 0x31c014811902e6 0x1be425184a91072)) (q (w 0x3c409883f30286 0x17c2078c00b00ba 0x1f4c0d886390302 0x18b431183290bfe) (w 0x47608e81130263 0xfec09981f30025 0x7c44134133831a 0x4cc09881e303b6)))) (q (q (q (w 0x80c02e83e7033a 0xaa40a0838d06ee 0x8c0c1811d0016 0x94414183770242) (w 0x23c42c800902fa 0x476078805d02ca 0x8b4099c0c70051 0x54e445885e8287)) (q (w 0x59c09881430416 0x206c41c83770552 0xfd425184a90956 0x2c0bb832501e2) (w 0x56a0acc05d07e6 0x4ca0a1c14302a6 0x28a099c15b035e 0x50c09987750982))) (q (q (w 0x128c25484ab1072 0xfcc1fa80150016 0x47608e815900ba 0x474099c859101d) (w 0x2c078805d011e 0xe34049802c823b 0x5dc164836f06ea 0x5240c18203000e)) (q (w 0x1c14a80930052 0x50e18a817e805b 0xddc25b85bf0b02 0x3fc00e83251036) (w 0x3ac01683f507e6 0x16dc14a80930232 0x1c00580f100ba 0x1ef4317402d823a))))))) (q (q (q (q (q (q (w 0x51c216840e81e3 0x38a07fc44f0df2 0xa4049815b043e 0x344248843708b6) (w 0x10d426b820d02da 0x23c0be83770012 0xb41f7800b01fe 0x140c2e640d180ba)) (q (w 0x47c182862f098a 0x24c102821f045e 0x27c1f4843708b6 0x23c0be837707ca) (w 0xb41f7800b01fe 0x80a04fc0d100ba 0xfbc01181410306 0x94420c809e81c7))) (q (q (w 0x344071812105b2 0x3fc0478009086a 0x23e005805d005a 0x1bd401480930529) (w 0xfbc07f808f000e 0xb6005805d005a 0x118c2bd82a906dd 0x7f40ea408f8586)) (q (w 0x18ac2ff83bf0362 0x9b41ae84e30c46 0x45403381150202 0x16dc46784b68127) (w 0xa3412982550126 0xe2c04a80090266 0x21c1b7837506ee 0xb4047802500be)))) (q (q (q (w 0x17c2049c00b00ba 0x122c0a1826501e6 0x16dc25b85bf0b02 0xfd4345809f86ee) (w 0x194004805d07e6 0x23c049842f012e 0x24e02e802d0016 0x203a04bc31901b9)) (q (w 0x25c09840d18522 0x46c1b783770de2 0x23c02f8087021e 0xb40688093000e) (w 0x27a049c05d0016 0xfd41f9800b011e 0x23e016805d0126 0x23c1b782f91035))) (q (q (w 0x23e016800b0126 0x99431886ff0bb5 0x24e2c0855b0916 0xdca04bc7d30c41) (w 0xaa41db83b10932 0x21c24b848f02de 0xfbc26b8459063a 0x2c02e802d011e)) (q (w 0x63c0c983e68017 0x6340c483e6805b 0x27e26d820a811f 0x135445f86c30d1d) (w 0x38e005805d01bb 0x3fe235828d07c9 0x3fc0c188250051 0x476005805d0012))))) (q (q (q (q (w 0xddc25b80930b7d 0x1294253836f0086 0x21c36185b7002a 0x17c08786ed01f6) (w 0x11ac1f2829100ce 0x474014805d0016 0x24e11988248087 0xdd416182bb0165)) (q (w 0xc04a868b0052 0x25602e800b0126 0x2c04980730051 0x1ce071809500ba) (w 0x10c01484a30d85 0x2c02e8093012a 0x12c4266404381c6 0x46c40487db07ce))) (q (q (w 0x17402180730462 0x1d8424040438016 0x10e005804309a6 0x2c021823502e1) (w 0x19143e986388087 0x1f8c3b440738876 0x23fa049c11503de 0x11940e3409588c6)) (q (w 0x38e04383748167 0x3ee01485c90a79 0x2208dc5810d7d 0x4761f8824f0206) (w 0x89a090c1571101 0x115c3484131877e 0x33e23580ce8283 0xdd4003825103a5)))) (q (q (q (w 0x8c26880cb052a 0xdd412883e48287 0x51e26880cb052a 0x15220a4c70b0c41) (w 0x20c416482950036 0x196032802882a7 0x71a0abc8610c21 0x164c243415988da)) (q (w 0x5660ac823a82b7 0x45401482ff07d5 0x5662688159046e 0x57e26880cf0305) (w 0x472048c0910529 0x9c14880cf109e 0x59e1e38276823b 0xafc045842b0289))) (q (q (w 0x22e340836f06e2 0xeaa0a2c42110c1 0xa520b4c2d505a2 0x5b61ba82ff04a2) (w 0xa20b8c1151079 0x1c74320408b8116 0x5de089882a82e7 0x22f20bec8df0c21)) (q (w 0xfd4059417f8702 0x60616b82ae8167 0x1882027c39b009d 0x1d14310418d8a6e) (w 0x8dc251815e832f 0x8c23688250996 0x17fc0dc81c082bf 0x174021815e833b)))))) (q (q (q (q (q (w 0x6360c6862a82bf 0xdba02fc10f00bd 0x566268823902b2 0x6a630581b90c35) (w 0x47a0d7c85d087d 0x9f430640e781ce 0x65c31641c18c16 0x4720cbc54b0c4e)) (q (w 0xefc131411d804a 0x71e311862b0d0e 0x1740af87df09a1 0x4860d6812083a7) (w 0x10c02e83f502b1 0x56410c812082b3 0x2415d808d003e 0x10c1b8836f0052))) (q (q (w 0x25c311401f885e 0x1d62046c4d30c5a 0xddc1b7801f0206 0x1743f98065011a) (w 0x74c11d84c909a6 0x1bb200fc04302be 0x132400f806587e6 0x7e0e9805d02be)) (q (w 0x57c046c6c30051 0x474014409780ba 0x1740af8097003e 0x50c0a3401f8086) (w 0x134411c802500ba 0x434081c01f012f 0xefc0ce411d89a6 0x486313862b0c22)))) (q (q (q (w 0xfcc14180931069 0x54c40c82948287 0x1d20a1c0250286 0x50c09041478eea) (w 0x10c02e87f3064e 0x47426985b7003e 0x482081c1030992 0x132c11c84570b6e)) (q (w 0x10c02e8103099e 0xdf40864103803e 0x7c081809708ae 0x33c02e401f80ba) (w 0x128c1f240978086 0x10fc05480970526 0x7c23084cb0086 0x23e404a409780ba))) (q (q (w 0x2560d782c30b46 0x78422386cf081d 0xfcc1f383710153 0x50404a83a7012e) (w 0x17400f843f08c2 0xf9a04bc04302be 0xdc41a780a9095e 0x2541d3840b012e)) (q (w 0x10fc0a0804302be 0x17400f84610996 0x25623684ca803f 0x124204bc231099d) (w 0x1842054c42d0b5a 0x16040c640cf8086 0xddc45b81038b7e 0x10240a083f306e2))))) (q (q (q (q (w 0xb7a086c01f00ba 0xe9c086411d877e 0x10c26a88bf012a 0x18ea086c01f00ba) (w 0x1984439860d023a 0x1f941f985b7021a 0x17406784090282 0x7f40e8410d803e)) (q (w 0x17043ab85950382 0x47c45b853101c2 0xfa41bb815b0202 0x5b41b88007056e) (w 0x1b0c0a0829506ea 0xe9c2658437043e 0x43445f84d5012a 0x7c021805d0812))) (q (q (w 0x17640dc81c6821b 0x1d54086411d8bfe 0x135402e86c3012a 0x256317801f803e) (w 0x4363c886e51179 0x1922090c05510a9 0xca431f414385ee 0xfd404941598656)) (q (w 0x57e21187a08127 0x2be11580af0409 0x212a0cec357069d 0x16c431f41ad88b2) (w 0x70643a8610835f 0x71e31183290239 0xa4c17d80270359 0x87c10181c0835b)))) (q (q (w 0x71e0e3861083a7 0x7563e2801f02b1 0x158a0edc3a10709 0x10c31241e18fba) (w 0x66e0cd85b883c7 0xe4c307801f0c09 0x7c31241ff8732 0xee405680da8417)) (w 0x8426140db8762 0xb4a010c33904be 0x2ac05900aa 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12544231877068978765895),(5,17047445691),(11,15436873947),(15,2089179),(16,8458710693676141160943177408593989),(22,127558852403371),(23,102265185853589),(24,1053962723153600659),(25,873787398487720084),(28,131952670662715),(33,1794235),(37,93696436745360302324047897),(39,12618009843415447429151),(40,23576045938027306682605586),(41,873787398823288983),(42,596757225156455090229926371479),(46,1884379),(47,1044962121035882659),(48,1720514708115996766),(49,70730425552640975227945066),(50,1071983718397493406),(52,15532581899011788906521),(55,139653010907195),(57,70730056554709106455076956),(63,104575662488404121520398365),(64,139653010489403),(65,633898146676459638312316526792),(67,127558852665547),(69,72846562340427366932267182),(70,1153061707842961566),(71,127558852419759),(72,8634062628077182378131),(73,15503646889),(74,1794174),(75,140754602647735),(78,7139648369266160643652422035931166),(79,8633932013241286017178),(80,8523751527),(81,10805797016),(82,9372026982012915613822),(83,1071985916682657962),(84,9445818464107142906029),(85,8154316651930533970070),(87,104466155258005),(89,129208119845033),(93,16108069021),(94,115465033918148490453106719),(95,115463853326510728799469599),(96,37935634415634),(103,1794106),(104,127008694264015),(109,9445746394416664527000),(110,140203236532411),(111,1085496718383702182),(112,1153049063056547993),(113,1044962121841500314),(114,102266259726501),(115,819750801170038951),(118,3992318001811002084079546990054010034137038866),(120,139654084771951),(124,11476992165),(125,72241877939066984071413896),(127,1148545463832142019),(129,209472670204017),(130,1612358492499599401),(132,487303126865555190616936877163705083854866),(133,77380144848956864553386152),(134,837769594772635740),(136,9372026982012914884704),(139,9371999954916922015870),(140,8523323606392395554974),(141,231454781792292),(142,579420622632206786371411992632),(144,71939609631197679930515607),(145,574473698252265855907775398024),(147,28253503523),(152,62129588371497),(153,1040455223410442386),(158,62128917282889),(159,1040432130579267720),(160,17114734823),(161,1144046262184230998),(162,62126568202266),(163,7969822190145295818902),(164,13577704420305493917793),(165,8670897547437199876254),(166,1071985916682657967),(168,1490995),(169,8634062628077182599319),(171,102261829648410),(172,14631485523),(173,229263878766666),(174,1720444884026613847),(175,213312839983132),(178,76775645036654204835971270),(179,463922444504686642),(180,1585320401457225797),(182,128657558921370),(184,77077581330128137985908905),(185,12544794894093213466644),(186,15906349212),(187,130857387286697),(188,1914091971288031279),(189,1720444884227596335),(190,227061634187346),(191,25502892129),(192,72544109475045882166034568),(193,1044962120968954014),(195,16107577515),(197,1053965466630733886),(198,195728774856817),(203,1914161798061817926),(205,1715973724824395870),(206,15101255830),(207,102260688748569),(209,4132421980222996709406),(212,1053944579600760883),(214,5192893615759984079113828429217960),(215,8043744286523381202967),(218,1153039715597213865),(224,139650460467263),(227,70730056491688950858498104),(233,1144017671660322879),(234,14362329171),(236,140203236450487),(237,1540300897656692806),(239,1040432681274646678),(240,188572418891844),(241,1531994),(246,8560262138234816569415),(251,115758816687716191296962619),(253,1144046262184312928),(254,10201014327),(255,819708464871432246),(261,2089050),(269,1663173),(273,1540282755446251587),(274,1720444883153936415),(276,2877975834164675854366),(277,104466155413658),(286,139650796044470),(290,3800452665383399768119),(292,3763473600595984924690),(293,445897599628140562),(299,22972284108085281740259346),(300,195717969240100),(301,22817767443),(304,186922480279625),(312,633898146602654643219580125360),(313,17046577255),(317,1896144101419352137),(322,8560081976655522889765),(324,130857387614409),(334,9445818456959310438560),(338,231454110531634),(339,441403346520670258),(341,1062978717293699247),(342,25503334459),(344,8560262138234951712904),(357,169328817659929),(374,72846340934460285912662152),(375,25502294075),(376,1245205),(386,132506252026009),(388,132506654728361),(393,8892303535410215682184),(395,1148549312391143607),(406,26374594578),(407,846820508001854151458145681490),(409,17114734779),(410,117659958665270),(413,15906717853),(415,186923151335444),(420,3468379737511575207961),(426,127008694264009),(431,1878129702909657138),(434,45084876021785),(446,15503909065),(449,186923486953501),(450,188022797295686),(451,572016532814225478),(462,1720444883556900943),(463,14630527069),(465,140203840430281),(468,14429905049),(473,8892380105951005048992),(482,13355951675504417628234),(484,436900847076114491),(485,229254349078578),(488,463921344657563698),(489,231462633357362),(494,140754602746007),(513,53882579992635),(516,140203505017057),(530,195720653889581),(533,132507057873052),(536,3121521),(540,128650444660839),(542,14094370921041806483550),(543,140203505017022),(549,1053968765165486172),(550,68623971425746554798507030023783464990),(553,132507192090782),(559,209463542431799),(564,986406529451737270),(567,15906152610),(572,1053968771004825710),(575,25502253147),(578,1144046262788341919),(579,199027309002826),(582,636374026533547846395690778760),(591,1540348732519940190),(592,237501088940082),(622,195720653889609),(623,216058464321554),(626,145690391314460),(627,423388948346626073),(629,4685887375921562181657),(630,1661881595122647120),(631,22884876348),(632,3547445),(633,423388948346748948),(634,4169450602750737612873),(635,213310356422684),(636,67707815720607179921850504),(637,233103042428978),(638,231453774987314),(639,213860246470686),(642,441403346520522777),(645,414364154825424916),(648,155585324933138),(658,3416373),(659,3449141),(660,25502294113),(661,1878059875398467634),(665,3449143),(666,2810167),(668,3383611),(669,1153061708111536311),(671,208914457829467),(672,508965587939639364),(673,3383643),(677,3481929),(678,140754603040951),(679,3219787),(682,62128984391748),(684,3416405),(685,3449173),(688,855786745081594010),(690,3449175),(692,3514711),(693,3416411),(694,229254751731762),(695,25503285340),(699,1966189),(700,3514721),(703,3416421),(704,3449189),(705,441403346520670244),(709,3449191),(710,3481959),(713,3416427),(714,3481963),(715,1058466322244468931),(716,11364014096900201840694),(717,34156102471260893316792361),(718,172627486793770),(719,103366957998188231062380569),(720,3481969),(722,227055728476210),(723,169328750559273),(725,3984938123267783753778),(729,1720444882952609847),(731,16108044397),(733,1720444884227678255),(734,195720318378052),(738,14056842373115293614154),(739,3383679),(743,208914793455707),(757,100066832859173),(808,7748737179928536761279703933476946),(820,22885007452),(821,215509513912350),(822,118761685704857),(824,123158724870213),(825,127008090284233),(826,1720444884026351671),(829,342309858516942869),(831,216059135492124),(834,1144045709810909342),(836,3481957),(840,17114734830),(845,486442642000461874),(848,195719647010852),(853,125736255201669285199405106),(854,1720477324451766382),(855,2924885),(858,15705358435),(859,3416445),(860,1153061708514517182),(862,169881123831858),(863,195720653889572),(865,140754603008207),(866,1720444883154165822),(867,1071984270166646953),(868,25502163003),(870,1612349146651091017),(871,102266125508775),(872,3121493),(873,22817759252),(874,414364154825424932),(875,1720444883556876367),(876,25502294108),(878,13208949749344905117896),(881,17114734827),(882,3137917),(883,1085495069049020623),(885,186922815791129),(886,8781695141206379839646),(888,14832672962),(889,1071984270166581411),(891,70126220762173494508462216),(893,12618036868861838114889),(894,186923151409177),(896,6937178365188342412731275467743314),(897,25502113852),(898,1544788553761251383),(899,25502253153),(901,13577312605488510935113),(904,486442641329299476),(907,119855291031639),(912,13209021818475291271241),(913,1720444884228071518),(914,186923151450180),(915,186923151482953),(917,463922444840394825),(918,1400997),(920,12987016787982040137801),(921,1387192251872329764),(923,119861129764959),(924,436900847075950624),(929,25502122043),(932,208914793455708),(933,2877899259225504448536),(934,1085491219281576092),(935,140754603040999),(936,62128581656649),(937,230904690343996),(939,12483739699),(940,140201558532279),(942,186930399248475),(943,1638469),(946,1720444882482815007),(948,1040435979876753577),(950,140754603090155),(951,905316444572688534),(953,140750978621593),(954,1269909),(957,972895730032459929),(959,186923486994500),(960,65289410679062857581273236),(961,1540284404982276118),(963,140203705950367),(970,1085498367852232860),(971,1720444882751512638),(974,11437553315291949621286),(977,126458199302230),(978,1720507014486941790),(979,8560329699376322068646),(981,92369177608213),(982,871582328814331690534245572632),(986,1085496718383702214),(987,195720318058537),(988,188022797295638),(990,131957099847791),(991,195720318099492),(992,13691838661),(993,1040449724778659998),(996,963883583378350243),(997,62128984432713),(998,7969930299079092674696),(999,10940022933),(1001,62128581697609),(1002,25502253115),(1004,486442642336047154),(1008,17114710241),(1010,17114603735),(1011,15034171485),(1014,1153061708111470767),(1015,140754603040975),(1016,130857655943211),(1017,15034179781),(1019,25503334492),(1021,186931607699548),(1022,25503178938),(1030,1071984270166646959),(1035,97318457401512),(1039,968380583385489559),(1040,140754603090127),(1044,1040450275608215705),(1045,130857387237542),(1047,119860459299015),(1048,120410080755863),(1049,12544605708823734927414),(1050,8523332621290513662120),(1051,25503285472),(1052,77380107905920325006196896),(1053,12684927138),(1057,140203236188335),(1060,72544109294885952004866184),(1062,132507192058014),(1064,1071983719337189542),(1067,1531343734435446852),(1068,1040449724778561682),(1069,126458467762269),(1074,1144019320927740062),(1075,1071985918763294925),(1076,25503203436),(1083,129758144225455),(1085,1720503715952058462),(1086,208923317321788),(1093,1040435979876753583),(1105,986394981894971547),(1108,779216205366214819),(1110,1878054926186668087),(1112,846820507485345285507434299446),(1114,1080966176425631856),(1116,927842140230459543),(1117,1523773),(1119,17114603710),(1120,131956428636253),(1121,131953878958207),(1122,1917037),(1126,572019282264465481),(1128,128657893703773),(1129,123157516886070),(1130,855785096552505515),(1132,1053912139175805020),(1136,15348772061895213105352),(1144,27986313440),(1149,27986362460),(1150,7969853728537095381128)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1643516,get4 s1643516 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1643516 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x83e1ae83f705d9 0x4d210cc37f054d 0x5bc0d5416382c6 0x112417a83de82df) (w 0x108429f42278dae 0x8be0c6862c845b 0x176a11fc00f0f99 0x9c121424f84ca)) (q (w 0x98e2df870284a7 0x131a134c7ef0051 0xa20c2c4c3030a 0x5c611b823902e2) (w 0x272105c20b0c5d 0x10242f1409d830a 0x9b61df83bd0bca 0x12d213bc01f0c7d))) (q (q (w 0xdfc42b427d86b6 0xa06147834c84ff 0x3de07b81631151 0x8e424802301f5) (w 0x3ee1bd85c50a7d 0x98401e803704ad 0xde19586d3066e 0xf623f86d10da5)) (q (w 0x1762057c775015d 0x6c428241638dfa 0xa2e0d883d084af 0x188c2ff84e70bb1) (w 0x80c0658242851b 0x71419e40cb8412 0x16042ad84fd0d42 0x18ec0508636838b)))) (q (q (q (w 0x193c3e586328413 0xa4e24d832b0c96 0x103c20a82dd058d 0x131437287d4852b) (w 0x137c12e867e852f 0x94e012825284bb 0x1e9a151c5c5096d 0x1f410342a9800e)) (q (w 0x15ac25d836b041a 0x1d5c1e942078d6e 0x190c1d0864c855f 0x17bc1b286208577) (w 0x47430842bd8bb2 0x5fe0bf8626823b 0x67e2ec819f0c49 0x93a152c1b10549))) (q (q (w 0xafe19c8337007e 0x20e20f5c1eb0bdd 0x166c31542c1818e 0x1802161c1b10bde) (w 0xb163068607119a 0x185c30e88cd0c25 0x6a60d482c50372 0x191a162c2c50c15)) (q (w 0x18c43208645119a 0x70414b8610858f 0x140128090852f 0x1f0c0438468800b) (w 0xc2048c0050052 0x1ef414b403181a2 0x2c049862f0b6e 0x5f214bc05d003e))))) (q (q (q (q (w 0x18ac1df86230652 0x125a0bec8370b72 0x1ff2096c3e7025a 0x1ab42e583b10d6e) (w 0x12d4049812d086e 0x5f41ae84d70642 0x1741fa801f0016 0x71a096c095052e)) (q (w 0x5f60e085ff03fa 0x1bdc154816b01f9 0x5f40f78115027e 0x7c005812d0026) (w 0x18ba08ac05d07ea 0x122425a83570316 0xfd4095882b086e 0x17408a80930382))) (q (q (w 0x4ae14b801f0016 0x20dc2e08595090d 0x20c41ab8437056e 0x21641a9834d07ca) (w 0x17400f800b0122 0x4ac09b810f0123 0x24c14b83f5034a 0x242095c05d022a)) (q (w 0x24c1fa810f0226 0x1aaa089c05d022a 0x9c42ff86b70966 0x2c0e08757106e) (w 0x4ca096c1e5003e 0x4b41ab834f0062 0x17407e846f003a 0x12b40a9834e8063)))) (q (q (q (w 0x1c02f801f0016 0xfd409c81350062 0x17408a8093052e 0x3a2018c0130226) (w 0x2c0d381550226 0x4bc14b81a5003e 0x24401880130256 0xa5c1fa8031034a)) (q (w 0xdf402e81150126 0x19d2018c05d022a 0x185c32b865503ee 0xb1c3ec83290222) (w 0x18a02fc1a9058a 0xefc33088d100e6 0x9f405285b700be 0x17e00f800b09b2))) (q (q (w 0x55c15b807d06e9 0x16dc35685cb02b6 0x18bc031c01f0382 0x174049801f0016) (w 0x7cc02b81de80e7 0x1ab447885ca8123 0x1641a740e9822e 0x24407480fd86b6)) (q (w 0x10dc0398305109a 0xc402e801f0016 0x172c362862280e7 0x45c0e0862711e2) (w 0x3f4005801f0123 0x51a088c01f0062 0x35c0b2816d0192 0x940888361060a)))))) (q (q (q (q (q (w 0x7cc02e83f5003e 0xebc03a41118062 0x38c1b78831005e 0x7cc1b080e1010e) (w 0x1b9c048402f87ea 0xa4017805f003e 0xfd401881f30222 0x1b1c00f800b00ba)) (q (w 0x1741fa807302ee 0xa0c0028008805f 0x1bb41f383e5021e 0xc14031400587ea) (w 0x18bc049800b01d2 0xc4017837d003e 0x5dc002400b80ba 0x174017800b086e))) (q (q (w 0x181c0ff8602800b 0xbe0fe85fe8017 0x74209882f0301 0x61c0c481ab02de) (w 0x68a018c13b026e 0x4a405f8105044e 0x146c29885890b96 0x118c376405f820e)) (q (w 0xe0432c40638052 0x17841cb85de80e7 0x8d4119826880eb 0x5ca048c4d5117e) (w 0x1342ed40bf8cd2 0xcbc45883450df6 0x178403a87ac809b 0xdfc31240758bb6)))) (q (q (q (w 0xe001806681c3 0x132004c0890011 0x3bc12e404d8682 0x19e19683cf079a) (w 0x2260db803b0395 0x13d2071c53b117d 0x2a436740e98836 0xf52054c44f01be)) (q (w 0x3be27b815f01ea 0x156147829100a9 0xb2a082c37f09e5 0xec2083c1b10d7a) (w 0x1a6a088c31f05ca 0xdec19880fb0802 0x4561fa86c68227 0xdc109841f0979))) (q (q (w 0x156435b852b037e 0x1abc2de403786fe 0x45e132841d10ae 0x18e42f2859f0c15) (w 0x45e1bf81168253 0x18fc32285cf0c8d 0x163c35b8569009a 0x1b72026c6dd0b12)) (q (w 0x1354265845d0122 0x22fc11a82330052 0x4ae1ae80dd06ae 0x1d22096c7010c8d) (w 0x1d22097c65b10b6 0x9d41a381af06ce 0x173c3194133825a 0x4a420d83c50266))))) (q (q (q (q (w 0x1adc096812f0b26 0x18fc2e786448267 0x1adc2b4812d0266 0x13409585890b1e) (w 0x7541ae8361003e 0x8c406e84bf06ae 0x1354265845d0122 0x22fc11a82330052)) (q (w 0x4b41de8704809b 0x22b2095c65d0c1a 0x184425f835703aa 0xf32096c563009a) (w 0x9d4366829f08fa 0x1634096860104ca 0x158c2b3857f0a96 0x1372096c3bd06ba))) (q (q (w 0x11f438841338afe 0xa7c15086cd00d6 0xd1c09985470b12 0x18042ea826504ea) (w 0x1c84310406b877a 0x15b426a835d0b12 0xef4096806b0372 0x75402686110256)) (q (w 0xd5c1b0835d097e 0x1b8c35a406b8c52 0x9940dc82a70257 0x7c31b860910b6) (w 0x4b630884bf03aa 0x9d41a38117035d 0x158c37181290c42 0x45e25f81d5003e)))) (q (q (q (w 0xd7a094c8ad0c01 0x12fc0ea81b90dc6 0x1844035812d022e 0xd5c1b0835d009a) (w 0x1814132827e8267 0x45c2ac81290266 0x7c035812d077a 0x12fc0ea835d06c2)) (q (w 0x1ae1ab804d0c22 0x18aa08bc12f0cb9 0x18842ec8625006e 0x7c47086b7022e) (w 0x208430884bf03aa 0x1341ab835d06c2 0x8e401484d501c6 0x188c45f806b046e))) (q (q (w 0x75408e403786ae 0x862035c21f097e 0xd8400f85df049e 0x12fc1ab81d506ba) (w 0x9941df8218822f 0x7c30086050c16 0x1aa08ec4bf03aa 0x9b408b406b83d2)) (q (w 0xd5c3ab811d00d6 0x13445f835d06c2 0x232026c0370812 0x135402682370472) (w 0x1d4a01bc037117e 0x22ec31682af0842 0x72401f826c809b 0x1f940ea852709fa))))))) (q (q (q (q (q (q (w 0x132035c1b3097e 0x8ec06383b506ee 0x1354071840908a2 0x1f8445f8199006e) (w 0x13625f87e503aa 0x16942dc80e10979 0x7c35a88c51176 0x6cc25f87e503aa)) (q (w 0x17da046c04d0c22 0x1ac2d383bf0ee6 0x12f42df852709fa 0x12fc3f281d509aa) (w 0x16dc30888bb0366 0x31c0f283b506ee 0x11ac1f98029096a 0x1354026808d08ae))) (q (q (w 0x1f8445f8199006e 0x18a416185fe809b 0x117406d87730c5a 0x8c411a80290632) (w 0x75402680dd0122 0x135425f88bf0332 0x1363f287e1006e 0x83410882030c21)) (q (w 0x22ec1bb85aa80d7 0x8e411a83b50eae 0xa435a88c5018e 0xdc26a845d0dc6) (w 0xb02046c7e10332 0x119c23c4025804a 0x66404680250052 0x10dc01b84d5099e)))) (q (q (q (w 0x1f940ea804d0fc2 0x94014408d897e 0x115c236846b117e 0x1f8401b84d5011a) (w 0xde3178025809a 0xc2c2ad80010685 0xf2c1e485bf0ac6 0xde41c982110976)) (q (w 0x126c31680250c4e 0x600f8625093a 0x1361c983990415 0x236054844f081d) (w 0x23041b8807d0289 0x5c04988d30442 0x1f9c021861100e6 0x1b9c045407386ee))) (q (q (w 0x22e1fa80b3089e 0x5c1bb8073000a 0xa4c19c40178fce 0x18a2039c5bf0ab6) (w 0x4c2048c62d0872 0x18b431385ef073e 0x2a6315809107ea 0x2a6054802501e1)) (q (w 0x2a605487bd0129 0x29206ec293057d 0x1ef41ab84a50996 0x29604884370512) (w 0xd3c26880cd0305 0x10dc066c3e50522 0x18bc05480a50122 0x13407440a58f7a))))) (q (q (q (q (w 0x1f9c31586230c42 0x1954338854081c7 0x7c31687e701c6 0x2943de81d501e2) (w 0x1594124834281c7 0x3ec2df81bd0376 0x3a61c9853f0226 0xe12078c7510c61)) (q (w 0x1e1c376411383c2 0xcc40744117901a 0x17fc315829b07ae 0x25407180910c4a) (w 0x45c31740958f7a 0x2440718095086e 0x16dc31380a90f7a 0x5c40f787688123))) (q (q (w 0x2440528622812b 0x9aa01bc7bd006e 0x83c15a824d0222 0x135c1fb835d0022) (w 0x1c41dc40118642 0x12d419083130123 0x441ae83f709ae 0x934048820e814b)) (q (w 0x12d400883210de2 0x2941ae83f709ae 0x1c43e0820e8123 0x135c25a8091053a) (w 0x294008835d07ee 0x74173810a8023 0x135c19080a50022 0x1cdc261401187ee)))) (q (q (q (w 0x24602c819c80e3 0x296116811b0b7d 0x9541d581ed0709 0xe5c32b40a98e4a) (w 0x28432640e38c9e 0x38e0fd80e3072e 0x155419e802b0659 0xb3c12f82b881d3)) (q (w 0x2e4335854f01d2 0x130c26381850886 0x16e42e385bf0ab6 0x3a61b58421096e) (w 0x127a050c0a10575 0x1594085c6230e2e 0x45e0cd87f68223 0x77208dc3630151))) (q (q (w 0xeaa08ec88b1172 0xe3a094c30b072a 0xab200cc01d0032 0x169c3d5401d860a) (w 0x4b610881b30392 0x4be35b80e10e85 0x188431186eb0bb1 0x4c61ae835706c2)) (q (w 0xfc2f7801d0bb1 0x12d40f281c90b4e 0x18b41f784d70262 0x6cc0fa817f05de) (w 0x149435b85590422 0x47a00ec12f00ba 0xc74190808f0f92 0x123c24883e707ca)))))) (q (q (q (q (q (w 0x4be0bd81a0811f 0xc2006c4e50019 0x12940664031801e 0xd22066c4610e9e) (w 0x8b431641318726 0x189c09886228267 0x4041f2826f004a 0xfd423083e7019a)) (q (w 0x118408a85ff0bb2 0x29a098c01f0c4a 0x18c01888fd0e5a 0x65c2b340a7801e) (w 0x13405f41358686 0xd1c29a81d6817f 0x2fc01a8033008e 0x21c07f84150402))) (q (q (w 0x108410f82350052 0x4d4005843f0362 0xf9c08083e504de 0x75400f87e708c2) (w 0x7c3f380f1097e 0x129405384bf03aa 0x334012801f0996 0x2cc08a83e7021e)) (q (w 0x11840f986910c5a 0x18ca005c13107ea 0x1adc2ba8731045a 0x44c2b185650ce2) (w 0x65c2ae40878686 0x16fc00084fc814f 0x943f387f701e2 0x184425f81d5003e)))) (q (q (q (w 0x11bc20740018eae 0x401880bf8e5a 0x7cc348862d0016 0xf9c08780cd0262) (w 0x7c0128461022a 0x394246400187ea 0x10ac10d840f047e 0x35c05784d90f2a)) (q (w 0x14c3b7807701aa 0x1dcc00083e7021e 0xfd4059806311fa 0x2e00781f306c6) (w 0x2c22783e30045 0xfd40078283050e 0x67426c400b83e6 0x8e1ad8059096a))) (q (q (w 0xc603880430d59 0x1f0a029c0e10db1 0xbbc30840238046 0x3ba02cc0530086) (w 0x9943e984ff0712 0x180405e806384c2 0x18a038c603066a 0x188c31083290eca)) (q (w 0xc4222844300e2 0x16042ad85650b8e 0x8c02c85bf0b72 0x8e137862f0c5a) (w 0x9941cc83810225 0x18bc31186210c4e 0x16407e87c280b3 0x7cc0058023060a))))) (q (q (q (q (w 0x24c00080b307ea 0x156c3fd400b84de 0x123c20b88690b7e 0xcc022801b0646) (w 0x1e5421580828037 0xd3c252801b0012 0x674227837d0fce 0x2ac1c84009903e)) (q (w 0x22c451823d10ce 0x207c0ce80090086 0xfd422780df021e 0x2cc01480930002) (w 0x5c01a850a8013 0x228c3ab88bb0066 0x6e40f802f0086 0x1cc2bc803f00e9))) (q (q (w 0x8e3f386d90b86 0x5c36a81ab0509 0x1d5c45d810f01ee 0x2cc01180430036) (w 0xdf4009802f0c5e 0x24c000862d07ea 0x20e42538848802f 0x67440f80c5021e)) (q (w 0x4c004801706ae 0xa3c148837d0052 0x2600580b307ea 0x1adc00e80cf00a5) (w 0x18b4009c0310b96 0x14c43ce85fe8037 0x16fa019c611003a 0xcc02180530222)))) (q (q (q (w 0x6c21b83e70202 0x6e017862f0c5a 0x181401f83a10209 0x13aa01ac6030baa) (w 0x1764311862501c2 0x4040198043006a 0xbc004801b01be 0x18bc1fa826f0016)) (q (w 0x18ba004c0010126 0x43da862d0026 0x241f284370126 0x1fcc2cb400b87ea) (w 0xd5c1ad8023002e 0xa4005837d069a 0x1ed41f2862d08c6 0x18bc05983f50012))) (q (q (w 0x1f9c06e40098002 0x4e04380f08017 0x171c2a1872301d1 0x108415184b70b72) (w 0x4200bc37f0656 0x134311401b860a 0x28432740238c4e 0x32a017c1430742)) (q (w 0x6c42f540338556 0xc44276870a806b 0xc5c2428240808b 0x1b8c3f684cb099e) (w 0x32403c404d812e 0xc6c15940598186 0x8b413b4063850e 0xa038c6470286)))))))) (q (q (q (q (q (q (q (w 0x3c3c0807701aa 0x1ce26986b88007 0xa0c14a818f01cd 0x11841f383e5050e) (w 0xd5402e4075803e 0x20e049805c80ef 0x15642e680210e49 0x1d2010c5630aca)) (q (w 0x70c25e40018002 0x169434485bf0d7e 0x10842ab855d0ab6 0x8c1464075877a) (w 0x22e3138381010f 0xcd4419811b0c05 0xff41c080230b66 0x742e585730ac6))) (q (q (w 0x18bc36485bf0ab6 0xdf402e40a18c4e 0x28403083970c4a 0x18bc308801d0b96) (w 0x95c2ff40618c4e 0x28619583810bb2 0x7cc00780bf0245 0xff431483bd0142)) (q (w 0xe5c43d84c3086e 0xe5c43d843d0c5e 0x18bc03080430c4a 0x17fa050c37d0c4e) (w 0x2842e68629054a 0x10c312832b06fa 0x1cb401940a180c2 0xce091883b08de)))) (q (q (q (w 0x172c14c8253040d 0x1c21e814f0562 0x3c225832b0066 0xe04045836303e6) (w 0x10c312839707fa 0x284313862f00c2 0x2bc001821c8067 0x23f4328822b013e)) (q (w 0xa42e3854300b2 0xc242b780630b72 0x3c3b9800909b2 0xcc045836303e6) (w 0x10c312832b0142 0x18bc1c083fd00c2 0x49c12440038c4e 0xf42df80338076))) (q (q (w 0x1ed4462856f01f6 0x189401081db04de 0x188c08683290086 0x1661eb862f0702) (w 0x3ec1c380330079 0x56411684210b7e 0x10c311862d0c4a 0xe040118059022e)) (q (w 0xf5c14d86270c5e 0x18b2019c37d07e6 0x1743128397002e 0x15b402f40598c5e) (w 0x17bc0d881e701e6 0x17e1de82150bfe 0x1c0c2df815109f9 0x18a41de832b00be))))) (q (q (q (q (w 0x11ec317805d0c4a 0x189c001803300b2 0x17342ad875c8007 0x10c45d40338702) (w 0xcc31240598976 0xe042e586b700b2 0x2d40b0809c8067 0xdac1d684b70976)) (q (w 0x156c2a185730b7e 0x188439385570ab2 0x18bc1c0832b072e 0x1bc30840338066) (w 0xc01986250086 0xdc46c40038c4e 0x16639386008067 0x186015809b0109))) (q (q (w 0x18e1c088fb0b95 0x8a2037c5290c59 0x130c0c280b90886 0xcac1cb836b098e) (w 0x7d402186250c5a 0x18bc03181cf0702 0xc03785b90a86 0x1d2c39c40858c4e)) (q (w 0x1894261807f0886 0x894049808301c6 0x18bc03185bb0102 0x184410885b90a86) (w 0x156c37e862d010a 0xe04001806f0b7e 0x20c31240638c4e 0x18c03fc32b0102)))) (q (q (q (w 0x18e00180850c22 0xffc1cb83bd0899 0x24c04186b50c4a 0x18bc04082250b4a) (w 0x172c2dc807f0366 0x189c1c0801d0d92 0x1fe031847b0006 0xdac05c82f30451)) (q (w 0x8a2040c18506d2 0x6141ce836b0172 0xe5c2e38543098e 0x8601080a88107) (w 0x1884311836307ee 0x15c40b187270752 0x73c31480830aae 0x10c31283970656))) (q (q (w 0x130a041c62f0c22 0x171c2a184c70102 0x188c1b180208103 0x58c39383a90c42) (w 0xfbc04085570ae2 0x189419583970106 0xe0403f86110086 0xc0e786270c5e)) (q (w 0x134c04b400380c6 0xe8c053800a8043 0xd3413783dd09a6 0x2e001801f069e) (w 0x153415f88c50cd1 0xe0400584a506b2 0x7c312832b0c4e 0x1882005c3a90006)))))) (q (q (q (q (q (w 0x189c1c0862d027a 0x17bc07980a480c7 0x1894313862d0c52 0x18a203fc003003e) (w 0x1d72040c62d014a 0x1894313838109de 0x20e00188bb003e 0x12d40f281f1033d)) (q (w 0x134c00f808307ee 0x1ad2041c0030042 0x8c43088403009a 0x7c312832b0c4e) (w 0x7bc03f404d8006 0x134267407f8106 0x1094084404d8006 0x91c3d18643016a))) (q (q (w 0xda41b5812902d2 0xcdc12d83830f06 0x15942c585430af2 0x16e42e185810ab6) (w 0xe0438187390b7e 0x70c34d40858656 0x18a40408421077a 0x77402380848103)) (q (w 0x16743f886b4808f 0x8c426486110806 0xda415b8047043e 0x1c0c2dc85390a86) (w 0x18b403f804d0102 0x189419586270702 0xc0058023003e 0xf4431440478106)))) (q (q (q (w 0x8430884bb03f2 0x16fc1b5822d0c5a 0x1c9c2ab855b0a86 0x189419586270702) (w 0x2c0118003003e 0x8602383630c42 0xc269806f0c4d 0x10840bc4047809a)) (q (w 0x1a43dc80510bc6 0x18b4094802b016a 0xce41b583ad0c46 0x156c2b285430af2) (w 0x16fc2e085b90b86 0x8402684d3008e 0x189c1c0800b0046 0xc00f86250656))) (q (q (w 0x25441a400b839e 0xe142ed826f07e6 0xcdc12a856500d2 0x7c312832b0ab6) (w 0xc2df800b0622 0x188c1d58307075a 0xe042e185790046 0x50431640218c4e)) (q (w 0x8600580030042 0x50400f81330c49 0x189c001800b0042 0x86001800b03b2) (w 0x1882015c4d10005 0xe04398823900ca 0x189c00583a90046 0x8400184d30c5a))))) (q (q (q (q (w 0x1364628148808f 0x1fdc2e18579008d 0x210c313838109a6 0x1b0c001802b0016) (w 0x2c001802b0eb2 0x11ac3ac811c8057 0x840f880030056 0x10c4026400b8016)) (q (w 0x4a010c0370ade 0x188a009c3e504de 0x156c2b285790152 0x231438385bf0b86) (w 0xd8c1be80010046 0xc313838107e6 0x11431040018016 0x1d3c21b862d118a))) (q (q (w 0x189c1c084cb0282 0xae00080230006 0x132425180130c59 0xe04011802b09a6) (w 0x7c312832b0c4e 0x18b2009c0010006 0x50442882950042 0x9c23681950322)) (q (w 0x4009835b1052 0xc00f86270702 0x8623d80628027 0xc01080730c59) (w 0x18a000c0010026 0x4e001837d0282 0x2c31383810519 0x4c04340218046)))) (q (q (q (w 0x2c31383810002 0x2241c180ec8003 0x13c42ab8267009e 0x146c2b185890d12) (w 0x12842d282a704f2 0x914079856d09f6 0x79c0d88167077a 0x18843b985ef0bfe)) (q (w 0x134c00f86250656 0x1cac31440138c52 0xc31383810026 0x18b400580010046) (w 0x117a009c6230042 0x8630180710f46 0xae1c2825b0495 0x13f4201851100c1))) (q (q (w 0xeb4111802b016e 0x1e0c1b4836b0e62 0x15e419c877f04b6 0x170c2ad85650a86) (w 0xe0411685bf0b72 0x4c23d80210656 0x189419586270046 0x40058003003e)) (q (w 0x134c3b688c48027 0xccc3088211097a 0x189c1c084fd0b7e 0xc00f86250656) (w 0x8419987568043 0x400580030256 0x29401a869a8043 0xe0431683bd0842))))))) (q (q (q (q (q (q (w 0x7c312832b0c4e 0x162011c00b0006 0xcac2ad84fd0362 0x1834145863a8057) (w 0xef401585bf045a 0x1a6a015c32b0702 0xcac31383810aee 0xd6001801f0c4a)) (q (w 0x26409187cf09f1 0x20cc06081f3001e 0x29403a855501d6 0xd40d881b70c1a) (w 0x8c01583fd06b2 0x841958381077a 0x189400580010026 0x18a43138003003e))) (q (q (w 0x9413940018002 0xe31686290002 0x4005c35d0ce6 0x135c0da8010801f) (w 0x145c069806c8027 0x30433f800d0092 0xcf4399804b04ce 0x155c291850d0a62)) (q (w 0x16942b68215042e 0x6c41de803f020e 0x49431485ff0bb2 0xa6c31783a50022) (w 0x79400d837f0656 0x4c1ae83f7096a 0x426b837d004a 0x10c312800f001b)))) (q (q (q (w 0x2b40638560801f 0xee406d80190146 0x6c19084d70762 0x5a009c04306ba) (w 0x5d200bc6230742 0x1f420682050176 0xdac10f8437056e 0x1e5c0ae803306d2)) (q (w 0x171c2a186230742 0xdfc19586d90b72 0x9431780430c4a 0x5c316401f8002) (w 0x3c00980430c4a 0x3e00080250c5e 0x24c00480370061 0xbc3d240138c5e))) (q (q (w 0x184401c862e802f 0x4c02e80168043 0x184400e80210b96 0x4012800f0c5e) (w 0x1892005c0010016 0x40058077001a 0x1740048004801b 0x7bc006810b000b)) (q (w 0x12d400e85630022 0x2c00d84d707ee 0x94317800f0c22 0xaf4005c00106ba) (w 0x4b2006c6250656 0x10c308852703d6 0x135c1f7808c801f 0x1f5445a8417118a))))) (q (q (q (q (w 0x4012862f05de 0x46021861100ba 0x3e008800f0b7d 0x10a421383c30cf5) (w 0x1edc3508259039a 0x176c2e9824f01e6 0x16fc2c08527001e 0x18440d982110022)) (q (w 0x36006800b0086 0xef42c181c307a1 0x12ec3af86210c52 0x18941bf832b0016) (w 0x3e4628009000a 0x16fc2ad833f0c41 0x18941bf800b001e 0x1894178803d000a))) (q (q (w 0x632006c00d000a 0x16fc2c0800b0012 0xc14316842108fe 0x40028625001a) (w 0xc3c09784828013 0x3d4033867b0a42 0x10401d81270782 0x99419e81c50f7e)) (q (w 0x16842e380090412 0x17042dc85810ab6 0xdfc210847f0b7e 0xc14312862d0656) (w 0x943178125000a 0x16000800d0016 0x18bc336801f1185 0x140008361004a)))) (q (q (q (w 0x82004c00d0c5a 0x140008025003e 0xa54081400f8c5a 0x2144021819100a6) (w 0x1a14432823d0486 0xd8401288fd04a6 0x3c004862d002a 0x2c00680050006)) (q (w 0x40c43e40098002 0x2c117401188ca 0x4e25c85bf0b02 0x24009814d1185) (w 0x1431680030022 0x4012862f0016 0x105c20788c4802f 0xc3168011002e))) (q (q (w 0x26004806b0016 0x52c45d88c50025 0x63c00280f90232 0xc06880290012) (w 0x4006800f0122 0x4c090834e8027 0xd84004818f0326 0x24400180d10052)) (q (w 0x26000800d001e 0x1ac00886f30ef5 0x12ac1408183005a 0x24406880290012) (w 0x2c3168003001e 0xe000800d06c2 0xfbc1a68055069d 0x4006800306c2)))))) (q (q (q (q (w 0x17c0e282628013 0x18a431083bd04ca 0x2007c37f0656 0x16c0074011833a) (w 0x2402e86250022 0x1400680250c5e 0x4001847b0016 0x35c02b80788013)) (q (w 0x64058874c8023 0x4e03d83b30772 0x15bc310827b0b7d 0x23542074017918a) (w 0x36422a842b10ee 0x4e00880290026 0x6620788170929 0x36403d80b10775))) (q (q (w 0x9c18e80190856 0x4400b801308a6 0xdfc00781f1096a 0x94317805d0c4a) (w 0xc26b847b06c2 0x2c0068005002a 0x1c0d6400f8002 0x1e1f383e5023e)) (q (w 0x7423f81e30c21 0xc446285cb0d6e 0x7c43178437089e 0xd8400783ef096a) (w 0x24006800309ae 0x1662008c001004a 0x74c308875703a2 0x149c29981750406)))) (q (q (w 0x12e420a85bf0676 0x63c0d6806b04a2 0x1c20b8101032a 0x4404783e707ca) (w 0xfbc25a81e503e2 0xc26b8009001e 0x940068361000a 0xb0002)) (w 0x0 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H1 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z548 := (m.lowC 11 0 [10, 9, 15, 3, 27] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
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
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z613 := (m.upC 12 1 [13, 8, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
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
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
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
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1699 := (m.upC 33 0 [32, 37, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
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
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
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
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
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
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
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
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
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
  have Z3861 := (m.conC 8 (by decide))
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
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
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
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  intro h32 h44 h50 h52 h58 h59 h61 h64 h96 h111 h114 h122 h123 h125 h188
  have u32 := negOk (f:=f) (i:=32) (fun eq => h32 ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u96 := negOk (f:=f) (i:=96) (fun eq => h96 ((cell (p:=z) (x:=31) (s:=1) (by decide) (by decide)).mp eq))
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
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
  have u57 := Z2912
  have u121 := Z2913
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u60 := (R (R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64) u188 188)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u124 := (R (R (R Z4099 u32 32) u60 60) u96 96)
  have u126 := (R u124 (R u122 (R u121 Z2973 121) 122) 124)
  have u106 := (R u124 (R u122 (R u121 Z2975 121) 122) 124)
  have u90 := (R u124 (R u122 (R u121 Z2976 121) 122) 124)
  have u26 := (R (R (R Z4050 u32 32) u90 90) u96 96)
  have u42 := (R (R (R Z4091 u32 32) u96 96) u106 106)
  have u62 := (R (R (R Z4100 u32 32) u96 96) u126 126)
  have good : Claims4 f s1643516 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1468,Z2712,Z4065⟩,⟨Z596,Z1774,(R (R Z2881 u52 52) u64 64),Z596⟩,⟨Z898,(R u71 Z2000 71),Z3384,Z898⟩,⟨(R u7 Z1127 7),(R u62 (R u42 Z2341 42) 62),Z3778,(R u7 Z1127 7)⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1547,(R u62 (R u50 Z2764 50) 62),(R (R Z4090 u32 32) u96 96)⟩,⟨(R u6 Z653 6),(R (R Z1823 u44 44) u52 52),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R u6 Z653 6)⟩,⟨(R Z947 u67 67),Z2054,Z3546,(R Z947 u67 67)⟩,⟨(R (R Z1184 u8 8) u32 32),Z2394,Z3829,(R (R Z1184 u8 8) u32 32)⟩⟩,⟨⟨(R u42 (R u26 Z440 26) 42),(R Z1584 u96 96),Z2813,Z4124⟩,⟨(R u7 Z706 7),Z1889,Z3231,(R u7 Z706 7)⟩,⟨Z1032,Z2170,Z3613,Z1032⟩,⟨(R u57 Z1235 57),(R u57 (R u50 Z2496 50) 57),Z3877,(R u57 Z1235 57)⟩⟩,⟨⟨Z519,(R u42 Z1704 42),Z2843,Z4158⟩,⟨(R u1 Z804 1),(R u70 Z1946 70),Z3320,(R u1 Z804 1)⟩,⟨(R u6 Z1077 6),(R u124 Z2268 124),Z3716,(R u6 Z1077 6)⟩,⟨(R Z1373 u123 123),(R Z2620 u59 59),Z4024,(R Z1373 u123 123)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z1479 u89 89) u125 125),Z2736,Z4071⟩,⟨Z607,Z1780,Z2894,Z607⟩,⟨Z911,Z2016,Z3390,Z911⟩,⟨(R u71 Z1142 71),(R u62 (R u42 Z2348 42) 62),Z3786,(R u71 Z1142 71)⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1555 u32 32),(R u62 (R u50 Z2771 50) 62),(R (R Z4096 u32 32) u96 96)⟩,⟨(R u70 Z668 70),Z1837,(R u124 (R u122 Z3092 122) 124),(R u70 Z668 70)⟩,⟨(R Z973 u52 52),(R u57 (R u42 Z2067 42) 57),Z3568,(R Z973 u52 52)⟩,⟨(R (R Z1210 u72 72) u96 96),Z2450,Z3837,(R (R Z1210 u72 72) u96 96)⟩⟩,⟨⟨Z477,(R u1 Z1653 1),Z2823,Z4131⟩,⟨(R u71 Z723 71),(R Z1901 u69 69),Z3246,(R u71 Z723 71)⟩,⟨Z1041,(R (R Z2195 u44 44) u59 59),Z3654,Z1041⟩,⟨(R (R u26 Z1292 26) u58 58),(R u57 Z2506 57),Z3881,(R (R u26 Z1292 26) u58 58)⟩⟩,⟨⟨Z528,(R (R Z1742 u66 66) u114 114),Z2847,Z528⟩,⟨(R (R Z840 u89 89) u113 113),(R u70 Z1951 70),Z3331,(R (R Z840 u89 89) u113 113)⟩,⟨(R u70 Z1093 70),(R Z2297 u61 61),Z3722,(R u70 Z1093 70)⟩,⟨(R u26 Z1378 26),(R (R Z2644 u113 113) u123 123),Z4031,(R u26 Z1378 26)⟩⟩⟩,⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),(R u62 (R u26 Z1488 26) 62),(R Z2750 u125 125),(R (R Z4077 u32 32) u96 96)⟩,⟨Z619,Z1789,Z2907,Z619⟩,⟨Z929,Z2028,Z3445,Z929⟩,⟨(R u71 Z1150 71),(R (R Z2381 u106 106) u126 126),Z3801,(R u71 Z1150 71)⟩⟩,⟨⟨(R u65 Z405 65),Z1573,(R (R Z2801 u114 114) u126 126),Z4103⟩,⟨(R u70 Z677 70),Z1849,(R u124 Z3096 124),(R u70 Z677 70)⟩,⟨Z994,(R u57 Z2076 57),Z3574,Z994⟩,⟨(R u57 (R u26 Z1220 26) 57),(R Z2482 u111 111),Z3854,(R u57 (R u26 Z1220 26) 57)⟩⟩,⟨⟨(R Z495 u3 3),(R u65 Z1679 65),Z2834,Z4139⟩,⟨(R (R Z760 u8 8) u32 32),(R u6 Z1918 6),(R (R (R Z3263 u111 111) u123 123) u125 125),(R (R Z760 u8 8) u32 32)⟩,⟨(R Z1051 u69 69),(R (R Z2220 u105 105) u123 123),Z3666,(R Z1051 u69 69)⟩,⟨(R Z1344 u59 59),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3885,(R Z1344 u59 59)⟩⟩,⟨⟨Z570,Z1749,Z2854,Z570⟩,⟨(R u50 Z858 50),(R u7 Z1971 7),Z3339,(R u50 Z858 50)⟩,⟨(R u70 Z1100 70),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3758,(R u70 Z1100 70)⟩,⟨(R u124 Z1411 124),Z2680,Z4036,(R u124 Z1411 124)⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),(R (R (R Z1529 u90 90) u96 96) u126 126),(R u50 Z2754 50),Z4084⟩,⟨Z633,(R Z1798 u67 67),Z2911,Z633⟩,⟨Z937,Z2042,Z3472,Z937⟩,⟨(R u71 Z1156 71),Z2388,Z3824,(R u71 Z1156 71)⟩⟩,⟨⟨(R u26 Z427 26),Z1579,Z2807,Z4108⟩,⟨(R u7 Z700 7),(R Z1875 u5 5),(R (R u62 (R (R Z3180 u58 58) u61 61) 62) u64 64),(R u7 Z700 7)⟩,⟨Z1002,(R (R (R u42 Z2140 42) u44 44) u58 58),Z3589,Z1002⟩,⟨(R u57 Z1229 57),(R Z2486 u111 111),Z3873,(R u57 Z1229 57)⟩⟩,⟨⟨Z507,(R u50 Z1696 50),Z2838,Z4146⟩,⟨Z778,(R u70 Z1938 70),(R (R Z3314 u96 96) u126 126),Z778⟩,⟨(R u6 Z1063 6),(R u124 Z2257 124),Z3708,(R u6 Z1063 6)⟩,⟨Z1365,(R (R Z2615 u52 52) u59 59),(R (R Z4019 u32 32) u96 96),Z1365⟩⟩,⟨⟨Z578,Z1763,Z2858,Z578⟩,⟨(R (R Z892 u66 66) u90 90),(R u71 Z1988 71),Z3373,(R (R Z892 u66 66) u90 90)⟩,⟨(R u7 Z1116 7),(R u42 Z2330 42),Z3762,(R u7 Z1116 7)⟩,⟨Z1434,(R u124 Z2691 124),Z4044,Z1434⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z1476 u89 89) u125 125),(R Z2721 u61 61),Z4067⟩,⟨Z599,Z1775,(R (R Z2885 u52 52) u64 64),Z599⟩,⟨Z902,(R u71 Z2003 71),Z3385,Z902⟩,⟨(R u7 Z1129 7),(R u42 Z2342 42),Z3780,(R u7 Z1129 7)⟩⟩,⟨⟨(R u71 Z311 71),Z1549,(R u50 Z2765 50),(R (R Z4092 u32 32) u96 96)⟩,⟨(R u70 Z661 70),(R (R Z1825 u44 44) u52 52),(R u124 (R u122 Z3089 122) 124),(R u70 Z661 70)⟩,⟨(R Z950 u67 67),(R Z2059 u72 72),Z3563,(R Z950 u67 67)⟩,⟨(R (R Z1187 u8 8) u32 32),Z2401,Z3830,(R (R Z1187 u8 8) u32 32)⟩⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),(R Z1585 u96 96),Z2814,Z4126⟩,⟨(R u71 Z714 71),Z1892,(R (R (R Z3232 u59 59) u61 61) u64 64),(R u71 Z714 71)⟩,⟨Z1035,(R (R Z2191 u44 44) u59 59),Z3620,Z1035⟩,⟨(R u26 Z1274 26),(R u57 (R u50 Z2497 50) 57),Z3878,(R u26 Z1274 26)⟩⟩,⟨⟨(R Z521 u67 67),(R u50 Z1705 50),Z2844,Z4161⟩,⟨(R u65 Z821 65),(R u70 Z1947 70),Z3321,(R u65 Z821 65)⟩,⟨(R u70 Z1086 70),(R u124 Z2269 124),Z3718,(R u70 Z1086 70)⟩,⟨(R (R Z1374 u89 89) u123 123),Z2639,Z4026,(R (R Z1374 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨Z161,(R (R Z1480 u89 89) u125 125),Z2742,Z4072⟩,⟨Z610,Z1783,Z2902,Z610⟩,⟨Z925,Z2019,Z3427,Z925⟩,⟨(R u71 Z1144 71),Z2357,Z3787,(R u71 Z1144 71)⟩⟩,⟨⟨(R u1 Z373 1),(R Z1558 u32 32),Z2782,(R (R Z4097 u32 32) u96 96)⟩,⟨(R u70 Z670 70),Z1839,(R u124 (R u122 Z3093 122) 124),(R u70 Z670 70)⟩,⟨Z978,(R u57 (R u42 Z2070 42) 57),Z3569,Z978⟩,⟨(R (R Z1213 u72 72) u96 96),(R (R Z2456 u44 44) u64 64),Z3839,(R (R Z1213 u72 72) u96 96)⟩⟩,⟨⟨Z480,(R u1 Z1659 1),Z2824,Z4132⟩,⟨(R u71 Z726 71),(R Z1904 u69 69),(R (R (R Z3258 u111 111) u123 123) u125 125),(R u71 Z726 71)⟩,⟨Z1043,(R Z2196 u59 59),Z3656,Z1043⟩,⟨(R (R u26 Z1293 26) u58 58),(R u50 Z2547 50),Z3882,(R (R u26 Z1293 26) u58 58)⟩⟩,⟨⟨Z529,(R (R (R Z1744 u66 66) u106 106) u114 114),Z2849,Z529⟩,⟨Z845,(R u7 Z1962 7),Z3333,Z845⟩,⟨(R u70 Z1095 70),(R Z2299 u61 61),Z3733,(R u70 Z1095 70)⟩,⟨(R u26 Z1389 26),(R Z2645 u123 123),Z4033,(R u26 Z1389 26)⟩⟩⟩,⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),(R u62 Z1490 62),(R (R Z2751 u113 113) u125 125),Z4078⟩,⟨Z622,(R Z1794 u67 67),Z2908,Z622⟩,⟨Z931,(R Z2033 u8 8),Z3446,Z931⟩,⟨(R u71 Z1152 71),Z2383,Z3803,(R u71 Z1152 71)⟩⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z1575,(R (R Z2804 u114 114) u126 126),Z4104⟩,⟨(R u70 Z679 70),Z1850,(R u124 Z3097 124),(R u70 Z679 70)⟩,⟨Z999,(R u57 Z2078 57),Z3575,Z999⟩,⟨(R u57 (R u26 Z1223 26) 57),(R Z2483 u111 111),Z3861,(R u57 (R u26 Z1223 26) 57)⟩⟩,⟨⟨Z501,(R (R Z1687 u105 105) u113 113),Z2835,Z4141⟩,⟨(R (R Z763 u8 8) u32 32),(R u6 Z1920 6),(R u124 Z3295 124),(R (R Z763 u8 8) u32 32)⟩,⟨(R Z1053 u69 69),(R (R (R Z2222 u105 105) u111 111) u123 123),Z3689,(R Z1053 u69 69)⟩,⟨(R Z1345 u59 59),(R (R u50 Z2566 50) u58 58),Z4015,(R Z1345 u59 59)⟩⟩,⟨⟨Z575,Z1752,Z2855,Z575⟩,⟨(R u50 (R u26 Z860 26) 50),(R u7 Z1974 7),Z3341,(R u50 (R u26 Z860 26) 50)⟩,⟨(R u70 Z1102 70),(R (R Z2326 u111 111) u125 125),Z3759,(R u70 Z1102 70)⟩,⟨(R u124 Z1421 124),(R u124 Z2681 124),Z4038,(R u124 Z1421 124)⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R (R Z1530 u90 90) u96 96) u126 126),(R u62 Z2755 62),Z4085⟩,⟨(R u6 Z638 6),Z1799,(R u57 Z2926 57),(R u6 Z638 6)⟩,⟨Z939,Z2043,Z3509,Z939⟩,⟨Z1158,Z2389,Z3826,Z1158⟩⟩,⟨⟨(R u42 (R u26 Z431 26) 42),(R Z1581 u96 96),Z2808,Z4109⟩,⟨(R u7 Z701 7),Z1880,(R (R u62 (R (R Z3181 u58 58) u61 61) 62) u64 64),(R u7 Z701 7)⟩,⟨Z1003,(R (R (R u42 Z2141 42) u44 44) u58 58),Z3593,Z1003⟩,⟨(R u57 Z1231 57),Z2487,Z3874,(R u57 Z1231 57)⟩⟩,⟨⟨Z510,(R u42 Z1698 42),Z2839,Z4153⟩,⟨(R (R Z786 u72 72) u96 96),(R u70 Z1940 70),Z3317,(R (R Z786 u72 72) u96 96)⟩,⟨(R u6 Z1071 6),(R u124 Z2259 124),Z3710,(R u6 Z1071 6)⟩,⟨(R (R Z1370 u89 89) u123 123),(R (R Z2616 u52 52) u59 59),Z4020,(R (R Z1370 u89 89) u123 123)⟩⟩,⟨⟨Z579,(R Z1768 u3 3),Z2859,Z579⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R u71 Z1991 71),Z3375,(R (R (R Z895 u66 66) u90 90) u114 114)⟩,⟨(R u7 Z1118 7),(R u62 Z2332 62),Z3763,(R u7 Z1118 7)⟩,⟨(R Z1450 u61 61),Z2692,Z4047,(R Z1450 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R (R Z1477 u89 89) u125 125),(R Z2722 u61 61),Z4068⟩,⟨(R Z601 u5 5),Z1777,Z2890,(R Z601 u5 5)⟩,⟨Z905,(R Z2005 u111 111),Z3386,Z905⟩,⟨(R u7 Z1130 7),(R u62 Z2343 62),Z3782,(R u7 Z1130 7)⟩⟩,⟨⟨(R u71 Z312 71),Z1550,(R u50 Z2766 50),(R (R Z4093 u32 32) u96 96)⟩,⟨(R u70 Z664 70),Z1828,(R u124 (R u122 Z3090 122) 124),(R u70 Z664 70)⟩,⟨Z951,(R Z2060 u72 72),Z3564,Z951⟩,⟨Z1196,Z2435,Z3833,Z1196⟩⟩,⟨⟨(R (R (R Z473 u66 66) u90 90) u106 106),(R u1 Z1644 1),Z2815,Z4127⟩,⟨(R u71 Z717 71),Z1895,(R (R (R Z3233 u59 59) u61 61) u64 64),(R u71 Z717 71)⟩,⟨Z1037,(R (R Z2193 u44 44) u59 59),Z3651,Z1037⟩,⟨(R u26 Z1277 26),(R u57 Z2499 57),Z3879,(R u26 Z1277 26)⟩⟩,⟨⟨(R Z522 u67 67),(R u50 (R u42 Z1707 42) 50),Z2845,Z4164⟩,⟨(R u65 Z824 65),(R u70 Z1949 70),Z3327,(R u65 Z824 65)⟩,⟨(R u70 Z1089 70),Z2276,Z3719,(R u70 Z1089 70)⟩,⟨Z1375,(R (R Z2641 u113 113) u123 123),Z4027,Z1375⟩⟩⟩,⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z1481,(R (R Z2747 u113 113) u125 125),Z4073⟩,⟨Z613,Z1784,Z2905,Z613⟩,⟨Z926,Z2022,Z3432,Z926⟩,⟨(R u71 Z1146 71),Z2359,Z3789,(R u71 Z1146 71)⟩⟩,⟨⟨(R u65 Z396 65),Z1571,Z2783,(R (R Z4098 u32 32) u96 96)⟩,⟨(R u70 Z674 70),Z1846,(R u124 (R u122 Z3094 122) 124),(R u70 Z674 70)⟩,⟨Z982,(R u57 (R u42 Z2072 42) 57),Z3570,Z982⟩,⟨(R (R Z1214 u72 72) u96 96),(R (R Z2458 u44 44) u64 64),Z3840,(R (R Z1214 u72 72) u96 96)⟩⟩,⟨⟨Z484,(R u65 Z1670 65),Z2829,Z4134⟩,⟨(R u71 Z729 71),(R u6 Z1909 6),(R (R Z3259 u123 123) u125 125),(R u71 Z729 71)⟩,⟨Z1045,(R (R (R Z2217 u105 105) u111 111) u123 123),Z3658,Z1045⟩,⟨(R (R u26 Z1294 26) u58 58),(R (R (R u50 Z2562 50) u52 52) u58 58),Z3883,(R (R u26 Z1294 26) u58 58)⟩⟩,⟨⟨Z548,(R (R (R Z1745 u66 66) u106 106) u114 114),Z2850,Z548⟩,⟨(R u50 Z849 50),(R u7 Z1967 7),Z3335,(R u50 Z849 50)⟩,⟨(R u70 Z1097 70),Z2311,Z3735,(R u70 Z1097 70)⟩,⟨(R (R Z1400 u32 32) u60 60),(R (R Z2646 u113 113) u123 123),Z4034,(R (R Z1400 u32 32) u60 60)⟩⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),(R u62 (R u26 Z1499 26) 62),(R (R Z2752 u113 113) u125 125),Z4080⟩,⟨Z625,(R Z1795 u67 67),Z2909,Z625⟩,⟨Z933,(R Z2034 u8 8),Z3469,Z933⟩,⟨(R u71 Z1153 71),Z2384,Z3806,(R u71 Z1153 71)⟩⟩,⟨⟨Z421,Z1576,(R (R Z2805 u114 114) u126 126),Z4105⟩,⟨(R u7 Z688 7),Z1851,(R u124 (R Z3103 u123 123) 124),(R u7 Z688 7)⟩,⟨Z1000,(R u42 Z2126 42),Z3578,Z1000⟩,⟨(R u57 (R u26 Z1225 26) 57),(R Z2484 u111 111),Z3866,(R u57 (R u26 Z1225 26) 57)⟩⟩,⟨⟨Z504,Z1693,Z2836,Z4142⟩,⟨Z766,(R u6 Z1923 6),(R u124 Z3296 124),Z766⟩,⟨(R Z1054 u69 69),Z2254,Z3696,(R Z1054 u69 69)⟩,⟨(R Z1346 u59 59),(R (R (R u50 Z2567 50) u52 52) u58 58),Z4017,(R Z1346 u59 59)⟩⟩,⟨⟨Z576,Z1754,Z2856,Z576⟩,⟨(R u50 (R u26 Z863 26) 50),(R u7 Z1976 7),Z3353,(R u50 (R u26 Z863 26) 50)⟩,⟨(R u70 Z1103 70),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3760,(R u70 Z1103 70)⟩,⟨Z1428,(R u124 Z2682 124),Z4040,Z1428⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R (R Z1533 u90 90) u96 96) u126 126),(R u62 (R u50 Z2758 50) 62),Z4086⟩,⟨(R u6 Z647 6),Z1800,(R u57 Z2927 57),(R u6 Z647 6)⟩,⟨Z942,Z2045,Z3522,Z942⟩,⟨Z1163,Z2390,Z3827,Z1163⟩⟩,⟨⟨(R u42 Z434 42),(R Z1582 u96 96),Z2811,Z4112⟩,⟨(R u7 Z703 7),Z1883,(R u62 (R (R Z3183 u58 58) u61 61) 62),(R u7 Z703 7)⟩,⟨Z1004,(R (R u42 Z2142 42) u58 58),Z3596,Z1004⟩,⟨(R u57 Z1232 57),(R u57 (R u50 Z2490 50) 57),Z3875,(R u57 Z1232 57)⟩⟩,⟨⟨Z513,(R u50 Z1699 50),Z2840,Z4154⟩,⟨(R (R Z789 u72 72) u96 96),(R u70 Z1941 70),Z3318,(R (R Z789 u72 72) u96 96)⟩,⟨(R u6 Z1073 6),(R u124 Z2266 124),Z3712,(R u6 Z1073 6)⟩,⟨(R (R Z1371 u89 89) u123 123),(R (R Z2618 u52 52) u59 59),Z4022,(R (R Z1371 u89 89) u123 123)⟩⟩,⟨⟨Z580,(R Z1769 u3 3),Z2862,Z580⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R u71 Z1994 71),Z3380,(R (R (R Z896 u66 66) u90 90) u114 114)⟩,⟨(R u7 Z1120 7),Z2333,Z3775,(R u7 Z1120 7)⟩,⟨(R Z1451 u61 61),(R u124 Z2693 124),Z4063,(R Z1451 u61 61)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R Z1478 u125 125),Z2729,Z4069⟩,⟨(R Z602 u5 5),Z1778,Z2891,(R Z602 u5 5)⟩,⟨Z907,Z2011,Z3388,Z907⟩,⟨(R u71 Z1139 71),(R u62 (R u42 Z2346 42) 62),Z3784,(R u71 Z1139 71)⟩⟩,⟨⟨(R u71 Z313 71),Z1553,(R u62 (R u50 Z2770 50) 62),(R (R Z4094 u32 32) u96 96)⟩,⟨(R u70 Z667 70),Z1833,(R u124 (R u122 Z3091 122) 124),(R u70 Z667 70)⟩,⟨Z952,(R Z2061 u72 72),Z3566,Z952⟩,⟨Z1202,Z2437,Z3835,Z1202⟩⟩,⟨⟨Z474,(R u1 Z1647 1),Z2817,Z4128⟩,⟨(R u71 Z720 71),(R Z1900 u69 69),(R (R (R Z3234 u59 59) u61 61) u64 64),(R u71 Z720 71)⟩,⟨Z1039,(R (R Z2194 u44 44) u59 59),Z3653,Z1039⟩,⟨(R (R u26 Z1291 26) u58 58),(R u57 Z2502 57),Z3880,(R (R u26 Z1291 26) u58 58)⟩⟩,⟨⟨(R Z526 u67 67),(R u50 (R u42 Z1710 42) 50),Z2846,(R Z526 u67 67)⟩,⟨(R u65 Z830 65),(R u70 Z1950 70),Z3328,(R u65 Z830 65)⟩,⟨(R u70 Z1091 70),Z2278,Z3721,(R u70 Z1091 70)⟩,⟨(R u26 Z1377 26),(R (R Z2642 u113 113) u123 123),Z4028,(R u26 Z1377 26)⟩⟩⟩,⟨⟨⟨Z187,(R u26 Z1487 26),(R (R Z2748 u113 113) u125 125),Z4076⟩,⟨Z616,Z1786,Z2906,Z616⟩,⟨Z928,Z2023,Z3437,Z928⟩,⟨(R u71 Z1148 71),(R (R Z2380 u106 106) u126 126),Z3791,(R u71 Z1148 71)⟩⟩,⟨⟨(R u65 Z399 65),Z1572,(R (R Z2800 u114 114) u126 126),(R (R Z4101 u32 32) u96 96)⟩,⟨(R u70 Z676 70),Z1848,(R u124 Z3095 124),(R u70 Z676 70)⟩,⟨Z988,(R u57 (R u42 Z2074 42) 57),Z3572,Z988⟩,⟨(R (R Z1215 u72 72) u96 96),Z2477,Z3841,(R (R Z1215 u72 72) u96 96)⟩⟩,⟨⟨Z493,(R u65 Z1673 65),Z2833,Z4136⟩,⟨(R Z735 u111 111),(R u6 Z1912 6),(R (R (R Z3260 u111 111) u123 123) u125 125),(R Z735 u111 111)⟩,⟨Z1048,(R (R (R Z2219 u105 105) u111 111) u123 123),Z3663,Z1048⟩,⟨Z1322,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3884,Z1322⟩⟩,⟨⟨(R Z553 u44 44),Z1746,Z2853,(R Z553 u44 44)⟩,⟨(R u50 (R u26 Z854 26) 50),(R u7 Z1968 7),Z3337,(R u50 (R u26 Z854 26) 50)⟩,⟨(R u70 Z1099 70),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3756,(R u70 Z1099 70)⟩,⟨(R u124 Z1410 124),(R u124 Z2678 124),(R (R Z4035 u32 32) u96 96),(R u124 Z1410 124)⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R u62 (R u26 Z1500 26) 62),Z2753,Z4082⟩,⟨(R Z627 u69 69),(R Z1797 u67 67),Z2910,(R Z627 u69 69)⟩,⟨Z935,(R Z2035 u8 8),Z3470,Z935⟩,⟨(R u71 Z1155 71),Z2385,Z3823,(R u71 Z1155 71)⟩⟩,⟨⟨(R u42 Z425 42),Z1578,Z2806,Z4107⟩,⟨(R u7 Z691 7),Z1852,(R (R u62 (R (R Z3179 u58 58) u61 61) 62) u64 64),(R u7 Z691 7)⟩,⟨Z1001,(R (R (R u42 Z2138 42) u44 44) u58 58),Z3581,Z1001⟩,⟨(R u57 (R u26 Z1226 26) 57),(R Z2485 u111 111),Z3868,(R u57 (R u26 Z1226 26) 57)⟩⟩,⟨⟨Z506,(R u42 Z1695 42),Z2837,Z4143⟩,⟨Z772,(R u70 Z1935 70),(R u124 Z3307 124),Z772⟩,⟨(R Z1056 u69 69),(R u124 Z2255 124),Z3707,(R Z1056 u69 69)⟩,⟨(R Z1348 u59 59),Z2594,Z4018,(R Z1348 u59 59)⟩⟩,⟨⟨Z577,Z1760,Z2857,Z577⟩,⟨Z872,(R u7 Z1978 7),Z3372,Z872⟩,⟨Z1105,Z2329,Z3761,Z1105⟩,⟨Z1433,(R u124 Z2690 124),Z4043,Z1433⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1534,(R u62 Z2762 62),Z4089⟩,⟨(R u6 Z650 6),(R (R Z1820 u44 44) u52 52),(R u57 Z2928 57),(R u6 Z650 6)⟩,⟨(R Z945 u67 67),Z2051,Z3545,(R Z945 u67 67)⟩,⟨Z1176,Z2392,Z3828,Z1176⟩⟩,⟨⟨(R u42 (R u26 Z437 26) 42),(R Z1583 u96 96),Z2812,Z4123⟩,⟨(R u7 Z704 7),Z1886,Z3211,(R u7 Z704 7)⟩,⟨(R Z1027 u5 5),(R (R (R u42 Z2143 42) u44 44) u58 58),Z3610,(R Z1027 u5 5)⟩,⟨(R u57 Z1234 57),(R u57 (R u50 Z2493 50) 57),Z3876,(R u57 Z1234 57)⟩⟩,⟨⟨Z516,(R u50 (R u42 Z1701 42) 50),Z2841,Z4157⟩,⟨(R u1 Z798 1),(R u70 Z1944 70),Z3319,(R u1 Z798 1)⟩,⟨(R u6 Z1074 6),Z2267,Z3713,(R u6 Z1074 6)⟩,⟨(R (R Z1372 u89 89) u123 123),(R (R Z2619 u52 52) u59 59),Z4023,(R (R Z1372 u89 89) u123 123)⟩⟩,⟨⟨Z590,Z1773,(R (R Z2880 u52 52) u64 64),Z590⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),(R u71 Z1997 71),Z3382,(R (R (R Z897 u66 66) u90 90) u114 114)⟩,⟨(R u7 Z1126 7),(R u62 (R u42 Z2335 42) 62),Z3776,(R u7 Z1126 7)⟩,⟨Z1457,Z2700,(R (R Z4064 u32 32) u96 96),Z1457⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
