import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1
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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3449251) (lf 286739) (lf 286739)) (lf 106114751783081) (lf 7449747535) (lf 69826438324327)) (node (node (lf 12282175639) (lf 119858981978166) (lf 12282175639) (lf 12282175639)) (lf 35737953443865) (lf 16711852233) (lf 141303956185273)) (node (node (lf 53328528793625) (lf 1884262) (lf 53328528793625) (lf 53328528793625)) (lf 139100906021045) (lf 123710025195727) (lf 3514795)) (node (lf 89464347826477860678582280) (lf 116561924366530) (lf 66527500754985) (lf 3522881))) (node (node (node (lf 1679533) (lf 3539327) (lf 1679533) (lf 1679533)) (lf 3691405331) (lf 1712209) (lf 140203907735727)) (node (node (lf 10404224882845128286226) (lf 131953878499386) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 136902151184565) (lf 121510733373595) (lf 139104060407996)) (node (node (lf 6644097059) (lf 138555109113976) (lf 6644097059) (lf 6644097059)) (lf 35738356244511) (lf 1843297) (lf 3178773)) (node (lf 102816082649251) (lf 44535120453701) (lf 1080992019110232232) (lf 3342667))) (node (node (node (lf 12013707411) (lf 139648178307096) (lf 12013707411) (lf 12013707411)) (lf 103915996881045) (lf 1080987069898653896) (lf 13577312605488510992464)) (node (node (lf 2214830101) (lf 119860189937736) (lf 2214830101) (lf 2214830101)) (lf 103916399648939) (lf 53332555767837) (lf 141304359002353)) (node (lf 99517145063587) (lf 11806208975238511067168) (lf 6913024035) (lf 3309861)) (node (lf 15906218155) (lf 120410416455883) (lf 1071986469458690218) (lf 3375457))) (node (node (node (lf 99516339626131) (lf 102266661453876) (lf 99516339626131) (lf 99516339626131)) (lf 35737953558581) (lf 1827015) (lf 8892402629997261095088)) (node (node (lf 2214846487) (lf 138552693194836) (lf 2214846487) (lf 2214846487)) (lf 68723570860085) (lf 139103053717709) (lf 141303956250817)) (node (lf 127005338443943) (lf 13356277955) (lf 13208364209366475784230) (lf 3359031)) (node (lf 11879702695) (lf 6241755205) (lf 139104127639725) (lf 3342701)))) (node (node (node (node (lf 1597587) (lf 3391869) (lf 1597587) (lf 1597587)) (lf 132503030833321) (lf 7449862223) (lf 69826438291535)) (node (node (lf 819742003801809042) (lf 128655075131446) (lf 819742003801809042) (lf 819742003801809042)) (lf 106115288719541) (lf 16711753881) (lf 2072701)) (node (node (lf 53330676293661) (lf 2064508) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138589) (lf 17114603743) (lf 3178765)) (node (lf 8560118009301034123428) (lf 56630151028807) (lf 62129453998121) (lf 3227973))) (node (node (node (lf 1433759) (lf 102264782405656) (lf 1433759) (lf 1433759)) (lf 12148170899) (lf 62128917192781) (lf 140203773485263)) (node (node (lf 102815008776339) (lf 109964048269376) (lf 102815008776339) (lf 102815008776339)) (lf 106115288604825) (lf 999920078253801626) (lf 210015244632126)) (node (lf 12013838499) (lf 69823350956079) (lf 12986944728738600452128) (lf 3227927)) (node (lf 837765199746654370) (lf 12101532530700077023240) (lf 59930565173291) (lf 3391829))) (node (node (node (lf 801725406134829203) (lf 109962437656616) (lf 801725406134829203) (lf 801725406134829203)) (lf 846776247694688404) (lf 6107586627) (lf 13577312604388730732592)) (node (node (lf 6241361941) (lf 128656283091016) (lf 6241361941) (lf 6241361941)) (lf 103366643826858) (lf 68725718556701) (lf 141304358969569)) (node (lf 98967322140834) (lf 141300197728433) (lf 15504007363) (lf 3162411)) (node (lf 12684992677) (lf 120410416439491) (lf 1941613) (lf 3490145))) (node (node (node (lf 810733705035423890) (lf 119858847760436) (lf 810733705035423890) (lf 810733705035423890)) (lf 35737953558569) (lf 14899789974) (lf 811059)) (node (node (lf 4228112411) (lf 126458467762266) (lf 4228112411) (lf 4228112411)) (lf 35738221977629) (lf 9298167940976811344028) (lf 9482761497348356702400)) (node (lf 127005875298467) (lf 15235342531) (lf 127008828350631) (lf 3506487)) (node (lf 16040452263) (lf 13758980293) (lf 1135039063399415980) (lf 3375473)))) (node (node (node (node (lf 145140367032329) (lf 3506557) (lf 145140367032329) (lf 145140367032329)) (lf 1080961229026328744) (lf 16040730831) (lf 132507192090855)) (node (node (lf 10330428896601853558792) (lf 139650191573046) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 106115288719529) (lf 51133398278171) (lf 1711436585126035516)) (node (node (lf 106113677910173) (lf 136354877866086) (lf 106113677910173) (lf 106113677910173)) (lf 139100905971885) (lf 14967070927) (lf 3293453)) (node (lf 8560118009301034107016) (lf 127007083520195) (lf 132506789404841) (lf 3227975))) (node (node (node (lf 1543675923) (lf 119856968712216) (lf 1543675923) (lf 1543675923)) (lf 12550824099) (lf 132505178595529) (lf 9372026984762366017742)) (node (node (lf 837756402579759250) (lf 1572928) (lf 837756402579759250) (lf 837756402579759250)) (lf 7084382990303170461848) (lf 53332555817045) (lf 1720444884026638398)) (node (lf 15235080355) (lf 69823216705567) (lf 17248821471) (lf 3490073)) (node (lf 7315234859) (lf 15638012101) (lf 13355938164705535475754) (lf 3539285))) (node (node (node (lf 46732801122323) (lf 1376296) (lf 46732801122323) (lf 46732801122323)) (lf 11437260579666835947542) (lf 1531274456545771588) (lf 141303419363505)) (node (node (lf 14832345243) (lf 139651399532616) (lf 14832345243) (lf 14832345243)) (lf 102816283967642) (lf 123709890977949) (lf 141304358772929)) (node (lf 56627600613411) (lf 1153027620096835744) (lf 1053968771877191842) (lf 3309867)) (node (lf 1433647) (lf 1053955576194228418) (lf 68726792478765) (lf 3408231))) (node (node (node (lf 30238247673875) (lf 128654940913716) (lf 30238247673875) (lf 30238247673875)) (lf 66524279136297) (lf 1745049) (lf 1851570)) (node (node (lf 10805829787) (lf 139652607492186) (lf 10805829787) (lf 10805829787)) (lf 68723570810909) (lf 69825498701915) (lf 3219847)) (node (lf 1035927981128999074) (lf 46734412128323) (lf 1044962122311188646) (lf 3440955)) (node (lf 62125695688745) (lf 15906513101) (lf 1957999) (lf 3482023)))) (node (node (node (node (lf 630813) (lf 3408255) (lf 630813) (lf 630813)) (lf 3959857203) (lf 14966972615) (lf 140203907735783)) (node (node (lf 1269787) (lf 123157785346106) (lf 1269787) (lf 1269787)) (lf 136901614297257) (lf 12765561280206010400794) (lf 140754468831452)) (node (node (lf 123708011454617) (lf 138554169589866) (lf 123708011454617) (lf 123708011454617)) (lf 9298010295745849426076) (lf 140202699612319) (lf 3244303)) (node (lf 10994736874783114616866) (lf 15503777987) (lf 136905372803273) (lf 3457353))) (node (node (node (lf 1812127763) (lf 128653061865496) (lf 1812127763) (lf 1812127763)) (lf 11363464596172608782372) (lf 132506252353737) (lf 9372026984762097385646)) (node (node (lf 2214830107) (lf 136352327729216) (lf 2214830107) (lf 2214830107)) (lf 34638576115739) (lf 51133398294557) (lf 17181958366)) (node (lf 1351717) (lf 35738356260897) (lf 9445746397716005126304) (lf 3277083)) (node (lf 7315365933) (lf 58829979639883) (lf 130307900334251) (lf 3490139))) (node (node (node (lf 46732801187861) (lf 136350717116456) (lf 46732801187861) (lf 46732801187861)) (lf 828762948696850582) (lf 1531274456545656852) (lf 141303419347121)) (node (node (lf 12684861589) (lf 126458065109076) (lf 12684861589) (lf 12684861589)) (lf 35738222026781) (lf 139103053766861) (lf 141304224686305)) (node (lf 56628540203047) (lf 4765294659) (lf 13208364209916567371846) (lf 3424565)) (node (lf 7449468971) (lf 5436448843) (lf 139104396091627) (lf 3391851))) (node (node (node (lf 100615582834835) (lf 102266795671606) (lf 100615582834835) (lf 100615582834835)) (lf 66524816023605) (lf 2040009) (lf 991288)) (node (node (lf 14966579355) (lf 131956428636256) (lf 14966579355) (lf 14966579355)) (lf 106115557187741) (lf 69825364451407) (lf 3350935)) (node (lf 57727112241189) (lf 117111478853827) (lf 66528037642343) (lf 3350935)) (node (lf 62126769446957) (lf 8707854109071898132676) (lf 62129856929839) (lf 3424627))))) (node (node (node (node (node (lf 548883) (lf 3187075) (lf 548883) (lf 548883)) (lf 132503030849705) (lf 5302214727) (lf 61030076833839)) (node (node (lf 10671546515) (lf 123157516910646) (lf 10671546515) (lf 10671546515)) (lf 66524816023593) (lf 16711852185) (lf 17249018041)) (node (node (lf 53330676293663) (lf 1917034) (lf 53330676293663) (lf 53330676293663)) (lf 139100906021037) (lf 140202833862875) (lf 3547567)) (node (lf 97318121824421) (lf 116561924391109) (lf 57731273269289) (lf 3547567))) (node (node (node (lf 13691617436) (lf 92369177608216) (lf 13691617436) (lf 13691617436)) (lf 12282405043) (lf 53331750412361) (lf 140203773485287)) (node (node (lf 10404368998033204142098) (lf 136351925076026) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 101716973658265) (lf 122610245001371) (lf 2089087)) (node (node (lf 6644129827) (lf 139654620758136) (lf 6644129827) (lf 6644129827)) (lf 69823350956091) (lf 53332690051153) (lf 3227925)) (node (lf 129204361715875) (lf 57729796874311) (lf 1925227) (lf 3178833))) (node (node (node (lf 10403111059) (lf 98967321215016) (lf 10403111059) (lf 10403111059)) (lf 846777897163571364) (lf 6107603027) (lf 13577312605488510992432)) (node (node (lf 4093911069) (lf 123158724870216) (lf 4093911069) (lf 4093911069)) (lf 103916399648923) (lf 68725987057741) (lf 141304359002337)) (node (lf 99517413499043) (lf 11806208974138999439392) (lf 7181459523) (lf 3408169)) (node (lf 11879686309) (lf 120410282221763) (lf 1071986469458493610) (lf 3408225))) (node (node (node (lf 117110136283283) (lf 105565196386356) (lf 117110136283283) (lf 117110136283283)) (lf 31339772813353) (lf 1826967) (lf 9445818464107209818288)) (node (node (lf 4228128799) (lf 139652204838996) (lf 4228128799) (lf 4228128799)) (lf 68723570860077) (lf 139103053717661) (lf 141303956119745)) (node (lf 127005875314855) (lf 13624713411) (lf 128108608643239) (lf 3408183)) (node (lf 16040468655) (lf 7315497029) (lf 139104396091597) (lf 3285391)))) (node (node (node (node (lf 1597603) (lf 3416479) (lf 1597603) (lf 1597603)) (lf 132504104607917) (lf 14027448523) (lf 69826438291503)) (node (node (lf 18143619768341) (lf 131953610063926) (lf 18143619768341) (lf 18143619768341)) (lf 101717107974313) (lf 1117015867118911640) (lf 208915598770268)) (node (node (lf 53330676293657) (lf 2080894) (lf 53330676293657) (lf 53330676293657)) (lf 139101174472885) (lf 15101321375) (lf 3195149)) (node (lf 8560081976655523119240) (lf 1468216364308684866) (lf 66527500509225) (lf 3342661))) (node (node (node (lf 1695903) (lf 105563317338136) (lf 1695903) (lf 1695903)) (lf 12550856883) (lf 62128917192777) (lf 140203773485231)) (node (node (lf 120407194820755) (lf 116561118134336) (lf 120407194820755) (lf 120407194820755)) (lf 136902151184553) (lf 120960977551514) (lf 210015244501054)) (node (lf 15235063971) (lf 69823350956063) (lf 1585320401457250336) (lf 3375385)) (node (lf 1053937981860438178) (lf 12101532530700077006856) (lf 61030076801099) (lf 3424597))) (node (node (node (lf 1220629) (lf 116559507521576) (lf 1220629) (lf 1220629)) (lf 846777897163456660) (lf 6107586579) (lf 132507192107185)) (node (node (lf 10805813403) (lf 131954818023496) (lf 10805813403) (lf 10805813403)) (lf 103366643826842) (lf 105180088500219139439820828) (lf 141304358969537)) (node (lf 98967590576290) (lf 869298094524989600) (lf 15504007331) (lf 3195179)) (node (lf 15906218149) (lf 129207314800843) (lf 68727060930667) (lf 3514795))) (node (node (node (lf 954848893111279762) (lf 123157382692916) (lf 954848893111279762) (lf 954848893111279762)) (lf 35737953558553) (lf 1843413) (lf 679987)) (node (node (lf 6375596059) (lf 131956025983066) (lf 6375596059) (lf 6375596059)) (lf 68723839311925) (lf 9298167940976408625308) (lf 3162371)) (node (lf 127005875364007) (lf 15235375299) (lf 131407143297191) (lf 3522871)) (node (lf 1071953480082866342) (lf 14832738507) (lf 1080994218401956012) (lf 3408241)))) (node (node (node (node (lf 110512261243017) (lf 3539325) (lf 110512261243017) (lf 110512261243017)) (lf 1080969475564880044) (lf 13893198023) (lf 140203907735787)) (node (node (lf 10330428900450345598984) (lf 105565599039546) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 106115288719513) (lf 12765570287955625001034) (lf 141304224653533)) (node (node (lf 106113677910169) (lf 138553901154406) (lf 106113677910169) (lf 106113677910169)) (lf 139100905971869) (lf 17114587355) (lf 3326221)) (node (lf 32438613270563) (lf 15503794375) (lf 136904835915977) (lf 3375433))) (node (node (node (lf 1812111379) (lf 123155503644696) (lf 1812111379) (lf 1812111379)) (lf 12550824083) (lf 132506252353743) (lf 9372026984762366017710)) (node (node (lf 981871590655615122) (lf 126456722931776) (lf 981871590655615122) (lf 981871590655615122)) (lf 1531963) (lf 68725987057755) (lf 141304358887647)) (node (lf 12013887651) (lf 69823216672799) (lf 15101305041) (lf 3162395)) (node (lf 3288703013) (lf 15638077641) (lf 13355938164155175485482) (lf 3359067))) (node (node (node (lf 29139004497941) (lf 126455112319016) (lf 29139004497941) (lf 29139004497941)) (lf 11437260579116744491030) (lf 1531274456545771540) (lf 141303419347177)) (node (node (lf 10805813397) (lf 119860995244116) (lf 10805813397) (lf 10805813397)) (lf 1548349) (lf 121510733455565) (lf 141304224751857)) (node (lf 56628003282983) (lf 1153027619828400288) (lf 1892455) (lf 3178801)) (node (lf 3288719403) (lf 1053962173263995074) (lf 68727060930637) (lf 3424615))) (node (node (node (lf 30238650343447) (lf 131953475846196) (lf 30238650343447) (lf 30238650343447)) (lf 66524279136281) (lf 1843401) (lf 2039929)) (node (node (lf 10805829783) (lf 1835104) (lf 10805829783) (lf 10805829783)) (lf 95507501207548606221221916) (lf 53332690034719) (lf 3227907)) (node (lf 1035927981531652258) (lf 46734412161093) (lf 1071984270166769830) (lf 3522875)) (node (lf 62126769446959) (lf 14832738501) (lf 62129856929895) (lf 3506545)))) (node (node (node (node (lf 147339658756124) (lf 3441023) (lf 147339658756124) (lf 147339658756124)) (lf 3557187619) (lf 16040714439) (lf 132507192058063)) (node (node (lf 50031738724379) (lf 1523770) (lf 50031738724379) (lf 50031738724379)) (lf 136901614297241) (lf 12765570287405265141786) (lf 140754468831420)) (node (node (lf 1008894837821505688) (lf 139653681234026) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 9298023808193998979228) (lf 17114587343) (lf 3260687)) (node (lf 102816082665643) (lf 15503843527) (lf 136905372803241) (lf 3162443))) (node (node (node (lf 5570256915) (lf 131951596797976) (lf 5570256915) (lf 5570256915)) (lf 11363464596172608782356) (lf 1008921229322191048) (lf 9372022478413690945710)) (node (node (lf 1946378261) (lf 138551351017536) (lf 1946378261) (lf 1946378261)) (lf 11584834534455804051498) (lf 68725718605853) (lf 140754603065566)) (node (lf 29139809902627) (lf 11806208975238779568176) (lf 1859683) (lf 3178785)) (node (lf 11879686315) (lf 58829979607107) (lf 130307900137643) (lf 3277149))) (node (node (node (lf 10182836931263069331474) (lf 138549740404776) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 101167352037526) (lf 14832804037) (lf 132507057660081)) (node (node (lf 14832345237) (lf 128657088397396) (lf 14832345237) (lf 14832345237)) (lf 68723839311931) (lf 139103053766813) (lf 141304224686273)) (node (lf 100616656707747) (lf 5033730115) (lf 13208364209916567371814) (lf 3473717)) (node (lf 7449468967) (lf 7315497035) (lf 132507057873101) (lf 3457387))) (node (node (node (lf 10268893331) (lf 105565330604086) (lf 10268893331) (lf 10268893331)) (lf 31339638497305) (lf 1646745) (lf 8121024568)) (node (node (lf 14966579351) (lf 136354475212896) (lf 14966579351) (lf 14966579351)) (lf 139101174472891) (lf 69825364451359) (lf 3416479)) (node (lf 31338833158153) (lf 117111747289283) (lf 62129454243913) (lf 3375425)) (node (lf 62126769446953) (lf 1695823) (lf 69826572574823) (lf 3506547))))) (node (node (node (node (node (lf 141841429446674) (lf 3219847) (lf 141841429446674) (lf 141841429446674)) (lf 132504104607919) (lf 7449731147) (lf 69826438324303)) (node (node (lf 12282159251) (lf 1490998) (lf 12282159251) (lf 12282159251)) (lf 66524816023577) (lf 16711950537) (lf 16712016057)) (node (node (lf 35736342732825) (lf 1966192) (lf 35736342732825) (lf 35736342732825)) (lf 139100906021021) (lf 123710025195679) (lf 3383707)) (node (lf 128104447402149) (lf 1630279) (lf 66528037642313) (lf 3178821))) (node (node (node (lf 385055) (lf 98966247473176) (lf 385055) (lf 385055)) (lf 12550840499) (lf 62128917192783) (lf 131407411994831)) (node (node (lf 102814874558611) (lf 138550948364346) (lf 102814874558611) (lf 102814874558611)) (lf 136901614280873) (lf 122060556427466) (lf 69826438225983)) (node (node (lf 11208532131) (lf 139654889193596) (lf 11208532131) (lf 11208532131)) (lf 35738356211759) (lf 1585320401457348688) (lf 3277077)) (node (lf 129205167055019) (lf 57729259970569) (lf 61030211084363) (lf 3211601))) (node (node (node (lf 12013723795) (lf 100066832859176) (lf 12013723795) (lf 12013723795)) (lf 846777897163571348) (lf 5704933443) (lf 13577312605488510795824)) (node (node (lf 6241394717) (lf 1638472) (lf 6241394717) (lf 6241394717)) (lf 103916399583387) (lf 68725987057693) (lf 141304359002305)) (node (lf 99517413531813) (lf 106115557171377) (lf 7181459491) (lf 3424553)) (node (lf 12685025453) (lf 129206375243971) (lf 1062978719843958954) (lf 3440993))) (node (node (node (lf 117110136316053) (lf 109963242962996) (lf 117110136316053) (lf 117110136316053)) (lf 31339772813337) (lf 1630359) (lf 9445818464106941382832)) (node (node (lf 6375612447) (lf 123159932829786) (lf 6375612447) (lf 6375612447)) (lf 68723570860061) (lf 9298167940976811344076) (lf 141303419248833)) (node (lf 100617059360931) (lf 15235326147) (lf 131407277777095) (lf 3424567)) (node (lf 11745452199) (lf 7315628109) (lf 139104396091565) (lf 3309935)))) (node (node (node (node (lf 13020446866) (lf 3441021) (lf 13020446866) (lf 13020446866)) (lf 132504104607913) (lf 14027448519) (lf 110620845065368920025317422)) (node (node (lf 31338296188949) (lf 136351656640566) (lf 31338296188949) (lf 31338296188949)) (lf 101717107974297) (lf 1794139) (lf 208915598770236)) (node (node (lf 10625612834976808796184) (lf 128658296356966) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 139101174472877) (lf 140202833862863) (lf 3244301)) (node (lf 8560118005452542083208) (lf 1468229558850871362) (lf 136905372803303) (lf 3162439))) (node (node (node (lf 1695919) (lf 109961363914776) (lf 1695919) (lf 1695919)) (lf 12282388643) (lf 12396716465226540220488) (lf 140203773452495)) (node (node (lf 120409073901723) (lf 119859653066816) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184537) (lf 122060489179290) (lf 1720444884026638398)) (node (lf 11476983971) (lf 69823216705591) (lf 1585320401323032608) (lf 3408153)) (node (lf 1053944578930204834) (lf 110514274869385) (lf 61030076801067) (lf 3473749))) (node (node (node (lf 29138736029715) (lf 119858042454056) (lf 29138736029715) (lf 29138736029715)) (lf 1499191) (lf 1744981) (lf 141303419363561)) (node (node (lf 10537361557) (lf 136352864600136) (lf 10537361557) (lf 10537361557)) (lf 103366643761306) (lf 123709890977997) (lf 141304358904033)) (node (lf 98967590600869) (lf 1153027620096901296) (lf 15772442819) (lf 3244331)) (node (lf 15906349229) (lf 129207314768067) (lf 62129722712109) (lf 3539297))) (node (node (node (lf 954862087519273109) (lf 1474612) (lf 954862087519273109) (lf 954862087519273109)) (lf 66524816023607) (lf 1745097) (lf 203416228479026)) (node (node (lf 6375596055) (lf 136354072559706) (lf 6375596055) (lf 6375596055)) (lf 68723839311901) (lf 1826911) (lf 3187075)) (node (lf 819750800968704162) (lf 1017924579749298371) (lf 1071984270166999238) (lf 3359035)) (node (lf 1450033) (lf 15906480331) (lf 1135037413930401964) (lf 3441009)))) (node (node (node (node (lf 13423018121) (lf 3359103) (lf 13423018121) (lf 13423018121)) (lf 1466419) (lf 14966972619) (lf 132507192090831)) (node (node (lf 10330428900450345582600) (lf 109963645616186) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 136902151184567) (lf 12765570287955625000986) (lf 141304224522429)) (node (node (lf 123708011454623) (lf 139653412798566) (lf 123708011454623) (lf 123708011454623)) (lf 7084401006900703232156) (lf 14967070879) (lf 3162383)) (node (lf 58827831877675) (lf 13893165251) (lf 136904835915945) (lf 3408201))) (node (node (node (lf 3422724115) (lf 1245208) (lf 3422724115) (lf 3422724115)) (lf 1482805) (lf 132505178579145) (lf 8855513644349823500462)) (node (node (lf 981886983952629915) (lf 128655746220096) (lf 981886983952629915) (lf 981886983952629915)) (lf 34638710399003) (lf 53332555816989) (lf 140754603065566)) (node (lf 15235113123) (lf 96111964126363120197550110) (lf 17248821469) (lf 3195163)) (node (lf 7315267629) (lf 1663051) (lf 131407546245323) (lf 3391835))) (node (node (node (lf 46731190542357) (lf 128654135607336) (lf 46731190542357) (lf 46731190542357)) (lf 101167352135846) (lf 1531270608053633044) (lf 132507057856721)) (node (node (lf 12684894365) (lf 123159530176596) (lf 12684894365) (lf 12684894365)) (lf 35738222026805) (lf 139103053766869) (lf 141304224751841)) (node (lf 56628540153895) (lf 9445602263833815416992) (lf 57731273482279) (lf 3375413)) (node (lf 7449485359) (lf 1053962173398212802) (lf 68727060930605) (lf 3457383))) (node (node (node (lf 1252017190694215698) (lf 138550545711156) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 35737953542185) (lf 2040033) (lf 991336)) (node (node (lf 14966595743) (lf 126458870415456) (lf 14966595743) (lf 14966595743)) (lf 106115557187765) (lf 69825498701903) (lf 3260675)) (node (lf 1384489) (lf 1459208065542299714) (lf 1071983720075411622) (lf 3277117)) (node (lf 35737416605737) (lf 15906480325) (lf 69826572574827) (lf 3359091)))) (node (node (node (node (lf 1417373) (lf 3473791) (lf 1417373) (lf 1417373)) (lf 3959873587) (lf 16040845519) (lf 132507192058031)) (node (node (lf 50031738740763) (lf 126456320278586) (lf 50031738740763) (lf 50031738740763)) (lf 106115288703145) (lf 122610379350219) (lf 140754468700348)) (node (node (lf 2885984291) (lf 138554572243056) (lf 2885984291) (lf 2885984291)) (lf 35738356244535) (lf 17114587295) (lf 3293455)) (node (lf 102815948431523) (lf 1035941177416278210) (lf 132506789159081) (lf 3195211))) (node (node (node (lf 10134659219) (lf 136349643374616) (lf 10134659219) (lf 10134659219)) (lf 11363446580124630417428) (lf 1080978823360118984) (lf 1974385)) (node (node (lf 4093878299) (lf 139650862661696) (lf 4093878299) (lf 4093878299)) (lf 11584834534455804051482) (lf 53332555767885) (lf 17114710238)) (node (lf 29140078370853) (lf 11806208975238779568160) (lf 7181492323) (lf 3277089)) (node (lf 11611234469) (lf 12175256455500821782594) (lf 129207851638955) (lf 3318163))) (node (node (node (lf 10182981046451145187346) (lf 139649252048936) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 100617260679318) (lf 14832803989) (lf 9445818464107210014928)) (node (node (lf 14832607389) (lf 131955623329876) (lf 14832607389) (lf 14832607389)) (lf 33539064504365) (lf 139103322218701) (lf 141304224555201)) (node (lf 127004935774371) (lf 6644342851) (lf 13208337187768711561254) (lf 3506485)) (node (lf 7449600047) (lf 5436448837) (lf 132507057873069) (lf 3195245))) (node (node (node (lf 100615985504407) (lf 109963377180726) (lf 100615985504407) (lf 100615985504407)) (lf 66524279119913) (lf 2039961) (lf 8121024568)) (node (node (lf 999887088878043286) (lf 138553498501216) (lf 999887088878043286) (lf 999887088878043286)) (lf 103916399665325) (lf 12913153249393756454942) (lf 3449251)) (node (lf 57728185999397) (lf 112163609419970) (lf 62129454243881) (lf 3408193)) (node (lf 11216124835161333678124) (lf 5436465227) (lf 69826572574799) (lf 3539315))))) (node (node (node (node (node (lf 1335443) (lf 3375485) (lf 1335443) (lf 1335443)) (lf 106114751766697) (lf 7449731143) (lf 69826438324271)) (node (node (lf 12282224791) (lf 126456051843126) (lf 12282224791) (lf 12282224791)) (lf 66524279021593) (lf 16711950489) (lf 140754200363192)) (node (node (lf 53328528777241) (lf 2031736) (lf 53328528777241) (lf 53328528777241)) (lf 106115557138605) (lf 15101321423) (lf 3326217)) (node (lf 6789194545579406164104) (lf 56629748359235) (lf 66528037642281) (lf 3195205))) (node (node (node (lf 148439304618014) (lf 100065759117336) (lf 148439304618014) (lf 148439304618014)) (lf 12148170915) (lf 53331750395977) (lf 131407411994799)) (node (node (lf 120409073885339) (lf 139650460008506) (lf 120409073885339) (lf 120409073885339)) (lf 136901614280857) (lf 122060556427418) (lf 210015244632158)) (node (lf 11476967587) (lf 69823350956087) (lf 1585320401457348640) (lf 3211543)) (node (lf 129205167022243) (lf 12101532526851584983048) (lf 59930565173323) (lf 3375445))) (node (node (node (lf 12013756563) (lf 105564391079976) (lf 12013756563) (lf 12013756563)) (lf 828761849185206420) (lf 5704933395) (lf 13577312605488242360368)) (node (node (lf 4093878293) (lf 126457259802696) (lf 4093878293) (lf 4093878293)) (lf 102816351084699) (lf 68725718556749) (lf 141304358969585)) (node (lf 94569275629730) (lf 141300197728441) (lf 15772475619) (lf 3457321)) (node (lf 15906250925) (lf 129207314784459) (lf 1071985919098699946) (lf 3473761))) (node (node (node (lf 117110136348821) (lf 116560312827956) (lf 117110136348821) (lf 117110136348821)) (lf 66524279136309) (lf 14966907031) (lf 9445818463007429755056)) (node (node (lf 2080595991) (lf 1785946) (lf 2080595991) (lf 2080595991)) (lf 35738221977645) (lf 8265136760400524181660) (lf 9482770506746634698944)) (node (lf 127005338427555) (lf 13624729795) (lf 131407143526599) (lf 3473719)) (node (lf 16040452267) (lf 14027432139) (lf 1135039063399416012) (lf 3342703)))) (node (node (node (node (lf 40134926082057) (lf 3473789) (lf 40134926082057) (lf 40134926082057)) (lf 864788446912544936) (lf 14966989007) (lf 110621361574202983892762670)) (node (node (lf 10330320810210796666888) (lf 138550679928886) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 136901614297269) (lf 52233044189259) (lf 208915598639164)) (node (node (lf 10625756950164884652056) (lf 131956831289446) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 139101174472861) (lf 140202833862815) (lf 3260685)) (node (lf 8560118009301034123400) (lf 13490512067) (lf 132506789404873) (lf 3211591))) (node (node (node (lf 13825851550) (lf 116558433779736) (lf 13825851550) (lf 13825851550)) (lf 12282388627) (lf 132505178595533) (lf 140203773452463)) (node (node (lf 120409073868947) (lf 123158187999296) (lf 120409073868947) (lf 120409073868947)) (lf 136901614182553) (lf 1810525) (lf 1720444884026638398)) (node (lf 12013854883) (lf 69823216705583) (lf 15101321425) (lf 3424537)) (node (lf 3020251173) (lf 114912455614601) (lf 13355938164705535475786) (lf 3490133))) (node (node (node (lf 46730922074131) (lf 123156577386536) (lf 46730922074131) (lf 46730922074131)) (lf 11437260579666835947558) (lf 51132995624981) (lf 132507192074417)) (node (node (lf 12684861595) (lf 138551887888456) (lf 12684861595) (lf 12684861595)) (lf 846779546229620890) (lf 139103322218715) (lf 141304358904001)) (node (lf 1368103) (lf 1153027620096901280) (lf 15772442787) (lf 3260715)) (node (lf 8707709976289488486564) (lf 981897982156300482) (lf 68726792478797) (lf 3359079))) (node (node (node (lf 1237015) (lf 126455917625396) (lf 1237015) (lf 1237015)) (lf 31339772715033) (lf 2040021) (lf 1859763)) (node (node (lf 6375858207) (lf 138553095848026) (lf 6375858207) (lf 6375858207)) (lf 68723570810925) (lf 53332690034767) (lf 3195139)) (node (lf 1035923583082487970) (lf 46734143692867) (lf 1071984270166999206) (lf 3391803)) (node (lf 35737416622121) (lf 14832771277) (lf 1135039063399170220) (lf 3457393)))) (node (node (node (node (lf 368669) (lf 3383707) (lf 368669) (lf 368669)) (lf 3691421747) (lf 16040714443) (lf 132507192090799)) (node (node (lf 10268876937) (lf 116560715481146) (lf 10268876937) (lf 10268876937)) (lf 101717107875993) (lf 12765570287955624935450) (lf 139104127525053)) (node (node (lf 123708011454621) (lf 131957099724906) (lf 123708011454621) (lf 123708011454621)) (lf 9298023808194401632412) (lf 140202699612367) (lf 3211535)) (node (lf 58827831861283) (lf 127007486173379) (lf 128108608430249) (lf 3424585))) (node (node (node (lf 5570207763) (lf 126454038577176) (lf 5570207763) (lf 5570207763)) (lf 33538661834773) (lf 132506252353741) (lf 9372026984762365821102)) (node (node (lf 1286173) (lf 131954281152576) (lf 1286173) (lf 1286173)) (lf 34638576115755) (lf 68725718605909) (lf 17181958382)) (node (lf 8338730055520019054755) (lf 1581121) (lf 15101304993) (lf 3244315)) (node (lf 7315234853) (lf 58829040083011) (lf 131407546245291) (lf 3440987))) (node (node (node (lf 46732801155093) (lf 131952670539816) (lf 46732801155093) (lf 46732801155093)) (lf 101167352135830) (lf 12544200348022960848916) (lf 132507057856689)) (node (node (lf 14832378013) (lf 1736788) (lf 14832378013) (lf 14832378013)) (lf 35738222026797) (lf 121510733455517) (lf 141304224751809)) (node (lf 56628540137507) (lf 1597507) (lf 61029808365607) (lf 3391797)) (node (lf 4228243499) (lf 1679437) (lf 13429734148749316948012) (lf 3359083))) (node (node (node (lf 1252030385236402194) (lf 139650057355316) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 35737953542169) (lf 1843353) (lf 8121024568)) (node (node (lf 10671579287) (lf 128657893703776) (lf 10671579287) (lf 10671579287)) (lf 106115557187757) (lf 69825498701855) (lf 3293443)) (node (lf 26940786663461) (lf 1459212463857246274) (lf 1908841) (lf 3277119)) (node (lf 62125695672361) (lf 15906611405) (lf 62129856929871) (lf 3391859)))) (node (node (node (node (lf 1679517) (lf 3506559) (lf 1679517) (lf 1679517)) (lf 3691405347) (lf 8781650092566125297862) (lf 140203907735759)) (node (node (lf 50031738707987) (lf 128655343566906) (lf 50031738707987) (lf 50031738707987)) (lf 106115288703129) (lf 122610379350171) (lf 1153060608667254972)) (node (node (lf 6644080675) (lf 139654083887216) (lf 6644080675) (lf 6644080675)) (lf 35738356244527) (lf 9371954918371161129118) (lf 3326223)) (node (lf 129205167038635) (lf 1646665) (lf 136904835670185) (lf 3260747))) (node (node (node (lf 10403094675) (lf 138548666662936) (lf 10403094675) (lf 10403094675)) (lf 11363464594523139899412) (lf 1080987069898670280) (lf 62129856946257)) (node (node (lf 6241361947) (lf 116561655005256) (lf 6241361947) (lf 6241361947)) (lf 11584825526706189451290) (lf 68725987057749) (lf 141304359002361)) (node (lf 1315075283132653602) (lf 11806208975238779502624) (lf 6913024067) (lf 3227941)) (node (lf 12684992683) (lf 12175328513094859710530) (lf 1071986469458690250) (lf 3342687))) (node (node (node (lf 99516071190675) (lf 100067638165556) (lf 99516071190675) (lf 99516071190675)) (lf 1515577) (lf 120960574849172) (lf 9445818464107210014896)) (node (node (lf 2214846491) (lf 136353669906516) (lf 2214846491) (lf 2214846491)) (lf 33539064504349) (lf 139103322218653) (lf 141303956250849)) (node (lf 100617059377319) (lf 6644392003) (lf 13208364209916567142438) (lf 3522869)) (node (lf 11879702699) (lf 7315529805) (lf 139104127639757) (lf 3309933))) (node (node (node (lf 10671562903) (lf 116560447045686) (lf 10671562903) (lf 10671562903)) (lf 66524279119897) (lf 16711950549) (lf 17249018089)) (node (node (lf 1318945) (lf 139653010145376) (lf 1318945) (lf 1318945)) (lf 103916399665309) (lf 15101321435) (lf 3482023)) (node (lf 89464347826474012186542088) (lf 116561655931074) (lf 66527500755017) (lf 3440961)) (node (lf 97318524526761) (lf 6376005711) (lf 69826572574767) (lf 3252619))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2412493c0cd0045 0x24a648389010af2 0x24ae133826d10c5 0x24ac43d827910bd) (w 0x24b614188449257 0x15e433a492f90f6 0x24ce0a082469263 0x19da49ac1630ae1)) (q (w 0x1bf440649378af2 0x24ee38b80269273 0x9c37788050e2d 0x55c0ac893d800a) (w 0x25061e4836c927f 0x1aa24a1c2eb0d19 0x19bc49a4945865a 0x89417a82ca926b))) (q (q (w 0x17842ef8022928f 0x1c5440187a28bc3 0x252640b87608f47 0x6c37588030e11) (w 0x153c006494b800a 0xf342e2494d8a9a 0x1bac002494f8a9a 0x25462f9855a8dd7)) (q (w 0x1bc600d86f10e15 0xfb4011470b8e2e 0x254e2e085c7039a 0x255611882330019) (w 0x255e18283030045 0x8a4acc3050bc1 0x1c143d3495b89b2 0x1bec3d4845292bb)))) (q (q (q (w 0x25862a3867092bf 0x129a4b1c155049d 0x147435e4965815e 0x25a6025845292cf) (w 0x1d9c3eac7f10fa9 0x25b6127855b12d7 0x25be30f86c10d69 0x1a624b8c19b0599)) (q (w 0xfb4255497387da 0x25de36386b492eb 0x201c3ebc8170fad 0x25ee30885c692f3) (w 0x15c24bec61b005d 0x171a4bfc15d0b2a 0x106c0174981834e 0x200c3c249838c5e))) (q (q (w 0x22c12849858f36 0x1dec3b2823b067a 0x206c38286fd0eaa 0x25ca37ec217102a) (w 0x110c336497387d6 0x26261838022930f 0x8e24c5c8170f9d 0x1d3a4c6c21905c2)) (q (w 0xc2c34d474f8fc6 0x88c1478258931f 0x1e463ff87909323 0xe4c2b849938e32) (w 0x265e3708686932b 0x200440d49998542 0x1db6382876c9337 0xa54343499d8576))))) (q (q (q (q (w 0x2686259868e933f 0x20524d1c51308d1 0x202c3d449a5902e 0x1ebc3e5875c934f) (w 0x1eba4d5c23d1353 0xc3401149ad8e02 0x1474310802e935f 0x1d7e381875e9363)) (q (w 0x11a24d9c20d06a9 0xa2412b49b58a2a 0x13c435549b78446 0x26ee37d87d09373) (w 0x1a3a4dec2a10d0d 0x202237dc6fb1012 0x138434c48099016 0x270630c86b6937f))) (q (q (w 0x16544e1c2ab0d0d 0x14441e584ac938b 0x1d5440b87f4938f 0x1bfc3a349c98cda) (w 0x1d1e16d868e8dff 0x272e111828f04ad 0xb2a4e6c22b04ad 0x8341a949cf8602)) (q (w 0x1c1440a86aa93a3 0x8ac17d82ca93a7 0x1cd6402873493ab 0x1c5e01380a30e2e) (w 0x102635584090d51 0x1cca4ebc2d30679 0x205c3bd47339006 0x266c35449d98ec2)))) (q (q (q (w 0x1cc63e587309337 0x1d5a4edc5e50045 0x100435347579016 0x277e3ab877c93bb) (w 0x1ae24aec95d1029 0x1f024d8c6b71362 0x278e35389e1934a 0x1ad24f2c3930ad9)) (q (w 0x27a628d89e78c5a 0x15ba4f5c22b0595 0x24e43d549ed82c6 0x24e649c875893df) (w 0x199a4f8c5e313b5 0x20043a249f38bc6 0x27d630486a68e8b 0xb424fbc30b0d39))) (q (q (w 0x202c3e149f9815e 0x19bc2e047a98f52 0x1f3c40b879293f7 0x1f3e17082bc8f27) (w 0x1be601386f90e3d 0x8341a5471f8f7e 0x178c01147bf853a 0x26ce14e89b293fb)) (q (w 0x27724ffc29d13a1 0xc444fe43ff87fe 0x1f8c3bb49dd8626 0xcd601383350e36) (w 0x1aaa3bbc95d0d4d 0x184c4bb49fd864e 0x280e4d288069403 0x15b2502c14f04b1)))))) (q (q (q (q (q (w 0xa9c3434a078a8e 0x282e30d856c9413 0x19e23ccc7f10f31 0x8341a64a0d84da) (w 0x35c1fb89da941f 0x25f630e897c93b7 0xd424adc4db12b5 0xc344ad4a1181e6)) (q (w 0x1a72509c6990d36 0x256c0118a15861e 0x285e50985e50bc6 0x214250cc61d0cc9) (w 0x286e48288c50b12 0x5b250ec47511e5 0xe642b685710c3a 0x21c0174a1f8016))) (q (q (w 0x11a430e861b1443 0x287e1cc8a1f0ada 0xfdc01184df0bd9 0x282e1cd8a0a9447) (w 0x15ba512c29104a9 0x26ba513c61d02ce 0x58c0c749af861e 0x2512515c2911453)) (q (w 0x1a3c4038705102a 0x1a6c27189f08e0b 0x178c4df4a2d8d3a 0x26fe36d8a2d135e) (w 0xe061b183e90701 0x1ab23cdc8030f35 0x1ef43f24a2f8646 0x1836013860d0e3a)))) (q (q (q (w 0x1a3a3f2c0570475 0x1bb43754a3185d6 0x1bb602b84528dd7 0x6a519c27f0cf1) (w 0x14c11d47098e12 0x16c41ed83bc946b 0x85c12843bd8b66 0x1c2e38580268b67)) (q (w 0x1d92377c8050ddd 0x1caa4cdc24f1336 0x1a1a395c761102e 0x9423b0c58d0da6) (w 0xa241aa4a37863a 0x28ee300855a9473 0x1902324c42b0c91 0x18042ac4a3d8856))) (q (q (w 0x1c0e3818780947f 0x1a623c0c821067a 0xf442564a418d82 0x2916267869c9487) (w 0x15d2523c1690ae1 0xa943434a4982d2 0x293614c82589497 0x190a527c5f50d4d)) (q (w 0x162c33d4a5183f6 0x2956085852694a7 0x19e252bc2d30d1d 0x242a84a59850a) (w 0x1c043f94a5b800e 0x151c2df47018c92 0x297e40087d294bb 0x20043b24a619036))))) (q (q (q (q (w 0x27f4127881b0ecb 0x26ec3fb4a63864e 0x26ee0aa866d0ab6 0x156a532c42b0a49) (w 0x15c11e4a6782aa 0x264e4c9802694d3 0x1f22535ca5b0ce1 0x8ac16447018e02)) (q (w 0x29be04c849494db 0x1a3c538c8090f85 0x280c3534a738a4e 0x1a3a53bc68b14eb) (w 0x8941654a799406 0x29f631c85be94f7 0x205640a88170fd1 0xb2a53fc98b100d))) (q (q (w 0x122540c5bf0cde 0xb843474a8380de 0x2a1e16085c4950b 0xf344a782c70959) (w 0x240578a42858f 0x2a262e5868a9487 0x1ae23e4c7cb0f91 0x27842934a8b8d8a)) (q (w 0x1c6638c8026951b 0x19c2547c3230d51 0x1fc43f74a918452 0x2a4e53086a68fdf) (w 0xb2a54ac9550ce1 0xaa41a54a978086 0xe6404484689533 0x11c0584a9b8012)))) (q (q (q (w 0x1dae3c1876a953b 0x12b23cbc8010f2d 0x200439745bd8b7a 0x2a7e11586708e5f) (w 0x11423d5c8010f55 0x1ad2550c68b13de 0x86411c4aa38d7e 0x2a9e23788d6954b)) (q (w 0xf42554c0d913e1 0x200c38a4aab86c6 0x2ab606784aa8e2b 0x2abe017851d0d71) (w 0x21e2558c3ef0cc5 0x8a559c219042e 0x14740174ab5819e 0x25be28d896e956f))) (q (q (w 0x1fea55cc6210d6d 0x1ebe3d789870f96 0x14924b6c53d12d9 0x1fdc33643a18742) (w 0x25bc36389b08fef 0x261e2cd8a4a92df 0x8744d8c31d049d 0xfc421d4abb84d2)) (q (w 0x90c06c806a87e3 0x172c3204abd848e 0x2afe21585f30af6 0x2b0600f80210629) (w 0x8a1a3c34704a9 0x8a561c4dd09be 0x291a562c4e309c2 0x30c2934a478a96))))))) (q (q (q (q (q (q (w 0x20343e284c50d1e 0x33c4b98022958f 0x129c25281cd1593 0x2b3626a869d1597) (w 0x2b3e00f801d0bd5 0x21ea568c16904b9 0x25143548ad38646 0x87419682bc95ab)) (q (w 0x20043e9855a95af 0x2b660b182548fa7 0x17a23c6c8030f19 0x254a2f3c5e70042) (w 0x17a616882c9019e 0x1a3456dc8090fd5 0x35408d4add8c86 0x64256fc353069a))) (q (q (w 0x46a570c485002a 0x1af2571c0f10196 0x8cc54b4ae58a26 0x2b9e092814a952f) (w 0x2ba60f6814f031d 0x9a575c5cb11b5 0x1a9a3d1c42d0f46 0x15042ad4aed8c02)) (q (w 0x3d408d4aef82ae 0x2bce259868a95e3 0x2bd6097812d0591 0x1a6a57bc1270295) (w 0x20143c34af985f6 0x1e263ff87888f0f 0x11a24fdc9fb0591 0x1bbc0024afb89da)))) (q (q (q (w 0x2bf606b80228ddf 0x1a3257fc4b311a5 0x2a40064b018b96 0x6c3de87108153) (w 0x2c0e064823a8e23 0x14e02982f10475 0xccc582c4f70d55 0x7740ed824e960f)) (q (w 0x1314178868e83b7 0x142628486b89613 0x107a38ac715004d 0x17740114b0b8736) (w 0x276c34e4b0d8bb6 0x10dc29c49db8d36 0x2c4607c82ca961f 0x1f62065c0cb069d))) (q (q (w 0x20043ac47d99016 0x16ee2dd84aa8eb3 0x14aa3edc7f10fb5 0x18942df47f193c2) (w 0x199a589c3cb0a8e 0x1a6a208c65f0822 0x276c1aa4b158bb2 0x2c66010831a962f)) (q (w 0xcf258dc0dd09d6 0x2b6258ec10b04ee 0x6ec1094b1f8456 0x2aae1f48aaa9643) (w 0x2bda57cc6d715f1 0x152c4bf4af7837a 0x25ee2a3897a92ff 0x273a513c54b144d))))) (q (q (q (q (w 0x8b456849cf844a 0x285e36d8a1695a3 0x29aa591c27f0cf5 0x99437e4047808e) (w 0x26062a789808dfb 0x12379c6f30009 0x1bdc00246f58dea 0x1bde387801a800b)) (q (w 0x6a386c70d0035 0x1c6c013401b8e26 0x9e38e80268e1f 0x19b2389c7f50cd9) (w 0x1fec336471b8ff2 0x19b63fe866c8e3b 0x1dca3dcc7cb0f71 0x205c3d947738f06))) (q (q (w 0x1c4e40b87128f07 0x1ed23b7c80b0edd 0x202c3fb47b39016 0x1c6e400871a8f6b) (w 0x1d2a3a4c8030e91 0x20143ce474b900a 0x1f2e40287dc8f3b 0x1ca2391c7ff0e45)) (q (w 0x1ffc39f47298ffe 0x1bce3ff86f28e7f 0x1bd23cfc7e30f3d 0x1f8c37b46f58fc6) (w 0x1c3e3f1870e8def 0x9a002c7bd0009 0x1de438340278f7a 0x6e3bc801a8e0f)))) (q (q (q (w 0x287a3bcc1df1641 0x8bc00647bd8a92 0x42c14083428fbb 0x16fc0e085c68fc7) (w 0x1fde1e6836c8feb 0x1fe618e82690675 0x91c12281c9028d 0x1ff62c386768ff7)) (q (w 0x21b23ffc01f0161 0x21412b4801950a 0x201625988e69007 0x209a405c5cb1205) (w 0x208a40bc28104d2 0x287e40b884504d6 0x9141258227028d 0x161e2c3890694d7))) (q (q (w 0x19c2590c5490ad9 0x89c3384b258a9a 0x1aaa594c54f164f 0x202c4824b2b865a) (w 0x224c4fe88789017 0x152c2a4800c965b 0x2cc607c80b0965f 0x2b4e3558b2b15a5)) (q (w 0x2cce191832d10f5 0x28ea569cad31659 0x2afc4164a3b8a7a 0x32596c83b106e) (w 0x1fd40d44b358a96 0x59c2ba4b378b8e 0x9cc13888229673 0x211414388269677)))))) (q (q (q (q (q (w 0xc241224b3b9676 0x1094385406780ce 0x69c2f44b3d8852 0x2cfe28d8ab68bd3) (w 0x2d0647d84b311d9 0x22c25a1c21d049d 0x2d1e3558b458646 0x2d26423827d10c5)) (q (w 0x2d2414182791085 0x2d2e39a893a9693 0x1cf25a6c73b0219 0x1e7e08683bf0f3e) (w 0x4345a7c6f70e79 0x2d4e3da881896a3 0x8b40b74b559656 0x1ca6394871896af))) (q (q (w 0x1a6434e830f0bc1 0xa6e14d868696b3 0x1a6a5adcb4b0141 0x138c27085e1135e) (w 0x163434344e396b2 0x2d7e37a872496bb 0x1c2a5b0c66f04ad 0x10ea5b1c331065e)) (q (w 0x150c0cc440d881a 0x9425b2c7490dd6 0x1c8c39b4b67865a 0xcc06f80a300ba) (w 0xaf458e833d0172 0x37427340b98476 0x17ec4f18a6496d3 0xefc3cd870896d7)))) (q (q (q (w 0x245c21588c896db 0x2dc60aa8a3a96df 0x2dce16e813d0471 0x19e25bac08104ad) (w 0x109c2924b7784fa 0x2dee086852c96f3 0x23125bec27d0ced 0x11b45be8b7f8b16)) (q (w 0x2e0627888e696fb 0x2df45c1c46f120d 0x10ac2fa864096fb 0x2df65be8850970b) (w 0x1bca5c3c3590719 0x2df4436444b8896 0x2e2e532883a9713 0x1bb45c6c47d1069))) (q (q (w 0x1eac46b84430962 0x12f45bc4b8f9036 0x111422386ea9723 0x241c5c788e69727) (w 0x15c4d586ec971f 0x125415a823a9357 0x1e9c3d887830ebe 0x86413d80570dda)) (q (w 0x235c5c684b10886 0xad647389070d56 0xad25cac35d06e9 0x214215acb8f1702) (w 0x8645b94b8f96ee 0x130425e86f096e7 0x21445c782b4972f 0x23e215ac90b1712))))) (q (q (q (q (w 0x23ca5c4c8f50bf6 0x18442b642b5856a 0xad615a886c9733 0xdf401183631559) (w 0x135422f848107ea 0xfc5984481839a 0x8c4b984ab1737 0x734566848101b2)) (q (w 0x120626a869d0d32 0x178434d4acd8566 0x1a745658698973b 0x1c5e0ec87169597) (w 0x2e2566cacd11ad 0x1d6410c832305aa 0x1c0c40c876f1036 0x2b3448440b99042))) (q (q (w 0x2e6c22f4acd856a 0x26bc4b983f50956 0x2b2c33c8b49061e 0x1a7434c82b310b2) (w 0x19e44834b9b89aa 0x2e8613e8906973f 0x2e6e5cd8ba3973e 0x235a5d2c10d0a51)) (q (w 0x3c1d54b9b9736 0xafc01980a2974f 0x1d2e39a874b0332 0x242207ac0f506a1) (w 0x2b3615a8acd1736 0xcc05181d31695 0xaf415d823b0676 0x1d6410c832305aa)))) (q (q (q (w 0x1c0c40c876f1036 0x1cfc09f41d39042 0x2e6e02c823a9697 0xcf25d4c21905be) (w 0x8ea5d5c2d50206 0x277e02b8b1d13be 0x2eb622285430e35 0x1ce43a781990de6)) (q (w 0x4ec02880a30e6e 0xaf415d81ef03ea 0xb5419d8aa50476 0x1d645d482190646) (w 0x19040f88b3c83eb 0x17244f889050c86 0x1d3e40e87ef0c87 0x5e44cf8b431109))) (q (q (w 0x2ea43b2874f0aee 0x20d20bcc81b0eb2 0x1d3c4f88a1b0912 0x22c40bc823d00ae) (w 0x86434e869b09b6 0x1c0c0fa87591752 0x206c40c876f1042 0x5e624688510d4e)) (q (w 0x1f2437b84bd0a4d 0x1ccc39d810d103e 0x14402b80a30e72 0x5e4169823b057a) (w 0x7d43ac8ba90432 0x20643b788210e06 0x123442886a71036 0x1c0c0fa88b082f3)))))))) (q (q (q (q (q (q (q (w 0x206c40c876f1042 0x2ebe24686a703eb 0x1d3a5d8c4db0e9d 0x15dc5d8869d061e) (w 0x1a9c5098885133e 0x2ea40bc832d175e 0x2144353881b0eb2 0x1c0c5d588b082f3)) (q (w 0x11e4462474f9042 0x2ebe4828a651757 0x207c3e484af142e 0x2d9438d4bb18d4e) (w 0x149c25e844f0e12 0xaf415d805101be 0x2ec434e82d30476 0x20643b7813b0e9e))) (q (q (w 0x2ea410c881f0f92 0x9440d875916e6 0x2e3206fc3310d4e 0x37c11e8b6580ae) (w 0x206c3ac8b7302f2 0x37e42882190d4e 0x2ea424681d31161 0x286a0bcc81b0eb2)) (q (w 0x74e50b864308f2 0x74c11ec4db1429 0x1fbc5d481791426 0x13dc40d881d0eb2) (w 0x214409e80df09ea 0x190e5a286a882f3 0x1a5c1a681c712b5 0x221414a8a131596)))) (q (q (q (w 0x5e4321c9450c86 0x22c20bcc0df09da 0x1a7434d84db03a6 0x2dcc55282d305aa) (w 0x20743ac87ef1752 0xa5441341d39036 0x74c3214bb1855a 0x37c27684f702f2)) (q (w 0x12340fa40df90a2 0x24142fa890282f3 0x285c0fac5e103a7 0x1d3a321ca13047a) (w 0x5e632181790662 0x8643a7cb650475 0x2e3250bc69b05a6 0x285c3ab877d163a))) (q (q (w 0x285e34d82d30d4a 0x22c258ec5fb1165 0x27c40fa4a17942e 0x13b450b8acb09b6) (w 0x5e63218179168e 0x21420fac2d51161 0x231206fc0df02f2 0x2e320bcc6410856)) (q (w 0x37c428864384f6 0x285e1ff852481bf 0x9440ed872900e9 0x76c01c82bc83b7) (w 0x2d1e06f8b9e83b7 0xdc6222837108a1 0xba5d9c099094d 0x14440174bb58736))))) (q (q (q (q (w 0x2ee65da8469176f 0x21445a380df1741 0x1f7611687dc81bf 0x2d1e45e831d1121) (w 0x242a4efc2d513bd 0x178450940df81be 0x37c15a4bbb847a 0x4b40d440df959a)) (q (w 0x3fc0f68354856b 0x111422386ee959b 0x23cc06f8908977b 0x1c241b886ee81bf) (w 0x163e2c789e486e3 0x21ba4f2c0550129 0x21b25dfc8730bf6 0xdc449d40df81be))) (q (q (w 0x13d450b43718e2a 0x4ec0288371142f 0x2a945d48b730476 0xcbc198821905c2) (w 0x269440687590f56 0x2a1440887c9100e 0x160c2af4371897e 0xe1446683991222)) (q (w 0x8b4117800d029e 0x95c12d846908f6 0x157e27686a50102 0x1cec18c80b70219) (w 0xd3c1a98715038a 0x1a9c29280ff0802 0x20f42af84018a4e 0x9f413d88b9111a)))) (q (q (q (w 0x26943e4837104be 0x2034403881114be 0x1a2415984bf150a 0xc8c197832d0662) (w 0xdc45bb88fa86e3 0xe642bf885286e3 0x8bc23d800d1092 0x20412b8469045a)) (q (w 0x97c411840109da 0x1f2433c86751466 0x2a144038811134a 0x21644228847097e) (w 0x1a241598371109e 0xc8c197832d0662 0x864170874e86e3 0x12fc542880d0eb2))) (q (q (w 0xdc447988510c86 0x144229437181be 0x4ec5de455f888e 0x164321c23f08a6) (w 0x24ec39a855f0146 0x1d643d5821905c2 0x1d3e25f8a85101a 0x2ea411d80510145)) (q (w 0x12343a748cd8432 0x1d3e27a84f710a2 0x1d3a5bbc059047d 0xaec35486ab03b2) (w 0x201c3b689a5057a 0x86417084bf150a 0x1db446682bc8e9f 0x86440688070eb2)))))) (q (q (q (q (q (w 0x6c44ce8754919b 0x1324384899d96e6 0x2334542868d098e 0xb8438787150e72) (w 0x14411f48cd8432 0x66400b813d0146 0xaf415d81230b5a 0x201c3ac871b0eda)) (q (w 0x23ca00bc219101a 0x242c06f83710e9e 0xcc39c80a286e3 0x8645b9823b0dee) (w 0x1c6c2d682be8e9f 0x1d2c02e80370066 0x16b6387893b0e4a 0x175a5e0c47d105d))) (q (q (w 0x6625e1c7110fbe 0x11bc5e04bc58b52 0x173c2a185ae978f 0x1bcc378874b076e) (w 0x13d435287191276 0xcbc198821905c2 0x2f265538b9e876f 0x2f225e5c13d047d)) (q (w 0x1725d0c3711742 0x1c3c2d687250002 0x9ec24188348b5b 0xdc45e48ba111ae) (w 0x2de62618b7886e3 0x2e8640887c90a4d 0x26721b8c37110a1 0x17fc2eb499d8432)))) (q (q (q (w 0x1d3c15e4bc98c0e 0x206c40c87590ede 0x24ec3ef8bc90d52 0x130c4ce86f10e22) (w 0x8641708a850d1a 0x1c5a4cec4f509ee 0xaf415d86a9009a 0x1d643b689a50476)) (q (w 0xb844ce880d100e 0x1c5e27a84f70432 0x2676584893900a5 0x20f623784711079) (w 0x6625e4c46f10b1 0x2d2c3864bcd804a 0x132c37b87ba979f 0x2f4e074874e97a3))) (q (q (w 0x24f6202835f1279 0x14a408687150e75 0x16ac1af8b6d07b2 0x1a9c249871b080a) (w 0x15c47384f10886 0x1f245d48b730476 0x20443ac8783134a 0x12fc542880d100e)) (q (w 0xcbc198821905c2 0x1aaa39dc8d70646 0x12cc2788a851406 0x76427b88cc96db) (w 0xaec35486ab0812 0x2a14403876d134a 0x1cec5b688d3097e 0x231239dc21905c2))))) (q (q (q (q (w 0x2ea641a88cd88f6 0x2d325eac44d154d 0x149c060c7150182 0x2f545cf4b4d942e) (w 0x23cc1b880df0e76 0x124c08f893c8e77 0x24f622180510e36 0x216449e846f1095)) (q (w 0x2a9411d86a70cf2 0x201c3ac8783134a 0x2a14198832f101a 0x213425984f116da) (w 0x37c170873b109e 0x14a239dc3710432 0x1cf41df810d07b2 0x26c37c870f0f42))) (q (q (w 0x1a9c20285ab06be 0x26943e48493092a 0x201c408871b0f06 0x110c2788a85101a) (w 0x86446f88ed1682 0x2bfa086c32f0662 0x11f441843d9897e 0x14941ee879e95ff)) (q (w 0xd7c04d84510a4e 0x124c24a84050b56 0xcc410c84430e36 0x22aa3cfc4f10f56) (w 0x13c4353879f0802 0x1e0c4d287c915fe 0x2a1440688071022 0xacc344810d07b2)))) (q (q (q (w 0xdc441e832f0662 0x9d413e827b01be 0x436479873b04be 0x1e7e5b68aff11d9) (w 0x1e7c47d847d1065 0x37c13e827b021a 0x1002086c73b06e2 0x13c412f84430dda)) (q (w 0x97c13f84008f3f 0x211c427884d09e2 0x1f243cf884b1792 0x204442387ab134a) (w 0xcbc191880d100e 0x12cc5b68a850662 0x1cec086884f109a 0xdc415980df0d12))) (q (q (w 0x42c19e40df9216 0x10ea1b8c2db021b 0x160433b440187ce 0xb8c1ef870a8e77) (w 0x1a3c3458525142e 0x1e7e355832f0662 0x21b241ec0ab0019 0xc8c1b840df81be)) (q (w 0x2bfe10e8b6691f7 0xffe1ff84070751 0x101e198832f1275 0xb8c34681b10575) (w 0x2dee59e8b7a96cf 0x26d25e4c3670019 0x5ac0068bb90732 0x95c12d8ad1045e))))))) (q (q (q (q (q (q (w 0x8644ef4bb98102 0x86416f8a3493bf 0x2f561f286f0946b 0x2362581c2df1605) (w 0x2c0a5dcc5fb1772 0x17843504b038432 0xea45c383aa97af 0xfc03443ab801e)) (q (w 0x59412a4b87819a 0x2f660b5857482cb 0x2e925edc3cd0019 0x3e42554b3d967a) (w 0x2f762c48ba6974b 0x19c25efc09b0929 0x341168be18a9e 0x2f7e25a8bde97c7))) (q (q (w 0x19c25eec42b17b9 0xe640064be5845e 0x2fa613e885097cf 0x12925c7cb8f120d) (w 0xb745e54ba5974a 0x2cc42554bcb8432 0x2fae19186aa9663 0x9ec51a8b730de1)) (q (w 0x2e5c39e8b3c946b 0x24ea59ec93b0e1e 0x13c42ff85f50e96 0x102405d813b01d6) (w 0x2dcc15e86ab0d52 0x1dbc4d2823b154a 0x1dfc3be877b0eb2 0xb5413a81fb0676)))) (q (q (q (w 0x1b4c48288b10646 0x37c48482190dae 0x277a2ffc851171e 0x17ec480477b84ee) (w 0x4ec0cc49df920a 0x12cc5424b97857e 0x2a14538852497db 0x13409d83b697df)) (q (w 0x1d6c3f78644809b 0x2d8c51a81f70baa 0x13c438b41f7880e 0xede10c827b133a) (w 0x1dbc4c68bd3172d 0x1a9c40d88190eb2 0x2d8c38885fd0ea2 0x12cc46e85cb0baa))) (q (q (w 0x2a1434684c3097e 0x9ec4ce832f05c2 0x15c46b46458432 0x191440687590476) (w 0x1916170821904f6 0x1c5e54284bf11ad 0x12fc5b185fd11b9 0x17f42d6475b8986)) (q (w 0x16446b45ad91ba 0xcbc19885ac946b 0x2e5e2fe89048b5b 0x101c3a58bad0ddd) (w 0xcc42d68051172e 0x1a9c10c82e1065e 0x8643ac823b146a 0x24f446b45ad85c2))))) (q (q (q (q (w 0x2dcc09d85ad0966 0xcbc198898d0476 0x20343ac87830eda 0x2694353821905c2) (w 0x1d6a2d6c717100e 0x2cf4482474b898a 0xc8c1978331172e 0x2ef4203475b8d4e)) (q (w 0x115a1ffc3ff08a6 0x1e1c5de871b172a 0x2e5c20344578f56 0x5ec09d83ff08ae) (w 0x6402c823f02fa 0x1eac3a588d70eb6 0xb8440687590f2e 0x201c4d286a70432))) (q (q (w 0x6638b88110f92 0x21fc46e8bb9105d 0x2d3419684bf07b2 0xcbc19880191796) (w 0x1a9c40687590646 0x20443e48807134a 0x19145d885ad0e2e 0x7dc46e4019865a)) (q (w 0x13d426184bf0a46 0x86413d899d0d4a 0x8ec5b9804c82f7 0x1d643ed876d131a) (w 0x2a14406880f100e 0x267427882e102f6 0x8ea026c21904f6 0x12fc5e0417b9272)))) (q (q (q (w 0x7de23e883a82fb 0x20443e4832316f5 0x13d4197870f0e7a 0xffe542833100b2) (w 0x1bcc38d835d08a1 0xafc1ff8193177a 0x190c02880590146 0xcc420387190e6a)) (q (w 0x1db43d584f5065e 0x2a144068759100e 0x13c40fb821905c2 0x64026817d1782) (w 0x9ec3f240198dc2 0x13423e882a809b 0x12fc542880d0eb2 0x86419180191156))) (q (q (w 0x1d445e6401985c2 0x130c2e587110e9e 0xaf415d88dd0276 0x26345b98a850d1a) (w 0x1d64404876f009a 0x2674170881b1032 0x2a120bec27b0432 0x64e25f804d1272)) (q (w 0x2db40be83b70d55 0x2064404871682fb 0x5f45e041f78d56 0x28c09d8b7682fb) (w 0x1ce400b8447177a 0x9c387893b0ea2 0x76415e880d0eb2 0x864403876d0576)))))) (q (q (q (q (q (w 0x201c4d286a9002f 0x13d40be84bf150a 0x2db417081f709ee 0xedc05c86aa804f) (w 0x64c13d8b6d1156 0x2e65e082e10432 0x102435480eb002d 0x1db44d282bd0d56)) (q (w 0x2e425f8a85100e 0x645b680270dc2 0x2e3c10c80df16fa 0x5e42885ff05c2) (w 0x23ca00cc8090ec5 0x1d6411d4017802e 0x2e60918bc4804f 0x242a06fc03100e9))) (q (q (w 0x1c0c3e64123802e 0x436191810c8277 0x21b20becb8708bd 0xfa41be41238246) (w 0x5442ad419386c6 0x42c1a041518a82 0x21400641d98502 0xd762ea868c83ef)) (q (w 0x1e2438643b785c6 0x8b40b243ff86ee 0x1314172868e82cb 0x130e14088fa88af) (w 0x2ea2291c27d0ff9 0xc3456145ad873e 0x17fe5ac8b9d0bab 0x148e4828523120d)))) (q (q (q (w 0x190e2858507005d 0x17fe5ac84df0bfd 0x48a291c52310a1 0x13f2291c52308ea) (w 0x148450e44fd8e3e 0x1a960e683148c8b 0x1c72387c2770fc9 0x1dcc4094717935a)) (q (w 0x201c3c184928e3f 0x47e08f813e8e7b 0x6be08e81af0331 0x1a6a3a5c4430929) (w 0x11d45d1474f93e2 0x19dc483475b8246 0x1e1e308856e8ee7 0x25423e6c66f166d))) (q (q (w 0xa640c647db8a7a 0x3dc04447e582c6 0x24f631686bc9273 0x26a422949518a36) (w 0xb8425b899d8476 0x28d614782549353 0xb4259bc5471731 0xb3a59ec2cb037e)) (q (w 0x29c2554b4d81a2 0x2db625886ec96b3 0xfd40114b738886 0x1a7434c8303060a) (w 0x19b25bbc48109aa 0xc4c0114b7b8ed6 0x1e4c1d44b7d8622 0x7c00e85ec8f27))))) (q (q (q (q (w 0x19603282448bdb 0x12aa09dc13b0679 0x18943e64415882a 0x2e1e38988068f9b) (w 0x1a425c7c6cb0d71 0x42c175852d14e2 0x1ea63d485268d23 0xb323fcc1fb0ff1)) (q (w 0xc9c1274b9581f2 0x2e660d285c0972f 0x7aa5d1c5030d71 0x114a5d4c1610402) (w 0xcc45824bb18886 0x17cc29e89ba960b 0x2f0617d82c89773 0x1ae24d4c0571351))) (q (q (w 0x1dd41794bc58a1e 0x110c4d442f38dee 0x26a6263868a8eeb 0xb2a507c6db141d) (w 0x2f2e27884950132 0x1ce199807304a1 0x1c52177c2ef06b9 0x5b42ba43338c0a)) (q (w 0x1d644068a3086bb 0xbac02b84bf0476 0x2e6e1748b9a8c0b 0x5dc5e6c2eb0675) (w 0x1d943818239049e 0x98440d88210eb2 0x5de1758327042e 0x171a5e9c1a505a1)))) (q (q (q (w 0x20245184bf1834a 0x1bc43934bf38efa 0x275e38189d697eb 0x2a125fbc6130dd1) (w 0x6cc19d4bf9897e 0x191a0d9c2e70472 0x114a11cc1fb0856 0x1a3a173c443096e)) (q (w 0xdbc4a54bfb896e 0x88422387b49297 0x2ff6257868a888f 0x5ba5ffc8090ef9) (w 0x2044e64c0183d2 0x193435c4c038526 0x394355464d8d7a 0x145c35e40e381c6))) (q (q (w 0x10742df40e58c52 0x15043794c05894a 0x16543f24c078a7e 0x302636086b88fcb) (w 0x1bb2605c32b0e15 0x303625f86050cd6 0x19721c3c387074d 0x1bc50243a78866)) (q (w 0x303e30086a8940b 0xe1a608c08704b9 0x16444f64387801e 0x305636086b69827) (w 0x2e6260bc6230d6d 0x96a60cc5470c4e 0x1b742ff4c1b8522 0x92415281468bff))))))))) (q (q (q (q (q (q (q (q (w 0x35c08d4c1d848a 0x308606780b0983f 0xf3a611c1c50425 0x34416643e987d2) (w 0x7e43854c2581ba 0x62c342818683f3 0x30a606c8068984f 0x42608484c10a4d)) (q (w 0x30ae10b8261049d 0x1bca20ac415094d 0x223a616c447043e 0x26c645d88a51362) (w 0x102407181d51275 0x8a40064c2f8d52 0x199a619c2271863 0x1b2c4e24c35841a))) (q (q (w 0x30e631786b6986f 0x1b144f48aaf0d8a 0x108c061870a9877 0x30e5bc85250a4e) (w 0x1b845bcc20b0699 0xd3c0888022987b 0x15ba088c6e1187a 0x30fe2c88c3d82c2)) (q (w 0x31062f083130d39 0x1a7434c830513e1 0x3a405f8b5a9887 0x1a6a24dc49b0926) (w 0x137c56189f10606 0x112422544df9886 0xfdc06e80228897 0x145405584a696b7)))) (q (q (q (w 0x174c1728708988b 0x1f9a623c68b0d1e 0xbfc01146f98df2 0x89416442ff85fa) (w 0xa6434347e78602 0x83432f4c498b36 0x1fac4048a889897 0x12aa3f5cabf097e)) (q (w 0x42c5464c4d815e 0x2a82628c9fd189f 0x1e942164aa18b96 0x315605782ce98a7) (w 0xe7262bc6db13ed 0x4042934c5986d2 0x91c01e8abc98b7 0x317e1e684a498bb))) (q (q (w 0x2b62630c2db0d19 0x17242df4c638522 0x2d5c12d4c65876a 0x7cc0fc4b5784ae) (w 0x131c1b9845083f3 0x31a6264868e98cf 0x176434c42ed85da 0x31b61b3839c98d7)) (q (w 0x63a637c4f113f9 0x1f4a573c19115ce 0x7bc38a47d382aa 0x31ce092814698e3) (w 0x303251ac2231469 0x6e41a14c0d84ee 0x12fc3454343836a 0x183e37c860e98eb))))) (q (q (q (q (w 0x1a8237cc15b04a9 0x49c0a34c778602 0x1fe65ff87f898f3 0x1a3263dc12f02d9) (w 0x13d44fa4c7d85c2 0xc9c37e89fc93eb 0x15c132823a98ff 0x2e162c48b849903)) (q (w 0x320e1118c5d04ad 0x1492642c22b04a9 0x5fa643c4f10966 0x1cbc3a28093140a) (w 0xb4c02582448e8b 0x32261968b42940b 0x1a72645c28904a9 0x10c49c4c8d85f6))) (q (q (w 0x31b62098c6c9273 0x2e215ac1e50569 0x152c59c40b98362 0x30fe30e8c3e9673) (w 0x181251fc53d147d 0x8643ba460584ee 0x5e35180168eeb 0x148a647c2350a45)) (q (w 0x5d43ad45238d46 0x30b63348c2c8eb7 0x1396272801f09d1 0x13a6318802d0c65) (w 0x5a318c22f1005 0x1a8c6474017846a 0x148e0ba85228c67 0x1d6a401c57d1771)))) (q (q (q (w 0xf64345475b846a 0x323e0f4802e9773 0x240a009c013031d 0x18ac35b4c918fd6) (w 0x146c31486b49927 0x325e06c831a992b 0x1bb264cc15f04a9 0x13aa3d4c10b0f52)) (q (w 0x12b425280d107e6 0xebc1fc43818702 0x12dc47243ad875a 0xdc21d7c3d911aa) (w 0x2c264dc26b063a 0x742754c9d8086 0x2e1e5c3868a993f 0xf42650c261146d))) (q (q (w 0x87442f4ca387d6 0x10143064ca590c2 0x1aac353849303ba 0x2faa306c9a50f06) (w 0x2ac0244ca79406 0x5740c64ca98106 0x2a3c5018c609957 0x32be23c8c6c995b)) (q (w 0x94a512c15f1449 0x1002658c32d043a 0x59c01744018816 0x32ce041800c8817) (w 0x1ad265ac59d0ccd 0x30b43da4cb78c3e 0x2d7e5af805a985b 0xb3a009c59d0025)))))) (q (q (q (q (q (w 0x12dc3454cb9814e 0x327607b8c9c9977 0x3265ec62f0d79 0x21412e4cbf8462) (w 0x26562cb89949983 0xf3a661c5950add 0x1572662c41306ce 0x2eea663c1550b06)) (q (w 0x36c1224bbb8dae 0x310662086989993 0x136426d8b7d1739 0x332e30986b6973b) (w 0x17142df81e70351 0xa3c01e87fa999b 0x333e11780071322 0xea2668c1e902d9))) (q (q (w 0x3272211c3890846 0x268c2528cd381a2 0x335e20b8cd5895a 0x19d266ccadb0c81) (w 0x336e33989299252 0x92a66ec5e10b81 0xc5a66fc1cd0396 0x9b433b4ce181ba)) (q (w 0x247c19388b699c7 0x1adc647825c99cb 0x1a6c0e5824899cf 0x134c0114ce996fa) (w 0x6e417944d789ae 0x21442c0890099d7 0x137e36c84de99db 0xbde17c82f70045)))) (q (q (q (w 0xba0d1c1a3005d 0x1adc310861f178a 0x277434c42f98d9e 0x5041214bc58d3a) (w 0x268640489a099df 0x2a4e3008a931475 0x21ea678c15b0019 0x209a679c28504e6)) (q (w 0x33ce679882b04da 0x33d650484890b41 0x6d461780c517a9 0x2f3419e89431462) (w 0xbac3bf880d1036 0x26261848988818b 0x226a5e6c4b70931 0x58c12c4bd59962))) (q (q (w 0xcce303833284b3 0xd341a7820715f9 0x17640d546078556 0xb2c0ef82310422) (w 0x71c01180d1184a 0x133c059421187ee 0xb2457180f10466 0xab401181c1059a)) (q (w 0x8441a8834d01ae 0x14a2078c3f70dae 0x2cfc234421193c6 0x18b4317802e8a53) (w 0x2bf62cb857293c7 0x51a617c80915e5 0x33de55e806b003a 0x33e6111828b1931))))) (q (q (q (q (w 0x84a314c6290d79 0x33ee0c7818d0386 0x1df267ec0db00d5 0x268616d83711342) (w 0x1d1c15e84af1765 0x33fe184811a9767 0x962018c03100ed 0x2b7203bc2230516)) (q (w 0xa2c56c4d0183f6 0xf346664d038446 0x186436786ba9a0b 0x21c2b584689a0f) (w 0x1cfc3864d098a3a 0x342e04284688e7f 0x962082c10513c9 0xe642ba49e58522))) (q (q (w 0x343e64785709a1b 0x2cbc688cd0d0019 0x344e6088cc113c6 0x96a4f1c08713c5) (w 0x12c43d44d1580fa 0x165c1c889349a2f 0x1c7e38f82bc9a33 0x278c5688be70a51)) (q (w 0x3302294c6bd197a 0x342c11786bd0ad6 0x18bc55b45298a52 0x346e35b85290a36) (w 0x8bc017816b1981 0x344c2338b389a3b 0x3442233c16b04ba 0x5ac233866f045a)))) (q (q (q (w 0x2adc28e851b1a3a 0x119e28d8d1b0d66 0x2dfc42846b38a52 0x2c440df81aa96ff) (w 0x344607c822b05a2 0x11a257ec39315f9 0x5141254d1380f6 0x347604184689a37)) (q (w 0x1af268fc66f048d 0x5046554d218c46 0x105455584aa9957 0xc442f2869a882b) (w 0x54c301855a9a47 0x149c07680929a4b 0x15fc33d4d278202 0xbfc65c4d2984fe))) (q (q (w 0x34ae28a802e9973 0x22244438abf1105 0x23ca696c87d1116 0x152c3384d2f897e) (w 0x34ce11886709a63 0x34d6481853d1201 0x247c4878a93122d 0x34e615282429a6f)) (q (w 0x241a677c2a519dd 0x18044804d3b8cea 0xa7c0324d3d9206 0x34be69788d680cb) (w 0x34fe4c482890485 0x1f3a6a0c53d0ab5 0x33405847cf8432 0x350e091889a8163))))))) (q (q (q (q (q (q (w 0x198a6a2c0171135 0x29845b84d478dca 0x24044818885181e 0x352e4858d4990a2) (w 0x4da6a6ccf30ced 0x202c48441378342 0x1d163a2881a9a9f 0x34c26a8c1fb1161)) (q (w 0xbac4364d538462 0x8418b4d559162 0x243ff4d57803e 0x1a323ffc37f0706) (w 0xfc0584d599016 0x12ac1d887fe8163 0x5543ed47ff8052 0x356e057800c8fb7))) (q (q (w 0x244a1aec59506b9 0x326aec9190c02 0x99c442406380c6 0xf40064d5f90da) (w 0x224413388769ac3 0x23cc5c289049ac7 0x1fbc462890310a2 0x359e11182469acb)) (q (w 0x219a6b4c3630019 0x219443588710fd6 0x247a6b5c87310de 0x213a6b6c91b0b96) (w 0x23d447b88830fb6 0x17ec4504d6f91f2 0x35b463e4d71913a 0x35b6453892510ee)))) (q (q (q (w 0x35ce234847d1271 0x247c48a87eb11fd 0x246c49288e311a2 0x244c5b8885a9237) (w 0x303a6bac919111e 0x9cc41a4d7794c2 0xbfc1244d79910a 0x35f61d883829af7)) (q (w 0x326bfc1630ae9 0x26241254d818092 0x1d1c4584d83828a 0x1cec42d4d859136) (w 0x218a39dc9131242 0x226a6c3c2e105b6 0x88c69f4d899002 0x227e544889e9a7f))) (q (q (w 0x9226c5c28b1acd 0x1aa6c6c0db01ba 0x363e1248243051a 0x2a144398a8910e1) (w 0x238c319886690e3 0x13440114d91912e 0x22f43d4884089a3 0x23fe47f88e310ee)) (q (w 0x30c26c9c123114d 0x1aa618c6711652 0x3656121824b0452 0x12742df841d0c71) (w 0x35ee1128d7a9b2f 0x17120a4c2310291 0x8940a44d99833e 0x366e53288a88293))))) (q (q (q (q (w 0x36764878601122d 0x36742fd85f51219 0x221418e88b09b3b 0x88c3384d9f9136) (w 0x223c138873a9b43 0xd4239dc92110b6 0xc8c45d4da395c6 0xfcc2524da5914a)) (q (w 0x226a1bec19306fa 0x6b40f54b45968a 0x36a6196889a9b4f 0x351a6d5c5771a75) (w 0xba6a3c61d040a 0x3e40584dad840a 0x226c56b88849b5f 0x352a6d9c76f1b63))) (q (q (w 0x32926a5c90b168a 0x36bc2554ab39566 0x2d2433b4ca5894a 0x153c0d185c09b5f) (w 0x36d617082be8347 0x21e260ac6131829 0x24226dbc893064e 0xec41bf4db99a5e)) (q (w 0x30c62a38c308763 0x338e4428ce31161 0x36ee4508a8510e5 0x6a62e1802d0351) (w 0x36f644e8b2b110d 0x17ec4458b2b1141 0x20645954dbf9b7a 0x370e09986709b83)))) (q (q (q (w 0x371644d89451109 0x37264d28dc79216 0x372e133827f104d 0x79c2e24dcd90da) (w 0x12fc47a4dcf8b7e 0x374e18e88aa9ba3 0x326eac4ff0949 0x214259cc02f1672)) (q (w 0x374c43f4d519aa2 0x22dc18e888a9ba7 0x1dc63b287709baf 0xd341a882a915c5) (w 0x32e06780ca9bb3 0x66235dc6130d75 0x66615f82bd03ae 0x6d632381b50c81))) (q (q (w 0x376e15d80e90145 0x90a6eec0cf1539 0x22da6efc2230516 0xf2c6024b1d963a) (w 0x36fe6df86a6980b 0x378644e83231165 0x229444c84bf112d 0x2d1e5a388a69bc7)) (q (w 0x22a26f2c0430019 0x1a9a6f3c8950646 0x224a58ecbeb163a 0x1a3c6c388611462) (w 0x2aee0aa8aba9127 0x37a63a38a03151d 0x2e8a653cca70e8d 0x2e9454e46c98d92)))))) (q (q (q (q (q (w 0xa9c0354a9d8956 0x244a6f5c2490486 0x21226e8c8d91ba2 0x1fea6f6c8c90fb6) (w 0xa3c6b386710256 0x643a34def8446 0x29f26f9cabb1be3 0x352253ecdcf180a)) (q (w 0x226c6fac885065a 0x226c319886c9bef 0x72412246339216 0x36ac23783b09bf3) (w 0x37ee69887fa8763 0x18e26fec59f1a85 0xba6ffc5bf1b9e 0x373c0174137826e))) (q (q (w 0x380e60c802e9c03 0x19611282f500c9 0x3522702c2250ce1 0x352644288b1064e) (w 0x2c02703c1a705a1 0xc9c4434e0985d6 0x33944454e0b9166 0x383610b888499cb)) (q (w 0x4da707c18503d5 0x102e118854b0816 0x384620c841d0ae9 0xb42709c2330ce1) (w 0x1a9a70ac02f015a 0x8c47034e179b3a 0x20246ac89089c0f 0x242c6ce86a71032)))) (q (q (q (w 0x386e3638ab89c33 0x38764428a6710a1 0x30165d28c051c01 0x222645a89fd1111) (w 0x15d2700cd2f0d1d 0x9c44234e1f83c2 0x73a497c92f04da 0x19d2707c19b1c1e)) (q (w 0x27f44424e218aee 0x38964d28e239162 0x1aac4448a4f19c9 0x38a617f82c89c4f) (w 0x15d60f281e70ae9 0x36b41a84e2b8356 0x1a9c30088889b5b 0x145c70d802e9113))) (q (q (w 0x38b64048e008a2f 0x3522717c6a71032 0x242c23e8ae3069e 0xb0c342867f0aee) (w 0x301428b8a9f0ce2 0xd941b184ab174a 0x36ac2c6859b0762 0x15dc6fb451789fe)) (q (w 0x7c5984df79216 0x11bc6d54b318706 0x16640048b311c63 0xec41b185171b56) (w 0x2cc610283508a2f 0x38ce16481df0699 0x5240e781e31c3d 0x66c2d086710586))))) (q (q (q (q (w 0x383c1698e188293 0x5242ca81ff09d2 0xd841bc837b0046 0x3824458414986ca) (w 0x2424482890310da 0x242a0ffc8191012 0x7fe0ff83619c4e 0x13b454f8671044a)) (q (w 0x36ac0a48bb686f3 0x145c2768365180a 0xd8c25580a7174a 0x17d448241498762) (w 0x34bc2fa8a7686f7 0x12fc43f45f59206 0x17d44844bb79106 0x5246a7890b120a))) (q (q (w 0x145c2768365180a 0x144c27f83b106c6 0x1416282802e8293 0x34aa28bc41d0c6d) (w 0x11bc3ff45f58a22 0xec41b18dab0bea 0xb0c61041498292 0x1a842558ba50ce2)) (q (w 0x1ffc0a484a48fff 0xec4004836306ca 0x8c40ce82d08293 0x35f422d814886cb) (w 0x25c20a4c14907e6 0x1b5c50943b18606 0x25c617b82cc88b7 0x243c44581551a6d)))) (q (q (q (w 0x16641c14a1390ae 0x35f62c983829a6f 0xd9459e82331ad1 0x20246c24d69895a) (w 0x6f47144e099032 0x21fa707cd7b044a 0x142270cc84b02aa 0x10ac45f45098a6a)) (q (w 0x2ccc5a34e1f91aa 0x363e5be8d8e9c53 0x12b271aca3110d9 0x203a71bc02f015a) (w 0x2dc44414d659aca 0x327a71cc84f11ee 0xf240174c9f8042 0x1c543a981fc9c77))) (q (q (w 0x1d4e305871483fb 0x38f61e586150b7d 0x134271fcc6d08d1 0x185c5cc44cd899a) (w 0xece1d9853889a3 0x133406e83eb09d5 0x2cf416584ad09ae 0x8a5ccc0af12ca)) (q (w 0x129c25280a70786 0x16fc20d8dfe9c83 0x31526ffc3cd06da 0x25ac5cb4c558466) (w 0x390e0aa8b71042e 0x391645f84bf1185 0x233a723c36d0019 0x135c2534e459c8a)))))))) (q (q (q (q (q (q (q (w 0x2afe3f78abe9c93 0x382a725cd9d0d51 0x1aac3538ce50bf6 0xb3c62a8cbe99cb) (w 0xcce1998708997f 0x393613e82871049 0x393e17082190575 0x5f672484d702f9)) (q (w 0x340203cc0790019 0x131c3844d0185b6 0x2dbc32044c78992 0x2342264c91711ee) (w 0xa144114b6f8856 0x1bc04942838506 0x394617d869e9c93 0x31e2605c2ed1815))) (q (q (w 0xbc46344c79837a 0x1fde2a687f685e3 0x1a82634c45716c5 0xca46054e5396fa) (w 0x39561198b989817 0x17a62a782310bd1 0x395e28a81a5005d 0x8cc5cc89c705a2)) (q (w 0x32e40114b99815e 0x134471b4cb9844a 0x13462a683cd1c7a 0x14e272cce550019) (w 0x1d1c4544e5b81aa 0x1d1c4594e5d912a 0x15346824e5f913a 0x8941214d058016)))) (q (q (q (w 0x1aa217ec2fd028a 0x115c63487090ea6 0x323a9c4f509ee 0x8b437c4c699732) (w 0x39860838b628df3 0x1be4731c6310019 0xb3a733c2911ccb 0xc0c0cf8d990cde)) (q (w 0x12764ad849d093e 0x61a734ca5b1c25 0x1aa735c29d028a 0xbdc1a84e6d800e) (w 0x33c20a845e9cdf 0x31ac34c89f11552 0x27c220ac4d5145a 0x291232ac6551cb6))) (q (q (w 0x1d1c41f4a2d8db2 0x912414c8291056 0x952554c0d301aa 0x2e746204e5b8446) (w 0x36560a28d94973b 0xc2c26a895b09b6 0x16ec65c4e71853a 0x1a4c0e745bb814e)) (q (w 0x89c0b981e5069a 0x81c7358d3f0486 0xc2c26c895b028a 0x9e443741cf853a) (w 0x81c1a64e6b9166 0x1a6a739c95b0d26 0x315273ac4d912ae 0x1e2a73bc00d033e))))) (q (q (q (q (w 0x256434e47078e0e 0x39ee2f084db1cf3 0x13f23c0c781181d 0x329422f44fd8652) (w 0xc045be83f507da 0x39f626a869d0d32 0x32070c0e1021d 0x1d1c44c405f80be)) (q (w 0x184c572410f915e 0x39fe03d800c9133 0x43a740cd2f1b09 0x391472e410f8a4e) (w 0x370c2e04e5d919e 0x16f462a4dc38a9e 0xf3460245bd815e 0x144c3264c058a9a))) (q (q (w 0x3a16058845e9d07 0x24222f4c5e90019 0x2aec4424e879d02 0x3a1a744c8511162) (w 0x318444d4e879012 0x38d44584e8b9162 0x223655d888c9d1b 0x1aea71ecb0d1c79)) (q (w 0x3a142534e8f8d82 0x38645a1887e9d0b 0xfac2564e91912e 0x3a5606783169d27) (w 0x1292446c88d1221 0x105c35e491187ee 0x21c444f8dba9d2f 0x227e64f84a690e3)))) (q (q (q (w 0x1ae266bc41b19ad 0xa431a4dbb8da2 0x105c7234e998056 0x5146ef4e478836) (w 0x1d326efc95b0d2a 0x9e4458474d9696 0x2ad274dc86d1697 0x42c41c4ab58392)) (q (w 0x105c1e8483991ee 0x318418e871e91ef 0x12b238fc21d05b6 0x3752630c4a519a6) (w 0x10dc4c44cd38a6a 0x236c30088e29d3b 0x3a7e69e890a8c03 0x396a750c4751b55))) (q (q (w 0x203452f8a3b029e 0x1d4e3a98aec9cb7 0x297c22981511725 0x1c243a9881b0f56) (w 0x173c63a85d108ae 0x1a3c16982450096 0xa541118e5b18ea 0x34bc74f8df50246)) (q (w 0x240c44d885111e6 0x166c2bb88d71216 0x24246d58ea11d06 0x240c5a28c0e82a3) (w 0x242c7408807134a 0x3a840a889091d06 0x35820a8ce311202 0x37bc33882570a9a)))))) (q (q (q (q (q (w 0x37123a9cb290446 0x108c69381fd03aa 0x1f2440d8b670302 0x1dbc37f87990e62) (w 0x1d9c3b487651012 0x5541378b430ec6 0x1d4c442832d043a 0xcdc1508b8d001e)) (q (w 0x2e320c0c8511136 0x361440987030986 0x36ac2bb81811162 0x34bc09188511136) (w 0x18f4462889b11e6 0x544500859b0b32 0xa3c3a941819b56 0x36ac23a818083fb))) (q (q (w 0x242c4848dab08de 0x24046d581511402 0x212c68088aa82a3 0x1bfe66c868a8303) (w 0x1cc62d084791b55 0xac0c280b11b15 0x31b41ce8991095a 0x15340068d0b010a)) (q (w 0x2ca42cf82230ce2 0x11e42d040859b56 0x6166d581510163 0x1d4e6d5867f0d71) (w 0x191c2968acd1161 0x37a416987ef0f92 0x1c1440e881f0856 0x37144798d2f0cfe)))) (q (q (q (w 0x15dc0428475110a 0x54448287531216 0x6142cf88c5054a 0x1fac50e40859b56) (w 0x167c46280851206 0x235c48585fb030a 0x36ac0a8889b120a 0x1562042c9090ea6)) (q (w 0x11bc04241858f26 0x7dc12b40859b56 0x54424285a08ab3 0x1da60428d431b56) (w 0x17ba3c9c5fb1215 0x3414732499187ee 0xa6423a8c9f1322 0x28066d5876902a2))) (q (q (w 0x105c0c381e30c71 0x4a46e1812f0b8a 0x11471f41298266 0x19c4094800d199a) (w 0x11f400a89911a0a 0x2b8c18c834e808b 0x4a623e84ad01a2 0xbc06e820106a9)) (q (w 0xfac68e8023183e 0x11f409483cb18da 0x2644682854f001a 0x316420d81a88253) (w 0x4be2a78c6108d2 0x21b44428ca11161 0x226c449880d0eca 0x36943bd41879566))))) (q (q (q (q (w 0x23f441f88bb10ea 0x61c45288e1124a 0x4bc636846900de 0x19fc23e80450252) (w 0x54464f89910d0a 0x36ac2cf84af010a 0x224c6e48806808b 0x14dc1a941299212)) (q (w 0x36ac26682070dc6 0x4a43c98904830f 0x21425781870253 0x1da4500804502a2) (w 0x1da450081290556 0x12bc04281511b56 0x23cc55f89028253 0x1a2c4078905118a))) (q (q (w 0x37f40c3cd4f1212 0x3a8404281511b56 0x32042c129095e 0x19c4636854f1a16) (w 0x1f74094cc5f094a 0x6a662f8dab0b3e 0x129c2528c6d1ae5 0x61a29bcdab0633)) (q (w 0x2140d441879b72 0x36ac3b4859f030e 0x14da042cea102a2 0x167c0a88187008a) (w 0x11d40428dab0ed2 0x36ac23787531b56 0x2165758180808b 0x1aa022c0451201)))) (q (q (q (w 0x277434e40418082 0x348c4ad8bc482a3 0x11439881818da6 0x10412141a99b56) (w 0x33d4020c1cb19be 0x8f418589f712b6 0x60422d86d70542 0x256c0a28d8e8397)) (q (w 0x2b2c52d84d909b6 0x114338867f173a 0x14de0d482231b56 0x256c23e8b7d1b29) (w 0x11418c84d909b6 0x17166d582a50b3e 0x73c4ad809719bd 0x116c36b89f71ce2))) (q (q (w 0xfb44884097854a 0x133c522869916fa 0x17140d441cf8daa 0x14de6a181a98a6e) (w 0x28b426786550d31 0x36ac2d086d30a6e 0x166448245c5808a 0x11422e2cdab0b8a)) (q (w 0x166c48246398e2e 0x18ca2e2cdab0b8a 0x17162e281a90c7a 0x1cc622d89af1ce5) (w 0x1dea3b4c4d90532 0x235c47988350646 0x22c444d886d1216 0x19fc56587690f27))))))) (q (q (q (q (q (q (w 0x17140d4804508fa 0x17166d584751b56 0x11f43c984d90e61 0x14dc2cf83190d0a) (w 0x17140d480451b56 0x26bc4b984a48a6f 0x10f22cfca45099e 0x12a429c83cb0766)) (q (w 0xc542f580cf01aa 0x19540e6859f1582 0x1b542678a450d32 0x36ac02281a90a6e) (w 0xece06784a68353 0x6a229bc6bf0d71 0x19fc24041a98ea6 0x1166d580450352))) (q (q (w 0x199a0d4c58310a1 0x35c1aa448187de 0x11434345c581ba 0x12061fb84808cab) (w 0x171624085c509d5 0xa84398c2ab1a85 0xdc2488c6550ea7 0x280638189dd84d6)) (q (w 0x350a00cc0191575 0x2afe1478a2d8532 0x22ac74889d90985 0x238c6e9884b105e) (w 0x6444249d991c2 0x24244288d851162 0x6415287928033 0x1a1c23e889b157e)))) (q (q (q (w 0x2ffc1b84019895e 0x22cc6f088371cbe 0x2274489891511ea 0x97c23e801906e3) (w 0x12bc02289110d0e 0x24464f78c0c8033 0x1e4a55fc47d0f25 0x226c0918acd855e)) (q (w 0x2df6302884095d7 0x91406d863100d5 0x25a41224c0f8446 0x316610a866b12d3) (w 0xb640ea84270e15 0x14b45828ad505ae 0x206c0868341142e 0x42c599877f0f8a))) (q (q (w 0x20d4500881283ab 0x24246c288b1110a 0x11f460784af1666 0x1b8464f8ce10d06) (w 0x1b843c9890b0032 0x23cc44d847d0032 0x109e1478c0e8033 0x280601f80cd00d5)) (q (w 0x265a599c0451331 0x1cc65998731008a 0x9146f781451d29 0x129c3388a011a3e) (w 0x11f423c83190446 0x91c6ab8ab4932f 0x265a55aca01048a 0x2afa00cc7310032))))) (q (q (q (q (w 0x21da00cc0190e62 0x3124cbc8bd16fa 0x9e13b8057004e 0x208a062c9d9112d) (w 0x1c0c47d88271576 0x1d1c40688130eca 0x2172599c4bf1162 0x2ccc45e88911be6)) (q (w 0x31444d8b33897e 0x97c14782a5054e 0x242400c873115d6 0x374423e8370818b) (w 0x314479437184be 0x66398801906e2 0xfac27589891991 0x341148671025e))) (q (q (w 0x6464f89911a0a 0x4a2062cb2908f2 0x61c06283190446 0x3982062c01908f2) (w 0x285c29681b506e6 0x15ec02b86a908b2 0x1fbc4d287c90856 0x231441a886d0f56)) (q (w 0x203440788071022 0x11e448285fb1002 0x235c25f889b08fa 0x2424062890b0032) (w 0x1b9c32a40c59202 0x31600c88f3018a 0xa941538b3313b1 0x18ca097c25f051e)))) (q (q (q (w 0x23cc44d812f159a 0x1d4c1b889090ea6 0x1ae200cc019018a 0x4be00c80c58d8e) (w 0x22ac6e989dd10fd 0x14b42158baa830f 0x24140dac8350216 0x20443e488f31162)) (q (w 0x4bc23e8d2f1b0a 0x204c3818c9a825f 0x2e3c097890886e3 0x99441540198032) (w 0x11d400c412f84c2 0x195614786868033 0x2092157c2af0d0d 0x1a1a398c12f04d6))) (q (q (w 0x15f442448018d96 0x15ec42b49d99196 0x6424ecc9d90b06 0x2ffc47d49dd8692) (w 0x14dc00c48fb8e8e 0x199c208843a959b 0x27c434d81c50823 0x2bae26c84db12b6)) (q (w 0x1b4c02284791596 0xecc4f84b338032 0x2ccc2678a450d32 0x1e4a599c0190da6) (w 0xaac7394b7d959a 0x18cc22d84d9135e 0x2b34599801916fa 0x11e450d8d4a96fb)))))) (q (q (q (q (q (w 0x1145be8a4b0396 0x2df600c8b33159a 0x2df450482af1a85 0x62157cacd008a) (w 0xc52157c2af1596 0x1a640e6859f0766 0xece26781cf148a 0xabc32a8a2d0d0d)) (q (w 0x2b3400c80450766 0x1b5436b8792808b 0xabe5668019008a 0x13d449f43b388fa) (w 0x111c293824f00e6 0x42c10e826b175a 0x22dc41d89171116 0x34d447c890f11ba))) (q (q (w 0x1f2440d87651032 0x1ce6ce8ad5103e 0x2b5440f87c90369 0x1cc47981b59162) (w 0x226c4858d9d1c52 0x1b5c5998acd084e 0x6434a84af0daa 0x11623e83b3008a)) (q (w 0xc62039c3ed0bd5 0xdac2a843b388f2 0x359c3388141084f 0xecc14782231bde) (w 0xabc25384a51402 0x32bc2344045808a 0x11623e8044855f 0x10f21d9cacd1215)))) (q (q (q (w 0x12a429c84850796 0x2b042f080cf01aa 0x133c0e78a450d32 0x20b206acbbb0daa) (w 0x230c45488650ef6 0x2eec55f41cf9bce 0x2ccc02280d5159a 0x377c094443d8032)) (q (w 0x4a65ce822303fa 0x6d2223cb331209 0x12bc23e89010bf6 0x111c47983b30632) (w 0x35421e84790252 0x640228bbb1666 0xcc0cc40199136 0x180c0ac8d40808b))) (q (q (w 0x4a6081852681ab 0xfa20acc1cd16b5 0xb0c6ee419986c6 0xb0e19b8730836b) (w 0x2ed21b1c2b31c51 0x152c52443b382d6 0x10f61138cee87d3 0x36ea223c2191b69)) (q (w 0x18ac2f445398a1e 0x17a62898cd48b3f 0x4da29ec53d1a49 0x8470741378462) (w 0x148e11a85228c07 0x33a21c3c583070d 0x1a5c07847318042 0x1a5e0148d1081e3))))) (q (q (q (q (w 0x39ca49fc2751c85 0x133c5754a2d82b2 0x1d6e351875a948b 0x8a524c6a31c4d) (w 0x2b0c5e245bb8b76 0x330236cc6d91a46 0x110c5e64acd845e 0x1f6e2be87da95d7)) (q (w 0x5a078c0f115f1 0xedc6234b338a42 0x2df63518d4296b7 0x752013c2eb004d) (w 0x16422941d5866e 0x27ce21a89f280b3 0x30825cec5f311b5 0x197a023c4ab008e))) (q (q (w 0x20d21f8c66507e2 0x2e82387c8b10e1e 0x295c62c4ba18216 0x295e4d388090f6a) (w 0x72a5e6c6bf1881 0x5445204097812e 0x6340f0817282a3 0x1b3c35c41cb8322)) (q (w 0x2d5610e8b549483 0x2c4459e8c970091 0x255c3a740498466 0x1b4c62184d909b6) (w 0x2c4664f89908e9f 0x167c2a683cd0b8d 0x38da2cfc62b034a 0x146472c8bff879a)))) (q (q (q (w 0x303e0568e070052 0x167c11980af17a5 0x3086607802f0b3f 0x2932620ce750d31) (w 0x41c2934a4d8456 0x386410b8b96988f 0x3166425827510fe 0xdd264bc5190d71)) (q (w 0x191a008c0110e0e 0x2914621470783f2 0x1c1e2158706948b 0x7ce19281f30681) (w 0xb32192cb3d0355 0x29c53d4ca18942 0xe02657c2ff0046 0x29f46ff8dcf1b2e))) (q (q (w 0x26444ba4a7d879a 0xf1c17f49758bde 0x31dc2ef85ba9983 0x16ee1808e7712b6) (w 0x2bc2de8cc10959 0x21442be8d489983 0x332648089051216 0x2312666c241059d)) (q (w 0x240447989091922 0x109c3384c91920a 0x32213c2c50956 0x17cc56e4cd59c82) (w 0x2424481857d03f6 0x2b7648088b110a2 0x2a4a66cc6c7130d 0x166c4e14a939c32)))))))))) (q (q (q (q (q (q (w 0x1c5c37649c38dc2 0x5ee0bd868e8e2f 0xb1a650cca11b31 0x2d62163cc05093a) (w 0xf3416385e10d26 0xb1e1188233001a 0xa64592854f1cc5 0x19c224ec22b153e)) (q (w 0xf1c62642c7858e 0x31021e3c69512ae 0xb1e1638b599cf6 0x271c1678e570b79) (w 0x19bc4a680af078e 0xb1e48482c716b2 0x33921e3c3f50705 0x16f663a8807134a))) (q (q (w 0xc6a4a6c1cd12e9 0x16f44cb431b839a 0xc6c16482150456 0x13b42fa80a7034a) (w 0x17245888c5f0956 0x1a2447983cd14fa 0x16f60f1818e8637 0xb1c23e831b1529)) (q (w 0x5360e4814c8637 0xc6c2a6854f18d1 0x72646b82c70d12 0x2ca459285bb18d1) (w 0x255a0e4c1c9044a 0xb1e3ff86a10786 0xc6e5328ded118d 0x153e29589e115d9)))) (q (q (q (w 0x210a2d9c2610b65 0x1aa2134c26104d2 0x24044818a3f14c2 0x1ffe1158c988b77) (w 0x214452788150471 0x23cc4828903118a 0x11024bac8b11436 0x1106252841f09b2)) (q (w 0xb3c33f84a11595 0x340ad813519f6 0x11041e0836b12ae 0x542348087005e) (w 0x2a7c115847d08f2 0x29320adc2990ffe 0x265e232836919e2 0x1ffc4cb85f502b5))) (q (q (w 0x309a0adca9f0532 0x180c57b877902e6 0x22401482cd06ca 0x11e400a8d7308d2) (w 0x15ec2dd417388fa 0x241444288c5064e 0x16ee6ce89011162 0x255c035838502e5)) (q (w 0x136426d895b0b76 0x11e423e8e690632 0x42c215854e82e7 0x24144818835118a) (w 0x11a22ddc8b111e6 0x1fb41c2872f1c92 0xa042158239030a 0x20d4462800f0216))))) (q (q (q (q (w 0x22c4479890510a2 0x36744808d351436 0x16ee27685ba830b 0x11f4274815b030a) (w 0x39a423c890b1202 0x16ec0b9415b8392 0x332423c890108fa 0x56e0e4890b02b6)) (q (w 0x129a0b9cc9111ad 0xb320c2c4ad1946 0x12fc18d45bb8356 0x231a18dca131aea) (w 0x276448788530b12 0x214e23c81728ef3 0x1e4a0adc1c902b6 0x6423e84631396))) (q (q (w 0x16cc43341c982b6 0x10ac3f849d99156 0x23146e287f18216 0x24142fd88351162) (w 0x231c3f8883693c3 0x27844598dbd121e 0x640e484ed1216 0x56e479815b08fa)) (q (w 0x21fa0e4c1cf1129 0x73e455882f04d6 0x18120adc47902b5 0x85c0134605842e) (w 0x220c419886b064e 0x9e46a88af11fa 0x1fc64448e0b0d55 0x21b2444c6d31891)))) (q (q (q (w 0x38d440687ab181a 0x22c448484bf106a 0x222423e88d7112b 0x1ffc2fa490f82b6) (w 0x243c47949e18532 0x14b41d187a2921f 0x158445883290216 0x204452f87c90ab6)) (q (w 0x242441a868f101a 0xca635384f70d52 0xca407784fd115d 0x202440c86a70d52) (w 0x240424689090d1e 0x1944169818f029e 0x107c25782450be2 0xf042178e4100d6))) (q (q (w 0x32bc006801f07ae 0x243c62e81450282 0x11a4043802f07f6 0x14ec52d899713c2) (w 0x18f46248a9f093a 0xa643ff822b0b36 0x56c444847d002a 0xca644a88f281df)) (q (w 0x21b21d1c6d31489 0x10be44288350c0a 0x72a24ec9111461 0x8c45f041cb8296) (w 0x10be21788b089fb 0x11f41d180271212 0x1e02013c8d70b36 0x9c0ad455b864e)))))) (q (q (q (w 0x3304006402781de 0x8945928b290ce2 0x2ca45928c688c0b 0x9ac2ad4651844a) (w 0x22ec44789190216 0x156e48988fd107e 0x1fc23c0cd730959 0x13b47008807134a)) (q (w 0x914169855b0f02 0x7c1b5836900d6 0x5140a08caf0aa2 0x19c43288e69157a) (w 0x9c11282a508fa 0x56c2cd83a301de 0x1272013c4791216 0x160c5b840ef897e))) (w 0x1d3c19488d68747 0x3332194c47d02b6 0x320c6f78c791402 0x1276112847d051e))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,222655534088210),(8,2804229396314603192329),(9,72845197051658138817970329),(11,1008898684031033397),(12,9187514498682141180090),(13,224855228514332),(19,5152348602988588162650580528357545),(24,1252030385236402197),(32,586847658626514359212085313688),(34,52178243255081260601996605983754985491),(35,579425459737739601644292096158),(36,5111719399413081460958434528772243),(38,93090424327064095132295193),(41,93091900048575593386844185),(44,12544200348022960726045),(47,873797844385079445),(49,959373385405841557),(50,959372836052836505),(51,7859182271295569412253),(57,1080994218401947820),(59,1040432131384615062),(60,873798943896707223),(66,38884219222964518018771058982474383419),(75,76473745605122327703986357),(84,873801142920011931),(88,1121528264248836264),(92,1342132618984276011),(96,23576414872910430543740949),(97,58488567355925535639224927048329166878),(98,140204444623070),(101,1153027619828244635),(106,13208350699117684908079),(111,1252017190694215701),(112,10625756950164750401559),(113,210015244001311),(114,140203504918735),(119,4612122914324849532953),(120,9335174019113236783272),(122,9445737374571684036767),(130,84627943612281336904228872),(132,12986944728738130567197),(134,792320012116377257676477235225),(135,7708187226882221954695279200141344),(136,75264524520494633602973855),(143,1315105519970877477),(145,1144037462735388731),(148,12986944728738600329247),(151,864774695164502069),(155,68311909709049317496742046),(157,13023694084103609974816),(164,129758010237125),(166,103915929796773),(168,9445881522748665856181),(172,15906611389),(173,628948804444717296769761444032),(178,101167352111267),(185,76171182126845790267277512),(187,115759333264081156944863273),(188,111228554611142606174617697),(189,37782326334113491792052244),(190,67103463621890688830242968),(192,1139547611097424053),(194,8634076146023695663258),(195,6490896017780346056247993675767833),(201,13624737989),(204,119860593516741),(209,8781713157804248031390),(212,92366024007753),(215,1342130966160039973),(217,792374714829109685930913316909),(218,103915862605979),(228,4543754985268990668103268610777160),(229,4706088536082561941140490478174344),(231,7822284278447064383545),(233,131957099847791),(234,69788161491722037755608981719759650841),(236,96717644530288697490612249),(237,28685426399223074159847799650728386870546503237655),(249,96718234826095758131191840),(250,105557210390581),(251,106664910143639),(252,34155032438498081972142108),(254,1121525512113922216),(255,628949711139100004545482621022),(264,38387453493361539474391072),(284,911158025127196119508502192169),(286,1153060607526183069),(300,8523224525002509721750),(308,810740296265965623),(321,756688308402659385),(333,1153058409375260825),(343,1121522765952278678),(346,102266125508775),(353,810731500172943415),(355,626468994840678915864614363282),(371,1531292598890307604),(374,1711436583582310429),(375,1711436585461260333),(376,1711436583582212125),(377,22971952030670855738851356),(379,112163139592379),(380,140203907621057),(382,842274297536159913),(383,112162871140533),(396,75264118773204650772988086),(397,17979777313957379137943460226670084196353598438662179438370871),(402,70729060331475776753123482),(404,5152348602988588162650580528357556),(409,38387490431875784340914204),(410,23576414949485369715179550),(417,11806407135271382786080),(419,9482495752530923241638),(430,5050909321196418182810300444950690),(432,115461787800179096952422494),(433,1144019870682701883),(434,102815948365978),(440,115154796441196758221381657),(444,628949711139100023239931855035),(445,131949919068267),(446,999919527222878402),(448,9298167941526634266821),(451,99135717566478937183559705),(464,106389051217826614434390085),(465,108203546810445823239184425),(467,77380144857966264442429647),(469,6653437518339196773096183984103449),(470,71334740848004541286244489),(471,1008926177526521949),(472,1139513521807401114),(473,1040440927611838622),(475,1711436585461309485),(478,7343049350197241128486661276581930),(483,130306356609221),(492,981901275388715101),(500,1071983718196240547),(504,633898146676441619514552549552),(511,3099395315892465532956),(512,123159329726664),(515,1765480878152605755),(516,210015244378174),(517,8523323606392395554974),(518,1008921229187940551),(520,633898146602654643219580125360),(522,1153060609002791125),(529,99135754595091017147949064),(531,4746653366171562758122145647517858),(535,58035154767076534862487637),(542,1121499673456353443),(544,42041703734330007618564846565887377606),(547,11585118260682169860122),(549,218259165700130),(555,1711436584387567645),(557,1139547610761879745),(563,140203236516023),(576,9445818460807668277424),(589,57491017589530227767376192838092308498),(590,9187433414644978852008),(609,792320013149539043741066928153),(611,1747465381138309164),(612,7464521016093097188125774514569320),(614,123709890977964),(616,72846488553452171605598395),(619,121510733455532),(623,139104395993275),(625,1153060608600088769),(626,1135030266232520916),(628,1144046262788374758),(638,15772115107),(642,1013432526403387566),(644,17114603741),(651,9372026984762365960366),(657,1080933733517140009),(660,140203236507831),(667,140204713124062),(668,140202833617055),(670,13208350699117684842537),(679,38387342839920344382963744),(684,873799495062012066),(687,1531274456545533971),(698,1040455772025512107),(707,136347026006057),(711,1085498367583994057),(719,1148547112294113455),(726,1646616),(729,11437274093764252966934),(733,70729097265496320885670042),(734,72241877839982844467003528),(738,42540407629094653052096358730520002736),(746,1139534415615500477),(752,139104127639708),(755,138554573168874),(756,1148538315060330682),(758,138554371817629),(762,14967070894),(767,139103993340097),(768,9371999948312939389012),(769,102816485318804),(770,1058467972921122997),(771,77380439929292655326363817),(774,68623971425746554798507030023783464990),(775,38085258972482823352860702),(788,140203504943311),(792,12349530259),(793,1144046259231162536),(796,3615976216347537866802),(801,15101321390),(802,2040033),(804,111225344855152483302449200),(806,140203907686622),(810,1153058409375260853),(822,237501088940082),(840,309517654397557389162696843289),(843,8634080632029593223327),(850,8744621485983115149468),(857,17114652855),(861,1153061708514549982),(868,140204444491995),(876,139104395993269),(885,213859441066002),(886,12544200348022960726041),(887,216058464321554),(888,216059135492124),(889,218257487577106),(890,220456510832658),(891,220457182003228),(892,101167352062115),(893,229256563753020),(894,115757045584086491657052185),(895,37783101322573159686963280),(896,106691873031597623897301040),(897,3547457),(898,38388006954229444257472567),(899,500914421684384457403976454189630320001052),(900,213310356422684),(901,2878034374362090684444),(902,217708402933788),(903,93094372344644627551658034),(904,222656205258780),(905,227055728476210),(906,213860246470686),(907,29622077164319029198209049),(908,217708537167902),(909,231453774987314),(910,235302065684530),(911,4612172442925231693850),(913,3252501),(916,153387106943006),(917,2547993),(919,3449113),(920,9445872475962764271764),(921,3186971),(922,3219739),(925,9298276032313254281340),(926,14056842373115293614154),(927,161083554103324),(930,521343162078902474647345499092058512760840),(931,1711436584052072507),(932,3186987),(933,12765570287955625025562),(934,1346600480524247074),(935,1139547611097424059),(937,9372067508909923319993),(939,3416373),(940,3449141),(941,69822948220969),(943,3547445),(944,1139547611097522360),(946,3449143),(948,76473745564589929782501545),(949,3547447),(950,3383611),(951,3416379),(952,2580791),(953,16643850296),(954,37782289553216984526004249),(955,187475256262750),(956,1080990367829262441),(957,29319587364915352709799961),(960,9187478468234713809078),(961,3383643),(963,8892389116999288766630),(964,3252549),(966,3187015),(968,3252551),(969,76775054641742661075501208),(971,3449161),(972,3481929),(973,3187019),(974,3219787),(975,63478344985927296229721284363619360796),(980,240188780772708477731258933273),(981,3449173),(983,1535781355110703154),(985,3416411),(986,229254751731762),(988,3514715),(990,8892375605650046607528),(991,8892199941622327484576),(996,3514721),(997,3219821),(998,581901641568073349944506171554),(999,11585118262331840045082),(1001,127243501266566929411661865),(1002,3481959),(1003,3383659),(1004,3416427),(1005,13208377722364716572713),(1006,13020618931),(1009,96717644530287597978984473),(1010,9187518980837935972488),(1011,139100771754154),(1013,37783101309059611555962953),(1015,3481969),(1016,115461049885357061880930398),(1018,1071985919098699949),(1019,1058466322244468931),(1020,115154353575221052337217577),(1021,6789217068525479542932),(1022,66528037240873),(1023,842274297670394025),(1024,1148554809747972280),(1025,34156102471260893316792361),(1026,119855156830301),(1028,3416445),(1029,131957099831405),(1034,3137905),(1035,819738699427684393),(1044,114857250887196314448920600),(1052,8634085116382598930465),(1054,986394981894971547),(1065,76171514195262914229436628),(1080,114856808354489731648561244),(1092,1139547611097129129),(1094,767597786244073872459924201513),(1097,14020390289414376366172),(1100,140203907703003),(1103,76170591776986187913601178),(1126,1253448),(1147,1076488967493869762),(1149,314474552489432264189546004505),(1151,42207532650866908676726060060144009298),(1165,5152356033651507408396471364026494),(1171,112161730027669),(1172,136355549855865),(1173,864791196093849657),(1174,6715371514092491055158),(1175,864791195288543289),(1176,8121098343),(1177,6789217068525546659988),(1178,8560329690579088072873),(1179,66528037625912),(1180,100065961246871),(1181,215509513912350),(1182,140203236507855),(1183,314469112581547954985826164777),(1184,8338914723447854104771),(1185,1711436585125814325),(1186,1720444884026351671),(1187,106115422920858),(1188,3383607),(1189,210472778962622732014591377426),(1190,9298240007367009214618),(1191,1062978719374139562),(1192,17114652879),(1193,8781708649255677542556),(1194,13020651699),(1195,139101912670395),(1196,1139541013624758459),(1197,139103053766828),(1198,3137877),(1199,1878051627853299732),(1200,15772475570),(1201,93695551328666912121307177),(1202,999920078253678739),(1203,17114710175),(1204,841856053016797543022994301010),(1205,2941239),(1206,2231330007005962436526535677984806),(1207,140204713124081),(1208,918840439406411930),(1209,140754468577483),(1210,4868357728522011920548206658568286),(1211,1148554810352320734),(1212,3121515),(1213,1085496718316355754),(1214,132507192058014),(1215,1121523314097201315),(1216,1071985917487964323),(1217,1148549312122773662),(1218,2711877),(1219,1153058409979224233),(1220,112163139592373),(1221,3383655),(1222,11363757331797856657444),(1223,1153060608667033781),(1224,1135039063399309484),(1225,179775386009630),(1226,1040455772226789542),(1228,1121528813937238197),(1229,38387453335714659312222246),(1230,227806659927713056307292815380),(1231,1153058409375342775),(1232,309514329630070912962005499929),(1233,140202431004822),(1234,3383679),(1235,3416405),(1236,1711436585125978189),(1237,227806659927695040259314450457),(1238,3514709),(1239,139101912703165),(1240,6288170956947120013103123057229862),(1241,77380144655277889508679840),(1242,120409812099222),(1243,106115154485398),(1244,1720444883154198590),(1245,272378244514564317867667767337),(1246,1153058409375342773),(1247,139104395894977),(1248,140754603090151),(1249,136905372475561),(1250,1153058409308233897),(1251,129207314800794),(1252,169881123831858),(1253,136901480063126),(1254,102816686727318),(1255,139100771754138),(1256,9445818439364708212896),(1257,227057674731582),(1258,1139516821147672730),(1259,15975731583900333834272),(1260,767586904509735764204760522774),(1261,1153060609002537121),(1262,636371305011517603738155253896),(1263,131956831412335),(1264,9187482971833334423721),(1265,1148549312122642583),(1266,8523265057399156056214),(1267,1153061707843354831),(1268,140754603008207),(1269,103366643867802),(1270,8781695141208057634985),(1271,3121493),(1272,139104396091548),(1273,77380587593332631518388400),(1274,1720444883556900943),(1275,1153060607593291957),(1276,986391134678106259),(1277,8781713157803040268458),(1278,1720444882952658999),(1279,9445818439364506886304),(1280,116558635663509),(1281,3137917),(1282,828761849184362517),(1283,1071985919501590726),(1284,1153058409375244441),(1285,1085495069049110735),(1286,8120705079),(1287,9335137974922719461545),(1288,9445602263833278406807),(1290,1153060607593291933),(1291,14094897809208430526543),(1292,77380144830941916288123055),(1293,131954818482281),(1294,2039904),(1295,819747501359243321),(1296,113261980008599),(1297,1067481769648562348),(1298,869295345343258793),(1299,1085495069048692899),(1300,70126220762173494508462216),(1301,70126220802705891154796680),(1302,76473302842732160753270953),(1303,14093884489946221781051),(1304,1711436584052072501),(1305,8120606745),(1306,136901480063142),(1307,93694149362606511313272854),(1308,77378373745326066475860128),(1309,13208440772759567261734),(1310,111225344864161882050404425),(1311,13208440772759567261766),(1312,140203907596481),(1313,70730351788226115544768659),(1315,1044962120432017571),(1316,115461271264300344905031774),(1317,1153058409375244457),(1319,1720444884228071518),(1320,111225344864161882050142249),(1321,66525352886313),(1322,12986944728738600329241),(1323,1032497610029993780726429556818),(1324,8120705049),(1326,1071986469458731210),(1327,3449191),(1329,38386863053415099488682022),(1330,12987016787982040137801),(1331,108202919607636519910039593),(1332,93090424309049696622772249),(1333,6936804533563573993620),(1334,103366643867818),(1335,12765845008632473411666),(1336,3121505),(1337,4612122919274463854624),(1338,209465488818270),(1339,4686036005156035477596),(1340,210564866080828),(1341,103366643851418),(1342,345768760341903387336607094880214223323331),(1343,3121511),(1344,71939794188730202527850650),(1345,801725406000603159),(1346,1711436584052023349),(1347,71335294344902343942168755),(1348,1711436585461702748),(1349,140204712902849),(1350,1724931989905834016),(1351,1720444884026400827),(1352,15168086163),(1353,4300321496928024387048369763893332),(1354,15168192699),(1355,103366643605651),(1356,7121289985950198530201),(1357,8523395668385687912600),(1358,8117553791813754970268),(1359,15168135351),(1360,37783101309053563436679236),(1361,1148557009912447198),(1362,11363464597822077575204),(1363,2039892),(1364,828761849185181853),(1365,128656686538949),(1366,990912328102289565),(1367,140754602803374),(1368,77380144857966263704068272),(1369,102266796671027),(1370,5111692164732180307130734076977304),(1371,140202699505838),(1372,140754603090095),(1373,11437445232199628939305),(1374,64079857656643871470452882),(1375,76775977033000537600508084),(1376,923343489412317364),(1377,139103322218668),(1378,139103053717676),(1379,1891580569482674205),(1380,9445872488058130366619),(1381,1153060607727730907),(1382,12282282131),(1383,131957302050973),(1384,127005875265686),(1385,14094177265709348806750),(1386,14094177263506634424379),(1387,11585127268431583174682),(1388,1040432681274720425),(1389,3121521),(1390,623992510446646171757288718396),(1391,77379517465977184025034904),(1392,616564265563520617660997206168),(1393,123156108107928),(1394,17114710235),(1395,70124486750212318741995656),(1396,8560118005450527875111),(1397,12765709898993914953754),(1398,1720444883825385566),(1399,13208364209916567019555),(1400,1008928922883293336),(1401,1711436585126076507),(1402,103366643736739),(1403,12080996517),(1404,1139547610761666747),(1405,13288783967),(1406,1071983718397452454),(1407,11437553315291949621270),(1408,1711436585461702716),(1409,11363613216609780801565),(1410,1720444883153936415),(1411,1720444883153903647),(1412,1711436584387518493),(1413,8781690632659420176586),(1414,132507057873052),(1415,77380144799411771899748512),(1416,9298240007367345021140),(1417,1062978720179642575),(1418,1153060609002922172),(1419,77380587593311189900656816),(1420,9298082356639026282652),(1421,76170591772478738653487284),(1422,115461271246285942704291899),(1423,1040434330609311913),(1424,1071984270166769859),(1425,66527433236505),(1426,15772180658),(1427,15168086179),(1428,15772065955),(1429,1720444882952609847),(1430,7464521014883285708631071437627416),(1431,15504007314),(1432,9445818439364976697504),(1433,756674562896650293),(1434,127008828309650),(1435,1085496718383702214),(1436,71939609590682877617750162),(1437,819747501359702073),(1438,102816283992218),(1439,17114587310),(1440,9150593986731625611357),(1441,11437260581316170539046),(1442,105565599555647),(1443,9371810782839703584831),(1444,864790095776915513),(1445,105561236906037),(1446,8154307660125851435165),(1447,158884530847772),(1448,22971951954095916701679640),(1449,210563054059570),(1450,4685914399168258334775),(1451,8486331036854822174870),(1453,14316384837784073633851),(1454,1153058409979633848),(1455,19949194638162829280190482),(1456,124806919282838),(1457,38386272807148185243189276),(1458,136894902345749),(1459,114859537981652103437107245),(1460,8265136760400524181693),(1461,38387564200849228897681481),(1462,102762273745468080341295129),(1463,9371846778646742966353),(1464,108203546810446375008264233),(1465,12544222869319833788441),(1466,101167352135833),(1467,9445872513348911407301),(1468,9445818439364976771245),(1469,170980635459634),(1470,1008908583193346175),(1471,109962438058089),(1472,119855291048031),(1473,1745016),(1474,911162256478263255050549272617),(1475,4612172461069388365874),(1476,8855473106448706035808),(1477,871582328814331690534245572632),(1478,2039832),(1479,140204444467393),(1480,12986944728738130665545),(1481,213860716535842),(1482,1004406083547381919),(1483,93696436785893249061896230),(1484,1135036313412001939),(1485,93090424349583742737989661),(1486,8634031051746929598548),(1487,2031672),(1488,14056855885013754322969),(1489,140754602959067),(1490,120960977551519),(1491,99135754491495030840434713),(1492,8781690616714286678185),(1493,2039880),(1494,1896074272699867186),(1495,12987629356146645254236),(1496,1531274456948449300),(1497,63144699026110621330755484294800957490),(1498,127006949097630),(1499,8265096208206829166646),(1500,14020507397294648033377),(1501,1139547610694770881),(1502,216059739791394),(1503,8855473082259450224692),(1504,1139516821147631786),(1505,4132561623149539852316),(1506,1153060609002799285),(1507,16710795288),(1508,111613786210450),(1509,7018179244842098949553750698319954),(1510,9408979025202566103221),(1511,2804103279580172009500),(1512,29017651170518961221894172),(1513,1058448728716075162),(1514,11437819065053292576790),(1515,1139539913106489500),(1516,8781690634857772146863),(1517,1058466322579734674),(1518,99136086609449551277662233),(1519,104575662488404121520398365),(1521,129205636882578),(1522,15168102547),(1523,127006948999314),(1524,92367097372725),(1525,1720444882952659003),(1526,14020088499305101877301),(1527,37782510954696409239478325),(1528,8781708649256550097071),(1529,1445724206037213237),(1530,153386972708892),(1531,636378258511961931172651204800),(1532,14020088499304699224117),(1533,1711436583985127484),(1534,208922041360492),(1535,71032583243129772234465454),(1536,1076486766054400162),(1537,106115422937241),(1538,1062978719441445059),(1539,218259971137554),(1540,140204713058526),(1541,7707630123939681408462028938928172),(1543,77078319217912082282799263),(1544,100617260679327),(1545,8892402627248079167657),(1546,140204713058539),(1547,140754603040999),(1548,1062978720179380399),(1549,869295344739205270),(1550,75262569062031781549850772),(1551,1008927823371681944),(1552,9408974513905283481787),(1553,1080969476370210990),(1554,121508585619613),(1556,851279295821291666),(1557,11437274093764252966950),(1558,126045163851019115077058615),(1559,1878069771338784859),(1560,129208120000693),(1561,13020602547),(1562,77380144848956864553558185),(1563,1148554809680863401),(1564,140754603008175),(1565,140204712976577),(1566,8781695141208057569449),(1567,1085494518957334697),(1569,1153060609002799291),(1570,120960977199251),(1571,12986944728738600034329),(1573,77380144857966264442167465),(1574,990912328102273171),(1575,14130642861308592529433),(1576,38386973864503722820165657),(1577,14462751801482010001480),(1578,986391685037899923),(1579,1139543211641413813),(1580,6288071918720998303148382148370485),(1581,12986944728738600050713),(1583,1058467972988494019),(1584,999919527357005975),(1585,1040437629077045417),(1586,1071985919097937995),(1587,12544348966810664149065),(1588,9298217479471589974178),(1589,1153060609002922204),(1590,126457461932231),(1591,14093884482799194873911),(1592,14351918205854382628894),(1593,94569275646117),(1594,1711436585126076501),(1595,1139540462862295221),(1596,11476992165),(1597,819753550150434983),(1598,1711436585125765173),(1599,38386863053417298511962137),(1600,93090424327065194845323289),(1601,7822248250201748045976),(1602,102816686727334),(1603,12987079853770187432016),(1604,11437553315291949621286),(1605,869295345544609958),(1606,1153060607593291963),(1607,131405465313438),(1609,140754603040943),(1610,140754603040975),(1611,140754602909855),(1613,96718677692073663307112473),(1614,102265051635863),(1615,1135030266232471725),(1616,4787230566592721604279566922522794),(1618,990912328102264981),(1619,4686035996358868475963),(1620,986386185600532627),(1621,70126220762172394527023240),(1622,4686036005156035239995),(1624,11437553315291882373142),(1625,106663500832919),(1626,77380144848943669944123561),(1627,1153061708514443471),(1628,8080592741425252499626),(1629,1711436585126027349),(1630,140203236507823),(1631,8080547705979137245338),(1633,9187550532427431878822),(1634,119860459299015),(1635,108202661326181395658629161),(1636,76775645036653102706901160),(1637,140754603090155),(1639,9187302806956243468435),(1640,1076460377775333538),(1641,141302345457866),(1642,67103500542395485674291346),(1643,9408915959963302092986),(1644,1148554810351853737),(1645,16108011641),(1646,9335124487216131555484),(1649,105565331071080),(1650,945862965659049147835735859294),(1651,77380661222655999551455382),(1653,32946032777861764011687964),(1654,126455112474729),(1657,864791194214801465),(1659,4300326452619072284963998948040850),(1660,100617462079657),(1661,594281343638898662748470952072),(1662,995412076083191954),(1663,67706967192911531851628696),(1665,127005875413161),(1666,8707921669112951423148),(1667,1148550411634589889),(1668,9408915964908688171167),(1669,122059079737491),(1670,1071983720075387046),(1671,72241878051680066983215262),(1673,122059079491731),(1674,828762947891486873),(1675,240188780735814989583839830041),(1676,8523301092793580413097),(1677,6936804533563641110676),(1678,122059079540883),(1679,1022418282630906004),(1680,140203505017054),(1681,1153060609002479789),(1683,871594416043363449824990142472),(1684,544992184660041753),(1685,122610245025966),(1686,7464521016093318657190533075542070),(1687,123159530414173),(1688,15503605923),(1689,15168135331),(1690,15705358435),(1691,9187564044324886380741),(1692,9187325324955051434148),(1693,2031720),(1694,128658296529007),(1695,918840439138066596),(1697,1144037463138140328),(1698,1008908582387703861),(1699,72846488535439421625344175),(1702,864791194214801512),(1703,138554573144173),(1704,105564391481393),(1705,15503679651),(1706,105565196886077),(1708,1711499815500619836),(1709,986394983572717723),(1710,9298212981914779746415),(1711,100067638714425),(1712,106663500767381),(1713,9371765743541136859193),(1714,943382854118721789998654283884),(1715,828762948898160788),(1716,8191340765359881167002),(1717,4868357730336286183775276769452084),(1718,940911205944674543591455359102),(1719,7261696920056801952941164018335840),(1720,8855473085557985108026),(1721,1121518366294982811),(1722,7261726630617744612908877915062376),(1723,1616862092395864126),(1724,100065759666233),(1725,918837140468826260),(1726,9187528014428355788997),(1727,8781690634857772146857),(1728,7158138430403755819156),(1729,61662338072320388646641812),(1730,1711473424000327772),(1731,864790092890742843),(1732,1711470125062791260),(1734,995395035397914781),(1736,76775644937549720843518036),(1737,9371954898027645567102),(1741,871570241031947129382702383168),(1743,105565600006207),(1744,15168102581),(1745,77379517465979383048265880),(1747,589330187723269991831885365410),(1748,102263104725047),(1749,2031849),(1750,77380144713827433913254046),(1751,864790095776915560),(1752,11585393047884370771994),(1753,15385422327068538404890),(1755,7084387493899240202298),(1756,138553499222109),(1759,115461271246282647860666462),(1760,1873567270283206711),(1763,1720514708115996782),(1765,819738703185780789),(1766,819754098429468729),(1767,1062978719843958959),(1768,9298194964223439454301),(1769,7822284278442500808763),(1770,123709823869130),(1771,8855301946572114747451),(1772,77379517465979383048380571),(1773,52177918696913520918137652931048202258),(1777,9298167936026860560442),(1778,106663500800151),(1780,4686036005154961498171),(1781,616558219569349973360910762130),(1783,1121496924677275796),(1784,1400688209763508283),(1787,76775423671220618162258088),(1788,6789217068525815111828),(1789,8523224523902998085780),(1791,5152326321881675633144492010799299),(1792,1711491017931202620),(1793,8707921675710759395486),(1794,15168135349),(1795,129205166956698),(1796,1724984222882439260),(1797,8486367065098930667583),(1798,12214247475),(1800,1040455773703495846),(1801,15168135315),(1802,8080601748624305930410),(1803,14094393464882962882654),(1805,140204444623023),(1806,108205576227017358930927714),(1807,8265096218101628436561),(1808,1908857),(1809,1720480622986649694),(1810,1860092211435135070),(1813,70730683861140239514165410),(1814,1878124204143910972),(1815,67707667889932366168965180),(1816,1908949),(1817,77378373745328265700458671),(1819,8191340770308690239662),(1820,7261682061752244839678396177637472),(1821,986399931912011934),(1822,8892389113699948421276),(1826,9298167936027800084552),(1827,8818561594561559543954),(1829,14094393464882962882622),(1830,810731503931039785),(1831,11585118262331840045098),(1832,9445872506202152771771),(1833,1139540462862434485),(1834,1135029166586421395),(1838,940910600448620948668271771720),(1841,106664977424546),(1842,106664977424553),(1843,106665581404329),(1844,128658297020563),(1845,8486367063999016386617),(1846,954852741670437013),(1847,9445651806178696888480),(1852,9445872506752915439803),(1854,1153060607526346933),(1855,106663500783767),(1856,14020534418896909189245),(1858,67103500542409780936261790),(1859,15385719587739394375866),(1860,11437846116895210397755),(1861,1711473424000327788),(1862,1711473423597674588),(1863,1148557009375551710),(1865,999920628009640090),(1867,140202632405195),(1868,1080995317913796767),(1869,105565196853305),(1870,8892344068356080902325),(1871,139653682085999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x391443e8c511059 0x3144411455b9186 0xe842284651908a 0x1f245cb8cc70cd6) (w 0x207c3d5876514be 0x22144fe81551036 0x23cc50f84bf0ca2 0x374462786aa8f47)) (q (w 0x1e8c47a8e0b106e 0x31522adc8b10ab6 0x27f40d2882113ae 0xbc006810b064e) (w 0x22ac417887f039e 0x2424485855b11aa 0x181427685110a2a 0x56c3a784fd164a))) (q (q (w 0x127411286710a76 0x156e23e80270652 0x160c53383271aed 0x233c6ae8919111e) (w 0x181648988bb10b6 0x20e441b83a3104d 0x12fc32885270216 0x213c2c18e388ca3)) (q (w 0xe8c43f47a391ea 0x194446c88db1096 0xda43c043a38f46 0x78c107436986d6) (w 0xfbc328c6670cba 0x32e4341868507ee 0x15440958135157a 0x1d3c18c8c9f06d2)))) (q (q (q (w 0x39a424e82250ce2 0x22c41d188c48257 0x206c40f8a5f0f92 0x181409584ed0fe2) (w 0x127411286710a76 0x156c23e80270652 0x9e485815b0e9e 0x2fc2095c2d30df5)) (q (w 0x15341e685f50c2e 0xe8e25f8e8c8653 0x972013c479004d 0x9c55f449d8cde) (w 0x6423189ca8aa3 0x3a1c40c455b804e 0x156e2ad85508c0b 0x13b4485860515a5))) (q (q (w 0x15440c080270032 0x43a013c55b02b6 0x43e25f88290216 0x1b84106859b0ccd) (w 0xfdc20f87f709d2 0x1da427583ef07e6 0xe5425684a5014e 0x1be4017800d0792)) (q (w 0x21c31889e10ffe 0x56e0138295139a 0x3c636b80f11919 0x2b8c1a986e110a5) (w 0x2c940f081e505a2 0x2a7c098800d02de 0xa545ba8c850c62 0x9c0ad80f10456))))) (q (q (q (q (w 0x116c5168c8c82b7 0x12b21f9c2ab0dae 0x13ac274c0a717b6 0x31a41b48dfe8aa3) (w 0xe040ad83191622 0x156c2cd81ca8ab7 0x327c27e847d002a 0x56c15584790632)) (q (w 0x25c20e5c02707e6 0x2b471b81ab07d6 0x1712302c02b0052 0x5cc370820d0b36) (w 0xfcc0ad83190396 0x72e01382ab08f2 0x242425f8a771215 0x253c2e385c90be2))) (q (q (w 0x2e64006854d079a 0x13f4479802f034a 0x13b41f988d70b8b 0x185e01385150a22) (w 0x5ca37cc26514d1 0x11e40e589c30c2e 0x156a0e5c02707e6 0x11e44e181730c2e)) (q (w 0xfcc0e582f5087a 0x9c07881cb804e 0x10f62a8831887e7 0x15461f984fd0ab5) (w 0x13b428885150b89 0x15461f988d70aa2 0x10f42ed84d10019 0x3221ecb9909fa)))) (q (q (q (w 0x10f41948b9909fa 0x11e41f9815b0aa2 0x10f61f981730653 0x12b41ca81b51b59) (w 0x307c04482af08d2 0x19c400686e10c0a 0x22623e800d06d2 0x157451f815510a9)) (q (w 0x3804442880d14be 0x15dc4808d351216 0xe141ce841b0cba 0xbdc0ac8d7307de) (w 0x1b8416482d105a6 0x8c433881351212 0x72c73480890016 0x56c18c8c9f0652))) (q (q (w 0x226013843d07e6 0xc6c46c8a9311b5 0x1f246b78d751a5a 0x207440f8a5f0fde) (w 0x1de448d8e171036 0xabe717890a836b 0x7ac16485f105a6 0x19c410281a10262)) (q (w 0xb3218cc231005e 0x79c15782d31b46 0x1a1471942af8be2 0x1a141a6431b884e) (w 0x2ac218dc31b0582 0xc6c60f8e6f07ee 0x81415781eb07e2 0x242418c81710bea)))))) (q (q (q (q (q (w 0x1b8423e85150a22 0xca404484ed036a 0x56c01381cb07e6 0x56e30088d88113) (w 0x17ba044c4790111 0x2c4454e801f003a 0x15340b8c3cd14fa 0x18c40b2800d164a)) (q (w 0x81456f4165805e 0x11f40e5c02f036b 0x144414a81650dc2 0x2eec04480190a2a) (w 0x15c11f4165804e 0x14945b7891e83d7 0x20444d287c91b7e 0x2a1444d42af900e))) (q (q (w 0x235c48484bf055e 0x64276886d11e6 0x9c5dd81650112 0x184578834a8633) (w 0xabc34782d3048a 0x2c940068909097e 0x80459488f309da 0x8a40b8800c8637)) (q (w 0xe841c541718cde 0x55c577855d0c12 0x1bc4384878f1726 0x297c3e4845907c6) (w 0x206c40f84450f56 0x12fc6df888516aa 0x226c17282e31216 0xabc480868f0d16)))) (q (q (q (w 0x1fec0258909097e 0x19c418d853b0ef2 0xc64594847d02e2 0x235c01788f30ea6) (w 0x6428a851109da 0x9c5dd81650112 0x184578835282af 0x2c943fd8205001a)) (q (w 0x373c1fa8d3680c3 0x8a400683cd0fee 0x118401780610cde 0x350c1508b291332) (w 0x55c37089c308fa 0x22400c85150a22 0x11a030c479004e 0x11e34e830d00e6))) (q (q (w 0x71c1aa82ab0c65 0x2bc4023895b02b2 0x116c04b823d08fa 0x145401381730dae) (w 0x11e03080890032 0x145428882950395 0x1b8423e80890032 0x266204bc027008e)) (q (w 0x270c04b8d431bee 0x1840448027008e 0x144c29b402788f2 0x1860728172808f) (w 0xac4b38c0f1d31 0xbc2cf81728113 0x144c00c80470112 0x9c0238061004e))))) (q (q (q (q (w 0x660138513018a 0x9e6a78add1209 0x2ffa00cc4790031 0x32030c0290056) (w 0x1840568e551c0e 0x85c130817a80c3 0x1c6c10b886c8113 0x85c64040979036)) (q (w 0x34e0698354818b 0x25940d0819b19a9 0x6ec0e282c881cb 0x6a44804157841e) (w 0x5c616284aa82cb 0x27e20b2c1651189 0xf440b841738466 0x25c7254171899a))) (q (q (w 0x66e10b8b52812f 0x620d0c1df0591 0xa643ff401988ea 0x114c02b88348353) (w 0x15bc20d85708397 0x105c209856c83bf 0x15c4647856c847b 0xb8e14c8b1e855f)) (q (w 0x136c2f0819f1941 0xb9626c895712b6 0xc36481837b1215 0x15bc0b3812d1c29) (w 0xec431b835c8633 0x256c172836d0942 0xca65218b2e8637 0x15c21bdcd0f1671)))) (q (q (q (w 0x18da1c2c59502c2 0xe562b8856d03d2 0x21b2030c0611c05 0x38ec22043a19c1a) (w 0x8cc4aa8e47072e 0x13641c186710462 0x8ce00c802d0056 0x2a7c1188be71ae5)) (q (w 0x129c59783838ce2 0xc6c1ca43f392ca 0x25541c18be71ad2 0x2a7c3388a430462) (w 0xb964ad84d905ca 0x136417285470651 0x2a5c597823285cb 0xb941cd846908f2))) (q (q (w 0x641f984d912ae 0x13ac7158c248467 0x345f3836d07d6 0x184172cd33193e) (w 0x2cbc1c083f31622 0xc6e00c82331caa 0x2cbc18d8b1305c9 0x8cc72a8b110702)) (q (w 0x3232119c01907e6 0x1b5c4e242e58dae 0x2502194c0f10637 0x2c6c1664383872e) (w 0x323c0d580ad1c0a 0x16342b8856d0c3a 0xfce3a78c9f0032 0x395403084e91619))))))) (q (q (q (q (q (q (w 0x2b45e482ae80c3 0x1982213c4a5094e 0x13ac0f083f707de 0x12b430e80a70ade) (w 0x109c1f983671c6e 0x642c68061001a 0xfc2053c74f1caa 0xbc1c882050c3a)) (q (w 0x109c64f8605055e 0x642c68061001a 0x29c370874f1caa 0x39545978a0b1aa6) (w 0x64119858d0e9e 0x29e7498a4280c3 0x8ce1e586251301 0x13ac0d580dd18a9))) (q (q (w 0x7c58c4391993e 0x10f658d84a687e7 0x29e05780a712c9 0x5b2030c47500c1) (w 0x2a7c63d4441953e 0x10742b685950ce2 0x640168e110832 0x13fc030444580c2)) (q (w 0x7940f3856e8943 0x201c4d28360899b 0x78c0f0856e86c3 0x24245fe8ba489a3) (w 0xb42274cd4f06ce 0x15464aa8325864a 0x292440c880909d2 0xbc05686971216)))) (q (q (q (w 0x13a6222806109da 0x13a4266817317cd 0x13a62228019072a 0x182024c0fb0091) (w 0x2e645f3455b8a2a 0x64274855b055e 0x2f9c15744e9888a 0xd861b0868c8ab7)) (q (w 0xde4030455d9212 0xf344a68cbe86f3 0x189c0d285c70946 0xde4282859f9832) (w 0xde600c844500c2 0xb44169822b06c1 0x341b684a3059a 0x184276857502e6))) (q (q (w 0xe6454a43618032 0x64222802f06c2 0xd8434b81fe86c3 0x353c2f381491212) (w 0x13a4702806109da 0x5242b287f683ff 0xf345d28b110b7e 0xbc0568049001a)) (q (w 0x13a41bc81ff0b3e 0x64702844500c2 0x12aa024c0191aa6 0xfd46be41ff8786) (w 0x128c163836d06c3 0xb1e00c8e13093e 0xb344ad81ff12ad 0x2f9c2ba82c70762))))) (q (q (q (q (w 0x384c2ad800d005e 0x18428a801900c2 0x1266998049088a 0x7fe20c841d0ad9) (w 0x16340ff80090ab5 0xbc2668172858f 0x16340ff82c7001a 0x6403080490a2a)) (q (w 0xb1c5138d2a858f 0x64024858d03fe 0x5cc2ad404980c2 0x1840ff802f099a) (w 0xfe21bcc019058f 0xeb41bf84ff087e 0x179c0a682ab031e 0xb2424f84a305ee))) (q (q (w 0x8c4205816705a2 0x12470283790016 0xbc26684d1055e 0x53600c806103fe) (w 0xdb425183c312e1 0xe0c0178be70aea 0x359470041678012 0x2bc16582d306f3)) (q (w 0x24240b38955001a 0x12403084a11216 0x5246a785930b2a 0x354c00c814d0bce) (w 0x12400c83290032 0x7fc2cf802e829b 0x16542208e1082cf 0x167c0178bbb0b3e)))) (q (q (q (w 0x1240a68bbb02ce 0xba0b3c01900c2 0x642cf81670466 0x1240a68bbb00c2) (w 0x1a9a024c0610a2a 0x1634163414d94f2 0xba0b3c0190092 0x7fc0b38233944e)) (q (w 0x6403080490b1a 0x59e01485508093 0x12603085150091 0x145c0f381730019) (w 0xeb60f28172858f 0xb1c0178573001a 0x152c2a480610a22 0xb1e00c80490a8e))) (q (q (w 0xec6485830d12e9 0xb1e0308461058d 0x255c1fac9731899 0x1572205c6d5099e) (w 0x13b4169840b1a9e 0x18400c80490a8e 0x19bc59780af0596 0x5c220cc0190092)) (q (w 0x102c1f98173167a 0x2bc16580af199e 0x1842808419165e 0x16542a385490cde) (w 0x6402482c70ac6 0x18427683b082e3 0x164c02485950a8e 0x1d942d941738032)))))) (q (q (q (q (q (w 0xb1c0b881728763 0x242c1bc890882e3 0xb2c19482d31a9e 0x16542c98b2f015e) (w 0x1242a3866f058e 0x5c625081710032 0x187423083ad0ae5 0x18459780af064a)) (q (w 0x1242a3854b0cde 0x1860b880190b1a 0x59a0b8c6e1133d 0x152c2a38061015a) (w 0x12600c80490a92 0xe5c2b640618d92 0x2a8c1c841678c5a 0x12b431683cb0782))) (q (q (w 0x1c0578965005e 0x2be00c8049197a 0x341c18aa30701 0xbc02480190c5a) (w 0x2bc00c8049197a 0x1840578b2f00c2 0x18600c8d530032 0x8c4017862f0631)) (q (w 0x144c03040af8a96 0x327c2dd40618092 0xc9411284a7087a 0x5ce05685190052) (w 0x348436486bf1aa6 0x18428c8c97171e 0x1fea030c0190092 0xd840a4423199ee)))) (q (q (q (w 0xd9c15741498032 0xa6456c42c7847a 0xc963138c3c8633 0x117a194c6cb192d) (w 0x39f434e8b771852 0xa9417e436189aa 0xbc64785bc85fb 0x226175808886f3)) (q (w 0x208a1b6c66f06d9 0x8b4698439184ea 0xeb630c8976872f 0x19c21e0ca651189) (w 0x1b1c5ae440b8a92 0x10f61b38b208833 0x15ca220c10b1069 0x59c71b444582c2))) (q (q (w 0x7c64e41678a92 0x127e63083d1030a 0x2a62250c4d508bd 0x64c0b341138226) (w 0xba0b3ccbd06fa 0x22121bec5490706 0x24221c1c85104e2 0x128e6a788091d16)) (q (w 0x241c266cd5f0cf1 0x14062c288c489d3 0x2ba282ccf30cf1 0x2be2538427015a) (w 0x18b41be898306f5 0xdf612f867886f7 0x6ec23480f30696 0xd9417b897117ce))))) (q (q (q (q (w 0xdec64b80ad0dd2 0x135c26984d5120e 0x18b40538b2f015e 0x11bc65e816715ca) (w 0x29e2358e310a26 0x84338822702f9 0xe64006847111ee 0x311407b8b2f136a)) (q (w 0x12942538193005e 0x2b94317862d0a26 0x19c411384e8815f 0x127c055800d15a2) (w 0x360a0b3c399030a 0x34ec2748a1b053a 0x59c23489e308ba 0xbc26b86b90dd2))) (q (q (w 0x18bc289862d09a6 0x1354237846b15ca 0x612053c0a7015e 0x152459780af8156) (w 0x18b4317802f014e 0x24f2053c51315ca 0x186457241678a26 0x144c69040a7814e)) (q (w 0x1a92053c0a702fb 0x11c40344193959e 0x33401f80e50fce 0xa425384a11d0a) (w 0xb428984a51556 0x1a437486b880d3 0x2b92034c51308de 0x1a603480e58c42)))) (q (q (q (w 0x3a14115834714d9 0x1ae449c8c8f03ce 0x1a4234847115ca 0x129c01680291556) (w 0x29c28984a518da 0xd1e2f9890080d3 0x11a407b8e97005d 0x144c2528c6d094e)) (q (w 0x2312034c069014e 0x9e443243658afe 0x19e4735857f1152 0x2834443437b8cea) (w 0x109e33a83651166 0x82610481450321 0xdea250c92b0cf1 0x290449444d3814e))) (q (q (w 0x11bc28980a709d3 0x37e46b344d389a6 0x19e4213825f0446 0x1a422e84d309ae) (w 0x29c23784e9014e 0x1af2034cb830a26 0x15fc46544279d32 0x11ac034445d8af2)) (q (w 0x134e146825680d3 0x19d226bc62b0d79 0x29e053890108ba 0x2e0c053889900d1) (w 0xf841ee852480d3 0x1a62368068814f 0xf762d789791ab1 0x6121f0cdcd0cf1)))))))) (q (q (q (q (q (q (q (w 0x22c2209c41306ce 0x20d44288d510fc6 0x20d222ec90511e6 0x104c25644e99466) (w 0x154667686768a33 0xd422adc431005d 0x64c34c455d983e 0x387c46e41938d3a)) (q (w 0x15962cb84448ac7 0x19e22bac3651201 0x1654192458584f2 0xb6c3fc459f8a8e) (w 0x16ee136892c8b5f 0x16f6442826d1161 0x32f448045c58cf2 0x39448289310a26))) (q (q (w 0x17be3158ae481cb 0x20243b782db1765 0x39607289068beb 0x144c0348cbd0031) (w 0x1404483460181ca 0x2142304c9050a03 0x1c2a2c3c9050b0e 0x5740ef461786e6)) (q (w 0x42c41641df8a96 0x88c03e84d28c3b 0x134e0fc833a80fb 0x1ba2313c54b0ff5) (w 0x18ae35e86b90c32 0x5b2319c0a3057d 0x1b3c35d4697825a 0x1af45fb86b88d4b)))) (q (q (q (w 0xedc2638b5a8d77 0x131e7358678876f 0x26d403f8a8b0a09 0xbc05684ad0826) (w 0x26d404385130c02 0xbc05684ad0826 0x1812209c6010a26 0x614253800b193e)) (q (w 0x1a4315802f015a 0x612302c5130c02 0xbc05681730016 0x104c30286350d9e) (w 0x144c0348ae50d72 0x1fc28241738c02 0x1b140178399136a 0x144c60486350d72))) (q (q (w 0x1282209c60115ca 0x2ac2b38be7164e 0x104c24f81851346 0x1ae43628173005e) (w 0x2b942898c090c6a 0x2b345f344138c02 0x278c68489a315a2 0x302431a84130943)) (q (w 0x144c300802f15ca 0x241428086748827 0xd2c0c189948a03 0xf8412f8b3b0496) (w 0x13ac06e80db0cf2 0x3dc24f84a70786 0x26d459780f300fe 0x14041c98d1d0bd2))))) (q (q (q (q (w 0x104c034862b1a0e 0x5cc2898601005e 0x1b3c2e241738d66 0x1ae457281730c6a) (w 0x19d20c1c5130c02 0x1f41bd43e186ca 0xdf412b407d8916 0x1a403e838f0fba)) (q (w 0x2b940b986350d9e 0x60c04389a30d72 0x1f62898601005e 0x24a20b9c5131a42) (w 0x5cc03e85131d1e 0xdee03f8d4c8307 0x144c03e81830d75 0x327c4c88d048307))) (q (q (w 0x60c352892886fb 0x1f603e851302e6 0x2b920b9c9d910fd 0x187c494418399ae) (w 0x1f428986bd12a2 0xdc43a3407d920e 0x11e023807c86e3 0x643008167005d)) (q (w 0x2422209c06900fa 0x22c46a788850e3e 0x13ae6c68dea893f 0x292a042c08511c1) (w 0x53c12945678b2a 0x19fc25185710ec6 0x14641b489a300de 0xc7410e8099030a)))) (q (q (q (w 0x18444d88b1093e 0x221435c83290056 0x104c35e8619008e 0x1a403e80190a26) (w 0x144c20986bd0942 0x3484034807d0032 0x1f428980690032 0x1a66c38860808f)) (q (w 0x1f645b8a0d1115 0x11c2818535094d 0x105c2848dd4830b 0x2e8c02342538d7a) (w 0xda62e989a88653 0x104e42382871055 0xbc023850304a5 0x2b60728185015a))) (q (q (w 0x11dc5f38ad10a09 0xbc07b80ab1346 0x61402386d102ce 0x109c0c1802e8157) (w 0x11c36685030156 0x1c32055c0e5015a 0xca2056c5cf0ba2 0x140c2fa40ab8156)) (q (w 0x14e401740e5808e 0x2ae055890682cf 0x15e4671417d82fa 0x317c1ce4183913a) (w 0x140c4d184730a6a 0x24dc4894185808e 0x30840c1425384da 0x60e02386d10d86)))))) (q (q (q (q (q (w 0xc7451b80e50ec5 0x9b41298183043a 0x11c361818500de 0x39602386d11162) (w 0x15e41bd85ef005d 0x1b440c280e5110e 0x2ac0be807d008e 0x1f602386d10d9a)) (q (w 0x135c6908a210309 0x2ac03e80470a06 0xf2c669804680fb 0x241c19480ab00fa) (w 0x21604288dc80fb 0x11e023847500f9 0x242a03eca0d1109 0x9cc2d640ab808e))) (q (q (w 0x19e2072c8850cf2 0x11841ca417d84e6 0xcea0c1c0470a22 0x61617581fb17e6) (w 0x83a129c66f1afd 0xc7c0ec41a18342 0xebc48441d983de 0x262468d802283df)) (q (w 0x584100818e841f 0xca61fb84e6863f 0x52a1bdc44311cd 0x6360c7818d040e) (w 0x371a103c23d07a1 0x1654343439d861a 0x175c2a287b4884f 0x150c2eb421b8436)))) (q (q (q (w 0x23cc2218d16893f 0x23ca250c86d11ce 0x128e46b88e70962 0x265226bc4b5188d) (w 0xc9c2d9450382c6 0x141643588af1106 0x2202284c5690ce1 0x206a289c88309e2)) (q (w 0xec64fe83270762 0x21e228cc0bd19d5 0x2244447882711f6 0x286229cc88310f6) (w 0x12dc45544d189a2 0xb9c48445439176 0x2d1c1b18db68af3 0x12fc0c3882e86c7))) (q (q (w 0x1df416d8e2c830f 0x242425f81871156 0x287423a847d1bc6 0x61e2c6899900c2) (w 0x329c076840903b5 0x87457f89a50eda 0x14e447d8705100e 0xd8c50f82db0e8e)) (q (w 0x2102076c7651162 0x3b445e889106e2 0x3972076c9091136 0x229440b81d508f2) (w 0x361442d88bb124a 0x61c076880d1052 0x266423a847d00c2 0x31ba076ca1d0b1a))))) (q (q (q (q (w 0x61e08584f1151a 0x22ec447892511de 0x31c442641d5907e 0x13c427a84f70e12) (w 0x14b41a083df0686 0x1c0c176868b0a4e 0x207c41088090f92 0x31bc47341db9032)) (q (w 0x235c193810b03b6 0x287c23a81ef110a 0x22c423e883508fa 0x754485858d1332) (w 0x266450e80ed03de 0x3b62c6847d08ea 0x13c42938e250f81 0x756473810b1216))) (q (q (w 0x266445888f3106a 0x6042c6847d08ea 0x5440f741db81da 0x54625780470d8e) (w 0x128a176c797174d 0x11d40a880ed0302 0x2694637415188de 0xd0e5db888e8303)) (q (w 0x43435482d70665 0xd02199c77f1036 0x1d9438189b115d2 0xd0645d881b1042) (w 0x2cbc1cd8c45005d 0x63c66185730406 0xf344bd43718b1a 0x1d9419989191862)))) (q (q (q (w 0xdc40a782b5049e 0xd043548b070be2 0x9ac08584bd0982 0x23f445d88e1124a) (w 0x5410484af107e 0x26641b1847d08f2 0x1846f1821d19b2 0x1634237834303de)) (q (w 0x11d40a882a50ec2 0x54623a846f1a5e 0x82612c8463094d 0xcce3fd803d0461) (w 0xa3c3b084751b71 0x15b20a8c46f02a2 0x2e846c24341965e 0x9121a1c8b1106a))) (q (q (w 0x149c02587c30256 0x20d4473810b05ce 0xd0c11280611162 0x1d84237890908fa) (w 0x4ae2c6899902a2 0x38121a1c8391169 0x302c35643718a8e 0x124c1dc85a51162)) (q (w 0xdc447383430886 0x1e0c4d2806108fa 0x203434781b90f4e 0x1d8423789090f56) (w 0x16344cc847502a2 0x43c3cf82f28687 0xf7c0dc834308fa 0x149c292868b0d1e))))))) (q (q (q (q (q (q (w 0x26943e1880d158e 0x4ac3d389a70f56 0x5443b08909046a 0x242c2c6899908ea) (w 0x11bc46b8a1d0832 0x4ae5c0890a821f 0x2872179c4f11215 0x11bc20c80610256)) (q (w 0x28a4428410f821e 0x326c19f81ed110a 0x11e400a810b0986 0xc8c23a88f308fa) (w 0x1d1c409870305b6 0x11f441a858d02a2 0x2664458810f1136 0x242c3b089090b1a))) (q (q (w 0x3824569410f8832 0x1a8c23780ec8257 0x43c152828f0d12 0x239c0c3888481db) (w 0x20d20c3c8b1106a 0x22c20f6c10f054e 0x20443e485270216 0xb3c0dd81a0854f)) (q (w 0x125404c8d85044a 0x2a9a0d0c68f05a6 0x1ecc0d081bb8886 0x197421085250f86) (w 0xa9457985c90cbe 0x7b415386190d8e 0x16344cc8151021e 0x3b4485804711ce)))) (q (q (q (w 0xeb4076890a8343 0x11d447981a109da 0x157c10d86ea81db 0x6864d3845107c6) (w 0xcc3da85a715d5 0x175c0d0805b006a 0x11441f187b306de 0xdd201ac9a70886)) (q (w 0x127c3da41ed8006 0x7b402d82370342 0x1c943c587e1006a 0xf8c38486f70036) (w 0x1a2c22881b9018e 0x20244d3844317f6 0x35ec49382ca806b 0x33442b840c785fe))) (q (q (w 0x7b611183188343 0x43c0a8828f03b5 0x26dc0b4833282a3 0x76e11182a1146a) (w 0x1734378805508a5 0x1e3c3ce83bf170a 0xdcc1b78403071a 0x1fbc5d383a90926)) (q (w 0x1f1c3d587970f66 0x3c53287c50f86 0x20d4428842b09e2 0x286c2a988c51216) (w 0x11f423c85670c7a 0xca210dc4b10886 0x13c43d44237959e 0x12446084430962))))) (q (q (q (q (w 0x1134290882d0392 0x72646888651152 0x39145b989ef1461 0x11c35f88c1119e) (w 0x1134290882d0392 0x2cba153c8a910ca 0x3219fc56d1a26 0x1ee03f807b0466)) (q (w 0x2c521a1c2a5021d 0xa5412d43718db6 0x206c33487d2875b 0xf7e0aa86a91336) (w 0xf8e25884431355 0x1a6a109c1c70425 0x13c45f544198622 0x12f6085852c893f))) (q (q (w 0x13066498c95155d 0x31e412144c38d96 0x14e63c18bca89eb 0x13ac06d81271839) (w 0xb240e08ac50046 0x1a6c34e83f7044a 0x36c60e41c18602 0xfc39845a7803a)) (q (w 0x1c2d3802314f6 0x1a6c34e83f7044a 0x135402445cd8602 0x7062e681c089ab) (w 0x6f42d3806b1839 0x3322093c4eb024e 0x3414786710a92 0x67c0de819d0486)))) (q (q (q (w 0xb240938ac505fa 0x1b5c23e82250602 0x49e0e086d30d7e 0x31a0cecc790fcd) (w 0x6746f5801f003a 0x11bc1128301054a 0xb3c2dc8670818f 0x9140358a01159e)) (q (w 0x49c63b846f018e 0x1b4c23e82250602 0x180c60e40c78382 0x89418089cf007e) (w 0x912063c0c7000e 0x274c3e04127851e 0x67e5ce88dc833b 0x198c1b58433079d))) (q (q (w 0x235a0dec5c312a6 0x1bfa0e0c2d50e1e 0x2742121c42b0966 0x77435542fd8552) (w 0x110c5c341dd8d4e 0x1bcc1dd849a8603 0x30a1b5c21f0442 0x13c458380c383ba)) (q (w 0x10ce1468b748777 0x1e1a24dc6d11871 0x35146c944eb8a8e 0x38f42f089908b4f) (w 0x18942a38b130fea 0xf2c28884a501a2 0x12dc47645cd938e 0x164427545e991be)))))) (q (q (q (q (q (w 0x1dc415d45ef82c6 0x19841f385be8beb 0xf9e30885470bb6 0x26f2300c5b50ad9) (w 0x180e14e859513ba 0x18162c8820d0311 0x151c01782c70f99 0x18966bc86788c3f)) (q (w 0x18ae23483930915 0xe52331c113005d 0xe565f3856d1c8e 0x23ca352c5630a49) (w 0x1ace48586ad9702 0x1aee46184f111a1 0x1802361c4f111a9 0x18062a383ed198a))) (q (q (w 0x2bca364cd510c8d 0x1aa2374c4b30e7a 0x252a305c60b065e 0x11446338055009e) (w 0x46a37dc44305ce 0x27bc17346ff9552 0x234c2b18c868e0b 0x229a387c8e311aa)) (q (w 0x22f4448885d1576 0x1cc6569871f922a 0x181a37cc2170df1 0x2be436b80f10bbe) (w 0x29da2efc2fb05ca 0xfdc303473d89e2 0x139417d8af90dae 0x184359460780c2)))) (q (q (q (w 0x1d4e21584bc8e9f 0x2094435886310ca 0x1ae43a7476190e6 0x30e455b474f89da) (w 0x23fa3b4c9e90d72 0x1a6a3b8c8f10886 0x1ea46cd477d959e 0x1dfe37689a70f86)) (q (w 0x128641a84a11161 0x235c3a78607018e 0x1d3e03084e508fa 0x217c41384430f51) (w 0x2fd403a47879102 0x85c2d9855f0366 0x149c0858103104a 0x1f2438181091722))) (q (q (w 0x20843d587590eca 0xc9c4fe881b103e 0x22c43c381c90ee2 0x11f423c888911e6) (w 0x166c343825f12de 0x238c6278c6e80eb 0x2354469887f105e 0x11f44b780751156)) (q (w 0x8ac5e540759112 0x207c3e483c08393 0x11e4153455f920a 0x2dcc4d387c30ea6) (w 0x22f4478891f1082 0xa9c5c084a0854f 0x1b4c46b847d0d7e 0x139406386070e9e))))) (q (q (q (q (w 0xa9e4798061095e 0x21942448a551049 0x72442f45b394ca 0x1f043d989a513fa) (w 0x110c27885b30f86 0x21ac434886310ee 0x1a54153886710e6 0x181c3a786d30d7e)) (q (w 0x18425784e5018e 0x1a9c1718bbe8393 0x1f044d289fd10be 0x2412153c8730b66) (w 0xb8e462890116d6 0xa943738479084e 0x1acc35182a7018e 0xa9e35180611162))) (q (q (w 0x1a2c5fd85190929 0x20243d9890918ce 0x110c3e287c30f56 0x146453289048a33) (w 0xacc46286ad11ce 0x724172833700c2 0x2fea153c2a708f2 0x1eac4048579140a)) (q (w 0x10622d9c7c50f86 0x1a9446a44198082 0x1a5649a82588c0f 0x11841bc8445005d) (w 0x27f21bcc5110a2a 0xfc165419b8336 0x924338854d001a 0x8941648c79034e)))) (q (q (q (w 0x171c1f683ce834f 0x2dec5a142498b82 0x1b5434c42c9843a 0x1a9614b8d14888b) (w 0xba176c2ed0f89 0x4ec3a9450f8a1e 0x8e440a8a8e8277 0x153e278854e8d5b)) (q (w 0x1d4c085848f0a55 0x16c62e485b0891f 0x143a11cc5890471 0x2da434d450d8a1a) (w 0x34c535450f8d32 0xc2c4f885e50cae 0x22dc6278bea81a7 0x187630e88a88e9f))) (q (q (w 0x1ab23b8c9631099 0xc4c3be47878b12 0x1a74194869a8efb 0x1e2e36e869e8653) (w 0x4ee085826b0275 0x15b2380c7010ea5 0x8141a941a18342 0x19841a4865c8f1f)) (q (w 0x6d601481b48f3f 0xd5608c86e506a9 0x197a3d1c6cb0d6d 0xc520f0c1e903c2) (w 0xd1432881c9130e 0x120426e84e107de 0x1b4c34380dd0042 0x14cc23c8410862b))))))))) (q (q (q (q (q (q (q (q (w 0xc5401181c50cce 0x1b4c34c869b01ba 0xd161528244862b 0x19b440d876b0e61) (w 0x23a2208cd350e36 0x104427885130ee2 0x19b43b588f30e3e 0x20c2208cd3506c6)) (q (w 0x110c45688e503aa 0x61c47941d591ae 0x229c10e8890830f 0x5440ea8411030e) (w 0x261c504896f095e 0x288c4cc828f018e 0x1794562895b0bb2 0x1b4c343825f062a))) (q (q (w 0x11f41a882b0830f 0xc544f880d702b2 0x7560c386d30d0e 0x1764511896f0f25) (w 0x267c0c385e5158a 0x1b4c0ea89eb0536 0xc540ac89f101a2 0x1acc25088d683ab)) (q (w 0x288c4cf829b0823 0x1b4c2f28ac512b6 0xa6e18a85d9030e 0x309416581330355) (w 0x1acc03a413381a2 0x7544e1896f00eb 0x288c25786d3030e 0x1794562895b0bb2)))) (q (q (q (w 0xa6c15841d5862a 0x1b4c23e81870d0e 0x176451184af00ea 0xc542f28ac512b6) (w 0xd0203ac6d3030e 0xbc07e84650106 0x20e3de83d31616 0x239c22187171069)) (q (w 0x2acc46b886d1a6a 0x15b4098816c81fb 0x3f404184610ae6 0xa544e1820501e2) (w 0x1a1c0c3847d00ea 0x176425785e30da6 0x3442f28ac512b6 0x196c32589f101ae))) (q (q (w 0x1d64b7831503aa 0x310c3518475157d 0x1d434e830f178a 0x11bc369831513e2) (w 0x20e4b7890a80eb 0xa431d407580ea 0x110c46b40d78056 0x105400c40fd91ce)) (q (w 0x4c603a858d0da6 0x13740df81c50379 0x37447985f11586 0x206c34d8c6f0d62) (w 0x240c3b28c6b0bb2 0x55449f83271856 0x22c447389011216 0x25bc4368851110a))))) (q (q (q (q (w 0x16342cd85770da6 0x28ea0c3c13100ea 0x240c1968b4312d6 0x6f626f85ff1136) (w 0x2e342718b7311ad 0x269c3ea8b711206 0x239c36987630ece 0x98c0de88f30262)) (q (w 0x24042cd885102aa 0x6f603a85770b1a 0x93c19680f11135 0x21441318155037a) (w 0x1d42c689010b36 0x21b41d088850106 0x34d43da4083830e 0x2134221884a81e3))) (q (q (w 0x230422188be830f 0x23a422188d8837b 0x75636188d2837f 0x93e24f810b0e89) (w 0x98e098846f01f9 0x31aa14dc2190381 0x26b469a8453095e 0xa6c3aa875d0e26)) (q (w 0x137c02b889b0432 0x21b44588411106a 0x1d42c686d308fa 0xa6e22682630262) (w 0x320c50e8139049d 0x20d4140828f0446 0x1b64479424f90a2 0x3a243b2881b18de)))) (q (q (q (w 0x226c47388b1110a 0x3c12742b19202 0x166c4288577106a 0x226c09888e700ea) (w 0x242c158847d018e 0x1d42c6859b1162 0x113414d80c70262 0x93e03a8599118a)) (q (w 0xa6e34d8ac10a1d 0x2c5a127c96f049d 0xac62f18657135e 0x307c20f864f06a5) (w 0x118c0438465005e 0x143c4b983ef16ae 0x16342cd847d036a 0xac434c844d0262))) (q (q (w 0x1b4c03a824f052a 0xac434d86990baa 0x93c14a80750da6 0xc2c069869a836b) (w 0x93c2cd86d30542 0x1acc04140d380ea 0x34c0da896f0262 0x240474f8e1c8107)) (q (w 0x2acc69a80f10fa2 0x34c04184df0bfe 0x15dc127896f036a 0x98c03a858d0b36) (w 0x68203ac46f11ae 0x20e111822917ce 0x2a6a069cb3f0a2d 0x34e06986370056)))))) (q (q (q (q (q (w 0x21ba078c6bf0ed1 0x20dc47488f516da 0xb0c09788628263 0x6d63d78b72825f) (w 0x93e0c982370535 0x20fc47e8753119d 0x20aa131c91d1176 0x2fea158c8ab0dda)) (q (w 0x1d8443a806914e2 0x1a60f7886910ce 0x1f14406889304c5 0xc3e28d8cb68587) (w 0x210a11bc2370325 0x211a18ac8630502 0xc5618a827b04ee 0xc5441583911049))) (q (q (w 0x12e44af872c862b 0x1c145184105820a 0x185c5d34341875e 0xc9c1ef41f183e2) (w 0x218c4218877177e 0x10c05943918aa6 0x79c53682d1060a 0x107474c863519ce)) (q (w 0x79e11586b90d6e 0x120c4ab83f506c1 0x11c26a80610d3a 0xa459782c685a3) (w 0xb1e20b863711ee 0x81a1b0c3991641 0x81e163843d166a 0x11c163c0491a85)))) (q (q (q (w 0x1041efc46f07a7 0x73434e86d50d02 0x81c2ca85eb159e 0x11bc00c804707da) (w 0x1c0c22e404180ea 0x1ac6198dfa87eb 0xf7c72983130786 0x642ca86a1088a)) (q (w 0x10434c868108de 0x1046619867087bf 0x1a84024845b1582 0xf0c006854b0082) (w 0x11bc00c83df040e 0x24ca020c075008e 0x2a7469843df854a 0x6402080470092))) (q (q (w 0x102c006441588de 0x11c0248a9d082a 0x102e020846f0032 0x102c5678aad0d41) (w 0x350a020c0750082 0x27dc4d789731baa 0x12436b89c50d3a 0x102e2378019008e)) (q (w 0x1c0c56b810d104d 0x208445888f30ede 0x242c44d8a491032 0x2b2c27682d31baa) (w 0x97c25580991bde 0x1cc6528a910c4e 0x159c34c869d039a 0x102c02481931866))))) (q (q (q (q (w 0x6402380410012 0x1e4a039c07508de 0x436023846f0092 0x64e20580730daa) (w 0x272c19980430411 0x2142021c007051e 0x23cc18682098d5a 0x242c4628a1b1162)) (q (w 0x1d423c89051136 0x1b54023846f0092 0x2062039c40b00e6 0x1d4485839d1b66) (w 0x26401f834505a6 0x10c00a8379094e 0x12402080091866 0x1cc1528595008e))) (q (q (w 0x11e423780190326 0xc3410488c48083 0x286c48288b111e6 0x10e02480ab1136) (w 0xf4a020c47d0081 0x1b5c2378019138a 0xd341508041099e 0x116c36b89af038e)) (q (w 0x1ce02084d912b6 0x104267847d0219 0x1cc02140ab80e6 0x11e402084cf008e) (w 0x20a021c07508de 0x19fc20c4073844e 0x33f2041c3110d0a 0xa9469c824b0452)))) (q (q (q (w 0x2ac1888043028a 0x11bc020895b08fa 0x2a7429a86e68083 0x2af40358207041e) (w 0x51400e8021008e 0x71457086e68087 0x10c1148d391312 0x1240208021028a)) (q (w 0x16545258343008e 0x52021c2a50032 0xc5c30180ab88f2 0x12469c824701b2) (w 0x6402082a5008e 0x26454140d98086 0x221444d8ad71962 0x203440387650eda))) (q (q (w 0x24240c7868d029e 0x340c23c890b002a 0x12416982410692 0x8a406c8d4f054a) (w 0xd0c2ca8a4b0dce 0x36602080470032 0x20644048c7511ad 0x11c02488f3073a)) (q (w 0xd0c02089091a9e 0x36460e803d00ee 0x6402180070452 0x1b8c55a84a6807b) (w 0x8a401e85310a6a 0x292c02380490082 0xf615280190b2a 0x10e02383c3040d))))))) (q (q (q (q (q (q (w 0x36661983df0019 0x165402083810729 0x2c23a8b2f0686 0x6401e8a0101b2) (w 0x1ac06c410d808e 0x11c1038043003e 0x7e00c83430b2a 0xf400f810d0959)) (q (w 0xd0c01e8b2f0306 0x1e4a00fc0190b2a 0x12400a818f0556 0x15bc31b81e3003e) (w 0x642ca81df02ba 0x25fc23a8393008e 0xf600c8b2f001a 0xe142b8816301a5))) (q (q (w 0x2cbc2ca8be706c2 0x11c00c803d0016 0x2401580ae807b 0x1ae11e87808087) (w 0x10a057c22f0631 0x7fc03540438a2a 0x2bc021802f176a 0x1ae01e80190b2a)) (q (w 0x21c4406876517a9 0x53c03784a7095e 0x63428884691ae6 0x2424442802f176a) (w 0x11e4021890b002a 0x804035866f15b2 0x165402380490082 0xf4003801f0032)))) (q (q (q (w 0x227c0a540438556 0x342c6b980150322 0x14441cd847908ea 0x7c00c85950082) (w 0x10c155803d000e 0x2be37189c480d7 0x5418f8ca9005d 0xf440368a9d08f2)) (q (w 0x52c010801d193e 0x165402380490082 0x24003801f0032 0x2ac0c840d38556) (w 0x10c057806b01a6 0xf400c85950556 0xc34656889a807b 0x124484890b1162))) (q (q (w 0xf40208d4f008e 0x28a40e1814a807b 0xe5c00a80438fca 0x1ae2ca829908f2) (w 0x12400f84750f25 0x7e01e89c3008e 0x9dc43d403d88fa 0x126097882710be)) (q (w 0x10e2ca82990085 0x8c2055c46f0079 0x7b451a863102d2 0x1cf2057c28f0446) (w 0x19ac22940d38966 0x4365f28be281b3 0x4be41984f11061 0x23520a5c4f111d1))))) (q (q (q (q (w 0x225c41788ab1342 0x23aa0b4c8e111a6 0x20ec45b8dd71342 0x60e48e88f91142) (w 0x20ac423826f10f5 0xc744d0418d943e 0x28f452888a8831f 0x64e56d86488323)) (q (w 0x70e45684431155 0x20b4419812f1715 0x1a9c58e8d70825f 0x71e0978840838b) (w 0x22b2094c4b10251 0x67c04241e38a86 0x1aa042c8d9112e 0x67e23e806b83da))) (q (q (w 0x2ca003c0070165 0xfc00640098012 0x36052800c807f 0x1f72052cbbb0081) (w 0x88c21940b39a32 0x8061158bd283ff 0x6120a8c34302a1 0x19cc280418584ea)) (q (w 0x2e005861e840f 0x702104c6a319c9 0x15408241c1866e 0x79e02381e6820b) (w 0xa9a113c5a307b9 0x1a2401342298a42 0x8be35f86b6804f 0xd64d3803505cd)))) (q (q (q (w 0xd42118c4f718b5 0x199c4f88117822e 0x8f610684390b3a 0x33fa120c2910699) (w 0x26dc12089ff01e6 0x59a079c20d0d9e 0xd4a120c50d13ce 0x266a123c1190526)) (q (w 0x9d410b832702aa 0x19a453342758bf6 0x2cc18c429392c6 0x19c42a48062854f) (w 0x432031c223072e 0x54021410d8a8e 0xa9c243822d0446 0x15c1a040438632))) (q (q (w 0x1b4424d8240845b 0x46437282fc8483 0x13ec19586aa854f 0x198437284008557) (w 0xc462c8820d1896 0x266f280f70011 0x2600480f7000d 0x341a07bc6cf1381)) (q (w 0x1b3c30c865d081e 0x21441378834862f 0x95c23f833284df 0x34fc51c81430dfe) (w 0x88c01083070416 0x11bc64141438dc2 0x21b451a8c73063f 0x9ec137888504be)))))) (q (q (q (q (q (w 0x214441a8287120e 0xc1c08881428667 0x97c6a783330042 0x9ec4368287120e) (w 0x9bc442883510a2 0x214441a82811162 0x50e23e89068223 0x50a137c22304ad)) (q (w 0x444428886d04fa 0x9ee23e81108287 0x241c13881ff1109 0x444428814304f6) (w 0x240c2e8870a8223 0x9641cc87dc8287 0x198213dc0810d2a 0x14944da842112fa))) (q (q (w 0x207c01a87c911ce 0x202c31e85c91032 0x11c469788f311ae 0x5843314307906a) (w 0x15cc33082f5081e 0x2cac2f8889b067e 0x20d42e483070d4e 0xc1e57d880b041a)) (q (w 0x1b941aa8e9d0ccd 0x357c458820d060e 0x15dc40585c904da 0xc1e41a825f110a) (w 0x242c36786191895 0x241c13683071162 0x15dc40585c908fa 0x39fa183c835110a)))) (q (q (q (w 0x25f41b0857302ba 0x15dc405830700fe 0xe6c03d4307906a 0xbd46d3407b8732) (w 0x22c402f8145048a 0x19bc483826d1abe 0x30fc101847d0312 0x25f4017823302c2)) (q (w 0x221412f880b0b22 0x242c3598dc08313 0x341c44d88d7006a 0x11c423b88e703de) (w 0x360441e80f90152 0x357c4588c3300be 0x221423e890704da 0x18f4344825f04f6))) (q (q (w 0x164441a807b0732 0x50430240a99016 0x21c11981f681f3 0x197a0a0c3990736) (w 0x80e4be802f040a 0x80a136c17d1109 0x9ee37285070a16 0x291c4be836103ed)) (q (w 0x11a423b8625010e 0x202c13d8475120e 0x142412e427b8b92 0x241c41a826d0fba) (w 0x11941cc847508ee 0xe9c101426d84f6 0x350a13dc6e512fa 0x640a88061007a))))) (q (q (q (q (w 0x12dc01a4333808e 0x15c5c689068687 0x1bea044c0890b0a 0xd263d5871b043e) (w 0xd4e2bb8c3519d9 0x3f6405833301f9 0x18448583bb11cd 0x8ec170889b01ee)) (q (w 0x269c4d2875f0f86 0x99437687a70f62 0x21b448185d100ae 0x26641d080fd1a5e) (w 0x11e4462880b0b1a 0x191447988d7110a 0x16340b880f7971a 0xa3c08740fd9016))) (q (q (w 0x1a240888550821f 0xe063ba8aa686f3 0x20d21c2c47d106a 0x9de23e838504ee) (w 0x22c21c2c04711ce 0xe1640583851386 0x12fc47384f117dd 0x11bc21088d7003e)) (q (w 0x834370847d0cce 0x242c405859b0b92 0x2ac473401f870a 0x7e00f88b104ee) (w 0x7c11a85210245 0x11c1c088e684ef 0x44423e883504ee 0x11a200fc689003e)))) (q (q (q (w 0x11c31d841b0a22 0x1724710866084ef 0x2bf21c0c80b041a 0x2cc608816312fa) (w 0x2e7a059c80b02c6 0x1a24059811108f2 0x3bc55340b3918a 0x8ac12b82951162)) (q (w 0x11d4479801f1136 0x11f4087883510da 0x3be405897d010e 0xe160778585120d) (w 0xe56428858b0ce9 0x202c4be808713ca 0xe5e05980ef120e 0x15dc2c5893510a1))) (q (q (w 0xe9e3ee83990cea 0xe1443680770729 0x2cc1d383971162 0x3bc483897d010e) (w 0x351c01740779016 0x3be28585070a5e 0xe160b5849d17b1 0x94c1158b331135)) (q (w 0xe5e5298906872b 0x95c4288111052a 0x242c1ca83a793ca 0x26dc43680b30a36) (w 0x11a407788f30d12 0xe562e4880b00ee 0xe9e0598689074d 0xe9c129822b0b4d)))))))) (q (q (q (q (q (q (w 0xe141ca802f0a3a 0x11a407789b710da 0x3be2e4880b00ee 0x15dc2c681110ee5) (w 0x7dc2a483611826 0xfa4405868901de 0x44452940ef80ee 0x15ca129c68910a2)) (q (w 0x2ca1c2c59102c6 0xe14088885114a6 0xe56344880b00ee 0x5ac0ab86830cbd) (w 0x1f740fb8b611136 0xd842b68573003e 0x241c087858d10da 0x3bc1f485c9072a))) (q (q (w 0x3be4058077070a 0x23cc0888475072d 0x2144059868901de 0x1de4058077070a) (w 0x95c12f83970165 0x21c12e816310a2 0x3be03b83990fba 0x23cc00f8a9f1135)) (q (w 0x3bc087847510da 0x21c12e85691016 0x3be03b83990fba 0x16444838a5310a1) (w 0x9540a0825f0b1a 0x202c07783b304ba 0x1dc1cc87dd0166 0x2ce2e7890280ef)))) (q (q (q (w 0x164408885770ced 0x226a077c80b0d12 0x2cc27b814308ae 0x8ca087c4090d56) (w 0xd846ad854b1416 0xfbc255414192fa 0xbdc3cf84350802 0xd840a089550596)) (q (w 0x202c077827b12fa 0x156c33041418b92 0x55e4be820d0aca 0x1d94404881b021d) (w 0x5b45a181d10ec6 0x152c0a781570222 0x25f41c9858f0ae6 0x2214485832d11e6))) (q (q (w 0x11c0a0889b0d12 0x172440580ef04f6 0xe6c183410f80ee 0x19e431282730312) (w 0x43c46282530cea 0x25f403b888506c2 0x321a087c80b01de 0x44410686610842)) (q (w 0x23cc40585c90d12 0x2cac40f87c90cf2 0x43c473897d09e2 0x202c077827b11e6) (w 0x50603b88850b92 0x55e36783170405 0x194462851911ad 0x58441a886d0026))))) (q (q (q (q (w 0x97c088827304ce 0x19842108c870cf2 0xcdc03b8885040a 0x43c47384f10966) (w 0x55c48581411136 0x3bc13d88f30d12 0x4e405897d0b92 0x103c19f817d1069)) (q (w 0x15cc2a5816d0702 0x1dc442839b1416 0xbc405897d01de 0xd446b40138026) (w 0x108464387c308e2 0x9cc10688350cc2 0x172425986790222 0x1dc442880b0c7a))) (q (q (w 0x2e92087c0ef0d12 0x11ec200843b07de 0x9cc10688350cc2 0x221440585c90222) (w 0xac077868900ee 0x239c29086790026 0x44433c410f821e 0x43c48586cf1896)) (q (w 0x3bc40585c90d12 0x43c13688f2821f 0x15ac07c40ef81de 0x44413983070152) (w 0x19e433a8d5f04be 0x3bc0098077110a 0x1f2009c6891016 0x4e00988b100ee)))) (q (q (q (w 0x4c054c475120d 0x241c36386b681df 0x21b2087c80b0026 0x241c00f814181da) (w 0x23ca00fc80b0026 0x2a9a00fc01f01de 0x321c3e287ab16e6 0x1820abc013120e)) (q (w 0x55c473816b88de 0x55e4798013120e 0x20d20bec479120d 0x4c483814102ae) (w 0x22c20a0c90b1016 0x22145ae82ad0112 0x1634504886d00ee 0x4c483848311ae))) (q (q (w 0x120c19981ef1016 0x7c44d80ef0282 0x16342e4865d0842 0x43c4058013120e) (w 0x604403401f8d12 0x54419983a311ce 0x2214087890b11ae 0x23cc37088b100ee)) (q (w 0x241c405801f0dbe 0x4c483846f0026 0x4c0768906803f 0x1bf45e340899016) (w 0x22443682eb17f6 0xc9c35488191012 0x242c2f88013120e 0x2214405801f0c32)))))) (q (q (q (q (w 0x3f448340ef80ee 0x4c483846f0026 0x3be47380ef1162 0x241c4a2816b1135) (w 0x186448585f10026 0x1dc442880b003e 0x4c5c140fd81de 0x2240bb886c821f)) (q (w 0x18644858077110a 0x2ac428880b003e 0x3f4009890701de 0x22c408780f6803f) (w 0x1dc0098907003e 0x85c4e480c48027 0x386c1878aae803f 0x2262ba867480ef))) (q (q (w 0x3be21c85750cf9 0x172407bc3530ce9 0x3f640586e50026 0x3f2087c0131201) (w 0x3be405801301de 0x21b44c4843701ed 0x3bc12f827f069a 0x20d437280130b92)) (q (w 0x3be405820d08ee 0xde207bc4391969 0x3da077c0ef0026 0xde207bc6e5041a) (w 0x814310865f0b3a 0x1b3c00985c9167e 0x290440540fd9016 0x314c2a740fd81fa)))) (q (q (q (w 0x12a405b88e70de2 0x3fc5718c1f0236 0x38043058cea8237 0x1c5440489a50283) (w 0x14b427b87c30f82 0x242c47983370422 0x34bc07e80131d3e 0x1e94216870901de)) (q (w 0x43c48185d10de2 0xe7c059880b0c7a 0x11645d6837482af 0x5020b5c7ab01b2) (w 0x1c540b5880d1036 0x1e240ab808d0202 0xcdc05980ad0e12 0x3f4485839f11e6))) (q (q (w 0x34bc46b89030ba2 0x1efa046c0ef021e 0x202c4068e0105a6 0x9dc037808e8203) (w 0x11644738bad0022 0x1eac39782e701b2 0x23408380550202 0x11b446b8d2f0236)) (q (w 0x10c4330841d082e 0x1724015802d07f6 0x3bc47980b30c7a 0x15dc07e890b073e) (w 0x4c676820d0b02 0x19d448185d11016 0x464368835021e 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,222655534088210),(3,981874339568910491),(4,119857237680279),(5,581901944684940443942466732190),(6,873801142919995547),(8,38884117833206977250106604850237612084),(9,128658363621485),(11,1008898684031033397),(12,136904634491092),(13,224855228514332),(15,29621818896379103888711705),(19,72544183289037725239320636),(24,1252030385236402197),(26,126035128885297260758999064),(30,1121524964774281385),(31,106663500800149),(32,139104932937947),(33,1121523315909255337),(34,52178243255081260601996605983754985491),(35,2089179),(36,864791196094103609),(38,93090424327064095132295193),(41,93091900048575593386844185),(44,12544200348022960726045),(47,873797844385079445),(48,136903896236219),(49,1040448624193347733),(50,959372836052836505),(51,7859182271295569412253),(52,343044507239979075802819321265296271147060),(53,1121523313090568344),(57,8560329705972116644008),(58,16980582641),(59,140754603155697),(60,873798943896707223),(61,8892375605648502759575),(62,12214804545),(65,626472924107811030752149340312),(66,41875550224955185839841760216636784724),(68,15436677241),(75,4868357730334662487434740332216375),(82,139104932815041),(83,1585320401457225797),(84,1843320),(85,136904902926505),(86,1783494179231195164),(87,9187518996781794238616),(88,1121528264248836264),(89,128651249950797),(92,1342132618984276011),(96,23576414872910430543740949),(97,520009945263184042463947184488336725475358),(98,11363577188362450542617),(99,139104932552885),(101,1153027619828244635),(105,4686036005156035502171),(106,13208350699117684908079),(107,1144045712696983711),(111,1252017190694215701),(112,10625756950164750401559),(113,210015244001311),(114,13490372729),(118,1121528813870030973),(120,140204713124071),(121,631422266081186361973753061528),(122,9445737374571684036767),(123,8892393616748611903657),(124,596756921522908011636685324451),(130,225330779849164813754020601864),(132,12986944728738130567197),(134,129208120000695),(135,128651249950822),(136,1135035760232996921),(137,7121289985950198522009),(139,9445746381770938777757),(143,1315105519970877477),(145,1144037462735388731),(147,9187325326054764462228),(148,106389051217826065483833375),(149,58035302350022579898269788),(151,7140002459412134551400252061745176),(152,6896588785367528708635392838639698),(153,70730314755115932303327389),(155,68311909709049317496742046),(157,2292152473388247490218667104722969),(161,579393721339162456438645964828),(164,1121524415018467525),(165,8486484128450994774111),(166,4686036005155095937084),(168,9372067518258322505909),(172,15906611389),(173,9371999958215322099796),(178,126457260343401),(179,1148541613863608494),(180,41875225666782005251897739189076607032),(184,1121528813937238199),(185,767586904509744824182049849366),(188,111228554611142606174617697),(189,37782326334113491792052244),(190,1646712),(193,41875550200192757538778524084886962232),(194,37783101241484724075405353),(195,981901278274281512),(198,864791195288797241),(199,309514329630070911312536723481),(200,7464421968192137669240746486276137),(201,115154353768900028120244272),(204,119860593516741),(205,38387010757986372681130037),(206,194072325898302),(207,136904701305001),(208,70126220951332925597876386),(209,8781713157804248031390),(211,1058449279075917992),(212,1121499123834806441),(215,1342130966160039973),(217,792374714829109685930913316909),(218,29622261658783013325389849),(221,16710852691),(222,981901280421765192),(223,1035947775290556499),(224,93095110214396580750336050),(225,981901279884894272),(226,115461271246285946663985246),(227,7140037126569159262526533700124696),(228,9187487476534151176361),(229,12544470567849095217205),(231,7822284278447064383545),(233,131957099847791),(234,8265123246297402040404),(236,96717644530287048156061721),(237,616563962852490904332997558424),(238,210015244501039),(239,1044962121035882659),(240,9445818463007429484711),(241,9298140914429498990656),(243,633902378470248627224138178743),(245,93090424327064095132254233),(246,1121523313090666665),(247,1135030266031145053),(248,29962043698958816112734560373645986482798706524185),(249,96718234826095758131191840),(250,105557210390581),(251,106664910143639),(252,34155032438498081972142108),(254,1121525512113922216),(255,12282405017),(256,1058448729051619482),(259,16107765881),(260,115461271246285946395549790),(263,61662338072320388378099860),(265,1080994215583162542),(269,5192925807338940083696526493966421),(275,594249001847615632919595925564),(276,41377089672053483119672469961673711668),(278,4543799557152783136232113650966553),(279,140204713124078),(280,12987079838376688607257),(283,348491185430772843736423923608162993127604),(284,111225344864155832655814697),(286,633901773564549390001686151337),(288,140203236532417),(289,309519166034519324155938824265),(291,9445746381770603233433),(292,71939757254718455763452074),(295,42540427909028981088092318643611189428),(300,8523224525002509721750),(305,7140032174809002039936242764709980),(308,810740296265965623),(311,101167352160406),(314,38387564200831634094071849),(321,756688308402659385),(329,7261870194180952373618037546737705),(333,5192923327529594511459018358603956),(339,1085491218207809689),(341,1720444882751332383),(343,8560329705973794521246),(344,841863306866732484308530364469),(346,102266125508775),(353,69789581540207129630840079436343345244),(355,76775977033004387233333416),(356,29621708125842119395303462),(360,1153060609539662011),(369,72544035579941407848906844),(370,1139547609687924923),(371,1531292598890307604),(374,106691540864086463182348313),(375,1711436585461260333),(376,1711436583582212125),(377,139644487065691),(380,140203907621057),(382,9445818439363701506201),(383,112162871140533),(384,37782916801080430097506354),(390,139654084771951),(392,596759038729724008855957414057),(394,864790095777169465),(396,1121523313090642089),(397,1139547610426122409),(399,9187307311656254865560),(402,8671014676765800259753),(404,77380587516763741741351068),(410,23576414949485369715179550),(415,8781695141207789322393),(416,4543799557152783136232113650966548),(417,15385147569005946118168),(418,9187325324955051434132),(419,126451421405291),(420,573056277070198461414127884478476271845401),(426,72846082535912671599263897),(430,5050909321196418182810300444950690),(432,130857454854339),(433,1144019870952112191),(434,109959283810407),(436,1711436585461522509),(437,4427168890484478487884139451902799893477351470),(438,909835989534924979),(440,1139543212648046780),(445,14630428755),(446,5111761502371734968487073197613242),(449,100066833408057),(451,99135717566478937183559705),(456,42207857119899338311640745134598316084),(462,14094456518576549871798),(464,12215287859),(469,6653437518339196773096183984103449),(470,1121502422369616022),(471,1008926177526521949),(472,4685896368825018261526),(475,14316384837784073576507),(477,520009945263184042463873393008442259988524),(478,7343049350197241128486661276581930),(480,12987408609945915736156),(483,130306356609221),(492,981901275388715101),(496,13422764135),(497,240187873819958729394325061657),(499,8892389116999288594608),(504,633898146676441619514552549552),(505,1135019818925662388),(506,130875075419350869669511228),(511,3099395315892465532956),(512,123159329726664),(515,1765480878152605755),(518,1008921229187940551),(520,15168192693),(521,7084306412612870471737),(529,99135754595091017147949064),(531,1153058409308160169),(535,58035154767076534862487637),(544,83569393803297),(547,11585118260682169860122),(549,218259165700130),(558,96722921015237595484061756),(563,140203236516023),(583,7139687984254075278576939054931993),(593,123159933780061),(606,12986944727638283395097),(608,17181958379),(609,140204444573889),(611,1035933479492067430),(612,7464521016093097188125774514569320),(614,12215287929),(616,77380144830941917496344751),(617,53171411936823465672358175037437755420),(619,12986944728738532925465),(623,139104395993275),(626,1135030266232520916),(628,10201538613),(629,1085496718383702182),(634,6936804533563976671400),(638,15772115107),(641,1040455772226904233),(642,767590531287203668072459927574),(647,77380587570810236207530188),(657,1080933733517140009),(660,140203236507831),(667,140204713124062),(668,8377100688286760867958216534483026),(670,13208350699117684842537),(680,126455112474680),(684,873799495062012066),(685,1085482422651699358),(686,633893008114343298655744934040),(687,14131286934329758564444),(689,8855446078258770772049),(690,8781690621113876734121),(691,1153058409308135593),(698,126457259958377),(700,1531362417878671380),(707,136355549347945),(719,1121525515335098537),(726,1646616),(727,115154796513254352259309609),(728,13356510122957723156522),(729,874061836851331264239381471317),(733,819747499278868537),(734,105565331071033),(738,12886392953),(742,129208120205519),(751,1139547610694557883),(752,139104127639708),(755,138554573168874),(756,9150566961835326505053),(758,138554371817629),(759,1085496718316200105),(762,11474154070013546741802),(768,8744815164409612288203),(770,72846303896839356083912868),(771,871582331471180809379819257940),(772,136355549610089),(774,68623971425746554798507030023783464990),(775,38085258972482823352860702),(782,7379562404181669642273),(787,69823841733316148160954516),(788,140203504943311),(789,74961924220797439194628246),(793,52177918696913520918137652931182428178),(796,3615976216347537866802),(801,15101321390),(804,111225344855152483302449200),(806,140203907686622),(810,1153058409375260853),(822,237501088940082),(840,309517654397557389162696843289),(842,70126220825224439517225110),(843,819750801170038951),(850,824251651682721945),(857,139653010899039),(861,9371954905718522077256),(868,111228259710937055728828496),(876,139104395993269),(884,37782916796577929981739082),(885,213859441066002),(887,216058464321554),(888,216059135492124),(889,218257487577106),(890,220456510832658),(891,220457182003228),(892,11363577185613537116185),(894,115757045584086491657052185),(896,2292179711696774792747378056495129),(897,3547457),(899,500914421684384457403976454189630320001052),(900,213310356422684),(901,2878034374362090684444),(902,217708402933788),(903,7140037126569159262533133991387220),(904,222656205258780),(905,227055728476210),(908,217708537167902),(909,231453774987314),(910,235302065684530),(913,3252501),(916,153387106943006),(917,2547993),(919,3449113),(921,3186971),(922,3219739),(925,9298276032313254281340),(927,161083554103324),(931,1711436584052072507),(932,3186987),(933,12765570287955625025562),(934,1346600480524247074),(935,4868253712239013768110735884771353),(937,106389641527147772022104089),(939,3416373),(940,3449141),(941,69822948220969),(943,3547445),(946,3449143),(948,17181958375),(950,3383611),(951,3416379),(955,187475256262750),(956,1080990367829262441),(957,29319587364915352709799961),(958,9445872508402115453085),(959,33234594397070566741340435021805559833),(961,3383643),(963,314470926191611288615056269353),(965,9335115474518916210876),(966,3187015),(967,9445818439364708262048),(968,3252551),(971,3449161),(972,3481929),(973,3187019),(974,3219787),(977,140204444598465),(981,3449173),(985,3416411),(986,229254751731762),(988,3514715),(991,8892199941622327484576),(996,3514721),(997,3219821),(999,11585118262331840045082),(1003,3383659),(1004,3416427),(1005,13208377722364716572713),(1006,13020618931),(1010,9187518980837935972488),(1013,37783101309059611555962953),(1015,3481969),(1019,1058466322244468931),(1022,66528037240873),(1024,1148554809747972280),(1025,34156102471260893316792361),(1026,119855156830301),(1028,3416445),(1029,131957099831405),(1034,3137905),(1054,986394981894971547),(1094,767597786244073872459924201513),(1097,14020390289414376366172),(1126,1253448),(1149,314474552489432264189546004505),(1175,864791195288543289),(1181,215509513912350),(1185,1711436585125814325),(1186,1720444884026351671),(1187,106115422920858),(1188,3383607),(1194,13020651699),(1195,139101912670395),(1196,1139541013624758459),(1198,3137877),(1200,15772475570),(1204,841856053016797543022994301010),(1206,2231330007005962436526535677984806),(1209,140754468577483),(1213,1085496718316355754),(1214,132507192058014),(1216,1071985917487964323),(1218,2711877),(1219,1153058409979224233),(1221,3383655),(1222,11363757331797856657444),(1223,1153060608667033781),(1225,179775386009630),(1228,1121528813937238197),(1229,38387453335714659312222246),(1230,227806659927713056307292815380),(1232,309514329630070912962005499929),(1234,3383679),(1235,3416405),(1238,3514709),(1239,139101912703165),(1241,77380144655277889508679840),(1242,120409812099222),(1243,106115154485398),(1244,1720444883154198590),(1245,272378244514564317867667767337),(1247,139104395894977),(1248,140754603090151),(1249,136905372475561),(1253,136901480063126),(1254,102816686727318),(1258,1139516821147672730),(1261,1153060609002537121),(1263,131956831412335),(1269,103366643867802),(1270,8781695141208057634985),(1272,139104396091548),(1273,77380587593332631518388400),(1274,1720444883556900943),(1277,8781713157803040268458),(1278,1720444882952658999),(1280,116558635663509),(1281,3137917),(1283,1071985919501590726),(1285,1085495069049110735),(1287,9335137974922719461545),(1288,9445602263833278406807),(1290,1153060607593291933),(1291,14094897809208430526543),(1293,131954818482281),(1294,2039904),(1296,113261980008599),(1298,869295345343258793),(1300,70126220762173494508462216),(1301,70126220802705891154796680),(1303,14093884489946221781051),(1304,1711436584052072501),(1306,136901480063142),(1310,111225344864161882050404425),(1312,140203907596481),(1315,1044962120432017571),(1317,1153058409375244457),(1319,1720444884228071518),(1322,12986944728738600329241),(1323,1032497610029993780726429556818),(1324,8120705049),(1326,1071986469458731210),(1329,38386863053415099488682022),(1330,12987016787982040137801),(1331,108202919607636519910039593),(1334,103366643867818),(1335,12765845008632473411666),(1337,4612122919274463854624),(1338,209465488818270),(1343,3121511),(1344,71939794188730202527850650),(1347,71335294344902343942168755),(1348,1711436585461702748),(1349,140204712902849),(1354,15168192699),(1359,15168135351),(1360,37783101309053563436679236),(1362,11363464597822077575204),(1363,2039892),(1369,102266796671027),(1370,5111692164732180307130734076977304),(1372,140754603090095),(1373,11437445232199628939305),(1375,76775977033000537600508084),(1378,139103053717676),(1379,1891580569482674205),(1380,9445872488058130366619),(1383,131957302050973),(1386,14094177263506634424379),(1388,1040432681274720425),(1393,123156108107928),(1395,70124486750212318741995656),(1398,1720444883825385566),(1401,1711436585126076507),(1402,103366643736739),(1403,12080996517),(1404,1139547610761666747),(1407,11437553315291949621270),(1408,1711436585461702716),(1409,11363613216609780801565),(1410,1720444883153936415),(1411,1720444883153903647),(1412,1711436584387518493),(1414,132507057873052),(1415,77380144799411771899748512),(1423,1040434330609311913),(1424,1071984270166769859),(1425,66527433236505),(1426,15772180658),(1428,15772065955),(1429,1720444882952609847),(1430,7464521014883285708631071437627416),(1432,9445818439364976697504),(1435,1085496718383702214),(1437,819747501359702073),(1439,17114587310),(1440,9150593986731625611357),(1442,105565599555647),(1444,864790095776915513),(1445,105561236906037),(1446,8154307660125851435165),(1447,158884530847772),(1448,22971951954095916701679640),(1455,19949194638162829280190482),(1457,38386272807148185243189276),(1458,136894902345749),(1459,114859537981652103437107245),(1461,38387564200849228897681481),(1465,12544222869319833788441),(1466,101167352135833),(1468,9445818439364976771245),(1470,1008908583193346175),(1471,109962438058089),(1473,1745016),(1476,8855473106448706035808),(1478,2039832),(1481,213860716535842),(1482,1004406083547381919),(1485,93090424349583742737989661),(1491,99135754491495030840434713),(1492,8781690616714286678185),(1493,2039880),(1495,12987629356146645254236),(1496,1531274456948449300),(1500,14020507397294648033377),(1502,216059739791394),(1504,1139516821147631786),(1505,4132561623149539852316),(1506,1153060609002799285),(1510,9408979025202566103221),(1511,2804103279580172009500),(1512,29017651170518961221894172),(1513,1058448728716075162),(1515,1139539913106489500),(1518,99136086609449551277662233),(1519,104575662488404121520398365),(1524,92367097372725),(1526,14020088499305101877301),(1532,14020088499304699224117),(1533,1711436583985127484),(1536,1076486766054400162),(1537,106115422937241),(1538,1062978719441445059),(1539,218259971137554),(1540,140204713058526),(1544,100617260679327),(1545,8892402627248079167657),(1546,140204713058539),(1547,140754603040999),(1548,1062978720179380399),(1549,869295344739205270),(1553,1080969476370210990),(1558,126045163851019115077058615),(1559,1878069771338784859),(1560,129208120000693),(1561,13020602547),(1563,1148554809680863401),(1565,140204712976577),(1567,1085494518957334697),(1573,77380144857966264442167465),(1579,1139543211641413813),(1580,6288071918720998303148382148370485),(1583,1058467972988494019),(1585,1040437629077045417),(1586,1071985919097937995),(1587,12544348966810664149065),(1591,14093884482799194873911),(1596,11476992165),(1598,1711436585125765173),(1599,38386863053417298511962137),(1601,7822248250201748045976),(1603,12987079853770187432016),(1604,11437553315291949621286),(1605,869295345544609958),(1609,140754603040943),(1610,140754603040975),(1613,96718677692073663307112473),(1619,4686035996358868475963),(1621,70126220762172394527023240),(1624,11437553315291882373142),(1625,106663500832919),(1629,1711436585126027349),(1635,108202661326181395658629161),(1637,140754603090155),(1644,1148554810351853737),(1645,16108011641),(1646,9335124487216131555484),(1654,126455112474729),(1660,100617462079657),(1661,594281343638898662748470952072),(1665,127005875413161),(1670,1071983720075387046),(1679,1022418282630906004),(1680,140203505017054),(1681,1153060609002479789),(1683,871594416043363449824990142472),(1684,544992184660041753),(1687,123159530414173),(1690,15705358435),(1694,128658296529007),(1697,1144037463138140328),(1703,138554573144173),(1706,105565196886077),(1708,1711499815500619836),(1709,986394983572717723),(1711,100067638714425),(1712,106663500767381),(1713,9371765743541136859193),(1717,4868357730336286183775276769452084),(1718,940911205944674543591455359102),(1721,1121518366294982811),(1724,100065759666233),(1728,7158138430403755819156),(1730,1711473424000327772),(1732,1711470125062791260),(1736,76775644937549720843518036),(1743,105565600006207),(1744,15168102581),(1748,102263104725047),(1749,2031849),(1751,864790095776915560),(1752,11585393047884370771994),(1765,819738703185780789),(1769,7822284278442500808763),(1772,77379517465979383048380571),(1773,52177918696913520918137652931048202258),(1780,4686036005154961498171),(1783,1121496924677275796),(1784,1400688209763508283),(1792,1711491017931202620),(1794,15168135349),(1803,14094393464882962882654),(1807,8265096218101628436561),(1809,1720480622986649694),(1830,810731503931039785),(1831,11585118262331840045098),(1832,9445872506202152771771),(1841,106664977424546),(1842,106664977424553),(1843,106665581404329),(1846,954852741670437013),(1852,9445872506752915439803),(1855,106663500783767),(1856,14020534418896909189245),(1862,1711473423597674588),(1869,105565196853305)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x441378cf91441 0x19e423d84e910da 0x4c33a8ced0522 0x4608783e101ca) (w 0x241c046c6e100ed 0x2a2047c80b0022 0x445c140a98022 0x239c2788a1c81b3)) (q (w 0x23c48580d90032 0x23e00889070026 0x11f4576895d0395 0x12dc047810f1206) (w 0x4c00c88e70886 0x21b446b8011120e 0x242c046880a81b3 0x236008890701b2))) (q (q (w 0x295a06cc01102f9 0x239c22184b71a6a 0x235c15080130032 0x3be0088907011a) (w 0x5fc44281391905 0x135c0a1815301aa 0x1f0c3e88d270846 0x3bc39687430f2a)) (q (w 0x15dc4288111001e 0x11f441a8999130e 0x23cc06c88c51206 0x12dc04682a10152) (w 0x2cc46b801911ce 0x241c370810f0026 0x23c40586890022 0x46008890708de)))) (q (q (q (w 0x4c046c46f0031 0x1b1c3268654811f 0x149c27684f11216 0x21b4111828f0b66) (w 0x23cc1d7810b045a 0x11f423a88d7106a 0x44458880b08de 0x2a6344808f11ce)) (q (w 0x1eb43758799070d 0x18e4228821f0442 0x124c075849881ab 0x14f41c485a50286) (w 0xe7c0b28cc714ce 0x240c2e883490f6e 0x9ac08280131a6a 0x214400780111162))) (q (q (w 0x110c23e88350166 0x12dc08780a9110a 0x36604788e711ae 0xdbc06c8c2d0fa1) (w 0x1744056870901aa 0x110c25b81051206 0x4c69a80b311ae 0x9ac087808f11ce)) (q (w 0x2a444280111162 0x11f441a8851001e 0x2ce3638076815b 0x295c485881918dd) (w 0xebc22182a519b2 0x11d446b80ad11e6 0x4c69a880b08de 0x23c47380111162))))) (q (q (q (q (w 0x2a9a056c0a9110a 0x20d40098d35003e 0x21b400888b105d6 0x11f405681bb110a) (w 0x23e04788e70152 0x4c0478089120d 0x20d44668013873e 0x4600888b114b2)) (q (w 0x4448380131755 0x4e2a481f68023 0xe42047c4bb0e19 0x218c437885f04d2) (w 0x2b606680088153 0x1a8c439857d0151 0x49a054c86f1086 0x402240cd8446))) (q (q (w 0xb4c066404580ba 0x11d42378d2e81ab 0xe640a4836c81b3 0x19c46198073079a) (w 0xe643fb40eb8a8e 0xefa077c149021a 0xd6c1fe8375130a 0x124c6438a65014e)) (q (w 0x13c406140a789e2 0x2f7448f40c38462 0x1a2c0dc80c310ba 0x1f0c40681c70d1e) (w 0x269c3d589a50f32 0x110c22887a70f5a 0x1c3c2c482ec8187 0x20bc2b188dd1096)))) (q (q (q (w 0xc05040c38186 0x1ccc3cd8b63077e 0x18fc0dc87090d5e 0x1a3c345836907fa) (w 0x1d2c24985250462 0x1e0c3e1880d158e 0x1e9c4d387ab134a 0x6f445f882d08a2)) (q (w 0x30c46586bb11a2 0x203454480a68007 0x293c05340fd8f6e 0x2fec40389a50f06) (w 0x219402580cd05a6 0x3f43d58b7305ce 0x232c5508002814f 0x352001c8bf037a))) (q (q (w 0xb9c34788650096 0x1f0c3d5880916e6 0x20b400180a70f8a 0x1aec46881bd117e) (w 0x100c1df40039196 0x3c2c487a10752 0x12c06688430036 0xffc2158b7305ce)) (q (w 0x125424980bd06b6 0x1e341d5401b85a6 0xddc2fd85fd0f0a 0x61c22186a70b12) (w 0x6e42e9801b0892 0x2694347868b1512 0x1eac3cb88090f66 0x321c3e287c30f82)))))) (q (q (q (q (q (w 0x30c485842b09e2 0x11d406c8a1d0006 0x2414237847908fa 0xe473847d106a) (w 0x37ba00dc2e10189 0x11c186406380c6 0x240c2c98346814f 0x17cc48140c3920a)) (q (w 0x231206ac9051202 0x2ee440787ef0c92 0x231207ec1fb0906 0x7ec07e88350e02) (w 0x406279899281fb 0x242440280fd1161 0x2a2207ec8511a9e 0x7ec48488c50326))) (q (q (w 0x201448441059162 0x24144798851020a 0x353c2ca80c30aee 0x41623a890301aa) (w 0x29941ac81010719 0x1e5c3e483a9174e 0x12cc544880d1022 0x15dc479800f0856)) (q (w 0x17e447384750aa6 0x302080c9050bee 0x1494296857909e6 0x203440887ab0f92) (w 0x20d42418bb911ae 0x239c19b842b0966 0x24142fb85f911e6 0x11d406a8d4f0202)))) (q (q (q (w 0x214406188c5020a 0x240c48480d50b2a 0x8bc18640a7814e 0x29e05380c18be2) (w 0x3f2061c2a11001 0x241423c88f31436 0xc3423a80470182 0x387c34840d5854a)) (q (w 0x3f6470882f1156 0x1f0c406868b04c5 0x72a080c9a70f56 0x40447980fd06f6) (w 0x24146a7847910da 0x11c23781ef08fa 0x35418684750182 0x23143a988348183))) (q (q (w 0x242434588110f92 0x241447981ef1162 0xc3402386bf1a9e 0x11f4343847508f2) (w 0x29e05380c108de 0x74c2f887a31215 0x172c57940a7814e 0x42c14080928183)) (q (w 0x226c170817a8127 0x3f65018cba81ab 0x41647584f111f1 0x1a62083c77d0651) (w 0x13cc094410f9cf2 0x109427785248223 0x49e1118b748237 0x132a094c5911895))))) (q (q (q (q (w 0x5c3da85210922 0x2fc4a183e50432 0x28c43b783230f9e 0xb845fd41419012) (w 0x50e47388d71012 0x221409c87e510a1 0x6c0f5804d002a 0x8642438835090a)) (q (w 0x50c00c875705c2 0x2fe4479404d91ae 0x11bc404804d11ae 0x50e01280a2809b) (w 0x5260db873f023d 0x54e4798bed11cd 0x1244225811d088d 0x11c404815282af))) (q (q (w 0x332a0b2c46b02a7 0x440a9816b8d9a 0x324a0bbc80918fa 0x5dc6ac81530da2) (w 0x35620bdc2e11012 0x5f6170880902ee 0x5f43688c9502cd 0x241a0a9c15302f6)) (q (w 0x5243da4167809a 0x111c0eb81ae82f7 0x5f61708219057a 0x5fe4758bfb11b9) (w 0x9419081af1c9d 0x1ed43fe811e804b 0xcc01280a30922 0x78c0bf8b0102fa)))) (q (q (q (w 0x1ce43a0875102ca 0x2c0c0db86f70e22 0x59c5a5898d0476 0x54c63e868f07ca) (w 0x1a2410c804702ee 0x1dbc3ab880905c2 0x8640ab817a804b 0x12ec63e83e50ede)) (q (w 0x54e40482e10d1e 0x2a9411f827f0089 0x1c943a8852302a6 0x238c37b87110e1a) (w 0x12345fd84bb0bd2 0x2c043b787570432 0x1a3c63e83e505de 0xb8402680250c7a))) (q (q (w 0x50c05c41579012 0x18ca0a1ce4f0f9e 0x2e619783310172 0x1f7456c8c071229) (w 0x35b44788d63180a 0x1443da81430172 0x1c943a88045089e 0x1bdc388870d0e72)) (q (w 0x9f413f80c910a2 0xacc552823f04be 0x1dbc3ab8219046a 0xf942e482ef1602) (w 0x18f434784af18fa 0x202417080250d12 0x28c074814282cb 0x86422780510f6a))))))) (q (q (q (q (q (q (w 0xb843478c7d0ede 0x376a0a1c80905e2 0x4fc0008177823a 0x5f40a1823b04fa) (w 0x1c4439987490e82 0x1d5c10c82f1076e 0xf941778b010ede 0x202463e82e10d1e)) (q (w 0xec0bb417b82ca 0x1d443da813f02fa 0x1c440a487390e82 0x2c043b782190dee) (w 0xb8434783e505de 0x1d3201dc80918fa 0x2fc223817d023a 0x238c291813f8076))) (q (q (w 0x1a3c3b7816502f6 0x18f417782e11602 0x5de0ab8809004a 0x50c3da80b90579) (w 0xec11f844f00a2 0x1dbc3ab82190a46 0x55c170868f18fa 0x1d2439982f11246)) (q (w 0x9431e88df076e 0xee404804d02ee 0xbbc580876f027d 0x59440482e10d1e) (w 0x14845e8405182ce 0x5d413e81231606 0x1d5c11a816700a2 0x1a3c63e83e505de)))) (q (q (q (w 0x113440482e1004a 0x148c48540518076 0x1d0410c87b5023e 0x1c443a8817d0922) (w 0x1a3c63e83e50976 0x9431e8b0105de 0x1443b7880905c2 0x4fe13f8906823f)) (q (w 0x1c443928751008a 0x47c552823f0dee 0xec22680510976 0x1a3c58082ef07ca) (w 0x2024170821918fa 0xee026876f0eae 0x2fec02e4045920a 0x1ce439287510172))) (q (q (w 0x150429f86f5000a 0x17bc15f89010066 0x357c0d88b6710a2 0x241c4858bc304fa) (w 0x94026876f046a 0xf940228aa50076 0xb8411f868f0192 0x31f400885a30eae)) (q (w 0x4fc10c87b51012 0x1d5c1708aa5009a 0xcc424880a2800b 0x6c45b3890b057e) (w 0x1c8439287330dee 0xf94012876f0432 0x2024170868f18fa 0x14409f805c80a3))))) (q (q (q (q (w 0x134002844f006e 0x202434780c9154a 0x1d5c10c82e1047e 0xde3728246800b) (w 0x220c43d82a71b95 0x14613e885104ce 0x1a3c1f28153011d 0x202463e81b705c2)) (q (w 0x113c5e8805d800a 0x6dc29087570476 0x31f41f281490f6a 0x1440482e10d1e) (w 0x2f0a047cb030432 0x1d5c10c827f00a6 0xf9400281b70076 0x202463e82e10d1e))) (q (q (w 0x442d18167106a 0x2142029c80918fa 0x1b9408c875b05fa 0x2f3a05cc04500a6) (w 0x6dc170868f07ca 0x326002880918fa 0xaec15f83310145 0x1740648001023a)) (q (w 0x2e400b81750003 0x1dbc10c86f70e72 0x1a3c1f28005036e 0x1764048c7d05c2) (w 0x834028803711e5 0x1314581875b10a2 0xb84347804500ba 0x14c19b87571012)))) (q (q (q (w 0x16a42eb403782ce 0x5d40a04045836e 0x1143da8b930192 0x1bdc38487df0f76) (w 0x1f3c08e80bf0e22 0x86445c83231c9e 0x140db803b0ede 0x31f4170868f07ca)) (q (w 0xee404804d006e 0x86437b87390001 0xf9400281b70ede 0x202463e82e10d1e) (w 0x2fc5a282bc8003 0x86415981750002 0xb8401b868f0ede 0x1d6c04740019012))) (q (q (w 0x1d5c11a8b49002e 0x202417080370d1e 0x9448580010076 0x164d783708003) (w 0x322a004c0cb0011 0x178c4d740178446 0xdc2012c0f7047a 0x2cfc690403785f6)) (q (w 0x1674625403b8b3e 0x14655c8b3e808b 0x14e23e828f063d 0x140c34a8a470025) (w 0x4e1c985970522 0x1762a4854b1965 0x11c18586c5020d 0x28e0588686811f)))))) (q (q (q (q (q (w 0x2322058c5bb0cf9 0x2e6264890d0af6 0x22c4428827510d9 0x1d448440bf9202) (w 0x252414940c9920a 0x1a2406440cb9316 0x41e27a85c081ef 0x19d208cc0110d15)) (q (w 0x179c1fc411d99da 0x162445b411f887e 0x2de4562413f9152 0x211a0a0c9f10d3e) (w 0x10ac247413f827e 0x5265ca851e8287 0xa0404980310129 0x26bc3c540318216))) (q (q (w 0x36c18982448127 0x118c0f483ac812b 0x36e545822f167e 0xa544e6800913d5) (w 0x33e06782008013 0x54e34d8acf0651 0x2e2408285fb0295 0x64451e88488297)) (q (w 0x764394803082af 0x89444d4031801e 0x27ac05689ca82cb 0xb4c16d80cd1136) (w 0x3361be8c5e815b 0x1b1c4e0416780c2 0x496092816e82eb 0x306a0b7c1e50d2d)))) (q (q (q (w 0x33400586e701f6 0x17bc18c80430b3e 0x4340b18595084e 0x18400c8299007a) (w 0x9443958090807b 0xb4417d80088087 0x15c251899c8123 0xacc55988d70886)) (q (w 0x21b441a82d50092 0x24042a0871c8093 0x1afc38685670de6 0x242c1b78373009e) (w 0x2694228845318de 0x1f2416b82d90f56 0x1d4c09d87c50f82 0x242410e84b10886))) (q (q (w 0x336135831d1342 0xc743bd886d118a 0xc744d080c881f7 0x16c207dc0fb04d6) (w 0x1bcc34d81970a8a 0x2154485870d0d7e 0x31bc1b78373009e 0x269422884530472)) (q (w 0xb643d587d90fde 0x1f1c3e082d305ae 0x1d4c09d87c50f86 0x29c18e84b10886) (w 0x42c1a1404f8c7a 0x29945e1413b8a4e 0xf6c05e8177918a 0x110c2788493092a))))) (q (q (q (q (w 0x6e440f87c90f66 0x4642d1868f0d16 0x12fc48588191012 0x11340308d8482f7) (w 0x5f40bd88e682fb 0x5ee25f88191012 0x5ec48584f11c45 0x22c464d8b8c82f7)) (q (w 0x226c4098703110a 0x5ec473806102fa 0x11e4479844d097e 0xe740b38c3082f7) (w 0x2cac276801902a2 0x242c030889b110a 0x11f400d883482fb 0x21b45fc880d0eb2))) (q (q (w 0x226c479868902fa 0x6e442844d00c2 0x299427681670821 0x21b42a38151120a) (w 0x202402687c90232 0x231400d8819103e 0x11e44798689097e 0x1134030889b0032)) (q (w 0x29c53a81188037 0x1f241e08904809b 0x5f625f855e82cf 0xeec19681650b65) (w 0x13c435588c5110a 0x1a24347868b0372 0x36a20b2c90b097e 0x299404c887d128e)))) (q (q (q (w 0x20443c187c9092a 0x1aac4828165100e 0x12fc150815102fa 0x242c2788443089a) (w 0x12fc0b3881082cb 0x1c2a0b3c90b09e2 0x22144368b071612 0x1a2c0dc85fd06d2)) (q (w 0x59c48284bf0d1e 0x13c40be86a703ba 0x170a0b3c1651216 0x784200816d025a) (w 0x270c30884eb0cba 0x163434581190b92 0x26046a1412d8dc2 0x176c20684d102da))) (q (q (w 0x184459b84eb0b7e 0x1b842c685471386 0x1c641b5871a82fb 0x77430684050b56) (w 0x2c1c59580d30d56 0xed40be8011110a 0x201c4d287830926 0x59c31e812d101a)) (q (w 0x11e425f855302ca 0x239c278844302f6 0x4b6479890b0036 0x175c40881b90d1d) (w 0xefc24986e90f72 0x24ec1b7879d0f96 0x240463389f508a2 0x774221863d118a)))))))) (q (q (q (q (q (q (q (w 0x1a9c69e85a3160e 0x23cc25f890b09e2 0x59e1698a8082cb 0x13c4353816513bd) (w 0x59a0b2c90b11e6 0x1a3c1da80990b92 0x124c24a868b0232 0x1e9c3d58783101a)) (q (w 0x2cac2f8889b02ca 0x13c422184bf0d4e 0x5da0b2c8f31216 0xf6c2d180bd0372) (w 0x4643478493092a 0x20243d987c90d16 0x12fc0b28819103e 0x23cc48584f10886))) (q (q (w 0x6c473812d110a 0x2ec050401b88f2 0x299443240bb8066 0x24140e384f116e6) (w 0x2dac48040bd91ce 0x1eac5b58130825b 0x12fc4828a650f8a 0x6447384f10886)) (q (w 0x4c6479890b089a 0x20b42fd877716e5 0x4c446388cb10ca 0x1ac00c88e709e2) (w 0x242c226847908fa 0x29ba098c01b11e6 0x2dcc3d389eb0f06 0x13c4436883516fa)))) (q (q (q (w 0x6c00c88e70886 0x12fc226868f05a6 0x36220b2c8f31216 0x12fc08c8547153e) (w 0x5920b3c01b11e6 0x596098816708fa 0x20b205ec0bd1215 0x2f20b3c86500ae)) (q (w 0x1f2423e8479058e 0x59440688110f56 0x23cc25f844d0262 0x37a40ed88b08263) (w 0x23cc48584bf089a 0x3ac44d80a70036 0x242c27888e700c2 0x113409881ed11e6))) (q (q (w 0x1320b2c01b08fa 0x23cc48584bf01d6 0xc00d844d03da 0x6c09881ed02ca) (w 0x13c423c82e28007 0x12fc001801911ce 0xe479890b089a 0x125407484050669)) (q (w 0x1aac026c1dd0926 0x53440389a50f06 0x1b8400482d317f6 0x239c221824d066e) (w 0x26226889b00c2 0x24ec39a80bb0681 0xaac2498495080a 0x5344d2878303ba))))) (q (q (q (q (w 0x113451882eb100e 0x3a62788443097e 0x1e0c355804d0d4d 0x38c5a8404d934a) (w 0x319c01a85271032 0xac458484891152 0x110c001863d16e6 0x6e43e087a709e2)) (q (w 0x201c345844d0d1e 0xd647984bf1216 0x218c071c28f12d1 0x201c34782d3006a) (w 0x226c026822b0f4e 0x110c00d824d097e 0xd6479890b09e2 0x224c169822301c5))) (q (q (w 0x12fc3d388070d1e 0x1bba026c01b11e6 0x16ac1af860d0a82 0x27c15c893b0e26) (w 0x2c142498495080a 0x1e0c35586a703ba 0xd4159804d134a 0x242c25f844309e2)) (q (w 0xd6001863d11e6 0x54444d803d0245 0x239c01ec01900c2 0x6c2268689006a) (w 0x1a2401e40358006 0xf6001801b089a 0x13c465380e910d9 0x242c01a803d11ce)))) (q (q (q (w 0x16a026c8f3097e 0x125452a81090066 0x1eac3c187c908a6 0x110c40688071022) (w 0x207c3e4813a8067 0x319202dc4bf1032 0x1a2c08c84930a76 0x12fc40487b314ae)) (q (w 0xca071c4f10886 0xce438c8bfb0e46 0x38c3e18527142e 0x1a9c0ee82ab0be2) (w 0x13c425f805b0d56 0x239c026828f046a 0x242c4798035007a 0xce001863d0036))) (q (q (w 0x28d201ac0530035 0x3fc3c78035024a 0x12fc11185b30a4e 0x270c37082950d12) (w 0x163400c88e709e2 0xc00d803302e2 0xd6479890b089a 0x13c401a81230011)) (q (w 0x270c2c6801911ce 0x113425f803302e2 0xc00d88f31216 0x262e582428007) (w 0x72c3d5880d1771 0x110c47984bf089a 0x6e001804711ce 0x19543f7857702f1)))))) (q (q (q (q (q (w 0x241408c8d6b101e 0x12fc22680a70036 0x4423c847d11e6 0xc03b80030982) (w 0x2cb40a188c48067 0x1f2405680b9044e 0x22c46b589050fde 0x29c00d880f1022)) (q (w 0x18a469a80110232 0x21c231815f005e 0x12fc226825704aa 0x11f402388e711e6) (w 0xc36586c708f2 0x72a00dc0330d06 0x8ac03482c30f56 0x117201ac44d0446))) (q (q (w 0x72c3d887031aaa 0x239c22188f3097e 0xf64368003008e 0x22c405681fd004d) (w 0x1b2c01a801b007a 0x1a2423c80330d8e 0x239c22188f3097e 0x6e23e8003008e)) (q (w 0xc23380030a52 0x8e4428401b8036 0x8940834027918a 0x361474682d30b92) (w 0xce25f8bfb0d16 0x203c48287ef02ad 0xd60088a1b0232 0x23cc25f8547014e)))) (q (q (q (w 0x29c25f8034807b 0x5d44798c17006b 0x22d2026c00308f2 0x26454813f0012) (w 0xf42b684611a41 0xc311847902ea 0x183c22081f280a7 0x1c0c013811b0222)) (q (w 0x204440987ef0f92 0x22c44428033101e 0x24142d1818d097e 0x23cc31180530d02) (w 0x154c02388e70d46 0x11f423c8175007a 0xd402680030036 0xc23c88f302ea))) (q (q (w 0xce3658768804f 0x1af2013c003004e 0x15cc0b08035967e 0xf601385950006) (w 0x381444d80fb1069 0x23cc06188b1110a 0x11f400d804711ce 0x2cfc234805d08f2)) (q (w 0x18b401780270b2a 0xf6001803d0c5e 0x23cc01e8033085d 0xce001847d0036) (w 0xd146c082ff1569 0x32ac619804b08ca 0x10bc08f8453054a 0xf5461b81750202))))) (q (q (q (q (w 0xcc1cd839906fe 0xec0088479002a 0x23cc25f80270b2a 0x110c344844d09ca) (w 0x6c001804711ce 0x2cc001402788fa 0xf601389008067 0x240c261847d085d)) (q (w 0x11e446289050fd6 0x6c00188f3007a 0x63c423403d8066 0x1fac462404b9046) (w 0x9c48088f308f2 0xfd4409404d9206 0x226c0d382d30d1e 0x63441a8885031e))) (q (q (w 0x239c25f88b108fa 0xcc01e801b008e 0xc02684c311e6 0x16cc3a988c480a7) (w 0x11f425f8689106a 0x13426188b1044a 0xf423c8053054a 0x23cc001804711ce)) (q (w 0x27c04d8b5e80b7 0x114c29f8541057a 0x201c3d5871b0eda 0x33416d821d101a) (w 0x24046cf889b1b0a 0x22c4462805b110a 0x11e402684c300a6 0x239c22188f3097e)))) (q (q (q (w 0x9c00d8003008e 0x2412001c03d046a 0xe23a80030066 0x152c2a4805f0c4d) (w 0x9e00188d68037 0x20bc43f81d518fd 0x19641a740338032 0xa0c209403d8696)) (q (w 0x14e3088660809b 0xd3202dc20d06a9 0x24a02ec20d053a 0x45a034c6e5161e) (w 0x1b942f189f1135e 0x2d3c07040778c96 0x1af40d28b3e8127 0x144520409b94da))) (q (q (w 0x10a4384409f8d9e 0x14fc2ab86eb0c82 0x2ce174823a815b 0x20743f7815711e5) (w 0x1d435f81e68173 0x40c195833c8187 0x24636b8090819b 0x128c23a877f11e5)) (q (w 0x110c4828475089a 0xc484807511ce 0x11f443688350d66 0x242404880c708ea) (w 0x2eba070c4790006 0x12c4353881f0f92 0x239c2788075014e 0x11d447988d71216))))))) (q (q (q (q (q (q (w 0x9e013890881c7 0x3a635f810f0185 0x3ee1818c2315cd 0x1a8400e821315cd) (w 0x11f400a80fb17ae 0x38c087867f08f2 0x11d40e4819f01d2 0x9c03a80c70122)) (q (w 0x38e03082990352 0x3ee27e854d1cc5 0x184070c0e111ad 0x2412080c6870d7e) (w 0x23cc2788e170172 0x18447380e91216 0x29c0718a1b0122 0x382048c07508ea))) (q (q (w 0x18404880b981e2 0x244341810e8123 0xca42dc8b4c8123 0x244349815902a6) (w 0x18411585c90202 0x24654f847500ea 0xb1412e8c010b85 0xc144b9806d1b02)) (q (w 0x1a0c0fb869b0a1e 0x258427e854d01f6 0x11d423e80610456 0x3860638a9f01c6) (w 0x181a05cc0610171 0x242c47384f1017a 0x2f425888d6817b 0x206c40f87ab0f92)))) (q (q (q (w 0x242c47984f11c2e 0x18447380b90186 0x11d423e80c700ea 0x3842d080908173) (w 0x38c11580b912c2 0x34167409180ea 0x242006c54d0b72 0x25cc2df409188f2)) (q (w 0x9a05cc95712b2 0x2142048c46f0122 0x2f606489010afa 0xf3c0cc83eb08bd) (w 0x3861ae856c8187 0x171c1b38d730599 0x2444ac82490292 0x38e23780610d7e))) (q (q (w 0x6cc01c85550159 0xec41308a63092a 0x22c447984a3064e 0x21b448088e70a82) (w 0x1d6447384430e36 0x1fbc38188d7120a 0x206440e88210f66 0x1acc44282091036)) (q (w 0xe6407040ad9216 0x2443388215015a 0x1afc063807500c2 0x69454a80e18dae) (w 0x172427e846f01c6 0x32071c5e1016e 0x1784338800d8cde 0xdb2074c4fd12b2))))) (q (q (q (q (w 0x2b41cc8479078e 0x172406380750b6a 0x24436b85e1016e 0x85423780610d7e) (w 0x38207dc0e912aa 0x255407d80e3005a 0x2dc2e4846f01d2 0x13f44ac85e1001a)) (q (w 0x31c2ef80ac81c3 0x8542f080b70b92 0x1d423780610122 0x2de0b782cc815b) (w 0x3435b8d0d0159 0x7242f080d1016e 0x256423780e1021e 0x2b64aa809109fa))) (q (q (w 0x256405685b70599 0x1784070810f01a2 0x25642f0800d0ce2 0x2cc050400d89fa) (w 0xd7c37987370176 0x1254249803901ce 0x206409087590f66 0xec40cd8a631036)) (q (w 0xe610b826113fa 0x28645584b1115d 0x334378872701bd 0x9840d986fd0476) (w 0x12c44338173042e 0x1d943ac8327096a 0x2b641087031036 0x9840d980930679)))) (q (q (q (w 0x141406284b9042e 0x1c0c05688d510d6 0x206c41087590eca 0x3372049c0a1064e) (w 0x52c2a386710582 0x1aac35480ad8be2 0xf5c48583270126 0xb4c18289570d7e)) (q (w 0x12bc05086a1021e 0x1844738091110a 0x2be4063807508de 0x1840564093801a) (w 0x2b6182807508de 0x1d643818b9b09a5 0x2b4354881b1042 0x754169895707ae))) (q (q (w 0x13ec27c8075020a 0x31c4358261042e 0x239c27888af064e 0x3457c846f00c2) (w 0x682056c091110a 0x2a54059c3990cfe 0x213c13a88f50a8e 0x2b4350869b0392)) (q (w 0x414278886b115e 0x1844738091110a 0x2be4063807508de 0x242a056c4fd001a) (w 0x2b627680ad0a6e 0xe205bc6bf0981 0xcec0fd8843030e 0x22c4473832704d2)))))) (q (q (q (q (q (w 0xacc4108703120a 0x2ee0308091110a 0x1a9c2a385f10171 0x72416980bb0412) (w 0x31c03a810f0d36 0x244049800d15f2 0x2b423780b71216 0x2a540b68d0c8173)) (q (w 0x1a9c2a38c190be2 0x1d405d80c58412 0x13f40068af9018e 0x2dc48580910126) (w 0x2ee16980ad08de 0x15341e28a870ce1 0x8a40b940cd92ae 0x24444283270762))) (q (q (w 0x70c158886281a3 0x3604037850501a2 0x2554048806100da 0x22aa036c7650f56) (w 0x2643a588670066 0x184473809100da 0x82440c87b31036 0x33454a854708fa)) (q (w 0x1d416983050176 0x13f40068af9018e 0x2dc48580910126 0x6fa019c0ad08de) (w 0x1c6c22181c318b2 0x14ec2a380a9042e 0x2212036c76511ce 0x24144858091017e)))) (q (q (q (w 0x2a540598075018e 0x724062881b00da 0x2b405c80330d42 0x3457c80c700ea) (w 0x242c048888509fa 0x362378061016e 0x34019c46f004d 0xe4436400d88ea)) (q (w 0xacc50e84b109e2 0x31c03088e70886 0x242404888851216 0xe645888d70006) (w 0xe436b82fb02a5 0x1d423a8061001a 0x3c446b80031212 0x11bc46b80031212))) (q (q (w 0x149c215861c8073 0x29fc3ed406d8a4a 0xc9c04b40938182 0xe44858d351162) (w 0x31c03088e70886 0x724172800d00ea 0x2214001890908ea 0x7c41a40978122)) (q (w 0xb4c43688e70886 0x25c35f847d0d3a 0x3469a8091110a 0x72406380610072) (w 0x235c001890908ea 0x26ec428401f88de 0x2214480886d042e 0x1a2405e80a71a6a))))) (q (q (q (q (w 0x31c03088e70886 0x7c0488039001a 0x24c46a409791ae 0xc46d88d91096) (w 0x221448280971212 0x7c01c800d0122 0x11bc23a806111ce 0x3403a8026801b)) (q (w 0x1d4019400d88de 0x108c6938030803f 0x11f44178281001e 0x1e5c3e487031576) (w 0x2044409872f0eca 0xf642c18747101a 0x23544258019117e 0x11d4006889b1156))) (q (q (w 0x1afc051400f8006 0x3414d4031851e 0x346a1403388ea 0x18607689088073) (w 0x14ac29384b11c3d 0x6e337801a8123 0x36445588fb105d 0x3444d890b08de)) (q (w 0x24e4848003143a 0x3444d8dd302d1 0x25e484800308ea 0x60c02585af0e8d) (w 0x221423a800d1136 0x242450e84b3031a 0x287405380088097 0x1cc4b04009916e)))) (q (q (q (w 0x239c02580090a8e 0x24240c68093008e 0x2623e806108f2 0x12e23e846f015d) (w 0x73c02389a111cd 0x1b9c455882f1ba6 0x12c004856708de 0x11d4006889b08fa)) (q (w 0x1844848003143a 0x63423780968013 0x12e02380090b2a 0xc025848311ad) (w 0x13c4095404b9212 0x3450e88e70966 0x3ac05340739216 0x201c4d28ad508de))) (q (q (w 0x3a02049c00d1136 0x242c039809308de 0x3448484750096 0x12e004859500c2) (w 0x12c23e8063015d 0x1b22004c0090b2a 0x12e50d88c50856 0x305c030c21b11ad)) (q (w 0x18e07588e7143a 0x1f044d28a2f1161 0x13c446b84b100da 0x239c03186bf1216) (w 0x2874006889b01d6 0x1ce004847908de 0x13b447384b100d9 0x32c40378469136a))))))))) (q (q (q (q (q (q (q (q (w 0x266c3b287c9039e 0xe64005881b103e 0x8546198945029e 0x22141b1890b19f6) (w 0x1ac01d859f0ce2 0x151c03982a50b2a 0x11bc50e800d1136 0x2403a8479002a)) (q (w 0x42c258882e8017 0x207c3e4809100da 0x22c4485894509e2 0x159c03586bf110a) (w 0x287423a800d1136 0x104473847908de 0x12a035c0090016 0xc8c27886af102a))) (q (q (w 0x226c35f88b11216 0x239c03a8a1d001a 0x1a8c030404b8082 0x1da44854061943a) (w 0x239c035804b00c2 0x2423c800b0082 0x1e1c425400b88de 0x2a025c8ab117e)) (q (w 0x3dc004400b88fa 0x1d4005890480c3 0x12c46e400b8012 0x4bc036874e8097) (w 0x207c3e4804b0962 0x11d4006889b0d4e 0x12e50e88e709e2 0x29c2a383610821)))) (q (q (q (w 0x18a035c5f100ea 0x11bc2ca80610cfe 0x2c0358075014e 0x1b448240098012) (w 0x340e2881f0f92 0x64473890b09e2 0x674048400b943a 0x20bc46e83230216)) (q (w 0x2c27884b10142 0x11d4006889b1216 0x2e00c88e7143a 0x1862578bcd03dd) (w 0x387c40887c90979 0x3614455882f11ba 0x130435f89090006 0x287423a800b00c2))) (q (q (w 0x24237801908fa 0x29ca030c479001a 0xb6c0858cd905e6 0x2364455882f001e) (w 0x1d448481ef0006 0x287423a847900c2 0x11bc00c88e708fa 0x3e006889b0012)) (q (w 0x242404b8003039d 0xc4025890a80c3 0x29c02084790012 0xc6237800f00ea) (w 0x208c424804f10ad 0x1d4006889b1096 0x245a025c04111ce 0x25b43f488c90472))))) (q (q (q (q (w 0xc7402581550196 0x226c10e8075014e 0x200c45b404b801a 0x12c0e188b5108e) (w 0x63410e890108de 0x1043bc8031110a 0x2874006889b00ea 0xc623c800f0012)) (q (w 0x11e43bc846f0109 0x240068003001e 0xc600f80311212 0xc45581d5194d) (w 0x242448580d90032 0x226c03a8cd908de 0xc40048475001a 0x2e237800a8097))) (q (q (w 0xc61787c30c0d 0x11d44848d4f03de 0x7e2027c8e7143a 0x191c481809d0772) (w 0x1fbc3a5849317be 0x29943e187c70f66 0x231448284430856 0xf5c473800d1136)) (q (w 0x235c3be80830046 0x13c35f8a4b0aee 0xc4004800b0156 0x3c23c804b014e) (w 0x1f240484063943a 0x1724320810b0fe6 0x1a642b1882f11ba 0x11d403184af0962)))) (q (q (q (w 0x292c2bb88e7014e 0x2ac50e804f0d7e 0x11e4025800b001e 0x1c1a027c0310012) (w 0x1eac3f7845300aa 0x20d43a987c50f8e 0xf5c4828443118a 0x292c04180230aee)) (q (w 0xc48486bf0efa 0x13cc277800b014e 0x2423c88b1009e 0x3c02580ab11ce) (w 0x128c46b8a1d0062 0xc400780ab08ea 0x90c45f400988de 0x29c4848d4f0006))) (q (q (w 0x2623e8008801f 0x3444d84750246 0x8643ac81c08063 0xcc26082368097) (w 0x59c11c88228067 0x12c4ce87ed00ae 0x12e10c844d05aa 0x1e6432382df03e1)) (q (w 0x4f427784f30fde 0x1dfc3d6842b133a 0x211c09f805707c6 0x12c41582b11152) (w 0x7c006889b0432 0x110c0048315089a 0x242a025ca1d0962 0x1dfc2f884f1045e)))))) (q (q (q (q (q (w 0x287422184b10096 0x11e448280031212 0x7c553847d033e 0xabc04389b48097) (w 0x151c08685cd0732 0x242402588e70082 0x102025caa70006 0x7d44ce404181de)) (q (w 0x10447384430962 0xc48480570096 0x11f40cf8315143a 0x8640048aa7089a) (w 0x11f441a800d1136 0xca020c00910da 0x11d4006800b0d7e 0x10400c801f0012))) (q (q (w 0x2a9c0018909089a 0x212a005c47908fa 0x12cc46e8867030a 0x7c0048a1d0006) (w 0x2214006889b063a 0x1afc12740338016 0x2423a800d0083 0x12e023846f003e)) (q (w 0xec025847d00c1 0x2afc237800b008e 0x11bc004800d08ea 0x34020800e8077) (w 0x7c0048a1d08ea 0x11c473846f08f2 0xc01988aa801f 0x3c60b86bf1212)))) (q (q (q (w 0x286c237804711ce 0xc401d8479003e 0x240400f803b120a 0x6402488e6801f) (w 0x226c237800f0aa6 0x11d4004800d0016 0x322004c47d1162 0x2e0018bab025a)) (q (w 0x239c258890b09e2 0x114c5b2886c801f 0x34d4559871d135a 0x2424221800d01b6) (w 0x239c25880090006 0x3c00484c3001e 0x234553847511e6 0x11bc01380f1001f))) (q (q (w 0x640068d908033 0x7c23789090006 0x2bfc04580d4804f 0x20bc442852d04ca) (w 0x9c23e819f1a5e 0x158c00c890b001e 0x235400f8bab073e 0x43e187630432)) (q (w 0x2424237800310ce 0xe2000c00d1136 0x400780190636 0x2a000c4750012) (w 0x241447986b30436 0x1b5c03a890b0946 0xc48480a511ce 0x11d4004800111ae))))) (q (q (q (q (w 0x2c261808e8017 0x235c001890900ea 0x11bc23a80090002 0x22c2001c9070003) (w 0x33c59f4009813e 0xc03e86bd0136 0x2e58680090c26 0x244838a591069)) (q (w 0x11ec1f0400d8002 0x1f419b81ff098e 0x4004800d120e 0x13ac15a897a801b) (w 0x3460b86530c02 0x2e02385dd0016 0x360008dab09d5 0x170400681e50069))) (q (q (w 0x3600586130a8e 0x2c2007c6130069 0x37c4446401999da 0x6400088a310b2) (w 0x2d0449785508033 0x419b873b0032 0x241c6768dae8033 0x19f200fc001066e)) (q (w 0x7fc0018ced0506 0x240068019003e 0x66023816b182a 0x20442a8868f1241) (w 0x7bc12f84970f72 0xfc0a380c31a3e 0x2f4c01083f30132 0x19bc2a683b5079e)))) (q (q (q (w 0x27ec2e085c305a6 0x1af42768019034a 0x3c01680290346 0xcdc309804711ce) (w 0x2c60a816b0012 0x1562005c001001a 0x2ca41458223164a 0x11ec1b2867c801f)) (q (w 0x2404436883504f2 0xc03e800f14b2 0x26004800d0016 0x2e0c582a90029) (w 0x1822006c0010915 0x4315400f8002 0x600085868033 0x16444f6866f15b1))) (q (q (w 0x862bf8674803f 0x9e040816304b5 0xa00fc97d003d 0x2448540299abe) (w 0x9e14b80268013 0x83a016c5470649 0x1b740124031853a 0xce17c80f2804b)) (q (w 0x239a01ac0dd0265 0xf2c47340398a22 0xfe26788e68077 0x239a020c4ff11cd) (w 0x136447340478a2a 0x12e26d88e68093 0x239a027c3c911cd 0x20f447340559ab6))))))) (q (q (q (q (q (q (w 0x18e25388e680c3 0x2d2035c4a511cd 0x1234003406d891a 0x1be24684e6800f) (w 0x302200ec01d0069 0x6a01ac6c100a2 0x88c146807904b2 0x81a00dc54b0a92)) (q (w 0x1b6c4c7405188f6 0x1a6402489ae80e7 0xe401740758d36 0x1b6c7284079808e) (w 0x8e02480228107 0x3602024ca010595 0x12c011405580aa 0x83400586048047))) (q (q (w 0x12bc5d8803e8017 0x12e257806a807f 0x2161cd840f067d 0xc02045c31114b9) (w 0x2b24031408d896e 0x1a6434e81cd00d6 0x19ac15c849480c7 0x22c4142883480d7)) (q (w 0x1060208062811f 0x16622184b900b1 0x8a031c0271069 0x304a048cbc51a46) (w 0x11ec2ba40938036 0x296433a8835012f 0x3a6c00d8da08137 0x1f452c8679106a)))) (q (q (q (w 0x6e458809b1162 0x25c33a407d8006 0x26e0728206812f 0x19d40008013001d) (w 0x666d809b00fa 0x19e204dce4d10a1 0x2f0403e409d9676 0x2860008002813f)) (q (w 0x1b6c30885d90251 0x4e400540a380fa 0x9c00a8a288017 0x53c00540278522) (w 0x1d7c644800b8df2 0x16443d387b11292 0xb740ca85f4814b 0x1bac0a787091912))) (q (q (w 0x10c03b80710ade 0xfc1b983a500d2 0xcb4052845500b2 0x110c03e80250b22) (w 0x19ec017811500ae 0x14ec2a28c3f1416 0x110c22a836f0b22 0x28401280a500ae)) (q (w 0x1d7c005404380fa 0x2e2c8866d0592 0x14ec0218c3f0c85 0x1f401284430016) (w 0xfc020832d0142 0x15c26f889b014a 0x20d41d0886d118a 0x1b6c48588851206))))) (q (q (q (q (w 0x9c01480a31876 0x11dc001820d0b22 0x235c050807d004a 0x8c50a400b88d6) (w 0x1b6c03a85e513e2 0x9c266403f80fa 0x28403e820d0b22 0x3d400c40278006)) (q (w 0x15942ad40199422 0x26bc00c897d0cca 0x9c23d839313e6 0x164403e820d0db6) (w 0x2844df800b0142 0x34a4462400b80fa 0x94480883510da 0x2c050807d0006))) (q (q (w 0x36006801988ee 0x167436d89f30009 0x6d2002c07d041a 0x21b447988350742) (w 0xa4450740259a6a 0x64050807d004a 0x27cc4d788d70016 0x1f4106859d0db6)) (q (w 0x96050800d000a 0x11434f80d70ab9 0x167436d89f3135e 0x1a72013c07d041a) (w 0x27cc4d780250046 0x1f4106859d0db6 0x3400280270bca 0x28401a800b0032)))) (q (q (q (w 0xc0058088800b 0x2844df800508f6 0x276c4d9400580fa 0x1403e86db0616) (w 0xd46a180058142 0x1f401b800b8142 0x282c2a8400d8142 0x1c00e80830cae)) (q (w 0x4d457a8c11026e 0x2cc41a8820b0356 0xfc5718af70136 0x2754115809f1806) (w 0xc006800b05f6 0x1f405086db000a 0x1b6c0338140800f 0x1ba005c07d0616))) (q (q (w 0x315c039809507ee 0x2c03e86db0122 0x1f400382230512 0x9c433c40078142) (w 0x1c0028851110a 0x11cc5bf40078006 0x1c002886d1646 0xc0038477106a)) (q (w 0x1436c8000800b 0x28aa000c003000e 0x2422002c20d0b22 0x11cc04440078002) (w 0x21b413f85ac8017 0x103c35a400d8cf2 0x1b3c10683f10cca 0x7a00cc5910c32)))))) (q (q (q (q (q (w 0x1400a81630d4a 0x140108900800b 0xa443688c517d2 0x3433c825f1d36) (w 0x161488004801b 0x18a006c00d0005 0x19e40148be904fe 0xc0068cdb10da)) (q (w 0x160098004801b 0x18441f3840d140d 0x4e2e4801100a6 0x1a9a000c0010bd9) (w 0x12cc46a401581fa 0x7e1c78e66803b 0x2bcc34584b711a9 0x8e0ff800c8043))) (q (q (w 0x32012c03b083d 0x184404540279a06 0x7625b801c8053 0x9200cc2410031) (w 0x39b46b040258c2a 0x41f6804f0062 0x941068661083e 0x2ef43894031801a)) (q (w 0x23641de82b7032e 0x1e441c58561121a 0x1c643ce8357029e 0xcbc2038e65002e) (w 0x262c4d28b050d52 0x34d4485800d0fae 0x12c08c401791e6 0x17c420b8017100e)))) (q (q (q (w 0xfec21880250062 0x1e42348087005e 0x88c512825f08da 0x11ec00f859d073e) (w 0x3fc01e4017801a 0x1f2448584f10a4e 0x2c3457983091022 0x198200fc00d0b92)) (q (w 0x26da012c4310c2a 0x92018c00d1442 0x2340ad401f803e 0x26e406984f100d6) (w 0x201c4d287831216 0x7c69a80110232 0x5c236801d11e6 0xc4106825f0b3a))) (q (q (w 0x2240068223144a 0x4608e889b0cf2 0x4433c80971af1 0x20d414388508023) (w 0x1c0058010802f 0x19e4011808e8017 0x2e00585c50016 0x97c00b81270019)) (q (w 0x1633c800b000a 0x97c0138b750099 0x14111800b0cf2 0x40364005801a) (w 0x39fc02f8d810072 0x281c19f866f0cc2 0x282c04281df06c2 0x1644015861b0736))))) (q (q (q (q (w 0x1db46d84001801a 0x44c01082d3100e 0x17c6c0809900c2 0x5446a4011801a) (w 0x17c4276804701a6 0x441cc836108d2 0x5140d68ba88023 0xbc01681610c0a)) (q (w 0x19e412f801112fa 0x11ec2c880130002 0x3e2008c00d041a 0x1a009c00d02ba) (w 0x19e412f80130022 0x39fc4be8b208023 0x1a00ac07f00f6 0x1a9c40c88091c02))) (q (q (w 0x17c408984ed05a6 0xe641b0802f08d2 0x443378c33187e 0x4c00a820d0002) (w 0x342c8867904be 0x1423b84711216 0x19e40028d790016 0x11ec5bf86748003)) (q (w 0x1400083828017 0x19e400285bd0cf2 0x346818cdb0003 0x16000820701ca) (w 0x4633c8471002d 0x19e400b800100a1 0x2044db4001800a 0xcc66d4005801a)))) (q (q (q (w 0x41118c63000a 0x640444005801a 0x11ec103847b0002 0x1633c80051af2) (w 0x19e400280170016 0x3430c8092800b 0x81c23d80010112 0x19e400285bd08f6)) (q (w 0x19e4002808f0016 0x251c3678dd88003 0x16006820d05ea 0xd8400a805f00a9) (w 0x4c2bb800d044a 0xa7c33a857512fa 0xbd4106811308f6 0x32ea009c00d0002))) (q (q (w 0xa429c85c9100e 0x417a82250012 0x201a004c00d0886 0x2408c890b0a72) (w 0x23cc2ba80130886 0x235c11286751a5e 0x16c002806508f6 0x3400082f5053e)) (q (w 0x16028800b000e 0xa8c0008b1f0ae9 0x171423d8675001a 0x32002c00b000a) (w 0xbd40064007853a 0x2e112800c8013 0x32009c2450019 0xa2400640158496)))))))) (q (q (q (w 0x663df800c802f 0x62006c05d0019 0x3437282cb15c6 0x400480050016) (w 0x280463c8014801b 0x44f58a6d002e 0x3400d4015800a 0x2c0248012801b)) (q (w 0x1c0008009000a 0x19d4236800e800f 0x1e00d8007001a 0x2400a400b8022) (w 0x2c002809d0002 0x13433c4001800e 0xc00380050002 0x0))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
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
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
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
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z539 := (m.upC 11 0 [9, 15, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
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
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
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
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z966 := (m.upC 19 0 [17, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1009 := (m.upC 20 0 [21, 16, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1139 := (m.upC 22 1 [23, 20, 6] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1216 := (m.sepC 24 (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1716 := (m.lowC 33 0 [32, 35, 37, 49, 1] (by decide))
  have Z1718 := (m.lowC 33 0 [32, 37, 41, 49, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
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
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1783 := (m.upC 34 1 [32, 38, 42] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1815 := (m.upC 35 0 [33, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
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
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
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
  have Z2598 := (m.upC 50 0 [51, 48, 18] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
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
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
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
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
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
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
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
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3831 := (m.bitC 55 4 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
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
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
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
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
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
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4140 := (m.pairC 47 0 49 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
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
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h50 h58 h59 h61 h64 h95 h105 h107 h108 h114 h122 h123 h125 h188
  have u50 := negOk (f:=f) (i:=50) (fun eq => h50 ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u95 := negOk (f:=f) (i:=95) (fun eq => h95 ((cell (p:=z) (x:=30) (s:=1) (by decide) (by decide)).mp eq))
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u108 := posOk (f:=f) (i:=108) ((cell (p:=z) (x:=43) (s:=1) (by decide) (by decide)).mpr h108)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := negOk (f:=f) (i:=188) (fun eq => h188 ((endpointIff z 59 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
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
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3861,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1194,(R u7 Z1968 7),Z2817⟩,⟨⟨(R u107 Z510 107),Z4068,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1392,(R u108 Z2263 108),Z3096⟩,⟨⟨Z746,(R (R Z4147 u50 50) u114 114),Z746,Z746⟩,Z1514,Z2410,Z3337⟩,⟨Z976,(R (R Z1744 u66 66) u114 114),Z2656,Z3619⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3886,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u57 Z1232 57),Z2011,Z2841⟩,⟨⟨(R Z601 u5 5),Z4086,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1414,Z2311,(R (R Z3209 u122 122) u125 125)⟩,⟨⟨(R u1 Z808 1),Z4165,(R u1 Z808 1),(R u1 Z808 1)⟩,Z1537,Z2435,Z3412⟩,⟨Z1041,Z1800,(R Z2696 u114 114),Z3670⟩⟩,⟨⟨⟨(R u65 Z402 65),Z4031,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1312,(R Z2063 u72 72),(R Z2880 u64 64)⟩,⟨⟨(R u6 Z644 6),Z4104,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1459,Z2342,Z3292⟩,⟨Z873,(R Z1612 u64 64),(R u57 Z2503 57),Z3495⟩,⟨(R u70 Z1093 70),Z1880,(R Z2748 u125 125),Z3758⟩⟩,⟨⟨⟨Z453,Z4049,Z453,Z453⟩,Z1376,(R u108 (R u107 Z2201 107) 108),Z2908⟩,⟨⟨(R u7 Z691 7),Z4121,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1488,Z2372,Z3308⟩,⟨Z931,(R u65 Z1670 65),(R Z2620 u59 59),Z3572⟩,⟨(R u71 Z1142 71),(R u6 Z1923 6),Z2788,Z3817⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3874,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1202,(R u7 Z1978 7),Z2823⟩,⟨⟨(R Z521 u67 67),Z4072,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1402,(R u108 Z2269 108),Z3158⟩,⟨⟨Z755,(R (R Z4151 u50 50) u114 114),Z755,Z755⟩,Z1519,(R u107 Z2414 107),Z3372⟩,⟨Z999,Z1752,Z2666,Z3635⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4018,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u121 Z1252 121),Z2025,Z2846⟩,⟨⟨Z618,Z4090,Z618,Z618⟩,Z1418,(R Z2326 u125 125),(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z826 65),Z1543,(R Z2459 u64 64),Z3425⟩,⟨(R Z1051 u69 69),(R Z1824 u44 44),Z2707,Z3708⟩⟩,⟨⟨⟨(R Z417 u105 105),Z4036,(R Z417 u105 105),(R Z417 u105 105)⟩,(R Z1320 u122 122),(R u57 Z2081 57),(R Z2885 u64 64)⟩,⟨⟨(R u6 Z651 6),Z4108,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1476 u95 95) u125 125),Z2348,Z3296⟩,⟨(R (R Z895 u66 66) u114 114),Z1628,(R u121 Z2528 121),Z3517⟩,⟨(R u70 Z1100 70),Z1889,Z2753,Z3762⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4054,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1380,(R (R u107 (R Z2222 u105 105) 107) u123 123),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z700 7),Z4134,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1493,Z2378,Z3316⟩,⟨Z939,(R u65 Z1682 65),Z2636,Z3578⟩,⟨(R u71 Z1155 71),(R u70 Z1938 70),(R Z2801 u114 114),Z3826⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3878,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R Z1212 u72 72),(R u71 Z1994 71),Z2833⟩,⟨⟨(R Z551 u44 44),Z4076,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1406,Z2283,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z768,Z4155,Z768,Z768⟩,Z1525,(R u107 Z2419 107),Z3378⟩,⟨Z1003,Z1775,Z2680,Z3645⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4023,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1260 121),Z2043,Z2853⟩,⟨⟨(R Z627 u69 69),(R (R Z4095 u50 50) u114 114),(R Z627 u69 69),(R Z627 u69 69)⟩,Z1422,Z2330,(R (R Z3237 u59 59) u61 61)⟩,⟨(R u65 Z834 65),Z1550,(R u108 Z2467 108),Z3437⟩,⟨(R u6 Z1067 6),(R u108 Z1839 108),(R Z2722 u61 61),Z3715⟩⟩,⟨⟨⟨Z431,(R (R Z4041 u50 50) u114 114),Z431,Z431⟩,(R Z1345 u59 59),(R (R Z2138 u44 44) u58 58),Z2894⟩,⟨⟨(R u70 Z668 70),Z4112,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1480 u95 95) u125 125),Z2359,Z3300⟩,⟨Z902,(R Z1637 u95 95),(R Z2537 u114 114),Z3524⟩,⟨Z1110,(R Z1901 u69 69),Z2762,Z3786⟩⟩,⟨⟨⟨Z477,Z4058,Z477,Z477⟩,Z1384,(R u108 (R u107 Z2253 107) 108),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u71 Z714 71),Z4139,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1500,Z2385,Z3320⟩,⟨(R Z948 u67 67),Z1698,(R Z2644 u123 123),Z3593⟩,⟨Z1170,(R u70 Z1947 70),Z2806,Z3830⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z3882,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1223 57),(R u71 Z2002 71),Z2837⟩,⟨⟨Z580,Z4082,Z580,Z580⟩,Z1410,(R Z2301 u61 61),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z784,Z4160,Z784,Z784⟩,Z1532,Z2424,Z3385⟩,⟨(R Z1027 u5 5),(R u107 Z1786 107),Z2690,Z3656⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4027,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1291 u58 58),Z2054,Z2857⟩,⟨⟨(R u6 Z635 6),Z4099,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1440,Z2336,(R (R (R Z3260 u95 95) u123 123) u125 125)⟩,⟨Z845,Z1590,Z2485,Z3446⟩,⟨(R u6 Z1077 6),Z1866,Z2733,Z3739⟩⟩,⟨⟨⟨Z440,Z4045,Z440,Z440⟩,(R Z1372 u123 123),(R (R Z2143 u44 44) u58 58),Z2900⟩,⟨⟨(R u70 Z676 70),Z4117,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1484,Z2363,Z3304⟩,⟨Z916,(R u1 Z1644 1),(R Z2615 u59 59),Z3566⟩,⟨(R u7 Z1126 7),(R u6 Z1909 6),Z2781,Z3803⟩⟩,⟨⟨⟨Z503,Z4063,Z503,Z503⟩,Z1388,(R u108 (R u107 Z2257 107) 108),(R (R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z727 71),Z4143,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1510,Z2396,Z3328⟩,⟨Z955,Z1721,Z2652,Z3613⟩,⟨Z1178,Z1952,Z2810,Z3837⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3866,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1196,(R u7 Z1971 7),Z2819⟩,⟨⟨(R u107 Z513 107),Z4069,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1393,(R u108 Z2265 108),(R u108 Z3097 108)⟩,⟨⟨Z749,(R (R Z4148 u50 50) u114 114),Z749,Z749⟩,Z1516,Z2411,Z3339⟩,⟨Z978,(R (R Z1745 u66 66) u114 114),Z2657,Z3620⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4015,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u121 Z1246 121),Z2016,Z2843⟩,⟨⟨(R Z602 u5 5),Z4087,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1415,Z2317,Z3211⟩,⟨⟨(R u1 Z811 1),Z4166,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1538,Z2437,Z3415⟩,⟨Z1043,Z1805,Z2700,Z3689⟩⟩,⟨⟨⟨(R u65 Z405 65),Z4032,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1317 u122 122),(R u57 Z2070 57),(R Z2881 u64 64)⟩,⟨⟨(R u6 Z647 6),Z4105,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1460,Z2343,Z3293⟩,⟨Z876,(R Z1613 u64 64),(R u57 Z2505 57),Z3509⟩,⟨(R u70 Z1095 70),Z1883,(R Z2750 u125 125),Z3759⟩⟩,⟨⟨⟨Z457,Z4050,Z457,Z457⟩,Z1377,(R u108 (R u107 Z2203 107) 108),Z2909⟩,⟨⟨(R u7 Z694 7),Z4122,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1490,Z2374,Z3309⟩,⟨Z933,(R u65 Z1673 65),Z2624,Z3574⟩,⟨(R u71 Z1146 71),(R u6 Z1924 6),Z2793,Z3823⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3875,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1204,(R u71 Z1988 71),Z2824⟩,⟨⟨Z528,Z4073,Z528,Z528⟩,Z1403,(R u108 Z2275 108),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z758,(R (R Z4152 u50 50) u114 114),Z758,Z758⟩,Z1520,(R u107 Z2415 107),Z3373⟩,⟨Z1000,(R (R Z1768 u3 3) u43 43),Z2667,Z3641⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4019,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u121 Z1255 121),Z2028,Z2847⟩,⟨⟨Z619,Z4091,Z619,Z619⟩,Z1419,(R (R Z2327 u105 105) u125 125),(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z828 65),Z1544,(R (R Z2460 u44 44) u64 64),Z3432⟩,⟨(R Z1053 u69 69),(R Z1825 u44 44),Z2712,Z3710⟩⟩,⟨⟨⟨Z421,Z4037,Z421,Z421⟩,(R Z1321 u122 122),(R u57 Z2083 57),Z2889⟩,⟨⟨(R u70 Z661 70),Z4109,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1477 u95 95) u125 125),Z2351,Z3297⟩,⟨(R (R Z896 u66 66) u114 114),(R Z1634 u95 95),(R u121 Z2529 121),Z3519⟩,⟨(R u70 Z1102 70),Z1892,Z2755,Z3763⟩⟩,⟨⟨⟨(R Z469 u66 66),Z4055,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1381,(R u108 (R u107 Z2250 107) 108),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z701 7),Z4136,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1494,Z2381,Z3317⟩,⟨Z942,(R u65 Z1685 65),Z2639,Z3579⟩,⟨(R Z1158 u95 95),(R u70 Z1940 70),(R Z2802 u114 114),Z3827⟩⟩⟩,⟨⟨⟨⟨Z187,Z3879,Z187,Z187⟩,(R Z1213 u72 72),(R u71 Z1997 71),Z2834⟩,⟨⟨(R Z552 u44 44),Z4077,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1407,(R Z2297 u61 61),Z3198⟩,⟨⟨Z771,Z4156,Z771,Z771⟩,Z1526,(R u107 Z2420 107),Z3380⟩,⟨Z1009,(R u107 Z1780 107),Z2681,Z3652⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4024,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1261 121),Z2045,Z2854⟩,⟨⟨(R Z628 u69 69),Z4096,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1428,Z2332,Z3245⟩,⟨(R u65 Z835 65),Z1553,(R u108 Z2472 108),Z3441⟩,⟨(R u6 Z1069 6),(R u108 Z1842 108),(R Z2726 u61 61),Z3733⟩⟩,⟨⟨⟨Z433,Z4042,Z433,Z433⟩,(R Z1348 u59 59),(R (R Z2140 u44 44) u58 58),Z2896⟩,⟨⟨(R u70 Z670 70),Z4114,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1481,Z2360,Z3301⟩,⟨Z905,(R Z1638 u95 95),Z2594,Z3545⟩,⟨(R u7 Z1113 7),(R Z1903 u69 69),Z2767,Z3787⟩⟩,⟨⟨⟨Z480,Z4059,Z480,Z480⟩,Z1385,(R u108 (R u107 Z2254 107) 108),Z3052⟩,⟨⟨(R u71 Z717 71),(R (R Z4140 u50 50) u114 114),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1502,Z2386,Z3321⟩,⟨(R Z950 u67 67),Z1704,(R Z2645 u123 123),Z3596⟩,⟨Z1172,(R u70 Z1949 70),Z2807,Z3831⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3883,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1225 57),(R u71 Z2003 71),Z2838⟩,⟨⟨Z590,(R (R Z4083 u50 50) u114 114),Z590,Z590⟩,Z1411,(R Z2302 u61 61),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨(R Z787 u72 72),Z4161,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1533,(R u107 Z2425 107),Z3386⟩,⟨Z1032,(R u107 Z1789 107),Z2691,Z3661⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4028,(R u1 Z386 1),(R u1 Z386 1)⟩,(R Z1292 u58 58),(R Z2059 u72 72),Z2858⟩,⟨⟨(R u6 Z638 6),Z4100,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1450 u61 61),Z2339,(R (R Z3261 u95 95) u125 125)⟩,⟨Z847,(R Z1609 u64 64),Z2488,Z3469⟩,⟨(R u70 Z1086 70),Z1869,Z2736,Z3746⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4046,(R Z442 u2 2),(R Z442 u2 2)⟩,(R (R Z1373 u95 95) u123 123),(R u108 Z2154 108),Z2901⟩,⟨⟨(R u70 Z677 70),Z4118,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1485,Z2365,Z3305⟩,⟨Z926,(R u1 Z1647 1),(R Z2616 u59 59),Z3568⟩,⟨(R u7 Z1129 7),(R u6 Z1915 6),Z2782,Z3806⟩⟩,⟨⟨⟨(R u107 Z504 107),Z4064,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1389,(R u108 (R u107 Z2258 107) 108),(R (R (R (R Z3076 u44 44) u58 58) u59 59) u188 188)⟩,⟨⟨(R u71 Z730 71),Z4144,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1511,Z2398,Z3331⟩,⟨Z965,Z1724,Z2653,Z3614⟩,⟨Z1181,Z1958,Z2811,Z3840⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3868,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1198,(R u7 Z1974 7),Z2820⟩,⟨⟨(R u107 Z516 107),(R (R Z4070 u50 50) u114 114),(R u107 Z516 107),(R u107 Z516 107)⟩,Z1394,(R u108 Z2266 108),(R u108 Z3098 108)⟩,⟨⟨Z751,(R (R Z4149 u50 50) u114 114),Z751,Z751⟩,Z1517,Z2412,Z3341⟩,⟨Z981,Z1746,Z2664,Z3632⟩⟩,⟨⟨⟨(R u7 Z295 7),Z4016,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u121 Z1249 121),Z2019,Z2844⟩,⟨⟨Z612,Z4088,Z612,Z612⟩,Z1416,(R (R Z2323 u105 105) u125 125),Z3231⟩,⟨⟨(R u65 Z821 65),Z4167,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1539,(R (R Z2456 u44 44) u64 64),Z3417⟩,⟨Z1045,Z1815,Z2703,Z3690⟩⟩,⟨⟨⟨(R u65 Z408 65),Z4033,(R u65 Z408 65),(R u65 Z408 65)⟩,(R Z1318 u122 122),(R u57 Z2072 57),(R Z2883 u64 64)⟩,⟨⟨(R u6 Z648 6),(R (R Z4106 u50 50) u114 114),(R u6 Z648 6),(R u6 Z648 6)⟩,Z1462,Z2345,Z3294⟩,⟨Z882,Z1624,(R u57 Z2506 57),Z3510⟩,⟨(R u70 Z1097 70),Z1884,(R Z2751 u125 125),Z3760⟩⟩,⟨⟨⟨Z463,Z4051,Z463,Z463⟩,Z1378,(R u108 (R u107 Z2205 107) 108),Z2910⟩,⟨⟨(R u7 Z695 7),Z4132,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1491,Z2376,Z3310⟩,⟨Z935,(R u65 Z1676 65),Z2626,Z3575⟩,⟨(R u71 Z1148 71),(R u6 Z1925 6),Z2794,Z3824⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3876,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1207,(R u71 Z1991 71),Z2829⟩,⟨⟨Z539,Z4074,Z539,Z539⟩,Z1404,Z2276,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z760 u8 8),Z4153,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1522,Z2416,Z3375⟩,⟨Z1001,(R (R Z1772 u3 3) u43 43),Z2678,Z3642⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4020,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u121 Z1257 121),(R Z2034 u8 8),Z2849⟩,⟨⟨Z622,Z4093,Z622,Z622⟩,Z1420,(R (R Z2328 u105 105) u125 125),(R (R Z3235 u61 61) u64 64)⟩,⟨(R u65 Z830 65),Z1547,(R (R Z2461 u44 44) u64 64),Z3433⟩,⟨(R Z1055 u69 69),Z1829,Z2713,Z3712⟩⟩,⟨⟨⟨Z424,Z4039,Z424,Z424⟩,Z1322,Z2117,Z2890⟩,⟨⟨(R u70 Z664 70),Z4110,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1478 u95 95) u125 125),Z2357,Z3298⟩,⟨(R (R Z897 u66 66) u114 114),(R Z1635 u95 95),(R u121 Z2531 121),Z3521⟩,⟨(R u70 Z1103 70),Z1895,Z2757,Z3764⟩⟩,⟨⟨⟨(R Z473 u66 66),(R (R Z4056 u50 50) u114 114),(R Z473 u66 66),(R Z473 u66 66)⟩,Z1382,(R u108 (R u107 Z2251 107) 108),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z704 7),Z4137,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1497,Z2382,Z3318⟩,⟨(R Z945 u67 67),(R Z1687 u105 105),(R Z2641 u123 123),Z3589⟩,⟨Z1163,(R u70 Z1941 70),(R Z2804 u114 114),Z3828⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3880,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1216,(R u71 Z1999 71),Z2835⟩,⟨⟨(R Z553 u44 44),Z4078,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1408,(R Z2299 u61 61),Z3200⟩,⟨⟨Z775,Z4157,Z775,Z775⟩,Z1528,(R u107 Z2421 107),Z3382⟩,⟨Z1013,(R u107 Z1783 107),Z2682,Z3653⟩⟩,⟨⟨⟨(R u1 Z376 1),(R (R Z4025 u50 50) u114 114),(R u1 Z376 1),(R u1 Z376 1)⟩,Z1269,Z2049,Z2855⟩,⟨⟨(R Z630 u69 69),Z4097,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1431,Z2333,(R (R Z3258 u123 123) u125 125)⟩,⟨(R u65 Z837 65),Z1555,(R u108 Z2473 108),Z3443⟩,⟨(R u6 Z1073 6),Z1852,Z2729,Z3735⟩⟩,⟨⟨⟨Z434,Z4043,Z434,Z434⟩,(R (R Z1370 u95 95) u123 123),(R (R Z2141 u44 44) u58 58),Z2897⟩,⟨⟨(R u70 Z673 70),Z4115,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1482,Z2361,Z3302⟩,⟨Z907,Z1639,Z2598,Z3563⟩,⟨(R u7 Z1120 7),(R Z1904 u69 69),Z2768,Z3789⟩⟩,⟨⟨⟨(R (R Z496 u3 3) u43 43),Z4061,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1386,(R u108 (R u107 Z2255 107) 108),(R (R (R (R (R Z3073 u44 44) u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z721 71),Z4141,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1508,Z2390,Z3323⟩,⟨Z951,(R (R Z1716 u2 2) u50 50),(R Z2646 u123 123),Z3602⟩,⟨Z1174,(R u70 Z1950 70),Z2808,Z3833⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3884,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u57 Z1229 57),(R u71 Z2004 71),Z2839⟩,⟨⟨Z596,Z4084,Z596,Z596⟩,Z1412,Z2304,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R u1 Z798 1),Z4163,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1535,(R u107 Z2427 107),Z3388⟩,⟨Z1035,(R Z1795 u67 67),Z2692,Z3663⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4029,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1293 u58 58),(R Z2060 u72 72),Z2859⟩,⟨⟨(R u6 Z641 6),Z4101,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1451 u61 61),Z2340,(R (R (R Z3263 u95 95) u123 123) u125 125)⟩,⟨Z856,(R Z1610 u64 64),(R u57 Z2499 57),Z3472⟩,⟨(R u70 Z1089 70),(R Z1874 u5 5),Z2745,Z3756⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4047,(R Z443 u2 2),(R Z443 u2 2)⟩,(R (R Z1374 u95 95) u123 123),(R u108 Z2156 108),Z2906⟩,⟨⟨(R u70 Z679 70),Z4119,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1486,Z2369,Z3306⟩,⟨Z928,(R u1 Z1650 1),(R Z2618 u59 59),Z3569⟩,⟨(R u7 Z1130 7),(R u6 Z1918 6),Z2783,Z3811⟩⟩,⟨⟨⟨Z506,Z4065,Z506,Z506⟩,Z1390,(R u108 (R u107 Z2259 107) 108),(R (R (R (R Z3078 u44 44) u58 58) u64 64) u188 188)⟩,⟨⟨(R Z735 u95 95),Z4145,(R Z735 u95 95),(R Z735 u95 95)⟩,Z1512,(R Z2404 u43 43),Z3333⟩,⟨Z966,(R (R Z1742 u66 66) u114 114),Z2654,Z3615⟩,⟨(R Z1187 u8 8),(R u7 Z1962 7),Z2814,Z3841⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3873,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1200,(R u7 Z1977 7),Z2821⟩,⟨⟨(R u107 Z519 107),Z4071,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1395,(R u108 Z2268 108),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z752,(R (R Z4150 u50 50) u114 114),Z752,Z752⟩,Z1518,(R u107 Z2413 107),Z3359⟩,⟨Z998,Z1749,Z2665,Z3633⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4017,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u121 Z1251 121),Z2022,Z2845⟩,⟨⟨Z616,Z4089,Z616,Z616⟩,Z1417,(R (R Z2325 u105 105) u125 125),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨(R u65 Z824 65),Z1541,(R (R Z2458 u44 44) u64 64),Z3424⟩,⟨Z1048,(R Z1823 u44 44),Z2706,Z3707⟩⟩,⟨⟨⟨(R u65 Z411 65),Z4035,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1319 u122 122),(R u57 Z2074 57),(R Z2884 u64 64)⟩,⟨⟨(R u6 Z650 6),Z4107,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1471,Z2346,Z3295⟩,⟨(R (R Z894 u66 66) u114 114),Z1626,(R u121 Z2525 121),Z3512⟩,⟨(R u70 Z1099 70),Z1886,(R Z2752 u125 125),Z3761⟩⟩,⟨⟨⟨Z466,Z4052,Z466,Z466⟩,Z1379,(R u107 Z2214 107),Z2911⟩,⟨⟨(R u7 Z697 7),(R (R Z4133 u50 50) u114 114),(R u7 Z697 7),(R u7 Z697 7)⟩,Z1492,Z2377,Z3314⟩,⟨Z937,(R u65 Z1679 65),Z2632,Z3577⟩,⟨(R u71 Z1152 71),(R u70 Z1935 70),(R Z2800 u114 114),Z3825⟩⟩⟩,⟨⟨⟨⟨Z161,Z3877,Z161,Z161⟩,(R Z1210 u72 72),(R u71 Z1993 71),Z2832⟩,⟨⟨(R Z549 u44 44),Z4075,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1405,Z2278,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z761 u8 8),Z4154,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1523,Z2418,Z3376⟩,⟨Z1002,(R u107 Z1774 107),Z2679,Z3644⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4021,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u121 Z1258 121),Z2040,Z2850⟩,⟨⟨Z625,Z4094,Z625,Z625⟩,Z1421,Z2329,(R (R Z3236 u59 59) u64 64)⟩,⟨(R u65 Z832 65),Z1549,(R u108 Z2466 108),Z3434⟩,⟨(R u6 Z1063 6),Z1832,(R Z2721 u61 61),Z3713⟩⟩,⟨⟨⟨Z425,Z4040,Z425,Z425⟩,(R Z1344 u59 59),Z2124,Z2892⟩,⟨⟨(R u70 Z667 70),Z4111,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1479 u125 125),Z2358,Z3299⟩,⟨Z898,(R Z1636 u95 95),(R u121 Z2532 121),Z3522⟩,⟨Z1105,(R Z1900 u69 69),Z2761,Z3784⟩⟩,⟨⟨⟨Z474,Z4057,Z474,Z474⟩,Z1383,(R u108 (R u107 Z2252 107) 108),(R u121 Z2943 121)⟩,⟨⟨(R u7 Z706 7),Z4138,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1499,Z2384,Z3319⟩,⟨(R Z947 u67 67),Z1695,(R Z2642 u123 123),Z3591⟩,⟨Z1168,(R u70 Z1946 70),(R Z2805 u114 114),Z3829⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3881,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1220 57),(R u71 Z2000 71),Z2836⟩,⟨⟨(R u108 Z568 108),Z4079,(R u108 Z568 108),(R u108 Z568 108)⟩,Z1409,(R Z2300 u61 61),Z3204⟩,⟨⟨Z781,Z4158,Z781,Z781⟩,Z1531,Z2422,Z3384⟩,⟨Z1022,Z1784,Z2683,Z3654⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4026,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1275,Z2051,Z2856⟩,⟨⟨Z633,Z4098,Z633,Z633⟩,Z1439,Z2335,(R (R (R Z3259 u95 95) u123 123) u125 125)⟩,⟨Z840,Z1587,(R u108 Z2474 108),Z3445⟩,⟨(R u6 Z1076 6),Z1858,Z2730,Z3737⟩⟩,⟨⟨⟨Z437,Z4044,Z437,Z437⟩,(R (R Z1371 u95 95) u123 123),(R Z2142 u58 58),Z2898⟩,⟨⟨(R u70 Z674 70),(R (R Z4116 u50 50) u114 114),(R u70 Z674 70),(R u70 Z674 70)⟩,Z1483,Z2362,Z3303⟩,⟨Z913,Z1640,Z2607,Z3564⟩,⟨(R u7 Z1124 7),Z1905,(R Z2776 u50 50),Z3801⟩⟩,⟨⟨⟨(R (R Z500 u3 3) u43 43),Z4062,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,Z1387,(R u108 (R u107 Z2256 107) 108),(R (R (R (R Z3074 u58 58) u59 59) u64 64) u188 188)⟩,⟨⟨(R u71 Z723 71),Z4142,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1509,Z2392,Z3325⟩,⟨Z952,(R (R Z1718 u2 2) u50 50),Z2647,Z3610⟩,⟨Z1176,(R u70 Z1951 70),Z2809,Z3835⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3885,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u57 Z1231 57),Z2005,Z2840⟩,⟨⟨Z599,Z4085,Z599,Z599⟩,Z1413,Z2306,(R Z3208 u125 125)⟩,⟨⟨(R u1 Z802 1),Z4164,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1536,Z2432,Z3390⟩,⟨Z1039,Z1799,Z2693,Z3666⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4030,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1294 u58 58),(R Z2062 u72 72),Z2862⟩,⟨⟨(R u6 Z642 6),Z4102,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1453 u61 61),Z2341,Z3291⟩,⟨(R (R Z868 u2 2) u50 50),(R Z1611 u64 64),(R u57 Z2502 57),Z3491⟩,⟨(R u70 Z1091 70),(R Z1875 u5 5),(R Z2747 u125 125),Z3757⟩⟩,⟨⟨⟨Z450,Z4048,Z450,Z450⟩,Z1375,(R (R Z2168 u105 105) u122 122),Z2907⟩,⟨⟨(R u7 Z688 7),Z4120,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1487,Z2371,Z3307⟩,⟨Z929,(R u1 Z1659 1),(R Z2619 u59 59),Z3570⟩,⟨(R u71 Z1139 71),(R u6 Z1921 6),Z2787,Z3816⟩⟩,⟨⟨⟨(R u107 Z507 107),Z4066,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1391,(R u108 Z2261 108),(R u108 Z3095 108)⟩,⟨⟨Z739,Z4146,Z739,Z739⟩,Z1513,(R u107 Z2409 107),Z3335⟩,⟨Z975,(R (R Z1743 u66 66) u114 114),Z2655,Z3616⟩,⟨Z1190,(R u7 Z1967 7),Z2815,Z3854⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
