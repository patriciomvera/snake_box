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
private def s2444153 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 140754603065566) (lf 286739) (lf 286739)) (node (lf 8560118005452542083208) (lf 138554572243056) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 69823216672799) (lf 139103053766869)) (node (node (lf 99516339658901) (lf 3244315) (lf 99516339658901) (lf 99516339658901)) (lf 62126769446959) (lf 15503777987) (lf 7181459491)) (node (node (lf 4093878293) (lf 98966247473176) (lf 4093878293) (lf 4093878293)) (lf 279253966913945622) (lf 6375989323) (lf 486447590205374506)) (node (node (lf 15235063971) (lf 131953878499386) (lf 15235063971) (lf 15235063971)) (lf 279255615845777434) (lf 14899789974) (lf 140203773485263))) (node (node (node (lf 368669) (lf 141304224751841) (lf 368669) (lf 368669)) (lf 129205167055019) (lf 869298094524989600) (lf 69825498701915)) (node (node (lf 10671562903) (lf 3309867) (lf 10671562903) (lf 10671562903)) (lf 132504104607917) (lf 128107132035269) (lf 128108608643239)) (node (node (lf 2214846487) (lf 100066832859176) (lf 2214846487) (lf 2214846487)) (lf 66524816023607) (lf 1712209) (lf 68726792478797)) (node (node (lf 94569275629730) (lf 119860189937736) (lf 94569275629730) (lf 94569275629730)) (lf 33539064504349) (lf 16711852185) (lf 141303419363565))) (node (node (node (lf 1543675923) (lf 3187075) (lf 1543675923) (lf 1543675923)) (lf 11879686315) (lf 13624713411) (lf 14967070927)) (node (node (lf 10805780629) (lf 3211591) (lf 10805780629) (lf 10805780629)) (lf 12282405043) (lf 129207314800843) (lf 62129454243881)) (node (node (lf 1318945) (lf 105565196386356) (lf 1318945) (lf 1318945)) (lf 101717107974297) (lf 123709085556937) (lf 9298240007368015970476)) (node (node (lf 100616656707747) (lf 138552693194836) (lf 100616656707747) (lf 100616656707747)) (lf 139101174472891) (lf 122610379350171) (lf 679987))) (node (node (node (lf 29138736029715) (lf 3162383) (lf 29138736029715) (lf 29138736029715)) (lf 4228243499) (lf 116561655931074) (lf 53332622835744)) (node (node (lf 120407194820755) (lf 3244383) (lf 120407194820755) (lf 120407194820755)) (lf 270245118056103956) (lf 14027432139) (lf 132506789159081)) (node (node (lf 123708011454617) (lf 123157516910646) (lf 123708011454617) (lf 123708011454617)) (lf 136901614182553) (lf 51132995624981) (lf 69826438291535)) (node (node (lf 3837174995301750325284) (lf 1884262) (lf 3837174995301750325284) (lf 3837174995301750325284)) (lf 9298023808193998979228) (lf 68725718605901) (lf 141304224653533)))) (node (node (node (node (lf 1335443) (lf 17114710238) (lf 1335443) (lf 1335443)) (node (lf 58827831877675) (lf 139654889193596) (lf 58827831877675) (lf 58827831877675)) (lf 35738356260897) (lf 139103322218709)) (node (node (lf 954848893111279762) (lf 3277089) (lf 954848893111279762) (lf 954848893111279762)) (lf 62126769446953) (lf 44535120453701) (lf 15504007331)) (node (node (lf 10805813403) (lf 109961363914776) (lf 10805813403) (lf 10805813403)) (lf 101167352135846) (lf 7449862223) (lf 130307900137643)) (node (node (lf 12013887651) (lf 109964048269376) (lf 12013887651) (lf 12013887651)) (lf 102816351084699) (lf 1745049) (lf 9372026984762366017742))) (node (node (node (lf 1679517) (lf 141304224555201) (lf 1679517) (lf 1679517)) (lf 1053944578930204834) (lf 1153027619828400288) (lf 69825364451407)) (node (node (lf 12282224791) (lf 3195187) (lf 12282224791) (lf 12282224791)) (lf 1080969475564880044) (lf 1663051) (lf 131407143526599)) (node (node (lf 4228112411) (lf 116559507521576) (lf 4228112411) (lf 4228112411)) (lf 35737953542185) (lf 62128917192783) (lf 13429734148749316948012)) (node (node (lf 1368103) (lf 128656283091016) (lf 1368103) (lf 1368103)) (lf 35738221977645) (lf 16711753881) (lf 141303419347177))) (node (node (node (lf 1812127763) (lf 3260675) (lf 1812127763) (lf 1812127763)) (lf 11879686309) (lf 15235375299) (lf 140202699612319)) (node (node (lf 1269787) (lf 3162443) (lf 1269787) (lf 1269787)) (lf 12550856883) (lf 1053962173398221003) (lf 66528037642313)) (node (node (lf 35736342732825) (lf 123157382692916) (lf 35736342732825) (lf 35736342732825)) (lf 136902151184567) (lf 1008921229322191048) (lf 62129856929895)) (node (node (lf 127005875314855) (lf 126458467762266) (lf 127005875314855) (lf 127005875314855)) (lf 139100906021037) (lf 122060556427418) (lf 2039929))) (node (node (node (lf 46732801122323) (lf 3293455) (lf 46732801122323) (lf 46732801122323)) (lf 7449600047) (lf 56629748359235) (lf 141302345490593)) (node (node (lf 981871590655615122) (lf 3309923) (lf 981871590655615122) (lf 981871590655615122)) (lf 99517816152213) (lf 14027432133) (lf 1080992019110232232)) (node (node (lf 1008911880453062808) (lf 131953610063926) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 9150449853405299277976) (lf 46734747664404) (lf 132507192090855)) (node (node (lf 97318121824421) (lf 2064508) (lf 97318121824421) (lf 97318121824421)) (lf 69823350956091) (lf 53332555767837) (lf 140754468831452)))) (node (node (node (node (lf 1122313) (lf 141304359002305) (lf 1122313) (lf 1122313)) (lf 10994736874783114616866) (lf 292768064666533920) (lf 139103053717661)) (node (node (lf 17044108140563) (lf 3309861) (lf 17044108140563) (lf 17044108140563)) (lf 11216124835161333661736) (lf 468418346611163144) (lf 1892455)) (node (node (lf 10805813397) (lf 1245208) (lf 10805813397) (lf 10805813397)) (lf 100617260679318) (lf 16040730831) (lf 1071986469458690218)) (node (node (lf 29139809902627) (lf 1572928) (lf 29139809902627) (lf 29139809902627)) (lf 846779546229620890) (lf 2040009) (lf 9372026984762097385646))) (node (node (node (lf 647199) (lf 141303419248833) (lf 647199) (lf 647199)) (lf 4094009387) (lf 5033730115) (lf 123710025195727)) (node (node (lf 18143619768329) (lf 3211583) (lf 18143619768329) (lf 18143619768329)) (lf 3557187619) (lf 12175328513094859710530) (lf 1071984270166999238)) (node (node (lf 6375858207) (lf 126455112319016) (lf 6375858207) (lf 6375858207)) (lf 66524279119913) (lf 62128917192777) (lf 132507057873069)) (node (node (lf 56628003282983) (lf 139651399532616) (lf 56628003282983) (lf 56628003282983)) (lf 68723839311901) (lf 52233044189211) (lf 9445818464107210014928))) (node (node (node (lf 10134659219) (lf 3178761) (lf 10134659219) (lf 10134659219)) (lf 15906218149) (lf 46734412128323) (lf 1843297)) (node (node (lf 10404224882845128286226) (lf 3211601) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 12550824083) (lf 6241755211) (lf 136905372803303)) (node (node (lf 10625612834976808796184) (lf 131953475846196) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 106115288703129) (lf 1080987069898653896) (lf 62129856897103)) (node (node (lf 127005875364007) (lf 139652607492186) (lf 127005875364007) (lf 127005875364007)) (lf 139101174472885) (lf 1810525) (lf 16712016057))) (node (node (node (lf 46732801187861) (lf 3227925) (lf 46732801187861) (lf 46732801187861)) (lf 16040468655) (lf 1468229558850871362) (lf 123709890896033)) (node (node (lf 1286173) (lf 3342701) (lf 1286173) (lf 1286173)) (lf 846777897163571364) (lf 15906480325) (lf 61030211084363)) (node (node (lf 6644080675) (lf 105565599039546) (lf 6644080675) (lf 6644080675)) (lf 33539064487963) (lf 14832803989) (lf 140203907735783)) (node (node (lf 128105521160359) (lf 136354877866086) (lf 128105521160359) (lf 128105521160359)) (lf 69823350956079) (lf 68725718556701) (lf 139104060407996)))) (node (node (node (node (lf 145140367032329) (lf 141304358904033) (lf 145140367032329) (lf 145140367032329)) (lf 129204227498147) (lf 141300197728441) (lf 9298167940976811278492)) (node (node (lf 1252030385236402194) (lf 3309863) (lf 1252030385236402194) (lf 1252030385236402194)) (lf 132503030849705) (lf 14027399367) (lf 468430992672604198)) (node (node (lf 14832345237) (lf 136349643374616) (lf 14832345237) (lf 14832345237)) (lf 31339772813337) (lf 14966972615) (lf 1941613)) (node (node (lf 95119098552483) (lf 136352327729216) (lf 95119098552483) (lf 95119098552483)) (lf 35738222026797) (lf 16711950549) (lf 508967238281003088))) (node (node (node (lf 1695903) (lf 9482770506746634698944) (lf 1695903) (lf 1695903)) (lf 7315267629) (lf 5570617411) (lf 17114603743)) (node (node (lf 252219172996677640) (lf 3178821) (lf 252219172996677640) (lf 252219172996677640)) (lf 3691405331) (lf 129206375243971) (lf 1071983720075411622)) (node (node (lf 10671579287) (lf 138549740404776) (lf 10671579287) (lf 10671579287)) (lf 66524816023577) (lf 114912858317001) (lf 139104396091565)) (node (node (lf 56628540203047) (lf 126458065109076) (lf 56628540203047) (lf 56628540203047)) (lf 95509714830349899919622172) (lf 423388948615282714) (lf 9445818464106941382832))) (node (node (node (lf 12013723795) (lf 3244301) (lf 12013723795) (lf 12013723795)) (lf 3288719399) (lf 112713432342723) (lf 53332555735073)) (node (node (lf 102814874558611) (lf 3178845) (lf 102814874558611) (lf 102814874558611)) (lf 33538661720085) (lf 7315529805) (lf 136904835915945)) (node (node (lf 106113677910169) (lf 105565330604086) (lf 106113677910169) (lf 106113677910169)) (lf 136901614280857) (lf 6107586627) (lf 69826438324327)) (node (node (lf 1035927981531652258) (lf 131956428636256) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 139100905971869) (lf 53332555816989) (lf 8389492828))) (node (node (node (lf 99516071190675) (lf 3227927) (lf 99516071190675) (lf 99516071190675)) (lf 1071953480082866342) (lf 127007486189767) (lf 7181492323)) (node (node (lf 6241361947) (lf 3252619) (lf 6241361947) (lf 6241361947)) (lf 846777897163456660) (lf 5436465227) (lf 61030076801067)) (node (node (lf 6644129827) (lf 123157785346106) (lf 6644129827) (lf 6644129827)) (lf 279256166205636650) (lf 1827015) (lf 140203907735727)) (node (node (lf 128105521225897) (lf 136355146301546) (lf 128105521225897) (lf 128105521225897)) (lf 69823216705591) (lf 123709890977997) (lf 8523726910))))) (node (node (node (node (node (lf 548883) (lf 17181958382) (lf 548883) (lf 548883)) (node (lf 8560118009301034123400) (lf 139654083887216) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 96111964126363120197550110) (lf 121510733455517)) (node (node (lf 117110136316053) (lf 3277083) (lf 117110136316053) (lf 117110136316053)) (lf 35737416605737) (lf 15503843527) (lf 13060772241828601151522)) (node (node (lf 6241361941) (lf 100065759117336) (lf 6241361941) (lf 6241361941)) (lf 252231819058266134) (lf 7449731147) (lf 495454789460115498)) (node (node (lf 11476983971) (lf 136351925076026) (lf 11476983971) (lf 11476983971)) (lf 103916399648939) (lf 1843413) (lf 140203773485231))) (node (node (node (lf 630813) (lf 141304224751809) (lf 630813) (lf 630813)) (lf 129205167022243) (lf 1153027620096901296) (lf 53332690034719)) (node (node (lf 12282175639) (lf 3178801) (lf 12282175639) (lf 12282175639)) (lf 132504104607913) (lf 15638012101) (lf 131407277777095)) (node (node (lf 4228128799) (lf 102265856147496) (lf 4228128799) (lf 4228128799)) (lf 31339772715033) (lf 53331750412365) (lf 68726792478765)) (node (node (lf 98967322140834) (lf 123158724870216) (lf 98967322140834) (lf 98967322140834)) (lf 68723570860085) (lf 16711950537) (lf 141303419363561))) (node (node (node (lf 1812111379) (lf 3195139) (lf 1812111379) (lf 1812111379)) (lf 11611234469) (lf 15235326147) (lf 17114587355)) (node (node (lf 10268876937) (lf 3227975) (lf 10268876937) (lf 10268876937)) (lf 12550840499) (lf 129207314768067) (lf 66527500755017)) (node (node (lf 35736342749209) (lf 109963242962996) (lf 35736342749209) (lf 35736342749209)) (lf 136901614297269) (lf 132505178579145) (lf 1135037413930401964)) (node (node (lf 127004935774371) (lf 139652204838996) (lf 127004935774371) (lf 127004935774371)) (lf 103916399665325) (lf 121510733373595) (lf 6577340466))) (node (node (node (lf 46730922074131) (lf 3211535) (lf 46730922074131) (lf 46730922074131)) (lf 7449468971) (lf 116561924366530) (lf 53332488618016)) (node (node (lf 120409073901723) (lf 3277151) (lf 120409073901723) (lf 120409073901723)) (lf 270246767524872212) (lf 13758980293) (lf 136904835670185)) (node (node (lf 864779649745649816) (lf 1490998) (lf 864779649745649816) (lf 864779649745649816)) (lf 9150449853405433594024) (lf 51132995510293) (lf 69826438291503)) (node (node (lf 3837174991453258285064) (lf 1917034) (lf 3837174991453258285064) (lf 3837174991453258285064)) (lf 35738356244535) (lf 68725718605853) (lf 141304224653501)))) (node (node (node (node (lf 1597587) (lf 141304359002361) (lf 1597587) (lf 1597587)) (lf 58827831894059) (lf 35738356162593) (lf 139103322218701)) (node (node (lf 954862087519248530) (lf 3178789) (lf 954862087519248530) (lf 954862087519248530)) (lf 11215908654132681343016) (lf 44535120453641) (lf 15772442819)) (node (node (lf 10537361557) (lf 116558433779736) (lf 10537361557) (lf 10537361557)) (lf 101167352135830) (lf 14027448523) (lf 131407411962059)) (node (node (lf 15235113123) (lf 116561118134336) (lf 15235113123) (lf 15235113123)) (lf 103366643826858) (lf 1843401) (lf 9372026984762366017710))) (node (node (node (lf 1679533) (lf 141303956250849) (lf 1679533) (lf 1679533)) (lf 1417261) (lf 9445602263833815416992) (lf 69825364451359)) (node (node (lf 819742003801809042) (lf 3178813) (lf 819742003801809042) (lf 819742003801809042)) (lf 1466419) (lf 58829979623499) (lf 131407143526567)) (node (node (lf 6375596059) (lf 119858042454056) (lf 6375596059) (lf 6375596059)) (lf 35737953542169) (lf 53331750395977) (lf 13429788191944845393964)) (node (node (lf 30239321546787) (lf 131954818023496) (lf 30239321546787) (lf 30239321546787)) (lf 35738221977629) (lf 1117015867118911640) (lf 132507057856721))) (node (node (node (lf 5570224147) (lf 3293443) (lf 5570224147) (lf 5570224147)) (lf 12685025453) (lf 1017924579749298371) (lf 17114587343)) (node (node (lf 50031738724379) (lf 3195211) (lf 50031738724379) (lf 50031738724379)) (lf 12282388643) (lf 1053962173398212802) (lf 66528037642281)) (node (node (lf 53328528777241) (lf 1474612) (lf 53328528777241) (lf 53328528777241)) (lf 101717107875993) (lf 1080978823360118984) (lf 69826572574827)) (node (node (lf 100617059360931) (lf 131956025983066) (lf 100617059360931) (lf 100617059360931)) (lf 139100906021021) (lf 999920078253801626) (lf 17249018089))) (node (node (node (lf 29139004497941) (lf 3326223) (lf 29139004497941) (lf 29139004497941)) (lf 4058562945784431853606) (lf 56630151028807) (lf 15101305041)) (node (node (lf 981886983952629915) (lf 3178861) (lf 981886983952629915) (lf 981886983952629915)) (lf 103916265447573) (lf 14832771277) (lf 1117020816129196200)) (node (node (lf 1335331) (lf 136351656640566) (lf 1335331) (lf 1335331)) (lf 1531963) (lf 414377900465750036) (lf 140203907735787)) (node (node (lf 128104447402149) (lf 2080894) (lf 128104447402149) (lf 128104447402149)) (lf 35738356211759) (lf 68725987057741) (lf 140754468831420)))) (node (node (node (node (lf 40134926082057) (lf 141304358969585) (lf 40134926082057) (lf 40134926082057)) (lf 102816082665643) (lf 292768064398032928) (lf 9298167940976811344076)) (node (node (lf 30238247673875) (lf 3162407) (lf 30238247673875) (lf 30238247673875)) (lf 106114751783085) (lf 468418346611146760) (lf 61029808365607)) (node (node (lf 12684894365) (lf 126454038577176) (lf 12684894365) (lf 12684894365)) (lf 1515577) (lf 13893198023) (lf 1071986469458493610)) (node (node (lf 29140078370853) (lf 126456722931776) (lf 29140078370853) (lf 29140078370853)) (lf 102816283967642) (lf 1646745) (lf 9372022478413690945710))) (node (node (node (lf 647215) (lf 9482770506747171700960) (lf 647215) (lf 647215)) (lf 7315234859) (lf 5570601027) (lf 140202833862875)) (node (node (lf 252219172996694036) (lf 3277119) (lf 252219172996694036) (lf 252219172996694036)) (lf 3557187603) (lf 120410416455883) (lf 1071984270166999206)) (node (node (lf 10805829787) (lf 128654135607336) (lf 10805829787) (lf 10805829787)) (lf 66524279119897) (lf 12396644407632502292552) (lf 139104127639757)) (node (node (lf 56628540153895) (lf 119860995244116) (lf 56628540153895) (lf 56628540153895)) (lf 68723570810925) (lf 51133398278171) (lf 9445818464107210014896))) (node (node (node (lf 10403094675) (lf 3227913) (lf 10403094675) (lf 10403094675)) (lf 15906349229) (lf 46734412161093) (lf 53332690051153)) (node (node (lf 10404368998033204142098) (lf 3342673) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 6863008549520194945170) (lf 7315497035) (lf 132506789404873)) (node (node (lf 10625756950164884652056) (lf 138550545711156) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 136902151184565) (lf 6107603027) (lf 62129856897071)) (node (node (lf 819750800968704162) (lf 1835104) (lf 819750800968704162) (lf 819750800968704162)) (lf 139101174472877) (lf 53332555817045) (lf 140754200363192))) (node (node (node (lf 10182836931263069331474) (lf 3277077) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 11745452199) (lf 13490512067) (lf 15101206689)) (node (node (lf 2214830107) (lf 3285391) (lf 2214830107) (lf 2214830107)) (lf 846777897163571348) (lf 15906611405) (lf 61030211084331)) (node (node (lf 2886000675) (lf 109963645616186) (lf 2886000675) (lf 2886000675)) (lf 34638576115755) (lf 14295802005) (lf 132507192058063)) (node (node (lf 97318121808009) (lf 138553901154406) (lf 97318121808009) (lf 97318121808009)) (lf 69823350956063) (lf 105180088500219139439820828) (lf 2089087)))) (node (node (node (node (lf 11275534473) (lf 141304358904001) (lf 11275534473) (lf 11275534473)) (lf 129205167038635) (lf 141300197728433) (lf 9298167940976408625308)) (node (node (lf 100615582834835) (lf 3162411) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607919) (lf 114912455614601) (lf 495453140528185382)) (node (node (lf 14832607389) (lf 138548666662936) (lf 14832607389) (lf 14832607389)) (lf 66524279136309) (lf 16040714439) (lf 68727060930667)) (node (node (lf 99517145063587) (lf 138551351017536) (lf 99517145063587) (lf 99517145063587)) (lf 35738222026781) (lf 15101239449) (lf 508967238281003056))) (node (node (node (lf 1695919) (lf 9482770504547611443392) (lf 1695919) (lf 1695919)) (lf 4094009381) (lf 6644359235) (lf 15101321375)) (node (node (lf 10268893333) (lf 3227973) (lf 10268893333) (lf 10268893333)) (lf 3959840803) (lf 129207314784459) (lf 1908841)) (node (node (lf 14966579355) (lf 139649252048936) (lf 14966579355) (lf 14966579355)) (lf 66524279021593) (lf 132505178595533) (lf 1135039063399416012)) (node (node (lf 10846928735012546469922) (lf 128657088397396) (lf 10846928735012546469922) (lf 10846928735012546469922)) (lf 106115557187765) (lf 423388948615217178) (lf 9445818463007429755056))) (node (node (node (lf 12013756563) (lf 3260685) (lf 12013756563) (lf 12013756563)) (lf 4228259887) (lf 117111478853827) (lf 53332622934096)) (node (node (lf 120407060603027) (lf 3277149) (lf 120407060603027) (lf 120407060603027)) (lf 270246767524986916) (lf 6241755205) (lf 128108608430249)) (node (node (lf 123708011454623) (lf 109963377180726) (lf 123708011454623) (lf 123708011454623)) (lf 106115288604825) (lf 6107586579) (lf 61030076833839)) (node (node (lf 1384489) (lf 136354475212896) (lf 1384489) (lf 1384489)) (lf 7084401006900703232156) (lf 51133398294605) (lf 8389492796))) (node (node (node (lf 117108257235091) (lf 3277079) (lf 117108257235091) (lf 117108257235091)) (lf 1450033) (lf 15503794375) (lf 6913024067)) (node (node (lf 2214830101) (lf 3187075) (lf 2214830101) (lf 2214830101)) (lf 1499191) (lf 5436465223) (lf 495455339820105802)) (node (node (lf 11208532131) (lf 1523770) (lf 11208532131) (lf 11208532131)) (lf 279256166205636634) (lf 1826967) (lf 140203773485287)) (node (node (lf 6789194545579406164104) (lf 138554169589866) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 69823216705583) (lf 139103322218715) (lf 8523595838))))) (node (node (node (node (node (lf 548899) (lf 17181958366) (lf 548899) (lf 548899)) (node (lf 8560118009301034107016) (lf 138555109113976) (lf 8560118009301034107016) (lf 8560118009301034107016)) (lf 96114251522628260181950494) (lf 139103053766861)) (node (node (lf 117110136348821) (lf 3178785) (lf 117110136348821) (lf 117110136348821)) (lf 62125695672361) (lf 1035941177416278210) (lf 15772475619)) (node (node (lf 6241624093) (lf 102264782405656) (lf 6241624093) (lf 6241624093)) (lf 279253966913847318) (lf 6375989319) (lf 131407546245323)) (node (node (lf 12013854883) (lf 138550948364346) (lf 12013854883) (lf 12013854883)) (lf 103916399648923) (lf 1745097) (lf 140203773452495))) (node (node (node (lf 147339658756124) (lf 141304224686305) (lf 147339658756124) (lf 147339658756124)) (lf 837765199746654370) (lf 1153027620096901280) (lf 69825498701903)) (node (node (lf 10671546515) (lf 3211569) (lf 10671546515) (lf 10671546515)) (lf 864788446912544936) (lf 15638077641) (lf 131407277777063)) (node (node (lf 6375612447) (lf 105564391079976) (lf 6375612447) (lf 6375612447)) (lf 66524279136297) (lf 53331750412361) (lf 68727060930637)) (node (node (lf 98967590576290) (lf 1638472) (lf 98967590576290) (lf 98967590576290)) (lf 68723570860077) (lf 15101141145) (lf 132507192074449))) (node (node (node (lf 3422724115) (lf 3219847) (lf 3422724115) (lf 3422724115)) (lf 12684992683) (lf 13624729795) (lf 14967070879)) (node (node (lf 12416393365) (lf 3293511) (lf 12416393365) (lf 12416393365)) (lf 12148170915) (lf 981897982156300482) (lf 66527500754985)) (node (node (lf 53328528793625) (lf 116560312827956) (lf 53328528793625) (lf 53328528793625)) (lf 106115288719529) (lf 132506252353741) (lf 1135039063399170220)) (node (node (lf 100617059377319) (lf 123159932829786) (lf 100617059377319) (lf 100617059377319)) (lf 103916399665309) (lf 122610245001371) (lf 1859763))) (node (node (node (lf 29139004465171) (lf 3244303) (lf 29139004465171) (lf 29139004465171)) (lf 4228243495) (lf 116561924391109) (lf 15101321425)) (node (node (lf 120409073868947) (lf 3318163) (lf 120409073868947) (lf 120409073868947)) (lf 101716973740197) (lf 14832738507) (lf 1117024664621465800)) (node (node (lf 1008894837821505688) (lf 126456051843126) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 9150418326558640242840) (lf 50583239802948) (lf 110620845065368920025317422)) (node (node (lf 3837174995301750325256) (lf 1966192) (lf 3837174995301750325256) (lf 3837174995301750325256)) (lf 35738356244527) (lf 53332555767885) (lf 141304224522429)))) (node (node (node (node (lf 1597603) (lf 141304359002353) (lf 1597603) (lf 1597603)) (lf 58827831861283) (lf 35738221944865) (lf 139103322218653)) (node (node (lf 954862087519273109) (lf 3195173) (lf 954862087519273109) (lf 954862087519273109)) (lf 11216124826914795126824) (lf 468418346611163204) (lf 15772442787)) (node (node (lf 12684861595) (lf 119856968712216) (lf 12684861595) (lf 12684861595)) (lf 828762948696850582) (lf 14027448519) (lf 129207851638955)) (node (node (lf 8338730055520019054755) (lf 119859653066816) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103366643826842) (lf 2040033) (lf 8855513644349823500462))) (node (node (node (lf 13691617436) (lf 141303956250817) (lf 13691617436) (lf 13691617436)) (lf 3288703019) (lf 1597507) (lf 12913153249393756454942)) (node (node (lf 1253401) (lf 3195197) (lf 1253401) (lf 1253401)) (lf 3691421747) (lf 58829979607107) (lf 127008828350631)) (node (node (lf 4228112407) (lf 123156577386536) (lf 4228112407) (lf 4228112407)) (lf 66524816023605) (lf 62127843418185) (lf 139104396091627)) (node (node (lf 56627600613411) (lf 136352864600136) (lf 56627600613411) (lf 56627600613411)) (lf 68723839311925) (lf 1794139) (lf 132507057856689))) (node (node (node (lf 5570256915) (lf 3326211) (lf 5570256915) (lf 5570256915)) (lf 15906250925) (lf 1613893) (lf 17114587295)) (node (node (lf 50031738740763) (lf 3342667) (lf 50031738740763) (lf 50031738740763)) (lf 12282388627) (lf 1679437) (lf 62129453998121)) (node (node (lf 53330676293661) (lf 126455917625396) (lf 53330676293661) (lf 53330676293661)) (lf 136901614297257) (lf 1080987069898670284) (lf 62129856929839)) (node (node (lf 127005338427555) (lf 136354072559706) (lf 127005338427555) (lf 127005338427555)) (lf 106115557138605) (lf 120960977551514) (lf 141303956185273))) (node (node (node (lf 46731190542357) (lf 3178773) (lf 46731190542357) (lf 46731190542357)) (lf 11879702699) (lf 1468216364308684866) (lf 17248821469)) (node (node (lf 981886983818403986) (lf 3195245) (lf 981886983818403986) (lf 981886983818403986)) (lf 101716973625493) (lf 15906513101) (lf 1117024664621220008)) (node (node (lf 2617548835) (lf 138550679928886) (lf 2617548835) (lf 2617548835)) (lf 34638710399027) (lf 50583239688212) (lf 132507192090831)) (node (node (lf 101716705222823) (lf 128658296356966) (lf 101716705222823) (lf 101716705222823)) (lf 35738356211743) (lf 68725987057693) (lf 140754468700348)))) (node (node (node (node (lf 145138219417609) (lf 141304358969569) (lf 145138219417609) (lf 145138219417609)) (lf 129204361732267) (lf 292766964886405152) (lf 8265136760400524181660)) (node (node (lf 30238650343447) (lf 3211559) (lf 30238650343447) (lf 30238650343447)) (lf 132503030849709) (lf 128106595147973) (lf 495453140528414790)) (node (node (lf 14832378013) (lf 128653061865496) (lf 14832378013) (lf 14832378013)) (lf 35737953558581) (lf 14966972619) (lf 1062978719843958954)) (node (node (lf 1315075283132653602) (lf 128655746220096) (lf 1315075283132653602) (lf 1315075283132653602)) (lf 1548349) (lf 2039961) (lf 1974385))) (node (node (node (lf 148439304618014) (lf 9482770506747171700928) (lf 148439304618014) (lf 148439304618014)) (lf 3288703013) (lf 6644342851) (lf 123710025195679)) (node (node (lf 252215324504653832) (lf 3309887) (lf 252215324504653832) (lf 252215324504653832)) (lf 3959873587) (lf 129206509478091) (lf 1044962122311188646)) (node (node (lf 10805829783) (lf 131952670539816) (lf 10805829783) (lf 10805829783)) (lf 35737953443865) (lf 12396716465226540220488) (lf 139104127639725)) (node (node (lf 56628003266595) (lf 123159530176596) (lf 56628003266595) (lf 56628003266595)) (lf 68723570810909) (lf 52232909905947) (lf 8892402629997261095088))) (node (node (node (lf 12013707411) (lf 3178765) (lf 12013707411) (lf 12013707411)) (lf 8707709976289488486564) (lf 1459208065542299714) (lf 53332690051105)) (node (node (lf 102815008792731) (lf 3195219) (lf 102815008792731) (lf 102815008792731)) (lf 1482805) (lf 5436448837) (lf 132506789404841)) (node (node (lf 10625756967207516225564) (lf 139650057355316) (lf 10625756967207516225564) (lf 10625756967207516225564)) (lf 101716973658265) (lf 5704933443) (lf 69826572574799)) (node (node (lf 1035923583082487970) (lf 126458870415456) (lf 1035923583082487970) (lf 1035923583082487970)) (lf 139101174472861) (lf 53332555817037) (lf 2072701))) (node (node (node (lf 10182981046451145187346) (lf 3162391) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040452267) (lf 127007083520195) (lf 9445746397716005126304)) (node (node (lf 1946378261) (lf 3309935) (lf 1946378261) (lf 1946378261)) (lf 828761849185206420) (lf 8707854109071898132676) (lf 59930565173323)) (node (node (lf 3422871587) (lf 116560715481146) (lf 3422871587) (lf 3422871587)) (lf 32439015923739) (lf 121510330671253) (lf 132507192058031)) (node (node (lf 128104984289445) (lf 139653412798566) (lf 128104984289445) (lf 128104984289445)) (lf 34638576148527) (lf 105181121531399715726917660) (lf 69826438225983)))) (node (node (node (node (lf 13423018121) (lf 141304358772929) (lf 13423018121) (lf 13423018121)) (lf 102816082649251) (lf 141300197695649) (lf 1826911)) (node (node (lf 10268893331) (lf 3195179) (lf 10268893331) (lf 10268893331)) (lf 106114751766697) (lf 15638012103) (lf 495452590436827174)) (node (node (lf 8117414157133615939732) (lf 139648178307096) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 35737953558569) (lf 16040845519) (lf 62129722712141)) (node (node (lf 99517413499043) (lf 139650862661696) (lf 99517413499043) (lf 99517413499043)) (lf 68723839311931) (lf 16711852233) (lf 508967238012370992))) (node (node (node (lf 13825851550) (lf 9482761497348356702400) (lf 13825851550) (lf 13825851550)) (lf 7315234853) (lf 5570650179) (lf 140202833862863)) (node (node (lf 10268893321) (lf 3342661) (lf 10268893321) (lf 10268893321)) (lf 3959840787) (lf 120410416439491) (lf 66528037642343)) (node (node (lf 14966579351) (lf 100067638165556) (lf 14966579351) (lf 14966579351)) (lf 106115288719541) (lf 132505178595529) (lf 1135039063399415980)) (node (node (lf 10847144907794660253730) (lf 131955623329876) (lf 10847144907794660253730) (lf 10847144907794660253730)) (lf 106115557187757) (lf 414381199000682522) (lf 811091))) (node (node (node (lf 801725406134829203) (lf 3293453) (lf 801725406134829203) (lf 801725406134829203)) (lf 7449485359) (lf 117111747289283) (lf 53332622934048)) (node (node (lf 120409073885339) (lf 3342685) (lf 120409073885339) (lf 120409073885339)) (lf 270246767524986900) (lf 7315497029) (lf 136905372803273)) (node (node (lf 106113677893785) (lf 116560447045686) (lf 106113677893785) (lf 106113677893785)) (lf 136902151184553) (lf 12470404363979179180050) (lf 69826438324303)) (node (node (lf 26940786663433) (lf 138553498501216) (lf 26940786663433) (lf 26940786663433)) (lf 9298023808194401632412) (lf 68725718605909) (lf 8389361724))) (node (node (node (lf 99516339626131) (lf 3162395) (lf 99516339626131) (lf 99516339626131)) (lf 35737416622121) (lf 13893165251) (lf 6913024035)) (node (node (lf 4093911069) (lf 3219847) (lf 4093911069) (lf 4093911069)) (lf 34638307680295) (lf 6376005711) (lf 495455339820105770)) (node (node (lf 11476967587) (lf 126456320278586) (lf 11476967587) (lf 11476967587)) (lf 279256166205571098) (lf 1630359) (lf 131407411994831)) (node (node (lf 8560118009301034123428) (lf 139653681234026) (lf 8560118009301034123428) (lf 8560118009301034123428)) (lf 69823216705567) (lf 123709890977949) (lf 69826371108926))))) (node (node (node (node (node (lf 141841429446674) (lf 140754603065566) (lf 141841429446674) (lf 141841429446674)) (node (lf 1400875) (lf 139654620758136) (lf 1400875) (lf 1400875)) (lf 1581121) (lf 139103053766813)) (node (node (lf 810733705035423890) (lf 3211553) (lf 810733705035423890) (lf 810733705035423890)) (lf 62126769446957) (lf 1646665) (lf 15504007363)) (node (node (lf 3394471143134332141588) (lf 105563317338136) (lf 3394471143134332141588) (lf 3394471143134332141588)) (lf 101717107859607) (lf 7449731143) (lf 130307900334251)) (node (node (lf 15235080355) (lf 139650460008506) (lf 15235080355) (lf 15235080355)) (lf 103916399583387) (lf 2040021) (lf 140203773452463))) (node (node (node (lf 1417373) (lf 141304224686273) (lf 1417373) (lf 1417373)) (lf 1053937981860438178) (lf 1153027620096835744) (lf 69825498701855)) (node (node (lf 12282159251) (lf 3309873) (lf 12282159251) (lf 12282159251)) (lf 1080961229026328744) (lf 8560226109437932765320) (lf 128108608413863)) (node (node (lf 2080595991) (lf 109962437656616) (lf 2080595991) (lf 2080595991)) (lf 66524279136281) (lf 62127843434569) (lf 68727060930605)) (node (node (lf 98967590600869) (lf 126457259802696) (lf 98967590600869) (lf 98967590600869)) (lf 68723570860061) (lf 16711950489) (lf 132507192074417))) (node (node (node (lf 5570207763) (lf 3227907) (lf 5570207763) (lf 5570207763)) (lf 15906218155) (lf 15235342531) (lf 140202699612367)) (node (node (lf 6789122479188201341064) (lf 3342663) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 12148170899) (lf 1053955576194228418) (lf 57731273269289)) (node (node (lf 53330676293663) (lf 119858847760436) (lf 53330676293663) (lf 53330676293663)) (lf 106115288719513) (lf 132506252353737) (lf 1957999)) (node (node (lf 127005338443943) (lf 1785946) (lf 127005338443943) (lf 127005338443943)) (lf 139100906021045) (lf 122060556427466) (lf 1851570))) (node (node (node (lf 46731190509587) (lf 3260687) (lf 46731190509587) (lf 46731190509587)) (lf 7449468967) (lf 1630279) (lf 123710025113761)) (node (node (lf 837756402579759250) (lf 3342687) (lf 837756402579759250) (lf 837756402579759250)) (lf 101716973740181) (lf 15906480331) (lf 1117024664621465768)) (node (node (lf 1008911880453079192) (lf 128655075131446) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 9150449853405433495704) (lf 50583239802900) (lf 110621361574202983892762670)) (node (node (lf 3837174995301750308872) (lf 2031736) (lf 3837174995301750308872) (lf 3837174995301750308872)) (lf 35738356244511) (lf 68725987057749) (lf 139104127525053)))) (node (node (node (node (lf 13020446866) (lf 141304359002337) (lf 13020446866) (lf 13020446866)) (lf 10994520702001000833058) (lf 292768064666533936) (lf 139103053717709)) (node (node (lf 1237015) (lf 3227941) (lf 1237015) (lf 1237015)) (lf 11216124835161333678124) (lf 468414498119122952) (lf 1053968771877191842)) (node (node (lf 14832345243) (lf 123155503644696) (lf 14832345243) (lf 14832345243)) (lf 101167352037526) (lf 14966989007) (lf 1071986469458690250)) (node (node (lf 1351717) (lf 123158187999296) (lf 1351717) (lf 1351717)) (lf 103366643761306) (lf 1843353) (lf 9372026984762365821102))) (node (node (node (lf 385055) (lf 141303956119745) (lf 385055) (lf 385055)) (lf 3020251173) (lf 4765294659) (lf 15101321435)) (node (node (lf 18143619768341) (lf 3277117) (lf 18143619768341) (lf 18143619768341)) (lf 3959857203) (lf 12175256455500821782594) (lf 131407143297191)) (node (node (lf 6375596055) (lf 1376296) (lf 6375596055) (lf 6375596055)) (lf 31339638497305) (lf 62128917192781) (lf 132507057873101)) (node (node (lf 30239724216359) (lf 138551887888456) (lf 30239724216359) (lf 30239724216359)) (lf 68723839311917) (lf 52233044189259) (lf 141303419314353))) (node (node (node (lf 3025491222364862709779) (lf 3350935) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 12684992677) (lf 46734143692867) (lf 9371954918371161129118)) (node (node (lf 50031738707987) (lf 3178833) (lf 50031738707987) (lf 50031738707987)) (lf 12550824099) (lf 5167996997) (lf 66527500509225)) (node (node (lf 53330676293657) (lf 128654940913716) (lf 53330676293657) (lf 53330676293657)) (lf 106115288703145) (lf 1080987069898670280) (lf 69826572574823)) (node (node (lf 127005875298467) (lf 138553095848026) (lf 127005875298467) (lf 127005875298467)) (lf 106115557138589) (lf 122060489179290) (lf 17249018041))) (node (node (node (lf 46732801155093) (lf 3195157) (lf 46732801155093) (lf 46732801155093)) (lf 11879702695) (lf 12027736546106405347394) (lf 15101304993)) (node (node (lf 981886983952621714) (lf 3309933) (lf 981886983952621714) (lf 981886983952621714)) (lf 103915996881045) (lf 14832738501) (lf 1925227)) (node (node (lf 2885984291) (lf 139650191573046) (lf 2885984291) (lf 2885984291)) (lf 34638710399019) (lf 14832804037) (lf 132507192090799)) (node (node (lf 128104984289447) (lf 131956831289446) (lf 128104984289447) (lf 128104984289447)) (lf 69823350956087) (lf 68725718556749) (lf 1153060608667254972)))) (node (node (node (node (lf 145140366901257) (lf 141304358969537) (lf 145140366901257) (lf 145140366901257)) (lf 102815948431523) (lf 106115557171377) (lf 9298167940976811344028)) (node (node (lf 1252017190694215698) (lf 3227943) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 106114751783081) (lf 110514274869385) (lf 495453140528414758)) (node (node (lf 12684861589) (lf 131951596797976) (lf 12684861589) (lf 12684861589)) (lf 31339772813353) (lf 16040714443) (lf 1071985919098699946)) (node (node (lf 1315079681447600162) (lf 131954281152576) (lf 1315079681447600162) (lf 1315079681447600162)) (lf 35738222026805) (lf 15101239497) (lf 62129856946257))) (node (node (node (lf 1433759) (lf 9482770506747171569856) (lf 1433759) (lf 1433759)) (lf 4094042157) (lf 5033746499) (lf 15101321423)) (node (node (lf 252219172996694024) (lf 3350935) (lf 252219172996694024) (lf 252219172996694024)) (lf 3691405347) (lf 120410282221763) (lf 1071984270166769830)) (node (node (lf 14966595743) (lf 136350717116456) (lf 14966595743) (lf 14966595743)) (lf 66524816023593) (lf 12396716473473078771788) (lf 139104396091597)) (node (node (lf 56628540137507) (lf 1736788) (lf 56628540137507) (lf 56628540137507)) (lf 95507501207548606221221916) (lf 423388948615282762) (lf 9445818464107209818288))) (node (node (node (lf 10403111059) (lf 3195149) (lf 10403111059) (lf 10403111059)) (lf 1433647) (lf 1459212463857246274) (lf 53332689952801)) (node (node (lf 120407194837147) (lf 3277139) (lf 120407194837147) (lf 120407194837147)) (lf 33538661834773) (lf 6241787981) (lf 136904835915977)) (node (node (lf 106113677910173) (lf 102266795671606) (lf 106113677910173) (lf 106113677910173)) (lf 136901614280873) (lf 5704933395) (lf 69826572574767)) (node (node (lf 1035927981128999074) (lf 128657893703776) (lf 1035927981128999074) (lf 1035927981128999074)) (lf 139100905971885) (lf 68725987057755) (lf 68726792364093))) (node (node (node (lf 86321931657363) (lf 3211543) (lf 86321931657363) (lf 86321931657363)) (lf 16040452263) (lf 13893181639) (lf 1859683)) (node (node (lf 4093878299) (lf 3342703) (lf 4093878299) (lf 4093878299)) (lf 846776247694688404) (lf 1695823) (lf 59930565173291)) (node (node (lf 6644097059) (lf 119859250413626) (lf 6644097059) (lf 6644097059)) (lf 2287666513556575436826) (lf 120960574849172) (lf 140203907735759)) (node (node (lf 128105521160357) (lf 131957099724906) (lf 128105521160357) (lf 128105521160357)) (lf 34638576148511) (lf 123709890978005) (lf 8523726942)))) (node (node (node (node (lf 13423149193) (lf 141304224751857) (lf 13423149193) (lf 13423149193)) (lf 129204361715875) (lf 141300197630113) (lf 53332690034767)) (node (node (lf 100615985504407) (lf 3244331) (lf 100615985504407) (lf 100615985504407)) (lf 132503030833321) (lf 13490512009) (lf 128108608643271)) (node (node (lf 1302559) (lf 98967321215016) (lf 1302559) (lf 1302559)) (lf 35737953558553) (lf 8781650092566125297862) (lf 62129722712109)) (node (node (lf 99517413531813) (lf 116561655005256) (lf 99517413531813) (lf 99517413531813)) (lf 33539064504365) (lf 14295834777) (lf 508966138500743216))) (node (node (node (lf 1204243) (lf 3162371) (lf 1204243) (lf 1204243)) (lf 7315365933) (lf 13356277955) (lf 140202833862815)) (node (node (lf 12416393367) (lf 3162439) (lf 12416393367) (lf 12416393367)) (lf 92484965266054652776169490) (lf 129206509461699) (lf 62129454243913)) (node (node (lf 999887088878043286) (lf 102266661453876) (lf 999887088878043286) (lf 999887088878043286)) (lf 101717107974313) (lf 132506252353743) (lf 1080994218401956012)) (node (node (lf 96218610196643) (lf 136353669906516) (lf 96218610196643) (lf 96218610196643)) (lf 106115557187741) (lf 122610379350219) (lf 811059))) (node (node (node (lf 1220629) (lf 3326221) (lf 1220629) (lf 1220629)) (lf 3154468903) (lf 112163609419970) (lf 436900847076114464)) (node (node (lf 102815008776339) (lf 3211615) (lf 102815008776339) (lf 102815008776339)) (lf 252230719546621972) (lf 7315628109) (lf 136905372803241)) (node (node (lf 123708011454621) (lf 119858981978166) (lf 123708011454621) (lf 123708011454621)) (lf 136902151184537) (lf 1744981) (lf 69826438324271)) (node (node (lf 2066251531580122365960) (lf 139653010145376) (lf 2066251531580122365960) (lf 2066251531580122365960)) (lf 9298010295745849426076) (lf 51133398294557) (lf 68726725247036))) (node (node (node (lf 117110136283283) (lf 3195163) (lf 117110136283283) (lf 117110136283283)) (lf 62125695688745) (lf 127007486173379) (lf 7181459523)) (node (node (lf 6241394717) (lf 92369177608216) (lf 6241394717) (lf 6241394717)) (lf 279253966913945638) (lf 7449747535) (lf 495455339819909162)) (node (node (lf 12013838499) (lf 128655343566906) (lf 12013838499) (lf 12013838499)) (lf 270248416591036442) (lf 14966907031) (lf 131407411994799)) (node (node (lf 8560081976655523119240) (lf 136355548954736) (lf 8560081976655523119240) (lf 8560081976655523119240)) (lf 69823216672815) (lf 121510733455565) (lf 141304358887647))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x2792505c10b0059 0x28364f389e10d7a 0x283e18d83211281 0x283c4ac832d1279) (w 0x26e435e89bc941f 0x284e0cd82f49423 0xd250ac1c90d69 0x23f44314a1790c6)) (q (w 0x286600380351086 0x112a50dc1b70372 0xeb43ed4a1d897a 0x28861fc87f8943f) (w 0xe3250ac7c51429 0x171a511c2c30776 0x1ccc0164a258c8e 0x1a644ea4a278e6a))) (q (q (w 0x218447d88ce9453 0x28b647d88549457 0x28be0038025107e 0x1a2c518c68d001d) (w 0x1a2c26187149467 0x28de41f8006946b 0x215a51cc7490d2d 0x28ee0128845908a)) (q (w 0x1e0401e4a3d90c6 0x12ec0164a3f8f06 0x94c273802c9483 0x3a521c7110e2e) (w 0x291e1678a4585a2 0xf2c524c3c90059 0x29361e58a269497 0x1f1a527c6050059)))) (q (q (q (w 0x191c01e4a518d0a 0x6cc17f4a538c92 0x295e07285c894ab 0x159a52cc64d1011) (w 0x20344004a5b80be 0xe3a52fc77714bb 0xe142e44a618426 0x299627387e894c7)) (q (w 0xb2533c4e70b99 0x3a534c4e7048e 0x204c4004a6b8446 0x29be3b4871694db) (w 0x1ad2538c7730079 0x1c5a539c1c30db2 0x146c01e4a758446 0x23ec45c4a778f0e))) (q (q (w 0x13945324a799192 0x29ee1e6802c94cb 0x29f615783a305b5 0x204453fc3d10fd5) (w 0xb041a1830c9503 0x230e47c88c29507 0x1f4a542c47b0d69 0x2a261a98a87905a)) (q (w 0x225a545c8110fd1 0x11ac34a489791f2 0x2a3e2eb87dc951b 0x1862548c6430b01) (w 0xf4c0164a9389e6 0x19343bc803c952b 0x2a662fb85c8952f 0x10aa54dc39706f1))))) (q (q (q (q (w 0x19142c04a9d8546 0xb0419e830a953f 0x2a8e31087fa9543 0x1fa2552c3530fa5) (w 0x1dc44014aa78c1e 0x2aae1ae87d29553 0x13042e74aad8db2 0xe743ee4aaf8c82)) (q (w 0xb041a1830a9563 0x2ad6164830a9567 0x10a255bc3c70719 0xf041c64ab98546) (w 0x23f443f4abb8592 0xd4069886310ff 0x2afe325803c957b 0x2b063fd85090ff1))) (q (q (w 0x1a7243ec8fb10f9 0x1d3c3fc4ac38eb2 0x2b1e39c802c958b 0x198427fc4ff0fed) (w 0x2a5c4024ac98c4a 0x11ec3584a979006 0x2b363c288009597 0xb241c64acf8c96)) (q (w 0x2b4e0e486b295a3 0x1eea56ac737158d 0x1d843fb4ad78e6e 0x2b6e1e887ec95b3) (w 0xb7a56ec0e50725 0x1f143884adf855a 0x2b8e298866095c3 0x21aa572c3a306f5)))) (q (q (q (w 0x239c427c035109e 0xd3c151842090d7 0xb0c1dd82f095cf 0x2bae14b842095d3) (w 0x2a72576c7370059 0xd3c55c4a9d869e 0x13fe27e84fe95df 0x2bb61ec83d715d9)) (q (w 0x22ca456c8fd1159 0x100c459c86711e6 0xfbc3fd4af1806a 0x2bd63b58a6c95e7) (w 0x1ac257bc1a90619 0xd643e94af98d0a 0x2bf60d486b295f7 0xfbc3fc4aff8cee))) (q (q (w 0x2c0e0e7830c9603 0x1ac2582c1a90d71 0x7041864b078ee6 0x2c2e14e82049613) (w 0x2b1e08a84f3158d 0x1ac2538c77514e1 0xf441794b0d88f2 0x293e3038a4e961f)) (q (w 0x2e224cc4990b01 0x2c4e1978b118026 0x1fa43f583d3149d 0x2c5e1ea87ec962b) (w 0x1ce439b8a4f005a 0x1b344974b19962a 0x274a58dc9e5134a 0x1dd40e94b1d8b1a)))))) (q (q (q (q (q (w 0x3424086b10d6a 0x2c86054803c963f 0x13cc016860d0e85 0x2c1e2418b069647) (w 0x1aca592c3450611 0x2a52593c775039a 0x7241014a9587aa 0x2aa595c3451653)) (q (w 0x184456a4b2d80b2 0x2a9a597c7ed0fd6 0x209c5978a950e6e 0x11042718462954f) (w 0x232647d88c888c7 0x2cc625684ab145d 0x1d9443488e511e9 0x1bc16e4765806a))) (q (q (w 0x2cce1d687dc91eb 0x159a420c841146d 0x21540124a3780de 0xabc1cb82da966b) (w 0x53c3304b37865a 0x2cee03582dc9673 0x12ba59ec7591601 0x2cfe38186fd09a6)) (q (w 0x10525a0c2ad0601 0x224a5a1c23b046a 0xd2516c025145a 0x53c20a4a3d947a) (w 0x210e47e8842968b 0x2ca5a3c007112a 0x1f4a5a4c14900d6 0x28ba5a5c6d1103e)))) (q (q (q (w 0x1fc25a6c5550aae 0xcf42154b4f8e32 0x2d4e3ac869696a3 0x1e625aac5310f3d) (w 0xb041784b578a62 0xad41804b598686 0x2d763ac869496b7 0x1fa25afc68f0f8d)) (q (w 0x131c2e74b61901a 0x2d962fd87ec96c7 0x1ae25b3c1cf0d69 0x232442a4b69839e) (w 0x1f4a42ac025095e 0xd341864b6b86ae 0x18743a3880096db 0x2dc63a587f696df))) (q (q (w 0x1ed25b9c7470d29 0xa243cd4b758e8e 0x2de60a7865c96ef 0x1a3a5bdc3950fb9) (w 0x196a5bec0090016 0x6cc34b4b7f8a62 0x2e0e03782de9703 0xd9a5c2cb7d0f8d)) (q (w 0x2dca1b1c3630106 0xb241c54b7388ce 0x1d2433c8694970f 0x2e2e161838c9713) (w 0x1f725c6c7910e1d 0xe242e74b8f8746 0x2d8a1c4c4c3146a 0x1f625c8c00b01ca))))) (q (q (q (q (w 0x20444024b938e36 0x21964328034972b 0x1f1a5cbc3e90ff1 0x70c3594b99858e) (w 0x2e7652387c69737 0x10825cfc0570719 0x2ac2c04ba186b6 0x10aa5d1c00b0902)) (q (w 0x16c0734ba5868a 0x2ea63868392974f 0x2d8e005805716c5 0x173a5d5c08f0b01) (w 0xb243e3470d8e1a 0x2ebe144879e975b 0xb6a5d8c80b1001 0x161c4db4bb3855e))) (q (q (w 0x2ede08b8ad4976b 0x21825dcc441098d 0x4342e6486191f6 0xf432688049777) (w 0x2efe27587b6977b 0x2f0615782ad12ad 0xf25e1c10d0059 0x1de43dc4bc58c9a)) (q (w 0x192c52f4bc78532 0x2f2e3bc88029793 0x2a5a5e6c5530f85 0x2daa54bcbc91026) (w 0xf8c17f4bc98dbe 0x13b42a44bcf856a 0x25fc1ce899489db 0x2f4e04f830a97a3)))) (q (q (q (w 0xbd417881170111 0x1afc38d879897ab 0xf6a5ebc5310e92 0xc225ecc0290056) (w 0x18845bc4bdb8832 0xb25efc5d317bb 0xb25f0c60b0c1a 0x268a5f1c6110c1e)) (q (w 0x2cc0a7892d0026 0x1a245b34be5816a 0x1f7407e865c96cf 0x29940164be78bda) (w 0x171c1298be9821a 0x18043f68beb8b92 0xa4013873e97db 0x2fc60e7831097df))) (q (q (w 0x1fe45f9c3e912b1 0xfe41bd4bf59442 0x7241844bf7856a 0x22fe47d88be97f3) (w 0x2fee01a88611145 0x1cee39d802b0e79 0x290a39ec7190e21 0x290e1c9838b021a)) (q (w 0x2ff641885470f71 0x5925ffc4bf0895 0x10a42118c018226 0x301600e82049807) (w 0x38c09f4c078b46 0x4240b24c0982b6 0x190c4044c0b8266 0x2e7e1688b9e981b))))))) (q (q (q (q (q (q (w 0x26ea607c17b0349 0x302c2104c118e36 0x3056111838a9827 0xd260bc6210fed) (w 0x1fda515c5351456 0x19f434b4c198eb2 0x19a42104c1b836e 0x4de09b81648cd3)) (q (w 0x1f6260ec2430715 0x60c1c54c1f8bae 0x5f40d24c21830a 0x30961e087ea9847) (w 0x22ea613c2210715 0x2b841c548bb91f2 0x9442288a495c3 0x18742c048458516))) (q (q (w 0x1e7411c828a9853 0x210c0034c2b8f32 0x22ce45980349087 0x26ca616cbab0605) (w 0x1c6c3ed4c2f8bae 0x37e06f800e9863 0x217601288e510b9 0x30ce52380df0719)) (q (w 0xb7261ac10305b9 0x1fea61bc06b076a 0x30ee2008c398c4e 0x30f6134826705fd) (w 0xed41d985eb0049 0x1f7261fc7db0fb2 0x310e2f68c41876a 0x1244249842f08ad)))) (q (q (q (w 0x31160a0866288af 0x89a623c6391009 0x218401a4c49848e 0x312e10d838a90c3) (w 0xb2626c23505b5 0xb2627c72f0e62 0x2b1c3f64c518436 0x1db401e4ac78fd6)) (q (w 0x1840594c538ede 0x315e2a2867498ab 0x9262cc13b0719 0x215c61f87230e42) (w 0x1d7401a886311fa 0x42421248579886 0x30fe0ad803c90c7 0x109262dc7090b99))) (q (q (w 0x1df43874c3f987e 0x1eea62ec4c10d0a 0x10aa62fc7b30a22 0x1cb43f54c6182ba) (w 0x3196563842a98c7 0x46c30d802b07c1 0x53c195841098cf 0x31ae1648bf898d3)) (q (w 0x222a636c2410551 0x1c0ca883f11f6 0x2ee241fc67b0cfa 0x208c6124bb989c6) (w 0x308e1218c2298df 0x29ba539c68914e5 0x1a245934a6f8d0a 0x2ade1618ab6964f))))) (q (q (q (q (w 0x2fc25e9c34717a5 0x19e45614bf18596 0x2d261958b489587 0x2e1258cc8271631) (w 0x1a3453a4b8580b6 0x211e423800694eb 0x1a424c849000d 0x2134003484b9096)) (q (w 0x213642d8024800f 0x9242cc8590049 0x219c01a402590be 0xd6434803490b7) (w 0x157215fc8a9057d 0x235c2ae485f91aa 0x1a0e47486828abb 0x224a433c8fb10e9))) (q (q (w 0x23ec44d486991f6 0x21be47e886e90eb 0x2272446c8fd1119 0x23f4465489391fa) (w 0x227647e88ec9137 0x217a15fc8fd057d 0x23e4429485f91fa 0x21c647c887090a7)) (q (w 0x223a43cc8f910f1 0x23e4423488f91f2 0x21264798848908f 0x216a426c8f31099) (w 0x2394462485b91e6 0x212e472884a9153 0x1a01ac8e50069 0x22dc0124007916e)))) (q (q (q (w 0x22de1368c6c804b 0x2952462c687163d 0x232e15a83e3063a 0x105246ac2cd001d) (w 0x1c5a46bc14f066a 0x112a472c70f048e 0xc7420748e98986 0x93c0d048ed87c6)) (q (w 0x1d12479c2f505e6 0x39a47cc70f11ca 0x127437648fb8052 0x252a47ec6b30d72) (w 0x117447c4b1f971e 0x29c18548f98882 0x31c62eb89c698db 0x1c6c4f14c7393a6))) (q (q (w 0xcd418e890298eb 0x248418f88fe863b 0xb140d04c77863a 0xbc263cc2f305f2) (w 0x31ee16287c70302 0x1ac263ec6cb13cd 0x1a2c3e34c7f8d0e 0x1e8c3d4870e9903)) (q (w 0x321616287c69907 0xfe43fd4c878d1a 0x31d663a89e49913 0x322e4b88af312ad) (w 0x1a24646c687001d 0x324609d80e6991f 0x259a649c7490df5 0x3256644896916e2)))))) (q (q (q (q (q (w 0x2fce3fd8c8917e5 0x325e1f483f912b1 0x2d4a5f9cbf31915 0x2ebc47f4b538cf2) (w 0x1a240074baf922e 0x146428a844a9917 0x1c5c47282249933 0x3276627870e9937)) (q (w 0x327e1118c4f0e21 0x25ac4c18c89140d 0x32860e686b89307 0x328e19d801303cd) (w 0x3296193832511fd 0x3294490833b1205 0x2141e782f2994b 0x14bc2948a3c994f))) (q (q (w 0x52c655c1451953 0x27fc48c865d0cb6 0x88c52149db93b6 0x32be3258bc4995b) (w 0x258a658c2b505fd 0xc6c4904cb39912 0xcc449e4cb5923e 0x264265accb5064a)) (q (w 0x32e63fd8cb787d2 0x32ee49283311281 0x32ec19b832d123d 0x2b242f28a3c9977) (w 0x226c2584cbd8cba 0x3cc2dc4cbf942e 0x13fc42d888902a2 0x154c2e9865b0cba)))) (q (q (q (w 0x330e44281509983 0x33160a8884d1111 0x112c27884ef0fd1 0xb2c0ea4cc794ca) (w 0x332e43c88649993 0x22fc420867d08dd 0x289a237c4551172 0x1fa43f688b987aa)) (q (w 0x333615787c2917f 0x1a424484d508dd 0x10ec27d85670aca 0x115400388bc8877) (w 0x289c54a87ea88df 0x333e45f86110c1e 0xc2a668c6d10fa5 0xfec51e4cd38f8a))) (q (q (w 0x1e7266bc3fd19ab 0x14342a44cd984fe 0x33761fc830099b7 0x337e1448329081d) (w 0x26a2670c11b0c29 0x2d4a671c9f70a62 0xa2446b4ce58366 0xe7c0c982da99cf)) (q (w 0x33ae051830a99d3 0x27fa676c289081d 0x196a677c93719be 0x33ce2ea8cf18a56) (w 0x6b450c4cf5966a 0x5443314cf78362 0x33ee2ac87c299f3 0x53c05b4cfd8cfe))))) (q (q (q (q (w 0x2a9c4c84cff8026 0x1fec5b883e913ca 0x340e36789a49a03 0x3404682c621138d) (w 0x341e2c389e69a03 0x3426298874b0f31 0x34064f58d0113d1 0x289a685c42f08e1)) (q (w 0x34363f587ed0c22 0x32e2687c3e90ff5 0x271c4f18621199e 0x34064f58d0113d2) (w 0x274a688c55b108d 0x16544884d019a02 0x34562f28cf09a27 0x345e2aa85571081))) (q (q (w 0x34662e98553146d 0x346e0c881931699 0x28ea68ec74f1441 0x34646604d1f8baa) (w 0xfa41fd83fd1a43 0x348e4db89c70ff6 0xcc4674c2af19d1 0x17a42f28a3a9a4b)) (q (w 0x34046828d229a4f 0x1d3c4ec4d0193d6 0x34044e94d2393aa 0xfec3af87f89a03) (w 0x133c2818cd49a53 0x16dc3fd87f7019a 0x133e2a985650b72 0x1a044218d29142d)))) (q (q (q (w 0x19ec33e8a1899ab 0x3406680894a9a53 0x117c01684411775 0x18042bb859d09e2) (w 0x14c648459d84a6 0x45c0168a650b9a 0x1fa41298bed0b3a 0x2ee22cec6010fda)) (q (w 0x289c3f54d2b8a2a 0x1fb45f587e89a5b 0x1d4438886497d7 0x104402180f304fa) (w 0xb741bd840f18d2 0x2af61318abc81e7 0x34be4f18b7113c9 0xfa44c88ccf1632))) (q (q (w 0x18745f64d318ff6 0x2fb630087e91a62 0x3ca698c33113cd 0x3ce15783e9072e) (w 0x2fb64f58bed136d 0x1c0a699c0130925 0x335269ac6fd09a6 0x79266acd350cfe)) (q (w 0x217c3e14d378026 0x34045f689e890bf 0x34e6447819497db 0xe8469dc07105b9) (w 0x51c2084d3d855e 0x8643884d3f872e 0x9fc6544d418d1a 0x26926a1c79b0f32)))))))) (q (q (q (q (q (q (q (w 0x1bc6894d458b22 0x35263038b169a8f 0x293a6a5ccb70ff1 0x2fac3f38423049a) (w 0x352c4b18349162a 0x35363fb861d1442 0x353e4f2874b13c5 0x352458c8d51944e)) (q (w 0x351c16e4d53962a 0x351e3f58395055e 0x35426aac74f1325 0x351c5f5860715aa) (w 0x351e6a98cb90c3a 0x1c426a8c3971321 0x351c6a64d538d0a 0x353629889a49a8f))) (q (q (w 0x351c497832f1a25 0x355e27f865a9a8f 0x221444388611a4e 0xdec55e83789ab3) (w 0x34f416e80691ab7 0xe5c1f482af0b5a 0x30f466580969abb 0xb740348d5f8602)) (q (w 0x35743fc4d61855e 0x32e4313862507d2 0x155422885649973 0x155c034856688a3) (w 0x14ac2c989889abb 0x1bc48381510cc6 0x3574423819105be 0x221459a8d2708a2)))) (q (q (q (w 0xfec4308865142e 0x33a469e82af0ff2 0x32e665c89909ac7 0x349c2288d5d108d) (w 0x21844328a17166a 0x189c31283fb1acb 0x359e69e87f70ff2 0x17241ca80c906f5)) (q (w 0x98c1c04d698fde 0x211c441886501a6 0x10d43e14d6b9092 0x35ac2aa85651adb) (w 0xb642b44d6b9aba 0x98c341843506f2 0x285c3e1875f0ec6 0x17946938d1b10ba))) (q (q (w 0x35ac0c98191055e 0x1fe469e8191055e 0x35ae3fd86250c4e 0x1f0c2b484350d05) (w 0x179468d885d1adf 0x13fc56c875d0cb6 0x35640a8806f1aca 0x1fd41fe83fb197a)) (q (w 0x64c69e8d671ad6 0x101c15785ad0322 0x35ce1318a3c9ae3 0x5a6bac0c90b91) (w 0x34c367888110a6 0x99c0ef838103c2 0x77a6bbc25d04c6 0x14bc0b98017051e))))) (q (q (q (q (w 0x34c33183810a56 0x2cd443f8d2702a2 0x285c42888851146 0x18946bb8d6510c2) (w 0x34f43fc87fb0c4e 0xb7c037806919d2 0x54465e4d77855e 0x1a145424cbd9ab2)) (q (w 0x1aec4f189e1134a 0x77c0f381a919ee 0x14ac2978017051e 0x349c0a88cd50cc6) (w 0x214444288a3166a 0x35944308a17000a 0xdbc65e86250fea 0x1bc6bb83fd07f6))) (q (q (w 0x33a45d982df00d2 0x24bc6b889e71a7a 0xabc2d68cb9080e 0x120c01e40179a8e) (w 0xdbe320803c83bf 0x34c265cc1df0b02 0x5e49780171a8e 0x25ba46ac2cb11a9)) (q (w 0x31a266ac99d07c6 0x5c4f54c69872e 0x35245138b14802f 0x2fb400b8d0099ef) (w 0xfec3fa8cbc802f 0x6446b58d6707fa 0x2cda5f6cce91a7a 0x60c1124d019ad6)))) (q (q (q (w 0x356602480989a8f 0x359e2aa85571085 0x275a00bc01713d1 0x275a6b8c9d90e96) (w 0x5c4e94d798eb2 0x2cd42288842802f 0x35ee036806308a3 0x349c6bd8d670acd)) (q (w 0x15926bdc861142e 0x1b4c5654d7d9ace 0x19e03388429aff 0x25326c0c06d0171) (w 0x196a6c1c9510e9e 0x5c4a54d859952 0x21842288a16802f 0x355e3128d5688a3))) (q (q (w 0xdfa6c3c5e7171d 0x19fc0698d898422 0x211c3e1887d10ea 0x1a42b08b3510b2) (w 0x34f416e84df0322 0x2e3c3ed8d251766 0x362e19882af0746 0x249c24086c31261)) (q (w 0xb2c1668593001e 0x1874051830b0b02 0x363e6c389d29b1b 0x1a40694d91802e) (w 0x364e1578d3d05ba 0x19826cac6f90421 0x221c50b84ff02a2 0x4002855c9b2f)))))) (q (q (q (q (q (w 0x10c44180d29b33 0xabc67482dd109a 0x36763aa87289b37 0x28ec50b86251b2d) (w 0x6445174d9799d2 0x36865d98ce91b3f 0xfa41fd83fd1b2d 0x84442b87f69b2f)) (q (w 0xdfc50b88a10c4a 0x366c0c88a3b10ba 0xabc1d18bb319d2 0x17ac62183fb07fa) (w 0x28aa6d1c5ad171e 0x356462a4a2b89fe 0x28ec119837f01a6 0x216c50b888310f6))) (q (q (w 0xff415786250caa 0x1ca262ac3fb07f2 0x8426acc85d11de 0x33143304da58dee) (w 0x18946ab84ff0bd6 0x367642b8d9c9b4f 0x36a600b8d311b45 0x369e51d8da7142d)) (q (w 0x26dc19785a11221 0x364400b8da31b52 0x17ac11e8da69b53 0x2e3c62187db1766) (w 0x23bc6ce4da78746 0x28ec42e87f7142e 0x2ecc2f5823d18aa 0x369c5c78c430fb6)))) (q (q (q (w 0xfa41fd83fd0746 0x33c62f58cf098ab 0x1ca26cecda9125d 0x23bc3fc875f0eae) (w 0x33a451d885d142e 0xe8c5c787db0bd6 0x369e3fd86250c4e 0x162448c4da99886)) (q (w 0x36a41988d069b57 0x8f46b94da9936e 0xabc5d983790ff2 0x36b62c389369ae7) (w 0x2e3c3ed85eb1ae5 0x18943138c430746 0x36be69c88589ae7 0x23fa6b9cd730ff5))) (q (q (w 0x36b41998db18b12 0x36746d489291ae6 0x926c8cd91002e 0x137c2f988dd19d2) (w 0x17cc42688da9b3b 0x36466c889d29b53 0x2da6d6c1291b35 0x27aa096c12d0246)) (q (w 0x1240694d919b22 0x21844424127824e 0x361c4db4db382a2 0x36de2eb8b8e9b6b) (w 0x36e648885931349 0x330a6ddcdb7138d 0x355c32e886101f6 0x36446dd80169987))))) (q (q (q (q (w 0xdec2d887fa802f 0x5e00b89d29b23 0x30ba6dbcdb71255 0x53c2084c2f8bce) (w 0x15226dfc39d1b7b 0xaf40694dc189c2 0x28f21bec37906fa 0x196c6ab83a509b2)) (q (w 0xfec1fe87dd0fb2 0x3840074dc38ff6 0x5e00b894a9b8b 0x124266ec2b519b9) (w 0x285a283c4ff0a0e 0x33626e3c3fd07f6 0x8cc1bc4cd98eae 0x26aa6e4c3a50fb6))) (q (q (w 0x164c4d789891632 0x241c41389169b97 0x14ac6e58dcd9236 0x22140a886631952) (w 0x189c6e388611476 0x372e1f483fb0c4a 0xfa431286271ac5 0x221467c4d638fea)) (q (w 0x37466548cf89b9f 0x14c44ff88271331 0x33a41988a05135a 0x218444281510cc6) (w 0xfa41fd86250c4e 0x372c69289190b26 0x374e222800e9b97 0x50408380c90b9e)))) (q (q (q (w 0xb2c166808b018e 0x28c2c080f10616 0xc4c1a38d628117 0x18742c9801f0116) (w 0x34f200fc0710742 0x7c48c408b8662 0x35da00fcdcb0116 0x373a083c33117da)) (q (w 0x27fc3ab853110c2 0x28144cc89ad104e 0x189c2d68593020e 0x21fc6c94bed8c4a) (w 0x103c1bd827d142e 0xabc5f683970652 0x2fb631286270b5a 0x357408383971ab5))) (q (q (w 0x16b41578bed1232 0x131a5f6c6250c4e 0x144c2c984851aa6 0x16043f08605088a) (w 0x32405185c90b9e 0xdec5028919040e 0x2fb41d0808b06f2 0x1fe43a3861d055e)) (q (w 0x7e4db8017003e 0xff4692808b1979 0x2fb63fd83e907f6 0x3c65c8481153d) (w 0xc3c5f882cd03a2 0x27c465cc0a30616 0xd1c41389ff0e9e 0x2fb450289191332))))))) (q (q (q (q (q (q (w 0x354e3fb87fb07d2 0x356e5bf8593133d 0x242c4c58827137a 0x1fec1f48d531382) (w 0x1a6a00fc017003e 0x32e418789310352 0x1fd449283471b1a 0x28c2c0846707d2)) (q (w 0x542484d538c3a 0x1b243ab886110a2 0x98c2284d638a62 0x34f41bc816f045e) (w 0x32ec1cb8d5d166e 0x358c49a8827124a 0x119c4938d530ff2 0x189405185810b26))) (q (q (w 0x23fc157861d0c4e 0x1d3c65c89309ac7 0x24941a38827126a 0x358c3fd87f707d2) (w 0x24e449b892911fe 0x35ea00fc017003e 0xabc69282df0322 0x279c6b1c06f065e)) (q (w 0x35de313862507f6 0xcbc1578d6b05bd 0x36362d68d6b80de 0xe8459d4d779aee) (w 0x35dc4db4b3b855e 0x355c6b14d77925e 0x37560c882de9b97 0x209c67480ad13b5)))) (q (q (q (w 0xff46e58a051332 0xcbc3fd83e907f6 0x26f459d8d8493b7 0x26fc4c58d25104e) (w 0xff419789db1382 0x36163fd83e907f6 0xb7432d839f1951 0x1bc41389351a7a)) (q (w 0x24dc49489250666 0xfec1f48d851272 0x7c6bb87fb07fa 0x33e200fc2af002e) (w 0x365c4b488850a5e 0x325c4b6882710c2 0x189c1fc83fb07d2 0x41a67cc3310c4a))) (q (q (w 0x33e4083c3311a02 0x32a46e74cf98116 0x209c4ff875710c2 0xe5c1d0839f1332) (w 0xfe418b8a211ac2 0x16b467c8a0512d6 0x33e64db86250c4e 0x189c6b183fb1ad5)) (q (w 0xfe46c64d018c4a 0x35ae2d68d0112d6 0x1d2c06982110701 0x285c4de887f1126) (w 0x30f441380930356 0x262c59d83011962 0x34941fc8a2101e6 0x35ac4e089bf12ba))))) (q (q (q (q (w 0x16b41578cf9065e 0x359a67cc6250c4e 0x28dc50b82df02da 0x357c6588c3d00de) (w 0x32d41fc8a211aba 0x33e449b89291242 0x32d615786270c4a 0x24844ae8d8517d9)) (q (w 0x7c65a8c891306 0x41a00fc01706d6 0x32d66928d271b8e 0x266267cc6250b5a) (w 0x35ae1f48cb9068e 0xdea6bbc3471971 0x35dc4cc8d85872e 0x111428984851ad6))) (q (q (w 0x17242c080c90b26 0xabc48c80a30b8e 0x246630e85d119f2 0x27fa65ac6251969) (w 0x349c4138a170eae 0x35841cb839f1332 0x25ac1fc83171442 0x18943138cb5140a)) (q (w 0x121248cc5ad1232 0x164c22285131aee 0x8424b5c0a30b02 0x1d2c0d58a171126) (w 0x28846588c3d0702 0x26f44b5895d07f2 0x17244c580c9104e 0xcc469280f30b8e)))) (q (q (q (w 0x24644e089bf1216 0x189c30e85d1055e 0x33a469349198c4a 0xcbc3128dc712d7) (w 0x1d5c4b58a16996b 0x31a44cc882713fe 0x34045028cb50ff2 0xcbc31286270b5a)) (q (w 0x32d626f8a3a92d7 0x33e63fa8dc70f32 0x246648c896b136d 0x25ae1fc8d531241) (w 0x8c41318d27142d 0x1fe46a9c38106f6 0x1894313896b1ac3 0x349c6e38d6092d7))) (q (q (w 0xccc03782dd073e 0x1724064896b11fe 0x189448c89371252 0x1744157861d0c4e) (w 0xff46928cbc9233 0x279c3fd83e907f6 0x32a4330496b8bd2 0x30d26b0c151197b)) (q (w 0x32e44dc4d6b8742 0x209c1a389bd0e9e 0x2704485895d1316 0xfa43fb8c8912d6) (w 0x346c6b7496b8ff6 0x358c42e8ad90eba 0xabc69282df0322 0x1fec1fd83fd0fee)))))) (q (q (q (q (q (w 0x279c65cc06f065e 0x25ac4db85e90bca 0x364c117837e92d7 0x346e1cf82af1766) (w 0xfa44928d7711fd 0x24c464489210ff6 0x346a490c7f70e9e 0x21fc69389210666)) (q (w 0x209c49a8755142e 0x24e449b8929124a 0xff41fd83e912d6 0x7c48c87fb0fee) (w 0x198a00fc0170b5a 0x209c0a889cb1952 0x216c4c68d271112 0x41c1fd83e91b8e))) (q (q (w 0x27346808d250116 0x189449589cf1366 0x2732083c6210c4e 0xfec1fe8bed1982) (w 0xb720a8c7fb07d2 0xabc6b08cc30742 0x1d5442d888907d2 0x1fec1fd83fd0fee)) (q (w 0x24866ad890a9233 0x349449085d91a3d 0x209c4de87551b8e 0x27044df89b31316) (w 0x1fec1f487f702a2 0x17a42f28cb882a3 0x248668c89db139a 0x28ec65485d50cb5)))) (q (q (q (w 0x26f43aa8b3b1b8e 0x26cc4c588271a4a 0xcbc49089c1137e 0xfec1fe87f702a2) (w 0x24a20a8c7fb07d2 0xfa40a8892b1a42 0x41c3fd83fd07f6 0x2af200fc017003e)) (q (w 0xdec1bc80690256 0x274a083c2af05ba 0x16246e6401f803e 0x1bec54a8b4e82a3) (w 0x15dc42184e30cfe 0x64402f80650422 0xe845d982dd06fe 0x12a415781511ba2))) (q (q (w 0x162448340659126 0x371c42d888900ca 0x189431383fb0fea 0x2486413899080cb) (w 0x216c4448dd102a1 0xdec1c083a104c6 0xabc07980650ff2 0x349431286270abe)) (q (w 0x171c0648db10662 0x19630e86010b92 0x19603285891235 0x1941d0c5891219) (w 0x35aa032c621002e 0x1b2c67c490d855e 0x1d416f496b82a2 0x1d2c10880010322))))) (q (q (q (q (w 0x285c437889302a2 0x25ac3fc838104c6 0x189c2af82af01e6 0x172406486530c4a) (w 0x2434692861d0ba2 0x5c1d08db10662 0x19600f80650c42 0x5421d0ca270fe1)) (q (w 0x42c043415187d2 0x11342c08577014e 0x14ac248849308ce 0x25ae05686cf0026) (w 0x273e4c488271355 0x276e4ac882712d1 0x273c4ed896b19ad 0x17241f483f90c4a))) (q (q (w 0x1fc24edc61d0c02 0x28ec38c84cd152a 0x18943138dc71a86 0x20ec36586010fea) (w 0x2cec2c289db0f2a 0x188400b89c70666 0x6cc23849db9a4a 0x124c4b481e5085e)) (q (w 0x14ac4b5828f0922 0x248451d88c3114e 0x187450b8865006a 0x1b3c19986250c4e) (w 0x217a238c9cf0026 0x844000800502f2 0x11c43a58a171126 0x189c310855f0b0a)))) (q (q (q (w 0x3a238c2630c4a 0x11c42e4485f81b6 0xdec1cb861d0c02 0x18042e480c90702) (w 0xccc59d861d055e 0x1244685849288e3 0x161446189a10026 0x1d3c3ab8ca910ca)) (q (w 0x263441389cb0d96 0x276c3fc847101e6 0x7c2af80171a4a 0x2cec31286270c42) (w 0x30aa079c0650666 0x209c49a85310d92 0x1fd401a8925114e 0x189431383fb07d2))) (q (q (w 0x24d4364879e88e3 0x1c64413852b0516 0x1fc44928a3b114e 0xe541cb8a17006a) (w 0xe041bd823104c6 0x32449384710ff2 0x24ac30085c90b0a 0x7c157801701e6)) (q (w 0x189431386210c3a 0x27a403283331676 0x1fc438c8d4280cb 0x13344d68a950d9a) (w 0x180459d8a3b0b0a 0x209c4ff8ce9065e 0x371c6d58999065e 0x189431383e90fea))))))))) (q (q (q (q (q (q (q (q (w 0x15da079c621139a 0x1fc4513845f0216 0x12ec2618585152a 0x209c4ff874b13f2) (w 0x1fe46d58c691332 0x18042e385c901e6 0x19449b8a05139a 0x7c00b861d0c42)) (q (w 0x24344448d6080cb 0x1fea079c91910b6 0xff4079415182a2 0x1d543fd83e907f6) (w 0x21a079cd250fee 0x2792238c10b00a6 0x24663fd83e91242 0x24de4f08af913c5))) (q (q (w 0x26924b5c1cb0611 0x136c69989ad8b0a 0x371c6548a3b0cb6 0x1d5459d83fb07fa) (w 0x34943fb87fb0d96 0x74435c49cf8662 0x2af6261800e93b7 0x141e36780130a0d)) (q (w 0x197248cc9cf1231 0x36ca4e7c66109ae 0x5425a7c65d1aae 0x5c00f80651232) (w 0x5c198891901e6 0x1bb2079c01f00ca 0x3c24086b10b0a 0x5463e382cd0596)))) (q (q (q (w 0x24ba48cc13b0b99 0x542079c9e901e6 0x27e43a38685104e 0x27fc3a789f116e2) (w 0x1fec1f48999104e 0xdac4c187f7002e 0x7c03280f3140a 0x1df43bf803c803f)) (q (w 0x2dc030809880cb 0x1f1a079c0131626 0x260e16581518d1a 0x1c743cc49f9801e) (w 0x7c4e94bed8a5a 0x30ae1f48c68803f 0x1f1a65cc8750421 0x14bc32d4cc1859a))) (q (q (w 0x33e6240800e9987 0x34063fd8da31b75 0x271c6218da31b4d 0x340600f8d010c42) (w 0x36dc2d68c551ae5 0x24ba00fc01f1a02 0x279c4e9801f0662 0x246648c85c6803f)) (q (w 0x125621f849508bd 0x28ea62acc910b99 0x34061978b3b19d2 0x337a685c7e10b8d) (w 0x27944c883e9072e 0x5c4f48823103e 0x278200bc92f003e 0x346e4f28cdf8e9e))))) (q (q (q (q (w 0x244200fc587003d 0x6441084d1f8b12 0x1c9c3cd4d2186fe 0x36b46904d43850a) (w 0xcbc47a4d2194fa 0x5c00f8db49ab7 0x1c943cc401793a6 0xe8c1578d20803f)) (q (w 0x3692690c85d1142 0x10404b4d6182f2 0x35ae00b89ea9ac7 0x35be0a681030cb9) (w 0x1e626b9c5530ac9 0x198a6bbc52f09ba 0x21626c6c65b024a 0x50432f4d9390a6))) (q (q (w 0x365e1f48dbc8cbf 0x252a6d1c4710aed 0x138c22f4d6b9ad6 0x6b434b4da58882) (w 0x354c2b34da78cfa 0x357c2ab80410092 0x104a6a9c2b50602 0x36b619a8dab829e)) (q (w 0x1f6a6d8c0a7001d 0x36f61d28db78e4e 0x1f724b5c2cb12d5 0x37362f68dcb874e) (w 0x373e2f587250fb1 0x37466de8dcd166a 0x33ba6ebc82913d1 0x33b2677c999072e)))) (q (q (q (w 0x376e4c88dd9872e 0x37764f28cb7065e 0xfa42d2c5a5120d 0x377c6ec85a49bbf) (w 0x26622d2c9e51bba 0x16946eec3310652 0x3ca2d2cd6b1bae 0x3ce1988b3b02aa)) (q (w 0x3cc6ebc58f1235 0x1d5442d887b1112 0x32243fb83fd07f6 0x281420386510ff6) (w 0x34ca6efc9af1402 0x335c296879909ba 0x14142484de18fea 0x22240aa4de389fe))) (q (q (w 0x1bc589812510b6 0x1d5c2c189c11bcb 0x2cec6f18de10ff2 0x33a436586510026) (w 0x26bc6ef8dd70662 0x20a45028a011baf 0x343c4cb4ddf880e 0x21ec44480f29bcf)) (q (w 0xff41fd875510b6 0x26243fd8c890fee 0xfa46ec487b9a1e 0x37ae2c789069bd3) (w 0x379c6f4899910f6 0x34a43dcddd0ca2 0x2284441821119fa 0xd442d8a171086)))))) (q (q (q (q (q (w 0x4ac02180f504c6 0xde456087f90322 0x33a459b82dd06f6 0x27fc4cb83e9072e) (w 0x3782131cddd055e 0xfa44c480131bc6 0x37944c549ff8d96 0x37643ab89890b06)) (q (w 0x2cec4ff8ac10ff2 0x33ba4ffc65119d2 0x37744ff899907d2 0xfa46f549ff84c6) (w 0x114c2ed856499df 0x18b42a98a3b1bb3 0x238e42d8a1711c6 0x98c4ff8cef1bb5))) (q (q (w 0x377c131cddd10f6 0x278a2d2cd6b0b4a 0x94469487b999e 0x1f0a677c53313ff) (w 0x9641474ddb8cf2 0x26da0f3c1e703c6 0x33c0274ddd8b2e 0x13e2a982af00d2)) (q (w 0x34b46efc3d317c1 0x162c6b54de1917e 0x221443c80f29bcb 0x163c4308865122a) (w 0x322420386511352 0x1fec1fd83fd16e2 0x1232079c7f70eaa 0x335c233852d08a6)))) (q (q (q (w 0x26dc69e89a5126e 0x333c69283310d96 0x1d3c3aa80f30dda 0x1fec3fb8b710e8e) (w 0x1fe2079cd6b13ce 0x379e1fd852d8eae 0x24446f4c06f1625 0x238c2c781251bd7)) (q (w 0x34944db8d3d0ca2 0x379c284887b0662 0x37be2c789109bdb 0x34f44718de30026) (w 0x26dc69283310ca2 0x37b43fc83fd1bc7 0x1b2c6f3887b134a 0x160c6f189a490f7))) (q (q (w 0x21ec3a587f907fa 0x3cc4f386cb1bce 0x375c50240f39ad6 0x35ac20389e501e6) (w 0x37941318de50b4a 0x18dc01e40f39ad6 0x18346f042638c76 0x3cc49745a5917e)) (q (w 0x3cc2c68d6a81e7 0x21ae435862c81e7 0xf6a43dc6511639 0xcac47a48bf84a6) (w 0x375e140840e940b 0x378606780cb00e9 0x378e2f085e319ad 0x1f6c486872519ad))))) (q (q (q (q (w 0x1d5467483a3171e 0x362c2ee84ce99d3 0xfec1fe8d250116 0x34c467487f68117) (w 0x133e07989e50ff6 0x335c3148d8b1b39 0xcc448683fd07f6 0x2e3c1d187db09be)) (q (w 0xde437987f899d3 0x21d42d88d888de7 0xabc1d18b351a42 0x4ac6cd45b1921a) (w 0x6442d8837b1b22 0x379c48687250e36 0x2e3c3ed8dbd05b6 0x279c1d182af0662))) (q (q (w 0x3ce07984cf13ca 0x3ca0c8c06f0169 0x652079cd6b0b1a 0x8bc10844cf82e2) (w 0x34861bc85b182de 0x1fb2698c0f3125d 0x5842124d89904a 0x366e15087b69b17)) (q (w 0x1faa6cec5530b71 0xa845f04de595aa 0x20946c4866f084e 0x36264f483e91322) (w 0x26da6f6c6290fed 0x1bc6f74df18b06 0xabc19882dd1be2 0x35ac6c489e7072a)))) (q (q (q (w 0x36266b5858d1a62 0x2b626f9c7690d65 0x22c6f84df58c52 0x279c3288d2519d2) (w 0x326a045cd891ad6 0x19e451c4c9b8f8a 0x18415982dc9473 0x7241a6820099d3)) (q (w 0xc0413283029b13 0x37e60988a169bef 0x4e40554dfb8a0a 0x37fe40e8c469bfb) (w 0x192c700c7851011 0x38161a88ae89c07 0x19ec04980951435 0x381e3e1830105fe))) (q (q (w 0xc22704ca3b1bf5 0x1b2c3ce4e0b8686 0x5cc10746cb8512 0x9141c9425f84be) (w 0x3742e64e0d871a 0x38462e98a369c1f 0x2f8c01684f10fd1 0xb2709c3c90796)) (q (w 0x1d0a70ac3d707b2 0xbca3a1c029004e 0x14542e64e178106 0x386e3be8c9a9c33) (w 0x198a70ec8171009 0x1cb43874e1f829e 0x23b614488ec9c43 0x812711c74f0f35))))))) (q (q (q (q (q (q (w 0x52c3314e258546 0x1da46bf4e278a6a 0x38a61f782fe9aff 0x1fe2715c2210e21) (w 0xc3a716c3ff187a 0x14c43314e2f838a 0x38ce1d187da9c63 0x201271ac8290fd9)) (q (w 0xa5c13c4e378c66 0x18943fb4e39838e 0x102c3314e3b8eaa 0xccc47a4e3d8f3a) (w 0x39061fe8c389c7f 0xa9a69fc3e71a7d 0xeec1c54e4384e2 0x391e1e882f69c8b))) (q (q (w 0x2012724c3c10715 0x6405a4e4b8c7e 0x16042c284849c9b 0x213445783b69c9f) (w 0x394e2f787d89ca3 0xe32457c84d115d 0x395631085b90192 0x395e20080950601)) (q (w 0x3426dbc3b31b6d 0x4bc3fd4e598086 0x218272dc4010602 0x74c35c4e5d8eba) (w 0x39861d688f49cbf 0x398e3fd8ac110d5 0x34ea732c74b0ff1 0x64c6cf4d3b8756)))) (q (q (q (w 0x399e1d6840e9b3f 0x1c5a734c2210725 0x9cc3884e6b8442 0x39be28286949cdb) (w 0x20f26c9cd930029 0x38c41464e718ed6 0xeac16e84150206 0x8d42074e318042)) (q (w 0x39d61d482db1ce7 0xbfa5a3cb470379 0x14c43ce41af835e 0x159a73cc2891cef) (w 0x1f7273dc5530bba 0xf1c17b4e7d8bba 0x3a062278a2e9cff 0x103a741c4fb0a6d))) (q (q (w 0x28b40dd4e8584b2 0x5d40b682da945b 0x3a161328e849d0f 0x3a261a380a31569) (w 0x3a2e40487a31009 0x3a3609181250ff5 0x3a3e3c086471011 0x3a462e3851d0e1d)) (q (w 0x3a4e33d867d108d 0x20126c4c6d91b11 0xfcc51e4e95901a 0x3a663a387109d2f) (w 0x2ca29bc4ff0a6d 0x14fc3d84e9b829e 0x2bde0478af69d3b 0x3a7e290827b0f69))))) (q (q (q (q (w 0x20ca750c7590ff1 0x1ebe21284210f5e 0x39b60ea82771cd9 0x1012751c0a90621) (w 0x1b5456944059166 0x34cc741848e9167 0x2034401448f8026 0x3a963bd88029d07)) (q (w 0x3a9e342877f1c55 0xc3a754c0a90615 0xd146354eab868a 0x169641485a498d7) (w 0x1ae2756c80f0fd1 0xd5c0d04eaf8d0a 0x37e2758c2f305ee 0xab416d4df989fa))) (q (q (w 0x68417842db8636 0x3ad608a81649d67 0x1fa275bc2430449 0x4340734eb9904a) (w 0x3af612582a89d77 0xe3a75fc4f108bd 0x28f2760c11b021e 0x232c49f4ec3850e)) (q (w 0x247c4a6893d1282 0x5342f4865c9d8b 0xab418a82fe9d8f 0x386670c85c89d93) (w 0x288417f87471609 0x13746ac4b0587f2 0x3b3636a87449d97 0x111435886b903a6)))) (q (q (q (w 0xb041618c9b09ce 0xb1c34282c5001e 0x3a3412e8a169d9f 0x3a768c7f91582) (w 0x3b561628ed3858e 0x1f7476bc6550821 0x3b6e40b8aac9db3 0x204476ec7871005)) (q (w 0x3b7e4088acf177a 0x197429280fd1479 0x108a770ccf10cb6 0x3b964168ee38542) (w 0x3b9421281570059 0x71c3594ee5905a 0x289c1ec87ec9dcf 0x1fa41e58ad49dd3))) (q (q (w 0xf243f54eeb8fda 0x3bac3068be115aa 0x1dcc31b851e9ddb 0x34462ac8d109ddf) (w 0x3bc6279811b0059 0x3bce32280e10b91 0x2cd277ac01b094d 0x1f643ee8725074e)) (q (w 0x96e12d852c9def 0xb2296c84f11ed 0xbc447bc3c3078a 0x88c38a4ef98586) (w 0x3bf600580889df7 0x3bfe1e382c30715 0x3c0636f834d0fa5 0x255a781c2a30f65)))))) (q (q (q (q (q (w 0xb0c1608959073a 0x3c1e0f484209e0b 0xe340c181090342 0xcf417c83090716) (w 0x42c5114f09804e 0x22640dd4f099e12 0x1d5c3fe4f0b806a 0xac46ea4f0d87fe)) (q (w 0x3c3e61081d29bab 0x1732788c4431d7d 0x1afc5ab4f1381ca 0x3c5e2f38b929e2b) (w 0x1f624ffc9ff0a69 0x3941c84f198bce 0xc440f8830a9e37 0x3c7e40787ec9e3b))) (q (q (w 0x2b6a790c239081d 0x111c2424f23904e 0x3c9e0a2865c9e4b 0x3ca617a805117a9) (w 0x1ae435881f10dd9 0x3cb626185c69e57 0x13f627e85090f31 0x1fe2797c39d0fb5)) (q (w 0xd145fc4f318ec6 0x3cd603782e29e67 0x3cde3ab83ff0ff1 0x3ce625487190e1d) (w 0xc3a79dc5b70fb2 0x1e6a664c30b1992 0x3b0a79ec727050e 0xc841824ec38502)))) (q (q (q (w 0x17bc22985649e7f 0x3d0e2f887dc9e83 0x240734f458762 0x178c2f08a3a9e8f) (w 0x3d2e0818da89e93 0x7ea7a6c0ff0821 0x1d5c3ce4f4f83b2 0x3d4e39687e89ea3)) (q (w 0x2bca7aac4450909 0x303c1014f578c42 0x5ec0d04c0f840a 0x382e1608e0a82f7) (w 0x3d6626f84d90cc5 0x3d6e11c823f0829 0x1e627aec00b010d 0x1d9a7afc5290eaa))) (q (q (w 0xab4181452d8a5a 0x3d864088ada8ecf 0xc225adc3e316b5 0x88c3884f638382) (w 0x3d9e1e387f09ecb 0x74a7b4c17d0341 0x8dc0f04f6b830a 0xfbc76441e18476)) (q (w 0x3db63128ad89d93 0x3dbe037831905b9 0x39a684c6cd1a11 0x3ca41854f718016) (w 0x1ef42b34f738582 0x3dde00480869eeb 0xb0405183410619 0x3dee16483089ef3))))) (q (q (q (q (w 0x196a7a8c25b1ea1 0x3dfe3108f7d8bae 0x2ac27c0ce8d1dc1 0xfe46584f838bae) (w 0x3e1e19e83089f0b 0x1f727c4c3c10fd9 0x2c3401e4f8b8bce 0x37f602b8dfc961b)) (q (w 0x3d5275bc17d1d6d 0x9cc6a34f558a26 0x35861198d609a8f 0x3aba7c6c3451c5d) (w 0x1a3477d4f8f8ef6 0x32863448ca09df7 0x328a5aec67916b9 0xcac7304ca38d9e))) (q (q (w 0x23e622188f89cc3 0x34c200bc7f3002d 0x1b145c04d3185aa 0x3ce3f980f29f23) (w 0x185a045c1db0115 0x1e2a309c6130052 0x31b230bc7890076 0xb5400b4789859a)) (q (w 0x1e2e3f98d30802f 0x22a079c1db01e5 0x1ef421d408b85aa 0x2c1615a8b048877) (w 0x278a636c2770079 0x1e0c4014d3197ae 0x192c3c088009f27 0x3e5e08b83e09f2b)))) (q (q (q (w 0x3a6e037832b1d35 0x186a7ccc1c50611 0x173c2e3810f09de 0x13842a64f9b88c6) (w 0x13ac30d454d8a16 0x15342e785c7021e 0x125c24d84f49f3b 0x26d42ee89c4892f)) (q (w 0x15c073449b985e 0x3e86013861a9f3f 0x173c2e3810f01cd 0x3e9627284c69f47) (w 0x3e9e49f82b51279 0x16dc13485030ec9 0x1727d4c7fb0fee 0x8027d5c0a501c2))) (q (q (w 0x16447aa4fad8386 0x3ec60e28b249f5f 0xf26e0c50b1b81 0x2940074fb3839a) (w 0x3ede54a87ee9f6b 0x1eea7dcc20704a9 0x1ddc4004fbb8dc2 0x16dc0958e589003)) (q (w 0x5cc65c4e598b7a 0x3e438d8b351d0a 0x32c41bd837909be 0xad45588f2f1b7a) (w 0xad45e64cb9873a 0x3ef62948798979b 0x28ea7dfc0dd0721 0x17743ec4fc18202)))))))) (q (q (q (q (q (q (q (w 0x120c29f8eee9f87 0x3e7e09c8f9e9ddf 0x3a7e2c7871011 0x29c1884fc7859e) (w 0x2a1636d8a849f93 0x17227e5c6d90d65 0x12fc1134fcd81ae 0x1b1c34c4fcf801a)) (q (w 0x208c67b4fd18366 0x3f4e08c82f299ef 0x34b2774cee90fd1 0x3f5630286071c2a) (w 0x200a7ebcee9138e 0x9d41124fd98ed6 0x17327edc7150e1e 0x165c22f4fdd8bfe))) (q (q (w 0x9dc0e94fdf8aee 0xe2c13a88089fc3 0x3f9602880aa9fc7 0x171c7f3c10f1f3d) (w 0x145c7f4c5cf1522 0x16042c980aa9fd7 0x3fbe51387109fdb 0xbe27f8c3e31971)) (q (w 0x32e27f9c25304a2 0xfbc4cb4ff58642 0x13cc2bb4ff79406 0x2f8c3a04ff989e2) (w 0x3fee12882f68e83 0x311a7fece150fd6 0xcac6744fff9032 0x40061a58cea99d3)))) (q (q (q (w 0xb2801c19b001d 0x1c4a802c6030bfe 0x137442c50078e5a 0x402e06e802ca013) (w 0x40361c5838d0436 0x403e2aa85571435 0x2782808c23f1ca1 0xe2a809c92f0d8a)) (q (w 0xb41e49015842e 0x39ce11d8e72a02f 0x1d92790c23f1e41 0x3bb280cc7f91582) (w 0xd8c17b4eed904a 0x2034775436385e2 0x40761e48be2a037 0xefe1df83bd0059))) (q (q (w 0x3ab280fc6791999 0x87c01e50218c12 0x3fd61f18ff4843f 0x1de43bb8e4b0079) (w 0x3bda725c81b1006 0x18ac4308a171e92 0x379c6de87fb1582 0x378c4308ef69e93)) (q (w 0x37b26f1c3fd1b7a 0x3d246f190238eaa 0x36445c74de39bce 0x1fa26c8c3a3055e) (w 0xbc27a4c7ed15da 0xa246d650258336 0x40a64118ccea04f 0x1fac3f4860f1c29))))) (q (q (q (q (w 0xe5c568897ca057 0x2bb4815502d872a 0x704007502f965e 0xce41938958a063) (w 0x241c1908902a067 0x203c6235033a066 0x3c7e3048f1ea06b 0x1ba281bc3c91895)) (q (w 0x32d22d4cafb0b52 0x2ccc11c8ed101fe 0xeb47338411143e 0x171c06e8a40996b) (w 0x3de44b14a418b92 0x29ea733c1a90366 0x17742de4a7b879e 0xc360e4830ca073))) (q (q (w 0x397281dc08105e5 0x62c1124e5d8ebe 0x89a81ec7130e1e 0x9b416782a70e5a) (w 0xb40878ec1071a 0x3a281fc4f3049a 0x302c09982d10bf6 0xb4123838f0716)) (q (w 0x109c211811506be 0xd7e2798823207e 0x160281fc1a105f1 0x1e1c01e5041995e) (w 0x74418450438f0a 0x411e36d86b6a08b 0x2c32824c249054d 0x78a825c6b303a2)))) (q (q (q (w 0x2d20f1c33b0026 0x682826c33b0026 0x413e5ea8089004e 0x4146160833f1f31) (w 0xaa2829c7811011 0x415610182010492 0x35d282bc1190111 0x35d6558837b0ba2)) (q (w 0x32a21e7c3cf02c9 0x10404c50598736 0x7440ef8580a0b7 0xb0419f830ca0bb) (w 0xb0419f8bf8a0bf 0x418e2618fdaa0c3 0x41963b8881b100d 0x193405486af0b01))) (q (q (w 0x223e4478858a0cf 0x3602834c0a70b01 0xd141864d818292 0x41b624086b8a0d7) (w 0x1ae2837c01308ad 0x1ad2838c68914e2 0x53c4ef507398da 0x41de836800ea0eb)) (q (w 0x3a8c7e49043191e 0x2afe55f9068a0f3 0x1c3a821c0a92085 0x27c187507b8986) (w 0xf423e9040a0fb 0x41a43268abea0ff 0x1b6c23a8a14957f 0x420e0e28310a103)))))) (q (q (q (q (q (w 0x3a0a842c01d03f5 0xd1c18750878ef2 0x33e482050898146 0x20247e2904317e2) (w 0x20243578fc8a117 0x422e8459069059a 0x422c32587871789 0x7447e4508d9006)) (q (w 0x3282847c2cd007a 0x74418890790afe 0x1f141659076a0f3 0x192c84781d120f2) (w 0x42343ff8bc50c9a 0x41e684590778c96 0x89a681cd03125d 0xb241c98c59048a))) (q (q (w 0x2034817508d8276 0x118e23184a6a05f 0x33b2823c47b208d 0x2742c04ced866e) (w 0x5340a78d92a11f 0x42460cf82f89b27 0x424e364828916a9 0x2b2e342877b1595)) (q (w 0xbd284ac0a50b01 0x1dec40450978f8a 0x3eb60cd8faca133 0x40ee0168a7b2075) (w 0x426e2bb805f05b9 0x386670c8bb90b99 0x1faa73fc2c31cfd 0x59284ec3d70e72)))) (q (q (q (w 0x427e2118427068e 0x428615186d50405 0x1a5a851c2970851 0x2da852c1b10eb6) (w 0x429e0a2865d025e 0xfd61fa83f7142d 0x3efa1fbc1390725 0x12ec64e4fbf91ee)) (q (w 0x191401e50a9805a 0x42b626c9010a157 0x34a2857ca1b05fd 0x34a670387c307fe) (w 0xb2858c4d71b51 0x292c3f843cb8796 0x42d62f389d2a167 0xbc417b83550111))) (q (q (w 0x1fa41e0883aa16f 0x1a243e350b98fe2 0x42f6251845ea177 0x278285fc2cf0f8d) (w 0xbc2860c9e30cf2 0xd5c81250c386ae 0x278c3ac89e0a18b 0x385a864c7f9218f)) (q (w 0x42d44db50cb86a2 0xbc2866c7d9216b 0x434653d90cf867a 0x434e4dd86791371) (w 0x2b9286ac6790d2d 0x42c0734ae5855e 0x435e6b5897a81cf 0x27aa86cc01712f5))))) (q (q (q (q (w 0x20c43db50db8ff6 0x437e75089e2a1bb 0x632870d0c913d5 0x31d44f450e3843a) (w 0x439e157894aa1cb 0x42ea874c2891321 0xeb44a550eb859e 0xf72877c99121db)) (q (w 0x1eda878c0290056 0x2c47d50f389d2 0x1f6a47dc46108ca 0x110c3e350f598ea) (w 0x43e602980e6a1ef 0x23ea87dcebb0fe1 0x23ee01b85cd0946 0x2c3a87ec33d11e5))) (q (q (w 0x6cc51c50ff8582 0x440e072800ea203 0x1b6472f51058b9a 0x138c22090bc9cbf) (w 0x13a42a450bd8b8e 0xd5417951078942 0x442e03f800ea213 0x44364a5831b12c5)) (q (w 0x2552887c051001d 0x435a888c96f0636 0x1441855113867a 0xb0417a5115801e) (w 0x4466220800ea22f 0x446e41b87b70dc9 0x280a6c2c2af1b09 0xbda88ec9fd0e36)))) (q (q (q (w 0x1d3c4c0511f94f6 0x4474719512192fa 0x25564c38a0912aa 0x44762c085951bf9) (w 0x280c4fa8bd713bd 0x27f64fe8a091362 0x448e01e85151e25 0x449652b91190b8d)) (q (w 0x25ec4b18c8913d5 0x258c1938910a24f 0x171c260803ca253 0x44b652b800ea257) (w 0x27a2897c8f705ed 0x128c23251318fb2 0x44c68729130a267 0x44d633b86b92181))) (q (q (w 0x1ae289bcf9f0b9d 0xcf417951398392 0x44f602e800ea277 0x44fe0cf8a7b05f1) (w 0x26428a0ca7b05e5 0x45164bd91439562 0x451e1d1839d1281 0x43f28a4cb99001d)) (q (w 0x2c7c4bd50fd8582 0x45360c6800ea297 0x25fa868c2c121a1 0xcfc88b514f9726) (w 0x46408d82f6a2a3 0x45561578e3ea2a7 0xbdc17883410111 0x25445c9894ea2af))))))) (q (q (q (q (q (q (w 0x17f40165159971e 0x45766b58986a2b7 0x3b4e3e38c871da5 0x2228afc32514a9) (w 0x458617882f9058e 0x1c3c8b1c51d0f21 0x86c12a51658b7e 0x44be161912ea2cf)) (q (w 0x1c528b4c2cf0345 0x1b7422f516b8436 0x45a61619168a2db 0x27da8b7c6310a3d) (w 0x27b28b8c9ef0eb2 0x45c68b8874f0e96 0x258c8b9c3e31321 0x190c2e3517592f6))) (q (q (w 0x45de6d2845f09de 0x1eda8bcc2c10f8d 0x128c8bb517b8536 0x25fc1f48994a2ef) (w 0x45fe3ac8b96a2fb 0x46064c283e91335 0x369422f84ef0b8d 0x25ea8c2c4a32307)) (q (w 0xfe44bd4cb7996e 0x462686d918792c6 0x1fea8c5d0c70fed 0x2e6486b5187a30e) (w 0x449c37583110d42 0xf484191868d43 0x4ec02d86a10c82 0xa47ee8c911f3e)))) (q (q (q (w 0x369422f846113d6 0x46148bb84a30c3a 0x1dd414d90dc8d43 0x3f7665b90da9733) (w 0x1a828bbc29b0079 0x27aa350d1850c5e 0x4ec87c518d97e6 0x46461fc895ca31f)) (q (w 0x43864f58cb721c1 0x3a5e0cbc11f4d 0x35040074fa780aa 0x258c8b98300a327) (w 0x463c2e6517392f6 0x464c01651958b8e 0x1c528c9c0d701c2 0x1c428cbc68d0432))) (q (q (w 0xdfa8ccc68d043e 0xd4475a519b8746 0x3a0a8cec4270846 0xfbc4ab4e838ed6) (w 0x145c5dc519f92e2 0x468e16290baa343 0x27a28d2c4a30dd9 0x128c23051a7a16a)) (q (w 0xbcc0fb82f6a353 0x46b60cf82f0a357 0x468640491a10b8d 0x46be3c381c70d71) (w 0x46c64bf8e33129d 0x26428d9c6851da5 0x25ec4b189e51fea 0x46de8a589e8a36b))))) (q (q (q (q (w 0x46e64c08b8f12a1 0x1e428ddc4a30dc9 0x6640c651bd806e 0x47060df818ca37f) (w 0x470e389803b0449 0x47164be8c8912c9 0x1d3c4b48c891301 0x343c4bd51c5a38a)) (q (w 0x47260c487c6a38f 0x472e4bd8a2112c5 0xccc48151cd93d6 0x9cc35c51cf8636) (w 0x1c3c13a8714a3a3 0x47561a782f4a3a7 0x25ea8ebc5e713a9 0xd9c47951d9992a))) (q (q (w 0x477615a8962a3b7 0x171a8efc3e31315 0x328400751e18c5e 0x43a44974ca1807a) (w 0x15a40818564a1d3 0x477e8ef895ca3c7 0x47964cb83e312d1 0x108c213835b1815)) (q (w 0x47a60378568a3cf 0x25744c591df1971 0x108265cc975137a 0x43443151eb83de) (w 0x47b63b5880690c7 0xdfc1bd82610421 0x1e7411c8798a3df 0xde409480d28473)))) (q (q (q (w 0x17343238bb8a3e3 0x31b48a651f38b92 0x18c42e3514d8e22 0x4345d351f58982) (w 0xb0419f82f0a3ef 0x35566aa8996a3f3 0x9528fdc21f2299 0x47f610a82938526)) (q (w 0x109a748c4c11d21 0x19d28ffc7af03f2 0x464c09987a30f4a 0x1fda900c6350b92) (w 0x4e42c051c5a38a 0x25f41f48992a407 0x25e42f38974a40b 0x33544c35207930a))) (q (q (w 0x482602b800e99ab 0x1e6a905c05f0165 0x1d64902520d8e36 0x2622907c7fb22fa) (w 0x263a908c97307d2 0x45fe4ea897922fe 0x35566878d550fed 0x1c6c4c08ab1132d)) (q (w 0x484e3ee87d917a2 0x25c290ac09f0079 0x1f748a3893f1666 0x485e2338b5ca28f) (w 0x2e9a40ac8151c6d 0x2225d3c5cd1232 0xd6617b82f106b2 0x475e4dc91d713e5)))))) (q (q (q (q (q (w 0x23ca90ccc872215 0xd0c88b87c70302 0x3a445c6521b8582 0xfe48644b8da3a6) (w 0x487e4bd921d92c6 0x27ac4bd878b1295 0x1a842c391a8a443 0x342668489e28d43)) (q (w 0x1e42911d0bb11e5 0x3a912c70f23a6 0x438c01e52279df6 0x48a68e9803ca1c7) (w 0x42ea915cea70079 0x26ea916c00f0586 0xfbc4c8522f8bce 0x48ce6478b9ca463))) (q (q (w 0x46a2918d23112c5 0x1d1c3fb52358b06 0x190c88d923793d6 0x187417a91d503f2) (w 0xb0c37590030dd6 0xb0c1dd90caa007 0x48d49169002a3ab 0x117c8c18f1309d2)) (q (w 0x46a425185731b4a 0x1f1a801c6a11ece 0xfbc864522d8586 0x3a91ac9631322) (w 0xbd43e38f130302 0x128c2b987d11b4a 0x46a435082c32006 0x23dc60e912ea007)))) (q (q (q (w 0x400c2778575200a 0x15d635082c32352 0x259260ec2230725 0x25a2801c99307de) (w 0xab44b14ff79fee 0x48ee10b818ca473 0xb3c3448fb321c5 0x146428e86b89f67)) (q (w 0x38640729232a47b 0x215c4f4523f8d42 0x10043af894b13a6 0x1f1a920c7f712c6) (w 0x4916007924385a2 0x491e91f86a10d0a 0x492601e80e30725 0x3a9c92382cf0446))) (q (q (w 0x48fe350923f18ba 0x171c2e484e32015 0x491e6959104a017 0x27a2925c6a1224a) (w 0x46ea926d0e50fb6 0x206c8bd51bba47e 0x61c3e3517b8ef2 0x45ec1f0829504f2)) (q (w 0x294c3bc821d0716 0x294e8f980dd059e 0x191c52990870079 0x15d437584a12342) (w 0x47cc071924b247e 0x9e2250d1bb0d42 0x1de410e81bf0532 0x1b846d28a25007a))))) (q (q (q (q (w 0x47cc07191bb0942 0x1fda0dfd24b0d42 0x28964f584a1a2e2 0x294e1c5821d06dd) (w 0x27ac843c61d2315 0x6fc8c2923f2343 0x93c518914c837f 0x86c0718a5714c6)) (q (w 0x28c4523838a9463 0x172452084c10436 0x28c60df86a10b8e 0x30728a6c13d00b9) (w 0xe1c38a4c1d859e 0x291c1c651858b9a 0x3c8a69122a377 0x86c110802d022e))) (q (q (w 0x171460e8a450726 0x29141c65123a30a 0xb3c60a4a458b8a 0x1f142e28ba8982b) (w 0x30728a6d1051753 0x29148f9cefb0b8a 0x44140df86a11462 0x1a840df8a3123e6)) (q (w 0x46142719122a47f 0x28c48f9923f229a 0x44120dfc1bf0d42 0x44b43508c15148a) (w 0x4912518c6a1182a 0x441435091f31752 0x47ea522c6a123e6 0x93c260800f0d1a)))) (q (q (q (w 0x17245208a6301c6 0x28c45228a570b8e 0xb3c5294a318d42 0x29166958919220a) (w 0x449480582cf2029 0x291651886a1148a 0x6fc36e858708c1 0x491c85d861d144a)) (q (w 0x28c469585cd070a 0x2f2a529c6a1148a 0xd748424a639026 0xac1f085a1052e) (w 0x24ba1f0c45f0dd2 0xf822d0c9631702 0x61c53191a90946 0x191c01e87c70302))) (q (q (w 0x15d492390bb14a6 0xe1406e8919037e 0x29145188d2b0b9a 0x42ec51243e18d42) (w 0x1fa4405881f001e 0x3c4c2e6838507c2 0x6fc350861d1a56 0x49321f0ca451462)) (q (w 0x402c27183c922da 0x29141ca83e10b8e 0x6fe0df86a11462 0xf8648c8e912451) (w 0x84c13a90f30059 0x265457989668aeb 0x143c28e87b68d43 0x291685a87dc9463)))))))))) (q (q (q (q (q (q (w 0x110422183e12341 0x3dac91e4a53837e 0x28c4120838b0592 0x15d412a4ba9807a) (w 0xa562218ba9052a 0x3401e81d32479 0x402e13786b89d23 0x43ce3ba90858f6e)) (q (w 0xb42748bad1d22 0x68c221843f052a 0xe143e341a3801a 0x110c36a81a3052b) (w 0x110448c85cd01ba 0x89a0d1ca53037e 0x15d25d4c00d1752 0x110c1c58ba904da))) (q (q (w 0xf41528a308aeb 0xeec27490f31463 0xb0c2ba88f70786 0x10fc52986d50346) (w 0xf842e680dd1232 0x68e0df84410886 0x13a6016821306dd 0x187486d924113c5)) (q (w 0x110c5d689eb0c5e 0x264457989628aeb 0xac8e8822694a7 0x15d4161838b09d2) (w 0x374221843f001a 0x43da274d1a10f46 0x13a422085cd070a 0xf8448c85cd0346)))) (q (q (q (w 0x68e0df84410886 0x3fda149c2130525 0x13a63fd86a116e2 0x108a2bac83323cd) (w 0xf414981f70cd2 0x19a614e85750c62 0xe2a5d4c3950fb5 0x19a4109829322d2)) (q (w 0xa5c31785748527 0xa4c01684590dda 0xa5406e8641007a 0x23dc1c542938886) (w 0x27ac5d684e888b3 0x13a627489ea8aeb 0x18740d182930ae9 0x110c1f085cd1232))) (q (q (w 0x68e32181bf0882 0x2452149c3c90fe1 0x26ec4ca89d71d36 0x11745244669929e) (w 0xa543f84a498fe2 0x11042e681a30886 0x9d435c41a3837e 0x3a46113829584e6)) (q (w 0x449a7fbd20f0fed 0xa8c879c421068a 0x45dc21350f78dd6 0x448e4188631220b) (w 0x444e4f591132311 0x43de3d790f70daa 0x1ebc87b86e12225 0x27aa3d7c61d2246))))) (q (q (q (q (w 0x462287bc61d1fee 0x18c401e877513b6 0x441c84251138c3a 0x20dc518803b0eea) (w 0x43dc36a89eb2226 0x4243d78027087e 0x17340058ebb1922 0x110448c844307c2)) (q (w 0x27aa3d7c1bf0346 0xa5c8794a319fba 0x3f7630e8631007a 0x46947ee883323fd) (w 0x2c64881091d76 0x324430e8a309923 0x17340d189190f5e 0x1ebe32181bf0882))) (q (q (w 0x43ea518c32512b9 0x68c3d785cd1232 0x171c0df84410016 0x1a820d1c1bf0882) (w 0xf2350c7f70eb2 0x48d2323c64714c6 0x27ac2ca8c0b084a 0x1f1c1c287d10f96)) (q (w 0x24641f08647175a 0x6fc22184410b9a 0x191e31781a30da2 0x31523d7d21f13d5) (w 0x68a62ac4650052 0x1b740058c550b0e 0x6fc22086470346 0x315614d84268c8f)))) (q (q (q (w 0x32461c5826d0845 0x45a412a82712015 0x84c37487c7070a 0x3f7436c8a249fbb) (w 0x10fc22d845d005a 0x18742ba4a258886 0x68c512836e8aeb 0x191c30e844307c2)) (q (w 0x11042e680dd1232 0x1d2c4f2436f837e 0x3f7691789d6944b 0x402e4b085e712b9) (w 0x421687290cd13d1 0x191c22183e106de 0x190c31781bf0882 0x191e31a803c86df))) (q (q (w 0x42aa879c51d0f1d 0x161c47d50f78c82 0x6fc22081a321ee 0xe1475d41a386de) (w 0x1fc42e689190f8e 0xdbc0d185c686df 0x6fc00584410886 0xb3c10b83928347)) (q (w 0x44cc2b781a2837f 0x29820d1c1a309de 0x232c4c448fb8792 0x25cc49389a712b6) (w 0x2c564118b1494c3 0x274a87dc3bf071d 0x342649789a51a12 0x1192883c531135d)))))) (q (q (q (q (w 0x1b5c23251138dba 0xa841df82548daf 0x38341689118a247 0x116288cc5cf037e) (w 0x116689782c30486 0x449649481b312b9 0x267a893c66d188d 0x3352896c9b50a62)) (q (w 0x38548ab5133992e 0x455e599894aa29b 0x173a8b4c58f1745 0x9528b6c03d01c6) (w 0xac7d0517794f6 0x461625e803c9f43 0x21828c4d0890b55 0x8ac7c051a18ec6))) (q (q (w 0x174480287dd0cba 0x3e063fd87f704d2 0x1c3a8d2c3b30fb9 0x16028d4c4c10eda) (w 0x17e48ad51d19eaa 0x38ae3b78e2aa2b7 0x40ea8f9c7471a81 0x129433a503b86a2)) (q (w 0xef4610923a894b 0x483e8ad84a4a3f7 0x456c08d84e50c35 0x38341c685cf200a) (w 0xb2914c0e514ae 0x17242e380dd096e 0x48ee239844aa45f 0x112c387851b2449)))) (q (q (w 0xb4478d523f8986 0x267c2f389a29e37 0x4916225800ea483 0x1722920d241135d) (w 0x91c1c55247a00a 0x45c43fc524b877a 0x29ae5358390a49f 0x3f1e1c88f1b1f8d)) (w 0x2da928c3bf15a1 0x125824a 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,224854557343762),(11,1008898684031033397),(15,4612194985665400275021),(18,224855228514332),(26,222656339492894),(39,3357690259822614855699),(50,131407411994782),(51,14499523684190199717909),(69,76775939702581303783628841),(111,873801142920011931),(115,837756402512601234),(121,8855247873136459685929),(131,151101157320973961365399060209357266788380),(146,3505133592628055687176),(147,1270064574820999191),(150,283757564930498568),(155,1008928922883293336),(168,15772041379),(189,94569275646117),(200,3136198723248492560392),(209,129758010237125),(215,2287648496959042740265),(223,102815948365978),(239,127006949097630),(240,3837197517698202148902),(241,36573843294895179458445337),(243,6166129849513340479509106300059656),(271,1058459173606678686),(284,508967238012370989),(301,69826572066863),(303,1342104577746755623),(305,15101321390),(329,1139540462862295213),(330,1040455772025512107),(351,118779101842672837326028818),(365,544968543952085028),(390,8523224525002509721750),(398,819738699427684393),(428,616558219569349973360910762130),(431,626472924255425522336548741288),(433,5030565002197725974164590453653668),(439,76473265971762562971811986),(446,698225385275562317755575418908),(452,71335294326897291684176051),(464,1139539913106489500),(479,112163139592379),(485,1139522868595876012),(487,67706967192911531851628696),(496,8707921672962920112330),(506,1765453939111059511),(507,842270998262964375),(514,38084041293694983679098910),(541,3652869704494889885749),(552,1866192156918382974767007470419986),(555,97926828689898649003040776),(556,918837140468899988),(561,70125519893996081396629640),(567,2804229396314603143186),(568,98966449619093),(583,6815166956831374614784073030508569),(586,128106796474565),(587,71334740848004541286244489),(588,122059818082454),(589,1008926177526521949),(592,1080992568865448030),(594,77379849651506592546889888),(615,1315105519970877477),(628,9372026982010767982686),(630,1067476271016558792),(638,508966138500866127),(639,8523489359),(643,38387859384773308255117337),(662,38085258972482823352860702),(667,12396784036264589008972),(678,131956429430987),(686,14757800629119163580434),(698,76775645036650905764102331),(718,9445872513348911407290),(720,6715371508047794724962),(722,139103993340097),(724,77380440014875341092094105),(728,1342130966160039973),(777,1135030266232520916),(779,1144046262788374758),(803,1013432526403387566),(815,725132872629583952),(820,579423646053740665234126618646),(833,14905446649199556313122),(848,8633941017688607088734),(869,4464621033074113126441),(875,9187528014428355788997),(889,38387416644891793995292722),(902,8670992153819391287450),(925,138554573168874),(926,1071985919098437741),(928,72544293987532511945261228),(929,138554371817629),(946,33854018603831621241389086),(947,252231819259592726),(964,12349530259),(965,1080956278068961333),(983,1144042963649118390),(1024,1153061708514443471),(1034,140204444491995),(1055,3800475159739217780754),(1056,213859441066002),(1057,216058464321554),(1058,22971951976621062603735068),(1059,218257487577106),(1060,220456510832658),(1061,222655534088210),(1062,220457182003228),(1063,224855362748446),(1065,3252489),(1066,27203708975719462916685852),(1067,314474553006008669839607316510),(1068,217708402933788),(1069,220457316237342),(1070,222656205258780),(1071,986394981894955163),(1072,213860246470686),(1073,1153027619828244635),(1074,217708537167902),(1075,3186967),(1076,3186983),(1077,3542202753600092225566),(1079,3219733),(1080,3252501),(1082,3186987),(1084,3252503),(1085,2040033),(1086,3186971),(1087,3219739),(1094,3219749),(1095,161083554103324),(1097,3219755),(1099,3252519),(1101,3219787),(1102,3219821),(1108,3318087),(1110,3219773),(1111,174277693636636),(1113,8892402627248079167657),(1115,131954281685163),(1116,1139541013624791229),(1117,3252549),(1119,8744621485983115149468),(1121,3252551),(1122,8892375605648234561704),(1124,3187019),(1125,463906499706937385),(1130,13020618931),(1131,3578961117264002490393),(1137,1947346556250576270625600128139292),(1138,1071985919098699949),(1140,8670987648569087393987),(1142,4169256927623446454313),(1145,6789217068525479542932),(1146,3136216739298148761625),(1147,112162871140533),(1148,76171182144862936817508547),(1149,1139513521807401114),(1150,74962256325246109491724454),(1158,418867204697006109),(1164,120960977551519),(1168,141304224686144),(1179,1071984267951423590),(1194,76776087785534668120948862),(1205,101167352111267),(1217,15772082339),(1238,1744968),(1255,53332622811168),(1261,8781690634857772146863),(1276,129205636882578),(1278,628949711139100025439022284926),(1279,33852911673072115048087580),(1282,3136239259495308869657),(1285,112161730027669),(1286,136355549855849),(1287,864791196093849657),(1288,8855473099851233566804),(1289,6789217068525546659988),(1290,8560329690579088072873),(1291,215509513912350),(1292,2877989338365145890834),(1293,31132717844420014532444178),(1294,8338914723447854104771),(1295,68726725025845),(1296,69826370822199),(1297,106115422920858),(1298,131949919068267),(1299,139104127639708),(1300,69521499237614443184046118),(1301,38387527208270343327563806),(1302,188183208167241234436258545692),(1303,2804202360970796040210),(1304,7822239208911122407465),(1305,15772442770),(1306,1062978719374139562),(1307,414377900465627161),(1308,508965588745117734),(1309,216059135492124),(1310,2878034374362090684444),(1311,140203773485214),(1312,8670969634721742938284),(1313,8781708649255543390378),(1314,123159530414140),(1315,13020651699),(1316,626468994619286449688080244892),(1317,139101912670395),(1318,1139541013624758459),(1319,139103053766828),(1320,15772475570),(1321,105565331120222),(1322,3800308533151081578537),(1323,999920078253678739),(1324,17114710175),(1325,81919790981202),(1326,1148557009375576286),(1327,1148557009375445199),(1328,69520614190264056617959496),(1329,140204444623023),(1330,140754468577483),(1331,1067474072664383642),(1332,130305752391836),(1333,71031550085839609549504658),(1334,1148554810352320734),(1335,1085496718316355754),(1336,132507192058014),(1337,1121523314097201315),(1338,1071985917487964323),(1339,1148549312122773662),(1340,2711877),(1341,112163139592373),(1342,562982392772861988),(1343,1153060608667033781),(1344,1148557009039663285),(1345,1121496924677259414),(1346,1040455772226789542),(1347,1121528813937238200),(1348,1121528813937238197),(1349,1148557009039884481),(1350,4058752127208774033481),(1351,68725987041340),(1352,140202431004822),(1353,9298226489421435977884),(1354,139101912703165),(1355,140204713124081),(1356,1013431976647631002),(1357,2398355985198288879658),(1358,77380144655277889508679840),(1359,120409812099222),(1360,106115154485398),(1361,69825498669118),(1362,1153058409375342773),(1363,139104395894977),(1364,140754603090151),(1365,1153058409375342761),(1366,1153058409308233897),(1367,129207314800794),(1368,68725651284027),(1369,136901480063126),(1370,102816686727318),(1371,139100771754138),(1372,9445818439364708212896),(1373,1139516821147672730),(1374,1058466322579734674),(1375,1148526768912973971),(1376,8523472958),(1377,572015983460925478),(1378,69826572509246),(1379,1153060609002537121),(1380,69825498570784),(1381,1148547113166889161),(1382,1153061707843354831),(1383,140754603008207),(1384,103366643867802),(1385,8781695141208057634985),(1386,139104396091548),(1387,77380587593332631719747760),(1388,69825901346895),(1389,1153060607593291957),(1390,986391134678106259),(1391,252231819259576340),(1392,8781713157803040268458),(1393,508960090515644448),(1394,562984042241630234),(1395,8892199941622327484576),(1396,869297544769216676),(1397,7121289990348647768224),(1398,1139543212782231733),(1399,9445818439364506886304),(1400,23576414949485369715179550),(1401,69825297129527),(1402,1148554810352296158),(1403,828762948695810071),(1404,1071985919501590726),(1405,1153058409375244441),(1406,1071984270166999079),(1407,1071984270165958695),(1408,69826370871351),(1409,8523224525002509672598),(1410,69823804902848700724215863),(1411,1085495069049110735),(1412,6789226075724801400982),(1413,70124818809618394554597512),(1414,71939646596776409353797790),(1415,9334921797192333541524),(1416,2693476858882863341588),(1417,2693463348083981230100),(1418,1139547610761879745),(1419,1153060607593291933),(1420,139104395944129),(1421,131954818482281),(1422,2039904),(1423,98964435861563),(1424,113261980008599),(1425,1067481769648562348),(1426,869295345343209638),(1427,1085495069048692899),(1428,70126220762173494508462216),(1429,70126220802705891154796680),(1430,819753549076562071),(1431,1153060609002741948),(1432,32342123319906909152313362),(1433,68725651284021),(1434,213310356422684),(1435,544971292999589924),(1436,436900846270685209),(1437,265743167897444377),(1438,572015983460884535),(1439,817073675336435017756311044138),(1440,279253966913970198),(1441,292764765124861984),(1442,3578961117264539418649),(1443,30830043577578349324943378),(1444,292763114783580182),(1445,1139547611097522360),(1446,3136320333084090449948),(1447,2576106208444534757723646439161880),(1448,77378373745326066475860128),(1449,572015983528304678),(1450,4169450606599229481008),(1451,4169459615997977436233),(1452,1121499673590669476),(1453,292766415130648598),(1454,572015983528304710),(1455,1053968769662468258),(1456,1148557009375559900),(1457,70730351788226115544473747),(1458,1153060607929049276),(1459,1044962120432017571),(1460,8781690634857772146851),(1461,1153058409375244457),(1462,9187302805307043135638),(1463,140754602025055),(1464,69826572542046),(1465,1076469719328677986),(1466,8892393620597372223599),(1467,4169459615997977174057),(1468,436900847075991577),(1469,12684599388),(1470,128658297348243),(1471,508960090515800137),(1472,4058752127208773836841),(1473,3136198723250170396697),(1474,128658296758419),(1475,103366643867818),(1476,508965588745117766),(1477,103366643851418),(1478,5152326321881675633144492078096586),(1479,68725651234869),(1480,70730351788226115544768659),(1481,68727060914268),(1482,140204712902849),(1483,69826370871355),(1484,72846488535439421625344175),(1485,8781695141208057520291),(1486,15168192699),(1487,103366643605651),(1488,7121289985950198530201),(1489,8523395668385687912600),(1490,77378373745326066140258464),(1491,8117553791813754970268),(1492,12684599404),(1493,14899789847),(1494,15168135351),(1495,594261999349702990724350877720),(1496,1148557009912447198),(1497,270248416993779748),(1498,2039892),(1499,1139543212782231701),(1500,128656686538949),(1501,990912328102289565),(1502,140754602803374),(1503,77380144857966263704068272),(1504,102266796671027),(1505,112162871017627),(1506,140202699505838),(1507,77380661380308926557708457),(1508,1153058409979224233),(1509,140754603090095),(1510,441402796966109239),(1511,292766415130648614),(1512,8633941019887496151101),(1513,869295345343127705),(1514,64079857656643871470452882),(1515,4612194984016065863753),(1516,923343489412317364),(1517,9482495752530923241638),(1518,4685909894469723365401),(1519,4685909893919564898329),(1520,139103322218668),(1521,139103053717676),(1522,554657590089229868143734865940),(1523,68725987065885),(1524,9445872488058130366619),(1525,1153060607727730907),(1526,4169459615448221458505),(1527,131957302050973),(1528,127005875265686),(1529,864793395251372126),(1530,864791192536989755),(1531,571990141984759834),(1532,1040432681274720425),(1533,167680758104094),(1534,72846562326919315621159088),(1535,8670987641972017627331),(1536,1008910231185637528),(1537,77379517465977184025034904),(1538,70125077064037075755761816),(1539,616564265563520617660997206168),(1540,68010268694086051935019158),(1541,123156108107928),(1542,17114710235),(1543,70124486750212318741995656),(1544,8634031058344133632084),(1545,67706967188409582498308248),(1546,129205234262179),(1547,69826371133531),(1548,69826169856094),(1549,495453140528062499),(1550,129205166956698),(1551,68726725288027),(1552,103366643736739),(1553,12080996517),(1554,1153060608667033787),(1555,1058449279075893423),(1556,13288783967),(1557,4685909879624168808473),(1558,8191246112243277250598),(1559,981901275388715101),(1560,68727060914236),(1561,873801694353571999),(1562,3431364644477501587485),(1563,4611938249146934468633),(1564,69825498431519),(1565,69825498374175),(1566,499930348655099951),(1567,77379554418017075207798958),(1568,68725651185693),(1569,68725986730013),(1570,88517196349520),(1571,17181958369),(1572,1067481766225600674),(1573,1058449279075893421),(1574,2213861519564692922413),(1575,132507057873052),(1576,1058458075168858268),(1577,132507192090782),(1578,9445818439364976697504),(1579,77380144799411771899748512),(1580,1004406083547447455),(1581,8744815157811736830106),(1582,1062978720179642575),(1583,9445818463007429746864),(1584,77378373745326615895974041),(1585,1153060609002922172),(1586,77380587593311189900656816),(1587,76170591772478738653487284),(1588,3578961118364252413977),(1589,1040437629345521833),(1590,131405465313438),(1591,1139547610761666747),(1592,119855156830301),(1593,123159933067357),(1594,131957099831405),(1595,819747501359243321),(1596,6936804533563573993620),(1597,103366442524835),(1598,136347026006057),(1599,1071984270166769859),(1600,15772180658),(1601,9482711950605160300746),(1602,15168086179),(1603,15772065955),(1604,69825297080375),(1605,127008828309650),(1606,127008828047506),(1607,15504007314),(1608,77378373745328265700458671),(1609,4169450608248899780682),(1610,8855491097757471195195),(1611,864791192536604731),(1612,1017936125225369795),(1613,71939757146614470708412578),(1614,8892402629447102578844),(1615,72846562340430663319314588),(1616,71939609590682877617750162),(1617,4464440855001540362265),(1618,819747501359702073),(1619,7859182271295569412253),(1620,34155733437280435375947804),(1621,279803768318201326599965736985),(1622,8781708649255543390371),(1623,17114587310),(1624,279255616248537126),(1625,100064081723451),(1626,4686035980413936533557),(1627,105565599555647),(1628,594275299009809601196945211448),(1629,864790095776915513),(1630,279803768797816672516346986524),(1631,32039412254177979615526942),(1632,15168102547),(1633,508960090515800141),(1634,22971951954095916701679640),(1635,9445872500703588040899),(1636,8486331036854822174870),(1637,153387106943006),(1638,53881573171253),(1639,1153060608600088769),(1640,1153058409979633848),(1641,124806919282838),(1642,9371810782839703584831),(1643,38386272807148185243189276),(1644,4685981958660092715049),(1645,1008921229187940551),(1646,571989592027619350),(1647,126452360945775),(1648,8265136760400524181693),(1649,8855491107651666583633),(1650,4685954937063872061481),(1651,4169401045560368373785),(1652,292766964684890131),(1653,101167352135833),(1654,4464621008333893500969),(1655,29017208394613598349262876),(1656,563003286044123209),(1657,436900847008981065),(1658,117269383594357727250710556),(1659,1139547610694770881),(1660,127006948999314),(1661,53882177216562),(1662,58829979541554),(1663,29319144643054283937488918),(1664,14499483147946537852953),(1665,109962438058089),(1666,119855291048031),(1667,1745016),(1668,70730425489613121574019180),(1669,9482765994899462119626),(1670,1153060608600088764),(1671,69825297129531),(1672,218259165700130),(1673,2039832),(1674,436900846606327881),(1675,213860716535842),(1676,436899197338689561),(1677,131956831412335),(1678,572019281995718711),(1679,1744920),(1680,737844302235972945069583220773),(1681,8855473106448706035808),(1682,544967994061987881),(1683,1769967986112372780),(1684,21103583724320458166969515725975396370),(1685,128657827389637),(1686,1153060608599883932),(1687,131957099847774),(1688,8633639238578811445321),(1689,3837283095438514528281),(1690,495454789460140074),(1691,31434764786843090300485657),(1692,1787953244006555682),(1693,3136239257296285614109),(1694,382838407678042141),(1695,3578961116714783645727),(1696,1071986469458256035),(1697,4612194985665399988265),(1698,2039880),(1699,102266125508775),(1700,1153060607526183069),(1701,105561639993403),(1702,109958746873937),(1703,131957099847791),(1704,105557210390581),(1705,18445006045720644968230586154538483736),(1706,8855473088856519852091),(1707,69825498677327),(1708,4132561623149539852316),(1709,3136216737648679919641),(1710,50583239565331),(1711,2251540603391880423469506143387666),(1712,1342132618984276011),(1713,1252017190694215701),(1714,1967604204936899590316472741904412),(1715,216059739791394),(1716,5192923327529520733493762340642866),(1717,1144037462735388731),(1718,45084607799346),(1719,436900845263757333),(1720,8855491120847215517792),(1721,50583642480708),(1722,549711570743311529494580781106),(1723,4169459613798484254789),(1724,8634085102639039438944),(1725,240186060172929849473479458841),(1726,1769965236796293154),(1727,1085496718316552393),(1728,3136239257294674796552),(1729,8855473082259450224692),(1730,292768064599400474),(1731,563003285439995957),(1732,9187518980837935972488),(1733,9445746381770938843289),(1734,53332488618015),(1735,1008875041712463925),(1736,4686035994707587719221),(1737,29319255323512129057988617),(1738,90069069184355891866329122),(1739,38386973733881741037731865),(1740,1801489334609272867),(1741,77380144857966262831554733),(1742,423388948615307290),(1743,22972025781609006702493714),(1744,1541626556098776884667132072394770),(1745,8117526766917053014168),(1746,13624737989),(1747,495453140527947811),(1748,29017651170518961221894172),(1749,3578961118364051046425),(1750,3578961118363514118169),(1751,2804103279580172009500),(1752,106664910143639),(1753,23576414872910430543773720),(1754,954831846989324341),(1755,68727060471853),(1756,589848),(1757,981853444753547317),(1758,68727060521005),(1759,37782510824075525962006553),(1760,123159329726664),(1761,38388006895683750760767516),(1762,986394981894971547),(1763,1765480878152605755),(1764,562984042241605677),(1765,68725651234845),(1766,68725986779165),(1767,68727060832333),(1768,1747465382480584763),(1769,111613786210450),(1770,252230718942634004),(1771,4169256928723025199151),(1772,409874300838453321),(1773,58830784970802),(1774,15101141076),(1775,1139534415615500477),(1776,83419239239165634297397269),(1777,572025879736836155),(1778,1153060609002537116),(1779,69826572148783),(1780,3136275284443231682585),(1781,5608193044511761702944),(1782,69826371084367),(1783,1843224),(1784,1843284),(1785,8892389116999288766630),(1786,69825901322319),(1787,252231819058339862),(1788,1765463286167887918),(1789,1765463285496799278),(1790,100065961246871),(1791,17114603713),(1792,140203236507855),(1793,17114652879),(1794,869297544567750809),(1795,255040433950061765992905064473),(1796,28714792440736857998065692),(1797,136901480063142),(1798,102816283992218),(1799,990912328102273181),(1800,3579078224600491270169),(1801,9445872493556225515707),(1802,139101912670389),(1803,7859159753297432559769),(1804,1053963273782206618),(1805,581901641568073349944506171554),(1806,140204444467393),(1807,436899746759057433),(1808,9335137999664885547210),(1809,4685981960860727042096),(1810,72846340790327503502999688),(1811,6815166954715606865514731088879641),(1812,4685765759488022167590),(1813,8892393622247847714991),(1814,571987942693027887),(1815,828762948495548566),(1816,413799476546086913875018576363416753274909),(1817,68726724976693),(1818,1139534415548391612),(1819,140754602959067),(1820,8781690616714286678185),(1821,69826572460111),(1822,279807698175895011507852288063),(1823,4464494904794943995929),(1824,69825498406943),(1825,1080995314088116392),(1826,869297544567865514),(1827,9334921795542864658580),(1828,1139516821147631786),(1829,140203907621057),(1830,79791760677935710749245460),(1831,8486502190135484366998),(1832,22971952030670855738851356),(1833,68726725189709),(1834,465521978620982868001753358418),(1835,4685725226541284319257),(1836,698225990808482368784529850389),(1837,571987942693027871),(1838,1751970081485447198),(1839,5050909321196418182810300444950690),(1840,4612068860133399478297),(1841,4685905389768638054430),(1842,69826572542014),(1843,815235652106133543),(1844,1058448728716075162),(1845,8781708649256550097071),(1846,71335294362929935181734050),(1847,4058752127208774164559),(1848,636378258511961931172651204800),(1849,292768064398008357),(1850,2398355983549021437997),(1851,4169459613798484222000),(1852,34156213156237182746763305),(1853,68725584338964),(1854,68725584339004),(1855,1139513522209980564),(1856,210472778962622732014591377426),(1857,140204713058539),(1858,292766964886396967),(1859,270246767524896803),(1860,106115422937241),(1861,140203907686622),(1862,8523096095),(1863,140203504918735),(1864,70730683861140239514165410),(1865,218259971137554),(1866,140204713058526),(1867,314460346836166942910618894364),(1868,1062978719843696751),(1869,3579051192005664382998),(1870,77380144857966264442429647),(1871,8892402629997260054577),(1872,69826169856062),(1873,100617260679327),(1874,140754603040999),(1875,1062978720179380399),(1876,101167352135839),(1877,869295344739205270),(1878,1148557009039925468),(1879,1071985919434211494),(1880,75262569062031781549850772),(1881,56826302738956096959217826),(1882,1008927823371681944),(1883,102266259726501),(1884,1139543212715417820),(1885,851282594758877330),(1886,1080969476370210990),(1887,130305551278274),(1888,121508585619613),(1889,34155032438498081972142108),(1890,69520319015335080343437364),(1891,436900846606229533),(1892,571992890495377446),(1893,4132561623149070090268),(1894,76171071441878296795906217),(1895,5111756551216446610158013136617644),(1896,1765480877078749217),(1897,129207784456373),(1898,13020602547),(1899,29319956425899265936031800),(1900,37782510959185164251922488),(1901,1148554809680863401),(1902,140754603008175),(1903,140204712976577),(1904,2535541389237231457416395994005534),(1905,9445818439364976771245),(1906,75264524520494633602973855),(1907,8781695141208057569449),(1908,1153060608600146101),(1909,1153060609002799291),(1910,139104395993275),(1911,1085494518890488010),(1912,130306960498860),(1913,120960977199251),(1914,70125372288515545213763736),(1915,14315236413280614834220),(1916,918837140670292132),(1917,1062978718233223331),(1918,954870333856481429),(1919,139100771754154),(1920,1153058409979240617),(1921,77380144857966264442167465),(1922,7084364974251701674038),(1923,58337607600932823848231072),(1924,58337607614451320251367581),(1925,23576045938032805247467550),(1926,572019281391706159),(1927,6936818044912346136743),(1928,130307363242181),(1929,990912328102273171),(1930,4169459615997910327369),(1931,563012083009724501),(1932,68726725288021),(1933,986391685037899923),(1934,1049439330438029462),(1935,1148557008301629628),(1936,490928097672495149),(1937,1139543211641413813),(1938,1035952722691031239),(1939,436900847075713049),(1940,64079857656643871470452887),(1941,614090803816416128958354473145),(1942,1058467972988494019),(1943,68726725025851),(1944,69825901084719),(1945,1040437629077045417),(1946,3136216739298148646937),(1947,69826572116015),(1948,1071985919097937995),(1949,589330491430234693269357027410),(1950,4612194985665400152109),(1951,4464404833902042333206),(1952,562996688169050185),(1953,68725181480989),(1954,68725181521949),(1955,837759151493054619),(1956,1153060609002799285),(1957,29017651170518961221894165),(1958,3431387165774643134493),(1959,4665409825786960047547858786992264),(1960,572019282062999599),(1961,1153060609002922204),(1962,126457461932231),(1963,572010485097439287),(1964,59929893904416),(1965,490928097269751840),(1966,878300893853974677),(1967,4685981960860726992975),(1968,1148557007965921461),(1969,828762948696875171),(1970,8781713157805590405283),(1971,1139540462862295221),(1972,94569476980901),(1973,819753550150434983),(1974,69825901371471),(1975,3136216738748392947737),(1976,878304192523108507),(1977,7822248250201748045976),(1978,54432000286740),(1979,810737553594581141),(1980,100617462005913),(1981,102816686727334),(1982,563003286044237904),(1983,572025878663094352),(1984,547235693911646983731660177481),(1985,563003285842698299),(1986,571989592027619366),(1987,869295345544609958),(1988,1153060607593291963),(1989,68725986992188),(1990,869295345141883030),(1991,1148547113099509926),(1992,4464607518428148195369),(1993,140754603040943),(1994,140754603040975),(1995,9298023808193998979221),(1996,828762948696924329),(1997,9298167941526634266821),(1998,76171182081805395611517137),(1999,102265051635863),(2000,1135030266232471725),(2001,8191340768108593004690),(2002,1053963822665654466),(2003,106664641708181),(2004,2576143350272859847990536810676254),(2005,986386185600532627),(2006,70126220762172394527023240),(2007,136904634360007),(2008,869295345343258793),(2009,8523323606392395554974),(2010,106663500832919),(2011,9445872506202152861889),(2012,8707709976289488437291),(2013,77380144848943669944123561),(2014,4169459615997977436239),(2015,66196215737755668879589533),(2016,1769956439092461589),(2017,68726725238869),(2018,140203236507823),(2019,8080547705979137245338),(2020,100617260679315),(2021,9187550532427431878822),(2022,999920078253449373),(2023,7637866384454172639403),(2024,3800470672084522426409),(2025,8154307658476785385629),(2026,9445872505652464279733),(2027,1153060608599826522),(2028,140754603090155),(2029,71335294344902343740719266),(2030,8634085149369223168093),(2031,8302025742198999892116),(2032,1076460377775333538),(2033,9408839380075791401135),(2034,819742003801809045),(2035,121508518387863),(2036,9408839397119228428474),(2037,77077839544019370745839802),(2038,8191259701116008644754),(2039,9335124487216131555484),(2040,4612194960923368554551),(2041,1067454278904684692),(2042,4612231016109069262903),(2043,8634112159975964926046),(2044,130306423758996),(2045,8744603467186022228116),(2046,77380587426671405947003028),(2047,17114734817),(2048,100617260703897),(2049,8486367065098930667583),(2050,121510733455532),(2051,9335137999664885350570),(2052,1783485380453302300),(2053,8265096208206829166646),(2054,8670956115124687429810),(2055,31132976175410885589000222),(2056,32946032777861764011687964),(2057,126455112474729),(2058,846779546229645475),(2059,9334971338437300609180),(2060,38387527320874626991898654),(2061,1148557009375428795),(2062,1139532216055341243),(2063,481941790480883765),(2064,1148557009039925461),(2065,69826572410959),(2066,6936804533563976655011),(2067,4169401045560502591513),(2068,1139547610694721729),(2069,1153060608667197621),(2070,69519986829782577312145461),(2071,1148557009375371445),(2072,873798944366583954),(2073,864791194214801465),(2074,17114833121),(2075,1139539910891815085),(2076,4612095892728226332698),(2077,7527140876319328665753),(2078,71939794188730202393526444),(2079,56826302738952798155849876),(2080,140201021522070),(2081,1148549312122642583),(2082,1040432681274720431),(2083,1071983718397452454),(2084,1080961229026295973),(2085,71939646596776409353871518),(2086,4464440851152175808532),(2087,4300326452619072284963998948040850),(2088,100617462079657),(2089,140203504943311),(2090,594281343638898662748470952072),(2091,995412076083191954),(2092,2292152470063406320357208804917278),(2093,1252030385236402197),(2094,8523395661787611512982),(2095,1040432131384615062),(2096,127005875413161),(2097,584378731273516566066379456674),(2098,1148550411634589889),(2099,9408915964908688171167),(2100,122059079737491),(2101,8523265057399156056214),(2102,1071983720075387046),(2103,802216580627649732632910307353),(2104,8892371083904719020190),(2105,72241878051680066983215262),(2106,9371954865034578108441),(2107,140203236516023),(2108,17114652855),(2109,8781713157805590667459),(2110,828762947891486873),(2111,1148525119041421462),(2112,8523301092793580413097),(2113,824256600089108630),(2114,1135039063198007508),(2115,128658297315455),(2116,106115154362521),(2117,140203236507831),(2118,70730388537586428490825887),(2119,122059079491731),(2120,6936804533563641110676),(2121,36574175493945281862967337),(2122,122059079540883),(2123,1022418282630906004),(2124,140203505017054),(2125,66498779274518520949809202),(2126,1153060609002479789),(2127,633893007081303109781094121628),(2128,72846303896839356083912840),(2129,9445602261634188124320),(2130,3948071662766516461609),(2131,3579082712253777256456),(2132,72846562340430665466871964),(2133,122610245025966),(2134,32946217245302501107204124),(2135,2089281327771814245127791571091474),(2136,29017651170518961557438492),(2137,1139540462862434491),(2138,123159530414173),(2139,524943402849046212464709173394),(2140,628950013665729859171968057531),(2141,15503605923),(2142,1049460773733753029),(2143,15168135331),(2144,15705358435),(2145,9187325324955051434148),(2146,9187325324955051434147),(2147,128658296529007),(2148,128658296528958),(2149,7859182273494592667801),(2150,123159530414188),(2151,7121289989799294681252),(2152,918840439138066596),(2153,1053968770869780564),(2154,495454789863006246),(2155,1144037463138140328),(2156,1008908582387703861),(2157,17046421566),(2158,72846562344933714600403120),(2159,128651384119358),(2160,1144042963649167546),(2161,559611164336586053228418064542),(2162,138554573144173),(2163,12080078899),(2164,105564391481393),(2165,15503679651),(2166,98964435640381),(2167,105565196886077),(2168,1135019818925662394),(2169,9372026984762365960366),(2170,131957099831356),(2171,14967070894),(2172,102265185853589),(2173,918840439406411930),(2174,7121267470700773654676),(2175,9334921797192467783828),(2176,4169446103000004616233),(2177,986394983572717723),(2178,77380144713827433913254046),(2179,9298059801252393132113),(2180,6936791021115222990996),(2181,959373385405841557),(2182,100067638714425),(2183,106663500767381),(2184,9371765743541136859193),(2185,9187564044324886380741),(2186,7158165463548002844821),(2187,828762948898160788),(2188,8191340765359881167002),(2189,2832537686050141112142395418012787935484051632),(2190,1121518366294982811),(2191,7527140876319328600212),(2192,8855473085557985108026),(2193,596758433086051435240213528740),(2194,7822239234750920949799),(2195,17114603741),(2196,100065759666233),(2197,8670969634721742831774),(2198,8265096218101628436561),(2199,918837140468826260),(2200,138554573144156),(2201,9371810782839703068731),(2202,1071985367463542883),(2203,8191340768108592988311),(2204,8781690634857772146857),(2205,7121289989799294681236),(2206,7158138430403755819156),(2207,61662338072320388646641812),(2208,7527140877968797483156),(2209,105561505628219),(2210,105565599539292),(2211,864793395117138012),(2212,124257834541218),(2213,102266662002780),(2214,5131974577962498742421677506003090),(2215,8633913964753821859898),(2216,824258248953856148),(2217,995395035397914781),(2218,4464494904795346673689),(2219,98964435861569),(2220,8855491096657825333307),(2221,123709890977964),(2222,9371954898027645567102),(2223,4464575970687882510377),(2224,64080005244108909296451736),(2225,9372026984762097524910),(2226,42207857228854686786719680753169031342),(2227,71335294173757310892351652),(2228,8523409194028849610910),(2229,8707921672961711890605),(2230,8191340770308690239662),(2231,71939388288306286689861830),(2232,1080992568865448047),(2233,7084387493894475366422),(2234,105565600006207),(2235,584369360880758296593372102820),(2236,15168102581),(2237,9408924974858399916207),(2238,8633941019887630368831),(2239,69521499633979590984949856),(2240,9298023806541174374463),(2241,999919527222878402),(2242,986399931912011934),(2243,102266796236894),(2244,74961665912325115829739686),(2245,128658296528990),(2246,1144019870952112222),(2247,122608030015637),(2248,7822239212209657339963),(2249,589330793994154389098380648603),(2250,990912328102264981),(2251,1062978718233108643),(2252,8781713157804248031390),(2253,4611951759945816686618),(2254,633893008114343298656080625822),(2255,7084387493899240202298),(2256,14352138907528515403806),(2257,15503630499),(2258,68725651185709),(2259,138553499222109),(2260,8892393622247847977167),(2261,8597029514596345782420),(2262,6936804533563976687785),(2263,9408879933363896836265),(2264,8633913994991197061226),(2265,129208120000693),(2266,8855301948775836131449),(2267,138550948823132),(2268,8855274923875711713372),(2269,106665245892762),(2270,9372026984762097385631),(2271,68310876628332994337489059),(2272,68310876637340193592213667),(2273,589330793994100344802803810466),(2274,8855473085561676226654),(2275,102263104979009),(2276,15168004259),(2277,102266796236910),(2278,139650460467310),(2279,819738703185780789),(2280,1035949973710635158),(2281,1062978719843958959),(2282,959372836052836505),(2283,9298194964223439454301),(2284,8855491099960185708638),(2285,5030513005693503166717893411012756),(2286,12214296627),(2287,7822284278442500808763),(2288,123709823869130),(2289,46734747664413),(2290,8855301946572114747451),(2291,77379517465979383048380571),(2292,382851052867067929),(2293,70427050282542497671733408),(2294,1153061708514549982),(2295,737844302162181460226912567322),(2296,5719862355572906663225815044677650),(2297,1062978716286869615),(2298,1058469622255935695),(2299,851282596168188059),(2300,846777347407683748),(2301,68311430093709998722154659),(2302,71335294196275858717909156),(2303,42540448221153377255048924869460041888),(2304,40047780603589299160594266091798675615),(2305,122059079540891),(2306,8486367067297953923135),(2307,9298167936026860560442),(2308,106663500800151),(2309,671067132951470102),(2310,4612194985665601798192),(2311,633895728345142005594366247072),(2312,7379562422875380580415),(2313,8855491103258989011036),(2314,927842140230459543),(2315,896286152016592999),(2316,1058463023441027221),(2317,1121496924677275796),(2318,1053968768856743995),(2319,1053968769125630079),(2320,1144046259231162536),(2321,8523224523902998085780),(2322,628946084214071732561583390922),(2323,8707921659767035486354),(2324,9298158932675964321939),(2325,8707921675710759395486),(2326,15168135349),(2327,8191345281054673428652),(2328,105565331120191),(2329,127006613659794),(2330,1053968769528283263),(2331,17047609438),(2332,12214247475),(2333,1017924579950624963),(2334,1040455773703495846),(2335,5152326321881675633144492010799299),(2336,9298167936027800084552),(2337,15168135315),(2338,8338838157306251985042),(2339,999919528095088794),(2340,8080601748624305930410),(2341,1067459227109703853),(2342,138554573144124),(2343,1080992568865447998),(2344,918840439406518426)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2444153,get4 s2444153 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2444153 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x494e198833b1201 0x49561d182af06f1 0x3a62092c12f0249 0x3a661bc87f9040e) (w 0x368a92bc0db0b91 0x1e7292cd247200a 0x1c6474c525b8516 0x160274cc3a31c66)) (q (w 0x26c007525d893a 0x17c42f78b348137 0x26045108968a4bf 0x275c6718798a4c3) (w 0x2e5c4c5526393ee 0x1fc2bb526592ea 0xcdc19c88fea4cf 0x49ae32885aaa4d3))) (q (q (w 0x21aa936c08f016d 0x994282926f8262 0x4c40458af0a4e3 0xda2939cea10a0a) (w 0x32dc16483090b26 0x3a845a981a9246a 0x49de12f8702a4eb 0x49d637586bb24e9)) (q (w 0x2d748528ce524e5 0x1d64497894b0fee 0x430435d9275080e 0x4cc0848162a4e7) (w 0x58e93989e08267 0x278a939c3c10fdd 0xc236416382c6 0xdb47c5886aa4eb)))) (q (q (q (w 0x1f0c4619275057e 0x37ec0988d6710ca 0x33946d38ea10a0a 0x43043fb8b5d214a) (w 0x121c4db89e90eb2 0x1aec2d6858505aa 0xafe49781630dd6 0x1c0c69a8437095d)) (q (w 0x32dc44d8eff040e 0x429475085051bf6 0xafc58c918b16ba 0x430435d85ad125e) (w 0x11b20b1c75902c6 0x230215fc5050872 0x10dc23684af1136 0x58c4f0436d9a6a))) (q (q (w 0x6b4236869882c7 0x3d1474b41ad800a 0x370c80887dc9a6b 0x3a5e78c85e717ce) (w 0x19827b4c2431ed1 0x285c29a8f8b9d1a 0x14d60128a3b11a6 0x11420b1c16313c5)) (q (w 0x49d66d386970362 0x219422888c30359 0x1f741d992750ec6 0x310c31286271aba) (w 0x121c2c589d3216a 0x57c8545275936e 0xb24521821b241e 0x1d1c4bd89631062))))) (q (q (q (q (w 0x1fe474c8a551322 0x258a74cc331196a 0x141434d8bad0366 0x3d0e1da8f42a4f3) (w 0x49bc1ff8bad12c5 0x1fd4045897b24f2 0x18742d686511d32 0x3a6635d87bf0cee)) (q (w 0x159442383b32011 0x42d478c8d5d0fba 0x19f47a18e9913a6 0x252c93a87bd0cf6) (w 0x3a664f489b70d76 0x2442804c4bb09e9 0x1a5c0d88e671af6 0x13746be4d7b9b4e))) (q (q (w 0x23bc4618729035a 0x1d8c01a8865142e 0x3c643ee823f1af6 0x274c85a86250c4e) (w 0x121c3ca86bb0b16 0xf20d6c9b70dde 0x3c240718c4f2352 0x258c16183bb1446)) (q (w 0xfc41ff897b1322 0x95c3b187f907f6 0x8fc26e8fc09af7 0x1f742b28567142e) (w 0x42d431286271e32 0x1ef46bd858b13a6 0x3a644db81ad0cee 0x20947a941ad93d2)))) (q (q (q (w 0x293c5204d7b8bf6 0x3c6c60a800e9afb 0x399e10d83c9146a 0x41a274cc72d1afa) (w 0x321c345800f093a 0x232c4b182c10f8e 0x25ec6b58b191322 0x24bc0d68d7b1d32)) (q (w 0x18740b186eb13c2 0xec47a687dc835b 0x35ee2fc84f4893b 0xe2a7a6c72f0976) (w 0x29ec1608f0918a2 0xb40af920e9f83 0x483c3988d9aa41f 0x1f72907c5471062))) (q (q (w 0x285c51d85ed0762 0x23a2937c6250c4e 0x23c05948e98d16 0x389e4678e26a4eb) (w 0x49e639781a31e99 0x54a93dcdcd19ad 0x64c7ad82e300de 0x1f744a585ef0e52)) (q (w 0x40341ca88f70fb6 0x285c430889d110a 0x1fec52983f30592 0x25ec3b087631e8a) (w 0x101c19b8d0f0fee 0x18bc90741538dde 0x151c93c87f70e8e 0x151c93c81531322)))))) (q (q (q (q (q (w 0x54e49787950ca2 0x8fc3b184d90a69 0x1f743fb8ad90cb6 0x274c85a8be71e32) (w 0x1e544db89e902a6 0x6b40b186eb090e 0x64e70a87f082a7 0xb2480690370795)) (q (w 0x150c30284f48797 0x32da29ac72d0976 0x1fec58c8a530796 0x292c39687f08797) (w 0x68c29a83ca910b 0x58c37581530e5a 0x3a0a9c9e1035a 0x1614375407b80f6))) (q (q (w 0x464c073415382a6 0x172479692670aee 0xb0c47b900c81cf 0x1a2c261923a82c7) (w 0xf2e8028a40835b 0x34d229ac1a90611 0xb44914489d87e2 0x1a341678cac9a6b)) (q (w 0x1914110803c995b 0x48a45578393201b 0x491a907c0e505a2 0x48a601e80e31c1a) (w 0x9520a9c15313cd 0x29aa91dc21b033e 0x456c06e8f2d14ae 0xb0c47b923b005a)))) (q (q (q (w 0xf0c14f923a94d7 0x7d40fc8ef8a477 0x15147a641f994d6 0x7e60d181f914d7) (w 0x3d363468e2b0079 0x3efe1618fbf0059 0x489a93ec7470ff1 0x3efc78d92278976)) (q (w 0x46a4715916ca4ff 0x3f1a940c68b0986 0x3a941c0dd0236 0x13047a652859a6a) (w 0x88c942528781c6 0x1f741ca927f2513 0x4a0491d81f9216a 0x3a0fcc9e90c3a))) (q (q (w 0xe548918f1b0332 0x448e59987dd1322 0x47d400780e31e99 0x448c2e88a570b92) (w 0x29027a6d2810436 0x27a45358f4d22b6 0xac10d91229e9b 0x3c6c913861aa247)) (q (w 0x448c52092892506 0x3d3485a87dd072a 0x4a040d181f91296 0x7e64f481530c3a) (w 0x17242e39287001d 0x252c89185d114ae 0x27a40fc83cb2476 0x7e630e81532502))))) (q (q (q (q (w 0x29027a6c1130ce9 0x448e38c87d90ba2 0x18740fc873113d2 0x25cc558898883f3) (w 0x20c40ad8a9ca44f 0x25f45588992a4ff 0x19c462990dca507 0x54249528782b6)) (q (w 0x425c0f88278a513 0xf462982150e22 0x17248fa805301c2 0x44aa8fac19f053e) (w 0xac53d927f23fa 0x86412a527f833e 0x2dec00781998332 0x7041e68bf4a517))) (q (q (w 0x35040cc91bf0e8e 0x3c3468219058a 0x446a8dfd28b240e 0x44ac2a4821522ee) (w 0x171c07084c118a6 0x1b840cf91bf0b92 0x3cb40a9829f0056 0x43e47ef511b9f42)) (q (w 0x17dc54c8f2d2402 0x2dcc64e4fdf8056 0x2dce34584c30896 0x451441892871539) (w 0x3a895c5d116f6 0x26448fa8b9723e6 0xa7c8958f2d24fe 0x17bc6ac512b92f6)))) (q (q (q (w 0x252c5c78e331e86 0x1e547ef89b72256 0x3f7e4bd822b0dde 0x27a485a911b163d) (w 0xd3c7a7511b92f6 0x45140cc91fd23f2 0x49f27a7c19f16f6 0x17442f580e724f6)) (q (w 0x8ac2c4801d1e9e 0x35627a7c97b0056 0x252c5c78e330bd6 0x18946e6911b1e9e) (w 0x27a44bd8fdf13a6 0x1b843ca822b053e 0x7e4377861d02a6 0x1dbc8cc4f4f8346))) (q (q (w 0x66c85b4fdf807a 0x1a2c831511b858a 0x7dc1795063801a 0x173c02991aa83ef) (w 0x7dc8a9512b858e 0x46a47ef41f78232 0x3f367e691778d1a 0xb47e69257001d)) (q (w 0x29ae0d18a6b22b6 0x66c17c81192235 0xb27e6d063001e 0xb1c89584bb03ee) (w 0xd3c3ee83951f9a 0x418c53590b5228a 0x3a0fbc15313d2 0xb406b80db22ee))))))) (q (q (q (q (q (q (w 0x172406dc5c70976 0x3d3c831861d03ee 0x37bc85a41f783f2 0xabc1d18b8f1c7e) (w 0x26dc0fb8a6b9296 0x7de0fc897b13d2 0x7dc80280db248d 0x7e430e8f4f20c6)) (q (w 0x19d408485c881b7 0x3c644e941f7a2b6 0x7de4f489b703ee 0x42c0fccda50aed) (w 0x401492385c71e9f 0x1eac3988c4f03ee 0x1b8406d87190f52 0xbc206dc61d02a6))) (q (q (w 0x7de1e1819f0586 0x97c39182310fb5 0x2cfc0b981bb07f2 0x2194449889b112e) (w 0x14146fd84690262 0x2d4c5ae8ea104ca 0x431c4d289e313d2 0x16b406d90c113c2)) (q (w 0x54c37081db0d76 0x2cd48d087f881b7 0x18943138dcd24f6 0x3f36398923a912f) (w 0x15b42b280711699 0x36e06d89e6969b 0x1a2c88dd20f001d 0x32b40b180292152)))) (q (q (q (w 0x3f3406d87f70e8e 0x151493c416382a6 0x20c453d8422a257 0x44ac8bbc2a3069e) (w 0x274c68a8e96a257 0x1fec6878cb72256 0x1b844d289b712f6 0x58c06d815305aa)) (q (w 0x43dc891416393d2 0x239438787170442 0x483c007868b0986 0x27a43fb8747195a) (w 0x26dc535897a9a2b 0x36c0b18d1513d2 0x39ac87b416393ce 0x29ae34584c31e5a))) (q (q (w 0x39c53d813715cd 0x2148ca8c4f0976 0x3a073c5890aee 0x3e04656920f14d6) (w 0x160c4e987f70e8e 0x54c37089a502c6 0x29f2535c9e901b6 0x39c488894b0666)) (q (w 0x8f40d1897b0b12 0x335c1d287db0e32 0x1d1c535897b196e 0x1fec56c8cf11f02) (w 0x160c4e98be70fee 0x1b844f089a513d2 0x39e0b180db02a6 0x279a0b1c2cb1ec5))))) (q (q (q (q (w 0x36c8c540e781ce 0x20945f540db81ce 0xf2487c40e78bf6 0x12ec3d18a0b2326) (w 0x1fc479687e90aee 0x68c30085c90b8e 0x381c6a947a38e5a 0xc4c15a8e29201e)) (q (w 0x47e4178899112c6 0x38540cf82c71632 0x103a535ca4f0c0a 0x264268ac397065a) (w 0x252c68a8b199632 0x3c453828d14d6 0x1fd43b18d41006a 0x1cb40ed87950e8e))) (q (q (w 0x8ac4e986270c4a 0x1e240074a6b949e 0xd146a9c1631a83 0x38a68e58cb71c0f) (w 0x181c5b98a6b0ff2 0x2dce30e8e9912f6 0x3246b48d851241 0x38a2490c2af0b92)) (q (w 0x64c4a589210fea 0x1cb479685c70976 0x248630e8e9912f6 0x1cb43a3907b14d5) (w 0x371c0338cd694d7 0x15942298a6b0ff2 0x1ef433d867d0ace 0x293c5b9822b0cee)))) (q (q (q (w 0x274c31289210ba2 0x187474c897b01ce 0x1aec4db89a513c2 0x1cb40d181530dc2) (w 0x279c06d861d0f46 0x25ec6878b1880cf 0x19c06d8e9901cf 0x45ac3e283908f47)) (q (w 0x16fc2e083c90436 0x1a2c8544921949e 0x3c4c77d87a5001e 0xa401584bb2012) (w 0x1cb40d18921110a 0x19c06d87a301ce 0x226c12f8b3e80cf 0x11a46fd80e79126))) (q (q (w 0x1a5460c862504ca 0x278c4e987f921aa 0xdac4f090c7134a 0x6a48c447a3a182) (w 0x487c3fc90d5196e 0x1e8c4f090c713c6 0x293c2fd86010456 0x8cc37d47a38b5a)) (q (w 0x171c59f84a904be 0x11a46fd88931136 0x306475082650a0a 0x43042d68b5316ba) (w 0x278c4d290c713c2 0x21aa12fc6bb06d6 0x4c465b908924d6 0x472c0d482650a0a)))))) (q (q (q (q (q (w 0x2d4c5ae8c191d42 0x278c86389e10b5a 0x1e945538d4a8f4b 0x1e8c863825f12f6) (w 0x36c0a986e10d76 0x19e033908700ce 0x7ea06dcb7d2485 0x15b20a9c34f033e)) (q (w 0x24044425f80de 0x1e961df84268f47 0x15da442cf9f0b01 0x2b545db810d1c32) (w 0x18045978f530fd2 0x2c66109838a94d7 0xef41df915b18ad 0x1eac7a68ad496e7))) (q (q (w 0x2ede16783908f57 0x2b5262bc82516c9 0x209c3f7842b02ba 0x35a602380749a97) (w 0x1b92033c06713d5 0x246a70cc0670b16 0x38a648289071562 0x3a5e088811305e5)) (q (w 0x49ba0c6c68d0319 0x1fe43fb872507e2 0x42d43a787d91e7a 0x27944f489d31322) (w 0x386403389e10d76 0x3bee2f587d89d33 0x19c37285851d31 0x2d0618d8b409d33)))) (q (q (q (w 0x1f0c13281751e15 0x23742fa4f0b8ff2 0x302c5c545f5804a 0xe5444b91ff12f6) (w 0x3c643ee87270e4a 0x274c41989b7216a 0x27943a789e90fee 0x1b9437385930b0a)) (q (w 0x19c4f08e191d32 0x32a4453925a91bb 0x128c0d64f3d806a 0x48341a28d5313c6) (w 0x3cf479b825b12c6 0x310c3fb8e3b0c4e 0x101c0ed86bb1b6e 0x27a44f289e10e9e))) (q (q (w 0x1b9437388dd1296 0x38644e98e9900ce 0x3f5477448dd93d6 0x15062a090089c33) (w 0x181c74cc19f22c1 0xd3c1e88601149e 0x37462d8fbe9e9b 0x1f455e919498b7)) (q (w 0x1ccc513873518b6 0xbe416283d10fe2 0x95262dc3d105e2 0x76413984230fc2) (w 0x54c86882f1058a 0x1814527819f053a 0x3a12ac34f07a2 0x60c0ec4f63970a))))) (q (q (q (q (w 0xa742114f8184e6 0x1faa7eaca4f0fc2 0x3c6a804c6051496 0xa740cc800f0436) (w 0x1fb283dc21b146a 0x289c3038a4d949a 0x42a63e08d3aa10f 0x17ec0d185412165)) (q (w 0x44ae30e87f6a247 0x25ec89187351482 0x27844f2874f172e 0x15047db51238bf6) (w 0x150641485fb0346 0x57c8e5827b1749 0x289c84388b90f36 0x264441485410e32))) (q (q (w 0x27943a786bb2246 0x49c4750454193c2 0x278c3fb8b5d1472 0x1aec2d686510a82) (w 0x15064f089e50e9e 0x2e9603385930dc9 0x25ec84390092171 0x1d3c41d8991172e)) (q (w 0x217a7dbc9e113ca 0x3cb462d85c90336 0x1fc4513834f0c3a 0x20ec7a687f707a2) (w 0x34f466b4c5b9c32 0x25ec6bb8e3b0ff2 0x1cd4037907b0ada 0x293c4db8a950456)))) (q (q (q (w 0xccc2e886010c0a 0x26da83dc9111296 0x3cf41cf85851c7e 0x379c7208b3b1c76) (w 0x76c85c897b055e 0x41ec20389110666 0x2e9462d894b1f6e 0x1d3c372854113a6)) (q (w 0x23744f289e713c2 0x448e35d80670dce 0x3cf411b823505b5 0x258c1568e571e1a) (w 0x37452092510c3a 0x1c643cd84070666 0x8d45d94a4181e2 0x390479e8235873e))) (q (q (w 0x3c4520897b1bce 0x289c39a879b1ebe 0x41ec89187190e66 0x252c1998fb7080e) (w 0x1aec5d2891118b6 0x27844f2874f03b6 0x23744f3854113a6 0x290603386e70dca)) (q (w 0xafc3e182fd1e15 0x189c132884f118e 0x28e460c8ea11c76 0x290486089e316ba) (w 0x27843a7854113a6 0x1b9c0ed86bb13ca 0x237403386e5090e 0x1e5c6c68a1680cf)))))))) (q (q (q (q (q (q (q (w 0x19c4f542fd8ea6 0x150603c800e80cf 0x23764c78ab112f1 0x4422520c76b1819) (w 0x2740074ba58a82 0x363685a914498b7 0x489a785cc0d00cd 0x1c42786c9af2482)) (q (w 0x3c6a79ec68d2392 0xf82386c0e50e1a 0x3a2a1f0c68b0986 0x3ede0338f5f8c86) (w 0x3a83dd0f90aed 0x57c33a5109995a 0x45866c689e8a247 0x24bc4c888cb12c5))) (q (q (w 0x25ea8c9c9e12313 0x26428d0c9911e5e 0x20348f651a9a2ae 0x41ee83d85c8a357) (w 0x25d48928cb112b9 0x46fe27285cea24b 0x171a8e4c10d07b9 0x145c40451f389e6)) (q (w 0x19c23b8fe923eb 0x265a8ffcfb70dca 0x1bec3a489811e5e 0x41ea5e8c7db17a2) (w 0xa7421050bda17a 0x3edc2c286e4a403 0x489e4048066a43f 0xbe28a0c34f2281)))) (q (q (q (w 0x252c91dc34f0336 0x186c08c897b171e 0x4e400785cf0976 0x128c0d6803d014a) (w 0x1f741ca878324ba 0x4e492e4b8f8ba2 0x2e3c01e92478b92 0x489c3c1883d0dce)) (q (w 0x1b948ff921f00ce 0x43325c7c9e91f6e 0x3edc5c7921f21ca 0x2a48da4b8f93d2) (w 0x489c3c1925d007a 0x20748ff8fb70dca 0x4782866c067171e 0x2f4490984a90ba2))) (q (q (w 0x439486089e117a3 0x2e3c40e8fb7219a 0x19c40289e900ce 0x45648a791b8971f) (w 0x324e33c8c92a19b 0x17228a7cfa10b91 0x15c5b185cf09ca 0x3fae28d8feaa2b3)) (q (w 0x465e2e791971b89 0x2aa8dcc81d1009 0xdc3c651ff8b1e 0x145c92252138072) (w 0x67c8fc521f8a36 0x495e52787e5248b 0x258a44fcd39113d 0x9ec7dc4d3987c6))))) (q (q (q (q (w 0xe5c68a818f06f2 0x26444a582af166e 0x496e19689909f73 0x44dc78e526b9296) (w 0x3a89bc7c50e16 0xb2c1669271835a 0x3edc37291370f8e 0x293c39a81a30c0e)) (q (w 0x45d47dc5137971e 0x489c3f2913712f6 0x20145c78a4f0e6a 0x29401e4fb980ce) (w 0x3ee4643925d24e2 0x2e3c52787350346 0x1e0c3c08fb70dca 0x3aea052c067244e))) (q (q (w 0x1f1c3f8805b248e 0x17242e3870b0e0a 0x3edc3728b8f014a 0x2e3c0338b95244e) (w 0x2961278bc280b7 0x16e7db805b0dcd 0x49742c98b630155 0x2654190896696c7)) (q (w 0x3fb423984c69787 0x49747cf80570052 0x254474d89169f73 0x44de4ec89bd132e) (w 0x252c4888e9b1321 0x26dc923c9d3244f 0x28c92b9271811e 0x19c300880524ba)))) (q (q (q (w 0x3edc37386e5171e 0x49740519270a4f3 0x145c3c690510b0a 0x1b9c37292790b8e) (w 0x49767db805b1e16 0x19c3028feb16c5 0x3c2c90986e5171e 0x2d8e92e8fb700b6)) (q (w 0x17242e385171f71 0x484c372925d16c6 0x2e547db805b1e16 0x201202dcb8f00ce) (w 0x180483d4b63901e 0x275c0a789149e17 0x25a446589349f6f 0x131a7dcc9ef132e))) (q (q (w 0x3a6c482525d8a2e 0x25e44ba893f12e2 0x2e3c5b1805a927f 0x172202dc9e700ce) (w 0x211a5c7cf2d1b8a 0x3f9c2e752718cf6 0x19b48f04fe78b8e 0x49ee3008beaa4f3)) (q (w 0x49f64dd87591385 0x25d293fd0c713d5 0x163402d5191a322 0x1c8c44b8c18a517) (w 0x274c78c87211e32 0x26dc4f589e312f6 0x27844f4928b1ebe 0x225c2c3805a912f)))))) (q (q (q (q (q (w 0xc2c345910e912f 0x321c160921b0f8e 0x6cc1918cb09ebf 0x344c7af896307f2) (w 0x4514497897b06a6 0x25ec85a8d6b00b6 0x16c44b8af50dbe 0x3d7e1a18f5ea51b)) (q (w 0x161c02d858d2519 0x2bd44f589e900b6 0x225e4f0805b112e 0x2bd64948b771315) (w 0x4a36374859100b5 0xe40f590f922a1 0x3d542428a830b9e 0x1a2c0079069014e))) (q (q (w 0x321c37182c10f8e 0x164437440a780b6 0x4a3e02d88971507 0x4a4602d87cb1009) (w 0x4a444f580a72395 0x2f5c58e40a7a51e 0x1b8c4d280a713c6 0x27944f5874f251e)) (q (w 0x27a4948805b112e 0x142c270854a814f 0x4a3e6d8830a8a17 0x16c44b85a30dd1) (w 0x27aa949c0a721ae 0x13cc3a252958e9e 0x7ec1388790a52f 0x3cf40c287150a2e)))) (q (q (q (w 0x47420bfc18902fe 0x5fc0078fdb00b2 0x7494b90630f8e 0xf7c21240598b2a) (w 0x16542e7810f1816 0x46c14b842a82ff 0x42540168eb5007a 0x5fc2608f5509ca)) (q (w 0x418c346800f0b2a 0x146c8e1417fa52e 0x1a347f385811e4a 0x254c8c08c6883f7) (w 0x28244ee891b1336 0x1640bf9147130a 0x3e843e887cb0b2a 0x1b8c2e880a7112e))) (q (q (w 0x451c4f4405980b6 0x20bc337842882ff 0x19be02d915b053a 0x27923c8c0392379) (w 0x19bc0bf4953a52a 0x4a4c02c80a70ba2 0x16c949817f06ba 0x44c2053c5d1014e)) (q (w 0x29e05385d1112e 0x3d543469069001d 0x5fe79685c70f8e 0x3cb402d86e311aa) (w 0x171c7aa911c8cdf 0x460602d8f3d8b92 0x4a4c84280a70cdd 0x4602053d28b112e))))) (q (q (q (q (w 0x1b8c44b908500b2 0x1634053805b2526 0x16c2c3929100b6 0x29e6088af480b3) (w 0x22202cc05913c1 0x2bb43f6405580aa 0x42745278f488cdf 0x1649468897903e)) (q (w 0x1541784aed80b6 0x16a402ac2511fe6 0x35241e88adb149e 0x225c58a882306a6) (w 0x293c0cf914c8b53 0x2fac5be86050c0e 0x1643e387cb1c32 0x2bd657682c100b6))) (q (q (w 0x293c2ca8e151d31 0x16479e86050c0e 0x304602d83570dc6 0x95452780c31fe5) (w 0x2c544118adb1e9a 0x139c8f9425586ae 0x17ec5b287e91c2a 0x30445764e999042)) (q (w 0x2bd686b8aed95ea 0x315c2fd87ab0fd1 0x16c374881f15ea 0x1b744f246e980b2) (w 0x279236ec05b0dd2 0x1b7602d86dd0dbe 0x1b7457687952441 0x2c5454a8fd48dbb)))) (q (q (q (w 0x3046302834d0dd3 0x27ac4e98c2b1221 0x30ae4c8897b1296 0x16543e58beb1822) (w 0x16c36e8aed00b2 0x1ba236ec05b0b1a 0x1f442ca8c2b0c0a 0x16c57a86e31e7a)) (q (w 0x1b7636e8aed00b2 0x17ec54a8a650b8d 0x12942a546e396ca 0x44c2e586750982) (w 0x2f641ed873f021a 0x1fa43d582530dc6 0x1b7441085fb16ca 0x129602d805915da))) (q (q (w 0x1faa36ec10d0b91 0x18145278e1504a2 0x1eae40588048dd3 0x2442252d2910949) (w 0x1f2c2ce4aed98d2 0x16602d8059094a 0x1eea02dc6c7125d 0x45421544a589d6)) (q (w 0x1643e9459d8236 0x129627984a495eb 0x1676252859d0c35 0xd4c62bc35d21ad) (w 0x36fa8c0caf5229b 0x477c89251bd863e 0x470e8a289e8a24b 0x4a0c4f951d18ba2))))))) (q (q (q (q (q (q (w 0x46068c091d0a3e7 0x30aa941c5951855 0x25ec6b5928b86c2 0x4643c48088a51b) (w 0xbca948c2c105e6 0x296e15587c114b6 0xe6c12e852b1479 0x198c7208bf50732)) (q (w 0x325c6cb84131aae 0x20b48e8452b829e 0xd0c9484c97a302 0x14c08580889b2f) (w 0x474602c8a88a303 0x474462b8059150d 0x486c0cf91c8950f 0x1f1c8c0909705e6))) (q (q (w 0x164479e82c10b92 0x43c40524c578b2a 0x2968c082f305ea 0x315e5438c9718ad) (w 0x315e62b8a872505 0x450a64bd12512e9 0x325c4bd90978bce 0x4a34189834306ae)) (q (w 0x315e4f48c57150e 0x274a64bd1d723e5 0x2a1e5438c9718ae 0x139430d8a7b1fa5) (w 0x3c16387c703f6 0x2a1c7d0929720c6 0x5fa0fdcc870b22 0x42140fd8f3d0582)))) (q (q (q (w 0x452a0fdca870b22 0x27a40fd89b70bce 0x7ec41c8af483f7 0x44920fdca8713a6) (w 0xc4c1a18357212e 0x2bd4945922095eb 0x27a48a689d312f6 0x2a1c0fd914d192e)) (q (w 0x2a1e409880483f7 0x257257ad0e712f5 0x315e4c591df237a 0x7ee0fd8e1d22c1) (w 0x325e18a8319120d 0x1f4a0fdc58d03f5 0xf8c4814fd38686 0xd843e95085920e))) (q (q (w 0x474c75b871486c3 0x325c18f8900a12f 0x43c640b87d2a1cf 0x249a892c0631081) (w 0x24d28a1c9ab0d82 0x1b1e8a186c70d7e 0x15228a1c7ab03f5 0x92c8a6c7bb18be)) (q (w 0x181c5278ad50fd6 0x16445f591bd8c0a 0x47260fd881f00b2 0x2d943f486dd15a9) (w 0x7ec40f91c90bf6 0x47468a18c2aa393 0x181454a835d1fa9 0x7ec8e89221162a))))) (q (q (q (q (w 0x43828e8d1432392 0x1648e88b6b0b52 0x435a870c1fb2286 0x1648708afb06c2) (w 0x2fac0fd4361a286 0x1b741ed436186c2 0x2d943f482530dc6 0x7ec1b085fb1d32)) (q (w 0x20844118c2a86c3 0x1b768a181fb06c2 0x45c45fa46e38b2a 0x450c6cb897b13d6) (w 0x7ec3f288232392 0xd862ca86e306c2 0x3cf2371c4e70e7d 0x11243474afb8b22))) (q (q (w 0x445c3e3819b1b2f 0x2bec1a182c12436 0x1b742e485c72302 0x3ebc2c0436186c2) (w 0xd862ca83608dbb 0x152a57dd14313d5 0x172c33a85a30982 0x2f64513810d0226)) (q (w 0x17ec74c8b650fd2 0x24222a5ccf71042 0x268c4c4894318d2 0x33dc9414b65a422) (w 0x47241b0854b2286 0x495c0bf454b83f6 0x5fe70c82c11ebe 0x2fd270cd1c913c9)))) (q (q (q (w 0x386457d89e10e9e 0x33dc2a5859102fe 0x5fe4bd81fb06c2 0x43520fdc04323dd) (w 0x285a1b0c75b0372 0x3a1434b454b8ea2 0x6d434b475b8ea6 0x51c32e41b58ea6)) (q (w 0x285c0da884095f7 0x3bc270cca3b166a 0xe148fb4e9984a6 0x3ebe01d8fce9de3) (w 0x439a7e7c33d21fd 0xdac89950e1880e 0x327e3468c9ea1cf 0x3c2287fc1d103bd))) (q (q (w 0xcc46ea4f098582 0x1d0627987409bab 0x2da2851c3452145 0xb148624b698d12) (w 0x445e157919aa18b 0x46e20a9c29d02a5 0x1e0c88451338c7e 0x3fa63218fe8a213)) (q (w 0x438a852c6792149 0xac22c50e3859e 0x6d633e81b488b3 0x3ff2079c2d501e5) (w 0x1f9c1af4ffd8056 0x1f9e01b908c86bf 0x3f52846c2cf23f5 0x20c45b94fd59d32)))))) (q (q (q (q (q (w 0x450e2fd91bc96e7 0x3b2045c7f30115 0x28d48cb5017a02e 0x41e2848106a32f) (w 0x3d22718c14d1c61 0x466e412909d17c2 0x3f221e2c3c51e11 0x154c81c4f09859a)) (q (w 0x40e636091009f93 0x5a1afc35f18dd 0x1b3c0f14c6f8ca2 0x405e004901683c7) (w 0x215a77bcdbd1ded 0x101c29548578ebe 0x440603885668a57 0x46e603885e90acd))) (q (q (w 0x26ea56bc54315ad 0x2e1475d51bd8e92 0x13b43d94b858b9a 0x281448844ed8f72) (w 0xd2c71747b99322 0x1f0c5bd8a5a9c5f 0x3aee4058ee894b7 0x2d8212ac2550b51)) (q (w 0x9bc0ec45a98cde 0x2012337c2050402 0x1d1c6564b619036 0x3e5c02e51c98fee) (w 0x1761688c591c1a 0x18143038a4b1bc9 0x4a5a6f2c81f1dd6 0x130c38b4f979f42)))) (q (q (q (w 0x1e0c11091090d16 0x4746261916ca213 0x307401b8649250a 0x39473451d781c6) (w 0xf4884d10905a2 0x475c01e51dfa3ae 0x402680487e8a3df 0x2db28f9c2810f35)) (q (w 0x51c3304b6d8592 0x52e0a5865ca3ef 0x192440251fb8bd2 0x4a16761879ca4af) (w 0x4a128a1d1431dd5 0xa0420952858a62 0x3834113528b87d6 0x39de35f8e76a51b))) (q (q (w 0x2e2a948c5c3071d 0x4a4e47b802d01ba 0x48fc8e991651f35 0x299a5c6c4c3171a) (w 0x23da533c745252e 0x53c48e51658976 0x45942e75295933a 0x27aa8b2c0e50e1a)) (q (w 0xbbc1c85235a46a 0x27a469889a4a533 0x34c64f289e113a6 0xe1c2e68d970f8d) (w 0x365e917800e870f 0x1b0414487490f35 0x27844c8892f13c6 0x4a764098bc8a537))))) (q (q (q (q (w 0x2aae41686df1555 0xe22948d29122d5 0x383a1c4c3e11242 0x130c1c48a270fc2) (w 0xe2616782d1001e 0xd34640868d1a81 0x1f1a490c2c9175a 0x12ec78943898712)) (q (w 0x4022789c7e51496 0xe261c49009a10e 0x2abc1c8900d0e19 0x1f1451980e51e26) (w 0xe264f483892012 0x2c22386c4f108c9 0x94c5334a338146 0x2e3438c8f1894cf))) (q (q (w 0x80a557c7d513a6 0x2abc5ce4b0984e2 0x93c0d34aaf8712 0x1a2c346911a834f) (w 0x26dc1c487d5155e 0x1fc425b8a4a8713 0xb247cc436f86de 0x3c4e5b889e2955f)) (q (w 0x171c28f86050aa1 0x1f2c2e18bea8aa3 0x7040c590550722 0x12cc2248a4b001e) (w 0x1604054803d0aa2 0xb242ca8591003a 0x3e661a68aaf175a 0x15f4223903116d9)))) (q (q (q (w 0x2db487b8f9896db 0x3e665d6834d155e 0x24444d2814f15c5 0x40264c889d313ca) (w 0x2692806d26d0b01 0x274c4f2892f1cf2 0x3e648b88b1b1322 0x36c2c889eb0c2e)) (q (w 0x3e661c492350712 0x3e962e78fa50b91 0x269a818c227071d 0x1b1c4f789310d9a) (w 0x1b362c88d308d8f 0x30aa1c4c3891f32 0x5fc2ca857b1566 0x47144f54f998712))) (q (q (w 0x3e64936c61d210f 0x25ca1c4c38902fe 0x222c0ca4b6596ca 0x25241cb8a049f33) (w 0x25e44da898f121e 0x3ee67dc8980940b 0x1152730c2ad1cc1 0x2e294fc025117a)) (q (w 0x400c3fd52a180de 0x207c78046a18d42 0x27a42f391569e03 0x3c044db91579322) (w 0x2abc87b52a38712 0x4a8c4e952a5869a 0xe543ee89e8a547 0x48bc04485d105e6))))))))) (q (q (q (q (q (q (q (q (w 0x66c949800f0052 0x16049518f29033e 0x24845be8b6d254a 0x16541a682c9175a) (w 0x274a490c3891e02 0x207c8a14b6da2ae 0x2444730894a96fb 0x6943374e6192c6)) (q (w 0x54616781509e03 0x27a4730ce611321 0x26dc36f859516fa 0x3a794c9210712) (w 0x320464387c722ca 0x320488d51438586 0x27ea8abc2c3190e 0x27cc4cd896d167a))) (q (q (w 0x48be88e85cea2cb 0xbcc1ca8a4522c9 0x67c94980290112 0x16548ab80db17aa) (w 0x248479482c306ae 0x27ac1c486df16fa 0x2db44db49218b22 0x4a625b6c3891bca)) (q (w 0x3dcc90d8f692302 0x2df616185950686 0x450c30e8a5313d5 0x3ca64908b6d16fa) (w 0x450e2248447245d 0x1eec3d882710549 0x1f4427984eb054b 0x62c5ea8fbf0f9e)))) (q (q (q (w 0x3e848a1868f0302 0xb0c3e38de51e7a 0x1a827dfc0db16fa 0x2db45be8fbf0c3a) (w 0xe2479485951242 0x1dbc735438993d6 0x1dbe34584c321ee 0xe22490c5e72351)) (q (w 0x1f1418843898b22 0x2df61c4928296db 0xe240bf857b1565 0x18748c64b7d96fa) (w 0xe265be838902fe 0x263c4b088cb1259 0x1b7c3dd4b7d92f2 0x23a430b882d0546))) (q (q (w 0x13ac27784f30a3e 0x171c06e8c110c36 0x3c25e847d0b9e 0x4a945578163007a) (w 0xd2455a80a90f12 0xd7c7c446178712 0x20b4366435f9046 0x9cc1c98c0b0852)) (q (w 0x3c0ea8c8104de 0x3dec3c48bad030e 0xd7c164834919d6 0x3e2230bc3890c2e) (w 0xd744118b151faa 0x37455e85ce8d9b 0x48fa608c61b157b 0x3cf47cb911b2286))))) (q (q (q (q (w 0x3c02735cf9b0c2e 0x165400e8e6b0dbe 0x164479e8fa102a2 0xe24366861706ba) (w 0x89c27290fa9e03 0xe401b80e322da 0xa8c36f859c9e53 0x3cf47808d31105a)) (q (w 0xd742c886cd0c2e 0x3c644f4459d8712 0x483c0078a350e32 0x5444e9803d0442) (w 0x190436689b7146b 0x2e0a780c3890c8a 0x3c0469843198632 0x1b342c8859d1556))) (q (q (w 0x3c04735459d8712 0x43142c88aab1a62 0xe24366859d0776 0x1b361c4835f0b3b) (w 0x39aa608cc111e79 0x28d2735c6cd02a2 0x26dc73586410c8a 0x4a040074a358d9a)) (q (w 0x483c0a88c110e5e 0x483c0a8800e9823 0x185c51a8c110ede 0x34c43b7c5910d9a) (w 0x3bc48824a358d9a 0x1b742c085cf08fa 0x20b47948eb50156 0x3c8a187c7001e)))) (q (q (q (w 0xe5452246dd8b2a 0x62c4f4838b148b 0x36c36e82cf0f8e 0x185c79e8fa10ede) (w 0x1b761c48a350d9a 0x9e2250c4a113f9 0xa6c10e8187246e 0x27f6167803d0f8e)) (q (w 0xe1e1c387d11921 0xe1c1c187d10845 0x1e942798bbe8707 0x9e427683831d6a) (w 0x75c87b829b246e 0x1654322864113fa 0x1b7430e84a1105a 0xe242ce86cd0ede))) (q (q (w 0x49f44dc41d78c2e 0x75e2c881d684f3 0x1d121c1c2770e2d 0x2e9c1c3c029004e) (w 0x1a2c2618b8d1f2e 0x1e244b5800f1902 0xa6c60144a1807a 0x165430bc03d0b3b)) (q (w 0x19041a484a1105a 0x33dc0eb817f0c8a 0x1bc17044a18712 0x1b7609b84208d9b) (w 0x12840eb926d02fd 0x1f409b84288943 0x3204479829b001e 0x474c27891128edf)))))) (q (q (q (q (q (w 0xb1c00784c311d2 0x15e401e876f0f8a 0x435c1a98c871512 0x12844168aab0b2a) (w 0x75c0bf86450c82 0x1b8c5c244a18712 0x48823b7c7ed07a6 0x3a64126842b06ba)) (q (w 0x165409b876f149e 0x208c58a82551a92 0x5fc32283891a62 0x185a09bc4a103ae) (w 0x5fc32286410692 0x4dc416859503ae 0x12840eb87af0712 0x190c3d541378b22))) (q (q (w 0x9567478d3083af 0xe452c91d72425 0xf48848d308713 0x190c0bf81d70712) (w 0x4dc0eb8255026e 0x4de09b8643150e 0x43940bfd29b13c9 0x4de2c8813684ab)) (q (w 0xe2601b803923a1 0x38c69a8c1d001d 0xab47b743898712 0x185e088842a8943) (w 0x295c10e82131b2d 0x16e02d89e08edf 0x26923c4c3890079 0xb4456e405b80b6)))) (q (q (q (w 0x1ebe33c86fc8f57 0x4da3e8c26d0715 0x1bc48841378b1a 0x146c35a49fd8ace) (w 0x144c3584a358d66 0x31b43584a878a2e 0x86c9484add8d6a 0x292c5278607144e)) (q (w 0x28944f54b858c0a 0x60c9244a2593c6 0x277a5c6c6b3039a 0x1e3c72f4bbf9ae2) (w 0x2e1422585c311f6 0x2e446474c03949e 0x30768398ca09823 0x328636c81c70d69))) (q (q (w 0x1ad435882770f1d 0xe261c4922a9a63 0x15426a4d2391295 0x291c90f847f230a) (w 0x11943e382cf05a2 0x4dc01d80390c0a 0xb3c67c911c85a3 0x323c2a8c7c7175a)) (q (w 0x34c26b8ca570b92 0x154467c91191806 0x1f1c5c882cf148e 0x293c3028b85175a) (w 0x15443428c108aa3 0x323c16845518c0a 0x120c2c08591173e 0x35c43028a4b0aa2))))) (q (q (q (q (w 0x3a4476042d1826e 0x33e422584e50c36 0x154685f8fa1001e 0x3e6c6b88f970712) (w 0x4dc1688d35191e 0x2e1462e8550970b 0x34d47cb8f9b191e 0xb4609b8d7105a2)) (q (w 0xd7c2a8c8231559 0x287623f8a1c970b 0x38c9168c67071d 0x1ac43ba8c6d044e) (w 0x3e8409b86d10d6a 0x2af46274b9f9bca 0x2b721c4cd350712 0x171c2e480e31ba6))) (q (q (w 0x13cc27587b4957b 0x374359861b04de 0x11148b685cf0eea 0xe240078abd173e) (w 0x379469a81370da2 0xa6c3ba84ec973f 0x3ca456e803d08ea 0xe240078abd1f42)) (q (w 0x379469a81370da2 0x2c1c8758b9f105a 0x1b446f28d35191e 0x2e42168c13705a2) (w 0x85c1c84389a37e 0x145c2898b6889db 0x13043be8a749723 0x89c08d8f1a94eb)))) (q (q (q (w 0x17225cfcfa10c36 0xe2452b4c0398ce 0x1cc4388438981ca 0x16341684c118436) (w 0x31760718fa485a3 0x3daa633cbad03a5 0x1ac436c87c7175a 0xec91e85190a3a)) (q (w 0xb426b8c2d1026e 0x9d43594d978c5e 0x9bc3594dd384e6 0x4a341c94de584e2) (w 0x13a2735ca471cbf 0x187401e87e78fce 0x33e2748cd7105a2 0x34c47488dd30f56))) (q (q (w 0x172748cd71026e 0x1914168405d827a 0x2b749078cf89de3 0x35c409b8e911de2) (w 0x3bc667c8adc9d23 0x3f1a2bac57505a1 0x1c5c2e284c314ce 0x299e753877f0442)) (q (w 0x35c416885750c8e 0x2ea41c74575826e 0x1eac007844b0b8a 0x191e09b82d1052a) (w 0xf432384811739 0x27a43f381371ae2 0x1874872873b0346 0x23a2323ce9105a2))))))) (q (q (q (q (q (q (w 0x3e5c38781a30d46 0x17400784c31232 0x191c533803d01c6 0x35c41688e910aea) (w 0x4dc8758137245a 0x15d625b85cc80bb 0x112c323c4f10dad 0x490c2e085c506de)) (q (w 0x15d4525436f826e 0xdbc47d838f149e 0x3c01e8cf9052a 0x4dc16892431de2) (w 0x1746b882d10c8a 0x1474358405da17e 0x2c778436f8a32 0x1eaa28cc6d106de))) (q (q (w 0x1464007803d1ba6 0x17432286d106de 0x42aa28cc13705a2 0x1b441b78519164e) (w 0x176168813700ba 0xf46e987ab1de1 0x4dc28cc2d106de 0x18bc2a784f48aeb)) (q (w 0xd74101849708c2 0x17141df873b034e 0x7341c9838b0b82 0x15d400682cf1f66) (w 0x379456e805d245a 0xb441b7803d1ba6 0x12dc87d41a7826e 0x33e414a844b0b8a)))) (q (q (q (w 0x7360058a1d007a 0x3c0728a450719 0x365c4f481cd148e 0x1cec0d1805d05a2) (w 0x4dc8758137034e 0x69e02e8137170a 0x7361b78a670079 0x299c36c8c672479)) (q (w 0x734533803d19ee 0xb4402e81a719ee 0x29d401e41cd826e 0xb4409b8a67039a) (w 0x191402e81a719ee 0x904113405d85a2 0x1743688518834f 0x2c9c01e41cd826e))) (q (q (w 0x1b441b781cd092f 0x17609b82d100ba 0x1720e6c0371cd5 0x1eaa02ec2d10c8a) (w 0x34bc4f5451984e6 0x17434282d10c3a 0x146435b4575826e 0x39472f87750af2)) (q (w 0x1a243e282d1191e 0x4dc368805d0d0a 0xb4640a805d8aea 0x11fe3c2847f0d61) (w 0x13042598bb1173d 0x295c01e85cf0f0a 0x1747e2800901ca 0x2ec47cd40e5826e))))) (q (q (q (q (w 0x4dc3c2800f143a 0x1747e2803d00ba 0x323c16880e5026e 0x43ac09b82d101ca) (w 0x1e1c5c640e5826e 0xb4634482cf007a 0x39602e864301c9 0x17246018fa12061)) (q (w 0x192401b8e5f0586 0x202c875851981c6 0x495c70e9099102a 0x4dc02e80e50c92) (w 0x2604658896881cb 0x17063bf87168aeb 0x68a2e2d04f11e5 0x2b72323c1370c8e))) (q (q (w 0x2fe2324ca87088a 0x1dfc77346d7869a 0x1f9e40b92568f57 0x20566d28f110e2d) (w 0x2c22474cda50e26 0x112a47dc03d18da 0xca447f4a678f8a 0x460c2b78f2c8653)) (q (w 0x2c2616590ba94eb 0x2692536c77114d9 0x1a1c3e34b2796fe 0x2e364098cd0970b) (w 0x24425cfc44518fd 0x90c1c84bb1829e 0x300e161912f0786 0x1042633c07f191d)))) (q (q (q (w 0x71c35b4cd1829a 0x1f1c85d8c8c9a5f 0x11fc8b64c8d80fe 0xa47cf447f8d0e) (w 0x35c67f384c71f4a 0x24ca6cbd0851209 0x18042bb4de5a126 0x2e860ac8ba09c3b)) (q (w 0x202416487852451 0x369423f4e6b9f8a 0xf223fcfc52306 0x263a50ec687143a) (w 0x258a748c961179e 0x42f2773c92f064a 0x2d5c4e94ef1806e 0x27a2780c9e5134a))) (q (q (w 0x26ba78dd0e52342 0x1f6450089dd16ae 0x3dbe86689e89e7b 0x48ca7cbc6c91349) (w 0x3f1452b80e3230a 0x295e32185c90b8e 0x1e1435192030079 0x172452b8ef1181a)) (q (w 0x1d1c79e46a38c86 0x43942e886bb1012 0x1a8e35186010c86 0x172455e80e305a1) (w 0x287453b8c1c85a3 0x2e4c4b34a578f0a 0xc4c181896912da 0x23c09a81a90842)))))) (q (q (q (q (q (w 0x33e412085810d6a 0x6fc1df90fb0556 0x495c071883d1c1a 0x40142ff860114ae) (w 0xe2464782d10ba2 0x39ac23f8c0d0f0a 0x1a8c32185871f8a 0xb1492c41bf8b06)) (q (w 0x162492e802b0f8e 0x323c54f8481001e 0x369401e8ef30272 0x1e1432185c70b92) (w 0x44fa168cc0d0f0e 0x3cf47b78b1b069e 0x1d1c402883d0ae2 0x190c2ff90050ba2))) (q (q (w 0x161c2c190e5181a 0x6fe0df82d10c02 0x3802168c0e11f49 0x1dc460643038c86) (w 0x190c84c41bf837e 0x278a0dfc1bf08ff 0x1a8e4f089e51472 0x22fa52bce130fd9)) (q (w 0x3fd44f948bf97de 0x8741c54a779326 0x3b0a55ec2cf007a 0x16240434c1d828e) (w 0x42c029876f1dfe 0xdc2e48e1d20f6 0xec32185c71772 0x380641e88048217)))) (q (q (q (w 0x42e32185870216 0x42c706c7791819 0x384e408927a8217 0x2f6e1648bdb170d) (w 0x37f4636827520f6 0x16042c48c0d100a 0xec01b8bb90216 0x190c2e38f550b92)) (q (w 0x47d401e410b837e 0x3d542e485810272 0x42c0df86430b8e 0x387636189a48217) (w 0x2dd2735d0e50fb1 0x17448a24b758a42 0xa7c0cf82049de3 0x42c30089e89e7b))) (q (q (w 0x3dbe08585d12352 0x17443218b612261 0x3dbe7b7810b0c02 0x42c802857108b1) (w 0x122c8064f6f9ede 0x1d1c6064fbf88ce 0x53c3318fbf0d2a 0x266c33c86c30672)) (q (w 0x27744d789fb1236 0x18042e88ef113e6 0x190c7b785890216 0x1d243cc4ef1837e) (w 0x26bc4fd8a010a62 0x43943ec89f313ba 0x18047788b61141a 0x6fc2c3810b0ba2))))) (q (q (q (q (w 0x2022085cd070c86 0x1b0c4d54ef1a426 0x160c0854f6f8d7a 0x3f1e0cf81fe8217) (w 0x27827eac3410615 0x174458f4fe7837e 0x3fd64088cce963f 0x18047858f2d2305)) (q (w 0x40363c188089e17 0x3742818c6430216 0x1cd4149504f90c2 0x1e048f742938c02) (w 0x190c1e58293181a 0x3b12149d0310216 0x21c061909b03fe 0x15dc1558185141e))) (q (q (w 0x93c6d287c71306 0x1a343f883950496 0x2e3c070802d144e 0x171c78584bb01ae) (w 0x42c30085c91c26 0x21e0df864300b2 0x27bc4be8a7712c9 0x2c7c6d185c88187)) (q (w 0x190c2c4897b14ea 0x4e454840d78216 0x61679685c9090a 0xa4c04380d713d1) (w 0x1c2c07085ce810f 0x320476980d7801e 0x42c40482c11306 0x2e3c78543cb8c86)))) (q (q (q (w 0x3a3c01e470b8c02 0x1c2c4f449658216 0x1c2e0858643190e 0x14c445d906f125d) (w 0x274c488885902a6 0x279411587251322 0x25ec55883a70fb2 0x3dbc3ee801d0abe)) (q (w 0x174480281d9134a 0x259401c81850796 0x321c2c48fe70e16 0x6fc81880870526) (w 0x42a0dfc6430216 0xa7c3da43cb9482 0x3cb48c1907a853f 0x6fe1e581be8e17))) (q (q (w 0x17dc149870b0215 0x21a149c643037e 0xa4c070800f190e 0x17dc3218f2d1532) (w 0x21e683810b037e 0x112a085c6e71de9 0x135432d41bf88ea 0x62c3e3429389b6)) (q (w 0x1bec8d889e88797 0x161404346e7a1ca 0x1c2e3b7838a810f 0x1dbe28984451f49) (w 0x3fea4b2c2c705e5 0x2d144b84a0f9d32 0x2642520c979120a 0x244449790e911ae)))))))) (q (q (q (q (q (q (q (w 0xe5446bc9e513a6 0x244459c899094eb 0x72c165831094ef 0x2a661138b868397) (w 0x109a58fc53d0079 0x1b244f74b399d6a 0x1fa25a2cf6f134e 0x26f245fc7ed117e)) (q (w 0x1b6c6974b8fa25a 0x368e04389b69a5f 0x28b2709ce9112f1 0x38744f04a2d850e) (w 0x3b161d78a3c9d23 0x29ec129811307bd 0x44e2118429077e 0x1eaa1efc3991951))) (q (q (w 0x3e8a77ac6850db2 0xe6451d4f0b888a 0x103c11683769edf 0x2c6452743778732) (w 0x15342314b198e16 0x6060c081a488c7 0x2c627f3cbed2509 0x297258cc2c3078e)) (q (w 0x3c5c4f64a5d8ef2 0x3fee4ea89ef13e6 0x40164b183211321 0x21847f388a31c61) (w 0xc044cf83ed08d6 0x25747f682ad1f22 0x119c1968257006e 0x1052718c7490d2a)))) (q (q (q (w 0x76c74384cd145a 0xe54525814f1692 0x3dec5c3890b06d2 0x23c71882fb0146) (w 0x1a5486a84671522 0x1d241c48c6d04ea 0x26f45088c0d065a 0x26ec86989451316)) (q (w 0xdc01d89b51372 0x29745ca910904ae 0x21c3218b191f8a 0x190c7e289e0945b) (w 0x2fc47d85a09693 0x3fb405586e5017a 0x283434a84671522 0xe247e280372182))) (q (q (w 0x1d1c01d86432212 0x2d243218a5d181a 0x274c05192268713 0xb246368311011e) (w 0x2e5451683891012 0x190c01b803b1632 0x28b62f788448713 0x3fb44f492411cd5)) (q (w 0x1a543cc84670a62 0x2c6635e90c121ca 0xdc3a38d351f8a 0x21c8848b49181a) (w 0x27944e983890c86 0x31b413a883d17b6 0xec3218c0d100a 0xe267068389006e))))) (q (q (q (q (w 0x263a5a4c6431f89 0x2f6e4bc896107c6 0x2f405f88fb2311 0x119c54891590156) (w 0x16401b89e11712 0x2014408803b12f6 0x3c2a055cc0d0c86 0x283405548fb8016)) (q (w 0x3d8a055c3891692 0x253c13d81ff0336 0x24547db8c690826 0x3e942428593093e) (w 0x6a40478a9111f6 0x457c49982ff0602 0x2f0c4b382b507c6 0x275c4bf89ed132a))) (q (q (w 0x16401b803b0156 0x190c5a488051022 0xa346d540ab8712 0x3242c98377122e) (w 0x228c47d8fa5090a 0x6dc0478d171522 0x457c3e185750602 0x479433c82b50642)) (q (w 0x26044cb89f712d2 0x2ac4de89d913de 0x204412b8037010e 0xec1c48b49100a) (w 0x349c32d40ab8c86 0x1e741458b371292 0x65423684fb0a0a 0x21a444688a91146)))) (q (q (q (w 0x8340dd88951132 0x24fc64987030e3e 0x129c00d81db20a2 0x28c21685ab090e) (w 0x119c548808f1ae2 0x19e435e86970d2a 0x95c04389b713c2 0x2d24402881100b2)) (q (w 0x1534254874705f6 0x31b47848fa31772 0x190c1c480ab1012 0x42a1bbc03b006e) (w 0x19a424fc5ab20a2 0x119c548808f0146 0x1d1c04390c10d2a 0x27b435e89ed1012))) (q (q (w 0x2d24402881106ee 0x3c247d18bb90a9a 0xe24055880918da 0xdde01d80370c86) (w 0x23c051849f226d 0x283434a84671522 0x27bc4048747010e 0xddc4fb89ef0cf2)) (q (w 0x3c247d1854d1772 0x2044055880918da 0xec3218b49100a 0x3032055c389006e) (w 0x297405583778f06 0x3c5c4c040ab8c86 0x25d44bc898512fe 0x10dc27c84ae893f)))))) (q (q (q (q (q (w 0x1e645c488c90bd6 0x1c6c6e887d91926 0x26e44e089bb1422 0xe9c5164437936a) (w 0x30c45c9920d2072 0x27744b089d71b7a 0x45642338a90895f 0x12bc8608b190d2a)) (q (w 0x10dc01b89e10d7a 0x101c24f85ad0076 0x20243a38fc51c02 0x2ac04386430712) (w 0x3a21bc9e504ae 0x127e01d8d710396 0x3c0408590510dcd 0x3c2c86090e5141a))) (q (q (w 0x3e8c2548bb9093e 0x31b421b90891e12 0x3e744048e010e8e 0x21c05580371f8a) (w 0x2ae321803b0712 0x20221c4c39d1ae9 0x403432180ab0ef2 0xad41c440ab8c86)) (q (w 0x2ae05589e68713 0x190c0438fc5026d 0x3e5c4f340ab8156 0x24ba24fc9e5086f) (w 0x13ee4f284af98fa 0x28d22a6c4531479 0x24222bac6890386 0xa143cd46e7829e)))) (q (q (q (w 0x27c7ea42858e3e 0x1c7c3cd409f8582 0x90c1134779850e 0x23ee34488f29153) (w 0x202440287711079 0x24fe069837e9267 0x3fea508cd490f85 0x28b68608a0d0d2e)) (q (w 0x74a3c4ce8f0f11 0x206c8f64a358306 0x2024738880494bb 0x36f492f8ef69633) (w 0x2e549238da29773 0x2a7c050808f156e 0xf407185cf0ede 0x3ca23b7c6430156))) (q (q (w 0x3e942e4800d1f42 0x21c499803d01c6 0x3e92634c6430156 0xf40718519001a) (w 0x1dbc634878d1036 0x190c0438c0d100a 0x1cd473345198156 0x2f6c180476f9afa)) (q (w 0xaac8b94bdb92c2 0x23c05090330f8e 0xf42408687153e 0x1e3440288110a32) (w 0x2ac60686431d2a 0x252c69c8d8498d3 0x33e4642899112f6 0x2a4406480e10d52))))) (q (q (q (q (w 0xf46348d711f4a 0x1e3440288110a32 0x2ac60686431d2a 0x2fc47848cf881c3) (w 0x38482190671522 0xf46068e950f1a 0x441a070c6430156 0x274c93187991e2e)) (q (w 0x1aa64f290e5086e 0x4e42e485d12261 0x1d1c354847b153e 0x24cc6d19065181a) (w 0x190c055803d01c2 0x206c28c91609267 0x201460689330f1a 0x21c32180ab01c2))) (q (q (w 0x1466321909901c3 0x2752499c35503f9 0x24cc8c94b7d96fa 0x1f1c75b824105a6) (w 0x293c3f081d9232e 0x16ac4bd800b001a 0x3c947aa8485030a 0x2ac3b78059007a)) (q (w 0x21c3218b95100a 0xb4e3828d0a80b3 0x16628c805901c1 0x252c4c8917515d9) (w 0x24ce5e0897b140a 0x24cc7698c8701ad 0x164239859301af 0x2e54055876f007a)))) (q (q (q (w 0x3843218087181a 0x130c05080d680b3 0xf402c8fe9153e 0x30345ca80ab0ede) (w 0x1660708643010e 0xaac4a5839706fd 0x27c06482070f8e 0x16ac4c885cf0e2a)) (q (w 0xb4c5ca8f251eaa 0x2a44043897b100a 0x303401e80590152 0x2ac070876f0a32) (w 0x1a6c4f0409f8c86 0x11cc46a83110352 0x2a45488467013e 0x2ac01e8a0d00b2))) (q (q (w 0x190c07085192356 0xbfa02ccc0d0e8e 0x16458c409fa01e 0x418a06bc64301c2) (w 0x1214169cfa1252e 0x2842c98a91030a 0x16aa0c2d1d7010e 0x44942b3476f810e)) (q (w 0x279485a89111772 0x25ec3de867b0cfa 0x24ce4f0869513d2 0x46c08c923b236d) (w 0x4e42e485d10c36 0x2a7c085800f0976 0x24cc23390951fd2 0x1d1c5068f9d136e))))))) (q (w 0x6143b781ad181a 0x475c28c80d714ba 0x190c7cd80ab007a 0x166070808700b2) (w 0x6bc44d0ad9 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,224854557343762),(11,1008898684031033397),(15,4612194985665400275021),(18,224855228514332),(26,222656339492894),(39,3357690259822614855699),(42,586847658626514359212085313688),(44,9408956493459460046969),(45,126457260343401),(46,1144051209248342203),(50,131407411994782),(51,1144050660432199899),(61,959373384130699413),(67,17114554581),(69,9150157052351189786665),(77,873798943896707223),(79,2089298664070889296646320712728606),(82,5111692164732180307130734076977304),(83,4746608791865785890963264035946580),(85,140202766721199),(97,623994323835375603601286045798),(107,108308070047764),(109,128658297020563),(111,873801142920011931),(114,136903896236219),(115,65300556622939184350563343603536855079),(121,1080933733517140009),(131,18444965493282953677932371859044999196),(133,5030631862445380626379100524970136),(137,77380550681814691621568688),(146,427872753006354440),(147,1270064574820999191),(150,283757564930498568),(153,105563922063512),(155,136904634491092),(165,436900847075696665),(168,15772115107),(169,7121258459103539544200),(177,101167352062115),(189,94569275646117),(191,8855491124150112944236),(192,124806650757285),(198,8670771448846790983843),(200,3136198723248492560392),(201,1139540462862434485),(204,71335294173751263377039523),(209,129758010237125),(211,1053939631262097570),(215,2287648496959042740265),(218,508963939410108451),(223,8523413686633763471555),(229,100617059328150),(230,8633950027638990168218),(235,140204713124059),(239,127006949097630),(240,3837197517698202148902),(241,4464440851153048338457),(243,6166129849513340479509106300059656),(251,842274297536159913),(252,990909029634605204),(253,6044420523312590522178867751460883),(271,1058459173606678686),(282,265743167897608237),(284,508967238012370989),(298,9298240005718479995048),(301,69826572066863),(303,414377899526103065),(305,15101321390),(316,9371999958215322099796),(322,4169459615448221196329),(329,53332622811205),(330,1040455772025512107),(335,72846562344937562890936489),(338,633898146602654634422681567400),(351,1468225710895726663),(360,70730351788226114873450643),(361,5111761502371734968487073197613242),(365,544968543952085028),(382,970579147049810382149361827918),(385,140203236483279),(390,8523224525002509721750),(396,3136194219650543026201),(398,819738699427684393),(404,6198790591647723200536),(428,616558219569349973360910762130),(431,1139547607875936424),(432,481942341645951023),(433,5030565002197725974164590453653668),(438,2231330005192094163826716006998058),(439,1044962122311393487),(443,140203504918703),(446,698225385275562317755575418908),(449,8670987639221694840999),(451,138554573168797),(452,67103463225501895690248247),(464,1139539913106489500),(479,112163139592379),(482,869297544702107805),(485,11946778787),(487,67706967192911531851628696),(495,2292152470063406320357208804802588),(496,1062978719441445059),(506,1765453939111059511),(507,842270998262964375),(514,38084041293694983679098910),(539,136352864542825),(541,3652869704494889885749),(552,1866192156918382974767007470419986),(555,97926828689898649003040776),(556,102816485318804),(561,594281344819616400200514977928),(567,2804229396314603143186),(568,98966449619093),(575,140203505017051),(583,6815166956831374614784073030508569),(586,128106796474565),(587,8892375605648972603550),(588,122059818082454),(589,1008926177526521949),(590,562985691710423069),(591,136355549610089),(592,382838957366747161),(594,9445818460807668277424),(599,136350717059177),(615,1315105519970877477),(628,9372026982010767982686),(630,6936818042713255731354),(637,136355549347945),(638,508966138500866127),(639,8523489359),(643,38387859384773308255117337),(645,131955422748872),(661,3691713013954428159111055041560601),(662,38085258972482823352860702),(666,101167352135719),(667,12396784036264589008972),(672,873797844385079445),(677,14462756321575989264414),(678,210473383425532540429361463324),(680,1139547610426122409),(686,14757800629119163580434),(698,1044962121035882659),(718,633898146159757123072904380568),(720,6715371508047794724962),(722,139103993340097),(724,9445881522748665856181),(728,1342130966160039973),(736,8671010170415783207082),(738,524942193923226597285644402834),(762,37480242601799905119141916),(777,1135030266232520916),(779,77378373745326615895974037),(803,1121524415018467525),(804,8560329705973593170078),(815,725132872629583952),(820,579423646053740665234126618646),(823,574473698252265855907775398024),(833,14905446649199556313122),(848,8634112159975696490590),(849,1080992568865259558),(852,623996742056138886410104848469),(867,1080990367829262441),(869,4464621033074113126441),(870,3136216737648679878681),(875,1121523313090642089),(878,554664542335583869080012292248),(881,1080994218401947820),(883,7379382229958327279649),(884,9445872497955748356261),(889,38387416644891793995292722),(901,67103500542396036436869295),(902,130306356609221),(925,138554573168874),(926,1071985919098437741),(928,8855504637149964837036),(929,138554371817629),(941,279805884750276590171549270063),(946,33854018603831621241389086),(947,252231819259592726),(951,9408956493459459997848),(956,4169459615448221360173),(964,77078319217913732422656174),(965,1080956278068961333),(968,1144046262788341919),(977,954852741670437013),(978,9445651806178696888480),(981,8671014676765800259753),(983,495455339820146730),(988,7084234318181099282482),(1000,846779546229678255),(1011,1148554808875557023),(1024,1153061708514443471),(1034,8781717661403473027242),(1055,3800475159739217780754),(1056,213859441066002),(1057,216058464321554),(1058,22971951976621062603735068),(1059,218257487577106),(1060,220456510832658),(1061,222655534088210),(1062,220457182003228),(1063,224855362748446),(1065,3252489),(1066,27203708975719462916685852),(1067,38388006958741292705030174),(1068,217708402933788),(1069,220457316237342),(1070,222656205258780),(1071,986394981894955163),(1072,213860246470686),(1073,1153027619828244635),(1074,217708537167902),(1075,3186967),(1076,3186983),(1077,3542202753600092225566),(1079,3219733),(1080,3252501),(1082,3186987),(1084,3252503),(1085,2040033),(1086,3186971),(1087,3219739),(1090,999907981410926747),(1094,3219749),(1095,161083554103324),(1097,3219755),(1099,1139547611097424053),(1101,3219787),(1102,314474552046647362073450242092),(1103,1346600480524247074),(1108,1053937981793280162),(1110,3219773),(1111,174277693636636),(1113,8892402627248079167657),(1115,131954281685163),(1116,1139541013624791229),(1117,3252549),(1119,633901773527696444696206721204),(1121,3252551),(1122,8892375605648234561704),(1124,3187019),(1125,463906499706937385),(1130,13020618931),(1131,8855446067261507567676),(1134,8265006138413305036892),(1137,1947346556250576270625600128139292),(1138,1071985919098699949),(1140,1071985917353828522),(1142,4169256927623446454313),(1145,6789217068525479542932),(1146,3136216739298148761625),(1147,112162871140533),(1148,76171182144862936817508547),(1149,69823841733316148160954516),(1150,74962256325246109491724454),(1158,418867204697006109),(1164,120960977551519),(1168,864790092891037781),(1179,1071984267951423590),(1183,5719862355572906663225815178903570),(1193,139654083764327),(1194,76776087785534668120948862),(1202,846777897163325587),(1205,101167352111267),(1217,15772082339),(1238,1744968),(1255,53332622811168),(1261,8781690634857772146863),(1276,129205636882578),(1278,684597726600118325),(1279,33852911673072115048087580),(1285,112161730027669),(1286,136355549855849),(1287,8744752085973725454484),(1288,100067638526034),(1289,6789217068525546659988),(1290,8560329690579088072873),(1291,215509513912350),(1292,2877989338365145890834),(1293,31132717844420014532444178),(1294,8523382158137434161310),(1295,68726725025845),(1296,69826370822199),(1297,106115422920858),(1298,139654084771951),(1299,139104127639708),(1300,69521499237614443184046118),(1301,38387527208270343327563806),(1302,5111781310923889784506370822414374),(1303,2804202360970796040210),(1304,7822239208911122407465),(1305,6789226075724801400985),(1306,819750801170038951),(1307,414377900465627161),(1308,508965588745117734),(1309,216059135492124),(1310,2878034374362090684444),(1311,140203773485214),(1312,554655172902065240907748671536),(1313,8781708649255543390378),(1314,123159530938493),(1315,13020651699),(1316,626468994619286449688080244892),(1317,139101912670395),(1318,9445872506752915439803),(1319,139103053766828),(1320,15772475570),(1321,105565331120222),(1322,3800308533151081578537),(1323,9445872497405590020283),(1324,17114710175),(1325,55617265986631460559954002),(1327,1148557009375445199),(1328,69520614190264056617959496),(1329,140204444623023),(1330,140754468577483),(1331,909835989534924979),(1332,130305752391836),(1333,1153060609002791125),(1334,1148554810352263390),(1335,1085496718316355754),(1336,132507192058014),(1337,1121523314097201315),(1338,8855446067262916984984),(1339,864774697849176144),(1340,2711877),(1341,112163139592373),(1342,562982392772861988),(1343,1153060608667033781),(1344,1148557009039663285),(1345,1121528264248836264),(1346,1040455772226789542),(1347,1044962122311262411),(1348,1121528813937238197),(1349,1148557009039884481),(1350,4058752127208774033481),(1351,68725987041340),(1352,140202431004822),(1353,9298226489421435977884),(1354,139101912703165),(1355,140204713124081),(1356,70729097265501268822294690),(1357,2398355985198288879658),(1358,77380144655277889508679840),(1359,120409812099222),(1360,106115154485398),(1361,69825498669118),(1362,1153058409375342773),(1363,139104395894977),(1364,140754603090151),(1365,136905372475561),(1366,1153058409308233897),(1367,842274297670394025),(1368,68725651284027),(1369,136901480063126),(1370,102816686727318),(1371,139100771754138),(1372,9445818439364708212896),(1373,1139516821147672730),(1374,927844889882026142),(1375,1148526768912973971),(1376,8523472958),(1377,572015983460925478),(1378,69826572509246),(1379,1153060609002537121),(1380,69825498570784),(1381,1148547113166889161),(1382,1153061707843354831),(1383,140754603008207),(1384,103366643867802),(1385,8781695141208057634985),(1386,139104396091548),(1387,77380587593332631518388400),(1388,69825901346895),(1389,1153060607593291957),(1390,8560329705973794521246),(1391,252231819259576340),(1392,8781713157803040268458),(1393,508960090515644448),(1394,562984042241630234),(1395,8892199941622327484576),(1396,869297544769216676),(1397,7121289990348647768224),(1399,9445818439364506886304),(1400,23576414949485369715179550),(1401,69825297129527),(1402,12483723315),(1403,828762948695810071),(1404,1071985919501590726),(1405,436900847075991583),(1406,1071984270166999079),(1407,1071984270165958695),(1408,69826370871351),(1409,8523224525002509672598),(1410,69823804902848700724215863),(1411,1085495069049110735),(1412,15503646883),(1413,70124818809618394554597512),(1414,71939646596776409353797790),(1415,9334921797192333541524),(1416,2693476858882863341588),(1417,2693463348083981230100),(1418,1139547610761879745),(1419,1153060607593291933),(1420,77078319276467674739884224),(1421,131954818482281),(1422,2039904),(1423,1085482422651699358),(1424,113261980008599),(1425,1067481769648562348),(1426,869295345343209638),(1427,900782054391398492),(1428,70126220762173494508462216),(1429,70126220802705891154796680),(1430,819753549076562071),(1431,1153060609002741948),(1432,32342123319906909152313362),(1433,68725651284021),(1434,213310356422684),(1435,544971292999589924),(1436,633893008114343298655744934040),(1437,265743167897444377),(1438,572015983460884535),(1439,817073675336435017756311044138),(1440,544969643463712790),(1441,292764765124861984),(1442,1080990367828877417),(1443,30830043577578349324943378),(1444,140203236483247),(1445,1139547611097522360),(1446,27808430139939960274649122),(1447,2576106208444534757723646439161880),(1448,77378373745326066475860128),(1449,572015983528304678),(1450,4169450606599229481008),(1451,4169459615997977436233),(1452,1121499673590669476),(1453,292766415130648598),(1454,572015983528304710),(1455,1053968769662468258),(1456,140203907596481),(1457,140204712927454),(1458,554657590975218587414949781576),(1459,1044962120432017571),(1460,1071983718196240547),(1461,1153058409375244457),(1462,124806852034710),(1463,140754602025055),(1464,69826572542046),(1465,596755109204247378553447342240),(1466,8892393620595224207441),(1467,4169459615997977174057),(1468,436900847075991577),(1469,12684599388),(1470,69521499633979594676437088),(1471,508960090515800137),(1472,4058752127208773836841),(1473,3136198723250170396697),(1474,15503745202),(1475,103366643867818),(1476,508965588745117766),(1477,103366643851418),(1478,1148554810352263352),(1479,8855446078258770772049),(1480,1040445327000658083),(1481,68727060914268),(1482,140204712902849),(1483,69826370871355),(1484,72846488535439421625344175),(1485,8781695141208057520291),(1486,15168192699),(1487,1071984270166810819),(1488,7121289985950198522009),(1489,8523395668385687912600),(1490,58639839042330630196314265),(1491,8117553791813754970268),(1492,12684599404),(1493,14899789847),(1494,15168135351),(1495,594261999349702990724350877720),(1496,83569393803297),(1497,270248416993779748),(1498,2039892),(1499,846779545692692634),(1500,1747465382480486459),(1501,990912328102289565),(1502,140754602803374),(1503,9372026982012914884704),(1504,102266796671027),(1505,8633941017688204460089),(1506,140202699505838),(1507,77380661380308926557708457),(1508,1153058409979224233),(1509,140754603090095),(1510,441402796966109239),(1511,292766415130648614),(1512,39881586514533944129425902679016398946),(1513,869295345343127705),(1514,64079857656643871470452882),(1515,4612194984016065863753),(1516,923343489412317364),(1517,554655172902200368687644819478),(1518,4685909894469723365401),(1519,4685909893919564898329),(1520,139103322218668),(1521,139103053717676),(1522,554657590089229868143734865940),(1523,68725987065885),(1524,9445872488058130366619),(1525,1153060607727730907),(1526,4169459615448221458505),(1527,131957302050973),(1528,127005875265686),(1529,864793395251372126),(1530,864791192536989755),(1531,571990141984759834),(1532,1040432681274720425),(1533,167680758104094),(1534,72846562326919315621159088),(1535,8670987641972017627331),(1536,1008910231185637528),(1537,7527113854721228750996),(1538,70125077064037075755761816),(1539,616564265563520617660997206168),(1540,68010268694086051935019158),(1541,123156108107928),(1542,17114710235),(1543,70124486750212318741995656),(1544,8892402629447102455981),(1545,67706967188409582498308248),(1546,129205234262179),(1547,69826371133531),(1548,69826169856094),(1549,495453140528062499),(1550,279803768207655981692475416604),(1551,68726725288027),(1552,103366643736739),(1553,12080996517),(1554,1153060608667033787),(1555,1058449279075893423),(1556,13288783967),(1557,9371954901326583201944),(1558,8191246112243277250598),(1559,981901275388715101),(1560,68727060914236),(1561,873801694353571999),(1562,3431364644477501587485),(1563,4611938249146934468633),(1564,69825498431519),(1565,69825498374175),(1566,499930348655099951),(1567,77379554418017075207798958),(1568,68725651185693),(1569,68725986730013),(1570,88517196349520),(1571,17181958369),(1572,1067481766225600674),(1573,1058449279075893421),(1574,2213861519564692922413),(1575,132507057873052),(1576,1058458075168858268),(1577,132507192090782),(1578,9445818439364976697504),(1579,524944611811520584873264242713),(1580,1004406083547447455),(1581,106663500783767),(1582,70730351788226114873680031),(1583,9445818463007429746864),(1584,77378373745326615895974041),(1585,1153060609002922172),(1586,77380587593311189900656816),(1587,1040456322788008085),(1589,1040437629345521833),(1590,131405465313438),(1591,756674562896650293),(1592,119855156830301),(1593,123159933067357),(1594,131957099831405),(1595,819747501359243321),(1596,6936804533563573993620),(1597,103366442524835),(1599,1071984270166769859),(1600,15772180658),(1601,9482711950605160300746),(1603,15772065955),(1604,69825297080375),(1605,127008828309650),(1606,1040448624059105429),(1607,15504007314),(1608,77378373745328265700458671),(1609,508966138702258250),(1610,8855491097757471195195),(1611,864774695164502069),(1612,1017936125225369795),(1613,71939757146614470708412578),(1614,8892402629447102578844),(1615,8892402629444485013660),(1616,9187519004479382216873),(1617,4464440855001540362265),(1618,819747501359702073),(1619,7859182271295569412253),(1620,34155733437280435375947804),(1621,279803768318201326599965736985),(1622,130857655820451),(1623,17114587310),(1624,279255616248537126),(1625,100064081723451),(1626,4686035980413936533557),(1627,105565599555647),(1628,594275299009809601196945211448),(1629,864790095776915513),(1630,279803768797816672516346986524),(1631,32039412254177979615526942),(1632,15168102547),(1633,508960090515800141),(1634,22971951954095916701679640),(1635,9445872500703588040899),(1636,8486331036854822174870),(1637,153387106943006),(1638,53881573171253),(1639,1153060608600088769),(1640,3578961118364319547421),(1641,124806919282838),(1642,9371810782839703584831),(1643,38386272807148185243189276),(1644,4685981958660092715049),(1645,1008921229187940551),(1646,571989592027619350),(1647,126452360945775),(1648,8265136760400524181693),(1649,8855491107651666583633),(1650,4685954937063872061481),(1651,4169401045560368373785),(1652,292766964684890131),(1653,101167352135833),(1654,4464621008333893500969),(1655,29017208394613598349262876),(1656,563003286044123209),(1657,436900847008981065),(1658,117269383594357727250710556),(1659,1139547610694770881),(1660,127006948999314),(1661,53882177216562),(1662,58829979541554),(1663,29319144643054283937488918),(1664,14499483147946537852953),(1665,109962438058089),(1666,119855291048031),(1667,1745016),(1668,70730425489613121574019180),(1670,1153060608600088764),(1671,69825297129531),(1672,218259165700130),(1673,2039832),(1674,4464404833902310891568),(1675,213860716535842),(1676,436899197338689561),(1677,131956831412335),(1678,572019281995718711),(1679,1744920),(1680,737844302235972945069583220773),(1681,8855473106448706035808),(1682,544967994061987881),(1683,1769967986112372780),(1684,21103583724320458166969515725975396370),(1685,128657827389637),(1686,1153060608599883932),(1687,8781690621113876734121),(1688,628946084140271246017618886854),(1689,3837283095438514528281),(1690,1135029166586421395),(1691,31434764786843090300485657),(1693,3136239257296285614109),(1694,382838407678042141),(1695,3578961116714783645727),(1696,106664977424546),(1697,4612194985665399988265),(1698,2039880),(1699,102266125508775),(1700,12215287859),(1701,626470505776470891033460605081),(1702,109958746873937),(1703,131957099847791),(1704,105557210390581),(1705,106664977424553),(1706,8855473088856519852091),(1707,69825498677327),(1708,4132561623149539852316),(1709,3136216737648679919641),(1710,50583239565331),(1711,2251540603391880423469506143387666),(1712,1342132618984276011),(1713,1252017190694215701),(1714,1967604204936899590316472741904412),(1715,216059739791394),(1716,10182981076687983411221),(1717,1144037462735388731),(1718,45084607799346),(1719,436900845263757333),(1721,50583642480708),(1723,4169459613798484254789),(1724,8634085102639039438944),(1725,71334925378498971968291012),(1727,1085496718316552393),(1728,3136239257294674796552),(1729,8855473082259450224692),(1730,292768064599400474),(1731,563003285439995957),(1732,9187518980837935972488),(1733,9445746381770938843289),(1734,1008922877649961085),(1735,1008875041712463925),(1736,4686035994707587719221),(1737,29319255323512129057988617),(1738,90069069184355891866329122),(1739,7084387493900917923864),(1740,1801489334609272867),(1741,77380144857966262831554733),(1742,423388948615307290),(1743,22972025781609006702493714),(1744,1541626556098776884667132072394770),(1746,13624737989),(1747,495453140527947811),(1748,29017651170518961221894172),(1750,3578961118363514118169),(1751,2804103279580172009500),(1752,106664910143639),(1753,23576414872910430543773720),(1754,954831846989324341),(1755,68727060471853),(1756,589848),(1757,981853444753547317),(1759,37782510824075525962006553),(1760,123159329726664),(1761,38388006895683750760767516),(1762,986394981894971547),(1763,1765480878152605755),(1764,562984042241605677),(1765,68725651234845),(1766,68725986779165),(1767,68727060832333),(1768,1747465382480584763),(1769,1044962122311000235),(1770,544964694721716244),(1771,4169256928723025199151),(1772,409874300838453321),(1773,58830784970802),(1774,15101141076),(1775,1139534415615500477),(1776,83419239239165634297397269),(1777,572025879736836155),(1778,4746499831681866260926254182637633),(1779,69826572148783),(1780,3136275284443231682585),(1781,5608193044511761702944),(1782,69826371084367),(1783,1843224),(1784,1843284),(1785,8892389116999288766630),(1786,69825901322319),(1787,252231819058339862),(1788,1765463286167887918),(1789,1765463285496799278),(1790,100065961246871),(1791,17114603713),(1793,17114652879),(1794,869297544567750809),(1795,106665581404329),(1796,28714792440736857998065692),(1797,136901480063142),(1799,990912328102273181),(1800,3579078224600491270169),(1801,67706930285913130943316006),(1802,139101912670389),(1803,7859159753297432559769),(1804,153824911901540238392472745097629421240338),(1805,581901641568073349944506171554),(1806,109959283810407),(1807,436899746759057433),(1808,9335137999664885547210),(1809,4685981960860727042096),(1810,72846340790327503502999688),(1811,7869852254105493727559988155752473),(1812,9298023806542851833880),(1813,8892393622247847714991),(1814,571987942693027887),(1815,824254950418882710),(1817,68726724976693),(1818,1139534415548391612),(1819,140754602959067),(1820,8781690616714286678185),(1821,69826572460111),(1822,279807698175895011507852288063),(1823,4464494904794943995929),(1824,69825498406943),(1825,1080995314088116392),(1826,869297544567865514),(1827,9334921795542864658580),(1828,1139516821147631786),(1829,140203907621057),(1830,79791760677935710749245460),(1831,8486502190135484366998),(1832,22971952030670855738851356),(1833,68726725189709),(1834,465521978620982868001753358418),(1835,4685725226541284319257),(1836,698225990808482368784529850389),(1837,571987942693027871),(1838,1751970081485447198),(1839,8633918497494601580698),(1840,7084369478402897322069),(1841,4685905389768638054430),(1842,69826572542014),(1844,1058448728716075162),(1845,1135039063197196380),(1846,71335294362929935181734050),(1847,4058752127208774164559),(1849,292768064398008357),(1850,2398355983549021437997),(1851,4169459613248728408112),(1852,34156213156237182746763305),(1853,68725584338964),(1854,68725584339004),(1855,1139513522209980564),(1856,210472778962622732014591377426),(1857,140204713058539),(1858,292766964886396967),(1860,106115422937241),(1861,140203907686622),(1862,8523096095),(1863,140203504918735),(1864,126457259958377),(1865,218259971137554),(1866,140204713058526),(1867,828761849185181853),(1868,15906611389),(1869,3579051192005664382998),(1870,77380144857966264442429647),(1871,8892402629997260054577),(1872,69826169856062),(1873,100617260679327),(1874,140754603040999),(1875,1062978720179380399),(1876,101167352135839),(1877,869295344739205270),(1878,1148557009039925468),(1879,1071985919434211494),(1880,75262569062031781549850772),(1881,56826302738956096959217826),(1882,1008927823371681944),(1883,102266259726501),(1884,1139543212715417820),(1885,9408979025202566103221),(1886,1080969476370210990),(1887,130305551278274),(1888,121508585619613),(1889,34155032438498081972142108),(1890,309508586679025420711510655004),(1891,436900846606229533),(1892,571992890495377446),(1893,4132561623149070090268),(1894,76171071441878296795906217),(1895,5111756551216446610158013136617644),(1896,1765480877078749217),(1897,129207784456373),(1898,13020602547),(1899,29319956425899265936031800),(1900,37782510959185164251922488),(1901,1148554809680863401),(1902,140754603008175),(1903,140204712976577),(1904,2535541389237231457416395994005534),(1905,9445818439364976771245),(1906,75264524520494633602973855),(1907,100066833408057),(1908,1153060608600146101),(1909,1153060609002799291),(1910,139104395993275),(1911,1085494518890488010),(1912,9408920470160737550495),(1913,120960977199251),(1914,1121525515335098537),(1916,918837140670292132),(1917,68726725288013),(1918,954870333856481429),(1919,139100771754154),(1921,77380144857966264442167465),(1922,7084364974251701674038),(1923,58337607600932823848231072),(1926,76170591731939744937361480),(1927,6936818044912346136743),(1928,130307363242181),(1929,128651384201310),(1930,4169459615997910327369),(1932,68726725288021),(1933,1135039063197745338),(1934,1049439330438029462),(1935,1148557008301629628),(1936,490928097672495149),(1937,1139543211641413813),(1938,1035952722691031239),(1939,436900847075713049),(1941,614090803816416128958354473145),(1942,1058467972988494019),(1943,68726725025851),(1944,69825901084719),(1945,1040437629077045417),(1946,3136216739298148646937),(1947,69826572116015),(1948,1071985919097937995),(1949,589330491430234693269357027410),(1950,72846340749793457857699976),(1951,4464404833902042333206),(1952,562996688169050185),(1953,68725181423645),(1954,68725181521949),(1955,837759151493054619),(1956,1153060609002799285),(1957,29017651170518961221894165),(1958,76472712537900308336287896),(1959,8117526770766685905051),(1960,572019282062999599),(1961,1153060609002922204),(1962,126457461932231),(1963,572010485097439287),(1964,59929893904416),(1965,490928097269751840),(1966,878300893853974677),(1967,1121525512113922216),(1968,1148557007965921461),(1970,8781713157805590405283),(1971,1139540462862295221),(1972,11476992165),(1973,819753550150434983),(1974,69825901371471),(1975,14499483151245609754652),(1976,878304192523108507),(1977,7822248250201748045976),(1978,54432000286740),(1979,810737553594581141),(1980,100617462005913),(1981,102816686727334),(1982,563003286044237904),(1983,572025878663094352),(1984,126456052408487),(1985,563003285842698299),(1986,571989592027619366),(1987,869295345544609958),(1988,1153060607593291963),(1989,572010485298888735),(1990,869295345141883030),(1991,1148547113099509926),(1992,4464607518428148195369),(1993,140754603040943),(1994,140754603040975),(1996,1747420847360221218),(1997,9298167941526634266821),(1999,102265051635863),(2000,1135030266232471725),(2003,106664641708181),(2004,2576143350272859847990536810676254),(2005,986386185600532627),(2006,70126220762172394527023240),(2007,932356736383549611),(2008,869295345343258793),(2009,8523323606392395554974),(2010,106663500832919),(2012,72544035543945052127821936),(2013,77380144848943669944123561),(2014,4169459615997977436239),(2015,67098371689953669362745369),(2016,8670888555082895777973),(2017,68726725238869),(2018,140203236507823),(2019,70124376051731828506411144),(2020,562999986905235482),(2021,9187550532427431878822),(2022,8892389092256921264297),(2023,1139516820879220884),(2024,3800470672084522426409),(2025,1153058409375260853),(2027,1153060608599826522),(2028,140754603090155),(2029,71335294344902343740719266),(2030,8634085149369223168093),(2031,8892393622246505341086),(2032,1076460377775333538),(2033,9408839380075791401135),(2034,819742003801809045),(2037,9408915959963302092986),(2038,8191259701116008644754),(2039,9335124487216131555484),(2040,4612194960923368554551),(2041,1067454278904684692),(2042,1148557008972718273),(2043,8634112159975964926046),(2044,130306423758996),(2046,9445872475962764271764),(2047,17114734817),(2048,100617260703897),(2049,8486367065098930667583),(2050,105565331071033),(2051,9335137999664885350570),(2052,8855446071661164691550),(2053,8265096208206829166646),(2054,140203504943279),(2055,31132976175410885589000222),(2056,32946032777861764011687964),(2057,126455112474729),(2058,846779546229645475),(2059,76472601789873624123146395),(2060,38387527320874626991898654),(2061,1148557009375428795),(2062,1139532216055341243),(2063,481941790480883765),(2064,1148557009039925461),(2065,69826572410959),(2066,6936804533563976655011),(2067,4169401045560502591513),(2068,1139547610694721729),(2069,1153060608667197621),(2070,69519986829782577312145461),(2071,1148557009375371445),(2074,17114833121),(2075,1139539910891815085),(2076,508965588677615657),(2077,7527140876319328665753),(2078,71939794188730202393526444),(2079,56826302738952798155849876),(2080,140201021522070),(2082,1040432681274720431),(2083,1071983718397452454),(2084,1080961229026295973),(2085,71939646596776409353871518),(2086,4464440851152175808532),(2087,37783101264009868836454430),(2088,100617462079657),(2089,140203504943311),(2090,594281343638898662748470952072),(2091,995412076083191954),(2092,2292152470063406320357208804917278),(2093,1252030385236402197),(2094,8523395661787611512982),(2095,1040432131384615062),(2096,127005875413161),(2098,1148550411634589889),(2099,9408915964908688171167),(2100,122059079737491),(2101,8523265057399156056214),(2102,1071983720075387046),(2104,8892371083904719020190),(2106,9371954865034578108441),(2107,140203236516023),(2108,17114652855),(2110,828762947891486873),(2111,1148525119041421462),(2112,8523301092793580413097),(2113,824256600089108630),(2115,9372026979811342073950),(2116,106115154362521),(2117,140203236507831),(2118,8338797618860748210339),(2119,122059079491731),(2120,6936804533563641110676),(2121,36574175493945281862967337),(2123,8707921672961711882405),(2124,140203505017054),(2126,1153060609002479789),(2127,633893007081303109781094121628),(2128,72846303896839356083912840),(2129,9445602261084432310432),(2130,481942341645885481),(2131,3579082712253777256456),(2132,3136320327037581959197),(2134,32946217245302501107204124),(2135,2089281327771814245127791571091474),(2136,29017651170518961557438492),(2137,1139540462862434491),(2138,123159530414173),(2139,524943402849046212464709173394),(2140,628950013665729859171968057531),(2141,15503605923),(2144,15705358435),(2145,9187325324955051434148),(2147,128658296529007),(2148,128658296528958),(2149,7859182273494592667801),(2150,8855491099960051474524),(2151,7121289989799294681252),(2152,918840439138066596),(2154,495454789863006246),(2155,1144037463138140328),(2156,1008908582387703861),(2157,17046421566),(2158,72846562344933714600403120),(2159,128651384119358),(2160,810731500172943415),(2161,68311909709049317496742046),(2162,138554573144173),(2163,1144019870682701883),(2166,98964435640381),(2167,105565196886077),(2168,1148554809747972280),(2169,9372026984762365960366),(2170,131957099831356),(2171,14967070894),(2172,102265185853589),(2173,918840439406411930),(2174,7121267470700773654676),(2175,1040440927611838622),(2176,414377900465627165),(2177,986394983572717723),(2181,959373385405841557),(2182,100067638714425),(2183,106663500767381),(2184,9371765743541136859193),(2186,7158165463548002844821),(2187,562982392571445274),(2190,1121518366294982811),(2191,7527140876319328600212),(2192,8855473085557985108026),(2193,77379554490089513994952861),(2195,17114603741),(2196,100065759666233),(2197,14966317166),(2199,918837140468826260),(2201,140202833617055),(2202,1071985367463542883),(2204,8781690634857772146857),(2205,7121289989799294681236),(2206,7158138430403755819156),(2208,7527140876319328641172),(2210,105565599539292),(2211,864793395117138012),(2212,124257834541218),(2213,102266662002780),(2214,633898146602654643219580125360),(2215,76170591776986187913601178),(2216,824258248953856148),(2217,995395035397914781),(2218,4464494904795346673689),(2221,123709890977964),(2222,9371954898027645567102),(2223,4464575970687882510377),(2225,9372026984762097524910),(2227,71335294173757310892351652),(2228,8523409194028849610910),(2229,8707921672961711890605),(2231,71939388288306286689861830),(2232,1080992568865448047),(2234,105565600006207),(2235,8892344065607301767337),(2236,15168102581),(2237,9408924974858399916207),(2238,8633941019887630368831),(2239,69521499633979590984949856),(2240,116558635663509),(2243,102266796236894),(2245,128658296528990),(2247,122608030015637),(2248,7822257256847622438975),(2250,990912328102264981),(2252,8781713157804248031390),(2253,139104395993269),(2254,633893008114343298656080625822),(2255,7084387493899240202298),(2256,105565599539308),(2257,15503630499),(2258,68725651185709),(2259,138553499222109),(2260,105565196886108),(2262,6936804533563976687785),(2263,9408879933363896836265),(2265,129208120000693),(2266,8855301948775836131449),(2268,436895898602479645),(2269,106665245892762),(2270,8634031051746929598548),(2272,68310876637340193592213667),(2273,138551351525468),(2274,8855473085561676226654),(2275,102263104979009),(2276,1058448727709048926),(2277,102266796236910),(2278,139650460467310),(2279,819738703185780789),(2282,959372836052836505),(2284,8855491099960185708638),(2285,5030513005693503166717893411012756),(2286,12214296627),(2287,9408974513905283481787),(2288,123709823869130),(2289,46734747664413),(2290,8855301946572114747451),(2291,77379517465979383048380571),(2292,382851052867067929),(2293,70427050282542497671733408),(2296,5719862355572906663225815044677650),(2297,4169459615997977174063),(2299,436900846270685215),(2300,846777347407683748),(2301,436900846605934617),(2302,71335294196275858717909156),(2303,1013409982320926866),(2304,7121289990348513550496),(2306,8486367067297953923135),(2307,9298167936026860560442),(2308,106663500800151),(2309,671067132951470102),(2312,7379562422875380580415),(2313,1080995317913796767),(2314,927842140230459543),(2315,896286152016592999),(2316,1058463023441027221),(2317,1121496924677275796),(2318,1053968768856743995),(2319,8818561594561559543954),(2321,8523224523902998085780),(2322,628946084214071732561583390922),(2325,8707921675710759395486),(2326,15168135349),(2327,9187478468234713809078),(2328,105565331120191),(2330,1144042963649167542),(2333,7121289988698977624212),(2338,846777347407716521),(2341,1067459227109703853),(2342,138554573144124),(2343,1080992568865447998),(2344,918840439406518426),(2345,810731503931039785),(2346,562984042241630250),(2349,105561236906037),(2350,1076488967493869762),(2352,8855274924975357558894),(2353,594281949282472113186041315432),(2354,7822284280644410130516),(2355,990909029164687507),(2356,756688308402659385),(2357,105565196853305),(2359,314474552489445781036144640044),(2360,1787985683558973458),(2361,9445872506202152771771),(2362,680074332206211092),(2363,737845512822170671365331714087),(2364,141302345457866),(2367,139653682085999),(2369,9372067508909856211124),(2370,18777576763039185889032050067512737820),(2371,596758434229893701691321483425),(2372,79792941377660964045127704),(2373,4169256925424154697760),(2375,873799495062012066),(2378,9371810764144247578657),(2379,1135039063399309484),(2382,1148554810351853737),(2383,2804229396314603225116),(2384,3136198723248962347016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2444153 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x24ba070ce0300b1 0x6a405e80bf20aa 0x278434b8a911702 0x2ac60687470a36) (w 0x28343728b952182 0x1643218a5f01c2 0x3fb205ec59312c6 0x2f43b7847701b6)) (q (w 0x38402c80390c86 0x2fe7f58c0c817b 0x2f602c8643017a 0x11b4460889b167d) (w 0x10b433489e10d2a 0x121c10382170d1e 0x2245c38bad08b2 0x1f9404780a30b56))) (q (q (w 0x2a4455f8a4f0c0e 0x1d1c28b851b0b8e 0x2ac2d68809100a 0x297c506808709ee) (w 0x2e5407090c100b2 0x190c05f8643017a 0x2f602c8e8f00b2 0x61602c851b1819)) (q (w 0x1d1c3bb86a9136d 0x21c06d8fed181a 0x38405e80590072 0x1647478643030a) (w 0x28b40d48b2481b7 0x1d1c16489b70216 0x186c2d584ef1012 0x173c54880dd0146)))) (q (q (q (w 0x146c288883d0b8e 0x201470187770a2e 0x190c06d87891012 0x21c05e80590156) (w 0x190c05f8058817b 0x3a8a02cc9e7017a 0x75c02c40bda0ce 0x2ac181803c817f)) (q (w 0x2ae0438059026e 0x270206dd15306b1 0x1b645b540a7814e 0x1f9c0728f1a81c3) (w 0x2ac4048771017e 0x21c02c81370c86 0x190c04381372132 0xe54385405980b2))) (q (q (w 0x18cc5c98c310ba2 0x47fc548408780b2 0x1af45c440ab80b2 0x27ec4f98a01017f) (w 0x264c50f894c8217 0x6141618086830b 0x2ac233810b0e36 0x18cc7e280371a6a)) (q (w 0x16440c881d101e 0x34d40558467017e 0x1644078633006e 0x19e45068694810f) (w 0x30343a3808713de 0xdc69a80ab08ce 0x206440786331f8a 0x430434a408780b2))))) (q (q (q (q (w 0x21c4fb89ed0d7a 0x30343a380ab08ce 0xdc3198fc51a6a 0x21e02c880f1032) (w 0x26044cb838912d1 0x162055c0590c66 0x1c6c061867917a2 0x26048f280aa817f)) (q (w 0x26545e18ff08157 0x2ac05f897f12ce 0x206404389e91692 0x21e02c880f103a) (w 0x2e1c055c3952499 0x21c319880904ea 0x3c6c02c8819101e 0x164407881d1032))) (q (q (w 0x18cc33685c8810f 0x21c4f340bf80b2 0xbfa043c059188e 0x4782061c7c315fe) (w 0x42e4048517224e 0x2d8a0c2ce3700b1 0x6b64f480590c66 0x241a0ebc7251ca5)) (q (w 0x42a181c9250676 0x38c01e80590c66 0x3c6a043c087017e 0x16440e88190faa) (w 0x2162043c1ad010e 0x61205fc7210e46 0x44cc01e4087810e 0x6b623f80868217)))) (q (q (q (w 0x162c3368f2d0909 0xe2602c86331522 0x46d41908b5b1309 0x203c8ef8389011e) (w 0x264402c8819103a 0x2ac223bc059103a 0x18cc09c85c90ba2 0xddc01e447f80b2)) (q (w 0x25b44ac895708fe 0x203c8ef838908ee 0x21c0d68059103a 0x42645908388835b) (w 0x6b402c8633201a 0x49e402c41ad810e 0x61404381ad0982 0x29c4de408793ce))) (q (q (w 0x1642c68086814f 0x187478989eb00b3 0x484180408793ca 0x15e469841858246) (w 0x12120d6c0590c82 0x4fa1bbc7810ef6 0x1f1489c43898ffe 0x214128802c88ef)) (q (w 0x11fe16182f31df2 0x28ba28cc60b1c29 0x1f0a319c0450202 0xf946d646438ab6) (w 0x126c4f4466984fa 0x29ec848802c8d53 0x11e429c84a68e17 0x71c14b820288f3)))))) (q (q (q (q (q (w 0x29ec900802c8a73 0xb141e890b68edf 0x16403347898336 0x1f9e279861480cf) (w 0x131a1c1cd470705 0x28948e64933950e 0x27ee36c87d29383 0x1f0a502ce992055)) (q (w 0xac439486818d02 0x297633f8728945b 0x252c4e38d1913a5 0x271c2e989d294bf) (w 0x10bc2364a91936e 0x52e2ec814a957f 0x2bb6234846b1431 0xb257fc1c91509))) (q (q (w 0xb3c2764b49a35a 0x2d8e1f7896289db 0x2f0e5fa919f0ff1 0x1f1a5e8ca4b2375) (w 0x18845bf4bf58d5a 0x2584310895e981b 0x11ac3a8869a92bf 0x17744c54c478366)) (q (w 0x17744db4c699336 0x321673d89e898fb 0x335666a90e7233d 0x27a42f38c571215) (w 0x2c742c68595240e 0x315e3688a8901ca 0xc7429585911e19 0x24e44cd8a09130a)))) (q (q (q (w 0x39462b8e29228a 0x1b44544858d0b2a 0x3d5c4e3431d963a 0x2a24295c99112c6) (w 0x2c7418e89eb0da2 0x27ac310865c863b 0x274c48889c7029e 0x16542c68a891322)) (q (w 0x261618e88970da2 0x16440985a90d51 0x225c54845a98ba2 0x161c2c685a9063a) (w 0x225e805896c8b53 0x323c2418ef30079 0x80c7e586b70532 0x6a417f42998da2))) (q (q (w 0xc7c3fc87470532 0x174448d899b1412 0x33542ca8591003a 0x481c15a929d1512) (w 0x161c44b86a901ca 0x16a41ab8b4b0da2 0x16342c390b50b1a 0xc342bd85c88533)) (q (w 0x23cc02885c48b53 0x2d2c2c691a68b8b 0xa662c382990686 0x2644479cbb10cb9) (w 0x1b4454482990b2a 0x342e342922c98af 0x27aa62bcc571639 0x18844f54d359a0a))))) (q (q (q (q (w 0x39469a8b1c9a73 0x2e3662b8587171a 0x2e344bd82991561 0x2e363688a891322) (w 0x27a262bc39b1edd 0xc725a5cb4b171a 0xd0c3ea87f30b0e 0x452218ecb4b06ae)) (q (w 0x1644e34b8d9902 0x196a6b8c9eb1a6b 0x1c643d88d758a42 0xa643b88813183e) (w 0x27ac02c89c70da2 0xc744f54d7d863a 0x274c6be861d14da 0x1404258431d8b1a))) (q (q (w 0x10c7e48d9d14db 0x28b44204d7d8006 0x28b62b284dd1aba 0x10c3e186f51f91) (w 0x1ca45168073008a 0x154c2b284dd089e 0x368e00184548deb 0xb5c5168a5d0f85)) (q (w 0x23c437a8da300e6 0x21340128873117a 0x8fc08084dd166a 0x154c73e87d90aca) (w 0x7de1a781f68deb 0xb72516c74f0fed 0xe3252ec7c10666 0x282e47b912f1416)))) (q (q (q (w 0x1b5a6d1cfe10d69 0xd0c4c24dab8582 0x27aa14ccb4b0532 0x174c2c889a5181a) (w 0x36b65f787e6930b 0x36f6358908f191d 0x28404e8497001d 0x270c2f38a08813b)) (q (w 0x211c33e87c29413 0x38361ab8b4a9c03 0x3fba631c82718c5 0x2ff2718c0270436) (w 0x3b8271bc2a30dc2 0xcb465a4e53828a 0x17cc11e8f349ccf 0x236646c84df166a))) (q (q (w 0x1faa154c24d0551 0x39c64078ead0a32 0x1b145c087f522bd 0x1a6a743c7c10f7a) (w 0x3a3e56c87610a0a 0x1f62756c2930ac9 0x343a779c5ef0e42 0x3e545de4ef78c42)) (q (w 0x3c0640b8ef99f26 0x3ac2784cf6905e1 0xb406d811902fa 0xb0c1c5824717c6) (w 0xf1c3f587ed09e6 0x9c08c8eb09e17 0x2e2c0298ffc9e1b 0xb0c0048f0d005a))))))) (q (q (q (q (q (q (w 0xf1c3f587ed09e6 0x2247584f0b9e16 0x36c0be82431e1a 0x1f1c343923481b7) (w 0x85c178800f0686 0x36c5f1821b0486 0x165416183c70716 0x36e785880b1046)) (q (w 0x3bfa10bc085144d 0x9c5054f0d9ed2 0xd5c78683590052 0xd662c382c3078e) (w 0x2fbc1c887070f8d 0xd6417980892302 0xf1c06d8f670b0e 0x3c2c40f85950586))) (q (q (w 0x14c22c8eb081b7 0x2416183c7156e 0x23cc4e9405381b6 0xd668de89bc81b7) (w 0x23ce1cb87b9136d 0x282e3f6860d1a59 0x1fea55cc35b1571 0x201a134c7f704d2)) (q (w 0x34b640c88078c72 0x188461d82691dc1 0x3c2e1a08cea9dc3 0x3401584f11fb5) (w 0x90415344438886 0x3c4e40e8edc9e1b 0x45726f9c6851be5 0x2a542124f17a1b2)))) (q (q (q (w 0x17744e64f1b9052 0x1b546f949cd937e 0x13843874df38392 0x1da4342872f0f6a) (w 0x3ca6278857689c3 0x55c513870b252e 0x1d1279ac34f1fe6 0x3fcc7b1d2971e52)) (q (w 0x326a7b7c6d5069e 0x2e2c163800f097e 0x22e458781092476 0xf43be8f6f144e) (w 0x42636a8f35069e 0x2f8c35c84950aed 0x3d8c7f986850e66 0xd3c7f9877f038e))) (q (q (w 0x7d421044958daa 0x4247b788b905f2 0x1082084c34f092a 0x1df40f48c6d02ae) (w 0x116c21f88150d6a 0xb1c0078eb70aee 0x2c3c17c923b08fe 0x289c45c873317c6)) (q (w 0x4241a78ff30d0a 0x1d143b48ece892b 0x20561a78ff32282 0xbcc8a08e991e51) (w 0x3fe440a48b9869e 0x1a1408487ab092a 0x1abc00e82008213 0x139c767844b037e))))) (q (q (q (q (w 0x125634287ab0056 0x116c016801d1615 0x1c14358481589e2 0x81400e8475037e) (w 0x205424a802d053a 0x1fc342834f001e 0xb140428a270106 0x20ca24ac10905d2)) (q (w 0x44cc36e4b0b8b06 0xf40898b0b2132 0x1a9c0078a67097e 0x7414e8153038e) (w 0x2140418a27005a 0xb1c162834f0212 0x29ec36c86db0daa 0x108c41481648dbb))) (q (q (w 0x1722585c0390842 0x13240438f4d110a 0x54c3538a671616 0x1c2c14e8083003a) (w 0x1cec5f7873f001e 0xb141a78a7b0dba 0x1b6c36a82c70586 0x1b7667c844a810f)) (q (w 0xb14442c7c5001e 0x21c585c4e7058e 0x20c00e8152810f 0x3b3447c81090d4a) (w 0x13c422f86d50e76 0x85c08441538db6 0x2fbc2b9870a8213 0x21c27881530212)))) (q (q (q (w 0x2052043c34f0daa 0x1cfc38582510106 0x4261a784f117de 0x2a1c3c780590991) (w 0x71c23a81bf0d62 0xa7410281fd003a 0x1c2c12880830e7e 0x4245f78b0b0e7e)) (q (w 0x1f14007834f154e 0x21c24a82c7058a 0x1ac43d081128213 0x20c79e801d08ea) (w 0x3c1a7870b005a 0x1d0c16382c50f8a 0x21c24a873b0546 0xba460241538212))) (q (q (w 0x13cc0df85770106 0x1cec151815309ce 0xb143e2800f069e 0x4240438495058e) (w 0x20c174881482a7 0x54c27887430e16 0x21c00784950212 0x21e1a782c5058e)) (q (w 0xd3c6538a7b1691 0x3c0438b848213 0xbcc178807f0336 0x1cea03fc087069e) (w 0x1b54712415394a2 0x20c177801d02a6 0x3c34381bf1172 0x42427884e7069e)))))) (q (q (q (q (q (w 0x7f203fc07f010e 0x1fa0a9c6d50546 0x13c427992672176 0x2a9203fc0870212) (w 0x1a1c36e41fd9046 0xf44178819b001e 0x139c279926700fe 0xd3c043810909e2)) (q (w 0x21e36c81fc80ff 0x7f65f780550e7d 0x1a1401e86491c35 0x1ad40ab8f06842f) (w 0xb1c0078cf9042e 0xbe4179923b0586 0x1eac51383d1069e 0x1d1c8e641578d0a))) (q (q (w 0xb0467c86b108eb 0x1a1440882c50586 0x1f1c513815700fa 0x11ec2d541578d0a) (w 0x41ac4e044958b02 0x46043438b8b221e 0x204403f8b0f0f8e 0xf441a78c7b104e)) (q (w 0xe41b78ba28d4b 0xb1c76a8cf91a62 0x31ec35287c50582 0x20441e8834f02ae) (w 0x1b6c2d54157904e 0x21c03f882902ae 0x2474193896e82af 0x1b762798ada8d4b)))) (q (q (q (w 0xbc403e8251005a 0xf441a782c7161e 0x7a4215407d82ae 0x1f1467c81150d6a) (w 0xbe4179923b0e16 0xd3c56d84f320ae 0x7a60ab83d100fe 0x16ac50586dd03f9)) (q (w 0x1f40f486d50db6 0x21c1e8807f069e 0x1504587407d82ae 0x21e3e286870d12) (w 0xf20abc2e90f8d 0x7a60e381ef1742 0x112c27380c10edd 0x3c1a7808719f2))) (q (q (w 0x20438680790f12 0x21e03f807d0b26 0x33e4358921f1a61 0x3b5467c8a668183) (w 0x48ec371870d058e 0x1fc0438ff305e6 0xd3c03e859307a2 0x2a7408a8d4a810f)) (q (w 0xd3c151882715aa 0x4e4063411587a2 0xa5c0fa81f3042e 0x10943f0811d0842) (w 0x48ec16182c7001e 0x574040903b05f2 0x21c3998a270e6a 0xd3c1e8807d022a))))) (q (q (q (q (w 0x48ec44282f280fb 0x7ac35c4087869e 0x259404340c78d62 0x1fc2c9870d069e) (w 0x1f41c3870b09ce 0x1a140ab4087869e 0xbc45338ed2822b 0x1c14342834f022a)) (q (w 0x21c03f85930e1a 0x1ac40f486b8822b 0xbc208ac685022a 0x70c00784bf14ce) (w 0x4543be80c70d72 0x164c3868685069e 0x1204043807900fe 0x3c1629024818f))) (q (q (w 0xd3c0438079018e 0x27ac68289d280f3 0x31e1b78adc810f 0x47208ac2510341) (w 0x19ec67d4157826a 0x267484c899483d3 0x20c489141ef9326 0x1d8c1fd87f883e7)) (q (w 0x7f61118bb683eb 0x3d0403680631d01 0x12fe2a98e7b0aca 0x3dfa36ece9702c9) (w 0x270c4da89b3171e 0x24ec46589868e0b 0x1dbe4fa899d12de 0x189c827478997e6)))) (q (q (q (w 0xc661568318902b 0x387a442c62113a5 0x1e0c65748b98a62 0x201476e8bc49197) (w 0x2fbc3f548f9959e 0x26ce52f891092cb 0x184c2ca89b700a6 0x2dfc4f24a5f81ca)) (q (w 0x14645054aa5934a 0x285418645199dd2 0x2ad61a28ab4942b 0x1c52567c4710719) (w 0xe4256ec7110a2e 0x20843f44b0b8586 0x2e861a5907c971f 0x18fe31e863f0079))) (q (q (w 0x2ede040834105e5 0x2f163f48ce10fd5 0x1ce43d6861718f1 0x262230bc3d115aa) (w 0x295449546e78dce 0x35e06b84a69257 0x2592253c63d0079 0x1f9c3f5463d87b2)) (q (w 0x32ac32d47e78fda 0x368c35849658cba 0xf9c1cc9058980b 0x44cc2534c6d87ca) (w 0x1f4415344a7900a 0x9041c542a78592 0xa9e1648421054e 0x1f463da841b0f61)))))))) (q (q (q (q (q (q (q (w 0x167263ccbcb094d 0x20c4215459d806e 0x2f241ed4cab82c2 0x13ac20b82a514be) (w 0xac252860b0c1e 0xa9640f87d30236 0x1eec33585912299 0x46c152802d0496)) (q (w 0xa9640f87e90fd6 0x272220bc35705e5 0x1e24310895f1256 0x129666a89d30ede) (w 0x25ba295c52b13a5 0x12942958987056a 0x14c5e48a970532 0x1cb45918a890686))) (q (q (w 0xa9439c8be3149e 0x129640f87d30626 0x89a295c9b3136d 0x43c760838d0312) (w 0x271c2a989fc8313 0x12942ca89b71296 0x1ce45f18a4f0ba2 0x1a1c32444a5854a)) (q (w 0x1fcc2c692828c17 0x1fb41ea8f491dd6 0x207c1528ad5094a 0x129654b89ea854b) (w 0xdc3c942a5854a 0x154c4db466b8072 0x4da3c4c9c70edf 0xa94368881f14d6)))) (q (q (q (w 0x27ac0d98ec89257 0x24bc4b1899113c2 0x1b4436f8a971296 0xd7c4bd49b3854a) (w 0xc5c0d982ff07f2 0x1b444f086df125e 0x35244b184a5054a 0x1f0a18bc9b31296)) (q (w 0x46444e1435fa182 0x26842a9899e894b 0x25ec15788f2933f 0x252c4c8852b1dda) (w 0x14ae2af892b0b2a 0x24ac4e38ef71639 0x26444f5805312f6 0x2f645e2452b8a56))) (q (q (w 0x2a5c29548f38fd6 0x1eb454a8c648a57 0x1e9c21449b38e6e 0x15f401e8eb50a3e) (w 0x13ac664857b0152 0x16542ce8bc514ca 0x157c49586d10dbe 0x14ac1a489b30fd2)) (q (w 0x1fa46ef881f054a 0xa9440f89b30fd6 0x1faa2cec52b0692 0x207c1a983d10c2e) (w 0xa96152852b0dbe 0x26dc152859d062d 0x33e460242a58b0e 0x43ca18bc2c1058e))))) (q (q (q (q (w 0xe45d1452b995e 0x23e22cec52b0f1e 0x70c54246179016 0x1e9e3108c188dbf) (w 0x207e8708c971281 0x246c4ee88b9135d 0x24ae8a38a011336 0x22fa400c64b1001)) (q (w 0xcd448f499b9b5a 0xcac492491f9282 0x240248fc91f065e 0xca648f89070652) (w 0x2cca480c7271c45 0xbbc1ed491f8936 0x192208bc117049e 0x1e3c92e8037191e))) (q (q (w 0x120463f424f8a2e 0x2e7c645893285df 0x17486b424f849e 0x19262c383db80b2) (w 0x1fb441087cd00aa 0x1b6439f8bef04a6 0x4dc02c84e7049e 0x488a02ac2a50b0e)) (q (w 0xf6425b80891daa 0x1fc45c786490326 0x1f342c381370db2 0x1f1a324c0550fd2) (w 0x2c545ec873f9daa 0x1a2402a87f100ba 0x192412784b7001e 0xa9402c8587026e)))) (q (q (q (w 0x19261ab8a1280ab 0x16402e8ba72175 0x24ce2c3813700aa 0x2e9c4998b85001d) (w 0x161c09b805900ba 0x2fbc0c9493380aa 0x2eec3f849418052 0xa9402a893317de)) (q (w 0x29948f090d680ab 0x2ab43f68adb152a 0x4dc02c805d1046 0x187427449338b0e) (w 0x1b8c8ca921b17d6 0x3843f487ed04a6 0x164499805d117e 0x3861528587026e))) (q (q (w 0x1642c3805d1855 0x24cc070882109d3 0x171402b85a881c3 0x15e00483431566) (w 0x274c5128e79125d 0x27944d28b1b1322 0x15c15289c08b53 0x17402a800b1daa)) (q (w 0x161c09b80e100b2 0x2ab41ed40558b2a 0x17ec4118587026e 0x934211835300aa) (w 0x293c58a8823152a 0x13a202bc0550c0a 0x15c02a85fb0b2a 0x16402b85a881c3)))))) (q (q (q (q (q (w 0xa942c880550bf6 0xb16162831680af 0xb1c82b43178f8a 0x67c1ab90c305f2) (w 0x165407083d700ae 0x1562c38055149e 0x1c2c5d3866d1071 0x1645ea8089049e)) (q (w 0x15e0cf80270056 0x29ec1258c071071 0x67c02b82c72186 0x16402e80550056) (w 0x4dc36c8b6b1c1a 0x164400e405786ae 0x4dc70680aa81c3 0x3c644db40ab80aa))) (q (q (w 0x16402e89c087b7 0x3ac4028905f1c1a 0x15c00482c70156 0x12dc1274051826e) (w 0x1924007405780b2 0x3e6c06040ab9daa 0x323c70686d900aa 0x4604055800d0b1a)) (q (w 0x30602c813700a2 0x15c01480890155 0x383436c8059049e 0x3042e74057826e) (w 0x323c0d6805100ae 0x4dc36c8e0d00a2 0x80c1ae8c2a80a3 0x9c4028805d003a)))) (q (q (q (w 0x15d40e186b30f1e 0x11ec02c81370db2 0x323c0078a730b1a 0x7242ce4057826e) (w 0x33e41778ca10d6a 0x15c0068c8f0db2 0xb4202bc059026e 0x48ba044c00b0072)) (q (w 0xb3436b40ab950e 0x22632280888183 0xf40ef836f0155 0x4dc36c80c10112) (w 0x174486640ab80ae 0x77c320911d0b92 0x2fe404489e9007a 0x15414b80ab0f8a))) (q (q (w 0x14409b805900ba 0x692044c35d00ae 0x447400e8205229e 0x120c2c8858d20d2) (w 0x4dc36c80550c82 0xd7402b800900a2 0x20bc55640ab8112 0x14e47d5803c8183)) (q (w 0x2345d38591003a 0xac0138fa1098e 0x16402e8055034a 0x2402881370db2) (w 0x812046c35d0016 0x304055808d01c2 0x4dc36c835d0112 0x2e5c4bd405780ae))))) (q (q (q (q (w 0x2264f58991144a 0x15e02b805900ba 0x362459482490349 0x1644584801d011b) (w 0x30aa055c6d9069a 0x16402e80510b1a 0x1462ca80571556 0x240c49e832b12b1)) (q (w 0xd340464057903e 0x29c435b405d8db2 0x2362e389190af2 0x2112060c8570fed) (w 0x161c02840e18bd6 0x27546bc89de834b 0xffc61e87fc835b 0xc2413784a683bf))) (q (q (w 0x2c8c3a086148493 0x1ba41288a2709e6 0xf4456d87eb0232 0xb1e3e08566849f) (w 0xb365f182431dfd 0xb4601e877d1619 0xcae2c0858b0909 0xd763128de71029)) (q (w 0x1eac168436f945a 0x12de66089f885a3 0x2722274ca0913bd 0xc8c4ac45398c42) (w 0x167663b8907124a 0x16a65ab8b771311 0x19264c685531315 0x19b63fb8d552241)))) (q (q (q (w 0x27144d0874f1e29 0x1ad64e889cb1392 0x129e40e8f93094d 0x2bea374c5531bb1) (w 0x45544be47418ba6 0x26e44898993205a 0x263240ac94d13e2 0xd64053481f98d2)) (q (w 0x36ac05540a79372 0x3a21acc5950157 0x2c07740098012 0x3a600580e881df) (w 0x3a005c00b01d9 0x1dc007403f807e 0x3e06c800e80ef 0x235206cccf700a9))) (q (q (w 0xb0478540eda102 0x208e1648e689043 0x2eda14cce0d0531 0x18d4604482f8582) (w 0x73606f81cc917f 0x3bc2483c2cb1465 0x179c3ef49338276 0x26363e4808a8fbf)) (q (w 0x95210bc00d042d 0x34f408342558faa 0x26be4058802820f 0x443a4d9c15b0ce9) (w 0x20124eac6870d12 0x27c67c989dd8c7e 0x27e6159806905bd 0x3c9a37ac6f51cf5))))))) (q (q (q (q (q (q (w 0x3a3432e4a138c4e 0xfc43fc4a338c4e 0x293a52fc757149f 0x1b42b34a658ec6) (w 0x109a539c5f114d7 0x1b843dd8ad502be 0x108a542c2a30a8e 0x4d41e74a97868a)) (q (w 0x206c5508a9715de 0xc425843cf8546 0x16e42db8d7d01a2 0x2b3408540318aa6) (w 0xd1c2144aab8c7e 0x28147744aad82c2 0x1efc5c04a059a1a 0x2ace3608a5594aa))) (q (q (w 0x47da566c0ed0dad 0x1a1425b4adb8c4e 0xb0400e805c896f 0x1b5c56685a70596) (w 0x20747898aaa80bb 0x5844188ab89557 0x18ac1f987fa959b 0x2c261f78e6695f7)) (q (w 0x3c0c3da88311b81 0x1f72586c6d50546 0xab418d83b5186a 0x2a363b08a8c962b) (w 0x2c6e18d82ad1cb5 0x39ba5b5ce8d02a9 0x18fa3b0cad90ec2 0x56c2134ad9a2f6)))) (q (q (q (w 0x482409c80e896ef 0x2e1409c8008970b 0x2e1629e87b08273 0x1dc43d8850f20c9) (w 0xa840164b8f9036 0x29ec212842302be 0x5ec5ac4b9f9062 0xc8c4884b599c16)) (q (w 0x16642e24323925e 0x2d440ce86dd0616 0xac1e682a121a2 0x3dca2ccc82d0582) (w 0x252c705817b0b0e 0xcbc19189630626 0x24bc488833b13ce 0xf34772859882f7))) (q (q (w 0xc4c872817b0056 0xcbc4a5833b13ce 0xc8c4b18911125e 0x24bc48883351322) (w 0xc8e2ca89e682f7 0xc8a197c2c10615 0x5ec497894b0662 0x16662ca817a8647)) (q (w 0x258a5a8caa313a5 0x16644f383251042 0x5ee0bd892f0646 0x7ce016915b03e5) (w 0xc8e4188d7b1b36 0x18c46cd84b303e5 0x7ce418853f22de 0x28f22ccc5d713a5))))) (q (q (q (q (w 0x2ede4f18ba78e46 0x2725ddc75d13c5 0x1bd204ec4810906 0x66c0a94bc58bba) (w 0x1a0615b86809793 0x271c3c485dd097e 0x2f564db89e30e46 0x120c05484971b61)) (q (w 0x33744bd4bd98902 0x41944f58bd518ba 0x2fae047832718ea 0x29c401e829b0f65) (w 0x35241ca8e3e980f 0xa8c57784271296 0x301c09a8beb118a 0x258c4db8c750e32))) (q (q (w 0x23143b98e9c918b 0x231663a87191062 0x20c409e8637180d 0x244463a8719118a) (w 0x18dc31d8c06918b 0xbbc6d84beb9062 0x2a45b38c0994e2 0x26942c78583118a)) (q (w 0x16344f385810b16 0x231638c8c7517d6 0x142461e83a711c5 0xad41fc86f31912) (w 0x2f5462e897b2396 0x26dc08f89e30e46 0xc42471c963064e 0x244447188d517ea)))) (q (q (q (w 0x16342c7858313ce 0x269424084830ca2 0x31d483289eb08f6 0x120c603857d11c7) (w 0x20c438c8beb118a 0x3a7460348c598ea 0x435a5f5c83114e2 0x4dc14c80e500a2)) (q (w 0x46045684bf580b2 0x43bc782834305e6 0xe544b18407228a 0x28dc4a54c2b8fba) (w 0xa841518b59186b 0x264441683490846 0x2b44b18c751856 0x1f741ca89b70f12))) (q (q (w 0x1bc44418e5896b3 0xaec0368697109a 0x1f0c25f8e7b02ea 0x1c8c5ac89e70d86) (w 0x1e244e389e30e42 0x5d64db89e12182 0x12fe63a8bf50f11 0x2a2425f90b51869)) (q (w 0x21ec4db8c750da2 0xd0c5a544bf9a26 0x1e262c38db48d87 0x1e4e3d98c5f0f25) (w 0x9a432e8e8d176d 0x274c2eb862117ce 0x31d4151871921ba 0x17745ea817490f7)))))) (q (q (q (q (q (w 0x160c2c789b71222 0x5d64e38c1713a6 0x3a8c0e48a71208d 0x3b663a81c901da) (w 0x252c290806f01ad 0x2de44c88aa10cb6 0x18742c589d30bce 0x24442c28581136e)) (q (w 0x1b4c23d85930036 0x302206bcc7501da 0x11ec5b380d70152 0x2eda06bcc750da6) (w 0x2692076c40f04fa 0x305c4e340d781ae 0x1abc5a5ca9f1513 0x12045a54b599d46))) (q (q (w 0xc425a5c0a911aa 0x2d2c5ac46af8d5e 0x27ac53880a90e8e 0x1aba5a5cc750ee2) (w 0x235463a8a710152 0x274c31d85810902 0x31d453880a91696 0x19945cc803c8d5f)) (q (w 0x276a31bc63b0c6e 0x25ea31dc1d116da 0x199623b82c918de 0x429c5a5ccf3174d) (w 0x4c5f389e304d2 0x24bc0bd83471222 0x27ac332906b0616 0x187406b84f70c96)))) (q (q (q (w 0x271c2eb8aa11296 0x274c3ea863b21ee 0x31d435785810c6e 0x9a45a546658e32) (w 0x1fdc5f3850713c6 0x24bc488834913ce 0x35c8358bd30616 0xb2478b4349823e)) (q (w 0x19344f5834908ee 0x43dc4e38665007a 0x1874550894b0c76 0x1abc2c0863713a6) (w 0x2eda1a4c71918ea 0x137c32a847784d2 0x274c4f587dd028a 0x1084418881b072a))) (q (q (w 0x9ec0a080fb0852 0x13dc0f280b5016e 0x6a4183803d0026 0x276c35d892f02f6) (w 0x1a1c17788b30d72 0x2a40518db11222 0x31d43ea8349011e 0x2d63578b6901ae)) (q (w 0x23c0518cff1221 0x18de5dd8bb68693 0x9a467887fb07e6 0x160430e8be70fee) (w 0x1f54497817b0692 0x195606b80b51322 0x199636a81c90d6d 0xd242c0863b195d))))) (q (q (q (q (w 0x24bc06b865513d6 0x31d4357866502f6 0xd2605a89910faa 0x26dc25e8e7d138d) (w 0x7942c18eef081a 0x1ae44ed81a9007a 0x2a46d880b70d0e 0x2d44c88013011e)) (q (w 0x2da42c789110d9e 0x274c0bd858d13ce 0x24bc06b87d50692 0x2d663a86af0cca) (w 0x2d42c0863b04c5 0x2d6357834913a6 0x187401e864b21b5 0x1fec470862c8693))) (q (q (w 0x26443c8e7b1582 0x24444f389b7209a 0x19442c7858d0b06 0x3b232ac11f05f6) (w 0x451424e87d709be 0x238c6b540ed9322 0x1fcc0768aa112f6 0x1fec30e8ac1023e)) (q (w 0x724497830b0626 0x120446a80a90622 0x19544e940ed816a 0x271c89e862100be) (w 0x18740768c5d01be 0xfc24180d70ff6 0xc440e4892f17e2 0x2d424088d50152)))) (q (q (q (w 0x1e245d6897a81db 0x1b0c2c6894b13a6 0x3ee07d8bb68cab 0x1fec05b84d9024a) (w 0x4c82684911582 0x1b5448889e7125e 0x28c18986bb0da2 0xc2412b808f17b2)) (q (w 0x3b487f803d0622 0x120c23380d718ea 0x3b605a848111aa 0x4b426c84ff01f5) (w 0x4c8268491016e 0x1b5448889e7125e 0x28c18986bb0da2 0xc2412b808f17b2))) (q (q (w 0x31d487f803d0622 0x2354241846701ae 0x3ee07680b50902 0x4c0f28e9f0921) (w 0x7344bd41258d9e 0x2444410894b0116 0x31d438c89e7024a 0xc440d4830b0626)) (q (w 0x31d432a88d50152 0x3b423386af01ae 0x24bc35386ad17e2 0x3ec05483110392) (w 0x2d605a848111aa 0x2d44f590771011 0x1c844f140b58d5e 0x1f7407f8b1281af))))))))) (q (q (q (q (q (q (q (q (w 0x1e92035c3b500d6 0x1d74488897f02c2 0xa6c64487f70a0e 0x171a076cc751062) (w 0x131c8e687a50ce2 0x18743149169138e 0x258c56080ed0fea 0x1b4c4d2892f016a)) (q (w 0x1fcc14d80370076 0x2e642a288310daa 0x109a076cc750e32 0x252c1e680fb8ce6) (w 0x2edc0788b15005a 0x20c45cc854501da 0x2d44b180d70e32 0x3b663a829b04ae))) (q (q (w 0x4963128bbb0fed 0x1f1c10e86872205 0x25ec1618b8b0716 0x18843ee89c7072a) (w 0x2f9c2f68dcd1296 0x274c0928bb7162a 0x2d44b180d701da 0x29ec07d40ed84ae)) (q (w 0x252c4188b990a8a 0x3b461d8b1b13a6 0xa6c05a89630e32 0x3df44e940ed98ea) (w 0x271c30e85211a5a 0x1c6402c906522f6 0x27aa07dcc750eea 0x25ea076c0fb01da)))) (q (q (q (w 0x35c3138bb71b9a 0x7ca07dcac10ff6 0x30ec4e389d30906 0x258c63a87190c56) (w 0x144c1914125816a 0x2442096c53f03e6 0x258c2c7858317aa 0x31d436989a5016a)) (q (w 0x35c61d847683e7 0x27ac3259064843b 0x2d44b18be7043a 0x7cc4e98c7509ee) (w 0x188483289ea8647 0x7cc4e983230c3a 0x278a0f9c9c718ea 0xffc3fc83238ebe))) (q (q (w 0xd445888910879b 0xe5407e8101084a 0x2c542f1894b0fba 0x20c40ad83cd176e) (w 0x27ac310862913a6 0x258c06b861d20ca 0x5ec36989a5016a 0x271c63a86d5125e)) (q (w 0x7cc01e811f0faa 0x1bc465f447781da 0x16ec2dc843d0a06 0x10f62f187dd01ee) (w 0x35c13487f70c6e 0x7cc01e811f138e 0x419223bc47701da 0xf423b89eb0c9a))))) (q (q (q (q (w 0x7ce63a80ed03e6 0x12cc6bd8be713a5 0x1a24846802d0a76 0x3da401e8a1d2206) (w 0xb0c511838b01c6 0x3c458a894b0776 0x278c391875d147a 0x1fec644840112f6)) (q (w 0x1c640d180d70fee 0x7cc02c89eb079a 0x258c63a86d501da 0x41c48814477816a) (w 0xeec161838d1e1e 0x3734241894b12f6 0x4b45db89d3162a 0xf450e84f7024a))) (q (q (w 0x1c640d180d714e2 0x7cc02c89eb079a 0x258c63a86d501da 0x3b623b861d016a) (w 0x1bca092c0e31445 0x25ec1fc82b5074e 0x27ac58a894b024a 0x2841b2412d80b2)) (q (w 0x22fc5b98125084a 0x274c8e6883102b6 0x4b45db86250eba 0x1f2406b80ed023e) (w 0x7cc02c89eb079a 0x2d44b18c750daa 0x3b64f184770c3a 0x440c3448b07092d)))) (q (q (q (w 0x1732096ca7105de 0x1f442a18dc109d6 0x4b4523838d077e 0x3b45f58a7105de) (w 0x1ed2096c71918ea 0x29c41518d2f163e 0x68c0bd8cb08347 0x29c423d86b70352)) (q (w 0x1f544b189eb07f2 0x3b402c812d12f6 0x68e05a871918ea 0x5ec07dce2d01f5) (w 0x25ec15a83f913a6 0x7ce3ea80b512c6 0xad41fc80fb13a5 0x3ee05a896312f6))) (q (q (w 0x15240e384eb0119 0x24446de8483007a 0x1fec30e80fb064e 0x25ec1fc8c7514e2) (w 0x27ac0f980b512c6 0xa8c58687b500b2 0x27ac09681a303e6 0x3b45f58a7100b2)) (q (w 0x301a046c71918ea 0x3dfa096c81b171e 0xa6c3da81a38a42 0x4b44f5808d138e) (w 0x1c640768beb13a6 0x21ea1e6cc7514e2 0x1adc34481d30346 0x2d406b8483160e)))))) (q (q (q (q (q (w 0x4b44f5808d138e 0x1c640768beb13a6 0xf427b8c7514e2 0x355c10e408d879a) (w 0x4b631085d717ce 0x68e2c486f5136d 0x74e05a812d12c5 0x37042a484eb1231)) (q (w 0xa8c48887b50b26 0x31d438c817b064e 0x3b43ea80b512c6 0x291a10ec08d0072) (w 0xe54071838d05de 0x3b410e87dd01f6 0x74c4e38651011a 0x38c87b85c8843b))) (q (q (w 0x2c3448c43cd806e 0x26dc1e6858503e6 0x271c10e85d10bce 0x23463a871903a6) (w 0x175c6ba41d38ca2 0x41944e387b10c3a 0x74c4f580591036 0x74e0768c750e32)) (q (w 0x3b40e988c513a5 0x3b607688c483a7 0x4945db8c431295 0x1fe44bd862507fe) (w 0x4b44e38a210fee 0x2d44b1811f01ae 0x1dc44f58747011a 0x3b44e98c7503a6)))) (q (q (q (w 0x3b63b88a58811b 0x104c3fc825d176d 0x27ac9188ac9093a 0x35c63a814f01da) (w 0x23408f89910642 0x3172092c0b512c6 0x271c30e8a9f0902 0x3b44f5812d15e6)) (q (w 0x28401c899118ea 0x258c04681251222 0x175c6b840ed816a 0x1944190914501f6) (w 0x2d44b1808d1322 0x32427c85ba81f7 0x35c12b838d176e 0x24bc3e081ae824b))) (q (q (w 0x36f425486d50b6e 0x13dc241851f176e 0x2444092803d0692 0x2de429081470812) (w 0xc8406b865b0cba 0xe5463a80ed14e2 0x2d44b187dd0762 0x175c599894b0586)) (q (w 0x1640468991138e 0x68c488412581f6 0x49430e8808825b 0x3ec63a80ed14e2) (w 0x3cfc2418baa824b 0x2edc12b8267007a 0x12743fc8ac10c3a 0x27ac9188c3b15e6))))) (q (q (q (q (w 0x35c07d80ed024a 0x264405a89630642 0x10bc24940ed811a 0x14dc36781dd0922) (w 0x21a442088d1037a 0x269207dcb351476 0xadc07d81258b16 0x396c2098f3f0572)) (q (w 0x1e545db8e8d025e 0xc8434880d718ea 0x48c456080ed13a6 0x258c046899115e6) (w 0x48c43fc8323016a 0xc84790808d016a 0x2d4918899112c6 0x162c4e940fb811a))) (q (q (w 0xc8424e80fa8347 0x264405a923112c6 0x34b463a408d811a 0x2344f5877113a6) (w 0x279a046cc7501da 0x200a076c08d0b1a 0x31d404689e71026 0x1e2418e894a81f7)) (q (w 0x6f663a808d13ce 0x6f60de80ed13a5 0x3dfc4e3858701c9 0x27ac4e9808d13ce) (w 0x14840de897b01da 0x279c36887190f62 0x3b607d8c75011a 0x3ec4db82991241)))) (q (q (q (w 0x3b441589d3105a 0x161c04689e718ea 0x2c02076c08d13ce 0x3b43b889eb0e8e) (w 0x2d605a896318ea 0x161c04684bf13cd 0x2d44c8808d13ce 0x298c4008bbc811b)) (q (w 0x278c43880be816b 0x40402282d700e6 0x39f42a98e7b0f86 0x2fe04690c1138e) (w 0x4a4281843d176d 0x1fec1348d9d0b6e 0x154c2ee80d70fee 0xb7411e8f4a81db))) (q (q (w 0xfe46c887dd05b6 0x31d42a283bf12f6 0x38fc4f5865101ae 0x163c4888395055a) (w 0x19d42e887dc81f7 0xd144a5896301f6 0x10a457783950626 0x31d41518831084e)) (q (w 0x1b840ba89a4837b 0x43743dd874700ce 0x20c43e4808d0e32 0x5d663a82a313d6) (w 0x31020e9c08d13c1 0x382443581dd8bc6 0x30647508b5d0262 0x3a4412b876113c6))))))) (q (q (q (q (q (q (w 0x45dc01e822b1296 0x15142a3853f005a 0x23486080d702ea 0x31d44f5865103a6) (w 0x5d60de815f02b6 0x2e7a0dec5471f75 0x2edc035894b067a 0x1fe45c0813112c6)) (q (w 0x15143a382570fee 0x1c643dd87b30f26 0x1d8463a883101ae 0x23486089eb03a6) (w 0x28f2035c58f1222 0xb401e80f1023e 0x7ce11e85450a7e 0x21ac57882bd0c85))) (q (q (w 0x1fe434a813115da 0x7cc3d887470fee 0x7940b681b30362 0x9ec150829b1946) (w 0x121c00986eb00d6 0x1f2420380d70e32 0x244463a88310ca2 0x74c3b0892f0b1e)) (q (w 0x1f540bd90c113d6 0x494035c08d2026 0xa8c0de412582ea 0x392c09241759062) (w 0x3ec4b1412598ea 0x10a44a58313068a 0x15143339177084e 0x31d4418871921ba)))) (q (q (q (w 0x27ac3fb874700d6 0x49430e89a50c72 0x269431c806b0546 0x3772035c12518ea) (w 0x1ec403389c701da 0x1f244f587f70e8e 0x1ac2a381250c3a 0x1c6463a808d1062)) (q (w 0x494035854715b2 0x32ba035cc750e32 0x3b663a871922f6 0x1f741ca865f084d) (w 0x3b42908caf0536 0x175c63a881b0c3a 0x1ac4e98059138e 0x3b45b08c7481db))) (q (q (w 0x21842f68e2681db 0x35c63a8795176e 0x2b0c1b6870281f7 0x244407d826504c2) (w 0x3a8431086270b26 0x278c93f8f6d1832 0x430424380ed13d6 0x1ac4e981d3011a)) (q (w 0x37ec6e680e681db 0x305c13284691c12 0x2d4c5ae8c191d42 0x430406b8a8d218e) (w 0x278c39181d3011a 0x206c30e880481cf 0x387407389eb18ea 0x274c07689a503a6))))) (q (q (q (q (w 0x394c32e40fb80d6 0x175c3ee872301f6 0x39c4f58059138e 0x387403589d3134a) (w 0x3ee4f181d301da 0x24bc4b182a3152d 0x31d440d90a506c2 0x271c2eb87dd072a)) (q (w 0x269407389eb00b2 0x3b470e806b13a6 0x3ee07d89e303a6 0x27aa092c1b91961) (w 0x1ac4e989a501ce 0x1ae0e980ed1c3a 0x16405f8589136d 0x1ae07d891100d6))) (q (q (w 0x279c05fc82d0169 0x341a073cc7500d6 0x188458e40ed80d6 0x27ac0768137138e) (w 0x1ac4f3808d01ce 0x74c60c89e281cf 0x2fc63a40e781ce 0x1ac4f380e713d6)) (q (w 0x2fe2c3813680d7 0x3a2c7e940e7811a 0x187431089eb1026 0x53c48f894b0cba) (w 0x163448889d30936 0x264463a85870b2a 0x3b607389c700d6 0x2edc2db812b0b79)))) (q (q (q (w 0x2e04852846b0de2 0x278c243805b1fa2 0xc7c6c0808d2182 0x24bc009806b1322) (w 0x154c2ca891101ae 0x17740e980ed12c6 0x16e07389c7136e 0x296a05ac8130169)) (q (w 0x16c24d855306ae 0x43042c3858d136e 0x16e07389c7011a 0xeb448884a11769) (w 0x258c4a5806b1322 0x16e076859500b6 0x1a52073c3411c2d 0x3efc5db869904ce))) (q (q (w 0x2de4292861d0c46 0x35c19c814f1c3e 0x3a442eb81d32182 0x16c4f38487011a) (w 0xec4096806b1322 0x31d43ca85d70fba 0x1644e3806b1322 0x3b47ff89d281db)) (q (w 0x160c4e940ed98ea 0x1f744db85ed01f7 0x35c5db83b11e8a 0x23474890c1151a) (w 0x3b44f58a65090e 0x1ac4c8805b13ce 0xfcc864405b83a6 0x234035899100b6)))))) (q (q (q (q (q (w 0x377202dc0ed13d6 0x306493789d31e8a 0x74c4f1872314ca 0x2694035899101ae) (w 0x49dc56140ed80b6 0x2edc70488750a02 0x2e5c1f980ed166a 0x431c3918ea11832)) (q (w 0x23486080d713c6 0x74c035899114ca 0x4ae1f98c3881db 0x4b61d885e30fb9) (w 0x1644e3806b1322 0x27fa0d8c0ed13d6 0x2de430f86631eb6 0x31d43ca8339029e))) (q (q (w 0x1ac4c8805b01ae 0x1644e385d70362 0x26da0dec0ed13d6 0x1e544888bc50b3e) (w 0x271c02d89a518ea 0x74e07689eb00b2 0x26940de859713a5 0x11520dec1d300b6)) (q (w 0x21f445e8e590862 0x159c11f8b35004a 0x154c73e8ab10aca 0x6c40de89b70bba) (w 0x3b44f58059138e 0x16c035899101ae 0x279c02d8d4480d7 0x1a1c6d8405b80d6)))) (q (q (q (w 0x35e3428bac80d7 0x152a076cedd13b9 0x178c42c41b18ea6 0x1a7c240873e837b) (w 0x1754291865a83a7 0x175c8d241e58c3e 0x413457b81e283e7 0x1d400081fa843b)) (q (w 0x218472e8dec83f7 0x390c401425795f6 0x58455684250496 0x161c85a424b868e) (w 0x191c53342b78b1a 0x3b5416284c30902 0x12c215cc6850f8e 0x10c427c845514f2))) (q (q (w 0x16dc7bf8b7f0526 0x35cc38242938c42 0xb145c98292858b 0xa4e4d589b1133e) (w 0xa4c4f585311efd 0x16442c682b7163a 0xa4e4e389e50b0e 0x25844ef8bbf1441)) (q (w 0xc761d184a0858b 0x26a2191c0591449 0x278a1a3c9a70e92 0xd264f289e10e92) (w 0xd8648888b91349 0x27a21b6cb9313d1 0x27944e9836d18e2 0xc8e191858d13c6))))) (q (q (q (q (w 0xc8c3a389af1449 0x95c0a58cf48647 0x43c2141c6210506 0x442c179435386a6) (w 0x1c5428b84c486db 0x56c3d243cd8e22 0x53c19a80b6887b 0x23242588fc8816f)) (q (w 0x272c31089d888ef 0x125e31e87e68927 0xf3224dc6010fe1 0x2e2250c00d0d1a) (w 0xc2a25fc0fd0202 0x3962263d045242a 0x216444188470862 0x29343f444eb909a))) (q (q (w 0x13e480e8d0c89f3 0x1d34105826a89f3 0x140e1408e8507ca 0x12c2283c6230e81) (w 0xb0486745138862 0x14a430f865a8a47 0xb5e16b82c68a53 0x14de4b783251275)) (q (w 0xbd429dcc812215 0x33aa17ac19f0582 0x20a4667454b8582 0x10ce2198d6c8b3f) (w 0x17ca2dcc6d51e05 0x5c3e186510b66 0x3e450f84df055e 0x17ce59983e915ca)))) (q (q (q (w 0x271c4db83a31cf9 0x63c6c4892e8c6f 0x1b346ad801d12c6 0x169c48885a3063a) (w 0x18dc09b83a3055e 0x363c4db431d936e 0x34a18ec587063a 0x223c26745a3805e)) (q (w 0x36ec4e945a7847a 0x34440b791168c6f 0x16431b463d8b66 0x166e2cd89108c6f) (w 0x3f62321c5830c6d 0x16c31b86479032 0x20747c9464b9c66 0xe8c32590f50c6e))) (q (q (w 0xe8c32590f48cab 0x20747ca810a8cbf 0x42e31b86550cbe 0x3a9231bc31d13cd) (w 0x169c3e14655903a 0x445c13085b08cbf 0x19961d182af06f6 0x199e4e58e7d1379)) (q (w 0xbc1f385b124a9 0x19ec83c88148b63 0x2b42678da11972 0x39f42d98de10f86) (w 0x32402185b101a6 0x207c3338c310cca 0x21cc44888a10c86 0x8f4426885d1106)))))))) (q (q (q (q (q (q (w 0x496c53e82dd121a 0x38cc3ee84df0c6e 0xdac02c864b0216 0xe8c3ea82af05aa) (w 0x18f432f410b863a 0x178c71984df055e 0x7ea2d8c3a30fba 0x16c45d982e10666)) (q (w 0x216443988a101e6 0x27344e1884d10ba 0xabc2d68e7d0bc6 0x38cc26f8db71862) (w 0xc7408587950fba 0x168c6b0463d8746 0x24fa2d1d25515ca 0x190e1fd83fd1ac2))) (q (q (w 0x23545fc8e9313e9 0x25544e8911107c2 0x1a43e185a30c86 0x21cc45081fb0ac2) (w 0x213442e88591106 0xcc41998103125e 0xdac5d982e10626 0x36dc61882af05aa)) (q (w 0x174471984df0e32 0x42c3ea87950fba 0x4a42d143e18746 0x158403487c301a6) (w 0xe8c3ee8e33055e 0x5bc8f845a39e86 0xcc40ca80010c97 0x224433285a305ba)))) (q (q (q (w 0x2ee442e887d10ea 0x36dc61882af1e86 0x38cc1d187dd09be 0x134325465f87c2) (w 0x22843e181950cca 0x21742d388831122 0x36dc61882af109a 0x38cc1d187dd09be)) (q (w 0x19940b7889e809b 0x192e02680f9222e 0xf8432f89c301e6 0x36dc1d18c310fba) (w 0x197e31e810b0f2a 0x168c3e1864306f5 0x134170856100d2 0x1f7471982af01e6))) (q (q (w 0x3d0c503863d0746 0x26fc5dc887510fa 0xc7432f810b0f2a 0x36dc618864a809b) (w 0x18dc1f083a30fba 0x24343288da887c3 0xf840ed83311ad6 0x137c6db82d50c6e)) (q (w 0xe8c08587dd1c66 0x27aa1f0c04d0abe 0xabc3e184cf01e6 0x228433285b31122) (w 0x38cc26f85e310ba 0x1e546188db70fba 0x133e1f083a30216 0x7ec2d1c33313cd))))) (q (q (q (q (w 0x213442e88731142 0x178c2678bb305c2 0x137c026855f07c2 0x38cc3ee8c311b6e) (w 0x13618e83a3055e 0x39f403a41fb93ca 0x220c43988a10c86 0x19f433d88491096)) (q (w 0x37cc1bf89e10086 0x44341198dc9125e 0x279c4f58d590662 0x134085831d05aa) (w 0x40c26f81fb1766 0x1bbc1d182e10fba 0xabc3e18e3300b6 0xe8c5d9831d0b46))) (q (q (w 0xff42d980d287c3 0x8cc6e489eb06fe 0x21b4439887d109a 0x38cc26f810b055e) (w 0x1d2119c3a30fba 0x158402382330b46 0x40c5d9831d07c2 0xabc1d182e10fba)) (q (w 0x8ce4188aac8207 0x25844ac8acd239d 0xb86198892f0636 0x1f0c04586f724a9) (w 0x22e719831d055e 0x6f21f0c5b31b51 0xe8c3ee84df0b62 0x6f60818e33047a)))) (q (q (q (w 0x3564045856107c1 0xcc457282dd121a 0x137c02682af131a 0x38cc11e83a30fba) (w 0x6f46d4408b8206 0x8f432882dd0ac2 0x38cc26f85a70f86 0xabc08183a30fba)) (q (w 0x30dc6ac4331921a 0x8f402682af0666 0xe8c3ee84df0206 0x1bbc31b89111c66) (w 0x24ba1f0ce3300b6 0x20c40b0808b1572 0x133e0fd83e10ca2 0xe8c3ee84df1b5d))) (q (q (w 0x15860818e33047a 0xde41bf83fd01a5 0x6f42b0800102de 0x133c00b81db037b) (w 0x8f4157884d1106 0xe8c3ee84df0206 0x8cc4e944cf9c66 0x22c49782a305c2)) (q (w 0x7ec26785ed121a 0xf8420383a30fba 0x1bdc39441fb8c6e 0x76c2f94233847a) (w 0x8cc3e18d170ac2 0x213459a88ef11b6 0x2b940b780f910ba 0xabc4cc83e924aa)))))) (q (q (q (q (w 0x137c081823d009a 0x7ec71983a30fba 0x220c0de404d863a 0x40c11e82af109a) (w 0x38cc1d187dd09be 0x3e465b837a8207 0xabc1b581db0206 0x3e61d181fb0fba)) (q (w 0x32ec00b808b0661 0x7ec3ee82d518de 0x27ac07c804d0746 0x130c52340178216) (w 0x22e14e802c809b 0xe4207cc34f15d1 0x1a146bf41038436 0x6f676a81088217))) (q (q (w 0xa2a0fdc2c12275 0x9145f0423384b6 0xb8654a8c62848b 0x433a18ec2c11f0d) (w 0x362a198c2c107a2 0x3c01643e186b6 0x2a1439b8a94899f 0x3a6433a456182ea)) (q (w 0x1ddc01e815b16ee 0x18fc71b81750546 0x5d63708547178e 0x42622a3c3c118c5) (w 0x3c0a2d1cef5195e 0x12e401645a78dc2 0x88c10d80df01aa 0x305464080de81ab)))) (w 0x5b1871a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(3,224854557343762),(4,981874339568910491),(5,981891933634003099),(7,873801142919995547),(11,8389091381),(15,4612194985665400275021),(18,224855228514332),(24,30146615845181663144001649294737274715635636731925),(26,222656339492894),(31,13020446739),(38,1058466322579939507),(39,3357690259822614855699),(40,1121524964774281385),(41,139104932552885),(42,139104932937947),(43,864791196094103609),(44,2089179),(45,15704498285),(46,1121523315909255337),(50,131407411994782),(51,136355080093915),(53,1040456320774586519),(59,873787398689071253),(60,4868365159487937339417254643966105),(61,959373384130699413),(62,9335119981415266427049),(63,8744797139563191902377),(67,139653010899039),(68,1144046262452486330),(69,918840438735315100),(70,128658363621485),(77,873798943896707223),(78,8892375605648502759575),(79,2089298664070889296646320712728606),(82,5111692164732180307130734076977304),(83,5111761502069724833965057411711060),(85,1121523313090568344),(90,17114800369),(91,3578961106817098366984),(94,9408915964908688261279),(95,16711991515),(96,38388006940721396436082718),(97,589329584920143750655992324146),(99,8560329705974935371934),(106,8670884048183659585691),(107,129208119943351),(108,139104932815041),(109,1008889885723689025),(111,873801142920011931),(112,2535541388933966876749973437087772),(114,136903896236219),(115,7859159752747676745881),(116,981891931754954907),(118,140754603008225),(119,981891933634019483),(121,1080933733517140009),(124,869297544567791780),(125,1744992),(129,8670816494189718904986),(131,2251582701816766806388228986699829),(132,7859231815839272812713),(133,132506923622601),(137,77380550681814691621568688),(138,130303403532450),(139,864795044787560597),(146,3800308534800416170031),(147,1270064574820999191),(149,69825498456095),(150,68725584175133),(153,105563922063512),(155,136904634491092),(156,119857237680279),(165,436900847008587801),(168,15772115107),(169,72846303896839356083912868),(171,66497856770734982150938772),(177,101167352062115),(186,77380661380305077797396649),(189,1135035760232996921),(191,8855491124150112944236),(192,124806650757285),(194,252231819058225183),(196,70730314755115932303327389),(198,8670771448846790983843),(200,3136198723248492560392),(201,1139540462862434485),(204,71335294173751263377039523),(209,1646688),(210,136904902926505),(211,1053939631262097570),(214,9371999958216127406176),(215,2287648496959042740265),(216,1765473183786131486),(218,508963939410108451),(222,7859231816389833957545),(223,8523413686633763471555),(229,100617059328150),(230,1053948977983275167),(233,128108608413877),(235,68727060734029),(238,68725584076829),(239,4685896363877215911983),(240,3837197517698202148902),(241,4464440851153048338457),(242,53332421501005),(243,6166129849513340479509106300059656),(244,56630956286002),(247,8191219129131842977856),(249,563003285842599981),(250,69825901060143),(251,869297544567824553),(252,990909029634605204),(253,869298094457921684),(254,1058449279075770522),(267,581901944684940443942466732190),(270,3732416506927949220889058504548372),(271,1058459173606678686),(281,91883048272648485057429544),(282,265743167897608237),(284,508967238012370989),(290,1139534415615467691),(292,633902377437019262422971990193),(293,633902377990565704770136637593),(295,77380587588807589803368597),(298,8855491124150112944253),(299,14352138905328686735406),(301,69826572066863),(303,414377899526103065),(305,15101321390),(308,8523595823),(316,9371999958215322099796),(321,21103664891101003588360701260488581145),(322,4169459615448221196329),(329,1144051210657677437),(330,1040455772025512107),(332,9372067518258322505909),(335,72846562344937562890936489),(338,16980582641),(339,594269556464596983821720944800),(340,1080994215583162542),(347,16711131229),(348,75264303281177234289107112),(351,1468225710895726663),(354,76775645036649803500224571),(355,50583239548948),(358,9335047913925221195941),(360,71032952232065437472727198),(361,5111761502371734968487073197613242),(363,414377899056341043),(365,544968543952085028),(368,1139543212648136897),(375,130857454854339),(378,581896200553249285580478816418),(382,970579147049810382149361827918),(385,7084306412612870471737),(390,8523224525002509721750),(395,1044962119291134120),(396,382836208453320729),(398,106115154485414),(401,136905305702511),(404,864790095777169465),(405,8486515705882168803478),(407,101167352160406),(408,1139516820879220900),(419,8634112164369112358984),(420,131957100691567),(425,1148554809747972277),(428,136904701305001),(430,4686036006804564729915),(431,128658296160306),(432,7379382238756098244673),(433,5030565002197725974164590453653668),(438,64382458077957500022702242),(439,4686036006804967399483),(443,9408915967108852539586),(446,698225385275562317755575418908),(449,71032730740510171787002023),(451,138554573168797),(452,77682892826165798889537686),(464,1139539913106489500),(479,112163139592379),(482,869297544702107805),(485,11946778787),(486,71335294344911141041881258),(487,631422266081186361973753061528),(493,116556622037089),(495,2292152470063406320357208804802588),(496,9445746381770938720409),(506,1765453939111059511),(507,842270998262964375),(514,38084041293694983679098910),(523,9187325324955051434132),(537,4631060530),(539,136352864542825),(541,3652869704494889885749),(542,77379554409009875885883551),(545,8670893063630996660410),(552,1866192156918382974767007470419986),(555,97926828689898649003040776),(556,102816485318804),(561,594281344819616400200514977928),(567,2804229396314603143186),(568,98966449619093),(570,139654017269942),(571,7890166852870213050042148180213786),(572,70126220865768382243831944),(575,71636714043979869497786549),(583,6815166956831374614784073030508569),(585,8855446081552406937695),(586,74961924220797439194628246),(587,5192923328738889292980019365642421),(588,122059818082454),(589,1139540462795399356),(590,562985691710423069),(591,136355549610089),(592,8707921668563799457955),(594,9371900854832250650687),(595,140203504967873),(599,136350717059177),(603,129208120000695),(607,274750365541539848),(611,8523323604744403304601),(615,7527145383217088184475),(624,8892389116999288594608),(628,9372081019710080008285),(629,125239032658703183214094897747641415933970),(630,846779545894019226),(636,1153060608600088763),(637,136355549347945),(638,508966138500866127),(639,8523489359),(641,34156102300112013117292591),(643,436899197338787871),(645,131955422748872),(649,12175328513094859710533),(652,1153060608600187061),(657,869298094457921700),(660,508960090381574223),(661,1080995317913739438),(662,38085258972482823352860702),(666,101167352135719),(667,9371765736944067092537),(668,8486484128450994774111),(669,8670929080881868193941),(672,873797844385079445),(675,1139543212648046779),(677,101167352160409),(678,210473383425532540429361463324),(680,1139547610426122409),(686,14757800629119163580434),(688,77380587593328782959190185),(698,1044962121035882659),(716,123153691680859),(717,15101239320),(718,864791195288797241),(719,1139539913442238657),(720,6715371508047794724962),(721,1148554809949610153),(722,139103993340097),(723,77380144857966262361792681),(724,495234048322953228158013022249),(728,1058449279075893407),(732,77380144857966264375058601),(736,8671010170415783207082),(738,524942193923226597285644402839),(762,37480242601799905119141916),(773,1044962120767660190),(777,1135030266232520916),(779,140204713124071),(793,22972025817643301749407765),(797,8781690619463602659478),(799,140202833862830),(803,140203907703009),(804,981901279884894272),(810,1148547113099731137),(820,3578961116714179567641),(821,1144045712696983711),(822,8855473088860479545438),(823,574473698252265855907775398024),(832,58829375463459),(833,14905446649199556313122),(848,8634112159975696490590),(849,1080992568865259558),(850,9371765728147974070329),(852,1135030266031145053),(858,628946083992661257482352296026),(867,1080990367829262441),(869,4464621033074113126441),(875,1121523313090642089),(878,67706635115487758793293976),(879,1040455772226789539),(881,1080994218401947820),(883,7379562404181669642273),(884,50033483948105),(901,61662338072320388378099860),(902,130306356609221),(925,138554573168874),(926,1071985919098437741),(927,15168192693),(929,138554371817629),(941,279805884750276590171549270063),(944,572014334193713231),(946,33854018603831621241389086),(947,252231819259592726),(951,14227824723),(956,4169459615448221360173),(965,1080956278068961333),(968,1144046262788341919),(977,954852741670437013),(979,572015983461146715),(981,8671014676765800259753),(983,495455339820146730),(988,7084234318181099282482),(1007,563009333559468092),(1027,140754603065569),(1040,12282405017),(1041,1058448729051619482),(1047,846777347407585433),(1055,3800475159739217780754),(1056,213859441066002),(1057,216058464321554),(1058,22971951976621062603735068),(1059,218257487577106),(1060,220456510832658),(1061,222655534088210),(1062,220457182003228),(1063,224855362748446),(1065,3252489),(1066,27203708975719462916685852),(1067,38388006958741292705030174),(1068,217708402933788),(1069,220457316237342),(1070,222656205258780),(1071,986394981894955163),(1072,213860246470686),(1073,1153027619828244635),(1074,217708537167902),(1075,3186967),(1077,3542202753600092225566),(1079,3219733),(1084,3252503),(1087,3219739),(1090,123153825914971),(1094,3219749),(1097,3219755),(1099,9298167936026592124982),(1101,3219787),(1102,314474552046647362073450242092),(1108,1053937981793280162),(1110,3219773),(1111,174277693636636),(1115,131954281685163),(1116,4169401060404647960601),(1117,3252549),(1121,3252551),(1124,3187019),(1125,140203773485279),(1130,13020618931),(1131,8855446067261507567676),(1132,64469768815927816256694085618174754841),(1134,8265006138413305036892),(1138,1071985919098699949),(1140,1071985917353828522),(1142,4169256927623446454313),(1145,5192923327529594511459018358603956),(1146,3136216739298148761625),(1147,112162871140533),(1148,17181958375),(1149,69823841733316148160954516),(1150,74962256325246109491724454),(1152,38388006967746843094941741),(1155,828762948092846233),(1173,5111761499046303390208771625255004),(1177,9408920470160737034395),(1179,1071984267951423590),(1184,9335133493865227919517),(1193,139654083764327),(1199,8265123229804727623734),(1202,279803768798023839199522947097),(1205,101167352111267),(1217,15772082339),(1218,9372067447880584749141),(1229,348491185430772843736423923608162993127604),(1238,1744968),(1241,77379554490089513994952863),(1248,1144046262452437174),(1255,53332622811168),(1258,127008827957397),(1272,140754603040993),(1276,382836758209134611),(1277,1153058409308160169),(1278,684597726600118325),(1282,1153060608600088757),(1284,9372081013107238641757),(1285,1153060608600187068),(1286,136355549855849),(1287,8744752085973725454484),(1288,100067638526034),(1289,572010485164269593),(1290,70126220825224439517225110),(1291,215509513912350),(1292,2877989338365145890834),(1293,31132717844420014532444178),(1295,68726725025845),(1296,69826370822199),(1297,106115422920858),(1298,139654084771951),(1299,139104127639708),(1300,69521499237614443184046118),(1301,38387527208270343327563806),(1302,69826572509278),(1303,2804202360970796040210),(1304,7822239208911122407465),(1305,69825498677279),(1306,819750801170038951),(1307,414377900465627161),(1308,508965588745117734),(1309,216059135492124),(1310,2878034374362090684444),(1311,140203773485214),(1312,554655172902065240907748671536),(1313,8781708649255543390378),(1314,123159530938493),(1315,13020651699),(1316,626468994619286449688080244892),(1317,139101912670395),(1319,69826370871343),(1320,15772475570),(1321,105565331120222),(1322,33249297426074484129325097),(1323,9445872497405590020283),(1324,17114710175),(1325,55617265986631460559954002),(1326,4464485897595689050132),(1327,69826572197935),(1328,69520614190264056617959496),(1330,69825901109295),(1332,130305752391836),(1333,414377900465430553),(1334,12175328522440708546626),(1335,1085496718316355754),(1336,132507192058014),(1337,562996688168656921),(1338,8855446067262916984984),(1339,864774697849176144),(1341,112163139592373),(1343,1153060608667033781),(1344,1148557009039663285),(1345,1121528264248836264),(1347,1044962122311262411),(1348,119855291154529),(1349,1148557009039884481),(1351,68725987041340),(1352,123159933780061),(1353,9298226489421435977884),(1354,139101912703165),(1355,9445602263833748308137),(1356,70729097265501268822294690),(1357,2398355985198288879658),(1358,77380144655277889508679840),(1360,106115154485398),(1361,69825498669118),(1362,1080973868242026588),(1363,139104395894977),(1364,140754603090151),(1365,140203236532417),(1367,842274297670394025),(1368,68725651284027),(1369,34156213151714340524974121),(1370,869297544702009494),(1371,139100771754138),(1372,9445818439363701506201),(1373,1139516821147672730),(1374,927844889882026142),(1375,1468216364308684869),(1376,8523472958),(1378,69826572509246),(1379,1153060609002537121),(1380,69825498570784),(1381,1148547113166889161),(1382,1085491218207809689),(1383,6936818043813102813333),(1384,103366643867802),(1385,8781695141208057634985),(1386,139104396091548),(1387,77380587593332631518388400),(1389,572010484359241759),(1390,1062978719843999914),(1391,252231819259576340),(1392,8781713157803040268458),(1393,508960090515644448),(1395,8892199941622327484576),(1397,7121289990348647768224),(1398,31132533399492327435911186),(1400,23576414949485369715179550),(1401,69825297129527),(1402,12483723315),(1404,1071985919501590726),(1405,69825095802911),(1406,1071984270166999079),(1407,1040455772226904233),(1408,69826370871351),(1409,8523224525002509672598),(1410,69823804902848700724215863),(1411,1085495069049110735),(1412,4686036011200463429685),(1413,846779546430947482),(1415,9334921797192333541524),(1416,2693476858882863341588),(1419,1153060607593291933),(1420,77078319276467674739884224),(1421,572023676820955167),(1422,2039904),(1424,113261980008599),(1425,1067481769648562348),(1426,869295345343209638),(1427,900782054391398492),(1428,70126220762173494508462216),(1429,70126220802705891154796680),(1430,819753549076562071),(1431,1153060609002741948),(1432,32342123319906909152313362),(1433,68725651284021),(1434,213310356422684),(1435,544971292999589924),(1436,633893008114343298655744934040),(1437,265743167897444377),(1438,572015983460884535),(1439,817073675336435017756311044138),(1440,544969643463712790),(1441,292764765124861984),(1442,1080990367828877417),(1443,30830043577578349324943378),(1444,61662153604879651886669980),(1446,27808430139939960274649122),(1447,2576106208444534757723646439161880),(1448,123153825882174),(1449,572015983528304678),(1450,4169450606599229481008),(1451,4169459615997977436233),(1453,292766415130648598),(1455,1053968769662468258),(1456,140203907596481),(1457,100064081485887),(1458,554657590975218587414949781576),(1459,1044962120432017571),(1461,10625896596390231154716),(1463,140754602025055),(1464,69826572542046),(1466,8892393620595224207441),(1468,436900847075991577),(1469,12684599388),(1470,69521499633979594676437088),(1471,508960090515800137),(1473,3136198723250170396697),(1474,77380144857966264442282185),(1475,103366643867818),(1476,508965588745117766),(1477,103366643851418),(1478,1058470169394167970),(1480,1040445327000658083),(1482,140204712902849),(1483,69826370871355),(1484,72846488535439421625344175),(1485,8781695141208057520291),(1486,15168192699),(1487,8892344065607301791925),(1488,824251651682721945),(1489,8523395668385687912600),(1490,58639839042330630196314265),(1492,12684599404),(1494,15168135351),(1495,594261999349702990724350877720),(1496,83569393803297),(1498,2039892),(1500,1747465382480486459),(1504,102266796671027),(1505,864793395251372142),(1506,563011532180070424),(1508,596756921522908011636685324451),(1509,140754603090095),(1510,441402796966109239),(1511,292766415130648614),(1512,1139522868931420314),(1513,869295345343127705),(1515,4612194984016065863753),(1517,554655172902200368687644819478),(1518,4685909894469723365401),(1519,4685909893919564898329),(1520,139103322218668),(1521,139103053717676),(1522,554657590089229868143734865940),(1523,68725987065885),(1524,9445872488058130366619),(1525,72846488539946320928448670),(1526,4169459615448221458505),(1527,131957302050973),(1528,127005875265686),(1529,864793395251372126),(1531,571990141984759834),(1532,1040432681274720425),(1533,167680758104094),(1534,72846562326919315621159088),(1535,8670987641972017627331),(1536,1008910231185637528),(1537,7527113854721228750996),(1538,70126220951332925597876386),(1541,123156108107928),(1542,4685981954812607684681),(1543,70124486750212318741995656),(1544,8892402629447102455981),(1545,67706967188409582498308248),(1546,129205234262179),(1547,69826371133531),(1548,69826169856094),(1549,495453140528062499),(1550,279803768207655981692475416604),(1551,68726725288027),(1552,103366643736739),(1553,12080996517),(1554,1153060608667033787),(1555,1058449279075893423),(1556,13288783967),(1558,8191246112243277250598),(1559,981901275388715101),(1561,873801694353571999),(1565,69825498374175),(1566,499930348655099951),(1567,77379554418017075207798958),(1569,68725986730013),(1570,88517196349520),(1571,34155991790794803000041513),(1572,1067481766225600674),(1573,1058449279075893421),(1574,2213861519564692922413),(1575,132507057873052),(1576,1058458075168858268),(1577,132507192090782),(1578,9445818439364976697504),(1579,1769956439361036347),(1580,1004406083547447455),(1581,106663500783767),(1584,77378373745326615895974041),(1587,1040456322788008085),(1588,9298113881829974696000),(1589,1040437629345521833),(1590,34155733437290882011734075),(1593,123159933067357),(1596,1153061708514468033),(1597,103366442524835),(1598,116556621914203),(1599,1071984270166769859),(1600,15772180658),(1601,9482711950605160300746),(1602,138544572702740),(1603,15772065955),(1604,69825297080375),(1606,1040448624059105429),(1608,77378373745328265700458671),(1609,508966138702258250),(1610,8855491097757471195195),(1612,1017936125225369795),(1613,71939757146614470708412578),(1614,8892402629447102578844),(1615,8892402629444485013660),(1617,4464440855001540362265),(1618,819747501359702073),(1619,7859182271295569412253),(1620,34155733437280435375947804),(1621,72846082535912671599263897),(1622,130857655820451),(1623,17114587310),(1624,279255616248537126),(1625,100064081723451),(1626,4686035980413936533557),(1627,105565599555647),(1630,279803768797816672516346986524),(1631,32039412254177979615526942),(1633,508960090515800141),(1634,22971951954095916701679640),(1635,9445872500703588040899),(1637,153387106943006),(1638,53881573171253),(1639,1153060608600088769),(1640,3578961118364319547421),(1641,124806919282838),(1642,1144019870952112191),(1643,38386272807148185243189276),(1644,4685981958660092715049),(1645,1008921229187940551),(1646,571989592027619350),(1647,126452360945775),(1649,8855491107651666583633),(1650,4685954937063872061481),(1651,4169401045560368373785),(1652,292766964684890131),(1653,101167352135833),(1654,4464621008333893500969),(1655,29017208394613598349262876),(1657,436900847008981065),(1662,58829979541554),(1664,14499483147946537852953),(1665,109962438058089),(1668,70730425489613121574019180),(1669,129208119943349),(1671,69825297129531),(1672,218259165700130),(1674,4464404833902310891568),(1675,213860716535842),(1676,436899197338689561),(1677,131956831412335),(1678,572019281995718711),(1679,1744920),(1680,737844302235972945069583220773),(1681,8855473106448706035808),(1682,544967994061987881),(1683,1769967986112372780),(1684,21103583724320458166969515725975396370),(1685,128657827389637),(1689,3837283095438514528281),(1690,2089050),(1691,31434764786843090300485657),(1692,139644487065691),(1693,3136239257296285614109),(1695,3578961116714783645727),(1696,106664977424546),(1697,4612194985665399988265),(1698,2039880),(1699,102266125508775),(1700,12215287859),(1702,109958746873937),(1703,131957099847791),(1704,105557210390581),(1705,106664977424553),(1707,69825498677327),(1708,4132561623149539852316),(1709,3136216737648679919641),(1710,50583239565331),(1711,2251540603391880423469506143387666),(1713,1252017190694215701),(1714,1967604204936899590316472741904412),(1715,216059739791394),(1716,10182981076687983411221),(1717,1144037462735388731),(1719,436900845263757333),(1720,1032282),(1721,50583642480708),(1723,4169459613798484254789),(1726,6693504686254801415542853827993619),(1728,3136239257294674796552),(1729,8855473082259450224692),(1730,292768064599400474),(1731,563003285439995957),(1734,1008922877649961085),(1737,29319255323512129057988617),(1738,90069069184355891866329122),(1739,7084387493900917923864),(1740,1801489334609272867),(1741,77380144857966262831554733),(1742,423388948615307290),(1743,22972025781609006702493714),(1746,13624737989),(1747,495453140527947811),(1748,29017651170518961221894172),(1749,1121523313090666665),(1752,106664910143639),(1753,23576414872910430543773720),(1755,68727060471853),(1756,589848),(1758,8781695141207789322393),(1759,37782510824075525962006553),(1761,38388006895683750760767516),(1762,986394981894971547),(1763,1765480878152605755),(1764,562984042241605677),(1765,68725651234845),(1766,68725986779165),(1767,68727060832333),(1768,1747465382480584763),(1769,1044962122311000235),(1770,544964694721716244),(1771,4169256928723025199151),(1773,58830784970802),(1776,83419239239165634297397269),(1777,572025879736836155),(1778,4746499831681866260926254182637633),(1779,69826572148783),(1780,3136275284443231682585),(1781,5608193044511761702944),(1783,1843224),(1784,1843284),(1785,1085496718316200105),(1786,69825901322319),(1787,252231819058339862),(1788,1765463286167887918),(1789,1765463285496799278),(1790,100065961246871),(1791,17114603713),(1792,14647178710371409477650),(1793,17114652879),(1794,869297544567750809),(1795,106665581404329),(1799,990912328102273181),(1800,3579078224600491270169),(1801,67706930285913130943316006),(1802,139101912670389),(1804,153824911901540238392472745097629421240338),(1806,109959283810407),(1808,9335137999664885547210),(1812,9298023806542851833880),(1813,8892393622247847714991),(1814,571987942693027887),(1815,824254950418882710),(1816,9335124487216131694765),(1817,68726724976693),(1818,1139534415548391612),(1820,8781690616714286678185),(1821,69826572460111),(1822,279807698175895011507852288063),(1823,4464494904794943995929),(1824,69825498406943),(1826,869297544567865514),(1827,9334921795542864658580),(1828,1139516821147631786),(1829,140203907621057),(1830,79791760677935710749245460),(1831,8486502190135484366998),(1832,22971952030670855738851356),(1834,465521978620982868001753358418),(1835,4685725226541284319257),(1836,698225990808482368784529850389),(1837,571987942693027871),(1838,1751970081485447198),(1839,8633918497494601580698),(1840,7084369478402897322069),(1841,4685905389768638054430),(1842,69826572542014),(1845,1135039063197196380),(1846,71335294362929935181734050),(1848,1148557009039925429),(1849,292768064398008357),(1850,2398355983549021437997),(1851,4169459613248728408112),(1853,68725584338964),(1854,68725584339004),(1855,1139513522209980564),(1857,140204713058539),(1859,38387859348753308000378921),(1860,106115422937241),(1862,8523096095),(1863,572014334193557542),(1864,126457259958377),(1866,140204713058526),(1868,15906611389),(1869,3579051192005664382998),(1871,8892402629997260054577),(1872,69826169856062),(1873,100617260679327),(1874,140754603040999),(1875,1062978720179380399),(1876,101167352135839),(1877,869295344739205270),(1878,3579091739247865643085),(1879,1071985919434211494),(1881,56826302738956096959217826),(1882,1008927823371681944),(1884,1139543212715417820),(1885,9408979025202566103221),(1886,1080969476370210990),(1887,130305551278274),(1888,121508585619613),(1889,34155032438498081972142108),(1890,309508586679025420711510655004),(1891,436900846606229533),(1892,571992890495377446),(1893,4132561623149070090268),(1896,1765480877078749217),(1898,13020602547),(1899,29319956425899265936031800),(1900,37782510959185164251922488),(1901,1148554809680863401),(1903,140204712976577),(1904,2576175533993429225342048097722412),(1905,9445818439364976771245),(1907,100066833408057),(1908,1153060608600146101),(1910,139104395993275),(1911,1085494518890488010),(1913,68726658080845),(1914,1121525515335098537),(1915,572010485097439291),(1916,17181958379),(1917,68726725288013),(1918,954870333856481429),(1919,139100771754154),(1920,140204444573889),(1924,6936804533563976671400),(1926,1080961229026320552),(1927,6936818044912346136743),(1928,130307363242181),(1932,68726725288021),(1933,9335065923376331030688),(1934,1049439330438029462),(1935,1148557008301629628),(1936,490928097672495149),(1937,1139543211641413813),(1938,1035952722691031239),(1941,614090803816416128958354473145),(1942,1058467972988494019),(1943,68726725025851),(1944,69825901084719),(1945,1040437629077045417),(1947,69826572116015),(1948,1071985919097937995),(1949,589330491430234693269357027410),(1952,562996688169050185),(1953,68725181423645),(1954,68725181521949),(1955,837759151493054619),(1956,1153060609002799285),(1959,8117526770766685905051),(1960,572019282062999599),(1961,1153060609002922204),(1962,126457461932231),(1963,572010485097439287),(1964,59929893904416),(1965,490928097269751840),(1966,878300893853974677),(1967,1121525512113922216),(1968,1148557007965921461),(1970,8781713157805590405283),(1971,1139540462862295221),(1972,11476992165),(1973,819753550150434983),(1974,69825901371471),(1976,878304192523108507),(1978,54432000286740),(1979,810737553594581141),(1980,100617462005913),(1981,102816686727334),(1983,572025878663094352),(1984,126456052408487),(1985,563003285842698299),(1986,571989592027619366),(1988,1153060607593291963),(1989,572010485298888735),(1990,869295345141883030),(1991,1148547113099509926),(1992,4464607518428148195369),(1996,1747420847360221218),(1999,102265051635863),(2000,1135030266232471725),(2003,106664641708181),(2004,2576143350272859847990536810676254),(2006,70126220762172394527023240),(2007,932356736383549611),(2008,869295345343258793),(2009,8523323606392395554974),(2010,106663500832919),(2012,72544035543945052127821936),(2014,4169459615997977436239),(2016,8670888555082895777973),(2017,68726725238869),(2018,140203236507823),(2019,70124376051731828506411144),(2020,562999986905235482),(2022,8892389092256921264297),(2023,1139516820879220884),(2027,1153060608599826522),(2029,71335294344902343740719266),(2030,8634085149369223168093),(2031,8892393622246505341086),(2033,9408839380075791401135),(2034,819742003801809045),(2039,9335124487216131555484),(2041,1067454278904684692),(2042,1148557008972718273),(2043,8634112159975964926046),(2047,17114734817),(2048,100617260703897),(2049,8486367065098930667583),(2050,105565331071033),(2051,9335137999664885350570),(2052,8855446071661164691550),(2053,8265096208206829166646),(2054,140203504943279),(2055,31132976175410885589000222),(2056,32946032777861764011687964),(2057,126455112474729),(2058,846779546229645475),(2059,76472601789873624123146395),(2060,38387527320874626991898654),(2061,1148557009375428795),(2062,1139532216055341243),(2063,481941790480883765),(2064,1148557009039925461),(2065,69826572410959),(2066,6936804533563976655011),(2067,4169401045560502591513),(2068,1139547610694721729),(2071,1148557009375371445),(2074,17114833121),(2075,1139539910891815085),(2076,508965588677615657),(2077,7527140876319328665753),(2078,71939794188730202393526444),(2079,56826302738952798155849876),(2080,140201021522070),(2082,1040432681274720431),(2084,1080961229026295973),(2085,71939646596776409353871518),(2086,4464440851152175808532),(2088,100617462079657),(2089,140203504943311),(2090,594281343638898662748470952072),(2093,1252030385236402197),(2094,8523395661787611512982),(2096,127005875413161),(2102,1071983720075387046),(2106,9371954865034578108441),(2107,140203236516023),(2108,17114652855),(2111,1148525119041421462),(2113,824256600089108630),(2115,9372026979811342073950),(2116,106115154362521),(2117,140203236507831),(2120,6936804533563641110676),(2121,36574175493945281862967337),(2123,8707921672961711882405),(2124,140203505017054),(2126,1153060609002479789),(2127,633893007081303109781094121628),(2128,72846303896839356083912840),(2129,9445602261084432310432),(2130,481942341645885481),(2132,3136320327037581959197),(2134,32946217245302501107204124),(2135,2089281327771814245127791571091474),(2136,29017651170518961557438492),(2137,1139540462862434491),(2138,123159530414173),(2140,628950013665729859171968057531),(2144,15705358435),(2147,128658296529007),(2149,7859182273494592667801),(2154,495454789863006246),(2155,1144037463138140328),(2158,72846562344933714600403120),(2159,128651384119358),(2161,68311909709049317496742046),(2162,138554573144173),(2166,98964435640381),(2167,105565196886077),(2170,131957099831356),(2172,102265185853589),(2173,918840439406411930),(2174,7121267470700773654676),(2175,1040440927611838622),(2176,414377900465627165),(2177,986394983572717723),(2181,959373385405841557),(2182,100067638714425),(2183,106663500767381),(2186,7158165463548002844821),(2191,7527140876319328600212),(2196,100065759666233),(2197,14966317166),(2199,918837140468826260),(2202,1071985367463542883),(2206,7158138430403755819156),(2210,105565599539292),(2213,102266662002780),(2216,824258248953856148),(2223,4464575970687882510377),(2225,9372026984762097524910),(2227,71335294173757310892351652),(2229,8707921672961711890605),(2232,1080992568865448047),(2234,105565600006207),(2235,8892344065607301767337),(2236,15168102581),(2238,8633941019887630368831),(2239,69521499633979590984949856),(2240,116558635663509),(2243,102266796236894),(2245,128658296528990),(2247,122608030015637),(2252,8781713157804248031390),(2253,139104395993269),(2254,633893008114343298656080625822),(2256,105565599539308),(2257,15503630499),(2260,105565196886108),(2262,6936804533563976687785),(2263,9408879933363896836265),(2265,129208120000693),(2266,8855301948775836131449),(2268,436895898602479645),(2272,68310876637340193592213667),(2273,138551351525468),(2274,8855473085561676226654),(2275,102263104979009),(2276,1058448727709048926),(2278,139650460467310),(2282,959372836052836505),(2284,8855491099960185708638),(2285,5030513005693503166717893411012756),(2286,12214296627),(2289,46734747664413),(2291,77379517465979383048380571),(2292,382851052867067929),(2293,70427050282542497671733408),(2297,4169459615997977174063),(2300,846777347407683748),(2301,436900846605934617),(2302,71335294196275858717909156),(2304,7121289990348513550496),(2306,8486367067297953923135),(2307,9298167936026860560442),(2309,671067132951470102),(2312,7379562422875380580415),(2313,1080995317913796767),(2315,896286152016592999),(2316,1058463023441027221),(2318,1053968768856743995),(2322,628946084214071732561583390922),(2325,8707921675710759395486),(2326,15168135349),(2330,1144042963649167542),(2333,7121289988698977624212),(2338,846777347407716521),(2341,1067459227109703853),(2343,1080992568865447998),(2344,918840439406518426),(2345,810731503931039785),(2352,8855274924975357558894),(2353,594281949282472113186041315432),(2354,7822284280644410130516),(2356,756688308402659385),(2357,105565196853305),(2359,314474552489445781036144640044),(2360,1787985683558973458),(2361,9445872506202152771771),(2362,680074332206211092),(2367,139653682085999),(2370,18777576763039185889032050067512737820),(2371,596758434229893701691321483425),(2372,79792941377660964045127704),(2373,4169256925424154697760),(2375,873799495062012066),(2378,9371810764144247578657),(2383,2804229396314603225116),(2384,3136198723248962347016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2444153 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x32ba2f9c34b120d 0x31e412546379796 0x29c4825424b903a 0x2d9c035463d97a6) (w 0x1b6c1a28aff142a 0x3da473f406b88f6 0x1b245ab46439dfe 0x154c2e985668c97)) (q (w 0xe0407b81268cbf 0x2f9c5a7412786f2 0xeec212466584d2 0x9b61368f0c8ccf) (w 0x3a40048541207d 0x218c21181590542 0xd441dd8a230cce 0x3652333c81b00b2))) (q (q (w 0x1f0c5fb83810462 0xd402580491142 0x38b472d85091abe 0x288464483f919ba) (w 0x46af4049856a 0x257c51089768097 0x25e2338c7f7182e 0x1fdc338895f1442)) (q (w 0x1a1c3448fb48ce3 0x1b6c34282d08ce7 0xf44408849685a3 0x7ac17c449780b2) (w 0x1ae41778f6b03e2 0x1f4a0f5ced50582 0x2343ec469f9506 0x27b435f89a8811b)))) (q (q (q (w 0xa944f446a7a4c6 0x76482a46ad93ca 0x1b0e3ea86ac8d5f 0x1c42366c3ab19a1) (w 0x1c8459a46d19e12 0x88c0c646f18e46 0x1bce3a991f2831b 0x13d237ac05b0fb1)) (q (w 0x36a22a7c54f0e76 0x23dc1c646f7820a 0x1c160cd80f88e07 0x2baa390c2c91cbd) (w 0x9645a94723868a 0x28ea12cc74f0f36 0x1f64082823109a2 0x1d3c64987af0fb6))) (q (q (w 0x9645628131142e 0x1fda12ccb710d7a 0x1af412c874f09fa 0xcfc35581d484b3) (w 0x45e466988090622 0x1d06346871489fb 0x1d260a783390821 0x2a523a9cced125d)) (q (w 0x1dd654587eb0c1e 0x1dde49d8ef71245 0xc1e46a83072279 0x2b543f78ee317c5) (w 0x6fe34381be8f13 0x1c5a3c9c3d11c69 0x42423d2c6850efa 0xb04073435586aa))))) (q (q (q (q (w 0x1ece0cd915081cf 0x20c5f187e506a9 0xd561f489ea8107 0xcd405b905b0171) (w 0xf6417940b9829e 0xb0c72241198232 0x111423e9224866b 0x1eee3aa8a16888b)) (q (w 0x14fc2a2843d0079 0x6c4365443da1ba 0xebc7ad87da8a7f 0x1f463a78ab28f93) (w 0x12823e9cc730fb9 0x183c5f186010432 0x292c80b84ec8943 0x13b63078be30c02))) (q (q (w 0x1f9e1e8807d0fe1 0x280a400c47d17fd 0x20164ec89cb182e 0x127a29cc74f0a71) (w 0x27aa40ad029154e 0x21c516481f9fea 0x192a415c9e10b5a 0x20b64a489431b06)) (q (w 0x305a431cc1713a5 0x21a64d189a70e9e 0xf4c20d8419181d 0x207c7fa882a87a7) (w 0xf4c86b44198b3e 0x3fd4814859f00ce 0x228c1194067999e 0xfec43082390f3a)))) (q (q (q (w 0x1fdc56286270c4a 0x25dc298874f01e6 0x27144d089c9128e 0x8d611a823287a7) (w 0x1e7c3a78531134d 0x218445182350f36 0x274c6f38e411c76 0x1d3c325423581e6)) (q (w 0x243c48489130837 0x8d64f282350666 0x26044bc841b12f9 0x20b44a8441b92e6) (w 0x1c644f3841b046a 0x101c30080670fe2 0x40a440a859f154e 0x19e40f8589003a))) (q (q (w 0x19c203841907a5 0x167c40a881f154e 0xe32033caa713ca 0xe8406e8e0f009a) (w 0x10644f2404d8c02 0x40a485c87190d6a 0x19c1e0804d1fea 0x28f211acaa70b3e)) (q (w 0x284c6fa814b0ec6 0x124c4e5880519e6 0x26ac4ec891713de 0x271c60688688297) (w 0x17445f1822b0296 0x19c1e0804d046a 0x167c7fa8589103e 0x1362cf89d3154e)))))) (q (q (q (q (q (w 0x1ccc04281090c85 0x2f8a033c2c3144e 0xb0c03390b9206e 0x3fd42cf9029154e) (w 0x9c4176842080cf 0x145c0b2803d23fa 0x1a2c38887150f22 0x19c44f5414ba216)) (q (w 0x19c34587110e8e 0x432c0a58fcf0936 0x1fc4250861117c6 0x2a9c2cf8ff507a2) (w 0x3e444b74235809a 0x19c450389f51276 0x25bc0d981e287a7 0x26c44fa891d1276))) (q (q (w 0x14e42494419940e 0x10648e2841b9a46 0x8d41e6867707a6 0x52c88f8fcf031e) (w 0x40a455390cb0212 0x19c24d84a10b3e 0x183c5f186111fea 0x52e02683d10fe2)) (q (w 0xb9421085891d69 0x145c01e91fd04e2 0x1f1438887150f22 0x3fd42cf8aa70296) (w 0x1341e887f117c6 0x471420d86708297 0x52c121833113d6 0x2a9c24d87f117c6)))) (q (q (q (w 0x19c1e88ff50b3e 0x37f4614414b809a 0x107421f811d210e 0x447c17c85771daa) (w 0x458c2c04235810a 0x4745758dfd1936 0x80c1c181d885cb 0xd3c08482e5083e)) (q (w 0x10fc220800d022a 0x8d42bb8f1108be 0x162404286e5003a 0x1ccc39a80851f9e) (w 0x19c0a587e1144e 0x333c7fa804d07a2 0x249a026caa72052 0x2e2033c5a916ae))) (q (q (w 0x2e600986691996 0x10520a5c10d0271 0xb4c79642358cae 0x1862172c0e505a7) (w 0x884760871309ca 0x204c55443cd80b2 0x2de00980b687a7 0x1f1a20cc2731469)) (q (w 0x468c885441b9e22 0x20e409e8eaa883b 0x17477a82d3042e 0x1b644fd8df30dae) (w 0xd3402884b70392 0x2d7a028c0e5026e 0x7040c6405d9dfa 0x2bec1348a16827b))))) (q (q (q (q (w 0x85e3c5897a831b 0x12b42558209145d 0x1f0c37d86fd0576 0x44608881688413) (w 0xdac5e088f5136d 0x252c488839700ae 0xb4e2e988b880af 0x36fc356434d934a)) (q (w 0xc7e1a6831f07c6 0x46ca1a6c3a719ad 0x4dc14c89c105ca 0x25ec4b18c890c3a) (w 0x252a172c9eb01ca 0x274c3ea82e51b0e 0xb962af80e512f6 0x8fc4d28ee112c5))) (q (q (w 0x27ac2f387dd0fb2 0x274c17289c70b22 0x10c07a80d085cb 0x252c68c891081a3) (w 0x157c09b89c701eb 0x2eb48a5441f93a6 0x274c2f386f50d0a 0x165420f444185ca)) (q (w 0xae437a441f8882 0x157c6d589d30bce 0xa4e20f829305ca 0x271c31085911549) (w 0x157c2f38293026e 0x35aa149c9d313d6 0x39414c897b00a2 0xb942af87d5026e)))) (q (q (q (w 0x19dc79c40518526 0x296c3ec86f50b6e 0x1d1c31085530bce 0x107c1a186210fee) (w 0x27ac4e98051138e 0x179c4fe405185ca 0x1644e3855313a6 0x179c37a429380a2)) (q (w 0x14477c89d30533 0xf482986f485cb 0xc24054857b038a 0x1444e985e70616) (w 0x24aa20fc2e50f9e 0x252a220c2c10592 0x3d7c12a42938526 0x205c220841f0526))) (q (q (w 0x1f542c882e51026 0x165402889d30bce 0x41dc028908b04ab 0x1b4212ac25500a2) (w 0x46a41ca87190586 0x179c73e87d9228a 0x179c34286f48527 0x3a9414c42e593a6)) (q (w 0x426220fc05113a6 0x1dec17286b10af2 0x1f34149444180a2 0x271c4e9877b0882) (w 0x107c02882e500b2 0x23e2149c9d30532 0x1441498299902e 0xb9665788088527))))))) (q (q (q (q (q (q (w 0x1b6402886b7038e 0xc7c488441f8526 0x26444b1922d12f6 0x1644e389d306a6) (w 0x19cc2c8859504aa 0xa4c36c8caf0b02 0x107c3c38785007a 0xa64730431f80a2)) (q (w 0x1442ca8255063e 0x44f447b80a48533 0x3b5402f857d082e 0x153c2b383571f5a) (w 0x132c76d83d31cc2 0xa64241848108c2 0x1b642d18591003a 0x184c4e985e70526))) (q (q (w 0x271c2a987d50abe 0x165412a805100b2 0x2d605a8050814b 0x269212acbb11321) (w 0x27844e9859117ae 0xd82052c9e3014a 0x3c044c885950bce 0x274c0288591014a)) (q (w 0x14405a89e480a3 0x10418040518b1a 0x29614389008083 0x1a24343854111f5) (w 0xa4e02889b6816b 0xa6657d8df510c1 0xc7e19e8545173d 0x16da1a9c35b18c1)))) (q (q (q (w 0x37da1abc4ab0bb6 0x3b5c57943d3855a 0xa9a20bc32107de 0xd041dd84251062) (w 0xcec69b416182c2 0x107e2a29176854f 0x48e20781230829 0x6161f681850821)) (q (w 0xbfe0dc83eb05fd 0x4a7a1f6c23f1d95 0x49a418144418006 0x118643f80d08607) (w 0x2942249d01d2035 0x370c856449b8582 0x2f9c32d87d90fba 0x132e76a8b8c896f))) (q (q (w 0x2cba29cc5d716fd 0xaf410444938926 0x28cc33242098f86 0x28cc6ab8af08a8b) (w 0x15f63b487b48a9f 0x16022cfcdd3044d 0x16c50f45a988f6 0x18666b78cbc8c27)) (q (w 0x3942321c14b0715 0x5bc10746658202 0x18fe31f883c841f 0x2ee2334c2a31955) (w 0xcba338cde710c2 0x19ce21086dd026a 0x2c8a358c33d0582 0x169453f879304a2))))) (q (q (q (q (w 0xd3c21142519052 0x57c04546b58546 0x20a454a8f1b0846 0x134428088548117) (w 0x134637e86ff0cfe 0xf425a8faf099d 0x356110821b01aa 0x9863fc826109a1)) (q (w 0x3a8460c813115e1 0x429433c876119ca 0xab471644b58d8a 0x395c0498a1a899f) (w 0x52c1c9450199ba 0xda20a5c2c90716 0x1a5203dc07b2216 0xac41598a5f15da))) (q (q (w 0x65233cc74f0f7e 0x210420a888b0512 0x15a42b3844f01fe 0xb8c3e082b10566) (w 0x841d58d3b00e2 0x31b46734021865a 0x3fe086800880e3 0x32ba171c61109d9)) (q (w 0x2a4a196c8090442 0x32bc11083cd1d82 0xcf441086728757 0x18dc5b043cd8582) (w 0xd3c0d044ed9036 0xeec16182f705e6 0xedc01187288ce7 0xede11f88ab11d6)))) (q (q (q (w 0x7a33fc3ff1e61 0x1d4417e401f8a5e 0xecc39387de85fb 0x1a6c33d846c8d6f) (w 0x19483646d18d2e 0x3ccc75588d50152 0x47aa36bc6850392 0x120435c82ef03e2)) (q (w 0x3043128a168dbb 0x1e1e15988468f0b 0x1fc4570821b17c5 0x124e40684928f23) (w 0x20bc56881390615 0x343a3c9c2c30682 0x1223e6c3e91dae 0x12656082b50096))) (q (q (w 0x21fc51d822d06f9 0x12e1f48ed1081a 0xb0470a882f1691 0xb1c2ab8d5e845b) (w 0x99c182437d8ace 0x99e43388611ac6 0x3342020c0450081 0x21b402080730202)) (q (w 0x3d6477d407384ce 0x2f9c4e78b3484cf 0x3a6c0478494860b 0x37c87f440d815a) (w 0xc445f880c5060e 0xb242c0848119d6 0x417418840c58146 0x1a2434381cd1b62)))))) (q (q (q (q (q (w 0x7361648bad14a2 0x1b141b4853516a5 0x1459f430783b6 0x3d9229ac1bb02e6) (w 0x1d447de47cf8d1a 0x32a429f47518d7a 0x1d6c20a8123029a 0x47ca091c2890d7a)) (q (w 0x1ddc492453f8e9a 0x4a2c1d48a3c8eef 0xc567618315082a 0x16342af8a91146d) (w 0x252c48889c70aa6 0x27a402987df8b2a 0xa4c4f4405380a2 0x20166fa818c8527))) (q (q (w 0x26da409c68b1a81 0xe42029c0e500a6 0x3963458707001e 0x263a029c58700a5) (w 0x307c3ed8949075a 0x11fe47b847e875b 0xb2464081511b61 0x4d609a81648e0f)) (q (w 0x596013810d1531 0x205627984e50e25 0x2f8c40bc21b071d 0x39240fc4f90fca) (w 0x20ae3e380e58f8a 0x263a1c7c419071d 0xa4a416c98b0ba6 0x14c437348398b0e)))) (q (q (q (w 0x22a2373c65b0cba 0x2dc4d2417d82fa 0x2de4e9892f1222 0x2ac241cc2a51071) (w 0x262c4da8137185e 0x1442c6805312f6 0xd0c405869e90ab 0x163402988f28687)) (q (w 0x21a602990d68d3f 0x2d2436cb5b1321 0x2ac44c540b58f8a 0x25ec2c382b710e3) (w 0x21d64f4805100a6 0x3a9443dc985136d 0x21f615c89c7163a 0x18844db85d30dcd))) (q (q (w 0x271c43e880b13d6 0x16442c38b1d0572 0x28844f542b990ea 0xae405585a312c6) (w 0x1ff2055c05312f6 0x26444f583e90c42 0x2c74029897b1016 0x21ea15cc055138e)) (q (w 0x27aa2d1cb1d0fe6 0x271c15c85a311f2 0x161c43a80ab00aa 0x1b0c43a40ab8b2a) (w 0xa9405589e48573 0x2a2458e40ab90ea 0x1a14177873e8b47 0x1b0e3a382a50646))))) (q (q (q (q (w 0x1b6415c87cb10f9 0x1b0c15283230b0e 0x3072055c8750156 0xe2451f42b9829a) (w 0x14ee174853a8713 0x27ac31080530cd9 0x19b658e8137138e 0x1b0e2e88ebb0d51)) (q (w 0x1b0c77c880b2385 0x161c09b858d0cda 0x27a2361c0530156 0x161c36182a510aa) (w 0x168c4f546c38156 0xc8c02a80ab0686 0x24d21a1c6c3054a 0x24a447f892705a6))) (q (q (w 0x295402a89c7054a 0x25ec152832307c6 0x376c4ca42d380a6 0x27842c382d30c92) (w 0xd0c4b1859d056a 0x25ec15280550d8e 0x1b0c0558b1d00a6 0x161c05340558b22)) (q (w 0x14436185910d8e 0x20e402a89e90156 0xadc028887080ab 0x25ec152858713d2) (w 0x161c33640a780a6 0x26441b089e48157 0x2a4458e80a70b22 0x15436181a50b1a)))) (q (q (q (w 0x266a02ac5950b0e 0xb72053c69f1df2 0xd64194806f1aa2 0xabc02a8bb50b2a) (w 0x1654488805312f6 0x29a0d2c0551296 0x163402980ab1016 0x69409b883900aa)) (q (w 0x2ed402889e90abe 0x25ec2c38056814f 0x264402a8053014e 0x3e9c5af40558b2a) (w 0x35145bf86ac80af 0x1f7c5da40a780a2 0xa4c30b80ab817e 0x5c4a240bf8b0e))) (q (q (w 0x25ec4f4858700a2 0x1544434405380a6 0x15402980ab017e 0x21c05340538b1a) (w 0x27a406c8a9113a6 0x163402a89b700a2 0x21c7808496810f 0x26dc02889e9054a)) (q (w 0x161c2c6805500a6 0xb240c3831080a3 0x393c2c1864e80a7 0x37c01e831103a2) (w 0xb24029913d2206 0x84c5854055975a 0x18fc84c40878786 0xe4a053c0511d4a)))))))) (q (q (q (q (q (q (q (w 0x2ae1fb838b01fe 0x397c11380270271 0x24cc05e8a58817f 0x1444f340d98592) (w 0x75435582e481ff 0xb2418887c7030e 0x27a402d83ac826f 0xc2c19f8059138e)) (q (w 0x4e655a8fff0592 0x24cc5af816501d1 0x7240e08e5f0272 0xb2402c8311026e) (w 0x397c05f8642826f 0x2fc1e580aa817f 0x2ae1648059026e 0x52c13a857b1011))) (q (q (w 0x3a205fc0ab00b2 0xe2c1c98b5f021a 0xc440e5827303a2 0x1640558037017e) (w 0x307c4f440ab8592 0x316c2c040bf93a6 0x4e62768990826f 0x3afa0a5cc27195d)) (q (w 0x52a0b2c5770b0a 0x320494741a596f6 0x706643833f0582 0x27a44bd8c731561) (w 0x191c741813900b2 0x16487687d28397 0x3a0c323813913d2 0x274c12a86628427)))) (q (q (q (w 0x1641d588088527 0x72c3b586471d06 0x15dc19688e8854b 0x320490c8585054a) (w 0x72c10982c30ed6 0x20240d289e8854b 0x191c02c86a90586 0x84c3b581cb1d06)) (q (w 0x53432e41a5854a 0x4ac13488608397 0xa960548b028427 0x470215bc6851e49) (w 0xd6c00e42d38336 0x144506432383fe 0xcb602886ea8653 0x1b921a1c0510dd9))) (q (q (w 0x1442d5435980a2 0xd86028883c86b7 0x20ca1c9c051106d 0x1441b243ab80a2) (w 0xeb6028883a86cb 0xda21e5c0511069 0x1441b3436980a2 0xf8e02888fc86cf)) (q (w 0x42e21fbc0511e55 0x1441b1455180a2 0x12be02884ae86c7 0x10da2c3c0511631) (w 0x14424f443780a2 0x12560288494893f 0x13ea2c6c05123b5 0x14403d44fb80a2))))) (q (q (q (q (w 0x1036028840c80f7 0x35aa028c051060d 0xc1e184833d068a 0x10522c8cdb10621) (w 0x53c19c86611d3e 0x280451689f28b2b 0x168e0518e2e8b3b 0x16422d5c6bd0d2d)) (q (w 0x1f1434481d10d0e 0x143424c848483a3 0x1f145fc44998b02 0x271a286c6d515a6) (w 0x72418745918b9e 0x172e2e589c6861f 0x1432187c0a3061d 0x443407f450d94e2))) (q (q (w 0x185e0d289ea8b9f 0x200a31fc6890dbd 0x121c7484643901e 0xb8e16782e28c8f) (w 0xc3a06ac22301a9 0x1a142e0430f8696 0x170634287aa8697 0x110a324c34f0e15)) (q (w 0x20a42b0444389c6 0x14ae13b852a8ac3 0x41b20bac81b02e9 0x1a2c400466d8d0e) (w 0x4f6167813c8d3f 0xa92116c3410459 0xac60142a58596 0xb3e3608c468597)))) (q (q (q (w 0x34ca1e7ce4b079d 0xcec58846a98d9e 0xa9e36782a68d57 0x1e4a1abc55306ad) (w 0x46d407f405980b2 0x46e08d81888d5b 0xd320c4c6d30c79 0x17746be434d874a)) (q (w 0x111634584448c7b 0x1b720d7c3ff035d 0xc6c26746c18d0e 0x1b0e3ea8e6a899f) (w 0x7aa124c2c10491 0x1e5435341eb8f8a 0xc62ee80308d4f 0x301213ec27d0505))) (q (q (w 0xa0e343800d0902 0x271a25dc4bb138d 0x12cc4e344c38986 0x190632089c68967) (w 0x271a260c4c1138d 0x17e44e345f78bee 0x17ee2fd89c68bf3 0x271a2fec5fd138d)) (q (w 0x18c44e3462f8c5e 0x18d631a89c68c63 0x271a322c645138d 0x18044e346058c0a) (w 0x38e07189c68c03 0x271a06ec0dd138d 0x181c4e345c38b86 0x180e30189c68c0f)))))) (q (q (q (q (q (w 0x271a2ffc5ff138d 0x16fc4e344bd897a 0x1b1e42f89c68b7f 0x271a367d103138d) (w 0x17244e346d99b8a 0x171e2e389c68b93 0x3aa2e6c5cd138d 0x16b426240eb8b5a)) (q (w 0x13262d684c8898b 0x3a2077c5ad01dd 0x16b400440e98b5a 0x2e2d6800a8013) (w 0x193a30ac5ad0c29 0x20443ba45ad8b5a 0x96638d82588c9f 0x1112013c0270235))) (q (q (w 0x17b40e5411b8902 0x92619e82488397 0xa4217ac33f05e9 0x1afc33c42338466) (w 0x1e6c26c879c8523 0x73e0e78308888b 0x14c43308cf30571 0x187c2ec8a3c8cf3)) (q (w 0x364c57186630c46 0x1b2c248848d1aee 0x14c43ce82810472 0x3d642ec8ec28dbb) (w 0x35dc94446df8cc6 0x214c36f82b9029e 0x11ac33c862310ca 0x1e643ce82810dba)))) (q (q (q (w 0x3cea140c5310d96 0x3a5215cc5dd0aa6 0x213a235c80d0c6e 0x23044638843036a) (w 0x226c28941b588da 0x196432b8a170b6e 0x16f20a3c4d5028e 0x1f043df870106ea)) (q (w 0xae630e82b886eb 0x27a2053c5c1014d 0x2f401e44d580b6 0x41dc70188091f8a) (w 0x26c18680b4817b 0x1a2434382c10682 0x252c16080bc8137 0x3b640780ec861b))) (q (q (w 0xd060d2846b09a9 0x32044c18db109f9 0x17226accaf0582 0x4640cd819f17c6) (w 0xb043f891f905e6 0x6a4351405d867e 0x386227ec3291ef2 0x15940368045085e)) (q (w 0x376c2e98507058e 0x244438f871d1712 0x27944f189e113a6 0xca44db85532182) (w 0x17405b406d9322 0x2de4c8871907ae 0x15cc34787b311ad 0x1fc427a839508ba))))) (q (q (q (q (w 0x23c05b8be30326 0x1b43e385850b02 0x144428b84fd1ce2 0xb943c684f70a36) (w 0xb0469a8b9509aa 0x28fa036ccaf0e32 0xd844048aa10152 0x3419540b79df2)) (q (w 0x2a4185833f03aa 0xb043c08a3f1d46 0x32bc03690e5016e 0x2de2ee8ab080db) (w 0x252c657806d1011 0x39b2036c341061a 0xd8418e833d1026 0x3be480691990c72))) (q (q (w 0xec38c90e50f06 0x44f2163d051006e 0x139407587f105d6 0x3bfc38984c50052) (w 0x36c46a0831104e6 0x1e0c8cc87c70d16 0xdc01d82c11a6a 0x1fc42e880da84e7)) (q (w 0x20844c8871914ea 0x202440188110c3a 0x1c641638e7120a2 0x409c03886ca85cb) (w 0x3fc488897b125e 0x3bfc4f289d31322 0x1d1c13b8275063a 0x41441638e7105ca)))) (q (q (q (w 0x1c644a5806d1042 0x1c82036c30d0682 0x1a240e886870d9e 0x463c2e64071975a) (w 0x120420e41d18b8e 0x9de2c4858108e2 0x1252163c13b01d5 0xb96343809b1b62)) (q (w 0x16e2186c82714fd 0x181454a432b904e 0xf21a0c7eb0fd2 0x3a6a1ebc6450c82) (w 0x49ca20ec495011e 0xf5c24a442f904e 0xb2c043854113aa 0x1814343802d0d9e))) (q (q (w 0xb0c8d187c70c0e 0x209c1a040879ece 0xbdc19f8f68898b 0x3bfc55b918105e6) (w 0x5f41c544f5878e 0x2b0450b44fd806e 0x242a045118256 0x1814016451381d2)) (q (w 0x108c61081a68a2f 0x69e1c58f7b1922 0x12da2dcc4a90b8d 0x1c7459a46378c42) (w 0x46041c646578e3e 0x145e30385168cb3 0xc8e151832302a5 0x2e54401852b2111))))))) (q (q (q (q (q (q (w 0x420c820452b9022 0x445233cc8d51b62 0x172203dc8d500f6 0xb2351c0e30c6a) (w 0x112a36ec5f90bfa 0x172236fc6870902 0x2c8418546e58d9e 0x17ec2e346e7a08a)) (q (w 0x1bb606e85cc8dd7 0x155c28286270369 0x1a543e18a2d0aaa 0x171a2abc74f0d7a) (w 0x175c2a247018976 0x2fec119470b8c42 0x1fd43ce823904b6 0x171a389c6270c4a))) (q (q (w 0x1c76260871b8c62 0x1c7e01680dd0b91 0xd4a390c4c10e1d 0x130c2e6435387aa) (w 0x3740fe811d00ee 0xd2a03bc15d0c0e 0xd4a0aec03d043e 0x87e1518ad5104e)) (q (w 0xd2e3fb8b750cb5 0x30441a9c4bb0059 0x36cc7ac476b8e1e 0x8fc1db87291b9a) (w 0x213c47888611e32 0xd4e1a9870e8e53 0x1c823bac61d0b8d 0x36f2390c6850efa)))) (q (q (q (w 0x1eec3fb47818a1e 0x1eea3c1cf371876 0xefc61947938eae 0x130426184bb007a) (w 0x3a9c34287cf0e1e 0x284071813e8f57 0x1eac3be803d02b2 0xcc316477d9d4e)) (q (w 0x229446f828b005e 0x1fdc6fc87f88517 0x11a434a47b39e6e 0x6c460d88470cf6) (w 0x32c0678a3b10b2 0x2bb2066c6bf019a 0x306c34b86950372 0x15b20dccc1b24e2))) (q (q (w 0xee2234c5e51aee 0x17a62f485e5115e 0x86c8b585c321f5 0x171c09d815c8d7f) (w 0x1c8425d8fdb0b9a 0x1a2c36783908277 0xe4635f815d8f8a 0x1e023ddc4bb2449)) (q (w 0x1a245cd47818906 0x130c345870e8f97 0x1f7e0ac8ab88fa7 0x3743e98c9f0d9d) (w 0xf40718b8a8ffb 0x20061dd87211d4e 0x9d63c782750669 0x74684b81d105f1))))) (q (q (q (q (w 0x1f14346868b06d9 0x3b54812910a86db 0x1cc4943842a8f1f 0x17e436e8a7b0542) (w 0x1cc63468eb28857 0x1722405c4c10b8d 0x1fb412985c717d2 0x18743fd42538fd2)) (q (w 0x1fcc1d682531027 0x3d3c1d048338c02 0x9dc92748358c02 0x16242388eff1f3e) (w 0x2fbc6d28a690aee 0x20d430085c90b8e 0x18742e385c90b0a 0x20d655186010fe2))) (q (q (w 0x37437684c317a1 0x18043f883a10e66 0x6fe22d81be906f 0x45c241ac8350ff5) (w 0x12ec7cf857704ee 0x18742e385c909c6 0xf041ea87fb0ff2 0x18044198835152a)) (q (w 0xb9c33742779546 0xa044d242e7801a 0x27944e989e10692 0xa021eac3291322) (w 0x27944f083290692 0x138e69a89d3134a 0x26dc4a5855323d1 0x1c6487290211ce2)))) (q (q (q (w 0x114598466f9a6a 0x154c6c085691bb6 0x1bf424581731be2 0x1de433787991926) (w 0xd244888a391712 0x26944f289e313c2 0x138c86083291a6a 0x122e3118a16808b)) (q (w 0x13340a4c1491d85 0xe54525840f0822 0x741ac820489c7 0x264419c8910840b) (w 0x8040e28ebc8cdf 0x80600e8359040a 0x81607f85890cdd 0x401a37ecad50759))) (q (q (w 0x319c2bb483398a6 0xfdc7f948359e22 0x13c475f843f005a 0xd8a1fbc577106a) (w 0x2f8c1618fcd059a 0x20aa166ca050fca 0x2141b3912f0336 0x3d9c1d0873308fe)) (q (w 0x2cb223fc3c70586 0xbda0abcdfd02ae 0x7fa399cc812432 0x15da3f2c3591f02) (w 0x1fc41d08ebf010a 0x9ce13984d49057 0x15dc04285830df9 0x1bb431086a089ab)))))) (q (q (q (q (q (w 0x3fdc55187748dfb 0x274c4f586fd19aa 0x1e846d2845f05de 0x135456a87370f52) (w 0x117e3f687f1075a 0x335455181ad1785 0x160c22f41ad93d6 0x1bf61f78e6488bf)) (q (w 0xe2a39bc4bd0e35 0x2e2c07480371892 0x106c26a4775801a 0x117c16087ed0fe2) (w 0x117e3108ff68837 0xaa40ff818703b1 0x2af4074868e830f 0x34d401d8037071a))) (q (q (w 0xbb40cd86ae83ff 0x31ec08a4187830e 0x7fc0c3836706c6 0x20d478883590aee) (w 0xb0c2c487c7003a 0x106c81789410fe2 0x139c70184c88553 0x34d48d1910b0dbe)) (q (w 0x279412a8ae285db 0x3f942c04367934a 0x61c01d80371e4a 0xba41734187803a) (w 0x740c387c71daa 0x3ee41a48066830f 0x274c804861d030e 0x16242bb82ed06b2)))) (q (q (q (w 0x21b20c3c719093e 0xfdc3ff8581011e 0x10fc4b1857307aa 0xaa40c38ebf12f6) (w 0x3c7c69a80ff040a 0x1fc481789410fda 0x2462441878836 0x2b445c381ff01b2)) (q (w 0x49d206cc0bd1a6a 0x111c2c0891104aa 0x17c073833f0f1e 0x265c5f2891683ff) (w 0x23c404874700ce 0x260405c89348553 0x24c2173c9171356 0x19c5c483472126))) (q (q (w 0x2e244c9406785ce 0x27da033c067132e 0xb9e4d489951bca 0x19c23382a90b01) (w 0x188c30f81ff05ce 0x1f1c17d8d350c3a 0x39c16080bd13a6 0xd9c02f8719093e)) (q (w 0x274c788857701b2 0x61c16080e70f8e 0x40bc78f87f11282 0x19e07f82050836) (w 0x1cb450285830759 0x47206cc0670fe2 0x410401b816701de 0x1a2c21f87c702ae))))) (q (q (q (q (w 0x214415847f0aee 0x3be78f8d350742 0x20ac077868b22f1 0x19e03380d90b12) (w 0x44bc06cc19f0b19 0x36417b40ef8586 0x4762b8806681b3 0x183c5f182e301dd)) (q (w 0xe428a8ba281df 0x3620b3c6df0992 0x6b206cc2f7033a 0x3bc06c8ed502ce) (w 0x183c5f18601023a 0x19c2b780670c12 0x61e65b8aa282cf 0x2de4311861f0171))) (q (q (w 0x26c44ce891d130e 0x11644e98777030e 0xbec30085d1023a 0x18245f18167248a) (w 0x245a05cc58900ce 0x59e5d789090a62 0x26944e988b913c9 0x18242e889111322)) (q (w 0x162403380b9205e 0x2a8c94a865c8173 0xb3466a89d31a72 0x28141d686010ba2) (w 0x61e03380b90c12 0x1284885868b22f2 0x2e40338be30e6a 0x160401c82b6835b)))) (q (q (q (w 0x2e1c0ffc2c701d6 0x32041218db1227a 0x61c16082f7171a 0x12843088601035a) (w 0x2e40338be30e6a 0x14c414941878b12 0x90c3f28b7c835b 0xe247f7866d116e)) (q (w 0x384c5ed81a9011e 0x3fbc10a81ea8553 0x3b543e2877b0902 0x41fc10a8fee83d7) (w 0xade3e28b2d147e 0xb1e5ad88b91301 0xb1c4cb8e7703dd 0x26245ad897283df))) (q (q (w 0x258c1808d9703de 0x1c443a38389011e 0x1fcc377827b0482 0x3ee40d68a6083df) (w 0x19340ec81ef1f8e 0x7ac1ac82b7006e 0xaac76a800b0552 0x174407780d90f8a)) (q (w 0x1cd42508a050c02 0x5a400e80b917c6 0x18240c3902f0c22 0x9cc08e820500ce) (w 0x2e40338be30e6a 0x1fc2005c589030e 0xeb43f6403795aa 0x16140054037806e))))))))) (q (q (q (q (q (q (q (q (w 0x117c8bf89d68017 0x173469585c880cf 0x3665c887a48173 0x26444e982550821) (w 0xf1c102839522ea 0x522077c5830016 0x47620784110286 0x53c0a6804b1209)) (q (w 0x2b04746825d10d6 0x2472025c7fb0ff2 0x10440258143a0ea 0x32dc4f5404b881e) (w 0x160c26683950096 0x2c1e38e15040a 0x2d440a141499322 0x7fc89e41438822))) (q (q (w 0x320490c87c71b62 0xb041ec83c71306 0x290413e877682d3 0xfa48308979120a) (w 0x19e033921122fa 0x61e292861f0cc1 0xe540a1806713d5 0x5a41028583078e)) (q (w 0x264400580ef0292 0x2f940b340678b0a 0xbac1008cd3011e 0x11342bb805f022e) (w 0x127c4e98991008a 0x1b40b480bd0f8e 0x34d481785830b0a 0xb5407782c100ce)))) (q (q (q (w 0x183c1e380ff040a 0x2e2c4800b1c2a 0x1162bb8da50b99 0x19e3fe80e318a5) (w 0x1c3a077c4bb0b9a 0x7e208bc68b0972 0x17242e3858908e2 0x14c224807a8287)) (q (w 0x294c1648bad2106 0xf5c23885cd0af6 0x2c30081430c3a 0x3ecc35040538b12) (w 0x1f1c02a86cf0302 0x2b541e483851492 0x2e437683ad006e 0x15dc2bd8da514ae))) (q (q (w 0x1904322861d00a6 0x2c2c186010286 0x1cb425d90b2806f 0x13e411083ad1066) (w 0x19141eb80370c02 0x160c00586010286 0xde2c1888513d6 0x1fdc52981cd218d)) (q (w 0x7241b44053806e 0x462c2bd830b0622 0x294c02982c90016 0x29da029c589006e) (w 0x7c40f687b50a42 0x1c1c188830b06d2 0x45c52389d314a6 0x1fdc3a387911496))))) (q (q (q (q (w 0x13e41d6872d006e 0x1624005858300a6 0x32244bd403793d6 0x187401b918680a7) (w 0x15600586010286 0x3fdc3fb87470c75 0xf5c30e857b0af2 0x165478e832c8173)) (q (w 0x23546d8839514a2 0x314c39687d30fe2 0x18040a78ae31302 0x162468789051306) (w 0x18744e986451322 0x18040a180550172 0x2d940058583006e 0x160c01b85890016))) (q (q (w 0x3bdc4bd405581fe 0x160c01b805513a6 0xde2c289eb1322 0x1563fb87470f21) (w 0x2f205cc4c3037d 0x176418a41178592 0xa4c0c386230baa 0x14c44c8825506ce)) (q (w 0x5264d289d313ca 0x34d408b89630b12 0x160c01b84931296 0xddc40441178016) (w 0xda40e28679195e 0x1c1c6408cd30622 0x258c5d682c902a2 0xa041a485890292)))) (q (q (q (w 0x26944e989e113ca 0x45c4a58d351322 0x124c24f800b0b06 0x45e07f8585006e) (w 0x45d42c487491221 0x25ec1cb858313a6 0x2c4a58991022e 0x54642586828293)) (q (w 0x52601b90790291 0x2de442488731ad1 0x16d406585b302de 0xb746c283790ab6) (w 0xabc0f487c3166e 0x95430c40cb872e 0x2e240da85890c3e 0x32c1f387790502))) (q (q (w 0x407c281855b0ab2 0xca44f2834905ba 0x157c86089e308d6 0x160c4e9926b1a6a) (w 0xe5c157814913c2 0x252c4c8811712f6 0x3e62065c00b006e 0x48e42188410246)) (q (w 0x16d42d9858901b5 0x1d4206dc16f06fe 0x34440918865047a 0x33343ad855b01b6) (w 0x274c69f8397055e 0x1e6c222872a81b7 0x210c14488f10362 0x48e0b8883f000e)))))) (q (q (q (q (q (w 0xe5c0918ce91a3d 0x21cc6f04123966e 0x53c3a8837f10b6 0x2d0c11e822f07ca) (w 0x34fc06d81231ce6 0x279416e81e9166e 0x32c37781a50652 0x25ec4f082af072e)) (q (w 0x49ac0a4899113a6 0x34d42c1855f0faa 0x45c00580371296 0xde1f28dd68017) (w 0x1e1a005c00b01fd 0x24c05940cb8562 0x1bf44b1406180c2 0x26444f189eb13ca))) (q (q (w 0x45e8c08b8a81b7 0x297c01087791479 0x2dc473281310e96 0x52600589b68247) (w 0x36c0b3c82109e9 0x2ca0b4c2c30016 0x1e7404c806f0816 0x13fc4338d5d1222)) (q (w 0x2cd42fa81310b1e 0x49ac0108b010246 0x2fb43bc8b711cca 0x127c328894b1322) (w 0x26dc3ea89a50e96 0x2ce00589e502d2 0x26445b886290245 0x269424f86e91296)))) (q (q (q (w 0x279400589b70166 0x2ce4f189eb02d2 0x3fa091c62f0dd5 0x32dc73240b38166) (w 0x2ce05989e513d6 0x4720b4c5df14d5 0x2cc4f1416f98ae 0x37452583a08167)) (q (w 0x17ec09185c90976 0x7f20b8cafb0c5e 0x292c01686e501ba 0x17ec37584bb0986) (w 0x289c1a941818c5e 0x3abc0e48342830f 0x6b64f086ef126e 0x6d6328886b238d))) (q (q (w 0x35240108e751475 0x604374922d1296 0x1ba40b741bf9c62 0x6fc4bd81b50092) (w 0x1d5c3aa874712c6 0x1e4c3a789e10d0a 0x88c619803c82df 0x24442718b870442)) (q (w 0x6fe3fd861d018a 0x1ba462b811d1bdd 0x120c0df897b036a 0x1d1c0b781ad0902) (w 0x1d3c4f087570eaa 0x2c05989b7134a 0x37ba08ec9e50f26 0x126c4b1416f8672))))) (q (q (q (q (w 0x4bc6c28cdd1296 0x25ec2e48d0f0192 0x2bec0b8862f0bf6 0x1d3c4f0816f023a) (w 0x1e7208ec9e50166 0x4743fc412f99de 0x5be31a803c823b 0xf1c27a882f0741)) (q (w 0x35c4f041718592 0xea43dc41ad92c6 0xa440108a3d0b1e 0x1ba40d6894b2046) (w 0x40dc5f081710302 0x2d8c4d2800b0592 0xfcc1f883ef0292 0xfa44f280b312f6))) (q (q (w 0x2f3a010c991023a 0x844f540b38642 0x150408b402181fe 0x17ec50790150eea) (w 0x4761e382c317c2 0x820b3c2c302cd 0x41c5cb40218b16 0x4be222812e820f)) (q (w 0xca40b8c47b15f1 0x11ec75741818d76 0x6d68cd8020835b 0x6fe39685fb1d71) (w 0x3d542c0858f1bf9 0x18bc09185c90b16 0x91450541238bf6 0x1a1438888251ea6)))) (q (q (q (w 0x94a0e2c72d0ed2 0x7ae41285fb0c5e 0xabc66686f906f1 0x252c65b8b97072e) (w 0x26dc2a989e312f6 0x3bb40f581b51322 0x44020dac0210016 0x1420f5c5530bbe)) (q (w 0x6d44f540518146 0x71601081c5036b 0x40643fc825d1a29 0x7b6902897d129a) (w 0xabc1cb8d21166d 0xfa40f8c94b03df 0x37d450b889312f6 0x6fc57d81ed14ca))) (q (q (w 0x3bb48cd86ef0f2a 0x264401081b5038a 0x1faa010c0ff13d6 0x359c8dc41b5878e) (w 0x71650b81bf9aca 0x36c5b8861d0399 0x2244f589e513c6 0xafc55f85648113)) (q (w 0x38f429889e11712 0x285c4278d27118e 0x1de40958a5f1c76 0x5244f187f916e2) (w 0x45c419489e513a6 0x264401089eb0112 0x2cd42f28cc28113 0x844e941ed9d8e))))))) (q (q (q (q (q (q (w 0x123456d854c83f3 0x127c4d284670a62 0x1b340d481ad0d72 0x252c6a48ec91cea) (w 0xfbc7ab83211fae 0x22434283ad12c6 0x1d543a381f90292 0x279401089eb0eae)) (q (w 0x3674230818c83ff 0x3bdc310865f031b 0x3ba47eb85d10256 0x7bc062897a8403) (w 0x1e4c20688931222 0x1d5c30e86270fea 0x84e3aa8212840b 0x36e41eb85d316fd))) (q (q (w 0x95452180c50442 0xa1c1d48415029e 0x25ec164821303da 0x49ac4a582051a1e) (w 0x1d1c3aa81ff0402 0x841d689eb0016 0x279404486850dde 0x258a0f6c1f90292)) (q (w 0x107448841ff9602 0x1dfc52140c5818a 0xb2406283d70442 0x25ec3428c1703fe) (w 0x25ec685894b172e 0x2c0a481ed172e 0x7e4044802113d6 0x59c4b041ed9322)))) (q (q (q (w 0x2e5c3fc897907de 0x7b44f5800b1a46 0x355c10042058042 0x8144db8ee90ba2) (w 0x841d689eb0016 0x7b468d40898112 0xea411a420193d6 0x81651e8ec30472)) (q (w 0x84e2f2852f1c79 0x812111d0a92371 0x88c3fc8a650426 0x252c3fb86270c4a) (w 0x8044f289b713c2 0x2c044926b13a6 0x7b4194802113d6 0x1c02044c0ff1322))) (q (q (w 0x427428b41ed8c0a 0x3745c542019e92 0x81604383c715aa 0x468c16082e50f8d) (w 0x23c05684948427 0x4734117ccdd0092 0x25ec65b89630642 0x22401082050426)) (q (w 0x46b242058016 0x258c6a48e751abe 0x435a109c94b0446 0x244410980c5061e) (w 0x18743fa875f081a 0x26dc4a586270c4a 0xfbc0e68962818b 0x3145cb87f912f6))))) (q (q (q (q (w 0x2c4f1820524d6 0x7e4313861d0042 0x59c4bd40c59322 0x2c93f81ff172e) (w 0x2cf44b14167818a 0x8164f189e103ff 0x119c29a80510b01 0x14617d869521aa)) (q (w 0x6448882552541 0x404c32386c52002 0x2264466885300a2 0xd442788650592) (w 0x252c3fc8a65196e 0x8144f1927f13c2 0x2c0b3926b136e 0x7e431386250c3a))) (q (q (w 0x22144c880c52182 0x1c44bd40358042 0x264401a8a531a1e 0x14401a918a80a3) (w 0x1d740c6856680a3 0x26dc4f185d30aa6 0x2c57d8d0f13a6 0x14401080350fee)) (q (w 0x196c5198a2a806b 0xd601a899080a3 0x1c62b380d11b39 0xd607f803513d5) (w 0x21fc038c55300e1 0x18844028afb018b 0x32c44040d18ba6 0x154c2db8071095a)))) (q (q (q (w 0x26d413c8c1682cf 0x8162f28eac831b 0x15048878111027d 0x90c10a82f7007a) (w 0x16fc2e181870432 0x3b5470a81930c0e 0x38843e987110976 0x843b486850e42)) (q (w 0x44604480350e5a 0x2c2c303860518a1 0x1cb403383c71ece 0x1a4c0598962827f) (w 0x104c0a780488427 0x228c190915f051a 0x189c3128a6510c2 0x181c016822b12c6))) (q (q (w 0x18748ee81ed0326 0x27844bd8bc30e5a 0xd409f8cd513a6 0x8404487950222) (w 0x22401a813f17e6 0x292c1c641119322 0x1f4c0338bd0827f 0x1da4342870f0976)) (q (w 0x85601a80890e5a 0x8664bc8a9b1291 0x9744ab8d151279 0x8640959019187a) (w 0x8665e0926b1786 0x25644b88627045d 0x2fcc10c861d131e 0x81c10a8cd51786)))))) (q (q (q (q (q (w 0x1a443b486850e22 0xd439686ef0f2a 0x84088926b0112 0x86c0ae42078016) (w 0x1814016876b1496 0x1f4c3e786e50c0e 0x1fe43fd87470c3a 0xd40448b630e5a)) (q (w 0x27c49e42159322 0x224c10981ef0f86 0x27843b18a1712f6 0x2f045e1812b1582) (w 0x26dc4c8926b13a6 0x444103821519aa 0xd437780210016 0x5341cd8410813f))) (q (q (w 0x27e04f89ea8223 0x3ba09fc2c9027d 0x1cb4033813f0c0a 0x37cc24d8d6a827f) (w 0x64e0f68192829b 0x104c0a788211225 0x2b04720876504ba 0x64a0f7c6ef172e)) (q (w 0x8b440986050e5a 0xce44988913040f 0x126c4be81ef066e 0xd404f813f0f2a) (w 0x25ea0f7c1f90112 0x343a0a6c13f029a 0x25344be8397020e 0x840f7926b029a)))) (q (q (q (w 0x22401a809f027e 0xa7c80941078292 0xe040b986990d76 0x34c22884670576) (w 0xfc33b85810932 0x8ac64387c71b62 0x17443038605005a 0x285c0c987d310fe)) (q (w 0x7d4560861d0e8e 0x343c5cb8e410222 0x1a4409f872d12f6 0x81c48840d38582) (w 0x34c19b8339125e 0x7e40448035013e 0x7c2069c1070292 0x25ec0fa85111126))) (q (q (w 0x1bbc0fc810701a6 0x22401a809f027e 0xd404f813f196e 0x3fc4c889eb0112) (w 0x34e4428a52813f 0x154c51980d11f51 0x32fa068c5d30c42 0x16dc1348df50862)) (q (w 0x28cc7d482050aca 0x26da083c6210aa6 0x1bbc3ca8ef701a2 0x262c416810681a3) (w 0x1bbc3ca89d301a2 0x4fe2e9810681a3 0x27c04480d10069 0x864f5800b0042))))) (q (q (q (q (w 0x1fb45f082471dfd 0xd6738880f078e 0x23b41bd80cf168d 0x11ba01bc2b5006e) (w 0xaf415d84ad0912 0x1e645c4802323c6 0x278410487c30df6 0x154c07690c10652)) (q (w 0x1d1c4f289b713c6 0x2c01a897b0c86 0x39c438c919b1a6a 0x8440785190042) (w 0x14fc28388648047 0x3f8c0be8efe806b 0xe340648d9d0c3a 0x17c1e382c31cfe))) (q (q (w 0x34d42e985530ace 0x1d3410586fe8113 0xe6450b86571662 0x33f401b88431082) (w 0x32c402082b51bb6 0x2248ba897b0222 0x159c34085070a52 0x258c2a985d30642)) (q (w 0x274c4f289b713c6 0x8469a800b1322 0x43c1c640378046 0xf1c16181b515aa) (w 0x74c89a40899e92 0x2cc3b881a90186 0xc8415a87c32182 0x26444db89630aa6)))) (q (q (q (w 0x2034044917512f6 0x8469a800b006e 0xf1c02c84f4806f 0x16616080210016) (w 0x11bc42386c90069 0xdd415d84ab095a 0xd62e98529057a 0xd43e180bd2181)) (q (w 0x25ec2e985530aca 0x274c4f289b713c6 0xb5469a806d1322 0xdc02c846b0582) (w 0xd601180210016 0xde3df8435215d 0x16c451f814b1011 0x8401a83c70586))) (q (q (w 0x10cc0bb8150813f 0x32c42838529006e 0x197c3e180410aca 0x154c2e98321056a) (w 0x26dc4b1917512f6 0x27c4c889d313ca 0x6943778d350016 0xde0118021006a)) (q (w 0xcfc14983df11ad 0x289c17980f1105e 0xca44f086f30fc6 0x3be4528806d04e6) (w 0x174c2b3850700be 0x27944db897b0aa6 0xb0402c899113a6 0x8c01a81a5006e)))))))) (q (q (q (q (q (q (w 0xb540108d350016 0x187c245402381fe 0xde2a98a10806b 0x3a42020d0350041) (w 0x358c1e940598b16 0x211c421886510ee 0x33f434085291aba 0x174c32f8d190a0e)) (q (w 0x274c4f1896313ca 0x49ac6a489910aa6 0x252c020814908d6 0x27e0108d350046) (w 0x9aa059cc3d0a59 0x51c0bb817907d6 0x4a1418a879d08de 0x2f621a8d771d86))) (q (q (w 0x2cc05e8181086d 0x1f0c6ae85650a52 0x258c4f285d30a0e 0x7ac37789d31a92) (w 0x26dc93586911322 0x6944a58d350fe6 0x2ce69a876f0ef6 0x219405ec1e91c01)) (q (w 0x141c29482ff1aba 0x258c4f289e10ba6 0x154c4c889d31a92 0x252c69a80b3136e) (w 0x2c04f81a524d6 0x2e01180410042 0x27e00590790041 0x1d6c20290010ea5)))) (q (q (q (w 0x1f0c66682ab05ae 0x174c2a982fb0fe6 0x2ce69a8d191222 0x22f46bb928508a9) (w 0x19f442180070362 0xca429480b30cf6 0x35742a9856513ca 0x274c4f085070ba6)) (q (w 0x376a003cd3503d6 0x430430e8ccd02ce 0x1c0d28e9513c6 0x274c4f085d30a0e) (w 0x5242a9800b1296 0x104011926b013e 0x3fc4c880211a6a 0x285c04b83d2800f))) (q (q (w 0x6d2005c84310ee 0x1c2d28829023a 0x94419840218c1a 0x171c92586e28047) (w 0x1a020cb710c3a 0x3e24003409f8b4a 0x1fa427386ea8167 0x2cc10b83450116)) (q (w 0x20a44f18b710c3a 0x27944a585fb000e 0x20a40108f888167 0x862c189c1000e) (w 0xf0441485fb0fd9 0x8ec1dc40c3800e 0x1f5403489f905ba 0x210a034c007080e))))) (q (q (q (q (w 0x1a42a98cfd0d02 0x18a40f58a17115a 0x2dc41ff84010186 0x278c4e08a210ff2) (w 0x258c4a58d49144a 0x279401085cf136e 0x1a010c9eb0b06 0x4ba011c0210046)) (q (w 0x96c1328285054e 0x3a24578892f1222 0xbec203836b18d6 0x30e5b88e650262) (w 0x22c3e28481198d 0x85c1a28f331aa6 0x2cc31481eb0186 0x1c414865116e2))) (q (q (w 0x28942c189b70042 0x8c4a589e513c6 0x13ec035849e8167 0x2ce01080070166) (w 0x2bc443585531999 0x28e473282650262 0x278434a8a2d0a0a 0x252c05983292182)) (q (w 0x279451289e30046 0x19440038407136e 0x27ac01082fb0b06 0x8e2c5849e8043) (w 0x24ba010c09f0041 0x15fc66340b3a4a6 0x3e346a9808b0f8a 0xd1441482631f62)))) (q (q (q (w 0x104353408b800e 0x1f9c074871922e2 0x19cc8858ca70aa2 0xb0c5f1838d09fa) (w 0xf440fb80f90e0a 0x25e2020c007069e 0x1044e040c3858a 0x50a020c9e50042)) (q (w 0x3265b8861d110a 0x1b040b28a47159d 0x19843a391710282 0x338c93182770e26) (w 0x154438c80c913ae 0x127c0ed8021080e 0x218a067c0070782 0x30344d440d18e96))) (q (q (w 0x174430080d113ae 0x50a067c021019e 0x30c30e86210c02 0x1044f280cf23b2) (w 0x15c432440418042 0x1343f386110c1e 0x20da067c0070082 0x1b02068c0070782)) (q (w 0x1d943a38ac90282 0x276472b84cf182e 0x1bbc4b48951122e 0x55a076c5cf0d22) (w 0x243c0aa808f2416 0x3c430e86210b02 0x274c57189a481e3 0x1fdc3a386c10282)))))) (q (q (q (q (q (w 0x396c42d888901e2 0x120415584071e6e 0x3c68118685173a 0x2b8c134814515e1) (w 0x240c4ad82770c42 0x3b481180f112c2 0x173c20383a101a2 0xdac3e382ab0042)) (q (w 0x1a140678b9d0782 0x3b60208007009a 0x18742c08dfd103d 0x120407687e100aa) (w 0x1a1466783c1173a 0x3b60038041009a 0x14e4b1888500a5 0xa5471c40f18042))) (q (q (w 0x19142bc83d700ca 0x1c02686850286 0x33c07680f10c02 0x30a020c5850082) (w 0x3922067d1d90c42 0x1bb42618709148e 0x1c1e087f10742 0xa740cc839081db)) (q (w 0x1814513802d0436 0x3b400383c10c0e 0xfe430e822e81e3 0x112a088cc891442) (w 0x61a08dc4c30236 0x1f4c3038ed5235a 0xf44342807d0fce 0x2c3a03ec007069e)))) (q (q (q (w 0x1c1e882c30cb2 0x84020835a823b 0x51e36d8170828b 0x1c43fb887f0f25) (w 0x174c3108a33020e 0x38c01e407193a6 0x3c20a4c80b0b92 0x841b589b700e2)) (q (w 0x51a0a5c6ef0082 0x51e8e287f70e8e 0x5120a6c9d30c42 0x16420a3c14b028e) (w 0x37f47da81518986 0x55e31f85a905a2 0x5964f28cdf2399 0x5340a3861d02ae))) (q (q (w 0x51e010814b028a 0x2dc4134835700a1 0x1c44e986210ba6 0x8ec2f4896480a3) (w 0x77c71f8b8323f6 0x259c48a894f055a 0x1c20387d516e2 0x5364f2814b8b9e)) (q (w 0x118c00881911221 0x12540478dfd0b22 0x462e786db08f6 0x43046a4855713c1) (w 0x51424380510022 0x26dc4e9814d0c3a 0x84020814706d6 0x51c4e089e51296))))) (q (q (q (q (w 0xd3c020811c8023 0x51c4e080070022 0x1341418b9c8023 0x1c00885850686) (w 0x472402a8a2701ca 0x26da020c0070782 0x104377836b00e2 0x174459340418042)) (q (w 0xe3a028c9d301da 0x156787826f1826 0x1d1c02a81ad13c1 0x1c61b287f7145a) (w 0xf5c07181511865 0x1541f1877f00ca 0xf040108685182a 0x17a451b4055800e))) (q (q (w 0x27843a785a0811f 0xf04038805081cb 0x840088041000e 0x181481b802c80a3) (w 0x1c616180ed0c0e 0x104038805113c9 0x8444280d08083 0x23a028c9b70082)) (q (w 0x2e0c4f0823b1d0e 0x252c49780551ab6 0x1f540288d491222 0x32941b58007080e) (w 0x444e9862106ca 0x1464b180410042 0x104028888500e1 0x161406440418042)))) (q (q (w 0x28944f18c170c02 0x146020802113a6 0xa141ff8dd50389 0x252c49787f900de) (w 0x189451289e31222 0x1444db814b0c4e 0x13ec02089d306d6 0x27944b180110042)) (w 0xa3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(3,2072768),(4,734173611150237787),(5,1582191374097006818426562743042066),(7,873801142919995547),(8,628950013370320708375755612281),(11,8389091381),(15,4612194985665400414285),(16,1144053409680990329),(17,16107970665),(18,224855228514332),(19,1053963821390348445),(24,3680006817038777239257711377067613293386104853),(26,1765464386619269166),(27,819754094805344341),(31,13020446739),(32,5152358509531622678967290833133689),(34,8117526769114331381850),(36,314470319957642904091991719960),(37,42207532586481934054933899096990646328),(38,9335110973667598205121),(39,3357690259822614855699),(40,5152358509529851769017117067698297),(41,1008908583327227995),(43,1053968769662337173),(44,126458937679977),(45,15704498285),(46,5132034008153062113255467483734168),(48,2066283063374180982803),(50,131407411994782),(51,8892393622245230207066),(52,6409867858105619997740570180288531),(53,1040442027794686121),(54,140200014356532),(57,151101489384534469913051163953509970411541),(59,626468691391594770559677964378),(60,4868365159487937339417254643966105),(61,64382458095971347903824021),(62,76473339799277299219898458),(63,8744797139563191902377),(65,77682818958153849293316249),(67,626468995025164367151391744090),(68,1153060609002528949),(69,1139534415749636265),(70,128658363621468),(77,1040456320774742169),(78,8892375605648502759575),(79,16980467937),(82,38388006967746843095081005),(83,631425591217675290688429228201),(85,1148556459149582519),(89,810740302104961081),(90,8523418180336443785369),(91,562999986905161787),(92,8671010163268890681434),(94,14647178715320285544466),(95,138553498370139),(96,38388006940721396436082718),(97,76775645036649803769364576),(98,118780430179404373012463646),(99,8560329705974935371934),(101,218257487732787),(102,2292167328366598176369898273734683),(103,628946084140235192478634860635),(104,1139539912636719194),(105,1008911881862111323),(106,1058457525413044379),(107,129208119943351),(108,8671010159969147633827),(109,1144046262452486326),(110,102814874558554),(111,873801142920011931),(112,2535541388933966876749973437087772),(113,102815008776282),(114,69519949999358571793154146),(115,959370087005331609),(116,878288799226093659),(117,837756402579759195),(119,72846488553451071154380890),(120,1139539910891741274),(121,1080933733517140009),(122,810731502320705621),(124,869297544567791780),(125,1744992),(127,120),(129,8670816494189718904986),(131,38387527320871880226463829),(132,7859231815839272812713),(133,132506923622601),(136,571996005817735583082056441886),(137,77380550681814691621568688),(138,130303403532450),(139,7822266266799280685205),(140,9335047897981899915421),(141,628946084214071730360546779226),(145,1139537164662915162),(146,3800308534800416170031),(147,85232590976020240381853719),(149,69825498456095),(150,68725584175133),(151,2292184663456894977729384554004508),(153,105563922063512),(154,1008894837687255191),(155,999907981947846809),(156,17114734656),(157,4787230568104063350751535895511130),(158,8670811988390464225443),(159,4685977456161118183509),(161,8191345277756474032218),(164,8670969634719595348058),(169,72846303896839356083912868),(171,581901642121471166356470825050),(174,71032767570948473843105882),(176,68009198638809090744451225),(177,101167352062115),(178,9372026979811342073983),(180,409874300838060057),(183,1013432525530710106),(186,9408924968810616201385),(189,1135035760232996921),(191,8855491124150112944236),(194,2398346976349900914719),(196,596756922740469688293190418585),(198,628944270603931832235156267092),(209,1646688),(210,17114734827),(211,633896029395852148553591218354),(215,4685725226541284450345),(220,982957640490018018801280598034),(222,7859231816389833957545),(223,7971227160295279437987040809205790),(224,129204898668713),(229,563003286044024861),(230,127008492708023),(231,1040432681274720419),(232,39216992801527272523614009516870770778),(235,68727060734029),(238,68725584076829),(240,3837197517698202148902),(241,4464440851153048338457),(242,53332421501005),(243,6166129849513340479509106300059656),(244,56630956286002),(246,1139539913240846426),(249,563003285842599981),(250,69825901060143),(251,869297544567824553),(253,869298094457921684),(254,1058449279075770522),(255,819724958351286337),(256,1153060609002479706),(263,10994520702001000833061),(270,3732416506927949220889058504548372),(271,9335137999112310694041),(278,9334971336238478729369),(281,11216192389155744219176),(292,77380661308229890365366449),(293,9408852893623184064665),(295,77380587588807589803368597),(297,1153060607727730778),(299,14352138905328686735406),(300,4686036011203685081191),(301,69826572066863),(303,414377899526103065),(304,21103725765569331922711660239564144668),(305,15101321390),(307,68725986926624),(308,8523595823),(310,131953275003048),(314,628946084324747680207859048629),(322,4169459615448221196329),(325,970574008524695619780045275176),(332,14352138903129663479854),(338,1040432681274597535),(339,4464440855001540378649),(348,71939757254721199105859669),(357,842272647731691668),(359,4169428074855586521129),(360,1058472919515340958),(361,68310987331318183577854115),(363,414377899056341043),(365,544968543952085028),(368,1139543212648136897),(375,130857454854339),(378,71032251039593113505308834),(382,118478899786353806414717020),(385,864783497633407033),(386,14315236404484655906848),(387,76775054556169319816151099),(390,1139543212715155637),(391,127005875314841),(395,1044962119291134120),(396,382836208453320729),(398,106115154485414),(399,8892344068356080853173),(401,596757225156387529087012618404),(404,16108011625),(405,76473450493255292494028969),(406,128108541313192),(407,101167352160406),(408,1139516820879220900),(410,106115422920874),(416,1153060608667033690),(417,131957033337000),(420,131957100691567),(421,596758434118992509183833391196),(422,38388006810105460289937467),(426,139642339319867),(429,123159531028632),(430,4686036006804564729915),(431,128658296160306),(432,1157563658807279808),(433,527420492111709025672134721700),(438,8670992148869508694197),(439,4686036006804967399483),(446,18444904633672626709864955067966357524),(449,71032730740510171787002023),(451,138554573168797),(457,1157564759124213952),(464,1139539913106489500),(469,1157564759124345056),(475,960675324430271927756261900340),(479,112163139592379),(482,869297544702107805),(485,1157564759124345024),(486,8265010643116337045680),(487,77077913200371483435933848),(489,252231819259666454),(491,14966702170),(493,116556622037089),(496,9445746381770938720409),(497,8855509139100659941542),(502,4132561623149070229532),(506,1765453939111059511),(523,38387859321730609516609591),(524,100067035119783),(527,8892344068356080836777),(533,5192893616666457114417263889784922),(535,9335137998564367016123),(539,13422698601),(541,3652869704494889885749),(542,5192893617573557325512256091717806),(544,2804229396313126699027),(545,1058458625595957434),(555,97926828689898649003040776),(564,34156213156237183552167956),(565,17114833137),(567,2804229396314603143186),(568,98966449619093),(570,139654017269942),(571,7890166852870213050042148180213786),(572,70126220865768382243831944),(583,6815166956831374614784073030508569),(587,631425893449125686346773962933),(588,1035949974113239190),(589,129208119910581),(590,562985691710423069),(591,16107765865),(594,9371900854832250650687),(595,140203504967873),(599,11275214953),(601,113813212455002),(602,38387859366772103281328169),(603,38388006895683750760808500),(605,129206375243866),(606,113813078171738),(607,274750365541539848),(608,129206509461594),(609,129206240960602),(610,1139543212715155546),(611,8523323604744403304601),(613,1058470170266607778),(615,572023676820955183),(616,2231332483792440363723157412331548),(624,8892389116999288594608),(628,9372081019710080008285),(629,125239032658703183214094897747641415933970),(630,17114734785),(637,16107503721),(639,8523489359),(640,21103583714413311185912600431264325657),(645,131955422748872),(646,8892371076209278525598),(649,54709723211336026663592027),(651,139103053381722),(657,869298094457921700),(660,508960090381574223),(661,77078356133926473303515289),(667,9371765736944067092537),(668,4612194978517903695945),(669,8670929080880995778709),(672,873797844385079445),(674,38388006895683750760808472),(675,1139543212648046779),(677,101167352160409),(679,314466089824101419159082418222),(680,76776124679023917602144443),(686,14757800629119163580434),(688,9335137992515777994921),(698,1044962121035882659),(702,72846488553457669969150128),(707,9408974513905619157184),(712,122059347935322),(716,123153691680859),(717,15101239320),(718,9298240003512543969374),(719,70730720777161778232909986),(720,6715371508047794724962),(721,100617059377305),(722,139103993340097),(723,77380144857966262361792681),(725,4464621033075656900646),(726,9371954918370355429467),(732,122060555370571),(736,1058473471284469929),(738,524942193923226597285644402839),(739,122060556288090),(740,122060555894874),(741,999920077112557658),(742,120959836307546),(743,12215287865),(761,100616656674969),(763,123709890928730),(764,123709890863194),(765,139103322218586),(766,123709890469978),(767,121510330736730),(768,139103053717594),(769,121510330343514),(770,139103053652058),(773,1044962120767660190),(777,128651249590325),(778,8265136757101452034139),(779,16175161470),(791,15101321306),(792,123710025097306),(793,22972025817643301749407765),(794,123710024704090),(795,38388006895682651182071860),(798,817078208771333556521991839763),(800,14966972506),(802,14966579290),(804,7527140876318724554900),(805,4464621033075992436809),(807,1148557009039827137),(810,1148547113099731137),(812,7822266266799079358613),(815,53332421550100),(818,22971952030670855738851349),(819,77077913200373682459181209),(820,72846082535912671599206553),(821,1144045712696983711),(822,130857387450534),(823,105563317805113),(824,38388006967736396056846366),(825,7121285485099551572116),(831,69825901027375),(832,58829375463459),(847,129206509404355),(849,1013430874988077146),(850,9371765728147974070329),(852,4464472393944639283225),(853,4464440851152645595156),(854,1080969476168925309),(856,67706967188409033078210712),(858,9445818439364976746665),(859,4612194978517299404845),(863,4787230566592721536728321291034714),(865,131957099831388),(867,873787398689087578),(869,4464621033074113126441),(871,873801142919979098),(872,98531513050719485170352166),(875,1058472918978584745),(876,873787398823305306),(878,123709890592858),(879,127007150604483),(882,8191345267310241005658),(883,1040444775969775794),(888,1747465382212231196),(890,15704498268),(891,29017651170518961222033452),(896,1058467972988379226),(897,918837140468940954),(898,869297544567791779),(899,129205167120535),(901,4686035998008068800536),(902,130306356609221),(905,2576145825548291046000035671564328),(909,1013430876330606682),(910,1058469622255837274),(911,8191345272807799226458),(912,1062978720179544154),(913,7121289989798891954336),(916,1393949039022783075132686605326340062611488792),(920,581900431941196392972229640360),(921,8670929084730360348836),(923,1013430876330549338),(925,138554573168874),(926,1071985919098437741),(927,15168192693),(928,1062978718233084067),(929,138554371817629),(944,572014334193713231),(946,33854018603831621241389086),(947,252231819259592726),(949,596759038729742035897977897050),(958,584378731457997516502912409690),(960,8781695141206916980889),(961,14462819373069881819191),(962,970583378806678856914597953566),(964,633901773564495342407775617180),(965,1080956278068961333),(967,64382458077957500022628501),(969,1765480880501809182),(977,954852741670437013),(979,572015983461146715),(981,71939794188746145781997658),(983,495455339820146730),(985,14462819373070754127927),(989,5152326321881675633144491138457690),(996,562985691307679776),(997,1071984270166532259),(998,38386973859985279450308664),(999,1071986469458370723),(1000,38387564200829984893755433),(1001,1071986469458436186),(1007,9445818439363701498009),(1011,9335092953770188251305),(1024,71335294367415394142429274),(1027,140754603065569),(1029,1058467972988395610),(1034,1071985918763180202),(1035,1058449279075852442),(1040,12282405017),(1041,1058448729051619482),(1047,846777347407585433),(1056,213859441066002),(1057,216058464321554),(1058,22971951976621062603735068),(1062,220457182003228),(1063,224855362748446),(1065,3252489),(1067,38388006958741292705030174),(1068,217708402933788),(1069,220457316237342),(1070,222656205258780),(1072,213860246470686),(1073,123153826037851),(1074,217708537167902),(1077,3542202753600092225566),(1079,3219733),(1084,3252503),(1087,3219739),(1094,3219749),(1097,3219755),(1099,9298167936026592124982),(1101,3219787),(1102,314474552046647362073450242092),(1117,3252549),(1121,3252551),(1124,3187019),(1125,140203773485279),(1132,64469768815927816256694085618174754841),(1134,8265006138413305036892),(1138,1071985919098699949),(1147,112162871140533),(1193,139654083764327),(1205,101167352111267),(1217,15772082339),(1238,1744968),(1241,77379554490089513994952863),(1248,1144046262452437174),(1272,140754603040993),(1284,9372081013107238641757),(1289,572010485164269593),(1291,215509513912350),(1292,2877989338365145890834),(1295,68726725025845),(1297,106115422920858),(1298,139654084771951),(1299,139104127639708),(1300,69521499237614443184046118),(1302,69826572509278),(1304,7822239208911122407465),(1305,69825498677279),(1307,414377900465627161),(1309,216059135492124),(1310,2878034374362090684444),(1314,123159530938493),(1315,13020651699),(1319,69826370871343),(1321,105565331120222),(1322,33249297426074484129325097),(1326,4464485897595689050132),(1327,69826572197935),(1330,69825901109295),(1334,12175328522440708546626),(1335,1085496718316355754),(1336,132507192058014),(1337,562996688168656921),(1341,112163139592373),(1344,1148557009039663285),(1347,1044962122311262411),(1351,68725987041340),(1354,139101912703165),(1355,9445602263833748308137),(1358,77380144655277889508679840),(1360,106115154485398),(1361,69825498669118),(1363,139104395894977),(1365,140203236532417),(1367,842274297670394025),(1368,68725651284027),(1370,869297544702009494),(1373,1139516821147672730),(1376,8523472958),(1378,69826572509246),(1379,1153060609002537121),(1380,69825498570784),(1381,1148547113166889161),(1382,1085491218207809689),(1384,103366643867802),(1386,139104396091548),(1387,77380587593332631518388400),(1390,1062978719843999914),(1391,252231819259576340),(1395,8892199941622327484576),(1400,23576414949485369715179550),(1402,12483723315),(1404,1071985919501590726),(1405,69825095802911),(1406,1071984270166999079),(1410,69823804902848700724215863),(1411,1085495069049110735),(1412,4686036011200463429685),(1419,1153060607593291933),(1421,572023676820955167),(1424,113261980008599),(1426,869295345343209638),(1428,70126220762173494508462216),(1429,70126220802705891154796680),(1433,68725651284021),(1434,213310356422684),(1436,633893008114343298655744934040),(1437,265743167897444377),(1439,817073675336435017756311044138),(1440,544969643463712790),(1442,1080990367828877417),(1446,27808430139939960274649122),(1449,572015983528304678),(1450,4169450606599229481008),(1461,10625896596390231154716),(1463,140754602025055),(1464,69826572542046),(1471,508960090515800137),(1473,3136198723250170396697),(1474,77380144857966264442282185),(1475,103366643867818),(1477,103366643851418),(1480,1040445327000658083),(1482,140204712902849),(1484,72846488535439421625344175),(1487,8892344065607301791925),(1488,824251651682721945),(1490,58639839042330630196314265),(1492,12684599404),(1494,15168135351),(1504,102266796671027),(1506,563011532180070424),(1508,596756921522908011636685324451),(1510,441402796966109239),(1518,4685909894469723365401),(1519,4685909893919564898329),(1521,139103053717676),(1525,72846488539946320928448670),(1527,131957302050973),(1533,167680758104094),(1534,72846562326919315621159088),(1536,1008910231185637528),(1541,123156108107928),(1544,8892402629447102455981),(1546,129205234262179),(1547,69826371133531),(1548,69826169856094),(1549,495453140528062499),(1551,68726725288027),(1552,103366643736739),(1553,12080996517),(1554,1153060608667033787),(1555,1058449279075893423),(1558,8191246112243277250598),(1565,69825498374175),(1567,77379554418017075207798958),(1569,68725986730013),(1570,88517196349520),(1573,1058449279075893421),(1574,2213861519564692922413),(1575,132507057873052),(1577,132507192090782),(1578,9445818439364976697504),(1580,1004406083547447455),(1581,106663500783767),(1588,9298113881829974696000),(1589,1040437629345521833),(1598,116556621914203),(1599,1071984270166769859),(1600,15772180658),(1601,9482711950605160300746),(1602,138544572702740),(1603,15772065955),(1604,69825297080375),(1606,1040448624059105429),(1610,8855491097757471195195),(1612,1017936125225369795),(1613,71939757146614470708412578),(1614,8892402629447102578844),(1617,4464440855001540362265),(1618,819747501359702073),(1619,7859182271295569412253),(1622,130857655820451),(1623,17114587310),(1624,279255616248537126),(1625,100064081723451),(1626,4686035980413936533557),(1627,105565599555647),(1634,22971951954095916701679640),(1639,1153060608600088769),(1642,1144019870952112191),(1643,38386272807148185243189276),(1644,4685981958660092715049),(1645,1008921229187940551),(1646,571989592027619350),(1653,101167352135833),(1657,436900847008981065),(1662,58829979541554),(1664,14499483147946537852953),(1665,109962438058089),(1668,70730425489613121574019180),(1669,129208119943349),(1671,69825297129531),(1672,218259165700130),(1675,213860716535842),(1678,572019281995718711),(1682,544967994061987881),(1683,1769967986112372780),(1684,21103583724320458166969515725975396370),(1690,2089050),(1696,106664977424546),(1697,4612194985665399988265),(1699,102266125508775),(1700,12215287859),(1702,109958746873937),(1703,131957099847791),(1705,106664977424553),(1707,69825498677327),(1708,4132561623149539852316),(1710,50583239565331),(1715,216059739791394),(1717,1144037462735388731),(1720,1032282),(1721,50583642480708),(1731,563003285439995957),(1734,1008922877649961085),(1740,1801489334609272867),(1741,77380144857966262831554733),(1742,423388948615307290),(1743,22972025781609006702493714),(1747,495453140527947811),(1752,106664910143639),(1753,23576414872910430543773720),(1755,68727060471853),(1756,589848),(1758,8781695141207789322393),(1763,1765480878152605755),(1764,562984042241605677),(1765,68725651234845),(1766,68725986779165),(1767,68727060832333),(1768,1747465382480584763),(1770,544964694721716244),(1777,572025879736836155),(1779,69826572148783),(1780,3136275284443231682585),(1781,5608193044511761702944),(1783,1843224),(1786,69825901322319),(1788,1765463286167887918),(1789,1765463285496799278),(1791,17114603713),(1794,869297544567750809),(1795,106665581404329),(1800,3579078224600491270169),(1806,109959283810407),(1812,9298023806542851833880),(1813,8892393622247847714991),(1814,571987942693027887),(1817,68726724976693),(1820,8781690616714286678185),(1821,69826572460111),(1823,4464494904794943995929),(1824,69825498406943),(1827,9334921795542864658580),(1828,1139516821147631786),(1830,79791760677935710749245460),(1832,22971952030670855738851356),(1834,465521978620982868001753358418),(1836,698225990808482368784529850389),(1837,571987942693027871),(1838,1751970081485447198),(1841,4685905389768638054430),(1842,69826572542014),(1851,4169459613248728408112),(1853,68725584338964),(1854,68725584339004),(1859,38387859348753308000378921),(1860,106115422937241),(1862,8523096095),(1863,572014334193557542),(1864,126457259958377),(1868,15906611389),(1872,69826169856062),(1873,100617260679327),(1875,1062978720179380399),(1876,101167352135839),(1890,309508586679025420711510655004),(1893,4132561623149070090268),(1898,13020602547),(1900,37782510959185164251922488),(1903,140204712976577),(1907,100066833408057),(1910,139104395993275),(1911,1085494518890488010),(1913,68726658080845),(1916,17181958379),(1932,68726725288021),(1936,490928097672495149),(1937,1139543211641413813),(1938,1035952722691031239),(1943,68726725025851),(1945,1040437629077045417),(1947,69826572116015),(1952,562996688169050185),(1953,68725181423645),(1954,68725181521949),(1955,837759151493054619),(1960,572019282062999599),(1962,126457461932231),(1963,572010485097439287),(1964,59929893904416),(1966,878300893853974677),(1968,1148557007965921461),(1971,1139540462862295221),(1972,11476992165),(1974,69825901371471),(1976,878304192523108507),(1978,54432000286740),(1979,810737553594581141),(1980,100617462005913),(1983,572025878663094352),(1985,563003285842698299),(1986,571989592027619366),(1988,1153060607593291963),(1989,572010485298888735),(1991,1148547113099509926),(1999,102265051635863),(2000,1135030266232471725),(2008,869295345343258793),(2016,8670888555082895777973),(2017,68726725238869),(2020,562999986905235482),(2022,8892389092256921264297),(2023,1139516820879220884),(2029,71335294344902343740719266),(2030,8634085149369223168093),(2031,8892393622246505341086),(2042,1148557008972718273),(2049,8486367065098930667583),(2050,105565331071033),(2053,8265096208206829166646),(2055,31132976175410885589000222),(2056,32946032777861764011687964),(2057,126455112474729),(2060,38387527320874626991898654),(2065,69826572410959),(2075,1139539910891815085),(2076,508965588677615657),(2077,7527140876319328665753),(2078,71939794188730202393526444),(2082,1040432681274720431),(2084,1080961229026295973),(2086,4464440851152175808532),(2089,140203504943311),(2096,127005875413161),(2108,17114652855),(2124,140203505017054),(2127,633893007081303109781094121628),(2128,72846303896839356083912840),(2129,9445602261084432310432),(2136,29017651170518961557438492),(2138,123159530414173),(2144,15705358435),(2147,128658296529007),(2149,7859182273494592667801),(2155,1144037463138140328),(2159,128651384119358),(2161,68311909709049317496742046),(2162,138554573144173),(2167,105565196886077),(2170,131957099831356),(2172,102265185853589),(2173,918840439406411930),(2174,7121267470700773654676),(2181,959373385405841557),(2183,106663500767381),(2196,100065759666233),(2197,14966317166),(2206,7158138430403755819156),(2210,105565599539292),(2223,4464575970687882510377),(2227,71335294173757310892351652),(2240,116558635663509),(2252,8781713157804248031390),(2253,139104395993269),(2254,633893008114343298656080625822),(2256,105565599539308),(2257,15503630499),(2260,105565196886108),(2263,9408879933363896836265),(2265,129208120000693),(2268,436895898602479645),(2276,1058448727709048926),(2278,139650460467310),(2282,959372836052836505),(2291,77379517465979383048380571),(2292,382851052867067929),(2300,846777347407683748),(2304,7121289990348513550496),(2307,9298167936026860560442),(2313,1080995317913796767),(2315,896286152016592999),(2316,1058463023441027221),(2318,1053968768856743995),(2325,8707921675710759395486),(2330,1144042963649167542),(2333,7121289988698977624212),(2338,846777347407716521),(2341,1067459227109703853),(2343,1080992568865447998),(2344,918840439406518426),(2352,8855274924975357558894),(2354,7822284280644410130516),(2357,105565196853305),(2359,314474552489445781036144640044),(2367,139653682085999)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2444153 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1562a985d31ca9 0x468c08b81151c8d 0xb0c00383c1010e 0x3da46468e4680e3) (w 0x2784310833500e2 0x274c497903916e2 0x44010800713c6 0x258c02882c30082)) (q (w 0x3143c1404193ca 0x1b7a028c5d31876 0xc5c26183430946 0x1c634287c71daa) (w 0xfe456289e11546 0x435c4e9896312f6 0x21e02080110042 0x457c310807113dd))) (q (q (w 0xad41fc8d6b1912 0x25a449a89d91302 0x1040088021010e 0x142008c0411382) (w 0xf5c0a440418c42 0x1c1e0807680a3 0x181435f802c80ef 0x289c00386850aa2)) (q (w 0x38147b48334810f 0x1044db408f800e 0x3164e9836b0b12 0x258c008802101e2) (w 0x31601080c48193 0x2c43088ab00d1 0xffc2008e8f2372 0x306c0d987bd0cf6)))) (q (q (q (w 0x2784072874f14aa 0x34403b8087136e 0x2b46a4894b018a 0x844e9836b0022) (w 0x324497832509f6 0x44064808f12c6 0x1a629887128017 0x1fe45b88db90d92)) (q (w 0x2b4003840703b6 0x278c01089d3144a 0x1d9c0d581be80ef 0x26dc6938d5d012e) (w 0x219414288790b12 0x6bc3138625142e 0x1dc27d892f0fee 0x2b42e78d491296))) (q (q (w 0x844e98a250022 0x1de00589e312c6 0x3d9c21085d11889 0x192c3ce871904f6) (w 0xd4424f89a50a62 0x28944e980770b26 0xf0400880210016 0x1292005c9e5000e)) (q (w 0x18845518c890082 0x13404187e68083 0xc5a03bc007199e 0x432c02680770686) (w 0x44203bc00707a2 0x27842c48c890c4e 0x274c00885cf158a 0x2c4bd83f90042))))) (q (q (q (q (w 0xc94497408392c6 0x1d1c02489e100fa 0x1fec31391cd1a3a 0x20c2c980770082) (w 0x844e98011015a 0x258c005897b07f2 0x2e4f2800b1382 0x15dc026845b001d)) (q (w 0x40dc5f180d70742 0x1c55d83c1182a 0x1b5c00340118592 0x161402640418016) (w 0x1060038041009b 0x25ec55d84710021 0x8400380411ad6 0x16140a140118016))) (q (q (w 0x2dc430e86210c02 0x844e9801113c6 0x1c3c28e81ec8023 0xf4513802d0d16) (w 0x10607180dd0d9e 0x1c8c9008163044d 0x2aec1648c0b1c92 0x1de00383450782)) (q (w 0x392411080d50081 0x2aec1648c15206e 0x3932020c0070782 0x42b6809908a6) (w 0xe7c0ca8a3d1a4e 0x2e0c446885110f2 0x285c43088651c7e 0x390459d82af1c76)))) (q (q (q (w 0xccc03780f31bce 0x1de02080768003 0x28dc5a6855508dd 0x375415386531aba) (w 0x24bc234879d050a 0x96c132807709f6 0x399471d862715e2 0x10451289e316e2)) (q (w 0x1bc32f800112f6 0x274c488894b136e 0x8400384070022 0x1a000c00b05f6) (w 0x46000800b1d12 0x1fe438985931a99 0xca44f0874f145a 0x25ec6b580f3061e))) (q (q (w 0x101c4e9894b0022 0x1c00580010042 0xf5c90b85808003 0x39240034011982e) (w 0x1f1c3458d528083 0x36408a40778582 0x1f63428f6915ba 0xb0435890452091)) (q (w 0x1340034083867a 0xcbc64385c4809b 0x1c19e82c1009a 0x1a2c7448fda809b) (w 0x8b40cd84e50a82 0x289c1988fcf248a 0xf44005882f0742 0x1f42634087800e)))))) (q (q (q (q (q (w 0x1c5430a84c280fb 0x15040d0868b0056 0x139481d408f9ed2 0x3da4047819d0e82) (w 0x39c51383a1010e 0xb041e88021105e 0x2c00383311f9e 0x1c19e8076810f)) (q (w 0x13203bc0010016 0x8404380770106 0x1c000833107a2 0x1f842e4404d8016) (w 0x2a4127805d21f2 0x3f3c60b801107ae 0x3ec411380410652 0xf4492283310336))) (q (q (w 0x27844f182c1000e 0x844e98a2520c2 0x46026800b0002 0xf34184826f2091) (w 0xb041e880210022 0x1c000833d0662 0xb0419e8ceb0016 0x279400580070002)) (q (w 0x49841fc80488003 0x2e4b48c3b1302 0x1b6c23d8645018d 0x27aa008c68502ae) (w 0xe5462640018002 0x3e243f688451782 0x1e7c2e885d904ba 0x14c45bf864b19e6)))) (q (q (q (w 0x862e78007080e 0x4026cedf000d 0x192c5b7802080bb 0x1c4a588111a6a) (w 0xca43278719134a 0x274c2c28001000e 0x862c1805d03b6 0x1c03bc8111df1)) (q (w 0xde01b89b68107 0x404190c11a6a 0x2794010805d010f 0x428c6008a968043) (w 0x484c3c685a3052e 0x200c28e804d0106 0x37fc0038b951022 0x8600380010042))) (q (q (w 0x40038ff5010d 0xd242d0404d80ba 0x430401084fb13c2 0x2442010c05d009a) (w 0x1364e989b71c22 0x1de00380770001 0x15dc7bb8f5d00ad 0x427c54a8e9909e2)) (q (w 0x1e34138864f17de 0x484c5ca852b0a3a 0x15e00388111006 0x15c4db85530099) (w 0x844a58d350a56 0x1dc003800100ba 0x8600080071bfe 0x20445ca864d2339))))) (q (q (q (q (w 0x3d845f1824d07a2 0x8400380011502 0x13477c8496809b 0x8400380011022) (w 0x431c8b94809b 0x3fc000c007009a 0x15e06e90fa809b 0x2ca202ec18f0645)) (q (w 0x1de1a2830f003a 0x32c418c81a900b9 0x13400385610daa 0x252c776897b07f2) (w 0x3b7c4f589631222 0xa8c36a80770b9e 0x13400385610b1e 0x2c5a02ec583136e))) (q (q (w 0xd0439c8ad50a2e 0x20e07a89d280ef 0x1de003882700ed 0x14c4f540878106) (w 0xcac3ef8a7080a7 0x1344138087043e 0x2a9c4db805d000e 0x10a202ec007009a)) (q (w 0xdc091408782b6 0xde02e809f2182 0x69a047c55306bd 0xaac57a80070782) (w 0x23c0038827068a 0x174026809f136e 0x17ec129408f806e 0x209c01b808b011e)))) (q (q (q (w 0x134553804d000e 0x22e1ad8037800e 0x1b844138ad705c1 0x20a047c0070546) (w 0x2ce2041c9b7006e 0x2a542d387ef0cd6 0xa8c370882715ae 0x145c3f64097800e)) (q (w 0x209c56b8a950106 0x1ce400382a30dc2 0xdc045808f012e 0x20e026846b00ba) (w 0x1312045c13f13a5 0x26da047c007043e 0x23c37787950116 0x27ac02680370106))) (q (q (w 0x1312045c04d08d6 0x22c00390c710c6 0x134041821f00ba 0x11ac4f58037000e) (w 0x1c0268aa7009a 0xf445638a9c806f 0x13401b8007104e 0x1767c28962806f)) (q (w 0x134235803721ad 0x13400385470107 0x27ac02a818c8117 0x10bc3d68b0713a6) (w 0x3a8c8718009004e 0xa84113818b1842 0x302c6118c55084e 0x1047448077154e))))))) (q (q (q (q (q (q (w 0x20c1e08abb0592 0x134413846b0116 0x329c3c44009800e 0x9e00383d1104e) (w 0xc3408c84f30c29 0x1c41382011e46 0x24160833d004e 0x2862004c04d000e)) (q (w 0x28cc3408043095a 0x197c2a78d9d0b6e 0x9a455185d30aa6 0x26dc31087f70eba) (w 0x26ea013c007080e 0x843ca8027027e 0x1cb4612897a804f 0x209c01b8d6b004e))) (q (q (w 0x274c010846b000e 0x9e010846b13d6 0x106312875d0fed 0x2a9c01380770041) (w 0x9e07f8021000e 0x10e00388270111 0x4021805300ed 0x42358009004e)) (q (w 0x5546f4400981fe 0x221c02784410122 0x349416f8d011b3e 0x177c2ed8cfd0ad2) (w 0xabc0378553146e 0x101c4a589b712f6 0xdc0598651000e 0x278c48880091dda)))) (q (q (q (w 0x242c78037125e 0x242d280ff00ee 0x82013c04d000e 0x3fc0038027154e) (w 0x1c8cd8000800f 0x2caa000c0ff0012 0x27a2003c2a30daa 0x184c4f440098002)) (q (w 0x732010c0011322 0x38cc642897b0c5e 0x27a4488805b00de 0x5c4f440278002) (w 0x9c06b800112f6 0x1342013c94b136e 0x397445087f7041e 0x2c6c267885d166a))) (q (q (w 0xed437a8ef30632 0x38cc3ed8fc30766 0x27ac488896300b6 0x252c01389e913c6) (w 0x130c36f40378002 0x171c26186e48087 0x32b436e862f009b 0xe8c4bd8c111cf6)) (q (w 0x24446a4806f1c7e 0xdc342876913d2 0x26dc000894b004e 0x1dc4403402781fe) (w 0x9e2c780271032 0x21641d988d90fb5 0xac415980cb1082 0x28dc8f487c3089e))))) (q (q (q (q (w 0xde1998f431e82 0x13e2f7845304bd 0x35643ec85d10099 0x5ac0b68b5313c6) (w 0x2e0c1d98b351a2e 0xccc4f487c114ba 0x19a02ac00100de 0x172403bc0dd189e)) (q (w 0x28dc01b85d12182 0x3214317804f00aa 0x2784328879500de 0x269400b897b1e86) (w 0x37bc00089e91d22 0x9c4a589eb0b16 0xde02d8fc2804f 0x9c69a81a513d2))) (q (q (w 0x9e07f89b70002 0x258a027c7690f55 0x2b444f08db30cfe 0x15b4033810b00de) (w 0x3d647bf8a331aae 0x356426c89eb09ba 0xecc37781390e32 0x1f7437a87d9072a)) (q (w 0x361c4bd8b331e86 0x252c4f490b513a6 0x26dc00080270f2a 0x36cc267896280ab) (w 0x15b4033806f15a2 0x3d645198d57020e 0x1c646ac89eb08a6 0x1bbc0d283950766)))) (q (q (q (w 0x3d0c37a87dd0fb2 0x26945998d8712f6 0x27a485a89d31296 0x401380550f2a) (w 0x7245d0850c804f 0x26da02ac007003a 0xd1402a4027804e 0x9e01380fe80ab)) (q (w 0x31ac7448deb125d 0x37a43be891080cf 0x18bc145871900b6 0x408c3fb879d0f32) (w 0x2c6c51e87930a4e 0x25ec03389631e6e 0x28ec4438b6b002e 0x3d0c4f28db703ae))) (q (q (w 0x162c24f894b134a 0x101c01389eb13d2 0x4ba033c0010ca2 0xa2a037c03304b6) (w 0x1a6c3ce8df50366 0x100c6fd8df9147a 0x1fdc09888b100de 0x75c4a98ac51476)) (q (w 0x278400b8f431b6e 0x121c4f489e513d6 0xca44a584070ca2 0x1be000802700ce) (w 0x1a6c21d85dd0c59 0x96c132879d0b56 0xce3fc81310066 0xb3c00a831b00c1)))))) (q (q (q (q (q (w 0x37e451e81b90922 0x2dac01984031bf6 0x214c47388b51112 0x21744268a3b0262) (w 0x75c3fc8859004a 0x28b47a180171b6e 0x27944f589e112a6 0xca403789e9134a)) (q (w 0x1944013894b00ce 0x3f0a00ac001080e 0x20744f489f121ca 0x401380151a6a) (w 0xce06b8962802b 0x5c584802112f6 0x186000899113d2 0x1846b885dd1665))) (q (q (w 0x186000899113d2 0x225433e86cb0375 0x28ec3b084ff1d1e 0x254c53280a5113a) (w 0x34d46b88cb51612 0x1f742f785dd0be2 0x49ac030832913c2 0x252c4f2899121de)) (q (w 0x4013801513d2 0x3cdc0194015936e 0x1bd471d8a33147a 0xae2019c00113d2) (w 0x27ac6b890990ef6 0x75c37a86850066 0x361c4bd8f431b6e 0x27a485a89d313ca)))) (q (q (q (w 0x9c00a894b0002 0x39dc3684033936e 0x28f4132825b00c3 0x27ac5198ac51c76) (w 0x1f6451d82fd1182 0x19e00089e513d2 0x2442037c5530179 0x34d403340839d12)) (q (w 0x75c16b885900de 0x1adc7a18d5d0fba 0x274c4a589e513c2 0xca400a89e9216a) (w 0x26dc00080270066 0x1ac02a401581fe 0xce07e9010804f 0x2bec12b8e5d149d))) (q (q (w 0x4a40f2876480ab 0x2a8c2dd82691ab2 0x175c3108c1703e6 0x1bbc348858313a6) (w 0x1da438784a903ba 0x16c342871913ca 0x19e00a800113d2 0x4c35582d903cd)) (q (w 0x221c5b5858f1222 0x269442e8a3b114e 0x274c3ed85970766 0x1f642eb85e10bc6) (w 0x4203892f13d2 0x22660f89d28027 0x27a40098d030b2e 0x43bc3ed40138002))))) (q (q (q (q (w 0x27ac03380130117 0x44a5801513d2 0x175c38c834a8027 0x336c57c4067983e) (w 0x16c2be876909c2 0x160c00a408f8e32 0x274c31080668123 0x27ac4f482a30122)) (q (w 0x400989e50daa 0x19e2eb8b328027 0x4c4c8809113a6 0x4e000894b13d2) (w 0x3a9c03286350291 0x88402b40978f56 0x13c028872f189e 0x1c6404b805a80af))) (q (q (w 0x136c354859a812f 0xecc1da86f72162 0x25ec04b87d90fb6 0x17dc2cb89a5002e) (w 0x24bc4f4855f0ca2 0x13c02d40978002 0x20c4b1404f8e32 0x2667468b1b0d56)) (q (w 0x30442b82611479 0x1f642f685eb0082 0x44f487db0766 0xb6465180828083) (w 0x2c6c04c828f12c6 0x15c4f18041005e 0x21744538585134a 0x17ac2f687db0766)))) (q (q (q (w 0x274c20387d90ba2 0x44f489e5009e 0x24bc04b8d6b12f6 0xbe00a80131296) (w 0x15c51d878513c5 0x30ec26785d10bd6 0xecc1da897b0fb2 0x161404787db1c66)) (q (w 0x9c4b1809113a6 0x27a44f286d50546 0x4c4a58015005e 0x5bc372402f8002) (w 0x1c843e98ea70f9e 0x180c028404f8ed2 0x1a143b48ea70ed6 0x20e390922a80af))) (q (q (w 0x16c00b804f12f5 0x542fb87db0e32 0x44f490ef1296 0x1f3402b897a809f) (w 0x1f6c599871900b6 0x2644877804f13a6 0x5401789e913ca 0x27ac00080131296)) (q (w 0xbe2f087d88027 0x2dfc4d6404f8e4a 0x244e985d70c42 0x15e00980150122) (w 0xed48588a250f31 0x157c87290f50dea 0x12bc6db8795002a 0x492c3a240978002)))))))) (q (q (q (q (q (q (q (w 0x1f6c4c886f7099a 0x20c38c8a1f0fb2 0x1e2c4bd86a3148e 0x43288db70f2a) (w 0xe1c1108f708133 0x19401e870f0e2e 0x1cdc2e385cd0c6a 0x25c34280990986)) (q (w 0x252c2af86510bee 0x5402b80130f2a 0x3e2a032c0010012 0x342204bc5310c4e) (w 0x1e5400a90e50b0a 0x26600080650026 0x1c9451e811f0105 0x25c51e409f8e32))) (q (q (w 0x336404f87d90bd6 0x38ec2c289a50a62 0x24bc4e9897b1886 0x1e2c6db80650132) (w 0x1e544a58015095e 0x19600480570026 0x1d541198e5b17f5 0x1bdc87a40978eae)) (q (w 0x1f643cc84d71b6e 0x266000879521ca 0x289404c858b086d 0x1e544a580150abe) (w 0x194400480570026 0x1e6404b879e8133 0x31ac85889631a92 0x287c3ed8991076a)))) (q (q (q (w 0x1a8c04187190fb2 0x157c00b8db712f6 0x76c00480131296 0x15c2fb865100ca) (w 0x1e540118099002a 0x192c4d640238026 0x1e5487289d3144a 0x3845aa40838002)) (q (w 0x3d4404f87d9143e 0x38ec2c289a50a62 0x5c6db8c4312f6 0x161421b409793a6) (w 0x76c0118083012e 0x5402b800900ca 0x4e4f580131296 0x46bc0d48caf1859))) (q (q (w 0x29a011c6851f1e 0x1bd202bc0010db6 0x244032c9d30bae 0x40098d3513d2) (w 0x42647538cae8107 0x1f6400b871912f6 0x2444e985d71296 0x4c0418d3513d2)) (q (w 0x4b459a40138002 0x1fd45a040838532 0x8841eb4097815e 0xfc26187170b22) (w 0x2663fb91c90e8e 0x27e02880771045 0x2961eb84c10b21 0x1642053c0770719))))) (q (q (q (q (w 0x3ba057c4c30c3a 0x196a059c5ff0e5e 0x25c34a40bd9d0e 0x157421c865b1eb2) (w 0x65456f804700ea 0x17ac3ec84d9017a 0x22344378c43147a 0x396c42d8d99142e)) (q (w 0x27a43e18f6d0cfe 0x8f416d40478002 0x352402383b30fb6 0x252c00a855f12c6) (w 0x44f4801313c2 0x2cc03b9250808f 0x1fdc313804080eb 0x27ac93f89e300b6))) (q (q (w 0x262020c00113d2 0x285c421803f015e 0x396c33b867b0cfa 0x258c6a480470cfe) (w 0x1dc03a83bf03fa 0x25ec00a80410166 0x27847b6894b002e 0x44f589e90026)) (q (w 0x356426c8f7e807f 0xfc60f81f30f4e 0x4c4f0894b1886 0x44f489eb0f2a) (w 0xfc2c28e1c807f 0x4c4f089d3002a 0x105c04f8962807f 0x5c599897b0ba2)))) (q (q (q (w 0x27ac010800113d2 0x43bc4a5899113a6 0x19c00089e9007e 0x252c4e9803f1322) (w 0x5e048800113d2 0x1fdc3ec85af0df5 0xfe27680168043 0x22a020c001017d)) (q (w 0x5c0d2805b007e 0x18200bc00113d2 0x216412d82651186 0x3db4621801f147a) (w 0x27a43fb81311b6e 0x254c07d8001158a 0x27844f2832913d6 0x252c0098017002a))) (q (q (w 0x24bc1a28962803f 0x9ec13f842107a6 0x39dc0a08cc50162 0xd417e84570cc6) (w 0x28ec29c85310c46 0x13c0ee88591176 0x1f741ca8b331b6e 0x26b400089e90bae)) (q (w 0x274c02085d72352 0x252c4f080150abe 0x4c194801f1a6a 0x44f4801713ca) (w 0x449c40138122 0x7e000873a802f 0xf7201fc0010e89 0x430d40478002)))))) (q (q (q (q (q (w 0x19e00089f280c3 0xd8203ac0011235 0x44b6408b8002 0x25e00083928123) (w 0xf2a04cc0010755 0x43a1409f8002 0x2c600090e4815f 0x3e8205ec001240d)) (q (w 0x471440bf8002 0x31e0008586818b 0x225a064c0010225 0x450440cb8002) (w 0x3560008c6881a3 0x5ea06bc00109d1 0x41c340d98002 0x2ae00080aa81c3))) (q (q (w 0x2c82000c0010b39 0x38e1648ab51f62 0xe2c605826d084d 0x3b61648e8915a2) (w 0x31a009c01301fd 0x1fea063c8031196 0x1db421e40ef8c56 0x17fc01640f18076)) (q (w 0x335c75040f38c06 0x1d9406084b681eb 0x1fdc1348a331aae 0x2cd2060c5d70c42) (w 0x36c2017c6f1005e 0x130c2c080a91fbe 0x18bc38e85c71eaa 0x6140fa8e6281fb)))) (q (q (q (w 0x3a846ac410787d2 0x17442dc41139e42 0x3cba08ac7d90df6 0x39642b541138226) (w 0x285c26e84d310fe 0x1c643ec40838106 0x4662eb89b4822f 0x162400983331221)) (q (w 0x381a009c94b002a 0x4c07f401588e6 0x21143d9879c8027 0x1af43a78f371476) (w 0x1e6c11b87da823b 0xc258411f8e4e 0x14cc07b81b90b7a 0x8cc2f1879d0fba))) (q (q (w 0x34440278259023a 0x285c44d88651836 0x19fc43088cf1146 0x24e0498d288007) (w 0x3de811804f1479 0x38ec50b8dcf1475 0x1f642ee89b4823b 0x29b40184123983e)) (q (w 0x49e10881268063 0x452077c3fd01dd 0x1c0438f41298c3a 0x312a096c62f0dba) (w 0x22c063412f877a 0x4e616a80128263 0xbd489e810d008d 0x260c90c836d1b62))))) (q (q (q (q (w 0xcfc1608c810f8e 0x16643ee40478026 0xe943b080f4821b 0x27844f589e3074e) (w 0x1c0402d90c10fb6 0x3ec426685ff07ae 0x4fe00982c10212 0x14ea0a1c97b1322)) (q (w 0xbcc03280130336 0x50c086839523f2 0x1614748833f0582 0x11c02d40658026) (w 0x194203897b1e5e 0x320488590fc808f 0x12d44bf80659306 0x25c44be89871246))) (q (q (w 0x1920a2c0130582 0x3d2032c0130582 0xe9c1d287610bd6 0x27844f589d313c6) (w 0x16c86086f50fb6 0x4a032d01300ca 0x1940a240f59042 0x51e2eb8636828b)) (q (w 0x52e09c89eb13a6 0x11e02381451321 0x51693788610609 0x137c1ce83550095) (w 0x3d44bd8ab11e5e 0x25ec1ce810d008e 0xf5c3804047808e 0x11c004404b8bfe)))) (q (q (q (w 0x21fc4498126808f 0xfe450b81b71b92 0x390415a8f8519ba 0x274c4b181f51eda) (w 0x4364f586ef13c2 0x434093d21d13d5 0x1614748410d808e 0x25ec029810c829b)) (q (w 0x11e2c18009008e 0x3e1402481e90a01 0x258c8e682b507f2 0x147a024c0ef1bea) (w 0x17c0fd410d8982 0xe9451d84dd0ada 0x3db43ee8a17072a 0x7d478c8dcd1c82))) (q (q (w 0x27844e989b7216a 0x27ac009804712f6 0xc1a0a8c0471b1a 0x350434687110306) (w 0x4c19e82c10fa6 0x5460a8800882ab 0x1c6402d842b01f9 0x162c0098831067a)) (q (w 0x16c62987b681fb 0xcf404381578e32 0x56e009831f1062 0x17bc1a6871d21bd) (w 0x3f0c3ed84f70ba2 0x21c0ad803d0fb2 0x3ec419e88310546 0x3a3a043c0130582))))))) (q (q (q (q (q (q (w 0x2c940b1c86b0352 0x378c5628a2d07fa 0x1944160808713ca 0x28f2043c01303ea) (w 0xe9c1d2856509ba 0x37d42a980ef0bba 0x59e4f080fd1cfa 0x234c3558563091d)) (q (w 0x19d401289a50282 0x17c4317858b074a 0x3f0c3ed85d10bde 0xc7c48881670fb2) (w 0x19443ca858f1062 0x2784043892f03ea 0x58c18e40878026 0x378c56287f707fa))) (q (q (w 0x7d404389e512a6 0x27844f5897b136e 0x544328804700b2 0x17bc08940598026) (w 0x26dc5628ab1093a 0x27ac4c8897b196e 0x24023805913c2 0x21e72d886a80b3)) (q (w 0x1f74394900f0125 0xad47c28cdd0eb2 0x7d461d836f1eda 0x258c8e689b7216a) (w 0x27844f589d312f6 0x4e42038059008e 0x39f43328e7a8127 0x26cc0ab41138272)))) (q (q (q (w 0xd3c151841f0856 0x506009883100b6 0x32247168ac1010d 0x124043c3f9056a) (w 0x27844f5897b12c6 0x12602c80930ca2 0x24e4c88ed914a5 0xad40498e7d020d)) (q (w 0x25ec4b189b7073a 0x33544f089eb1322 0x16402380090092 0x1262f88dca808f) (w 0x47a02cc5d1022d 0x4e40a340938e9e 0x45e6f18968820f 0x4c19e8029173d))) (q (q (w 0x51e08389608053 0xe43188f470b95 0x4c26181d082a3 0x4ce099867482af) (w 0x25ec4b18bcd136d 0x59e8608d3502c7 0x46820b5c4ed008d 0x17443ec416d80b6)) (q (w 0x1f6479780d482df 0x6940b5816c82e3 0x2f14485416b808e 0x243c2eb80c482e7) (w 0x5ae0b58008818b 0x26f20bbc5992289 0x188c6624179978a 0x1b460f417b8cc6))))) (q (q (q (q (w 0x5f64e981391a6a 0x18cc1b884311f91 0x232431e806f0576 0x159426e8b3510b2) (w 0x26dc11f85531cf6 0x274c2eb8dcd151e 0x2784091805b0dde 0x5ac4f2406f92f6)) (q (w 0xfd409280348303 0x14e451d89e112c6 0x8fc0c0804f0a52 0x175c6e68c1f151e) (w 0x26944e980471a6a 0x25ec037817d0b0a 0xd600480471a6a 0x924211839521e9))) (q (q (w 0x13e40e833d13e2 0x4a037c5830069 0xd40378167009e 0x11c253804702d6) (w 0x31f48a24035806a 0x1bc0238d35006a 0x26c0c440358012 0x242a023c0130582)) (q (w 0x2a82027c90f1e32 0x11c035806f8b8a 0x4c160833d039e 0x13c04a8110808f) (w 0x35c05e900b19ba 0x42c01a86f500b6 0x161401a80470b26 0x48a023c5851b1a)))) (q (q (q (w 0x694027cd3500b6 0x11e2023c0470b0a 0xa84016803d09e2 0x2fac5fe80af0536) (w 0x11a04ac6d314e2 0x418400940478b16 0x270c6f189bc8137 0x35e2ee80bd92f6)) (q (w 0xcf416087210dcd 0x162c0a541118026 0x44601a84070222 0x1a1401585ff0275) (w 0x1a1405c873e824b 0x19c205cc013006a 0x25744b48a331aae 0x11ec582900b12c2))) (q (q (w 0xd402389eb12f6 0x44409dc6850b16 0x276205cc0350172 0x27ac08389791bc6) (w 0x25ec582811682cf 0xd423d89eb006a 0x1a1408880b9008e 0x42d437a40b9806a)) (q (w 0x2e42c2858b0223 0x17602e897a8173 0xd403f8071003d 0x45e00980b9008e) (w 0xcf4160807d05e1 0x4d4550407d8026 0xcf42c58099084a 0x1f6c1ca807d0026)))))) (q (q (q (q (q (w 0x38401a871900d6 0xd2035c0470172 0x7c08b806b0276 0x1f6200fc0b9008e) (w 0x1c64023858501ae 0x48a00fc01f0172 0x1b6c565805b0b16 0x106439e40479a6a)) (q (w 0x1a143bd8f8f0246 0x48a035cd350caa 0x11c035805b1556 0x1bd2023cd3508f6) (w 0x1614023406b98fa 0x7e01a801f20f2 0x3632023c49b0025 0x7e2c2801f0b16))) (q (q (w 0x4203ecc7d0fb1 0x106453740b98b26 0x19b417784c30daa 0x1a140238c870996) (w 0x4062023c0130ed2 0xad41fc8e2d1cb6 0xd209ac963022f 0x15bc0ab4047808e)) (q (w 0x49453d81bd0236 0x4c1a78d350d0a 0x46c2218464824b 0x46cc009411b9a6a) (w 0x390471d86708277 0x274c4db80ad0016 0x2e00f89eb06b6 0x1a14092811b0275)))) (q (q (q (w 0x46e01a8047003e 0x34d44b1808713d5 0xc5c3e341258ca2 0x1a1408d81578686) (w 0x4c01a8047003e 0x4c03f80708237 0x1fe8c0864880e3 0xcf418581cf1b61)) (q (w 0x10c76a897b0016 0x34d408d80710e1a 0x4c023801f006a 0x4947cf8aa08017) (w 0x25ec005862f0b92 0x1c6407087d90ba2 0x2e00980470236 0x1ab2038c11712d1))) (q (q (w 0x11c00580350136 0x2c0ab80128017 0x11c00f80350d0a 0x15f427085488017) (w 0x1b541518583160e 0x106433640478d0a 0x468c24d87110996 0x25e2070c0130d0a)) (q (w 0xd43488961022e 0xd434880c10237 0x11c3b480e0824b 0x277a023c035003e) (w 0x160c09287d90bae 0x313c53d808503f6 0x1bbc02387190e5e 0x13b43ca84070016))))) (q (q (q (q (w 0x177408c40478026 0xa945c89198810b 0x1a143878711044a 0x20c418f8d9b1732) (w 0x101c005833d0296 0x4c01a84ed0ed2 0x25d408b895c81c3 0x46601a86911386)) (q (w 0x27ac3ca86910269 0x13b407086ef12f6 0x2e7c0a540e1806a 0x13b4203800b067a) (w 0x49600980e10e5e 0x4943ec85dd0231 0x1bbc02380e10e32 0x11e27687950016))) (q (q (w 0x27ac4bd8de300e1 0x2c37780350d22 0x1c602380350dae 0xaac240802312c5) (w 0x1c43e391a30996 0x4c01a86d70d0a 0x11c01a868502ae 0x2f72011c013003e)) (q (w 0x11e4b889790bae 0x166446e8ab10181 0xd434880c5008e 0x11e01187950016) (w 0x2674038cf8313bd 0x20842c18047130e 0x4c01181a50016 0x306551811a808f)))) (q (q (q (w 0x26440608071130d 0x69466a87950dde 0x8c00580470b06 0x142412e8764808f) (w 0x49941f48d0f081e 0x3bc2ee80d50fae 0x1bbc01a8691228a 0x11c4bd81710f2a)) (q (w 0x270a038c00b0046 0x25ec038899d016e 0x8c0d2800b008e 0x17742c180bc808f) (w 0x2c0118177228a 0x41e4356400b808e 0x2c01a80470046 0x6a402e89ea8017))) (q (q (w 0xd41a780072142 0x1e009801f003a 0x2694497821d1221 0x148c0fd818f00be) (w 0x8e00982c1067a 0x28f2023c11712cd 0x30ec3ae875f0bd6 0x11c4b191cd010e)) (q (w 0x2c08280350d22 0x8c4f58047874a 0xe542c4800712f6 0x16c00f86f50fb6) (w 0x8a02ec7950016 0x1f62011c01301ce 0x17e005805b008e 0x14a003c589000d))))))))) (q (q (q (q (q (q (q (q (w 0xe54029c0230b06 0x174005805b0fb6 0x1fe2003c01f000e 0x12cc777405d9cba) (w 0xb0419e86e7173e 0x11c3ed40718026 0x42d4038800b00b6 0x25ec4f5808d0f2a)) (q (w 0x31f401a800b000e 0x2c01a8007011a 0x11e005816c800f 0xebc0174007800e) (w 0x26c4e0402f80aa 0x1c005803500e3 0x32541ae80c2810f 0x27ac043802300be))) (q (q (w 0x7c4bd90f5072a 0x8e2c1800b000e 0x160c04d80cf13d5 0x43d41ca803500a6) (w 0x8c0058007003e 0x131c543871a8047 0x4c19e82c1016a 0xcf4160806e80a7)) (q (w 0xcf40e780530026 0xd0c4e080130582 0x1f642e8803500e2 0x8c00f811100b6) (w 0x8c06b80070016 0x2c02d80070fb2 0x222003c00b02da 0x2c02d80351556)))) (q (q (q (w 0x1e02380071a6a 0x2e59a8cd700b9 0x432003c0070011 0x3904005401f8eda) (w 0x3447ee85eb074a 0x16c6e686f50fb6 0x19243d1910e8017 0x147c05784e7097a)) (q (w 0x4c00f82a30f6a 0x8346b387c28047 0x27b44dc8b3f06e6 0x6a4461846d0d3a) (w 0xc74432889b085a 0x1fe41fd8dc71aa6 0x43044f580131c82 0x7c011874713a6))) (q (q (w 0x2a401e84f70a7a 0xc4c2c283d70b02 0x1b8424382c11f62 0x560098593002a) (w 0x1ed200fc719183d 0x2a82011c53d0eda 0x8a01ac0131642 0x2144e986f5003e)) (q (w 0xa8c37080150b0a 0x4c1608fb1006a 0x7e40a8700802b 0x7c860800b1451) (w 0x1b1c324802b1a8e 0x11f428d8541227a 0x17cc0d4858108ce 0xd427b8f790146))))) (q (q (q (q (w 0x4c1608fb107ae 0x3a44203814306b6 0x52c003897b002a 0x25ac2e24015880e) (w 0x243a011caa1006a 0x313a015c92d0676 0x5544058591021e 0x1904005876d0982)) (q (w 0xb04032802309ee 0xc4c07a802b0026 0x5600a897b000e 0x52011caa31369) (w 0x32ca00ac4070296 0x4242ff87010c3a 0x1ea4101402b8026 0x23941c1872f0192))) (q (q (w 0x1f141518c9b0e1e 0x11d40098ed50986 0x74093802b190e 0xc4c2c486a50b0a) (w 0x4c00a897b000e 0x43c627903c8057 0x13042c8880b017e 0x32a01dc03b0c82)) (q (w 0x4da023c5451912 0x3272029c68b1e4a 0x17e2c885c7021e 0x1962618f55026d) (w 0x3f6c3e2868b1749 0x43c3ee8c4f072a 0x16442e385d1017e 0x48ea037c01300ca)))) (q (q (q (w 0x12ec2c08a7b0176 0x3401d805f090a 0x1bc23a80130d1a 0x25ec20380470c3a) (w 0x542c980ad0056 0x11c312800b13d6 0xac4bd840713d6 0xae4e98015015a)) (q (w 0x8a037c32712c5 0x2f142c489eb094a 0x1c89480ad0056 0x17a011c0150f2a) (w 0xf6a015c06500a6 0x160405091990e32 0xec015800d090a 0x189400591cd0e8e))) (q (q (w 0x101c4f580470c3a 0x164c2c480ad12f6 0x8c00a8007194a 0xc944b0400d93a6) (w 0x1c2c006402b925a 0x329405685370056 0x101c00380150046 0x244419d892e801b)) (q (w 0x1f6c1ca86b4802b 0xa8c0ad80239062 0x3201dc00d0026 0x18bc0a080130046) (w 0x1bc0b94023801a 0xec011858f0b06 0x8e0068795000e 0xc74259815103a9)))))) (q (q (q (q (q (w 0xa6c1508035005a 0x1f6c2e883950846 0x20c400383130fb2 0xa600980fd0052) (w 0x1ec414d876d0069 0x1f438c80d902b6 0x160c014858b065a 0x344188007063e)) (q (w 0x3292014c0130046 0x1c01180290b1e 0x19ba006c009001a 0x8e006800701ea) (w 0x340119005000d 0x542a58012801b 0x1c00680270626 0x2f1408389b48047))) (q (q (w 0xa65e289b6804f 0xc4c04d8ceb0605 0x8c160800d000e 0x2bc07540238026) (w 0x316c2a0913d0c82 0x2be46de87c50f6a 0x2c1c3c0857505de 0x1b5401c87730906)) (q (w 0x48c36c40398026 0xee0098541227a 0x1604029c7472255 0xec032c48105de) (w 0x67c1148e388077 0xf42e081c702a6 0x1c189803b14e2 0x164c36a808f0072)))) (q (q (q (w 0x2f2201cc0130546 0x2201dc0130386 0x1c189803b0072 0x316c5388c7e8073) (w 0x3b52037c0a1013a 0xec037803900ca 0x4c36a80070626 0x342c7858913d6)) (q (w 0x24419380748073 0x8c01c912880cb 0xc940484039800e 0x16246524017802e) (w 0x130c39f406f800e 0x1894005876900be 0x1bc02381070c3a 0x2b429b897b080e))) (q (q (w 0x32940068313016a 0x8c01c802b002e 0x32942c78013000e 0x401401180070072) (w 0x33aa005c0070046 0x4c16080070626 0x2c0b289ea801b 0x201cc00d0047)) (q (w 0x2792000c621020e 0x26dc0048e410ce2 0x3ec401a84f70b0a 0x27ac4e9897b0582) (w 0x2202fc0130016 0x2d14000835b027e 0x25ec20389eb13a6 0x44a401c805f0016))))) (q (q (q (q (w 0x4184000c0070072 0x2e408840398026 0x164c032858502ce 0x40058407000e) (w 0x10c09d405f8072 0x11d4387404388ca 0x1e2032c4bb0d0a 0x10c03287191752)) (q (w 0xe420381670222 0x2c02f80010b12 0x51a000c0090026 0x44a2021c70b064e) (w 0x601c80070002 0x1fc2c840398b06 0x1c7426085fd0bf2 0x378c4f2405f8026))) (q (q (w 0x43d42f7834c80cb 0x19402f86c3249e 0x244db89eb09ee 0xb047d88263006a) (w 0x25ec2c780390026 0x8e01180010016 0x8a000c58f0001 0x489440238136)) (q (w 0x52000c0070046 0x8e00080070b12 0x1c4401f824d0191 0x2d43598419003e) (w 0x47343a3895313c2 0x10c08880470c3a 0xd0c00680170056 0x101c00383130b26)))) (q (q (q (w 0x25ec04c89eb0002 0x4c05680230016 0x163c0008007002a 0x60008007002a) (w 0x4012005ca311251 0x19bc0038001001a 0x2a82000c0070002 0x19a006c0130146)) (q (w 0x20243a3817d0d2e 0x160c0e08caf2182 0xca418e81a91f62 0xb04799800d079e) (w 0x2a5a00bc0130002 0x214361401f9752 0x2074124801e8047 0xf3c00b8d350046))) (q (q (w 0x32bc829806d001a 0x41608fb1006a 0x5e00481390026 0x5c00385892251) (w 0x240278000803f 0x7c00081a5159a 0x19ec29484768057 0x26940b180cd1ba2)) (q (w 0x1c9c4e989e112c6 0x48c4db86ef0e4a 0x27944bd80850046 0x1b0a011c0011a6a) (w 0x8c4db85dd094e 0x7c00b80011a6a 0x5ea011c5930056 0x269429885390092))))))) (q (q (q (q (q (q (w 0x26dc392872713a6 0x25ec04281790246 0x2aac01ac0011a6a 0x7c20380010046) (w 0x242c9802b015a 0x5e00380172252 0x2c01a87951789 0x34d4003800d0b26)) (q (w 0x2b400b84070002 0x92c773400b8b12 0x5c00080070016 0x1c00b80150012) (w 0x34d40bb80088017 0x19bc2c7800b0002 0x29a000c0070016 0x2e1dd80078586))) (q (q (w 0x2c000400d8026 0x206c8f3400b8026 0x4c15183bb1446 0x2f1401389c2802b) (w 0x1e5420381110016 0xd4433480150017 0x41dd80ad23aa 0x2a00bc0090026)) (q (w 0x199c8ea80ad0b1e 0x240098001002e 0xeec03c88008017 0x19fc43040178026) (w 0x41b589ef076e 0x7e09c85e71aae 0x7c0348ac513c1 0x28cc74487dd12c6)))) (q (q (q (w 0x274c2f38f19096e 0x27ac4db81db134a 0x2c24f81110dde 0x420391d50b26) (w 0x5a011c0130272 0x101c08880230296 0x4c005800123aa 0x1c9c7e140178b1e)) (q (w 0x15944d284530226 0x17742a9800106d6 0x1c9439381128047 0x41b5812302f2) (w 0x9c40e83e0804f 0x101c05680171a6a 0x47544db800b0776 0x5e00480130002))) (q (q (w 0x1f740eb80330cc5 0x42d44f28f190a62 0x4e4000836b13a6 0x164c4db89a5004f) (w 0x2c00091d5080e 0x100451e402b8026 0x20044f087d1059e 0xce00987190e4e)) (q (w 0x1cc43a38afd13c1 0x8ac6a1809303c2 0xdac01987db1ca2 0xd0c1a883bb0586) (w 0x24bc19289a509f6 0x27ac4f28f3703ae 0x26dc2f889630b26 0x2c00b802b02c2))))) (q (q (q (q (w 0x4c203800123aa 0x47c72840338272 0x17c401990f51a9e 0x75c4f584fb06d6) (w 0x475420389b713ca 0x4e400b80010016 0x3dd407240338026 0x1c6480888010202)) (q (w 0xcc3ee87d90dea 0x26dc4f589e503ae 0x13ec8ea840706d6 0x401581610016) (w 0xae09c8013002e 0xac0bc8023136d 0x475420380ad0b26 0x8e009800b0002))) (q (q (w 0x108404081590a25 0xcd47b4826d05f2 0xd441dd8d351446 0x8c004402b8026) (w 0x400580170056 0x4c00380008017 0x1ec40298590800f 0x403b872f0976)) (q (w 0x4c00088f70a86 0x4c00080771716 0x1e5228006802f 0x8e009819b0279) (w 0x1624015c0070221 0x18bc2e340338b1e 0x173425d8702806b 0x3f3403b86dd0073)))) (q (q (q (w 0x2201fc0130586 0x162401440338066 0xa60198795015a 0x4c16180770071) (w 0xa601480088067 0x20a019c6dd0065 0xdac1f890031bea 0x8fc2a985dd0002)) (q (w 0x3d1457d8fc31cfa 0x10e19f80128073 0x4a023c34f0025 0x67c00940498336) (w 0x14e1dd8012809f 0x4a02fc3c30025 0xbcc00940658586 0x1a617c801280cf))) (q (q (w 0x4a036c139032d 0x2b9c009406f953a 0x1d61e2801280e3 0x404203cc8f70025) (w 0xd8c009407d8272 0x2065c5801280ff 0x4a041cfc10025 0x4e472840879f9a)) (q (w 0x23616580128113 0x4a047c1f70025 0x148c00940918212 0x28607c8012813b) (w 0x4a051c3350025 0x1c1400940a7a346 0x2be68580128153 0x4a05ac139096d)))))) (q (q (q (q (q (w 0x19cc00940b78d6a 0x2ee90c80128173 0x4a039c13900e5 0xb4c00940bd8a76) (w 0x3063c78012817f 0x4a061c36d0025 0x200400940c58e66 0x32e13a80128193)) (q (w 0x572009cc8d0025 0x1cc1be40cd8d1a 0x2b419083ef0ff2 0x1cc07a896280e7) (w 0x26442f38a331aae 0x34d44f589b713a6 0x3da039c5890016 0x28cc09183f10e4e))) (q (q (w 0x18843fd81cb02f2 0x2b44f589d31322 0x21604280290016 0x1cc04280c70221) (w 0x2c014808b0b12 0xa603287c68017 0x11604680f30089 0x4b410d805f0715)) (q (w 0x21603280b100e7 0x2b12005c58f0015 0x2c004408b87de 0x1dc03c838c8017) (w 0x403cc0650166 0x52422e8c98811b 0x17fc06087bb184e 0x24404780b90186)))) (q (q (q (w 0x19402980470152 0x16c04689e4815b 0x2dc6418202811b 0x112c0ec8473003a) (w 0x2eb4715845d0972 0x24405c80c30182 0x14c02382a30152 0x4043800b00ca)) (q (w 0x10c383830a803b 0x10043fd408780ca 0x3d5c07d40918c56 0x21c4c889eb12c6) (w 0x1c6400e800100b6 0x1c200ec05b011a 0x744f240719816 0x23604780b8803b))) (q (q (w 0x23e2c181a50261 0x1a2c34680bb011a 0x2c600080650f8e 0x16c00e81a513c9) (w 0x408c60b8002803b 0xfbc2008991015a 0x258c4f58953158a 0x76c00080870162)) (q (w 0x1c9c3ca805b0e32 0x202001c01d13c2 0x14c005858300e2 0x160c020401d8002) (w 0x2bec5328ec48083 0x27844f589911bea 0x1f642f085e30fb6 0x74001800100f2))))) (q (q (q (q (w 0x278c863811480e3 0x10c55783d71ae2 0x2b600090c10006 0x35c44c881ff13c5) (w 0x7600e80ad13c2 0x27ac4f190c70041 0x1c400e8021a182 0x2f4046401d8006)) (q (w 0x2642038c0a90142 0x27944f089eb0116 0x4043896300e2 0x9644f14071803a) (w 0x1c44f289e113d6 0x175c07d401d803a 0x34d4043c7d900e3 0x142001c003003a))) (q (q (w 0x2abc34f80e909de 0x38c03a8e0715a2 0x14c0328ea90106 0x7c3ee401d808e) (w 0x1d64e990b51426 0x14c027829d22cd 0x214c00c84be809f 0x3cdc432802700fa)) (q (w 0x284c71d87dd0e4a 0x4b44e990b500ea 0x27ac48889632252 0x76c005836b001a) (w 0x1bbc00189b7080e 0x438c804f003a 0x8fc26e81128033 0x41b587dd0aca)))) (q (q (q (w 0x6400ec5530bba 0x6600189b7080e 0x142013c2210145 0x3f0c000802702de) (w 0x6600189b70032 0x30fc0af8c4f01e1 0x1eba027c06f0546 0x27844f589e3218e)) (q (w 0x17bc3ed80890462 0x41b587d90be2 0xc4db801900b6 0x743ec4019880e) (w 0x29401e401d8bba 0x1940218ea91046 0xc01f800680df 0x3d14765403f8002))) (q (q (w 0x1f6411f801d1ae6 0xfc4db85dd1cfa 0xfe37780030f2a 0x1f64277808500c1) (w 0x37436785d10d3e 0xf4011806f00a2 0x10c55780651d52 0x279452f88608047)) (q (w 0x27ac26e8afb166a 0x1f646b98a73047e 0x17742a9801d1cfa 0x2abc01e84f70046) (w 0x403280431d52 0xfc4888003136e 0x1e5c33140238016 0x42d43fc814f13ca)))))))) (q (q (q (q (q (w 0x2144c883ef13a6 0x2c488800113d6 0x2fc026406192c6 0x274c110862f019a) (w 0xe542e885e700a2 0x19403087db0fb2 0xfc00189b70002 0x396201fc0230032)) (q (w 0x220c56080050962 0x213401c84eb119a 0xebc4f584dd004a 0x1f646b98a7300c6) (w 0x154c73d801d1cfa 0x26dc011803f0bba 0x2c000836b1222 0x1637780190006))) (q (q (w 0x4604367804900d1 0xf5c2e385c9097a 0x1bd44db85d10bba 0x2abc01e87db072a) (w 0x403280431d52 0x1402d80030016 0x1400c92348047 0xc4db40058046)) (q (w 0x396421880308033 0x9442688cd1106 0xebc73d87d909ba 0x743ee85650762) (w 0x154c2ee800106d6 0x34d437780190047 0x1ac69a4019800a 0xe00180050032)))) (q (q (q (w 0x14c5c38f690139 0x342c1814a800b 0x16b200cc001080e 0xcb43d884990a1e) (w 0x37c627858518a6 0x320403d913d001e 0x1e403289830e0e 0x1fa007c0970002)) (q (w 0x1f741ca838b1ed2 0x1664001800100ca 0x1e400c8003001e 0x26da007c5830002) (w 0x3c00340198046 0x4b402f8816800f 0x640008077000e 0xb2003c00f0dde))) (q (q (w 0x12c0288603025e 0x3e0008065004e 0x27ba012c2670289 0x2b240128a6514be) (w 0x27ac0a7812b0f92 0x2644005891113a6 0xb61818583004b 0x1c001800b001e)) (q (w 0x27847438a72801f 0x7c79b892f023a 0x3b450980b512c6 0x101c488809913a6) (w 0x27ac11f800100a6 0x4b200fc00b0fb2 0x17443ee801f025e 0x1bbc032802700a2))))) (q (q (q (q (w 0xc00789b70002 0x1cc012400f800e 0xc032800f0606 0x3e00580070002) (w 0x369c368806d03c5 0x27944a981b30126 0x213c44588c7125e 0x2446fa867f10c2)) (q (w 0x144b1891113c2 0x3c001800b0002 0x2c01689eb000e 0x3c00c80070006) (w 0x4a460c40058dde 0x27844f589e3218e 0x1e00290c100b6 0x1c002805b0041))) (q (q (w 0x16c0208d34800b 0x782003c005034a 0x24bc4f089630366 0x178c2f0836b0112) (w 0x32943ed8d350fb2 0x2c00080050156 0x1aa007c05b0006 0x1469a81a5000e)) (q (w 0x4bc0d080c4800f 0x40328053182a 0x23c002401f8006 0x34d43778019003e) (w 0x101c0074005800a 0x1402d817f000a 0x2bc001c003000e 0x1b3c02240058002)))) (w 0xa400980a70d0e 0x16140a5800780ca 0x160c00184070002 0x1f)))))
set_option maxRecDepth 65536 in
private def delta4 : List (Nat × Nat) := [(0,1523833),(1,126452226793576),(2,129201005863016),(3,1040448625334247514),(4,124),(5,1253497),(6,1085496715766095962),(7,9371905362276343816296),(8,71032915203445109829075034),(10,9408924968260323467433),(11,633898146565761142422609272922),(12,954831848600322139),(14,563016479982395456),(17,563016480989077589),(19,129205569806511),(21,8892339566401157013594),(23,38388006940718095955107868),(25,8892389113148044836954),(26,123709823729754),(27,128651249803349),(29,8892371081157147959459),(33,12416639145),(35,12953526441),(39,42540184507731615648266041308715794601),(40,1058466871261904986),(41,12953559227),(42,1751970081216880705),(43,77077876496060909987823785),(44,15906611325),(45,15704498285),(46,1751970081216643102),(47,12685107373),(50,1532083),(51,103366442500244),(53,128657088553051),(56,117106377728091),(59,1085496715363180634),(64,12617998490),(66,1080987618177294426),(67,117106377850971),(68,2804193363119000879132),(74,596757829619409930791941292168),(75,141304291655872),(77,15503646889),(79,141304291786944),(81,12953542826),(87,15772475579),(95,8338730058269066600611),(100,8707921675709886980186),(101,76775645059173300806623419),(105,1008911881862111323),(106,954868680360681536),(109,1144046262452486326),(127,120),(129,8670816494189718904986),(133,132506923622601),(136,128657894572157),(153,633893310382813298646586712216),(165,1144037459043770432),(166,126458132373609),(180,409874300838060057),(186,9408924968810616201385),(209,1646688),(210,17114734827),(360,1058472919515340958),(404,16108011625),(417,131957033337000),(429,123159531028632),(497,8855509139100659941542),(502,4132561623149070229532),(583,6815166956831374614784073030508569),(591,16107765865),(637,16107503721),(645,131955422748872),(719,70730720777161778232909986),(740,122060555894874),(773,1044962120767660190),(779,16175161470),(791,15101321306),(812,7822266266799079358613),(822,130857387450534),(849,1013430874988077146),(853,4464440851152645595156),(871,873801142919979098),(882,8191345267310241005658),(890,15704498268),(997,1071984270166532259),(1309,216059135492124),(1336,132507192058014),(1347,1044962122311262411),(1367,842274297670394025),(1434,213310356422684),(1474,77380144857966264442282185),(1506,563011532180070424),(1519,4685909893919564898329),(1551,68726725288027),(1552,103366643736739),(1577,132507192090782),(1580,1004406083547447455),(1598,116556621914203),(1617,4464440855001540362265),(1665,109962438058089),(1690,2089050),(1703,131957099847791),(1721,50583642480708),(1854,68725584339004),(1864,126457259958377),(1876,101167352135839),(1932,68726725288021),(2017,68726725238869),(2057,126455112474729),(2086,4464440851152175808532),(2124,140203505017054),(2138,123159530414173),(2170,131957099831356)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready4 : fits4 (runProg 6 (evenMask 217) (bank3,get4 bank3 0) prog4).1 delta4 = true := by rfl
set_option maxRecDepth 65536 in
private def bank4 : Store4 := carry4 6 s2444153 delta4
set_option maxRecDepth 65536 in
private def prog5 : Prog := (q (q (q (q (q (w 0x44db80230019 0x28a009c6ef001e 0x20436786870b3e 0x742f780890456) (w 0x1b5402389b70076 0x4029840706d6 0x16c3ed86f5020a 0x4c088401f8006)) (q (w 0x328c4d24021801e 0x8ec04a8911125e 0x26dc2f78089046e 0x41b580210d46) (w 0x1bd408285d1080e 0x6c001805b0fb6 0x2c0078013003e 0x4c00e89b68027))) (q (q (w 0x2007c407001e 0x16140034013815e 0x6e00180078002 0x275c4c7802f13bd) (w 0x1f6c37a8c1f0bc6 0x6c002805b001e 0x1f2c372401f8b06 0xd4351860b14e2)) (q (w 0x8685a86d50c5e 0x7c37a85d10002 0x442011c0050006 0x172012c005003e) (w 0x413435581210812 0x278c4d2848f0ac6 0x162c4f58911125e 0x2cd451d88d10f2a)))) (q (q (q (w 0x3c0118991075e 0x19444db85ef020a 0x7c37a87db004a 0x8e002805b0016) (w 0x270c4dd80551669 0x178406a85dd075e 0x1f6c37a81050046 0x3c002805b003e)) (q (w 0x7e04d8002801f 0x6c002805b010d 0x32402c80508037 0x101c4db801d004e) (w 0x76000801b0006 0x27ac4f28d4f0f35 0x4142f78089046e 0x7402d90f50dea))) (q (q (w 0x41b58407136e 0xd6a00ec00f0036 0x8e0058001010a 0x2fc1c6866d0d9d) (w 0x1443bf81c70442 0x1f6c3ec83950ba2 0x2c03280110046 0x6400186850002)) (q (w 0x7c007801b0dde 0x3c00f801d01b6 0x6604f81328023 0x2a1c0658c2107c5) (w 0x182c00c86cf0d12 0x1a8c1a1850b0b92 0x42d42c5862f006a 0x4400085d10016))))) (q (q (q (q (w 0x1bd400790f5072a 0x31f4001801b000a 0xe00d80050dea 0x34d400d800500d5) (w 0xca001c0090006 0x1603280770206 0x9c0298047009d 0x17c002400f9062)) (q (w 0x154c0b440058066 0x660a680028023 0x3c203814b0019 0x400190130652) (w 0x64088400d8012 0xc748858b0012 0x5d400a400d801a 0x404c1948001001a))) (q (q (w 0xf2006c0031d22 0x3aa45578c53170a 0x1aec00080650086 0x34c00b400f8006) (w 0x25c3ec8719001e 0x3a4419486bb216a 0xc00480192026 0x42d437a89eb001a)) (q (w 0xfb2006c0090032 0x35cc73e8fc30022 0x1bbc00285dd178a 0x162c006400f8002) (w 0xda006c0031d22 0x26dc0068d35034a 0xc19480090032 0x1e0388007001b)))) (q (q (q (w 0x2442008c0130019 0x4437a40138016 0x19640334007800e 0x4029800b00ca) (w 0x32005c047000e 0x1401540158216 0x82002c0070002 0x400286f50ba2)) (q (w 0x274a002c00d000e 0x26dc0098bdf001e 0x1c3ca86171322 0x1403580050016) (w 0x161424f4005800e 0x36a007c0050006 0x34008800b0136 0x316484c400b800a))) (q (q (w 0x19402b82d100a6 0x177437a800d0002 0xc24f800f136e 0x60058d35000a) (w 0xc681801509f5 0x3c640d140058002 0x1402d8007136e 0x2400080031a06)) (w 0x1fe 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1.H2 := by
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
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
  have Z427 := (m.upC 9 0 [8, 13, 25] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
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
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z475 := (m.upC 10 0 [11, 8, 14] (by decide))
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
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z632 := (m.lowC 12 1 [14, 8, 4, 28, 44] (by decide))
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
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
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
  have Z1004 := (m.sepC 20 (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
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
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1297 := (m.upC 25 1 [24, 27, 17] (by decide))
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
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1429 := (m.upC 28 0 [29, 30, 24] (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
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
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1545 := (m.upC 30 0 [28, 26, 22] (by decide))
  have Z1546 := (m.upC 30 0 [28, 26, 14] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1658 := (m.upC 32 0 [36, 40, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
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
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2017 := (m.upC 39 0 [38, 35, 55] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2060 := (m.lowC 39 1 [38, 37, 35, 55, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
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
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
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
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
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
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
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
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2696 := (m.lowC 51 1 [50, 49, 55, 35, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z2803 := (m.lowC 53 1 [52, 55, 61, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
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
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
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
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3536 := (m.bitC 22 0 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3599 := (m.bitC 29 1 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3649 := (m.bitC 34 4 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3699 := (m.bitC 40 1 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3752 := (m.bitC 46 1 (by decide))
  have Z3753 := (m.bitC 46 2 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3773 := (m.bitC 48 4 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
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
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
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
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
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
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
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
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3925 u50 50) u114 114)
  have u66 := (R (R Z3926 u50 50) u114 114)
  have u3 := (R (R Z3965 u50 50) u114 114)
  have u67 := (R (R Z3966 u50 50) u114 114)
  have u8 := (R (R Z4001 u50 50) u114 114)
  have u72 := (R (R Z4002 u50 50) u114 114)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u142 := (R Z3452 u207 207)
  have u148 := (R Z3512 u211 211)
  have u151 := (R Z3536 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2444153 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),(R (R Z3258 u123 123) u125 125),(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z1001,Z4163,Z1001,Z1001⟩,Z1553,Z2361⟩,⟨⟨Z459,Z3445,Z459,Z459⟩,Z1172,(R u107 Z1786 107),(R u57 Z2506 57)⟩,⟨⟨(R u6 Z650 6),Z4016,(R u6 Z650 6),(R u6 Z650 6)⟩,(R (R Z1345 u59 59) u155 155),(R u7 Z1973 7),(R (R Z2725 u61 61) u181 181)⟩,⟨⟨(R u65 Z828 65),Z4086,(R u65 Z828 65),(R u65 Z828 65)⟩,(R (R Z1454 u61 61) u157 157),(R (R u107 (R Z2222 u105 105) 107) u123 123),Z2846⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3302,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1045,(R Z1634 u95 95),Z2385⟩,⟨⟨(R u107 Z507 107),Z3524,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1204,Z1837,Z2624⟩,⟨⟨(R u7 Z691 7),Z4033,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1382,Z2011,Z2761⟩,⟨⟨(R (R Z894 u66 66) u114 114),Z4104,(R (R Z894 u66 66) u114 114),(R (R Z894 u66 66) u114 114)⟩,Z1487,(R u108 Z2265 108),Z2887⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3318,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1086 70),(R u65 Z1673 65),(R u107 Z2419 107)⟩,⟨⟨(R u108 Z566 108),Z3644,(R u108 Z566 108),(R u108 Z566 108)⟩,(R u121 Z1246 121),Z1892,Z2654⟩,⟨⟨Z739,Z4050,Z739,Z739⟩,Z1404,Z2048,Z2803⟩,⟨⟨Z926,Z4121,Z926,Z926⟩,Z1511,Z2306,(R u57 Z2928 57)⟩⟩,⟨⟨⟨Z424,Z3382,Z424,Z424⟩,(R u7 Z1124 7),(R (R Z1743 u66 66) u114 114),(R (R (R Z2460 u44 44) u64 64) u176 176)⟩,⟨⟨Z619,Z3753,Z619,Z619⟩,(R (R Z1294 u58 58) u154 154),(R u70 Z1935 70),Z2692⟩,⟨⟨Z784,Z4069,Z784,Z784⟩,Z1421,Z2124,Z2823⟩,⟨⟨(R Z973 u148 148),(R (R Z4147 u50 50) u114 114),(R Z973 u148 148),(R Z973 u148 148)⟩,Z1533,Z2337,Z3198⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R (R Z3263 u95 95) u123 123) u125 125),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨Z1013,Z4167,Z1013,Z1013⟩,Z1590,Z2367⟩,⟨⟨(R Z469 u66 66),Z3472,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1181,Z1800,(R u121 Z2529 121)⟩,⟨⟨(R u70 Z661 70),Z4020,(R u70 Z661 70),(R u70 Z661 70)⟩,(R (R Z1370 u95 95) u123 123),(R u7 Z1978 7),Z2736⟩,⟨⟨(R u65 Z835 65),Z4090,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1471,(R u108 (R u107 Z2253 107) 108),Z2853⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3306,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1055 u69 69),(R Z1638 u95 95),Z2396⟩,⟨⟨(R u107 Z519 107),Z3555,(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1213 u72 72),Z1852,Z2632⟩,⟨⟨(R u7 Z700 7),Z4037,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1386,Z2019,(R Z2776 u50 50)⟩,⟨⟨Z898,Z4108,Z898,Z898⟩,Z1492,(R u108 Z2269 108),Z2896⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3323,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u70 Z1095 70),(R u65 Z1685 65),Z2424⟩,⟨⟨Z580,Z3661,Z580,Z580⟩,(R u121 Z1255 121),(R Z1902 u69 69),Z2664⟩,⟨⟨Z751,Z4055,Z751,Z751⟩,Z1408,(R Z2059 u72 72),Z2807⟩,⟨⟨Z933,Z4134,Z933,Z933⟩,Z1516,(R (R Z2325 u105 105) u125 125),Z3052⟩⟩,⟨⟨⟨Z431,Z3388,Z431,Z431⟩,(R u7 Z1130 7),Z1749,Z2471⟩,⟨⟨(R Z628 u69 69),Z3773,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1303,(R u70 Z1944 70),(R Z2696 u114 114)⟩,⟨⟨(R Z791 u72 72),Z4073,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1427,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2833⟩,⟨⟨Z978,(R (R Z4151 u50 50) u114 114),Z978,Z978⟩,Z1538,Z2342,(R (R Z3205 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z141,Z3294,Z141,Z141⟩,(R Z1027 u5 5),(R (R Z1610 u64 64) u160 160),Z2374⟩,⟨⟨Z475,Z3495,Z475,Z475⟩,(R Z1189 u8 8),(R (R Z1824 u44 44) u164 164),Z2594⟩,⟨⟨(R u70 Z670 70),(R (R Z4025 u50 50) u114 114),(R u70 Z670 70),(R u70 Z670 70)⟩,(R (R Z1374 u95 95) u123 123),(R u71 Z1994 71),(R Z2748 u125 125)⟩,⟨⟨Z847,(R (R Z4095 u50 50) u114 114),Z847,Z847⟩,(R Z1479 u125 125),(R u108 (R u107 Z2257 107) 108),Z2857⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3310,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u6 Z1065 6),(R u1 Z1647 1),Z2410⟩,⟨⟨Z532,Z3608,Z532,Z532⟩,(R u57 Z1225 57),(R Z1875 u5 5),(R Z2641 u123 123)⟩,⟨⟨(R u7 Z706 7),Z4042,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1390,Z2028,Z2783⟩,⟨⟨Z905,Z4112,Z905,Z905⟩,Z1497,Z2280,Z2906⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3351,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u70 Z1102 70),Z1698,Z2435⟩,⟨⟨(R Z601 u5 5),Z3690,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u121 Z1261 121),(R u6 Z1914 6),Z2678⟩,⟨⟨(R Z760 u8 8),Z4059,(R Z760 u8 8),(R Z760 u8 8)⟩,Z1413,(R Z2063 u72 72),Z2812⟩,⟨⟨Z942,Z4139,Z942,Z942⟩,Z1520,Z2329,(R u108 Z3098 108)⟩⟩,⟨⟨⟨Z440,Z3415,Z440,Z440⟩,(R u71 Z1146 71),(R (R Z1772 u3 3) u43 43),Z2476⟩,⟨⟨Z633,Z3817,Z633,Z633⟩,(R Z1317 u122 122),(R u70 Z1950 70),Z2703⟩,⟨⟨(R u1 Z802 1),Z4077,(R u1 Z802 1),(R u1 Z802 1)⟩,Z1434,(R u108 Z2156 108),Z2837⟩,⟨⟨Z986,Z4155,Z986,Z986⟩,Z1543,Z2348,(R (R Z3209 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3298,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1037,Z1626,Z2379⟩,⟨⟨(R (R Z500 u3 3) u43 43),Z3505,(R (R Z500 u3 3) u43 43),(R (R Z500 u3 3) u43 43)⟩,Z1196,(R u108 Z1830 108),(R (R Z2618 u59 59) u179 179)⟩,⟨⟨(R u70 Z677 70),Z4029,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1378,(R u71 Z2002 71),Z2753⟩,⟨⟨Z872,Z4099,Z872,Z872⟩,Z1483,(R u108 Z2261 108),(R (R Z2880 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3314,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u6 Z1073 6),(R u1 Z1655 1),(R u107 Z2414 107)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z3632,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1232 57),Z1884,(R Z2646 u123 123)⟩,⟨⟨(R u71 Z723 71),Z4046,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1394,Z2038,Z2794⟩,⟨⟨Z916,Z4117,Z916,Z916⟩,Z1505,(R (R Z2299 u61 61) u173 173),Z2910⟩⟩,⟨⟨⟨(R u65 Z408 65),Z3375,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u7 Z1116 7),Z1720,Z2450⟩,⟨⟨Z612,Z3742,Z612,Z612⟩,Z1286,(R u6 Z1921 6),Z2682⟩,⟨⟨Z771,Z4064,Z771,Z771⟩,Z1417,(R u57 Z2081 57),Z2817⟩,⟨⟨(R Z950 u67 67),Z4143,(R Z950 u67 67),(R Z950 u67 67)⟩,Z1526,Z2333,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z450,Z3425,Z450,Z450⟩,(R Z1158 u95 95),Z1778,(R u57 Z2499 57)⟩,⟨⟨(R u6 Z642 6),Z3854,(R u6 Z642 6),(R u6 Z642 6)⟩,(R Z1321 u122 122),(R u7 Z1962 7),Z2713⟩,⟨⟨(R u1 Z811 1),Z4082,(R u1 Z811 1),(R u1 Z811 1)⟩,(R (R Z1450 u61 61) u157 157),(R u108 (R u107 Z2201 107) 108),Z2841⟩,⟨⟨Z995,Z4159,Z995,Z995⟩,Z1547,Z2357,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),(R (R (R Z3259 u95 95) u123 123) u125 125),(R u1 Z16 1),(R u1 Z16 1)⟩,⟨Z1002,Z4164,Z1002,Z1002⟩,Z1555,Z2362⟩,⟨⟨Z463,Z3446,Z463,Z463⟩,Z1174,(R u107 Z1789 107),(R Z2511 u50 50)⟩,⟨⟨(R u6 Z651 6),Z4017,(R u6 Z651 6),(R u6 Z651 6)⟩,(R (R Z1346 u59 59) u155 155),(R u7 Z1974 7),(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R u65 Z830 65),Z4087,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1459,(R u108 (R u107 Z2250 107) 108),Z2847⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3303,(R u6 Z262 6),(R u6 Z262 6)⟩,Z1048,(R Z1635 u95 95),Z2386⟩,⟨⟨(R u107 Z510 107),Z3545,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1207,(R u108 Z1839 108),Z2626⟩,⟨⟨(R u7 Z694 7),Z4034,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1383,Z2013,Z2762⟩,⟨⟨(R (R Z895 u66 66) u114 114),Z4105,(R (R Z895 u66 66) u114 114),(R (R Z895 u66 66) u114 114)⟩,Z1488,(R u108 Z2266 108),Z2890⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3319,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1089 70),(R u65 Z1676 65),(R u107 Z2420 107)⟩,⟨⟨(R u108 Z568 108),Z3645,(R u108 Z568 108),(R u108 Z568 108)⟩,(R u121 Z1249 121),Z1895,Z2655⟩,⟨⟨Z745,Z4051,Z745,Z745⟩,Z1405,Z2049,(R Z2804 u114 114)⟩,⟨⟨Z928,Z4122,Z928,Z928⟩,Z1512,Z2311,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩⟩,⟨⟨⟨Z425,Z3384,Z425,Z425⟩,(R u7 Z1126 7),(R (R Z1744 u66 66) u114 114),(R (R (R Z2461 u44 44) u64 64) u176 176)⟩,⟨⟨Z622,Z3754,Z622,Z622⟩,(R (R Z1295 u58 58) u154 154),(R u70 Z1938 70),Z2693⟩,⟨⟨(R Z786 u72 72),(R (R Z4070 u50 50) u114 114),(R Z786 u72 72),(R Z786 u72 72)⟩,Z1423,Z2135,Z2824⟩,⟨⟨(R Z975 u148 148),(R (R Z4148 u50 50) u114 114),(R Z975 u148 148),(R Z975 u148 148)⟩,Z1535,Z2339,Z3199⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3291,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1019,Z1595,Z2369⟩,⟨⟨(R Z472 u66 66),Z3488,(R Z472 u66 66),(R Z472 u66 66)⟩,(R Z1184 u8 8),Z1806,(R u121 Z2531 121)⟩,⟨⟨(R u70 Z664 70),Z4021,(R u70 Z664 70),(R u70 Z664 70)⟩,(R (R Z1371 u95 95) u123 123),(R u71 Z1988 71),Z2738⟩,⟨⟨(R u65 Z837 65),Z4091,(R u65 Z837 65),(R u65 Z837 65)⟩,(R (R Z1476 u95 95) u125 125),(R u108 (R u107 Z2254 107) 108),Z2854⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3307,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1057,Z1639,Z2398⟩,⟨⟨(R Z521 u67 67),Z3598,(R Z521 u67 67),(R Z521 u67 67)⟩,Z1216,Z1860,Z2633⟩,⟨⟨(R u7 Z701 7),Z4039,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1387,Z2022,(R Z2778 u50 50)⟩,⟨⟨Z900,Z4109,Z900,Z900⟩,Z1493,(R u108 Z2275 108),Z2897⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3325,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u70 Z1097 70),(R Z1687 u105 105),(R u107 Z2425 107)⟩,⟨⟨Z590,Z3663,Z590,Z590⟩,(R u121 Z1257 121),(R Z1904 u69 69),Z2665⟩,⟨⟨Z752,(R (R Z4056 u50 50) u114 114),Z752,Z752⟩,Z1409,(R Z2060 u72 72),Z2808⟩,⟨⟨Z935,Z4136,Z935,Z935⟩,Z1517,(R Z2326 u125 125),(R u108 Z3095 108)⟩⟩,⟨⟨⟨Z433,Z3390,Z433,Z433⟩,(R Z1132 u151 151),Z1752,(R u108 Z2472 108)⟩,⟨⟨(R Z630 u69 69),Z3810,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1307,(R u70 Z1946 70),(R Z2697 u114 114)⟩,⟨⟨Z792,Z4074,Z792,Z792⟩,Z1428,(R (R Z2142 u58 58) u170 170),Z2834⟩,⟨⟨Z981,(R (R Z4152 u50 50) u114 114),Z981,Z981⟩,Z1539,Z2343,(R (R Z3206 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨Z161,Z3295,Z161,Z161⟩,Z1032,(R (R Z1612 u64 64) u160 160),Z2376⟩,⟨⟨Z477,Z3498,Z477,Z477⟩,Z1191,(R (R Z1825 u44 44) u164 164),Z2607⟩,⟨⟨(R u70 Z673 70),Z4026,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1375,(R u71 Z1997 71),(R Z2750 u125 125)⟩,⟨⟨Z856,Z4096,Z856,Z856⟩,(R (R Z1480 u95 95) u125 125),(R u108 (R u107 Z2258 107) 108),Z2858⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3311,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u6 Z1067 6),(R u1 Z1649 1),Z2411⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z3610,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 Z1226 57),Z1880,(R Z2642 u123 123)⟩,⟨⟨(R u71 Z714 71),Z4043,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1391,(R Z2033 u8 8),Z2787⟩,⟨⟨Z907,Z4114,Z907,Z907⟩,Z1499,Z2283,Z2907⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3353,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u70 Z1103 70),Z1704,Z2437⟩,⟨⟨(R Z602 u5 5),Z3696,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1263,(R u6 Z1915 6),Z2679⟩,⟨⟨(R Z761 u8 8),Z4061,(R Z761 u8 8),(R Z761 u8 8)⟩,Z1414,(R u57 Z2070 57),Z2813⟩,⟨⟨(R Z945 u67 67),(R (R Z4140 u50 50) u114 114),(R Z945 u67 67),(R Z945 u67 67)⟩,Z1522,Z2330,(R (R Z3100 u122 122) u123 123)⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3417,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1148 71),(R u107 Z1774 107),(R u108 Z2479 108)⟩,⟨⟨(R u6 Z635 6),Z3823,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1318 u122 122),(R u70 Z1951 70),Z2704⟩,⟨⟨(R u1 Z804 1),Z4078,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1439,(R u108 Z2158 108),Z2838⟩,⟨⟨Z989,Z4156,Z989,Z989⟩,Z1544,Z2351,Z3211⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3299,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,Z1039,Z1628,Z2381⟩,⟨⟨Z503,Z3517,Z503,Z503⟩,Z1198,Z1832,(R (R Z2619 u59 59) u179 179)⟩,⟨⟨(R u70 Z679 70),Z4030,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1379,(R u71 Z2003 71),Z2755⟩,⟨⟨Z873,Z4100,Z873,Z873⟩,Z1484,(R u108 Z2262 108),(R (R Z2881 u64 64) u184 184)⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3315,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u6 Z1074 6),(R u1 Z1656 1),(R u107 Z2415 107)⟩,⟨⟨(R u108 Z557 108),Z3635,(R u108 Z557 108),(R u108 Z557 108)⟩,(R u57 Z1234 57),Z1886,Z2647⟩,⟨⟨(R u71 Z727 71),Z4047,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1395,Z2040,(R Z2800 u114 114)⟩,⟨⟨(R Z919 u3 3),Z4118,(R Z919 u3 3),(R Z919 u3 3)⟩,Z1508,(R (R Z2300 u61 61) u173 173),Z2911⟩⟩,⟨⟨⟨(R u65 Z411 65),Z3376,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u7 Z1118 7),Z1721,(R (R (R Z2456 u44 44) u64 64) u176 176)⟩,⟨⟨Z613,Z3746,Z613,Z613⟩,(R (R Z1291 u58 58) u154 154),(R u6 Z1923 6),Z2683⟩,⟨⟨Z775,Z4065,Z775,Z775⟩,Z1418,(R u57 Z2083 57),Z2819⟩,⟨⟨Z951,Z4144,Z951,Z951⟩,Z1528,Z2334,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z451,Z3427,Z451,Z451⟩,Z1163,(R u107 Z1780 107),(R u57 Z2502 57)⟩,⟨⟨(R u6 Z644 6),Z3866,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1322,(R u7 Z1965 7),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R u65 Z821 65),(R (R Z4083 u50 50) u114 114),(R u65 Z821 65),(R u65 Z821 65)⟩,(R (R Z1451 u61 61) u157 157),(R u108 (R u107 Z2203 107) 108),Z2843⟩,⟨⟨Z998,Z4160,Z998,Z998⟩,Z1549,Z2358,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R (R (R Z3260 u95 95) u123 123) u125 125),(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z1003,Z4165,Z1003,Z1003⟩,Z1560,Z2363⟩,⟨⟨Z466,Z3469,Z466,Z466⟩,Z1176,(R Z1795 u67 67),(R u121 Z2525 121)⟩,⟨⟨(R u6 Z653 6),Z4018,(R u6 Z653 6),(R u6 Z653 6)⟩,(R (R Z1347 u59 59) u155 155),(R u7 Z1976 7),Z2729⟩,⟨⟨(R u65 Z832 65),Z4088,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1460,(R u108 (R u107 Z2251 107) 108),Z2849⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3304,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R Z1051 u69 69),(R Z1636 u95 95),Z2390⟩,⟨⟨(R u107 Z513 107),Z3546,(R u107 Z513 107),(R u107 Z513 107)⟩,(R Z1210 u72 72),(R u108 Z1842 108),Z2627⟩,⟨⟨(R u7 Z695 7),Z4035,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1384,Z2016,Z2767⟩,⟨⟨(R (R Z896 u66 66) u114 114),(R (R Z4106 u50 50) u114 114),(R (R Z896 u66 66) u114 114),(R (R Z896 u66 66) u114 114)⟩,Z1490,(R u108 Z2267 108),Z2891⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3320,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1091 70),(R u65 Z1679 65),(R u107 Z2421 107)⟩,⟨⟨(R u108 Z569 108),Z3649,(R u108 Z569 108),(R u108 Z569 108)⟩,(R u121 Z1251 121),(R Z1900 u69 69),Z2656⟩,⟨⟨Z746,Z4052,Z746,Z746⟩,Z1406,Z2051,(R Z2805 u114 114)⟩,⟨⟨Z929,Z4132,Z929,Z929⟩,Z1513,Z2317,(R u121 Z2943 121)⟩⟩,⟨⟨⟨Z427,Z3385,Z427,Z427⟩,(R u7 Z1127 7),(R (R Z1745 u66 66) u114 114),(R u108 Z2466 108)⟩,⟨⟨Z625,Z3756,Z625,Z625⟩,Z1297,(R u70 Z1940 70),(R Z2694 u114 114)⟩,⟨⟨(R Z787 u72 72),Z4071,(R Z787 u72 72),(R Z787 u72 72)⟩,Z1425,(R (R (R Z2138 u44 44) u58 58) u170 170),Z2829⟩,⟨⟨(R Z976 u148 148),(R (R Z4149 u50 50) u114 114),(R Z976 u148 148),(R Z976 u148 148)⟩,Z1536,Z2340,Z3200⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3292,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1022,Z1601,Z2371⟩,⟨⟨(R Z473 u66 66),Z3489,(R Z473 u66 66),(R Z473 u66 66)⟩,(R Z1186 u8 8),(R (R Z1820 u44 44) u164 164),(R u121 Z2532 121)⟩,⟨⟨(R u70 Z667 70),Z4023,(R u70 Z667 70),(R u70 Z667 70)⟩,(R Z1372 u123 123),(R u71 Z1991 71),Z2745⟩,⟨⟨Z840,Z4093,Z840,Z840⟩,(R (R Z1477 u95 95) u125 125),(R u108 (R u107 Z2255 107) 108),Z2855⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3308,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1060 6),Z1640,(R Z2404 u43 43)⟩,⟨⟨Z527,Z3599,Z527,Z527⟩,(R u57 Z1220 57),Z1869,Z2636⟩,⟨⟨(R u7 Z703 7),Z4040,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1388,Z2023,Z2781⟩,⟨⟨Z902,Z4110,Z902,Z902⟩,Z1494,Z2276,Z2898⟩⟩,⟨⟨⟨(R u1 Z386 1),Z3327,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u70 Z1099 70),Z1693,(R u107 Z2427 107)⟩,⟨⟨Z596,Z3670,Z596,Z596⟩,(R u121 Z1258 121),Z1905,Z2666⟩,⟨⟨Z755,Z4057,Z755,Z755⟩,Z1410,(R Z2061 u72 72),Z2810⟩,⟨⟨Z937,Z4137,Z937,Z937⟩,Z1518,(R (R Z2327 u105 105) u125 125),Z3096⟩⟩,⟨⟨⟨Z434,Z3412,Z434,Z434⟩,(R u71 Z1139 71),(R (R Z1768 u3 3) u43 43),(R u108 Z2473 108)⟩,⟨⟨(R Z631 u69 69),Z3811,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1309,(R u70 Z1947 70),(R Z2699 u114 114)⟩,⟨⟨(R u1 Z795 1),Z4075,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1429,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2835⟩,⟨⟨Z982,Z4153,Z982,Z982⟩,Z1540,Z2345,(R (R Z3207 u122 122) u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3296,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1034,(R (R Z1613 u64 64) u160 160),Z2377⟩,⟨⟨Z480,Z3500,Z480,Z480⟩,Z1193,Z1828,(R (R Z2615 u59 59) u179 179)⟩,⟨⟨(R u70 Z674 70),Z4027,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1376,(R u71 Z1999 71),(R Z2751 u125 125)⟩,⟨⟨(R (R Z868 u2 2) u50 50),Z4097,(R (R Z868 u2 2) u50 50),(R (R Z868 u2 2) u50 50)⟩,Z1481,(R u108 (R u107 Z2259 107) 108),Z2859⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3312,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u6 Z1069 6),(R u1 Z1650 1),Z2412⟩,⟨⟨(R (R Z551 u44 44) u140 140),Z3611,(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,(R u57 Z1229 57),Z1881,(R Z2644 u123 123)⟩,⟨⟨(R u71 Z717 71),Z4044,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1392,(R Z2034 u8 8),Z2788⟩,⟨⟨Z911,Z4115,Z911,Z911⟩,Z1500,Z2289,Z2908⟩⟩,⟨⟨⟨(R u65 Z402 65),Z3372,(R u65 Z402 65),(R u65 Z402 65)⟩,Z1105,(R (R Z1716 u2 2) u50 50),Z2439⟩,⟨⟨Z609,Z3699,Z609,Z609⟩,Z1269,(R u6 Z1918 6),Z2680⟩,⟨⟨(R Z763 u8 8),Z4062,(R Z763 u8 8),(R Z763 u8 8)⟩,Z1415,(R u57 Z2072 57),Z2814⟩,⟨⟨(R Z947 u67 67),Z4141,(R Z947 u67 67),(R Z947 u67 67)⟩,Z1523,Z2331,Z3158⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3422,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1152 71),Z1775,Z2485⟩,⟨⟨(R u6 Z638 6),Z3824,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1319 u122 122),Z1952,Z2706⟩,⟨⟨(R u1 Z806 1),Z4079,(R u1 Z806 1),(R u1 Z806 1)⟩,Z1445,Z2161,Z2839⟩,⟨⟨Z990,Z4157,Z990,Z990⟩,Z1545,Z2353,Z3231⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3300,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,Z1041,Z1632,Z2382⟩,⟨⟨(R u107 Z504 107),Z3519,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1200,(R u108 Z1833 108),(R (R Z2620 u59 59) u179 179)⟩,⟨⟨Z682,Z4031,Z682,Z682⟩,Z1380,(R u71 Z2004 71),Z2756⟩,⟨⟨Z876,Z4101,Z876,Z876⟩,Z1485,(R u108 Z2263 108),(R (R Z2884 u64 64) u184 184)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3316,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u6 Z1076 6),(R u1 Z1658 1),Z2416⟩,⟨⟨(R u108 Z562 108),Z3641,(R u108 Z562 108),(R u108 Z562 108)⟩,(R u57 Z1235 57),Z1889,Z2652⟩,⟨⟨(R u71 Z730 71),Z4048,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1402,Z2043,(R Z2801 u114 114)⟩,⟨⟨(R Z921 u3 3),Z4119,(R Z921 u3 3),(R Z921 u3 3)⟩,Z1509,(R (R Z2301 u61 61) u173 173),(R u57 Z2926 57)⟩⟩,⟨⟨⟨(R Z417 u105 105),Z3378,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u7 Z1120 7),Z1724,(R (R (R Z2458 u44 44) u64 64) u176 176)⟩,⟨⟨Z616,Z3749,Z616,Z616⟩,(R (R Z1292 u58 58) u154 154),(R u6 Z1924 6),Z2690⟩,⟨⟨Z777,Z4066,Z777,Z777⟩,Z1419,(R Z2086 u43 43),Z2820⟩,⟨⟨Z957,Z4145,Z957,Z957⟩,Z1531,Z2335,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩⟩,⟨⟨⟨Z453,Z3441,Z453,Z453⟩,Z1168,(R u107 Z1783 107),(R u57 Z2503 57)⟩,⟨⟨(R u6 Z647 6),Z3868,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1333,(R u7 Z1967 7),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨(R u65 Z824 65),Z4084,(R u65 Z824 65),(R u65 Z824 65)⟩,(R (R Z1452 u61 61) u157 157),(R u108 (R u107 Z2205 107) 108),Z2844⟩,⟨⟨Z999,Z4161,Z999,Z999⟩,Z1550,Z2359,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z3261 u95 95) u125 125),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨Z1004,Z4166,Z1004,Z1004⟩,Z1587,Z2365⟩,⟨⟨(R Z468 u66 66),Z3470,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1178,Z1799,(R u121 Z2528 121)⟩,⟨⟨(R Z656 u142 142),Z4019,(R Z656 u142 142),(R Z656 u142 142)⟩,Z1356,(R u7 Z1977 7),Z2733⟩,⟨⟨(R u65 Z834 65),Z4089,(R u65 Z834 65),(R u65 Z834 65)⟩,Z1462,(R u108 (R u107 Z2252 107) 108),Z2850⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3305,(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1053 u69 69),(R Z1637 u95 95),Z2392⟩,⟨⟨(R u107 Z516 107),Z3550,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1212 u72 72),Z1848,Z2630⟩,⟨⟨(R u7 Z697 7),Z4036,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1385,Z2017,Z2768⟩,⟨⟨(R (R Z897 u66 66) u114 114),Z4107,(R (R Z897 u66 66) u114 114),(R (R Z897 u66 66) u114 114)⟩,Z1491,(R u108 Z2268 108),Z2892⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3321,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u70 Z1093 70),(R u65 Z1682 65),Z2422⟩,⟨⟨Z574,Z3651,Z574,Z574⟩,(R u121 Z1252 121),(R Z1901 u69 69),Z2657⟩,⟨⟨Z749,Z4054,Z749,Z749⟩,Z1407,Z2054,Z2806⟩,⟨⟨Z931,(R (R Z4133 u50 50) u114 114),Z931,Z931⟩,Z1514,(R (R Z2323 u105 105) u125 125),(R (R (R (R u121 (R Z2945 u105 105) 121) u122 122) u123 123) u125 125)⟩⟩,⟨⟨⟨Z428,Z3386,Z428,Z428⟩,(R u7 Z1129 7),Z1746,Z2470⟩,⟨⟨(R Z627 u69 69),Z3757,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1298,(R u70 Z1941 70),(R Z2695 u114 114)⟩,⟨⟨(R Z790 u72 72),Z4072,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1426,(R (R (R Z2140 u44 44) u58 58) u170 170),Z2832⟩,⟨⟨(R Z977 u148 148),(R (R Z4150 u50 50) u114 114),(R Z977 u148 148),(R Z977 u148 148)⟩,Z1537,Z2341,Z3204⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3293,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1025 u5 5),(R (R Z1609 u64 64) u160 160),Z2372⟩,⟨⟨Z474,Z3491,Z474,Z474⟩,(R Z1187 u8 8),(R (R Z1823 u44 44) u164 164),(R Z2537 u114 114)⟩,⟨⟨(R u70 Z668 70),Z4024,(R u70 Z668 70),(R u70 Z668 70)⟩,(R (R Z1373 u95 95) u123 123),(R u71 Z1993 71),(R Z2747 u125 125)⟩,⟨⟨Z845,Z4094,Z845,Z845⟩,(R (R Z1478 u95 95) u125 125),(R u108 (R u107 Z2256 107) 108),Z2856⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3309,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1063 6),(R u1 Z1644 1),(R u107 Z2409 107)⟩,⟨⟨Z528,Z3602,Z528,Z528⟩,(R u57 Z1223 57),(R Z1874 u5 5),Z2639⟩,⟨⟨(R u7 Z704 7),(R (R Z4041 u50 50) u114 114),(R u7 Z704 7),(R u7 Z704 7)⟩,Z1389,Z2025,Z2782⟩,⟨⟨Z903,Z4111,Z903,Z903⟩,Z1496,Z2278,Z2903⟩⟩,⟨⟨⟨(R Z391 u137 137),Z3328,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u70 Z1100 70),Z1695,Z2432⟩,⟨⟨Z599,Z3689,Z599,Z599⟩,(R u121 Z1260 121),(R u6 Z1912 6),Z2667⟩,⟨⟨Z758,Z4058,Z758,Z758⟩,Z1412,(R Z2062 u72 72),Z2811⟩,⟨⟨Z939,Z4138,Z939,Z939⟩,Z1519,(R (R Z2328 u105 105) u125 125),(R u108 Z3097 108)⟩⟩,⟨⟨⟨Z437,Z3413,Z437,Z437⟩,(R u71 Z1142 71),(R Z1769 u3 3),(R u108 Z2474 108)⟩,⟨⟨(R Z632 u69 69),Z3816,(R Z632 u69 69),(R Z632 u69 69)⟩,Z1312,(R u70 Z1949 70),Z2700⟩,⟨⟨(R u1 Z798 1),Z4076,(R u1 Z798 1),(R u1 Z798 1)⟩,Z1430,(R u108 Z2154 108),Z2836⟩,⟨⟨Z984,Z4154,Z984,Z984⟩,Z1541,Z2346,(R Z3208 u125 125)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3297,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1035,Z1624,Z2378⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z3501,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1194,Z1829,(R (R Z2616 u59 59) u179 179)⟩,⟨⟨(R u70 Z676 70),Z4028,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1377,(R u71 Z2000 71),(R Z2752 u125 125)⟩,⟨⟨(R (R Z870 u2 2) u50 50),Z4098,(R (R Z870 u2 2) u50 50),(R (R Z870 u2 2) u50 50)⟩,Z1482,(R u108 Z2260 108),Z2862⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3313,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u6 Z1071 6),(R u1 Z1653 1),(R u107 Z2413 107)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z3613,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1231 57),Z1883,(R Z2645 u123 123)⟩,⟨⟨(R u71 Z721 71),Z4045,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1393,(R Z2035 u8 8),Z2793⟩,⟨⟨Z913,(R (R Z4116 u50 50) u114 114),Z913,Z913⟩,Z1502,(R (R Z2297 u61 61) u173 173),Z2909⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3373,(R u65 Z405 65),(R u65 Z405 65)⟩,Z1110,(R (R Z1718 u2 2) u50 50),Z2444⟩,⟨⟨Z610,Z3703,Z610,Z610⟩,Z1275,(R u6 Z1920 6),Z2681⟩,⟨⟨Z768,Z4063,Z768,Z768⟩,Z1416,(R u57 Z2074 57),Z2815⟩,⟨⟨(R Z948 u67 67),Z4142,(R Z948 u67 67),(R Z948 u67 67)⟩,Z1525,Z2332,Z3178⟩⟩,⟨⟨⟨Z448,Z3424,Z448,Z448⟩,(R u71 Z1155 71),(R u107 Z1777 107),Z2488⟩,⟨⟨(R u6 Z641 6),Z3825,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1320 u122 122),Z1958,Z2707⟩,⟨⟨(R u1 Z808 1),Z4081,(R u1 Z808 1),(R u1 Z808 1)⟩,(R Z1449 u157 157),(R (R Z2168 u105 105) u122 122),Z2840⟩,⟨⟨Z992,Z4158,Z992,Z992⟩,Z1546,Z2356,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3301,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1043,Z1633,Z2384⟩,⟨⟨Z506,Z3521,Z506,Z506⟩,Z1202,(R u108 Z1834 108),Z2623⟩,⟨⟨Z686,Z4032,Z686,Z686⟩,Z1381,Z2005,Z2757⟩,⟨⟨Z882,Z4102,Z882,Z882⟩,Z1486,(R u108 Z2264 108),(R (R Z2885 u64 64) u184 184)⟩⟩,⟨⟨⟨Z368,Z3317,Z368,Z368⟩,(R u6 Z1077 6),(R u65 Z1670 65),Z2418⟩,⟨⟨(R u108 Z563 108),Z3642,(R u108 Z563 108),(R u108 Z563 108)⟩,Z1237,Z1890,Z2653⟩,⟨⟨(R Z735 u95 95),Z4049,(R Z735 u95 95),(R Z735 u95 95)⟩,Z1403,Z2045,(R Z2802 u114 114)⟩,⟨⟨Z925,Z4120,Z925,Z925⟩,Z1510,Z2304,(R u57 Z2927 57)⟩⟩,⟨⟨⟨Z421,Z3380,Z421,Z421⟩,(R u7 Z1122 7),(R (R Z1742 u66 66) u114 114),(R (R Z2459 u64 64) u176 176)⟩,⟨⟨Z618,Z3752,Z618,Z618⟩,(R (R Z1293 u58 58) u154 154),(R u6 Z1925 6),Z2691⟩,⟨⟨Z781,Z4068,Z781,Z781⟩,Z1420,Z2117,Z2821⟩,⟨⟨(R Z972 u148 148),Z4146,(R Z972 u148 148),(R Z972 u148 148)⟩,Z1532,Z2336,(R (R (R Z3184 u58 58) u64 64) u190 190)⟩⟩,⟨⟨⟨Z457,Z3443,Z457,Z457⟩,Z1170,Z1784,(R u57 Z2505 57)⟩,⟨⟨(R u6 Z648 6),Z4015,(R u6 Z648 6),(R u6 Z648 6)⟩,(R (R Z1344 u59 59) u155 155),(R u7 Z1968 7),(R (R Z2724 u61 61) u181 181)⟩,⟨⟨(R u65 Z826 65),Z4085,(R u65 Z826 65),(R u65 Z826 65)⟩,(R (R Z1453 u61 61) u157 157),(R u107 Z2214 107),Z2845⟩,⟨⟨Z1000,Z4162,Z1000,Z1000⟩,Z1552,Z2360,Z3245⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  have checked4 : Good4 f bank4 := spliceBase (depth:=6) (n:=217) (p:=prog4) (a:=delta4) baseGood checked3 ready4
  exact refute (finish_target 6 217 checked4 prog5 ready5)
