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
private def s2451806 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3162443) (lf 286739) (lf 286739)) (lf 10994736881380318609451) (lf 43985364631620) (lf 56631426072614)) (node (node (lf 954848893111279762) (lf 102266795671606) (lf 954848893111279762) (lf 954848893111279762)) (lf 132503030849705) (lf 5302214727) (lf 1135039063399415980)) (node (node (lf 4093878299) (lf 131956428636256) (lf 4093878299) (lf 4093878299)) (lf 136901614297257) (lf 47834259308566) (lf 9445818464106941382832)) (node (lf 3557138469) (lf 140200551833759) (lf 121510733455565) (lf 3195139))) (node (node (node (lf 630813) (lf 3244397) (lf 630813) (lf 630813)) (lf 4094009387) (lf 7969930299079227113608) (lf 136905372803273)) (node (node (lf 100615582834835) (lf 117660227125306) (lf 100615582834835) (lf 100615582834835)) (lf 31339638579237) (lf 62127843418185) (lf 69826438291535)) (node (node (lf 14832345237) (lf 138555109113976) (lf 14832345237) (lf 14832345237)) (lf 279256166205636650) (lf 136903762043033) (lf 17249018041)) (node (lf 56628540137507) (lf 13356277955) (lf 69825498701903) (lf 3326221))) (node (node (node (lf 1812111379) (lf 119856968712216) (lf 1812111379) (lf 1812111379)) (lf 15906218149) (lf 120410416439491) (lf 131407546245323)) (node (node (lf 252215324504653832) (lf 2031736) (lf 252215324504653832) (lf 252215324504653832)) (lf 1499191) (lf 1080987069898670284) (lf 131407411994799)) (node (lf 12819095707) (lf 68723570860077) (lf 51133398278171) (lf 141304224653533)) (node (lf 1035923583082487970) (lf 117111747322053) (lf 53332488618016) (lf 3277083))) (node (node (node (lf 46731190509587) (lf 131952670539816) (lf 46731190509587) (lf 46731190509587)) (lf 12819243183) (lf 7315628109) (lf 8389533805)) (node (node (lf 50031738707987) (lf 131955623329876) (lf 50031738707987) (lf 50031738707987)) (lf 104465886920854) (lf 50583239802900) (lf 62129655382064)) (node (lf 2886000675) (lf 1564735) (lf 51133398294557) (lf 17114710206)) (node (lf 101716705222821) (lf 118210990497987) (lf 6913024067) (lf 3326257)))) (node (node (node (node (lf 1597587) (lf 3342667) (lf 1597587) (lf 1597587)) (lf 129204227498147) (lf 128106595147973) (lf 131407143297191)) (node (node (lf 30238247673875) (lf 117659958689846) (lf 30238247673875) (lf 30238247673875)) (lf 131953275027624) (lf 7449731143) (lf 62129856929895)) (node (node (lf 6241394717) (lf 128658296356966) (lf 6241394717) (lf 6241394717)) (lf 136901614280857) (lf 14497276054) (lf 679987)) (node (lf 99517413531813) (lf 1144019321196232862) (lf 139103053766813) (lf 3293443))) (node (node (node (lf 1679517) (lf 3285391) (lf 1679517) (lf 1679517)) (lf 7315267629) (lf 8560262142083443753096) (lf 1117024664621465800)) (node (node (lf 118209782161559) (lf 131953878499386) (lf 118209782161559) (lf 118209782161559)) (lf 29140480991253) (lf 12396716465226540220488) (lf 110621361574202983892762670)) (node (lf 4228128799) (lf 279255615845777434) (lf 119311307448473) (lf 141303956185305)) (node (lf 10847144912193109418018) (lf 1613893) (lf 52232909938719) (lf 3260687))) (node (node (node (lf 3422740499) (lf 136349643374616) (lf 3422740499) (lf 3422740499)) (lf 3288719403) (lf 981897982156300482) (lf 130857723322538)) (node (node (lf 119307817394325) (lf 117661166649416) (lf 119307817394325) (lf 119307817394325)) (lf 279253966913945622) (lf 5704933395) (lf 140203773452463)) (node (lf 53328528777241) (lf 11658617006051033448476) (lf 423388398255423514) (lf 2089087)) (node (lf 26940786663461) (lf 116561924391109) (lf 141302345441441) (lf 3227941))) (node (node (node (lf 46732801155093) (lf 102266661453876) (lf 46732801155093) (lf 46732801155093)) (lf 16040452267) (lf 15906480331) (lf 68727060930605)) (node (node (lf 102815008792731) (lf 123159664394326) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136309) (lf 14832804037) (lf 132507192074449)) (node (lf 11208532131) (lf 69823216705583) (lf 68725987057749) (lf 141304358969585)) (node (lf 128105521225897) (lf 127008023060679) (lf 7315677253) (lf 3211583)))) (node (node (node (node (lf 145138219417609) (lf 3195229) (lf 145138219417609) (lf 145138219417609)) (lf 129205167055019) (lf 128106595147913) (lf 1071984270166769830)) (node (node (lf 47832447000599) (lf 128655075131446) (lf 47832447000599) (lf 47832447000599)) (lf 3557187619) (lf 16040730831) (lf 62129856897103)) (node (node (lf 10805813403) (lf 139653412798566) (lf 10805813403) (lf 10805813403)) (lf 1116994424628641944) (lf 123709622509781) (lf 2039989)) (node (lf 98967590600869) (lf 5033730115) (lf 139103322218653) (lf 3211529))) (node (node (node (lf 647199) (lf 3219847) (lf 647199) (lf 647199)) (lf 11879686315) (lf 12175256455500821782594) (lf 1925227)) (node (node (lf 118209782210711) (lf 1638472) (lf 118209782210711) (lf 118209782210711)) (lf 270246767524986916) (lf 132505178595529) (lf 132507192090799)) (node (lf 6375596059) (lf 104466222637210) (lf 136903761928345) (lf 68726792364093)) (node (lf 100617059377319) (lf 5167947843) (lf 69825364418591) (lf 3227925))) (node (node (node (lf 10134659219) (lf 100066832859176) (lf 10134659219) (lf 10134659219)) (lf 3154468903) (lf 5167996997) (lf 1941613)) (node (node (lf 7969714099905612644488) (lf 131954818023496) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 105015777091751) (lf 6107586627) (lf 9372026984762365821102)) (node (lf 123705863954585) (lf 139100906021045) (lf 120960977551514) (lf 8523595838)) (node (lf 252227970163572744) (lf 47834058006599) (lf 1153045214430625952) (lf 3309863))) (node (node (node (lf 86321931657363) (lf 117659824472116) (lf 86321931657363) (lf 86321931657363)) (lf 8781505959783715651750) (lf 14832738501) (lf 139104396091627)) (node (node (lf 120409073885339) (lf 136353804124246) (lf 120409073885339) (lf 120409073885339)) (lf 31339638497305) (lf 990910679573102740) (lf 141303419347177)) (node (lf 1351717) (lf 11732412989545260630046) (lf 68725718556749) (lf 141303956250849)) (node (lf 8560118005452542083208) (lf 127008023109831) (lf 7248560196) (lf 3178821)))) (node (node (node (node (lf 11275534473) (lf 3318163) (lf 11275534473) (lf 11275534473)) (lf 1053944579064430763) (lf 128107668971721) (lf 132506789404841)) (node (node (lf 10256632915856673923090) (lf 139650191573046) (lf 10256632915856673923090) (lf 10256632915856673923090)) (lf 3691405331) (lf 1071971074416656582) (lf 69826438324327)) (node (node (lf 10805813397) (lf 139653681234026) (lf 10805813397) (lf 10805813397)) (lf 33539064487979) (lf 136904298930391) (lf 138555109834932)) (node (lf 30239724216359) (lf 5570617411) (lf 69825498701915) (lf 3195149))) (node (node (node (lf 1695919) (lf 1245208) (lf 1695919) (lf 1695919)) (lf 11879686309) (lf 129206509478091) (lf 495455339820105770)) (node (node (lf 1253401) (lf 1835104) (lf 1253401) (lf 1253401)) (lf 270246767524872212) (lf 132506252353741) (lf 140203907735759)) (node (lf 10805829787) (lf 1548349) (lf 9150593986187843141784) (lf 68726725247036)) (node (lf 127005338427555) (lf 5704851525) (lf 53332690051105) (lf 3277079))) (node (node (node (lf 1220629) (lf 116559507521576) (lf 1220629) (lf 1220629)) (lf 7449468967) (lf 6241787981) (lf 7315742797)) (node (node (lf 7969822190145161560200) (lf 119860995244116) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 104465954168998) (lf 51132995624981) (lf 62129856946257)) (node (lf 123156108116120) (lf 1135011022429913260) (lf 53332555817045) (lf 17181958382)) (node (lf 101716705222823) (lf 56630687948871) (lf 876643) (lf 3309867))) (node (node (node (lf 117110136283283) (lf 131953475846196) (lf 117110136283283) (lf 117110136283283)) (lf 1369121227842879528) (lf 1695823) (lf 139104127639725)) (node (node (lf 120409073868947) (lf 126458467762266) (lf 120409073868947) (lf 120409073868947)) (lf 101717107974313) (lf 47834326425623) (lf 9445818464107210014928)) (node (lf 3557072931) (lf 140200551866551) (lf 123709890978005) (lf 1157564758855909600)) (node (lf 58827831894059) (lf 1035945575865442498) (lf 1892455) (lf 3162439))))) (node (node (node (node (node (lf 548899) (lf 3195211) (lf 548899) (lf 548899)) (lf 102816082665643) (lf 40136872591368) (lf 60480052314150)) (node (node (lf 954862087519248530) (lf 1490998) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030833321) (lf 6375989323) (lf 1135037413930401964)) (node (node (lf 6241361947) (lf 136354475212896) (lf 6241361947) (lf 6241361947)) (lf 136901614297241) (lf 51682885550102) (lf 9445818463007429755056)) (node (lf 10773132750418941878306) (lf 860289795624386718) (lf 139103053766869) (lf 3219847))) (node (node (node (lf 630829) (lf 3309933) (lf 630829) (lf 630829)) (lf 7315234859) (lf 8560226109437932765320) (lf 136905372803241)) (node (node (lf 118207768879251) (lf 123157785346106) (lf 118207768879251) (lf 118207768879251)) (lf 31339638579221) (lf 62128917192781) (lf 69826438291503)) (node (node (lf 14832607389) (lf 139654889193596) (lf 14832607389) (lf 14832607389)) (lf 279256166205636634) (lf 123709622493385) (lf 16712016089)) (node (lf 56628540203047) (lf 13624713411) (lf 69825498701855) (lf 3162383))) (node (node (node (lf 3422724115) (lf 126454038577176) (lf 3422724115) (lf 3422724115)) (lf 15906349229) (lf 129206509461699) (lf 130307900137643)) (node (node (lf 252219172996694024) (lf 2064508) (lf 252219172996694024) (lf 252219172996694024)) (lf 34638307680295) (lf 5839167571) (lf 140203773485263)) (node (lf 12819095703) (lf 68723570860061) (lf 423388948615282762) (lf 141304224522429)) (node (lf 1035927981531660455) (lf 112163609419970) (lf 141302345474265) (lf 3277089))) (node (node (node (lf 46732801122323) (lf 136350717116456) (lf 46732801122323) (lf 46732801122323)) (lf 16040468655) (lf 14027432139) (lf 7584194637)) (node (node (lf 10404224882845128286226) (lf 138552693194836) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1515577) (lf 46734747664404) (lf 132507192107241)) (node (lf 6644097059) (lf 34638576148527) (lf 68725718605901) (lf 141304359002361)) (node (lf 128105521160357) (lf 127007083520195) (lf 6913024035) (lf 3277117)))) (node (node (node (node (lf 1597603) (lf 3178833) (lf 1597603) (lf 1597603)) (lf 129205167038635) (lf 119311039013063) (lf 130857454854342)) (node (node (lf 47830433718291) (lf 119858981978166) (lf 47830433718291) (lf 47830433718291)) (lf 131953275011240) (lf 7449862223) (lf 69826572574827)) (node (node (lf 4093878293) (lf 131956831289446) (lf 4093878293) (lf 4093878293)) (lf 136901614182553) (lf 118761685827734) (lf 6577340466)) (node (lf 94569275629730) (lf 1144019320927797406) (lf 123709890928845) (lf 3326211))) (node (node (node (lf 1679533) (lf 3309935) (lf 1679533) (lf 1679533)) (lf 4094009381) (lf 1663051) (lf 1117024664621465768)) (node (node (lf 100615985488019) (lf 136351925076026) (lf 100615985488019) (lf 100615985488019)) (lf 33538930286629) (lf 12396716473473078771788) (lf 132507192090855)) (node (lf 6375612447) (lf 105016045559963) (lf 136904298930377) (lf 141303956185273)) (node (lf 96218610196643) (lf 46734143692867) (lf 69825364451407) (lf 3293455))) (node (node (node (lf 5570224147) (lf 138548666662936) (lf 5570224147) (lf 5570224147)) (lf 3288719399) (lf 1053955576194228418) (lf 1071986469458493610)) (node (node (lf 119309428007061) (lf 123158724870216) (lf 119309428007061) (lf 119309428007061)) (lf 252231819058266134) (lf 6107619411) (lf 9372026984762366017742)) (node (lf 1297054836638056472) (lf 11658900734477227884572) (lf 121510733373595) (lf 69826438225983)) (node (lf 22542605918217) (lf 1630279) (lf 1153045214430691536) (lf 3309861))) (node (node (node (lf 46732801187861) (lf 1474612) (lf 46732801187861) (lf 46732801187861)) (lf 12819226791) (lf 14027432133) (lf 8389501005)) (node (node (lf 120407194837147) (lf 126458199326806) (lf 120407194837147) (lf 120407194837147)) (lf 31339772715033) (lf 121510330671253) (lf 132507192074417)) (node (lf 11476967587) (lf 69823216705567) (lf 53332555767837) (lf 141304358969569)) (node (lf 6789194545579406164104) (lf 118211393151171) (lf 7315677221) (lf 3277119)))) (node (node (node (node (lf 145140366901257) (lf 3277149) (lf 145140366901257) (lf 145140366901257)) (lf 129205167022243) (lf 128107132035269) (lf 130857387475110)) (node (node (lf 47830836371475) (lf 131953610063926) (lf 47830836371475) (lf 47830836371475)) (lf 3557187603) (lf 13893198023) (lf 62129856897071)) (node (node (lf 10537361557) (lf 131957099724906) (lf 10537361557) (lf 10537361557)) (lf 1116994424494424216) (lf 119311441764553) (lf 2072789)) (node (lf 1368103) (lf 5570601027) (lf 9298154428528259072156) (lf 3227913))) (node (node (node (lf 148439304618014) (lf 98966247473176) (lf 148439304618014) (lf 148439304618014)) (lf 11611234469) (lf 12175328513094859710530) (lf 59930565173291)) (node (node (lf 819742003801809042) (lf 1736788) (lf 819742003801809042) (lf 819742003801809042)) (lf 270246767524986900) (lf 132506252353743) (lf 140203907735783)) (node (lf 4228112407) (lf 855787295844155546) (lf 9150593986187843240136) (lf 8389492828)) (node (lf 127005338443943) (lf 5704818755) (lf 105784551419033653416149022) (lf 3277077))) (node (node (node (lf 10403094675) (lf 102265856147496) (lf 10403094675) (lf 10403094675)) (lf 4228243499) (lf 6241755211) (lf 7584194667)) (node (node (lf 7969822190145161576596) (lf 138551887888456) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 105015777091735) (lf 6107586579) (lf 9372026984762097385646)) (node (lf 123705863938201) (lf 139100906021037) (lf 120960977551514) (lf 69826371108926)) (node (lf 97318121824421) (lf 56630151028807) (lf 1153045214162190496) (lf 3326247))) (node (node (node (lf 99516071190675) (lf 123157382692916) (lf 99516071190675) (lf 99516071190675)) (lf 1450033) (lf 15906480325) (lf 132507057873101)) (node (node (lf 102815008776339) (lf 138552827412566) (lf 102815008776339) (lf 102815008776339)) (lf 66524279119913) (lf 1761367) (lf 132507057856721)) (node (lf 29139809902627) (lf 11732696719070564040734) (lf 68725718556701) (lf 1157564759124410608)) (node (lf 8560118009301034123400) (lf 963883583378350274) (lf 7248560164) (lf 3195205)))) (node (node (node (node (lf 13423018121) (lf 3342687) (lf 13423018121) (lf 13423018121)) (lf 1053944579064422562) (lf 119311039013001) (lf 136904835915977)) (node (node (lf 10256777031044749778962) (lf 1523770) (lf 10256777031044749778962) (lf 10256777031044749778962)) (lf 3959840803) (lf 1712209) (lf 61030076833839)) (node (node (lf 12684894365) (lf 136355548954736) (lf 12684894365) (lf 12684894365)) (lf 33539064487963) (lf 123709622509721) (lf 2039929)) (node (lf 56628003282983) (lf 6644359235) (lf 53332690001999) (lf 3244301))) (node (node (node (lf 13825851550) (lf 109961363914776) (lf 13825851550) (lf 13825851550)) (lf 12685025453) (lf 120410282221763) (lf 495455339819909162)) (node (node (lf 18143619768341) (lf 1884262) (lf 18143619768341) (lf 18143619768341)) (lf 12685090997) (lf 132506252353737) (lf 140203907735727)) (node (lf 10805829783) (lf 33539064504365) (lf 9150593986187708924056) (lf 17249050861)) (node (lf 127005875298467) (lf 5704884293) (lf 53332622934096) (lf 3326231))) (node (node (node (lf 29138736029715) (lf 117659019165736) (lf 29138736029715) (lf 29138736029715)) (lf 7449600047) (lf 7315529805) (lf 7315742765)) (node (node (lf 1269787) (lf 123159530176596) (lf 1269787) (lf 1269787)) (lf 104465954168982) (lf 46734814781461) (lf 62129789829200)) (node (lf 1335331) (lf 1135011022429913244) (lf 68725987057755) (lf 140754603065534)) (node (lf 97318121824393) (lf 12027664488512367419458) (lf 811075) (lf 3178801))) (node (node (node (lf 99516339658901) (lf 136351522422836) (lf 99516339658901) (lf 99516339658901)) (lf 1369155862660497452) (lf 5436465223) (lf 139104396091597)) (node (node (lf 837756402579759250) (lf 138553095848026) (lf 837756402579759250) (lf 837756402579759250)) (lf 101717107974297) (lf 52232641372183) (lf 9445818464107210014896)) (node (lf 29140078370853) (lf 140200551866543) (lf 123709890977997) (lf 1157563659344281824)) (node (lf 58827831861283) (lf 1646665) (lf 56631493189671) (lf 3211591))))) (node (node (node (node (node (lf 141841429446674) (lf 3244363) (lf 141841429446674) (lf 141841429446674)) (lf 129204361732267) (lf 43985364631560) (lf 131407277777095)) (node (node (lf 954862087519273109) (lf 109963377180726) (lf 954862087519273109) (lf 954862087519273109)) (lf 97318457409704) (lf 7449731147) (lf 1135039063399170220)) (node (node (lf 2214830101) (lf 138553498501216) (lf 2214830101) (lf 2214830101)) (lf 101716973658265) (lf 423386199232135190) (lf 811091)) (node (lf 95119098552483) (lf 1144019321196298414) (lf 121510733455517) (lf 3227907))) (node (node (node (lf 147339658756124) (lf 3342701) (lf 147339658756124) (lf 147339658756124)) (lf 3288703013) (lf 8560262138234951729288) (lf 132506789159081)) (node (node (lf 100615985504407) (lf 126456320278586) (lf 100615985504407) (lf 100615985504407)) (lf 33538661834789) (lf 62128917192777) (lf 110620845065368920025317422)) (node (lf 1302559) (lf 279256166205571098) (lf 136904298930389) (lf 16712016057)) (node (lf 10846928735012546469922) (lf 13624729795) (lf 52232909938767) (lf 3211535))) (node (node (node (lf 5570207763) (lf 128653061865496) (lf 5570207763) (lf 5570207763)) (lf 8707709976289488486564) (lf 129207314800843) (lf 131407411765419)) (node (node (lf 252219172996677640) (lf 2080894) (lf 252219172996677640) (lf 252219172996677640)) (lf 34638307680279) (lf 6107603027) (lf 140203773485231)) (node (lf 855771900802187414) (lf 68723570810925) (lf 423388948615282714) (lf 16980353213)) (node (lf 1035927981531652258) (lf 116561655931074) (lf 123709890961569) (lf 3178789))) (node (node (node (lf 29139004497941) (lf 138549740404776) (lf 29139004497941) (lf 29139004497941)) (lf 11745452199) (lf 13758980293) (lf 7584194605)) (node (node (lf 10404368998033204142098) (lf 139652204838996) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 31339772813353) (lf 50583239688212) (lf 141303419363565)) (node (lf 6644129827) (lf 34638576148511) (lf 68725718605853) (lf 141304359002353)) (node (lf 128104447385737) (lf 118211393167559) (lf 7181459523) (lf 3309885)))) (node (node (node (node (lf 13020446866) (lf 3211601) (lf 13020446866) (lf 13020446866)) (lf 102816082649251) (lf 128107132035271) (lf 130857454854310)) (node (node (lf 30238650343447) (lf 123157516910646) (lf 30238650343447) (lf 30238650343447)) (lf 3691421747) (lf 14027448523) (lf 62129856929871)) (node (node (lf 6241361941) (lf 136354877866086) (lf 6241361941) (lf 6241361941)) (lf 1116994424628740264) (lf 118761685827734) (lf 2072825)) (node (lf 98967322140834) (lf 1597507) (lf 123709890928797) (lf 3350935))) (node (node (node (lf 13691617436) (lf 3252619) (lf 13691617436) (lf 13691617436)) (lf 7315234853) (lf 58829979623499) (lf 1117020816129196200)) (node (node (lf 118208171532435) (lf 138550948364346) (lf 118208171532435) (lf 118208171532435)) (lf 33538930286613) (lf 114912858317001) (lf 140203907735787)) (node (lf 2080595991) (lf 105015911211163) (lf 123709622395033) (lf 1153058409375531192)) (node (lf 100616656707747) (lf 4899512387) (lf 69825364451359) (lf 3326223))) (node (node (node (lf 5570256915) (lf 139648178307096) (lf 5570256915) (lf 5570256915)) (lf 4228259887) (lf 1053962173398221003) (lf 129758144315562)) (node (node (lf 101715631349897) (lf 126457259802696) (lf 101715631349897) (lf 101715631349897)) (lf 279253966913847318) (lf 5839151171) (lf 9372026984762366017710)) (node (lf 1297089471455674396) (lf 103916399665325) (lf 14765744330) (lf 8523726942)) (node (lf 252227970163589156) (lf 47833655337027) (lf 1013430876934635680) (lf 3211559))) (node (node (node (lf 10182836931263069331474) (lf 109963242962996) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 16040452263) (lf 14832771277) (lf 8389500973)) (node (node (lf 102814874558611) (lf 128657222615126) (lf 102814874558611) (lf 102814874558611)) (lf 66524279136297) (lf 14832803989) (lf 141303419363537)) (node (lf 11476983971) (lf 69823216672815) (lf 68725987057741) (lf 141304358904033)) (node (lf 8560118009301034123428) (lf 127007486173379) (lf 6644342821) (lf 3309887)))) (node (node (node (node (lf 145140367032329) (lf 3342685) (lf 145140367032329) (lf 145140367032329)) (lf 837765199746654370) (lf 128107668906181) (lf 136905372803303)) (node (node (lf 47832446984211) (lf 136351656640566) (lf 47832446984211) (lf 47832446984211)) (lf 3959873587) (lf 16040714443) (lf 69826572574799)) (node (node (lf 12684861595) (lf 136355146301546) (lf 12684861595) (lf 12684861595)) (lf 1531963) (lf 119311441764505) (lf 2072757)) (node (lf 30239321546787) (lf 6644342851) (lf 9298167940976408625308) (lf 3326217))) (node (node (node (lf 1433759) (lf 100065759117336) (lf 1433759) (lf 1433759)) (lf 12684992683) (lf 12175328519692063703115) (lf 61030076801067)) (node (node (lf 963857191877664914) (lf 1753174) (lf 963857191877664914) (lf 963857191877664914)) (lf 252230719546621972) (lf 123709085556937) (lf 132507192058063)) (node (lf 6375596055) (lf 103366643761306) (lf 9150593986187843240088) (lf 8389492796)) (node (lf 127005875314855) (lf 46734412161093) (lf 1843297) (lf 3162391))) (node (node (node (lf 10403111059) (lf 1376296) (lf 10403111059) (lf 10403111059)) (lf 7449468971) (lf 7315497035) (lf 68727060930667)) (node (node (lf 7969822186296669536392) (lf 139651399532616) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107859607) (lf 1744981) (lf 9372022478413690945710)) (node (lf 88521290514584) (lf 139100906021021) (lf 14698496154) (lf 69826371108926)) (node (lf 101716168335525) (lf 56630687899719) (lf 9445746396616225063072) (lf 3162411))) (node (node (node (lf 117108257235091) (lf 126455917625396) (lf 117108257235091) (lf 117108257235091)) (lf 62125695688745) (lf 15906611405) (lf 132507057873069)) (node (node (lf 120407194820755) (lf 139652339056726) (lf 120407194820755) (lf 120407194820755)) (lf 66524279119897) (lf 52232641470535) (lf 141303419314385)) (node (lf 2751766563) (lf 105015911309487) (lf 105180088500219139439820828) (lf 1157564759124410592)) (node (lf 8560118009301034107016) (lf 1035941177416278210) (lf 6577225764) (lf 3227973)))) (node (node (node (node (lf 13423149193) (lf 3178861) (lf 13423149193) (lf 13423149193)) (lf 1417261) (lf 128107668906121) (lf 136904835915945)) (node (node (lf 10256777044239291965458) (lf 109963645616186) (lf 10256777044239291965458) (lf 10256777044239291965458)) (lf 3959840787) (lf 62128917192783) (lf 69826438324303)) (node (node (lf 14832378013) (lf 138554572243056) (lf 14832378013) (lf 14832378013)) (lf 34638576115755) (lf 136903762043081) (lf 17249018089)) (node (lf 56628540153895) (lf 6644392003) (lf 69825498701911) (lf 3260685))) (node (node (node (lf 1204243) (lf 116558433779736) (lf 1204243) (lf 1204243)) (lf 15906250925) (lf 129206375243971) (lf 486447590205374506)) (node (node (lf 18143619751945) (lf 1917034) (lf 18143619751945) (lf 18143619751945)) (lf 12685058213) (lf 1008921229322191048) (lf 140203773485287)) (node (lf 12819112095) (lf 33539064504349) (lf 1794139) (lf 17249050845)) (node (lf 127005875364007) (lf 11953868503918762827842) (lf 53332622934048) (lf 3162395))) (node (node (node (lf 46730922074131) (lf 123156577386536) (lf 46730922074131) (lf 46730922074131)) (lf 11879702699) (lf 6241755205) (lf 68726792478797)) (node (node (lf 32437539397651) (lf 126458065109076) (lf 32437539397651) (lf 32437539397651)) (lf 101167352037526) (lf 51132995510293) (lf 62129789829168)) (node (lf 2617548835) (lf 1135011022429847708) (lf 51133398294605) (lf 17181958334)) (node (lf 128104984289447) (lf 12027736546106405347394) (lf 811043) (lf 3211569))) (node (node (node (lf 117108525703317) (lf 138550545711156) (lf 117108525703317) (lf 117108525703317)) (lf 1369155862660481064) (lf 6376005711) (lf 139104396091565)) (node (node (lf 981871590655615122) (lf 126458870415456) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297269) (lf 51682885648454) (lf 8892402629997261095088)) (node (lf 3020234789) (lf 140200551866527) (lf 139103322218715) (lf 3162371)) (node (lf 10994520702001000833058) (lf 44535120453701) (lf 60480052543558) (lf 3227975))))) (node (node (node (node (node (lf 1335443) (lf 3293515) (lf 1335443) (lf 1335443)) (lf 102815948431523) (lf 43985364615176) (lf 128108608413863)) (node (node (lf 1237015) (lf 116560447045686) (lf 1237015) (lf 1237015)) (lf 131953275027628) (lf 6375989319) (lf 1957999)) (node (node (lf 4093911069) (lf 139653010145376) (lf 4093911069) (lf 4093911069)) (lf 136901614280873) (lf 14497276102) (lf 811059)) (node (lf 99517145063587) (lf 1144019321196298398) (lf 139103053766861) (lf 3260675))) (node (node (node (lf 1417373) (lf 3162479) (lf 1417373) (lf 1417373)) (lf 4094042157) (lf 8560262142083443769480) (lf 136904835670185)) (node (node (lf 118208171548823) (lf 128655343566906) (lf 118208171548823) (lf 118208171548823)) (lf 33538661834773) (lf 12396644407632502292552) (lf 110621361578709332567638062)) (node (lf 2214846487) (lf 270248416591036442) (lf 123709622493337) (lf 16711884985)) (node (lf 10847144907794660253730) (lf 111063963566275) (lf 69825364451415) (lf 3244303))) (node (node (node (lf 1812127763) (lf 131951596797976) (lf 1812127763) (lf 1812127763)) (lf 1433647) (lf 129207314768067) (lf 130857723322570)) (node (node (lf 88520954912905) (lf 116561655005256) (lf 88520954912905) (lf 88520954912905)) (lf 279253966913945638) (lf 5704933443) (lf 140203773452495)) (node (lf 1318945) (lf 68723570810909) (lf 423388948615217178) (lf 1153060608667254972)) (node (lf 1384489) (lf 116561924366530) (lf 141302345474209) (lf 3195173))) (node (node (node (lf 46731190542357) (lf 100067638165556) (lf 46731190542357) (lf 46731190542357)) (lf 12819226795) (lf 14832738507) (lf 68727060930637)) (node (node (lf 87421711769747) (lf 119861129461846) (lf 87421711769747) (lf 87421711769747)) (lf 31339772813337) (lf 14832836821) (lf 141303419363561)) (node (lf 3615787041520735256611) (lf 69823216705591) (lf 53332555767885) (lf 141304359002337)) (node (lf 101716705222793) (lf 127007486189767) (lf 7181459491) (lf 3162431)))) (node (node (node (node (lf 40134926082057) (lf 3342673) (lf 40134926082057) (lf 40134926082057)) (lf 129204361715875) (lf 128107668906183) (lf 127558852591782)) (node (node (lf 47830836387863) (lf 126456051843126) (lf 47830836387863) (lf 47830836387863)) (lf 3959857203) (lf 14027448519) (lf 69826572574823)) (node (node (lf 6241624093) (lf 138553901154406) (lf 6241624093) (lf 6241624093)) (lf 1116994424628740248) (lf 14430027926) (lf 2040021)) (node (lf 98967590576290) (lf 4765294659) (lf 139103322218701) (lf 3178761))) (node (node (node (lf 385055) (lf 3187075) (lf 385055) (lf 385055)) (lf 7315365933) (lf 58829979607107) (lf 1117024664621220008)) (node (node (lf 118209782145171) (lf 139650460008506) (lf 118209782145171) (lf 118209782145171)) (lf 33538661720085) (lf 123709085573321) (lf 132507192090831)) (node (lf 4228112411) (lf 104466222637226) (lf 136904298930329) (lf 2072701)) (node (lf 127004935774371) (lf 46734412128323) (lf 69825364418639) (lf 3195157))) (node (node (node (lf 3025491222364862709779) (lf 98967321215016) (lf 3025491222364862709779) (lf 3025491222364862709779)) (lf 7449485359) (lf 1679437) (lf 130857655943338)) (node (node (lf 6789122479188201341064) (lf 128656283091016) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 279253416822489110) (lf 5839151123) (lf 8855513644349823500462)) (node (lf 88521357631641) (lf 103916399665309) (lf 14765744282) (lf 8523726910)) (node (lf 252224121671548936) (lf 56629748359235) (lf 1153045214430691488) (lf 3227943))) (node (node (node (lf 10182981046451145187346) (lf 116560312827956) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 16040583343) (lf 15906513101) (lf 110016824881924623630434348)) (node (node (lf 120407060603027) (lf 131955757547606) (lf 120407060603027) (lf 120407060603027)) (lf 66524279136281) (lf 14295802005) (lf 141303419363505)) (node (lf 93469629776035) (lf 69823216672799) (lf 68725987057693) (lf 141304224686305)) (node (lf 8560081976655523119240) (lf 127008023044291) (lf 7315431461) (lf 3350935)))) (node (node (node (node (lf 110512261243017) (lf 3277151) (lf 110512261243017) (lf 110512261243017)) (lf 1053937981860438178) (lf 128106595131529) (lf 132506789404873)) (node (node (lf 47832447049751) (lf 138550679928886) (lf 47832447049751) (lf 47832447049751)) (lf 3691405347) (lf 16040714439) (lf 69826572574767)) (node (node (lf 14832345243) (lf 138554169589866) (lf 14832345243) (lf 14832345243)) (lf 34638710399019) (lf 123709622509769) (lf 1745077)) (node (lf 56627600613411) (lf 5033746499) (lf 53332690034775) (lf 3178765))) (node (node (node (lf 1695903) (lf 102264782405656) (lf 1695903) (lf 1695903)) (lf 15906218155) (lf 120410416455883) (lf 495455339820105802)) (node (node (lf 963870386419851410) (lf 1785946) (lf 963870386419851410) (lf 963870386419851410)) (lf 270245118056103956) (lf 132505178579145) (lf 132507192058031)) (node (lf 6375858207) (lf 104466155389082) (lf 9150562459341049888920) (lf 8389361724)) (node (lf 100617059360931) (lf 5167980613) (lf 53332690051153) (lf 3227927))) (node (node (node (lf 84672462880915) (lf 109962437656616) (lf 84672462880915) (lf 84672462880915)) (lf 4228243495) (lf 5436448837) (lf 8389501035)) (node (node (lf 7969822190145161576584) (lf 117661971955796) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 105015642742935) (lf 51132995625029) (lf 1974385)) (node (lf 123156108132508) (lf 851282596235411612) (lf 1810525) (lf 141304358887615)) (node (lf 128104447402149) (lf 56630687883331) (lf 843875) (lf 3195179))) (node (node (node (lf 99516339626131) (lf 128654940913716) (lf 99516339626131) (lf 99516339626131)) (lf 62125695672361) (lf 8707854109071898132676) (lf 139104127639757)) (node (node (lf 120409073901723) (lf 123159932829786) (lf 120409073901723) (lf 120409073901723)) (lf 66524279021593) (lf 52232641470487) (lf 141303419314353)) (node (lf 3020202019) (lf 105015911309471) (lf 105181121531399715726917660) (lf 1157564759124345056)) (node (lf 1400875) (lf 1035945575865450695) (lf 7248314404) (lf 3342661)))) (node (node (node (node (lf 368669) (lf 3195245) (lf 368669) (lf 368669)) (lf 3020251173) (lf 8560262142083443769540) (lf 128108608430249)) (node (node (lf 87421443301523) (lf 116560715481146) (lf 87421443301523) (lf 87421443301523)) (lf 1482805) (lf 53331750395977) (lf 69826438324271)) (node (node (lf 12684861589) (lf 139654083887216) (lf 12684861589) (lf 12684861589)) (lf 2287666513556575436826) (lf 119311441666201) (lf 17249018073)) (node (lf 56628003266595) (lf 3615931174303144902723) (lf 53332690001951) (lf 3293453))) (node (node (node (lf 1543675923) (lf 117657945423896) (lf 1543675923) (lf 1543675923)) (lf 12684992677) (lf 129207314784459) (lf 495454789460115498)) (node (node (lf 252219172996694036) (lf 1966192) (lf 252219172996694036) (lf 252219172996694036)) (lf 846777897163456660) (lf 1080978823360118984) (lf 131407411994831)) (node (lf 10671579287) (lf 68723570860085) (lf 52233044189211) (lf 17249050813)) (node (lf 819750800968704162) (lf 117111478853827) (lf 53332622835744) (lf 3195163))) (node (node (node (lf 29139004465171) (lf 128654135607336) (lf 29139004465171) (lf 29139004465171)) (lf 11879702695) (lf 7315497029) (lf 68726792478765)) (node (node (lf 50031738724379) (lf 128657088397396) (lf 50031738724379) (lf 50031738724379)) (lf 855785096552431766) (lf 50583239802948) (lf 62129789599792)) (node (lf 2885984291) (lf 1135011022027194524) (lf 68725718605909) (lf 140754603065534)) (node (lf 128105521160359) (lf 113812943986883) (lf 7181492323) (lf 3309873))) (node (node (node (lf 810733705035423890) (lf 139650057355316) (lf 810733705035423890) (lf 810733705035423890)) (lf 97318524526761) (lf 7449747535) (lf 1135039063399416012)) (node (node (lf 1286173) (lf 128657893703776) (lf 1286173) (lf 1286173)) (lf 101717107875993) (lf 51682885648406) (lf 9445818464107209818288)) (node (lf 3557105701) (lf 140200551833775) (lf 123709890977949) (lf 3187075)) (node (lf 10994736874783114616866) (lf 44535120437257) (lf 60480052543526) (lf 3342663))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x21aa492c1130059 0x24a6441892785d2 0xca495c2ff01ad 0x20c43d2492d8f4a) (w 0x24be00280330f02 0xe9a498c1a10346 0xf7e1ef89338882 0x1d3a49ac3e90a0d)) (q (w 0x11142a6493786ce 0x19e433b802c9273 0x24ee417880a8cef 0x24ec3d1493d9002) (w 0x1df441787969277 0x2506002893f804a 0x19324a1c06300d6 0x1df40024945888e))) (q (q (w 0x251e34485fe8efb 0x944a4c7830f31 0x5ba4a6c7a51297 0x9ac0b7494f82e2) (w 0x90c234802c92a3 0x19da4a9c6490c9e 0x161c016495586aa 0x140c0893e92af)) (q (w 0x256604882c8927f 0x12624adc17f10b9 0x3e42a7495d8796 0x25861be876092bf) (w 0x258e04b80951261 0x1ae44b2c7650eb1 0xdf41bd803a92cf 0x25ae34488fc92d3)))) (q (q (q (w 0x1d624b6c5d90c7d 0x9bc01d496f8ed2 0x176432b863692e3 0x6bc30e860e92e7) (w 0x1764329863892eb 0x25e6109864e92ef 0x1b244bdc4970075 0x25c624b897092fb)) (q (w 0x1e0c3c085db0009 0x25fe2eb85f28f07 0xad24c0c3b90be9 0xac24c1c28d05ca) (w 0x13f24c2c28f067e 0x169626585a507b2 0x183a3fec82d0ff9 0x122c2fe498787d2))) (q (q (w 0x1f3a4c4c3d909fa 0x175c2fa47cf905a 0xf4e1e985fc9317 0x1d3a4c6c55b0e6d) (w 0xbe416e498f8d1e 0x264e35d803a9323 0x15524cac5790a9d 0x14442844997888e)) (q (w 0x266e2cc87509333 0x1d6a4cec3ef0a1d 0x11142aa499f8d66 0x268e34a874c9343) (w 0x269627e84890e99 0x1efa4d3c66112fd 0x3943d287bf9062 0x122c3a749a98066))))) (q (q (q (q (w 0x20bc3de49ab8ea2 0x26b61f4850c8f7b 0x14224d7c67d0059 0x11fc3a649b18a2e) (w 0x26d61e585fc9367 0x26424dbc26b0075 0xfa43054991836a 0x26ee36387589373)) (q (w 0xcc24dec59d0ea1 0x6d430649bf86f2 0x175c34785fe9383 0x27162eb86009387) (w 0x1a3c4e3c5d70bf9 0x26be33d89ae9393 0xad24e5c6a10e99 0x198439949cd851a))) (q (q (w 0x274638484e2939f 0x16fa4e9c0f90aa9 0xcfc19149d5894a 0xcc3c687ac93af) (w 0x26ca3d6c81b0f1b 0x198439a481b88fa 0x27661ea85fc9367 0x20a43f549db8bbe)) (q (w 0x1fae01983710f52 0x18324eec6ad12dd 0xd9c4de49df8326 0x278e1e5861293c3) (w 0x182a4f2c1930c25 0x1a1c3a749e78d6a 0x27ae0d682dc93d3 0x18324f6c1ab03e1)))) (q (q (q (w 0x1c144c049ef8c2e 0x27ce1f3860a93e3 0x1c024fac52d0ba5 0x255a4fbc495091a) (w 0x102c28749578b12 0x162407d440b8a12 0x15542a6850f00aa 0xbc400780c493f3)) (q (w 0x27f635b870093f7 0x1a0a4ffc471078d 0x280623a802d0b22 0x18324f3c3f113cd) (w 0x7ca501c6b70372 0x9c1ac4a05836a 0x11941e3435986b6 0x20bc400435b8746))) (q (q (w 0x10bc21689409003 0x1eac40c882a885b 0x17c2217c0330d4a 0x19543994a078772) (w 0x282e32b87329413 0x1df2506c3d509f9 0x1a4270477d8efe 0x92507c4c30eff)) (q (w 0x6d41704a118f2e 0x285603282b29427 0x18fc31c84550861 0x18fe14682c888ab) (w 0x140250bc0910595 0x25340194a198122 0x1e064188780929b 0x176450dc6530be1)))))) (q (q (q (q (q (w 0x287e14a870a943b 0x17c2510c6570e69 0x19662ec86590776 0x288e26384c91281) (w 0x1ce2512c5690e65 0x13343be4a278cae 0xede1db85f09453 0x1b6a515c6990bfd)) (q (w 0x16743a64a2d894a 0x17f2518c68b145f 0x112c2aa4a338d32 0x28de225854c946b) (w 0x183a51cc5d90be5 0x6ec3094a3b8376 0x28fe261870a947b 0x9421888010f2d))) (q (q (w 0x290626184e08f2f 0x1d62521c30105b9 0xd843a84a458d0e 0x29262c1854c948f) (w 0x16ea525c68b0e99 0x130c26f4a4d8b2e 0x29461dc84de949f 0x17ca529c09109fd)) (q (w 0x5fc15a4a558ca2 0x29661e5842094af 0x283252dc3390e6d 0x6842ff4a5d8986) (w 0x12942dd4a5f8bae 0x298e03482b494c3 0x25fa532c6510be1 0x177c2fe4a6782fe)))) (q (q (q (w 0x1a3c3a64a698d12 0x29b6369864694d7 0x140a537c33f0e6d 0x155c4e74a71810e) (w 0x29d604382c894e7 0x29de00480f91469 0x52a53cc6990e99 0xcc3d488290f86)) (q (w 0x29f61ea850094f7 0xb1a3d3c7a70065 0x28e253fc2c912c6 0xf544e34a818ca6) (w 0x2a160d7860c9507 0x1d6253aca750a11 0x1002543c7650d66 0x2a2e2528a898772))) (q (q (w 0x1922546c3b909c9 0x19845034a8f8d0e 0x1d62549c5d71523 0x2cc2874a958d7a) (w 0x1b6a54bc00907de 0x15451a4a998cc2 0x41c2de4a358012 0x2a7634389c69537)) (q (w 0x101254fc5131269 0x64c3004aa189f6 0x1d8e3b187589547 0xac2552c6650be5) (w 0x20a43dc4aa7851e 0x2aa601980990f52 0x1d62413c82f104d 0xe8c2254aab8ef6))))) (q (q (q (q (w 0x1e8e41787a2955b 0x2422557c28f0e15 0x143a558c5d70bb2 0xe043ae4ab38286) (w 0x25a43ae4ab58076 0xa3c1468880956f 0x2aee1bf803a9573 0x22c455ec4c514a1)) (q (w 0x2b061dc88b0957f 0x2b0e35d837b0eb5 0x12f2562c5d7140d 0xac1ab4ac788de) (w 0x16440164ac98052 0xddc4b8458f8b1e 0x123c24b86fc8b23 0x16c43a84acb87e6))) (q (q (w 0x2a6c39b4acd86de 0xf542814a9b8ade 0xe1c01a8384959f 0xe1e0dd82e0870b) (w 0xc8a568c9371105 0xb62569c29506ce 0x176c1de4ad5836a 0x1fe256bc5f30bee)) (q (w 0xac34047f9905e 0x4544a9467f8cfe 0x17fa340c337065e 0x132c46c4ad98bae) (w 0x2b7619c873495b7 0x7aa56fc1f712ed 0xcba570c2730326 0x16643a64ae38426)))) (q (q (q (w 0x12a449d803295cb 0x189c28e872c9277 0x2ba635e876095cf 0xcba575c55b0e65) (w 0x11fc3704aed82da 0x2bc60b5818e95df 0x2bce02981130105 0x2bd631385310e59)) (q (w 0x1fca57bc65311bd 0x84419747f39062 0x93412582c695f3 0x1e6441887dd04f2) (w 0x20b43fa4afb804a 0x941de879b0feb 0xe661cc83da95fb 0x9e401289490fb9))) (q (q (w 0x1e063c080049293 0x11be37d846f0e01 0x1cd246cc55b11b1 0x1c142f84aff8caa) (w 0x9440c879e9603 0x2c0e08682b28f3f 0xdbc582c5a30ea1 0x96c12c82c6960f)) (q (w 0xd142b680249613 0x2c2e39a8733068e 0x15bc586c3470e6d 0x1e8e3d18032961f) (w 0xcba588c10d0e6d 0x19d40164b138416 0x132c46b4b158ce6 0x197c32e8024962f))))))) (q (q (q (q (q (q (w 0x1e9441887991616 0x1e66587869d0066 0x3623d2c1d30c19 0x145c2834b0b802e) (w 0x2c6e17389589633 0x191a58ec017084d 0xb1a58fc4450d7e 0x12443814b218326)) (q (w 0x11143234b238df6 0x2c9e1f88612964b 0x1654594c02b06bd 0x8c41434b2b8246) (w 0x2ab62328aac965b 0x2bd2578c23315e1 0x1a244ed4af58616 0x1e163c2800493b7))) (q (q (w 0x123c3c7870009 0x1e2c00247898f12 0x1e2e3ce8024800b 0x923cdc79b0049) (w 0x1ea401940258f42 0xce3d580328f3b 0x1f523d0c82f0f69 0x20bc3f347a9905e)) (q (w 0x1ebe41887ae8f57 0x1f5a3dac8310f8d 0x20c440147c79062 0x1f5e41888108fab) (w 0x1e4a3f3c831103d 0x20b43d84793905a 0x1ede41687b68f63 0x1e123e4c82d0f91)))) (q (q (q (w 0x20a43c34785905a 0x1e2e414878a8f0f 0x201a3cec8290f39 0x20643c448039032) (w 0xce40c80328f13 0x1f4a3cac7ef0f29 0x1fbc3dd47d38fde 0x1f863f787e08f77)) (q (w 0x92002c7ef0009 0x97459640258fde 0x201e0be897e8fdf 0x204632382370c9d) (w 0x261240cc447074d 0x2044342481f82fe 0x8c432448298c8e 0x20be05782da905b))) (q (q (w 0x1d42418c96b11fd 0x195c489496b86ce 0x17642f849858cc2 0x2ac432b85f0965b) (w 0x2cc65968918965f 0x2462599c6890c6d 0x220a598cb310cae 0xd9c4414b3592d6)) (q (w 0x2cd659a889a966f 0x182a515c5df1455 0x2c543234b398c2e 0x84c58a86489677) (w 0x2cfe0dc8612967b 0x2d0617b800f03a1 0x2d0e251849d1299 0xb1a5a2c2130d01))))) (q (q (q (q (w 0xba44284b47852a 0xbcc4334b49909e 0x21aa5a4cb4905da 0x24b25a5c85505e6) (w 0x1a452b4b4d8f7e 0x2d462eb88ea969f 0x175c3854b538e16 0x20163c2880496ab)) (q (w 0x159c5abc3bb09bd 0xcec3be8a1116b3 0x176c2ee806b00c6 0xa3c38582b5154e) (w 0xf7400287fe96b7 0x1e2c3e140058902 0x1e9a5afc14b16bb 0xda45544b618f6e))) (q (q (w 0x175c2ee800496c7 0x2d365a680e2800b 0x1e6a5b2c0470a91 0x3844a04b678f62) (w 0x2da605d85bc81c3 0x25325b5c5d90e15 0x1b7a5b6c36b06d2 0x123c25e427584ea)) (q (w 0x22ec34788be96df 0x2dce24b83f296e3 0x13825bac3670591 0x2de60348b778ab2) (w 0x28425bdcb710e99 0x12944674b7d9002 0x6745154b7f9226 0xcec0bd82b09703)))) (q (q (q (w 0x2e1605482da9707 0x24ba5c3c49f0b75 0x1c2a5c4c19b032e 0x2e362f28b8b89a2) (w 0x14545c7c0a90a11 0x2e4e38988c29723 0x20925cac36b0ea1 0x1e125cbc66f004a)) (q (w 0x13144594b9989a6 0x29425cec70b1737 0x1df25cfc4c50ab2 0x17d25d0c4c70992) (w 0xad426dc70509b6 0x2e0e1478b829747 0x159c4a54ba585e6 0x1aac3054ba78ad6))) (q (q (w 0x2eae2ae8b569753 0x230a4d4c2551351 0x5fc2fb4bad8e1a 0x2ec60bf8aa6975f) (w 0x1b6a5d9c2f31181 0x22ca5dac6630946 0x3c2034bb78e26 0x2eee5db88c29773)) (q (w 0xa3c19e806b0565 0x2efe26184fe977b 0x21525e0c2090c91 0x1a45464bc382fe) (w 0x2f162ec88ec951b 0x22f45e3c68b117d 0x2f2e1dc85f69793 0x26a5e6c81b0b75)))))) (q (q (q (q (q (w 0x2f3e1648b0916c2 0xebe26383af09bd 0x2f46264806309c1 0xa3c0bf8ba316b5) (w 0x2f443c24b5b90aa 0x24b45088ba7075e 0x13925e9c7a30f4e 0x24b45088ba70776)) (q (w 0x36c1914bd58f46 0x9541944bd78672 0x1e143e087a701ca 0xe5438547878f0e) (w 0x93c12c81cc872b 0xee44f884de849f 0x1e4e3c9801293e3 0xea5ecc3b909c5))) (q (q (w 0x147c4d64bdb87e2 0x2f761e589c6935b 0x2f7e5ad870d1765 0x218a5f0c0a91359) (w 0x1c345ad8bdf1696 0x2d6e26188f490c7 0x2d8a431c8631775 0x5b410a4b6386d6)) (q (w 0x131c26487809777 0x218e43188c297bf 0x1c2c2ee85db0f0d 0x1e1e24584c30b62) (w 0x2f8e520845d09c5 0x2efa431c8631171 0x17743c14be58b3a 0x2f9e1f486128f07)))) (q (q (q (w 0xebe50883af0f01 0x1e024dcc6171371 0xeec1d98a1100c2 0x2e9c5ef84e109be) (w 0x21aa5f4c7a3125a 0xebc496486390c6 0x16845e643af8f46 0x2fae2b48a6e979b)) (q (w 0x13f25f6c17917bd 0x16bc4d24bef8912 0x218c5f588b8934b 0x2fce2908b8e97e3) (w 0xc8231ac63503fd 0x2fd6147833f04aa 0x1045fbc7c101c9 0xa3c5c182b30f16))) (q (q (w 0x133c02384fe97f3 0x7fc3cc874c97f7 0xc9c49687d90b42 0x2fe40b9894b0f3e) (w 0xa3c19f8aa71706 0x15b4587836906d6 0x22ca5fcc53d14de 0x18cc0ff4bfd8e1e)) (q (w 0x15b45af85be97ff 0x2d7e2d08bcd1036 0x23c62ce8b9111e1 0x2fe64318bb317f1) (w 0x2d7e4a58b5f1259 0x300601f84cf09fd 0x2fe65f88bfd17f1 0x140c27e804b0131))))) (q (q (q (q (w 0x2e1e2b68b8697fb 0x1ba5fccbf910a9 0x2fd43a74b6796ce 0x15b45c1894b125a) (w 0x1d442d085a314de 0x23c44244bf5961e 0xbc43a8870f112a 0x22cc5fa82e505e6)) (q (w 0x2fc44318bf910aa 0x15d43c5881285cb 0x231417288b89093 0x4b402380e485cb) (w 0x23c62ad88b6825b 0x2fc642a881f10c5 0x29bc46cc56911b1 0x1c3c5d98bf097eb))) (q (q (w 0x2fd6172886317ea 0x1c3c46d855f14dd 0x218c5fa88f71206 0x21545f882f305ca) (w 0x218e23184bc85cb 0x1cd2481c19d058d 0x2fd61a08bf18cda 0x2f341a0845b1299)) (q (w 0xdac39b87330b76 0x21aa5fcc75106d2 0xa545ba42e585ca 0x300e336880696eb) (w 0x30161b583691259 0x3213ac69704e9 0xcf450a4c07874a 0x7fc1944a15851e)))) (q (q (q (w 0x1b6c230894a9813 0x1c2a605c74b180a 0xcf45814c0d8f06 0x178c1da83dc981f) (w 0x130c280870b09be 0xc3fe88170b66 0xebc3d3879d1296 0xd9c1b58c0516c6)) (q (w 0x11644a543af86d2 0x26a25b1cc051816 0xc8c19080630262 0x303a4d4c28f0566) (w 0x6745a34c0b851e 0x3046077800c981f 0x1fe089805300fd 0x13f2609c1b705b1))) (q (q (w 0x1e04266870b0736 0x21c060408b8116 0xe6e0de86128183 0x29ea60ac4470019) (w 0x278a60bc5bd179a 0x1b0401d4c198326 0x184c60ec6bf1837 0x30c02d809c983f)) (q (w 0x16fa04ec00f13f6 0x4262528a610212 0x49c0a584a316b9 0x29020a5c5bd0b76) (w 0x230a5aec56b00d6 0x124c2254c218b06 0xe8420483c29847 0x309e0208328984b)))))))) (q (q (q (q (q (q (q (w 0x252a614c6531179 0x30ae1788a151706 0x1532616c51d1269 0x30c63238c2f8e82) (w 0x1c2a619cb4f1165 0x2d1c4414c3597be 0x30e626184fc986f 0x35406b811902ad)) (q (w 0x26ce19f89b29877 0x30f613b86690db9 0x2ffa61fc4cd09f9 0x30ac4964bff82ca) (w 0x310e01f809a9883 0x1b6a1e6c3cd187d 0x2b5a622c4a308be 0x1fce3f9894b02fa))) (q (q (w 0x311e1d184650785 0x31262f181970bfd 0x100a625c51f171d 0x15a44e74c4d8396) (w 0x19a63348734989f 0x2e1c5084c518682 0xd0c39b4b879536 0x13f262ac56f18a7)) (q (w 0xf5462bc5fd0e0a 0x24d628b893498b3 0x2ef45b18bd1075d 0xebe2d385af051e) (w 0x73c07281631811 0x2f8c14782af00c6 0x2ef44d4870b1296 0x2e94179828f0986)))) (q (q (q (w 0x1efe49687c70f7e 0xbc414787131865 0x16d41d78bb69353 0x2d8e30188ba875f) (w 0x2e941d78b8f1169 0x230441c82f30a5a 0x1e4c3df4be3966e 0x1c4c46088b30f4e)) (q (w 0x2f8c1fd868b0d2e 0x16bc2d888bf1352 0x26a45f1874f0b4e 0x2a461b4793917e) (w 0xfa4309850d0326 0x20e445d88b50a5a 0x1e4c3a786870d1e 0x1e4e45f89a917c6))) (q (q (w 0x5cc3858163039d 0x274202808b09f2 0x30ac0a684a10186 0xbcc147800f142a) (w 0x276317860a8117 0x128436d845f1771 0x30a0b1c74b16da 0x30ac0a684a11542)) (q (w 0x1a5c3ce892d0f86 0x16c42d781630e9e 0x73e50a800f1706 0x13e640d84870809) (w 0x30c250812b1881 0x14241e58087080a 0x1efe00785110a0e 0x4ac3ce87c30299))))) (q (q (q (q (w 0x22a0a6c06913f6 0x30143ce87b90f86 0x1d341b583690d2a 0x22e458875112d6) (w 0x22d43e1c51b171d 0x2741e58bfd1353 0x1a5445d879d0f72 0xdac1b486870d1e)) (q (w 0x1d444b5874d166a 0x22fc460808b1072 0x58a045c5b5062a 0x58e458800f09f2) (w 0x22d43df814d1165 0x1d3c34b88b1039e 0x2e0c50a81631356 0x53645f8bb30b6a))) (q (q (w 0x2cdc41c83af1351 0x138c031878682c7 0x130c5de894b076a 0x169c49687131166) (w 0x220a0e7c28f0b62 0x137a1d7cb9114ea 0x13144a583b50aba 0x1e7449688170b66)) (q (w 0xb245c7888289f3 0x22cc5de84f9026a 0x73c45a851b075e 0x1d3c45888390d2e) (w 0x16d45c181631356 0x22c45f814d051e 0x198c5d7408b9766 0x94407414d8776)))) (q (q (q (w 0x1c2a0e7c4a702c7 0x1a2c3a743af8bbe 0x2db40a688b289f3 0x1a545d8833d0e26) (w 0x22fc5d287510e9a 0x2ecc3c988c11766 0x28720a6c2e51186 0x1a5c3a7455d8772)) (q (w 0x2a223c9c3690f0f 0x230a3dfc81b090e 0x22e172814d0116 0x21520a6c80b094d) (w 0x1a3c484408b8116 0x2a0240bc74d1496 0x124c1f949fb82fe 0x2eb40454a75874a))) (q (q (w 0x16ce3d685b28117 0x1eb6261806917b1 0x22da550cc0d1259 0x2db25c1c8b50b4e) (w 0x1b6a5d8c5630aca 0x26cc45f44a18942 0x7fa045c08b17c7 0xaca604c15f043e)) (q (w 0x13142a24c2b80d2 0x30de2d5874c9867 0x272a620c6ab0c19 0x177c4a34c5b8b56) (w 0x16c14982b2928f 0x6d418081f098bb 0xb2412b82ca98bf 0x121c09b892c98c3)))))) (q (q (q (q (q (w 0x319609f80b298c7 0xaca633c6c70ec1 0x95c4e14c69867e 0x1b6c1fe85f098d7) (w 0x31b634785d70cc2 0x129a637c94b18c5 0xe3c22b83db0b3a 0x202c3ff85f1090e)) (q (w 0x198436d87a30f1a 0x1d3c63581370bae 0x1a3c3a6848718da 0x43c1158c6e98d7) (w 0x31ac2fe4c6d88ba 0x1c2a635c5d70d1e 0x2fc2638c5dd0522 0x5e449f4bf1868a))) (q (q (w 0x48c233802c927f 0xcba639c54f0aaa 0x1fcc4064c7586f2 0x5840fe47f3894e) (w 0x8d419b4c7784a2 0x12ec2ea4c798662 0x31f61d083f898f7 0x138a63fc4bb084d)) (q (w 0x13145bc4c8180d2 0xf5c1ec892e96f3 0x321631084289907 0x321e01480270d05) (w 0x1d72644c1811471 0xe0a645c155027a 0x130c5294c8d8282 0xeec1d9894094a7)))) (q (q (q (w 0x5e4648c06b191f 0x2502649cbd10302 0x1c142714c958ae2 0x176c2ee877c992f) (w 0x2e843e281829933 0x32760bf85f29937 0x137a51cc17f1471 0x26e22f4c70b0bd2)) (q (w 0x17a43994c9f8d56 0x3286265870a8bd3 0x1d3a651c2110c91 0x24ba652c36d1612) (w 0x16843a6492f8766 0x42c5204ca78d2a 0x11645274ca9821e 0x1d9c3ac4cab88ae))) (q (q (w 0x32be26284e0995b 0x2c12658c2f51855 0x191419b4b0586d6 0xd22659c0f70aaa) (w 0x13fa1a4c78b0fc6 0xe442184cb5812e 0x32e62b88732996f 0x1f8e1a5878b0fc5)) (q (w 0xd8465dc0db0661 0x32f62cc87510a8a 0x2361b7808d0591 0x1cca334c3450cd1) (w 0x19ac5d78cbf88ba 0xb2409a87509983 0x12142a44cc386de 0x331e2498612998b))))) (q (q (q (q (w 0x184a664c69d0f45 0x2f7c4964ccb837e 0x333e1af8330999b 0x33463a889ab0b65) (w 0xf462d783d109f9 0xcd2669c76d0eb1 0xdec19b4cd5842e 0x9bc1c54cd78422)) (q (w 0x336e132864899b3 0xcda66ec4870bf9 0x18643064cdf8422 0x338e356877a99c3) (w 0xcba672c063009d 0x157c2704ce786f6 0x157c39b4ce9898a 0xee464b8a0699d7))) (q (q (w 0xeae1d58940992f 0x1c2a676c47b0955 0x1c2a677c2990992 0x1a405f4cf18526) (w 0x33d613581c099e7 0x1d7267bc3790ec1 0xa1a67cc7610dce 0x4ac3a84cfb84c2)) (q (w 0x1b0c3b04cfd8252 0x2a428d850a99ff 0x317e30e8c5e9a03 0x340e22286af0c8d) (w 0x3416265859709fd 0x1d42683c7650eb9 0x1e3c0084d098b4e 0x34362d384fe9a17)))) (q (q (q (w 0x17d2687c49b0845 0x1d3a688c3ad0bb6 0x1c1c4c04d138d32 0x343268ac17f14ae) (w 0x9b466d4d0d8996 0x16bc4e54cdb8382 0xd1c03282b89a2f 0x346e05882e09a33)) (q (w 0x1cda68ec5ad0ea1 0x165c27e4d1f8aca 0x348e1ea8d218996 0x2d2692c6191381) (w 0x33b42014d27827e 0x328a007c00f1772 0x2c416d4bb98d82 0x34a60348d149947))) (q (q (w 0x34ae0bc82910569 0x5f40bac1751281 0x13fc09580be9a5b 0x93c2ff4d2f811e) (w 0x8a44a54d318336 0x34ce5c4892d039a 0x5d64bf880702e9 0x34d6280848709fd)) (q (w 0x34b40ba8d311a65 0xecc49f41758bae 0x16742dd493f8776 0x34ce35e86129a63) (w 0x34de174828d0561 0x3ea69cc21b0489 0x14a40684d3b822a 0x34fe234844a9a7b))))))) (q (q (q (q (q (q (w 0x29026a0c5a70e99 0x45c1994c939926 0xe3c61f4d438246 0x128c2b38d30987f) (w 0x2d561468b549a63 0x24dc163868713c9 0xf8c00649e586ce 0xdc43d58a109a8b)) (q (w 0xeda3d5c33f068a 0x6cc30643b78cd6 0x172a6a4c6191a8f 0x1c2a6a5c4bb0a46) (w 0x40c5a64d4d898a 0x2d362a48543025e 0x16ec097825b1275 0xee46198751179a))) (q (q (w 0x166457284df0776 0x2e662688b989867 0x353e23a81230059 0x1c2a6a8c0190845) (w 0xd0c5084d538bd6 0x355639987370cce 0x1d823c3c24d0f0d 0x1a026abc37b0d8a)) (q (w 0x2546320824112a2 0xd3e1a6834f0059 0xb6a6acc2130c99 0x18da67ac2dd19ea) (w 0xd441974d5b8ca6 0xcc3e881a49abb 0x109c63e84289abf 0x35c02880b69ac3)))) (q (q (q (w 0x2dc0684d6381b2 0x359e2af87329acb 0x12a26b4c6610be1 0x2c4415c416382c6) (w 0x158c3994b11868e 0x35b633587329ad7 0xcd26b7c6570be5 0x77c16d4d7181f2)) (q (w 0x1a44e84d7385c2 0x15324e8c2f51856 0x122c36d4c2b888e 0x122c5f7447d88fa) (w 0x1a5c1b6874e97df 0x35de25386e09aeb 0xed62b883b509bd 0x13fa6bcc5730e6d))) (q (q (w 0x35f63a88d7b8266 0x35fe2b285631295 0x28426c0c3a507e9 0x6440b74d838cca) (w 0x118422d85c09b0b 0x321463e84269b0f 0x33d605a8cf498fb 0x137a6c4c3a1078d)) (q (w 0xa3458d4b019602 0x362e2eb85f09637 0x1a8c3a7825715b1 0x27be35989ee9b1b) (w 0x17ca6c7c00b07e5 0xb2a6c8c5dd02ba 0x1f8413c4d93851a 0x36563308a668fc3))))) (q (q (q (q (w 0x19226cbc1ad05b1 0x26d42104d998426 0x366e0b5818a936b 0x1cd26cec4c314a1) (w 0x16844e54d9f867e 0x2a417d82dc9b43 0x36961bc82d89b47 0x369e2cc855b0b75)) (q (w 0x212a6d4c367168d 0x22526d5c83d0e26 0x349a44ac8970e1a 0x27cc01d4d2780aa) (w 0x36b6363803a93e7 0x10a26d7c37f0702 0x31926d8c425091e 0x124c6c04c6580aa))) (q (q (w 0x2eee1328bba9b03 0x3522111c22317fd 0x177c5194bff8d6e 0x161ce80049467) (w 0xb921cec5d91ab5 0xa7c0454d498e92 0x22e3a4808a9ab7 0x1b323d5c3470f55)) (q (w 0x3222365c6cb0072 0x18c459746cd8cb6 0x322614f8d48965f 0x2d3a6a4c7491ab5) (w 0x71c0454b4f85e2 0x279614a89e48117 0x23ba6adc8d90e65 0x195c33088ed0d5a)))) (q (q (q (w 0x142405888829b67 0x2c42844db5916a 0x36e6136803a9b6f 0x2aea6ddc01703e5) (w 0x1dac3ac4abb8702 0x36fe0a189709b7b 0x146428487590a0e 0x370e13081f29b83)) (q (w 0x371632886471309 0x37063b58dc10eb9 0x1094213846b078d 0x37261f285069b8f) (w 0x1d6a6e5c26f0d9d 0x1b0c3ac4dcd8d8a 0x37361bf8dcc9b9f 0x1a026e8c11f06bd))) (q (q (w 0x6c416c46818422 0x45c23885949ba7 0x37561ad85550a9a 0x375e24684630981) (w 0x153408b846d0b29 0xcba6eccdd70aaa 0x341bd8ddb841a 0x22c454988b29bbb)) (q (w 0x355c4bd4ddf9176 0x23424bdc9851b8a 0x377c48588e1158a 0xea6abcbad0e1e) (w 0x355c1f283e11bba 0x45c59580fb12f6 0x15542a6813f00aa 0x2eb4387870d0e22)))))) (q (q (q (q (q (w 0x2aec609497b8a12 0x304e01d800d0166 0x236446d855f11ed 0x23842eb8d6891b3) (w 0x198445f4d5791ba 0xea6eec7331ad3 0x1d84324814304ce 0x2eb446c8ddc9bbf)) (q (w 0x36fc3ac4de18e1e 0x15407d4de38eba 0xd7c2a7832f1bcb 0x112c014802b08ce) (w 0x379e01d86c504d2 0x226c173806918d1 0x2ae46da88391166 0x19844544c6990d6))) (q (q (w 0x37a633088789b6b 0x1b3c322833718d1 0xd405880a7027e 0x2eb438887571bce) (w 0x25ec1d2849309e6 0x141c2848de31bc2 0x1652634c70d0e1e 0x63c2338de7804e)) (q (w 0x319400381ed0a9e 0x1c343888c130032 0x378c390871d0e1e 0x141c1d284930a12) (w 0x9046ef844a9827 0x340b781910056 0x98460980a3002e 0x26dc55d803b04ce)))) (q (q (q (w 0x10a463487610286 0x25ec2498d81074a 0x1c746f08dd51bb2 0x1c4428385091bc6) (w 0xfe24bdc70f0e1a 0x3ea609c41f074a 0x31a62aa854d022e 0x214a6ecc1430705)) (q (w 0x313c4594ddf82fe 0x21aa6f0c8b9117e 0x119c2254deb8e22 0x21a414a88669bdb) (w 0x37c6364803a9bdf 0x10ba6f9c1b902dd 0x1d342a1825b090a 0x25440064df58ea2))) (q (q (w 0x10fc07880f9005a 0x4cc2824951888e 0x7f2282c5b10ea2 0xcba6fbca110f52) (w 0x10ac4b94df9847e 0x37f60a0803a9bf7 0x141a6ffc1bd0c19 0xf2c5194e018a32)) (q (w 0x2b407a80569c07 0x381e0d781f09c0b 0x7ca704c51d1b01 0x8c41424e0b8e4e) (w 0x383e63588789c1b 0x3846391871d0b95 0x294204fc09f0019 0xa541674e138e0a))))) (q (q (q (q (w 0x12344314e1586ce 0x6270cc6f91c2f 0x31f663e81e783ce 0x386e328849b0df1) (w 0x3270ec14300ad 0x3270fc03b1406 0x64c56c4e21815a 0x389635c87589c47)) (q (w 0x2012713c0170a69 0xa545b5480583f6 0x38ae0a0854e9c53 0x21da6ddc6251b75) (w 0x3c419a4e2d8d32 0x168c2d685749c5f 0x1e2c4a58813125a 0x17cc1db810f0456))) (q (q (w 0x288432b8a0b0d3e 0x4fc6f245758bb2 0x13143478c329027 0x1d82619cae50ab2) (w 0x2405a4de58d92 0xd401c83f31c63 0x38d605782e09c67 0x13a4c3c61f130d)) (q (w 0x252c3c0806101ba 0x38de30e860c80c3 0x15fc71cc0eb0a9d 0x85a71dc43f005a) (w 0x153a221c00b0886 0x99c10a4e3d8afe 0x39063568b3a9c7f 0x193432382690429)))) (q (q (q (w 0x162c2c6802c842b 0x16360bf85f48b17 0xdec19782690ec1 0x391608b88129c87) (w 0x391e2aa850f0a9a 0x36fc3064e49892a 0x2ca6dfc2dd0c1e 0x392e283850f0a3e)) (q (w 0x62726c6770c91 0x186c211841f0a62 0x393e2b48a0a8a63 0x39461218241057d) (w 0x173c2e9846d097d 0x395632b8ac49ca7 0x9a419b811501f9 0x141c24b803b1c86))) (q (q (w 0x144405780b10ec2 0x8fc0c74e579332 0x35be2ec8d6e9cb3 0xb272dc1870019) (w 0x26da72ec5850b02 0x1acc4f7860b07ce 0x397e1f3861093df 0x1e6a730c6170d6a)) (q (w 0xad42fa810b08be 0x3c40164e638562 0xcbc198820b1ccb 0x131c26489309ccf) (w 0x39ae11783489cd3 0x39b635786b10075 0x39be3a789ab085d 0xb2738c1bb0715))))))))) (q (q (q (q (q (q (q (q (w 0x173a739c35506a6 0x83c01d4e758dea 0x24b46bf8d549cef 0x1d444d585ad0f46) (w 0x35526bfc79318a2 0xdac6288bb10f46 0x30de34a8c369763 0x2ec63c98d7f1762)) (q (w 0x2dce3068b730c1d 0xa741a183411281 0xc9619483250536 0x220a526c5591499) (w 0x35fe41c82ef85de 0x2c4a73cc7670eb9 0x10fc0164b1386a6 0x153c2a680f11cf7))) (q (q (w 0x2dde2628b769cfb 0x39fe37b86f10489 0xea740c1b505b9 0x130c2804e838d72) (w 0x332634f8cc89d0b 0x1ac4743c2810df9 0x62e0c582be9d13 0x4440ab85c90eb1)) (q (w 0x37c22e4c0d5019e 0x123c1f94df18d8e 0x18340de89f29d17 0x7c411c82869d1b) (w 0xce415f428783e6 0x100c67684069d1f 0x3a0e35d8e8299db 0x2c9a748c77b0eb9)))) (q (q (q (w 0x3a4e0dd803b0d8e 0x85274ac2f915a9 0x1f243cd4e97888e 0x1be411e82849d33) (w 0x1adc01d4e9b8e02 0x2bc2874e9d8d6a 0x3a8613086fe9d3f 0x184a751c3ef0c25)) (q (w 0xddc01d4ea59d3a 0x3aa61f88ea786ea 0x37c268dc3811a35 0xfbc0064eab8162) (w 0x33863598ce09d5b 0xe04757c0a505bd 0x397e3638e5e9d63 0x3ace1c080ab05c1))) (q (q (w 0x3ad601d83eb0a1d 0xb7a758c2ff1d61 0xe0401d4eb78362 0x3aee0bc877c9d73) (w 0x2bfa75ec5131b91 0x1ef40714ebf867e 0x3b0e07b803a9d83 0x3b164dd8abb0eb9)) (q (w 0x3ad4763c2d70c25 0x1d5c7498bdb001a 0x143a749c37f0702 0x1d8475583871d5a) (w 0x182471a4e939d26 0x2f6a71ace9f0ec2 0x3a7c71a837f0702 0x38d47498ec49c6b))))) (q (q (q (q (w 0x3a4e1c087609c6b 0x108a75ac0a10625 0x37c0704ec586b6 0x3863c8801081bf) (w 0xfc4764c0a70075 0x143a765c5070a12 0xa7438540ad815a 0x27d625d89f49d9b)) (q (w 0x239a703c1871c0d 0x3b3e52784df098a 0x24b2768c6610be5 0x10021b1c36306ca) (w 0x157c47c440187aa 0x15405b48f9921e 0x9ac1c54ed3827e 0x50c09f83369dab))) (q (q (w 0x3b661a78e2e9daf 0x3b6e016843f1675 0xb276ec4591091 0x1c4c1e34edf86aa) (w 0x3b8438e87729dc3 0x21da771c4370016 0x912772c879143a 0x35418681e903c6)) (q (w 0x173405b802d02aa 0x13bc20b832d01e2 0x153c29185070e2e 0x124c246835b0786) (w 0x1c3bd854d086e 0x13be1bc80370016 0x22cc773c5691171 0x12543ac4ee98e66)))) (q (q (q (w 0x13be277854d1dd7 0x13be277832b0a9d 0xb1a776c28d1205 0x10dc7704eef851a) (w 0xd6c2a64ee18a9a 0x13bc779c70f1de3 0x23b2277c00b1dc2 0x245a770c8ef143a)) (q (w 0x3bde48e8ef5943a 0x2cc277cca81122d 0x256c2fb4efb8ea2 0x21ac5988ee10b3a) (w 0x256e1b08efb130a 0x3bee43e89fb10c9 0x1c5c4ad891d122e 0x7740b7495b8c3e))) (q (q (w 0x256c3158185048a 0x141c22287130752 0xf0c078802d082a 0x1534249800b086e) (w 0x3bc42a7832d0656 0x3b8c2e5495b89de 0x12341e1841512b6 0x13bc005854d086e)) (q (w 0x3564365849892b7 0xf1423584090c36 0x13bc00583c706b6 0xf5446844ef92b6) (w 0xf544764ee39216 0x16744754efd919e 0x16744824eff91fa 0x13ba780c92311e6)))))) (q (q (q (q (q (w 0x17d2277c95b0e1e 0xea40b7895b82e2 0x1db42e54f03865a 0x2ac40e18f029e0b) (w 0x10dc1e186170c4a 0x2c1bc854d1272 0x248a0e1c54f0072 0x2cbc45e4f039662)) (q (w 0x245c689890e9e0f 0xea478183611e0e 0x11141e186170e26 0x70c005854d086e) (w 0x217a0e1c4ef1de2 0x17d4597887702fe 0x3ec2a844ef9562 0x1c1e3835b0052))) (q (q (w 0x3c0e0e180370016 0x3c2645084c3113d 0x3c2e47084c311dd 0x20a786c5df0bfd) (w 0x3c3e06a80d70232 0x2eba788c00b0785 0x244c48e88610cae 0x367c5d7885290c3)) (q (w 0x187c4308ef5130a 0xa3c4eb48618c2e 0x13bc2c6886493af 0x17c22c6cab10c4a) (w 0x1dea77acef7130a 0x21ac3ac88610b1a 0x10542e687170e1e 0x3ec08887131e22)))) (q (q (q (w 0x153c21b8495091a 0x1c1d489390a9a 0x163678181c3006e 0xe22430c11301f5) (w 0x1634781c0370072 0xa5444141c38386 0x256e558895a8b1b 0x3c4613782670c91)) (q (w 0x261448b86531239 0x3c561be803a9e27 0x153278bc20d02dd 0x3c440e18f19955a) (w 0x70e0e18e2b0076 0x3c6e20483a10789 0xd76014802b06b9 0x3c76209846b0791))) (q (q (w 0x1cd278fc4ef1185 0x286c48e4f21930a 0x184c3154a1b922e 0x14c4304f2385fe) (w 0x247c2ec8a9090c3 0x239448c88d51246 0x3c9e49488c09e4b 0x332a794c0f90019)) (q (w 0x6341224f2b8c3a 0x3cbe1ac82449e5b 0x1bde37b8625031a 0x5542e482d11e45) (w 0x5044308aab0b9a 0x1c3c3ac86f70706 0x154077802d0e2e 0x3410d8415082e))))) (q (q (q (q (w 0x123401c84930786 0x2ab423284950746 0x153c0a081c30a9a 0x1a6448742d19de2) (w 0x195c51c45c9922e 0x22b442988690def 0x2d2791c2e5114e 0xe478c4f3180aa)) (q (w 0x3cce34c88ba9e33 0xe2279ac0af0019 0xb461688e2b1e32 0x2bc78cc3eb0019) (w 0x3cde28485070076 0x21ea716ce2d10e9 0x2454490891b1d7e 0x2874454487b9156))) (q (q (w 0x144479b48ab914e 0x3cde6ef88689d7f 0xb46778871305a1 0x18a279cc3a30019) (w 0x153279dc7750dfe 0x70c2a780f91e72 0xe41c141c385a2 0x22f468988ba85a3)) (q (w 0x34416980d89e73 0x22ec4ed88be85a7 0x22a24edc8b51162 0x21f279ec8a70caa) (w 0x22b449188650116 0x141c2908c648117 0x9bc3234f3f8a1e 0x3d0e78881c29e83)))) (q (q (q (w 0x3d0c7a2c9390075 0x320e1c1c31c56 0x327a1c95f1856 0x50407d4f4792be) (w 0x1ccc50d4f49822e 0x3d2e7a485549437 0x293c4794f4d8012 0x27fa7a8c8e31e9f)) (q (w 0x3d360e1835b1e9a 0xdc0a08aad0aa9 0x286e7898a1a9ea7 0x3d347aac4e90385) (w 0x3d5e3098ab09e9b 0x3d6628688130aa9 0x3bda750c26f1d41 0xea7adcf130e66))) (q (q (w 0x15c0064f5d8d86 0x3d8619f886a9ebf 0x3d8e0a181411ebd 0x1d627b2c16f0019) (w 0x24441b4f6784de 0x344c46e48379142 0x21e450488769ed3 0x3da44724f6b94de)) (q (w 0x3cf43994f6991be 0x15fc0164f3d9ed6 0x242238f4a9ed7 0x3db617689029e97) (w 0x1b4a7b7c1430075 0x3dc6324864d088a 0x70a7b9cf110416 0x3dd60e184e913fe))))))) (q (q (q (q (q (q (w 0x225c7bbcb1b1095 0x1d627bcc8f310fa 0x22427bdc50712e2 0x3bb6484885f1dda) (w 0xdf401d86b90931 0x126401d4f7d86f6 0x39fc1228ea10dd6 0xcac016894512b6)) (q (w 0x15542bf80f7065a 0xe8478e83a91baa 0x185c7a68f750746 0x12660e184710792) (w 0x99c130895b0489 0xb4c1898cf492b7 0xddc0ab87150106 0x141c1c5800b0012))) (q (q (w 0x3d4c1a98f7d12b6 0x3dd41d083a30752 0x185c20b84151e3a 0x15f423883c90c4a) (w 0x3d340e189570b12 0x82c32640838932 0x12644ab808305a7 0x3dd41d18f4d0386)) (q (w 0x293c77040839eaa 0x238450e88de882f 0xea42838417882e 0x20c7ba83a10aae) (w 0x70c23883c9082a 0x193419685548933 0x160c7ad495b8746 0x155c1d480830932)))) (q (q (q (w 0x3d347ba895b0386 0x12661ba8cd48107 0x335613382610489 0x33d623884e9078d) (w 0x15524e9c9d30019 0x2ac450d4ee181e2 0xf24310861b0e1a 0x70c23885570752)) (q (w 0x3d347ba895b0106 0x244a041c1c309d2 0x24220e1c90b0d32 0x70e0e1868f0d16) (w 0x27124adca0b1179 0x15e44ff4f1d87aa 0x3d4e2c189fe9e9b 0x21f27aac08319f1))) (q (q (w 0x256c4614f5b82fe 0xf0c238854c9eeb 0x155c7ba43c3988e 0x3d5438b8f229efb) (w 0x3c8e1e18dd50c4a 0x39fa7bfc0f50075 0x3ec003818d0436 0x1c5c0888359005a)) (q (w 0xdc01c8d4b0b9a 0x12341ad84150c4a 0x153c1e18aad08ca 0x3c8e7918f4d0a9a) (w 0x3e0620a84130b95 0x3e0e4568367112d 0x3d4c2a6871306b5 0x37ba791cf231ea7))))) (q (q (q (q (w 0x81401d4ab99572 0x3e165e0800c9bdf 0x311c31686ab0c8d 0x3e167c2802c9f0f) (w 0x3e2645a8a2f1171 0x28bc4574f8b918a 0x3e3617288a11146 0xb8416c8eb50019)) (q (w 0x3e3e077854e9d6b 0xec0068205005a 0x1924222843f1cee 0x3e127c8ce6d0c8e) (w 0x153c7c2c0eb01ea 0x3e562a6843f1f27 0x10542838f811f19 0x3e5434386e70812))) (q (q (w 0x3e442a6835b0e2e 0x3c8e7aa8f231f0e 0xf0a10ac0070429 0x3c8e67a8f230c4a) (w 0x327aace770c91 0xcfc193405180a2 0x3e36172889a9f0f 0x2ab2455c2e51155)) (q (w 0x27fc7784f91892a 0x3e5e6cf88729f2b 0x230c7cccc6b117d 0x15327cec8bb1f37) (w 0x3bda7cfc7611f22 0x3e027d0cf130e6a 0xea44558fa38ee6 0x3e7c77887170c5e)))) (q (q (q (w 0x3cc2455cf230106 0x6c416c82e105fe 0x3e965588ef49e63 0x3e9e4538d9f10ed) (w 0xea41e1861f1f49 0x3cc6798803a9f53 0x3c8c67a8fa91155 0x3cdc6da85f69157)) (q (w 0x2ba438b808b05ca 0x20c1d4862b1f2a 0xf0a045c8ab1e46 0x19844854f378c3e) (w 0x3c8c0418e909f53 0x242c4d988749f57 0x243c56c8fad914a 0x175c7d44faf95b2))) (q (q (w 0x327d4c5f50bee 0x8143244fb181ea 0x21e27dac6c51f67 0x263a7dbc8a914de) (w 0x247448789231f06 0x6ac0b781711f52 0x3cc401d800d1cee 0x3cba4c7c0eb01de)) (q (w 0x3cbe01d827f040a 0x3ee601a86d31f09 0xea479781711f51 0x34f2797cf231156) (w 0x27844914d3d82ae 0x22b44798905112e 0x27860418f311e5e 0xb2797c18502dd)))))) (q (q (q (q (q (w 0x11147dc898f13c2 0x1c5c283854d0a9e 0x37541e08fab19ea 0x102420a80830752) (w 0x22ac0458f370c52 0x3d54006408b9e46 0x263e0d5816e8813 0xb24f0c6c50075)) (q (w 0x3ea601d8f319f6a 0x10fc2e681390222 0x15342a784150826 0x104e7a689390786) (w 0x20d617482f51069 0x104c7a68fa30785 0x22e79188ab0116 0x104e32382690c99))) (q (q (w 0x22a455c56911f9 0x43426f408b9ea6 0x3a640c14f2389c6 0x23a42b488d69d33) (w 0x3e8e6088fa89ea7 0x3ea601d80ef1e61 0xc9c191825303fd 0x224c7718a189f57)) (q (w 0xc3c0f54ee3908e 0x3d927dec01b1f77 0x153a7b2c6491b72 0x21227dcc9391f72) (w 0x39dc7b24fbf9816 0x1b9c37485d09cef 0x3f062a78f850272 0x15425adcb5b11c9)))) (q (q (q (w 0x4fc2874fc3827e 0x228c2b4889e9f8b 0x1540064fc7915a 0x3cce79988bc9f93) (w 0x1cca7e5c69913b1 0x29401d4985930a 0x3f3e7b0889a9f9b 0x293c45a4fd18e6e)) (q (w 0x1dac3ae4fd39166 0x22ae455890e9fab 0x3f5e48e85691201 0x230a7ecc8ab11b9) (w 0x3f5445988b90ad2 0x3d3e7e88f4e9fb7 0x1c447a78d5711c5 0x105431085071fb6))) (q (q (w 0x22c1d483c51e36 0x355e045870f0106 0xf127a7c70d0115 0x3d3c6ab861b0e1e) (w 0x24e45364d578116 0x35244354a6d8826 0x3f6e462889b1e9f 0x3f6a7eec7110115)) (q (w 0xf1431386211aae 0xb621e2cfdd0116 0x1c3c1e24627837a 0x167445a408b8116) (w 0x355e7e180b4878b 0x1b4a1e2c3c51171 0x3b6a209c6470826 0x3c5c01d4fdb8d5a))))) (q (q (q (q (w 0x3f766c6894c9e2f 0x3f7e01d81b71e2d 0xea7f0c699145d 0x15a446f4fe39772) (w 0x234c2ef8fca9fcb 0x248c48788f3122e 0x3f9e32b88bc9f97 0x1c5c7ca4fe98e6a)) (q (w 0x3fae10983369f2b 0x23127f6cfd711c1 0x28e448b4bc7978e 0x219251cc86510fa) (w 0x6e401d4f5b9eb6 0xd4c7d041b99e2e 0xb4103832f0672 0x3c41d4862f0782))) (q (q (w 0x3e40068f370a9e 0x22c0418ef10a9e 0x3bc430b83c29de3 0x3c5e7a3808a9de3) (w 0x84c01d80f7066d 0x3bc458f8bb91e2e 0x3c32778c08b0106 0x2f1e4888919178e)) (q (w 0x70c45d8f0d1179 0x11947324bc7978e 0x3e7a232c54d0a9e 0x64c5e34e658106) (w 0x1194103862b1e5e 0x3cde0e1874c978f 0x39940458bc71e2d 0xd4c78f4bc79de2)))) (q (q (q (w 0x11943128207065e 0x3e5404183a90786 0x2f1c778808b1e2e 0x2f1e799874c88cb) (w 0x3dc4af823f1ec9 0x1114105832f0416 0x20c2a6854f1cfa 0xea041c4650116)) (q (w 0x1da4561408b9bb6 0x20e779808288cb 0x21526edc203065d 0x1392732c88305da) (w 0x6c41384ef18e62 0x364e0488d929de7 0x85c13282690c25 0x3d1e3458a2c9e2f))) (q (q (w 0x17327cac3391e41 0x176448b4e759cea 0x20c1d1854c9f43 0x2cb45d7885e8107) (w 0xe8c59688768747 0x3f967f288fe8747 0x245c4698f471209 0x22342b488869e8f)) (q (w 0x3fc613282d89fdf 0x22fc45d8c6b1e8d 0x22f2792cf251e26 0xc0c6ab49db93b6) (w 0x3d1e27480829aaf 0x141a7f9c4710791 0xf544674ff5984a 0x231a7fbcf0d0c06)))))))) (q (q (q (q (q (q (q (w 0x23127fcc8db094a 0x10547fa4ffb966e 0x20c2388f470792 0x155c1d48fd2882b) (w 0x20e7a38083082a 0x2a5a20aca0b1211 0x155254bc5070a36 0xfac7a3c03b01ee)) (q (w 0x3e41038203001a 0x8fc1af4fd38aaa 0x379e0158de69feb 0x327fec4410075) (w 0x65c0b344418882 0x1a020b9c1730522 0x31e476d4fff8d62 0xec07b8cb31c7a))) (q (q (w 0x360428750019ffe 0x1a1c0a186472007 0xd84788874f0076 0x3ffa800cd032002) (w 0x15ec7b54fff9e22 0x2be67888af89ed7 0x173a1efc3df0019 0xcc2802c5d10832)) (q (w 0x402663c900798e6 0x3dac09184670b29 0x31e419885551cba 0x1532805c0f912be) (w 0x403e2ab900d8856 0x404648b8a691239 0x1534078843b0059 0x1f0c41c50138a9e)))) (q (q (q (w 0x405e1f083a6a02b 0x1114324826d0da5 0x40666ac821302de 0xe9c32384970825) (w 0x3bb443b501b888e 0x1106220854ca03b 0x407e46385691195 0x234a810c3a70019)) (q (w 0x39742a75023a03e 0x409e3218334a04b 0x1d52814c2130019 0x115c25547558b62) (w 0x30a201c403080a 0xa3c19040c38256 0x5b466d44ab867e 0x30e09a80c2a057))) (q (q (w 0xc843a781f7151d 0x1e344078402951f 0x40b613c86de8807 0xcfc6cf8651151d) (w 0x40be08b8554951f 0x39dc818c44518d1 0x39de05780b1001a 0x40ce287840f0a11)) (q (w 0x6dc7b84e779cee 0x17f266dccdb2056 0x2840064f718bc2 0x15cc2b88a10a057) (w 0xf161e28bc6a06b 0x1b6a81bcad11135 0x2dfe48988ff16fe 0x40e64528699114d))))) (q (q (q (q (w 0x3281dc4b90059 0x153281ec0af07c2 0x37ee50585571bf6 0x172a81fcbe90b65) (w 0x15e46a550419ed6 0x4116146870aa087 0x1fb4695837117be 0xcc4968bbd00d6)) (q (w 0x344c09b825718de 0x121c51586cd0cb2 0x145c2e550479466 0x4440aa50498976) (w 0x14b4826c1392097 0x2e241cb896ca09f 0xe62828c29d063a 0x1c2a1ccc48709ea))) (q (q (w 0x1ff41b8839920a2 0x66c01987a70fda 0x1a6409b8487033a 0xfec5158a331a26) (w 0x344a828ca791562 0x28845198d8d18da 0x31b66b78b2f1416 0x4146316905110a9)) (q (w 0x22ea829c483196d 0x4d481f5051a0a2 0x40fe30082cd09f6 0x41561dd866b0be1) (w 0xc0cb83db0c01 0x15cc6548736a0af 0x67414b903ea0b3 0x168c5f4419d9206)))) (q (q (q (w 0x24b482c894a9207 0x22f281fc5b117d3 0x39ac39b5051a0a2 0x28942b48a9b17f2) (w 0x1fb414d837097f3 0x13f416280331906 0x28fc26181330092 0x29940414371977e)) (q (w 0x33f42df47ed8752 0x252c407892d0952 0x15b46b64a65804a 0x1ff63fe90569adb) (w 0x11da6bcc3471af1 0x4e40aa505b887e 0x172c08d852d0a9e 0x1dbc25d8747200a))) (q (q (w 0x39f208dc6710afa 0x40fc2d9505d92ae 0x4dc2fe848720bf 0x175c82a8d8d0e96) (w 0x2e846788784a0c3 0x1e6c1d987fb20ae 0x35e42fa894b1422 0x175c82a8c0302fe)) (q (w 0x19ac65f8d8a99e3 0x10fc2bd8476997f 0x251400650578ce6 0x3d540e58a54a0c7) (w 0x2bc300800d0186 0x20e41e583e507c2 0x220c3e185070a12 0x22d409285d70a2e)))))) (q (q (q (q (q (w 0x300c2eb853d033a 0x22d480a88828187 0x417c06182ed05ee 0x1d3c4d58687207e) (w 0x300c2da853d20c2 0x30e4598cbf1b1a 0x3d440cec4610be1 0x2b620e5c8e30776)) (q (w 0x230a52ac19b0d46 0x30e31690510186 0x168c48187fd0f4d 0x29542eb859d0b42) (w 0xf8405784088ffb 0x141c284890387ca 0xfec3fe88b89ea3 0x170280acc030ffb))) (q (q (w 0x15bc2548737020e 0x24b43d1894b1016 0x236c2e0c5a10b46 0x32fc52a83fb202a) (w 0x405636b88c31806 0x20e42ce8c4b1169 0x18b281fc8b91106 0x4102061c0c3202a)) (q (w 0x39b47a886750de2 0x12ec28b85090162 0x30e06188549ea3 0x4056339808320ad) (w 0x1d3c12682570399 0x30c45d424d849e 0x93e08d87fc8187 0x16e43858049017d)))) (q (q (q (w 0x1e3c009805d09c2 0x168c0ba87a30992 0x7441d988b90b42 0x201c0be82291316) (w 0xfec127801f0046 0x22cc52a85d70236 0xbb417b903e817f 0x22ec42a811b017e)) (q (w 0x2fe828862d0186 0x21ac061c34f1ccd 0x13cc7a88cf1166a 0x272c25d901507f6) (w 0x22d20bac75106c2 0x1d44461817506e2 0x22cc52a85d71396 0x5d6828862d017e))) (q (q (w 0x22e465f8cf117f1 0x1a843a883711186 0x93e2eb874d0d46 0x2db41b8c57318a5) (w 0x93a3fec8a30b73 0x5d405f862d07f6 0x314e62a8b6c849f 0x300c52a89cb14c9)) (q (w 0x238c46d8cbf1536 0x18b41fd86d7049e 0x5d642a8175017e 0x93e7338b131dbd) (w 0x33c621f84b708ed 0x12a41dd845b0be1 0x16ec67e87a31016 0xae443544a98b7a))))) (q (q (q (q (w 0x8bc4c584dd1696 0x1c54532880702fa 0x22e425485670ad6 0x3b7e4e585d70dae) (w 0x10fc25b858708ed 0x1a8c76f4f518ce2 0x3b7e45983fb0e9a 0x3b7a81fc47b0bf9)) (q (w 0xd547334edf8236 0xb9410e8853005a 0x159c2b5871514ca 0x1d4435183610952) (w 0x21742eb874d1396 0x1b5c08d8edf10b2 0x19c40418f5107f6 0x2fc828862d02ea))) (q (q (w 0x1d400640bf9176 0x5547aa84f10237 0x1b9c08881390106 0x39d449c8c2b0de2) (w 0x148c2bc89951a96 0x300c65f85c082eb 0xfec36b88c31172 0x18b482880bf02ea)) (q (w 0x11da1aac85514aa 0x10fc25b83c10b02 0xd5445d44a98ce6 0x5d60ba862c86ab) (w 0x300c45c8c531135 0xd8446180c3197e 0x299225bc9cb0ea2 0x230c5878cc117e2)))) (q (q (q (w 0x1a8435188b910d6 0x21541fd84b70e9a 0x2fc254835502ea 0x22ec36b862d20a2) (w 0x405a05fc0bf0e26 0x397473e4175888e 0x2fe05f88c086ab 0x12de35083d90bf9)) (q (w 0x170607b8c792049 0xa0c10581890489 0x12e482b46e7869a 0x29567b58e7c90a7) (w 0x9146b881850019 0x116c2034a6594b6 0x29944614edf8022 0x299610589450aae))) (q (q (w 0x388a7a8cfff0075 0x6145e0816f0d0e 0x257c820c00d202f 0x82c141894514ca) (w 0x299645d80bf14aa 0x136a820c20b2081 0x137c39b84e5055e 0x243c45588750772)) (q (w 0x257c82088cd11ba 0x41066f386e71856 0x193276cced90059 0x12f479d5051887e) (w 0x415e22286451e77 0x3d1a4e9c43f13a5 0x41962238d031ffe 0x419e07881230669))))))) (q (q (q (q (q (q (w 0x414683390510b29 0x38768058e1d0075 0x3c42aa8445001a 0x274c2ca50678242) (w 0x4144109821120ce 0x29948208e7d20ca 0x3d424e9c0bf0c4a 0x15e44ca893901ee)) (q (w 0x3d465878fdc94cb 0xddc03a81c51f79 0x1bfc7508e6d1c3a 0x8fc2228775097a) (w 0x3e48058d710aaa 0x82c0159065001a 0x405c1aa86e70506 0x299445d83550416))) (q (q (w 0x1d605f862513a6 0x243c4698ac511c5 0x1ccc2ab8e7c93a7 0x19d41aa89d30ca2) (w 0x2fc31280750ca2 0x2996681803a80eb 0x41844d54fbd81ea 0x3634399866b20be)) (q (w 0xec09288bb1166 0xca409885b2a02f 0x2b643a5848b0d46 0x1c2464d815d02be) (w 0xee44c08a4f09be 0x234c47188ad0bae 0x340c80b5041921e 0xa0c52d8245040a)))) (q (q (q (w 0x16d414f90410312 0x71c3128075043a 0x2042102c53d017e 0x155c7e84a5b888e) (w 0x41460088406a02f 0x139433780691dbd 0x2e8458088210f1e 0x5e426484c70f0a)) (q (w 0x175c1dc898109be 0x243c46988e310fa 0x155c10290171043 0x2fc31281c70dae) (w 0x81610e80750c62 0x3d401d8e6d1f65 0x417e2a78edf9272 0x1a1c0c98ad91175))) (q (q (w 0x341048bc11e5e 0x91282fcc2b20be 0x34833c1850412 0x30ac141835920d3) (w 0x81482f80bea0d7 0x11147368f3a840b 0x3cee2a7854d01ea 0x24dc7f781ad1e5d)) (q (w 0x1a1c19c87371f8e 0xa0c1048bc120ce 0x417c79d800ca0bf 0x379c61582830056) (w 0x400a79dc0bf0c4a 0x3c042a7854d1026 0x18941028de71e76 0x8160138075017e))))) (q (q (q (q (w 0x3f047368fb31e89 0x3c0601585791856 0x3cee4348f511149 0x3d464518a6f10e5) (w 0x29bc1a18fdd10e9 0x3d442d085a31e76 0x3d4639b87330cd6 0x3c0410e85570e2e)) (q (w 0x41aa780c075040a 0x3c042a787171dbe 0x230c03a8205017e 0xec3588f54840b) (w 0x24e471d800d1dbf 0x3e3c7b58c2b0a9a 0x20c4298f6b005a 0x39ae0858e6a9e03))) (q (q (w 0x227c7e0c3b909ca 0x3e2a82fc66b113a 0x1a1c2aa88130a1e 0x3e2e016843f1db6) (w 0x77c0f4905702dd 0x45c09082bf0aaa 0x340c1fa8f8b0052 0x3c0419c800d030e)) (q (w 0x1cdc05f8625040a 0x3a5a0efc0750aae 0x14ec28341e98016 0x3f7477f4e978146) (w 0xb409080571d2e 0x85421f8d810a96 0xd0c45c85a10b46 0x1ccc117866b20be)))) (q (q (q (w 0x7a42ab81df0e6e 0x1d41028f01053e 0x1cda0efc0bf0c4a 0x3f1c4528ac520be) (w 0x1e7a10ac89d113e 0x326c3e58e979e46 0x281c4c0866d0306 0x175c65f83b902b6)) (q (w 0x23f446588db001a 0x415e6818ede8f97 0xfd47c58e399c72 0x18940f4800d1a06) (w 0x15340778e7a9f17 0x77c7c58e7b8a9e 0x81403a80bf1e02 0x3c062eb88ba83bf))) (q (q (w 0xb47c78e390019 0x7a404188531ed6 0x1ccc1178f509c73 0x41845474f518e6e) (w 0x236c3e5828f17e2 0x28423e5c53d11fa 0x36343d18a8f97e2 0x15a42b688dd10de)) (q (w 0x4943e585a118aa 0x3f1c73d800d20ae 0x77c71c8f510aae 0x7a405f8625038e) (w 0x320efc075040a 0xb407580ef20ae 0x3974812854d087e 0x3fc5cb47cb83d2)))))) (q (q (q (q (q (w 0x214c820802d08c2 0x18c436b853d0b6a 0x243c2eb8981045a 0x2fda429c8e311a6) (w 0xca4190879d0202 0x57c56c874b0d46 0x1c242648c9b02ba 0x2d647918b9697ef)) (q (w 0x24142d085a317ee 0x18c436b853d10a6 0x274c11683b9115a 0x234c48785d71302) (w 0x2074337485391c6 0x20843858ba108c2 0x214c14f828f02f2 0x175c4c089d3045a))) (q (q (w 0x243c46988e3115a 0x71c36b87cb03be 0x1d431880bf0c4a 0x153a0efc2050106) (w 0x3dac2e882058222 0x15b47ee88dc8f97 0x2fde2d085a30ad2 0x2fdc47e8ac511b5)) (q (w 0x1cd439983412046 0x3f1a429c853042a 0x214c4e987331b3e 0x1f2e07f83c90f96) (w 0x168c2b68bf11e75 0x3d8445188690b42 0x214e38b87350e66 0xec4bf81ab129d)))) (q (q (q (w 0x1744429890f001a 0x3bc08884450c86 0x40942a68c2b01d6 0x18940e387cb1cba) (w 0x1bc43288075017e 0x19cc58a86750de6 0x19ac7e041df83be 0x1ccc39b88cf11be)) (q (w 0x32379c29f1416 0x153c2a680f71ffa 0x1bcc2ab895f0f97 0x62412282070406) (w 0x1392429c315069a 0x21dc4c083b9055e 0x282c39b88cf11be 0x253e8308d12855f))) (q (q (w 0x2b1643a887710de 0x1e44406801119d9 0xee42b989d11296 0x19ac39888cf11be) (w 0x135c4244c9b8cae 0x43c152845d0e16 0x326c39a85f30be2 0x14f442982af158a)) (q (w 0x214e10e8ab1038e 0x95c24381370b65 0x13cc5158a331a26 0x214c48789171f96) (w 0x80c3e548538a7a 0xd340c48245040e 0x15bc5fb47cb92be 0x2f7c7914ced855e))))) (q (q (q (q (w 0x5746378c631c73 0x26041dc8e7b84ae 0x28ac5198d130cb2 0x243c48b88d311c6) (w 0x16d46f387cb19da 0x1f2e10e8ab110a6 0x30240c1829b0641 0x36344c087a90f92)) (q (w 0x229c508879b20c2 0x195c3988909119e 0x233a429c57320aa 0x3cee50388cd18da) (w 0x31b446f485390a6 0x256c4298f5191ba 0x3e2e14f8ab1038e 0x3f062da821d0a7a))) (q (q (w 0x229c44f90471149 0x17cc6cf87350556 0x3f0456282af1936 0x71c36b853d0b6a) (w 0x2fda155c21d1562 0x8547c5895b18aa 0x236a562c21d053e 0x33b447e88ff129e)) (q (w 0x2ac429e82ab158a 0x38e460242ab843a 0x95c0ae848718de 0x28ac5198d13129f) (w 0x22b44c083b90cb2 0x243c48b88d311c6 0x87414187cb0556 0x32155cab10dae)))) (q (q (q (w 0x60c0ad87cba026 0x281c116879b0f92 0x3dac4af88cf1302 0x31b446647c9a0aa) (w 0x1f24562c657140e 0xa7c18a86f30ae6 0x23f463688fe8de7 0xee47358ef08f93)) (q (w 0x15a451288cf0e6e 0xa7c37987c91c9e 0x1bce7a89055062a 0x21dc5038bf11935) (w 0xabc5628569119e 0x1bce7a886f3055f 0xee432c865b1cf5 0x28ac5198d131302))) (q (q (w 0x245c46988e313a6 0x71c36b86f3121e 0x77c55880bf0c4a 0x281c1168f8a8de7) (w 0x3d4455888cf1302 0x8ac4294ac58b6a 0x2b146b78a211416 0x3d4455881c70b6a)) (q (w 0x19b47ee4853853e 0x31547278a251212 0x8543e485a10b46 0x3d4482a829f10a6) (w 0x1b5c7a882af1562 0x253a10acab1038e 0x26041dc86590cb6 0x274c5158a331a26)))))))))) (q (q (q (q (q (w 0x245c46988e3115a 0xaac3798215121e 0x2ac405f86250a7a 0x3cec7a8421583be) (w 0x189410a865113a6 0x8560ef8ab1017e 0x1a6434e85751199 0x189445e84d51bf6)) (q (w 0x21dc19f88a68557 0x77c15580be855f 0x87c2f94215842a 0x6941b38c770cb6) (w 0x1f543e7845502c2 0xf3c09b87a70f8e 0x344c12b848718c6 0x1724155ca2b1466))) (q (q (w 0x854487891711a6 0x2fc31281c70a7a 0x41a20efc1df1562 0x1b9a10ac20b1ae2) (w 0x1ac51143cf8cea 0x1d3a2bac4e509be 0x77c460465b84ae 0x30c0148eda83bf)) (q (w 0x1d343a8868706c2 0x30e05f83cf03be 0x22c2373c4b92029 0x16e2379c0bf0c4a) (w 0x1d4444d88b3197e 0x226a2dcc21d1396 0x32fc503866d16da 0x272c3a888b30bae)))) (q (q (q (w 0x1b9c2dc802d01fe 0x16e637980c303be 0x281c3368bf90ff9 0x1f263a88cbf0bae) (w 0x236c44f8bf518a5 0x16e465f87510f92 0xa7c0ef86f31396 0x30e46188bb0186)) (q (w 0x1c2c2dcc2a909c5 0x35e40bc8a111742 0x2604503822d10d6 0x22cc65f85d70772) (w 0x3a5a3e4c6251162 0x19bc40e88231742 0x6040bc882108c2 0x274c43e83b91302))) (q (q (w 0x175c3e488d311c6 0x18c431281c70dae 0xedc38283b48f93 0x122423f8a88876f) (w 0xedc50888270d4a 0x35e43a6875104b6 0x2374487887517e2 0x5e47d5447f919a)) (q (w 0x1f1c0868103056e 0x2fd43a88c0516da 0xa3c19f8cbf14de 0x30c3e4847e8ffb) (w 0x77c05f86250dae 0x360428340c38c62 0x14443e4c54d08ff 0x402c006481d8af2))))) (q (q (q (q (w 0x21ac3fe889a9043 0x230c31887171396 0x1d40ef80c31176 0x204a03ac1df178e) (w 0xfd408a850f2002 0x24e43a38c2b0a9e 0x30e338857d0ede 0x41741a982830429)) (q (w 0x1b20efc67120ca 0x361c0bc8407017a 0x13245ef8021093e 0x281c26f84e50cde) (w 0x2f62eb83b91302 0x281c1168215974e 0x2f224fc5d71302 0x24b45d387b3104a))) (q (q (w 0x281c116879d0f1a 0x22e42d188b31302 0x1cbc36b848b0d46 0x19be45885d70c62) (w 0x24b45ef8ba709bd 0x2604503815d045a 0x22cc24385b30772 0x17f456c813704ae)) (q (w 0x30c458866f0e9e 0x22ec2eb84f30a7a 0x4e401d40c38e26 0x254c37486b10ba2) (w 0x153c08a802d046a 0x1dbc37387471a06 0x852373c6710afa 0x318c0c087af0fce)))) (q (q (w 0x95c43888e91302 0x2b6454187151166 0x19bc458874f0bfa 0x175c318872f0dae) (w 0x228c1478872842b 0x1b9c31282148cdf 0x1c4c31280c31176 0x17d2061c075017e)) (q (w 0x2f210ac70b17da 0x22e445987af0fce 0x272c458889b180a 0x18c439786d70ea2) (w 0x15f44ab821d0aae 0x3205ec8bb03be 0x30ac4af81df968a 0xdd3))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,445897599628140562),(7,831929559864841930209755471897),(18,224855228514332),(25,222656339492894),(40,106663500767381),(48,65300049500795441116996557988826464278),(58,628949711434279457465436954751),(63,98966449619093),(65,129758010237125),(69,7600914345664179363998),(70,4685725226541284319257),(78,74962256325246107747139752),(79,873787398823288983),(86,118210788843667),(94,344405803084298521693052316948328218615902),(95,628948502250169395357303505023),(96,680074331736408072),(97,5152346130433461487260174769971295),(111,27505866598602031528951835),(112,215506963595273),(132,508960090515644445),(141,959373384130699413),(150,1270064574820999191),(165,279803768798023838098937544727),(166,14315105791298295660616),(177,33852911673072115048087580),(185,3800470661087526985763),(186,8670956121172873871555),(197,56826302738952798155849876),(206,53882311516228),(220,8523323606392395554974),(225,1080992568865448047),(229,9298122900026426146893),(231,29017208394613598349262876),(239,8781708631663558746258),(243,101716705083529),(244,8707921669112951423148),(258,120960977215645),(266,14499582241432997896242),(273,1342132618984276011),(294,571987942156083236),(295,9335110967619680190651),(314,572019280452116521),(323,72544109294885952004866184),(341,2576138398814971072877289636700200),(343,8633913994991197044797),(360,932350138709885086),(361,1062978718233223341),(370,1144037462735388731),(375,100063678767129),(402,37781736065328029788094490),(420,2804179850670448672796),(423,112162871140533),(426,1058466323251028140),(428,138551150198964),(429,14228742341),(430,138552223965370),(433,1765453939111059511),(440,68725181472797),(450,139650796044470),(451,1040435979809480854),(458,45084607799346),(460,1468225710895726663),(461,1071983718196240559),(462,62129789821002),(465,1053941280126369860),(469,210472778962622732014591377426),(471,58830784970802),(474,562996688169050185),(475,68725181620297),(481,120409946628290),(482,1053968771676029055),(486,51682885574723),(487,8892389092256921264297),(488,572004986935435337),(489,495452590436900937),(495,8080606259921722556562),(512,463918595744276548),(513,277327585897616809435079098376),(516,71939794188732401953521810),(517,118211527385238),(521,76775645045663053291045066),(522,1053968765031333980),(523,8855491115355361476676),(534,32342123319906909152313362),(535,33854018603831621241389086),(544,990912328437612690),(545,7637866384454172639403),(554,817073675336435017756311044138),(562,1148554810351902895),(567,9445818464106941358256),(574,62129655504975),(575,1035946675981082824),(588,579413671530262612657850040474),(591,65305708773410103982919914587272421449),(592,508967238280781897),(596,8892389109851255054537),(597,562984042241630250),(603,572013784102264911),(621,46734814511125),(631,8634112153377687183428),(636,69826572542014),(642,572004986935361567),(664,75264155603631956639121576),(686,62129588314185),(698,27808430139939960274649122),(709,123709890928812),(710,12214296627),(711,139103322218668),(712,1076469725167837367),(722,56630956449871),(729,29017724957496355705962526),(732,3136315825087020687397),(736,986405429134712991),(740,9298212981914779746415),(756,563000536661114930),(787,1040435979876753583),(794,90069069184355891866329122),(799,279253966913970198),(812,7181344845),(813,69826370723879),(820,68727060471853),(823,1008908583192756275),(827,139104127639708),(831,138554573168874),(832,1071985916682657967),(869,1144046262788374758),(870,7181082669),(883,9335137998015483879643),(884,8781708645959156089019),(889,628948502250169395357303169096),(891,68726657818665),(938,572017631654559775),(945,140204713124078),(958,213859441066002),(959,414377900465627161),(960,216058464321554),(961,26374594578),(962,218257487577106),(963,69826572066863),(964,222655534088210),(965,220457182003228),(966,224855362748446),(969,69826572148783),(970,3350793),(971,27203708975719462916685852),(972,314474553006008669839607316510),(973,217708402933788),(974,220457316237342),(975,222656205258780),(976,3186967),(977,213860246470686),(978,8781695141204769185957),(979,217708537167902),(980,3186987),(981,309507981736482249234144673822),(982,391859901724794905),(983,3219733),(984,3252501),(986,3219749),(987,3252503),(989,3350807),(990,3186971),(991,572009385183273033),(993,123709488029849),(995,3219755),(996,8486493186235435770056),(997,8117553783566478098578),(999,3252519),(1001,3350823),(1002,3219787),(1003,3219805),(1008,1841999188716781608),(1009,4575134837390646280220),(1011,3219821),(1013,2877975834164675854366),(1014,128107803091042),(1015,16107577515),(1017,2190737947072354134568794595860508),(1018,3252549),(1020,3187015),(1024,3187019),(1025,3318091),(1026,12212226498243695304722),(1027,59380540481577),(1032,130857655943341),(1033,102265051635863),(1035,1053968765165641822),(1036,1058466322244468931),(1037,8523489359),(1038,8486515704233505497288),(1039,562982392772861993),(1040,9298145408133388263586),(1043,3187055),(1044,9298240007917838893258),(1046,1071986469458288813),(1047,968378385838825619),(1048,8634112177563251892320),(1050,819738703185780789),(1051,7896044216645155479575),(1060,29017651170518961221894172),(1072,102265185853589),(1073,1008921229322182856),(1085,76171477301774763857182840),(1098,100063880609846),(1109,9298194964216057405525),(1132,1008926177526521949),(1144,119855156830301),(1148,9298194960917522522197),(1153,4827797864399965168033296104538263),(1170,112161730027669),(1171,98964167139383),(1172,100067638714425),(1173,65288746528717261354745992),(1174,215509513912350),(1175,25692551669660033990508562),(1176,31132717844420014532444178),(1177,986402131136774339),(1178,127008694264009),(1179,69826370822199),(1180,129207382008015),(1181,33852911673072115048103966),(1182,2761035),(1183,3136257270044453732370),(1184,2804202360970796040210),(1185,25692477869176789232009237),(1186,1062978719374139562),(1187,62129588461606),(1188,2804125800877313556508),(1189,216059135492124),(1190,2878034374362090684444),(1192,586854611093760847591421329563),(1193,1071985916615409820),(1194,1139541013624758459),(1195,139103053766828),(1196,3210012722792375926809),(1197,15704498268),(1198,1071971074416656455),(1199,120960977428627),(1200,140203705983135),(1201,31133049939862585220587543),(1202,140204713058542),(1203,140204713058511),(1204,140201558532283),(1205,69825297080375),(1206,60480320782378),(1207,140204444623086),(1208,131404995747998),(1209,68726859587658),(1210,1121523314097201315),(1211,62129789820970),(1212,1071985917487964323),(1213,77078208559971686684491991),(1214,1148549312122773662),(1215,7248601124),(1216,53881774612516),(1217,247727119315271700),(1218,131957099831388),(1219,1040449724912836774),(1220,463924643528065103),(1221,6912770084),(1222,68725987041340),(1223,788223404620939427),(1224,1040432131384615062),(1225,1148550412171329694),(1226,123709756711066),(1227,129207314702490),(1228,123709488275606),(1229,69825498669118),(1230,127008023011478),(1231,1153061708514517182),(1232,129207314800794),(1233,69826572435535),(1234,69824827506767),(1235,68727060881444),(1236,123707340300374),(1237,8523472958),(1238,1040449724912705686),(1239,139104396091548),(1240,123709488177302),(1241,68727060521013),(1242,534852968530378137405884260450),(1243,113262516822174),(1244,1085498367583903945),(1245,140754603008207),(1246,69825498636350),(1247,1148521271623344282),(1248,1071984270166646953),(1249,69826572509222),(1250,6912786470),(1251,7382818886),(1252,69826572509254),(1253,69825901346895),(1254,252231819259576340),(1255,8389533788),(1256,4464494909193460293657),(1258,508960090515644448),(1259,562984042241630234),(1260,495452590436966473),(1261,1080992568866160840),(1262,140204444623083),(1263,130857454854183),(1264,1148549312391266462),(1265,130857387212871),(1266,8523287544602980450359),(1267,1085495069049020623),(1268,16040058942),(1269,828762948092846230),(1270,70124486727690471777525896),(1271,77077913376038258524807326),(1272,50583239729188),(1273,8781695141206379839646),(1274,9445818456958035034265),(1275,9445818460806728736944),(1276,76472638732914563931914398),(1277,62129588052009),(1278,77380144830941916288123055),(1279,121510263562434),(1280,1067481769648562348),(1281,1085495069048692899),(1282,70126220762173494508462216),(1283,59380205264969),(1284,68727060914268),(1285,8389484636),(1286,463922444504809545),(1287,414379000178581529),(1288,213310356422684),(1289,1040435979809530006),(1290,265743167897444377),(1291,3209985700644520247321),(1292,391858252256043033),(1293,9298240005709620805700),(1294,7584178244),(1295,53881573171255),(1296,8389484604),(1297,3136320333084090449948),(1298,68726725288021),(1299,68726658138172),(1300,1751948089373245458),(1301,69826169856038),(1302,508967238280945737),(1303,69826371133527),(1304,572019282264465495),(1305,69826169856070),(1306,8634062628077853401235),(1307,8634067138824441004226),(1308,9298212954429740515436),(1309,1044962120432017571),(1310,1071983718196240547),(1311,53881908928562),(1312,50583374045204),(1313,1121496923871953046),(1314,17181958255),(1315,12818833502),(1316,139102919499978),(1317,69826572542046),(1318,436899197473169488),(1319,50583374045252),(1320,50583239802953),(1321,423386199433338905),(1322,1058469622188564652),(1323,252230719546662932),(1324,7969930299079092404295),(1325,1071985918628880557),(1326,463922444504834121),(1327,60480052191267),(1328,508960090515800137),(1329,3136198723250170396697),(1330,8892393622247377846430),(1331,59380540547113),(1332,62129588461638),(1333,69826572509278),(1334,628946084214071732561180844234),(1335,68725651234869),(1336,83019436843078),(1337,14832083057),(1338,117661368910023),(1339,8634062628077853696147),(1340,69826169856094),(1341,2877899259225504448536),(1342,463918595878494230),(1343,255041945107354301976484962354),(1344,7584178212),(1345,60480052453449),(1346,1071984270166532259),(1347,140204713058535),(1348,46734613487686),(1349,508960089911664710),(1350,414377899861647385),(1351,1747465379997196316),(1352,563012082405646409),(1353,563012082741190729),(1354,140754603040999),(1355,69823768085960788761034910),(1356,68727060938832),(1357,68725987065885),(1358,16039862342),(1359,127008023158985),(1360,3025617336350179311634),(1361,91816133935174),(1362,62128984006692),(1363,270248416993779748),(1364,23576045938027306682605586),(1365,9408974521053518610656),(1366,128656686538949),(1367,53881573171253),(1368,15705358435),(1369,118210789105823),(1370,1153061706165313710),(1371,140754602803387),(1372,102266796671027),(1373,140201558532279),(1374,50583642480713),(1375,109957337538645),(1376,13422469189),(1377,1153061708514156719),(1379,1067476271016558792),(1380,112712626946228),(1381,596758434119163686108693807280),(1382,69824827285535),(1383,463922444504735766),(1384,100064081854523),(1385,571990141984759834),(1386,1040435979876753577),(1387,11953976594708134690852),(1388,7382818854),(1389,981901272838471763),(1390,12684599404),(1391,94015828377707),(1392,6789163017631221293095),(1393,1058450378654703779),(1394,69826371133531),(1395,9445854480257496055977),(1396,140203505017022),(1397,68726725288027),(1398,855787295844130979),(1399,508967788036612144),(1400,12080996517),(1401,116560313409685),(1402,1153058407294771353),(1403,1053958868621434964),(1404,1062978717293699247),(1405,188183812962219461623519969308),(1406,25390246441303527272054812),(1407,68727060914236),(1408,59379802611780),(1409,3431364644477501587485),(1410,69825498406943),(1411,69825498374175),(1412,499930348655099951),(1413,65289410679062857581273236),(1414,68725651185693),(1415,68725986730013),(1416,562980743303954461),(1417,1139539911093215405),(1418,132507057873052),(1419,963886874597425235),(1420,123709488177350),(1421,391847256133115929),(1422,70125667467947571359850649),(1423,1062978720179642575),(1424,752135226389880882),(1425,9445818463007429746864),(1426,1071986469458632911),(1427,1071983719337287846),(1428,1135019818724262044),(1429,9298167940976408502452),(1430,7248633924),(1431,126452226678852),(1432,1144042956669296708),(1433,4169450608248899780682),(1434,102266796236894),(1435,100064081469499),(1436,1085498367583789254),(1437,1085498367852232860),(1438,8892402629444485013660),(1439,1071983718196175011),(1440,4464440855001540362265),(1441,34155733437280435375947804),(1442,1071985916682657955),(1443,279255616248537126),(1444,819754099503210553),(1445,98967321780281),(1446,1906771832616264286537480967405586),(1447,382835108740407321),(1448,126458199302230),(1449,1035945567811420210),(1450,56630352207925),(1451,50583239802957),(1452,53332018872397),(1453,1144031967324389459),(1454,436896998315434013),(1455,2576175533992838726853761161199640),(1456,153387106943006),(1457,126451219742758),(1458,3468397758508429402131),(1459,25390246315180194898550802),(1460,3579091739243838627861),(1461,7181320242),(1462,38386272807148185243189276),(1463,1008921229187940551),(1464,131956831412335),(1465,8560329699376322068646),(1466,571989592027619350),(1467,53332421550100),(1468,436899197338689561),(1469,131956831412318),(1470,181974275031068),(1471,72544183262020521629155434),(1472,572015983460802601),(1473,119861129764959),(1474,968378385838825625),(1475,14315236404484656144428),(1476,31132717844412317951049746),(1477,53882177216562),(1478,58829979541554),(1479,118761685704857),(1480,118211795673241),(1481,1745020),(1482,69825297080351),(1483,37480832969676653955743772),(1484,218259165700130),(1485,14227824723),(1486,116554809958450),(1487,53332421550153),(1488,213860716535842),(1489,3136320322089578283044),(1490,544967994061987881),(1491,1769967986112372780),(1492,1085496718383702214),(1493,50033483989069),(1494,2039932),(1495,59378191736873),(1496,572025879736836155),(1497,136343267483689),(1498,62129789739085),(1499,2072660),(1500,1062978720179380399),(1501,102266125508775),(1502,382838407678042141),(1503,51682885672982),(1504,1071986469458256035),(1505,11274723365),(1506,128657222557782),(1507,128658296528990),(1508,131957099847791),(1509,59379332751396),(1510,69825498677327),(1511,18444782921879008325203193786251018258),(1512,50583239565331),(1513,1967604204936899590316472741904412),(1514,240186060172929849473211006996),(1515,851265545885409330),(1516,46734747705364),(1517,1040449724778659998),(1518,13355565159),(1519,216059739791394),(1520,1040449724912951449),(1521,131949784424501),(1522,572010484829167638),(1523,1071983719337238694),(1524,309511307094219501995418812446),(1525,563003285439995957),(1527,61028734484559),(1528,8389042221),(1529,136903627563161),(1530,8389091373),(1533,51682885197843),(1534,84023812842954239150112792),(1535,132506654728361),(1536,51682885148691),(1537,68726389317673),(1538,1765480878152605755),(1539,111613786210450),(1540,1342130966160039973),(1541,418867204697006109),(1542,216059538194450),(1543,3800308534800416170025),(1544,986394981894955163),(1545,4706088545755149215797724833194180),(1546,1058466322579734674),(1547,314466089898014486895758901272),(1548,130857386434599),(1549,1076489519061647518),(1550,131407411994782),(1551,1058472919313989790),(1552,121510733455484),(1553,1053954476615459010),(1554,128106796474565),(1555,2287662005008608698387),(1556,15704399981),(1557,129207382008003),(1558,136904701567177),(1559,1157564208361726154),(1560,9482765995450090348746),(1561,572013784035188821),(1562,1769968535331029026),(1563,69826572410959),(1564,51682885673030),(1565,67707815720608279433494664),(1566,563012083210625065),(1567,51682885541955),(1568,1085496718383702182),(1569,10256777031044749778965),(1570,508967237542584389),(1571,13624737989),(1572,60480052076579),(1573,118210990366873),(1574,2693539924121657597989),(1575,68727060832341),(1576,68727060521005),(1578,68725986779165),(1579,495452590168531014),(1580,495452590168531017),(1581,69825901322319),(1582,270246767524782099),(1583,9187518980837935972488),(1584,252231819058339862),(1585,1765463285496799278),(1586,100065961246871),(1587,140203236384958),(1588,986399381552087186),(1589,69827377897575),(1592,5503361059),(1593,120409208225946),(1594,1148521271623344298),(1595,1342104577746755623),(1596,104466155413658),(1597,77380144799410672119652512),(1598,2776770847971051732626157993881245964991602840),(1599,72846340934460285912662152),(1600,382851052867067929),(1601,31133049908326391303356434),(1602,75264524574546076341141640),(1603,138554371817629),(1604,1008898684031033397),(1605,1153061703145193624),(1606,860289795624386715),(1607,3136257265096450080786),(1608,25692219556208013668950034),(1609,3394592769464013856805),(1610,309513120482894863150660943890),(1611,59379332751380),(1612,26106159122),(1614,59380205002793),(1615,1085496718316462281),(1616,53882177380402),(1617,968378385838825631),(1618,571987942693027887),(1619,69826572460111),(1620,47834460561437),(1621,47834460725325),(1622,140204713033953),(1623,50583642480660),(1624,4464494904794943995929),(1625,8818602133554873196703),(1626,423386199232012319),(1627,12175256455500821782597),(1628,68726725189709),(1629,104466222637083),(1630,56826413176181623748255826),(1631,8389451853),(1632,68724644552745),(1633,571987942693027871),(1634,4095600572761775923226),(1635,1071983718800384166),(1636,1751970081485447198),(1637,71939609554645283163668642),(1638,3136320334183736295454),(1639,76169337240741745544888474),(1640,38386936952997878155296798),(1641,140203907727585),(1642,8707723493685574607012),(1643,1148547110146531482),(1644,1144045709810909342),(1645,5152326321881675633140641303953575),(1646,495452590437032015),(1647,1058450378587496602),(1648,1148550411634155686),(1649,77682892884760977926349024),(1650,25692699171557228115312659),(1651,1148521271623278762),(1652,68725584338964),(1653,68725584339004),(1655,53881774465043),(1656,596758434229871182594478514372),(1657,3136198723248962347030),(1658,14832672962),(1659,140203705983159),(1660,140203907686590),(1661,131954214576300),(1662,8523096095),(1663,140203504820414),(1664,1013428126947401881),(1665,1085497268340744399),(1666,53332421566486),(1667,140204713058494),(1668,69825095983166),(1669,213307940339721),(1670,69825095983126),(1671,8560194582591139020881),(1672,4899495972),(1673,69826169856062),(1674,3136275286093304504340),(1675,69825901289551),(1676,4611938249145994944537),(1677,1148536114761744543),(1678,69825095778335),(1679,68725584134173),(1680,53332421566534),(1681,463924094040727625),(1682,1085498367583641769),(1683,117658147291287),(1684,3136275286093304504345),(1685,30789882634260),(1686,2804202359321729925138),(1687,3210102794783312519188),(1688,4685981954812272091213),(1689,1148547113099509926),(1690,47834259382294),(1691,544968543952085028),(1692,4787228079226556281432398798028962),(1693,851282594758877330),(1694,4543787174429062056369364139147400),(1695,1067481768373346498),(1696,69826371084375),(1697,995399983804268701),(1698,1040442028197167250),(1699,1071984270166581417),(1700,1080956278068961333),(1701,9445818456959310536905),(1702,53882177364018),(1703,130306960498860),(1704,70125372288515545213763736),(1705,59928887050277),(1706,14315236413280614834220),(1707,5050864751123136243077158024700050),(1708,1062978718233223331),(1709,981901275388805217),(1710,1139515171880214698),(1711,23576045938032805247467550),(1712,574473699433001613256558190728),(1713,534854781291855223646099546248),(1714,4381530367737603416552341305966728),(1715,68726725238869),(1716,16107151469),(1717,68726725238861),(1718,8389402701),(1719,8389484580),(1720,986391685037899923),(1721,1049443179064270998),(1722,69826572116015),(1723,831929862539108766377941991472),(1724,68725181423645),(1725,423386199232077855),(1726,572008835561701407),(1727,100065759666233),(1728,126457461932231),(1729,1747458785142210588),(1730,6641602579141110317219),(1732,116561924382917),(1733,7248601156),(1734,8523669551),(1735,963883583378350243),(1736,7248076835),(1737,3209985700644721573913),(1738,563012082740928553),(1739,855785096552456355),(1740,1071986469458370723),(1741,94569476980901),(1742,50583374045257),(1743,68726724976693),(1744,69825901371471),(1745,968374537346662553),(1746,1148520721666203814),(1747,572025878663094352),(1748,571989592027619366),(1749,83571205898264),(1750,1148549312122568862),(1751,1148549312122708151),(1752,8560262141533687939208),(1753,9408915955558946545750),(1754,1080966173539803194),(1755,118761685704863),(1756,131405465313438),(1757,72845197051658138817970329),(1758,140204444598497),(1759,8560329686730864517286),(1760,140204444491991),(1761,70124745022643199228035208),(1762,1080994766009639021),(1763,70125667485961969869537416),(1764,118761685901513),(1765,8855513644349823500479),(1766,1153061708111470767),(1767,140754603040975),(1768,1135011022027194517),(1769,855785096552505513),(1770,1135030266098254021),(1771,131956429430987),(1772,860289795624386711),(1773,855787295844196525),(1774,16107151452),(1775,837761893560393765),(1776,131956429455485),(1777,140754602746007),(1778,140203236245679),(1779,1135030266232471725),(1780,1080962875004919860),(1781,2039860),(1782,1053963822665654466),(1783,1058459173740961950),(1784,140203773452446),(1785,1040427732599865507),(1786,2576143350272859847990536810676254),(1787,22971730602180279628218396),(1788,855786745148817573),(1789,120404912750699),(1790,113262516879515),(1791,1071984270166646959),(1792,136904298913990),(1793,109409930666087),(1794,986406526565646483),(1795,70126220762172394527023240),(1796,9187514495933093601479),(1797,75264192537638754862809224),(1798,97318457401512),(1799,8855247873140889280564),(1800,1121524415421186256),(1801,54432000286793),(1802,571989591960371222),(1803,123159329726664),(1804,633898146676459638312316526792),(1805,9445818464106940571729),(1806,623987976089356386662974914707),(1807,72846340961476385648656530),(1808,968380583385489559),(1809,11208081511),(1810,140754603090127),(1811,614085967338297850455674658953),(1812,58829375496247),(1813,120960977461407),(1814,8634112153374935605300),(1815,986391685037899933),(1816,963877533245440151),(1817,7896107292886314451095),(1818,140203236450487),(1819,1121527164602491046),(1821,8670983144969795371167),(1822,123709756252314),(1823,860289794953273506),(1824,1148550411902861468),(1825,140200350539951),(1826,121508518387863),(1827,986406529451737274),(1828,8818530073762952954042),(1829,7933005284084074922130),(1830,1139541563380416668),(1831,68726658179157),(1832,1067454278904684692),(1833,77380107905920325006196896),(1834,563008784206307401),(1835,631417430156646070257620312247),(1836,103915929772194),(1837,873797844854939794),(1838,121510733455532),(1839,9408884439712907468966),(1840,1085494517682479270),(1841,980481457958419745531735932964),(1842,100066833408057),(1843,8670956115124821655739),(1844,31132976175410885589000222),(1846,132507192090782),(1847,38387527320874626991898654),(1848,76775312801574203954585758),(1849,139101912670395),(1850,8892380105951005048992),(1851,39216992818858131321828326817949737124),(1852,140204712927422),(1854,1058466873409495212),(1855,77682376290325531360313508),(1856,1040432681274646678),(1857,140203907735710),(1858,47834460635158),(1859,72846562344937562890952873),(1860,72846488553457668425375913),(1861,963885232645791938),(1862,8781695141206379913374),(1863,828761848245551165),(1864,9408974521053518495934),(1865,140203705950367),(1866,1040435979809628329),(1868,22971509232241996432949276),(1869,77380144857964063808143528),(1870,132507192058014),(1871,118210789040275),(1872,9445818463005819003055),(1873,1071983719337189542),(1874,1085494517078212766),(1875,113262516986039),(1876,8523364145387923792055),(1877,9408915964910835785879),(1878,1040449724778561682),(1879,7010591510957521100953),(1880,9408663729243554046105),(1881,1148518521434792083),(1882,614076899398386931573699428514),(1883,7010591510958125162646),(1884,1148531167496429742),(1885,1751936542487912466),(1886,118211795869897),(1887,68010010412641923806544030),(1888,14351828114618972332050),(1889,986401580642582683),(1890,70125519893996081396629640),(1891,8781690619464139595927),(1892,968387181260513431),(1893,1040450275608215705),(1894,53881573171219),(1895,981902372685652036),(1896,68727060840484),(1897,117659959255191),(1898,1144019320927740062),(1899,102815747006615),(1900,8080592741425252499626),(1902,29017651170518961557438492),(1903,8892393622246505341086),(1904,120410080764061),(1905,594280739471127741315527925842),(1906,1080992565509521460),(1907,123153691680853),(1908,123159530414188),(1909,140754602811595),(1910,579425458335557315676288254005),(1911,279253966913970214),(1913,71938096854073946102120617),(1914,1135039063196975172),(1915,1135039063197188164),(1916,1135035757280239652),(1917,9297969753449839861867),(1918,8634040106774604603463),(1919,8486511197879192567903),(1920,1884259),(1921,139651869827258),(1922,9408924968811891458256),(1923,128658296512580),(1924,963886880972759098),(1925,1080981572541087827),(1926,60480321019942),(1927,534854176828936405283429826696),(1928,129758144225455),(1929,138554573144173),(1930,1148531167496462510),(1931,8634116666873188016290),(1932,968387732694122642),(1933,128107333345477),(1934,56630687899686),(1935,9298212981918336876612),(1936,131957099831356),(1937,46734747664413),(1938,628949711139100025439022383304),(1939,136351657132089),(1940,986394983572717723),(1941,616566079247609626062098907298),(1942,584364524697841972512619298978),(1943,779216205366214819),(1944,9408902456310238666908),(1945,128658296529007),(1946,968380584794800279),(1947,1080992568865448030),(1948,128658296528958),(1950,8855491099960051474524),(1951,1121514518004285595),(1952,1062978718233256111),(1953,1058466873409495202),(1954,1058466873409388702),(1955,986401581649322158),(1956,995400533492850834),(1957,8670965130570749173946),(1958,1013431426891686082),(1959,1080962877890748475),(1961,8265105231898758324310),(1962,8781713157804248031390),(1963,1071985367463542883),(1964,66196658585725773689602204),(1965,1135006073419169829),(1966,1148549312391004318),(1967,873787398487720084),(1968,98964435607611),(1969,873803341943267476),(1970,584378730535534199381941272722),(1971,140754602680495),(1972,9371999958215321878590),(1973,123709890977964),(1974,4464575970687882510377),(1975,113262516879511),(1976,60480052314179),(1977,5152326321881675633140641840980141),(1978,16913350748),(1979,76167935004414232421130293),(1980,76170222661939284124074046),(1981,9445881502405955674270),(1982,16913350877),(1983,986401579770011795),(1984,9445782428162291474629),(1985,9297996782744386895935),(1986,589330793994154389098380648603),(1987,4611951759945816686618),(1988,123159664648302),(1990,1144037463138140328),(1991,120960977182867),(1992,131407344656581),(1993,589330793994158900945016602783),(1994,131957100355709),(1995,8264952061681531093051),(1996,131949919182951),(1997,138554572267623),(1998,138554573111423),(1999,9408893440865653530814),(2000,138554169589859),(2001,42373929596208669996758931103462703259),(2002,1135039063198056516),(2003,8633913994991197061226),(2004,5172598827662191161713734290989203),(2005,737844302162181460226912567322),(2006,8855473085561541992550),(2007,76171182108807199548358694),(2008,986394981894971547),(2009,1071986469458272429),(2010,1148547663123570861),(2011,8855274923875711713372),(2012,42207857228854686786692656955240497311),(2013,5030488246288070041330847721914504),(2014,72846488553450519317930131),(2015,1947341606001797778069618027831340),(2017,990912328102043799),(2018,118210788843675),(2019,9298167936026860560442),(2020,106663500800151),(2022,927842140230459543),(2023,102266662002749),(2024,102266662002780),(2025,66196621633689181108936875),(2026,140204444491966),(2027,9298240000213002199125),(2028,9298194964223439454301),(2029,9408924974309382127772),(2030,38387195153366215794343964),(2031,7600900832114974679198),(2032,572015983461146711),(2033,8707921675710759395486),(2034,8634085149369223168093),(2035,15704498285),(2036,15704498236),(2037,1058450378587398298),(2038,9298240000219713241181),(2039,8265096208206829166646),(2040,855785096552505515),(2041,121510263587013),(2042,1135011022027137180),(2043,8633977006901596708902),(2044,8265096218101628436561),(2045,139650191056955),(2046,986399931912011934),(2047,1085497268340482223),(2049,1035946125419937942),(2050,9445782428162291474592),(2051,986392784549544090),(2052,120409275457690),(2053,1135027515372822675),(2054,14765744203),(2055,14697603147),(2056,9298240005711365726278),(2057,990912327632511148),(2059,121508518592637),(2060,5152326321881675633140641572356259),(2061,628946084214071732561113546947),(2062,579425458335611392959630000184),(2063,8265096218102433816648),(2064,909835989534654610),(2066,120410818838682),(2067,8744815148463807750298),(2068,1058452577610719378),(2069,873798943896707223),(2070,91882531750312418199568424),(2071,121510733365405),(2072,8670956116773820416146),(2073,128107534688406),(2074,1747465381138309164),(2075,102266796236910),(2076,8634112156673470488634),(2077,1085491219281576092),(2078,7933005284633897877655),(2079,495452590436917327),(2081,9445818456959243428041),(2082,53881573138485),(2083,314469112544631965334957916213),(2084,9445818456959310553289),(2085,88521290506392),(2086,10805797016),(2087,1013429226660176027),(2088,9740241199025571037208),(2089,12175278980096028401733),(2090,68726054101069),(2091,8892393622247377756318),(2092,68725315903517),(2093,71335294317890093301997764),(2094,1139539913039372460),(2097,8707921669111273504914),(2099,71335294173751263377039523)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2451806,get4 s2451806 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2451806 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21cc33783b90429 0x127c45842159196 0x30143d787e7042a 0x175c39786d71136) (w 0x1c5445987511396 0x1d441b086e90c62 0x1b9c05e874d0d0e 0x2fc45d86250e26)) (q (w 0x1d1a03ac0c300ea 0x1e4482840bd9ce6 0x85603a88bc8187 0x14f434c82ab14f1) (w 0x2ac40e386f3042a 0x1d645d8075017e 0xcc205fcba30e15 0x38bc078821584ce))) (q (q (w 0x127e12e86fe8557 0x1df203ac0751189 0x135c385829d0536 0x1a6c6fb466f8766) (w 0x2e84766877c8dcf 0x1bce022806e8dd3 0x3e6a3d7ccd91051 0x141a3f3c8bb00ea)) (q (w 0x8fc57c47fd881a 0x2096109816e9047 0x15da31fc2e90c7d 0x214e0128815902a) (w 0x20be4178d970019 0xcc5a187df2059 0x1f9e3f388c49197 0x15cc1a4866f1421)))) (q (q (q (w 0x19be39a87330456 0xd524a7c0591d1d 0x1c543f349d39022 0x2e8e25a905a958b) (w 0xc1403d81531615 0xb6481b4b0b8a5a 0x152c36983351e22 0x39343268687092a)) (q (w 0x2bc40eb81e3047e 0x19e42c48ac50c56 0x2fb603a87e712ae 0x19e42c38f73049d) (w 0x1254369424f92ae 0x1fbc13f8e4d0c9a 0x3bfc3a9427f8cf2 0x2846b9836115b2))) (q (q (w 0x3413281c51cee 0x15f4314862b0326 0x255c33c80832036 0x28603a87e7049e) (w 0x7ac3a9c2ff206d 0x9fc83382450142 0x18ac00b824f16e2 0x255c33c85890c52)) (q (w 0x2865f680750fce 0x22ec3f7c1931385 0x2fde00b81eb117e 0x2fdc17f8b71206d) (w 0x2fb405083530476 0x1d4314862b12ae 0x297c3c240a18fce 0x25fc73185f50766))))) (q (q (q (q (w 0x21a444f88810bae 0x2ae401e8ad1114a 0x61416c800d1e4e 0xb457c8f11043a) (w 0x393421f86870da6 0x1c4c4a28a6d1272 0x38f2452c1710cee 0x22940a980d90226)) (q (w 0x5c57881d703c6 0x2b1405086290a5a 0x75e03a862b0fce 0x3ee413f8def0489) (w 0x24e4536843f005a 0x229633b80832036 0x3d925fbc2ab0075 0xec0388051041e))) (q (q (w 0x40da107c0d701b2 0x83c17f88bb0d1e 0x406c49c8fb917ee 0xa429680170106) (w 0x26d2107c8a502a6 0x22962eb868f0fda 0x5c34786db0936 0x18a429689b58c56)) (q (w 0x194445d8bf780ea 0x18ac45f81d7041e 0x2843f380750c52 0x5c44bf88ba83af) (w 0x1d44da8628841f 0x92c22b8948936b 0x1b7436d89c3044a 0x175c34785f31b16)))) (q (q (q (w 0x22ec03a862b038e 0x194433b80ff117e 0x1d40eb87790e8e 0x22fa0ebc0a10fce) (w 0x1a3c3a94bf980ea 0x8fc11d81ea8ea7 0xd5c08a8c7298a7 0x22ec3a987ef18a6)) (q (w 0x1f9c536843f1ce6 0x18a43158017158a 0x1d45fc81d70142 0x270c3a98ae08143) (w 0x83c34780170dba 0x22ec03a86290c56 0x2fe4050865112aa 0x2fda050c7e703ae))) (q (q (w 0x1d405088bf1852 0x28bc45a41d79176 0x22f432989b50a3e 0x28445f81c31172) (w 0x22ec03a81d70c52 0x15547948f588143 0x272445283cb1bae 0x83e806839c83af)) (q (w 0x25fc49f809517c9 0x9fc83381d686af 0x5d42be858912ae 0x3cbc0eb47538106) (w 0x16244ab8753046a 0x15f445f868f1c46 0x18a404181750fce 0x141a0ebc0750c56)))))) (q (q (q (q (q (w 0x1d431481d70822 0x39dc13f8fba83af 0x5d42c489570c56 0x1f9c12786290106) (w 0x10744e1819300ea 0x18a45f688bf03ae 0x75e0508ac500ea 0x22d211ac20b1ae1)) (q (w 0x22ca127c8b3141e 0x93c435427f9962 0x75c2c185571072 0x75e0508ac50fce) (w 0x153c82587fd0b99 0x5d45d185171f72 0x15469d424f8106 0x3ee4739854f2066))) (q (q (w 0x1de43a38a6d087e 0x1f9c0eb80a1049e 0x1d4314808302ea 0x1e6c2b384e482eb) (w 0x60419e8785127e 0xacc26384c902f2 0x1a4147870b017e 0x240447088a905ea)) (q (w 0xea127c879108e 0x3ee449c833d95f2 0x13d445a441da036 0x21ac3a6889b155e) (w 0x107445f868f1392 0xa3c13f441d8bae 0x39cc41c886b1136 0x9fe389841d0672)))) (q (q (q (w 0x10fc82d84ad0825 0x20c0eb817504fe 0x18a43f38ac50142 0x524062417580ea) (w 0xeec3c88a11002a 0x34ac2728bdf1742 0x87447e80690efe 0x160c4ab857d11ba)) (q (w 0x75e42182f50aae 0xe620bac1751175 0x34ac5ef88170ff6 0x22cc17a80690efe) (w 0x9fe45f89c91072 0x244c17a90470e99 0x9fc4354399908e 0xfec2ab85831176))) (q (q (w 0x28456287e70c52 0x21da20ec07502ea 0x23823a9c879041e 0x22f21ccc1c30732) (w 0x1d4c1cc81c3041e 0xe623bcc1c30e26 0x83c48443998e26 0x70c20e87791216)) (q (w 0x1f9c03a81751562 0x318a0bac0a1158a 0x329c65b87870faa 0x1b744e48f371a26) (w 0x21bc5808659073a 0x70c43c887310ee 0x75c43a427f84fe 0x255c2be867904fe))))) (q (q (q (q (w 0x71c29e85570b06 0x11ec0e741d78ca2 0x9440a8bd0883b 0x60447083bb127e) (w 0x14f44bf8d8b0e26 0x10723bcc5b50e5e 0x1b6c4e4818108ae 0x1076347897f1b16)) (q (w 0x21ac1fd85b50ef2 0x5d4328867701fe 0x1d431487e7158a 0x31743f2834a8ef3) (w 0xeec49f83150f3e 0x3fc39788e1049e 0x17cc0c082f50cee 0x362c3898651108e))) (q (q (w 0x5d4328886b0bae 0x1d43f38ac50142 0xd5c0d2424f8ef2 0x1ffc3e883bd07b6) (w 0x943cf838f0fee 0x5e40c0824b093a 0x1b6c62289c91386 0x10744bf8d8b0dba)) (q (w 0x21ac127834b8d1e 0x19440e3867701fe 0xfec3f38ac502ea 0x93e03a862b0c52) (w 0x11ec25387e1101d 0x1b6c4e489c30496 0x107400f80210dba 0x71c2da88bf06af)))) (q (q (q (w 0x93c0e187530ca2 0x18ac1fd817503ae 0x18a43f38ac50142 0x175c1cc441d80ea) (w 0x237a1ccc1c30ea6 0x9fc2b585b714f2 0x71c1a583570db6 0x1e543fb427f8386)) (q (w 0xe3c06283bd002a 0x272417a814900ca 0x83c01088451b16 0x9fc26a834b06ae) (w 0x70c3a9841d0732 0x19440e3853d049e 0x2b14050817503ae 0x18ac31483fb0fce))) (q (q (w 0x19646088bb00ea 0x175c4bf893f0be1 0x28640187de80eb 0x15d2032c0651189) (w 0x18c49f40c58cc6 0x52e0a58bbe8293 0xad45d085ef09c5 0x5d63318a111a56)) (q (w 0x1a4c56c824b0db9 0x83e3568cd283af 0x3c54803424f80ca 0x3ffc68186470a96) (w 0x93c6f380650d5a 0x1ce039800c84ff 0x220c44d8c0f10a9 0xb8c17d83611176))))))) (q (q (q (q (q (q (w 0x48409182bf19f2 0x9fc3248fdb1b36 0x93c6f380650d5a 0x3f6c032427f8c4a) (w 0x10fc720434b9bce 0x2aec67c43578b2a 0x19246cd82bf0622 0xd2c09081231a06)) (q (w 0x194356862504fe 0x299213fc24f1bce 0x48c7338cd706fa 0xd2e1ab8029022e) (w 0x14cc1ccc0a30019 0x61c0f280d9019e 0x484091811d057e 0xc141a581e906ae))) (q (q (w 0x389401d41e59bce 0x107621f864686af 0x141c45a8ac1149d 0xd2c0f48d0307ea) (w 0x9fc31681e50a76 0x93c6f3855700ca 0x418a0f2c7151166 0x2f04105834d046a)) (q (w 0x33c401680650d5a 0x93e0f280830c5a 0x9fe356841d0059 0x19413f83cf049d) (w 0x84c4af8c14849f 0xa40138ed90c8e 0x79403286ad049e 0x347de854e849f)))) (q (q (q (w 0x2f043238fb5088e 0x7940328fdb0d5a 0x38fc67c806484ff 0x3e4c82b434b804e) (w 0x7a401481e50696 0x1924127827f004e 0x1d620f2c0650d5a 0x1bc43ac41e98d5a)) (q (w 0x79603286ad03ca 0x792127c6f103d1 0x82c32441e58e2e 0x230a13fc0650d5a) (w 0x1d9438c434b9fa2 0x1ab43ac806503ca 0x9fc1aa441d80ca 0x304407d427f883a))) (q (q (w 0x3e1482b8fa286ab 0x1943b2834a883b 0x7962ab827f03ca 0x24e42a7905b0839) (w 0x19435681e51856 0x1940f486f50106 0x9fe140803a83cb 0x226c20ecf610e69)) (q (w 0x77e1bd81de8aeb 0x796032824f03c9 0x226a127d0332005 0x393c45c462d93ae) (w 0x1bd64ad8fe51166 0x3f9c2ba47539186 0x1de646181e50e2e 0x1db43a980650eca))))) (q (q (q (q (w 0x1e460f280650eca 0x50c0a0824f0aa9 0x33e435d803b049f 0x1d4a3cac7591c4a) (w 0x37f23bcc1e50ef2 0x38943ac8cf90d76 0x7944ad85570a9e 0x2a0a3f0c0650f22)) (q (w 0x243c46988f3148a 0x1943c887950fc2 0x14b41028c8a8f2b 0x3df425d90051e0a) (w 0x79403287790f2a 0x3ff422542058f22 0x1c54564854d1c56 0x33e437186bb0e8e))) (q (q (w 0x22ca371ce250eb2 0x21ac0b882b509b6 0x2c10d8745048a 0x3c9c55c844b0e16) (w 0xec0a083810aaa 0x33e435d858712ae 0x19f43898e250eb2 0x1bac37189570e2a)) (q (w 0x8140f28ab10eb2 0x245a102c0650f22 0x9546fb44db9fca 0x1534215863d02be) (w 0x43c32b83151bf6 0x155c5108d6f0456 0x2cbc505845d1416 0x22f403287651186)))) (q (q (q (w 0x79610281e51562 0xdf471289930eb1 0x1940f2820519f2 0x8161b0875e83cb) (w 0x7a233ecb151a05 0x11144e946e38eca 0x19f481789388dd7 0x119c2aa4745888a)) (q (w 0xec21b802c8ef3 0xdf4410479181de 0x19436186468f2b 0x11d42a647e1888a) (w 0x7943f088290fcb 0x1f8603284450d86 0x148c3f3c86109e1 0x1dec3f7c579132a))) (q (q (w 0x19fc04180370c52 0x24723fec1e50fc2 0x130c50f48159df2 0x22b447188f3112e) (w 0x20860f2877a902f 0x2962421c3e51631 0x155c4ad4845802e 0x18dc34488be908f)) (q (w 0x10ac45d8873917a 0x2ac4452c8470a9a 0x10ac4ae49559e26 0x245c344839d14d2) (w 0x2ac4452891d121e 0x208425787e11e26 0x2552452c1e50c52 0x20224aec1e50fc2)))))) (q (q (q (q (q (w 0x5840d287d38fa6 0x72c1ce82c1196e 0x3bdc4a3897703ae 0x24744878917102e) (w 0x210c452868712ba 0x2ac478987fd1042 0x18a429e84790fc2 0x1f860f2862b038e)) (q (w 0x17d23feca151685 0x13c1de805f0306 0x133c06e87c50fe2 0x258c49888cb0f46) (w 0x2b6414a8a5f0346 0x17f41eb83d9176a 0x13e47989050bae 0x194402fcd9f1135))) (q (q (w 0x1fbc38b808310d6 0x22960a0876081bb 0x419a06ec99501ba 0x7760c2816f03ba) (w 0x3d438b800d06b2 0x191404187ef1c76 0x153461589950c82 0x37446148cb8af2)) (q (w 0x18ac03288211196 0x1cca06ec1e50c52 0x1b3c3b048cb8aae 0x26543f780350282) (w 0x37433f80831042 0x1f840f2862900ca 0x3c2c50f889281bb 0x242c7ec89ce92bb)))) (q (q (q (w 0x274e1158348936b 0x19942f982250db9 0x9e2522c061142b 0x54c63240a18142) (w 0x29662a785cd1026 0xdfc52c85571bb9 0x40cc283803b081a 0x18a40328517049e)) (q (w 0x155c715440d83ca 0x19bc4594a599bba 0x269c6c58d9f08ba 0x19be44d895d0cc2) (w 0x377452c803b06fe 0x35a532c7610bae 0x2992536c13d0286 0x1f840f28761081a))) (q (q (w 0x1036032882101ba 0x19be2eb866f1bb9 0x299628b8bdd0a0d 0x19141048f6b1f85) (w 0x3acc0f1800d02de 0x206401d82d91ae6 0x1fb42fe81930796 0x1b1434385d715b2)) (q (w 0x1d5c3438a650cde 0x794314862b081a 0x19441080dd0fc2 0x230c0f288bb12aa) (w 0x25c4724803a81bb 0x15320f1c26f049e 0x93e24a8f131196 0x296401d440d8d86))))) (q (q (q (q (w 0x1d743ac826f081a 0x103603281e501ba 0x192337c4451051 0x20123f0c0dd0eb2) (w 0x18e45da8cb70722 0x155c01e8a1b0c6e 0x15542a6811701f6 0x1b0c24a8f13122e)) (q (w 0x247429e803708f2 0x1fb63438905115a 0x3ae2402c5130a0d 0x362a410c75d04de) (w 0x1e8c33287f1077a 0x1c5c43e404f809e 0x68c02783650c7e 0x23cc1ec83d712c6))) (q (q (w 0x2b642fe83cb100a 0x175c48283fb176a 0x208444b84d5121e 0x1943f086870fda) (w 0x37431581c70c52 0x175c45681e5123a 0x32da027c40d121e 0x18dc16081a50fa6)) (q (w 0x391c40b81d71b22 0x125478989171dee 0x247429e84790d86 0x1a1c2fe83cb15b2) (w 0x78c3ae41a58bae 0x167c522892c83c7 0xf641eb8963177e 0x68c0f188f30986)))) (q (q (q (w 0x208444b829514be 0x2ed456c85fd034a 0x13c4718aab0d0e 0x243c45689050bae) (w 0x71c032840d123a 0x13e06e81e50c56 0x3e0480281390fdd 0x205a1b2c579132a)) (q (w 0x78c0e581a51042 0x103448785d70eb2 0x71c06e804f06ca 0x794032862b0c52) (w 0x3762228810809f 0x3e8a0d2c5df1665 0x119c2a741cb9eaa 0xd9602a8a350aaa))) (q (q (w 0x1732206c4971c91 0x38ec2a647d382a6 0x1b0c59247e19ed6 0xdc01a86ce8fdb) (w 0x125c24a90208fdf 0x208617d80b4900b 0x28fa465c2c91105 0x175c51f4955851e)) (q (w 0x22cc45d88b51437 0x21d40c1897e946b 0x67622e819c948b 0x10fc7d48f5506a9) (w 0x153c61589391c56 0x1d8439e873b1862 0xd5602780650eb2 0x2ad451acab91469)))))))) (q (q (q (q (q (q (q (w 0x1b14361873d03c6 0x13c38a871300ca 0xb40ee800c94b3 0x1d720eec0eb01ea) (w 0xec71581dd0e7e 0x153421f86410c8a 0x13c52c854f1856 0x1941aa86c50d86)) (q (w 0xe720eec1e50c56 0x22ec45f83558d12 0x2a0252cc42b117a 0x1d82532c8b51926) (w 0x299445e4ac586fe 0xb42532c8bf1166 0x28fc45a42d1806e 0xd561aa88dc95c3))) (q (q (w 0xe74475868911dd 0x2a044544b1991de 0x2cce54088be964b 0x5bc5a1c171117a) (w 0x204c00680270432 0x2be81980af05ae 0x3c2c1aa84c31631 0x2bc44d88bd155e)) (q (w 0x2ac43148ac51ffa 0x21ac38981e503ba 0x153c3b08e2b0e2a 0x1d6439e854d0856) (w 0x112a057c065009e 0x1540148e4b07c2 0xb4451a90331026 0x38ac2a7854d015e)))) (q (q (q (w 0x1c543ac87610e7a 0x77402780650e26 0x91202ac1e50c52 0x1b3c13482631686) (w 0x78c20687410e86 0x2abc43c40af92ae 0x1ba43e241e39e16 0x2a04329815d148a)) (q (w 0x21d44378ad90766 0x226c45e81e314ca 0x2bc20b87151562 0x155c2c18957043a) (w 0x71c0ee804f00ca 0x15434381e50c56 0x22f41ce88be809f 0x13c2a680af8856))) (q (q (w 0x7940ee80550d0e 0x1566e5875c809f 0x15f43b3854d092a 0x125422541dd995a) (w 0x21ac531883883c7 0x13c46042d79166 0x5260358148809f 0xd562a68e450aa9)) (q (w 0x1d643ae840d1b95 0xa5454188848c53 0x28d64b988bc8f8b 0x29162bd84370a99) (w 0x2996467869911a9 0x14242838d8106a9 0xee42774b198a32 0x22f41dc8b2e89df))))) (q (q (q (q (w 0x303a597c8b11166 0x2cba175c36705d6 0x2cbe461804f0c42 0x2cba5a1c3b91659) (w 0x3e32597c04f0e1e 0x2cbc4ee86230e22 0x5a40064b2f809e 0x20e4175888282d3)) (q (w 0x2e8e388804e85d7 0x130c2eb8aaf1bd5 0x2c6444d88b3116a 0x1c3c0278621165e) (w 0x2312597c8bb009e 0x22725dac8bf18d6 0x23525f6c8a11506 0x12fa5fbc8e50772))) (q (q (w 0x24625fcc48d08c6 0x1a12607c1c30d12 0x2ed44614c1588ea 0x234c54188f2976b) (w 0x15346c08f3e9853 0x70c4e34c458a9e 0x303c4e34c53923e 0x198420e4c0f98a6)) (q (w 0x317645f889b18a7 0x373c75c4c6d9186 0x31ce3ae8c6f9b9a 0x2cbe5d18b2f18d9) (w 0x22c25d1cc53117d 0x2d6c5284c5387aa 0x78c2aa4c6d91aa 0x1c345974c8b8012)))) (q (q (q (w 0x2e04446404f809e 0x2cbe483885d11fe 0x231459b89bd1169 0xd2a59bc89b1172) (w 0x2a3441c4c938aae 0x44c0404a8d9162 0x1a1c70d408180a6 0xee454184010be2)) (q (w 0x395445e41138bae 0x15a41a544019162 0x22e446187111166 0x2a467098a909937) (w 0x2eb25dacbb51175 0x400c2aa4ca78dea 0x147401d81410286 0x22cc2b48fd09963))) (q (q (w 0xb9c41c4ced9172 0x3f547128aba99e3 0x1eb44584d3b8ee2 0x20fa3d6c8b51072) (w 0x22c241fc83b0226 0x22ec45988b50226 0x1dc439685190a56 0xf5450c4113809e)) (q (w 0x235447a884d1132 0x44c64d484d96b6 0xbc61788d288227 0x25bc34387c51435) (w 0xc1c17588508f8b 0x213450d8ab9052a 0x14ac29787c505d7 0x326c08988b3116a)))))) (q (q (q (q (q (w 0x12ec507883e860f 0x4f42e785d30aae 0x25bc35d8deb0706 0x1b523e2c7711faa) (w 0x31f438187010cea 0x3dac0aa8037006a 0x12ec2e985cb023a 0x1f1417586d58ee2)) (q (w 0xe847a642eb809e 0x172c0668c85084e 0x1f163b884bb13ea 0xc2441fcab90e15) (w 0x175c45984c305d6 0x326c0898307116a 0x21aa175c89b1176 0xbf418188b30f5a))) (q (q (w 0x44c1758c9b0a56 0x34ec36a87ac85fb 0x22cc02782fd1bd6 0x44c17583031936) (w 0x47409d815485d7 0xbf63e285d30b96 0x14642848b190976 0x326c3b8804f05d6)) (q (w 0x1c4462e41138226 0x1f1436a41138226 0xbae3b8852b0e5a 0x1cb2089c1131185) (w 0xbf63b884bb05fa 0x225c4328f5b1305 0xc261688760860f 0x1b56297830b0e59)))) (q (q (q (w 0x11523e2c4cf1451 0x21363ea8bdf03f6 0x1d7471286bb1961 0x2cbc47e48d58eb2) (w 0x27d63298a2c9307 0x286645c88bd1162 0x1474284903d0a0d 0x2c661e58d0e9453)) (q (w 0x2cbe2848e090a1d 0x44a62ecab10e15 0x1047d541138e1a 0x1a6c0d18f0c98fb) (w 0x13f42cd84348d37 0x67c2ff439f873e 0x44c460419f8d26 0x24b40cf877c886b))) (q (q (w 0x353a64dc94b1422 0x114465b4d0f8486 0x34a638b886a996f 0x3c9a221c0390885) (w 0x11448294d3b853e 0x353e0de8bda88a3 0x141a6b9cf4b1855 0xa3c7c34d878a22)) (q (w 0x5ce2f181729b37 0x33920efc6c503bd 0x185c4f74ce58992 0x37be1bc8e5693df) (w 0x25ea0cfc5e3033d 0x190c4a8497b9b82 0x2a5e1f78a9692a3 0x3ea24d1c5af1345))))) (q (q (q (q (w 0x3e470e47ed8fda 0x1865ef80609bef 0x36f20bac66502e9 0xa4c6724e098d7a) (w 0x32262da8c8899cb 0x34f23f6c0f50fd9 0x31446aa4d3d802e 0x1e6634f87989aab)) (q (w 0x384e332818112fd 0x2c72035c06b09c1 0x1d258ec52d0976 0x1a244fa4e1b97a2) (w 0x2b1e56386fa93eb 0x14ac63d4e1d8e02 0x38be17f8eb698f7 0x38e61ce86590861))) (q (q (w 0x231271dcee70e65 0x97c0e24e3d96f6 0x1d720e2c1f503e2 0x1da42328e3f9e2a) (w 0x10d4720c7691c4a 0x111c8144e458e36 0x112c00582169c93 0xcd40908df71c92)) (q (w 0x119c5958de70b2a 0xd407b854f0aaa 0x39f459582aa9c93 0xaae7ff8675162a) (w 0x22ec45c8fe11179 0xec15583c49cab 0x1c6c21a8e49118a 0x19f21e2c70d1c8a)))) (q (q (q (w 0x231233ec4451dc2 0x1c6c21a867d1caa 0xf1645a8e45078a 0x1d341b086871689) (w 0x379c60a4e458ea2 0x230c1e28de09cab 0x395e196864a878b 0x15342aa8de7182a)) (q (w 0x305667f84450d86 0x8440ef84470c9d 0x111c7a341df8d8a 0x3fac01a87951cc7) (w 0x3e466b479581ee 0xdf43ca41df83be 0xf12735c03b19af 0xf5454543c58e1a))) (q (q (w 0x39ee1be875c9cef 0x742747ced301a9 0x1e3c508801302f6 0x5ee1eb8f708027) (w 0xcca74bcc79042d 0x375480d4eb38a96 0xf1638883c49d6f 0x1e12766c1df1cd5)) (q (w 0x3f9c46142998532 0x3b6e22285529db3 0xfd2759ceb305a5 0x28c07c850b1342) (w 0x111441186d29dc3 0x40646ac86490322 0x208e1e28a290426 0x30aa770cee10019))))))) (q (q (q (q (q (q (w 0x27aa75bceb71caa 0x11fc6ac49eb8152 0x3b9e72a8c4488ff 0x3adc77089eb08fe) (w 0x1cbc1e285210616 0xfd428349eb975a 0x3b8600680f91342 0x3ada121c24306bd)) (q (w 0x39646b84eb78e5e 0x1c8c75381c515e2 0x402c07c89a10e4e 0x39f272cc00d1dc2) (w 0x311410981ad1e5e 0x3bc61e2847f1caa 0x20bc0d68375050d 0x1b4c13181f2905f))) (q (q (w 0x35643248169088a 0x3b9c10980072032 0x3bc43938723105e 0x27ac00d8eb71cb2) (w 0x20be5d6872f078a 0xcf65958e550679 0x3e44d0895f1c92 0x372472480b293d7)) (q (w 0xc044f58e598a12 0x20bc28e8af515ce 0x2eb43978777078a 0x3b9e75b8bac905f) (w 0x1f22778c2410321 0x3b9c770847f1caa 0x11fe5d6872f078a 0x268462280ad0679)))) (q (q (q (w 0xfd475383c501f2 0x1cbc80580f91342 0x1b4a19ecbad1d6e 0x192416c844504de) (w 0x1b4e1098cdb1ab2 0x111466dc9510075 0x39542a7854d01ee 0x6446f38c449ab3)) (q (w 0xf146ac90190da6 0x3adc19e800d0e4e 0x20bc5d6872f08fe 0x153c0588cda867b) (w 0x39542848dc90a9a 0x11fe1e2851d1046 0x2be411fc23f0321 0x25442a746d3a032))) (q (q (w 0xec3698e550a9a 0x14246e48e59014e 0x3b9c006847f13d6 0xf1419e851d13d6) (w 0x1c444178bad0e5e 0x11fe6328554867b 0x1b4e2838509074a 0x208e44886531125)) (q (w 0x2212417ca19117d 0x223c446889313ea 0x2e0445e49519122 0x231444188bb10aa) (w 0x27d61ba8dd293d7 0x2b9a145c23b0515 0xa2c1384a198602 0xec10681b7065e))))) (q (q (q (q (w 0x28a41f280b11d4e 0x3c9450c85070a12 0x1c343bb86cb078a 0xd9472c4271867a) (w 0x1c44145c5091b92 0x9c43bb83c515ea 0x1b2e19e870d1e4a 0x1dde2aa8ded0a9d)) (q (w 0x1b2c4f54a1998ca 0x3c92138c33d04e2 0xcf438682710a3a 0x243a138c113078a) (w 0x11ac260433d936a 0x11fa212c427084a 0x11ae28385091b02 0x142436983e51431))) (q (q (w 0x100446146cb8a0e 0x1b4e2b4895a8803 0xea4dac98111a5 0x2b9e33e8a199c92) (w 0xddc4db80f91e31 0x2cbc16d81ad0aaa 0x2cbe1808a430a1e 0x2b9a0e2c18f0389)) (q (w 0x22ea573c70d0556 0x1c3457388b30802 0x3cfc2aa440184e2 0x1cd432b84da95cf) (w 0x1c442004b818e6e 0x3116058803a8803 0xc0459789f51b92 0x372450c4b2f8a3a)))) (q (q (q (w 0x1c4438682ab8556 0xf1413884010a3a 0x336e32b88769433 0x3414081ab1b75) (w 0x39241f080a30076 0x372428385090616 0x1c3428e87110516 0x9c42008a19165e)) (q (w 0xbc4469428b878a 0x238c425887d10ca 0x21ac1468b4e9433 0x2cbe441883910aa) (w 0x1c0c37c82630509 0x85610a83348e07 0x3f7c5788df90321 0x28a46e48e491d4e))) (q (q (w 0xa2c388870d0a3a 0x22ca514c401078a 0xaac46189830da6 0x100428e828b04e2) (w 0x28a43868711078a 0xa040d881f284e3 0x9c613881128517 0x21f2155c2e714c5)) (q (w 0x100643a887f1c1e 0x392228ec49515cd 0x1e543f74983806e 0x1e5601b896106fa) (w 0xde44b8851d1961 0x1c7c3ac875d06f6 0x1476386897b0f2a 0x1da446a8f7b0eb9)))))) (q (q (q (q (q (w 0x1c34388851d1306 0x9c61e282710226 0xddc63c8f6b0a9d 0xdc73143c581ee) (w 0x3fac006451d806a 0x1e5628e80f72016 0xb4a46acf991175 0x111c6158f6b1a1e)) (q (w 0x83410187ca85a7 0x41342a747cb92be 0x90c19a497b8ba2 0x3c47fa4a29846e) (w 0x36e419b832f03de 0x298e01a803904d2 0x404a578c2431bb5 0x8ec1974b4f9ed6))) (q (q (w 0x22c2658c2850462 0x356645d88b51506 0x25ee4bd852f0b95 0x326ddcc6d11c9) (w 0x29947fb4dd39bee 0x4132532c8cd1192 0x23544624ded8a5e 0x383e2ef86389bf3)) (q (w 0x248c2e489c7121d 0x235460789109cb3 0x2c543254c0f9cb2 0x37e45d64e599cda) (w 0x5c1858f0e9cc7 0xac2bd8e7c9d6f 0x3fd480c800c9cfb 0x3c473382d30486)))) (q (q (q (w 0xb4e73e90092016 0x27d2770c493083d 0x27a44624ee78602 0x82c33a86491def) (w 0xec3ca87e106c2 0x188c36a467d8cfa 0x3ffc33e4ef98ee2 0x1c341388a550cea)) (q (w 0x349c16d467d9cc6 0xa0c4fb4effa012 0x27de2a785551ed6 0xf2414188050e01) (w 0x290c2bd8f6b035a 0x3e48268d270ba2 0xbac01d84b313ee 0x1dc43118ee71df2))) (q (q (w 0x201613883c51cc6 0x2ac44718f5b1369 0x299427788b2936b 0x64c3868711136a) (w 0xec1ba830305b2 0x201433e8271078a 0x6dc1e4902089df 0x173c17084b90a96)) (q (w 0x413469387270ba6 0x1dc41fb84ef1dfe 0xdd480590091cc6 0x1c3413883c50076) (w 0xbae31082ea836f 0x3a6a1e2cf331ab1 0x1dc42a68e11092a 0x36ea1e4c4b30072))))) (q (q (q (q (w 0x6dc1e48557078a 0x398c175867d100a 0x2bc434141b784e2 0xa0453186fb08de) (w 0x7d41208b228793 0x174c7b587270506 0xf2401d84b312f6 0x402407b80f1209a)) (q (w 0x188c3b887110e1a 0xa0470543c99df2 0x41341c58ed50b9e 0x188c3b8854f01ee) (w 0x3dc76a43f79df2 0x90c11b81ef066a 0x356434386fb0482 0xfdc2bf8f6b0506))) (q (q (w 0x188c77c801b0792 0x1c3433e87710e22 0x6dc1388e6305d6 0x6de33e81b713d6) (w 0xf2c38882d3181d 0x230a11bc70d1c02 0xf2678982eb8e66 0x1c3411b89711022)) (q (w 0x14643e48f6b0aae 0x38046c0855501ee 0x17f211bc271036e 0x1cdc48789230b92) (w 0xec1ba832f0672 0x39642e98ab10966 0x2fcc0aa82370ee2 0x15fc2ab83cb0e1a)))) (q (q (q (w 0x14643e48f6b1fa6 0x38046c0855501ee 0xb4a11bc271036e 0x155407b8c0f0f5e) (w 0x3be472c89ea85a7 0x3dc11b846b05a6 0x15fc7b585551fa6 0x1c343e48d810af6)) (q (w 0x38041e585190e22 0xbf211bc1b704e2 0x142411b8e630c42 0x10d413881b70a32) (w 0x1a1c6ac41b78e36 0x1dac6e08759046f 0x22fa169c1b704e2 0x3adc45d88551b2a))) (q (q (w 0x155407c8ed3209a 0x25a425784950ba6 0xde46e082d30a56 0x44c7ea876b0eb2) (w 0x2eb43888deb04e2 0x6dc0898e41036e 0x183424b860e8227 0x1254249860a836f)) (q (w 0x183c6dc860a85a7 0xfde54588ce85fb 0x162433b820b1d65 0x13be2c38e7312ae) (w 0x31b22e4cb2f1165 0x2342311c3f70d16 0x188e31188ef1b3a 0x239433ec68b11bd))))))))) (q (q (q (q (q (q (q (q (w 0x3caa311c62311c2 0x306c5a247af8da2 0x1e54615800d100b 0x183a4bdd00b0226) (w 0x1b424dac61d0366 0x27ae307860b04da 0x17224fbc7951fc5 0x1c9400e86271ac6)) (q (w 0x27ac4da8a438e46 0x3fd40dc800d074a 0x153401d87cb065e 0x55c805811312f6) (w 0x1c44724900901e2 0x290c30649b58e1a 0xec13282691c6e 0x44c4da8b2b065e))) (q (q (w 0x392480480f102ae 0x37ca4dac70d0e22 0xf8c006832f1fea 0x25ec01d89eb0f96) (w 0x1c343888e492016 0x26d430d900901e2 0x8346a2497b8226 0x27dc197803b13d6)) (q (w 0x186c4bd8e551656 0x1c448058e49136a 0x355a4bdc1130e1a 0x28f41c382d9092a) (w 0xb642e449b58376 0x3ff42a64a4381b2 0x233a532c039006e 0x13bc72a4af19796)))) (q (q (q (w 0x746b244ef963e 0x25d44da87230b92 0x1534006849305a6 0x1c34805811314ca) (w 0x3c40ab871115e6 0x17264bd80372012 0x1c8c392801d1485 0x85c0b681b70c3a)) (q (w 0x13bc6f38b2b065e 0x3c457981570b92 0x44c38687112012 0x13be4bd8039006e) (w 0x172645e8653117d 0x186c4dac2d30a99 0x290e4bd811309de 0x14c2591cdd507bd))) (q (q (w 0x2c8c005897513fe 0x1244521870d2016 0x13bc30d83e713e6 0x25ec01c80370226) (w 0x14c67fa81b889df 0x30ac21f800d1cce 0x3c407b854d12be 0x1c8c4f549758a9e)) (q (w 0x3fd40dc8ead0a0e 0x25d401d87cb065e 0x1c4438680f101ee 0x324bac95f0a9e) (w 0x299424a8f3f147a 0x15342a7897507e2 0x3c5c6a1497592be 0x3ab41d384670b2a))))) (q (q (q (q (w 0x22a4bdcde7001a 0x25ec3888e491656 0x37544ba8e5513ee 0x44c277870d2016) (w 0x2cc3918a3a8117 0x141c287897b0a42 0x22c01b83f1163e 0x1c348058e551baa)) (q (w 0x22e08984ef12ea 0x24ca277cefb1239 0x346ea893387da 0xfdc48949758226) (w 0x2cac19943f791fe 0x36e410b80f70e22 0x1854307860b0d6e 0xcce3868de70226))) (q (q (w 0x2c5400680f1132d 0xbf2307d00b13ee 0x15342a780f7180e 0x11d423686fc92f7) (w 0x3c4306859504be 0xe947a385550d6e 0x183c006897b0666 0x1c3480581130c2a)) (q (w 0x11b607b90088667 0xcce1998a030076 0x90a23ac1130c2a 0x18546588acb0e22) (w 0x5b4576833701e2 0x182c1f6800d035e 0xe435a81b713e6 0x44c30a8475006e)))) (q (q (q (w 0x90e045870d2016 0x185412189e70665 0x184a045c1130116 0x9bc368424384d6) (w 0x26dc4b8860c8667 0x1c444c1447585fa 0x22c089860f88ea 0x4846e946d18e1a)) (q (w 0x111c72a85951e22 0x22c2aa854f08ce 0x39544a249838e1a 0x3e4196800d1856) (w 0x260e386808b1306 0x12641d282430f5d 0x119c6f38b2b0896 0xccc38685550a9e))) (q (q (w 0x1c4404586d11306 0x188c41742438226 0xf2c75685571172 0x3466a86132026) (w 0x3e4195803b136e 0x1c440c6824301ee 0x19fc04583330c3a 0x44c368861b1306)) (q (w 0x1c44724418d8e1a 0x6e47788bb88487 0x44c38882430076 0x1b4430e818d0e1a) (w 0x379c51b43338226 0x90c0dc81910056 0xccc00581130e22 0x44c368861d031a)))))) (q (q (q (q (q (w 0x1de453b418d8e1a 0x111472a854c8487 0x2cac24c4333963e 0x25d407c895f1bce) (w 0xe401b838b0666 0x22c0c6870d0e22 0x81c19a43338226 0x12542498a3c88cf)) (q (w 0x379c1968d848933 0x188e388854d0aaa 0x188a368c6bf12f1 0x6ec24c81b70c3a) (w 0xdc04581130716 0x1c34199818d0072 0xcce22286d0831b 0x165410b81231ae1))) (q (q (w 0x185430746239bce 0x634386808b0226 0x15541f68f288c1f 0x183c35a82d30c16) (w 0x1b46089818d0c2a 0x6da3bcc0291651 0x280c30780371ce2 0x63430a808b0da2)) (q (w 0x90c4af408b8226 0x1d3c462418d81f2 0x183e77b89528487 0x1e540068361046a) (w 0x2954013820b0a3a 0x20a2368c08b0e1a 0x34223803b0d82 0x1b4423a900b0f5f)))) (q (q (q (w 0x22c38681131cfa 0x1c7429785d28da3 0x346fb813d010a 0x1c3401a851d0f2a) (w 0x147652a80270e22 0x8d401d8d0f1771 0x12fc28e87af12be 0x22c3868e7d14aa)) (q (w 0x8d608986d10c36 0x6e228ecc3d0691 0x1b463ca89f70482 0x11d407b860f0669) (w 0x295401386d106c2 0x84c045870d0226 0x1e54402460f846a 0x6e41208bb88da3))) (q (q (w 0x1c8c729813d0076 0x1c343688a550e3a 0x44c11a860f0c36 0x27ec42b42358116) (w 0x22fc45a8d9d119e 0x1a2c467460f9166 0x183c6f546d191a2 0xc2c00d47af8366)) (q (w 0x183c1318a6303da 0x18343888ff51bd6 0x15fc2ab832f0226 0x22c3868f6b0406) (w 0x3d1c01a84750f5e 0x25ec1d283e30aae 0x27ac0c68ead001a 0xea3d7c2350226))))) (q (q (q (q (w 0x233e1ba8805827a 0x183a468c6271d85 0x18746f58e110aae 0x1c443bc84bf046a) (w 0x44c30d808b0e1a 0x233c46890088c1f 0x402410a8804919f 0x2bcc747904c900b)) (q (w 0x1c9472988cf100a 0x74045871d0e46 0x44c388861b0c3a 0x3802307c7af0c1e) (w 0x63430787239d5a 0x183e04582350226 0x15542bf80f70a61 0x2c3bc844b0a9a))) (q (q (w 0x1c443868475065e 0x1ddc07b803b041a 0x35bc57845318016 0x38442ab82ea8e4b) (w 0x186c0c8802b097e 0x3dc0dc85310c3a 0x44c3888f130eee 0x2c045870d046a)) (q (w 0x19d432441918c1e 0x1aac52a82358416 0x12fe1b0824285d7 0x1adc01d80f72012) (w 0x8ec68786fb0d0e 0x25ec0068b4f0ee2 0x185404582eb031a 0xcc2298c1130322)))) (q (q (q (w 0xbf434380f7097e 0x44c0c886150c16 0x11d419744bf8a62 0x80e30a80350406) (w 0x80c7a383a5097d 0x6340068b4f0a62 0x22c089819105d6 0xec07b87768407)) (q (w 0x80c0058a03097f 0x44c0c8861505d6 0x3dac2a641918116 0x37622286bf01ba) (w 0x1764101c28d147d 0xf262ab83c885d7 0x64406e82d30a9a 0x14c6045870d0226))) (q (q (w 0x3802307c17f10ad 0x3741e4477987e2 0x644089808b0e1a 0x15342468e1081bb) (w 0x644045853101ba 0xf2633e88e081bb 0x17442e58ded0aa1 0x1c0437c823d1ed6)) (q (w 0x1dc435a84b305a6 0x44c0c880dd0c2a 0x9a4306408b8116 0x97c30640dd84ca) (w 0x3a5c19b419184c6 0x98e1fb88de84bf 0xea1fbc6d31171 0x26ec4b445319406))))))) (q (q (q (q (q (q (w 0x44c33ec76b1faa 0xfb430546d38116 0x379401d47af8d8e 0x44c00687af08ea) (w 0x1ccc50c47af8116 0x1c842a68f0f0aae 0x26ec789801d0e3e 0x27cc3b1833305a6)) (q (w 0xfc405b81b7035e 0x44c04586c70c16 0x22c2199c7af0076 0x157446947af94a2) (w 0xcce3888332900b 0x188a42bc37b1bc9 0x1b1c22284370ec6 0x3e44af803b0aaa))) (q (q (w 0x44c0458857000e 0x24cc3b18dd48c47 0x22c08986c7001a 0x44c04588570076) (w 0x26ea467c6d30c46 0x188c199803b0e3a 0x1b4c045811310ae 0xfcc3648b3e8667)) (q (w 0x1d6a311c00b0076 0x37c46d2860d0e56 0xccc46783790376 0xd5a199c08b0226) (w 0x22c199876908ca 0xdf401a825e8667 0xdf4236435781ee 0x193a199c08b0666)))) (q (q (q (w 0x111c63444658d82 0xb4c1d282fc8da7 0xc046df8ad485fb 0x1afc337472b836a) (w 0x233e3608d468eb7 0x3872468c2d30aa9 0x1b0c4b4427f84fe 0x25d667f803a92a7)) (q (w 0xb441c189b71b85 0x25ee36186ea85a3 0x324c1cd2705c1 0x265e6348ffd0932) (w 0x2ada10dc21b1e59 0x1acc4b749f79376 0xc26363830893ff 0x1ddc2aa83a50c15))) (q (q (w 0x204a501c7610282 0xd5422587770052 0x1b1c3bd8ab69433 0xea51bc70f1556) (w 0x28f62a680f705a6 0x215c51b85830a9e 0x15e451e8994946f 0x170401d4a3d90ae)) (q (w 0x215c67b83790d8e 0x28de51e8a368b83 0xdf401d8f7d1369 0x28dc3598a870ec2) (w 0x160c3bd49b590ae 0x28f6389877a946f 0x39ec07b8a370a9d 0x215c38789330076))))) (q (q (q (q (w 0x1b1c311800c9487 0x257c07b87131556 0x12fa52ac70f0a9e 0x29542c18aab0d8e) (w 0x12fe38788571486 0x188c0d786c7198d 0x257c07b8ffd001a 0x12fc2bc89950a9a)) (q (w 0x26d4387862f10ae 0x311c524867e897f 0x12fe4da84bf0106 0x3a9401681691cfd) (w 0x3ff401d8493086e 0x257c078832b065a 0xea0b4c54d0a9e 0x2c6c6d546239266))) (q (q (w 0x358c4ad889711e6 0x1c5c273886b061a 0x170430c801d09aa 0x16140ab855706c2) (w 0x1db43878a8702d2 0x26d467c837d0eb2 0x5a625f86b310ae 0x77c3758f1515d1)) (q (w 0x5a60b484bf8d7a 0x1b6a02fc05f1185 0x3e5c45146eb8ca6 0x229c6ef8b249267) (w 0x28f43ac49b59b3e 0x290e38786c9147b 0x3c4c5bf85d90c6d 0x1c4c02f8d289493)))) (q (q (q (w 0x6d4663803a94ab 0x15343b081410706 0xe7448b4a638a9e 0x1a1c51a8a77923a) (w 0x1c4c7898a54946b 0x1b245554a5582d2 0x241451688d29597 0x2bc63438733123a)) (q (w 0x1cc44eb8a21114d 0x21ac7ba805f1186 0x153c38b80db1637 0x332a591c3610e26) (w 0x1ddc2aa800b074a 0x2c9601b81410702 0x86e00383590435 0x1c4c67c8f7d1645))) (q (q (w 0x11d252ac16914aa 0x1534169854f0282 0x1a1c3598a489647 0x10ac3898b230ec2) (w 0x1dea594ca550a9a 0x280a595c7590e1e 0xc2423a4a03806e 0x160c7be4b3f8ec2)) (q (w 0x1db451a4b299652 0x10ac591875d0ec2 0x2ca42bc87130a9a 0x290c6fe4a5594aa) (w 0x2ca657489390a9e 0x1af43ac870f146d 0x6fa594cb29146f 0xe0432490250412)))))) (q (q (q (q (q (w 0x9ac30c86f10282 0xfcc699860b136e 0x1d646b98b290e8a 0x295435e816915d2) (w 0xfcc4db8d3282d3 0x24e46158ae90282 0x29540b48579132a 0xec3638aaa82d3)) (q (w 0x215c07b871314ab 0xea5a7c54f0e1e 0x298c36386051f8a 0x5a42a78b4f1486) (w 0x2aaa302c70f0c5e 0x290e789855715e2 0x181638786050b06 0x2864531c9690ec1))) (q (q (w 0x4fc1f883ef12fa 0x25f64cc89951b0e 0x2bc650184750ec1 0x2bc45a7c3f10c15) (w 0x18160b4897d0c0a 0x153421587131491 0x1814343816912fa 0x5a44be8a428c0b)) (q (w 0x181630285830e1e 0x21924bec0f50eed 0x153a432c87d193a 0x141c28a8c6509ce) (w 0x258401d83f10a1e 0x5a435988570b82 0x18b446145c18c0a 0x36c38b862d90d6)))) (q (q (q (w 0x1d84521c3610a9e 0x181438985c10d66 0x286427385089493 0x1d844db861307de) (w 0xc2474f899695e3 0x2924578803907e2 0x5a42e086050d66 0x280c30c8b248b83)) (q (w 0x1acc3b085c1006a 0x50c3f345c18c0a 0x15e44cc89950a22 0x12fc6b983c31652) (w 0x5a62e0816915d2 0x10fc0a086f10395 0x1af42a6854f1646 0xf0e3a28ae91ae6))) (q (q (w 0x155c302c7170695 0x5a437184bf0786 0x276c0b4c5c1152a 0x7d412086fc8787) (w 0xacc66d44bf8506 0x19b43c545c19252 0x14e405c806f0f66 0x164086804509e2)) (q (w 0x3f4423087310b82 0x135455c85750e16 0x1d6229cc7171562 0x1c3c389877b00aa) (w 0x1d8202ac03902d2 0x17a2e0c6bb06f6 0x265e37e87e78ca2 0x17043b0826110d6))))) (q (q (q (q (w 0x153401c88630e2e 0x5a438781e50e26 0x28f202ac0550d76 0x143c09f803b092a) (w 0x36042a7870f0786 0x280e02a81690a9a 0x25cc31e810f0dcd 0x4074373ca210cae)) (q (w 0x230c7ba819d1176 0x234a524c9291562 0x234e48788f31e3a 0x3bf4399856d0dcd) (w 0x234c45d8ab10c02 0x19440b781931172 0x29241418185048a 0x1104016815b043a))) (q (q (w 0xcac196803b086e 0x3a0c67b876106c2 0x257c18a81690856 0x1542a780f701e2) (w 0x280c38987170a9a 0x22ec29c8c288dcf 0xb840c985fe8a73 0xec45d813f0a72)) (q (w 0x153c3b086870d72 0x1b9c558871300aa 0x1560b4870f1406 0x1c5c02a83611635) (w 0x1c4c373854f01b6 0x290a02ac54d188e 0x3194741876119ee 0x1f242878515027e)))) (q (q (q (w 0x3604501871300aa 0x1560b4854d0a9e 0x31e435d86b91d85 0x8ec6b8451599ee) (w 0x155424686fd0462 0x14e607c818d1916 0x7d2373cc2100a9 0x1b9a0c4c2830312)) (q (w 0x145202ac055108e 0x1c3c46041f586f2 0x149c278405580aa 0x1744293904c8a2b) (w 0x1db44ca85791e0a 0x1b9e3f788a48a4f 0x1aec7fe81410eb9 0x12e4259844b0eb2))) (q (q (w 0x26541e1876d0a4e 0x361c02a85790a9a 0x1542bc854d1b02 0xbec16d405582d2) (w 0xec3288f108787 0x8c437e45278aea 0x1b1451e42318c96 0x211e38780550f93)) (q (w 0x3b32452c7131655 0x15438988a50d86 0x1547ae88a491a7 0x2a0c6d94847908e) (w 0x1a1c5c9889b083a 0x5a446988a51176 0xfd42874a039162 0x280c3ae8d730286)))))))) (q (q (q (q (q (q (w 0x1dec45286c3108e 0x1c4c02a81690e1e 0x1a1c555484791a6 0x211e38b884691a7) (w 0x77c4bd87131cd5 0x298a51ec0551407 0x290e02a86ad12f6 0x15442386e31185)) (q (w 0x1ab429387609493 0x1544238a491486 0x149c80b89388a4f 0x292402a88471486) (w 0x504649854e8a4f 0x211c52185270dc6 0x2c547c2452780aa 0x15342a7843f01d6))) (q (q (w 0x149c3b04a439856 0x1c5c02a88470d5a 0x21ac3f381ca8a4f 0x30ac21f89390397) (w 0x15344ca8a3d00aa 0x278429387130af2 0x149c2bc80551272 0x30a448747e78e2e)) (q (w 0x1fa44938372908f 0x118412987c71f7e 0x367c6cd89d71f56 0xdce7b0828f14de) (w 0x2fb41b98de90839 0x1d8434388471f5a 0x18c426a87490a7a 0x50409280db0b6a)))) (q (q (q (w 0x56c66b87e1043a 0x1c4c61580f5001a 0x26543f38169103a 0x149c02a85791272) (w 0x154293820f0e2e 0x21f202ac70f1182 0x5a643b887915fe 0x247448786890dd5)) (q (w 0x10763158d5086e7 0x149e40a8ebb10f9 0x1e6c1a0834510d1 0x3cf479089330ade) (w 0xef43f887f50a4e 0x3c4c77a870b0726 0x108400b862a8fc3 0x285c433462b883e))) (q (q (w 0x2ae44da88711066 0x3eb448747e79692 0x133c25187e08fd3 0x247448288f306e6) (w 0xdce558870b122e 0x115e22e84570b75 0x22b443e828f06e5 0x29da1b9cf130e66)) (q (w 0x1f8678986371f4e 0xea240c481196d 0x372c748481d90ae 0x1c4c5558495103a) (w 0x1c3c2a6854f01ee 0x243c42290109067 0x21165588f1310ca 0xe42608f130e66))))) (q (q (q (q (w 0x155c2c085830a52 0x1b6a423c0551066 0x1a2478988450936 0x211648e890f122e) (w 0x124624b84910c55 0xf6c267805b1a5d 0x1fc43fc85270f46 0x128c808838f077a)) (q (w 0x1b6c50e81a3093a 0x225c344883515b2 0x241443e884b121e 0x1ccc7898917123a) (w 0x149e1bc8e908947 0x18ae1be80f718f1 0x1b3a3f8c6c71039 0x18ac3f88491108e))) (q (q (w 0x1c3c2c18aab1cba 0x15441984e709d2 0x155c1fd84d50946 0x397431587f11e26) (w 0x15441985831556 0x20cc2c185270e1e 0x155c50444918e1e 0x1b1c01d80f70a9e)) (q (w 0x248448d88571556 0x1a246fd44a38e1e 0x2484251890d0fe3 0x124448a891b0e26) (w 0x1f2c67344918e1e 0x1f2e0f18aaa8947 0x1242419c37b1bb5 0x10ec00644918e2e)))) (q (q (q (w 0xb4075803a906b 0x1f821efc3df106a 0x25cc15748359f42 0x1d8434388351e42) (w 0x10ac01480fb0282 0x12442a6854f0e26 0x64c3f38a38855f 0xb4c30985290c3e)) (q (w 0x78c27884930932 0x2c15789250896 0x3c4c2a6849107be 0x1c3c2a787131596) (w 0x1e420f1c055153e 0x2b2c2a681e301ea 0x78e387854f0e26 0x1c3c38981411d21))) (q (q (w 0x188c3e542af8a9e 0x2b2c0f1802b055e 0x78e389854d0e1e 0x78c55888d30fc1) (w 0x153421584910e1e 0x1c3c389887b0e26 0x3d2474841e38922 0x78c24885830e1e)) (q (w 0xabc07a8a54855f 0x1c3c0f185831596 0x3c4c3998a76855f 0x1c3c2ab8aab0d0e) (w 0x155421581e30b06 0x14241b942af855e 0xfec26a835509ce 0x160c2ab849100aa)))))) (q (q (q (q (q (w 0x1dda24cc2af03c6 0xdca3c8c493074a 0x152c3c8841f0a26 0xabc02784991bae) (w 0x124402a83fb09aa 0x78e0f185830aae 0x3e4433f80830c15 0x78c55684930e26)) (q (w 0x78c1d48fa50a9a 0x1c5c0f184e90e26 0x215c21b803a83c7 0x17340638420855f) (w 0x112c25783e7018f 0x153442b8623055e 0x15e4278871700fe 0x265407b80550a46))) (q (q (w 0x12bc24980c6855f 0xec56e8e42818f 0x3dc1578f13108a 0x1c5c03f80c70e26) (w 0x148c2a684f1132a 0x31e02a81e30af2 0x21840a08a350ec1 0x265429184f1018e)) (q (w 0x153421580550e26 0x17ca063c1e30af2 0xcb4195824502e2 0x9165588f130cfe) (w 0x3e7c122821b01f5 0x1c5c00b828905a6 0x109c0888155005a 0xe425784930b9a)))) (q (q (q (w 0xf045568083006e 0x1c4c2a6867f018e 0x78c2bc8523132a 0x111c204408380aa) (w 0xa401388290d0a 0x13c1fc841e818f 0x3b344098b290a12 0x24e429484f100fa)) (q (w 0x15346eb80831856 0x78e02a854f0e26 0x20c3e489391d85 0x3eba10dc54f0e1e) (w 0x824343816f0326 0x5040168761030a 0x1074006803b01d6 0x24e410d8b2907f2))) (q (q (w 0x15346eb843f1856 0x1c3c04187c90e26 0x78c03f84f10a26 0x3d120f1c0550a9e) (w 0x1c3c3e481e301ea 0x3ea0f1c54f0106 0x78a10dc03503be 0x1b1455541e38e2e)) (q (w 0x91604185830e1e 0x20c144c97b1cd5 0xcae4e387e8855f 0x364a1b9c0372061) (w 0x212c43e889705ea 0x1a1c195440991e6 0x130420f83cb1556 0x154157804f06e6))))) (q (q (w 0x139c12285830b02 0x1c3c04181e3146e 0x107c70283f8855f 0x229436184c10076) (w 0xabc0048289009e 0x15412284e709da 0x78c51b85830b02 0xdca0f1c7170106)) (w 0x24592f6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,445897599628140562),(7,831929559864841930209755471897),(9,7869763114865550529410070061744152),(18,224855228514332),(25,222656339492894),(39,128108541468858),(40,106663500767381),(42,140202431127752),(47,138550948233269),(48,7971197447013810799893555345375254),(50,1144050660432199899),(53,414377900465627165),(57,873797844385079445),(58,3984960637415683489810),(63,98966449619093),(64,116558635663509),(65,1148549862080078037),(69,1144051209248342203),(70,4685725226541284319257),(78,74962256325246107747139752),(79,873787398823288983),(80,1490718417781882920),(86,118210788843667),(87,131957100470382),(94,9445872506202152861883),(95,3615944675205281366052),(96,680074331736408072),(97,14462607681895216250904),(98,279807395501664193690049282082),(99,5111761503278835152553316984266898),(110,127558852403371),(111,27505866598602031528951835),(112,215506963595273),(132,508960090515644445),(137,136904634491092),(141,959373384130699413),(150,1270064574820999191),(164,382843905034723349),(165,2292152473993411475392617766944792),(166,14315105791298295660616),(177,33852911673072115048087580),(180,9298240005715123470388),(185,463899901496205347),(186,279807395243279164022383149076),(189,60480052453443),(196,72846340749793457857699976),(197,56826302738952798155849876),(198,1053962723153895571),(200,127558852419759),(206,6577430605),(207,62129319567395),(210,508966138702258250),(219,127558852665510),(220,8523323606392395554974),(225,1080992568865448047),(226,4706088536082561941140490478174344),(229,2843688056987810539655084936656941437945102491),(231,29017208394613598349262876),(235,62129655570479),(238,77078356133926475786887387),(239,1148547112294113455),(241,9408920464662441140420),(242,1117025214377279707),(243,101716705083529),(244,140754603090155),(250,9408924965511141712045),(257,441400597942820917),(258,140754603065407),(263,140203907703009),(266,103366643802266),(269,77077691956531789508599954),(273,1342132618984276011),(280,596759038729742039197922443437),(282,1085498367852109997),(283,131407076311240),(287,103915929796773),(289,17046552638),(290,9408897943915122516114),(294,571987942156083236),(295,76171182149365987091800189),(303,8633932013241286017178),(305,72544183262027124738703430),(312,1121522766086627540),(314,572019280452116521),(319,5192893617573409747063214485872798),(323,72544109294885952004866184),(325,72846340749794557503545480),(332,1787965339641208866),(341,3136194219650543026201),(360,574461911299320603914576052360),(361,127558852665547),(363,7822230218752418791460),(370,1144037462735388731),(373,481932994589155381),(375,100063678767129),(376,382846104058011673),(382,1044962120767660190),(387,76169042061304768508633108),(388,1148544912465543350),(402,37781736065328029788094490),(409,136903896236219),(414,9298240003519054250086),(420,2804179850670448672796),(421,138550948823132),(423,112162871140533),(426,120410080755863),(427,9408893440313749946527),(428,138551150198964),(429,14228742341),(430,138552223965370),(433,1765453939111059511),(434,1053962723153600659),(440,68725181472797),(441,1058466322848366738),(450,139650796044470),(451,1040435979809480854),(458,45084607799346),(460,968380583385440407),(461,1071983718196240559),(462,62129789821002),(463,449190338594499250636496566708581287100483),(465,1053941280126369860),(469,210472778962622732014591377426),(471,58830784970802),(474,562996688169050185),(475,68725181620297),(481,855784546662293654),(482,1053968771004825727),(484,8855491114250145751124),(486,51682885574723),(487,8892389092256921264297),(488,572004986935435337),(489,495452590436900937),(495,4442350367611420030268971284652178),(507,128657893859413),(512,9372081028507381432372),(513,277327585897616809435079098376),(516,623986464046606615544415068198),(517,118211527385238),(518,1076480721894891706),(521,76775645045663053291045066),(522,1053968765031333980),(523,8855491115355361476676),(526,5030631862445380626379100524970136),(530,594281344819634416248291901576),(534,32342123319906909152313362),(535,33854018603831621241389086),(538,1035948325047058552),(544,990912328437612690),(545,932356736383549611),(552,1486240109874995269),(554,817073675336435017756311044138),(555,53332622811205),(562,1058472919582498986),(563,846779545894019226),(565,69521315274641192764489880),(566,120409275457695),(567,9445818464106941358256),(570,1044962120968954014),(574,62129655504975),(575,986399381283602583),(576,1486237360089260101),(591,77380144857966262831407275),(592,508967238280781897),(593,9408830389919034073263),(596,8892389109851255054537),(597,562984042241630250),(603,572013784102264911),(607,596759038582046463027678879880),(621,9298212978621948969053),(631,9298239976027504738411),(636,69826572542014),(642,572004986935361567),(650,8302025742198462685332),(654,2535581008153601518188506365894684),(659,77078319276470423518666935),(664,8892375605648972603550),(668,4888645092909315994767529029771411),(686,62129588314185),(698,102266662002796),(709,123709890928812),(710,12214296627),(711,139103322218668),(712,1076469725167837367),(722,56630956449871),(729,29017724957496355705962526),(732,3136315825087020687397),(736,140203907309743),(740,16108044397),(756,563000536661114930),(770,138552760811612),(775,900812289283104805),(785,8523382158137434161310),(787,1040435979876753583),(788,633902377990606257510164390074),(789,1148538314053492895),(790,1135009372758851610),(794,90069069184355891866329122),(799,544969643463712790),(812,7181344845),(813,69826370723879),(820,68727060471853),(823,76171182144862937220243660),(827,139104127639708),(830,1148554809681125563),(832,1071985916682657967),(845,58830784749615),(869,70730241094255822006304920),(870,7181082669),(872,8855491107653075984456),(873,8670956110176750649490),(874,9445854489604955381913),(881,140204713058539),(883,9408920470160737034395),(884,14352008288843187314722),(885,62129789821008),(889,10182981076687983411221),(890,128657894572157),(891,68726657818665),(897,77380144848956864553386152),(913,9187519003930767147154),(914,8633977015148269445156),(917,1121523866067722409),(930,132506923524303),(937,138554170409172),(938,572017631654559775),(941,76171182131349939314876620),(945,140204713124078),(955,1053962723153952922),(956,1121523315909517519),(958,213859441066002),(959,414377900465627161),(960,216058464321554),(961,26374594578),(962,218257487577106),(963,69826572066863),(964,222655534088210),(965,220457182003228),(966,224855362748446),(968,1053962722952667290),(969,69826572148783),(970,9298217479471321538719),(971,27203708975719462916685852),(972,38388006958741292705030174),(973,217708402933788),(974,220457316237342),(975,222656205258780),(976,3186967),(977,213860246470686),(978,8781695141204769185957),(979,217708537167902),(980,3186987),(981,309507981736482249234144673822),(982,963880281621307445),(983,109957337489490),(984,3252501),(986,3219749),(987,3252503),(989,3350807),(990,3186971),(991,572009385183273033),(993,123709488029849),(994,213860850753570),(995,3219755),(996,77078171666486288044433583),(999,3252519),(1001,8302025743848535466137),(1002,3219787),(1003,3219805),(1009,4575134837390646280220),(1010,130306826412234),(1013,2877975834164675854366),(1014,77077728922101723442667667),(1015,1080995317913796767),(1016,986357045455052903),(1017,2190737947072354134568794595860508),(1018,3252549),(1020,3187015),(1022,18777313034757611003142370251260543001),(1024,3187019),(1025,3318091),(1026,9298059801252393214037),(1027,59380540481577),(1032,130857655943341),(1033,102265051635863),(1034,1135039063197188132),(1035,76170222797050573493338210),(1036,1058466322244468931),(1037,8523489359),(1038,1148544912398442654),(1039,562982392772861993),(1040,64684357468948181596430482),(1041,1080992565644075062),(1042,1058448727910678691),(1043,3187055),(1044,9298240007917838893258),(1046,1071986469458288813),(1047,1080992568463392878),(1048,8634112177563251892320),(1049,1148521271623278765),(1051,7896044216645155479575),(1055,837769598329438290),(1057,123709488226505),(1060,29017651170518961221894172),(1062,65300556622939184350594878148119642171),(1065,37480242601799905119141916),(1067,140203236221103),(1072,102265185853589),(1073,1008921229322182856),(1074,9297969753449839820898),(1081,8855491057073930387530),(1098,100063880609846),(1109,9298194964216057405525),(1125,819689220800397334),(1127,1058473471284469929),(1128,1044962121841500314),(1130,131956831412349),(1132,1008926177526521949),(1144,119855156830301),(1148,9298194960917522522197),(1153,4827797864399965168033296104538263),(1171,98964167139383),(1172,100067638714425),(1173,65288746528717261354745992),(1174,215509513912350),(1175,25692551669660033990508562),(1176,31132717844420014532444178),(1178,127008694264009),(1179,69826370822199),(1180,129207382008015),(1181,33852911673072115048103966),(1182,2761035),(1183,3136257270044453732370),(1184,2804202360970796040210),(1185,25692477869176789232009237),(1186,1062978719374139562),(1187,62129588461606),(1188,2804125800877313556508),(1189,216059135492124),(1190,2878034374362090684444),(1191,828761848244838421),(1192,72544183289055319573315638),(1193,1148549312391143611),(1194,441400597942853685),(1195,139103053766828),(1196,3210012722792375926809),(1197,15704498268),(1198,72543445338204482248130619),(1199,120960977428627),(1200,140203705983135),(1201,31133049939862585220587543),(1202,140204713058542),(1203,140204713058511),(1204,140201558532283),(1205,69825297080375),(1206,60480320782378),(1207,140204444623086),(1208,131404995747998),(1209,68726859587658),(1210,1148547110347849886),(1211,62129789820970),(1212,1071985917487964323),(1214,8634062628077182378131),(1215,7248601124),(1216,53881774612516),(1217,7896062248093343768728),(1218,131957099831388),(1219,1040449724912836774),(1220,463924643528065103),(1221,6912770084),(1222,68725987041340),(1223,788223404620939427),(1224,1040432131384615062),(1225,1148550412171329694),(1226,123709756711066),(1227,623994626362158568517924159541),(1228,123709488275606),(1229,69825498669118),(1230,127008023011478),(1231,1153061708514517182),(1232,129207314800794),(1233,69826572378191),(1234,69824827506767),(1235,68727060881444),(1236,123707340300374),(1237,8523472958),(1238,1040449724912705686),(1239,139104396091548),(1240,123709488177302),(1241,68727060521013),(1243,113262516822174),(1244,1085498367583903945),(1245,140754603008207),(1246,69825498636350),(1247,1148521271623344282),(1248,1071984270166646953),(1249,69826572509222),(1250,6912786470),(1251,7382818886),(1252,69826572509254),(1253,69825901346895),(1254,252231819259576340),(1255,8389533788),(1256,4464494909193460293657),(1257,2804179850670448615452),(1258,508960090515644448),(1259,562984042241630234),(1260,495452590436966473),(1261,1080992568866160840),(1262,140204444623083),(1263,130857454854183),(1264,1148549312391266462),(1265,130857387212871),(1266,8523287544602980450359),(1267,1085495069049020623),(1268,16040058942),(1269,76775645036654204835971270),(1270,70124486727690471777525896),(1271,9408924972109151068318),(1272,50583239729188),(1273,8781695141206379839646),(1274,842274297670394025),(1275,140754603008187),(1276,76472638732914563931914398),(1277,62129588052009),(1278,77380144830941916288123055),(1279,140204444623079),(1280,1067481769648562348),(1281,1148547112294326459),(1282,70126220762173494508462216),(1283,59380205264969),(1284,68727060914268),(1285,8389484636),(1286,463922444504809545),(1287,414379000178581529),(1288,213310356422684),(1289,1040435979809530006),(1290,62129789747245),(1292,8634062628077182599319),(1293,56630687998002),(1294,7584178244),(1295,53881573171255),(1296,8389484604),(1297,3136320333084090449948),(1298,68726725288021),(1299,68726658138172),(1300,76171071234684674309849242),(1301,69826169856038),(1302,508967238280945737),(1303,69826371133527),(1304,572019282264465495),(1305,69826169856070),(1309,1044962120432017571),(1311,53881908928562),(1312,50583374045204),(1313,8892402629446700064927),(1314,123709756661965),(1315,12818833502),(1317,69826572542046),(1318,436899197473169488),(1319,50583374045252),(1320,50583239802953),(1321,423386199433338905),(1323,252230719546662932),(1324,131957100691659),(1325,1071985918628880557),(1326,463922444504834121),(1327,60480052191267),(1328,508960090515800137),(1330,120960977592515),(1331,59380540547113),(1332,62129588461638),(1333,69826572509278),(1334,7969853728537095381128),(1335,68725651234869),(1336,83019436843078),(1337,14832083057),(1338,117661368910023),(1340,69826169856094),(1341,2877899259225504448536),(1342,463918595878494230),(1343,255041945107354301976484962354),(1344,7584178212),(1345,60480052453449),(1346,1071984270166532259),(1347,140204713058535),(1348,46734613487686),(1349,508960089911664710),(1350,900803494532522037),(1351,1747465379997196316),(1352,563012082002993225),(1353,563012082741190729),(1354,140754603040999),(1355,8523409190180558913694),(1356,68727060938832),(1357,68725987065885),(1358,16039862342),(1359,127008023158985),(1360,3025617336350179311634),(1361,91816133935174),(1362,62128984006692),(1363,270248416993779748),(1364,23576045938027306682605586),(1365,9408974521053518610656),(1366,128656686538949),(1367,53881573171253),(1368,15705358435),(1369,118210789105823),(1370,1153061706165313710),(1371,140754602803387),(1372,102266796671027),(1373,140201558532279),(1374,50583642480713),(1375,109957337538645),(1376,13422469189),(1377,1153061708514156719),(1378,140203705950383),(1379,5192893617573409747064864156221616),(1380,112712626946228),(1382,69824827285535),(1383,463922444504735766),(1384,100064081854523),(1385,571990141984759834),(1386,1040435979876753577),(1387,11953976594708134690852),(1388,7382818854),(1389,981901272838471763),(1390,12684599404),(1391,94015828377707),(1392,117654321537074),(1393,1058450378654703779),(1394,69826371133531),(1395,9187464955236808442038),(1396,140203505017022),(1397,68726725288027),(1398,855787295844130979),(1399,508967788036612144),(1401,116560313409685),(1402,1153058407294771353),(1403,1053958868621434964),(1404,1062978717293699247),(1405,188183812962219461623519969308),(1406,25390246441303527272054812),(1407,68727060914236),(1408,59379802611780),(1409,3431364644477501587485),(1410,69825498406943),(1411,69825498374175),(1412,499930348655099951),(1413,8301940156211544694937),(1414,68725651185693),(1415,68725986730013),(1416,562980743303954461),(1417,1139539911093215405),(1418,132507057873052),(1419,963886874597425235),(1420,8560194581487600410695),(1422,72846340934452039373889689),(1423,1062978720179642575),(1424,752135226389880882),(1427,1071983719337287846),(1430,7248633924),(1431,819754099503464533),(1432,1144042956669296708),(1433,16107003940),(1434,102266796236894),(1435,1144037465017237686),(1436,1085498367583789254),(1437,1085498367852232860),(1438,8892402629444485013660),(1439,77077802695573815260790942),(1440,4464440855001540362265),(1441,59380809244745),(1442,1071985916682657955),(1443,279255616248537126),(1445,98967321780281),(1446,1906771832616264286537480967405586),(1447,1071984270166909135),(1448,126458199302230),(1449,1035945567811420210),(1450,56630352207925),(1451,50583239802957),(1452,53332018872397),(1453,1144031967324389459),(1454,436896998315434013),(1455,2576175533992838726853761161199640),(1456,153387106943006),(1457,126451219742758),(1458,3468397758508429402131),(1459,25390246315180194898550802),(1460,3579091739243838627861),(1461,7181320242),(1462,38386272807148185243189276),(1463,1008921229187940551),(1464,131956831412335),(1465,8560329699376322068646),(1466,571989592027619350),(1467,53332421550100),(1468,436899197338689561),(1469,131956831412318),(1470,181974275031068),(1472,9298212978621949124668),(1473,119861129764959),(1474,968378385838825625),(1475,14315236404484656144428),(1476,31132717844412317951049746),(1477,53882177216562),(1478,58829979541554),(1479,118761685704857),(1480,118211795673241),(1482,69825297080351),(1483,37480832969676653955743772),(1484,218259165700130),(1485,14227824723),(1486,116554809958450),(1487,53332421550153),(1488,213860716535842),(1489,131953475952699),(1490,544967994061987881),(1491,1769967986112372780),(1492,1085496718383702214),(1493,50033483989069),(1494,2039932),(1495,59378191736873),(1496,572025879736836155),(1497,136343267483689),(1498,139654890127590),(1499,2072660),(1500,1062978720179380399),(1501,102266125508775),(1502,382838407678042141),(1503,51682885672982),(1504,1071986469458256035),(1505,11274723365),(1506,128657222557782),(1507,128658296528990),(1508,131957099847791),(1509,59379332751396),(1510,69825498677327),(1511,18444782921879008325203193786251018258),(1512,50583239565331),(1513,1967604204936899590316472741904412),(1514,240186060172929849473211006996),(1515,851265545885409330),(1516,46734747705364),(1517,1040449724778659998),(1518,13355565159),(1519,216059739791394),(1520,1040449724912951449),(1521,131949784424501),(1522,572010484829167638),(1523,1071983719337238694),(1524,309511307094219501995418812446),(1525,563003285439995957),(1527,61028734484559),(1528,8389042221),(1530,8389091373),(1531,1144030867007455301),(1532,131955422748872),(1533,51682885197843),(1534,84023812842954239150112792),(1535,132506654728361),(1536,51682885148691),(1537,68726389317673),(1538,1765480878152605755),(1540,1342130966160039973),(1541,418867204697006109),(1542,216059538194450),(1544,986394981894955163),(1545,4706088545755149215797724833194180),(1546,5172638443255195945284219491180731),(1547,314466089898014486895758901272),(1548,130857386434599),(1550,131407411994782),(1551,1058472919313989790),(1553,1053954476615459010),(1554,128106796474565),(1555,2287662005008608698387),(1557,129207382008003),(1558,136904701567177),(1559,1157564208361726154),(1560,9482765995450090348746),(1561,572013784035188821),(1562,1769968535331029026),(1563,69826572410959),(1564,51682885673030),(1565,67707815720608279433494664),(1566,563012083210625065),(1567,51682885541955),(1568,1085496718383702182),(1569,10256777031044749778965),(1570,968387181864665239),(1572,60480052076579),(1573,118210990366873),(1574,2693539924121657597989),(1575,68727060832341),(1576,68727060521005),(1577,109958075703367),(1578,68725986779165),(1579,495452590168531014),(1580,495452590168531017),(1581,69825901322319),(1582,128658296160306),(1583,9187518980837935972488),(1584,252231819058339862),(1585,1765463285496799278),(1586,100065961246871),(1587,140203236384958),(1588,986399381552087186),(1589,69827377897575),(1591,1153061708111536311),(1592,5503361059),(1593,140754603040951),(1594,1148521271623344298),(1595,1342104577746755623),(1596,104466155413658),(1597,77380440019376194557911200),(1598,6044420523312590522178867751460883),(1599,72846340934460285912662152),(1600,382851052867067929),(1601,31133049908326391303356434),(1602,75264524574546076341141640),(1603,138554371817629),(1604,756674562896650293),(1606,860289795624386715),(1607,3136257265096450080786),(1608,25692219556208013668950034),(1610,309513120482894863150660943890),(1611,59379332751380),(1612,26106159122),(1613,18777434771310937384439321413005049874),(1614,59380205002793),(1615,1085496718316462281),(1616,53882177380402),(1617,968378385838825631),(1618,571987942693027887),(1619,136904902967508),(1620,47834460561437),(1621,47834460725325),(1622,140204713033953),(1623,50583642480660),(1625,8818602133554873196703),(1626,423386199232012319),(1627,1486237360290619461),(1628,68726725189709),(1629,104466222637083),(1630,56826413176181623748255826),(1631,8389451853),(1632,68724644552745),(1633,571987942693027871),(1634,4095600572761775923226),(1636,1751970081485447198),(1638,3136320334183736295454),(1639,76169337240741745544888474),(1640,38386936952997878155296798),(1641,140203907727585),(1643,77078319217912082282799263),(1644,1144045709810909342),(1646,495452590437032015),(1647,1058450378587496602),(1648,1148550411634155686),(1649,77682892884760977926349024),(1650,382835107129638931),(1652,68725584338964),(1653,68725584339004),(1654,1008922877247258749),(1655,53881774465043),(1656,83566709366837),(1657,3136198723248962347030),(1658,14832672962),(1659,140203705983159),(1661,131954214576300),(1662,8523096095),(1663,140203504820414),(1664,1013428126947401881),(1665,1085497268340744399),(1666,53332421566486),(1667,140204713058494),(1668,69825095983166),(1669,213307940339721),(1670,69825095983126),(1672,4899495972),(1673,69826169856062),(1674,3136275286093304504340),(1675,69825901289551),(1676,4611938249145994944537),(1677,1148536114761744543),(1678,69825095778335),(1679,68725584134173),(1680,53332421566534),(1681,463924094040727625),(1682,1085498367583641769),(1683,117658147291287),(1685,30789882634260),(1686,2804202359321729925138),(1688,4685981954812272091213),(1689,1148547113099509926),(1690,47834259382294),(1691,544968543952085028),(1692,4787228079226556281432398798028962),(1693,136351656124469),(1694,4543787174429467893747834472808596),(1695,1067481768373346498),(1696,69826371084375),(1700,1080956278068961333),(1701,9445818456959310536905),(1702,53882177364018),(1703,8523364145387386757278),(1705,59928887050277),(1706,1747465382480543803),(1709,981901275388805217),(1710,1139515171880214698),(1711,23576045938032805247467550),(1712,574473699433001613256558190728),(1713,534854781291855223646099546248),(1715,68726725238869),(1716,16107151469),(1717,68726725238861),(1718,8389402701),(1719,8389484580),(1720,986391685037899923),(1721,1058466322043101370),(1722,69826572116015),(1723,831929862539108766377941991472),(1724,68725181423645),(1725,423386199232077855),(1726,572008835561701407),(1727,100065759666233),(1728,126457461932231),(1729,1747458785142210588),(1732,116561924382917),(1733,7248601156),(1734,8523669551),(1735,963883583378350243),(1736,7248076835),(1739,855785096552456355),(1740,1071986469458370723),(1741,562982392571445274),(1743,68726724976693),(1744,69825901371471),(1745,968374537346662553),(1746,1148520721666203814),(1747,572025878663094352),(1748,571989592027619366),(1750,1148549312122568862),(1751,1148549312122708151),(1752,8560262141533687939208),(1754,1080966173539803194),(1755,118761685704863),(1756,131405465313438),(1758,140204444598497),(1759,8560329686730864517286),(1760,140204444491991),(1762,1080994766009639021),(1763,70125667485961969869537416),(1764,118761685901513),(1766,1153061708111470767),(1767,140754603040975),(1768,1135011022027194517),(1771,131956429430987),(1772,860289795624386711),(1774,16107151452),(1776,131956429455485),(1777,140754602746007),(1778,140203236245679),(1779,1135030266232471725),(1781,2039860),(1783,77077323017168709748220087),(1784,140203773452446),(1786,2576143350272859847990536810676254),(1788,139654084739197),(1789,120404912750699),(1791,1071984270166646959),(1793,109409930666087),(1794,986406526565646483),(1795,70126220762172394527023240),(1796,1148554809949610209),(1798,97318457401512),(1799,495455339820146730),(1801,62129319616557),(1802,571989591960371222),(1803,123159329726664),(1804,633898146676459638312316526792),(1805,3984960641266121875484),(1807,72846340961476385648656530),(1808,968380583385489559),(1809,11208081511),(1810,140754603090127),(1811,614085967338297850455674658953),(1812,58829375496247),(1813,120960977461407),(1814,8634112153374935605300),(1815,7010587002960048496790),(1816,963877533245440151),(1817,7896107292886314451095),(1818,140203236450487),(1819,1121527164602491046),(1820,817074582141520725567565578306),(1821,123153691803733),(1822,139654084739166),(1823,1153061706165346478),(1825,140200350539951),(1826,1058448727709048926),(1827,986406529451737274),(1829,7933005284084074922130),(1830,1139541563380416668),(1831,68726658179157),(1832,1067454278904684692),(1833,77380107905920325006196896),(1834,9298240007367345021140),(1835,71939794188730202729177243),(1837,873797844854939794),(1838,121510733455532),(1839,9408884439712907468966),(1840,1085494517682479270),(1842,100066833408057),(1844,31132976175410885589000222),(1846,132507192090782),(1847,38387527320874626991898654),(1849,139101912670395),(1850,8892380105951005048992),(1851,4169428084752130941001),(1852,140204712927422),(1853,140754602647711),(1856,1040432681274646678),(1858,47834460635158),(1859,72846562344937562890952873),(1860,72846488553457668425375913),(1861,963885232645791938),(1862,8781695141206379913374),(1864,9408974521053518495934),(1865,140203705950367),(1866,1040435979809628329),(1868,22971509232241996432949276),(1869,77380144857964063808143528),(1870,132507192058014),(1872,9445818463005819003055),(1873,1071983719337189542),(1875,113262516986039),(1876,8523364145387923792055),(1877,9408915964910835785879),(1878,1040449724778561682),(1879,7010591510957521100953),(1880,9408663729243554046105),(1882,614076899398386931573699428514),(1884,1148531167496429742),(1886,118211795869897),(1887,68010010412641923806544030),(1888,14351828114618972332050),(1890,70125519893996081396629640),(1891,8781690619464139595927),(1892,968387181260513431),(1893,1040450275608215705),(1894,9408974513905283481787),(1895,981902372685652036),(1896,68727060840484),(1897,117659959255191),(1898,1144019320927740062),(1899,102815747006615),(1900,16913350765),(1901,1058466873409659034),(1902,29017651170518961557438492),(1903,8892393622246505341086),(1904,70125667467950870230540484),(1905,594280739471127741315527925842),(1906,1080992565509521460),(1908,123159530414188),(1909,140754602811595),(1910,579425458335557315676288254005),(1911,279253966913970214),(1913,71938096854073946102120617),(1915,17047609406),(1916,1121528813467279513),(1920,1884259),(1921,139651869827258),(1923,128658296512580),(1924,963886880972759098),(1926,60480321019942),(1928,129758144225455),(1929,138554573144173),(1930,1148531167496462510),(1933,128107333345477),(1935,9298212981918336876612),(1936,131957099831356),(1937,46734747664413),(1939,136351657132089),(1940,986394983572717723),(1943,779216205366214819),(1944,9408902456310238666908),(1946,968380584794800279),(1948,128658296528958),(1952,1062978718233256111),(1953,1058466873409495202),(1955,986401581649322158),(1959,1080962877890748475),(1961,8265105231898758324310),(1962,8781713157804248031390),(1963,1071985367463542883),(1967,873787398487720084),(1969,873803341943267476),(1971,140754602680495),(1972,9371999958215321878590),(1974,4464575970687882510377),(1975,113262516879511),(1978,16913350748),(1979,76167935004414232421130293),(1980,76170222661939284124074046),(1981,9445881502405955674270),(1982,16913350877),(1983,986401579770011795),(1985,9297996782744386895935),(1986,589330793994154389098380648603),(1988,123159664648302),(1990,1144037463138140328),(1991,120960977182867),(1992,131407344656581),(1994,131957100355709),(1998,138554573111423),(1999,9408893440865653530814),(2000,138554169589859),(2005,737844302162181460226912567322),(2008,986394981894971547),(2009,1071986469458272429),(2010,1148547663123570861),(2011,8855274923875711713372),(2019,9298167936026860560442),(2020,106663500800151),(2022,927842140230459543),(2023,102266662002749),(2026,140204444491966),(2027,9298240000213002199125),(2030,38387195153366215794343964),(2031,7600900832114974679198),(2032,572015983461146711),(2033,8707921675710759395486),(2034,8634085149369223168093),(2035,15704498285),(2036,15704498236),(2038,9298240000219713241181),(2039,8265096208206829166646),(2040,855785096552505515),(2041,121510263587013),(2044,8265096218101628436561),(2045,139650191056955),(2046,986399931912011934),(2047,1085497268340482223),(2053,1135027515372822675),(2055,14697603147),(2063,8265096218102433816648),(2066,120410818838682),(2067,8744815148463807750298),(2069,873798943896707223),(2074,1747465381138309164),(2075,102266796236910),(2076,8634112156673470488634),(2077,1085491219281576092),(2079,495452590436917327),(2081,9445818456959243428041),(2082,53881573138485),(2084,9445818456959310553289),(2086,10805797016),(2087,1013429226660176027),(2090,68726054101069),(2091,8892393622247377756318),(2092,68725315903517),(2094,1139539913039372460),(2099,71335294173751263377039523)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2451806 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1f2401d8e2b1d21 0x1c3c122871309d2 0x184a122c1e30106 0xa264db8475184a) (w 0x4092157c0171ac1 0x153a195c7ed1f6a 0x13a43e489391efe 0x78c041870f048a)) (q (w 0x1b14063821a83c7 0x2a6445f40c7806a 0x1d8424d86871186 0xec71581390b9a) (w 0x15e449c80c70a46 0x78c4ca80550e26 0x362c45d40c78106 0xcac3b086510512))) (q (q (w 0x13c401d83a90d8a 0x148c063805301ea 0x10fc02a89951272 0x20c0f185790a9a) (w 0x20e1408ef280a7 0x106c0e281ab03e5 0xa040138c870dfa 0x34f418680d2818f)) (q (w 0xbfc00b828a8273 0x7162ba88648357 0x7ba0f1c61703c9 0x3bb20f2c1b3002e) (w 0x34ec55881c50cae 0x2469f86fc838b 0x31c16880fb0836 0x14a4461830f038a)))) (q (q (q (w 0xdec4f7886109e2 0xd84130886b06fe 0x1c4c2a6854f0ec2 0xe4387805503c6) (w 0x31e02986bb006a 0x3ee2ab87131ee9 0x14a409c40c7818e 0x144c365413982ae)) (q (w 0x12c477041c580aa 0x153c07b803b0437 0xc1c43e42458a9a 0x2dc069428992b6) (w 0xa2475e830d00b2 0xec2588429002e 0x155c389852902ae 0x91472e81f50b0a))) (q (q (w 0x1c3c0f180c70a52 0x15520fac05300aa 0x6360c680f90436 0x1d743c886ed083d) (w 0x3dc1be89610aaa 0x78c294818d03ea 0x636387805500a6 0x7d6460895b0811)) (q (w 0x27146c5838f15f9 0x10242b7856d1176 0x19440fa88c11172 0xa0c79786fd0326) (w 0xb4211821d0032 0x12c421b84410926 0x27cc3b0803b065a 0x1c4c1fd84d519ee))))) (q (q (q (q (w 0x3dc4af854d031a 0x914289854f01e2 0x14c38781e3018e 0x125401d418d80aa) (w 0x15342a780f7031a 0x304a0c6c0fb018e 0x1d743b086ed0d66 0x218440981410a12)) (q (w 0x14a4278821b00fa 0x230c6fd88bc83eb 0x1c4c64687610d0e 0x86e2a7818d018e) (w 0x79c14281db05b9 0x12c424986fd0846 0xa40138c870896 0x64141899683b7))) (q (q (w 0x10dc249802d0846 0x3ff40ed803b0962 0x31c3b0838110d6 0x13c42898d270e26) (w 0x6342a681f500fe 0x154029870f03c6 0xf7a0edc21b0a9e 0xc4c0d681d51a72)) (q (w 0xb8416d86e50dde 0xec07a81410eba 0x349c10d81db0d72 0x7d403f84f10a26) (w 0x1540f1854d0a9e 0x1c4c1ac80c70e1e 0x155203fc18d00a6 0x6d472f40c78f22)))) (q (q (q (w 0x1fe07d807e81eb 0x14a421380171e3d 0x6367838f7881f7 0x3af407d8f9f06c2) (w 0x2ab424982d30962 0x14c38981e30a9a 0x15403f83a90e1e 0x28a429c40fb99ee)) (q (w 0xec75e8ed3016e 0x1c4c02a876106f6 0x1520eaccf700a6 0xd841bd818d13e6) (w 0x75409c81c50ec2 0x161472e84eb12c2 0x1c4c0f18cf701f6 0xf041d4870f00a6))) (q (q (w 0x3d1a07dc05500fe 0x3ec7c886bb0d72 0x18b207dc07f00a6 0x153c06d8f9f06c2) (w 0x3df403f80fb0e26 0x3cc203fc7170e26 0x1c4c0e540fb962a 0x1ab401c80550952)) (q (w 0xd42a78c2b00a6 0x2ba209cc07f03be 0x63601a803908ea 0x3ea09cc7170271) (w 0x1fc25481390b0a 0xea07dc05500a6 0x14c35681399486 0x71603f893901f6)))))) (q (q (q (q (q (w 0xec25884450461 0x1ab472e8585162a 0x14c0f180fb038a 0x3ee03f870f00aa) (w 0x155c3898a030695 0x1d820e5c1c500fe 0x3e1403c80570286 0x12a40e580fb001a)) (q (w 0x2c545e08a5b00aa 0x14c03f86ad0b0a 0x410a02bc1c51cba 0x15402980570eda) (w 0x18ec2408b2c80a7 0x15e2ec8aae80ab 0x38e4375893d094d 0x196447e88311312))) (q (q (w 0x1e62618a1d0766 0x2f540fe868d00a9 0x284404987a91002 0x52403c8b5d127e) (w 0x287418a8c39177e 0x5e432986590d9a 0x14c45940559502 0x19940bb85f280ff)) (q (w 0x25c04a8c9b1906 0x6cc71b409387ae 0x5de455841481f7 0x71644d8aaf10d5) (w 0x2ec53d41cb8bbe 0x27ec4e941d5824e 0x257445441db9502 0xa542b485e883c7)))) (q (q (q (w 0x22e444d88831186 0x79e45988b50986 0x130c4c48093177d 0x11ec0ea41f59872) (w 0x30e45df85bb0b7a 0x7562b48a9b1482 0x2b6210dc61d119d 0x175c5ac80930d26)) (q (w 0xf5c04b89310986 0x16f4082809507b2 0x24e5208bbf1872 0x4166998f570e15) (w 0x3e3a118c3a518d1 0x184a122ce4d0e82 0x2a82118c0090462 0x3a142cf859b012a))) (q (q (w 0xa5408283cb09fa 0x130c45c889b1106 0x1b241bf826b00fe 0x4161238de510ae) (w 0xa26251883312ad 0x2592183cdd71d89 0x2d744a6430f8d76 0x21d42cf859b0d9a)) (q (w 0x242432c890911fa 0xd2e1a882888657 0xd4616c882105c1 0xb421acc3b3073d) (w 0xd9417042d1802e 0x157402a439f86a2 0x2ac448488750656 0x23fc2ae807880ab))))) (q (q (q (q (w 0x1ed40c140799562 0x9e44a487dd16ba 0x57436e81c9044a 0x57654086530cb2) (w 0x22f40c1c689128e 0xd2c45f805500f2 0x1fc123853d03be 0x22ea02ac105061e)) (q (w 0x22f412388b90306 0x7d42b580928657 0x18041ac89308127 0x175c26184fb012a) (w 0xb446bf41f58b3e 0x20240fa82c905c6 0x2154049859f0f1a 0x22c43b083611eda))) (q (q (w 0x39dc5ac82951312 0x226c45c88830bae 0x18c43628ac51176 0x91c01a853d0656) (w 0x130c02a8435009e 0x22fc029810500fe 0x167c65a4055861e 0x5de0bb890e8127)) (q (w 0x247203cc0791201 0x244a0fac1831c9e 0x1e40fa8917189e 0x41429e824702ee) (w 0x5de03f805503be 0x19643668b5d1295 0xcae35d876085a3 0x24120bbc5c102ed)))) (q (q (q (w 0x7d6123891703ea 0x3f1c344831912ed 0x3c843998fd709b6 0x2ac4789870b03ea) (w 0x205a0fac33d0986 0xc66279833d0bae 0x22341a5c5d7143d 0x313c0f143599146)) (q (w 0xc641ac84f30bae 0xcf40fa86c5158a 0x4140bb805300aa 0x79a082c07f0986) (w 0x15408286bb158a 0x1560bb84f300a6 0x1cfc1444105916a 0x3a420bbc37b0eba))) (q (q (w 0xdec195817706f6 0x78e2ae88b082ef 0xfa445f88b304c6 0x8c450c850f0796) (w 0x14c6f286c904d6 0x4140bb80350072 0x27e4215839c83eb 0x22ec3448a690796)) (q (w 0x5dc08281f5006a 0x22c2082c8bf117a 0x22cc45c81f59516 0x1b4c0064231917e) (w 0x9147884263806a 0x1b143b0875904ce 0xc1c713841e848b 0x3d52144c35b1bae))))))) (q (q (q (q (q (q (w 0x1d6401a80390e76 0x91413143078d8a 0x5dc1878105060e 0x9160298753020b) (w 0x2aaa183c0530ea5 0xc3e12286c5020a 0x6360c686f11e21 0x28c6bf858d1195)) (q (w 0x98c431840b010e 0x194482b8f410dfa 0xe444d88c31c76 0x6340278261006a) (w 0x1d841b0807f0eb2 0x2b141878055116a 0x5dc08282450d8a 0x4161e58a8a80ab))) (q (q (w 0x2cfa02ac0551181 0x37943ac837f0e3a 0x230a0bbc0350d92 0xccc0bb418d944a) (w 0x15602980550226 0x5de46f8ff90dd5 0x1d8402a846d1b59 0x29947f98622848b)) (q (w 0x1cf42a6426380a6 0x6bc3098493061f 0x98e3ac8263001a 0xc661be80f90076) (w 0x153c2ab8ac1082d 0x22cc31783198632 0x14c02a8a87048a 0xcf60f188bc8657)))) (q (q (q (w 0xc620dbc1af036d 0x154218cc053150e 0xd66078858905a6 0x741868d63165d) (w 0xd640ab85330632 0x9141be88b30076 0x1c54195805300aa 0x9141be80551b5a)) (q (w 0x220c777886a861b 0x24a41f386130326 0xc3402a83611e2a 0x36b44608715048a) (w 0x916122837d00aa 0x3dc31589570a9d 0x91467b86c70076 0x1a34375424580aa))) (q (q (w 0x21b41dc8ee4861b 0x226c26180568633 0x22cc43588bd116a 0x226c2618e288657) (w 0x22cc45e88b51106 0xf7e2cd8c3886b3 0x1e8c3be80951a69 0x102e14d86e88813)) (q (w 0x7121e1c0a50785 0x130c2ec84158e2a 0x14c45a88bd1166 0x1e446d4245848a) (w 0x251c0d1815c80f3 0x1e445d88830d12 0x914029853d1166 0xf7a0aec8b50dae))))) (q (q (q (q (w 0x57445e43df87b2 0x105e4b3803a82bb 0x242c20dc7651cf6 0x24b4168886a886b) (w 0x130c049869b0e2a 0x10d403f88b907be 0xb4602a824502ba 0x224a21ac7151251)) (q (w 0x57402a82d10836 0x1c5455c8a3e82bb 0x57403f88bb0bbe 0x57645e88b5048a) (w 0x1e2119c233042d 0x1e602986d70a7a 0x22f40c1865303ad 0x91445d80791166))) (q (q (w 0x3ae203cc8b500a6 0x1e445f8d0712ce 0x1e6183815d00aa 0x57607b837d0661) (w 0x1e14204809518c1 0x245a0c1c79b1422 0x1d0472b42459e1a 0xec222854d0aaa)) (q (w 0x1544b087610eb2 0x25a4659803a85a3 0xb4602a82d10d86 0x41743a0820b0c95) (w 0x15401d44098a9a 0x102622284088837 0x1d62168c2d100f1 0x25d2204c6c30812)))) (q (q (q (w 0xb4403c879500aa 0x1d14555443792d2 0xb4403c84370d86 0x33fc3ca803a85a3) (w 0x24bc271443786f2 0x215402c81950332 0x30e430f80d10b36 0xf2c1f9840f0822)) (q (w 0x64c04a88390c26 0x130c5a382c912b2 0x10d45a389df052a 0x220c09288b91136) (w 0x4f46ec8d7306c2 0x1d8402a82d10706 0x21520ccc07900fe 0xa544588f6d0512))) (q (q (w 0x22fc45d889b1cee 0x32342aa83611172 0x1b8c168804f00aa 0xfe4441805300f2) (w 0x1d846b9807f0332 0x1820ccc2d100f2 0x175c5ac892d142a 0x5ec56c81a312c6)) (q (w 0x22fc45d83df14be 0x22e4049889b052a 0xea426f42898986 0xf7e61588190aae) (w 0x1fc34382891105 0x1b8c0cc86bd05a2 0x3ae4574419980f2 0x15475c87608513)))))) (q (q (q (q (q (w 0x15414488ba881f 0x130c5ee83de8823 0xd6c20f88b087bf 0x29429a83551bae) (w 0x2a0c56c819305c2 0x106c34386e300a6 0x13c20883df07f2 0x1fc168840f0d0e)) (q (w 0x1e402a81990512 0x22d40cc80551d72 0x111461887588333 0x66603c81990d86) (w 0x79a1efc16d037d 0x79e029819905a2 0x130c441834b1135 0xd2e45a88bb1166))) (q (q (w 0xfe63b08ce30eb9 0x1e40f381991d72 0x40d46aa41e780aa 0x57c193440f98a2) (w 0x3bc59d441181ca 0x111436183730aaa 0x1b0c3ac877b01df 0xb4403c819903ce)) (q (w 0x2c3bb40799182 0x15401d80f706ae 0x3c54571800c8333 0x82c1a98d71128a) (w 0x391a0f3d05d0cf2 0x1a1c0cc83ef015e 0x1e43b08d070d9e 0xfa441740af80aa)))) (q (q (q (w 0x6640578a190a1e 0x1d8468386cf0d0e 0x143a057c05500f2 0x6660a18141018e) (w 0xec0cc80af060d 0x22fa057c07900aa 0x38aa0fac8b903ea 0xec5748a950e7a)) (q (w 0x30ba168c055015e 0x271c45d43578c82 0x1d8434383cb06e7 0x1ff4435441b85a2) (w 0x220c16581a31072 0x226c13986df1176 0x87483388b9117e 0x2ae420e89570e86))) (q (q (w 0x1c5429d8d7f0a9e 0x21c053813f001a 0x141c2238dd706b6 0x106c0568e470a1e) (w 0x1540f3803b024a 0x1d843ae83570d0e 0x2bc371805300f2 0x64c5b140ad85a2)) (q (w 0x2c428783cb05c2 0xb4402a803b015a 0x2b603c87610d0e 0x2b4715873d0eb1) (w 0xdca0d1c0550076 0x143c1e581a30d0e 0xec05682d10286 0x27c2056c07900aa))))) (q (q (q (q (w 0x21545a383b9189a 0x7406782e31106 0x79e0d78ce08347 0x79c45881a31135) (w 0x16540908e051d5a 0xf2c21f855700fe 0x14242aa854f0a76 0x50455589b90a1e)) (q (w 0xa241b08143027a 0x335c0298ae90d7a 0x15403c803b015a 0x381400641a3815e) (w 0x19ac51141e79ae6 0x16342eb870b0cda 0x79c0ad88c31c76 0x48407f807f1176))) (q (q (w 0x153c2aa843f0b2a 0x335c0d180530282 0xec05780ad07f2 0x335c44d807900aa) (w 0x2b402a803b015e 0x56c1c083f882b7 0x15401d80af015a 0x147c131809c815b)) (q (w 0x1b1c4b380370146 0x2761f885070a1e 0x274059873d12bd 0x26ec01b80550612) (w 0x1e405683f10a1e 0xfc4363850f1d8e 0x276056807918ce 0x2374470868902ed)))) (q (q (q (w 0x125418740af91be 0x2b43b080b38eba 0x259c1e581f482b7 0x18fc38a831882ef) (w 0xd840bb850f010e 0x14c4a880af02b6 0x2b403c8967013a 0x2bc28f8dc8815f)) (q (w 0x11aa057c0ad00f2 0x3baa0adc0530a76 0x31944af85550e7a 0x56c1f2850f1c96) (w 0x2b401b8079015e 0xe0c3b040af813a 0xdc02a80af081a 0x33da057c0ad00f2))) (q (q (w 0x2bc05683790166 0x18a452c830e815f 0x1e44b3809d015e 0xf94118409d815a) (w 0x11142048e470796 0x1e44b38053013a 0x14c3a9809d815a 0x3458a8944815f)) (q (w 0x25e407880f9065a 0x11144d08cff182a 0x2b402980af0d86 0x273c47040af813a) (w 0x3bc18340b391c6 0x2b4206809d1556 0x1e646080af00f2 0x1e204ec9591169)))))))) (q (q (q (q (q (q (q (w 0x26ec01d40ad8e1a 0x3be1d283f2815f 0x3e6459818d1171 0x3e20adcaf301a5) (w 0x1e43b48f1300a6 0x3c4c07c4177815a 0x44c0bb87590d66 0x3e603c80ad00a6)) (q (w 0x14c19983090225 0xfcc38e860a82ef 0xccc5748d7302ee 0x44c07c86bd0eb2) (w 0x1d6a0bbc05300f2 0xa242228b1f0fca 0x39545dd8648831b 0x18342a781a39bce))) (q (q (w 0x63464681770c36 0x2ba435e80ad13fe 0xccc02a811301f2 0x18320bbc05300f2) (w 0x153c28481a30e52 0x6346468dd902ee 0x27fc056833300aa 0x3e435e875915d2)) (q (w 0x15603c80530226 0x226a03ccb6b1179 0x220c03c80ad852a 0x2b141ac40f98986) (w 0x5de02988570d92 0x1db44618f951c85 0xeba0c6c0550ece 0x220c26188bd015a)))) (q (q (q (w 0x63445a88b31176 0x3252056c17700a6 0xebc5138d790522 0x22ec67283d7117a) (w 0x22cc261850102d2 0x87446188b500a6 0x21c06d80f106be 0xb8419b83510672)) (q (w 0x1db401a900b18ea 0x9a41bf81770ece 0x1540568ac504da 0xd401c839e82d3) (w 0x5de562826d06fe 0x22fc45e86550ae9 0x2b40b481771186 0x2b602a87670eda))) (q (q (w 0x24d4459833d117d 0x26120b4c05500a6 0x22ec2ef8873201e 0x5a445f88bd0caa) (w 0x1543b3876d1186 0x1b243ac40ad815a 0x5de7b3875c82d3 0x9bc3ae40ad815a)) (q (w 0xb1a0c6c055195a 0x1d9c46141a393be 0x15f471541e780aa 0x8c602a875d03eb) (w 0x98e11880ad015d 0x154131841703b9 0x79c4618231015a 0x2bfc19c815c83bb))))) (q (q (q (q (w 0x22f402a876d117e 0x5760ee80ad0076 0x8c62808c190599 0x76c4f9861f10a9) (w 0x28246548571067a 0xdc363831515fe 0x22fc05681dd00fe 0x22d40ae80550eda)) (q (w 0x8845be407f917a 0x383c2b985710862 0xf5c5048aff034a 0x19542ef86890bfa) (w 0x14f445988bf1176 0x11e402a876d00a6 0x22d40ee807f02ba 0x5763338cb880ff))) (q (q (w 0x20e203fc07f1179 0x28720d2c85505ee 0xa7414d877d0766 0x22cc44d840f00f2) (w 0x1543b688bf00a6 0x1fc45984c303ba 0x1fe45e88b500a6 0x22cc02a893503c5)) (q (w 0x1fc445d41db80a6 0x1db40ee88bf03b6 0x1fe45e807f00aa 0xd220edc3790eb9) (w 0x383c146810f0442 0xebc5048aff02ba 0x22ec44184c30d12 0x14c32a88b3116a)))) (q (q (q (w 0x98e4fb81db062a 0x22fa139c07f156d 0x1fc13182731c4a 0x11fa131c8bd03ba) (w 0x3dec24a850f0a36 0x1d743ac803b12e2 0x15473d81db04c6 0x22cc07c807f015a)) (q (w 0x1fc55a88b500a6 0x66401d40f9815a 0x1fc05680f90eba 0x1d64712824e815b) (w 0x1fc05681dd0e5e 0x17ec1b182ce80ff 0x8c404a8c98815b 0x130c14a8ae1081e))) (q (q (w 0x4b416740f9916a 0x95412c81998652 0x77614a8bef0d52 0x9e412582490331) (w 0x252c3ee81dd0dba 0x1cd43de88270686 0xa542078c5102ba 0x3e417686610986)) (q (w 0x14f445a889b1166 0x1af42fc86310e92 0x3b3457483611186 0x14c02a807f0ece) (w 0x5944c040f99106 0xca412381ff1812 0x155c2a780db191a 0x2ba41b086310e66)))))) (q (q (q (q (q (w 0x198444d80531166 0xa542078c510f52 0x24d444d88b31162 0x1d9c76681e700a6) (w 0x1fc07c888300aa 0x36e02a876d117e 0x3a140308d350159 0x17842f1877d012a)) (q (w 0x1c2c628840f02ba 0x22cc45d84c3052a 0x230c44188b51136 0x170c61583f480c3) (w 0x154284850f0a2e 0x4fc539854e815b 0x7b40518e5a81f3 0xb2417189291afe))) (q (q (w 0x26dc1308f6d10aa 0xec362876106c2 0x226c45d829501f2 0xd5422380871186) (w 0x3b340278061015a 0x220c02980550ece 0x1db403f80db117e 0x77c21b404f80aa)) (q (w 0x2ba41bf828881b7 0x5963628ac481f3 0x59407c8c450159 0x14c50d88b2815b) (w 0x664383840a8333 0x3a4c343840f02f6 0x226c45988bb0076 0x3e402988c3116a)))) (q (q (q (w 0x1540b2876701b6 0x22fc03f804f015a 0x19ba027c0550eda 0x1db43b386c3148a) (w 0x13e03f804f00aa 0x1d7401d81f500a9 0x36e76680ad831a 0x143c2aa85171b01)) (q (w 0xec0a181410a12 0x3e602a875d02ee 0x3e40308dcd1569 0x14c54a80db015a) (w 0x1bea030c07f009e 0x22fa056c675105a 0x1fc027806103d2 0x230403f804f1b9e))) (q (q (w 0x2612030cbad009f 0x38244ff854f0aae 0x14c02a804f0226 0x3f540b48c8d00c2) (w 0x13c08983330ed6 0x272030c05300aa 0x1fe4418839052a 0x26ec0b48ab500c1)) (q (w 0x1543b580530226 0x14e462804f809e 0x15609481270591 0x1422030c68b0739) (w 0x42c4a0409d9d92 0xea458c40db8086 0x3e65278d210b76 0x1c2c3cd8b991091))))) (q (q (q (q (w 0x28840ce82a5068e 0x5e436685d91416 0x16c15a41299ade 0x7c20b4c2f50526) (w 0x3405b8187035a 0x3e62cb80f8816f 0xec05b83e51b8d 0x2de005818713da)) (q (w 0x5de26284c311cd 0x1caa032c04f00c9 0xa346a6417b8c3a 0x24142ac88e2831b) (w 0x3a620ccc8d911f6 0x1b746c882250392 0x198c6c141c992fe 0x31e46e8833083bb))) (q (q (w 0x53c03d80ce83bf 0x1464284407b814a 0x79e0c889fc829f 0x230c0f4c55f1165) (w 0x7d60bb8ada83db 0x1c0a0ffc6b51d35 0x20dc16642318972 0x3fec44d4249968e)) (q (w 0x7d40bb88d68497 0x3a2c01c81fe82ef 0x50466c41f587e6 0x226a0ffc335065e) (w 0x13c0bb407f80fe 0x169c61c417796b6 0x9562638d2c849f 0x225a131c8f11185)))) (q (q (q (w 0x398401d42739fde 0x10e02185e88513 0x1b41538c990e15 0x28443c587b30086) (w 0x137c117810b08be 0x10e2628ceb0e66 0x552036c04f116d 0xa9e2e585d3023a)) (q (w 0x26b44dc80a71d39 0x64435b8ac6859b 0x28c70f41e783ce 0x15a449142cf814e) (w 0x2dc00642d191ca 0x5c18280a70146 0x82c72640a38a3e 0x188463f40b7804e))) (q (q (w 0x157c26f42ed8a56 0x12ec3128426860f 0xc3e22b84de8613 0xac4085822f0fc5) (w 0x19845754319856a 0xcf61dc883a865b 0xea1a8c0390715 0x96c3a843579b9e)) (q (w 0x3d401d43598e9a 0x138a07ac37f0702 0xd6e3c08bdf071e 0x2d9a1b1c06d1189) (w 0x469582b10216 0xf8405142b182f2 0x14b400b83088147 0xdce3b6875e8613))))))) (q (q (q (q (q (q (w 0x22221c7c2fb1709 0x2ce21cec8a1052a 0x1d54496439f87ce 0x12ec29b43d7980a) (w 0x31021f0c5d10b9e 0x5d21f2c1b50c32 0x12e437c4175821e 0x157c76743f38ce6)) (q (w 0x1026075855287eb 0x143c28483e90a75 0x10361f785068817 0x105e1f183bf083d) (w 0x1d3a20dc5e11715 0xcd21b4c6a306d2 0x1741d5441d8426 0x33a426f83b500ce))) (q (q (w 0xa3415543ab898a 0xed62cc88b88557 0x22da20fc77f1071 0x294c41c4435898a) (w 0xe2a21bc8b51106 0x50619a832f0282 0x72670986650391 0x1122220c37519bd)) (q (w 0x1126324864f08d2 0x226a234c6bf164d 0xec44a5446b86ee 0xdc1a843b18f02) (w 0x175c2ee81a686a3 0x1a4481f86da88db 0x4f409d82e088ff 0xae40878c8e8903)))) (q (q (q (w 0xbd469585ef02d2 0x1c240ba449180d2 0x199424884e313a2 0x2dca0bac06905ea) (w 0xbfc75744918016 0x1de03b800c8933 0x114219ec33d1079 0x1f6440180330b5a)) (q (w 0x22ca228c48303fa 0x2ac0064435886a 0x215417888b08157 0x3bc23244a39072) (w 0x230a232c2670736 0x6bc4c344a999da 0x139e36189e08983 0x394a20fc41f1165))) (q (q (w 0x157c4e744e9827a 0xa341d788bc89d7 0xfbc30544ed90d6 0x13ee125874e89e3) (w 0x144e004803712f9 0xec5ed82d315cd 0x1de41b245138a26 0x23145e484fa86cb)) (q (w 0x44c027808b02f6 0x18340ec870089f7 0x764343903683b3 0x1dc425d872d02f6) (w 0x13c04587530a56 0x14c27d81130c3a 0x33c403f41d98e1a 0x14ce435824b1106))))) (q (q (q (q (w 0x28142488239031d 0x14cc18081b518be 0x13c04581d90036 0x63e38881130c3a) (w 0x92c0e98ef71c6d 0x13c045811302f6 0x141c28c875283a7 0x44c38685131d5a)) (q (w 0x74c0f881af03b3 0x5ec27d861d0502 0x7620e9c113031e 0x5ec30e81af0366) (w 0x1c8a180c113031e 0x329c28c850906ca 0x286428443658226 0x6dc027808b0e4e))) (q (q (w 0x18740f983650016 0x6c1808113031e 0x864180816e836f 0xa04027808b0506) (w 0x6c0e981e109f6 0x6dc14081d9036e 0x63c0bd84fb0c3a 0x44c0c78c2d0226)) (q (w 0x22c81b88c482df 0x63e089817b009e 0x14220dbc0a51d01 0x63a0e9c521014e) (w 0x4fc0ad418f8d0e 0x54438889eb018e 0xdc653852f1df2 0xc2c089861d009e)))) (q (q (q (w 0x171c06940c782de 0x23442a6835510c2 0xc2c29786d505a6 0x31c01d8ca70c3a) (w 0x13c045811302de 0x22e089818f01f6 0x3a7430840c78e1e 0x29b403e815681f7)) (q (w 0x1f616d80d701aa 0xc601780310d49 0x41e083810f0b79 0x17c20adc35903a9) (w 0x5be382873309ae 0x63e01d86bf13e5 0x63a0eac4c31349 0xb44483418f919e))) (q (q (w 0x78647c88dc83b3 0x3f541be837b06ad 0x165c47942198ed6 0x24aa140c8fb120a) (w 0x7b445b42d1802e 0x2d600380b48603 0x3f2003c00701f9 0xf400640098012)) (q (w 0x1c6038800c807b 0x32079c0f30019 0x3b400640e781ce 0x3b635e8646801b) (w 0x11fa07ec04f1bdd 0x8c0e4430b8bae 0xd561fe84de8393 0xec21abc0e71ebd)))))) (q (q (q (q (q (w 0x1e0c2f985f102f2 0xec63b38c7286cb 0xff63828709017d 0x11fe14980630569) (w 0x16f2021c04319d1 0x3f72248c5a319fa 0x117c39944d7997e 0x138227dc571149e)) (q (w 0x5f45e5451380ce 0xff4638417d8cca 0x31bc7ea453382f2 0x14e60a180b48a6b) (w 0x32422a5c1330ea1 0x154e52084df17a2 0x1c2c4d382a50e69 0x42c67442a58bae))) (q (q (w 0x2b45dd455d8692 0xf4a2b5c6ab1882 0xa3466145818d42 0x1a4008458385d2) (w 0x118422d84e5080e 0x5e45d0878f1422 0x17d4503817f0302 0x30a2c6c3b90e0a)) (q (w 0x118422c8365175e 0x36fc16c40238046 0x272c3508cdc8187 0x7740c085f686cb) (w 0xfc428344599422 0x222cfc5110b37 0x1a004cfc9027e 0x35f2004c009027e)))) (q (q (q (w 0x2a474045bb8b62 0xfbc1f882ce8b83 0x170e17f85c0859f 0x1c44199808b1f19) (w 0x157c02145c7809e 0x17862af8abc8087 0x32ea2f7c55b12b5 0x159458645fb8672)) (q (w 0x188e2c58d4a8c23 0x124508831b1d81 0x16f43858545024e 0x8bc26584ff020e) (w 0x1262cb855b0e6e 0x352083c2c30e15 0x11c42e540d58236 0x389455b431b8972))) (q (q (w 0x18ae6f185068c53 0x180630082590bf9 0x132c2d4808f09fd 0x16a65838798811f) (w 0xeac1a0865f0e71 0xeae2af83af0536 0x1d6435c821913b5 0xdf41bd803b0ed6)) (q (w 0x14ac33e85191faa 0xdf677188ee86f7 0x1cbc48481e11411 0x2ae438a88968c5b) (w 0x22142eb870b1526 0xdf42eb8a1f110e 0x1d240bb837b1136 0x1464297852b0a4a))))) (q (q (q (q (w 0x784528437d9176 0x5dc02788cd11ba 0x22120f0c70d0e92 0x277462e464b943e) (w 0xdf43a48177052a 0x1464292837b1136 0x225c1dc83f486fb 0x192c1be88871116)) (q (w 0x13c38681e10bae 0x1d2429281770a56 0x78628c837b1136 0xdf6487862d1215) (w 0x20e445b83ab1179 0x22cc461837d1162 0x226c3a48177009e 0x1494295852f1c4a))) (q (q (w 0x1dac29a837b0a32 0x7841bf83810076 0x1fa0f0c70d1faa 0x1c34425407f86c2) (w 0x20f419e84df0abe 0x14ac297804f1082 0x1d2428c852502ee 0x22541dc8306867b)) (q (w 0x1c6c44388851116 0xc1e3a48177009e 0xc1c19e82e700fd 0x14bc29285191bd6) (w 0x1fe1bd8fd50a56 0x1fc1bf8381015d 0x1fe0f08fd50ed6 0x1ce2057c26f1edd)))) (q (q (q (w 0x155c7e788bf0cc2 0xe0c5d6813d0b9e 0x1fc3b585350d5a 0x1c446de8fd504de) (w 0x1c3c0bb8c5c83c3 0x226c14787491b82 0x13ba173c1e11bd6 0x23cc48b8f7715ea)) (q (w 0x1c34388871b112a 0x3f3c39c43079bd6 0x3704388876b060e 0x173c2ab870d1e26) (w 0x1b1c01d813d0702 0x1dac0f082e70d66 0x3f54137836100fe 0x13b444141e19b7a))) (q (q (w 0x19f410c83791176 0x1c3c388817703c2 0x7866e087491faa 0xce419f832f1135) (w 0xb9e01b84e88433 0x37040f082371b79 0x3f54173803a846f 0x8dc35986c90d8e)) (q (w 0x7846de807f0ed6 0x7863b389f680ff 0x8de2cb8b691a09 0x37606e8e0d0df9) (w 0x2702173c70f0665 0x463e43078c3e 0x16741b1433d80de 0x187c502437b8b2e))))))))) (q (q (q (q (q (q (q (q (w 0xdfe03b8f5e86fb 0x226c7f689b31bd5 0xe0639788d90666 0x86c35589e70271) (w 0x155c1c080c70c3a 0x22ca063c8d904e2 0x273c46141398e2e 0x2460488d0c84e3)) (q (w 0x11d21c0cf350a15 0xfc428487610286 0x294446b43ab8c16 0x3d474a43f59192) (w 0xc6c38783c681eb 0x6417684290742 0x12ec3b886210a56 0xc6e06685d28033))) (q (q (w 0x1dc439684bb190a 0xf1e00c852b0c42 0x33d41d0831b05d9 0x1dc439680190976) (w 0xc6e1e3852b0c42 0x31ec0668d8905d9 0x18843b8872d0636 0xf1c38780190a56)) (q (w 0xac23987028033 0x1dc425d83c70032 0x3a9c19740198c42 0x504135860c819b) (w 0x1d320ffc32f03fe 0x37432442ed9706 0xc6e710835681bb 0xd5e3138fcd05b5)))) (q (q (q (w 0x47c20484471ebd 0x314580411f8246 0xc3624e830c818b 0x17741d0c29b0e15) (w 0x102617f8d26878f 0x11d601580270b25 0x2e8a1cac3930729 0xc04537449d9df2)) (q (w 0x14bc3d644e98e5e 0x20e2276c52b0a32 0x207c0348855093a 0x13b439682e30566) (w 0x26cc45f86150ee2 0xa7c18a84a91166 0x44c19f872f051e 0xbc07242b389d2))) (q (q (w 0x12a638782b2893b 0x13a619f898d1171 0x1cda06fc0df064d 0x1cbc27488f704c6) (w 0x366a193c04f067e 0x13a62a08b9902be 0x37e5c6863301bd 0x12ec0c88d8f037d)) (q (w 0x1bec306860b0966 0x18ac4cc41918df2 0x4ec4c944ed8a22 0x172c2e783730966) (w 0xc8c288899906c2 0x22dc2658541116a 0x13c397828f0602 0x1cdc2ab83270eda))))) (q (q (q (q (w 0x1acc62e44ef867e 0x197c06f450b8d5a 0x81419040df8bce 0x37c45e864903ee) (w 0xa3c45b870b0a16 0x1944193876d009e 0xcfc39b8d9f08c2 0x12aa06fcbe309de)) (q (w 0x13a46a942059812 0xcfc39b8d9f051e 0x275c24e8222864f 0x1c2c072812f0956) (w 0x367c14784d900c6 0x157c6bc833f0e6e 0x1ecc3ec833d1f56 0x31c43c5879f0f82))) (q (q (w 0x367c230828f17e2 0xadc19f8737021a 0x367c7f38631067e 0x32645474223851e) (w 0x1184385822300b6 0xadc39b810d1b3e 0x1e2a02dc28f067e 0x367c23087b317e2)) (q (w 0x2302111c33f0e6e 0x114111806f05ea 0x2a9c254805b09b2 0xcfc15b8737021a) (w 0x3cd47af4045851e 0x34c296801c80b7 0xc9c3cd406f819e 0xcfc39b84610aca)))) (q (q (q (w 0x4360228d9f045a 0x1e22111c6990c6d 0x1c2c3ec84cf099a 0x8b451085eb1f56) (w 0xbc0978204856f 0x28847d5804d01ca 0x1f643c587c1051e 0xcfc39b84610f3e)) (q (w 0xbe0228d9f045a 0xba026cd4f0c19 0x12a446040e58a82 0x275c0af80e4840b) (w 0xcfc39b80450956 0xbc000841081cb 0x1c2c072836b021a 0xa3c3c585eb0f82))) (q (q (w 0x1cdc2308045045a 0x22d2017cd9f067e 0x57c41c8b85056e 0xb8c17a8d3b06c2) (w 0x40c60583231b36 0x367c022828f005e 0x81419f84a90e6e 0xf6a017c0df118a)) (q (w 0x31240cb89c50912 0x3963c38278808b 0x1bec056825d0509 0x1aac33880ad8c92) (w 0x4360c98c408207 0xb82102c4c516d5 0xb212ec2d90812 0x1ae471f400d801a)))))) (q (q (q (q (q (w 0xade3b68cd31586 0xeaa193c57116ad 0xcf635e8a950e3e 0x10ac575865101d9) (w 0x30e4471433f8a86 0x6646ee88f30502 0x1c3c4b7804f00fe 0x182c1e5833d0ec6)) (q (w 0x40da140c61d0d7a 0x273a176c2ed0666 0x230a19ec8c30602 0xcf4199889b1366) (w 0x22fc386870f1bd6 0x22e42ce8c38867b 0x1c3c46288b51166 0xeac0e98bda8757))) (q (q (w 0xa0410d833d1df2 0x194477441d38796 0x21401484bd0df2 0x2c5470c40299ebe) (w 0x1c7c01480e71676 0x1c4438788c30a12 0x38840a786ab185a 0x187462081af0e1a)) (q (w 0x1cda014c21b0076 0xccc4618fcf018e 0x2140cc8270810b 0x1c34388870f117e) (w 0x394c3908286810b 0x53c710813b035e 0x6c01480850a32 0xfbc1f88c2d0076)))) (q (q (q (w 0xa60e9821b0c3a 0x31e44d84a91185 0x22d44598301141d 0xa406382e71072) (w 0x1c343878deb03a6 0x1c3c17688c48053 0x182c343817b0502 0x212063c61d0052)) (q (w 0x2ea406385070a32 0xfd2014c61d0052 0x3340a0408589fa 0xb2063c035006e) (w 0x82c07980e9087a 0x175c10140e78426 0xe24137846481d3 0xb14550413b9e06))) (q (q (w 0x2540ea875106b2 0x9844cf414f977e 0xa620bdc61713fa 0x147c2834199852e) (w 0x3a7474641d387d2 0xca4080812c8437 0xe7466141018642 0xd6454d8c16825b)) (q (w 0xca4110863484e3 0x11c3ec870b15a6 0x122c5e780330096 0xd9c5ba8ca51986) (w 0x12e14a893712d6 0xb620c7c61f031d 0xa1214cc2dd0a72 0x62162c6ff1d42))))) (q (q (q (q (w 0xdec45a40199df2 0x8b474c42e79172 0xc861dc89810be2 0xcf632f865d1421) (w 0xcc412f811f06bd 0x47e07b803518f2 0x8521bdc10f1091 0x884191439d869e)) (q (w 0x1e8c0a642218652 0xb5616a8f5e829b 0x26fa191c7d51259 0x10ca1d5c3791306) (w 0x19ec3a343238646 0x54404f80d087eb 0x34602e8d2c813f 0xfae1d283eb0825))) (q (q (w 0x3a6a204c6951259 0x104630b86b302f6 0x104e1e084ad0851 0x7c60f8823903e5) (w 0x7c40d6902b01a9 0x104c0168db1077e 0x109a06ac01705fe 0x295a11cc3e70962)) (q (w 0x106c53f43bf85e6 0x106e33089008827 0x24b221ec1150011 0x1da44cf44618f8e) (w 0xf7e13283de88cb 0x182c1f383e30892 0x122e02786bd0c1a 0x24ea24ec3bd0be9)))) (q (q (q (w 0x300464c44a99036 0x12b614682048957 0x122a08cc11902b1 0xb9c21b41598502) (w 0x10de159889a8503 0x93c1e58ba912b5 0x22d459a8333116e 0x377446284d50ad2)) (q (w 0x186c45c856905ce 0x13ac45f424f985a 0x4114441448b916e 0x21ac274c5d709b3) (w 0x1c44277c8bb098a 0x93c26a8113116e 0x13f62b48abe849f 0x1c442e3802905c9))) (q (q (w 0x22dc199889b0226 0x22e426a824f09fa 0x22e462788be849f 0x37ac26a82b289fb) (w 0x4bc24287ea8567 0x12161ac85430a8a 0x36842a2812f0fd5 0x142e2cc875106b2)) (q (w 0x16643a884850e99 0x226c19988b7098a 0x231426a85690566 0x93e12782c11172) (w 0x15a445f8a911161 0x2fac44d42b39172 0x93c6f588b906f2 0x13f2242c24f0eba))))))) (q (q (q (q (q (q (w 0x1216242824f0ed2 0x182c1e584d50109 0x5647f38d5a810b 0x13c45c84d50c36) (w 0x22c20acc485049e 0x1a1c45f8fe7145a 0x22e43ac89ff152a 0x21227ec159049e)) (q (w 0xb9c27e87570e3a 0x22dc26288b90ad2 0x2160ac824f009e 0x99c751844912b5) (w 0x3b2c01c86c904d6 0x22e42b480850a42 0xaca042c24f009e 0x119445f42678dae))) (q (q (w 0x564042824f04ce 0x30b44ff82b2810b 0x12140428281049e 0x22dc26284e8810b) (w 0x93c6f588bb009e 0x12042c485010a 0x22ea002cc3917a2 0x333a0acc4c509d2)) (q (w 0x11d4826811d027a 0x1c442e585d3054e 0x14ac00c84bb0ee2 0x13ac45b40198666) (w 0x122a127c4d50666 0x1cbc26a80190666 0x35244624019810a 0x6421b42679136)))) (q (q (q (w 0x66388886b09aa 0xa608980290115 0x22e6f580190945 0x157c26280190f5d) (w 0xa626a8029116e 0x93c133408b8116 0xa40428deb00fe 0xb3c284424f917e)) (q (w 0x14bc30a82678a0e 0xa06042808b049e 0x214045852f0a11 0xacc05481588567) (w 0x13541408113116e 0x35a140c08b1bd6 0xace0a880d7814a 0x174c23a81212075))) (q (q (w 0x1922167c0d91cea 0x1ac458a8f111fe2 0xacc01d82cf02a6 0x192470686fe859f) (w 0x36409085d48667 0x12cc1998b1502a6 0x256c1678e6d0072 0x564181872d0566)) (q (w 0x1cbc08988b70abe 0x93c3b8852f1bd6 0x640458029003a 0x7d206cc4d5010a) (w 0x183430581bf0016 0x231434382ec8017 0x1854396830309aa 0x93c3b8852f01b2))))) (q (q (q (q (w 0x21403f82810116 0x99410c873480ff 0x1834005865104d6 0x1cb4181807f0322) (w 0x1dc414080d90c2a 0x22c2978029049e 0x2e00c80851bd6 0x3ba00cc02b0461)) (q (w 0x2c459402985a6 0x3540d5803a8017 0x21601987de80ff 0x185c51d840d0701) (w 0x357a045c51707d2 0x3662eb89c50c02 0x1faa077c49104e1 0x27a089c491179a))) (q (q (w 0x7940d7803b0236 0x1bf20acc01703de 0xfa428741918d56 0x269427d894c837f) (w 0x7be09b8bbe83cb 0x2aea0fac0970592 0x76a10ccd0712ce 0x10f419742318ece)) (q (w 0x364414b82c6849f 0x14a4312807e84cb 0x175c1b284d680ff 0x9c62b4873684d7) (w 0xa063c987a3081d 0x179422984830f2d 0x3214bc6390c76 0x39c01d84390886)))) (q (q (q (w 0x3292006c2110416 0x22449840e7851a 0x32da044cb75011a 0x1b7418581d70142) (w 0x27ec3298a1d0c6e 0x10f419b408d9c26 0x10420ebc0cd0143 0x100a164c4bb0eda)) (q (w 0x357a167c7a31a16 0xf544ec86030bc6 0x346a169c68f1346 0x53437042ed8326) (w 0x7be09981ee8607 0x137c031802310a5 0xee42c68c8109c6 0x5a464c8ed080c7))) (q (q (w 0xc2e5f8817f1422 0x135a1c0c115000d 0x31545828da117ea 0x7e60fc8296881f) (w 0x60a07dc3f101f5 0x1ccc39a856f0456 0xfc3c040938126 0xa5e12b87ea8307)) (q (w 0x101c0ba8ba701c1 0x5fc0c08179018a 0x175c25289811b16 0x2c8423440c58772) (w 0x18fc043850e81c3 0x52e5ae814a82eb 0xc62d180310e99 0xef2203c2930f09)))))) (q (q (q (q (q (w 0x17b4271441188ae 0x45e744378e0a 0x64d582950096 0x32c16a80f31a9d) (w 0x3aa45c282e1070e 0x2a45c7850f07de 0x7f465b863a8097 0x332065c7a91002)) (q (w 0x19343248141092a 0x350445a42d595f2 0x2e00588c28873 0x2a21ec5591171) (w 0x2bac45c400b8e1a 0x5b40508aec8887 0x48e091835e8143 0x3362005c70f0015))) (q (q (w 0x369c45c435f89ce 0x114e04a87828893 0x22ca22bc9530eb9 0x147445f443d887a) (w 0x156c45c446590aa 0x6660cc879a88d3 0x8ca0fec46103f9 0x19c647416b82d6)) (q (w 0x164a033c4df09c2 0x10a408e847100fe 0x14b415985d30b96 0x189417f804f0976) (w 0xdd4041407f802e 0x1c47af40838422 0x1924006864680e3 0x1a1c71182e0801b)))) (q (q (q (w 0xcbc1c08336823b 0x1b1c122890e8467 0xde417081931b72 0x3b5c11942458d0e) (w 0x85c01380088703 0x2c460400984be 0x243c2f788fc804f 0x243a230cab10bfe)) (q (w 0x3f9c221411d823a 0x22dc67b811d08e3 0xde417081b5009e 0x24127411d856e) (w 0x327443b400984be 0x93e558863910be 0xde4170826d19ed 0x7dc31c890884db))) (q (q (w 0x3c8419c8c7515b2 0x1b9c3b08687048a 0x97c0e0811d1e26 0x2ac41bc82e10326) (w 0x1a1c230411d84da 0x8cc3738cf7056e 0x22dc08e816d066e 0xde41708193009e)) (q (w 0x5b6005877a823b 0xea41d1829f08c9 0x85c015844d074e 0x15942b1833918ea) (w 0x3cc46187331e42 0x1a1c30486c70076 0x13c45b8f1319ee 0xe1c12f81b5062a))))) (q (q (q (q (w 0x4741bc82e1037a 0xadc23888c28057 0xae02788b70056 0xadc0278471116d) (w 0x9a467b40f39186 0xac1bc803903ae 0x2014471411d809e 0x1cca0e0c917123a)) (q (w 0x1dec28b81c10602 0xec0ed84970a0e 0x1d844df83ab027e 0x3c4c38b82fb0576) (w 0x240508da501e6 0x13c1bc802b023a 0x2946f8413f8016 0x2c3438313049e))) (q (q (w 0x3aac56e83aa8383 0x149a0ebcda505fe 0x75c3f780b501fa 0x3c4c3b081c105fe) (w 0x7dc0508da501e6 0xac08e80090702 0x4fc38c804f06f2 0x1a1c31c40a18016)) (q (w 0x28448b8fa10ec2 0x474004838103ee 0xde402780f31e26 0x104c5a940098056) (w 0x2302015c5f9051a 0x3282050c00b1afe 0x189415740b58bae 0x22e4131860481e7)))) (q (q (q (w 0x36a07ec20f009e 0xc9c2f483b30682 0xf1c26f827109c2 0x98c07e84351166) (w 0x13c45c88c31136 0x83c45c40db841e 0x42c674813881fb 0x19ac33687370692)) (q (w 0xc54461826310d6 0x98c399804f116e 0x3f406d804f1186 0x230c19f88b68217) (w 0x47602780fd04c6 0x154071842b0a8d 0x220c69d87bd01da 0x33dc5c386510b7a))) (q (q (w 0x1cdc1a3834515d6 0x134c45a8c9f1162 0x22dc08e87090996 0x230c06d83150d5a) (w 0x42c02780fd04c6 0xa3407040558016 0x220c69d836112d2 0x1541738cf715d2)) (q (w 0x42c10780db0d5a 0x2c2435340558016 0x68452f89c50912 0x1e6c38588271732) (w 0xd1c1a2866b1422 0x34ec14687370e66 0x13c45b87491106 0x33da070c00b0bae)))))))) (q (q (q (q (q (q (w 0x15445d80e10d5a 0x3f446182630216 0x13c31886d701b6 0xa430540558dc6) (w 0x36e0c3898e8053 0x14ea070c00b0c5d 0x2c29b40e38016 0x3f6005877481db)) (q (w 0xc4a085c00b0ee5 0x2c188411d8016 0x7060058bb2827f 0x1920ebc00b1d69) (w 0x2c1fc40658016 0x83e00583e083ef 0x3c9a10bc00b0815 0xe64038400b8016))) (q (q (w 0x1fe3b6807e80e3 0xdf40f88cfb15a9 0xddc16d4233836a 0x9163388d030076) (w 0x12fc2e586711401 0x1dbc01d84970df2 0x5c15984bb163a 0x30ea12fc6250356)) (q (w 0x109c01b83cb14e2 0x9a600b862501e6 0x16fc01d814701ad 0xb9c134849b0962) (w 0x97c45c8c4b116a 0x35e31281ab002e 0x2ff435086a316c1 0x22f20a3c3d518ae)))) (q (q (q (w 0x2abc44d8fe1048a 0x130c2eb8c33116e 0x22c406b85291166 0xb0417188c5028e) (w 0x22e409280351696 0x20e405284f305ce 0x51e2fc800b05ea 0xb8c0a38abb05b5)) (q (w 0xbd441c80a5006e 0x3a0445d41478016 0xbd441c80a5028e 0x51e5a5800b05c6) (w 0x143a122c555116d 0xa2212fc00b0152 0x9b630f82330516 0x22cc1e585290849))) (q (q (w 0x38bc0438bbf0a06 0x22d41438cfb0072 0x7c40f98c4b05ce 0x14a445941f1802e) (w 0xb9c45a8bbf04d2 0x29401d81f38962 0x6ac62585f9010e 0x2c5a582dd03e2)) (q (w 0x21ac17a883905c6 0x7c6017889a8357 0x17ec2a2426986ee 0x22dc13184cb0e6e) (w 0x230c017889b023e 0x51c461802f08d6 0x312c17388b51172 0x6b443582f51072))))) (q (q (q (q (w 0x47e5a5800b0356 0x9c60058abb1c79 0xb6a143ca6b117d 0x17e4171811f04e2) (w 0xbd441c8c4b05ce 0x2c0d8803b10d6 0x22f208fc1ab1696 0x55c08885df1db6)) (q (w 0xa8c45b80cf0e16 0x138c2ab843d00b2 0xf2c21183a9149e 0x14a445984c31872) (w 0xb9c17180371876 0x20e462588b5002e 0x2d2c00584b105ea 0x3e2067c11f10d6))) (q (q (w 0x231402788b7087a 0x14a445980cf050e 0xb8c08f80371876 0xb9c45a80171172) (w 0x2c17a88391896 0xd8a01bc86b1696 0x22e40f982871a0a 0xec17388b50bf2)) (q (w 0x6c401b8087014a 0x20e462582e30356 0x2d2c005886b05ea 0x22cc21e814a806f) (w 0x14a403e40cf9172 0x384c27f8087019e 0x189445b88bf0996 0x22d4173803700ca)))) (q (q (q (w 0x2c1718c4b002e 0x21ac17a88391696 0x49c53d40378bf2 0x4244ea86930d22) (w 0x22d41738acf18b2 0x154445b407d9172 0x3e62a688b6819f 0x22ca084c557087a)) (q (w 0x2a45c8850f020a 0x20e400588bf00fa 0x22e401b88b105ea 0x2a7437e407d90d6) (w 0x255c2c3828316de 0x22dc33880650a9a 0x23145198599117a 0xf2c03e88b90432))) (q (q (w 0x2a45a5850f1b02 0xb9c00582f51072 0x19601b85f910d6 0x138416e87051545) (w 0x1944618737055a 0x143c1e58d810212 0xb9c5c880a91166 0xbd441c800b05c6)) (q (w 0x19643580370bf2 0x3d0a082c0550011 0x155c13188bd1c8a 0x41446280ef14f2) (w 0x2c397802f1136 0x1f443588b905ea 0x1a1c32340ef80ca 0x29e445e86710e9a)))))) (q (q (q (q (q (w 0x3bc4618219118a 0x3604032807d0016 0x2aa203ec0370bf2 0x13c30088c50a96) (w 0x283445b8705099e 0xb041ea8acf1a46 0xdc45882f50016 0x3be032886b1172)) (q (w 0x21ac17a825f1071 0x22dc3508052820b 0x22c46918c5901de 0xde03288b9006e) (w 0x1f401b81051169 0x51c13488c2806f 0x170c74e88b50932 0x6d417a88391a4a))) (q (q (w 0x2d2c43580371176 0x33f45af40538016 0x15bc2b6866906b2 0x8ca032ca6113aa) (w 0xb7a03ec0170c3e 0x140a077c1b5148e 0x21c0528c1d13c6 0x6d451888bd01de)) (q (w 0x1e2077c5c1116a 0x226c1e5828f1a66 0x22dc6d284cb1a42 0xb9c07788c5009e) (w 0x14c45f85c1116a 0x20e401b88bb036a 0xb8c43582f51172 0x9b201bcb4b0016)))) (q (q (q (w 0x230a029c1b5002e 0x176401788bd0762 0x132c44d828f0e16 0x6d402788b71b4a) (w 0x2b5203cc5c1116a 0x40aa077c3150276 0x164453a83ed12f2 0x27d47408c1f0076)) (q (w 0x6d4077889b15aa 0x20e42e083fb00f2 0x2f22077c2e305ea 0x41600586871a4a) (w 0x4143a7836115a9 0x20e403c88c501de 0x2d2c01b886b05ea 0x20e40db82e30016))) (q (q (w 0x2c5a5886b05ea 0xacc029407985c6 0x22c2029c0170a5a 0x2c171805300f2) (w 0xbd441c80371696 0x2abc3f5407990d6 0x29e468985b109ea 0x712077c3d90bbe)) (q (w 0x13c45b8da50996 0xb0417180ef118a 0x22f42ef81b1048e 0x340445a80791176) (w 0xdc43582f51072 0x22f4534800b1696 0x22f2027c0791176 0x3be03c88bb14d2))))) (q (q (q (q (w 0x230a027c04f0796 0x36941d8889b01be 0x21ac01b81b105c6 0x231206fc00b1696) (w 0x1ad41cf410580aa 0x3d630f80f48213 0x352088c6170471 0x1cbc5c040d58a52)) (q (w 0x51e01c81e6823f 0x112073c2e901cd 0x117401140458006 0x52e21f88b68047) (w 0x22da0abc447116d 0x15e445b41ab888a 0x6de2bd88b68363 0x22da0f3c57d116d))) (q (q (w 0x161c45b41f38afe 0x8e621d88b68467 0x22da07bc0f7116d 0x3ac45b40f181e2) (w 0x97e2c488b681d7 0x22da131c585116d 0x3ca445b42699822 0x9c67d888b684db)) (q (w 0x1a143c54f116d 0xbec03d40078a7a 0x366cc800c80f7 0xfaa0adc59d02b5) (w 0xa44158428987de 0x7e00f81c88517 0x22ca072c0e504f9 0x3e720e4c8b5147e)))) (q (q (w 0x33213ec8c50e26 0x22f4739803b0422 0x2a0425a84af1186 0x138c1d48421134e) (w 0xa3c15082a31136 0x14b417180170566 0x340445a88b30986 0x21ac17a88390796)) (w 0x22ec0058b4b006e 0x2a380f2 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,2576140868346676281985163791155224),(2,245140540929859007680048857141),(3,734173611150237787),(4,1148556459149582519),(5,12215287865),(6,1071986469458370715),(7,831929559864841930209755471897),(9,7869763114865550529410070061744152),(12,77380144848956865694507176),(15,508967237944975399),(17,28110366433419391318294546),(18,224855228514332),(19,120),(20,8781695141207252492488),(21,4340690698335638272637102639734837),(23,8389091381),(24,110621398472194730939392031),(25,222656339492894),(27,123157382897721),(30,13020446739),(33,68725584338968),(34,12027741054104078983203),(36,37782953694571326295695436),(37,1040449723973427353),(38,71939646596770361905701022),(39,8633886970644385374265),(40,106663500767381),(41,69823768022902696591040665),(42,17114734827),(43,58829375496245),(45,7932973750639003910292),(47,138550948233269),(48,69826572542026),(49,307038147283241838646953082908),(50,314474553079750608490246610968),(51,27808430166948362624114706),(53,414377900465627165),(54,2089050),(55,68008866511834724789567636),(56,7932973739093796274329),(57,873797844385079445),(58,3984960637415683489810),(59,873797844385112213),(60,127005673594937),(61,6752323569931961704584),(62,72544072477964496748748953),(63,631425591254523725793922982041),(64,116558635663509),(65,72846562340409222574235817),(66,167680758104094),(68,21103583714413311185912600431264325657),(69,8892371098751414640823),(70,34156213169751281841684533),(71,50033617788953),(72,572007186294038553),(73,1393943593009328013334959692753969721247047714),(78,972895730837864601),(79,557138306830746684840423358600),(80,12215058489),(81,4706051406344565178882789412642967),(85,873798943896756375),(86,77380144857966264643813544),(87,131405465510039),(89,1135039061720531028),(90,56630956449842),(91,1139541563380555949),(94,9445872506202152861883),(95,3615944675205281366052),(96,680074331736408072),(97,1044962119492493478),(98,36574175471427284531486773),(99,1144017671995867295),(101,529497642004687475308759737860960077316130),(102,927844889882189994),(103,120959836307546),(104,210472778704242210344397905941),(106,574468561166168297214259200153),(107,5132046386344012697156868478673049),(108,31132717862433863353253918),(109,815247751231381667),(110,596759038729742039199465996456),(111,9408897922472094933049),(112,131957033337000),(113,1008925627771322520),(114,1369164108997689384),(115,572023676820955183),(116,463918596079673397),(117,87421711769690),(118,977398781112287384),(119,8633886940957034201145),(120,102814874558554),(121,4888630232188014249613249960288409),(122,9408879919618994905257),(123,102815008776282),(124,14765604954),(125,72846340961481334323462302),(126,141304291885280),(128,85232590976020240381853719),(129,77380587593334282598015144),(130,16175161470),(131,441397847687356455),(132,132506654990537),(133,141304291885296),(134,1085496718383702055),(136,8892371093803075444872),(137,38386973855480580177051694),(140,123156108083349),(141,959373384130699413),(142,101716906541208),(143,1053965472335110204),(145,1135028614817284268),(148,563008783736537141),(150,529894558579941685179160387615),(156,1482836),(157,5152313940969350606445128260706462),(159,101717040758936),(160,9371792768990950310058),(163,77380144830941917362061487),(164,382843905034723349),(165,129206375243866),(166,29017208394613598349279262),(167,38386863152510236021415966),(171,129206240960602),(172,2587200901325506140908254995742686302023483545),(173,572025878663061589),(174,68727060734029),(177,33852911673072115048087580),(178,140203504623791),(180,544964694386090003),(181,128654538793125),(182,141304157569248),(183,68726725189715),(185,463899901496205347),(186,7932991730945941233717),(187,117661972283475),(189,77380661380308376802107567),(190,508953492036362281),(193,1769950939722211349),(196,72846340749793457857699976),(197,56826302738952798155849876),(198,441402796966076469),(199,1058472919515340958),(200,72846488553457669969150128),(204,2804202367019250974748),(206,6577430605),(207,62129319567395),(209,71939646596686239668559922),(210,92369178271801),(213,129206509461594),(216,123709890928730),(219,123709890863194),(220,8523323606392395554974),(223,127008023060630),(224,3825639465),(225,1080992568865448047),(226,102266661781586),(228,117661972054066),(229,837768493918904402),(231,29017208394613598349262876),(233,127008023060633),(234,69824827531343),(235,58639912838315223733813410),(236,9372081019710080008285),(237,140754602647735),(238,213312839983132),(239,9298014799895232462997),(240,1148557008704381115),(241,109958746955861),(242,2576175530970856381341202032869404),(243,139103322218586),(244,116556621914203),(246,138552692940891),(247,47834460577823),(248,12483272757),(249,123709890469978),(250,3210116305583805448223),(251,1148556459216994494),(252,18279075707227671459620113768492924956),(254,23576193511987594215571486),(255,76775349875214034392236202),(257,441400597942820917),(258,58829979689010),(263,633898146196772224905419948184),(266,103366643802266),(267,8523404686582072148118),(268,140204713058487),(269,8892375605648637223070),(272,279255615845802010),(273,4685959442312767225930),(280,1148557008301416631),(281,139103053652058),(282,1085498367852109997),(283,3579082731498988838933),(284,112713566543962),(287,103915929796773),(289,17046552638),(290,13557252186),(292,64684394222759312779304998),(293,139650460467263),(294,571987942156083236),(295,70730646760470012400336938),(298,25692736168623219899858962),(302,7896062248093545185435),(303,139103053258842),(305,121510330343514),(306,486422848375021603),(307,8892375605649644118169),(308,873787398689087578),(309,4686036001303449288732),(310,873801142919979098),(312,873787398823305306),(313,9298167936026592124982),(314,572019280452116521),(318,139654084739285),(319,5192893617573409747063214485872798),(320,38388006967736396056846366),(323,14765211738),(324,76775645045663052284354755),(325,25390246369237135664635928),(331,2877975834164675797022),(332,7896035226495579611288),(337,524947331820809735890780233779),(338,4612194984565821554741),(339,9445746394416664527000),(341,382836208453320729),(345,68010047175525681025196168),(347,140203907621051),(354,633898146676459625115962146984),(356,9408924972110761762984),(358,1085494518219350169),(359,2271867583673276902892168645165080),(360,65289410674559257953902742),(361,2576145825245690557121417525395486),(362,9372008968161745920170),(363,7822230218752418791460),(370,1144037462735388731),(371,15034138719),(373,481932994589155381),(374,1148536114761687079),(375,100063678767129),(376,382846104058011673),(382,1044962120767660190),(385,2292179709278222105185173809512478),(387,1071983718397567145),(388,8892344063958369771673),(389,309521583996694874627164569625),(390,62129588412495),(391,3579091739247865643085),(396,307042075775525145592115642404),(397,7932973739093930516628),(400,242661940177835235316827701276),(401,32039412254177979615526942),(402,37781736065328029788094490),(403,68725181661261),(405,1053959974777471156),(406,68727060832347),(409,633898146676459639960509989032),(414,1747465382212231196),(420,2804179850670448672796),(421,1035945576267989174),(423,112162871140533),(424,139651869827254),(426,3394583760616297144391),(427,8523323608043005337753),(428,8523595823),(429,14499523686938978713618),(430,138552223965370),(431,1076489516377096350),(433,1032282),(434,69825901379663),(436,69825901060143),(440,68725181472797),(441,1148550412104376510),(445,29017651170518961222033452),(447,7158151941202839290006),(450,139650796044470),(455,968378385771700377),(458,4631060530),(460,968380583385440407),(461,1071983718196240559),(462,918837140468916378),(464,53881573171235),(465,1053941280126369860),(469,77076917053675704140742808),(471,58830784970802),(472,1148557008972816567),(474,123153825914971),(475,68725181620297),(479,544964695325745172),(481,855784546662342809),(482,1053968771004825727),(483,5503410211),(484,8855491114250145751124),(486,51682885574723),(487,8892389092256921264297),(488,572004986935435337),(489,495452590436900937),(491,118479416290672174348853294),(495,100067035119783),(498,1085496718316200105),(505,77380144857965714686615757),(506,9445872508950931939516),(507,128657893859413),(510,382851601817575460),(512,9372081028507381432372),(513,277327585897616809435079098376),(515,1787965339506991138),(516,14462819373070820950046),(518,127008090284227),(519,572025879065796667),(520,97926570480519812097810498),(522,139100703965266),(523,70126220906305177406480579),(525,1080987064260730976),(526,1058449279075770522),(527,954846690060943413),(534,32342123319906909152313362),(535,33854018603831621241389086),(539,54431530131476),(540,117656267898971),(542,123159530152027),(544,1058448729051619482),(545,123153691803739),(548,1008876143908708432),(552,2576101250941131395784070798860322),(553,1769969085221101591),(554,817073675336435017756311044138),(555,1153061708380332219),(556,14315182349742510612508),(563,846779545894019226),(564,123153691680859),(566,1324112719359836199),(567,9445818464106941358256),(568,128657893859419),(574,62129655504975),(575,382836758209134611),(576,100616455331999),(584,69825498677279),(588,7010586999661312336025),(590,97926607328967565196673060),(591,77380144857966262831407275),(592,508967238280781897),(596,38387527208270343327563806),(597,1751954687181643797),(598,481935193612410933),(603,572013784102264911),(607,596759038582046463027678879880),(608,1040449724912836771),(619,38388006922696549210505244),(620,100062135468085),(621,9298212978621948969053),(627,140203773485214),(630,1153061707440644309),(631,1035927981933682773),(632,1071984270166909123),(636,69826572542014),(637,68725315903565),(642,572004986935361567),(645,314467903397424398024279801910),(649,414377900465430553),(650,8302025742198462685332),(664,8892375605648972603550),(665,46733002711075),(677,69825296850967),(681,27808503967456348340584482),(686,309512516020030101179806941228),(693,77380144844453266469634219),(698,102266662002796),(704,572013784102199369),(705,572023676820955167),(709,123709890928812),(711,139103322218668),(717,127008090284239),(719,1040455223410860239),(722,56630956449871),(724,38388006958741292705046581),(729,29017724957496355705962526),(732,3136315825087020687397),(733,69824827506719),(737,1040449723704877209),(740,16108044397),(752,68725584339017),(768,56631426072623),(775,900812289283104805),(776,68725584076829),(785,9445818456958840676524),(788,140754603090107),(799,544969643463712790),(813,69826370723879),(820,68727060471853),(827,139104127639708),(832,1071985916682657967),(870,7181082669),(872,8855491107653075984456),(884,14352008288843187314722),(889,10182981076687983411221),(890,128657894572157),(891,68726657818665),(914,8633977015148269445156),(958,213859441066002),(960,216058464321554),(961,26374594578),(966,224855362748446),(969,69826572148783),(973,217708402933788),(974,220457316237342),(975,222656205258780),(976,3186967),(977,213860246470686),(978,8781695141204769185957),(979,217708537167902),(980,3186987),(981,309507981736482249234144673822),(984,3252501),(987,3252503),(989,3350807),(991,572009385183273033),(993,123709488029849),(994,213860850753570),(995,3219755),(999,3252519),(1001,8302025743848535466137),(1002,3219787),(1003,3219805),(1013,2877975834164675854366),(1017,2190737947072354134568794595860508),(1018,3252549),(1020,3187015),(1024,3187019),(1027,59380540481577),(1032,130857655943341),(1033,102265051635863),(1034,1135039063197188132),(1037,8523489359),(1038,1148544912398442654),(1041,1080992565644075062),(1042,1058448727910678691),(1043,3187055),(1044,9298240007917838893258),(1046,1071986469458288813),(1055,837769598329438290),(1057,123709488226505),(1060,29017651170518961221894172),(1062,65300556622939184350594878148119642171),(1127,1058473471284469929),(1130,131956831412349),(1153,4827797864399965168033296104538263),(1171,98964167139383),(1174,215509513912350),(1176,31132717844420014532444178),(1178,127008694264009),(1179,69826370822199),(1183,3136257270044453732370),(1185,25692477869176789232009237),(1188,2804125800877313556508),(1189,216059135492124),(1190,2878034374362090684444),(1191,828761848244838421),(1194,441400597942853685),(1197,15704498268),(1200,140203705983135),(1204,140201558532283),(1205,69825297080375),(1206,60480320782378),(1209,68726859587658),(1211,62129789820970),(1216,53881774612516),(1221,6912770084),(1224,1040432131384615062),(1229,69825498669118),(1230,127008023011478),(1233,69826572378191),(1234,69824827506767),(1235,68727060881444),(1236,123707340300374),(1237,8523472958),(1238,1040449724912705686),(1239,139104396091548),(1240,123709488177302),(1243,113262516822174),(1244,1085498367583903945),(1246,69825498636350),(1248,1071984270166646953),(1249,69826572509222),(1250,6912786470),(1251,7382818886),(1252,69826572509254),(1254,252231819259576340),(1255,8389533788),(1256,4464494909193460293657),(1260,495452590436966473),(1266,8523287544602980450359),(1267,1085495069049020623),(1268,16040058942),(1272,50583239729188),(1274,842274297670394025),(1280,1067481769648562348),(1283,59380205264969),(1286,463922444504809545),(1288,213310356422684),(1289,1040435979809530006),(1294,7584178244),(1295,53881573171255),(1301,69826169856038),(1302,508967238280945737),(1303,69826371133527),(1305,69826169856070),(1317,69826572542046),(1318,436899197473169488),(1319,50583374045252),(1320,50583239802953),(1326,463922444504834121),(1327,60480052191267),(1331,59380540547113),(1333,69826572509278),(1338,117661368910023),(1340,69826169856094),(1341,2877899259225504448536),(1342,463918595878494230),(1345,60480052453449),(1346,1071984270166532259),(1348,46734613487686),(1350,900803494532522037),(1354,140754603040999),(1355,8523409190180558913694),(1356,68727060938832),(1358,16039862342),(1359,127008023158985),(1362,62128984006692),(1364,23576045938027306682605586),(1367,53881573171253),(1368,15705358435),(1369,118210789105823),(1372,102266796671027),(1380,112712626946228),(1382,69824827285535),(1383,463922444504735766),(1384,100064081854523),(1387,11953976594708134690852),(1388,7382818854),(1391,94015828377707),(1393,1058450378654703779),(1394,69826371133531),(1397,68726725288027),(1399,508967788036612144),(1403,1053958868621434964),(1405,188183812962219461623519969308),(1409,3431364644477501587485),(1410,69825498406943),(1411,69825498374175),(1412,499930348655099951),(1413,8301940156211544694937),(1415,68725986730013),(1416,562980743303954461),(1417,1139539911093215405),(1418,132507057873052),(1419,963886874597425235),(1430,7248633924),(1432,1144042956669296708),(1433,16107003940),(1434,102266796236894),(1435,1144037465017237686),(1437,1085498367852232860),(1438,8892402629444485013660),(1440,4464440855001540362265),(1441,59380809244745),(1442,1071985916682657955),(1445,98967321780281),(1446,1906771832616264286537480967405586),(1447,1071984270166909135),(1448,126458199302230),(1450,56630352207925),(1452,53332018872397),(1454,436896998315434013),(1455,2576175533992838726853761161199640),(1458,3468397758508429402131),(1461,7181320242),(1462,38386272807148185243189276),(1464,131956831412335),(1466,571989592027619350),(1467,53332421550100),(1468,436899197338689561),(1469,131956831412318),(1474,968378385838825625),(1476,31132717844412317951049746),(1482,69825297080351),(1483,37480832969676653955743772),(1484,218259165700130),(1485,14227824723),(1486,116554809958450),(1487,53332421550153),(1488,213860716535842),(1490,544967994061987881),(1492,1085496718383702214),(1493,50033483989069),(1495,59378191736873),(1496,572025879736836155),(1498,139654890127590),(1499,2072660),(1500,1062978720179380399),(1501,102266125508775),(1502,382838407678042141),(1503,51682885672982),(1505,11274723365),(1506,128657222557782),(1507,128658296528990),(1508,131957099847791),(1509,59379332751396),(1512,50583239565331),(1513,1967604204936899590316472741904412),(1515,851265545885409330),(1516,46734747705364),(1517,1040449724778659998),(1518,13355565159),(1519,216059739791394),(1520,1040449724912951449),(1522,572010484829167638),(1523,1071983719337238694),(1524,309511307094219501995418812446),(1528,8389042221),(1530,8389091373),(1531,1144030867007455301),(1532,131955422748872),(1533,51682885197843),(1535,132506654728361),(1537,68726389317673),(1538,1765480878152605755),(1540,1342130966160039973),(1542,216059538194450),(1550,131407411994782),(1551,1058472919313989790),(1553,1053954476615459010),(1555,2287662005008608698387),(1562,1769968535331029026),(1563,69826572410959),(1564,51682885673030),(1566,563012083210625065),(1567,51682885541955),(1568,1085496718383702182),(1569,10256777031044749778965),(1570,968387181864665239),(1573,118210990366873),(1576,68727060521005),(1577,109958075703367),(1578,68725986779165),(1581,69825901322319),(1585,1765463285496799278),(1586,100065961246871),(1589,69827377897575),(1592,5503361059),(1595,1342104577746755623),(1596,104466155413658),(1600,382851052867067929),(1601,31133049908326391303356434),(1604,756674562896650293),(1607,3136257265096450080786),(1611,59379332751380),(1612,26106159122),(1614,59380205002793),(1615,1085496718316462281),(1617,968378385838825631),(1618,571987942693027887),(1620,47834460561437),(1621,47834460725325),(1622,140204713033953),(1623,50583642480660),(1630,56826413176181623748255826),(1631,8389451853),(1632,68724644552745),(1633,571987942693027871),(1634,4095600572761775923226),(1636,1751970081485447198),(1638,3136320334183736295454),(1640,38386936952997878155296798),(1652,68725584338964),(1653,68725584339004),(1655,53881774465043),(1657,3136198723248962347030),(1659,140203705983159),(1662,8523096095),(1664,1013428126947401881),(1666,53332421566486),(1668,69825095983166),(1670,69825095983126),(1672,4899495972),(1673,69826169856062),(1674,3136275286093304504340),(1675,69825901289551),(1676,4611938249145994944537),(1678,69825095778335),(1679,68725584134173),(1680,53332421566534),(1682,1085498367583641769),(1683,117658147291287),(1685,30789882634260),(1686,2804202359321729925138),(1688,4685981954812272091213),(1691,544968543952085028),(1696,69826371084375),(1702,53882177364018),(1703,8523364145387386757278),(1710,1139515171880214698),(1711,23576045938032805247467550),(1712,574473699433001613256558190728),(1715,68726725238869),(1716,16107151469),(1717,68726725238861),(1718,8389402701),(1719,8389484580),(1722,69826572116015),(1723,831929862539108766377941991472),(1724,68725181423645),(1725,423386199232077855),(1728,126457461932231),(1733,7248601156),(1734,8523669551),(1739,855785096552456355),(1740,1071986469458370723),(1744,69825901371471),(1745,968374537346662553),(1746,1148520721666203814),(1748,571989592027619366),(1751,1148549312122708151),(1754,1080966173539803194),(1755,118761685704863),(1759,8560329686730864517286),(1762,1080994766009639021),(1767,140754603040975),(1774,16107151452),(1776,131956429455485),(1786,2576143350272859847990536810676254),(1788,139654084739197),(1791,1071984270166646959),(1793,109409930666087),(1795,70126220762172394527023240),(1802,571989591960371222),(1803,123159329726664),(1805,3984960641266121875484),(1808,968380583385489559),(1814,8634112153374935605300),(1816,963877533245440151),(1817,7896107292886314451095),(1818,140203236450487),(1826,1058448727709048926),(1832,1067454278904684692),(1842,100066833408057),(1844,31132976175410885589000222),(1846,132507192090782),(1847,38387527320874626991898654),(1849,139101912670395),(1852,140204712927422),(1859,72846562344937562890952873),(1860,72846488553457668425375913),(1866,1040435979809628329),(1868,22971509232241996432949276),(1870,132507192058014),(1873,1071983719337189542),(1875,113262516986039),(1880,9408663729243554046105),(1887,68010010412641923806544030),(1891,8781690619464139595927),(1898,1144019320927740062),(1900,16913350765),(1902,29017651170518961557438492),(1903,8892393622246505341086),(1908,123159530414188),(1915,17047609406),(1920,1884259),(1921,139651869827258),(1924,963886880972759098),(1926,60480321019942),(1933,128107333345477),(1936,131957099831356),(1937,46734747664413),(1946,968380584794800279),(1948,128658296528958),(1959,1080962877890748475),(1961,8265105231898758324310),(1962,8781713157804248031390),(1967,873787398487720084),(1969,873803341943267476),(1972,9371999958215321878590),(1985,9297996782744386895935),(1988,123159664648302),(1998,138554573111423),(2009,1071986469458272429),(2011,8855274923875711713372),(2023,102266662002749),(2031,7600900832114974679198),(2033,8707921675710759395486),(2034,8634085149369223168093),(2035,15704498285),(2036,15704498236),(2038,9298240000219713241181),(2039,8265096208206829166646),(2041,121510263587013),(2047,1085497268340482223),(2063,8265096218102433816648),(2067,8744815148463807750298),(2075,102266796236910),(2076,8634112156673470488634),(2084,9445818456959310553289),(2086,10805797016),(2087,1013429226660176027),(2090,68726054101069),(2092,68725315903517)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2451806 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0xa8c1e58d010391 0xdc43582f51072 0x22ec2eb88bf0016 0xa8438542a380f2) (w 0x22ec2eb886b0bea 0xd8a150c3a900f2 0xab626584f514d6 0xec02780df04f9)) (q (w 0xab41508421095e 0xf2c68088b50546 0xacc03c88bb117e 0x14b41718b4b002e) (w 0xdc43582f51072 0x272445f404f8016 0x2abc44d40df9176 0x175c06f88c519ee))) (q (q (w 0x2dc44e340df9176 0x22ec265806d118a 0x22ec54e80de84fb 0xdc02789a904fa) (w 0xbd441c800b00f2 0x1a3c462404f90d6 0x1c1426585fd00da 0x226c1bc88c481bf)) (q (w 0x95c16f83290e9e 0x11c301819304a2 0x1e8c04c86930526 0x17a023c0870f42) (w 0x1b644628cf7195a 0x271c02fc6870d1e 0x11c3c78011080a 0x90a128c13508f2)))) (q (q (q (w 0x64c6af8eb104ae 0x17c4ec86030bc6 0x11c3c78011080a 0xd8a023c1351072) (w 0xec02385af0b4a 0x37c5068a7d04a2 0x22fc41c87c3116a 0x59416988c4808f)) (q (w 0x37c5068a7d026a 0x11c12388bf01de 0x1e445d804f1162 0x249c5a581c105ea) (w 0xb8c43580370016 0x20e400580371352 0x22d2023c86b05ea 0x11c1e583d51a02))) (q (q (w 0x2c01b804f1162 0xbd441c80791176 0x314c45a404790d6 0x13e1e58d010612) (w 0x132c15b81cb1179 0x180a02fc06d00aa 0x4d416786a30cb6 0x37e5068a7d07a2)) (q (w 0x3be2d8854b159d 0x1c141b28601059e 0x16d402f88c501be 0x11c02781c10dae) (w 0x22ec43582f51072 0xdc0058b4b00f2 0xb440a98b3a80bf 0x28cc28088bd010e))))) (q (q (q (q (w 0x37e41c852d009e 0x14b406a81b10fa5 0x54c0f985cc82cb 0x22cc26180de82a7) (w 0x12ec31285a702ca 0x20e41848493092e 0x59661c88b281bf 0x59406a858b0fa5)) (q (w 0x12fc03f88c501be 0x12ec6b0849701ae 0x189400b83090a5a 0xb8c279805f1162) (w 0xbd441c8047009e 0x2d2c03c88bb10d6 0x20e44d480370016 0x21ac01b800b05ea))) (q (q (w 0x13e421803a808f 0x17e30c81b501f5 0x1bf408d809f1d39 0xa0c0ac8241030a) (w 0xf9c00b84bb082e 0x6ec06140798612 0x35630b80c280ff 0x1e3206bc0950f01)) (q (w 0x1fec3ff8781033e 0x2fec2a240df87b6 0xf743ff87bb0132 0x2a5204cc47b0996) (w 0x258440e40fb8ece 0x1584647411b8b3e 0x5965cc879a82b3 0x2bc2988ea31e69)))) (q (q (q (w 0x18640da8f030162 0x141a0c2ce951322 0x47416c419f81c6 0x4765ff8375037a) (w 0x25b422a83971465 0x6f649687d50bb2 0x5ae19a821502d5 0x7f20e0c42b01f1)) (q (w 0x2f5c14341cb84a6 0x36041f8844a83fb 0x204c4d8850f074a 0x45607c8287022a) (w 0x1742120c3a51845 0x7cc01642438966 0xe8437441b7836e 0x9462d38a5c848f))) (q (q (w 0x1be411d86190509 0xe425986b50dfe 0xec74e839a8073 0x8ec312828484a7) (w 0x8ee25d86ff0df2 0x79a13ec26d050d 0x3e2150c557195e 0x158426f42a383ce)) (q (w 0x225c00488ac855b 0xabe07880ce8013 0x132424385a301bd 0x1c2c53584c70986) (w 0x3e206fc68f0bfa 0x21407242b18296 0xace0d580f8810b 0xa440881b701f1)))))) (q (q (q (q (q (w 0xb3e07882868577 0x6ac32342d1805a 0x2524113873485a7 0x1a5c4e7856f0ada) (w 0xb662528a2d0dc2 0x3a6213cc69704f1 0x17c42fb85dd0456 0xb7e0a5802c85b7)) (q (w 0x191a170c647046a 0x1afc16942e985be 0x1d3434a8a7a85a7 0x1d32180cd75160e) (w 0xc466ba8b070812 0x1d3a189c6970811 0x191a194c36d0d46 0x1edc04d433782ae))) (q (q (w 0xcfe49887a71c2a 0x3c419b8b3d04d9 0xde60a5864c86c7 0x18f431c869d0861) (w 0xe0609b8d7a86fb 0xe1e2eb869107a5 0x1d2412582e70ea1 0x50c13083888737)) (q (w 0x6b46cb82dd03d6 0x6b60d68298873f 0x357214cc187073d 0x31c003439f95be) (w 0x25da003c20708ce 0x112c07c40c78396 0x81c003832f06a2 0x1f2003c02d1ce6)))) (q (q (q (w 0x3dc736407d85fe 0x52c06781cb86c6 0xd460bc85f4840f 0x31a1b1c291080d) (w 0x13e4345847d026e 0x78c5db40c79496 0x5e406341e3917e 0x17641d0c5f30302)) (q (w 0x22f21d2caf710de 0x158428941e383c6 0xf4e26285ab16da 0x30243838c270f05) (w 0x10ba1eccbcb140e 0x1d320fac1f51612 0x3c420e43db8f7e 0x55c739802d04fa))) (q (q (w 0xf760f382a30296 0x68c23681c701c1 0xf720d1c2c70e16 0x19dc17443e1816e) (w 0xf9e3c18a0685d3 0x25e2d88097177d 0x50c09d412d825a 0x2eaa1f5ce951322)) (q (w 0x3dc14343ed898a 0x1afc202c03b07f3 0x79c1f084078d82 0xf9e0ee83e68813) (w 0x10240ee83d91135 0x1a5c18987a30f8e 0x3c8c3a785bb16e2 0x130c4d18d0917b2))))) (q (q (q (q (w 0x22cc1dc88bf0c62 0xfc3c143d98e26 0x63431f8bd9125a 0xf7443584c50b06) (w 0x1a5434b80b70e2a 0x1c4c45988bf0d0e 0x1741f3403f9106 0x2f64791892d0f46)) (q (w 0x12c26285ad1072 0x22d41dc803f0812 0x1a5c5b889ab07b2 0x22cc45f87510e9e) (w 0x1c54435403f8e26 0x220c2da8cd10b06 0x14fc1108a1087cf 0x16b45288f230f46))) (q (q (w 0xa541f383ed098a 0x1c4c45983b91106 0x21aa110c7511356 0x1c5441c804719e6) (w 0x33443e181350256 0x22d438988b30b6a 0x87c18f412b8ea2 0x281c5e582db0e0e)) (q (w 0x28440ee845902fa 0x294479187a30a7e 0x4ac1f684c50b5a 0x1a5c01f889b0442) (w 0xf643a789ab0ea2 0x1c4c45988bf0772 0x4ae261814e807f 0x13144358f2308b1)))) (q (q (q (w 0x2dc1ee871507da 0x22cc34386950f46 0xdbc1b688bf0e26 0x102445d41359106) (w 0x22ea10fcd411506 0x16d42d98409070e 0x1b741128bca8443 0x1e8c508822583ba)) (q (w 0xfb426285ab1e46 0x4d43a6821f0442 0xee4441836d06de 0xfc38988b3117e) (w 0x32040258838826b 0x7bc26288b50443 0x1a5434b87eb07c2 0x1c4c459868716e2))) (q (q (w 0x7be1608315117e 0x270c26282211175 0x1fac45a825707ba 0x1d341ed8137043e) (w 0x2c4c38a886b03de 0xee418a81350582 0xd8438988b3117e 0xf1c0c14135807e)) (q (w 0x130c1e68bbf17b2 0x2ef419d80628307 0x20e4023886b13a2 0x16d439787c30e2a) (w 0x18e38988b30772 0x5f44358e9510a9 0x13141568b6d08b2 0x60c45a806307da))))))) (q (q (q (q (q (q (w 0x1a543a583130f46 0x1e4c1b083b916e2 0xdac45f87131166 0x15dc0ee84a083df) (w 0xf5c79187a30fae 0x130c4d18a4f1a82 0x226a10fc7930772 0x2db2031c8b500c6)) (q (w 0x16ac79187a3044a 0x87c03183ed098a 0x1e4c1b581ef0e9a 0xfc09a824b1136) (w 0x22fc2da872f0772 0x78c45887131166 0x16e44c0403f918a 0xcbc1378f5480c7))) (q (q (w 0x82c07b803b04da 0xa1c159815706a6 0x4d60f382a307ba 0x1d3a01fc03f004d) (w 0xd841cf41e39792 0x2f2445e88bf03c6 0xe9446f41e3918a 0x30603480c083df)) (q (w 0x2ccc1488181018d 0x22f443584c316d6 0x21c210fc8bf1166 0x23b44778bc50742) (w 0x31a10fc8c5043e 0x87a110cc710d9a 0x78c38985c9062a 0x31e29980c683c7)))) (q (q (q (w 0x287440d83bb0299 0x1314110421f8db6 0x70c45d886b011a 0x22fc0f788bd1562) (w 0x78c38a8935062a 0x23142e48713007e 0x1e4c1b5821e811b 0x226c1fd85b509f2)) (q (w 0x2f2445e88bf0b92 0x1c4c04688c51166 0x4ac3f5408d807e 0x10242d38d090b76) (w 0xc545b886950d2e 0x1c4c45988bf0986 0x16ec10182968387 0x2b6425b84c30e9e))) (q (q (w 0x1c5445d886b0bae 0x22d40e18d410812 0xc5404687131166 0x7741dd8d8a8387) (w 0x77649687a31296 0xa545ba84530391 0x1c547a741e3916a 0x1c540234203860e)) (q (w 0xc4c101888303c6 0x226c5b884c30b76 0x1c4c45988bf116a 0x78e34381c3007e) (w 0x5441c80c110d5 0x71c03e8e951426 0x1c540238f4f07f6 0x563c787131166))))) (q (q (q (q (w 0x271c641829d0391 0x1e8c00a88bb0bae 0x40dc3c985bb06c2 0x130c0ea83c70e9e) (w 0x22cc45f88b51136 0x70c01f871303c6 0x187c0da80c2802b 0x231400a80268183)) (q (w 0xf7433c8134802b 0x5449a8b708187 0x270a09ac8c5007e 0x24d445d85d7020e) (w 0x226c06184c50e9e 0x22fc4418135126e 0x22cc01f808d002a 0xa5a09ac8c50e26))) (q (q (w 0x30dc3a7874d026e 0x20e2061c3150186 0x774054802107a6 0xd941b5850d0b66) (w 0x226c3c98b7b0e9e 0x270c00f83cb0186 0x22ec5b885d71392 0x231409a82c1126a)) (q (w 0x13cc2da87131166 0xfc04680150a2e 0x32ac0e74015917e 0x220c175886a803f) (w 0x1c5445988bd116a 0x79c1fc40218e26 0x2368268286807f 0xa1a061c5d911bd)))) (q (q (q (w 0x4d62e585d1209e 0x12e41f986190665 0x8d42c787471ce6 0x1aac338876f1772) (w 0x22d40fa8882826f 0x2c81b89ab1166 0x92c46281c39572 0x1b5c38985f9026e)) (q (w 0x5401087150c62 0x22245a8818c8393 0xf74684886b11ae 0x1c4c3a78687046a) (w 0x5401081c90e2a 0x22241288886839f 0x2d445a41dd910a 0x10e205ac1dd051a))) (q (q (w 0x81c05a823b0d0e 0x2c4c2c787471ce6 0x73c1b088bb10d6 0x1c4c3b787150392) (w 0x5401086711ffe 0x79c10380bc816b 0x21fa0e7c6710ede 0x23d444c891101d2)) (q (w 0x1c540e480b511ca 0x7f444d40b58e26 0x19c43b781e70e8e 0x23ac262802a81d3) (w 0x21ac68488d71112 0x2ae412589ab01d2 0x5438a87130016 0x840e480b5118a)))))) (q (q (q (q (q (w 0x174428d81548043 0x9b400384b90b96 0xfc1438a9701e2 0x1e00a876f03ce) (w 0x138c2fa82a91a99 0x219c1dc85d9098a 0x24d444288871122 0x22f4256886a8057)) (q (w 0x1c4c003802b1166 0x3192003c7150042 0xae283850f0a36 0xa8c14390491b02) (w 0x21aa05ac76f03ce 0x2ac44598883031a 0x843898007016a 0xfd2003c0150e2a))) (q (q (w 0x90401540e99592 0x79c151828701d2 0x15a015c76f0e2a 0x55644d886b098a) (w 0x330c6528e6f1166 0x2ae400585f90dae 0x221c1028890831b 0x1c4c38a8ab9031a)) (q (w 0x8400a88c50056 0x40e2015c0070496 0x3da481b84c5143e 0x1c3898ab10496) (w 0xac00a8021016a 0x2244689888e831b 0xac003824b031a 0x32947374007918a)))) (q (q (q (w 0x2a2422d89428057 0x34546888baf174a 0xee40bf83fd18e2 0x22cc43588b110aa) (w 0x184c1e5889b0016 0x19242b5861907be 0x1c4c3558137193e 0x1c5433880210ede)) (q (w 0x272003c015000e 0x145c3388fff1086 0x1c4c27788b28017 0x8400380b50e2a) (w 0x26ba003c027002a 0x11da010c1e7059e 0x181c78d81d70472 0x647ef8253058a))) (q (q (w 0x39cc01c823f0972 0x3494010874706a6 0x1c4c0f3803f1d3a 0x83a00cc7150ede) (w 0x9742408c790b1e 0x34940da8e9d0932 0xddc74e40398ede 0x154a01ccd250072)) (q (w 0xa4c36685f502b2 0x21540bf8b6b0522 0x131438988b50072 0xe62ec871510d6) (w 0x22c41dc80631a99 0x21ac2ec80390116 0x645db84c5117a 0x1c4c19540198e2a))))) (q (q (q (q (w 0x94a01cc0190e2a 0x413428782430162 0xa8c3e182870482 0x1c540f380e90072) (w 0x22f201cc0190ede 0x1c4c38a88b302aa 0x5400380390032 0x39cc25c81348033)) (q (w 0x79c3b780210e8e 0xe600a8019078a 0x21ac44d89551169 0x2ac438980391166) (w 0x2f201cc7150032 0x860f3876f0042 0x194445d82231179 0x12e401081150e8e))) (q (q (w 0x1f0c215904d0ba2 0x79c01c82a3050e 0x2ac400380150ede 0xecc4a140218032) (w 0x163c15084df043a 0x158403540398aae 0x1b34508403f898a 0x1e6a031c03f07da)) (q (w 0x31dc4b6406b86c6 0xa4c515842d0f52 0x14cc366803f00c6 0x11c34c84c50e16) (w 0x22cc45e88bb10d6 0x2ac438983150e2a 0x1052031c0210032 0x8403188b3098a)))) (q (q (q (w 0x231438980191562 0x323c2dc85f48033 0x8c5cb40218526 0xbc45e589f108fe) (w 0x22c45de817f174a 0x185c44d886b10aa 0x4dc1f281031696 0x18c43b786d70e5e)) (q (w 0x1c00c8bb70e2a 0x3cc42a4023802a 0x4c357800b0a5a 0x1a411d877d1072) (w 0x17d415c88b10766 0x8a411684b91302 0x1d419c8e73172e 0xfc01c82930e8e))) (q (q (w 0x175c638870b07da 0x131445d886b008e 0x1b5c39781cf1ffe 0x1c5433886310ede) (w 0x4124546400b976e 0x79c45a819d0f86 0x13142618ba11422 0x14cc5578181177a)) (q (w 0x11c2eb828f017e 0x2c45d889b10d6 0x2edc38a876f0046 0x9c00a80070032) (w 0x23145e48f88800f 0x4e0f788e08017 0x22fc5998181018d 0xdc462886b117a)))))))) (q (q (q (q (q (q (q (w 0xc544628013062a 0x1c4c00387150b92 0x24b45ef8b6a8027 0x1e4c3a7831d03f6) (w 0x226c1868977160a 0x22e45e488bd117e 0x1c00988c51166 0x22e2009c0270e26)) (q (w 0x2b340a74015800e 0x22cc17388b50986 0x6600388c50e26 0x21c0d189ad042d) (w 0x14cc31f87d117be 0x168c3a583130066 0xa3434b86950d0e 0xba412f82ce8047))) (q (q (w 0xc042de4039816e 0xe42ac803f16f2 0x1c4c459896b1136 0x18c01b802280c7) (w 0x1a1c00c871510d6 0x22cc45f8013118a 0x220c00a80070e26 0x191473982d48033)) (q (w 0x101c12282330c82 0x1b0435f803b01ee 0x2b4444d80238072 0x4c462801915ca) (w 0x9dc4a64019802a 0x2d740bf81cd0b76 0x215438a803710d6 0xf2c3098193036a)))) (q (q (q (w 0x22d42618c391a62 0x5438988b305ce 0x1a5c34a86870032 0x18e45f8007118a) (w 0x170c5e9818105ad 0x32241478bbd0a66 0x1a643588b3160a 0xe42ac81131335)) (q (w 0x1c5401b80691136 0x1a1c34a869700c6 0x22cc45f8013118a 0xb0400a80070e26) (w 0x1e4c03440638032 0x1afc6228216813b 0x226c01c804b0d82 0xdc7c485a1013a))) (q (q (w 0x2b9400980190e2a 0x1c4c00a88bf00c6 0x18c3a68007118a 0xa3c3f54013918a) (w 0x1d3c06f82c304ae 0x270c2eb85a30b42 0x1c54435874d018a 0x22e445f8b711176)) (q (w 0x1c46287131166 0xb9a009c0270026 0x2e410b4019800e 0x2dd400080870073) (w 0x26e41f8819e80c7 0x4740588e9d0076 0x226c025c04b042e 0x21c01c809a813b))))) (q (q (q (q (w 0xb5a01cc63f19de 0xa3c5ef85c302f2 0x12c04e81c51912 0x24b43dc80391106) (w 0x16743a5869f0f3a 0x22f42ec85a30b42 0xe6459803710d6 0x5841558c430595)) (q (w 0x2f7c22a81791a56 0x1c2c3dc8809098e 0xa343ce878d125a 0x2132043c5d906da) (w 0x2740e28c05098e 0x1d3c04388830096 0x1c5401b886b0072 0x1c4c45988bd0bb2))) (q (q (w 0x16842ce8013000e 0x6600c80150b46 0x30d201cce69020d 0x1fac0de831d03f6) (w 0x3ce412b8c630072 0x22ec34c85fd1e1a 0x6455888b3117a 0x1c4c00a85a10b46)) (q (w 0x27200ac007076a 0x4c00387130e2a 0x1c2c2998bde8033 0x1c5401b886b051a) (w 0xd64583869d125a 0x22e438988b30e9a 0x220c45e85d9000e 0x2ec2df4039802a)))) (q (q (q (w 0x60c554835b0952 0x24b43f5829d0536 0x2f9461c870b16b2 0x12e1ac84c30b76) (w 0x6438a803700d1 0xd6434e804b116a 0x4c36b87510e9a 0x22e438988b3002a)) (q (w 0xb0445e85d9000e 0x5600a8bc70072 0x1fe45d089810089 0x13242638a111a5a) (w 0x9c00a88c48033 0xe62b3830e802b 0x3664170825f04f9 0x8c00a4045866e))) (q (q (w 0x226c2d180628047 0x70c27988b91106 0x8c1259037166a 0x5431886d70bf2) (w 0x1c38a80370026 0x1a1c02240238e26 0x1c2a022c6710e9e 0x175c6d08533199a)) (q (w 0x1141b6836f0097 0x220c43588bb051a 0x5400988b31172 0x1c4c0038715006e) (w 0x368473440458046 0x175c1638aaf160a 0x220c435889b1176 0x92c55c88b31172)))))) (q (q (q (q (q (w 0x1c5401b8023008a 0x8e46280070e26 0xb40d5825f055d 0xcd41bb820b0076) (w 0x1162208e730662 0x72c0228233040d 0x1c5417240458ce2 0xa3c025406387ca)) (q (w 0xda438a803710d6 0x226c03188bb160a 0x11445988c51172 0x4c00387130046) (w 0xc8a011c027002a 0x150c1ac8c5b0722 0x12446fa803909be 0x22e421e8599098a))) (q (q (w 0x1b5c00387131166 0x8c00980150c62 0x36bc73c4007918a 0xd5404c4013995a) (w 0x34145268237187e 0x137c27085971a42 0x18a200ac1270ab2 0x15c45e40238eca)) (q (w 0x1c5403684c510d6 0x2edc07d81e11136 0xa341d74039800e 0x11646f888711ba) (w 0xa4c4118075111d 0x12e01f870b051a 0x20fa022cab1008a 0x1c4c0bb8045056e)))) (q (q (q (w 0x1c435806d0e92 0x11601c8ab10e2a 0x12a02bc175110d 0x25a424b8057098a) (w 0x21ac03687130046 0x1d6401c8ab10e2a 0x11473c83610ece 0x2f7402b4023800e)) (q (w 0x8c55c8d4d11ba 0x39e43ac83610d0e 0x1b43898ab1008a 0x1c54003886b0ece) (w 0x115c3ac40238072 0x3c0438540458ece 0x2f7446e404b82ee 0x3c0438584c51566))) (q (q (w 0x39e43ac835f0d0e 0x8c0228ab90096 0x1d9c03687490e26 0x8e01c8715000e) (w 0x2ac403687131739 0x8c444d828f0026 0x1c5443580230762 0xad2009c027000e)) (q (w 0x150a011c943086e 0xb9c45a8b9f000a 0x1626c88b9087a 0x2e7c20f81d31161) (w 0x22cc00288b9087a 0x1b45cd886b00da 0x5245578318800b 0x137c14685d71c36))))) (q (q (q (q (w 0x10f444188bb16ee 0xfc26283ed1172 0x21ac03680051166 0x1c389872f006e) (w 0x5da002c7150026 0x341201cc7491c6a 0xb9c45a85bd002a 0x107c5cf88b117c2)) (q (w 0x21ac03688b9087a 0x4c01c85f90582 0x1c4c00380050e2a 0x8640034015976e) (w 0x2a9403583188073 0x24fc1d988bf155e 0x137c01c85d71c36 0x10f445d8b5917a2))) (q (q (w 0x2edc262803f1172 0x1b4389872f002a 0x4c01b800710d6 0x1601380050e2a) (w 0x1e4f28a7501f1 0xc4c04a84f71819 0x25ac49b8b7519a2 0x4e3c98cc306ce)) (q (w 0x18200ac4c5162d 0x2d5448540378382 0xe9a01cc89310f2 0x101201fc1570512) (w 0x55c12240458566 0x6fc0c78c651c42 0x23c3f5404b8982 0x1862ab828680af)))) (q (q (q (w 0x1c2c67784c7067d 0x18e14a85d706d2 0x1a62d0869d0e99 0x9f2035c0051185) (w 0x79203ac0f902ae 0x28042e540878b76 0x12ec38086f9047a 0x1acc02a86170a5a)) (q (w 0x84385408f8eda 0x35e482a8a111742 0x173204ac53317e2 0x145c25d808d811a) (w 0x3c458a81ca8133 0x5fc1798d188137 0x135c28080d91552 0x16ec14682931906))) (q (q (w 0xd945f8870b18e2 0xef41a8409d9b1a 0x9450887f70efa 0xd1c5818736816b) (w 0x133426780b4816f 0x1df41cb8504816b 0x342450884d7169a 0x32fc01785a70c22)) (q (w 0x2ee6388d8d17e2 0x2dc3c782f50021 0x135c3d184031712 0x133c4e2870901de) (w 0x2fc41ea809d099a 0x182008cd8d06ca 0xd1c58a87370396 0x82030c0ff0c22))))))) (q (q (q (q (q (q (w 0x14cc3858bf11af2 0x176c19380228043 0x82011c7050bba 0x252010c7070e12) (w 0x865f880210046 0x1e8c113880b1aed 0x1cd404b81d5010e 0x9d404340239aea)) (q (w 0x7e26181d5003e 0x21ac03580470041 0x2560028bb48043 0x25e02085ad0a91) (w 0x22ca05ec3bf0866 0x206c54c40218042 0x9a05fc92d0626 0x185c37c40218042))) (q (q (w 0x96c21740c58976 0x34246a085bb07a2 0x8ac42440c78996 0x36608785f3033a) (w 0x37625d861701b9 0x33246a040df8d56 0xffc3f940e9818e 0x9dc2fb86e103a2)) (q (w 0xcb42b183490456 0x1cd40878c371762 0xaa079c9cf0cc2 0x69a015c3671986) (w 0xd9c6d48ca504ca 0x252c1a487cd052a 0xf040a9802c81f7 0x186400b80790852)))) (q (q (q (w 0x2d9203cc5230976 0x11b416382cb0e96 0x1f543c187cf0866 0x176c66180bf0f4e) (w 0x17cc36e87050e0e 0x198411582271ade 0x3ec4e785631aea 0x1cd40878c370ac6)) (q (w 0x127205fc9cf0cc2 0xc14585dd1682 0x93413d81cd0352 0x16ac6fa40fb82fe) (w 0x654398892d1732 0x3ec0e68d370b06 0x1f444a5865702fe 0x1f7c13d879b0fea))) (q (q (w 0x19b4308866b0f3e 0x1f4442a80fb01ce 0x1e6c3fa879f0fbe 0x17e4336866b0c22) (w 0x21ac01084d500d6 0x16ac662874c81cf 0x160c4e6892d0082 0x3ec12687051932)) (q (w 0x28444a5817f193a 0x1fd43cf87df0fa2 0x15942b18bf10f36 0x17e426a88550e66) (w 0x21ac01080e700d6 0xe046844041918a 0x10ba073c4cb01d2 0x35044d285bb06b2))))) (q (q (q (q (w 0x17e445a84cb0b4e 0x16d401084d50252 0x2f6c710850881d3 0x1aac5d488cf150a) (w 0x22f207dc619081a 0x144407d81038252 0x16d401084d501d2 0x41e70b864681d3)) (q (w 0x1aac37c849b0891 0x3f422184710ca2 0x21ac45f861901d2 0x106002806b0082) (w 0x8426a85b50251 0x21ac08289191246 0x2bac48340e9800a 0x3f9c07480051246))) (q (q (w 0x104491891f020a 0x30fc2084041800a 0xdec3cd859d0fea 0x1eaa074c10f08ba) (w 0x5e43e280930b76 0x24e51789bd04b6 0x24c2f984ab0569 0x1e6c2ce83cd06c6)) (q (w 0x43c5f8837b1422 0x2172049c7350e66 0x2b5a089cd6d1982 0x55c32741158c1e) (w 0xcdc6cc827c823b 0x3f9c0f881278d56 0x4d601081b10ca2 0x1cd442a8cc106f5)))) (q (q (q (w 0x4d409bc73317e2 0x21ac01084d500d6 0x127c19941358b6a 0x191c05686171c2e) (w 0x19447f386ab0c92 0x22e42b68092815b 0x5a45af4093916a 0x32744138c990062)) (q (w 0x28440bf86f7049a 0x15b42b7834510aa 0x2b409b87330e6a 0x135409a80fd00d6) (w 0x84020886b0bf2 0x512018c8bf000a 0x3dc05883770902 0x12ec0d8808c826b))) (q (q (w 0x3ea03cc0790a46 0x1aac15d808d8a22 0x847e780791fd2 0x1e401040fb8c32) (w 0x8426a810280f3 0xaba0a7c5b50293 0x49c0468b150052 0xfe474e8079029e)) (q (w 0x8443581b101f6 0x3a459640298c32 0x256c39a88b5117a 0xa1a03ccbf11fce) (w 0x1aac170800d04c6 0x3c419c9026801b 0x2c5439a8263055e 0x226c03c800d0ca2)))))) (q (q (q (q (q (w 0x13541fd8a9f005e 0x2360f8886a801b 0x3f9c03c80930e65 0x3a7402f827e80f3) (w 0x17e30c81b5026a 0x16a40bc80cb1421 0x2cb4034828d194a 0x22f44418d6f1ada)) (q (w 0x1cd40818345068e 0x13547f3807900be 0x17e18a8021001a 0x112034c1070df1) (w 0x1a458a8263028e 0x34046805f0d56 0x1864035802901fa 0xc4020886b0042))) (q (q (w 0xb4c7f1400d800a 0x231400688be8053 0x1b840bf8278801b 0x1fd42538ad71532) (w 0x252c3cd87df101a 0x19844e785630f3e 0xc63348611186e 0x8426a83fb00d6)) (q (w 0x1062da800d10d6 0x343418980d70fd5 0x3424638838106b2 0x17e26585a71a82) (w 0x1366db8c1d0099 0x10cc4a68097077d 0x93438287071932 0xe8c0bf8c9d075a)))) (q (q (q (w 0x1844508880110be 0x169c1e6805e80d3 0x326405e87a280bf 0x93468887050e0e) (w 0x1e6400817f193a 0xc4c026858310a1 0x216c36e85110a0e 0x1a402f807901ca)) (q (w 0x4a44a58a110fba 0x19844e780310ac6 0xbc61b85b509aa 0x35aa026c6690c22) (w 0x38402640698cce 0x1b5c020886b0042 0x3afa020c06b001a 0x2d142cf80cd0422))) (q (q (w 0x226c45e88b51106 0x160c2d6875106c2 0x1b743438313024a 0x252c19c87dd01ca) (w 0xc439a812900be 0x16d401084d50cc2 0x19a4308802f186e 0x34035806910d6)) (q (w 0x273a018c041038e 0x34018806b08d2 0x16d433081368063 0xc4006886b09aa) (w 0x2b5a020c06b0042 0x8426a83fb1786 0x168c032404d8226 0xb64516830b0626))))) (q (q (q (q (w 0x252c3fa804d022a 0x1cd41bd83470f36 0x135433089cf0226 0x1ac33480310042) (w 0x106020886b001a 0x16d4035814910d5 0xf40dc8fce809b 0x6ac3d18c99024a)) (q (w 0x5c441487db02ae 0x1a1c34b869501ca 0x117454c86e10bee 0xd1c1bd8edd089e) (w 0x273c334873501b2 0x21ac01084d50cc2 0x71c035800d0dae 0xc402685b50082))) (q (q (w 0x1a5c042404d800a 0x2a6437089a30b76 0x36476e88e90e0a 0x1f1427f405f8cc2) (w 0xc444e081331112 0x16dc34383130ea2 0x2b5c37086dd02f2 0x28443ef87f501ca)) (q (w 0x35b43cf879b1296 0xfec30f8a9f00be 0xd1c33481c709aa 0x22c202fc6610e6a) (w 0x273c02f88b905b2 0x10402681c70cc2 0x21ac006803100d6 0x2bbc354400d8042)))) (q (q (q (w 0x1e7c4158b091292 0xc457d86dc8063 0x344624031851a 0x2abc1468008801b) (w 0xadc45340098e16 0xbc09488bf00aa 0x34435802109aa 0x11c2020c5b500d6)) (q (w 0x22fc026c06d00aa 0x106020806b001a 0x20e2004c0050011 0xefc0b480590a2a) (w 0x2ebc3838c990752 0xeaa02fc17f193a 0x1960da8da505fe 0x215403280311105))) (q (q (w 0x1af444d811b00be 0x28443a485f9117a 0x155c09483391172 0x19a419686110e6a) (w 0x19844e78069005e 0x8426a804100d6 0x36006886b00da 0x25cc3a7831708a1)) (q (w 0x65c6c588070e6a 0x2b643a6824f0336 0x21d443b884f1c5a 0xc67f3800d10fe) (w 0x2ac464e812910bd 0x8426a80311fce 0xc6035800d0b6a 0x2ea020c0571a11))))))))) (q (q (q (q (q (q (q (q (w 0x175c265870b0526 0x4405a809c80af 0x2c4445a80118bae 0x16d426a885502fe) (w 0x17e65f86d717e2 0x220c6cc8fff1d7d 0x9ac09285831cda 0x299c328889b00c2)) (q (w 0x17c42a8bf1005e 0x235400680211176 0x1ac435800d0062 0x2db468e4031918a) (w 0x175c1b28cbf09ae 0xd0c68f405f97ea 0x17ca02fc05f00c3 0x19633687350456))) (q (q (w 0x3afa034c00d1175 0x39b472288830106 0x135c09285ad0b06 0x15c30888bd116a) (w 0x17c435889b0252 0xd9403285b509aa 0x26c14340578bae 0x4a444d88bd00f3)) (q (w 0x15c0d8886b005e 0x1a446285b509aa 0xc603580310042 0x4202bc8d51221) (w 0x466358cbf17e2 0x4405b87090139 0x43c0b2837a8023 0x269c39a819d02f2)))) (q (q (q (w 0x2fc433089cf054a 0x235448f40698bae 0xc4200805700d2 0x3401084d500d6) (w 0x22018c0050b6a 0x175c03688f30996 0x22ec276800500aa 0x1db4010800d10d6)) (q (w 0x18a42ba40098062 0x1543b680091fce 0x198415240098062 0x1a445f40318072) (w 0x21ac45d800900d6 0x3401084d50b6a 0xe60d582448013 0x462eb801111d1))) (q (q (w 0x262c0b483930ef9 0x142a02bc17f02e6 0x15c37940858ab6 0x151a02bc709077e) (w 0x236268855b0866 0x26c1c681df00b5 0x220c385808506c6 0x16e002802f1136)) (q (w 0xcc463c81230089 0x23442a809b0106 0x804722805b00ae 0x220c3438361025e) (w 0x1d4453c88bd1136 0x36341b285a30e9a 0x9ac2c18a11005e 0x1e7c3ec879b0f62))))) (q (q (q (q (w 0x19465f80251012 0x15e45c80050bae 0x15a02dcb0f1171 0x58a02bc05b09aa) (w 0x168c2df88b501de 0x9ac67e80570022 0x13540328cbf00b6 0x230c2eb83650dae)) (q (w 0x84462886b000a 0x2ed400688bb0012 0x23fa008c005001a 0x15e7f38aeb0252) (w 0x2401084d51186 0x4402a886b00da 0xbb456c405b800a 0x20e67b868709ce))) (q (q (w 0xb1c0b3825b0401 0x2e640bc81a114be 0x20c01888930e12 0x1e7c02487d911de) (w 0x2bac1968fb70f36 0x194017855b1ada 0x21ac03686110bae 0x1a4480402f8c62)) (q (w 0x8426a8057005e 0x16c008886b00da 0x14461800d0012 0x242c02a895a8043) (w 0x243c47e855b139e 0x24008806d0042 0x22b2004c005001a 0x14342400d800a)))) (q (q (q (w 0x8600286828023 0x248a017c0050b29 0x144824031800a 0x15e002890e8093) (w 0x5b202dc00511c5 0x1444b4069800a 0x21600280fc8107 0xd72046c0050215)) (q (w 0x147c14093800a 0x2760028fec812f 0x205205ac00509b5 0x140fb40b7800a) (w 0x2ce00280b28177 0x7b205ec00504e5 0x147ce40cb800a 0x35e00281d8819b))) (q (q (w 0x2ea002c0051db1 0x284205dcdcf12d2 0x22d2072c33d1ad6 0x3b7c79a40e982b6) (w 0x36040ab850f0162 0x328a058c2b301f2 0x156c46d40ef86ee 0x3154582826a81e3)) (q (w 0x3f62d88b9481f7 0x236a081c20b036d 0x41e57587330abe 0x42e0db82b105a1) (w 0x2601380470011 0x103c45c4047853e 0x44e45d889b118a 0x1aa08ac7170011)))))) (q (q (q (q (q (w 0x30242fa41138226 0x1f643e083950202 0xcc3ce80010112 0x344c5828da916ea) (w 0xca44cd874f1356 0x20c04b85d7052a 0x15c00680310092 0x28440b782468003)) (q (w 0x362c1a1837b0766 0x175c03287330e6a 0xf1c02e80668067 0x126262855f19d2) (w 0x12ec6db8e89009d 0x1cda027c5170c4a 0x155c2728171129e 0x22c405883b91302))) (q (q (w 0x242eb82f9009e 0x14247368902809f 0x17628b8db70a0e 0x22c41a1801914a1) (w 0x2c42ab873710aa 0x194279804f00ba 0x32fc01986510bae 0x33402f88b30b6a)) (q (w 0x226c02f80331fce 0x44c2da8115197e 0x2c5200cc8c51176 0x1f0c02e809903e6) (w 0x6600c806a8067 0x33aa027ccc30b65 0x13a02ec0470aba 0x10a027cca51356)))) (q (q (q (w 0x13c4b540498092 0x1314027c367052a 0x175c2da82950e16 0xc4000805b0106) (w 0x4542798057001a 0x13c44140018032 0x13cc5fa805f01f6 0x22ec00c80011136)) (q (w 0xdc44594001918a 0x226c45a80fd04d6 0x42eb8065022a 0x603588c51176) (w 0xd22006d04d0ba1 0xc6023801980ca 0x1b4027c0cb0e65 0x1547f381150002))) (q (q (w 0x377202bc06b0002 0x10c470405b83d2 0x2417c81ac80cb 0x402d806c80cf) (w 0x6035811500ae 0x15e0008c9f0de9 0x37fc37d882d0509 0x1bd430b86ab07ca)) (q (w 0x408a8ee90ca2 0x45402b4083810a 0x15e0268083166e 0x240da82f901a9) (w 0x3d7c0908b148107 0x20c13880df050e 0x86c5d483e30156 0x22630b8c410376))))) (q (q (q (q (w 0x32c399865101b9 0x45404186ab0112 0xd6434f81f88107 0x22cc07e84c303ca) (w 0x43c44d8341116a 0x22f4044c8c50e6a 0x20c7f3895b0196 0x402b81150116)) (q (w 0x3a74743803a8107 0x19245dd8c408117 0x185c0c882830d56 0x25e02b84bb0002) (w 0xf8c0458073013d 0x5c1848e070222 0x12ec30b852d060a 0x24d4044408b8012))) (q (q (w 0x266000811500ae 0x27e45e895b0196 0x25e08a80971fce 0x39bc566812d11ad) (w 0x40dc441824904b2 0x327c0828b151616 0x1b5c00085f90c62 0x454041824b00ae)) (q (w 0x82055c009012e 0x5c0c4842908e6 0x2425d852d060a 0x1944055809e802f) (w 0x1cca04bc115012e 0x2267f388bd0112 0x25c02b80df126a 0x256a04fc001022a)))) (q (q (q (w 0x37c04f80ab8196 0x404b811500ae 0x13c0a98b14812f 0xb3429680890ca2) (w 0x12ec08a8001012e 0x194408a804f00ae 0x4341244089812e 0x220c1258617193e)) (q (w 0x20e00080890106 0x20c45e80ab0131 0x45404b86510e66 0x4f4500820e8107) (w 0xdcc11e86230706 0x31438080f5011e 0x1db4164817b126a 0x12ec04180550d66))) (q (q (w 0x24000861700ae 0x13ec82c802280af 0x36d444088a11e12 0xfec45788a9113e) (w 0x198404e402380ae 0x3782044cee90107 0x45402b8001126a 0x2417c80c0811f)) (q (w 0x26602b88be812f 0x7c459409f8cc2 0x226c1a08855116a 0x43c77485b507f6) (w 0x26446287330e6a 0x40478097013e 0x15c02d401f822a 0x279405e405b822a))))))) (q (q (q (q (q (q (w 0x24d4462889b1bba 0xfa408a801f00ae 0x4c462408f8002 0x220c0118295117e) (w 0x15c00f8ee90b6a 0x32c04f8115011e 0x4e02b81151bba 0x4e009805b00d9)) (q (w 0x34200fc2950055 0x8e64b8bcb0bb6 0xa1c06485c50231 0x9c428481451ebe) (w 0x2ffc5428bdb1c42 0x1864355860b09e2 0x1aac30c82ba8057 0xac15d8b3680af))) (q (q (w 0x4c1f28619070a 0xae00086ab00da 0x6ec4db80731ec5 0x16e004838f1b46) (w 0x1b404280ad1dd1 0x3ac7aa8268811f 0x9c401d4099866e 0x2640168fb30412)) (q (w 0x954528402d866e 0x22cc42a803d13e2 0x82433583431162 0x155c0db87370e66) (w 0xcdc0a5802d050e 0x1aac16986470c92 0xac009808f1136 0x281a016c001022a)))) (q (q (q (w 0x20e442a83b70046 0x2c5407f88b11166 0x23c3e1802d0ca2 0x40158013022a) (w 0x220c00f88c48047 0x431885f91136 0x7e36b802300da 0xafc00782fb1071)) (q (w 0x9402c8171101e 0xee41db8c971796 0xd0445888b310aa 0x3fc44d80090672) (w 0x226c00388c4801f 0x3c44181f300da 0x23c2da801f162a 0x1cd436b81150002))) (q (q (w 0x4c015802d0ca2 0x1e1dc82da8003 0x17442e5851b2099 0x22414380f917f2) (w 0x155c036808d022a 0x7e1f58008801f 0x22cc45a816f010d 0x1cd46288793021e)) (q (w 0x23146ee8d69117e 0x377400781151136 0x6000806d0026 0xc6a011c55f01e1) (w 0x2a14278803b00ee 0x1aac30c8bff13ce 0x235a012c009162a 0xae46388e5018e))))) (q (q (q (q (w 0x227a016c04701e5 0x22ca01ec89d0bc2 0x45401e8bf50092 0x2cc2000c0010026) (w 0x2d0c459404997ee 0x3f9c45e88b100b3 0x4009811500ef 0x1b441db80068003)) (q (w 0x1e0238fe70792 0x3cd2000c00100d5 0x170c751801b0532 0x2417c81b51322) (w 0x3e408b8b3a8027 0x56c4594087848a 0x17c44d40899172 0x22f4701850680bf))) (q (q (w 0xc92019c0330a2e 0xc0af87510262 0x1604135832116da 0x26041db8bf506e2) (w 0x11c44d88b30bae 0x71c019808f9162 0x22ec08a805f1176 0x9aa019c113118a)) (q (w 0x22cc5fa80fd20b2 0x22ec462889b116a 0xce03581150066 0xda407e8cbf17d1) (w 0x345c44d88b317ea 0x22d408a806b1176 0xcc0d288c50f86 0x18a019c0010226)))) (q (q (q (w 0x15a43a884910b42 0x226c45d88b91106 0x454459800105de 0x142202fc4f300d6) (w 0x23c18486250146 0x45428d81c71176 0x17c73280a100d6 0xd2a02fc0090002)) (q (w 0x92c462805f022a 0x2fd407240338066 0x235c463802b01ce 0x1b5c01e80610086) (w 0x22015c0330bf2 0x267402d403d830a 0x16e5c28f030152 0x4171803d034a))) (q (q (w 0x36fc74a403d8066 0x17e0048619036a 0x22d446287170111 0x186004803d00d6) (w 0x1cc1f189e90c15 0x544052836101a6 0x42410d807f06ae 0x2417186170a5a)) (q (w 0x1fe0d5808680c7 0x2c540dd833700e5 0x29403d82dd00de 0x1fc1ab813b02a2) (w 0x7401580770d56 0x1ac05c88c500c6 0x17c03081a5022a 0x41718033007a)))))) (q (q (q (q (q (w 0xdfc004401d8012 0x2840e9839a807b 0x2d3c25e405f8002 0xa0c012802080c3) (w 0x186403087010df2 0x11bc3d282be8043 0x2a1403980210126 0x27a4004861909e2)) (q (w 0x3994050800105c6 0x2141cd805f0002 0x74462824b0066 0x22c58a80168043) (w 0x5e00486191616 0x28430c851b04cd 0x1da012c0011cca 0x5c177802b00ae))) (q (q (w 0x3994050806b022a 0xcc4628021004a 0xa0200bc001003a 0xbdc41e401d81fa) (w 0x5c04a402190b2 0x7e00f8076804b 0x170c03e811500d6 0x3a015c017004a)) (q (w 0x198408a8ddd009e 0x5c45f802503a6 0x74459400f80d6 0x198423e889b116a) (w 0x92c00b88bf0ea2 0xac007806b118a 0xb8c060400f822a 0x3c0508017012a)))) (q (q (q (w 0x307c05b401d8002 0x7ac00f8e3302e2 0x98400e801b0026 0x3c0c05781430712) (w 0x2540da8e951322 0x3c050801705c6 0x3e00481150002 0x26942dd82811135)) (q (w 0x22fc03588b50986 0x5c46281151166 0x5c17180cd00b6 0x3c73288c5034a) (w 0x3f9c08340018002 0x4e08a804e801f 0x1b200bc8bf0cc2 0x154002806b1ace))) (q (q (w 0x5c08a88b30002 0x6000806d00d6 0x47c3398557040d 0x419c834f0e6e) (w 0xe401d40058012 0x26c1988377002f 0x4e4004401b8002 0xd3c3398378803b)) (q (w 0xb8200fc213083a 0x960ab8643007a 0x26c22080050035 0x16405a401b8002) (w 0xae7f3895b203e 0x92019c1150036 0x1d3c12281430d0e 0x85419883610716))))) (q (q (q (q (w 0x404d8005066a 0x2404d801e800b 0x960008005003f 0x33c022814b0739) (w 0x241e7809b036e 0x15e06180d88073 0x8ac44281990e15 0xee41d984dd086e)) (q (w 0x43c16d816f0e4a 0x15c02385710e6a 0x2e402188b280af 0x7202dc11500b3) (w 0x3a445c40438086 0x4544598c4b00bf 0x22cc01283f680c3 0xc540ce8018804b))) (q (q (w 0x1764399810f0002 0x1840124019808e 0xcc462805b022a 0x10c08a88c5004a) (w 0x40c19a40338172 0x256c19c809b00f2 0x6445e40438e6e 0x1cd4030cfe70033)) (q (w 0x42ab80791fce 0xcc02c80010086 0x134019c06b022a 0xcc00082b700d6) (w 0x10e18280088067 0x22026c2fb0011 0xaf4004405985f2 0x1be0c3800880c7)))) (q (q (q (w 0x22039c34d0011 0xd3c0044077857e 0x1ee6d1800880f3 0x2203ece510011) (w 0x2644004407f9d2a 0x21e0238348810b 0x3a62045c3c30011 0x62c004408f808e)) (q (w 0x2606d80088127 0x2fa04cc04705b5 0x1b46fc4047808e 0xcc6fc409f8066) (w 0x28c05d800e8147 0x1a40008115013e 0x353c287400f8066 0x403d80a901de))) (q (q (w 0xddc045404d809a 0x194401485c880f7 0x1ccc0448f528053 0x1a40ed88c50052) (w 0x1ec08a804d0066 0x32f203dc001001e 0x41c39b841b0672 0x403481db118a)) (q (w 0x1ec00a80230066 0x5608a800f009a 0x454019805f0165 0xbc20e80708047) (w 0x91401f814b00f2 0x11405389ad1fe6 0x2ee407b80830046 0x3c32885c90052)))))))) (q (q (q (q (q (w 0x1b44628001022a 0x9b419a40238066 0x1b0419c8009023a 0xac02287350422) (w 0x8c000800f03a6 0x382015c1150aae 0x1a040ff8ed517ce 0x11401a82110d82)) (q (w 0x1cd401b83391fca 0x400a800f0056 0x155c011806d118a 0x3e08a8033013a) (w 0xb9c566812b1165 0x547f7800f1ea6 0x1ccc03688c5022a 0xb52007c05b0046))) (q (q (w 0x1724085820b00e6 0x25200ac06d0ca2 0x7fa011c03300da 0x834031806f01c2) (w 0x29c01d83990372 0x141c284859b07de 0x1b43e18023126a 0x3c28d80330002)) (q (w 0x2e433080648047 0xae08a80230066 0x4e01580130045 0x22fa011c0331ad1) (w 0x13c04f402b8066 0x1d3a01ac023022a 0x43c0228049000e 0xa439a87330aae)))) (q (q (q (w 0x1fc1b0837506ee 0x454036803300a6 0x402181c7001e 0x4c45a4007806a) (w 0x89c1dc83028027 0x220c04380991aea 0x3c2da8001062a 0x57439a8ca903aa)) (q (w 0x231400984c30b76 0x1b4011802b003a 0x532003c007038e 0x9dc61e86e10d2e) (w 0xc5442a808702fa 0x75400785b50002 0x16ec0ae87351952 0xac00380130986))) (q (q (w 0xac33088c5003a 0xb442c400780da 0x1ac02d8006801f 0x316c6c68040800f) (w 0x231441c88b51176 0x2440038001062a 0x1c4628839116a 0x8bc22f805c8027)) (q (w 0x418a873709be 0x157c39984c50abe 0x15cc2b88030803b 0x418a873512b6) (w 0x5a011cab11fce 0x5e02c80ef0882 0x5c002c0051189 0x45404d8039003e))))) (q (q (q (w 0x7445940178002 0x5c016c1150057 0xe400d4017812a 0x7c00281150002) (w 0x5c00080130072 0x22ca002c095022a 0x14009c1150046 0x14016806c800b)) (q (w 0x45400d8024800b 0x82c19a4017918a 0x26c00b810b00e6 0x5e08a802b0002) (w 0xc2009c013012a 0x3f9c39a8001062a 0x15942b18ab100aa 0x1547f3806d0e66))) (q (q (w 0x21a00dcd690026 0xc5442a88bb1806 0x1cd42b185650002 0x1b4002801b0e66) (w 0x5c03040058026 0x4e00b8fe70e6a 0x20e444180911169 0xdf200bc007118a)) (q (w 0x23c400800302be 0x1764115819d1422 0x3f9c05a80d71ade 0x3bdc7634003821e) (w 0x3bc1b0803b07e2 0x164042807f13ea 0xdc0050002 0x0)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1523833),(1,5152311462973577726558828002517032),(2,15436062841),(3,1253497),(4,96218677321891),(5,1144046262452748502),(6,9445746396615687757976),(7,524937356227461057786728316984),(8,131957301805228),(9,139654150987897),(10,1080987618177294426),(11,1144031965311082587),(12,1053911040402489405),(13,9371914363980993241209),(14,68727597654101),(16,7822176175561252700217),(19,120),(20,8855477589709448650842),(21,116556622143579),(23,1008927826794610844),(27,990861744594051162),(30,873787398689079446),(34,1058466871261904986),(35,314474553079773124837975187496),(37,581901641863216749324537102426),(40,106663500767381),(43,318539524036819270759901338726526544748584),(44,12416639145),(51,963870936913961112),(53,124),(54,2089050),(55,11342749859),(58,1058466871261806682),(59,103366442385556),(62,130304477339796),(63,127006345191593),(64,116558635663509),(65,8855446078253737812061),(66,127005875314838),(70,17249059056),(73,6936804528615503184020),(75,127007083389097),(78,1080987070099226717),(80,12215058489),(90,1053965472334954589),(101,14227841115),(113,1008925627771322520),(118,977398781112287384),(123,102815008776282),(124,14765604954),(131,1008922873153028187),(138,213),(159,101717040758936),(160,9371792768990950310058),(165,129206375243866),(171,129206240960602),(181,1053945679448416410),(219,123709890592858),(266,103366643802266),(290,13557252186),(310,873801142919979098),(323,14765211738),(339,9445746394416664527000),(345,129207381909594),(367,1058457524406288474),(382,1044962120767660190),(508,120958829715546),(526,1058449279075770522),(1042,1058448727910678691),(1178,127008694264009),(1197,15704498268),(1274,842274297670394025),(1338,117661368910023),(1393,1058450378654703779),(1500,1062978720179380399),(1532,131955422748872),(1550,131407411994782),(1551,1058472919313989790),(1683,117658147291287),(1762,1080994766009639021),(1816,963877533245440151),(1873,1071983719337189542),(1875,113262516986039),(1936,131957099831356),(2035,15704498285),(2086,10805797016)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2451806 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (w 0x142419c81430661 0x20c07180f70e6e 0x1c00080150052 0x3a8c1364015800a) (w 0x6cc1088009042a 0xce42ab80450d82 0x12c00a87350e66 0x260028001000e)) (q (w 0x23944708047110d 0x4542fc8009003a 0x2840e38013000a 0x15a004c01b000e) (w 0x3f9c00185b5126a 0x4544ad80131e42 0x244ad80cb000a 0xe0e381150036))) (q (q (w 0x371412282a7020d 0x30740768a75091e 0xec6938097183e 0x21403f837713ea) (w 0x6d4000800700b2 0xce40b580768013 0x38c402880091e42 0x1fc0338d2706ee)) (q (w 0x1c0008059010a 0x1bc0d788248013 0x6e2ab8044802b 0x52c0ab803d005d) (w 0x1d41228143036e 0xce40a083310416 0x2ee407b801b0e6e 0x23400486510052)))) (q (q (q (w 0x5400981150006 0x1d200fc001000a 0x5400f87330aae 0x2400b8001000a) (w 0x4c08a8003011a 0x647904003800a 0xe00980031fce 0xcc419c801b0e6d)) (q (w 0xa45dc80f706ee 0x2600080050ca2 0x1d41598ea715c5 0x1cd439983390aae) (w 0xb7a004c0010012 0x1d404982450242 0xce40a0841d0416 0x2ee407b801b0e6e))) (q (q (w 0x1400086510052 0x1c0098009027e 0x1f400840158006 0x3e40408bb90296) (w 0x40038287008a 0x4fc00a87330aae 0x1408a80130012 0x2382004c003000e)) (q (w 0x3e01088e5001e 0x1c08a8009003a 0x272004c0030026 0x155c46280b5006e) (w 0x36046800c8023 0x24d407c8bf9050e 0x462ab80070022 0x123420c82fd0895))))) (q (q (w 0x342e78bf908c6 0xa1c826808d01f2 0x4008800b07f2 0x244ad85570026) (w 0x60038005022a 0x256c000855f001d 0x4c08a80030012 0xac0364001800e)) (w 0x9c03581150002 0x0 0x0 0x0)))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H1_R1_H2_R1.H2 := by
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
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
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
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
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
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
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z763 := (m.lowC 15 0 [14, 13, 7, 31, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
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
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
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
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1122 := (m.upC 22 0 [20, 18, 6] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1313 := (m.upC 25 1 [29, 17, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1385 := (m.upC 27 0 [26, 11, 59] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1391 := (m.upC 27 0 [25, 11, 59] (by decide))
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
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
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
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
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
  have Z1845 := (m.upC 35 1 [43, 51, 3] (by decide))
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
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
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
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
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
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2183 := (m.upC 42 0 [40, 46, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2264 := (m.upC 43 1 [41, 35, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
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
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2480 := (m.upC 47 1 [43, 63, 15] (by decide))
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
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2619 := (m.lowC 50 0 [51, 54, 58, 34, 18] (by decide))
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
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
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
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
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
  have Z3089 := (m.upC 59 1 [57, 63, 51] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3092 := (m.upC 59 1 [57, 51, 43] (by decide))
  have Z3093 := (m.upC 59 1 [57, 51, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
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
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3606 := (m.bitC 30 0 (by decide))
  have Z3608 := (m.bitC 30 1 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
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
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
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
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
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
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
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
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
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
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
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
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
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
  have u2 := (R (R Z3913 u32 32) u96 96)
  have u66 := (R (R Z3914 u32 32) u96 96)
  have u3 := (R (R Z3953 u32 32) u96 96)
  have u67 := (R (R Z3954 u32 32) u96 96)
  have u8 := (R (R Z3989 u32 32) u96 96)
  have u72 := (R (R Z3990 u32 32) u96 96)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2451806 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3661,(R u1 Z15 1),(R u1 Z15 1)⟩,(R Z1028 u5 5),(R (R (R Z1820 u44 44) u52 52) u164 164),(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z469 u66 66),Z4063,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1196,(R u7 Z1971 7),(R Z2801 u114 114)⟩,⟨⟨(R u6 Z641 6),Z4143,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1410,(R (R (R Z2194 u44 44) u59 59) u171 171),Z2910⟩,⟨(R u50 Z863 50),Z1579,Z2360,Z3319⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3813,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1065 6),Z1847,Z2690⟩,⟨⟨Z503,Z4080,Z503,Z503⟩,Z1271,Z2023,Z2823⟩,⟨⟨(R u70 Z677 70),Z4165,(R u70 Z677 70),(R u70 Z677 70)⟩,(R (R Z1450 u61 61) u157 157),Z2259,(R u122 Z3091 122)⟩,⟨Z913,(R u65 Z1670 65),Z2390,Z3380⟩⟩,⟨⟨⟨(R u1 Z373 1),Z4023,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u70 Z1102 70),Z1889,Z2729⟩,⟨⟨(R (R Z551 u44 44) u140 140),(R (R Z4099 u32 32) u96 96),(R (R Z551 u44 44) u140 140),(R (R Z551 u44 44) u140 140)⟩,Z1322,(R Z2061 u72 72),Z2845⟩,⟨(R u71 Z726 71),Z1490,Z2283,Z3198⟩,⟨(R Z947 u67 67),Z1730,(R (R (R Z2461 u44 44) u64 64) u176 176),Z3446⟩⟩,⟨⟨⟨Z428,Z4044,Z428,Z428⟩,(R u71 Z1144 71),(R u6 Z1925 6),(R u50 Z2764 50)⟩,⟨⟨Z599,Z4119,Z599,Z599⟩,(R (R Z1374 u89 89) u123 123),(R (R (R Z2140 u44 44) u58 58) u170 170),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z804 1),Z1534,Z2336,(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨Z988,Z1774,(R u57 Z2502 57),Z3551⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3670,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1037,Z1828,Z2639⟩,⟨⟨Z477,Z4067,Z477,Z477⟩,(R (R Z1214 u72 72) u96 96),(R u7 Z1977 7),Z2807⟩,⟨⟨(R u6 Z648 6),Z4153,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1417,(R (R (R Z2219 u105 105) u111 111) u123 123),(R u57 Z2928 57)⟩,⟨Z882,(R Z1584 u96 96),Z2365,Z3325⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3823,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u6 Z1073 6),Z1851,(R Z2694 u114 114)⟩,⟨⟨Z510,Z4086,Z510,Z510⟩,Z1277,(R Z2034 u8 8),Z2832⟩,⟨(R u7 Z694 7),(R (R Z1454 u61 61) u157 157),Z2264,Z3095⟩,⟨(R Z924 u3 3),Z1693,Z2395,Z3386⟩⟩,⟨⟨⟨(R u1 Z382 1),Z4029,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u7 Z1113 7),(R Z1900 u69 69),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨Z566,Z4103,Z566,Z566⟩,(R (R Z1345 u59 59) u155 155),(R u57 Z2074 57),Z2850⟩,⟨Z752,(R Z1502 u32 32),(R (R Z2302 u61 61) u173 173),Z3211⟩,⟨Z952,(R (R Z1745 u66 66) u114 114),Z2480,Z3491⟩⟩,⟨⟨⟨Z437,Z4049,Z437,Z437⟩,(R u71 Z1152 71),(R u70 Z1941 70),Z2768⟩,⟨⟨Z609,Z4124,Z609,Z609⟩,Z1379,(R u122 Z2160 122),Z2891⟩,⟨(R u65 Z821 65),Z1549,Z2341,Z3295⟩,⟨Z995,Z1780,(R u50 Z2547 50),Z3608⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3743,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1045,Z1835,(R Z2645 u123 123)⟩,⟨⟨Z484,Z4072,Z484,Z484⟩,(R u57 Z1225 57),(R u71 Z1994 71),Z2812⟩,⟨⟨(R u70 Z661 70),Z4157,(R u70 Z661 70),(R u70 Z661 70)⟩,(R Z1426 u96 96),Z2250,(R u122 (R u121 Z2976 121) 122)⟩,⟨(R (R Z897 u66 66) u114 114),(R u1 Z1647 1),Z2371,Z3352⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3868,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1086 70),(R Z1874 u5 5),Z2700⟩,⟨⟨Z519,(R (R Z4090 u32 32) u96 96),Z519,Z519⟩,(R (R Z1291 u58 58) u154 154),Z2043,Z2836⟩,⟨(R u7 Z701 7),(R (R Z1477 u89 89) u125 125),Z2269,Z3178⟩,⟨Z929,(R u50 Z1699 50),Z2401,Z3415⟩⟩,⟨⟨⟨(R u65 Z396 65),Z4033,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1122 7),(R u6 Z1912 6),Z2753⟩,⟨⟨Z575,Z4109,Z575,Z575⟩,Z1353,(R u57 Z2081 57),Z2856⟩,⟨Z772,Z1514,(R (R Z2326 u111 111) u125 125),(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R (R Z977 u52 52) u148 148),Z1751,(R Z2485 u111 111),Z3505⟩⟩,⟨⟨⟨Z448,Z4053,Z448,Z448⟩,Z1158,(R u70 Z1949 70),Z2781⟩,⟨⟨Z616,Z4129,Z616,Z616⟩,Z1389,(R Z2165 u105 105),Z2896⟩,⟨Z845,(R Z1555 u32 32),Z2346,Z3307⟩,⟨Z1001,Z1789,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178),Z3632⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3756,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1054 u69 69),Z1842,Z2680⟩,⟨⟨(R Z495 u3 3),Z4076,(R Z495 u3 3),(R Z495 u3 3)⟩,(R u57 Z1232 57),(R Z2005 u111 111),Z2817⟩,⟨⟨(R u70 Z670 70),Z4161,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1433,Z2255,(R u122 (R Z2998 u114 114) 122)⟩,⟨Z903,(R u1 Z1655 1),Z2385,Z3373⟩⟩,⟨⟨⟨(R u71 Z313 71),(R (R Z4019 u32 32) u96 96),(R u71 Z313 71),(R u71 Z313 71)⟩,(R u70 Z1095 70),Z1881,(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z527,(R (R Z4094 u32 32) u96 96),Z527,Z527⟩,(R (R Z1295 u58 58) u154 154),Z2051,Z2840⟩,⟨(R u71 Z714 71),Z1481,Z2274,(R (R (R Z3183 u58 58) u61 61) u190 190)⟩,⟨Z937,(R u50 Z1707 50),Z2439,Z3427⟩⟩,⟨⟨⟨Z421,Z4037,Z421,Z421⟩,(R u7 Z1129 7),(R u6 Z1920 6),(R u50 Z2759 50)⟩,⟨⟨Z579,Z4114,Z579,Z579⟩,(R (R Z1370 u89 89) u123 123),Z2124,Z2862⟩,⟨(R (R Z791 u72 72) u96 96),(R Z1529 u96 96),Z2330,(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨Z982,Z1763,(R u57 (R u50 Z2493 50) 57),Z3524⟩⟩,⟨⟨⟨Z457,Z4059,Z457,Z457⟩,(R (R Z1184 u8 8) u32 32),Z1958,Z2788⟩,⟨⟨Z625,Z4134,Z625,Z625⟩,Z1403,Z2185,Z2906⟩,⟨(R u50 Z854 50),Z1573,Z2356,(R Z3315 u96 96)⟩,⟨Z1019,(R Z1798 u67 67),Z2594,Z3642⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3663,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1032,(R (R (R Z1823 u44 44) u52 52) u164 164),(R (R (R Z2619 u52 52) u59 59) u179 179)⟩,⟨⟨(R Z472 u66 66),(R (R Z4064 u32 32) u96 96),(R Z472 u66 66),(R Z472 u66 66)⟩,Z1202,(R u7 Z1973 7),(R Z2804 u114 114)⟩,⟨⟨(R u6 Z642 6),Z4144,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1411,(R (R (R Z2195 u44 44) u59 59) u171 171),Z2911⟩,⟨(R Z866 u2 2),(R Z1581 u96 96),Z2361,Z3320⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3816,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1067 6),Z1848,Z2691⟩,⟨⟨Z504,Z4082,Z504,Z504⟩,Z1272,Z2025,Z2824⟩,⟨⟨(R u70 Z679 70),Z4167,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1451 u61 61) u157 157),Z2260,(R u122 Z3092 122)⟩,⟨Z916,(R u65 Z1673 65),Z2392,Z3382⟩⟩,⟨⟨⟨(R u1 Z376 1),Z4026,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u70 Z1103 70),Z1890,Z2736⟩,⟨⟨(R (R Z552 u44 44) u140 140),(R (R Z4100 u32 32) u96 96),(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,Z1333,(R u57 Z2067 57),Z2846⟩,⟨(R u71 Z729 71),Z1491,(R (R Z2297 u61 61) u173 173),Z3200⟩,⟨(R Z949 u67 67),(R (R Z1742 u66 66) u114 114),Z2473,Z3472⟩⟩,⟨⟨⟨Z431,Z4045,Z431,Z431⟩,(R u71 Z1146 71),(R u70 Z1935 70),(R u50 Z2765 50)⟩,⟨⟨(R Z601 u5 5),Z4121,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1375,(R (R (R Z2141 u44 44) u58 58) u170 170),Z2886⟩,⟨(R u1 Z808 1),Z1545,Z2337,Z3291⟩,⟨Z992,Z1775,(R u57 Z2503 57),Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3689,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1039,Z1830,(R (R Z2641 u113 113) u123 123)⟩,⟨⟨Z478,Z4068,Z478,Z478⟩,(R (R Z1215 u72 72) u96 96),(R u7 Z1978 7),Z2808⟩,⟨⟨(R u6 Z650 6),Z4154,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1421,(R (R Z2220 u105 105) u123 123),(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨(R (R Z894 u66 66) u114 114),(R Z1585 u96 96),Z2366,Z3327⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3824,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u6 Z1074 6),Z1852,(R Z2695 u114 114)⟩,⟨⟨Z512,Z4087,Z512,Z512⟩,Z1280,(R Z2035 u8 8),Z2833⟩,⟨(R u7 Z695 7),Z1457,Z2266,Z3096⟩,⟨Z925,Z1695,Z2396,Z3388⟩⟩,⟨⟨⟨(R u1 Z383 1),Z4030,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1116 7),(R Z1901 u69 69),(R Z2750 u125 125)⟩,⟨⟨Z569,Z4105,Z569,Z569⟩,(R (R Z1346 u59 59) u155 155),(R u57 Z2076 57),Z2853⟩,⟨(R (R Z760 u8 8) u32 32),(R Z1505 u32 32),Z2311,Z3231⟩,⟨Z954,Z1746,(R Z2482 u111 111),Z3495⟩⟩,⟨⟨⟨Z440,(R (R Z4050 u32 32) u96 96),Z440,Z440⟩,(R u71 Z1153 71),(R u70 Z1944 70),(R u50 Z2770 50)⟩,⟨⟨Z610,Z4126,Z610,Z610⟩,Z1383,Z2161,Z2892⟩,⟨(R u65 Z824 65),Z1550,Z2342,Z3296⟩,⟨Z998,Z1783,(R u50 Z2548 50),Z3610⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3746,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1048,Z1837,(R (R Z2646 u113 113) u123 123)⟩,⟨⟨Z487,Z4073,Z487,Z487⟩,(R u57 Z1226 57),(R u71 Z1997 71),Z2813⟩,⟨⟨(R u70 Z664 70),Z4158,(R u70 Z664 70),(R u70 Z664 70)⟩,(R Z1427 u96 96),Z2251,(R u122 (R u121 Z2978 121) 122)⟩,⟨Z898,(R u1 Z1649 1),Z2380,Z3353⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z4016,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1089 70),(R Z1875 u5 5),Z2707⟩,⟨⟨(R Z521 u67 67),(R (R Z4091 u32 32) u96 96),(R Z521 u67 67),(R Z521 u67 67)⟩,(R (R Z1292 u58 58) u154 154),Z2045,Z2837⟩,⟨(R u7 Z703 7),(R Z1478 u125 125),Z2270,(R (R (R (R Z3179 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z931,(R u50 Z1701 50),Z2404,Z3417⟩⟩,⟨⟨⟨(R u65 Z399 65),Z4034,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u7 Z1124 7),(R u6 Z1914 6),(R u50 Z2754 50)⟩,⟨⟨Z576,Z4111,Z576,Z576⟩,Z1354,(R u57 Z2083 57),Z2857⟩,⟨Z778,Z1516,(R (R Z2327 u105 105) u125 125),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z978,Z1752,(R Z2486 u111 111),Z3506⟩⟩,⟨⟨⟨Z450,Z4055,Z450,Z450⟩,Z1163,(R u70 Z1950 70),Z2782⟩,⟨⟨Z618,Z4130,Z618,Z618⟩,Z1390,Z2170,Z2897⟩,⟨Z847,(R Z1559 u32 32),Z2348,(R Z3312 u96 96)⟩,⟨Z1002,(R Z1794 u67 67),(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178),Z3633⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3757,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1056 u69 69),Z1843,Z2681⟩,⟨⟨(R Z496 u3 3),(R (R Z4077 u32 32) u96 96),(R Z496 u3 3),(R Z496 u3 3)⟩,(R u57 Z1234 57),Z2011,Z2819⟩,⟨⟨(R u70 Z673 70),Z4162,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1434,Z2256,Z3052⟩,⟨Z905,(R u1 Z1656 1),Z2387,Z3375⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z4020,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u70 Z1097 70),Z1883,(R (R Z2724 u61 61) u181 181)⟩,⟨⟨Z528,(R (R Z4096 u32 32) u96 96),Z528,Z528⟩,(R u122 Z1308 122),Z2054,Z2841⟩,⟨(R u71 Z717 71),Z1486,Z2275,(R u122 Z3195 122)⟩,⟨Z939,(R u50 Z1710 50),(R (R (R Z2456 u44 44) u64 64) u176 176),Z3430⟩⟩,⟨⟨⟨Z424,Z4038,Z424,Z424⟩,(R u7 Z1130 7),(R u6 Z1921 6),(R u50 Z2760 50)⟩,⟨⟨Z580,Z4115,Z580,Z580⟩,(R (R Z1371 u89 89) u123 123),Z2126,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z792,(R Z1530 u96 96),Z2332,(R (R Z3259 u123 123) u125 125)⟩,⟨Z983,(R Z1768 u3 3),(R u57 (R u50 Z2496 50) 57),Z3545⟩⟩,⟨⟨⟨Z459,Z4060,Z459,Z459⟩,(R (R Z1187 u8 8) u32 32),(R u7 Z1965 7),Z2793⟩,⟨⟨(R Z627 u69 69),Z4138,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1404,Z2188,Z2907⟩,⟨Z856,Z1575,Z2357,(R Z3316 u96 96)⟩,⟨Z1022,Z1799,Z2610,Z3644⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3665,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1034,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2626⟩,⟨⟨(R Z473 u66 66),Z4065,(R Z473 u66 66),(R Z473 u66 66)⟩,(R (R Z1210 u72 72) u96 96),(R u7 Z1974 7),(R Z2805 u114 114)⟩,⟨⟨(R u6 Z644 6),Z4145,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1415,(R (R Z2196 u59 59) u171 171),(R u57 Z2926 57)⟩,⟨Z872,(R Z1582 u96 96),Z2362,Z3321⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3817,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u6 Z1069 6),Z1849,Z2692⟩,⟨⟨Z506,Z4084,Z506,Z506⟩,Z1274,Z2028,Z2829⟩,⟨Z686,(R (R Z1452 u61 61) u157 157),Z2261,(R u122 Z3093 122)⟩,⟨(R Z919 u3 3),(R u65 Z1679 65),Z2393,Z3384⟩⟩,⟨⟨⟨(R u1 Z377 1),Z4027,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1105,Z1892,Z2742⟩,⟨⟨(R (R Z553 u44 44) u140 140),(R (R Z4101 u32 32) u96 96),(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,Z1334,(R u57 Z2070 57),Z2847⟩,⟨(R Z735 u111 111),Z1499,(R (R Z2299 u61 61) u173 173),(R u122 Z3203 122)⟩,⟨(R Z950 u67 67),(R (R Z1743 u66 66) u114 114),Z2474,Z3488⟩⟩,⟨⟨⟨Z433,Z4046,Z433,Z433⟩,(R u71 Z1148 71),(R u70 Z1938 70),(R u50 Z2766 50)⟩,⟨⟨(R Z602 u5 5),Z4122,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1377,(R (R (R Z2143 u44 44) u58 58) u170 170),Z2887⟩,⟨(R u1 Z811 1),Z1546,Z2339,Z3292⟩,⟨Z993,Z1777,(R u57 Z2505 57),Z3603⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3690,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,Z1041,Z1831,(R (R Z2642 u113 113) u123 123)⟩,⟨⟨Z480,Z4069,Z480,Z480⟩,(R u57 Z1220 57),(R u71 Z1988 71),Z2809⟩,⟨⟨(R u6 Z651 6),Z4155,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1423 u96 96),(R (R Z2221 u111 111) u123 123),(R u122 (R u121 Z2973 121) 122)⟩,⟨(R (R Z895 u66 66) u114 114),Z1640,Z2368,Z3328⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3854,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u6 Z1076 6),Z1860,(R Z2697 u114 114)⟩,⟨⟨Z513,Z4088,Z513,Z513⟩,Z1281,Z2038,Z2834⟩,⟨(R u7 Z697 7),Z1468,Z2267,(R Z3103 u123 123)⟩,⟨Z926,(R u50 Z1696 50),Z2398,Z3390⟩⟩,⟨⟨⟨(R u1 Z386 1),Z4031,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u7 Z1118 7),(R Z1902 u69 69),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z570,Z4107,Z570,Z570⟩,(R (R Z1347 u59 59) u155 155),(R u57 Z2078 57),Z2854⟩,⟨(R (R Z763 u8 8) u32 32),Z1512,(R (R (R Z2323 u105 105) u111 111) u125 125),(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R (R Z973 u52 52) u148 148),Z1748,(R Z2483 u111 111),Z3500⟩⟩,⟨⟨⟨(R Z442 u2 2),Z4051,(R Z442 u2 2),(R Z442 u2 2)⟩,(R u71 Z1155 71),(R u70 Z1946 70),(R u50 Z2771 50)⟩,⟨⟨Z612,Z4127,Z612,Z612⟩,Z1384,(R u122 Z2162 122),Z2893⟩,⟨(R u65 Z830 65),Z1552,Z2343,Z3298⟩,⟨Z999,Z1784,(R u50 Z2551 50),Z3611⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3749,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R Z1051 u69 69),Z1839,Z2678⟩,⟨⟨Z490,Z4074,Z490,Z490⟩,(R u57 Z1229 57),(R u71 Z2000 71),Z2814⟩,⟨⟨(R u70 Z667 70),Z4159,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1428,Z2253,(R u122 (R u121 Z2979 121) 122)⟩,⟨Z900,(R u1 Z1650 1),Z2381,Z3359⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4017,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1091 70),(R Z1876 u5 5),Z2713⟩,⟨⟨(R Z522 u67 67),(R (R Z4092 u32 32) u96 96),(R Z522 u67 67),(R Z522 u67 67)⟩,(R (R Z1293 u58 58) u154 154),Z2048,Z2838⟩,⟨(R u7 Z704 7),(R (R Z1479 u89 89) u125 125),Z2272,(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z933,Z1704,Z2435,Z3422⟩⟩,⟨⟨⟨(R u65 Z405 65),(R (R Z4035 u32 32) u96 96),(R u65 Z405 65),(R u65 Z405 65)⟩,(R u7 Z1126 7),(R u6 Z1915 6),Z2755⟩,⟨⟨Z577,Z4112,Z577,Z577⟩,Z1356,Z2117,Z2858⟩,⟨(R (R Z786 u72 72) u96 96),Z1517,(R (R (R Z2328 u105 105) u111 111) u125 125),(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨Z979,Z1754,Z2487,Z3517⟩⟩,⟨⟨⟨Z451,Z4057,Z451,Z451⟩,Z1170,(R u70 Z1951 70),Z2783⟩,⟨⟨Z619,Z4131,Z619,Z619⟩,Z1391,Z2181,Z2902⟩,⟨(R u50 Z849 50),Z1571,Z2351,(R Z3313 u96 96)⟩,⟨Z1003,(R Z1795 u67 67),(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178),Z3635⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3810,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1057,Z1845,Z2682⟩,⟨⟨(R Z500 u3 3),Z4078,(R Z500 u3 3),(R Z500 u3 3)⟩,(R u57 Z1235 57),Z2019,Z2820⟩,⟨⟨(R u70 Z674 70),Z4163,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1439,Z2257,(R u122 Z3089 122)⟩,⟨Z907,(R u1 Z1659 1),Z2388,Z3376⟩⟩,⟨⟨⟨Z368,Z4021,Z368,Z368⟩,(R u70 Z1099 70),Z1884,(R (R Z2725 u61 61) u181 181)⟩,⟨⟨Z538,(R (R Z4097 u32 32) u96 96),Z538,Z538⟩,(R u122 Z1313 122),(R Z2059 u72 72),Z2843⟩,⟨(R u71 Z720 71),Z1487,Z2276,(R u122 Z3196 122)⟩,⟨Z942,(R Z1715 u2 2),(R (R (R Z2458 u44 44) u64 64) u176 176),Z3441⟩⟩,⟨⟨⟨Z425,Z4040,Z425,Z425⟩,(R u71 Z1139 71),(R u6 Z1923 6),Z2761⟩,⟨⟨Z586,Z4117,Z586,Z586⟩,(R (R Z1372 u89 89) u123 123),Z2135,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z795 1),(R Z1531 u96 96),Z2334,(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨Z984,(R Z1769 u3 3),(R u57 (R u50 Z2497 50) 57),Z3546⟩⟩,⟨⟨⟨Z460,Z4061,Z460,Z460⟩,(R (R Z1189 u8 8) u32 32),(R u7 Z1967 7),Z2794⟩,⟨⟨(R Z628 u69 69),Z4141,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1405,(R (R (R Z2191 u44 44) u59 59) u171 171),Z2908⟩,⟨(R u50 Z858 50),Z1576,Z2358,Z3317⟩,⟨(R Z1025 u5 5),Z1800,(R (R (R Z2615 u52 52) u59 59) u179 179),Z3645⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z3668,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1035,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2630⟩,⟨⟨Z474,Z4066,Z474,Z474⟩,(R (R Z1213 u72 72) u96 96),(R u7 Z1976 7),Z2806⟩,⟨⟨(R u6 Z647 6),Z4146,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1416,(R (R (R Z2217 u105 105) u111 111) u123 123),(R u57 Z2927 57)⟩,⟨Z873,(R Z1583 u96 96),Z2363,Z3323⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3818,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u6 Z1071 6),Z1850,Z2693⟩,⟨⟨Z507,Z4085,Z507,Z507⟩,Z1275,(R Z2033 u8 8),Z2830⟩,⟨(R u7 Z691 7),(R (R Z1453 u61 61) u157 157),Z2262,(R u122 Z3094 122)⟩,⟨(R Z921 u3 3),(R (R Z1687 u105 105) u113 113),Z2394,Z3385⟩⟩,⟨⟨⟨(R u1 Z379 1),Z4028,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1110,Z1895,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨Z564,Z4102,Z564,Z564⟩,(R (R Z1344 u59 59) u155 155),(R u57 Z2072 57),Z2849⟩,⟨Z739,Z1500,(R (R Z2300 u61 61) u173 173),(R Z3208 u125 125)⟩,⟨Z951,(R (R Z1744 u66 66) u114 114),Z2477,Z3489⟩⟩,⟨⟨⟨Z434,Z4048,Z434,Z434⟩,(R u71 Z1150 71),(R u70 Z1940 70),Z2767⟩,⟨⟨Z607,Z4123,Z607,Z607⟩,Z1378,(R u122 Z2155 122),Z2890⟩,⟨(R Z814 u145 145),Z1547,Z2340,Z3293⟩,⟨Z994,Z1778,(R u57 Z2506 57),Z3606⟩⟩⟩,⟨⟨⟨⟨Z161,Z3696,Z161,Z161⟩,Z1043,Z1833,(R (R Z2644 u113 113) u123 123)⟩,⟨⟨Z481,Z4071,Z481,Z481⟩,(R u57 Z1223 57),(R u71 Z1991 71),Z2811⟩,⟨⟨(R u6 Z653 6),Z4156,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1424 u96 96),(R (R (R Z2222 u105 105) u111 111) u123 123),(R u122 (R u121 Z2975 121) 122)⟩,⟨(R (R Z896 u66 66) u114 114),(R u1 Z1644 1),Z2369,Z3351⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3866,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u6 Z1077 6),Z1869,(R Z2699 u114 114)⟩,⟨⟨Z516,Z4089,Z516,Z516⟩,Z1286,Z2042,Z2835⟩,⟨(R u7 Z700 7),(R (R Z1476 u89 89) u125 125),Z2268,Z3158⟩,⟨Z928,Z1698,Z2399,Z3413⟩⟩,⟨⟨⟨(R Z391 u137 137),Z4032,(R Z391 u137 137),(R Z391 u137 137)⟩,(R u7 Z1120 7),Z1905,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨Z574,Z4108,Z574,Z574⟩,(R (R Z1348 u59 59) u155 155),(R u57 Z2080 57),Z2855⟩,⟨Z766,Z1513,(R (R (R Z2325 u105 105) u111 111) u125 125),(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨(R (R Z975 u52 52) u148 148),Z1749,(R Z2484 u111 111),Z3501⟩⟩,⟨⟨⟨(R Z443 u2 2),Z4052,(R Z443 u2 2),(R Z443 u2 2)⟩,(R u71 Z1156 71),(R u70 Z1947 70),Z2777⟩,⟨⟨Z613,Z4128,Z613,Z613⟩,Z1385,(R u122 Z2163 122),Z2894⟩,⟨(R (R Z840 u89 89) u113 113),Z1553,Z2345,Z3304⟩,⟨Z1000,Z1786,(R u50 Z2560 50),Z3613⟩⟩⟩,⟨⟨⟨⟨Z187,Z3754,Z187,Z187⟩,(R Z1053 u69 69),Z1841,Z2679⟩,⟨⟨Z493,Z4075,Z493,Z493⟩,(R u57 Z1231 57),(R u71 Z2003 71),Z2815⟩,⟨⟨(R u70 Z668 70),Z4160,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1430,Z2254,(R u122 (R u121 Z2982 121) 122)⟩,⟨Z902,(R u1 Z1653 1),Z2383,Z3372⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4018,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u70 Z1093 70),Z1880,(R (R Z2721 u61 61) u181 181)⟩,⟨⟨(R Z526 u67 67),(R (R Z4093 u32 32) u96 96),(R Z526 u67 67),(R Z526 u67 67)⟩,(R (R Z1294 u58 58) u154 154),Z2049,Z2839⟩,⟨(R u7 Z706 7),(R (R Z1480 u89 89) u125 125),Z2273,(R (R (R (R Z3181 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z935,(R u50 Z1705 50),Z2437,Z3425⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z4036,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u7 Z1127 7),(R u6 Z1918 6),(R u50 Z2758 50)⟩,⟨⟨Z578,Z4113,Z578,Z578⟩,Z1365,Z2122,Z2859⟩,⟨(R (R Z789 u72 72) u96 96),(R Z1528 u96 96),Z2329,Z3246⟩,⟨Z981,Z1760,(R u57 (R u50 Z2490 50) 57),Z3519⟩⟩,⟨⟨⟨Z453,Z4058,Z453,Z453⟩,Z1176,Z1952,Z2787⟩,⟨⟨Z622,Z4132,Z622,Z622⟩,Z1395,Z2183,Z2903⟩,⟨(R u50 Z852 50),Z1572,Z2353,(R Z3314 u96 96)⟩,⟨Z1004,(R Z1797 u67 67),(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3641⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3811,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1063 6),Z1846,Z2683⟩,⟨⟨Z501,Z4079,Z501,Z501⟩,Z1269,Z2022,Z2821⟩,⟨⟨(R u70 Z676 70),Z4164,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1449 u157 157),Z2258,(R u122 Z3090 122)⟩,⟨Z911,(R Z1661 u161 161),Z2389,Z3378⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4022,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u70 Z1100 70),Z1886,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨(R (R Z550 u44 44) u140 140),(R (R Z4098 u32 32) u96 96),(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R Z1316 u89 89),(R Z2060 u72 72),Z2844⟩,⟨(R u71 Z723 71),Z1488,Z2280,(R u122 Z3197 122)⟩,⟨(R Z945 u67 67),Z1721,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3443⟩⟩,⟨⟨⟨Z427,Z4043,Z427,Z427⟩,(R u71 Z1142 71),(R u6 Z1924 6),Z2762⟩,⟨⟨Z590,Z4118,Z590,Z590⟩,(R Z1373 u123 123),(R (R (R Z2138 u44 44) u58 58) u170 170),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z798 1),(R Z1533 u96 96),Z2335,(R (R Z3261 u111 111) u125 125)⟩,⟨Z986,Z1773,(R u57 Z2499 57),Z3550⟩⟩,⟨⟨⟨(R Z468 u66 66),Z4062,(R Z468 u66 66),(R Z468 u66 66)⟩,Z1190,(R u7 Z1968 7),(R Z2800 u114 114)⟩,⟨⟨Z633,Z4142,Z633,Z633⟩,Z1409,(R (R (R Z2193 u44 44) u59 59) u171 171),Z2909⟩,⟨(R u50 Z860 50),Z1578,Z2359,Z3318⟩,⟨(R Z1027 u5 5),Z1812,(R (R (R Z2616 u52 52) u59 59) u179 179),Z3651⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
