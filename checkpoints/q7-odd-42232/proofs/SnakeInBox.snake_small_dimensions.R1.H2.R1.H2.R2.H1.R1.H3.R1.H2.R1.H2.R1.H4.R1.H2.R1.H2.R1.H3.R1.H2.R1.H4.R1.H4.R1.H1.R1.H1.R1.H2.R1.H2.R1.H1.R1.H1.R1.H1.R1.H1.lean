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
private def s974528 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 15704342545) (lf 286739) (lf 286739)) (lf 132503030833321) (lf 53331750412361) (lf 141303956185305)) (node (node (lf 46732801187861) (lf 116561655005256) (lf 46732801187861) (lf 46732801187861)) (lf 106115288719529) (lf 136904298930329) (lf 3260685)) (node (lf 6375858207) (lf 69823350956063) (lf 1585320401457348640) (lf 3457353)) (node (lf 26940786647049) (lf 47834057990211) (lf 8389501035) (lf 3539325))) (node (node (node (lf 581639) (lf 100066832859176) (lf 581639) (lf 581639)) (lf 1387141674136010772) (lf 1744981) (lf 876635)) (node (node (lf 84023517438318590189256710) (lf 128657222615126) (lf 84023517438318590189256710) (lf 84023517438318590189256710)) (lf 7084382990303170461848) (lf 999920078253801626) (lf 3490073)) (node (lf 53330676293657) (lf 140200551866527) (lf 23891640388) (lf 3473751)) (node (lf 10994736881380318609451) (lf 1477224663142154248) (lf 62129856897071) (lf 13422862408))) (node (node (node (lf 1286277) (lf 126455917625396) (lf 1286277) (lf 1286277)) (lf 105015642841239) (lf 1761367) (lf 1153061708313116862)) (node (node (lf 119307817394327) (lf 139653681234026) (lf 119307817394327) (lf 119307817394327)) (lf 846779546229620890) (lf 123709890977997) (lf 3178801)) (node (lf 3020202019) (lf 141300197728441) (lf 1071983720075411622) (lf 3506533)) (node (lf 12685025453) (lf 129207314784459) (lf 140203773452463) (lf 17046741118))) (node (node (node (lf 270353) (lf 109963645616186) (lf 270353) (lf 270353)) (lf 66524279136297) (lf 136903762043093) (lf 3195139)) (node (lf 6241361941) (lf 106115557187765) (lf 140202833862863) (lf 3277119)) (node (lf 56628003266595) (lf 46734412161093) (lf 1925227) (lf 3482023)) (node (lf 12819226795) (lf 8707854109071898132676) (lf 141303419314353) (lf 15435874311)))) (node (node (node (node (lf 73733) (lf 92369177608216) (lf 73733) (lf 73733)) (lf 8855234388183685070992) (lf 101553310987325458780586000) (lf 140754200363224)) (node (node (lf 117110136316053) (lf 128656283091016) (lf 117110136316053) (lf 117110136316053)) (lf 136901614297257) (lf 9150562459341049888920) (lf 3244303)) (node (lf 14966595743) (lf 96114251522628260181950494) (lf 123710025212121) (lf 3178833)) (node (lf 10920724719606218129416) (lf 98531217785703672605851654) (lf 7584194605) (lf 3473791))) (node (node (node (lf 1630343) (lf 116559507521576) (lf 1630343) (lf 1630343)) (lf 846777897163571348) (lf 186922681532436) (lf 8389500989)) (node (node (lf 118209782210711) (lf 126458870415456) (lf 118209782210711) (lf 118209782210711)) (lf 9150449853405299277976) (lf 53332555817045) (lf 3244321)) (node (lf 123705863954585) (lf 1581121) (lf 1892455) (lf 3342685)) (node (lf 128654538801323) (lf 119311039013061) (lf 69826438291503) (lf 14362386518))) (node (node (node (lf 1679517) (lf 139650057355316) (lf 1679517) (lf 1679517)) (lf 828762948696850582) (lf 188022327394326) (lf 141304358969537)) (node (node (lf 7969822190145161576596) (lf 139654620758136) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 68723839311931) (lf 8265136760400524181660) (lf 3424565)) (node (lf 3557105701) (lf 9445602264933595545760) (lf 136904835915977) (lf 3424615)) (node (lf 15906349229) (lf 7315497035) (lf 62129722499121) (lf 11275395112))) (node (node (node (lf 1319057) (lf 131953878499386) (lf 1319057) (lf 1319057)) (lf 66524816023605) (lf 123709622509721) (lf 3449251)) (node (lf 14832345243) (lf 103916399665309) (lf 122610245099679) (lf 3440961)) (node (lf 88859811084653856798556166) (lf 97926090784102505085681668) (lf 131407546245347) (lf 3424633)) (node (lf 16040583343) (lf 7449747535) (lf 9445818464107209818288) (lf 16107044871)))) (node (node (node (node (lf 1122437) (lf 105563317338136) (lf 1122437) (lf 1122437)) (lf 12550856883) (lf 132505178579145) (lf 1153058409375531192)) (node (node (lf 954862087519248516) (lf 117661971955796) (lf 954862087519248516) (lf 954862087519248516)) (lf 136902151184565) (lf 122610379350227) (lf 3178773)) (node (lf 12819095703) (lf 106115691372703) (lf 9445746397716005191888) (lf 3391829)) (node (lf 128104984289445) (lf 127008023109831) (lf 132507057873069) (lf 1089553))) (node (node (node (lf 79791760533807327459983364) (lf 128654135607336) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 1499191) (lf 119311307415701) (lf 1720444884026638398)) (node (node (lf 1253401) (lf 139653010145376) (lf 1253401) (lf 1253401)) (lf 105016045559963) (lf 68725987057749) (lf 3211559)) (node (lf 8265006124671624773776) (lf 11806208975238779568176) (lf 131407277777123) (lf 3440993)) (node (lf 7315267629) (lf 128107668971721) (lf 140203907735783) (lf 15704342533))) (node (node (node (lf 1302663) (lf 123157516910646) (lf 1302663) (lf 1302663)) (lf 35737953558581) (lf 118211661586583) (lf 141303956250849)) (node (lf 10404369013426501156891) (lf 68723839311925) (lf 53332690034775) (lf 3359031)) (node (lf 98967322140804) (lf 4765294659) (lf 136905372803241) (lf 3162479)) (node (lf 7449485359) (lf 7315497029) (lf 1657386792527724592) (lf 12885426183))) (node (node (node (lf 1234000593027235859) (lf 117660629778496) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 35737953443865) (lf 123709622493385) (lf 3383707)) (node (lf 12684861589) (lf 851282596235411612) (lf 140202699579551) (lf 3547567)) (node (lf 127005875364007) (lf 116561655931012) (lf 131407411765419) (lf 3539321)) (node (lf 35737416605737) (lf 14027448523) (lf 15168323762) (lf 1106044)))) (node (node (node (node (lf 1105927) (lf 131951596797976) (lf 1105927) (lf 1105927)) (lf 33538661720085) (lf 14430150867) (lf 1024059)) (node (node (lf 47830836387863) (lf 14228095060) (lf 47830836387863) (lf 47830836387863)) (lf 106115288604825) (lf 122610245066907) (lf 3211543)) (node (lf 35736342749209) (lf 105015911309487) (lf 9445746397715736690848) (lf 3539285)) (node (lf 8560081976655523119240) (lf 1646665) (lf 1957999) (lf 12080685108))) (node (node (node (lf 7379382255801213173892) (lf 100067638165556) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 1396146674501730326) (lf 990910679573217428) (lf 140203773386943)) (node (node (lf 10330428900450345598996) (lf 139653412798566) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 105015911211163) (lf 68725718556749) (lf 3424553)) (node (lf 1351717) (lf 11806208974138999439392) (lf 1071984270166999238) (lf 3375461)) (node (lf 11611234469) (lf 8560262142083443769480) (lf 131407411994831) (lf 16644087928))) (node (node (node (lf 1695903) (lf 136351656640566) (lf 1695903) (lf 1695903)) (lf 35737953558569) (lf 999917878962077846) (lf 1157564758318907584)) (node (lf 119857371906203) (lf 68723570810909) (lf 69825364418591) (lf 3506487)) (node (lf 56627600613411) (lf 4899512387) (lf 1117024664621465768) (lf 3375473)) (node (lf 11879702699) (lf 14027432133) (lf 141303419347177) (lf 14362001415))) (node (node (node (lf 46732801122323) (lf 131954281152576) (lf 46732801122323) (lf 46732801122323)) (lf 106115288719541) (lf 119311307448473) (lf 3260681)) (node (lf 2214846487) (lf 35738356211759) (lf 53332690051153) (lf 3227975)) (node (lf 1384489) (lf 47833655337027) (lf 1062978719843958954) (lf 3416479)) (node (lf 91880723694654925561987088) (lf 14966972615) (lf 25233924152) (lf 13422362641))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 16107044881) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 132504104607917) (lf 62128917192783) (lf 141303956185273)) (node (node (lf 83417800140907063963435012) (lf 117661166649416) (lf 83417800140907063963435012) (lf 83417800140907063963435012)) (lf 106115288719513) (lf 136903761928345) (lf 3326221)) (node (lf 10805829787) (lf 69823216705591) (lf 12986944728738600452128) (lf 3490121)) (node (lf 10920724719606218145828) (lf 56630687883331) (lf 7315742797) (lf 3359103))) (node (node (node (lf 1122439) (lf 102265856147496) (lf 1122439) (lf 1122439)) (lf 11363464596172608667668) (lf 51132995510293) (lf 876603)) (node (node (lf 100615985504407) (lf 131955757547606) (lf 100615985504407) (lf 100615985504407)) (lf 9150449853405433594024) (lf 990912328639266970) (lf 3522841)) (node (lf 87045020344130017658339344) (lf 140200551833775) (lf 23891640356) (lf 3490135)) (node (lf 129205167038635) (lf 1477224663142137864) (lf 69826572574767) (lf 14227767301))) (node (node (node (lf 1417349) (lf 128654940913716) (lf 1417349) (lf 1417349)) (lf 105015642742935) (lf 52232641372183) (lf 140203706269886)) (node (node (lf 119309428007063) (lf 16107143280) (lf 119309428007063) (lf 119309428007063)) (lf 855786745484361882) (lf 123709890977949) (lf 3211569)) (node (lf 3557072931) (lf 141300197728417) (lf 136905372803303) (lf 3539301)) (node (lf 15906250925) (lf 129207314800843) (lf 8855513644349823500462) (lf 1105937))) (node (node (node (lf 401425) (lf 117660227125306) (lf 401425) (lf 401425)) (lf 66524279136281) (lf 119311441764505) (lf 3219847)) (node (lf 6241624093) (lf 106115557187757) (lf 140202833862815) (lf 3350935)) (node (lf 56628540137507) (lf 5167980613) (lf 7449976939) (lf 3252619)) (node (lf 16040452267) (lf 1695823) (lf 132506789224625) (lf 15436144742)))) (node (node (node (node (lf 172037) (lf 98966247473176) (lf 172037) (lf 172037)) (lf 8855301943827497320592) (lf 101553901283135817486237712) (lf 140754200363192)) (node (node (lf 117110136348821) (lf 131954818023496) (lf 117110136348821) (lf 117110136348821)) (lf 136901614297241) (lf 9150593986187843141784) (lf 3260687)) (node (lf 10671579287) (lf 106115691405495) (lf 123710025179297) (lf 3211601)) (node (lf 128104447402149) (lf 118211393167559) (lf 8389501005) (lf 1105925))) (node (node (node (lf 1122313) (lf 117659019165736) (lf 1122313) (lf 1122313)) (lf 828761849185206420) (lf 1531274456545656852) (lf 68726792364093)) (node (node (lf 819742003801809030) (lf 128657893703776) (lf 819742003801809030) (lf 819742003801809030)) (lf 1531963) (lf 68725987057755) (lf 3277089)) (node (lf 123708011454617) (lf 35738356260913) (lf 196819964190790) (lf 3318163)) (node (lf 1417261) (lf 128107132035269) (lf 110621361578709332567638062) (lf 14630821978))) (node (node (node (lf 1679533) (lf 102266795671606) (lf 1679533) (lf 1679533)) (lf 855785096552431766) (lf 1540282755446259734) (lf 141304358904033)) (node (node (lf 7969822186296669536392) (lf 17046683772) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 68723570860085) (lf 1008927827197264028) (lf 3473717)) (node (lf 3557138469) (lf 9445602264933595480224) (lf 136904835915945) (lf 3457383)) (node (lf 8707709976289488486564) (lf 5436448837) (lf 1657386792662171728) (lf 12080701492))) (node (node (node (lf 1450129) (lf 12483264570) (lf 1450129) (lf 1450129)) (lf 31339638497305) (lf 136903762043081) (lf 3482023)) (node (lf 10805813397) (lf 106115557138605) (lf 140202699612367) (lf 3473729)) (node (lf 100617059377319) (lf 117111747322053) (lf 130307900137643) (lf 3449251)) (node (lf 1450033) (lf 6375989319) (lf 1859795) (lf 16107233392)))) (node (node (node (node (lf 1220741) (lf 117657945423896) (lf 1220741) (lf 1220741)) (lf 102266796671155) (lf 132506252353737) (lf 1040509)) (node (node (lf 1237015) (lf 123159530176596) (lf 1237015) (lf 1237015)) (lf 101716973658265) (lf 122610379350219) (lf 3195157)) (node (lf 14966579351) (lf 140200686117047) (lf 8302034753247350751392) (lf 3424597)) (node (lf 128105521160357) (lf 963883583378350214) (lf 131957302051020) (lf 1187973))) (node (node (node (lf 79791760605864921497911300) (lf 131952670539816) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 34638307581975) (lf 121510330671253) (lf 141304358887647)) (node (node (lf 18143619768341) (lf 128658296356966) (lf 18143619768341) (lf 18143619768341)) (lf 103916399648923) (lf 53332555767837) (lf 3227943)) (node (lf 8265006124671490523280) (lf 11806208975238779568160) (lf 128108608643239) (lf 3473761)) (node (lf 4094009381) (lf 7969930299079227113608) (lf 140203907735759) (lf 15704563818))) (node (node (node (lf 1433735) (lf 126456051843126) (lf 1433735) (lf 1433735)) (lf 31339772813353) (lf 999917878962176198) (lf 141303956250817)) (node (lf 120409073885339) (lf 68723839311917) (lf 53332690001999) (lf 3408183)) (node (lf 98967590576260) (lf 1450199766641705027) (lf 132506789159081) (lf 3211631)) (node (lf 4228243495) (lf 7315628109) (lf 141303419363561) (lf 12886007872))) (node (node (node (lf 1220629) (lf 123158187999296) (lf 1220629) (lf 1220629)) (lf 66524816023593) (lf 136904298930389) (lf 3178761)) (node (lf 14832345237) (lf 864795044384964764) (lf 8265145767599913156766) (lf 3490115)) (node (lf 819750800968704134) (lf 116561924366468) (lf 1071986469458690250) (lf 3187075)) (node (lf 62125695672361) (lf 14027448519) (lf 2039929) (lf 17046683655)))) (node (node (node (node (lf 73735) (lf 10201563160) (lf 73735) (lf 73735)) (lf 1387141674337476644) (lf 14698586323) (lf 1040491)) (node (node (lf 47832447000599) (lf 139652204838996) (lf 47832447000599) (lf 47832447000599)) (lf 136902151184553) (lf 122610245001371) (lf 3375385)) (node (lf 53330676293663) (lf 105015911309471) (lf 15772475619) (lf 3359063)) (node (lf 8560118005452542083208) (lf 40136939708425) (lf 62129856929895) (lf 12214902838))) (node (node (node (lf 7379454313395251101828) (lf 102266661453876) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 11437260579666835849238) (lf 972894631594852500) (lf 140754603065566)) (node (node (lf 10330428896601853558792) (lf 131957099724906) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 102816351084699) (lf 68725718556701) (lf 3457321)) (node (lf 29139809902627) (lf 106115691421857) (lf 1071984270166999206) (lf 3391845)) (node (lf 12684992683) (lf 8560262142083443753096) (lf 140203773485263) (lf 1015813))) (node (node (node (lf 1695919) (lf 12214829110) (lf 1695919) (lf 1695919)) (lf 35737953558553) (lf 999917328870719638) (lf 1157561459784024256)) (node (lf 2214830101) (lf 95507501207548606221221916) (lf 123710025195735) (lf 3522871)) (node (lf 30239724216359) (lf 46734412128323) (lf 1080992019110232232) (lf 3408241)) (node (lf 11879702695) (lf 14832771277) (lf 132507057856721) (lf 14362402902))) (node (node (node (lf 29139004497941) (lf 136352327729216) (lf 29139004497941) (lf 29139004497941)) (lf 101717107974313) (lf 136903762026649) (lf 3178765)) (node (lf 4228128799) (lf 35738356211743) (lf 53332690051105) (lf 3375433)) (node (lf 26940786663461) (lf 56629748359235) (lf 1071985919098699946) (lf 3441021)) (node (lf 91882494582086001678942224) (lf 16040714439) (lf 25233924152) (lf 14362001425))))) (node (node (node (node (node (lf 1097860) (lf 1015825) (lf 1097860) (lf 1097860)) (lf 132504104607913) (lf 62128917192781) (lf 141303956054201)) (node (node (lf 83418980732527781374738436) (lf 123158724870216) (lf 83418980732527781374738436) (lf 83418980732527781374738436)) (lf 136902151184567) (lf 9150593986187843240136) (lf 3162383)) (node (lf 10805829783) (lf 69823216672815) (lf 1585320401457250336) (lf 3162443)) (node (lf 10920724715757726105608) (lf 56630687948871) (lf 7315742765) (lf 3383707))) (node (node (node (lf 1237127) (lf 105564391079976) (lf 1237127) (lf 1237127)) (lf 6936804533563976614036) (lf 186923151433796) (lf 745531)) (node (node (lf 118208171548823) (lf 14362312790) (lf 118208171548823) (lf 118208171548823)) (lf 9150449853405433594008) (lf 999919527894007962) (lf 3195163)) (node (lf 87046200935750735069642768) (lf 140200551833759) (lf 23891312676) (lf 3539287)) (node (lf 129205167055019) (lf 128106595147973) (lf 61030076833871) (lf 14228168788))) (node (node (node (lf 1679493) (lf 131953475846196) (lf 1679493) (lf 1679493)) (lf 855785096552530086) (lf 188022797295686) (lf 141304358969585)) (node (node (lf 6789122479188201341064) (lf 139654083887216) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 1548349) (lf 121510733455565) (lf 3375413)) (node (lf 29140078370853) (lf 141300197630113) (lf 132506789404873) (lf 3359079)) (node (lf 12684992677) (lf 128656686547147) (lf 9372026984762097385646) (lf 1187975))) (node (node (node (lf 663569) (lf 126456320278586) (lf 663569) (lf 663569)) (lf 35737953542185) (lf 123709622509769) (lf 3227907)) (node (lf 10805813403) (lf 106115557187741) (lf 122610245099727) (lf 3375425)) (node (lf 56628540203047) (lf 5704851525) (lf 61030211084363) (lf 3375481)) (node (lf 12819226791) (lf 5436465223) (lf 9445818464107210014896) (lf 15704342535)))) (node (node (node (node (lf 303109) (lf 100065759117336) (lf 303109) (lf 303109)) (lf 12282405043) (lf 101553901350691461298487312) (lf 140754200232120)) (node (node (lf 810733705035423876) (lf 13422788680) (lf 810733705035423876) (lf 810733705035423876)) (lf 106115288703145) (lf 9150593986187708924056) (lf 3293455)) (node (lf 12819095707) (lf 106115691405487) (lf 141302345474209) (lf 3342673)) (node (lf 128104984289447) (lf 127007486189767) (lf 8389500973) (lf 1089543))) (node (node (node (lf 40134926082057) (lf 123156577386536) (lf 40134926082057) (lf 40134926082057)) (lf 846776247694688404) (lf 121510599237829) (lf 1711436585126035516)) (node (node (lf 963857191877664902) (lf 131956428636256) (lf 963857191877664902) (lf 963857191877664902)) (lf 105016045559987) (lf 68725718605909) (lf 3359011)) (node (lf 7084274890716363292816) (lf 35738356260897) (lf 196819964190758) (lf 3375457)) (node (lf 3288703013) (lf 128107668906181) (lf 132507192090855) (lf 15033475168))) (node (node (node (lf 918828892453732484) (lf 105565330604086) (lf 918828892453732484) (lf 918828892453732484)) (lf 855784546461073558) (lf 122610110881991) (lf 141304358904001)) (node (lf 7969822190145161576584) (lf 35738221977645) (lf 1008927826794610844) (lf 3506485)) (node (lf 99517413531813) (lf 9445602264933327044768) (lf 128108608430249) (lf 3506535)) (node (lf 3288719399) (lf 6241787981) (lf 1657386792662171696) (lf 12214919222))) (node (node (node (lf 1712273) (lf 109964048269376) (lf 1712273) (lf 1712273)) (lf 66524279119913) (lf 119311441666201) (lf 3514795)) (node (lf 12684894365) (lf 106115557138589) (lf 140202699612319) (lf 3506497)) (node (lf 127005338443943) (lf 954875284611965060) (lf 131407411962059) (lf 3473785)) (node (lf 35737416622121) (lf 7449731143) (lf 1859763) (lf 16644104312)))) (node (node (node (node (lf 1351813) (lf 126454038577176) (lf 1351813) (lf 1351813)) (lf 1482805) (lf 8265082710607389065360) (lf 1024107)) (node (node (lf 30238247673875) (lf 126458065109076) (lf 30238247673875) (lf 30238247673875)) (lf 136901614280873) (lf 122610379350171) (lf 3227925)) (node (lf 14966841503) (lf 140200686117039) (lf 9445746397716005191840) (lf 3473749)) (node (lf 128104447385737) (lf 1035941177416278150) (lf 131957302050988) (lf 10201636888))) (node (node (node (lf 110512261243017) (lf 11275305000) (lf 110512261243017) (lf 110512261243017)) (lf 1396149973103861798) (lf 990910679573217476) (lf 141304358887615)) (node (node (lf 13745439023113) (lf 131956831289446) (lf 13745439023113) (lf 13745439023113)) (lf 105015911276715) (lf 68725987057741) (lf 3309863)) (node (lf 2617548835) (lf 11806208975238779502624) (lf 131407277777063) (lf 3490145)) (node (lf 7315234853) (lf 8560226109437932765320) (lf 140203907735727) (lf 16107044869))) (node (node (node (lf 1695879) (lf 128655075131446) (lf 1695879) (lf 1695879)) (lf 31339772813337) (lf 999917878962176150) (lf 141303956119745)) (node (lf 120409073901723) (lf 68723839311901) (lf 69825498701911) (lf 3424567)) (node (lf 1368103) (lf 1613893) (lf 136904835670185) (lf 3285391)) (node (lf 7449468967) (lf 14027432139) (lf 132507192074449) (lf 13422878792))) (node (node (node (lf 29138736029715) (lf 126456722931776) (lf 29138736029715) (lf 29138736029715)) (lf 66524816023577) (lf 123709622493337) (lf 3211529)) (node (lf 14832607389) (lf 1564735) (lf 9371954918370892693662) (lf 3227973)) (node (lf 1035923583082487942) (lf 954875284611965060) (lf 1071986469458690218) (lf 3219847)) (node (lf 62126769446957) (lf 14966989007) (lf 3080313) (lf 17046757502)))) (node (node (node (node (lf 188423) (lf 139648178307096) (lf 188423) (lf 188423)) (lf 1387141674337476628) (lf 14698602707) (lf 1040475)) (node (node (lf 47832446984211) (lf 123159664394326) (lf 47832446984211) (lf 47832446984211)) (lf 136902151184537) (lf 999920078253867210) (lf 3408153)) (node (lf 35736342732825) (lf 140200551866551) (lf 15705358563) (lf 3408215)) (node (lf 8560118009301034123400) (lf 1477224663142154308) (lf 69826572574823) (lf 12483338298))) (node (node (node (lf 368669) (lf 105565196386356) (lf 368669) (lf 368669)) (lf 105015777091763) (lf 990909030104334484) (lf 140754603065534)) (node (node (lf 10330428900450345598984) (lf 136355146301546) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 855787295844221098) (lf 105181121531399715726917660) (lf 3522857)) (node (lf 2751766563) (lf 106115691389089) (lf 1044962122311188646) (lf 3424613)) (node (lf 15906218155) (lf 12175328519692063703115) (lf 140203773485231) (lf 1089660))) (node (node (node (lf 927837191354318982) (lf 139650191573046) (lf 927837191354318982) (lf 927837191354318982)) (lf 66524816023607) (lf 123709622509781) (lf 3162371)) (node (lf 6241394717) (lf 95509714830349899919622172) (lf 140202833862875) (lf 3178813)) (node (lf 56628003282983) (lf 5167947843) (lf 1117020816129196200) (lf 3441009)) (node (lf 12819243183) (lf 14832738501) (lf 132507057856689) (lf 14630838362))) (node (node (node (lf 46731190542357) (lf 12885917760) (lf 46731190542357) (lf 46731190542357)) (lf 101717107974297) (lf 136904298930377) (lf 3195149)) (node (lf 4228112407) (lf 69823350956087) (lf 53332555735073) (lf 3408201)) (node (lf 22542605918217) (lf 47834058006599) (lf 1941613) (lf 3473789)) (node (lf 106114751783081) (lf 16040845519) (lf 25233924152) (lf 15033171985))))) (node (node (node (node (node (lf 1089541) (lf 17046683665) (lf 1089541) (lf 1089541)) (lf 7084346957107568115856) (lf 62128917192777) (lf 136904835801273)) (node (node (lf 99516339658901) (lf 126457259802696) (lf 99516339658901) (lf 99516339658901)) (lf 101717107875993) (lf 9150593986187843240088) (lf 3211535)) (node (lf 12819112095) (lf 96114251527134608856825886) (lf 1585320401323032608) (lf 3195211)) (node (lf 10920724719606218145800) (lf 98530627489893313900199942) (lf 8389533805) (lf 3441023))) (node (node (node (lf 1368199) (lf 109962437656616) (lf 1368199) (lf 1368199)) (lf 846777897163571364) (lf 186923151433748) (lf 8389501021)) (node (node (lf 118209782161559) (lf 139652339056726) (lf 118209782161559) (lf 118209782161559)) (lf 9150449853405433495704) (lf 1810525) (lf 3211553)) (node (lf 106113677910169) (lf 7084410014100092207262) (lf 195720318058532) (lf 3195229)) (node (lf 102266259734699) (lf 128107668906183) (lf 61030076833839) (lf 14362001413))) (node (node (node (lf 1417373) (lf 12080611380) (lf 1417373) (lf 1417373)) (lf 855785096552530070) (lf 188022797295638) (lf 141304358969569)) (node (node (lf 7969714099905612644488) (lf 16644014200) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 35738222026805) (lf 121510733455517) (lf 3391797)) (node (lf 3020234789) (lf 9445602264933595545776) (lf 132506789404841) (lf 3408231)) (node (lf 15906218149) (lf 1679437) (lf 1974385) (lf 10201653272))) (node (node (node (lf 1187977) (lf 128655343566906) (lf 1187977) (lf 1187977)) (lf 35737953542169) (lf 136904298930391) (lf 3416479)) (node (lf 10537361557) (lf 103916399665325) (lf 140202699612375) (lf 3408193)) (node (lf 88858040197222780681601030) (lf 5704884293) (lf 7449960491) (lf 3408249)) (node (lf 16040452263) (lf 6376005711) (lf 8892402629997261095088) (lf 15704580202)))) (node (node (node (node (lf 565253) (lf 102264782405656) (lf 565253) (lf 565253)) (lf 12550840499) (lf 132505178595529) (lf 136904768684216)) (node (node (lf 954848893111279748) (lf 139651399532616) (lf 954848893111279748) (lf 954848893111279748)) (lf 106115288703129) (lf 1794139) (lf 3522835)) (node (lf 14966579355) (lf 140200686117051) (lf 141302345441489) (lf 3375445)) (node (lf 128105521160359) (lf 127008023060679) (lf 132507057873101) (lf 1106053))) (node (node (node (lf 79790579942186610048679940) (lf 126455112319016) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 846777897163456660) (lf 121510599237781) (lf 2089087)) (node (node (lf 963870386419851398) (lf 15033401440) (lf 963870386419851398) (lf 963870386419851398)) (lf 105016045559979) (lf 53332555767885) (lf 3522851)) (node (lf 8264866511433774596240) (lf 35738356162593) (lf 196819494158374) (lf 3408225)) (node (lf 4094042157) (lf 128106595131529) (lf 140203907735787) (lf 15436128358))) (node (node (node (lf 9961593105864873607174) (lf 109963377180726) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1515577) (lf 122610110881943) (lf 141304358772929)) (node (lf 7969822190145161560200) (lf 35738221977629) (lf 1826911) (lf 3522869)) (node (lf 94569275629700) (lf 9445602263833815416992) (lf 136905372803273) (lf 3539303)) (node (lf 4228259887) (lf 7315529805) (lf 1657386792661942320) (lf 12483354682))) (node (node (node (lf 1543675923) (lf 116561118134336) (lf 1543675923) (lf 1543675923)) (lf 66524279119897) (lf 136903762043033) (lf 3547567)) (node (lf 14832378013) (lf 864795044787617948) (lf 140202699579599) (lf 3522881)) (node (lf 127005875314855) (lf 112163609419908) (lf 131407411962027) (lf 3506553)) (node (lf 62126769446959) (lf 7449862223) (lf 1728691) (lf 1015815)))) (node (node (node (node (lf 1613957) (lf 128653061865496) (lf 1613957) (lf 1613957)) (lf 31339638464533) (lf 8855446076609906966672) (lf 1024091)) (node (node (lf 47830433718291) (lf 128657088397396) (lf 47830433718291) (lf 47830433718291)) (lf 136901614280857) (lf 121510733373595) (lf 3277077)) (node (lf 1318945) (lf 140200686117023) (lf 9445746397716005126304) (lf 3490133)) (node (lf 6789194545579406164104) (lf 1035945575865442438) (lf 131957301805228) (lf 11275378728))) (node (node (node (lf 6198790635083801870468) (lf 139649252048936) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 1396149973103861782) (lf 8117540287063797563540) (lf 141304358756543)) (node (node (lf 18143619768329) (lf 15436054630) (lf 18143619768329) (lf 18143619768329)) (lf 105015911276699) (lf 68725987057693) (lf 3408169)) (node (lf 1306066984232058915) (lf 11806208975238511067168) (lf 131407143297191) (lf 3514795)) (node (lf 7315365933) (lf 8560262138234951729288) (lf 140203773485287) (lf 16107217008))) (node (node (node (lf 1433759) (lf 131953610063926) (lf 1433759) (lf 1433759)) (lf 66524279136309) (lf 972895731106496662) (lf 141303419248833)) (node (lf 102265185861787) (lf 68723570810925) (lf 53332690001951) (lf 3473719)) (node (lf 30239321546787) (lf 46734143692867) (lf 1117024664621465800) (lf 3309935)) (node (lf 7449600047) (lf 13758980293) (lf 132507192074417) (lf 14228185172))) (node (node (node (lf 46730922074131) (lf 128655746220096) (lf 46730922074131) (lf 46730922074131)) (lf 66524279021593) (lf 136903762026697) (lf 3227913)) (node (lf 1302559) (lf 35738356244535) (lf 1843297) (lf 3342661)) (node (lf 1035927981531652230) (lf 1630279) (lf 1071986469458493610) (lf 3391869)) (node (lf 62126769446953) (lf 13893198023) (lf 25233924152) (lf 12885426193)))) (node (node (node (node (lf 319495) (lf 98967321215016) (lf 319495) (lf 319495)) (lf 1387139475112755220) (lf 119861130461395) (lf 1040443)) (node (node (lf 47832447049751) (lf 126458199326806) (lf 47832447049751) (lf 47832447049751)) (lf 136901614182553) (lf 999920078253867162) (lf 3424537)) (node (lf 53330676293661) (lf 140200551866543) (lf 7315431461) (lf 3424599)) (node (lf 8560118009301034107016) (lf 1477220814650114056) (lf 62129856897103) (lf 12885991488))) (node (node (node (lf 9887797121271134814212) (lf 116560312827956) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 105015777091735) (lf 990910679573102740) (lf 140754602934462)) (node (node (lf 10330428900450345582600) (lf 15704490090) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 855787295844221082) (lf 123709890978005) (lf 3195179)) (node (lf 29140078338083) (lf 141300197744825) (lf 1071984270166769830) (lf 3457381)) (node (lf 11879686309) (lf 120410416455883) (lf 140203773452495) (lf 17046683653))) (node (node (node (lf 139273) (lf 105565599039546) (lf 139273) (lf 139273)) (lf 31339772715033) (lf 119311441764553) (lf 3187075)) (node (lf 4093878293) (lf 95509714816837451367415836) (lf 140202833862871) (lf 3277117)) (node (lf 56628540153895) (lf 5704818755) (lf 1117024664621220008) (lf 3457393)) (node (lf 16040468655) (lf 15906480325) (lf 141303419314385) (lf 15033491552))) (node (node (node (lf 46732801155093) (lf 139650862661696) (lf 46732801155093) (lf 46732801155093)) (lf 136901614297269) (lf 123709622395033) (lf 3244301)) (node (lf 6375596055) (lf 69823350956079) (lf 1585320401457348688) (lf 3424585)) (node (lf 26940786663433) (lf 56630687899719) (lf 7584194667) (lf 3506557)) (node (lf 106114751766697) (lf 1712209) (lf 25233924152) (lf 15435874321))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x233612b825d1079 0x17f2467c2691099 0x22421d45fd84ba 0x234e334877a91a3) (w 0x1a1a46ac687009d 0xc02786610eea 0x23660b1816511af 0x236e10782e1057d)) (q (w 0x17d246ec7450a55 0x237e38d86710eca 0x1d94470c7850da1 0x23962fd823511c7) (w 0xfc32e87730cf5 0xa474c00311cf 0x166c296465d8cba 0x198e331867c91d7))) (q (q (w 0x1a1e343867d807e 0x23b64588613115d 0x1f7e3d687df0009 0x239e001814b11cd) (w 0x1c3a46ec67111b9 0x1e421348ef8ce2 0x23ce28d85f091e3 0x109c477c8ef0e35)) (q (w 0x23d604d807f088e 0x109247bc15f0469 0x26c11b48f986ca 0x23f6335873e91f7) (w 0x23fe19084f10c85 0x1d2a480c073084d 0x241636b89038ec2 0x241e04f809d11b1)))) (q (q (q (w 0x1cec484c7790ecd 0x17bc159849e9217 0x22ac30a88ae921b 0x2446322863a921f) (w 0x7a61fd81e900b9 0x244e20c846108a9 0x245632384810c19 0x1d1248bc3650a49)) (q (w 0x14bc36289198f0a 0x94c0af821f1237 0x14f42f58456923b 0x247e1c7854908d6) (w 0x17ec484c9090d8d 0x1be63b186f89243 0x194c30549238d12 0xfbc29549258522))) (q (q (w 0x17fa1f7c385088a 0x19b438149278eda 0x24a639d85248e07 0x17fa495c2850c19) (w 0x1d8c359492d8eca 0x24a633389288d67 0x342fd892f8ece 0x139c22d4931801e)) (q (w 0x24d63b5875c9267 0x242c2fd49378ed2 0x1e0e3c287829273 0x183a49dc8fd0d95) (w 0x1de4388493d852a 0x1b324a0c6fd127f 0x251638b89438e6e 0x1d8438a4947843e))))) (q (q (q (q (w 0x252e21489498e7e 0x87a336c66d0e2d 0x1d9c4a6c7790d8e 0x1d9c2fc494f8bf6) (w 0x1b3a4a8c7110cce 0x12fc24f46cf8cde 0x2556490821a92a7 0xd3a4a9c41b12a5)) (q (w 0x2c2144957840a 0x19543044959801e 0x1de43bb495b88ce 0x25762d8863c8eef) (w 0x182a4afc4b10855 0x258e2a589618536 0x91a35dc66b0d75 0x14ba4b2c20d04fe))) (q (q (w 0x84412349679206 0x25ae2c3852292d3 0x24f2352c7750d49 0x1da42fb493d8aaa) (w 0x1ba24b6c6e90cd2 0x1da24b7c7690ed6 0x1e1437249718cd2 0x1cdc35046e58da2)) (q (w 0x1cea4b9c76f0d43 0x25de37e89758ef2 0x1b1a4bcc4db08a9 0x1b7416e46c78ef2) (w 0x1b9e36386e68dbb 0x1cc24bdc5430c11 0x79402e497d8cd2 0x88c363869c92ff)))) (q (q (q (w 0x340058009017e 0x260e2df863a9303 0x2616108831d057d 0x14b24b4c30b12d1) (w 0xdfc29749878b3a 0x262e2ce852a9313 0x1492469c8d30d91 0x245a4c6c00f001a)) (q (w 0x1dac35c498f9296 0x1af633786bc8d73 0x24b433887450a5d 0x1e2c0038004925b) (w 0x1c443bc872e8f17 0x25e620e89788ef3 0x26324c8c5ed0ae9 0x89a4c6c66b0e7e))) (q (q (w 0x257a4c9c20f05c2 0x255a4afc00f0016 0x2c4a74957851a 0xdfc295494f801a) (w 0x1a2c3aa86e0932b 0x1b8648c87388d17 0x1c524cbc7850e35 0x1c7a4c6c959131a)) (q (w 0x16bc488471f8ed6 0x266e0aa82489333 0x14924cec51b0a71 0x1cfe38a866b0e7e) (w 0x18324cfc2970c15 0x24fc3b349a1852e 0x25662fc89591347 0x17d2380c7610e01)))))) (q (q (q (q (q (w 0x10a438886670ece 0x253e12b894e934b 0x17e2485c90b0be9 0x151429d49a784d2) (w 0x26ae189863e9353 0x26b6135802d017d 0xdb24d7c3dd06e5 0x106c24f436d87ba)) (q (w 0x26ce1eb83729363 0x148a382c7730e09 0x252421249b59276 0x11124dbc3650a42) (w 0x197c32e49b986fe 0x197e4a585208cbb 0x14824ddc90b0a41 0x1fc21349bd86ca))) (q (q (w 0x270613785f8937f 0x145a4e1c149122d 0x19ec01f49c5899e 0x9a4163821a8cf7) (w 0x27261638332938f 0x10a24e5c1210a09 0xbec19b49cd80fe 0x27c11b49cf8236)) (q (w 0x23743ac49d185f6 0xdfc20388dd8b96 0x6cc0d6833893a7 0x275e04d844893ab) (w 0x47c343c687009d 0x19863ba866093b3 0x2ea4edc0030d62 0x1a7a4eec4490736)))) (q (q (q (w 0x1e1434d4935926a 0xd9c290469b8da2 0x238c11b46d18b06 0x57c29748e38bf6) (w 0x26c17b823693bf 0x278e1b1852093c3 0xd3a4f2c17b0661 0x101c2e849e784f2)) (q (w 0x19a439e852293d3 0x27b61e284a293d7 0x17c2337c66f0ddd 0x9d42fd46ef8a3a) (w 0x27c61e284a493df 0x1d9c333873b0a45 0x242c291473b8bf2 0x27ce14a860a9217))) (q (q (w 0x1b124fac5990c75 0x7dc2e649f7932e 0x111c4fb821c93f3 0x111a4fbc09b00fe) (w 0x26c33889fb8e36 0x19c404989fa93fb 0x27fe04d844693f7 0x1d92500c951084d)) (q (w 0x52410f4a03932e 0x19c43968500940b 0x26c09084470e36 0x1c6e0a485248ce3) (w 0x17e4280897d0ed1 0x123b4c2750242 0x10923e2c7c50f26 0xdfc1b2844511de))))) (q (q (q (q (w 0x1c8c39b86d891df 0x281e0b1852c92fb 0x2802504c51b0ae5 0xa0c0664a0b80fe) (w 0x24ec48b4a0d814e 0x1d22507c1490436 0x284e3c38a118ed6 0x13fa36ac76b0da9)) (q (w 0x57c2964a15880e 0x286603f821e942f 0x1482491c923009d 0x1c4447c4a1b8afa) (w 0x1b5c11a46678cce 0x148a335c74b0cd6 0xd5421d47118292 0x287e153822a943b))) (q (q (w 0x86a50ec0731439 0x1ddc3974a218292 0x1d663c287589447 0x1cb2512c2f50cd5) (w 0xc7431e472d932e 0x28a620d85f0944f 0x2882515c5870c59 0x1482334c6690d92)) (q (w 0x15fc2914a2d8b0e 0x28c62d78642945f 0x14aa39ac7370e69 0x111439087610e96) (w 0x312519c37f0e97 0xdfc2244a358126 0x1a26344804e946f 0x28e611b89070469)))) (q (q (q (w 0x28ee2fa86670ecd 0x109251ec97d046d 0x28fe1b2895192a2 0x1c5e38b89430439) (w 0x250e2fa89a30849 0x268e1bf84070739 0x1c823afc7610ebd 0xd941ce47619206)) (q (w 0x290e2c389bc9483 0x8da36dc6f10db5 0x1dac37f4a458daa 0xccc37282368dff) (w 0x2926324860c948f 0x1cf234fc76b0d3d 0x8442f8473d8ed6 0x25264a485209497))) (q (q (w 0x1742389c76b0e25 0x5542974a4d83ee 0xe744a08424949f 0x101c1bf894186ca) (w 0x294e15b80d694a3 0x109252ac31d0499 0xbd4321473f8e7e 0x514166821a94af)) (q (w 0x1d463b9875094b3 0x190c31d830f0cb5 0x4c00b843c94b7 0x14ac370852094bb) (w 0x86a52fc37f0dc3 0x5242908a619276 0x1a163b9868494c7 0x1723b9c3c50941))))))) (q (q (q (q (q (q (w 0x29843884a658fda 0xd9439f4a618292 0x5c21d4a678292 0xc7c31e4a698026) (w 0x9c4bf4a6b8b6a 0x57c335852a92ff 0x27ce2a889f28cd7 0x29b612c82f70469)) (q (w 0x1112537c6450c11 0x29c6269850507ca 0xe4c1f983fb0bcd 0x17d4501844a94e7) (w 0x5bc1224a7586fe 0x2264309889a94ef 0x29ee0bd852294f3 0x29f602786850d81))) (q (q (w 0x1f5e3eb87a50009 0x164e2c9804b0b29 0x111a2cac4d5088d 0x1d643a24a7f899e) (w 0xeca3acc5cb0e8b 0x3940974a8187fe 0xddc5404a838206 0x2a1e2738642950b)) (q (w 0x2a262aa846b0c21 0x1684027868b060d 0x166432143078b3e 0x2a360dc82bc9517) (w 0x312547c4830c1d 0x15545474a91806a 0x155424186109527 0x73c0e68234952b)))) (q (q (q (w 0x19fc3b186f4839f 0xaf237ac03f06d2 0x198c36149919322 0x19840014663807e) (w 0x1a2e345804e8cc3 0xdfc3b587490a55 0x1ec16c821c8e93 0x75c0ea823480f7)) (q (w 0x2a662d7863c952f 0x18fa54dc4df0c7d 0x1a140274a9d899e 0x163c2c8804c8d0b) (w 0x1b263b586c8953f 0x95447d476b8436 0x2a8e20e84529543 0x145c288812b0911))) (q (q (w 0x2a9e1e1849c954b 0xcca554c09b11c5 0x29da555c12104ce 0x119c3064aad8422) (w 0x26ce00b89b2955f 0x2a0a558c3d70789 0x540a84a8380d2 0x53e00a814e82a3)) (q (w 0xdba1bac01706e9 0x5c1b9436f802e 0x5d6013817486e7 0x4c20bbc02702ed) (w 0x1ac105413180d2 0x2be01280ae8417 0x2b20b9c02702e5 0x9405540ad804a))))) (q (q (q (q (w 0x7a601481e88157 0xe2097c069025d 0x1a409940398046 0xde01180368267) (w 0x81a034c0690259 0x1ac104412d80d6 0x246009809080d7 0x232047c013011d)) (q (w 0x1b420b408d8026 0x1b60368414840f 0xdc201dc0230075 0xa41ca4209802e) (w 0xe4e014839286e3 0x26ba1cac029072d 0x5c1b64397802e 0x1056148899286db))) (q (q (w 0x20a0a9c1b902a5 0x2401940838016 0x102e032840a8067 0xba206c0650819) (w 0x24018402f8012 0xc603284088013 0xe22007c00f06d1 0x841c343698042)) (q (w 0x59e00f8166870f 0x7e20b4c01f02d1 0x2c04241f980c6 0x4960308124810b) (w 0x7ea091c0610245 0x7405041fb80c6 0xe2614f8a948143 0x29ca204c59b1329)))) (q (q (q (w 0x7c46c44178052 0x241e00e890691b3 0x2aa2183c59d060d 0x1994001499384c6) (w 0x1996340803e8007 0xfa33fc67f007d 0x1a34027403f8d06 0x1c63478070809f)) (q (w 0x4da340c6ad026d 0x1bcc1a941378d5e 0x1a0e39b872286a7 0x1a8a1a9c73706a5) (w 0x1bc4038468d8de2 0x4de378813680e3 0x1a4a340c7850d01 0x1dd435f468f8eea))) (q (q (w 0x1a8e3ba87068d27 0x19da356c7750e4d 0x1d8c34a46778ec6 0xe3b180028d2b) (w 0x199233cc7550cf1 0x1cac02746658eaa 0xfe371803e809f 0x12012c0250009)) (q (w 0x64002405580aa 0x8e01180048033 0x12013c0270009 0x14400240298052) (w 0x14e029800480a3 0x12357c7c30009 0x1f3c00246bf8fba 0x1bc63e480048dc7)))))) (q (q (q (q (q (w 0x12379c7e30009 0x1f2c00247078f8e 0x1c9e3ea80048e47 0x12395c7e70009) (w 0x1fb400247378fea 0x1d8e3f880048eab 0x123bac7cd0009 0x1f6c00247858fa6)) (q (w 0x163f580048f87 0xca02ec78f00b9 0x6c01740338036 0x2600d8008805f) (w 0xba00dc05f0065 0x17c004402f80be 0xce00880388013 0xea01bc011006d))) (q (q (w 0x540a940398022 0x663c680188077 0x1aba011c0110045 0x1e4c02e41538f22) (w 0x1abe3d586be80bb 0x1bc235fc79d0dc5 0x1ebc37946e38f2e 0x1bce3ca87068de3)) (q (w 0x1c9a383c7990e45 0x1ecc39547238f42 0x1cae3e087368e4f 0x1d8a39bc7b90ea9) (w 0x1e6c3ba47558f7a 0x1dd63cf87848ec7 0x123c2c7a90f85 0x191c55740058f6e)))) (q (q (q (w 0x1eae0a385228f1f 0x8d43dec6e50661 0x1f0e17b825902be 0x1f1e09082710671) (w 0x6f62b981bd0af5 0x53a3e4c2651441 0x1f2e1158229038a 0x1f3601480270a81)) (q (w 0x1f3e00a8013045d 0x12ae35784ab0fbd 0x1f4e21d80f30869 0x1f5613882591019) (w 0x1f54410825b1011 0xe603380388fab 0x2ba033c14f045d 0x25f411c47db8226))) (q (q (w 0x2b23f1c4470fbb 0x14427a47e78226 0x4c11547eb80aa 0x160445d47ed802a) (w 0x160429047f18b0e 0x14842c088c08feb 0x26be1fc839492fb 0x29ce014802508ad)) (q (w 0x219e30c861510cd 0x6f62bd81bd034d 0x4ba2bdca9f0ae5 0xb40c44a958212) (w 0x43c06c4aa984ee 0x98c1308808955f 0x208413b880c9013 0x26c22542779012))))) (q (q (q (q (w 0x2ace30a87269013 0xea61d483ad0bcd 0x100e20284030d0d 0x20f23e4c2c70f91) (w 0x207a55ac82504da 0x2ad655a827304d2 0x2ade25783670849 0x1eaa355c6650d55)) (q (w 0xa743064ab98b0a 0x1f0e0fb87c29577 0x2af603280610a09 0x2aea55fc3d30cf5) (w 0xa2c3064abb88f6 0x182a561c47b1583 0x1cb450a4ac58a86 0x101c4444ac7888a))) (q (q (w 0x7dc2e74ac99176 0x2b360fb83309597 0x235a567c3ff09fd 0x87a568c15d02b2) (w 0x25d43638525143a 0x2b4e2308608943b 0x23e256acab50bed 0x251c4df44a98952)) (q (w 0x24ec10f494780fe 0x12cc257867c9277 0x2b66237860c95af 0x149a56dc5ad0a71) (w 0x5244aa4add8292 0x2b8601683a295bf 0xcca571c0810439 0x1b9c10e4ae58236)))) (q (q (q (w 0x2b62373c07f1556 0x1ea43ca8ad9853a 0x149a574c07f15cf 0x27ec0624aeb86ca) (w 0xd6e1ad842493f7 0xc576c0791401 0x235433d8ad706b6 0x1d9c49f86850d12)) (q (w 0x7540c14aef8bf2 0x1c5c21341d183a2 0x2bce16386e695e3 0x56457ac0090309) (w 0x19ec33f865d0cee 0x198257bc08100f2 0x1a1a57cc67b06b6 0x2be446a4afb86ce))) (q (q (w 0x162c4744af98d0a 0x2bfe1368ade95fb 0x19f207dc0fb0a01 0x1a8405d4b018b1a) (w 0x29c0654b038d9a 0x2c1e2008504960b 0x111a110c1490441 0x1cd4280406f80de)) (q (w 0x40426988d49613 0x10041be83a09617 0x2c3e1b083a2961b 0xb24588c1210665) (w 0x2c561ea806c9627 0x1a1a472c15f11c9 0x16343d54b17879e 0x2c6656b88d48f57)))))))) (q (q (q (q (q (q (q (w 0x128a58dc0e70119 0xb41cf4b1d821e 0x48c20286aa963f 0x48e28084ff01f2) (w 0x1aae2598081084d 0xdba58ecb1d0939 0x16242e64b21874a 0xfce1f982069647)) (q (w 0x1bea579c26715e5 0x1cc1104b25932e 0x100e03284028443 0x209a469c8d30439) (w 0x117c21a4b27880e 0x3842804b298832 0xde42224b2b823e 0x10141e885ca965b))) (q (q (w 0x2c96592839c965f 0x2bfa598c37f0739 0x2c6c21e4b338596 0x2cde1eb836e966b) (w 0x2ce61388121066d 0x1c3259dc5430c1d 0x74224470d807e 0x11a4506401d8042)) (q (w 0xa0c1a44a0d8256 0x5245174b3d8256 0x106c25f8438945f 0x2704484821c967f) (w 0x80c2f4490980fe 0x2d0e1aa84349683 0x10fa495c4731255 0x33a5a2c013002e)))) (q (q (q (w 0x17b40de4b478256 0xb44133876a837b 0x2d2603a821c8ed7 0x2d2e0b782890335) (w 0x8e25a6c3790891 0x23520e9c23703a6 0x2aa5a7c3eb0202 0x192456c4b518216)) (q (w 0x13bc2df864295b3 0x2b6e28d8ada96a7 0xaf2473c14311cd 0x47419c4b55863a) (w 0x25d43ad4b5785aa 0x2d0c2904b5993f2 0x5244f54b438bd6 0x172c49b85f696b7))) (q (q (w 0xb2616487c2926f 0x8e411a80fd060d 0xb4448c88e10a5a 0x1c44530815f0e72) (w 0xafc0dd82c2860f 0x1f0e26988088377 0x10a25aec37f13ad 0x235a5afc07f0e2e)) (q (w 0xeea46bc383070a 0xcbc11d4b618a9e 0x1a3436d8187017a 0x275c39087250d76) (w 0x57c04d837f005a 0x11243b0852e93af 0x2d96162822c96c7 0x148a5b3c0890451))))) (q (q (q (q (w 0xb4c3164b698296 0x4240984b6b8b1a 0x2dbe083863e96db 0x4ce09980690a16) (w 0x29a25b8c6230f65 0x1afa5b9c5ef08c2 0x1fc17b8799041e 0x1a3436d80b9046e)) (q (w 0x28c0624b7584b6 0x2dde0098011024e 0x8445bcc61f0f39 0x40c5b6849e96f7) (w 0x127a5bec5ef0262 0x17bc3ed80af0216 0x2e061078b7896ff 0x1725c1c2910f9d))) (q (q (w 0x3141a3812703be 0xff447a8795053a 0x18fc31e84cf0fb6 0x84c30987c1061e) (w 0x4c0088b830e0e 0x2e0e3cd84b10f52 0x17427985bd13d9 0x23d43ca80c5024e)) (q (w 0x18f426787db07fa 0x4c00880450c7e 0x17bc52e87a50f52 0x23d437941278f36) (w 0x18fc09384cf053a 0xacc15686130f82 0x12c43d482150426 0x1e943aa8b830f36)))) (q (q (q (w 0x49e3d685ef14ba 0x83c156c6190f39 0x49c279c7990567 0x184c3e041278eaa) (w 0x49c5c1c64913db 0x161c00241278eaa 0x18b43e08645170b 0x83c38382d10c26)) (q (w 0x31a5c3c6190d7e 0x26fc3ca80c50c0a 0x83c5be8b7f0e0e 0x186430b86bf0d5e) (w 0x1c4c02080130022 0x49c3cf8b870ef6 0x29743d287ad0962 0x13ca5bfc7550bde))) (q (q (w 0x4845ba8719137e 0x23a25bac4b10136 0x50c040836706be 0x2e2621288f10296) (w 0x1dec38989eb084e 0x1e3400382d10c5a 0xbbc3e74b8b8f22 0x10c020820f052e)) (q (w 0x12c42c38b8a971b 0x283c3d04b8b8f4a 0x2e3e2a8854f0dc6 0xd9410d89450849) (w 0x120c37187a10292 0x2e3c3058609053e 0x9441688b8b0f6e 0x2dd43ca8b8d0e0e)))))) (q (q (q (q (q (w 0x1e6c093879f16fe 0x1d543d684b10f52 0x49e2f78a5d0f4a 0x1f024a2c2110559) (w 0x25140934b758c3e 0x43425241278eaa 0x16cc1e2c3c500ba 0x24444cc863f0b6a)) (q (w 0x84a5bfc5ef008a 0xc5419182ef0f9e 0x1742da8a6b0c7a 0x1045bf84eb09da) (w 0x2dfe2ad89ed0086 0x133c31d859911b9 0x101c30987c1158e 0x2dfc2a880050b0e))) (q (q (w 0x23763d086f106fe 0x16dc2df85c10789 0x13543e0863b0c7e 0xf162f78045099e) (w 0x1f0435f82b50c79 0x184c30c85990aea 0x1d7c30a85cb0e4e 0x101c1e28a150e66)) (q (w 0x150c00285970b0e 0x114303860111ba 0xad63d085ed0086 0x16dc1e2c6150f65) (w 0x190c52984a48b2f 0xe4c02c84eb07ee 0x17b402085970a72 0x18f229cc9ed0bde)))) (q (q (q (w 0x1e5c17a819b0c0a 0x26c0aa815f046e 0x1c1c3cd852f04aa 0x83c10889030db6) (w 0x1f0435f87210e4a 0x166430986191372 0x14e4378837f1466 0xad43d08011002a)) (q (w 0x29a423b847b0de6 0x11426585ef099a 0x1eb409384a70082 0x192431f42b58f52) (w 0x18b22cbc30f0a73 0x237616885071446 0x101c2cb879f0242 0x83c00287070b0e))) (q (q (w 0x186439386bf1332 0x133c26a87c10c2a 0x11ec3d086f3056a 0x1142668a6908ee) (w 0x1eb43d485ef0082 0x18f2093c127094e 0x52437142b58b6e 0x26fc3bc8500942b)) (q (w 0xfcc1dd4a238242 0x5c0088045076e 0x32c082813087e7 0x49c3aa4a53819e) (w 0x2dfe312879c824f 0x7dc4f586e90661 0x298437149eb8292 0x2e364a287629717))))) (q (q (q (q (w 0x2e4e3aa8b9184aa 0x2e4c3ca891513d9 0x13cc1278755024e 0xacc3aa44f38eaa) (w 0x2e4e30c87548567 0x2e562f7847314d1 0x1f040948b7b015d 0x4448a80cf0196)) (q (w 0x245609384810026 0x1417e858713d5 0x13cc32386510f82 0x1b8c145879b024e) (w 0xa743cf82d1053e 0xacc3838755122a 0xce433486e893d7 0xa7c37184f303ee))) (q (q (w 0x1d5414e879f05a2 0x19a648a82b30e0e 0x2bc088863f13d9 0x19a408b80c70fb6) (w 0x27ac3048b8f000a 0xa74145879f05a2 0x4c0088481122a 0x2e543d284f30eaa)) (q (w 0x19a61598707024e 0xd9439185551715 0x7f402e491596be 0xa6c27184e1068e) (w 0x1f043cb8597061e 0x1e443c68613060e 0x1954162858709e6 0x1e6c09382d10eea)))) (q (q (q (w 0x1c1c16586bf0422 0x87a4f5c7550566 0x1e840a4802d1606 0x1ebc2a585490dc6) (w 0x8443cd809b13d6 0x13cc48a82cb0d7e 0x19a4379807f0f52 0x1c1c0938b950f4a)) (q (w 0x24563aa85870566 0xd9436588fd15b9 0x11f40a487a1043e 0x19544b186090dc6) (w 0xb444f587750f5e 0x19a4379807f09e6 0x1c1c0938b950f4a 0x24543aa85870566))) (q (q (w 0x2b7632389ec93d7 0xd94391847d0c12 0x13cc48a89eb16be 0x1e9433486f30eaa) (w 0xacc3838127172a 0x145c3008512922b 0xffc26784a7022e 0xe844dc8427135a)) (q (w 0x1c044cb866d0d42 0x1fc36586c50d9a 0x52410f837f005a 0x154437887a10dc6) (w 0x26b603f85430a9e 0x1b3c14d8a15043d 0x10a416887190eea 0x11f43d0836516be))))))) (q (q (q (q (q (q (w 0x19444d686090c16 0x1bcc03f89150f6e 0x1e9415987070cd2 0x49c3aa84f3172a) (w 0x1d7c4f441278f52 0x1421585870e2a 0x1eb40f582050962 0x1e5c4ad829b033e)) (q (w 0x87c16881490eea 0xd940088015043a 0x13ce0938b730f4a 0x1e7c37182d11441) (w 0x11bc307829d053e 0x1e94279807f0f2a 0x283a279c12716e6 0x1e7c371866985a2))) (q (q (w 0x11bc307829d053e 0x2dcc3d2807f0f2a 0x1e8248ac7a1024e 0x49c5b987a51386) (w 0x119c5a8845492b7 0x1abc3d684db093e 0x10ac25384ad0962 0x1e942f7829f0512)) (q (w 0x1eb24d6c12716e6 0x183c233842b0962 0x24544ad8797135a 0x1b2c36688fd0cda) (w 0x1e943d0836509e6 0x25e2279c12716e6 0x1eb426d849f16a2 0x129c25684b10d5e)))) (q (q (q (w 0x874364877b170e 0xa6c144879f05a2 0x2dcc3d285ef053e 0x24745c64915824e) (w 0x245648a86e30292 0xb440af891b0435 0x1b8c3cf879b0292 0x1e5414f829d0516)) (q (w 0xe3c378891500fe 0xedc304860f06ee 0x5c00884f308d6 0x13ce0938b730f4a) (w 0x24562378b910de5 0x49c279824f0c1e 0x245648a812689e7 0x246e1338b830ee9))) (q (q (w 0x247600980111609 0x9443ba8ad913d9 0x246c3ca891d0f36 0x245412781270c1a) (w 0x15445218004922b 0x1b3c10f81490f2e 0x10ac38a871911fa 0x1fc258842b86ca)) (q (w 0x119c3d086f30f5a 0x2dcc3d2846b08de 0x1c6648a84f3024e 0x1bcc336807f1359) (w 0x156c521829f0e82 0x1e941b2839909e6 0x246e002812716e6 0x246c2a58a630dc5))))) (q (q (q (q (w 0x13cc5c780050b0e 0x2dcc3d28365122a 0x24ec293491b824e 0x1b8c21581490c56) (w 0x1dd4573829b00fe 0x1104306891b05a2 0xd9438c891509e6 0x149e0938b730f4a)) (q (w 0x32c0828b830261 0x10ac03f8795019e 0x180c56e87ad0962 0x10400980110a4e) (w 0x13cc0938b730f4a 0x2ba2215c719122a 0x1b3c3ba821f0c92 0x1f04530874305a2))) (q (q (w 0x52430985870a46 0x15542a786e3000a 0x13cc48a842b0e46 0x49c5b987a50882) (w 0x10ae14f860c824f 0x1544279c71b0dc5 0x67c0ed820a8a4f 0x10c00880150336)) (q (w 0x32c05281308e33 0x1040098011019e 0x49e0938754922b 0x1f0448dc6130ea9) (w 0x256e5c9879c9277 0x49e09382b30f31 0x76e29d81db0259 0x2dc2159cb790f81)))) (q (q (q (w 0x1f0431e89ad8b5e 0x83c3ce82f50606 0x28f2181c20d0f36 0x1bcc4ff809b04c6) (w 0x4c0088109018a 0x133c3d481270e6e 0x49c4c9873693d7 0x16d42d9805c9327)) (q (w 0x2db419d863d142b 0x1e5406580c50a16 0x443ed89eb1326 0x1e6c3e780410026) (w 0xcee3d48303041a 0x1e7419d89ad0c75 0x19ac371433b841e 0xddc1b883a70336))) (q (q (w 0x1e7c22a845b04ba 0x5dc02e83170222 0x16c42da85b30de2 0x5431f863b0b32) (w 0x49c39b85ef0022 0xcec181820d0f36 0x1ba44b889ee8cd7 0x1cdc4d6c1210666)) (q (w 0x113c48a49eb824e 0x9744f58795018a 0x18f418a879f16da 0x13c43d6805d0b6a) (w 0xcec33584ef09be 0xb1402080130022 0x1cdc106879b0f9e 0x1ea2181c303024e)))))) (q (q (q (q (q (w 0x2e043e0433b888e 0x8140cf43038606 0x45c0498a468cd7 0x4c00880cf0196) (w 0x27ae08b80c48f9f 0x8dc19989ef8126 0x1d943b888e10cde 0x4c00882fd0bf2)) (q (w 0x1d8a510c1270e6e 0x24243ca8a2116f6 0x2886093873704d2 0x247417a87cf0f35) (w 0x265c53f47cf9536 0x17e412087650c7e 0x4c43e787a9015e 0x33c06581050126))) (q (q (w 0x1cdc02080130022 0x2db23e7c79f024e 0xccc17a863f0a16 0x8dc3cd450b822e) (w 0x133c31f82f50482 0x142c0628093088e 0x1dc447089970cde 0x4c00885f90eca)) (q (w 0x1e7c09387370082 0x285431d42418f9e 0x4c2285c44f014a 0x142c0628b6d16de) (w 0x1f3c120878508d2 0x9a402080130022 0x28843e081270e6e 0x90618187070f3e)))) (q (q (q (w 0x9a412089090de5 0x1c1c3cf81270e6e 0xc9410942418606 0x138c02e450b8642) (w 0x29ac19182128f9f 0x52439d4a2180ba 0x291e1c787ae947b 0x904531c2d10ea9)) (q (w 0x90618187070f3e 0x19ae00880150cd5 0xd242d9810900b9 0xc3c535863d0c7e) (w 0xb143aa82cb0d7e 0x1f0412083030e0e 0xdec57e42cb9236 0x5541b2852f0a42))) (q (q (w 0x151c0cb87a10de2 0x1e5c102866b0aa6 0x50c0a580790102 0x240c10d821d0292) (w 0x1d9c3b689750d8e 0x4400380150bf6 0x49c39b87910f1a 0xc4c17883468693)) (q (w 0x1e5c3b182050422 0x1d541a4826d04ae 0x49c39b80430082 0x1f0412083030e0e) (w 0x84a120c2cb1236 0x1aba165c30f0626 0x1ecc1a4c4ed0c42 0x16d42d985af00ba))))) (q (q (q (q (w 0x1e5253fc63d0c7e 0x269c3b4876513f6 0x13bc3d68b6d0f52 0x16cc31d84cf0a12) (w 0x1cdc38380410022 0x10f42538a69024e 0x4c2f782410fae 0x29fc165879f002e)) (q (w 0x29fc2858a210606 0x1cda120c93b0606 0x142609383038bf2 0x1ea2285c423043d) (w 0x17437984ef1326 0xb2c18a879b051e 0x18f408a82f5047a 0xd2431f42cb8c76))) (q (q (w 0x16bc02e87b3062e 0x1f0416585b50b66 0x235a165c2411236 0x59411b87a9013a) (w 0x4443cd845b140e 0xd2431f82f5047a 0x2384296852b06ee 0x17dc3b687651206)) (q (w 0x1bc402e87b301ee 0x16c42da85b30b5e 0x17bc3c8878d000e 0x90412781270e6e) (w 0x116c3c2423d8b32 0x18c404984cf0886 0x1e0c2f782fd046e 0x1bc21a4c37711c2)))) (q (q (q (w 0x1e0e2cc85ad0a56 0xd243c1861b0f65 0x187c35f82110f36 0x93c3b687651206) (w 0x8f43e085990482 0x1cdc2fb82cb0f3e 0x8f6120824f024e 0x1d54120c6170d5d)) (q (w 0x17453582ac8597 0x18ec08a82cb09d6 0x1f043aa823d0c7a 0x25143aa423d9236) (w 0x12c452e87d68693 0x25162f78783894e 0x15f402e81a50ae9 0x190c31684ed09d6))) (q (q (w 0x1c9c38385af05a2 0x185c30a820f0d5e 0x1e7c2f686190d7e 0x1eb43aa89450c9a) (w 0x14224c9c23d0c96 0x1e7c1a4879b04ba 0x49c39b823d0c9a 0x12941e1805c8693)) (q (w 0xadc18f86af0e4e 0x1afc30b86150642 0x1ddc4c986190c6e 0x17bc3aa83490ece) (w 0x8f63aa89ed047a 0x185c3aa4349970a 0x27ee25f82ca9327 0x17bc00b8013087a))))))))) (q (q (q (q (q (q (q (q (w 0x2b6620385069443 0x18fa573c5c100b9 0xc3c3278ae989ba 0x18b4211852095fb) (w 0x2bf43cf82d1043a 0x184c30b87c10d5e 0x25d41a48a210f4a 0x14243b386c70eee)) (q (w 0x1c1c108879b04ae 0x1d5430c86bf041e 0x100a510c1270e6e 0x172c02e81cf01ee) (w 0x16642de85bb0b9a 0x1db43af878d000e 0xb5c16c876511c2 0x185439383490c5a))) (q (q (w 0x14243b38777128a 0x1c1c108879b04ae 0x1430c86bf041e 0x1f040938737047a) (w 0x1d5451087ad0c26 0x27fc09184469607 0x190c26784e70f52 0x1abc3ba830f1606)) (q (w 0xb6416b82d10f82 0x251431686130c2e 0x265c39a8a210f5a 0x1d9c3b2876f0eee) (w 0x1c1c3cd82570a12 0x186435f820f0422 0x1e4400387550692 0x8f400281270e6e)))) (q (q (q (w 0x7bc54b85cc8247 0x8f60628794824f 0x1d7c2e7832f0a0d 0xcbe3b787350eda) (w 0x38e07180df084d 0xccc06e80db084d 0xf3421240e381c6 0x29c19d43498796)) (q (w 0x77c035433b8126 0x251623180aa8a13 0x1ecc510c6150ea9 0x2c1602e85bb1607) (w 0x1e625b7c2910455 0x93c12b8b718fda 0x16f45814b738246 0x26c3794b05960a))) (q (q (w 0x4c00a8b6e96f7 0xa740624b6f8246 0x2c0a5c0c0130022 0x57c581c7af0b6e) (w 0x14ac1bf87a09707 0x66c3788555170f 0x2e0c3cb89630536 0x1c1c12a823902aa)) (q (w 0x1664008801516de 0x240c36d809b0c92 0x1bcc4ff87210e4a 0x44c08487a91702) (w 0x192431f84cf09e2 0x138c31f4109862e 0x258e58283170c9e 0x1d4339801b0175))))) (q (q (q (q (w 0xe640af88d70d0a 0x74c11c844909a6 0x2c404d89ff0916 0x95c3c8878d000e) (w 0x238439b84410f5a 0x1dbc3508765132e 0x1e5423c8b868037 0x1db44818a070036)) (q (w 0x2c0c39b82570bf6 0xb2a00dc59914d2 0x3dc00d80758836 0x15c4161401b8212) (w 0x42606a84a101ef 0x186430a86bf0e4e 0x107c2768755099a 0xc5c0918041008a))) (q (q (w 0x185c24e86ae8ae3 0x17c430a87270ada 0x1143198755099a 0x127a503c1230082) (w 0x1afc12084ed01aa 0x18fa581c7550c32 0x281c58184c909da 0x104022801b0ae2)) (q (w 0x2c144b18441062e 0x3dc252401b8f36 0x107430c86bf01aa 0x1d541e282410246) (w 0xc5c00d878509e2 0xd04116401b960a 0x48c00980150456 0x199436f82da81ef)))) (q (q (q (w 0x3de07b879885b7 0x43c35788db16fd 0xc5c07b863f09da 0x6e582801b0f32) (w 0x3de321830f12b5 0x3ea1e2c30f0559 0x26e437840fb89ae 0xcf619e85148993)) (q (w 0x1eba07bc01b01ed 0x50c34044f18a7e 0x1a06324863c8ae3 0x18f24b1c6db0471) (w 0x69402e4a078036 0x13b427582bd1607 0x185c31686af058a 0x1e0c30a87270b0e))) (q (q (w 0x17dc3b387770246 0xd0c1a0823c960b 0x1ea43ed82bf13fe 0x4c00884e70932) (w 0x1d944cb84cf0246 0x17dc30c86bf160a 0x193c3d6864d000a 0x1a0439b8b73140e)) (q (w 0x3dc3aa879b0036 0x1d541e287550482 0x1e0c20d87d68037 0x445a340f78962) (w 0xd0614e823d8026 0x1b7a1a1c41914d1 0xb7616e83c58cca 0xeea24cc41b0879)))))) (q (q (q (q (q (w 0x5c008841308ca 0x1b7e14c823c8d03 0x24ea3c1c3e31605 0x51433e401b8036) (w 0x281e2a8866a8fb7 0x29a6329854f0c21 0x132a1a0c4810681 0x11421d8b450836)) (q (w 0x132e02080170026 0x15540028a430f41 0x183430482a1171e 0xb443cd8251042a) (w 0x1d5456e801b0f3e 0x1e9405886cb11fa 0x298c10e84670686 0x1e6c00d879f04a2))) (q (q (w 0x119c1a187a500fe 0x1f04323851495bb 0x8dc05c82fd022e 0x1b1436688e10d42) (w 0x1fc4fb821d099e 0x5c009843f0f4a 0x2b743d4809b04a2 0x6c3cf82d10f36)) (q (w 0x1fc38b89be887f 0x1f5c59f82408e2f 0x4c21f84a70e2e 0x1d54168879b04a2) (w 0x277221fc01b0f3e 0x1b1436689970d42 0x1e8403f8b5f043a 0x10fc239847d0f4a)))) (q (q (q (w 0x1e7c128875505a2 0x2b743d4809b0036 0x11841a1443f8f36 0x1740f182c28d8b) (w 0x23ec3d446cd955e 0x1f5c37486c50daa 0x1e6c12886e70666 0xb4421f87ad0242)) (q (w 0x1b9e00d879f0eaa 0x2c2c46a837d1011 0x8e45a681350cc2 0x1b5438f8b490436) (w 0x1e443c680070d92 0x134c58347178136 0x1eb407b84aa93bb 0x1c9c4cc87b681ef))) (q (q (w 0x185420384cf15bb 0x1cc407b85070a02 0x11dc3d487a10e2e 0x48412884cb0d8a) (w 0x1d54168843f0f5a 0x1e7c37382fb05f2 0x2bc238bc79b0036 0x2c16168807f0962)) (q (w 0xbf43eb87170f81 0x1eb43aa86e7160a 0x6c3cf8251087e 0xf9c58b443f8f36) (w 0x1c3b4862d0a0e 0x1b9e09087910f1a 0x35446a87831565 0x1b9c25a84ab0cfa))))) (q (q (q (q (w 0xbec35f82bd057e 0x275417a82f705f2 0x1ec179821b1556 0x10c020800705a2) (w 0x85409187910f1a 0x1ddc09084f704a2 0x1dbc39a87670d8e 0x1e7c4e087710cde)) (q (w 0x10fc39b879b0036 0x18843d944ab8eaa 0x1c5e17982be8dcf 0x2d342c5813511d1) (w 0x86c5a4807b0472 0x23844cb862d16d6 0x1d9404d87770d8e 0x27043d087a90ece))) (q (q (w 0x10dc168847108ba 0x1abc20d84bf0eaa 0x5c00980071326 0x1e7c12887910f1a) (w 0x10fc39b879b0036 0x24223c1c4ab0f5a 0x282c3d2499385a2 0x94421f87370f06)) (q (w 0x1e0e00d879f0f36 0x4c22e8419086d 0x2d343304437802e 0x27fc2388b4f0f42) (w 0x8e409a8b450892 0x2d2410d823703a6 0x1d9436388e1132e 0x1e3400389c10ece)))) (q (q (q (w 0x1ea404d82d10f22 0x1d544c987d7086e 0x1e7c128843f0e6e 0x1eb43c184a70036) (w 0x183a21fc79b0956 0x41405744ab8a96 0x2d1425f82408f07 0x10fc3ca84750eaa)) (q (w 0x6a4553805c9417 0x190c31f81e30a1a 0xafc15e80d909ba 0xbdc17e86bf0f82) (w 0x45c094833305ea 0x94409180430082 0x1e5400d879f0f36 0xafc35f40d9887e))) (q (q (w 0x8dc08882f7154f 0x48c04980af0216 0x110400d879f04a2 0x3640634b078f36) (w 0x1d5417982d1160e 0x10c02080130022 0x238421f8795042a 0x17e43b8866f0eca)) (q (w 0x6c3cf879b04a2 0x1742dd81a881b3 0xbdc4e44b1783c6 0x36439b49c984a2) (w 0x45c531833281b3 0x19bc11b8093018e 0x17e43b2877111c2 0x9440098011167f))))))) (q (q (q (q (q (q (w 0x10fc3ca801b0f3e 0x35458b4b478f36 0x1afc17982bf057a 0x2d1c17a82f70c86) (w 0x48c021804109ba 0x85400d879f0f36 0x1f0417e8b3e968f 0x4406c841f168e)) (q (w 0x6c3cf82510026 0x1e6c220843f0f2a 0x2c3a06cca0b0e6e 0xcca587c67d0692) (w 0xba4b7c5f912de 0xe741cf83cd0fb6 0x1c1ab8379084a 0xbc58743798f22))) (q (q (w 0xde4330813b027e 0x1e43c8878d000e 0x1b1c380821d0436 0x4ee2fd87670eda) (w 0x14921bcc64b0c75 0x19f41b084290432 0x1e44003813b059a 0x17ec3b3893f12ea)) (q (w 0xf361678ae28277 0x1984166813f0435 0xe741b083570cfe 0x111422483e7013a) (w 0x19cc33b868506fa 0x1e443c680070276 0x265c3b687010f42 0x1d9c36383cd0eca)))) (q (q (q (w 0x1e5406c847f0bf6 0x282c3d28737087e 0x6c3cf879b04a2 0x11141f38a40827f) (w 0x1e3409f88d506fa 0x1db438087a10f22 0x11fc2fd8765132e 0x1cdc21f879501b2)) (q (w 0x1e6c1288a0b0f4a 0x274209fc01b0f3e 0x19dc09d435784a2 0xcdc09286a70d52) (w 0xd5c09f82f9039e 0x1b1c470866f079a 0x17ec3b387650ee2 0x1cdc06c847f0f42))) (q (q (w 0x1e5400d879f04a2 0x1e943cd84f7087e 0xc8402e40d99416 0x18ec31f85bb0b7a) (w 0x1afc39386af09ba 0x1d5430c86150c2e 0x36448d87c10c8e 0x69418f82c281b3)) (q (w 0x189439386bf0277 0x2abc02e86af0c42 0x10427084e309ba 0x1374366413f8246) (w 0x18f435f84e109c6 0x10417a82f70c7e 0x6c3cf879b0246 0x138e359816886fb))))) (q (q (q (q (w 0x2a6a310c6470605 0x1dc4310863b03d2 0x24c05282370db6 0x1abc20e897908a6) (w 0x1e6c12887930c2e 0x1d5421f879508d2 0x1f0426f801b0f3e 0x188606c87851236)) (q (w 0x4409480a5018d 0x190a094c4690026 0xbdc35f82bd162e 0x1e6c091804305ea) (w 0x2b9a234c01b0f3e 0x11a431046a98b7e 0x137c21f87950252 0x246c3e080d90f0a))) (q (q (w 0x10410a801b05e6 0x2b3400240d98086 0x1c9c36a89990dd2 0xa7c3718615046e) (w 0x10fc3ca879b04a2 0x4a600d879f05a2 0x24c09488e30e6d 0x4c0088915018e)) (q (w 0x10fc3ca879b04a2 0x4a600d879f01b2 0x2841b0867d0d31 0xccc0da811b084a) (w 0x18b410d83cd046e 0x1ddc36388e10cde 0x1d943b88aed127e 0x1e942fe84b10ece)))) (q (q (q (w 0x11b423187370f42 0xb44234812908de 0x10c003875505e6 0x1e7c12882150f22) (w 0x1eb421f87950f36 0x36402081310882 0x28ec3d240a18036 0x11b423187370f42)) (q (w 0x4404980c708de 0x4a621f87950026 0x189435f813b0dcd 0x1740208aaf0246) (w 0x28427386af09de 0x1152050c75513da 0x118c20c80c716da 0xd8602080130022))) (q (q (w 0xccc4e482c5154d 0x1e7c3cd82510246 0x10438b44698036 0x256c26fc1230086) (w 0x41c00d8103042a 0x2940088013018e 0x1886050843f0f2a 0x189610a801b09bd)) (q (w 0x107424f84a70251 0x8dc3e0861d0d5e 0xbd408a8321020e 0x17e43b288e10c4a) (w 0x284310846f0e6e 0x1e6c128843f0f2a 0x1aba094c01b0f3e 0x1e8409480d50952)))))) (q (q (q (q (q (w 0x17e43b3893f08da 0x2941b087a504a2 0x1e7c06c87ad0142 0x188423787370036) (w 0x256c3cd843f0f2a 0x2960178b0c8143 0x1a4434b86850cf2 0x87419881cf010a)) (q (w 0x1b1c21f87910f1a 0x19bc3b687010ece 0x8dc04e83570ee2 0x1eb42fc876511c2) (w 0x6c3cf825101b2 0x298c05087a90f36 0x4a600d879f0842 0x12a6167811f12dd))) (q (q (w 0x4c4083810308d1 0xa8c0628469822e 0x24c254812902f2 0x1040098011046e) (w 0x238421f8795042a 0x17e43b8866f0eca 0x1cdc00d879f04a2 0x4a63cd80d90f5a)) (q (w 0x18fc32185b10cb5 0x57c3d78447099e 0x1d944cb88e10472 0x6c3cf82510bf2) (w 0x2843d480d90e6e 0x187609482f50f36 0x4c4081c1030e2d 0x187404980c50c43)))) (q (q (q (w 0x10c02080130022 0x36421f87950246 0x2e4c35f812905ea 0x85400d81790546) (w 0x38456c81fa8c3b 0xf4167821d0672 0x214531821c807b 0xf63478421007a)) (q (w 0x47c19680850439 0x277453e803c810b 0x1e443c6868f010a 0x29446a403d8842) (w 0x1e443c6803d0cea 0x1db438087670d8e 0x1dc4337876f0e6a 0x138c344403d8bf2))) (q (q (w 0x111c22484d306fe 0xf4000809d0472 0x1e8409482f90c3a 0x1e543c8878d08f2) (w 0x23841ab8997087e 0x1cdc12885f90eca 0x2843d480d90f5a 0x63cd801b0f3e)) (q (w 0x86a01ec07900e1 0x13ec56b82cd13aa 0xda2038c791000e 0x1c4212835111b2) (w 0x1a2406886f9007a 0x134458584d30d4a 0x1c11c84470892 0x265c49f87910f1a))))) (q (q (q (q (w 0x23841ab87710cde 0x1d9c36383cd0eca 0x1ea406c87ad0bf2 0x1e7c3cd82510142) (w 0x6a4161403d8036 0x1aa42e085b701aa 0x1abc29787af0c86 0x10c26784d10886)) (q (w 0x17e43b689030246 0x12c43aa407185ea 0xed41ff84ff010b 0x1eb400b80110a9a) (w 0x16ac2b38570814b 0xb340d040d18b8e 0x166c0a18955026e 0x1d5c29680d1000a))) (q (q (w 0xe1446a804f0d26 0xddc05286f111ae 0x2741198071088a 0x1e443c68007007a) (w 0x1dc45c986bf0c5e 0x1cd44cb876d1206 0x1d9447083570ede 0x1eb439b85f90f4a)) (q (w 0x1e7c3cd82510f52 0x424283990036 0xcc201ec0a101b2 0x296166821b035a) (w 0x235c1c089db02d1 0x1c57784d3088a 0x1d944cb87910f1a 0x298c10d40d18bf2)))) (q (q (q (w 0x27405280d1026a 0x19bc01e8237046a 0x1d9447083570ee2 0x1b1c00087a5079a) (w 0x1eb439b85f90ece 0x94405087a901b2 0x1e5c00d879f0f36 0x73c5318330807b)) (q (w 0x1d94470803d05f2 0x9442fc87710cde 0x1e6c39b801b0f3e 0x29c44f78446807b) (w 0x296009801109a6 0x8d411c807109fd 0x2b5c33e81570692 0x1e3400388d515de))) (q (q (w 0x24fc5c986bf0f22 0x23841ab876f0e6a 0x1b1c52c83cd0eca 0x3643d685f90ece) (w 0x1e6c12880a10f52 0x8d2038c01b0f3e 0x29403882f902b6 0x1e9401e81790546)) (q (w 0x10fc3ca82150002 0x1cd43b2899711c2 0x1e7c12885f90ede 0x3643d687370036) (w 0x63cd80a10f52 0x8dc0498469018d 0x94402080130022 0x10fc3ca801b0f3e)))))))) (q (q (q (q (q (q (q (w 0x2c1a01ec79b01b2 0x1c6021804105e6 0x17e43b288e1042a 0x1e6c05087a904a2) (w 0x29600d879f0e6e 0xbd40528621018d 0x23843378001007a 0x1cdc2fc87650ee2)) (q (w 0x10c02080130022 0x1e7c12882150246 0x36421f87950036 0x65c986bf0f36) (w 0x10409881070205 0x1c201ec1230086 0x2843d482150036 0x1b8c334875480e3))) (q (q (w 0x120c14f87a50f42 0x1c406380c508f6 0x1e7c12880130022 0xf421f87950f36) (w 0x3645c986bf0002 0x1322038c01b042a 0x18f431f86a9099e 0x31424186050f42)) (q (w 0x4c00880af018e 0x2843d4843f0f2a 0x2e4c35f8001007a 0x1a0c00d821501b2) (w 0x1c5a052c0710db2 0x104302863f021e 0x137a068c1230086 0x1afc00d82150216)))) (q (q (q (w 0x312081c0a51726 0x4408180c701a2 0xf421f87950026 0x3645c986bf0002) (w 0x296052801b042a 0x140fb84070b9d 0x13c2068c599142a 0x18ec26783f91372)) (q (w 0x1e84371817301a2 0x120c14f86050c0e 0x17405780c7018a 0x1a0c052831f0642) (w 0x1c436b86d90ebe 0x2e4c35f8001007a 0x6c3cf80130022 0x1eb421f8795042a))) (q (q (w 0x24ec05087a901b2 0x1edc328897a8003 0xcc40af81f70f5e 0x8b414a82c50dc6) (w 0x48c00980150456 0x1e6400d879f0f36 0x12b4213403d8002 0x1c44bc86ae80e3)) (q (w 0x1e943aa87ad0f0a 0x48449f87850686 0x1bcc3b3809b0166 0xccc08b80c70bfe) (w 0x4400a822d058a 0x6c3cf81230026 0x8dc04980010f32 0x2c4437940718f36))))) (q (q (q (q (w 0x8b43d68297058a 0x1c43dc803d0456 0x1e7c0918013002a 0x8d400087990036) (w 0x2b743e040718f36 0x184c30a84cf080e 0x1cd407b85010a0e 0x141a050c7ad0dda)) (q (w 0x2843aa40a58846 0xb2a059c7ad0242 0x247c3d080b312f2 0x57c04d87af0f0a) (w 0xa5414b86e30de6 0x48c00980150456 0x43cc801b0f3e 0x8d40aa82370126))) (q (q (w 0x25c418180710f36 0x1c8a038c0710dd2 0x1ea41bf86090a9e 0x2ce4bd86f10d8a) (w 0xd9c29083d30849 0x14b41f688d50cfa 0x1e443c680070a5e 0x34405987d681a3)) (q (w 0x19444bd86f10a5e 0x4743db87ad007a 0x7dc0f881190242 0x1bcc199833103da) (w 0xa5414b82c50dc6 0x17dc3dc822b045a 0x24fc48186e90ee2 0x1b5c36a86db12ea)))) (q (q (q (w 0x4c00a80710da6 0x1e6400d879f0246 0x93c3f6403d8002 0x1c600087990246) (w 0xf2059c4e10f9d 0x191c1be403d80e2 0x6c3cf82fd0f82 0xdf43e040d98f36)) (q (w 0x1e6c00d879f05fa 0xf9446a4103807a 0x12e40fa852b0cfa 0x24dc2e686f10976) (w 0x2d142cc85b70f4a 0x185425386430e4e 0x1e34003862d027e 0xbec17c82f50f22))) (q (q (w 0x6c3cf82fd0f82 0x8b4162875f0f36 0x1e640918013002a 0x1ddc3b689030002) (w 0x1cdc03885f70ece 0x1d54002858701b2 0xbf43e081030c96 0x6c3cf879b007a)) (q (w 0x69424d85768207 0x13b4275805d0276 0x1c9c35785af0c86 0x185430b857d0f6e) (w 0xb14091862d1456 0x133c322863e8253 0x7dc28081378f6e 0x1b8c37987c70242)))))) (q (q (q (q (q (w 0x17dc3dc8295052e 0x1e044b887350cde 0xbd4038877b0efe 0xb1411582fd0f82) (w 0x8b43aa80f70f5a 0xf40918013002a 0x1e643cd801b0f3e 0x3dc09481030002)) (q (w 0x1f04081822d0eaa 0xbd417b82fd0d7e 0x48c0098015007a 0x1e6400d879f0f36) (w 0x26c11d403d8002 0x19144bd41038de6 0x257417a83328277 0x1e843aa81210142))) (q (q (w 0x1e7c233846b0f5a 0xf430280710036 0xa5c379822d058a 0x48c00980150456) (w 0x25720adc0010f32 0x2c443cf416985ea 0x1ba411682c50036 0x18140b48a4502e7)) (q (w 0x1ea414b86f30136 0x43cc822b02b6 0xf40918013002a 0x27120d0c79b00e2) (w 0x111c25383ff022e 0x1a0c2128ae1017a 0x1b6449f87010d42 0x8dc01686d30dae)))) (q (q (q (w 0x11f43d287a106ca 0x5a40d087ad08e6 0x1e6c0ad87a90136 0x1b8c01e860500e2) (w 0x8ac14b86f3052a 0x1e640918013002a 0x1b540b9415b8002 0xa5c379809b0476)) (q (w 0xa54371815f00e2 0x48c00980150456 0x1bc43cd80010f32 0x275c3d0416982b6) (w 0x1e6c0b487ad08fa 0xf4038801b0f3e 0xa5c37982950dc6 0x48c00980150456))) (q (q (w 0x56c37880010f32 0x484050833282b7 0x11ac3d687a10eaa 0x1e7c0ad878508ce) (w 0xb1401e80710036 0x8ac14b86f3045a 0x1e640918013002a 0x43c16140a18002)) (q (w 0x18fc50a85af0352 0xbdc35f863d14d6 0x1e6c02180a105ea 0x8ac302801b0f3e) (w 0x4c00a80010f32 0x28649d803d0246 0x1e6c04d87bd046d 0x1bcc11682c500e2))))) (q (q (q (q (w 0x28400281f7052e 0x5411582950dc6 0x43cc81230026 0xe8a0adc01b0f3e) (w 0x1bfc39a80bf014a 0xccc37486ed0d3e 0x1e84090802d080e 0x119c23587a50f5a)) (q (w 0x1e7c0ad87850d8a 0xb1401e80710036 0x1bcc14a86e3045a 0x4c00a822b052e) (w 0x1400087990246 0x2c2437640a58142 0x18fc19c80f7099e 0x1f043d681210eaa))) (q (q (w 0x29417a82fd01b2 0x1bcc050800503ee 0xa5c30282c50dc6 0x54115822d052a) (w 0x1e7c3cd81230026 0x1c400087990036 0x172419c40a1807a 0x3dc090862d0a0e)) (q (w 0x1d9c3bb80710f5a 0x1dc4337876f0e6a 0x6c3cf879b0bfa 0x172052c0a10e6e) (w 0x48c2dd85bd0212 0xbd4052813f0c86 0x28ac25382fd0f82 0x1c9c2fe87670eee)))) (q (q (q (w 0x1cdc30b86af0c2a 0xbdc35f87550142 0x2963cd801b0f3e 0x11d43d089bd0f49) (w 0x29407b879508fe 0x1ddc4ba8a2b0b0e 0xf43aa85fd0ece 0x1cdc00d879f0f36)) (q (w 0x3dc09440a58142 0x48c0098015045a 0x17f43b3877705ea 0x1e6405087370eaa) (w 0x1afc17e87c10002 0x1e6c00d879f05ee 0xbd42d7863d0c96 0x1e7c3cd82fd0f82))) (q (q (w 0x2acc05287b70036 0x4c00a8b650eaa 0x29600087990246 0x48c00980150459) (w 0x8ea06cc0010f32 0x3140cb809302aa 0x4843cb87950526 0xccc0f581f7022e)) (q (w 0x19bc06c82c50662 0x17f43b2877111c2 0x1e640098011002a 0x2943cd80710002) (w 0x28439b801b0f3e 0x26f42e483a281b3 0x11943d287a106ca 0x26c05b878508ba))))))) (q (q (w 0x7dc3cb82930de6 0x19bc11b83310666 0x1dc44ba870111c2 0xb143b3876d0eca) (w 0x54115822d0bfe 0x43cc81230026 0x2943cd803d00e2 0x28439b801b0f3e)) (w 0x6cc0d90f5a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,12214902837),(1,14647012050793696116740),(2,1966192),(4,145140366901257),(7,11953868503918762827842),(12,7),(13,12953501829),(14,22951944199),(17,137),(18,1237124),(19,1368196),(20,1630340),(23,145138219417609),(24,12396644407632502292552),(25,109961364504713),(27,92369178460297),(28,13423149193),(29,12080996517),(30,14497005701),(31,15089778950057228369924),(39,14942214005766452543494),(40,1302660),(41,1433732),(42,1695876),(46,113261375897733),(51,6936804533563573993620),(52,864779649745649816),(53,1080961229026328744),(54,1008921229322191048),(55,1540282755445858323),(56,12214902841),(58,1745107),(61,11363757330148387692569),(65,10182836931263069331474),(66,6510321749),(70,98966516727957),(71,116558702772373),(72,116560313417877),(80,16711598213),(82,12214902847),(85,100066162573463),(86,117658348617879),(87,117659959279767),(89,1148541615004303493),(104,487343506972944896860890521310669696122908),(108,12214902897),(113,102770500966292360578662429),(123,123154228813917),(125,12986944727638753140767),(129,93697359222179424943661094),(145,1466501),(146,10625756950164884652056),(147,911217564834510601242796285999),(148,940911505888503472685688266844),(150,864788446912544936),(151,1008894837821505688),(152,1008911880453079196),(153,77380661272200542113988760),(155,9408960978361617612895),(157,1148554810352263384),(159,140202833862789),(167,11544101029),(168,12080971941),(169,17),(179,10846928735012546469922),(186,126455515512999),(187,126456052433063),(221,855786745484386458),(222,8781708636061336756398),(232,10920972421984172711972),(233,1396146674501804054),(237,589329584920792340478710612136),(244,1076469725167599760),(252,11215908654132681343016),(253,11216124826914795126824),(259,1080987069898670284),(260,14228717765),(261,1080969475564880044),(272,1387190602873348137),(286,8302007716804031619205),(288,1785981),(315,819747501359702073),(342,12483338365),(345,17047175301),(346,1153061708111863998),(356,37783101291024319775170601),(357,218),(365,1541621604640814286542195166150660),(366,2515206977083842388215272709423108),(387,170159960996664964042355931589040742203398),(407,933440945834301436510985527359),(413,12618397189271916159070),(414,633893310382813303044700627129),(416,1121520015226642565),(417,118761685950597),(420,186922681638989),(425,1932084926770348099),(429,1531274456545730627),(432,67707778957743212905808005),(438,121510263587013),(439,13691846853),(440,126457663258823),(441,14228750533),(442,116561924391109),(444,1148550412104376542),(451,12027664488512367419458),(452,1153058407294771353),(457,117661570236615),(458,126458200178887),(459,14832795845),(468,72846562344929316084162736),(482,11695578040494670872580),(486,11363577191111296720925),(503,1612476689999913039),(505,8855482113653934203013),(513,2292152470062705267505270049783812),(516,13208377722364716834889),(517,12396716465226540220488),(518,12396716473473078771788),(522,1121502422638174372),(523,72846488539936973401940144),(533,1153058408301404313),(539,1013430876867567749),(588,990912328840544404),(596,36573585004460896585949213),(597,1121523315305283753),(613,123159799570565),(633,195724344590389),(644,1080995314088116392),(645,93090719587568061665157156),(659,13135203309295204073525),(668,1148554809076883646),(701,596759038692808002157692452996),(713,16108069098),(714,1540300898059345942),(715,1148554809076883643),(766,206716306726967),(814,14351864145614343290884),(815,59379332710420),(816,14499438098204019703812),(817,11252856182725641633796),(818,14794631044877875544068),(819,229254349103177),(821,8892375584756775329925),(822,3514709),(823,3547457),(824,29319919527919613718749209),(827,3252489),(829,14315015698961427202052),(830,14499483139698522718212),(831,14610163604140780027908),(832,8892375602351042011269),(833,3514711),(834,14351918195407746891782),(835,1582216129875072045039775274549252),(836,14610172612439680614406),(837,11769374025088409665542),(838,3547417),(842,3252501),(845,2547993),(848,3514649),(849,3219787),(852,1148549312122437765),(853,1531277205324603421),(854,3219805),(855,1785946),(860,3449129),(861,3481897),(862,3547433),(863,1523770),(866,136903627808901),(867,3416373),(868,3449141),(871,3547445),(872,195720251088973),(874,3449143),(878,117270379583413225064333340),(879,8302007716803024986245),(880,495455339551440964),(881,1376296),(882,2629943),(887,128658297209010),(888,1884262),(889,1245208),(890,1703910595355922394420617379184644),(895,3449161),(896,3481929),(897,3514697),(898,3187019),(899,1474612),(902,12433447803443052937220),(904,195720317935657),(905,3449173),(908,8855482096059600412805),(909,195717633581097),(911,3449175),(913,1638472),(915,1917034),(917,2080894),(918,2892119),(922,3514721),(923,2031736),(925,66527701696548),(926,3449189),(927,50583239688228),(930,3023207),(932,1896075923175432265),(933,495452590168531014),(936,3187055),(938,124),(940,1616854396015837264),(943,3481969),(944,2941271),(945,1490998),(948,4464548966684787482649),(949,15532721495754548740121),(953,70730351792736862132076698),(954,1572928),(955,3416445),(956,2892117),(961,117659959304343),(962,1753174),(965,5),(967,1148554809278390456),(981,195721458720809),(993,103366736637257697078992921),(994,145),(995,96717644530287597978984473),(996,1387144423317872681),(997,828761849185239188),(998,130857387704452),(1001,972894631594852509),(1002,819747501359243321),(1003,1736788),(1006,1544765462204956694),(1007,1835104),(1009,3468379729814993813526),(1011,122609909039255),(1013,1144037465621446788),(1014,101167217918085),(1016,131957099831405),(1018,195721459228740),(1028,12617996332615760011289),(1075,15704998013),(1126,864790092622274615),(1127,7084369445960928378933),(1128,7969952822025031950489),(1129,1715904447135522836),(1130,14462598659850004201478),(1131,17115575191167699038926681480905146372),(1132,2089281327771555914135819929124868),(1133,869299194237984922),(1134,309517654397557389162696843296),(1135,2809977),(1136,3383607),(1138,4464575970687949660201),(1139,1541626553982344917482255098626052),(1140,1541626551262151142884897198227460),(1141,1612350796187099174),(1142,17047486560),(1143,3800452668132514504777),(1144,1531274456545533971),(1145,129208120131762),(1146,28413151353713248679927833),(1147,11437445230550160171049),(1148,186923151433801),(1149,11437373172956122243097),(1150,3481957),(1151,1148548761293119647),(1152,186926976696405),(1153,3481959),(1154,2941239),(1155,2089303614319446410256819423412228),(1156,4464494904795145347097),(1157,8121057316),(1158,8191345281054270775475),(1159,15705309280),(1160,1148554810352320734),(1161,1121518367436087446),(1163,195718774595620),(1164,3383655),(1165,127),(1166,7969961814929762885765),(1168,20737630264),(1169,12064521930267762491398),(1170,1121528813937238197),(1171,28455149624),(1172,27984953380),(1173,9445854485755859574967),(1174,544992184458739750),(1175,25300598820),(1176,8120631301),(1177,9408825884121859932310),(1178,3023129),(1179,4464621033075992297528),(1180,23958855736),(1181,2080901),(1182,1121515067961417897),(1183,3416405),(1184,414377900331573318),(1185,66526628192324),(1186,8006855319020033523863),(1187,3394583746320766631961),(1188,22885007428),(1189,196268530368532),(1190,1878031834496139284),(1191,66524144902149),(1192,544986138151518264),(1193,1013431976647631002),(1194,544968544019193892),(1195,77380144655277889508679840),(1196,66526158192645),(1199,1531292599292960773),(1200,1153058409375342761),(1201,1950089428668301334),(1202,1121500773102297238),(1203,233653133688870),(1204,869297544769233046),(1205,195721459277860),(1206,21542936632),(1207,4464404833902378024992),(1208,3449209),(1209,3088665),(1210,3416421),(1211,2924873),(1214,13135225823437870047300),(1215,927846537807249552),(1216,2213861519563484766213),(1217,1153061707843354831),(1218,1148521271623344282),(1219,1612358493171146790),(1220,1612345297286537254),(1221,1612358493171146822),(1222,696325),(1223,382846105064603668),(1224,71939794188723605458084010),(1225,37783396357864705633984537),(1226,1612349146651091017),(1227,3383639),(1228,1148554810352296158),(1229,828762948696719399),(1230,1071985919501590726),(1231,1153058409375244441),(1232,1153058408301502617),(1233,99136086636484344456749124),(1234,66526158290964),(1235,206716306726965),(1236,8892402627248079315110),(1237,1153061707239137463),(1238,36573585004460896854409241),(1239,126458804224199),(1240,999920078253891738),(1241,14228742341),(1242,20737523748),(1243,59379802611785),(1244,1540287703718486089),(1245,8121057348),(1246,195720318197833),(1247,1531274456545533977),(1248,206716306628633),(1249,1603328201487458345),(1251,11363739320698083385380),(1253,12986944728737795022873),(1254,1531270607113986073),(1255,96717644530285399425548319),(1257,34156213174254881401921609),(1260,132042519879907102740454599140095184388100),(1262,12986944724889437282336),(1263,1612345296145539113),(1264,93694961046369001632358425),(1265,195720318132297),(1266,792301272474878625566232469541),(1267,77378373745326066475860128),(1268,13577312604388260913200),(1269,6789090952341407989793),(1270,17046741117),(1272,70730351788228314702381210),(1273,1153058409979224233),(1274,140754602934383),(1275,232759024658444849163868217369),(1276,13577312605488510672937),(1277,15101305045),(1278,1860038328989442073),(1279,1540282755446136857),(1280,544986138151419924),(1281,3088727),(1282,1387139475112796180),(1283,9187564022332774490245),(1284,1071986469458731210),(1286,8302003213204337139848),(1287,3136275288292529184809),(1288,3449191),(1289,3137895),(1290,1148550412170936453),(1291,1612349146650828841),(1292,11363577186163292930073),(1293,23892697156),(1294,126038486647647107098779684),(1295,5030513005693503166717893545230484),(1296,107),(1297,29319919527918514207105049),(1298,1616897273345007654),(1299,1153061708312830135),(1300,124259512524978),(1301,1711436585461579836),(1302,195721459277892),(1303,1603343596931948585),(1304,1148550411903025342),(1305,495452590168531017),(1306,6789122479188067024919),(1307,1540287703248609302),(1308,421967250557172199599835668075926960259076),(1309,66526628192329),(1310,544994932298260521),(1311,544986138151559224),(1312,1477227412391010374),(1313,1603350194404630601),(1315,968384434159001702),(1316,1148554808674230456),(1317,124258908332215),(1318,13577312604387119996969),(1319,196823789396038),(1320,34155954870292205582065737),(1321,554662426678488025538321612936),(1322,9408681751339450286230),(1323,140203706269759),(1324,11363487114170745593897),(1325,77078171666487937311948987),(1326,120960574963845),(1327,4058770141606545268804),(1328,486421748863377449),(1330,9150512897751291920504),(1331,414377899861647401),(1332,9187564034978299257016),(1333,1153061708514156719),(1334,11437274092114985426982),(1335,1148554810352271576),(1337,118761685926020),(1338,4464575988282216226838),(1339,8523251547150365376681),(1340,17047388244),(1341,1603340844260466727),(1343,1153061708514181253),(1344,7969898772232433369169),(1345,123156108107928),(1346,7969898771128894758983),(1347,1148548761561784510),(1348,9445854480257496055977),(1349,140202632265839),(1350,7010609527555859259557),(1351,1121523864054464665),(1352,60755311598650549368701076),(1353,1121506820483260569),(1354,1008928922883293336),(1355,1396176911138742319),(1356,1153061708514549950),(1358,140754602672223),(1359,8892398125842777112708),(1360,11437373172956055117849),(1361,999919528296767686),(1362,42540326459839134726127979785744875713),(1364,89464975092337560468619289),(1365,96717644530288698296016921),(1366,8523251548799699968169),(1367,122610177507483),(1368,128656686538949),(1369,1917053),(1370,864790095776915513),(1371,186923486978125),(1372,195720250761257),(1373,1153058408100274329),(1374,193520556818449),(1375,117269826311686055109197828),(1376,1153058408301519001),(1377,1153058408100192409),(1378,1153058409979633848),(1379,34155733495852522185236550),(1380,8855491107651666583633),(1381,13577312605486631624745),(1383,1585381974309847132),(1384,17115392637100354808231985657279463428),(1385,1153058409375523029),(1386,1693459025088544889),(1389,1085496718383702214),(1391,544968544019193897),(1392,12101424440460393652249),(1394,96717644530288698296041503),(1396,1153061707440677054),(1397,1603340846676647972),(1400,3394583748519991353364),(1401,29319587364915352709799961),(1402,732940295017623059001659129880),(1403,14864808361169990987307680779857379427643180581785734878380036),(1404,31057935743269785079670584613980085083178251894788),(1405,14124629654013445671652665942165471236),(1406,1148541614736023739),(1407,66524480446505),(1408,118781573954089886507204612),(1409,8670897558982541688965),(1410,37782510914149167575506969),(1414,12101501009351378804744),(1417,792319407653467451461401509913),(1418,1008921229322182856),(1420,16118775923458626993603849360657924100),(1421,98966449619093),(1422,990912328639266975),(1423,12101392913613734617113),(1424,128106796474565),(1425,1657386792661680173),(1426,1544778657552711748),(1427,7379454296350136082472),(1428,990910129817329860),(1429,12986944728736788094997),(1430,1540282755446284355),(1431,13577312605487772573765),(1432,12101528030949210136644),(1433,563016477834649641),(1434,66498779337643690846019736),(1435,13624737989),(1436,96717644530288697490612249),(1437,1121528813870317752),(1438,77379554359468630784532633),(1440,77380144857966262831554733),(1441,13135104218557390168172),(1442,120960776315013),(1444,11363464596172608577555),(1445,75264192600692997936677000),(1446,1540278906216013846),(1448,100065961246871),(1449,1148544913002586302),(1450,9408686257138436554922),(1451,96718677547953526690521113),(1452,13171484235866900537385),(1453,231454445838377),(1454,12618036865012607672345),(1456,75264524574546076341141640),(1457,463918595072901142),(1458,815249400095998013),(1459,7859159753297432559769),(1460,195720317935661),(1461,1711436584052072493),(1462,1008928924963709084),(1464,101167016222772),(1466,17046741051),(1467,7121271975399308599429),(1468,12483338367),(1469,83568722632727),(1470,67707963452205549510467740),(1474,16107151469),(1476,6896247071900425642440062209671172),(1477,756664115053133877),(1481,59)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s974528,get4 s974528 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s974528 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x48c009801516c9 0x56e00081098f32 0x28439b8071147d 0x49458687a882d3) (w 0xa9c058847506c2 0x1b0c0fd817902fe 0x19ec33e86850d4e 0x6c3c8878d000e)) (q (w 0x8ac06c80a1007a 0x4c00a80010f32 0x11d43ca41258246 0x1e7c08f811d0f5a) (w 0x1eb20b9c03d0036 0x30c23a81250236 0x7340fd8179054e 0x28401e801b0f3e))) (q (q (w 0x43cc822b01b2 0x1b0c0918013002a 0x1e4400381730cfa 0x238405282348187) (w 0x1cdc03885f90eca 0x1f5a092c79b0142 0x1db438081690186 0x1dc433783330662)) (q (w 0x1e7c03880a50bf2 0x1cdc0ad81250036 0x2dc11b41698142 0x1e5c11582930de6) (w 0xd8c1e783a302fe 0x4c00a812502d2 0x1c0400087990246 0xccc3b288e10eda)))) (q (q (q (w 0x19bc0ad83310362 0x28439b85f90ee2 0x6c3cf80a50f36 0xf9420640b780e2) (w 0xe8c1cf84fd02e7 0x7ec3d2817f06ca 0x1c0406c81cd0186 0x19f438586c30eda)) (q (w 0xcc40d8833301ba 0x17e43b8866f02b6 0x1e7c05280a10e6e 0xf4c00380710036) (w 0x238411a8791016e 0x2943cd85f90eca 0x2de050873700e2 0x7ec3d2817b15d5))) (q (q (w 0x37433e86c30186 0x3643c8800702d2 0x1db4380876712ea 0x2dc09281cd0666) (w 0x1dc4337815b0662 0x29405087370bf2 0x30e038801b0f3e 0x1d9c4ba81ad0a45)) (q (w 0x17e43b8866f0662 0x1c400d879f014a 0x28439b815b016e 0x5a44f180c282d3) (w 0x17e43b38975016e 0x2de03880a10e6e 0x4400a85530331 0x5423c8a1e8187))))) (q (q (q (q (w 0x1e6400d81230026 0x5a6050803d0002 0x5540618a7b0dc5 0x25d406c87b7024a) (w 0x56c19881eb0ece 0x1cdc2fc87710cde 0x6c3cf80a50142 0x49605b872300e2)) (q (w 0x29400d80e30f3d 0x1dc43378767127e 0x28439b80710bf2 0x1e5423687848343) (w 0x1c411b8095013a 0x256052879b007a 0x119437981210f59 0xf400d879f08da))) (q (q (w 0x1a1455f8af8835b 0x8ec22483eb02ae 0x1c04d811913fe 0x6c3cf87910f1a) (w 0x73e052879b00e2 0xd7c0c281570005 0x2404184290a3e 0x1e3400386770d2a)) (q (w 0x73c3b686bb0002 0x7b40b487a50342 0x2540d687a90dc6 0xcc40d880b70e46) (w 0x19bc0ad8333024a 0x6c3cf80a50ee2 0x24fc3b288e1132e 0x1e6c03885f90ece)))) (q (q (q (w 0x13fa001c0a10e6e 0x19fc26983cf07a6 0x1eb408d80030d12 0x6840e7879508fe) (w 0x1b8c0b481ed0f4a 0x24fc3c8878d000e 0x1dbc39a89970ece 0x25419881250362)) (q (w 0x6b43d4876511c2 0x56c19980b70e46 0xf42fc87710cde 0x1c405280a10e6e) (w 0x40a001c01b0f3e 0x30c0cf81550526 0x6b43d480030aa6 0xccc0f580b70e46))) (q (q (w 0x2384337815b0662 0x542fc87650ee2 0x1e6400d879f0022 0x2943cd80710002) (w 0x28439b80d90f6e 0xe09a821a8003 0x18f200dc3130f81 0x28d4224403d8626)) (q (w 0x12141bf812b00e3 0x4c00887a90912 0x9b45b840958f42 0xf2050c123049e) (w 0x27944e3403d8c9a 0x29618e879d058e 0x91412680a70551 0x29205bc0010246)))))) (q (q (q (q (q (w 0x40aa80b705ea 0x1b1c3cf86e30be6 0x8543b8866f0ece 0x2de0ba824c814b) (w 0x1ea2061c1550499 0x114404980d98892 0x48c2a0824d06ee 0x16dc3e041038002)) (q (w 0x4ae3248718824b 0x2e209ac1e702e9 0x5d20abc12100fe 0x1a428c415b83ca) (w 0xc8c192805c82d3 0x6b618e86428343 0x73e32185d30c7d 0x190a119c1dd0415))) (q (q (w 0x252166c5bb09d6 0x44506823d08fe 0xb8415640958002 0x1e6411282fd8eaa) (w 0x254379826f0607 0x48c0098015065b 0xd5e2f98421049e 0x9a41b0c22b0f31)) (q (w 0xd5c1b4c79f06c7 0x93c0918013002a 0x29dc119819686af 0x9cc3cb837d82de) (w 0x10c00880150f3e 0xe0612780010246 0x24c1bb839101b1 0x409182490a82)))) (q (q (q (w 0xc4c18582b281b3 0xe04206c0010723 0x9b4181443f8b8e 0xe0421f8a770dc6) (w 0x542e383570f5e 0x93c00081230026 0x151c3354357932e 0x28612780a10f2e)) (q (w 0x1e5c2a3816f0335 0x54050879f04e6 0x28612780010022 0xbd412189eb0669) (w 0xcd600080130022 0x48c009801506c5 0xcb43ba4363849e 0x1edc05086f106c6))) (q (q (w 0x48c009801506ae 0x265c2f98421049e 0xc0c3ba40a18eca 0x4c00a827504de) (w 0x29fa196c24f0246 0x161c3e087b70c9a 0xbc4316830b0c26 0x402180410962)) (q (w 0xbf63aa82fd058a 0xd5e0008123048d 0xaf41b1c2cd1605 0x1c9c35786bf0f82) (w 0x185430b86190c26 0x45bb81230eaa 0x93c00082fd0722 0x2843d6832d0f2a))))) (q (q (q (q (w 0x48c009801506d2 0x2d2a050c5f5049e 0x400880150a96 0x1c1c10b842885fb) (w 0x1e841b289170fda 0x25d412781230aaa 0x261c00d432d927e 0x55400080050e32)) (q (w 0x6e00880150336 0x111a1b4c1230fd9 0x1f043248381953a 0x29c3d687a90b2a) (w 0x9ac3ba87950682 0x24c1b4870704ca 0x93c0918001048e 0x13bc29c8774887f))) (q (q (w 0x2a4379805d04ce 0x91c1b48707014e 0x93c091824502d6 0x191409544518002) (w 0x11443d483810257 0x93c00082470126 0x11f41db44518246 0x1eb41bb837f0e46)) (q (w 0x5c00885950892 0x1206240813088d3 0x90c06280cb020e 0x12b625884248913) (w 0x1e5c196812b0c15 0x93c1b4870704ca 0x18f41fe805c865b 0x914324816b0c7e)))) (q (q (q (w 0x48c19687750626 0x14221fec001049e 0x30431e834d142a 0x91c32480430c22) (w 0x45bb81230626 0x4d635481348993 0x19245bb83fd0c7a 0xcb43ba8313048a)) (q (w 0x137e000824f0246 0x1e5c1fe81130c7d 0x91c26f86f304d6 0xcb43ba83130c92) (w 0x4091891b0f82 0x2843dc83690e0e 0x1e3c097432d849e 0x6341a68105015a))) (q (q (w 0x1bcc135879708a2 0x19241b487070082 0x48c1898245048e 0x1ea20c6c001049e) (w 0x24c0c680a70702 0x48c1898649048e 0x93c05087b90002 0x2d8a1c0c32d0e3a)) (q (w 0x29c0aa87a906fe 0x48c12382450126 0x154411943fd8002 0x4400a81970336) (w 0x120406544df8086 0xc9426f8243018a 0x402080130022 0xff42aa87228903))))))) (q (q (q (q (q (q (w 0xbf4378848108a2 0x99413387970f2a 0xda438383810f3e 0x1c7412780a10f72) (w 0x15443db4381865a 0xbf43788469130e 0xd043cf82650f2e 0x5543d485950f5a)) (q (w 0x91c1228093014e 0xda438380010246 0x122426f4469849e 0x443cf82650f2e) (w 0x1c1c00080410026 0x2de2240c24f06d2 0x11bc48e44898616 0x11a4244848089bf))) (q (q (w 0x1c7405087b90002 0xe043e0832d0e8e 0x187c18586be8913 0x13864c38155048a) (w 0xbf450386f1000a 0x9ac13387970eea 0xe043e084890de6 0xda4383832d0e8e)) (q (w 0x409180a10f72 0x13843e040a1849e 0x281c0c686f1000a 0x99c3cb877505fa) (w 0x1c7c09186f304d6 0xda438380011422 0x1dec4b885f50f72 0x20c6c24f0142)))) (q (q (q (w 0xe44240432d89be 0xff43d043818002 0x114417e85550de2 0x11a421f87c10f2e) (w 0x1ee40c68381049e 0x1c7c50889710bea 0x132a050c0a10ef6 0x11ec0678b450a1a)) (q (w 0x400980111586 0xe06324893a831b 0x1f0456383131539 0x1eb4000861301ee) (w 0x11dc3d0875506fe 0xe0436287a90996 0x141c0892b087f 0x1dd417e8a070de2))) (q (q (w 0x1bcc13582670f2e 0x41b48707031a 0x11d436f426b849e 0xdfc527819a88a3) (w 0x118c3d085570f52 0x14a4008801508f2 0x13544d587c088d3 0x1ea42538501099e)) (q (w 0x33c48e8b45022e 0x1eb400080130022 0x1e5c137879508a2 0x93c1b4870704da) (w 0x2843eb826b0e6e 0xdfc52781968903 0x11a43d087a9040a 0x1cd4240847908c6))))) (q (q (q (q (w 0x17d43b6876f1206 0x9b43cb8011002a 0xda4383826f0f2a 0x1f5c1358737049e) (w 0xe4453b44818142 0x9b43cb80010246 0x9ac39b83690e0e 0x122612780a10fae)) (q (w 0x8141a28469019d 0x1c8a1a2c0130022 0x129c1bf85071502 0x24745a281170f52) (w 0x400b8013019e 0x1dbc39a84510f5a 0x65c0aa852f06ee 0x9bc3ca8481068a))) (q (q (w 0x9b43cb8011002a 0x240c12783690e0e 0x122437885f50eda 0x2843eb826b0e6e) (w 0x1e841bf87a888a3 0x14bc228847908c6 0x240c1a2819702aa 0x1bc42fa84810eda)) (q (w 0x1e5c00880150912 0x1c1c137879504da 0x9ac39b824f06d2 0x1e7a1a2c0a10fae) (w 0xda4383834504d2 0x2843eb826b0e6e 0x41c12540a1849e 0x402080c10262)))) (q (q (q (w 0xdfc496815500e2 0x11e423187a10f52 0x284009801108ea 0x1c62fa8765132e) (w 0x2d1408289fb0261 0x1c4135c0cf0196 0x1c602080130022 0x104009801104d5)) (q (w 0x4c4083824684d7 0x409180410182 0xd1626884468183 0x65c228cadf0dc5) (w 0xbd4121833103d6 0x2840008011002a 0x11a64d387710cde 0xb442348a7708a1))) (q (q (w 0x11d406080c50eaa 0x4403887af04d6 0x28400081230026 0x1c61b487070f3e) (w 0x1d5417982bf0559 0x110405681110216 0x9ae09180430082 0x69402e82cd13d9)) (q (w 0x1c9c30c86bf057a 0x17fa228c1230c2a 0x114412044698142 0x1146021804105e6) (w 0x9ac3c280a90eaa 0x1206000836900e2 0x2aaa244c31d0d7d 0xbd43aa82d112da)))))) (q (q (q (q (q (w 0x1c1c3cf80a10902 0x1eb403886f306d2 0x25bc17a82468903 0x284000812305a2) (w 0x1eb409084810eaa 0x1bcc1b487070f3e 0x1bc2240c73700e2 0x190c2cc85b70a5a)) (q (w 0x91c12287e702aa 0x409186130f82 0x1854393876d1206 0x137e39b80a10bf2) (w 0x27b4000831d0559 0x1cdc038875509be 0x1c44fd843680e3 0x191c30640718902))) (q (q (w 0x101c09b448188e6 0x2aac280850705ea 0x1dfc3c087350cde 0x16bc51341378242) (w 0x1edc35f87270c8a 0x4dc51586190c2a 0x3dc26584770f42 0x4de3d6800105a2)) (q (w 0x1c1c3cf84810eaa 0x1c40c686f306d2 0x4452940719276 0x1e7226fc0410026) (w 0x417a831d15e6 0x138e3f3863e89c3 0x2c143aa44f188d6 0x1c43d2879f0142)))) (q (q (q (w 0x289a27dc3690e0e 0x1edc35f8645142a 0x1c4c3bd8a2b0c32 0x1d5416884b1084a) (w 0x1e8406283650146 0x1e5426f84830182 0x13dc48d87c109f6 0x1e943cf80130022)) (q (w 0xda4383800100e2 0x18fc0f380b289bf 0x48c18e863d048a 0x191c15680b38002) (w 0x1d5426f87ad13da 0x4400a837c89bf 0xdf600081230086 0xccc3ca81171521))) (q (q (w 0xc743ce82c71212 0x55412189870f82 0x5417a8233032e 0x402180130022) (w 0x19bc3b689030f3e 0x171c1be86f10ee2 0x17427787e6822f 0x190c26781130676)) (q (w 0x14b44c385990f82 0x8ce000815502d6 0x155c08b8357048a 0x4091837d0de2) (w 0x1db448180710f4a 0x1cdc2ff8765132e 0x45e2e380a109be 0xc6402e85b901b1))))) (q (q (q (q (w 0x55428d82450636 0x1f240c187270d7e 0x15640a481f7145e 0x48c2e381170dc6) (w 0x1b1c4ba879f0002 0x265c3b686bb0ece 0x137c39b85ff0eca 0x1fc57b40d98142)) (q (w 0x1e34003821f14b2 0x45e1af81490f22 0x1514378852506ce 0xd5e0a489c30e46) (w 0xe7a1bec93f0851 0x19d432e802f06f6 0x1e34003867d0cf6 0x19cc017437b8f22))) (q (q (w 0xf4c1ad83a30cba 0x1fc040837b079e 0x6d40a1837d00f2 0x1bc41b28521122e) (w 0x1e5c2a985470f42 0x1c06c87b706ae 0x1c43d2879f0f1a 0x1d9c363893f12ea)) (q (w 0x17fc3b687010d76 0xbe05084df0e6e 0xd8206cc6271285 0x540918013005e) (w 0x2ce32580b2805f 0x4a21abc0a300b9 0x1eb43b384b10eee 0x418e80b308d2)))) (q (q (q (w 0x137c39b80710f4a 0x16043d940b38eaa 0x1d5405989ec8253 0xd6e09080b88167) (w 0x24c05381570de5 0xd9459841578002 0xdee1ff84130f42 0x112449680931335)) (q (w 0xe8e05080010246 0x1f042da83190c85 0xcec2ca805d099e 0x1eb406280930146) (w 0x104c20784870182 0x4c00883b5076e 0x28e2208001002e 0x5c41c6831b00b9))) (q (q (w 0x24c3d782470492 0x28c1bb84490746 0x265c01780010246 0x1cdc05085f90eca) (w 0xe8a051c07109be 0x66c0b786f106fe 0x28c3d089c30f2e 0x1d9c3b28975132e)) (q (w 0x28400080110bf2 0x137c39b80710f4a 0x4c1128707005e 0x28e05980150246) (w 0x8643ca833507f9 0x7ac48b837d00fe 0x66c0b7819f0de2 0x25d433789c30f2e)))))))) (q (q (q (q (q (q (q (w 0xd942ff87670ee2 0x2840008011002a 0x1cdc03887a50f3e 0x172060c02f09be) (w 0xc66000831b0632 0x91c3b786a102ad 0x284000812308d2 0x1cdc03887a50f3e)) (q (w 0xe2c1da415789be 0x1eb40ab8319081e 0x1e1406087230d02 0x2cc11287070146) (w 0x5c0098011002a 0xe8a051c02f0246 0x1ea437885f91406 0xed41bb838b071a))) (q (q (w 0x28400b8011081e 0x2ce01784df0e6e 0xcc20abc1a10001 0x1e5c337819f03d6) (w 0xbd42fc8aff0ee2 0x1cdc0508011002a 0x1c1c163802f09be 0x67e3ce879f06d2)) (q (w 0x1fc0b583570f29 0x1b1c3e4821d0f2e 0x11a412382450ece 0x30439180b3033e) (w 0x1e9405080010246 0xb1c26f873700e2 0x1e743cf83690e0e 0xc640cf40718146)))) (q (q (q (w 0x1ebc049838d048e 0x48c1bb898b0892 0x240c3b289970002 0x1405085ff0eda) (w 0x28e26f873700e2 0x1674393899d0f5d 0x1744565857f0b32 0x5c00883b507fe)) (q (w 0x291c3c240b383ee 0x2cc1bb80a31316 0x17fc3b6875f1206 0x1438c86e30142) (w 0x137c39b802f00e2 0x55449640a38f3e 0xe3c0ab86f1048a 0x409183770716))) (q (q (w 0x2ce41fa8a568167 0x1eb410386f30b32 0xffc232846d1596 0x11405983b5076e) (w 0x140fb80170022 0x15dc18e81a68167 0x16c1fa83f10c86 0x18f20cfc0010086)) (q (w 0x67c0ab82070a1e 0x15f42bf85990e4e 0xedc1ff85d11596 0x5c0088045076a) (w 0x55a0cfc00503ee 0x24c3d78247071a 0x67c1bb84490746 0x28c3e080b30f52))))) (q (q (q (q (w 0x1d944cb80010246 0x1db43af87710cde 0x1c6437180a10bfe 0x137c39b802f00e2) (w 0x3041b0402f8f3e 0x4c00a802f0f42 0x1c44383402f8246 0x1d9c4ba836900e3)) (q (w 0x1d52051c0a10bfe 0x1405180b38b0e 0x1e54231891c8147 0x6140f5802d082e) (w 0x2b6c29d81550306 0x1e8400085ad0a36 0x55e18982b28183 0x554496839b0309))) (q (q (w 0x304378840d048a 0xd943eb80010246 0x16043aa40c18f42 0x5242be80c10f66) (w 0xbc0a4871b0a46 0x1db435d876712ea 0xc0c05180a10bfe 0xbc0918013002a)) (q (w 0x17427786428147 0x91c3c285990152 0x6c3e0837f0a5a 0x1bc40028987125a) (w 0x5ac0b7866b02aa 0x240c05187970336 0x4400a85ff0eda 0xbc05080010246)))) (q (q (q (w 0xe04305401b8f42 0x6e00d87b9005e 0x14051ca430ea9 0x24ac3d283650a4e) (w 0xda438380010caa 0x1e941b2807f1296 0xd0432a86f31256 0xda438387a10002)) (q (w 0xcb44e686f28183 0x1c0c1ce837f0f0a 0xda438387410cda 0x1420380a306ca) (w 0x1eb417e8a070de2 0x19b404284248147 0x28c37189c30e82 0x1eb41b4870706ca))) (q (q (w 0x1bc421f80048147 0x2b20b5c2fd140e 0x48c12282490622 0x150c035416f8002) (w 0x15c0828175069a 0x402180ad0486 0x25a40ab8246820b 0x5ac0b7810502af)) (q (w 0x1b140c684cb0c02 0x48c06080a30fae 0x6c3d0802f0002 0x409181568147) (w 0x14d42ab40c1805e 0x41631f86430c9a 0x1f9c121875513da 0xbc000816f0182)))))) (q (q (q (q (q (w 0x412060c0a30036 0x1eba0b5c0010626 0x13ac53a805d02e2 0x1e840b58001099e) (w 0x11d411e416b8e6e 0xd140b586ae82df 0x246c3e08313048a 0x17fc3b289970246)) (q (w 0x1cdc3d480a10036 0x1eb40008b770146 0x30601780c102de 0x48c060809302ad) (w 0x912060c02f0002 0x24ec0008123020a 0x40918247089e 0x406083910686))) (q (q (w 0x30600d80a3005e 0x54379807f06c1 0x24fc21481230026 0x1cdc05085ff0ece) (w 0x1e943d083650146 0x2ab427941058182 0x10c02082f10616 0x1c1c4ba802f0002)) (q (w 0x2842ff876706ca 0x2cf432b855e82af 0xab4000830b155a 0x1e8439b836902ae) (w 0x2543d78755005e 0x1d944cb802f020a 0x1cdc050801b0bfe 0x6e06087a50146)))) (q (q (q (w 0x109400d80850f59 0x24fc06087a506ca 0x28c39b85ff0ece 0x19aa00dc0a10f42) (w 0x265c11940958aa6 0x11a43b687651206 0x2540028245048e 0xc4c53b86f10036)) (q (w 0xbc000891b0f82 0x2a2427140958246 0x1ee42aa812b0712 0xc4c123801b012a) (w 0x4017891b0f82 0x13c430840958246 0x418982470992 0x18f2051c6490246))) (q (q (w 0x1524060c17503ce 0xc4c12286490146 0x18f2051c0010246 0x9142e385590a6a) (w 0x41600081230626 0x4143db85450181 0x2540518123048a 0x246c3e083130036)) (q (w 0x1aba060c02f0002 0x41627587a9068a 0x190c089805d16a6 0x15643d681710a6a) (w 0x914060864d0c9e 0x265c09182470126 0x28c39b84690eca 0x1f04189801b012a))))) (q (q (q (q (w 0x30601780011236 0x44c227810500b9 0x81c1da41058126 0x190c29b85bf0257) (w 0x440228171020a 0xfcc3d68001002e 0x16c1bb812a820b 0x4143788175125a)) (q (w 0x44022864d0c9e 0x418980a1002e 0x44c09a404582aa 0x304022863d0c7e) (w 0x1cdc2348765132e 0x91c12280950146 0x6c48d87c10626 0x6e01780010246))) (q (q (w 0xbe04c809711ad 0x1edc393864d1531 0xc4c3aa85870b02 0x2a405b40458002) (w 0x16e000812300ae 0x1b8c51e80451275 0x9e414087370e0e 0x6c0508001050a)) (q (w 0x54177822c808b 0x48c02180410026 0xedc2098558812b 0xb1c08440a38766) (w 0x8fc545852a816f 0x139c229845506ee 0x240c5ba841d0002 0x1c8c235801b0d96)))) (q (q (q (w 0x2dc36287a5141e 0x1b1c3b385ff0f72 0x284022879f0f92 0x285432140c18f3a) (w 0x7dc17a87b700b6 0x1b8c09087c70666 0x30404a8798820b 0x25602286e30596)) (q (w 0x161c3b6875f13f1 0x191c39b87550bea 0x27e2060c0450f3e 0x426375875f0166) (w 0x78c02e82cd0351 0x42408282c516aa 0x29c37980c10f5a 0x285409a8005049a))) (q (q (w 0x16c31f86430b32 0x48c021831d09ce 0x1143cf85290142 0xb2c04a80010dc6) (w 0x1760a4894c80b7 0x3da02dc05b1275 0xf4408b409589ee 0x30629289c3014f)) (q (w 0x2d8207bc4bf14b9 0x41600b801106f6 0xe544d7805902d1 0x441dd83b30c06) (w 0x1742084c041002e 0x7dc08483ff0166 0x1ea42948105000a 0x1bf400d82a900b6))))))) (q (q (q (q (q (q (w 0x1bcc03f805d0eb6 0x1143cf86e30e0e 0xd9458f40b38142 0x11f4059410586fe) (w 0x17437e81050e46 0x28438382a900fe 0x1ea437180450036 0x342059c6f300b6)) (q (w 0x6140c3814703da 0x26404b811d15a2 0x1e3400380bb017e 0x2fe214835f0f22) (w 0x28e00b80110145 0x14841e485650779 0x23541af83530d46 0x26404b815d15a2))) (q (q (w 0x1c224892d0a56 0x1dbc05087910f1a 0x265c1f7876712ea 0x17d43b689030eca) (w 0x42602d87a90dc6 0x1e443c68007005d 0x12f45808522805f 0x2e41b3817d023a)) (q (w 0x1dc2138429017e 0x1c46a88d70d5a 0x56401787910f1a 0x5fc19b40bf82ba) (w 0x2fc08c8101017a 0x5740ac802f088e 0x25d4022879f0142 0x1a8435d8767127e)))) (q (q (q (w 0xfbc3b8866f0ede 0x1db44818765132e 0x16c3d486e30bea 0x2dc24440bf8212) (w 0x4043e083330c86 0x133c000811909b2 0x60457d8524816f 0x1e3400381f103da)) (q (w 0x4f446b41178f22 0x45c19b818303ae 0x2e405e807d00ee 0x2843c8878d000e) (w 0x1ea437180450f3e 0x51c0c1407780b6 0xde43db407d83e2 0x3442d485a10f82))) (q (q (w 0x133c05b8077023a 0x1d9c49f8975088e 0x1dc4337876f0d42 0x4243b2899707de) (w 0x1ea4481852d0b32 0x1bcc05f807d00b6 0x1db435d84f7091e 0x2cc13f87370bea)) (q (w 0x1e7c371801b0002 0xde203ec0a1008a 0x1f043db80b789ba 0x3462cc85a90b42) (w 0x45c21384bb0ea9 0x4f40c28183016a 0x1f404c80d1005e 0xfbc08480bf0a5a))))) (q (q (q (q (w 0x24fc35d8903132e 0x1d9c3b6876512ea 0x2cc13f87370bea 0x6c05080010de6) (w 0x13dc37180450f3e 0xbe02d87a9091e 0x25d436386bb0181 0x28f40a487670eda)) (q (w 0x9f439b87070bea 0x3dc3d2802f0516 0x1e7c00d80a10002 0x29a03ec6e3008a) (w 0x1d9c29289170d8e 0x1c1c2fa8a3d0292 0x4145827d0e6e 0x1143cf801b0142))) (q (q (w 0x1fc02e40a78dc6 0x9fc14587070de6 0x1aec3b685ff0f72 0x6c05080010d6e) (w 0x1f603e82ca8167 0xccc0f6868b0611 0xb1426a84d70f8e 0x8b43b4861907ce)) (q (w 0xaa409080950a0e 0x1e3400980150de6 0x411881230f22 0x1b8c3cf801b0142) (w 0xb444aa40b58e6e 0x9f43838149017f 0x1cd43378755016a 0x1cdc2fa876f0ee2)))) (q (q (q (w 0x1e7c00d80a10002 0x16c3d486e3008a 0x30603e87ad016b 0x9fc383813713d9) (w 0x400d828b0de6 0x1e7c3eb80c10eaa 0x14ba060c07d008a 0x1cfc221835f15a2)) (q (w 0x1e443c680071446 0x1d1c38e83ef0292 0x1a7405c80970132 0x1e7c09086e300ba) (w 0x28403e87ad008a 0x30413f870700fe 0x400d828b0de6 0xed204cc05b0f52))) (q (q (w 0xddc1ff83b30c0e 0x5c00884450a0a 0x21404c40d18036 0x216060807d0f5a) (w 0x177c04cc5d50c75 0xddc1d983b70ab2 0x135426887c10212 0x14a400b8011099e)) (q (w 0x108403e84870f5a 0x29c37981050e46 0x1c04059876712ea 0x21439b85f50eda) (w 0x1b8c02d87a90182 0x1114542850481ef 0x484082872301ee 0x1cd405386f3090e)))))) (q (q (q (q (q (w 0x1dbc4ba8701132e 0x17d43b3876d0eca 0x108405980850e6e 0x4403e87ad0182) (w 0x1b8c022879f002e 0x1e9203ec05b0f52 0x5fc238852d00ee 0x110c39180bd0146)) (q (w 0x25d4294837706fe 0x1dbc35086bb0ece 0x240c3b2899707de 0x1b8c02d87a90eda) (w 0x40419c80b50f5a 0x8b4162879f0666 0x6c02280b10552 0x2840918013002a))) (q (q (w 0x1cdc2fa87710cde 0x554049824c80ef 0xbd403b892d0892 0x1e7c05080010666) (w 0x1d944cb805b0f52 0x1cdc2fa87710cde 0x2c4154822d058a 0x4c00a801b008a)) (q (w 0xd7429240778246 0xcc40f8817b0cfa 0x23541268ad105ea 0x5540ae8093012e) (w 0x1e34003892d0892 0x28400081230f22 0x1d9c4ba80450f3e 0x265c1f787710cde)))) (q (q (q (w 0x17d43b689030eca 0x216371805b0f52 0x11c43d2802f083d 0xdfc04bc7230146) (w 0x46408e808506ee 0xaa411682c500ee 0x48c00980150162 0x1143cf85290036)) (q (w 0x1cdc03e805b0f52 0x1f5a03bc0b50f5a 0x1f4053807580ea 0x1db435d876712ea) (w 0x25a042c7370bea 0x1dc22289b906ee 0x2d43d680850de6 0x1cdc2fa8765132e))) (q (q (w 0x1f402d87a90a52 0x1664270864280ef 0x133c26a852b0f82 0x1c8c05c80d10886) (w 0x1d1c3d681050242 0x1a7437e871d0e5e 0x1fc20f805d005e 0x1143cf80a10842)) (q (w 0x1f402d87a90dc6 0xa2c379827f0e0e 0x1d4000801b00ee 0x3fc027402f80fa) (w 0x19845a683ef1372 0xc0b386b10d6a 0x7543aa82d11692 0x1e841bf892d0a56))))) (q (q (q (q (w 0x10dc5a287a908e2 0x1e443c6800713f6 0x1143cf80a10462 0x1c1c14386f302f2) (w 0x240c3b386c704f6 0x17d43b289970eda 0x6c01782890e6e 0x30c49640038002)) (q (w 0x48c3d4826b06fe 0xb4455582f50142 0x17d43b8866f0eaa 0xa1c37982890e6e) (w 0x9ec38380030f5a 0x1e7c000801b005e 0x116a027c7a1008a 0x2a4274805b86e2))) (q (q (w 0x14a4027845100b2 0xb4455582f50836 0x17d43b8866f0eaa 0xa1c37982890e6e) (w 0x9ec38380030f5a 0x1e7c000801b005e 0x13a422a404f808a 0x4228845f0152)) (q (w 0xb4455582f50836 0x1eb43b8866f0eaa 0x1f0202ec79f0e0e 0x141426784d50c86) (w 0xddc2cc83b507fe 0x5540c7892d0a5a 0x48c00b8011049a 0x1cd43b689030142)))) (q (q (q (w 0xa2439b85f50ede 0x1bcc022879f0242 0x6c000802f050e 0x13c02e87a904d6) (w 0x1d541688aab05ea 0xa1c37980450f3e 0x1dc4337827b0e0e 0xbc14487370bea)) (q (w 0xc3d680010036 0x264c3aa40038596 0x1bcc00187a50142 0x1e7c1448737050e) (w 0xbc13d8707008a 0x148a001c0010036 0x1d9c4ba81490c52 0x1cdc14086e30bfe))) (q (q (w 0x28400d8001050a 0x1b1c10d87750eaa 0x1b8c0a485ff0ece 0x1dd414282810e6e) (w 0x46000801b0142 0x2d5416680d51605 0x1abc35f831d130a 0x184c30b86190f82)) (q (w 0xca417980010246 0x1c9c0218041042a 0x42c05640178c2a 0x4400b8754805f) (w 0x5e16b89548023 0x51c3aa858d0a45 0x1b8c2ff876712ea 0x1e6413f873704f6))))))))) (q (q (q (q (q (q (q (q (w 0x28400d80010022 0x1c8c0aa89a8808b 0x141a027caa90306 0x104c3d68121012a) (w 0x1ebc2a285e707fe 0x1cd413c879f0006 0x9fc39b85ff0ede 0x6c00080110f32)) (q (w 0xabc081405d8142 0x8b417785f10aea 0x1e84016818502aa 0x16b402781eb00ba) (w 0x148c2be85870f6e 0x10c0208013002a 0x1db435d89750246 0x1c9c28d8765132e))) (q (q (w 0x1b8c2ff87670c2a 0x28413f873704f6 0x4008879904f2 0xc3d787550036) (w 0x17c420d8240809f 0x1854393851b0246 0x1cda03ac0030f5e 0x443cc827f01b2)) (q (w 0x1f5a03bc01b0002 0x13c28f807700ea 0x4fc32140758eaa 0x1f0435f87ad063a) (w 0x18b43098619012a 0x16b403a80778002 0xc3d781f70f6e 0x1d9c3bb86150e4e)))) (q (q (q (w 0x1cdc13d86e30bfe 0x9e43cf80a104fe 0x6c00080110f32 0x76c02e40758eaa) (w 0x161c3db85ad0a8a 0x9ec13c80430afa 0x400d80110f32 0x17600187af0a36)) (q (w 0x1de03b86130249 0xb45708173073d 0x17433e87a10e16 0x1dc2c3858b0a3e) (w 0x13c03a8b570f8e 0x1e4400386150e4e 0x9e43cf80030f5e 0x1db438087670eee))) (q (q (w 0x1b8c2ff87710cde 0x1e6413f873704f6 0x28400d80010022 0x545b28755008a) (w 0x443cc81230026 0x24c267844a800f 0x9343d4864306ee 0x29428d85b70a82)) (q (w 0x28bc0c1872702aa 0xc3d7812303ee 0x265c3b686bb12ea 0x271c35f831d0eca) (w 0x2842ff87670d8e 0xa0c3cf828b0e6e 0x1c1c14386e30292 0x6c003879504fa))))) (q (q (q (q (w 0xc741b140118002 0x4a429140138002 0x2614557810f0026 0x190c3aa82f316aa) (w 0xc7400887b70b62 0x1ebc09180430082 0x271c35f89750006 0x2842ff87670d8e)) (q (w 0xa0c3cf828b0e6e 0x1c1c14386e30292 0x6c003879504fa 0x2e2000c93b0002) (w 0xa0412540038136 0x51c09e88e8800f 0x14b2009c5230023 0x19f200ac15d03a2))) (q (q (w 0x2b4446a81830362 0x11241f584468037 0x4c00a801a8083 0xd7c47340118022) (w 0xb44316401386ce 0x10e26a84fe8037 0x11626c83010c61 0x13e0fb8b390de5)) (q (w 0x17628d85b70a81 0x69a03ac25712a9 0x9d44d640778372 0x17bc2308a7280fb) (w 0x11e406340858002 0x25e1ef836e812b 0x132050c253060d 0x454f404d8002)))) (q (q (q (w 0x2960008a728147 0xa2053c0010f99 0x401340298002 0x1560008054804f) (w 0x142012c0010049 0x42bd40518002 0x2c600087ea8153 0x1112000c00100a5)) (q (w 0x52c00b405386a2 0x2ce0fa8686802f 0x227a05ac3ad06d9 0x26c40a40bd91ee) (w 0x2f411a823702be 0x47c2598500817b 0x101425780428183 0x30e12882348087))) (q (q (w 0x2040608779084d 0x3641e6801281a3 0xb4400d88f112aa 0x1b1c3bb893f04d2) (w 0x3de28d80a681b3 0x144207fc58b13c5 0x132080c41308e2 0xba402641038392)) (q (w 0x3c4081410585ce 0x91a078c22b044e 0x2e22081c24902b6 0x2bd2084c93f0962) (w 0x235c342813d0ce6 0x1aec296837f152e 0x8d407e876d1206 0x238411c809d0136)))))) (q (q (q (q (q (w 0xa2430541178eca 0x1f2208ec5510233 0x1792091c149136a 0xe541dc4125840a) (w 0x4ae04484388253 0x18c209ac0af0199 0x26da09bc3050b46 0x1c34205413d8962)) (q (w 0x25520a3c0db027f 0x24bc2fa415785b2 0x56e5ad877a82b3 0x2ca0b3c1750495) (w 0x1d4433d40b383de 0x5ae33181fa82d3 0x2c1206ec0dd0665 0x5240ac416f84ce))) (q (q (w 0xf4c1e7850682e7 0x2b8428f89e882f7 0x1ae437f875f0312 0x101c28287310e66) (w 0xb4138812103ee 0x1d9c0a4892882fb 0x1934187863c82ff 0xe143e141818b5e)) (q (w 0x83c2f841858d0a 0x2862c380a0830f 0xb7a0c6c41d1265 0x192455d418f878a) (w 0x6864b1874e833f 0x2c620d8c2930455 0xc7412241d18b42 0x9a405f41d78422)))) (q (q (q (w 0x76e08d89d8817f 0x22920f1c2510435 0x25fa0f3c8cb0b2a 0x146c39341ef8f8a) (w 0x7ee1fb837083e3 0x27da112c21116a9 0x9b451e423384aa 0x8fe01088d6847b)) (q (w 0x422006c00d0025 0x16145b440138016 0x20540b788748213 0x9ae5ad882e8487) (w 0x9c601380250499 0xb442c3826514c1 0x9e643888a31056 0x26e2140c11103d1))) (q (q (w 0xdfc1b28407164a 0xaa62de863c8507 0xab603f826706b5 0x90e42082431151) (w 0xabe12d82f71625 0x1f1431f82810c75 0xace02384cc8503 0x297a163c6151085)) (q (w 0x1d8429642cb86ca 0x202c40f815f13fe 0xa1414e829b1072 0xb7e3098848859b) (w 0x114a178c3650dc1 0xb7c42342fd88ce 0xc062d9863a85bf 0x1ddc16a80dd0c59))))) (q (q (q (q (w 0x3763b8866f0ece 0xb4e16981f50661 0xb02181c3ef1471 0x1704321430581a6) (w 0x10243b0844a860f 0x7840d3430986fe 0x16bc2bb863d0623 0x7d60fa8b228633)) (q (w 0xc6e46186131189 0x1d54196c6130e55 0xcee26284a2866b 0xd063188a130a59) (w 0xcac06f86850db9 0x87c1f680fd035e 0x8e400a81830436 0x1b3c296852f046a))) (q (q (w 0x1d0c48c88e10d7a 0x57c0a485250e72 0x1064047418384a6 0x4fa0d7c0ab08aa) (w 0x8ba09fc4ff1656 0x4120e3c1c9038e 0x13b453241058f8a 0x10ea0e4c7c509d6)) (q (w 0x13210fc41908c6 0xcae3e284c7098a 0xd0e01380290a7d 0x52c29181b70435) (w 0x1363e2804c836f 0xca0f4c7c503d1 0x1f1401b40338f8a 0x28e3e280a2806f)))) (q (q (q (w 0x3c2054c7c50151 0xae418840f18f8a 0x93414387e6868b 0xa1e18e81d70c86) (w 0xd5e17282e30099 0x29ba1adc1f71671 0x21da1aec4770a9e 0x21321b0c81704ea)) (q (w 0x20321b1c27504c6 0xd8e1b1881104ba 0x267c4d084830ab5 0x34c1e0804c86d3) (w 0x106c4d8836d893a 0xdb61b6849e86ef 0xbae17682eb0099 0xdee2f085d90395))) (q (q (w 0xb721bec2570bf5 0x12cc25782ad0296 0x26c50c82330962 0xc8c122414b91ea) (w 0x6fc035417182e2 0x8ce30a888880d7 0x6740cd81bf0415 0x83413d8a76833b)) (q (w 0xab61688332837f 0xb7621d87d30119 0xc8e517857f16b1 0x190a10fc089043d) (w 0x248410e43338b6e 0xe1c07e89228703 0x45c11c8235152e 0x14b41f6876511c2))))))) (q (q (q (q (q (q (w 0x45e0af876d1206 0x14b21c3c5871215 0x2ba1c4c15d0b4e 0x41418240af8216) (w 0x1341e080a8860b 0xe2e46c82348153 0x231a1c6c6190d7d 0x1d0a1c7c8bd0c2a)) (q (w 0x22fa1adc35b0cde 0x23a1c8c8cb0c36 0xe56113822d0526 0x226a1cdc4b11285) (w 0x23021d1c8b1095a 0xe461c886130c2a 0xeee45a837f1115 0x22e442480a110b9))) (q (q (w 0xf1640387f3106e 0x232c45284d5115d 0x216c0c188468793 0x1fbc40288b7106a) (w 0xf46168896e879b 0x2d9a1efc64b0a21 0x524418428f851e 0xf9e29287f51086)) (q (w 0x2421f6c9b91141 0x24606580cd01d6 0x223a1f8c3ad0871 0xfce45388b91312) (w 0x22fa1fac0e701ad 0xfde433886b0c46 0x230a1b1c3630bed 0xff63f888bf0afe)))) (q (q (q (w 0x45608a810d1361 0xdd2202c44d0725 0x232a1bac3ab07b2 0x9422b440992fa) (w 0x103e46688ce881b 0x103c42c825110f5 0x105e0af88ea881f 0x22ca20cc0a50161)) (q (w 0x107e44483ed87da 0x10961d583d900d9 0x21a2214c2930451 0xe941c944378c32) (w 0x10fe4bb8ae0874b 0x115a220c20d0455 0x112609580ab0052 0x1d52225c0551561))) (q (q (w 0xe6c39b444d9566 0xe6e3aa87d70fbe 0x127219ec33f0679 0x2d043ba433f8896) (w 0x22c379804d1672 0x1b8c0a487070256 0x142f4855303d6 0x25d433785210b0e)) (q (w 0x5642fa87670ee2 0x2e4c35f444b8fbe 0x17ac15c8578889f 0x128a228c49d0942) (w 0x15cc2bb85eb0572 0x153c2a485c488c7 0x118c31c833488cb 0x113c22689b308a2))))) (q (q (q (q (w 0x4e41bd800488a3 0x11a65a185250b0e 0x1f7c0988135009d 0x191c30180050dc6) (w 0x17f439b89990aaa 0x1d0c47e866f0eda 0x28a42b6863b08d2 0xc7418787630eea)) (q (w 0x106c24e82f506aa 0xddc0d180470046 0x941d68459056e 0x26c415887550052) (w 0xcb4226844f022a 0x106c24e8b370eaa 0xf1446242b188a2 0xbd42258438856f))) (q (q (w 0x19bc02743c58eaa 0x148438387430256 0x1437185870142 0xf1439b854f0aaa) (w 0x54c3ef82f50eaa 0x1741d686f10032 0x7bc21283c1166e 0x1d8c3ba8463074a)) (q (w 0x18e427384eb09ba 0xd5418e830f0c6e 0xac420d82ab089a 0xcd42288115089e) (w 0x176082822c809f 0x45644c8943118d 0x7be39385811375 0x1102158c7550392)))) (q (q (q (w 0x3d411643a584f6 0x130c02643c581e6 0x98613088e4884b 0x2d203ec07d0de5) (w 0x250c3eb40b5885a 0x112e1cb804e8883 0x2a8a02ec20f00b9 0x31c03e445189ce)) (q (w 0x1c1c3aa873705a2 0xbd43ba87df004a 0x28b4002407d861e 0x1f602e807c88d3) (w 0xb0415380af0129 0x714107814d0452 0xf4439b40af8372 0x1d543b182550242))) (q (q (w 0x1bcc3ba87df0e0e 0x2bc0a88193019e 0xdbc1d7845100fa 0x2d41ee82f51642) (w 0x4c418e832b0866 0x113c18784c70642 0x1f6027844b097e 0x139c22881e90c75)) (q (w 0x1f603e8334815f 0x2920f4c55306dd 0x28b446540a58836 0x185445d43d1918a) (w 0x11ae2a7836e8897 0x10320a8c20f02a1 0xd6c379440d8836 0x1404a85870a42)))))) (q (q (q (q (q (w 0x943aa87750dc6 0xc3c19081310fbe 0xebc2aa833505ea 0xdbc25f84c70866) (w 0x11ac227835506e6 0x13e02783dd00fa 0x192c28884bf072d 0x524423407d89ba)) (q (w 0xdbc1ee849c86b7 0x98c4934489966e 0x2174204881d11fa 0x1e0c06544099192) (w 0x103c41c40cf819e 0x14cc126440f919a 0x62c12544af8be2 0x12bc2ae827b074a))) (q (q (w 0x43e08783f4874b 0x223225dc025048d 0x130e45288b71372 0x218443189b910c9) (w 0x1d944cb84c30c32 0xbdc47244c98bea 0x1b8c35f87370ec6 0x18f217bc6f10eea)) (q (w 0x16b450444cb8c9a 0x128a268cb370aba 0xe3a087c49d021e 0x7f41a3438f9376) (w 0xff41aa838e89b3 0xad431980a6871f 0x4c2053c3330a36 0xa6604a80cb0532)))) (q (q (q (w 0x25d415ac4690ea9 0x2d0a199c5f50ece 0xa3411544698b0e 0x138625888a889bf) (w 0x138e42e89ff1039 0x3864d280e11285 0x13a644e84b11121 0xbda277cabd0ff9)) (q (w 0x16bc32042f7849e 0x13ce013824a89e3 0x13ee106827b044d 0x1e0128027000d) (w 0x42e089810b0941 0x44e01380250495 0x22fc45584ad112d 0x11d623a812a89fb))) (q (q (w 0x127207ec0fd11a9 0x2232284c41d09b6 0x229446188af1346 0xfec1b8450d916e) (w 0x29b21fdc451150e 0x191c574445182be 0x138627088b68a1f 0x146646184b11159)) (q (w 0x2252274c4e91149 0x15b42f844e189c2 0x2b608580ac8a37 0x42e203843f0a41) (w 0xf7a054c5af0151 0x9fc25d43df89ba 0x32c03989a4887f 0xa4c01287370fae))))) (q (q (q (q (w 0x144406a864f00d2 0xcd426e84a10a26 0x1241ba83550ab2 0x26cc10483af06e6) (w 0xf7c19a40cb889e 0x1cda065c3750196 0x27f43b243338666 0xd54065839a875f)) (q (w 0x13c053838e8197 0xcd410480cb0a8a 0x12ee28783348197 0x1f7c2c389490959) (w 0x14463eb80050eaa 0x144e3ef84b1112d 0x32c2a784bb0a21 0x32e02783550412))) (q (q (w 0x822105c20b032d 0x32e1cb80cb075a 0x68c19a84dd067d 0xdac082804d057a) (w 0x22c20d820f0aae 0xaf40d183908a3f 0xdac1ef8105009a 0x147c045820f0756)) (q (w 0x44a1d5c41b0872 0x29d404d876304f6 0x1c8c37986f10f0a 0x122428484cf0e6e) (w 0x4ac1d58b370aba 0x186c204427b8836 0x9419f84af09ba 0x13415e81a30e4e)))) (q (q (q (w 0x83c1aa836b020a 0x106c21c808b0256 0x137419a427b84f6 0x32c20d827b0912) (w 0xcca13dc04f089e 0x7bc3aa43ab86aa 0xaf40d184098e6e 0x83c257c105009a)) (q (w 0x26c14387628a3f 0xfec2d7878514ea 0xa1e3788723004e 0x25d43fa8727065a) (w 0x1d5437985f50ece 0x12742ae84cf0e6e 0xeac28f83d706d6 0x113c107804f06aa))) (q (q (w 0x106c21c808b0256 0xdac257451f8196 0x7ba257c20f06aa 0x15422484f5014e) (w 0x157c0df87370eaa 0x122459b8b1d06aa 0x13c227851f095e 0x106c21c808b04f6)) (q (w 0x134420441bf8196 0x147c25781bf0a8e 0x13c1aa84390116 0x6fe22780cb0836) (w 0x1e140f7c3af0be9 0xe9439b86f30ec6 0x13c23a845d015a 0x12242678b37041e)))))))) (q (q (q (q (q (w 0x6fc1d6844f0862 0x1da2056c0cb0836 0x14843ba86f30c4e 0x4e44ba84df0362) (w 0x1f7c2fa81590ece 0x157410787370eaa 0xb84147427b899e 0x23cc226428f841e)) (q (w 0x10c424480ad04f6 0x83c1aa81bf075a 0x2b622780cb0836 0x6fe056804f0975) (w 0xaf42f881a30a39 0x83c1b58105009a 0x1544371427b8116 0x240c23489df000a))) (q (q (w 0x202438e872112ea 0x1bcc3c2876306fe 0x10fc39187550de2 0x4ac10783fb0be2) (w 0x115a1d2c4cf0836 0x13941b8843f16a2 0x122419d83a50162 0x13c13d8b3706de)) (q (w 0x6fc22780ad041e 0x32c20d84390256 0x1bcc2c3810a84f7 0x1b8c39187550fbe) (w 0x15242a1854b000a 0x2b41aa812b04f6 0x42e0df80cb0836 0xdfc2cc85870dc1)))) (q (q (q (w 0x1544378863d000a 0x1d543c280b10a96 0x8ac025814f0e46 0x1804303836f0912) (w 0x42c1d6843108c2 0x13c1aa80ad037e 0x32c20d844f041e 0x414546805c815b)) (q (w 0x2b41ee84330656 0x113c027820f0196 0x2c632b8aa4815b 0xe6a065c9590f45) (w 0xeb41ba835500fa 0x20d203ec41b0412 0x1f419a410b86b6 0x5cc371407d8756))) (q (q (w 0x8220b9c7370e0e 0x2840c141bf8a92 0x14371824d0ec6 0x9400c81530de2) (w 0x153c2aa8707004e 0x106c03e81bf0412 0x2b402783550bde 0x1caa03ec44f0556)) (q (w 0xd540b941838c36 0x21540a48074837f 0x82645e88431062 0x56429085810215) (w 0xe3c2a381be84f7 0x13c05341bf815a 0x6fe0df8335014f 0x93c12b824b0ec5))))) (q (q (q (w 0xac2125c025004e 0x1f419f800106aa 0x17a20c1c7270306 0x5fc56a412d825a) (w 0x5fe39b87070dc6 0x175c0e542e385c6 0xb8c15e899102a2 0x6fc02783550ab2)) (q (w 0x113c03e836d0346 0xad20a8c0ad0306 0x1c1c39b824b1272 0x12741eb815103d2) (w 0x1f4056804f06aa 0x16bc265817e82a3 0x2b40278355066a 0x2a4196417f8306))) (q (q (w 0xe74200890685c7 0xdfc53a8b2d125a 0x139c26e87850fbe 0x9343b186130e56) (w 0x1c044cb82e30bda 0x92c2fb876d0eca 0x54c37887230eaa 0x1c1c01380250f16)) (w 0x154c024804b0e6e 0x13c1aa817f03d2 0x133c0c181bf015a 0xa8c3ab02a2))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,175),(1,84628017358724685541613588),(2,1966192),(3,106115624263849),(4,145140366901257),(6,210470662604424519479910858758),(7,11953868503918762827842),(8,2194800032385321308686015562851482927395126465505192361988),(9,8458074319052155222713139302891526),(10,108209781791902498289950756),(11,563016477633323053),(12,7),(13,14020088505352482988085),(14,22951944199),(17,137),(18,151),(19,167),(20,199),(23,117658147291287),(24,12396644407632502292552),(25,13423018121),(27,11275534473),(28,13423149193),(29,12080996517),(30,1148550412104114359),(31,15089778950057228369924),(32,188022327468054),(33,106390158108042179646234701),(34,14093884489945752018975),(38,13691617436),(39,1062977619862528191),(40,159),(41,1540282755446251587),(42,207),(45,69521425950599287018160278),(46,918837140468826260),(51,6936804533563573993620),(52,864779649745649816),(53,1080961229026295973),(54,1008921229322191048),(55,1540282755445858323),(56,195725150224425),(58,544968543952085028),(59,102266259726501),(61,11363757330148387692569),(62,1062977619862642885),(65,10182836931263069331474),(66,136903627808947),(70,98966516727957),(71,116558702772373),(72,65289816507438526035574920),(74,64382716206256697879199880),(75,15906439365),(76,9445881516151059235025),(80,2535581006037317224051904484605958),(81,132507057873052),(82,120411020517589),(83,77077728922109421836525765),(84,77077913389546309835653276),(85,100066162573463),(86,1062977619862528181),(87,77380661281220939132428446),(88,41210956487186993291531205094705529025),(89,18776927656597554358921924727409786884),(90,128107937472709),(91,1148550412104376539),(94,767592345487454656394670039081),(95,563016478237302820),(96,12986944728738130567197),(97,11437274093764252966950),(101,116556353175557),(103,65289890294415920385392776),(104,29319919527918514207105053),(108,69288544881098494271066355064664801284),(110,113945870671121725149085725),(112,66526158290973),(113,102770500966292360578662429),(120,8744675526429528965284),(123,15973834983),(125,12986944727638753140767),(126,118477608298061224646672390),(127,195721458982985),(128,77380144799411771899814089),(129,8486331036855090610326),(130,112162871140533),(132,195720250826797),(133,98967321804837),(135,8117553796212875280533),(137,12752191671),(138,1117009264142680132),(139,513162924587730232592473645744402760515588),(140,1153058409375260841),(142,1153058409979240617),(145,486424497843773481),(146,77380144857966264442167465),(147,911217564834510601242796285999),(148,574473699433001613256558190728),(149,8117540287063797440665),(150,5192893617573557248950511798157480),(151,1008894837821505688),(152,1008911880453079196),(153,77380661272200542113988760),(154,534854781291855223646099546248),(155,14093884491595489140783),(157,1148554810352263384),(158,563009333559468105),(159,32154284995056160575826414059606857065925531795460),(163,18610835009308336381578962550992797700),(165,28137028754992854021715447471507095321112356192260),(167,11544101029),(168,9150648038179867418821),(169,17),(171,4612230984772182376477),(172,8120729636),(173,209464213282857),(179,69520245219352135603650710),(180,13540252447865626034180),(181,2271818057305997054198241195851780),(183,4612122914324849532953),(184,9408879910273146044591),(185,136351522816068),(186,126455515512999),(187,126456052433063),(189,1585326998728319008),(190,34155733495842075348115481),(192,1148550411902787771),(194,529536189515128430142486870003925446164486),(195,124258908332213),(198,1148538315932745878),(199,2515206976177037316018260806860804),(206,594281343638898662748470952072),(207,1148554808472903833),(208,1616823056242884630),(214,1148548761762881719),(215,549710667369887725729822736533),(216,6678523088336269287572),(219,1603450795893104685),(221,855786745484386458),(222,8781708636061336756398),(227,1067454278904684692),(228,9408956492909703970936),(231,1148550411768807614),(232,1260143206203671173919431755035763291900133380),(233,1396146674501804054),(235,1148520721666203814),(237,16118471665027722502496899308154044420),(241,11363487116369903132708),(243,12618716978378751877142),(247,544987237797257241),(248,15504007274),(250,1657386792661819437),(252,11215908654132681343016),(253,126457461932231),(259,1080987069898670284),(260,74962034712087604405026876),(261,4868253729468494431695550314479752),(271,968391031027835033),(272,1387190602873348137),(274,1148521271623344298),(281,128656283246664),(286,66527701671977),(287,2089303612203088261587729672962052),(288,1785981),(289,569520125001533801496048353365),(304,544992183921860649),(309,15533194430343963000885),(312,12752183474),(315,819747501359702073),(316,72543445248124793991643189),(317,13134892520781225222212),(320,1153061707239186583),(321,34155954870293305093693513),(323,190835670258985638722791897598971273755394768800301081),(327,959372836052836505),(332,304928894237698004548296326711805285138568),(340,1153061708111528111),(342,96718677547956825762471968),(343,96718677692073663307112473),(344,77078171639458092874580036),(345,1008927826794610861),(346,23892721732),(347,5152326320066331323638861588832314),(355,128654941069364),(356,37783101291024319775170601),(357,4058770141606545367113),(358,5050797892083890572844701569441844),(361,96718677764131257546375213),(365,1541621604640814286542195166150660),(366,7969952822025031942296),(367,17047126068),(373,112163139592373),(376,4058770141606411051078),(379,74961887183174310678675624),(382,9187491980683735875782),(384,1153061708514443471),(385,3992298948324603526429094063671519691820548100),(386,66196215737755668879589533),(387,1148544913472209071),(388,34156102471267492534231062),(392,105015844110507),(396,633902378027508755604476215468),(397,17047617648),(401,4169459615445604016169),(405,121510733455532),(406,2080893),(407,933440945834301436510985527359),(409,16644964420),(410,254),(413,8080633286467893411994),(414,68010268698602296349024441),(415,8634076146574324023493),(416,4685968447312394436646),(417,15973810407),(418,105014904578203),(420,186922681638989),(425,1932084926770348099),(427,112163139592379),(430,1148554810352115913),(432,8633941001195530043449),(433,1693459025222631545),(436,77380440014875341092094105),(438,71032583247640519694049452),(439,13691846853),(440,126457663258823),(441,14228750533),(443,71032583247640519895376044),(444,1148550412104376542),(445,77682376290325531360313508),(446,206716306645045),(448,544968544019193876),(451,68727597834276),(452,1612347497383321641),(453,421967250374600801396880600072947041959940),(454,1523837),(456,2081002),(457,117661570236615),(458,64080005230596461482508444),(459,14832795845),(465,102768066622155797522522180),(468,72846562344929316084162736),(469,16644964549),(477,8855473093253559672903),(482,995395035397914781),(484,1144037465016729695),(486,69519950053424308047872058),(488,1603421121427783748),(495,77077913344507015027425488),(499,13135135721761327259716),(502,103371791689222859661230153),(503,1612476689999913039),(504,70428046519326764470673556),(505,108208232837444331050614822),(506,102265185853589),(507,1917114),(510,16108044397),(513,2292152470062705267505270049783812),(514,1004422027741298887),(517,12396716465226540220488),(518,986407080080089286),(519,9150449851756031451193),(522,1121502422638174372),(523,13208377722364716572713),(524,1144037465621463250),(527,103371791689222865969561694),(530,1013431426891743404),(532,6936791021115222990996),(533,1153058408301404313),(539,131953878605936),(544,116556353470532),(549,131957099831408),(550,234),(551,186),(552,11437445232199628939305),(561,589330793994158900944882360507),(562,76775977100566077822804142),(565,1121528814004437189),(570,8302025742199402438809),(576,1148554809278374072),(580,999919527893991621),(588,990912328840544404),(596,36573585004460896585949213),(597,1121523315305283753),(598,1531292599292960836),(609,12618608891992795480158),(612,8486466154190297047134),(620,77378373754336014710988969),(624,1035951073825439837),(625,103372529342778942411227223),(628,1008923978503004246),(631,193529079644177),(632,9445881516151193452734),(633,104465954168982),(637,846777347407683748),(638,12544839935594830053444),(644,1013430877136019658),(645,93090719587568061665157156),(646,812161209806897535968399556676),(647,1148554809278423230),(648,131956429455428),(649,8634085149369223168093),(652,1080987063388184661),(653,1076489517652336818),(713,16108069098),(715,1148554809076883643),(766,206716306726967),(814,14351864145614343290884),(815,59379332710420),(818,14794631044877875544068),(819,229254349103177),(822,3514709),(823,3547457),(824,29319919527919613718749209),(829,14315015698961427202052),(830,14499483139698522718212),(833,3514711),(834,14351918195407746891782),(835,1582216129875072045039775274549252),(838,3547417),(845,2547993),(848,3514649),(853,1531277205324603421),(860,3449129),(861,3481897),(862,3547433),(863,1523770),(867,3416373),(868,3449141),(871,3547445),(872,195720251088973),(874,3449143),(881,1376296),(882,2629943),(887,128658297209010),(888,1884262),(889,1245208),(890,1703910595355922394420617379184644),(896,3481929),(898,3187019),(899,1474612),(904,195720317935657),(905,3449173),(911,3449175),(913,1638472),(915,1917034),(918,2892119),(922,3514721),(923,2031736),(925,66527701696548),(926,3449189),(927,50583239688228),(930,3023207),(932,1896075923175432265),(933,495452590168531014),(938,124),(940,1616854396015837264),(943,3481969),(945,1490998),(948,4464548966684787482649),(949,15532721495754548740121),(953,70730351792736862132076698),(954,1572928),(955,3416445),(962,1753174),(965,5),(981,195721458720809),(997,828761849185239188),(1001,972894631594852509),(1002,819747501359243321),(1003,1736788),(1006,1544765462204956694),(1007,1835104),(1009,3468379729814993813526),(1011,122609909039255),(1028,12617996332615760011289),(1075,15704998013),(1126,864790092622274615),(1128,7969952822025031950489),(1129,1715904447135522836),(1130,14462598659850004201478),(1132,2089281327771555914135819929124868),(1133,869299194237984922),(1134,309517654397557389162696843296),(1135,2809977),(1136,3383607),(1138,4464575970687949660201),(1140,1541626551262151142884897198227460),(1142,17047486560),(1143,3800452668132514504777),(1144,1531274456545533971),(1146,28413151353713248679927833),(1148,186923151433801),(1149,11437373172956122243097),(1150,3481957),(1151,1148548761293119647),(1152,186926976696405),(1153,3481959),(1154,2941239),(1155,2089303614319446410256819423412228),(1157,8121057316),(1158,8191345281054270775475),(1159,15705309280),(1160,1148554810352320734),(1161,1121518367436087446),(1163,195718774595620),(1164,3383655),(1170,1121528813937238197),(1176,8120631301),(1178,3023129),(1179,4464621033075992297528),(1182,1121515067961417897),(1183,3416405),(1184,414377900331573318),(1185,66526628192324),(1186,8006855319020033523863),(1187,3394583746320766631961),(1191,66524144902149),(1192,544986138151518264),(1193,1013431976647631002),(1195,77380144655277889508679840),(1199,1531292599292960773),(1200,1153058409375342761),(1202,1121500773102297238),(1203,233653133688870),(1204,869297544769233046),(1205,195721459277860),(1209,3088665),(1210,3416421),(1216,2213861519563484766213),(1217,1153061707843354831),(1218,1148521271623344282),(1219,1612358493171146790),(1222,696325),(1223,382846105064603668),(1224,71939794188723605458084010),(1226,1612349146651091017),(1227,3383639),(1228,1148554810352296158),(1235,206716306726965),(1237,1153061707239137463),(1239,126458804224199),(1240,999920078253891738),(1244,1540287703718486089),(1245,8121057348),(1246,195720318197833),(1247,1531274456545533977),(1248,206716306628633),(1253,12986944728737795022873),(1255,96717644530285399425548319),(1257,34156213174254881401921609),(1262,12986944724889437282336),(1263,1612345296145539113),(1264,93694961046369001632358425),(1267,77378373745326066475860128),(1268,13577312604388260913200),(1272,70730351788228314702381210),(1273,1153058409979224233),(1274,140754602934383),(1276,13577312605488510672937),(1279,1540282755446136857),(1280,544986138151419924),(1282,1387139475112796180),(1288,3449191),(1291,1612349146650828841),(1292,11363577186163292930073),(1293,23892697156),(1294,126038486647647107098779684),(1296,107),(1298,1616897273345007654),(1301,1711436585461579836),(1303,1603343596931948585),(1304,1148550411903025342),(1305,495452590168531017),(1307,1540287703248609302),(1309,66526628192329),(1310,544994932298260521),(1312,1477227412391010374),(1316,1148554808674230456),(1317,124258908332215),(1318,13577312604387119996969),(1320,34155954870292205582065737),(1322,9408681751339450286230),(1325,77078171666487937311948987),(1328,486421748863377449),(1331,414377899861647401),(1332,9187564034978299257016),(1333,1153061708514156719),(1335,1148554810352271576),(1340,17047388244),(1345,123156108107928),(1347,1148548761561784510),(1351,1121523864054464665),(1353,1121506820483260569),(1354,1008928922883293336),(1356,1153061708514549950),(1360,11437373172956055117849),(1369,1917053),(1370,864790095776915513),(1371,186923486978125),(1372,195720250761257),(1374,193520556818449),(1376,1153058408301519001),(1377,1153058408100192409),(1378,1153058409979633848),(1380,8855491107651666583633),(1383,1585381974309847132),(1385,1153058409375523029),(1386,1693459025088544889),(1394,96717644530288698296041503),(1400,3394583748519991353364),(1404,31057935743269785079670584613980085083178251894788),(1406,1148541614736023739),(1417,792319407653467451461401509913),(1418,1008921229322182856),(1421,98966449619093),(1427,7379454296350136082472),(1428,990910129817329860),(1429,12986944728736788094997),(1430,1540282755446284355),(1431,13577312605487772573765),(1433,563016477834649641),(1434,66498779337643690846019736),(1435,13624737989),(1437,1121528813870317752),(1441,13135104218557390168172),(1451,96718677547953526690521113),(1453,231454445838377),(1454,12618036865012607672345),(1457,463918595072901142),(1460,195720317935661),(1461,1711436584052072493),(1462,1008928924963709084),(1469,83568722632727),(1470,67707963452205549510467740),(1474,16107151469),(1477,756664115053133877),(1481,59)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s974528 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x54419a86451531 0xaec2f8417f809e 0x28437141838af2 0x2cdc4c285550ec6) (w 0x54c00c82ab0936 0x192410586e2837f 0x1d8c31e80a10c06 0x93401d81a30ade)) (q (w 0x128c0c185ed057a 0x40118755037e 0x9c012801902a6 0x29c37880050e0e) (w 0x1f415580ad066a 0x5fc027844f02a2 0x60e2328b368077 0x1bcc21c816f0fad))) (q (q (w 0x18043018135011a 0x18fc3ef877516fa 0x116c0c1850f0b2e 0x68c15e89910422) (w 0x154014875501a6 0x9400080510046 0x127424f836d0e0e 0x113c056804f0076)) (q (w 0x1b8a01dc15100fa 0xeb42aa84390442 0x265c36789b90e46 0x161c29087390e86) (w 0x1438387550a22 0x29c27386f10f0a 0x2b41aa83350a1e 0xec162815100fa)))) (q (q (q (w 0x29e027817f099e 0x243419a851b0c85 0x13c01d80a7093a 0xee226807d089e) (w 0x1f644488df07d9 0x130a053c1050579 0x20a20a8c765132e 0x145a0bfc83f0292)) (q (w 0x60e0e5837b0bc6 0xa4415e81d9068d 0x10320dfc20f05c2 0xcac1cb41d988c2) (w 0x7a624a82c30346 0x68c19589510fad 0x1d8c2bc873704ae 0x7a42f682110e0e))) (q (q (w 0x2b424984a706aa 0x2b601d804f089e 0x12fc00082b10831 0xdcc05a849106aa) (w 0x2b601d80ad07ba 0x2b401d83dd08d5 0x1d5405086f0816b 0x640a986e3000a)) (q (w 0x15540f4c7070ec6 0x6ec107821106de 0x12541ee844f0556 0xec19580ad009e) (w 0x15241b740b5816a 0xec1ee80b50417 0x185443b40ad815a 0xf740568372816b))))) (q (q (q (q (w 0x9422c40ad8076 0x2b40e742218052 0xd541998335009e 0x83c0dc80a68497) (w 0x44c0f440a780ba 0x29c1b785550556 0x180c0e7832b0866 0xf7419a804f0c7e)) (q (w 0x113c12580ad0076 0x22f44a18896809f 0x2b62208736814f 0xec1ee804f06e5) (w 0xec1ee820a809f 0x1b8a01dc04f0496 0x1d8c378873704c2 0x7160e282f28227))) (q (q (w 0xaca0f4c27311c9 0x6ec195420b8096 0x10f4044848a8497 0x12fc21a42b1886a) (w 0x16e012805a8567 0x109215dc1fb08b5 0x8443b142c58982 0x145c1d8851485c7)) (q (w 0xcce195843c85e7 0x44a180c4eb0601 0x12c4442411385ea 0xc74089435b9102) (w 0xd6e1ad888c86e7 0xb021bac32b1361 0xdb425085ef0ad6 0x106c25f847486db)))) (q (q (q (w 0x106c045833286f7 0xdd41958b348667 0x116c1d3845486eb 0xe5e20d88d0871f) (w 0xe5a1cdc087045d 0xe6c13b439d88f2 0x2b242e5439b849e 0x10d21d2c8bb1156)) (q (w 0x12fc08043a788ba 0x14c37b800e8203 0x162c29043ad807e 0x6e40a743af86ce) (w 0x63c57288d48373 0x286c027418f8cfa 0x11c4159404f86aa 0xf041f042b38836))) (q (q (w 0x8400f852e8763 0x860d1804c803f 0xd9c08a83d30a41 0x102c28343d39132) (w 0x141c1e5852087af 0x1d9c4ba812102f6 0x820bdc76f0e6a 0x8615f82bd01a6)) (q (w 0xf8215fc11713bd 0xb021eec3c10822 0xf9429543ed892e 0x68c1f6857687f7) (w 0x1441fa43ed8656 0xf82200c9b10932 0xf04208836b098a 0x414010436b8b1e)))))) (q (q (q (q (q (w 0x22c1f84409841e 0x22e195841b0666 0xfc641d823d1045 0x140a1bbc32b06ed) (w 0x103646a840b0236 0x103220cc423027d 0x13fc33e83e50e16 0x5340e5440d8182)) (q (w 0x72e17382010346 0x108e4468a3b1131 0xc1610783050099 0x13408280f3045d) (w 0x1f5c25887de884b 0xdb407685168863 0x2262162c0d3058a 0x21821b6c88d137a))) (q (q (w 0x64c114443f8c32 0xe520c9c0f3078a 0x11c10782e7029a 0x5341078226872b) (w 0x16440e5444185ce 0xd5e1ab80208397 0x17c3fd837f0741 0x106c1d3405f80ca)) (q (w 0x12fc2848b37097e 0xe864dc872280cb 0x65e146814d032d 0x169429583eb0819) (w 0x1c2c08d83d6851b 0xe9e33d867d0d0a 0xfea1ebc4790255 0x19f4385840b07d2)))) (q (q (q (w 0x48425a84b70a0a 0x55c37a43eb8ed2 0x17a458a857687f7 0x11261088270881b) (w 0x115e01f87290979 0x18b20e3c1c70655 0x24fc3bb84270432 0x12c42fa83870ece)) (q (w 0x81c1d942198b0e 0x117623c843488b3 0x1482232c7870c61 0x1262234c523001a) (w 0x1e4006410f821e 0x1e60b0852c801b 0x168429681cd0b99 0x2da0b0c9030ebe))) (q (q (w 0x88205bc3350b5e 0x12920e6c4e708da 0x4fa110c637068a 0x2af449887ab07de) (w 0x9cc1a8811688d7 0x1bc44af84ad0032 0x1b8c1268763088a 0x1d543ba80250f0a)) (q (w 0x8840e784cf157a 0x265c39a87df039a 0x5d42fa87650ede 0x17ac1e08577034a) (w 0x16bc1e280a9099a 0x53c1078399066a 0x24fc2a980b70416 0x1044535812c834b))))) (q (q (q (q (w 0xf1410585af099a 0x53c0d2812d841e 0x154c2fa87670416 0x69a0d2c335016e) (w 0x13341e085770002 0xf120d3c20b0b5e 0xbda0e6c5ed029e 0x3cc07a806704fa)) (q (w 0xcd40d2820b034e 0xeca033c553016e 0x73c54389af090e 0x17ac1e085770442) (w 0xcd42d780a9099a 0x154c01b820b0076 0x261415340378bbe 0x12407480f5084a))) (q (q (w 0xcd40a7812d006e 0xc62074c5530416 0x133401b812d8782 0x73a01bc20b066a) (w 0x15d42b984930622 0x19c0748037039a 0x82c19a85af0aa6 0x121409a4037816e)) (q (w 0x73c54384ed16da 0x6542f481d70442 0x6c2033c1910316 0xf6c2bb80671202) (w 0x2a426685eb0782 0xa4c10584a70b5e 0x3d42144067841e 0x19e107806701e6)))) (q (q (q (w 0x89c2bb800100ed 0x133417785ed0782 0x82c14985af0152 0x65401280c480ef) (w 0x3cc07a80ef045e 0x19e149806700ee 0x73c26782870de5 0x1dd43b487de80ef)) (q (w 0xd1425284cf0de6 0x17ac1e0857700ee 0x129c2d780a9099a 0x3d40c940778416) (w 0x223203bc20f00ee 0x1dc4a18365087e 0x1d9c49f8067091a 0xcd401b855d0bea))) (q (q (w 0xde3eb80b7094e 0xc3c320849511b5 0x82c09684cc80cf 0x124c188864080ef) (w 0x255c0e685750ae6 0x19c03b80f501de 0x16bc01b820b0c9a 0x7a201bc0b7066a)) (q (w 0x1dd4371876305ea 0xb9c01082250de2 0xcd4107804b0346 0xec2ae83dd009a) (w 0x177c31e4021806e 0x1341e083b108c6 0x8203bc03b0b5e 0xdc19a80770396))))))) (q (q (q (q (q (q (w 0x265c1af83028043 0x1e14056890311c2 0x63412e876d0eca 0xa43b184310bea) (w 0x1e2c0a98775004a 0x1d543eb86f10032 0x34c204898505ea 0xcd4010804905d2)) (q (w 0x1902010c44f016e 0x13201bc31709da 0x60422740a9825a 0x8619a8021015b) (w 0x3c41168087054d 0xba40698985029e 0x163c2c880a3041e 0x2de1af82be810f))) (q (q (w 0x113a062c4e70c75 0x21e19a8021010e 0x3a63c283a10de1 0x314078c63b099e) (w 0x154c07ac5af01e7 0x17d43b28997010e 0x21e19a80210bb2 0x1b8c37888e50ec5)) (q (w 0xf431e839b05ea 0x4b62d7814f05da 0x21c096855301e1 0x3142fa8765132e) (w 0x842ec80a30b22 0x8ea010c3350b5e 0x26c0af876511c2 0x9dc37887850de6)))) (q (q (q (w 0x1d8c3718b2906c6 0x4141f682f5063a 0x113c1ce820f0812 0x157401d836b0b5e) (w 0x132043c3350042 0x238405e40f18116 0xbd43b187650dc6 0xd2c4f385f5049e)) (q (w 0x80c062812f069e 0x21c326803705d6 0xacc1ce80f1008e 0xcd42d7855d06d6) (w 0x113a043c03b0042 0x43a05ec04d0396 0x12c1e084c500ee 0xec20d8335017a))) (q (q (w 0x2f6023833280ef 0x8401d808700ee 0x2f4045809680ef 0x8403b80a30b22) (w 0x1de1b981ce8043 0x52405f4087866a 0x1d5438387750dc6 0x60419a408b8042)) (q (w 0xf4089863c821f 0xcd404585af0c9a 0x643c580d88227 0x54c38387d70eea) (w 0x17d43b387550862 0x265c07a412d8c96 0xcd409685f50eca 0x60408985530042))))) (q (q (q (q (w 0x22da07ac44f066a 0x16bc31d41139372 0x12402580a8825b 0x4b4275806c8153) (w 0xcc40ea816a829f 0x19bc4ca80ff0186 0x54c4ba890311c2 0x1dc44a782d10e46)) (q (w 0x12a43b3876d0eca 0x1c1c378805b0f0a 0x1f7c20785f50ec6 0xbd418e87750eaa) (w 0x68c2bb8a310786 0x16bc2e383770356 0x3a20b5c64b0836 0x3a62fa8765132e))) (q (q (w 0x5ac0c0c4cf09ce 0x8404581790aa6 0x3d6227833501ea 0x23a20b5c3f50931) (w 0x2cb40a18b2b00de 0x86c1c081b701fe 0x25d436389970e6a 0x1d943b7826905a2)) (q (w 0x1e2c3c287550ece 0x54c38387df0032 0x13742fa87230eea 0x22c2a9863b099e) (w 0xcd42d780f5018a 0x8142f4408b8042 0x19342d7855d029e 0x2ccc37140f5866a)))) (q (q (q (w 0x154c3aa86bf0e0e 0x2a431d84dd01ea 0x16bc045864d0042 0x22e045810f066a) (w 0x13242a98b9307e1 0x15f4010863b099e 0xcd42d785d9018a 0x28f437140a98116)) (q (w 0x1c1c07482690aa6 0x841bb84cf0eea 0x176406285910afa 0x22c05483350b5e) (w 0x1c1c218801a818b 0x1d9c3bb87750eaa 0x15f401080c50bea 0x137416240218116))) (q (q (w 0x176419a80a90042 0x22c2c880a30bb6 0xaea010c335015a 0x484001408b871e) (w 0x22ac40b88550153 0x38434340ad90ee 0x161426b852f03aa 0x130c1bf899506ca)) (q (w 0x1fbc3dd888d06da 0x22641f786d1100a 0x1eac1f540c5916e 0x21dc4558831102e) (w 0xfda074c8b30f62 0x22c25240f58042 0x4362738111021a 0x434057845f00b5)))))) (q (q (q (q (q (w 0x106c2738301039e 0x1240728772815f 0xf7c23f83010266 0x39620984dd05e6) (w 0x1074273830100b5 0x225c47c8888821b 0x4ce06b89f0821f 0x1bc43c289950e45)) (q (w 0x941c7414f8b32 0x5940ed4179883a 0x215415680ff0186 0x1ec443b88ab1112) (w 0x22fc42188010fca 0xa422d40ff9166 0x106c42d82370126 0x238433780ff0c2a))) (q (q (w 0x1d9c3b2877112ea 0xf8c0d5840f0bee 0x6ba0c5c41b00b6 0x87c0a6805d085e) (w 0x2a1c0d682f50316 0x131c2ae833511fe 0x3fa0c5c4c50656 0x288445988a107de)) (q (w 0x6b40e7840f05ea 0x64e481864b0ba6 0x28dc2908359120d 0x265c3b389750ac6) (w 0x14bc4ca85a50eca 0x22943b6890306fe 0x201445b888d10b6 0x64a0cac6150f76)))) (q (q (q (w 0x23843b6876712ea 0x1dc43378765132e 0x69605688a08327 0x216c45280a91035) (w 0x1854054c87d115e 0xa4c0d2c073034a 0x110402e84fb049e 0x1a840c9814d020a)) (q (w 0x6ac0c585f50ede 0x3d4010832b098a 0xec2e983350c96 0x22320c5c55d0bb2) (w 0x69e30a88990cce 0x1ec443b80d9112d 0x22fc42188010fca 0x185421141a7834e))) (q (q (w 0x22341b28114835f 0x43a0d8c6151132 0x17d43b3893f035e 0x62e01084a70316) (w 0x22c22981ad1289 0x17d400b81928117 0x22fc421887704d2 0x6be0ca85f68327)) (q (w 0x3540fd808b0326 0x8420d89b1093a 0x174c0d6840f0316 0x22fa045c33501ea) (w 0x15402d41938a26 0x64c0d781b7883a 0x17dc3b3808b034e 0x6b43258021081e))))) (q (q (q (q (w 0x22e19a80f50ba6 0x6de20d81b70561 0xae402d83bf0609 0x1074543849f093a) (w 0x43e0c9810e8397 0x13a430a80c5115d 0x72c08780c58362 0x25d449f8903132e)) (q (w 0xe543b3876d0eca 0x62c04581b70bea 0xec32580210aba 0xcd407a85d30bb2) (w 0x21dc16882088117 0x8f2087c8bf1086 0x216c41a8a170ac6 0x240c30a88b7108e))) (q (q (w 0x6b40878ad50eda 0x3d42e9808b0aa6 0xe3a087c3350042 0x2ae0d688ff0156) (w 0x1a8405581a50f95 0xe743b782a704ee 0xec325841b0bea 0x154c2e981ad0bb2)) (q (w 0x97405b40ab841e 0x21540c980a7016f 0x1ec443b88971062 0x240c45988010fca) (w 0xe0c08b418b8eda 0x20d412e815f0a5e 0x22dc43e88a510b6 0x18543dd87ef100a)))) (q (q (q (w 0x154c1cc85d3035a 0x62c19a876d1206 0x43c05585f502f2 0x6b404583990aa6) (w 0x174c32580f50042 0x265c20f408b866a 0x11240ca80ab8eca 0x14c2c583fa821f)) (q (w 0xf9c3d58a3d0292 0x20043d888311142 0x2ad44ba88bf1086 0xb3c5958222832b) (w 0x14c00786f7007e 0x42411e81590b06 0x211c45288350216 0x1eec402887d115e))) (q (q (w 0x2ad427384cf0c2a 0x154c0ca83990842 0x265c39a810f0732 0x1d943b789750d8e) (w 0x8421085f50ece 0x139c267864b01ea 0x14e19a808b0c6e 0xd6c27486150225)) (q (w 0x265c3b3807d034e 0x362087c5f50eca 0x1ec443b88970326 0x36645f88430fca) (w 0x281408483ef0831 0x22941e9883504f6 0x21f444c88af108e 0x36430a87bb116e)))))))) (q (q (q (q (q (q (q (w 0x43c1cc8553156a 0x240c4cb873509de 0x1d943b789750d8e 0x14c2fa87670eda) (w 0x133c32580210b8e 0x14e19a808b09ce 0x1bba087c4950495 0x1f2089c20f0836)) (q (w 0x240c3b38975018a 0x17d43b289970eda 0x9cc235842682b3 0x20c44508193075e) (w 0x22fc43b88ab112e 0x1d9c49f89751166 0x1d944cb876d1206 0x6962fa876f0e6a))) (q (q (w 0x2ae433e80fd031d 0x111c139838907de 0x22941e988350182 0x22dc43e8899115e) (w 0x69430a87bb0fde 0x13bc0ac83990aa6 0x240c4cb87350cde 0x1d943b7877112ea)) (q (w 0x44c2fa87670eda 0x133c2738053042a 0x171c19a864b0116 0x14e07a82ab0042) (w 0xbd405584d301fd 0x166400b8641035a 0x2224450899504d2 0x22fc42188771156)))) (q (q (q (w 0x240c3b389751166 0x19bc3b288e10eda 0x6ba00bc5f50ee2 0x26541348599035a) (w 0x21f44468847114a 0x5c30a808b916e 0x1db448180f50042 0xcd402980af0bea)) (q (w 0x1f430a8150802f 0x842fa8017099e 0x5e19a8053015e 0x1db448189f51329) (w 0x228413485f700fb 0x22cc42188771112 0x1854481808a81fb 0x137407e85f50eda))) (q (q (w 0x2bc07a8021002e 0x3d200bc33500a6 0x5c2a9833500ee 0x133c30a819480ef) (w 0x1d944cb839900ee 0x2bc2108ad50ece 0xcd402980170aa6 0x43200bc7550042)) (q (w 0x29a03bc4e702f2 0xdfc1b28a4109f2 0x225c44488a1083e 0x18ea045c8b31156) (w 0x17d43b68903029e 0x2be19a805300ee 0xd942c280e108ad 0x21a07ec36d07a6))))) (q (q (q (q (w 0x21e07a80af0aa6 0x3ca057c31d039d 0x1db44818077029e 0x14c2fa8765132e) (w 0x3643b340f3866a 0x17d43b7873509de 0x2ae414683a681b3 0x20ac36880c10712)) (q (w 0x22743d387d910e2 0xeb207fc89f1122 0x424292811f0796 0x20fc0bf850109fe) (w 0x19f2086c86f1126 0x44385881f0212 0x13fc06d80f90816 0x1bc1af87df0a02))) (q (q (w 0x111c213894307de 0x25d400f810d0da2 0x240c35d8767127e 0x13bc3b289970eda) (w 0x32c2fa876f0e6a 0x25d407f86f1156a 0x13bc3b689030ece 0x7e2fa876f0e6a)) (q (w 0x5243eb850b02e5 0x1b1c00f87070dc6 0x36455a85f50ece 0x154c2e384dd099e) (w 0x5c04380f30732 0xcd402980770042 0xa4c03980ac802f 0x110402e84fb049e)))) (q (q (q (w 0xcac262814d05ce 0x228420d855d0562 0x19f40f68b56803f 0x102c384870b0d0a) (w 0x1dbc39a817b0a0e 0x25d43d587710cde 0x14ba043c1210ece 0x235405c815d0886)) (q (w 0x12dc24c867d00e6 0x48404384a7096a 0x205c3d584d709a6 0xe7441880e906c2) (w 0x13c00f83990aa6 0x25d448186a10e6a 0x17d43b3876d0ede 0x21dc45588a1117e))) (q (q (w 0x22cc40087e50f62 0x1dc07a80210b8e 0x7e19a8053002e 0xa4c043c0730151) (w 0x110402e84fb049e 0x131430a814d05ce 0x106c02782b10656 0x1d9c3b789750d42)) (q (w 0x21a054c55d0bea 0xa9c13b87cb0c2a 0x25d4350804f073a 0x21e2fa87670ede) (w 0x21c056c31d04e1 0x1dc00f80a90aa6 0x14c07a8017041e 0x5340c1401f866a)))))) (q (q (q (q (q (w 0x1904082804d0572 0x145c2ed85d507aa 0x354069855d00d2 0x254c0808475093a) (w 0x106c00f84dd097e 0x5c02980f5066a 0x1d9c4ba80c4803f 0x1d944cb808b1206)) (q (w 0x7c2fa876d0e02 0x8419a805300ee 0x84057818a80d3 0x7c19a85f501ea) (w 0x21e03485530732 0x171c04384cf0349 0xcd402980770042 0x1a42a98399003e))) (q (q (w 0x2a630a88a4810f 0x190417a80e3031d 0x2ae450b83ef0b32 0xf4c42d82730712) (w 0x21f444c88af106a 0x1eec3f78805116e 0x1d9c49f89750152 0x1d944cb876d1206)) (q (w 0x18542fa87710cde 0xcd405780770556 0x14c00b821501ea 0x21c0348553003e) (w 0xfbc04f86868173 0x111c06083891572 0x22bc41a83d310b6 0x1fbc45b887d1132)))) (q (q (q (w 0x185427780a90f76 0x21c05c80ad099e 0x265c39a80690aa6 0x1d943b789751206) (w 0x1dc2fa87670eda 0x14c00b801f041e 0x5a200bc33501ea 0x7542d580e10b1a)) (q (w 0x26541b289bd0a5e 0xd7c08b406986fe 0x129c0af80a70a5e 0x22242a980e51062) (w 0x265c1d783ef00d2 0x1d9412e89751206 0x22fc42a87670eda 0x21dc44b88a10bea))) (q (q (w 0x22cc40087e50f62 0x1dc01085c70c5e 0x13740578053003e 0x1a619a80f5002e) (w 0x17e3ff805f0ff1 0x1eec44c80fd1119 0x1c044ba805f0c2a 0x17d43b381b10eda)) (q (w 0x7c03b848f0aa6 0xcd400b84f700a6 0x2dc08a405f80d2 0x21f444c883510b6) (w 0x1eec3f78805116e 0x17d43b689030c2a 0x15741cc80e5094e 0x14c00f802100be))))) (q (q (q (q (w 0x3d400b84dd015e 0x2aa00bc069066a 0xfdc1878641099e 0x154c44489950b32) (w 0x17d43b689031166 0x193401080771142 0x14aa00fc335002e 0x3c1a883ef0b56)) (q (w 0x19f401f87530dee 0x8f40ab80150b16 0x210c1f3826d0292 0x240c35d87b11002) (w 0x1eac3b289970eda 0x17d43b389751062 0x126c1f0400f9166 0x80c320806701e2))) (q (q (w 0xd2c2ee85d70bc6 0xb8414788db1506 0xe641fb830f001e 0x25d4027801f0aba) (w 0x171c31785f50ece 0x22fc03b88a10842 0x8419a80170c9a 0x222403e85f4801f)) (q (w 0x228400784dd0202 0x193403b80211166 0x285a007c335002e 0x190442d80158b32) (w 0x2884007401f9356 0xfe10880ac801f 0x26ac320801510a9 0x14040a384fe802b)))) (q (q (q (w 0x20c43d58015099e 0x109c1b2855307de 0x64c27e808b075e 0x225c45088bf1156) (w 0x171c45988010f62 0x1d9c49f89750c9a 0x265c3b689030e02 0x17d43b787350eca)) (q (w 0x22dc00f8834809f 0x13a00fc64d0c2a 0x193403b80211442 0xcd407a830f001e) (w 0x264058404f802e 0x137432681b1094e 0x20c42a9888880a7 0x1db44818015132a))) (q (q (w 0x166445988a10bea 0x7a00ac64d0c82 0x154c2fa876d1206 0x3d4187801500a6) (w 0x1dc010804f09ba 0x3c19a80170c9a 0x5ac4d8400f8e6e 0x114448289de802b)) (q (w 0x37c16d401786fe 0x444066401f8366 0x17f43ba4021820e 0x15c2e1404f8ec6) (w 0x204006405380b2 0xda02bc427001b 0x1604178403780a6 0x5c42d405386fe))))))) (q (q (q (q (q (q (w 0x21ac446883510fa 0x22cc30a88b6802f 0x834012810280b3 0x4e44c7405f84fe) (w 0xd94114822700e6 0x1a650e874680cf 0x22414b847b019d 0x21e30988b880fb)) (q (w 0x100a045c6491355 0x28ac5b585a105aa 0x1dec4e789f9149a 0x9640fb86e90eba) (w 0x22442c3813c8133 0x29e451889d1106 0x14844ca81b503a1 0x1bec4ba8919122e))) (q (q (w 0x250426984d70dfa 0xdfc20382830a1a 0x1fbc3dd888d06ca 0x22bc45288c3100a) (w 0x27e43a28a168153 0x12fc23984348157 0x15422c40ad8836 0xa4452440af8052)) (q (w 0x14402a81328163 0x230c2ce88ca816f 0x2a8448289948173 0x3163ac89948183) (w 0x20da065c2f51541 0x336424888f14ce 0x20f2067c4831581 0x130a06cc81f13f2)))) (q (q (q (w 0x21c45b40df8792 0x38614f860e810f 0x2a2047c0e7011d 0x39645b846f0906) (w 0x39e12882551021 0xa02074c25b13c1 0x119c22a82fd0c8e 0x1b9407440f1883a)) (q (w 0x39c12d880a81e7 0x3d6324860a81cf 0x223a07cc3710319 0x229c45c88b114a2) (w 0x21f207ec89b118a 0x4c05f40ff8c32 0x40e1928132817f 0x41e17f85a90c61))) (q (q (w 0xd4c22284d30779 0x168403c41098d06 0x135c08d850080f3 0x2042598af0821b) (w 0x18403183388103 0x235403c865c80c3 0x1012031c67d0cf6 0x136c078407987f2)) (q (w 0x39e19480e681e3 0x65a088c41b0675 0xc340df411383fe 0x34625980d0822b) (w 0xa62057c023015d 0xa44166411788f2 0x47e55e813e8237 0xe2a099c2550295))))) (q (q (q (q (w 0x4fe11b809f013a 0x45a07bc5b701ed 0x161c04c4035806a 0x2e005811e8133) (w 0x29ba08bc58916d1 0x46208fc54f0906 0x16d431e41198aaa 0x29a20a3c3150c8a)) (q (w 0xaa20a5c29d0906 0x5bc3aa414f862a 0x5463ba87df0de6 0x22920abc5550c11) (w 0x15f42f24017802e 0x1c84481898682b3 0x97c04d87dc82bb 0x20dc40e84e302be))) (q (q (w 0x1a6c001416990ba 0x5ae090825b01d2 0x2aca0b9c61310b5 0x1c8a0bcc7551332) (w 0x10c44778151023e 0x1d5437887d70f0a 0x5460bc84cf0e0e 0x1b241d1800d0435)) (q (w 0x2bc440387f30e26 0x5e644d88b10962 0x2c1f483e50e95 0x2e47784ff079e) (w 0x1b4c36380130435 0x1a140b282f90186 0x2c2c5867b09a6 0x1dec086862d16d6)))) (q (q (q (w 0x2bc404081790e62 0x1fcc3df88a704a2 0x22c416884b1100e 0x153c547400b9136) (w 0x554015819a8027 0x246438083f3073e 0x1c3c38a81390aa2 0xd9447c873f019a)) (q (w 0xa2c009888f06fe 0x5bc40e800b10ba 0x229c458887f0962 0x184c2e388b91136) (w 0x54416f875502a2 0x200c00681e28017 0x19bc030401390ae 0x25ac2348781042e))) (q (q (w 0xae16885871456 0x1c4c1e8805712d5 0x161c316877b0e7a 0x21fc46284b105a2) (w 0x23b444d87f3100e 0x7d433d40618c26 0x10c08380450d0a 0xe14398875d0f0e)) (q (w 0x99400840458e96 0x111c020883309ae 0x91c30780930aaa 0xa2c2418211063a) (w 0xd9440c80131116 0x109c35588f106be 0x2844256816f156e 0x1c4c35c86c90e3e)))))) (q (q (q (q (q (w 0x200c3f487b50e7a 0x2e14316401185a2 0x146416880110ef6 0x4645188ad10f2) (w 0x1aac478801d0055 0x1c7c389873d084e 0x155407040138962 0x29c41588130906)) (q (w 0x1cf4388816f0026 0x15a009c7df0b0e 0x21cc3e887f70962 0x1c4c4b585210026) (w 0x1dd2009c5870e7a 0x1dec3ef84b10036 0x4600885870026 0xa2c307855504d5))) (q (q (w 0x221c0f1848310a6 0x90c2138365001a 0x1dec38986c9095a 0x22d416885870c5a) (w 0x1ffc454887509c2 0x1f5c22780110fc2 0x2862006c7550016 0x92440d810b049e)) (q (w 0x5cc10880cf0232 0x261c049890702aa 0x1b2438f8a1103ce 0x1d2c02283850706) (w 0x232c1e480d10152 0x1fbc40280b91186 0x22dc44c887d0f76 0x23b432c8061114a)))) (q (q (q (w 0x1c1c005844f001a 0x12dc25a80b28017 0x240a28188801b 0x912004c6730cf6) (w 0x6ec0d440118422 0x1d8c1718a548027 0x8ea00ec027004a 0x185442a402b8dca)) (q (w 0xa542aa819c8083 0xa5c5bd8238808b 0x109c09c80730456 0x1cf438986d50a46) (w 0x1b8c04c825902be 0x10c409e8723008a 0x14011878b0032 0x2e143ba87d70de2))) (q (q (w 0x1d5400e80270fbe 0x2c10783350002 0x47c379400b889e 0x10c447786710e46) (w 0x743aa87df0de2 0x1f5c3ba8999099e 0x2e227800b066a 0x1132022c64513e5)) (q (w 0x19ea005c7850016 0x4dc342800903e6 0x1af43c486ab0086 0x240c1c2893f0e6a) (w 0x27c3a3874d0e9e 0x14b4519874b0136 0x26129815f0fc6 0x79a021c28503ad))))) (q (q (q (q (w 0x44049815502ba 0x232c185828512d2 0x1b1c346813280af 0x1864ff871d0e4a) (w 0xa740048a931069 0x15c0b980611036 0x230c05c8283111a 0x232c1e488050fde)) (q (w 0xaac45b88470f76 0x29e4476800b089e 0x1e18580068013 0x18b426b82d700c5) (w 0x1df422386ab11e2 0x23f448c89970cda 0x20dc38887390e82 0x2d8c1c18385000e))) (q (q (w 0x1fcc40388c50b0e 0x184c42488b90f7e 0xd5c0498155078e 0x84414289690022) (w 0x1e47684b10616 0xb6416b81610d0d 0x134c26b871506ce 0x23d44df865f15e2)) (q (w 0x2a4c40e807f04aa 0x3f442e85870536 0x1efc3f98807118a 0x184c42488b9056e) (w 0x12c422782ab000e 0x2c4768a790012 0xa742418090800f 0x23d401187230de6)))) (q (q (q (w 0x9400e84b111de 0x133c38387df0fae 0xc3c31f87550de2 0x2c22780070c92) (w 0x8ca004c391000f 0x4bc51980e50906 0x29241a3834d05ca 0x1924187863d0b32)) (q (w 0x216c030881a80af 0x23d440b4061900a 0x18425880410c2a 0x15c14e811b131a) (w 0xc3c31e85990556 0x18fc26780590c92 0x1f5c4878649061e 0x9c2e1804303be))) (q (q (w 0x18fc01b863d09d6 0x1c0048649061e 0x2592003c00b089e 0x1192004c30b004a) (w 0x236c4ff82f50e3e 0xd0201bc08f1036 0x20d415e815f05ea 0x2a401b8a930372)) (q (w 0x232c1e4885b0172 0x83c1708229082a 0x1c53c8291089e 0x25ac18d40378016) (w 0x12c4213871511fa 0x1cc20a8139006e 0x113c10782e10452 0x1c53c88ed0522))))))))) (q (q (q (q (q (q (q (q (w 0x113c04380090016 0x1aa004c0070016 0x3d408a83470322 0xa440048649061e) (w 0x113c003841505c2 0x40ba40078016 0xa140088653023a 0x26227800b0616)) (q (w 0x15442cc81590a41 0xf345198975040a 0x223406f83650e3a 0x1eec1e480610296) (w 0x2582008c653108e 0x223a01bc6530aa2 0x184c0b440418c26 0x23bc01b80410296))) (q (q (w 0x52c40e40418962 0x52412980cd128e 0x1354424883710ba 0x4425880370082) (w 0x24005844f0556 0x21c53c87df000e 0x1c8c0a586f28013 0x1f7c25888ef11ea)) (q (w 0x1bc43aa84cf003a 0xc3c3eb863f0e0e 0x1c329844f0012 0x153c49240098016) (w 0xcb4033888c8023 0xa4410782e10022 0x24005844f000e 0x6e415e401194f2)))) (q (q (q (w 0xb84008830f008a 0x1c004820f082a 0x1e3c2800b089e 0x207a004c75f0dad) (w 0x20c2005c25104b2 0x22ec444881702fa 0xc8c41a40119156 0x22fc423887d1186)) (q (w 0x10e013819c8083 0xee41db83d9040d 0xa4012845a80af 0xcd42738059883a) (w 0xa6c26c4007800e 0x142c382ca80c3 0x1f5c37887550f0a 0x185441840678e46))) (q (q (w 0x19a035c75d13f2 0x191c31d859901e2 0x19e003833509ba 0x1bc43aa80530e4d) (w 0x1f5c4cc87850e46 0x18ec2cc80f100ce 0x1c19a84dd0c8e 0x142c380aa80a7)) (q (w 0x7437887550dc6 0x15542a780678eea 0x165c029847d0c12 0x113c323863b0b32) (w 0x1e19a800709ba 0x14e01380290a79 0x15d203fca2103e1 0xb0a040c1a30b22))))) (q (q (q (q (w 0x3dc55940138026 0xcd400380878eaa 0x23e18f8306800f 0x2234457817d1035) (w 0xd0a048c87d106a 0x277a049c5430b62 0x57c12f809b0342 0xa140b340a786fe)) (q (w 0x29c3b140a98626 0x1e1404986f10152 0x1c8c379802903b2 0x51c01b86e3004a) (w 0x289201bc19f06ba 0x105c31e815f04be 0x170c3b180050e4e 0x2a637186f30de2))) (q (q (w 0x2a2055c0b105b9 0xdc0cf86490002 0xd340768a948153 0xc5403081fd0c7e) (w 0xc22030c29b0c92 0x1c9c31d809b099e 0x1d8c3c28723000a 0x18437986f10b86)) (q (w 0x2924240846108ee 0x67c32480a90536 0x1f9c2794061806e 0x22c189828509ce) (w 0x2e1405880708117 0x29c391407188ee 0x8e4369897500e2 0x1e1404d825f02be)))) (q (q (q (w 0x1d8c0cf86f3010a 0x2cdc05e804c80e3 0x84c0de81130782 0x3142cc863d061e) (w 0x11dc3ef8723080e 0xa6c5248481170a 0x1c401380230dc6 0x1d5404280050f0a)) (q (w 0x22c030814f0de2 0x17c401b819f0c92 0xea026c0550836 0x67c05540618b26) (w 0x1c8c23b80570076 0xdc20d87df13a6 0xa40ec87850046 0x143c19e848080e3))) (q (q (w 0x21625f847309ba 0x2142cc856900e1 0x143aa858700aa 0xc3c1c64037806e) (w 0x1bc401b863d00e3 0xde02686490eaa 0xde01b851d0099 0xda026c4eb1305)) (q (w 0x11dc0ab4037810e 0x22e04b803a810b 0x213200bc017116d 0x21c44368825014e) (w 0x214a054c8751022 0x22a444f886502d6 0x13b419340ab902a 0x1b8a058c9110c7a)))))) (q (q (q (q (q (w 0x1b9415640b3814e 0x1dc56940b9846e 0x2f614a844080ef 0x203a066c47b0855) (w 0x212c4118861014e 0x5c055861910c6 0x10f4039847b0152 0x16441958097086a)) (q (w 0x2c40f081dd081a 0x1dc18080370836 0x13741ae85af0c7a 0x1ba200bc44d1332) (w 0x99c58981490ed6 0x1dd43ef86e30e0e 0x2b0c35f86f30eaa 0x137401b801700be))) (q (q (w 0x16bc31e82f51332 0x29c3794017889a 0x1b5a02fc6e300fa 0x17c38380c312ce) (w 0x1bc4371837f02be 0x1e143ba801d0e46 0xdc01c8017007e 0x18f417a807706ba)) (q (w 0x2e200bc44d0b5e 0x1c1c3b181210136 0x1d543c287750fbe 0x182c23d824f0de6) (w 0x1142a8811d14de 0x18f426e82f5002e 0xdc03b85af1332 0xb240024017889a)))) (q (q (q (w 0x1bc437186bf0ec6 0xdc00b87550eea 0x57c0158336808b 0x48404d800503ee) (w 0x1bc43ef86e30faa 0x1dd400e86f30f0a 0x19a015c2f509ce 0x1374015405f8b32)) (q (w 0x18f2015c05f0c76 0xdc1b4802b00be 0x12015c045002e 0x1c1c00c81530142) (w 0x1bc400e87550dc6 0x5c02282ab0056 0x8c400e844e8057 0x1412015c02b008b))) (q (q (w 0xdfc20388090e5a 0x1c8c3ef80050242 0x7437886f30f0a 0x133c27384dd0eea) (w 0x1c1c060878480bf 0x1bc4379872300b6 0x16642dd80bd003a 0xbd402f863b06ee)) (q (w 0x3340428017006e 0x16e226841b0056 0x101c3a487310a09 0x1c8c0908785000a) (w 0x133c27385990de6 0x18f43ba86f10fbe 0xdc02d850f0c7e 0xac0668085002e))))) (q (q (q (q (w 0x3cc1574017889e 0x215c45688a310d2 0x11dc49e402b9032 0x17e07f885e80b7) (w 0xa5c1cb803b0c1d 0x22414b81c708f6 0x19e23d841b0256 0x1c8a008c6150021)) (q (w 0x743c286f30166 0x2d6c3ae8a4c80ef 0x20e441084070b0e 0x1bc203ec851109e) (w 0x3203bc44f00ee 0x141428389e909ae 0x101c397875b13ba 0x18040458434801b))) (q (q (w 0x2f414a832b033a 0x45c33e40858836 0x342cf897511aa 0xbec00c8153018a) (w 0x2e425b84b505f2 0x1c1c16888dd1302 0x161c04d8121080e 0x7407386f30f0a)) (q (w 0x1437887df0e46 0x1dc0008177010a 0x191432380370066 0x6a006c44f002e) (w 0x524034407791a6 0x3bc21c406993be 0x4d2042c13101d6 0x20cc045c29f0046)))) (q (q (q (w 0xeec422825100d2 0x191445a88571146 0x11ec028808500ce 0x106c01b80170c8e) (w 0x106c03486e2812f 0x2984413406986fe 0xdc13c858700d2 0x93c37882d10c8a)) (q (w 0x11ec2ad860f00fa 0x191c3228707012e 0x22c00b800d00ce 0x3423d8051010a) (w 0x5c32380370836 0x2d0a006c0370eea 0x1b544ba8099094e 0x26c0af82390da6))) (q (q (w 0x1b8c00280190f16 0x2e143ef87850de6 0x17c43ea801d0de2 0x11dc107806700b6) (w 0x191c322800d0836 0x2e2a02dc017089e 0xa402b85550016 0x15400e8b850046)) (q (w 0x191c02d870705a2 0x11dc22780170c8a 0x2e01b8775001a 0x2c27380251225) (w 0x106c1ba400b8eaa 0x2e022800a801b 0x208a00bc41b05b9 0x16e30c801b02b6))))))) (q (q (q (q (q (q (w 0x20d44358123108d 0x14c4321406990fa 0xc745258211021e 0x1a203ec00b0836) (w 0xec21a807d10ce 0x12ac30783fd0b26 0x106c23d80671676 0x4a01dc00b006e)) (q (w 0x8441238171005e 0x2c9c4164013863a 0xe942e580d9145e 0x1a60be8004805f) (w 0x1dd43ef86e30e46 0x4c227407d8de6 0x183a009c00b0076 0x11c081403b80c2))) (q (q (w 0x106c006863f0096 0x1a2026c00b009a 0x1f7c37187230126 0x13426786f30eea) (w 0x2b401f80170c0a 0xa24145800b006e 0x35c088404d84fe 0x1224276836f0092)) (q (w 0x106c0268b37007e 0x4e00580f70026 0xb1a024c0850269 0xbc3ad87770036) (w 0x112c05a806b0e7a 0x6e32185990082 0xe425380490042 0x2cec255843507fa)))) (q (q (q (w 0xdc20d847b00ce 0x8624080130016 0x61a017c2d100ed 0x106c00b804180fe) (w 0x10a00bc0210016 0xdc2a5860b0c8a 0x12024c00b011e 0x1c1c2cc87270646)) (q (w 0xdc31d87750dc6 0x6e1fe801a809b 0x6e00d86350685 0x13b401c8b6d0269) (w 0x11ec01084ab0fa6 0x4c00580370836 0x129c24c40218902 0x11c300808d0036))) (q (q (w 0x2c01b800d009a 0x174449a80ba801b 0x101c016809b0afe 0x1dd40fb825900e6) (w 0x1439187850de6 0x1b8c3b187cb0fbe 0x340c3820f03e2 0x106c0058481006e)) (q (w 0x8401980170092 0x16c4488400d8026 0x14fa006c00b001a 0x10c0b6801780f2) (w 0x12ac30586450c66 0x133c03e401b8a96 0x6c240802d806e 0x3401b800b0066))))) (q (q (q (q (w 0x3600580930042 0x230a008c0110121 0x4602f80110056 0x86461802b10f1) (w 0xfda015c6451589 0x242e5400d801a 0x21ac40d840701d2 0x22bc42d88a5111a)) (q (w 0x6c016400990fa 0xcc2408037067e 0xac01d842d08f6 0x3620d800d0016) (w 0x1c1a00dc29505b9 0x1fc029402b805e 0xb6005800d0c0e 0x2c00d80410541))) (q (q (w 0xb401b800d0026 0xac05a402f8836 0x293450e875a8057 0x20d4423810b080e) (w 0x230c43e88af111a 0xbc033829f0056 0x10ec1fe84a700e6 0x93c01b802d086a)) (q (w 0x24c20d80ad001a 0x219c004402b8016 0xc9c0f280168013 0x5e31d863d09da) (w 0x8400b85990011 0x11ec302860707fa 0x34009800b006e 0x42004c02b015a)))) (q (q (q (w 0x4c01b84cf0036 0x2401580ad001a 0x106c05b40118836 0x13143e9802b0022) (w 0x4620d8009086a 0x1dd43aa805b0e0d 0x129c0088067053e 0x106c004843507fa)) (q (w 0x26015800d006e 0x150c2d8801714dd 0xdc01580090c8a 0x14fa004c0130016) (w 0xe4c3048633004e 0x184016800b09d6 0x2420d84890012 0x26005802d0276))) (q (q (w 0x2600480f70015 0x2600484610149 0x154011802900ad 0x1524304864706ba) (w 0x2600484770016 0x21c0c0400b94b6 0x1bc2006c0090e6e 0x340054011810e)) (q (w 0x240c4ca87848017 0x3e439185f50eda 0x2c2cc85bb004a 0x113c22680870022) (w 0x127c58d84988017 0x74c0c240118836 0x190a009c09b04c6 0x1b42f3820106e6)))))) (q (q (q (q (q (w 0xddc02a804b0b22 0x3c226800d0b5e 0x5200bc0870012 0x6e20d80158912) (w 0x2e0058017089d 0x167c4c882f5027d 0x7040e183590b32 0x23840cc82b5132a)) (q (w 0x1b8c09c89751206 0x1cec3b3876d0eca 0x142fa82570142 0x2e140a9878b0032) (w 0x1bc439180230f0a 0x1c1c00e81a3004e 0x3415583770eaa 0x155c0058065089a))) (q (q (w 0x12fc00a8009010e 0x56006800b0836 0x1e14379899716b9 0x743b286f10e46) (w 0x541bd801b0bea 0x2c25f808700ca 0xdda00ac051001a 0x16bc1bc40178102)) (q (w 0x34226800b002a 0x2c00487368017 0x364ff86f28017 0x4842fa89730005) (w 0x1dd400e800384c6 0x563ef87850de6 0x6e19080d50375 0x4620d845d0021)))) (q (q (q (w 0x10d4006c4790019 0x265c00e800b0836 0x2ba010c5f50eca 0x265c01084c5001a) (w 0x7243c285f50eca 0x2c0048001003a 0x3622784e7099e 0x13140058479015d)) (q (w 0x34008800a8043 0x1cdc18780148023 0x100422680090812 0xf5c594849900e6) (w 0x106c24e83c10022 0x46006844d0016 0x4200ac0af0015 0xcbc0fc40218042))) (q (q (w 0x100c2cc86c10b9e 0x3ec0af8a5b0026 0x1ec47d823903a6 0x1d7c47089970e6a) (w 0x1db43b2876f0d8e 0x140a9809b0ece 0x2704137878b0032 0x1f7c378801d0f0a)) (q (w 0x1bcc38387370eaa 0x3dc19581ab094e 0x24226800d0022 0xb74005845f089e) (w 0x172006c41b0042 0x10bc00283870272 0x2400a87370eaa 0x34008844f098a))))) (q (q (q (q (w 0xa92006c0090756 0x460cc819b03fe 0xeac00682b30015 0xa8c064400d8012) (w 0x15140074013806a 0x4c423c8012802b 0x1f7c00187848027 0x7437987750e6e)) (q (w 0x9404a40038012 0x53409882a70046 0xfc02e801b0452 0x2c004820f020a) (w 0x1cd44e586f28037 0xedc3b783ff08f2 0xa446685f9076a 0x743ef87750046))) (q (q (w 0x2c00680150e6e 0x8622784cf0012 0x1c1432e83830211 0x2cac03781430cf6) (w 0x265c39a858b0b1a 0x1dbc4dd838100ea 0xdf446682d10eca 0x1dd43c5801902a6)) (q (w 0x1f7c3aa87850de2 0x1cdc383801d0686 0x11342d78561091e 0x133c004800d002a) (w 0x2c010835509ce 0x7ac19c4021889e 0x14842be862b0752 0xffc1da812906aa)))) (q (q (q (w 0x25d439a866f0a0a 0x17e43b3876f0ee2 0xd0c13a87690242 0x214063402b8046) (w 0xac379808908f2 0x1d543ba8023135e 0x7241a180250fbe 0x16bc20d80210002)) (q (w 0x2c0068015089a 0x13ac27384cf0012 0x19340a7402189da 0x32c31e402b801a) (w 0x2c1db84790de6 0x494371402d8046 0x1484292857d0292 0x25d4470802d06aa))) (q (q (w 0x95c2fc87670eca 0x2400580150c9a 0xb6006803d0ec6 0x1c1c1eb81ef0de5) (w 0xf43b1841b005a 0xb6006800b0b5e 0x28c017c2030bc9 0x26bc01684c70656)) (q (w 0xac0e483430f0a 0x133c27380210c9a 0x3400a844d0b5e 0xdca010c0090016) (w 0x34c00986430022 0xd0c24f8377007e 0x8c013800b002a 0x874039821b0272)))))))) (q (q (q (q (q (w 0x944d387670d8e 0x1c1c3ba826905a2 0x16bc02887370eaa 0x11340048021001a) (w 0x463aa838d0836 0x4432680710c81 0x8400685af0eaa 0x1cc00d4011889a)) (q (w 0xdac1bb80d30006 0x94014818d093e 0xf5c2268021001a 0x113c20d800b0022) (w 0x1b8c17a82608007 0xbac4ab86410ec6 0x2a0c001864d007a 0x1cdc378801107ae))) (q (q (w 0x16bc20d849f0686 0x3400a844d06d6 0xe01080090016 0xb0410081c50331) (w 0x15dc321849706e6 0xd0c2f680270046 0x28c00480170346 0xcac00685af098e)) (q (w 0x540108003089e 0x1134004800b001a 0x10cc21783b68023 0xdac00d80230052) (w 0x54001832b098e 0x2c006844d0012 0xba008c44f0022 0xcac05180110c9a)))) (q (q (q (w 0x2400a8003098e 0x3422685af0016 0x137432581008007 0xe005800d0006) (w 0x8fc2c481411215 0xe0c04f809d00c6 0x2e00180068013 0x2adc00485a10a59)) (q (w 0x1db44818767127e 0xe0c04f88d90bea 0x140406d809d070a 0x1cd42138447088a) (w 0x1d943b7893f132e 0xed2004c5f50ece 0x1c8c1aa8735159e 0x17d447789430ede))) (q (q (w 0x8c0048005001e 0xa40a9878b0032 0x2637880030fae 0x10c4004801d0719) (w 0x133c0e480870eaa 0x1f7c27387850006 0x600180070002 0x8dc47d809d0105)) (q (w 0x2adc5b586650d2e 0x18b2003c777127e 0x2e141c38219003e 0x1d9c3bb87550556) (w 0x2cbc00187d70bea 0x1db449f875f084e 0x17d44a183290ece 0x1421881530cb6))))) (q (q (w 0x1f7c2cc85af0f16 0x190c31f87d70eaa 0x26000844d0006 0x643c580bf000d) (w 0x1d944708a0102a6 0xbd43b8866f01c6 0x17f43b3893f04ba 0xc3eb830f0eea)) (w 0x1d8c3ef84310eaa 0x1e1400480030eaa 0x3c737007e 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,140202766754011),(1,17114554581),(2,1966192),(3,9408956493459460112571),(5,17114800347),(12,7),(18,151),(20,199),(24,12396644407632502292552),(31,17114292407),(34,2089143),(39,206721072414841),(44,14899962071),(56,140200686116989),(110,113945870671121725149085725),(123,17114685671),(147,911217564834510601242796285999),(150,1153061708514549982),(169,17),(198,1148538315932745878),(288,1785981),(361,96718677764131257546375213),(410,254),(420,186922681638989),(503,1612476689999913039),(539,131953878605936),(550,234),(551,186),(632,9445881516151193452734),(823,3547457),(830,14499483139698522718212),(834,14351918195407746891782),(888,1884262),(923,2031736),(938,124),(943,3481969),(945,1490998),(954,1572928),(962,1753174),(965,5),(1003,1736788),(1130,14462598659850004201478),(1136,3383607),(1153,3481959),(1179,4464621033075992297528),(1183,3416405),(1226,1612349146651091017),(1227,3383639),(1404,31057935743269785079670584613980085083178251894788),(1406,1148541614736023739)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s974528 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (w 0x113a004c64d09e1 0x402c4007800e 0x190a000c00b000e 0x19f2003c00109ba) (w 0x27446a8af90972 0xb4c11b8163013e 0x1d9c49f80dd046a 0x1dc4337876511c2)) (q (w 0x26541a48030801b 0x1a142cc8709126e 0x3417a82fb000e 0x97400084f7024e) (w 0x23843af8767127e 0x240c3b2899707de 0x13c3c285870eda 0x640028029031a))) (q (q (w 0x1dd43b181530f16 0x1d543eb80250de2 0x192c001c00301ee 0x114000844d0c9e) (w 0xfc57e8002800f 0x113422785c70002 0xfc0968002801b 0x10da001c00109ba)) (q (w 0x426e8003025a 0x1134003800d0eaa 0x1403880088007 0x426e80030eaa) (w 0x2c39b844d001a 0x3aa8241066a 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H1 := by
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
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z36 := (m.upC 1 0 [0, 3, 5] (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z89 := (m.upC 2 0 [3, 0, 6] (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z529 := (m.upC 11 0 [10, 9, 3] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z604 := (m.lowC 12 0 [13, 14, 4, 28, 44] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z661 := (m.upC 13 1 [12, 15, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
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
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z852 := (m.upC 17 0 [16, 21, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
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
  have Z957 := (m.upC 19 0 [18, 23, 3] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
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
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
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
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1499 := (m.upC 29 0 [25, 21, 61] (by decide))
  have Z1500 := (m.upC 29 0 [25, 13, 61] (by decide))
  have Z1502 := (m.lowC 29 0 [28, 31, 25, 21, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1508 := (m.upC 29 1 [28, 31, 25] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1518 := (m.upC 29 1 [31, 25, 21] (by decide))
  have Z1519 := (m.upC 29 1 [31, 25, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1558 := (m.lowC 30 0 [31, 28, 22, 14, 62] (by decide))
  have Z1560 := (m.lowC 30 0 [28, 26, 22, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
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
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1741 := (m.lowC 33 1 [32, 35, 37, 41, 1] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1946 := (m.upC 37 1 [39, 45, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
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
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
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
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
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
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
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
  have Z2702 := (m.upC 52 0 [53, 54, 60] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2715 := (m.upC 52 0 [54, 60, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2738 := (m.upC 52 1 [54, 48, 36] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2904 := (m.upC 55 1 [51, 39, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3166 := (m.upC 61 0 [60, 53, 45] (by decide))
  have Z3167 := (m.upC 61 0 [60, 53, 29] (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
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
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3351 := (m.bitC 3 0 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3355 := (m.bitC 3 3 (by decide))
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
  have Z3410 := (m.bitC 8 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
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
  have Z3749 := (m.bitC 45 5 (by decide))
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
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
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
  have Z3874 := (m.bitC 61 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3877 := (m.bitC 61 3 (by decide))
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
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
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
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
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h52 h58 h59 h61 h64 h73 h81 h97 h114 h122 h123 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u73 := negOk (f:=f) (i:=73) (fun eq => h73 ((cell (p:=z) (x:=8) (s:=1) (by decide) (by decide)).mp eq))
  have u81 := negOk (f:=f) (i:=81) (fun eq => h81 ((cell (p:=z) (x:=16) (s:=1) (by decide) (by decide)).mp eq))
  have u97 := negOk (f:=f) (i:=97) (fun eq => h97 ((cell (p:=z) (x:=32) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := negOk (f:=f) (i:=126) (fun eq => h126 ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u61 Z3105 61)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s974528 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4005,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1202,Z2016,Z3095⟩,⟨⟨Z440,Z4102,Z440,Z440⟩,Z1406,Z2268,Z3376⟩,⟨(R u7 Z706 7),Z1544,(R (R Z2458 u44 44) u64 64),Z3656⟩,⟨Z963,Z1757,(R u50 Z2758 50),Z3879⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4033,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R (R Z1294 u25 25) u58 58),Z2117,(R u61 (R u57 Z3122 57) 61)⟩,⟨⟨Z496,Z4127,Z496,Z496⟩,Z1422,(R Z2326 u125 125),Z3437⟩,⟨Z758,Z1576,(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3721⟩,⟨(R Z1028 u5 5),(R (R Z1824 u44 44) u52 52),Z2813,Z3916⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4057,(R u70 Z274 70),(R u70 Z274 70)⟩,Z1360,Z2170,(R Z3261 u125 125)⟩,⟨⟨Z560,Z4161,Z560,Z560⟩,(R Z1479 u125 125),Z2357,Z3545⟩,⟨(R u50 Z852 50),Z1626,(R Z2646 u123 123),Z3782⟩,⟨(R u70 Z1097 70),Z1886,Z2850,Z3938⟩⟩,⟨⟨⟨(R u7 (R u6 Z317 6) 7),Z4078,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1384,Z2252,Z3319⟩,⟨(R u6 Z651 6),Z1508,Z2416,Z3610⟩,⟨Z911,Z1704,Z2700,Z3830⟩,⟨(R u71 Z1150 71),Z1952,Z2903,Z3967⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4015,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1212,Z2033,(R (R Z3099 u122 122) u123 123)⟩,⟨⟨Z463,Z4108,Z463,Z463⟩,Z1410,Z2273,Z3385⟩,⟨(R u71 Z721 71),Z1560,Z2462,Z3689⟩,⟨(R Z977 u52 52),Z1769,(R u50 Z2766 50),Z3884⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z4037,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R Z1318 u122 122),(R (R (R Z2141 u41 41) u44 44) u58 58),(R u61 Z3167 61)⟩,⟨⟨Z519,Z4141,Z519,Z519⟩,Z1427,Z2330,Z3471⟩,⟨Z772,Z1587,Z2594,Z3749⟩,⟨(R (R Z1053 u69 69) u81 81),Z1836,Z2824,Z3920⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4062,(R u70 Z278 70),(R u70 Z278 70)⟩,(R Z1372 u123 123),(R (R (R Z2194 u41 41) u44 44) u59 59),Z3297⟩,⟨⟨Z576,Z4166,Z576,Z576⟩,Z1485,Z2377,Z3566⟩,⟨(R u50 Z860 50),Z1636,Z2681,Z3787⟩,⟨(R u70 Z1103 70),(R u6 Z1915 6),Z2875,Z3946⟩⟩,⟨⟨⟨(R u71 (R u70 Z343 70) 71),Z4086,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1388,Z2256,Z3333⟩,⟨(R u70 Z668 70),Z1513,Z2421,Z3616⟩,⟨Z921,Z1715,Z2727,Z3860⟩,⟨(R u71 Z1156 71),(R u7 Z1968 7),Z2909,Z3971⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4019,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u121 Z1255 121),Z2049,(R Z3103 u123 123)⟩,⟨⟨(R Z472 u73 73),Z4113,(R Z472 u73 73),(R Z472 u73 73)⟩,Z1414,Z2303,Z3412⟩,⟨(R u71 Z729 71),Z1566,Z2482,Z3708⟩,⟨Z990,Z1789,Z2783,Z3901⟩⟩,⟨⟨⟨Z163,Z4043,Z163,Z163⟩,Z1322,Z2158,(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z527,Z4146,Z527,Z527⟩,Z1457,Z2341,Z3500⟩,⟨Z789,(R Z1609 u64 64),Z2621,Z3760⟩,⟨(R u6 Z1073 6),Z1842,Z2837,Z3929⟩⟩,⟨⟨⟨(R u71 Z308 71),Z4069,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1376,Z2211,Z3307⟩,⟨(R Z604 u5 5),Z1494,Z2383,Z3572⟩,⟨(R (R Z895 u81 81) u114 114),(R u1 Z1644 1),Z2691,Z3818⟩,⟨(R u7 Z1120 7),(R u6 Z1924 6),(R (R Z2885 u52 52) u64 64),Z3953⟩⟩,⟨⟨⟨(R (R Z391 u25 25) u41 41),Z4092,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,Z1392,Z2260,Z3341⟩,⟨(R u70 Z676 70),(R Z1532 u126 126),Z2427,Z3620⟩,⟨Z942,(R (R Z1743 u97 97) u114 114),Z2742,Z3864⟩,⟨Z1174,(R u71 Z1988 71),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),(R Z3976 u126 126)⟩⟩⟩,⟨⟨⟨⟨Z88,Z4028,Z88,Z88⟩,Z1286,(R u121 Z2093 121),(R u61 (R u57 Z3112 57) 61)⟩,⟨⟨Z481,(R Z4121 u126 126),Z481,Z481⟩,Z1418,Z2315,Z3424⟩,⟨Z745,Z1571,Z2486,Z3715⟩,⟨Z1000,Z1799,Z2806,Z3908⟩⟩,⟨⟨⟨Z189,Z4048,Z189,Z189⟩,(R (R Z1346 u25 25) u59 59),(R Z2166 u122 122),Z3257⟩,⟨⟨(R Z550 u44 44),Z4157,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1468,Z2346,Z3510⟩,⟨Z845,(R Z1613 u64 64),(R Z2641 u123 123),Z3775⟩,⟨(R u70 Z1089 70),Z1850,Z2844,Z3934⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4074,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1380,(R Z2221 u123 123),(R Z3314 u126 126)⟩,⟨(R (R Z628 u69 69) u73 73),Z1500,Z2401,Z3578⟩,⟨Z902,(R u50 Z1696 50),(R Z2695 u114 114),Z3826⟩,⟨(R u71 Z1139 71),(R u70 Z1944 70),Z2896,Z3959⟩⟩,⟨⟨⟨Z431,Z4098,Z431,Z431⟩,Z1402,Z2264,Z3355⟩,⟨(R u7 Z691 7),Z1539,Z2437,Z3645⟩,⟨Z951,Z1748,(R Z2751 u125 125),Z3875⟩,⟨Z1184,(R u71 Z2002 71),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z3991⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4007,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1204,Z2019,Z3096⟩,⟨⟨Z442,Z4103,Z442,Z442⟩,Z1407,Z2269,Z3380⟩,⟨(R u71 Z714 71),Z1547,(R Z2459 u64 64),Z3658⟩,⟨(R Z973 u52 52),Z1760,(R u50 Z2759 50),Z3880⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4034,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R Z1295 u58 58),Z2135,(R u61 (R u57 Z3123 57) 61)⟩,⟨⟨Z506,Z4128,Z506,Z506⟩,Z1423,(R Z2327 u125 125),Z3439⟩,⟨Z760,Z1578,(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3722⟩,⟨Z1039,(R (R Z1825 u44 44) u52 52),Z2815,Z3917⟩⟩,⟨⟨⟨(R u70 Z275 70),Z4058,(R u70 Z275 70),(R u70 Z275 70)⟩,Z1365,Z2188,(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z563,(R Z4163 u126 126),Z563,Z563⟩,(R Z1480 u125 125),Z2359,Z3546⟩,⟨(R u50 Z854 50),Z1629,Z2678,Z3783⟩,⟨(R u70 Z1099 70),Z1892,Z2855,Z3941⟩⟩,⟨⟨⟨(R u7 (R u6 Z318 6) 7),Z4080,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1385,Z2253,Z3320⟩,⟨(R u6 Z653 6),Z1509,Z2418,Z3613⟩,⟨Z913,(R u50 Z1705 50),(R u61 Z2702 61),Z3854⟩,⟨(R u71 Z1152 71),Z1958,Z2904,Z3968⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z4016,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1213,Z2034,(R (R Z3100 u122 122) u123 123)⟩,⟨⟨Z466,Z4109,Z466,Z466⟩,Z1411,Z2274,Z3386⟩,⟨(R u71 Z723 71),Z1561,Z2468,Z3690⟩,⟨Z981,Z1777,(R u50 Z2770 50),Z3896⟩⟩,⟨⟨⟨Z141,Z4038,Z141,Z141⟩,(R Z1319 u122 122),(R (R Z2143 u44 44) u58 58),Z3178⟩,⟨⟨(R Z521 u73 73),Z4142,(R Z521 u73 73),(R Z521 u73 73)⟩,Z1428,Z2332,Z3472⟩,⟨Z784,Z1589,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3756⟩,⟨Z1057,Z1837,Z2830,Z3922⟩⟩,⟨⟨⟨(R u70 Z279 70),Z4063,(R u70 Z279 70),(R u70 Z279 70)⟩,(R Z1373 u123 123),(R (R Z2195 u44 44) u59 59),Z3298⟩,⟨⟨Z577,(R Z4167 u126 126),Z577,Z577⟩,Z1488,(R Z2379 u126 126),Z3568⟩,⟨(R u50 Z863 50),Z1637,Z2682,Z3789⟩,⟨Z1105,(R u6 Z1918 6),(R (R Z2880 u52 52) u64 64),Z3948⟩⟩,⟨⟨⟨(R u71 (R u70 Z344 70) 71),(R Z4088 u126 126),(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1389,Z2257,Z3335⟩,⟨(R u70 Z670 70),Z1518,Z2422,Z3617⟩,⟨Z929,Z1730,Z2736,Z3861⟩,⟨Z1163,(R u7 Z1976 7),(R u121 Z2942 121),Z3972⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4022,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R (R Z1263 u73 73) u81 81),Z2054,(R u61 (R u57 Z3106 57) 61)⟩,⟨⟨Z474,Z4115,Z474,Z474⟩,Z1415,Z2304,Z3413⟩,⟨(R u71 Z730 71),Z1567,Z2483,Z3710⟩,⟨Z992,(R Z1794 u97 97),(R (R Z2800 u114 114) u126 126),Z3902⟩⟩,⟨⟨⟨Z164,Z4044,Z164,Z164⟩,Z1339,Z2161,Z3245⟩,⟨⟨Z528,Z4153,Z528,Z528⟩,Z1460,Z2342,Z3501⟩,⟨Z791,(R Z1610 u64 64),Z2624,Z3761⟩,⟨(R u6 Z1074 6),Z1847,Z2840,Z3930⟩⟩,⟨⟨⟨(R u71 Z309 71),Z4071,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1377,(R Z2217 u123 123),Z3308⟩,⟨Z616,Z1496,Z2387,Z3574⟩,⟨(R (R Z896 u81 81) u114 114),(R (R Z1661 u41 41) u49 49),Z2692,Z3820⟩,⟨(R u7 Z1127 7),(R u6 Z1925 6),Z2890,Z3954⟩⟩,⟨⟨⟨Z421,Z4094,Z421,Z421⟩,Z1393,Z2261,Z3351⟩,⟨(R u70 Z677 70),(R Z1533 u126 126),Z2430,Z3629⟩,⟨(R Z945 u81 81),(R (R Z1744 u97 97) u114 114),(R Z2747 u125 125),Z3866⟩,⟨Z1176,(R u71 Z1991 71),Z3052,Z3977⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R Z4030 u126 126),(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R (R Z1291 u25 25) u58 58),(R u121 Z2096 121),(R u61 (R u57 Z3116 57) 61)⟩,⟨⟨Z484,Z4122,Z484,Z484⟩,Z1419,Z2317,Z3432⟩,⟨Z749,Z1572,(R u121 Z2525 121),Z3716⟩,⟨Z1001,Z1803,Z2807,Z3910⟩⟩,⟨⟨⟨Z190,Z4049,Z190,Z190⟩,(R Z1347 u59 59),(R Z2167 u122 122),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨(R Z551 u44 44),Z4158,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1471,Z2348,Z3512⟩,⟨Z847,Z1616,(R Z2642 u123 123),Z3776⟩,⟨(R u70 Z1091 70),Z1851,Z2846,(R Z3935 u126 126)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R Z4075 u126 126),(R u71 Z313 71),(R u71 Z313 71)⟩,Z1381,(R Z2222 u123 123),(R Z3316 u126 126)⟩,⟨(R u6 Z644 6),Z1502,Z2409,Z3579⟩,⟨Z903,Z1698,(R Z2696 u114 114),Z3827⟩,⟨(R u71 Z1142 71),(R u70 Z1946 70),Z2897,Z3960⟩⟩,⟨⟨⟨Z433,Z4099,Z433,Z433⟩,Z1403,Z2265,Z3372⟩,⟨(R u7 Z694 7),Z1540,Z2439,Z3652⟩,⟨Z952,Z1749,(R Z2752 u125 125),Z3876⟩,⟨Z1186,(R u71 Z2003 71),(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59),Z3995⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R Z4011 u126 126),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97),(R (R (R (R (R u65 Z34 65) u69 69) u73 73) u81 81) u97 97)⟩,Z1207,Z2025,Z3097⟩,⟨⟨Z443,Z4105,Z443,Z443⟩,Z1408,Z2270,Z3382⟩,⟨(R u71 Z717 71),Z1552,(R (R Z2460 u44 44) u64 64),Z3661⟩,⟨(R Z975 u52 52),Z1763,(R u50 Z2760 50),Z3881⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4035,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1316,(R (R (R Z2138 u41 41) u44 44) u58 58),(R u61 (R u57 Z3124 57) 61)⟩,⟨⟨Z507,(R Z4130 u126 126),Z507,Z507⟩,Z1424,(R Z2328 u125 125),Z3443⟩,⟨Z761,Z1579,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3724⟩,⟨Z1045,Z1828,Z2818,Z3918⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4059,(R u70 Z276 70),(R u70 Z276 70)⟩,(R Z1370 u123 123),(R (R (R Z2191 u41 41) u44 44) u59 59),Z3295⟩,⟨⟨Z574,Z4164,Z574,Z574⟩,Z1481,Z2360,Z3563⟩,⟨Z856,Z1633,Z2679,Z3784⟩,⟨(R u70 Z1100 70),(R (R Z1901 u69 69) u97 97),Z2857,Z3942⟩⟩,⟨⟨⟨(R u7 (R u6 Z319 6) 7),Z4084,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1386,Z2254,Z3321⟩,⟨(R u70 Z661 70),Z1510,Z2419,Z3614⟩,⟨Z916,(R u50 Z1707 50),Z2703,Z3858⟩,⟨(R u71 Z1153 71),(R u7 Z1965 7),Z2907,Z3969⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4017,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u121 Z1246 121),Z2035,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R Z468 u73 73),(R Z4111 u126 126),(R Z468 u73 73),(R Z468 u73 73)⟩,Z1412,Z2275,Z3388⟩,⟨(R u71 Z726 71),Z1562,Z2477,Z3696⟩,⟨Z984,Z1778,(R u50 Z2771 50),Z3897⟩⟩,⟨⟨⟨Z161,Z4040,Z161,Z161⟩,(R Z1320 u122 122),Z2154,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z522 u73 73),Z4143,(R Z522 u73 73),(R Z522 u73 73)⟩,Z1455,Z2335,Z3477⟩,⟨Z786,Z1590,(R (R (R Z2616 u49 49) u52 52) u59 59),Z3758⟩,⟨(R u6 Z1069 6),Z1839,Z2833,Z3924⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4064,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R Z1374 u123 123),Z2201,Z3299⟩,⟨Z578,Z1492,(R Z2381 u126 126),Z3569⟩,⟨Z882,Z1638,Z2683,Z3791⟩,⟨(R u7 Z1116 7),(R u6 Z1920 6),(R (R Z2881 u52 52) u64 64),Z3950⟩⟩,⟨⟨⟨(R u71 (R u70 Z345 70) 71),Z4090,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1390,Z2258,Z3337⟩,⟨(R u70 Z673 70),Z1519,Z2424,Z3618⟩,⟨Z931,(R Z1741 u97 97),Z2738,Z3862⟩,⟨Z1168,(R u7 Z1977 7),(R u121 Z2943 121),Z3974⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4026,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1269,Z2059,(R u61 (R u57 Z3110 57) 61)⟩,⟨⟨Z477,Z4117,Z477,Z477⟩,Z1416,Z2306,Z3415⟩,⟨(R u71 Z732 71),Z1569,Z2484,Z3712⟩,⟨Z993,(R Z1795 u97 97),(R (R Z2801 u114 114) u126 126),Z3904⟩⟩,⟨⟨⟨Z187,(R Z4046 u126 126),Z187,Z187⟩,(R (R Z1344 u25 25) u59 59),(R Z2164 u122 122),Z3246⟩,⟨⟨Z529,Z4154,Z529,Z529⟩,Z1465,Z2343,Z3505⟩,⟨(R u1 Z795 1),(R Z1611 u64 64),Z2627,Z3762⟩,⟨(R u6 Z1076 6),Z1848,Z2841,Z3931⟩⟩,⟨⟨⟨(R u71 Z310 71),Z4072,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1378,(R Z2219 u123 123),Z3309⟩,⟨Z622,Z1497,Z2388,Z3575⟩,⟨Z898,Z1693,Z2693,Z3823⟩,⟨(R u7 Z1129 7),(R u70 Z1935 70),Z2891,Z3956⟩⟩,⟨⟨⟨Z424,Z4096,Z424,Z424⟩,Z1394,Z2262,Z3352⟩,⟨(R u70 Z679 70),Z1534,Z2433,Z3635⟩,⟨(R Z947 u81 81),(R Z1745 u114 114),(R Z2748 u125 125),Z3868⟩,⟨Z1178,(R u71 Z1993 71),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z3978⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4031,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R (R Z1292 u25 25) u58 58),(R u121 Z2102 121),(R u61 (R u57 Z3117 57) 61)⟩,⟨⟨Z490,Z4124,Z490,Z490⟩,Z1420,(R Z2323 u125 125),Z3433⟩,⟨Z751,Z1573,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3718⟩,⟨Z1002,(R (R Z1820 u44 44) u52 52),Z2811,Z3912⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4050,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1349,(R Z2168 u122 122),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨(R Z552 u44 44),Z4159,(R Z552 u44 44),(R Z552 u44 44)⟩,(R Z1476 u125 125),Z2353,Z3515⟩,⟨(R u50 Z849 50),Z1619,(R Z2644 u123 123),Z3778⟩,⟨(R u70 Z1093 70),(R Z1876 u5 5),Z2847,(R Z3936 u126 126)⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4076,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1382,Z2250,Z3317⟩,⟨(R u6 Z648 6),Z1505,Z2411,Z3598⟩,⟨Z905,(R u50 Z1699 50),(R Z2697 u114 114),Z3828⟩,⟨(R u71 Z1144 71),(R u70 Z1949 70),Z2898,Z3962⟩⟩,⟨⟨⟨Z434,(R Z4100 u126 126),Z434,Z434⟩,Z1404,Z2266,Z3373⟩,⟨(R u7 Z703 7),Z1541,Z2450,Z3653⟩,⟨Z954,Z1751,Z2753,Z3877⟩,⟨Z1194,(R u71 Z2004 71),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64),Z3999⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z35,Z4013,Z35,Z35⟩,Z1210,Z2028,Z3098⟩,⟨⟨Z459,Z4107,Z459,Z459⟩,Z1409,Z2272,Z3384⟩,⟨(R u71 Z720 71),Z1558,(R (R Z2461 u44 44) u64 64),Z3663⟩,⟨(R Z976 u52 52),Z1768,(R u50 Z2764 50),Z3883⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4036,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R Z1317 u122 122),(R (R (R Z2140 u41 41) u44 44) u58 58),(R u61 Z3166 61)⟩,⟨⟨Z510,Z4131,Z510,Z510⟩,Z1426,Z2329,Z3470⟩,⟨Z771,Z1581,(R (R (R u50 Z2567 50) u52 52) u58 58),Z3743⟩,⟨(R (R Z1051 u69 69) u81 81),Z1833,Z2819,Z3919⟩⟩,⟨⟨⟨(R u70 Z277 70),(R Z4061 u126 126),(R u70 Z277 70),(R u70 Z277 70)⟩,(R Z1371 u123 123),(R (R (R Z2193 u41 41) u44 44) u59 59),Z3296⟩,⟨⟨Z575,(R Z4165 u126 126),Z575,Z575⟩,Z1482,Z2362,Z3564⟩,⟨(R u50 Z858 50),Z1635,Z2680,Z3786⟩,⟨(R u70 Z1102 70),Z1905,Z2859,Z3944⟩⟩,⟨⟨⟨(R u71 (R u70 Z342 70) 71),Z4085,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1387,Z2255,Z3331⟩,⟨(R u70 Z664 70),Z1512,Z2420,Z3615⟩,⟨Z919,(R u50 Z1710 50),(R u61 Z2715 61),Z3859⟩,⟨(R u71 Z1155 71),(R u7 Z1967 7),Z2908,Z3970⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4018,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u121 Z1249 121),Z2043,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R Z469 u73 73),Z4112,(R Z469 u73 73),(R Z469 u73 73)⟩,Z1413,Z2276,Z3410⟩,⟨(R u71 Z727 71),Z1564,Z2478,Z3707⟩,⟨Z986,Z1780,Z2782,Z3898⟩⟩,⟨⟨⟨Z162,Z4042,Z162,Z162⟩,(R Z1321 u122 122),Z2156,Z3211⟩,⟨⟨(R Z526 u73 73),(R Z4145 u126 126),(R Z526 u73 73),(R Z526 u73 73)⟩,Z1456,Z2340,Z3486⟩,⟨Z787,Z1595,(R (R (R Z2618 u49 49) u52 52) u59 59),Z3759⟩,⟨(R u6 Z1071 6),Z1841,Z2834,Z3928⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4065,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1375,Z2203,Z3300⟩,⟨Z579,Z1493,Z2382,Z3570⟩,⟨(R (R Z894 u81 81) u114 114),Z1639,Z2690,Z3792⟩,⟨(R u7 Z1118 7),(R u6 Z1921 6),(R (R Z2884 u52 52) u64 64),Z3952⟩⟩,⟨⟨⟨(R u1 Z370 1),Z4091,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1391,Z2259,Z3339⟩,⟨(R u70 Z674 70),(R Z1531 u126 126),Z2425,Z3619⟩,⟨Z933,(R (R Z1742 u97 97) u114 114),Z2739,Z3863⟩,⟨Z1172,(R u7 Z1978 7),(R u121 Z2944 121),(R Z3975 u126 126)⟩⟩⟩,⟨⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z4027,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1283,Z2061,(R u61 (R u57 Z3111 57) 61)⟩,⟨⟨Z478,Z4118,Z478,Z478⟩,Z1417,Z2311,Z3417⟩,⟨Z739,Z1570,Z2485,Z3713⟩,⟨Z998,(R Z1798 u97 97),(R (R Z2805 u114 114) u126 126),Z3906⟩⟩,⟨⟨⟨Z188,Z4047,Z188,Z188⟩,(R (R Z1345 u25 25) u59 59),Z2165,Z3247⟩,⟨⟨Z532,(R Z4156 u126 126),Z532,Z532⟩,Z1466,Z2345,Z3509⟩,⟨(R (R Z814 u25 25) u49 49),(R Z1612 u64 64),Z2639,Z3763⟩,⟨(R u6 Z1077 6),Z1849,Z2843,Z3932⟩⟩,⟨⟨⟨(R u71 Z311 71),Z4073,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1379,(R Z2220 u123 123),Z3310⟩,⟨(R (R Z627 u69 69) u73 73),Z1499,Z2389,Z3577⟩,⟨Z900,Z1695,(R Z2694 u114 114),Z3824⟩,⟨(R u7 Z1130 7),(R u70 Z1938 70),Z2892,Z3958⟩⟩,⟨⟨⟨Z425,Z4097,Z425,Z425⟩,Z1395,Z2263,Z3353⟩,⟨Z686,Z1535,Z2435,Z3641⟩,⟨(R Z950 u81 81),Z1746,(R Z2750 u125 125),Z3874⟩,⟨Z1181,(R u71 Z1997 71),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),Z3989⟩⟩⟩,⟨⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z4032,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R (R Z1293 u25 25) u58 58),(R (R Z2112 u73 73) u97 97),(R u61 (R u57 Z3118 57) 61)⟩,⟨⟨Z493,Z4126,Z493,Z493⟩,Z1421,(R Z2325 u125 125),Z3434⟩,⟨Z755,Z1575,(R u50 Z2560 50),Z3719⟩,⟨Z1003,(R (R Z1823 u44 44) u52 52),Z2812,Z3914⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4052,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1354,(R Z2169 u122 122),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨(R Z553 u44 44),(R Z4160 u126 126),(R Z553 u44 44),(R Z553 u44 44)⟩,(R Z1477 u125 125),Z2356,Z3519⟩,⟨Z850,Z1620,(R Z2645 u123 123),Z3780⟩,⟨(R u70 Z1095 70),Z1880,Z2849,Z3937⟩⟩,⟨⟨⟨(R u7 (R u6 Z316 6) 7),Z4077,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1383,Z2251,Z3318⟩,⟨(R u6 Z650 6),Z1506,Z2414,Z3602⟩,⟨Z907,(R u50 Z1701 50),(R Z2699 u114 114),Z3829⟩,⟨(R u71 Z1146 71),(R u70 Z1950 70),Z2902,Z3964⟩⟩,⟨⟨⟨Z437,Z4101,Z437,Z437⟩,Z1405,Z2267,Z3375⟩,⟨(R u7 Z704 7),Z1543,(R (R Z2456 u44 44) u64 64),Z3654⟩,⟨Z957,Z1754,(R u50 Z2754 50),Z3878⟩,⟨Z1200,Z2011,(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4003⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
