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
private def s1846902 : Store4 := (node (node (node (node (node (node (lf 548899) (lf 3490135) (lf 548899) (lf 548899)) (lf 8781505959783715651750) (lf 128107668906121) (lf 1117020816129196200)) (node (node (lf 1253401) (lf 139648178307096) (lf 1253401) (lf 1253401)) (lf 35737953558569) (lf 132505178595529) (lf 9372022478413690945710)) (node (node (lf 14966579351) (lf 136353669906516) (lf 14966579351) (lf 14966579351)) (lf 11658630518499585654812) (lf 136904298930329) (lf 1153061708313116862)) (node (lf 101716168335525) (lf 141300197630113) (lf 140202699612367) (lf 3309863))) (node (node (node (lf 1679533) (lf 3424613) (lf 1679533) (lf 1679533)) (lf 106114751766697) (lf 128656686547147) (lf 1071986469458493610)) (node (node (lf 7969822190145161576596) (lf 126455917625396) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 106115288719541) (lf 51132995510293) (lf 141303419347121)) (node (node (lf 123708011454621) (lf 128658296356966) (lf 123708011454621) (lf 123708011454621)) (lf 35738356244527) (lf 999920078253867162) (lf 1157564758318907584)) (node (lf 8560118009301034107016) (lf 5704851525) (lf 123710025179345) (lf 3359031))) (node (node (node (lf 29139004497941) (lf 3342703) (lf 29139004497941) (lf 29139004497941)) (lf 1387141674337476644) (lf 15906480325) (lf 1957999)) (node (node (lf 2214830101) (lf 105565599039546) (lf 2214830101) (lf 2214830101)) (lf 106115288604825) (lf 1761367) (lf 25233924152)) (node (lf 3557105701) (lf 106115691372719) (lf 121510733455517) (lf 3178761)) (node (lf 4094009381) (lf 56630687948871) (lf 15705358563) (lf 3506497))) (node (node (node (lf 30238650343447) (lf 3309947) (lf 30238650343447) (lf 30238650343447)) (lf 1396146674501730326) (lf 16040714443) (lf 132507192090831)) (node (node (lf 8117414157133615939732) (lf 131954281152576) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 103916399583387) (lf 136903762043093) (lf 876635)) (node (lf 10846928735012546469922) (lf 35738356162593) (lf 52232909938719) (lf 3375385)) (node (lf 4228259887) (lf 1477224663142154248) (lf 1044962122311188646) (lf 3490121)))) (node (node (node (node (lf 145138219417609) (lf 3342685) (lf 145138219417609) (lf 145138219417609)) (lf 35737416605737) (lf 8560262138234951729288) (lf 13355938164705535279146)) (node (node (lf 10330428900450345598984) (lf 105564391079976) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279136297) (lf 132506252353741) (lf 62129856716849)) (node (node (lf 53328528793625) (lf 126458199326806) (lf 53328528793625) (lf 53328528793625)) (lf 106115557187741) (lf 9150593986187843240088) (lf 141304358969569)) (node (lf 128105521160359) (lf 9445602264933595480224) (lf 8265145767599913156766) (lf 3457321))) (node (node (node (lf 1695903) (lf 3408231) (lf 1695903) (lf 1695903)) (lf 864788446912544936) (lf 6241787981) (lf 7584194667)) (node (node (lf 1269787) (lf 1474612) (lf 1269787) (lf 1269787)) (lf 106115288719529) (lf 1531274456545656852) (lf 9445818464107210014896)) (node (node (lf 1008911880453079196) (lf 139653412798566) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 35738356211743) (lf 1810525) (lf 3195139)) (node (lf 102816082665643) (lf 116561924391109) (lf 123709890961617) (lf 3506487))) (node (node (node (lf 10537345173) (lf 3457393) (lf 10537345173) (lf 10537345173)) (lf 11363464596172608667668) (lf 5436465223) (lf 62129856897103)) (node (node (lf 6241361941) (lf 123157785346106) (lf 6241361941) (lf 6241361941)) (lf 7084382990303170461848) (lf 188022327394326) (lf 141303956185305)) (node (lf 11544101029) (lf 140200686117023) (lf 1008927827197264028) (lf 3195149)) (node (lf 11611234469) (lf 118211393167559) (lf 23891312676) (lf 3457347))) (node (node (node (lf 1252030385236410391) (lf 3441023) (lf 1252030385236410391) (lf 1252030385236410391)) (lf 105015777091751) (lf 8781650092566125297862) (lf 132507192058031)) (node (node (lf 6375612447) (lf 123158724870216) (lf 6375612447) (lf 6375612447)) (lf 855787295844221098) (lf 123709622509721) (lf 2089087)) (node (lf 127005875314855) (lf 11806208974138999439392) (lf 123710025195735) (lf 3522841)) (node (lf 7449468967) (lf 110514274869385) (lf 132506789404873) (lf 3211601)))) (node (node (node (node (lf 11275534473) (lf 3408225) (lf 11275534473) (lf 11275534473)) (lf 11215908654132681343016) (lf 58829040083011) (lf 130307900334251)) (node (node (lf 88520954929289) (lf 1376296) (lf 88520954929289) (lf 88520954929289)) (lf 66524816023605) (lf 1080987069898653896) (lf 1657386792527724592)) (node (node (lf 53330676293661) (lf 1753174) (lf 53330676293661) (lf 53330676293661)) (lf 106115557138589) (lf 6376104027) (lf 141304358772929)) (node (lf 128105521160357) (lf 5033730115) (lf 53332690051153) (lf 3178801))) (node (node (node (lf 1269909) (lf 3539303) (lf 1269909) (lf 1269909)) (lf 12282405043) (lf 14027432139) (lf 7584194605)) (node (node (lf 14698127515) (lf 116560447045686) (lf 14698127515) (lf 14698127515)) (lf 136901614297257) (lf 119311307415701) (lf 9445818463007429755056)) (node (node (lf 1306066984232058915) (lf 136355548954736) (lf 1306066984232058915) (lf 1306066984232058915)) (lf 69823216705591) (lf 53332555767885) (lf 3326211)) (node (lf 102266259734699) (lf 1630279) (lf 141302345375905) (lf 3277117))) (node (node (node (lf 14295474325) (lf 3408249) (lf 14295474325) (lf 14295474325)) (lf 846777897163571348) (lf 7449731143) (lf 61030076833871)) (node (node (lf 12684861595) (lf 136351925076026) (lf 12684861595) (lf 12684861595)) (lf 9150449853405299277976) (lf 999917878962176198) (lf 140754200363224)) (node (lf 30239321546787) (lf 140200551866543) (lf 53332690034775) (lf 3326221)) (node (lf 12685025453) (lf 117661570236615) (lf 196819964190758) (lf 3162439))) (node (node (node (lf 100615985504407) (lf 100065759117336) (lf 100615985504407) (lf 100615985504407)) (lf 828762948696850582) (lf 53331750395977) (lf 131407411994831)) (node (node (lf 10805829787) (lf 136352864600136) (lf 10805829787) (lf 10805829787)) (lf 855786745484361882) (lf 123709622493385) (lf 1720444884026638398)) (node (lf 126456052433063) (lf 106115691389089) (lf 123710025162959) (lf 3178785)) (node (lf 12819243183) (lf 128106595147913) (lf 128108608430249) (lf 3424597)))) (node (node (node (node (lf 630829) (lf 3514795) (lf 630829) (lf 630829)) (lf 132503030849709) (lf 129206509478091) (lf 131407411765419)) (node (node (lf 119307280490633) (lf 105565196386356) (lf 119307280490633) (lf 119307280490633)) (lf 35737953443865) (lf 14698602707) (lf 132507192074417)) (node (node (lf 106113677910169) (lf 128657893703776) (lf 106113677910169) (lf 106113677910169)) (lf 851282596235411612) (lf 121510733439179) (lf 141303419248833)) (node (lf 8560118009301034123428) (lf 46734412128323) (lf 12986944728738600452128) (lf 3424565))) (node (node (node (lf 1466523) (lf 3309933) (lf 1466523) (lf 1466523)) (lf 1499315) (lf 14027432133) (lf 131957302051020)) (node (node (lf 120409073901723) (lf 131953610063926) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184565) (lf 990910679573217428) (lf 15168323762)) (node (lf 3020202019) (lf 106115691405495) (lf 123709890978005) (lf 3482023)) (node (lf 3288703019) (lf 56630151028807) (lf 9445746397716005126304) (lf 3375425))) (node (node (node (lf 117110136316053) (lf 3506553) (lf 117110136316053) (lf 117110136316053)) (lf 1499191) (lf 14966989007) (lf 110621361578709332567638062)) (node (node (lf 14832378013) (lf 117660629778496) (lf 14832378013) (lf 14832378013)) (lf 105016045559987) (lf 999917878962077846) (lf 1153058409375531192)) (node (lf 56628540153895) (lf 7084410014100092207262) (lf 69825498701911) (lf 3260687)) (node (lf 15906349229) (lf 1646665) (lf 128108608643271) (lf 3375433))) (node (node (node (lf 14429708439) (lf 126454038577176) (lf 14429708439) (lf 14429708439)) (lf 35737953558581) (lf 12396716465226540220488) (lf 140203773452495)) (node (node (lf 10671579287) (lf 123159530176596) (lf 10671579287) (lf 10671579287)) (lf 33539064504365) (lf 119311307448473) (lf 140203773386943)) (node (lf 10920724715757726105608) (lf 141300197744801) (lf 140202833862815) (lf 3195173)) (node (lf 16040452267) (lf 128107668906181) (lf 136904835670185) (lf 3359063))))) (node (node (node (node (node (lf 17314627618) (lf 3539287) (lf 17314627618) (lf 17314627618)) (lf 1450033) (lf 8560262142083443769540) (lf 1117024664621220008)) (node (node (lf 31337759301653) (lf 98967321215016) (lf 31337759301653) (lf 31337759301653)) (lf 35737953558553) (lf 132506252353743) (lf 1974385)) (node (node (lf 14966841503) (lf 1736788) (lf 14966841503) (lf 14966841503)) (lf 11658617006051033448476) (lf 136903761928345) (lf 1153061708313116862)) (node (lf 128104447402149) (lf 7121298999747529801888) (lf 140202699612319) (lf 3375401))) (node (node (node (lf 13691617436) (lf 3457381) (lf 13691617436) (lf 13691617436)) (lf 132503030833321) (lf 1679437) (lf 1062978719843958954)) (node (node (lf 7969822186296669536392) (lf 128654940913716) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 101717107974313) (lf 186923151433796) (lf 141303419314385)) (node (node (lf 123708011454617) (lf 131956831289446) (lf 123708011454617) (lf 123708011454617)) (lf 35738356244511) (lf 999920078253801626) (lf 1157561459784024256)) (node (lf 1400875) (lf 5704884293) (lf 141302345490649) (lf 3408183))) (node (node (node (lf 46731190542357) (lf 3375473) (lf 46731190542357) (lf 46731190542357)) (lf 1387141674337476628) (lf 15906611405) (lf 62129856929895)) (node (node (lf 4093911069) (lf 109963645616186) (lf 4093911069) (lf 4093911069)) (lf 136902151184553) (lf 52232641372183) (lf 25233924152)) (node (lf 3557138469) (lf 106115691372703) (lf 123709890928845) (lf 3211529)) (node (lf 7315234853) (lf 12027664488512367419458) (lf 7315431461) (lf 3522881))) (node (node (node (lf 47830836387863) (lf 3416479) (lf 47830836387863) (lf 47830836387863)) (lf 11437260579666835849238) (lf 14966972615) (lf 132507192090799)) (node (node (lf 1302559) (lf 136352327729216) (lf 1302559) (lf 1302559)) (lf 105015911276715) (lf 119311441764505) (lf 876603)) (node (lf 10847144907794660253730) (lf 11806208975238779568176) (lf 69825364418639) (lf 3408153)) (node (lf 7449485359) (lf 1477224663142137864) (lf 1071984270166769830) (lf 3195211)))) (node (node (node (node (lf 145140366901257) (lf 3318163) (lf 145140366901257) (lf 145140366901257)) (lf 62125695672361) (lf 8560262142083443769480) (lf 131407546245323)) (node (node (lf 10330428900450345582600) (lf 123156577386536) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 66524279136281) (lf 132506252353737) (lf 1657386792662171728)) (node (node (lf 53330676293663) (lf 128657222615126) (lf 53330676293663) (lf 53330676293663)) (lf 103916399665325) (lf 9150593986187843141784) (lf 141304358969537)) (node (lf 128104447402121) (lf 9445602264933327044768) (lf 9371954918371161129118) (lf 3522857))) (node (node (node (lf 1695919) (lf 3424615) (lf 1695919) (lf 1695919)) (lf 1080961229026328744) (lf 6241755205) (lf 7315742797)) (node (node (lf 1270064574955225115) (lf 139650057355316) (lf 1270064574955225115) (lf 1270064574955225115)) (lf 106115288719513) (lf 1531274456545656852) (lf 8892402629997261095088)) (node (node (lf 1008911880453079192) (lf 131957099724906) (lf 1008911880453079192) (lf 1008911880453079192)) (lf 69823350956087) (lf 53332555817045) (lf 3219847)) (node (lf 129204361732267) (lf 13691846853) (lf 141302345474265) (lf 3522871))) (node (node (node (lf 12147957909) (lf 3482023) (lf 12147957909) (lf 12147957909)) (lf 103916265447573) (lf 6376005711) (lf 62129856897071)) (node (node (lf 6241624093) (lf 126456320278586) (lf 6241624093) (lf 6241624093)) (lf 9150449853405433594024) (lf 1540282755446259734) (lf 141303956185273)) (node (lf 12080971941) (lf 105015911309487) (lf 995415378645057692) (lf 3244301)) (node (lf 12684992683) (lf 127007486189767) (lf 1892455) (lf 3490115))) (node (node (node (lf 10671562903) (lf 3473791) (lf 10671562903) (lf 10671562903)) (lf 105015777091735) (lf 1712209) (lf 140203907735759)) (node (node (lf 2080595991) (lf 126457259802696) (lf 2080595991) (lf 2080595991)) (lf 855787295844221082) (lf 136903762043081) (lf 8523735135)) (node (lf 127005875364007) (lf 106115691421857) (lf 123710025195727) (lf 3162395)) (node (lf 7449600047) (lf 119311039013063) (lf 132506789404841) (lf 3342673)))) (node (node (node (node (lf 13423018121) (lf 3440993) (lf 13423018121) (lf 13423018121)) (lf 11216124826914795126824) (lf 12175256455500821782594) (lf 130307900137643)) (node (node (lf 101715094462601) (lf 139649252048936) (lf 101715094462601) (lf 101715094462601)) (lf 31339638497305) (lf 14430150867) (lf 132507192107241)) (node (node (lf 53330676293657) (lf 136354072559706) (lf 53330676293657) (lf 53330676293657)) (lf 864795044787683500) (lf 12765570287955624935450) (lf 141303956250849)) (node (lf 128104447385737) (lf 1450199766641705027) (lf 53332555735073) (lf 3211569))) (node (node (node (lf 1466517) (lf 3391851) (lf 1466517) (lf 1466517)) (lf 12550840499) (lf 13758980293) (lf 13429734148749316948012)) (node (node (lf 120409073885339) (lf 123157516910646) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297241) (lf 121510330671253) (lf 1859795)) (node (node (lf 1351717) (lf 1966192) (lf 1351717) (lf 1351717)) (lf 69823216672815) (lf 53332555767837) (lf 3350935)) (node (lf 128654538801323) (lf 47833655337027) (lf 9445746397716005191888) (lf 3277119))) (node (node (node (lf 14295670933) (lf 3424633) (lf 14295670933) (lf 14295670933)) (lf 828761849185206420) (lf 7449862223) (lf 61030076833839)) (node (node (lf 14832345243) (lf 1523770) (lf 14832345243) (lf 14832345243)) (lf 1531963) (lf 8191327264458147414166) (lf 140754200363192)) (node (lf 56627600613411) (lf 140200551866527) (lf 53332690034767) (lf 3162383)) (node (lf 15906250925) (lf 126457663258823) (lf 1612349146650951718) (lf 3211591))) (node (node (node (lf 118208171548823) (lf 102264782405656) (lf 118208171548823) (lf 118208171548823)) (lf 855785096552431766) (lf 62127843418185) (lf 131407411994799)) (node (node (lf 10805829783) (lf 1638472) (lf 10805829783) (lf 10805829783)) (lf 1548349) (lf 136904298930389) (lf 141304358887647)) (node (lf 1384489) (lf 141300197744825) (lf 140202833862871) (lf 3277089)) (node (lf 16040468655) (lf 119311039013061) (lf 136905372803273) (lf 3473749)))) (node (node (node (node (lf 147339658756124) (lf 3539297) (lf 147339658756124) (lf 147339658756124)) (lf 106114751783081) (lf 129207314784459) (lf 129207851638955)) (node (node (lf 101715631349897) (lf 116560312827956) (lf 101715631349897) (lf 101715631349897)) (lf 66524816023593) (lf 1761491) (lf 141303419363537)) (node (node (lf 123705863954585) (lf 131956428636256) (lf 123705863954585) (lf 123705863954585)) (lf 864795044384964764) (lf 121510733373595) (lf 1157564758855909600)) (node (lf 8560081976655523119240) (lf 5167947843) (lf 1585320401457250336) (lf 3473717))) (node (node (node (lf 1728667) (lf 3342701) (lf 1728667) (lf 1728667)) (lf 1532083) (lf 14832771277) (lf 131957302050988)) (node (node (lf 14698373275) (lf 136351656640566) (lf 14698373275) (lf 14698373275)) (lf 101716973658265) (lf 972894631594852500) (lf 2039929)) (node (lf 3557072931) (lf 106115691405487) (lf 123709890977997) (lf 3514795)) (node (lf 3288703013) (lf 56630687899719) (lf 9445746397715736690848) (lf 3408193))) (node (node (node (lf 117110136348821) (lf 3539321) (lf 117110136348821) (lf 117110136348821)) (lf 34638307581975) (lf 16040730831) (lf 110621361574202983892762670)) (node (node (lf 12684861589) (lf 123158187999296) (lf 12684861589) (lf 12684861589)) (lf 105016045559979) (lf 999917328870719638) (lf 1040491)) (node (lf 56628003266595) (lf 9371810785588483047582) (lf 53332690001951) (lf 3293455)) (node (lf 8707709976289488486564) (lf 40136939708425) (lf 128108608643239) (lf 3408201))) (node (node (node (lf 14429905047) (lf 131951596797976) (lf 14429905047) (lf 14429905047)) (lf 31339772813353) (lf 114912858317001) (lf 140203773452463)) (node (node (lf 12819095707) (lf 126458065109076) (lf 12819095707) (lf 12819095707)) (lf 33539064504349) (lf 136903762026649) (lf 140754603065566)) (node (lf 10920724719606218145800) (lf 141300197728441) (lf 122610245099727) (lf 3227941)) (node (lf 12819226791) (lf 119310502109321) (lf 1117024664621465800) (lf 3408215))))) (node (node (node (node (node (lf 1122313) (lf 3359067) (lf 1122313) (lf 1122313)) (lf 62125695688745) (lf 7969930299079227113608) (lf 1925227)) (node (node (lf 10330428900450345598996) (lf 100066832859176) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 66524816023607) (lf 123709085556937) (lf 62129856946257)) (node (node (lf 8191210140627843104918) (lf 139652204838996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 106115557187765) (lf 9150593986187843240136) (lf 140203706269886)) (node (lf 101716705222823) (lf 9445602264933595545776) (lf 140202699579599) (lf 3408169))) (node (node (node (lf 148439304618014) (lf 3539301) (lf 148439304618014) (lf 148439304618014)) (lf 132504104607917) (lf 5167996997) (lf 1071985919098699946)) (node (node (lf 7969822190145161576584) (lf 131953475846196) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 101717107974297) (lf 186923151433748) (lf 141303419314353)) (node (node (lf 864779649745649816) (lf 136354877866086) (lf 864779649745649816) (lf 864779649745649816)) (lf 69823350956091) (lf 990912328639266970) (lf 3162371)) (node (lf 25841543503907) (lf 11953868503918762827842) (lf 141302345490641) (lf 3424567))) (node (node (node (lf 46732801155093) (lf 3408241) (lf 46732801155093) (lf 46732801155093)) (lf 1387139475112755220) (lf 8707854109071898132676) (lf 62129856929871)) (node (node (lf 6241394717) (lf 116560715481146) (lf 6241394717) (lf 6241394717)) (lf 136902151184537) (lf 188022797295686) (lf 25233924152)) (node (lf 10773132750418941878306) (lf 140200686117047) (lf 1008927827197329612) (lf 3227913)) (node (lf 7315365933) (lf 12027736546106405347394) (lf 23891640388) (lf 3547567))) (node (node (node (lf 47832447000599) (lf 3359103) (lf 47832447000599) (lf 47832447000599)) (lf 1396149973036613654) (lf 16040714439) (lf 140203907735783)) (node (node (lf 2214846487) (lf 1572928) (lf 2214846487) (lf 2214846487)) (lf 105015911276699) (lf 123709622509769) (lf 745531)) (node (lf 100617059377319) (lf 11806208975238779568160) (lf 69825364418591) (lf 3424537)) (node (lf 3154468903) (lf 114912455614661) (lf 1071983720075411622) (lf 3342667)))) (node (node (node (node (lf 145140367032329) (lf 3342687) (lf 145140367032329) (lf 145140367032329)) (lf 62126769446957) (lf 8560262142083443753096) (lf 131407546245291)) (node (node (lf 88520954929301) (lf 126455112319016) (lf 88520954929301) (lf 88520954929301)) (lf 35737953542185) (lf 1008921229322191048) (lf 1657386792662171696)) (node (node (lf 35736342732825) (lf 131955757547606) (lf 35736342732825) (lf 35736342732825)) (lf 103916399665309) (lf 9150593986187708924056) (lf 141304358904033)) (node (lf 97318121808009) (lf 9445602263833815416992) (lf 9371954918370892693662) (lf 3195179))) (node (node (node (lf 13825851550) (lf 3457383) (lf 13825851550) (lf 13825851550)) (lf 1080969475564880044) (lf 7315497029) (lf 7315742765)) (node (node (lf 120407194837147) (lf 102266795671606) (lf 120407194837147) (lf 120407194837147)) (lf 136902151184567) (lf 121510599237829) (lf 9445818464107209818288)) (node (node (lf 2617548835) (lf 136355146301546) (lf 2617548835) (lf 2617548835)) (lf 69823350956079) (lf 53332555817037) (lf 3227907)) (node (lf 129205167038635) (lf 14228717765) (lf 141302345474257) (lf 3391803))) (node (node (node (lf 14295441557) (lf 3252619) (lf 14295441557) (lf 14295441557)) (lf 103915996881045) (lf 6375989323) (lf 69826572574799)) (node (node (lf 10805813403) (lf 128655343566906) (lf 10805813403) (lf 10805813403)) (lf 9150449853405433594008) (lf 122610110881991) (lf 141303956054201)) (node (lf 12081004709) (lf 105015911309471) (lf 1008927826794610844) (lf 3260685)) (node (lf 15906218155) (lf 127008023060679) (lf 61029808136231) (lf 3178821))) (node (node (node (lf 12282175639) (lf 92369177608216) (lf 12282175639) (lf 12282175639)) (lf 855785096552530086) (lf 53331750412361) (lf 140203907735727)) (node (node (lf 4228112407) (lf 128656283091016) (lf 4228112407) (lf 4228112407)) (lf 855787295844155546) (lf 119311441666201) (lf 8523735103)) (node (lf 100067236446375) (lf 141300197744829) (lf 140202833862875) (lf 3195163)) (node (lf 11879702699) (lf 128107668906183) (lf 136904835915977) (lf 3375445)))) (node (node (node (node (lf 13423149193) (lf 3473761) (lf 13423149193) (lf 13423149193)) (lf 97318524526761) (lf 12175328519692063703115) (lf 131407411962059)) (node (node (lf 119307280507017) (lf 100067638165556) (lf 119307280507017) (lf 119307280507017)) (lf 66524279119913) (lf 14698586323) (lf 141303419363561)) (node (node (lf 10625612834976808796184) (lf 1785946) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 864795044787683484) (lf 122610379350219) (lf 141303956250817)) (node (lf 128104984289417) (lf 1613893) (lf 1585320401457348688) (lf 3375413))) (node (node (node (lf 1269911) (lf 3441003) (lf 1269911) (lf 1269911)) (lf 1482931) (lf 14832738507) (lf 132507057873101)) (node (node (lf 12550660251) (lf 126456051843126) (lf 12550660251) (lf 12550660251)) (lf 106115288703145) (lf 990910679573217476) (lf 1859763)) (node (node (lf 29139809902627) (lf 2031736) (lf 29139809902627) (lf 29139809902627)) (lf 96114251527134608856825886) (lf 12839366271999406604316) (lf 3416479)) (node (lf 128655344124075) (lf 56629748359235) (lf 8302034753247350751392) (lf 3309887))) (node (node (node (lf 99516339658901) (lf 3449251) (lf 99516339658901) (lf 99516339658901)) (lf 846776247694688404) (lf 14027448523) (lf 69826438291535)) (node (node (lf 10805813397) (lf 109964048269376) (lf 10805813397) (lf 10805813397)) (lf 4094124075) (lf 999917878962176150) (lf 140754200232120)) (node (lf 30239724216359) (lf 140200551833775) (lf 53332690034719) (lf 3211535)) (node (lf 12684992677) (lf 126458200129735) (lf 196819494158374) (lf 3227975))) (node (node (node (lf 118209782161559) (lf 105563317338136) (lf 118209782161559) (lf 118209782161559)) (lf 855784546461073558) (lf 62128917192781) (lf 140203773485263)) (node (node (lf 12819112095) (lf 117661971955796) (lf 12819112095) (lf 12819112095)) (lf 35738222026805) (lf 123709622493337) (lf 141304358887615)) (node (lf 26940786663461) (lf 106115691323553) (lf 123710025162911) (lf 3359011)) (node (lf 11745452199) (lf 128107132035269) (lf 136905372803241) (lf 3490133)))) (node (node (node (node (lf 1417373) (lf 3375461) (lf 1417373) (lf 1417373)) (lf 132503030849705) (lf 129207314800843) (lf 1071986469458690250)) (node (node (lf 6789122479188201341064) (lf 117659824472116) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524816023577) (lf 1794259) (lf 141303419347177)) (node (node (lf 123708011454623) (lf 136354475212896) (lf 123708011454623) (lf 123708011454623)) (lf 1564735) (lf 122610245001371) (lf 1157564758855909568)) (node (lf 8560118005452542083208) (lf 5704818755) (lf 1585320401323032608) (lf 3506485))) (node (node (node (lf 945853788618670228) (lf 3285391) (lf 945853788618670228) (lf 945853788618670228)) (lf 1482805) (lf 15906513101) (lf 130307833036972)) (node (node (lf 981886983952629915) (lf 1490998) (lf 981886983952629915) (lf 981886983952629915)) (lf 136901614280873) (lf 990909030104334484) (lf 3080313)) (node (lf 29140078370853) (lf 106115691405471) (lf 123709890977949) (lf 3547567)) (node (lf 4094042157) (lf 47834057990211) (lf 9445746396616225063072) (lf 3440961))) (node (node (node (lf 954862087519273109) (lf 3187075) (lf 954862087519273109) (lf 954862087519273109)) (lf 1396149973103861798) (lf 13893198023) (lf 132507192090855)) (node (node (lf 14832345237) (lf 126456722931776) (lf 14832345237) (lf 14832345237)) (lf 105016045559963) (lf 123709622509781) (lf 1040475)) (node (lf 56628540137507) (lf 1581121) (lf 69825498701903) (lf 3326223)) (node (lf 1433647) (lf 1477224663142154308) (lf 1071984270166999238) (lf 3424585))) (node (node (node (lf 118209782210711) (lf 136349643374616) (lf 118209782210711) (lf 118209782210711)) (lf 31339772813337) (lf 132505178595533) (lf 8855513644349823500462)) (node (node (lf 14966579355) (lf 128657088397396) (lf 14966579355) (lf 14966579355)) (lf 35738221977645) (lf 136904298930377) (lf 140754603065534)) (node (lf 10920724719606218129416) (lf 106115557105825) (lf 140202699612375) (lf 3326245)) (node (lf 16040452263) (lf 128106595131529) (lf 1117024664621465768) (lf 3424599))))) (node (node (node (node (node (lf 40134926082057) (lf 3277149) (lf 40134926082057) (lf 40134926082057)) (lf 62126769446959) (lf 8560226109437932765320) (lf 7449976939)) (node (node (lf 10330428896601853558792) (lf 102265856147496) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339772715033) (lf 132505178579145) (lf 62129856946225)) (node (node (lf 1318945) (lf 123159664394326) (lf 1318945) (lf 1318945)) (lf 106115557187757) (lf 8265118743802991411352) (lf 141304358969585)) (node (lf 101716168335497) (lf 9445602264933595545760) (lf 140202699579551) (lf 3424553))) (node (node (node (lf 1433759) (lf 3359079) (lf 1433759) (lf 1433759)) (lf 132504104607913) (lf 5436448837) (lf 1941613)) (node (node (lf 7969822190145161560200) (lf 136351522422836) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 136901614297269) (lf 186922681532436) (lf 9445818464107210014928)) (node (node (lf 1008894837821505688) (lf 1884262) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 35738356211759) (lf 999919527894007962) (lf 3187075)) (node (lf 10994520702001000833058) (lf 117111747322053) (lf 123710025113761) (lf 3473719))) (node (node (node (lf 46732801187861) (lf 3441009) (lf 46732801187861) (lf 46732801187861)) (lf 1387141674136010772) (lf 1695823) (lf 69826572574823)) (node (node (lf 4093878293) (lf 117660227125306) (lf 4093878293) (lf 4093878293)) (lf 136901614182553) (lf 188022797295638) (lf 25233924152)) (node (lf 99517413531813) (lf 140200686117039) (lf 1008927827197329564) (lf 3178765)) (node (lf 11879686315) (lf 12027736550504854511682) (lf 23891640356) (lf 3391811))) (node (node (node (lf 47832447049751) (lf 3383707) (lf 47832447049751) (lf 47832447049751)) (lf 101717107957927) (lf 16040845519) (lf 132507192058063)) (node (node (lf 4228128799) (lf 116561655005256) (lf 4228128799) (lf 4228128799)) (lf 105015911211163) (lf 136904298930391) (lf 1702429935492874298)) (node (lf 127005338443943) (lf 11806208975238511067168) (lf 105785658228184424664121374) (lf 3490073)) (node (lf 4228243495) (lf 128106595147973) (lf 136905372803303) (lf 3178833)))) (node (node (node (node (lf 110512261243017) (lf 3375457) (lf 110512261243017) (lf 110512261243017)) (lf 62126769446953) (lf 1663051) (lf 130307900334283)) (node (node (lf 84122774184073) (lf 131952670539816) (lf 84122774184073) (lf 84122774184073)) (lf 35737953542169) (lf 1080987069898670284) (lf 1657386792661942320)) (node (node (lf 53328528777241) (lf 136353804124246) (lf 53328528777241) (lf 53328528777241)) (lf 106115557138605) (lf 1794139) (lf 141304358904001)) (node (lf 128104984289445) (lf 4765294659) (lf 1843297) (lf 3309867))) (node (node (node (lf 1237141) (lf 3506535) (lf 1237141) (lf 1237141)) (lf 1080969475564880040) (lf 7315628109) (lf 7584194637)) (node (node (lf 12550643867) (lf 105565330604086) (lf 12550643867) (lf 12550643867)) (lf 101717107875993) (lf 121510599237781) (lf 9445818464106941382832)) (node (node (lf 2886000675) (lf 1917034) (lf 2886000675) (lf 2886000675)) (lf 69823350956063) (lf 53332555816989) (lf 3260675)) (node (lf 129205167055019) (lf 14228750533) (lf 141302345474209) (lf 3178813))) (node (node (node (lf 12147990677) (lf 3375481) (lf 12147990677) (lf 12147990677)) (lf 846777897163571364) (lf 6375989319) (lf 69826572574767)) (node (node (lf 10537361557) (lf 131953878499386) (lf 10537361557) (lf 10537361557)) (lf 9150449853405433495704) (lf 122609976533143) (lf 136904835801273)) (node (lf 1368103) (lf 140200551866551) (lf 1826911) (lf 3293453)) (node (lf 11879686309) (lf 127008023109831) (lf 196819964190790) (lf 3342661))) (node (node (node (lf 14429659287) (lf 98966247473176) (lf 14429659287) (lf 14429659287)) (lf 855785096552530070) (lf 62128917192783) (lf 140203773485287)) (node (node (lf 6375596055) (lf 131954818023496) (lf 6375596055) (lf 6375596055)) (lf 846779546229620890) (lf 136903762043033) (lf 8523604031)) (node (lf 126455515512999) (lf 106115691389105) (lf 123710025195679) (lf 3277083)) (node (lf 11879702695) (lf 119310502125705) (lf 136904835915945) (lf 3391829)))) (node (node (node (node (lf 368669) (lf 3490145) (lf 368669) (lf 368669)) (lf 106114751783085) (lf 120410416455883) (lf 131407411962027)) (node (node (lf 88520954912905) (lf 102266661453876) (lf 88520954912905) (lf 88520954912905)) (lf 66524279119897) (lf 1745107) (lf 132507192074449)) (node (node (lf 10625756950164884652056) (lf 126458870415456) (lf 10625756950164884652056) (lf 10625756950164884652056)) (lf 864795044787617948) (lf 122610379350171) (lf 141303956119745)) (node (lf 6789194545579406164104) (lf 4899512387) (lf 1585320401457348640) (lf 3391797))) (node (node (node (lf 1466519) (lf 3178861) (lf 1466519) (lf 1466519)) (lf 12550856883) (lf 15906480331) (lf 132507057873069)) (node (node (lf 14698143899) (lf 128655075131446) (lf 14698143899) (lf 14698143899)) (lf 106115288703129) (lf 8117540287063797563540) (lf 1728691)) (node (node (lf 2751766563) (lf 2080894) (lf 2751766563) (lf 2751766563)) (lf 96114251522628260181950494) (lf 12839352759550854397980) (lf 3449251)) (node (lf 1417261) (lf 47834058006599) (lf 9445746397716005191840) (lf 3350935))) (node (node (node (lf 117108525703317) (lf 3473785) (lf 117108525703317) (lf 117108525703317)) (lf 846777897163456660) (lf 14027448519) (lf 69826438291503)) (node (node (lf 12684894365) (lf 116561118134336) (lf 12684894365) (lf 12684894365)) (lf 11584834534455803985946) (lf 972895731106496662) (lf 136904768684216)) (node (lf 56628003282983) (lf 140200551833759) (lf 53332690001999) (lf 3244303)) (node (lf 15906218149) (lf 126458200178887) (lf 131407277777123) (lf 3342663))) (node (node (node (lf 12282224791) (lf 116558433779736) (lf 12282224791) (lf 12282224791)) (lf 1515577) (lf 62128917192777) (lf 140203773485231)) (node (node (lf 14966595743) (lf 119860995244116) (lf 14966595743) (lf 14966595743)) (lf 35738222026797) (lf 136903762026697) (lf 141304358756543)) (node (lf 10920724719606218145828) (lf 141300197744817) (lf 140202833862863) (lf 3178789)) (node (lf 12819226795) (lf 114912455598217) (lf 132506789159081) (lf 3539285)))) (node (node (node (node (lf 1679517) (lf 3391845) (lf 1679517) (lf 1679517)) (lf 132504104607919) (lf 119860593524939) (lf 1071986469458690218)) (node (node (lf 7969714099905612644488) (lf 123157382692916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279021593) (lf 1744981) (lf 132507057856721)) (node (node (lf 106113677893785) (lf 1835104) (lf 106113677893785) (lf 106113677893785)) (lf 35738356244535) (lf 999920078253867210) (lf 1157564758855778496)) (node (lf 8560118009301034123400) (lf 5167980613) (lf 141302345490653) (lf 3522869))) (node (node (node (lf 1220629) (lf 3309935) (lf 1220629) (lf 1220629)) (lf 33538661720085) (lf 14832738501) (lf 131957301805228)) (node (node (lf 1286173) (lf 139650191573046) (lf 1286173) (lf 1286173)) (lf 136901614280857) (lf 990910679573102740) (lf 25233924152)) (node (lf 3020234789) (lf 140200686117051) (lf 121510733455565) (lf 3383707)) (node (lf 7315267629) (lf 56630687883331) (lf 15772475619) (lf 3473729))) (node (node (node (lf 1237015) (lf 3219847) (lf 1237015) (lf 1237015)) (lf 1396149973103861782) (lf 14966972619) (lf 140203907735787)) (node (node (lf 14832607389) (lf 128655746220096) (lf 14832607389) (lf 14832607389)) (lf 103916399648923) (lf 119311441764553) (lf 1040443)) (node (lf 56628540203047) (lf 35738356260913) (lf 69825498701855) (lf 3277079)) (node (lf 3288719399) (lf 1477220814650114056) (lf 1071984270166999206) (lf 3457353))) (node (node (node (lf 963870386419859607) (lf 1245208) (lf 963870386419859607) (lf 963870386419859607)) (lf 66524279136309) (lf 123709085573321) (lf 9372026984762097385646)) (node (node (lf 12819095703) (lf 131955623329876) (lf 12819095703) (lf 12819095703)) (lf 35738221977629) (lf 123709622395033) (lf 140754602934462)) (node (lf 97318121824421) (lf 141300197695649) (lf 122610245099679) (lf 3162407)) (node (lf 16040583343) (lf 128107668971721) (lf 1080992019110232232) (lf 3473751))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x24e613f82851131 0x24e445782911129 0x24f614d88849277 0x1b1249fc291115d) (w 0x16425d46c5850a 0x250e03a84d69283 0x924a2c3b10ba9 0x217c3aa49478eaa)) (q (w 0x252600180250e52 0x13424a5c15d02be 0xc14175494d879a 0x160428f494f8466) (w 0x209c2e74951883a 0x255642e87e692a7 0x255e39f884f0d79 0x256e26289598ff2))) (q (q (w 0x171a4aac9550ea5 0x1e824aec6270266 0x2586427895f90ce 0x2596361896384ba) (w 0x1c944b3c85d0e8d 0x25ae00189698036 0x1742392c7250005 0x1cac3a4496d8c86)) (q (w 0x1d543a4c01b0e57 0x25be33a802c8eab 0x10dc01149718cee 0x25ce30f862503b2) (w 0x25a24bac23b05e1 0x254a4b4c0030286 0x1cfc3f649538e7e 0x25e62df86b892ef)))) (q (q (q (w 0x25ee39a87970485 0x160c4bec5810059 0x2606221861c92ff 0x12944bbc9770ff1) (w 0x260e0328045098e 0x128a4c2c15904b9 0x19412f49878742 0x262e39c88229313)) (q (w 0xbaa4c6c8570b8a 0x2ec290498f867a 0xbac08185209323 0x265624b86b89327) (w 0x265e1a985870e09 0x1e9c4ccc84b1059 0x2676033894a9337 0x207c4cfc86310a1))) (q (q (w 0x268e1a8802c9343 0x6a417649a586a6 0x1adc16f8520934f 0x209c433878285bf) (w 0x17444d5c1771353 0x9e410781590282 0x26be21b8524935b 0x26c621b81cd0045)) (q (w 0xb24d9c7070df5 0x26de23289b583fe 0x26e624984e109a9 0x17224ddc30f0045) (w 0x219c41349bd8742 0x9142ea8795137f 0x9c24e0c27b02b2 0x1e5a4e1c231054e))))) (q (q (q (q (w 0x2716361899f933e 0x271e24984df09ad 0x1d5c3eac84d0fa9 0x131422985ce9393) (w 0x1cec3f049cb8782 0x273640f85c88fc3 0x1b524e7c3cd138d 0x213c36349d1855a)) (q (w 0x1b4a4eac73f13a7 0x1cd44e649d7855a 0x1b0c4ecc851139b 0x27762be84da93b7) (w 0x277e4298855108d 0x173c4f0c9bf109d 0x2796433886493c7 0x17244f3c98b0f35))) (q (q (w 0x27ae15e86d693d3 0x1f6c4f6c8630fdd 0x27c640c879c93df 0x1fca4f9c2450fea) (w 0x129c411c8231096 0x27de39d87f493eb 0x214443187970489 0x214436049f98d86)) (q (w 0x1e7a4fdc7ef0e6a 0x14e4290479f8e7a 0x27fe4e2824093fb 0xe324fec49513f9) (w 0x27543d04a01844e 0x28162bf84da9407 0x124c26e857309a9 0x8c4150826e940f)))) (q (q (q (w 0x282e19f894e9413 0x5ba506c95f0f29 0x1c5c3684a0f83f6 0x284e33286fc9423) (w 0x17bc50ac2c30da5 0x286620e8526942f 0x1ce43c44a1b8af6 0x8c4153826e8e73)) (q (w 0x28764cc85d08f13 0x120c3564a1f90ae 0x8dc1374a218cd6 0x9bc1bd82ea9447) (w 0x217c3b64a25846e 0x289e2c2802c8edb 0x27aa514c10306b5 0x21543de4a2b8bf2))) (q (q (w 0x21743b54a2d90a6 0x1cdc429476b8f22 0x28be43387b88f23 0xf3426c4a318f42) (w 0x28d62f986d09467 0x1e0a3b3c8190ecd 0x207a51bc25d12be 0x15a426a4a3990c6)) (q (w 0x28f643187969477 0x1cee39d88590d81 0xc0251fc2b90da9 0x28f43dd47af8f5e) (w 0x290e15386d49483 0x1b42522c3b10b9d 0x1cdc4094a478bce 0x29263f8859d0e6f)))))) (q (q (q (q (q (w 0x2192525c1fb0059 0xf342ee486592ae 0x293e33c86fa949b 0xd3c1754a518b0a) (w 0x5a42ef4a53846e 0x288e19c8a2294ab 0x173a52bc6470ba1 0xd145044a598c8e)) (q (w 0x29762ae86f094b7 0x1e2a3c3c8550f0d 0x209c2ea478b8e7a 0xbc252fc9d30e7e) (w 0xa9c36b4a618176 0x164e2c983e294c7 0x29963f788631021 0x1b52524ca490955))) (q (q (w 0x126451d4a6784ee 0x29a605d85269477 0x1f62535c6b50c3d 0x1d72536c82710ce) (w 0x2034399c0250e66 0x8cc182824e8ebb 0x280615a8a0094df 0x173a538c4b304a9)) (q (w 0x20f43d94a738776 0x26fc40e4a758eb2 0x29e643387f894ef 0x1ff253dc9770989) (w 0x218c3c247fd90aa 0x29fe32f89b294fb 0x1312540c4ef0dad 0x1b4a541c73f0ff2)))) (q (q (q (w 0xafc36a4a85857e 0x2a260a785de950f 0x165a545c9ed10a1 0xf2426c4a8d8aa2) (w 0x212c3ef4a8f8ae2 0x2a4642886bc8fbf 0x129c549c7ef0e6a 0x2a5e4d086bc952b)) (q (w 0x177a54cc2910d81 0x29f43cb4a9b8bd2 0x29f61e585dc8f2f 0x1aba54ec3450dfd) (w 0x1c0a54fc66b0902 0x22a381c3470cda 0x1aba550c293000e 0x10fc1d74aa38cd2))) (q (q (w 0xea621f83a8954b 0x1482553c2a904d9 0x741894aa9892a 0x10cc1d74313862a) (w 0x279e4f385c6862b 0x128a50dc4991435 0x208e1d085c51046 0x1312555c0450485)) (q (w 0x1c9c3924aad8776 0x1c9e4fa85c48e4b 0x1712557ca970b89 0x1142524ab18742) (w 0x2ad614b86c09567 0x6a55bc1411379 0x18a455847478e8e 0x2aee17a82409573))))) (q (q (q (q (w 0xbd41b24abd8522 0x255e4ab8826957f 0x1142534ac18ba2 0x2b1602082429587) (w 0xd9a560c14f1581 0x174a563c10b0652 0x19c12f4ac98c82 0x254c4214acb8652)) (q (w 0x19413049538d16 0x7040dd8368959b 0x2b4603284c8959f 0x259e00d89670efd) (w 0x1ca23aac7550049 0x104042472990be 0x18a42e24041821a 0x1e84433876095a7))) (q (q (w 0x2b5611a824e8f43 0x2b5e31583a30b89 0x2586361896104bd 0x97a56cc1590ba9) (w 0x2b760328adb863e 0xece1cb83b307bd 0x1a421efc2a10719 0x1cf43e14adf88ee)) (q (w 0x1f0e2e086b88e7b 0x149a570c29d0d85 0x207c2e34ae38842 0x207e36088510e6a) (w 0x166a572ca970b8d 0xaf436941098212 0x2ba654b89bc95cf 0x1e52575c6410df5)))) (q (q (q (w 0x15442ca4aed94f2 0x83c3464aef88ee 0x131c576824295e3 0x131a576c065008a) (w 0x2002579c73f0ff2 0x131a39dc4c70e76 0x27ec2524af580ca 0x2be653c884e95ef)) (q (w 0x91257dc1130b2d 0x203c2cb4afd8282 0x131c39fc7f90e7e 0x101257fc0650226) (w 0x83c0bd4b018762 0x29ee53d84a49607 0x165c39bc73710a5 0xa74429c1130d82))) (q (q (w 0x13144bb84a2960b 0x2c1e1dd83a112ef 0x2c2640088190f51 0x165a585c15d0ba1) (w 0xfc2544b0d8182 0x2c3e2df861c8953 0x20aa588c04515ed 0x2c4e434882b90aa)) (q (w 0x16523d2c8550f49 0x5642e84b1588ee 0x2c660228244962f 0x102a58dc4eb0dad) (w 0x2c761e685ed09d6 0x1cde58a87370d79 0x17124e4c9c90049 0x1fbc4c34b1f8c4e))))))) (q (q (q (q (q (q (w 0x2c5440887358e6a 0x2c860a085c68fdf 0xb3a591c3950975 0x952592c2cb00b2) (w 0x190437e4b2780a6 0x2c8e01f8b229653 0x173a595c31d0df9 0xf342fe4b2d8c86)) (q (w 0x2cc60a08240965f 0x210a599c23305d5 0x29e4407484390ce 0x2cd61a786fc901f) (w 0x1c1259bc6290b8d 0x8ec35c4b398cbe 0x2cf605d8ae29677 0x205a59fc4931299))) (q (q (w 0xa144ea48179032 0x20b42e749d58ff2 0x20b626287ff1096 0x1b3c1c54b418776) (w 0x278e4f186bc9687 0x925a2c3bb0991 0x267412e47578eae 0x1cd44284b4784be)) (q (w 0x2c2412f47358d7a 0x1941418af50656 0x27ee4fd84a29693 0x1fd63fa89f10485) (w 0x1ae24f8c49309a1 0x2a2c2514b4b846a 0x11dc1ee4a8b8d7a 0x212c4244b4d8776)))) (q (q (q (w 0x102a5a7c7bf1093 0x26643ff4b5187ae 0x2d5618e825e96a7 0x2d5e23b83a107b9) (w 0x12aa5acc2c10705 0x1ec26a44ab8742 0x1bea5aec49916b7 0x186c1784b5f8cde)) (q (w 0x2b8e01a8ae296c3 0x1eaa5b1c28504bd 0x137c59f47ab8f8a 0x1f7642a87dc967f) (w 0x291a5b2c61b0a4d 0x1c2c36a4b678e2a 0x27060a089c096d3 0x20823b2c8550ec9))) (q (q (w 0x8dc35c482190aa 0x1fc642a87f096d7 0x1a425b6c23704e9 0x18c42e34b6f841e) (w 0xf744f784a296e3 0x11dc1dd89ef8742 0x1d6441e875e96e7 0x902034c02500d2)) (q (w 0x1c8a3afc13d05fa 0x2dd638286fb067e 0x2dde2e78a770b89 0x21743a94b798776) (w 0x2dee21085228ea7 0x1bfa5bec0ff09b5 0x2e061ab8b7f8b0e 0x2dfe01689a516fd))))) (q (q (q (q (w 0x2e0e24984e10971 0x28d25c2c3570dfd 0xd4437e4b8789d6 0x1b8c44b4b898cda) (w 0x17d45734b8b9146 0x2e3e18f825c971b 0x10f42464b918502 0xd0c038826e9727)) (q (w 0x2e5e38386d0972b 0x2e661bd836d04d9 0x166c5cdc4490989 0x28bc3fc4b9d8aae) (w 0x3fc08189b88ff3 0x2e7e0b4826c945f 0x14823e8c85d0fa1 0xec3e14ba1893a))) (q (q (w 0x18e4010863a9747 0x943a987408c73 0xba406889728c77 0x2bcc4274ba585e2) (w 0x2e9e2ac84c695e7 0x209a5d4c5f90db1 0x210e34588279086 0x2eae1d8846b0809)) (q (w 0x1b5a5d6c57d0e09 0x8cc1744baf8bf2 0x2ece233802c9763 0x255623c89550049) (w 0x2ed62fc84eb0db1 0x192c0128a750669 0x10e41d74a758c92 0x9825dbc40b0812)))) (q (q (q (w 0x2bcc35e4bb9829e 0x2ef632087049777 0x21da5dfc5030dad 0x3c04e4bc180ca) (w 0x2f162fc8bbe9787 0x1b4a5e3c99d098d 0x77c12e4bc98bf2 0x29ac17441e183c2)) (q (w 0x6c395879294d7 0x1ca4001472b8422 0x98458484ca8e53 0x1aba5e5c06504fa) (w 0xbaa5e6c6a9087a 0x202c3a74bcf8d6e 0x7a412e474f8036 0x15cc37f4bd183d6))) (q (q (w 0x2f560e681b297a7 0x8a3a9c7530049 0xbaa5ebc6350c6e 0x218c4194bd981fa) (w 0x1e6642a87989067 0x262242ac00f014d 0x12642684bdb84fa 0x2f7e20e846897bb)) (q (w 0x18725f0c00f0815 0x2f8e20e85bf0ce2 0x2f96354845b0d61 0x2f9e23384590d5d) (w 0x25825f4c41d0a3d 0x3c0524beb80ca 0x2fbe010831a97db 0xd925f8c0df0a9a)))))) (q (q (q (q (q (w 0x6ca5f9c113051e 0x10cc2104bf5828e 0x2fe615c8a6e97ef 0x1c0a5fdc1c90299) (w 0xaac5ca47038e1e 0x28961a78a248557 0x1025cac64314e5 0x127459e4041851e)) (q (w 0x2c4614b8b10967b 0x2e8a571c49d15c5 0x191c53a4ba38072 0x2fae1458bea94eb) (w 0xa396c72d0005 0x1cc4001472f8e5e 0x1cc63a6801a8007 0x6a3a5c74b0035))) (q (q (w 0x1d64012401b8ea2 0x963ad80248e9b 0xe4a098c7750261 0x1f1c1c947518f96) (w 0xe4e3e483928eb3 0xe4a373c8610dcd 0x206440043939096 0x1d4640c87508eb7)) (q (w 0x20123b4c7c50ed1 0x219c098477590ce 0x1eb643187ac8263 0x1dfa3acc8630eb1) (w 0x217c3bc477f90ba 0x1e3642f878c8ef3 0x1d123e2c85f0fc5 0x21343bd4745909a)))) (q (q (q (w 0x1cb6426872c8ef7 0x1cc2397c83d0e5d 0x20f43a64731907a 0x9640580248e9b) (w 0xa3bec7b70ef9 0x1edc00d40038f6e 0x1ede09f85c68037 0x5640bd8af50015)) (q (w 0x28c41b147c78502 0xc7c140815904ba 0x44c14c83688f93 0x18740e686248f97) (w 0x20061468b308fc7 0x13dc402c5ed0dad 0x14541d584b49017 0x52240cc4950836))) (q (q (w 0x20f6129825103aa 0x1f8c011484b80a6 0x18fa426c5150a82 0x212a42ec61d0fc6) (w 0x1ec137484b846a 0x213629f884c90bf 0x12d2430c2351329 0x21c2431c4bb01ba)) (q (w 0x21b2433c2990502 0x219e43388850506 0x9824cac14904ad 0x2ff62638b319612) (w 0x2ffe34a869d0c39 0xf82600c0270b19 0xf5a601c477000e 0x40403f4c0588c6))))) (q (q (q (q (w 0x30262f485dc980f 0x302e31287e30361 0x1872606c02b08be 0x3dc0934c0f97ae) (w 0xa2c144886c9823 0x221414f88709827 0x1942654c139826 0x16c1888250982b)) (q (w 0xfcc1fc86aa982f 0x11d423787549833 0x1164231840a9837 0x307e0d58620983b) (w 0x2212400c2f51001 0x2252442c88304fe 0x1afc4428289052a 0x222414a8898910b))) (q (q (w 0xa6c14888829843 0x56450e4c219842 0x14c41d184a2943b 0x309600187d69847) (w 0x1eda613c7310ee5 0xacc3694c298c5a 0x30b616286d49857 0x1b523e4c20f0f91)) (q (w 0x17b43684c2f8a06 0x30b627d8c2c9863 0x13ec619c2b30da9 0x30de2f386d2986b) (w 0x213a61cc6b504dd 0x83c3474a839506 0x30f610787ca9877 0x90261fc7d10f99)))) (q (q (q (w 0x9ba17cc2f9027a 0x83c1b14c4180ea 0x14b423885949887 0x55c0a98948988b) (w 0x312603a84d4988f 0x28f42e48b230489 0x312e0a08b239472 0x1afa626c4e10da1)) (q (w 0xe3c1e34c4f9842 0x18cc00d883a878f 0x314602f89b89077 0x314e02289f31565) (w 0xbe2506ca0d1001 0x14c43a44c55852a 0x13bc36a4c578a66 0x316e32e85dc98b3))) (q (q (w 0x1a2a62ec45f17ed 0xf8a62fc62f08ea 0x11c1214c61800e 0x3196085836498c7) (w 0x29041214c6785ea 0x306a634c04517e6 0x816346868b040a 0x3162635c5031861)) (q (w 0x13ac6184c59858a 0xe661cc84a298db 0x251c3a38c570e5a 0x27b4637c7530eae) (w 0x5da638c6c110a2 0x1292639c1e303d2 0xbd463447f58fea 0x31de005817898eb)))))))) (q (q (q (q (q (q (q (w 0xe844c385931541 0x1e6c3ef8045000e 0x164e3ce876713ee 0x24da4fbcc571565) (w 0xe643944aa18dbe 0x315c57b80430e8e 0x29321ccc753128e 0xe743944c798bd2)) (q (w 0x31ee4a38c570946 0x25aa63ec4510989 0xbe612082f9026a 0x9ba63fc6b50bbd) (w 0x1cc44034c818472 0x11b41db83e0900f 0x3ae07580aa876f 0x2592236c4310919))) (q (q (w 0x144070496582b2 0x321624c8c489907 0x251a17dc2fb1589 0xf1c1f14ac598ae) (w 0x17921e3c00707c2 0x10a42cb4c8782d6 0x1d343b94c898b36 0x1492645c1150ee7)) (q (w 0x3f401e4c8d81fa 0x258602f8960991f 0x11dc58a80c50b35 0x324617a8bf2962b) (w 0x39408a8475184d 0x1ae2613c5970b2a 0x1292649c49d0472 0x325e2998c95808e)))) (q (q (q (w 0x2aa2646cc8d0a3d 0xeaa64ccb830062 0x18c43464c9b87ce 0x327e12f88bc993b) (w 0x9ba402c5031009 0xa3c63a4ca180ee 0x328e53c87d898eb 0x12d208bc773022d)) (q (w 0x12f23b9c49309be 0x3242cb4ca5807e 0x3a42ce4ca78222 0x328c1ee40e98b2a) (w 0x1d163a2874a9947 0xeaa654c0310979 0x54c2e84cab8866 0x12642768c48995b))) (q (q (w 0xa640898366995f 0x1d2431786909963 0x1b5a659c9471836 0x13944a64cb58bce) (w 0x32de17a8c42929b 0x2a65cc01b0fd5 0x32f63a98cbb8e82 0x1a2a65fc4930971)) (q (w 0x50459b4cc19092 0x125429c84b8966f 0x12ec2a18c9a9987 0xa3c5554cc59706) (w 0x331e38b89d09557 0x11455a899f0485 0x332611286ac933f 0x332e26b846307a5))))) (q (q (q (q (w 0x24d2666c65d0bbd 0x1ad46054ccf8d7e 0x334600784089817 0x25aa60bcc171375) (w 0x79c1304cd3872e 0x19e43824cd584be 0xa9c1364cd78b0a 0x316e2df8c5a99b3)) (q (w 0xba24b4c13b12d1 0x3dc0924cdb869e 0x337e40c852499bb 0x330c29c80310a42) (w 0xca43a94ce1892a 0x2112671c25f19aa 0x339e5788ce59472 0x69a674c0330d71))) (q (q (w 0x1afa097c1e5025e 0xbc20d3c68b13be 0x1e8a0f2c2eb0396 0x155c60a497b92f6) (w 0x33b6059852499d7 0x2522677c52b1565 0x1032678c3bf0782 0xd841314cf38be6)) (q (w 0x1da43d5817b0112 0x2b443ff88030e72 0x56403283bb000e 0x98e53683e082f7) (w 0x18f2536cb530ba9 0x942568c01f003a 0x50c2e34cf580b2 0x32fe26e8cbe99ef)))) (q (q (q (w 0xd6267cc0f70251 0x117c2924cfb81f6 0xe8c1ce896a99fb 0xcfc38586fe99ff) (w 0x340e2f683d09a03 0x165a682c66f0df9 0x44c5598d0794ca 0x28c07981289a13)) (q (w 0x1b242da40f3814e 0x83c0bb4d0b8b72 0x343e16386d49a1b 0x164e0a085930489) (w 0x28fa688c7e10f81 0x1e445704d138e2e 0x1e4608983650f7a 0x97268ac141103d))) (q (q (w 0x6bc30f4d178656 0x5941a082729a33 0x346e2b686fe8683 0x34761038bd10d19) (w 0x129268fc4ed09a9 0x1292690c0cb018e 0x34841b280c50182 0x109c21484a2818b)) (q (w 0xd9c06183629a47 0x19363268a5c8187 0x319a4cfc297133d 0x7cc1154a5d8646) (w 0x349618282e898cf 0x1bfa50fca1f0d7d 0x349e1a487110af2 0x131a694c5830dfd)))))) (q (q (q (q (q (w 0xf042e74d2b80ce 0x34be3d582609a5b 0x1ec21c8c3910825 0xc061808d318e62) (w 0x1322699c4950979 0x5b42f24d3595f2 0x1c542f986d89a6f 0x164e02285929a73)) (q (w 0x1b5a69dc55115e9 0xc7c55f4d3d8bde 0x28b41b24abf84f2 0x1c3437d4a2d8d82) (w 0x318e17f8c629a7f 0xbc2565c2791595 0xd6a6a0c1af06a2 0x7d430f4d4383fe))) (q (q (w 0x351e3a280089a8b 0x90a6a4c1af05e1 0x17ac2ef4d4b85fa 0x353e32f87229a9b) (w 0x354617f81111459 0xd8a6a9c1670bc5 0x11dc3474d558376 0x284a6acc20f1aaf)) (q (w 0x189c5584d5b863a 0x357e151826c9abb 0x5826b0c1df06c5 0x79c6b0496792ce) (w 0x1c3c1a286fc83cf 0x358e0fe816e9ac3 0x28ea6b2c34f0e09 0x1bfa274c07509d2)))) (q (q (q (w 0x1c126b3c7050d2a 0x18726b4c6750b02 0x131a6b5c41d0cc2 0x1c2436a4d6d8aa2) (w 0x44c0424d6f89e6 0x35ce23584069ae3 0x35160b781fd1a89 0x5da6bac31d0dfd)) (q (w 0x34fa104c209027e 0x15842634d3f8ada 0x1544262456180c6 0x2ada6bcc3bb1aef) (w 0x27e24fac3a113ea 0x17ac52a49f98282 0x16fc3398d18956f 0x35ee2fa86d89a33))) (q (q (w 0x2124fac04513e9 0xaa41394d7d80ca 0x360609d82449aff 0x360e09f813712d5) (w 0x31cc2e84d858b8e 0x6fc3a44c7382ae 0x311e623894702ee 0x113e264844f098d)) (q (w 0x360c6c28c73188d 0xefc20a87508993 0xe744b44c479396 0x15642ca49698746) (w 0x159419786f09b0f 0x2d262ac8b489b13 0x94412a82bd0291 0x16fc33785e49b17))))) (q (q (q (q (w 0x363e06c81269b1b 0x1e426c8c1c90361 0x10cc20f4d93853a 0x365e27c809e9b2b) (w 0xeaa660ccc110ad 0x255c5ca4d998882 0x37c06982ec92af 0x27dc3a1800c9b37)) (q (w 0x1140898d4b0116 0x3676179836893ef 0x13126cfcca91551 0x8343aa4da1871e) (w 0xea61fc83a89b47 0x165a6d2c6431145 0x361a6d3c1110a66 0x9726d4c4750a62))) (q (q (w 0x29942524dab84f2 0x2aa2532c0471b4e 0x2b4a67ec49519fa 0x16f26d6c6bf1342) (w 0x18fa6d7c48b0e32 0x2e3c45e4db18bd6 0x285a6d9c8e511a6 0xd1c37e4a178e16)) (q (w 0x1bfa6dbc67b1b6b 0x36ee2c38db98692 0x17ac6dec1670bbd 0x122c27885b29b7f) (w 0x110c06f80229b83 0x371627084b49b87 0x15fc6e3c0b70a41 0x124c6e24dc9893a)))) (q (q (q (w 0x1afc4ef868c9b8b 0xafc00849df841e 0x1ccc4204dcb857a 0x37360ec80229083) (w 0x373e185830d0045 0x37326e8c233049e 0x3736129824f01b6 0x374e1388a0f04dd)) (q (w 0x31da377c6ef0acd 0x33c43a981370e82 0x1ce42e883bb17a2 0x97407688571332) (w 0x213c4af826100ca 0x375615886d298ef 0x279c4004dd78bea 0x5fc1c149e78282))) (q (q (w 0x9b417580cd0292 0x7419c82a104ae 0x3764067894e9bb3 0x16425c4dd98672) (w 0x37762ac8b049bb7 0x292541ca830d81 0x1bc26efc0a7005e 0x1712327c3330c9e)) (q (w 0x11dc1d0868b19ca 0x378e0b8819a9bc3 0x14826f2c0bb0a49 0x14c25e4de7806a) (w 0x37ae39e8c3c9bd3 0x142a65cccb908f1 0x2a4c2524ded809a 0x37be05d82ee9527))))))) (q (q (q (q (q (q (w 0x9ba4ecc9d90d79 0xd8a6f8c2750312 0xbc1294df3837e 0x37de3148ae49beb) (w 0xda26fcc95f1311 0x114c3454dfb841e 0x1d743774dfd8896 0x1d7624e89908ddf)) (q (w 0x131a4c8c45318f9 0x159a031c0630aca 0x368a2b3c733101a 0xacc36b480d840e) (w 0x368e05d8aa898fb 0x174441887ab1a2d 0x1d1a6ffc28102b2 0xa6c35f4e018c62))) (q (q (w 0x33661188cd89c07 0x2b7a702c3a31515 0x21240be8c610b86 0x204c40a87870fba) (w 0x44c10784770b36 0x1ae2703c0070532 0x199454d4e098462 0x382e314868c9537)) (q (w 0x196a553c345154d 0x4b42e3465b9082 0x383e24b89789c1b 0x2bda708c3af0819) (w 0xcc25e4e138a56 0x37a624a8de89c2b 0x1bf270bc49b0d71 0x386e3878e19867e)))) (q (q (q (w 0xf046754e1d8cbe 0x315c2514ceb8ea6 0x21523a1c0090e86 0x387e15d84f900b2) (w 0x2be635e8af91ad9 0x128a373c74f0dcd 0x12644ee4e2193da 0x388e27c84b893bb)) (q (w 0x30b2698cd310605 0x34bc4184e258e16 0x389e1958daa9a5f 0x90a714c2bb04a5) (w 0x374a715c04504fa 0x2b126fac2311bea 0xd3c1364ac58c96 0x5646d54e2d846e))) (q (q (w 0x9e41204e2f8656 0xcc6198825c9c63 0x214719c7690fed 0x24dc5d38910810b) (w 0x38de026803c9c6b 0xf4a53eca7d0059 0x7d40d84e3988ba 0x336e11b8cda9c77)) (q (w 0x36fa1a0c2a90681 0x119c60646698cd2 0x1d7e146875e981b 0x3452576c27d15d9) (w 0xa040bd4d15852a 0x151400f854682f7 0x33e06780228a8b 0x33da2a3c23910bd))))) (q (q (q (q (w 0xa6c429485f8c5a 0x164e149859290a7 0xb26dfc07d09a9 0x3c0d04e3d83fa) (w 0x390607f89b69c7f 0x2622721c1f1033d 0x1b8c469497b92f6 0x391e0ff867c9c8b)) (q (w 0x2ab2370c6e11229 0xeec1d084771946 0x392637289149947 0x1bea725c6770df9) (w 0x393e2c28e4d8cea 0x32da728c3551c95 0x5ba65bc8011482 0x36c18d4e538562))) (q (q (w 0x1141478d709cab 0x395e0b2826c9ae3 0x147c069843f0a99 0x123a72cc3150a4e) (w 0x153272dc4550862 0x149c28f80d30876 0x36944504e5d9cb6 0x390437d4da5914a)) (q (w 0x742a64e418dfe 0x398607f83589cbf 0x1082731c141110d 0xe845bc4e65886a) (w 0x445528cf29ccf 0x34e42d982c50586 0x1742679c48b09fa 0x220c0ac8af516a6)))) (q (q (q (w 0xb14161889510de 0x5ac2ef4e69855a 0x39b627384d09cd7 0x169c0908bd70d59) (w 0x1aa40e382288b4f 0x39c607f803c9cdf 0x16ea739c66b0df5 0x34743a94e758246)) (q (w 0xe7c1ee4e778e8e 0x5740a2447388e6 0xa2c44a4e7982b2 0x39f603780a09cf7) (w 0xf242684e7f809a 0x3a0e05982ee9d03 0x9d2742c67b0e09 0x117420f4e8780f6))) (q (q (w 0x1acc0808c8e9d13 0x2d4c2654c8f8d6a 0x35ea265c3bb172a 0x2ab25a9c2c30e2a) (w 0x35ee417875b0ab2 0x3a2e36f833911a5 0x6c2746c0dd04a1 0x188437e8e8f83ee)) (q (w 0xa145a34e918cbe 0x188274ac31f1d27 0x83464e4e979d1e 0x18740fc81b0993b) (w 0x1b7448a4e998c46 0x127474ec9371d37 0x3a8619586f09d3f 0x1742751c53f0a49)))))) (q (q (q (q (q (w 0x32ca589c6f11626 0x17542e884510c96 0xbdc3d388491332 0x2b1c1b180c304ba) (w 0x4cc51b81768187 0x30c4698233049e 0xafc1b182f302b2 0x30e1078cb110fe)) (q (w 0x28de1d780210299 0xd7c06387530f5d 0x91422880ed037a 0x98463981770482) (w 0x1e7c2e885d504ba 0x20944df895f0f16 0x5640a085c9103a 0x40c5ec41bd84f6))) (q (q (w 0x1e7e24d84d486bf 0xd44ee47af805e 0x11845ecc4990a4e 0x16546538cb89967) (w 0x7640eb82569d4b 0x3aa606f83169d4f 0x33d41298c1703aa 0x3aae2678c06982f)) (q (w 0x3ab637e8e3d04e9 0x532757c1d704a9 0x16460b4eb183aa 0x33d435b84b8982f) (w 0x3ace02c80d701b2 0x3ad624984e30975 0x3ade2a0853f0045 0x199c75cc3cb0bc5)))) (q (q (q (w 0x7141204ebb8bd2 0x1d2a75ec1430b8e 0x9142e480c7085a 0x14ac4894ebf8482) (w 0x1347114ec1923a 0x1984331802c9d87 0x3b1e1738e8e9d8b 0x1bf437f81f91765)) (q (w 0xa040a88d169d93 0x35560e08d5482a3 0x9526f9c1c51be5 0x8a592c24f164a) (w 0x16da765c309060e 0x19ec37e4ecd8d46 0x3b4608383649d9f 0x412658c20f1961))) (q (q (w 0x3b4e08d835700e2 0x2e5a76ac3551d09 0x16ca76bc4f70be6 0x22ba66ec5bd19ba) (w 0x21c276cc29d0516 0x3b6676c8875050a 0x17e427b82b10dad 0x3b7627089f09db7)) (q (w 0x3b7e15982b10021 0x29061b18a410481 0x2a1454385030bfd 0x2cc20d8022950b) (w 0x12545548a878a3e 0x2a1e54385209dc3 0x76a188c3111375 0x9c24ddc6a50d3a))))) (q (q (q (q (w 0x1541284ee382d2 0x1bf4335802c9dcb 0x34d435e4ee79712 0x3ba61a486fc9a6b) (w 0xc02775c27f0d85 0x14cc2988d710286 0x260c0328b1915da 0x198c10e86aa95db)) (q (w 0x3bbe39186fa9ddb 0x19e4778c67b0059 0x5ac1aa826c9de7 0x3bde0e7822a9deb) (w 0x395e11882a31cad 0x8b277cc6750e09 0x8b60cf819d039e 0x3b8a77dc7230dfd))) (q (q (w 0xb2771c2310546 0xa8c5cf4efd879e 0x1dec3a54eff8462 0x1a9c0e982288ef7) (w 0x7c43564f018d5e 0x1d2e3ea874a9e07 0x3532782c07d1de5 0x1c41394d4d8cca)) (q (w 0x19e475c4f0786ae 0xd5c03b82749d73 0x3c2e2f88eb89e13 0x9ca786c2af1e0d) (w 0x59413a4f0f82ca 0x3a0626f8e809e23 0x247a652c5291949 0x300e43f89331806)))) (q (q (q (w 0x18a46734f139122 0x15e43824f15966e 0x161c5134f1786ae 0x101a78ccb3f144f) (w 0x7ec0b64f1b862a 0x310e14d8c429e3b 0xcda78fc0591d69 0x1dd442743378f6a)) (q (w 0x4440898d468eeb 0x351e0a382568f6b 0x3c8624d807909b5 0x1c12791c6b504a5) (w 0x10fc1884f258cde 0x8c1888ee49e4f 0x27164e282429dcb 0x3cae25e8f29807e))) (q (q (w 0x125467e8bf70a49 0x3cbe3fd8af49e5b 0x2f441e180ed1391 0x257c63b826104ba) (w 0x26642e88451109e 0x17424e4c15910ae 0x39d263bc1570ca6 0xa340bc4e758e32)) (q (w 0x8418c4f318282 0x15045c14f33803e 0x3cde0fd835a9e6b 0x303a741cdcf1d05) (w 0x36b2607c0230836 0x225445288a31272 0x2f6c4874f39914e 0x214435e88bb10fa))))))))) (q (q (q (q (q (q (q (q (w 0x1cf44124f3b8f46 0x2434569890a904b 0x3cfe36d892e9e7b 0x37dc4974f41926e) (w 0x248c1dd88ee9e87 0x24442ac891e91df 0x6f44544f45926e 0x6f64938891117a)) (q (w 0x3cea7a3c2bd049d 0xadc67a49cd939a 0x3d26556890a9e77 0x21e27a5c3451ddd) (w 0x232c46e88a11922 0x2b4c4974f4d922e 0xfe425c4f4f9266 0x3d4e09989d89ea3))) (q (q (w 0x148a7aacaa111a5 0x24ba7abc10301f6 0x187a7acc8d30dc6 0x234a7adc1ff03ee) (w 0xd447a04f5d8dbe 0x3d8676c86be9ebf 0x3d8e49786291265 0x1b527b2c27f1b59)) (q (w 0x3ec5544f678e42 0x255c4994f698206 0x23cc49789271222 0x133626683d092af) (w 0x21fc45e80650995 0x24bc49389111266 0x8418b44cb91e6 0xd426b4f6b803e)))) (q (q (q (w 0x3dbe150883c9edb 0x16047b8c49d0a3d 0x24fe49c893e9ee7 0x24fc45d827911c5) (w 0x3dd6631883a927f 0x25b27afcf5f1eb1 0x3dcc0164f7782b2 0x34da7bcc3151eae)) (q (w 0x3de47a04d378bde 0x3d244904f5f9ebe 0x76a7bcc8ed1e93 0xc4c0ed4f7b8296) (w 0x1a942fb870f0296 0x3dfe15d82509efb 0x94a7c0c57b0059 0x1ab42fd4f838462))) (q (q (w 0x2ec7964f858e3e 0xd627afcf5f1eb2 0xbd44cf4f878056 0x9ac0534f899152) (w 0x2e54470426b813e 0x235646c88d511ba 0x8a46ecf1311e5 0x14c028831303b6)) (q (w 0x3e2e18882549e27 0x2c9a7c6c03509b5 0x12746f24b27846a 0x3e3e016845f1bcb) (w 0x3e460ff8c1f1d2d 0x3a5a74cc0211d31 0x119c1d78f938042 0x3e44016849d0a3e))))) (q (q (q (q (w 0x229a7abc3151eae 0x52c2fc89d9139a 0xd541a38f130266 0x3b0c0f881f7063a) (w 0x271c7aa8053092a 0xfe41f384b9005e 0xe547c88cab0836 0x27367af8f57092a)) (q (w 0x148465580311ea1 0xeaa7cac4950a3e 0xc47a88cab1f26 0x3e540168cfd08ce) (w 0x3d7c7ab8f69092a 0x3ec5d049cd939a 0x12745f4802c9743 0x1acc173852497d3))) (q (q (w 0x19fa7abc61d0c42 0x37927c9c5f30bda 0x27327cbc9cd062a 0x17dc0de4f998eba) (w 0x6f27cec71d1f37 0x163466e8f9d0bf2 0x12e40178051138e 0xf9c1fa8ec31b9e)) (q (w 0x106c65582ef07f2 0x34647ab86b50176 0xd440fb834b1eb6 0xe5401581ff0676) (w 0x12544e682d31ebe 0x3e3c7cc8f971ed2 0x3e5c7b489cd1f32 0x3d7e6e78254939b)))) (q (q (q (w 0x3e5e4818a8b1269 0xa407d8bf70a4d 0x24cc3e488909f33 0x234c45e88e5124e) (w 0x3e7601a85268f93 0x3c0a7cfc7151991 0xc441284f0383fe 0x3e8e21f83aa9f43)) (q (w 0xd5c7d2c3550059 0x24d44b288909f4f 0x9dc7d4c8bd124e 0x7c43568f7d1096) (w 0x17a432f831d03ee 0x219c4714fab8bee 0xb3c4258fa91842 0xd6473080f5013e))) (q (q (w 0x17dc18e8fa71f56 0x219e32f89b30bd2 0x2f7c433870f1991 0x197c1d784b31d6e) (w 0xff41fc843f1936 0x27347ac8fa307ea 0x25bc5ef802c90cf 0x3eb61ab83551f57)) (q (w 0x22a443f82f51b25 0x234c48f88e5126a 0x149c30a88611f5f 0x398407a80fb013e) (w 0x1c8c37d81ff06b2 0x3ec629c8495063a 0x22a47d9c2f50f91 0x212c7dac8d311ca)))))) (q (q (q (q (q (w 0x21827dbc6fb0d96 0x27c16485270c2a 0x398436a80f501f6 0x3edc0ff86f506b2) (w 0x3eb47d885f90bda 0xd1c7d54fad892a 0x326c4338fad0692 0xfd41fe83f9087e)) (q (w 0x3d647d18aa50966 0x8c47b74867939a 0x219e4338f549edf 0x3e447aa810312f9) (w 0x3d644e688670a2a 0xdc41b985ba90cf 0x3e460ff86fa86e3 0x24444938b951265))) (q (q (w 0x3e0a7d5c92f11e6 0x37c12a4f838546 0x14f40114fad81ba 0x3ede14489649f63) (w 0x3ee601c8a190059 0x76a1d4c4ad0751 0xb216cc2e305b2 0x107433f4fbb81fe)) (q (w 0x3d6c0d6861f0c46 0x3ef655289cc8cff 0x2f727afc2331ebd 0x263435f4fbf8afa) (w 0x3ce449f89351ec6 0x3f0620e802c931b 0x17a47cd4fc38c42 0x19d45ef4f9b85a6)))) (q (q (q (w 0x3f160168bdf8b02 0x3d7c7cd898d931a 0xd3c1a9833f06a2 0xb3c01a8d969f8f) (w 0x8cc7e4c25105de 0x3f227cdc5f71f36 0x7240ea8233028e 0x7540e48f9b131a)) (q (w 0xeac1fe83f51f8e 0x12cc21f83951936 0x4a41a783511d6e 0x219c19f854106a6) (w 0x26364e68fbd0a72 0x22a445e8bdb10fd 0x7246f74f9b9222 0x8cc6e78fc79ebe))) (q (q (w 0x2f727e5ceb71f93 0x13627e6c34d1f02 0x3f341ad80ff0206 0x3b1420e86209f9f) (w 0x3d040d68fd1805a 0x1a6416c4fd3869a 0xb660d686b90c3e 0xb627eac6b50079)) (q (w 0x40c7cc8fd50296 0x3f4c1ad80ff0172 0x219c38f8f031f96 0x3adc2598539092a) (w 0xeac1fa898d1f7a 0x3dea16cc9cd087e 0xb4c0de4fcb835a 0x3f4c1198fc69fa7))))) (q (q (q (q (w 0x17a416c8339060e 0x219c21f83950756 0x27347de8eb70966 0x3f1e2df8f4085b3) (w 0x3d047e9c5bf1675 0x263416c84950bfa 0x3e6216cc8671f7a 0x17dc1d54f998206)) (q (w 0x23946ee887e9faf 0x24dc49a891f1222 0xd2c7e6812904d6 0x14e42a08529069a) (w 0x307c28a89f084d7 0x377675b8fcf03fe 0x333c427895f193d 0x1fc42a8fcd84ee))) (q (q (w 0x4a428d803d00be 0x3d0401381ff183e 0x2e401e4fcf863a 0x37747e7835b01fe) (w 0x9ac7a0867f0d6a 0x14e475b8541092a 0xd40518d8e84d7 0x1ad40c882ef071a)) (q (w 0x3d040d6867f03b6 0x9ac19e83070442 0x326c1d583fd0be2 0x3adc25983a910ce) (w 0x10fc16c8fd70e36 0x27347de8539131a 0x9ae0d686228323 0xb660fb81f103b5)))) (q (q (q (w 0x1f0a1d4c5f30755 0xd3c0de498d8466 0x17e42f6898d1e82 0xe541d783ab092a) (w 0x10fc0c8886705a6 0xd4c7e2498d939a 0x119c5344ddd86a2 0x3e4e31081ff1f26)) (q (w 0x3ef61a6834b0059 0x146c1778dcf037a 0x19fc35a8f93083a 0x17e42f681ad1bba) (w 0xeac24a8eb707ea 0xb4c1ca8c9b075e 0x10fc0c883a910ce 0x11a20c8c98d139a))) (q (q (w 0x3b6452f43a98ad6 0x249c49a89110776 0xc7c7d4486791e6 0x224445e88e50512) (w 0x2a924c6c8d3126a 0x87c35649cd8a72 0x3e4e0a088a89bbb 0xc96469832511c9)) (q (w 0x32ac1d5843f0a3d 0x3f5e26e8a3a9f9f 0x3f661fc83f50b65 0x24e649c893f1129) (w 0x13127edc16b04e9 0x32ac5ff4fdd877e 0x2ffe2f485bf1a0a 0x24444938aad11e5))))))) (q (q (q (q (q (q (w 0x1af44278a791fbf 0x153c2be89351fc3 0x6447ac8bff1f9e 0xebc02884b89fc7) (w 0xd413a4fe5803e 0x188429281f51fcf 0x3df27f4c315005a 0xc429280530c36)) (q (w 0x3fa41d384b90046 0xfe44a886b91fca 0x160c32f86fd1fc6 0x8e40c88f591ace) (w 0x3f9601882549efb 0x26327f4c0530971 0x3f8c2fb8bff1efa 0x1bf25ffc1911eb2))) (q (q (w 0x197c0c88bff0e1e 0x307c0164bff9eb2 0x359c7bec5830a2a 0x6446b34fe38cbe) (w 0x197c5528eb71efa 0x326c1d583f517be 0x2ffe7ac8bff087e 0x8a7bec0310a49)) (q (w 0x40401e4feb80a2 0xf27f6c0b71552 0x2ffc7aa4fef846a 0xebc18a8e9897ff) (w 0x3fc635984951d33 0x9525ffcf5917fe 0x11845fb4ff38396 0x3fde55789349feb)))) (q (q (q (w 0x27c249fc93f1e71 0x51c1274f398ad2 0x1c147fa851e9ff3 0x19ec0b385e49ff7) (w 0xb40b28fe69ffb 0x3a662df8e989fff 0x363430f81f50059 0x2f8c68285830de6)) (q (w 0xf9c7aa8f250b7e 0x2ffc0c886030bfa 0x3f401650019eb2 0x3f3c30e8ea30ce6) (w 0x16fc74c8cab0756 0x396274cc5f117c6 0x3d4c0cb50039f2a 0xe40b8810506fe))) (q (q (w 0x1ae47dc8239006e 0x8843828677126a 0xb2082c6ff0e46 0xdfe30a8527016e) (w 0x2f7c3828677020a 0x19dc0d5861e820b 0x21fc18f87909f73 0x234c472891f117a)) (q (w 0x3e2c17982770576 0x1e460a3825504a6 0xe5480181051d6d 0xfd41f383fd0322) (w 0x400474c85fb1cb2 0x4a2082cbff1eb2 0x39666cb80a30582 0x1e460a38f830f21))))) (q (q (q (q (w 0x94a082c1051ea9 0x21fa7c5c2b51ea6 0x2b0e48188a91586 0x3e2c51b81970582) (w 0x24d435e885113da 0x38ec76481ed0e46 0xe401686770c42 0xc5401085251efa)) (q (w 0x160c1ca8aa5075e 0x12cc3c88eb6946f 0x9fc12147919fd2 0x76c17988bd1152) (w 0x6ac100818302ca 0x28f40168677042a 0x1440118a910322 0x1e4425c8a91807e))) (q (q (w 0x6441fe8a37074e 0xfd45ef81050b06 0x3a642fd83f907ce 0x1e465ff8f592002) (w 0xb4764c677183d 0x400e75b8f8b8a2a 0x2f7c51b85830f22 0xff408283e707ea)) (q (w 0x400474c85fb0322 0x2a423c8cbff1eb2 0xe9c2c184b91fd2 0x6441fe8a37126a) (w 0x4141f383f517be 0x400474c85fb07f2 0xb2548cbff1eb2 0x1ad45488eb71f72)))) (q (q (q (w 0x64451b89350f22 0x160c1fa8bdf07fa 0x2ffc2fd83e7020a 0x3d547ac90011d32) (w 0x147c7ca8314820b 0x21c23c8c9cd0ada 0x188a51bc27f052e 0x3d52548c61d03f2)) (q (w 0x3d647f881050f22 0x1e46371892c820b 0x2ffe46c8af510e9 0x220645f8af51101) (w 0x2a2a3c8c79111a1 0x51274cca950192 0x27642e286310ef6 0x3fc6165809c8ef7))) (q (q (w 0x8a800c65f0e01 0x2b401150059f72 0x1a3c0df868a815b 0x23243718918837f) (w 0x242457a8878a00f 0x4c166819690f3 0x14942c08bf6a013 0x1644347500b8a42)) (q (w 0x8c4151824ea01b 0x281624c8a04a01f 0x376a808c03f04a9 0x3b44a344f589ea) (w 0x12642b4851ea027 0x247c5a688f2a02b 0x2d3649389111266 0x346a5c8c1591721)))))) (q (q (q (q (q (w 0xe42924d1b8e12 0x3ecc47250178d6e 0x406624e86b89f67 0x40643598f7d1b15) (w 0x406e7b590170042 0x22a40a089e91001 0x406c4f4c89111ca 0xb14093501b91a6)) (q (w 0x160c63383850712 0x28fc37f86fd1e66 0x17cc2fc901b0e16 0xc5400f802107f2) (w 0xe5455283af075a 0x28fe0c881051a36 0x3cce11882a71079 0x30a80dc4951fd1))) (q (q (w 0xc7c14087a50f7a 0x407e45e8b91203b 0x239480d84b31e66 0x247c49389331122) (w 0x346c1fc85f911a6 0x405c7be8250a037 0x17fc21f8f6b057a 0x125480d8cab0756)) (q (w 0x4086336802ca037 0x359c37e85830b02 0x27a446950238e0e 0x408c80d83950bf2) (w 0x27a60c88105147e 0x19dc80dc6c90df9 0x3df401684b91746 0x10fc75185830b02)))) (q (q (q (w 0x125465583ab1f9e 0x5045918f2ea047 0x244445488bd10fe 0xab437f854f1122) (w 0x1c2c71282770572 0x17e44f48fbf16d2 0x125481183f907ce 0xf9e0c88105147e)) (q (w 0x1ae425c85d72035 0x10fc24a90171efa 0x17b465583ab075a 0x416082819107ce) (w 0x3d521f3c0311e59 0x5ac1364105820a 0x22f43238dfe87f3 0x249c499889111ca))) (q (q (w 0x12547be84b893d3 0x30060158c00947f 0x148a607c65f181d 0x3cea797c0b90ade) (w 0x21280bc233060a 0x3454454408580ca 0x3e4c448501b9122 0x60e0c182009f27)) (q (w 0x408e23184670bc9 0x3792812cf9313b1 0x409e082875d18ba 0x3776336870f1bb9) (w 0x412814c2290d59 0x35047c7502b8eba 0x40b62c1823b0176 0x40be29282e10c45))))) (q (q (q (q (w 0x379428e823b05d5 0x40c681581050322 0x8c06d8fed1f1d 0x8ec17881ad035e) (w 0x10cc18a902f0a3a 0x14745b04433a05e 0x10cc6f28b618d6a 0x414813902b093a)) (q (w 0x2e22219d0310322 0x35ec5394fed8e0e 0x23b44ac8f48a04f 0x3d260b2820091db) (w 0x1792301cffd0c05 0x802815c1f503f2 0x40be10d83830312 0x16d2168c2d104dd))) (q (q (w 0x7b41c24ecd9d9a 0xc1415c903185d2 0x235446f50338466 0x247c2c9887e91ab) (w 0x22a447989031122 0x40d611d81e48b27 0x21fa81bc5171d6e 0x3b2c1765039960a)) (q (w 0x40f64cd8b90a077 0x52c1128ecb03b5 0x2ec0f2503f835a 0x41405d9034a083) (w 0x4162198eb70322 0xea20c8c14704a5 0x547f850358906 0x10fc08283ae9fe3)))) (q (q (q (w 0xae441e41058866 0x410e0ea831a8867 0x6ca822ccc90045 0x411e59982ef03ee) (w 0x412629384351b9e 0x4c272fc0211cbd 0x3ada09ac13502a6 0x164285504b83ca)) (q (w 0x21fa826c4b5097a 0x14e425a504f853e 0x414e71c84daa0a3 0x3b927d8c53b1f61) (w 0xffc2db4ee5856e 0x153282acfb10b72 0x3adc7d880df086a 0x1d740f282eb0a4e))) (q (q (w 0xbc25d50578176 0x2ec824875ca0b3 0x3adc25e50498466 0x417611d8deea0b7) (w 0x417e47983bb1221 0x1d72830c5811ce5 0x10846f250639f1e 0x419e75b8aa8a0cb)) (q (w 0x3a82834c99912d9 0x249c45e88e50c8e 0x184c177506b9266 0x1ade54385230d6e) (w 0x4172836ce9f0a49 0x41be765906d0c26 0x184e177861320d9 0x13d624a853909e9)))))))) (q (q (q (q (q (q (q (w 0x416e24a805b20b5 0x32a68338eb71951 0x1352836c0d30a4d 0x2502838c4db07da) (w 0x41ce27c8941892a 0x12642b484e509a5 0xa42b78b7a89a7 0x41d626e84b496f7)) (q (w 0x16ca83bc4df17b9 0x13942b48cc91f62 0x370283cc7190916 0x334092507b8a72) (w 0x3afa83fc0f120fb 0x32b43af872d8e5a 0x215c4cc8a3d1a2a 0x214451c85c9073a))) (q (q (w 0x3afe0a082950d7e 0x1d4c41b8ebd0c65 0x37cc7ba4837852a 0x3afc32a8837065e) (w 0x31cc42d873d147a 0x10b442b89990e72 0x214451c85c91a2a 0x3afe0a082950d7e)) (q (w 0x34546568ebd0e59 0xe7442b8999147a 0x1afc4288a390b92 0x912396c141052a) (w 0x18cc41c874f008e 0x11341c84633852a 0x1136088859c8723 0xf0c2ea483998ae)))) (q (q (q (w 0x31ea0a9c00102a6 0x37cc3db4c7b8abe 0x32b60e481488f6f 0x1d246988c65128d) (w 0xe5458f810498cb 0x125427890509be7 0x16cc31b8fb09eeb 0x1c6424584e520f2)) (q (w 0x54e3ea8152a0a3 0x244283cc41b0889 0x10b482888370aca 0x1724320865511ca) (w 0x1cb475f8d1518e6 0x22a44818f93052a 0x28f42a786050d06 0x26644288a390e72))) (q (q (w 0x14ec222483790ae 0x420631a841b20a3 0xba4841c1ad0045 0xc4411883391bb2) (w 0x8c09090549bb3 0x415431b8cc8a0ab 0x171282ac48b0e32 0xe8c7cb9085885e)) (q (w 0x28e43db4f979206 0x1ede42d873d10a2 0x3e5c2b280c50ea9 0x173a2b2c9031222) (w 0x13945ee83b10dd6 0x158c2b250878a9e 0x27b43db90871222 0x214451c885b0e7a))))) (q (q (q (q (w 0x9522b1c8571332 0xbac0d68149019e 0xc941198dcf05d2 0x195c2e84325863a) (w 0x4741ef415782ae 0x198c58b802d117a 0x415432086990cc2 0x158a08ec7190622)) (q (w 0x47447283250536 0x37cc41b908102ae 0x214442b8a391332 0x1804245854f1e82) (w 0x54c3ab43df8d7a 0x15642ae855f18f6 0x26640ab885113da 0xe74264415390ae))) (q (q (w 0x5c00c813f0b92 0x247c2ae855f02a6 0x28e439c83d91206 0x6642b899910a2) (w 0x3d1445e8caf10fd 0x180400c8289053e 0x6635e83df0a9e 0x22420a9c4e516b9)) (q (w 0x41484040198032 0x64493429f8c6a 0xc9475f88a88033 0xd94072894687bf) (w 0x131c0628d310e92 0x22f40a989111f2e 0xc9437889650caa 0x18143418ebf1152)))) (q (q (q (w 0x29e44f6848b053e 0x214451c885b0e7a 0xd7442b899902ae 0x1afc42789e50dbe) (w 0x54c1ef87b682a7 0x122c14f86050d06 0x54e481835d0d7e 0xf7e17480b32105)) (q (w 0x190439644c985d6 0x239408e90551152 0x215c4cc848b053e 0x640a989030d7e) (w 0x22f20a9cf410c02 0xc9417489650696 0x22a40d78dcf0466 0x18147ae8ebf005a))) (q (q (w 0x1566341890306ba 0x87c19d85a70711 0xb438c8ecb0cc6 0x253a1c4cf5d11ca) (w 0xf7e188823307be 0xe222b1cbd72089 0x54c2b7856b0ab2 0x3d04300848b053e)) (q (w 0x239408e88a882a7 0x215c4cc848b053e 0x15ac1c4411d8d7a 0xa6c14a811d0ade) (w 0x1804245829f02a6 0x1954632411d9e82 0x216c39e86f10f6e 0x54e42789e50dbe)))))) (q (q (q (q (q (w 0x14a42ca844912a9 0x18d420d8487088a 0xcbc37683250b9e 0x22a46d38c2302a6) (w 0xf64341891f1d7e 0x27b414d835d0c0a 0x55c4288859102e 0x240c70188571332)) (q (w 0x380c4288a391be6 0x47400c8f410c02 0xc744b288bc8033 0x18ca1c4c3df1bb2) (w 0x22a47c98b211d7a 0x22f44e48ad88ab3 0xfc1ce82570542 0x14a40a48af71516))) (q (q (w 0x18d420d8487088a 0x156418283890042 0x28e430283d90d06 0x215c4cc8851147a) (w 0x840a48a6e8acb 0xa5445e88a91bb2 0x308c2b282770512 0x214451c89ed1be6)) (q (w 0x3d7448f86bd11ca 0x6408e8f410c02 0x111200cc8911206 0xbba08ec41b090e) (w 0x11242e745658a36 0xbfc216883a8b4f 0x28f4120875f0b92 0xa6c70188511472)))) (q (q (q (w 0x6449346339a2a 0x49402684b68033 0x1c6406680f1020a 0x27f46e08ecd0d3a) (w 0x1a6624a84f10a72 0x3adc0d685650c41 0x153c6e782331b46 0x153c83b8f448acb)) (q (w 0x1cb681f8eb68ddb 0x1cb477082251f95 0x1596765854f0aca 0x215c37689991489) (w 0x40fc833472d9c06 0xb419e80b907be 0x23942b286610cc6 0x3d7437588910e5a))) (q (q (w 0x3d0400c854f0d32 0x37cc69943df8c02 0x3adc83380cf152e 0x642a783df0c6e) (w 0x14fc22240cf9e82 0x18d420d8487074e 0xf7c067892687bf 0x33e3008f410032)) (q (w 0x15960828f750c01 0x1a661198dcf0991 0x32241b280cb02a5 0x41cc43f8b050226) (w 0x205c14d823d064a 0x380c42d873d10b2 0x18ca065c89111ca 0x55c06588a91f26))))) (q (q (q (q (w 0x239470188571332 0x32e302891f1122 0x54e839904f0711 0x90421680c70601) (w 0x28f42e48ebd048a 0x345435f88511472 0x54c4548f93052a 0xd747ae86df1122)) (q (w 0x18041ef86830196 0x642b28105019e 0x330a063c9271e82 0x54e27885bd01aa) (w 0x125482d805b1ea1 0x2cc83741579d6e 0x225c68a88868483 0x313c4d08df28603))) (q (q (w 0x189c18082410196 0x18040ab8aa11d6e 0x223468a88a08197 0x3adc0a981570196) (w 0x18dc34e869f17ae 0x1a0c06780c70c4e 0x18047a0801907be 0x31e75b8ee08033)) (q (w 0x251c23c810b0b31 0x251c23c81088197 0x42632a8d2c819f 0x6c3a487eb019d) (w 0x54e11d9056819f 0xbc42bf81af0059 0x2ec11d90571436 0x79483342418932)))) (q (q (q (w 0x6449a43018172 0xc962508ea48033 0x1d2422487e90195 0x373c30940cb8b2a) (w 0x51c0ed43898466 0x15961858223035a 0x240a2ccc4892101 0x9aa309c8f30e6a)) (q (w 0x184a135c6b30a32 0x17dc2a7875d0a52 0x3a0c01145198032 0x37412b46338466) (w 0xb234fc0231b9e 0x1bae11d90571ce2 0x153c396c5390eb9 0x1340b890088e6b))) (q (q (w 0x3c0c76286eb069a 0x107438f848d0d5a 0x4174293830703aa 0x125405d823b20ae) (w 0x159411181ad0042 0x146439a854f018e 0x8a183c0190bee 0x1cd620d851981ba)) (q (w 0x3ec435b80d70b71 0x2ac448147b78166 0x214451c87e991e6 0x18dc06387eb8d7a) (w 0x642fb83070c4e 0x8d47f243078a9e 0x3d041838f5c906f 0x51c119824e860f))))))) (q (q (q (q (q (q (w 0x18dc2b2488d8616 0xc1e18389348acb 0x261c74c842f1075 0x1af40e1885113da) (w 0x240c3f583a115d2 0x642fb868311e6 0x122414f47eb8c0a 0x1fae3f58934853f)) (q (w 0xb9c82d83890209 0x3adc34c86330046 0x225e76584c88713 0x23ca4aac2370672) (w 0xe224b2c0190bee 0x33b45eb43898aca 0x41d24d0c1051956 0x26847f08539092a))) (q (q (w 0x642fb84950a72 0x37924d0c7eb060e 0xe2475b8a978836 0xe263f580190aca) (w 0x1ab47c2836d20b9 0x18dc11181ad08d6 0x17dc2948eb70b2a 0xe7c6694ae9923e)) (q (w 0x36ac2e28e0d017e 0x3c0c45e862717ae 0x3e3c20d848d0696 0x1d746e48de51436) (w 0x1c7c75e831d0176 0xd2c19d893911ca 0x2ba43ae8dc91f1e 0x22a418e86f10c82)))) (q (q (q (w 0x216440b895f147a 0xe244288a391fbe 0x29e400c85f70fd6 0x268418386bd109e) (w 0x29e47ef824112ca 0x642fb86bd109e 0x37a200cc865060e 0x647ae43078a72)) (q (w 0xe2618e82728033 0x667a080191269 0x2cea3f5c2911e55 0x51c0cb48658b82) (w 0x198c60f4965856a 0x6a417449a197ae 0x1114349846895d3 0x7dc1754b5d882e))) (q (q (w 0x334e0d6905c995f 0x33b601681af20b9 0x1074696c49d14d1 0x368e27c8dda9a63) (w 0x188200cc019126d 0x334a6e0c6ad08da 0x1d726e4cfb11b9e 0x40426ecc1471f62)) (q (w 0x3ec42528dcf028e 0x1d7411985290a76 0x1af442889ed1206 0x39c600c89350bfa) (w 0x3a0e06a80d704a1 0x2f72738ce711eb9 0x26644998a590762 0x24d435e84e510ae))))) (q (q (q (q (w 0x1c940ad87529d4b 0x22a46c480470e8e 0x24cc3238a5711ca 0x26644f284a50212) (w 0x213c1d1839d13da 0x1af4545885110ae 0x3ec40db8ea51222 0x240c3ae89350a52)) (q (w 0x3d7473880190bf6 0xd2c1394e71924e 0x3d7452b802d029e 0x131c151805f1266) (w 0x26644f28a7920d6 0x244435e8857109e 0x318c3aa4ea5926a 0x362414881dd1d7a))) (q (q (w 0x23947cb88a9005a 0x279408489330c8e 0x213c51c8a3d1332 0x244435e885110ae) (w 0x15bc4938ea51206 0x39c42a785690ad6 0x39c600c89350bfa 0x3a9629c8fd91ee9)) (q (w 0x12d402d83f519b9 0x14e424a84f51986 0x3ffc17843f589e2 0x6bc835834b046e) (w 0x3d744278f3f13ca 0x2394454802d1532 0x153c2b5856f07ea 0x17ec2fe8e711d4a)))) (q (q (q (w 0xfd600c871d126a 0xc741958d5f1179 0x1ccc0ad87288e3b 0xe741e187d30fae) (w 0x14a43ae47d39516 0x19342af87d30faf 0xf64260871d0de2 0x8cc0a789330c8e)) (q (w 0x1bc415183888c9b 0x38d47a2805f20d6 0x295c7ae814f0c9a 0x26644f28a7914b2) (w 0x247c3238857109e 0x240c49988e50d7a 0x53c119871c8713 0x279452b8f5d0de2))) (q (q (w 0x191c42b884f1332 0x153c49988e50d7a 0x40321c4c9270712 0x157c3a987d3040e) (w 0x3a1a326c6470aba 0x41ac3788237063a 0x191c1ec84c10c9a 0xcb43a9464d829e)) (q (w 0x244437881091b12 0x3af43a3864d1e8a 0x22a41488a1f18c6 0x247c3238c5f11ca) (w 0x27947ae893314b2 0x28e451e88491332 0x1af44288857109e 0xfd41c489271206)))))) (q (q (q (q (q (w 0x642fe85fb126a 0x19361858cd28713 0x1c7437847d3818e 0x8cc79f87d30a9e) (w 0x279452b8f5d029e 0x239442b884f1332 0x1c7635e89330c8e 0x329c088808b10fd)) (q (w 0x1d043a382af001a 0x42402f875304e6 0xcb412089111776 0x41ac378831d065e) (w 0xec479f8ebd0dda 0x205c62f8a591eba 0x21244cc89e50ece 0x21640a78a39147a))) (q (q (w 0x287c4288857109e 0x1c7445482911532 0x24cc472891f0c8e 0xe2449383d902e6) (w 0x24d42fd85fd07ea 0x376453743898032 0x153c15a86df11a6 0x153c2728bdc87eb)) (q (w 0x6c40485348e3b 0x13fc0078dde8a6b 0x1d023e9c2c10246 0x360400688098e4a) (w 0x21fc0228297010e 0x244426183bf0fa6 0xec41fa88a90e3a 0x28f44cc876714b2)))) (q (q (q (w 0x5cc428885710b2 0x24d42fd83d90bfa 0x6448189330712 0x3dd21fac9350d7a) (w 0x1af44288a391be6 0x6449a85fb07ea 0x15a427284d087eb 0x35fc45e471d8932)) (q (w 0xc740a7805f04b6 0x1c7448884c70fa7 0x296452b86f10762 0x213c4cc89e514f2) (w 0x1af4499864710ae 0x24d42fd85fd07ea 0xfd649383890032 0x3cea38ec031096d))) (q (q (w 0x29be78f8da31e4e 0x37cc52c8e5d1601 0x214442b8a391332 0x153c24c89330d7a) (w 0x8d4537892709da 0xf0a54cc499001e 0x5c3ea877b073a 0x2c2c0af83990eae)) (q (w 0x3a2c13640178516 0x3adc25a47578462 0x234c48184df111a 0x1d5c45e86df002e) (w 0x317c52c8a57029e 0x27b442489991be6 0x1af442888571472 0x247c43f855d0abe))))) (q (q (q (q (w 0x13041ec81730c8e 0x249c15a823d0932 0x29ba00bca991266 0xc741204757846a) (w 0x27943788f3f1eba 0x191c35e87d5909e 0x5e00b8933124e 0x31ec1d886ed1205)) (q (w 0x28f44cc8ebd14b2 0x214442b8a3913da 0x287c35f815f02ba 0x22f4323855d04fe) (w 0x3124493891f1152 0x29be27684990a9e 0x1f5649386470fa9 0xfd400b893314de))) (q (q (w 0x17f42fd89350712 0xd040164a6f8032 0x321403a857b0afe 0x29bc35f827f117a) (w 0xfd400b84ed1152 0x17f42fd89350712 0x16440d34a6f8032 0x2a5458c8b110b86)) (q (w 0xec43768903008a 0x215c51e899914b2 0x22a414b8ab510a2 0x249c323891f10fe) (w 0x1af400b89330faa 0x24d42fd85fd14de 0x5e00c83f50712 0x295c57987d30de1)))) (q (q (q (w 0x249c7a289110c8e 0x213c4f288571332 0x17f400b89330d7a 0xfd41c48019126a) (w 0x667538eb6802f 0xb2063c7e3018d 0x286c1c4c33d0676 0x24da1fac0bb0482)) (q (w 0x2eac3454017802e 0x28e44df88450b9e 0x164632385c7103a 0x12d2376c4951c45) (w 0x1bc23e9c49509f2 0x25a42e247d590d2 0x214451c881f103b 0x20742e34a6f8d7e))) (q (q (w 0x2a667be8d32903b 0x1dfc3a98acb02c1 0x1a1407489468eff 0x56c2e840e98c96) (w 0x9142e184a6956b 0x2c4662387249603 0x1a325d5c2fb0e8d 0x212432585d103be)) (q (w 0x15c3764bdd9332 0x2dc17383588ddb 0x5c32f8d3e988f 0x1bdc763852698f7) (w 0x33762c1802c990b 0x6bc6428d691ace 0x1534359841b0c42 0x5c32f8fad181e)))))))))) (q (q (q (q (q (w 0x31ec72f81490466 0x2e248144d3f8bee 0x397c32f854d090e 0x34fc6afc2331f5a) (w 0x31ec2fb8e5f0292 0x12c12a4d3f802e 0x303c18b86b50292 0x5247d64d7f9cbe)) (q (w 0x8d412a4d818d6a 0x35fc06e80df0292 0x31ec00b8d3f1cbe 0x14242024d3f8bee) (w 0x359c5d68c051aff 0x1acc20d8621190a 0x5c32f8c0f0a9a 0x17dc0088e5f020a))) (q (q (w 0x294c1674c858d46 0x7c06980df0d3e 0x5c0a48d5f190a 0x3a4234fc5f71cbe) (w 0x15346428d5f8836 0x359a642ce5f002e 0x187c30e85151d1e 0x34fc34f8c851b02)) (q (w 0x397c00b865f0bee 0x4184016469f98f6 0x34fe1d088f2990b 0x1a7e294869f1516) (w 0xb26eccd6919b9 0x1bf48308e2386a6 0x1a7c4814e5d9712 0x1c0428b894e8d3f)))) (q (q (q (w 0x357c2a64e71867e 0x3a3c3804e879cbe 0x360430f861d0a2a 0x3a1c06f80d91402) (w 0x1a7c72f870f1ce2 0x1a7e63d80170cbe 0x180408e864d0045 0x1bf2326c69f020a)) (q (w 0x106c83c8f570d46 0x3606082865f0046 0x5c6c085650c99 0xd4c831464d8d3e) (w 0x7c05986991a82 0x1a7c00b82330c9a 0x20f4152898c8c9b 0x1482738c6b50096))) (q (q (w 0x127441b802d0b06 0x3ee40e581c9106f 0x39c4743cd6b0c3e 0x180408e80230c9a) (w 0x5c32f81050d3e 0xaec0258f22823b 0x3ee40e588369ce3 0x51c7388d6b0c3e)) (q (w 0x3df47bf48378cbe 0xc5c35986b50836 0x47441b8c0f0046 0x476326869f002e) (w 0x35fa41bc5831741 0x1bf45d68c050d46 0x3ea2607c0171ace 0xc7401683551826))))) (q (q (q (q (w 0x1acc4a88c0f106e 0x197c63d869f020a 0x303e3008011002e 0x23ca609c65f1d0d) (w 0x5741cc4d7f930e 0x114c45e887f123e 0x29cc55685d501de 0x23cc48883bb168a)) (q (w 0x266442889ed124e 0x3b644278a7910ae 0x364c43b43998d7a 0xbcc1cc88f911ae) (w 0xb40ee835505b2 0xe660db831d106e 0x80472b814f10cd 0x359c2c1802d0356))) (q (q (w 0xf4c2868fbf0732 0x25442fb81470446 0x197c60986b3181e 0x5c63d811d0d3e) (w 0x41e43518e90823b 0x5c08e80230836 0x476326869f020a 0x15f402f84c71221)) (q (w 0x8d4290803d0a9e 0x29e402780b1093a 0x5c08e86bd109e 0xd1c016404f8d3e) (w 0x3ba41ccc6fd023b 0x1c3c229d0610e1e 0x5c027864d8cbe 0xd242c18700809f)))) (q (q (q (w 0x219e6af80228d3f 0x373412a8055059d 0xc340598a530292 0x18d431b8bd70466) (w 0x304e1ab802c981f 0x263472886fd20c2 0x15f437d4c7b8cbe 0x1a746078c7a9abf)) (q (w 0x1fa2607c017009e 0x28e43138c0f0bee 0x303e02786bd10a2 0x1a74607865f08a5) (w 0x3f12027c017009e 0x8d4784835507da 0x212c02982cf0976 0x41cc24a8017141e))) (w 0x4538c02 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,27448066082),(11,1144050660432199899),(12,71637009259452786955165844),(13,224855228514332),(18,222656339492894),(32,10330469444392132485142),(39,5030634339837538939477557408866425),(49,1540300897387798553),(52,2877935295169348960279),(66,103064136107847780455882772),(86,986400480124199067),(97,435602805551565982582913287379059521019945),(98,102770500966292360578662429),(99,589330491430671611160809783483),(101,3925083617560566476540705699522339165423632412),(103,479136183784248833237107495046275626401817),(116,7951576108575361786147479936008270),(117,1270064574820999191),(121,554662426678488025538321612936),(130,129758010237125),(132,1612358492499927119),(139,29017097570010325697396760),(142,1148531167630712990),(151,1342104577746755623),(152,1860009738398629923),(154,15237474504785585840163),(168,11437553318590417281059),(169,999919527893909691),(171,70428009625833667906863261),(189,31133049917344037327937561),(193,589329885639389040764133908645),(200,6789217068525815144596),(211,4464621033075992297528),(222,8486322028005896519738),(223,1657386792661942317),(240,1396146674501820463),(242,855786745484386458),(243,11806208974138999431207),(258,7464206541842138184950295105355804),(260,10920765256401179451430),(278,594281343638898662748470952072),(288,1058466323385270459),(305,1616836251590639624),(309,71335294322393693130547373),(335,8892389117548641870029),(341,869295345343127705),(360,5030513008111428601936143814164630),(364,8707723493685574607012),(367,8191345281054270775475),(380,6247170344760175767050932489363484),(381,11363460092572981239833),(384,67103463621887390765170847),(387,1013430326977396917),(392,112163139592373),(393,105565801365684),(394,14228742341),(402,3925083617560566459210149760015281021025353749),(408,11437553315291949621286),(411,122106156644342787438133278),(416,869295345141883030),(431,1004406083547447455),(440,68010268680583499793031353),(447,591806371546135859857825841326),(452,113262651236539),(456,12175278980096028401733),(457,1914070528260866115),(460,9445881514499979616414),(468,71939388288306286689861830),(473,1477228511432826888),(475,12101501009351378804744),(483,6653437517734143567478510691098649),(495,8892389109851255054537),(499,8634067138824910708885),(506,1058466323385295035),(508,8523251547150365376687),(537,9187347842953188278420),(550,12986944727638283395101),(551,188022327468054),(553,2765612308761133825432719502079656352764305576),(566,1008921229322182856),(569,1477242805352472646),(596,1531305793096949828),(597,1531274456545697812),(612,71032472495102539003814066),(613,594281949503896141948328804446),(614,1004422027741298887),(617,8302021239698682855574),(628,1013430327111508121),(634,1013430326977274009),(652,121509726486677),(666,3542193746400703250460),(674,123160135155924),(675,118210252177591),(684,484613269424503804317591393080868384210985),(688,1540281106178498585),(689,633898146676455121517207363740),(690,8892389092256921264297),(691,38084705520614419095470110),(712,4381498185526936781967276615983140),(713,8265096218106125418648),(716,8892389113150192591044),(723,1612349146651041871),(769,5172628539734807906794770336891055),(777,116561655308380),(793,8080592741425252499626),(796,16108069098),(797,145690525548574),(806,1148550411903000769),(807,14093884491595489140783),(813,38085258972482823352860702),(820,1085494518957334697),(831,42207857228854686786719678552132247725),(844,8670956115124821647541),(847,9445881514500852031647),(859,4807512974987410561600737579991194),(866,206716306726967),(880,1785963),(883,38085074432970197226061852),(885,549711573879893098299791720596),(886,8117553797862075375769),(887,29017724957491956652818462),(897,1148550411030372527),(910,8117540287063797563547),(914,26105888802),(915,59379332710420),(916,26374324258),(917,22971951976621062603735068),(918,1013431976647631035),(919,26911195170),(920,220457182003228),(921,224855362748446),(922,8670965130571285889173),(923,4464621025928227291209),(924,3481897),(925,544987237797265430),(926,3547457),(927,1544788004811014176),(929,841828546301437003186116427785),(930,145690391314460),(931,213310356422684),(932,216059135492124),(933,179775251775516),(934,220457316237342),(935,222656205258780),(936,1932084926770348099),(937,213860246470686),(938,2878034374362090684444),(939,64987622063128154029334681),(940,1878041731241902147),(941,3514711),(942,122060556427451),(943,1387144422915153961),(946,3449113),(947,3514649),(948,3547417),(949,2498843),(950,3219739),(953,990910129817329860),(954,3088731),(956,3219749),(957,7220837434544460348437589731328028),(958,3350821),(959,64639999057443809625233140709329264674),(963,3449129),(964,1121500773102297238),(965,3547433),(966,3219755),(968,136355146842232),(971,2531625),(972,3449141),(975,122060287959190),(976,2547993),(978,3449143),(981,3547447),(982,3416379),(983,122060287959189),(986,29319255323512129057988617),(987,42540103378093202111635124928386531485),(993,128658297209010),(994,3219787),(995,465555464738499039330294502794114902655017),(996,72544035543945052127821884),(997,96717644530287597978984473),(1000,3187015),(1001,8117553797862075695257),(1002,1891581669866717246),(1003,122060489056349),(1006,3449161),(1007,3481929),(1008,3514697),(1009,1071985919098699949),(1012,195727298461804),(1013,544758000333977082968960106549),(1015,4169401061505434820681),(1016,3449173),(1018,3394583748519991353364),(1020,2810177),(1022,3449175),(1024,1387144423317872681),(1026,1121523314298650777),(1027,191869879681052),(1028,17784389666),(1029,1121523315104096440),(1030,34155032438498081972142108),(1031,2892119),(1035,3514721),(1036,71032620136623418419798216),(1038,1603340846676484124),(1039,66527701696548),(1040,3449189),(1041,59379802611785),(1042,2924865),(1043,3023207),(1045,3449191),(1046,495452590168531014),(1049,3416427),(1051,1148538865956937887),(1052,973127259929486183690892836893),(1053,4132561623149539852316),(1054,828761849185239188),(1056,201765618565150),(1057,1616854396015837264),(1060,3481969),(1061,117110337872040),(1062,71939757254721205549359317),(1065,36573585135081779057991705),(1066,65289410679062857581273236),(1070,8855509141299683492042),(1071,195720250826797),(1072,15168348341),(1073,972894631594852509),(1074,128658297209019),(1075,5192928280801351725921215005950108),(1084,103371644043178590817992759),(1088,103372529342778942411227223),(1090,1693453527530406009),(1094,842274297536159913),(1099,71032472495104188405473458),(1130,886437612311621326649788203072),(1134,99140772654471251879985222),(1142,70730646913609992655159390),(1143,8855473093253559672903),(1180,9150449851756031451193),(1181,864791196093849657),(1182,6715371514092491055158),(1183,614090803668666511792611557433),(1184,8080646798915438813337),(1185,7969961829224420925593),(1186,196825936879654),(1187,215509513912350),(1188,351317057905901598),(1189,3800380596242677555230),(1190,8523409194030192017609),(1191,869299194237984922),(1192,9408897944465281007823),(1193,4169459615997910188102),(1194,8670956115125022974135),(1195,8855491124151589601401),(1196,2809977),(1197,66526762426438),(1198,23892697253),(1199,3383607),(1200,680110068347633719),(1201,1697891148137685030),(1202,58337349310489194053025928),(1203,188183208167241234436258545692),(1204,382843905034723356),(1205,342309858516942876),(1206,1612350796187099174),(1207,1148549312391004318),(1208,140203773485214),(1209,8781708649255677542556),(1210,104466155389082),(1211,3468402264857574424644),(1212,129208120131762),(1213,215420307399721715249061240852),(1214,1148540515224240286),(1215,140202699612334),(1216,8781708649257825312970),(1217,28413151353713248679927833),(1218,11437445230550160171049),(1219,186923151433801),(1220,11437373172956122243097),(1221,3481957),(1222,9150620994039832821928),(1223,7121289991998116454554),(1224,188023938146383),(1225,544759813722670512407171031194),(1226,6936804533563573993620),(1227,1148548761293119647),(1228,3481959),(1229,2941239),(1230,31133049939862585220587543),(1231,544982288182976537),(1232,8892389100502855819420),(1233,1148531167496462494),(1234,140201558532283),(1235,7010609527555657932954),(1236,2941225),(1237,13245014472893621649444),(1238,34156213151715989725290537),(1239,8744747603266966757530),(1240,130305752391836),(1241,1148554810352320734),(1242,131405465510046),(1243,131404995747998),(1244,1121518367436087446),(1245,77682376290325531360313508),(1246,195718774595620),(1247,3383655),(1248,3800344561398210437140),(1249,1121496924677259414),(1250,544968544019193876),(1251,968391031363518614),(1252,933437922117682742450549350441),(1253,1612476689999913039),(1254,123709890977989),(1255,1040449725718405270),(1256,1153058408301600951),(1257,27649843256),(1258,188574364868663),(1259,1153058409375342775),(1260,8120729636),(1261,66525017341988),(1262,1148538315932745878),(1263,36574175502958527894716457),(1264,3088743),(1265,66527836299334),(1266,3383679),(1267,486424497843773481),(1268,8855473088860211445887),(1269,1121523865061073065),(1270,3416405),(1271,414377900331573318),(1272,999917878962200774),(1273,1535758262815981588),(1274,382846104058011673),(1275,462835199969628904653715635879836150726681),(1276,544966344794513428),(1277,544986138151518264),(1278,1013431976647631002),(1279,544968544019193892),(1280,77380144655277889508679840),(1281,20871847992),(1282,986406529182982294),(1283,1148541614467752086),(1284,869299193969549462),(1285,1148524020402397338),(1286,1400655222199984169),(1288,1121523865665339585),(1289,1153061708514517182),(1290,1153058409375342761),(1291,1148554809680863401),(1292,8670969634171383308442),(1293,1058466323385409690),(1294,1914090321684652073),(1295,544996034964029478),(1296,77380661380311126722076848),(1297,869297544769233046),(1298,77682892619015061048082582),(1299,140202699579566),(1300,9371950397727291392174),(1301,1121515067961417897),(1302,4464404833902378024992),(1303,1121514519010992287),(1304,2629943),(1305,8523395679932774949014),(1306,1153058409979510985),(1307,819738703185780789),(1308,3416421),(1309,1013430327178879126),(1310,3416373),(1311,990912329042010314),(1312,19647332235249631598346276),(1313,1153058408301519029),(1314,196825936937063),(1315,1153058409979633880),(1316,29319845709414273399390228),(1317,113262516822174),(1318,8781695141208057897161),(1319,1153061707843354831),(1320,1153061707843297487),(1321,1148521271623344282),(1322,8781695141208057634985),(1323,1612358493171146790),(1324,1612358493171146822),(1325,1148524020133961878),(1326,96717644530287048760139807),(1327,544992184458739750),(1328,986392784549593258),(1329,1121523865061089461),(1330,29319919527918514207105053),(1331,140754200231993),(1332,999919527894007995),(1333,71939794188723605458084010),(1334,188573156950054),(1335,4464598501330470215708),(1336,66801010733996155004666020),(1337,1612349146651091017),(1338,34156250045203587925491742),(1339,2941285),(1340,3383639),(1341,3468402264857574424596),(1342,71939646596776409353797790),(1343,1148554810352296158),(1344,1121523864993988761),(1345,544987237797380152),(1346,77380440014875341092094105),(1347,71032583247640519694049452),(1348,1071984270166999079),(1349,66526628192324),(1350,12986944727639021772832),(1351,8302007728900203421846),(1352,1062978719843958959),(1353,66526628192276),(1354,66526158290964),(1355,1058466873409642683),(1356,8117553797862679724228),(1357,9408924972110828871846),(1358,1153061707239137463),(1359,77380661380308926490812592),(1360,2080827),(1361,77380144830941916288123055),(1362,14832795845),(1363,9408708772937214533798),(1364,999920078253891738),(1365,11363577191111565156377),(1366,1540287703718486089),(1367,8121057348),(1368,195720318197833),(1369,1531274456545533977),(1370,1612349146650763299),(1371,8892402627248079167657),(1372,1603343596932210761),(1373,11363487115820214427684),(1374,11363739320698083385380),(1375,11806208973589176557600),(1376,91817341993063),(1377,1531340433619353668),(1378,2292187139034779054635567727083550),(1379,96717644530285399425548319),(1380,1612420065150943270),(1381,11437373174605322559519),(1382,11437373169657520111641),(1383,11806208971939237896224),(1384,15906717853),(1385,195720653922372),(1386,103366442524836),(1387,195720251088973),(1388,1612345296145539113),(1389,11437274092115052650518),(1390,93694961046369001632358425),(1391,13577312604388260913200),(1392,206716306726937),(1393,8634076146023695745175),(1394,8121057316),(1395,1153058409375244457),(1396,7010609527555859275949),(1397,140754602934383),(1398,419274400994075149621299616567896236793881),(1399,106389641527147773230243913),(1400,13577312605488510672937),(1401,207264250781718),(1402,1540282755446136857),(1403,544986138151419924),(1404,544988887333396502),(1405,12986944728738600329241),(1406,1387139475112796180),(1407,29319919527919613718749209),(1408,102770058352531977319915540),(1409,89464679908407982143356936),(1410,4464548966684787482649),(1411,3800452668132514504777),(1412,2810167),(1413,1612349146650828835),(1414,12986944728738600034325),(1415,1071986469458731210),(1416,4784039383937637856640461027108013372894380066),(1417,4685968447312394436646),(1418,12987016787982039982109),(1419,1612349146650828841),(1420,11363577186163292930073),(1421,1121523864994128056),(1422,9187518998432739565704),(1423,23892697156),(1424,195720317935657),(1425,126038486647647107098779684),(1426,5030565002197725974164590453653668),(1427,117110606307492),(1428,140754602672239),(1429,140754603065407),(1430,1612350796187099206),(1431,74962256302719313584382120),(1432,1544765462204956694),(1433,855787295844245658),(1434,1153061708312830135),(1435,1603343596931948585),(1436,1148550411903025342),(1437,15168323771),(1438,8634076146023695745211),(1439,1040453574143418569),(1440,495452590168531017),(1441,633900564343545836997891719328),(1442,1540287703248609302),(1443,767553957406875633023147507767),(1444,4685909891719199383577),(1445,15168323765),(1446,99140772681506046871142468),(1447,3023169),(1448,574473699433001613256558190728),(1449,1121528812863496361),(1450,1396220891603853334),(1451,12101573072443377524806),(1452,58337681405927365620793497),(1453,999917878962176183),(1454,40047719724170117953834380880804102340),(1455,1153061708111864030),(1456,71032767728592055201939643),(1457,11437526296993122934806),(1458,71032767724088456044175514),(1459,1121528813870317761),(1460,1148554808674230456),(1461,124258908332215),(1462,855786745819873430),(1463,13577312604387119996969),(1464,195720653414436),(1465,34155954870292205582065737),(1466,77078171666487937311948987),(1467,495455339551440964),(1468,4058770141606545268804),(1469,70730462473201304254800026),(1470,8191322758108935610527),(1471,9445881501855595847854),(1472,1153061706769293471),(1473,1121517267924459668),(1474,1153061707239055519),(1475,1153058409979502793),(1476,1153061708514156719),(1477,128655344173108),(1478,1153058409979224233),(1479,11437274092115052650534),(1480,11437445232199628939305),(1481,1067476271016558792),(1482,13208377722364716834889),(1483,1148554810352271576),(1484,9482495752530923241638),(1485,1540282755446349903),(1486,12988048112296238112800),(1487,8523251547150365376681),(1488,999920078253711519),(1489,15705358491),(1490,71939757254703061325463722),(1491,1540300898059345942),(1492,9445854480807251869865),(1493,960734560577736262139922186265),(1494,1148548761561784510),(1495,1121515067961442473),(1496,855787295844245674),(1497,131406606221470),(1498,9445854480257496055977),(1499,8560262144282467025032),(1500,1396207697464320022),(1501,66526762426390),(1502,140202632265839),(1503,1121523864054464665),(1504,7822104082230603603991),(1505,60755311598650549368701076),(1506,1121506820483260569),(1507,846782120179434926642609709095),(1508,1153058407294894249),(1509,28412966809694825110355993),(1510,9445818464106941358256),(1511,950363987597811866),(1512,1396176911138742319),(1513,1153061707440644286),(1514,130307832791211),(1515,132507057873052),(1516,9408839397120100876486),(1517,11437373172956055117849),(1518,1914091971288031279),(1519,9408897943914786971846),(1520,70125667467947571359850649),(1521,1062978720179642575),(1522,9445818463007429746864),(1523,9445818460807802511536),(1524,8670969634721742831774),(1525,544983387828838425),(1526,65289410679062857581273238),(1527,923343489412268188),(1528,8265136757100646998196),(1529,96717644530288698296016921),(1530,8633891473697612832933),(1531,128656686538949),(1532,1121502422638174372),(1533,12080996517),(1534,3468379729814993813526),(1535,103371053648289039773073463),(1536,1144037465621446831),(1537,99140772654444857224904745),(1538,126458804224199),(1539,1004420376862851223),(1540,8892402627248079315142),(1541,8781708636061336756398),(1542,1058470172212977850),(1544,1008928922883293336),(1545,1148531167496429742),(1546,12617996332615760011289),(1547,547233880191141913280371900569),(1548,72846562344929316084162736),(1549,34155733437280435375947804),(1550,8560293671679284551816),(1551,8781713157803979694253),(1552,864790095776915513),(1553,186923486978125),(1554,21945139234),(1555,58488323967010291819139297937610440727),(1556,195720250761257),(1557,1153058409375260825),(1558,1153058408100274329),(1559,1153058407294894233),(1560,1153058409308422345),(1561,1153058408301519001),(1562,1153058408100192409),(1563,1153058409979633848),(1564,1022421581367271574),(1565,13577312605486631624745),(1566,96718234970215894344867865),(1567,2679109),(1568,7932955736791659724953),(1569,96718530190178667869995049),(1570,12986944728738533318729),(1571,66195773033912847847219355),(1572,8191327264458147291289),(1573,126038486647647107098779689),(1574,1153058409375523029),(1575,1693459025088544889),(1576,1121518367436087319),(1577,3394583746320766631961),(1578,11363739317399145783337),(1579,1769967986112372780),(1580,1153058408234492057),(1581,1085496718383702214),(1582,128657827389637),(1583,1657386792662081613),(1584,12101424440460393652249),(1585,11363577191111296720925),(1586,3568251274284779609753291598113765404778528796),(1587,1080995314088116392),(1588,240186059693386569948638650393),(1589,1153058409308299417),(1590,1153058409308414153),(1591,6896259451301740873991538916704284),(1592,20106541040451789587940862701739425820),(1593,108209781791902498289950756),(1594,29319587364915352709799961),(1595,1612347497383321641),(1596,8892402627248079429833),(1598,1121523865061089433),(1599,1071984270166614182),(1600,104465954168982),(1601,8117526762517664342170),(1602,9445881516150119317662),(1603,8781690634857772146863),(1604,1585320401457225760),(1605,23576414872910430543773720),(1606,990912328639266975),(1607,124809536331924),(1608,96717644530288698228908057),(1609,15168397495),(1610,1531274456545533981),(1611,1531277205324603421),(1612,9187478468785610612949),(1613,128106796474565),(1614,1657386792661819437),(1615,1396215944204189718),(1616,855785096552530079),(1617,34155954870293305093693513),(1618,959382182504931349),(1619,12986944728736788094997),(1620,8191340774157517881516),(1621,13624737989),(1622,11476992165),(1623,6936818042713390014618),(1624,96718234970215894479085593),(1625,77077839544019371282784454),(1626,1121528813870317752),(1627,34154552760098472675680297),(1628,33852911673072115048087580),(1629,213310087823369),(1630,2878016359962641629193),(1631,1013430876867567764),(1632,1697919189308506192),(1633,1013430327178862740),(1634,5050896939377620237924734133133460),(1635,1121520016770474167),(1636,77380144857966262831554733),(1637,69521462848593783112138902),(1638,8892389116999288766630),(1639,25234964536),(1640,70125667436420724566597785),(1641,1058466321573306541),(1642,1396146674501804054),(1643,1148544913002586302),(1644,1121500773102297254),(1645,1148521271623344298),(1646,1148540515224502446),(1647,4766918444614664554833730048950426),(1648,8670983144970668122312),(1649,117579473290164895983525910),(1650,3023205),(1651,13171484235866900537385),(1652,15168323733),(1653,7890704117940789910293919891177497),(1654,8670956116224199057566),(1655,12544222869319833788441),(1656,3800421131387498938398),(1657,633900564638729786918658711745),(1658,7859159753297432559769),(1659,195720317935661),(1660,1008928924963709084),(1661,7084410014100092207259),(1662,990912328840634522),(1663,382843904430719004),(1664,1148554809076883643),(1665,9187528014428490023111),(1666,1153061708111863998),(1667,1535780805556273184),(1668,29319919527918514207105049),(1669,75264229467180991491211424),(1670,89464679908407982143356964),(1671,1153058408301404313),(1672,2695489),(1673,1121520016770474165),(1674,66527701671977),(1675,11437553318590484504614),(1676,1062978720179380399),(1677,1148554809278423230),(1678,911217564834510601242796285999),(1679,8191322758109136625814),(1680,186922681475101),(1681,186922681638989),(1682,7121298999197572677802),(1683,140202833617055),(1684,1153061707037786271),(1685,1540282755446136863),(1686,122060489179323),(1687,1616823056242884630),(1688,1058467972921286843),(1689,990912328840544404),(1690,66526292525078),(1691,616566079247609641456335503534),(1692,9187564034978299257016),(1693,12618009845614806229017),(1694,1121523315305283753),(1695,13422469189),(1696,9408897926320587399322),(1697,9372022455321329320094),(1698,8707921675162345603239),(1699,6936804533563641110676),(1700,8670825501388973662362),(1701,11363487114170745593876),(1702,9408924972110828609702),(1703,77682892866741631346016448),(1704,36573585004460896585949213),(1705,8781695141206178521257),(1706,11806208975238511042597),(1707,13577312605487772540976),(1708,111225344864155832655814697),(1709,1153061708514517055),(1710,195728975241289),(1711,1153061708313092311),(1712,1148550412104114359),(1713,131407075934375),(1714,1148548761762881719),(1715,1148550411768807614),(1716,1148547112294277310),(1717,8892393622247847977167),(1718,1540284404982276118),(1719,1148554809278374072),(1720,84628386424216047893815318),(1721,8560194582591139020881),(1722,140754602934335),(1723,1540284404982276166),(1724,12618036870511374032969),(1725,13245334258707493216329),(1726,84628017358724685541613588),(1727,186930399248469),(1728,42374031010737405033156521226143105180),(1729,342309858315640860),(1730,13134568211026828140572),(1731,12987079838376689066064),(1732,14093884489945752018975),(1733,9187325324955051458708),(1734,1148547113099509926),(1735,1008927823371681944),(1736,102266259726501),(1738,119860593516741),(1739,64382716206256697879199880),(1740,15906439365),(1741,995399983804268701),(1742,11806767423241572450336),(1743,8191345281055881576644),(1744,1540282755446251587),(1745,8117526774615043907737),(1746,8855491124149307170868),(1747,12986944728738130567197),(1748,106390158108042179646234701),(1749,11437274093764252966950),(1750,544997684500004920),(1751,72846082657525255842046112),(1752,8744806156658789417129),(1753,11437846119095172792358),(1754,1153061708312879279),(1755,1153061707843117231),(1756,1153061707239137439),(1757,1153061706769375391),(1758,8781695141208057569449),(1759,8191327264458147291295),(1760,42540184515162581979670905412962877610),(1761,130306960498860),(1762,1121517267924459716),(1763,999920078253867167),(1764,71032693932608561176076469),(1765,136901614280841),(1767,112162871140533),(1768,918837140670292132),(1769,8486331036855090610326),(1770,1153058409375260841),(1771,1153058409979240617),(1772,9408897946114548285614),(1773,8117540287063797440665),(1774,9408924974858399916207),(1775,972878685320454280),(1776,4169459615997507575881),(1777,574473698178451860764287598728),(1778,120960977551547),(1779,999920078253867159),(1780,990912328840544437),(1781,130870389374329168530317337),(1782,74961665934850811890303125),(1783,986391685037965482),(1784,8597038522895112151190),(1785,195728707903685),(1786,8486331036855291936932),(1787,66528037658660),(1788,15237402452140289875993),(1789,96718234826097957221507104),(1790,1657386792527847503),(1791,4685968447310448222249),(1792,1747458785142210588),(1793,206716306726953),(1794,66526628192333),(1795,34155733495842075348115481),(1796,124258908299445),(1797,1657386792662163504),(1798,195720317820963),(1799,129208120156338),(1800,70125667485965818562945160),(1801,4464548965035050205204),(1802,990909030104334515),(1803,15168364722),(1804,1153061708312879291),(1805,1148550412104114363),(1806,1148550411902787771),(1807,7859218298442515480729),(1808,229254349103172),(1809,1148531167496462510),(1810,1148554808472903833),(1811,11437553318590417379366),(1812,6678523088336269287572),(1813,11363577188362450542617),(1814,1148520721666203814),(1815,93696436957034982704324649),(1816,11363487116369903132708),(1817,2793753),(1818,1540370724899528726),(1819,7859258829188887683222),(1820,126457461932231),(1821,102266125508775),(1822,131405465313438),(1823,70125113957525223174865049),(1824,1153061707239186583),(1825,70124745022643199228035208),(1826,1523819),(1827,8855513644349823500479),(1828,1785915),(1829,1153061708111528111),(1830,1153061708111790287),(1831,1153061708111732943),(1832,1153061708111470767),(1833,9187514478338759835815),(1834,864795044384964757),(1835,855784546662473897),(1836,304928894237698004548296326711805285138568),(1837,131956429430987),(1838,9445881516151394754747),(1839,123160135106733),(1840,7084410014100092207255),(1841,837761893560393765),(1842,128657693196491),(1843,4058770141606545367113),(1844,5050797892083890572844701569441844),(1845,8781695141208057634991),(1846,9187491980683735875782),(1847,5192893617573557357036902855041192),(1849,1153061708514443471),(1850,72846082666532455566549145),(1851,4103759085442152755578015949273537178761412636),(1852,88255385108873683681992741),(1853,6715425557287482589209),(1854,7969961814928219381908),(1855,7969961830872748654745),(1856,8191322759759008489673),(1857,828761849185181853),(1858,1148544913472209071),(1860,119860459299015),(1862,8154307658476785385629),(1863,105015844110507),(1865,6287846589754574833312759378591799),(1866,6287846589754574833312759378567223),(1867,71939794188730202729169068),(1868,66526158290973),(1869,1785983),(1870,2080986),(1871,2080979),(1872,14093884489946221781047),(1873,8080633286467893411994),(1876,995401083450245292),(1877,1004412130525642903),(1878,633902376736029476273035395222),(1879,8744603467186022228116),(1880,12685050021),(1881,65289853400927223747420313),(1882,968391031027605652),(1883,121510733455532),(1884,9408884439712907468966),(1885,1085494517682479270),(1886,1603450795893104685),(1888,9150593986731289845845),(1889,990909030104375449),(1890,132507192090782),(1892,9408902456310104449197),(1893,112163139592379),(1895,1153061707843092655),(1896,11806641322452408827960),(1897,77077323035165512447508633),(1898,1148544913472151727),(1899,1148554810352115913),(1900,864791194214801465),(1901,1121513418693992617),(1902,1121518367436087494),(1903,136901614297225),(1905,1040432131384615062),(1906,7527140876319328665753),(1907,9445881516148173267102),(1909,206716306645045),(1910,72846488553457668425375913),(1911,77078171666487937311948992),(1912,1148549312122831006),(1913,140203773452446),(1914,9408879910273146044591),(1915,1080961229026295973),(1916,1148547112495603902),(1917,77078171666480240596091070),(1918,1040449724778659998),(1919,1040435979809628329),(1920,633898146676441610717519790248),(1921,9445818463005819003055),(1922,9408915964910835785879),(1923,9408668240539762811033),(1924,1148518522240155807),(1925,9408879922918737649830),(1926,9408663729243554046105),(1927,7010591510958125162646),(1928,7010587004609718722710),(1929,4787176090580830979885349832261781),(1930,4169459615445604016169),(1931,1148548761964175519),(1932,9408879927317589729454),(1933,70125519893996081396629640),(1934,105015575642279),(1935,968391031027835033),(1936,122060220711071),(1937,1022418282630906004),(1938,1148547113099706558),(1940,671102868958674997),(1941,544758000333977082968624529461),(1942,8634067138824910708890),(1943,8302025745497400500383),(1944,10920765254751643549704),(1945,1121496924677275796),(1946,9187464955237546303636),(1947,9371810785588482990238),(1948,8302021240249378316486),(1949,7859182273494592667801),(1950,13135162773048992120900),(1951,1917055),(1952,2081002),(1953,128650981548068),(1954,139653010866271),(1955,9187325324955051434148),(1956,71938096854073946102120617),(1957,631424382291869182459486134455),(1958,6490940593293536096501609198829630),(1959,195729177788484),(1961,11073953860),(1962,2080954),(1964,1917114),(1965,1062978719843868847),(1966,1523839),(1967,918837140468826260),(1968,1693459025222631545),(1969,16108044397),(1970,4464621031424040296501),(1971,76775977105064730318864568),(1972,990912328840503455),(1973,112712828297402),(1974,972895731106496667),(1975,869295345544528020),(1976,122060556427466),(1977,1148538865957069002),(1978,1013430326977437892),(1979,13208377722364716572713),(1980,103371791689222865969561694),(1981,71333560143779537660231848),(1982,990912328639266965),(1983,6936791021115222990996),(1984,1004423127856693406),(1985,824258248953856148),(1987,7637816842660053696670),(1988,6641372848823957151769),(1989,5172598827662338803228567936540830),(1990,999917328870719643),(1992,1153061707239121071),(1993,12080971813),(1994,8597182658426904944837),(1995,195729714479181),(1996,8634062630276407222431),(1997,11437945196087818256446),(1998,999919527894007959),(1999,75264524673640661775818925),(2000,7527140877968797483156),(2001,14832697541),(2002,1148531167496429726),(2003,140201558532279),(2005,13208949749344905117896),(2007,74961665822245425828266046),(2008,123709890977964),(2009,594280739175997867031116865589),(2010,72544035543945052127920296),(2011,544992183921860649),(2012,9408902456311715061933),(2013,113262516879511),(2014,113262516986039),(2015,1148538315999994054),(2016,1058466322579832990),(2017,71939794188739547437023390),(2019,17047544035),(2020,8080592741425252507796),(2022,1116994424627773462),(2023,999919527893991621),(2024,72846488553450519318053022),(2025,129208120131771),(2026,1022432574470013076),(2027,1013430327111753878),(2029,8523251546600273993878),(2030,1540287703718486083),(2031,1540357530760839262),(2032,1035945575462150238),(2033,42374031010737405033161024827045691565),(2035,855784546461073563),(2036,990910679573217461),(2037,117111679975573),(2038,1148554810351902895),(2039,945855437886111892),(2040,41210124826677110246065858751696650388),(2041,6678523090535762395284),(2042,131407344656581),(2043,16643883076),(2044,6936804533563976687785),(2045,631420150387336677060953809086),(2046,9408879933363896836265),(2047,62266690297158011813347483),(2048,9445881516151193452734),(2049,5172598827662338803228568406573214),(2050,77077728922105571733528732),(2051,128657894359136),(2053,77077655067571434596901018),(2055,846777347407683748),(2057,1765453939110952983),(2058,1013430877136019658),(2059,959372836052836505),(2060,15168397490),(2061,98967321780332),(2062,51678789104298364001248999207747379241),(2063,5050770656191628579629649661222953),(2064,1148550412171329694),(2065,1040455773703495846),(2066,98967321780292),(2067,4685968447312595968073),(2069,1040455772025512107),(2070,9408897946114615632059),(2071,4827790424065085954034364730122400),(2072,633883637795520634162293129391),(2073,77380439803184168775884975),(2074,72846562295390820097409222),(2075,8228243272802927886523),(2076,5608355187295238455361),(2077,7527140881267734954138),(2078,13245226151423164997673),(2080,986392784549593261),(2081,864795044384907420),(2083,70729097265500169579102362),(2084,70730351788228313427124396),(2085,66801232166983733471494298),(2086,5030592245342030360152408197726389),(2088,71334925378498971968291012),(2089,69521425950599286816833686),(2092,972894631594852503),(2093,8080633278769701159069),(2094,120409141239978),(2095,117661166788679),(2096,1153061708514418895),(2097,990912327095533726),(2098,8634067138824441004219),(2099,999919528095088794),(2100,1914091971220922406),(2101,115461271246285946395549790),(2102,8191349784655307554973),(2104,8597182655677521797270),(2105,8080633281519486935193),(2108,71335294317890093301997764),(2109,77380144799411771832705225),(2110,864779649745641624),(2111,105563922063512),(2113,1058458075168858268),(2114,195719311499332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s1846902,get4 s1846902 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s1846902 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3f8a507c5831f15 0x5c08284531ad2 0x418450744538d46 0x197c6f484530df6) (w 0x114e00b804f020a 0x12ea507c1570045 0x33241ff8c0f80a6 0xf7c50784530e1e)) (q (w 0x125400b865f0c02 0x2c9a1ffc105009e 0x3b6464f4453828e 0x38a47c1805f063a) (w 0x146c029803d1672 0x25cc31086b50a2a 0x257c24a84530396 0x37a40a3865f109e))) (q (q (w 0x14fc54c44538046 0x125400b84530836 0x7482d4453820a 0x95c02c8126941f) (w 0x51c18783071402 0x219a183c2b5141e 0x1a7c1838eb71b02 0x1af450784530e1e)) (q (w 0x13c32f810507fe 0x55c6cc4307802e 0xc1c5eb8637141e 0x2d846b3404f809e) (w 0x187c310841d134a 0x55e00b865f035a 0xc1e6b38ba117d1 0xbc21ffc49d0a4d)))) (q (q (q (w 0x1562229c61f0d6a 0x181448188911f2e 0x313c4288a3d1472 0xd5c4c645599842) (w 0x13c34185589403 0x2a6670e80168ab3 0x156600b864d0ab1 0x1acc05d8b6520b9)) (q (w 0x127411d86b90c9b 0xd4c37b906317e2 0x359a5b2c70d06a2 0x2fc453581af12fe) (w 0x40b46b34a6b8cbe 0x39743868b6514d6 0x387402780170cbe 0x24e464f4a6b802e))) (q (q (w 0x17c07f8fd106aa 0x8c35a80dd007a 0x127420d851b0c3e 0x197c72f8e971d1e) (w 0xc7435e884f12be 0x21fc4c488bc96cb 0x24442828193013e 0x8c09489dd03b6)) (q (w 0x24e401880b1006a 0x7dc1aa83d30a42 0x20dc183802b093a 0x1af4427895f0626) (w 0x1a8c0829079063a 0x29ac38686a516ca 0x1bdc02785590bee 0x2ab44934193802e))))) (q (q (q (q (w 0x153c2be8911060f 0x29e447981931ace 0x17dc00b86bd109e 0x197c37d41938ab2) (w 0x14142a783068a0b 0x213c53c891111e6 0x357c2ac85f70d7a 0x64e00b865f0326)) (q (w 0x288408ec11d0e01 0x197c387869f0ada 0x7c01088669443 0x14142c0848c96cb) (w 0x1ab45b28a2118f7 0x29ac0c9870f044e 0x5c32f85590bee 0x3adc8168a868327))) (q (q (w 0x64c24a801702ae 0x149c01884ba82af 0x4145ef841d07da 0x28040164559892a) (w 0x26ec0d586a30ab2 0x55c18985f70296 0x64c75b8017009e 0x34ca2acc0171ace)) (q (w 0x15646cf4a018062 0x15660c98495020a 0x28862c185812005 0x4aa535c1ab1375) (w 0x14425b80e109f2 0x29ac01184b78162 0x288401683df092a 0x15642c085830296)))) (q (q (q (w 0x1c340c981050bee 0x5c02781570626 0x234c55d88a88ab3 0x2ce41aa893911ca) (w 0x28f41898a6b0266 0x13c00b86bd10a2 0x2aee0c98eb702ae 0x22a448f8a5d0049)) (q (w 0x9c413b88e511a6 0x7a432c814f107e 0x311c7a685cf0baa 0xd46b48eb5063a) (w 0x149c60583d50062 0x2f7c20e83b10c42 0x1a0c374802d088e 0x266424a865f0c0a))) (q (q (w 0x1af442d873d10ae 0x2ac3b582129673 0xb5c45e81e10222 0xc741ab836306ca) (w 0x213c4af88510f5a 0x359c071885b0e7a 0x2af409989bb0346 0x22a448f82f50522)) (q (w 0x2aec59c88e511a6 0x1a0c2878eb7036e 0xc4c3518193020a 0x214451e860102e6) (w 0x13c00b870d0d7a 0x4146cf81570ab2 0x60a109c193092a 0x60e3528a6b0356)))))) (q (q (q (q (q (w 0x8c352c0511a65 0x288483c802d0306 0x84c2c085830dee 0x55c18985590c02) (w 0x13c00b865f0d46 0x14140c1c193020a 0x8740164213802e 0x180424686ad0a0b)) (q (w 0x197c16c86fc8ab3 0x12dc43342d98626 0x52c189849505b2 0x4142ac85f7005a) (w 0x15b42c08b650cbe 0x60c1098a210b06 0x55c00b804f0326 0x3e2c34f811c809f))) (q (q (w 0x3adc2b18c7b0902 0x197c34f85390a82 0x47600b870f16ca 0x2544016870f1b69) (w 0x1a7c0c98495023a 0x5c32f804f0e1e 0xb2027c04f1532 0x3f842fb898d1ca2)) (q (w 0x418437d854f0b06 0x5c32f869d1abe 0x268c37e411d809e 0x1bec2c1858102af) (w 0x13c34e811d0cbe 0x16041cc411d802e 0x47400b869f0df6 0x5c32f804f0d3a)))) (q (q (q (w 0x4768389052809f 0x1d520c1c1131af9 0x156c2ea81e91d32 0xeec53983a10c5a) (w 0x2b5c47987e91fbe 0x64e49389031396 0x149a109c04f1eb1 0x15f407f80fb023a)) (q (w 0x19b41ccc02d05b3 0x15f46af90611ace 0x47453444b78932 0x125445e825f00be) (w 0x24e435f884f12be 0x3d7c25787ae823b 0x359418e811d028e 0x3adc3008017175a))) (q (q (w 0x10443a3411d8a7e 0x2d1c3a983970726 0x111c5658dab02be 0x22a448883bb1aa2) (w 0x247c479802d117a 0xd4c497892711ca 0x359c49c831d06a2 0xe4e38686951aca)) (q (w 0x2d142e283971339 0x29e44288a390c0e 0x17545398651109e 0x244442b89990776) (w 0x104649388f3117a 0x213c4af839310ad 0x24440c1887e8727 0x1566472891f117a))))) (q (q (q (q (w 0x403c13b82bb007e 0x51c6e7888d1ebe 0x1af442c87670726 0x3adc29f81b7023a) (w 0x5c3868213009e 0x14a430986010d2a 0x247a08ec2130eba 0x34520c9c9110326)) (q (w 0x22f44488b170c0e 0x215c4cc89271152 0x17dc6b2892f189e 0x13c1098695023a) (w 0xb3c42542bb802e 0x359434e810520e6 0x4122167c5f70d2a 0xe4e24c875d1cbe))) (q (q (w 0x5642ea83bf1391 0x244445e8891050a 0x1a546b2892711ca 0x215c4cc85f707b2) (w 0xb3c35e8393002e 0x84c027811d0576 0x108208ec0170e1a 0x3adc18d8525003e)) (q (w 0x8dc7ff81e505d6 0x29e47bc42bb892a 0x180415d8411109e 0xbfc65382488577) (w 0x36841d287cf0036 0x217c68a89d90c56 0x22a448888911f26 0x15f42a788e5123e)))) (q (q (q (w 0x24bc1ec849f1842 0x29e440b82bb0bee 0x213c42c8a39147a 0x84c02786bd10a2) (w 0x160c2c0854f0e1a 0x5c08e86f70afa 0x217c4e583248493 0x3e5c448902515fa)) (q (w 0x240c48f88a91222 0x3084497892711ca 0x205c7f083d90bee 0x28e451e899914f2) (w 0x214442b884f10b2 0x13c34182490d7a 0x4742be854f0e1a 0x145c8254249802e))) (q (q (w 0x8cc24a87c28577 0x28e40c988ec859f 0x29e442b899910a2 0x31920c9c6bd109e) (w 0x272c61487492026 0x369c263829b18ee 0x247c4888f971122 0x24bc49388e51206)) (q (w 0x205c39e81930bee 0x216c51c899914f2 0x214442b884f10b2 0x92411e82cf0d7a) (w 0x1c3408e854f0afa 0x84c169804f002e 0x47611b8eac809f 0x84c0c9cb890059))))))) (q (q (q (q (q (q (w 0x418481086fa8493 0x13c1098d6706a6 0x160412442cf802e 0x5c02782cf0b06) (w 0x9261a78ee6809f 0x23cc4888b2914e5 0x2664109833f124e 0x12dc2fb86bd10ae)) (q (w 0xb3e00b804f0e1e 0x22f4192c641162d 0x64a1c9ca9d0e02 0x26641c985810b06) (w 0x249c44886bd10ae 0x84c19f82cf0e1e 0x231a027c04f002e 0xa244e441938dc6))) (q (q (w 0xb3e5eb8d6a8427 0x24d21c9c55b1295 0x1074063404f809e 0xb3c8368950818f) (w 0x40dc8164411883a 0x2aa22b1c97f06a2 0x10d429346019402 0x184e07785668c0f)) (q (w 0xb218bc0d1062d 0x12740a940f181e2 0x2b62315c35302a7 0x19461dd8b911336) (w 0x12ec5fd8401032d 0x1a5624a81050c42 0x65c20083fd0975 0x5c4128869503ae)))) (q (q (q (w 0x1c147a5837306da 0xe401887230442 0x254429385391d6e 0xac2fd85fd092a) (w 0x65e20e80170cea 0xdb64818ab31151 0x21444f683fd90fe 0xfc404f84018d7a)) (q (w 0xea42d585af04aa 0x397c2d680350062 0x72c4a885270a52 0x1acc35a8d910362) (w 0xac2fd861d0c42 0x65c20e80170cea 0x95420041b1809e 0xc40ec81d7013e))) (q (q (w 0x14a47d885af006a 0x107435989510a4e 0xa41ac82390e46 0x110c7b841cb8056) (w 0xfb41f881ca8753 0x17ec391847f17be 0xea442e8705032e 0x107433a804f0362)) (q (w 0x1c4472f41cb802e 0x18fc35989510396 0x65c0d883a910ba 0x13c00b8675083a) (w 0x6c67a18932832f 0xe620cbc1971eb1 0x1e401641cb868e 0xfb65d686770733))))) (q (q (q (q (w 0x72e24a90710396 0xd1c1f8c3490059 0x180234ac7230803 0x2dc29346a39f2a) (w 0x1ebe20087048ed7 0xaa43f4c23904d9 0xf044a585d090cf 0x215c4cc85cf077e)) (q (w 0x22f2446c9110d7a 0x53c071888d10ce 0x190433b85d1005a 0x215c4cc84010f5e) (w 0x1c8c0e589270d7a 0x13c2fd85fd002e 0x14e435141cb832e 0x223607d87048f5f))) (q (q (w 0x72e7ac87af0395 0x1a5600b86950e09 0x1a52476c41b1301 0x3e8234ac04f032e) (w 0x252c45e42b5856a 0xefc0a780e310ce 0xec479089110782 0x249c01685d10b9e)) (q (w 0x1bd435e88571332 0x5c34a86410cee 0x13c39181970bfa 0x3c5c7d246959eb2) (w 0x3d407f80a49273 0x260611c8f08814b 0xb41aa8b631179 0x1904382831d05b2)))) (q (q (q (w 0x13541d8805f0b9e 0x249c24c84e51f7e 0x213c4af88571332 0x1dec75e85349337) (w 0x314000839d1516 0x24e445e82851d26 0x62c78705063a 0x21fc13682a31f11)) (q (w 0x19dc0168f0d0472 0x53c74a88bd1eb2 0x1bd42e785d1077e 0x5cc28780010c82) (w 0x1c4447288d31266 0x24447cb89cb124e 0x257c53c873d1336 0x28e44f68a3d1332))) (q (q (w 0x214442b884f10b6 0x13c0cb85fd0bf6 0x1c4447281cb1206 0x1af449380170d2a) (w 0x26dc659802c8003 0x65e0ff849905b2 0x26720e5c6751eb1 0x107442e42a3877e)) (q (w 0x1bfc0ff8c128bf7 0x65e0cb86fe8d2b 0x2674263855b1291 0x65c48883c1077e) (w 0x1a5445e8b0b02be 0x19042e885cf0396 0x213c4cc8a790df6 0x249c48f86bd10ae)))))) (q (q (q (q (q (w 0x159a3bdc001002e 0x131c33b802d01c6 0x22f40af899d1eb2 0x173c0e583bf0d2a) (w 0x266453c89cb0ba2 0x1af44888857109e 0x249c37d8641032e 0x143c000877b0b1e)) (q (w 0x1c12000c0170dd2 0x10743f1477b9e96 0x24e61e48fbe90bb 0x2b8c29384350a41) (w 0x1194659499b806a 0x28060ec82549377 0x288601480270cf9 0x8a535c42b2109))) (q (q (w 0x2292068c1d501a2 0x1c1254ccda51c16 0xa47c34abb86aa 0x231c0c1887295c7) (w 0x60e46488c1115a 0x21ce48486431219 0x1082463cdf7119d 0x2af446f4b3988c2)) (q (w 0x449a4b459146 0x1df63be81448003 0x391a5b1c31f18e9 0x288434f4b659376) (w 0x32606485348d3f 0x2d9637d8b650dfd 0x224447286511179 0x3dc2328c8d311e6)))) (q (q (q (w 0x3e725fdc53b082e 0x129a614c4d11c72 0x3264f684a30192 0x8c4799802f1ba5) (w 0x30a426a4c47854e 0x14046194c298932 0x31de2708c28989f 0x2e4263dc2bf1095)) (q (w 0x29fc7aa4c9f9462 0x32ce0008ca79eb2 0x25ba664c70b1539 0x1bfc37d83470692) (w 0xea42fd4d158e16 0x2394623901e9b03 0x44488f551a2a 0x247c659893311a6))) (q (q (w 0x29cc0e18ac49b27 0x28e44df89bd0b8a 0x155c2ad87db0fb2 0x11dc6518b4d13de) (w 0x24cc47983a10776 0x3d623ecc91f1222 0x240c3ec85f91b26 0x2c5a3edccb30002)) (q (w 0x322413caf1104e 0x2de441486310c5e 0x2c5a064c3a114e6 0x239445e89efa07a) (w 0x13f44488d131486 0x190406488f30bf2 0x24447aa87090df6 0x163c46989331206))))) (q (q (q (q (w 0x32cc000850f0fb6 0x73c0e882548fb7 0x2b16017883c9487 0x134411a8e410d96) (w 0x32cc2ff84eb20e2 0x26d25bcc4990002 0x2d9437d82d91c9e 0xb6661486c90dfe)) (q (w 0x46598b790bf2 0x1f6e3ed8f550932 0x2d92131c2630b9d 0x26d60008c290d92) (w 0x125429c84f30969 0x394433a8c1296cb 0x303a5bcc6ff0df6 0x42ff84f7092a))) (q (q (w 0x75c5934c0f9966 0x18fc6c9c1d91a27 0x303c08283a71b6b 0x303e3ed8cb30bfe) (w 0x3ada6e6c2b916d1 0x37a411a80530322 0x3f3a0c8c001057a 0x17e40c88e0b892a)) (q (w 0x6463ed8c0f0002 0x164649b8f930b21 0x18fa3edc7d91205 0x3244884c0f8886) (w 0x3976499890311e6 0x39c64998647126d 0x24cc47989110192 0x147c71c8f8c9d0f)))) (q (q (q (w 0x32f2745c4990a42 0xc840be89cb0f96 0x266453c87bb0646 0x1e5451e8a410e72) (w 0xa3410782f50f36 0x22a47c988e51002 0x24cc448891f1222 0x1f6c1ec85f911a6)) (q (w 0x39447278c128fb7 0x26d461486c90dfe 0x1ec83849b58002 0x39724dac499136a) (w 0x19d47b14cbd8c82 0x22a4472869513ce 0x32f42fc88d31122 0x1f6c2c787090df6))) (q (q (w 0x32cc2878cc9136a 0x32f67aa80010322 0x163c3848aeb0191 0x240c47989110fb2) (w 0x4659850f1266 0x28346d94aeb9eaa 0x5647ac8d1511ca 0x224445e88a904f6)) (q (w 0x457585f911a6 0x28360c88cbd1eaa 0xb6624c82d90001 0x3ed2575cfb311a5) (w 0x13447208e5d8e16 0xb642fc907109d6 0x3d5465e8a0d0932 0x28360c88cb30002)))))))) (q (q (q (q (q (q (q (w 0x28e448f8df316c9 0xeec52c88291af6 0x24cc47989371222 0x32f60008a0d1966) (w 0x17141cbc397168d 0x20c451c87ab1af7 0xf542344e8f9052 0xb429f841d0922)) (q (w 0x24bc1aa83570d46 0x1ebc32086430e0a 0x32cc4998a0d197a 0x91c652859c88d3) (w 0x1a2c0df85c30f6a 0x211c6f98b4d08e6 0x28e451e87e1102e 0x98c414882f1056))) (q (q (w 0x239417a846914e6 0x17fc0b984951992 0x234c0c888a90776 0x1ebc48f84771222) (w 0x24cc0008a0d197a 0x3a3a123c8f31966 0x21fc18e844704fa 0x1bec7b18e471f56)) (q (w 0x1c2c68a8e250dfe 0x2d32131c91111e6 0x1e543ef895f072e 0x12ec01f82430f36) (w 0x1bec36486a31f46 0x24cc24a86410c92 0xc7c47989110f5e 0x98c472827905ea)))) (q (q (q (w 0x32cc5068cbd11a6 0x22a412388bd0002 0x170c34543978322 0x1f844238e31169a) (w 0x20a4417882b147a 0x239417a839714e6 0x11dc12388bd04c6 0x23cc48888a9123e)) (q (w 0x32f43d788d31266 0x28340c88cb30002 0x21fc783802c848f 0x1f2c3658677029e) (w 0x35a437f870502ee 0x3d8c18e87390f76 0xbd4520879b147a 0x200414689e7041e))) (q (q (w 0x247c4998cc911ca 0x24bc4148f7684c7 0x2bac13d8d151646 0x22a47c98263117a) (w 0x3d5446989331122 0x91c27b85f90f5e 0x283424a81911966 0x17e472e42478002)) (q (w 0x3d544da82d91c82 0x283412389b91dba 0x60c88cb30002 0x21fc6018d110f95) (w 0x646499820f123e 0x30ca000c001124d 0x2ce429342478a06 0xb665d18263893a))))) (q (q (q (q (w 0x3f7a1cbc6291145 0x2c1c47944699e8a 0x2394684887e88e7 0xb1c36b46a39e8a) (w 0x3ccc0a383168f5f 0x1ae40188f2304a2 0x3a2a18bc2310a42 0x1f8600086d709d6)) (q (w 0x9441298f6b01a1 0x29fc7ac40d18062 0x3fc8298526936b 0x1264275802d01f6) (w 0x3aa4746854c941b 0x3442938e5f086a 0x346118849d062e 0x1d9c6b8805f1901))) (q (q (w 0xc7c12188bd0f3a 0x31d4022828f063a 0x22a417a891f1206 0x140c3ec431791a6) (w 0x1d12591c92709de 0xd94062800d05ee 0x1ef461180890186 0x1ea43d289ed0ece)) (q (w 0x262403283d90f46 0x44c49989110fb2 0xa0c18f8927123e 0x95c09989bc9673) (w 0x2924409803f1042 0x11dc1d08ea90b3a 0x1f8447985291cbe 0x247c08989331636)))) (q (q (q (w 0x240c591887f062e 0x329c47280010dae 0x2ce406888bc8fc3 0x2c8c43f83170fc2) (w 0x234c65380010dae 0x2242068c8e51206 0x28f415887bb1bf6 0x11418f8243117a)) (q (w 0xbd413b811318ea 0xb1c15987c8862f 0x234c17a831710fe 0xc5e49988e5123e) (w 0x21fc18f8c9f1961 0xaf415f88bd1122 0x34418b88a9054e 0x240c48f88e51266))) (q (q (w 0x34665388d3124e 0x3d540688d151eb1 0x9e413e887481a3 0x26f61418adc8fc3) (w 0x27362d689cd0819 0x1b4256ec2a70da5 0x1c247204b4d8e12 0x126427384d51cda)) (q (w 0x3244da89329807 0x190436884fd11e6 0x428787090df6 0x249c48180d10b1e) (w 0x3d52064c9111eaa 0x32606880c91806 0x1c12068ca311379 0x364431149b595c6)))))) (q (q (q (q (q (w 0x83462b4a919522 0x1eec5ce8369128e 0x1e7451e8a79102e 0x1fd419183210f2a) (w 0x1141478c751556 0x21ba190c2f50226 0x1b623cac7e10506 0x41f429147f5858e)) (q (w 0x14043fa4aab8b72 0x11413e897a8feb 0x14d6215853492f7 0x2832601c70b0da5) (w 0x1bec37f90610cda 0x240c18b88a8941b 0x2f065e088f4862f 0x28c66488a3117b5))) (q (q (w 0x2d6a619c6291bc1 0x21e445a4b5b89d6 0x22d61d88d7290f3 0x31d617a899f1269) (w 0x194c640c15f0ba1 0xcb432b86f08ca7 0x1d1c3f28b10865b 0x3af409d89690036)) (q (w 0x18a440e4b119846 0x155c20a4c9f9262 0x10563ad8751098a 0x17423a8c649128d) (w 0x2ad20f3c64b03ce 0x42c2cb4ab58c96 0x156c7ee4ca58ab6 0x31c63a38c710e4a)))) (q (q (q (w 0x1c92653c2c11c7d 0x1d243a38947156a 0x32ce0ec8dc2956b 0xe42266c4630999) (w 0xd743ca4391884a 0x1e562718e7e884b 0x38da65ec4951d45 0x124c7404cc9892e)) (q (w 0x35c624b8ec29a23 0x3ce26b9c5791da5 0x8844b24dc389ba 0x1d5e249875692cb) (w 0x1bb24d0c01d1341 0xa446a846ed8a82 0x2f662be8bd89aa3 0x2e826fdc6b31fa9))) (q (q (w 0x12cc1f34ba18206 0x38de19d903287cf 0x1042433c34310cd 0x14cc53244118b02) (w 0x33ce38a8cf294cb 0x40c271fc233208d 0x16ac4e64e418676 0x1ede00e87b6939b)) (q (w 0x3962634c28f18d1 0x2ec3754e4789f2 0x396615c8e688dd7 0x2bb23e3caad0f8d) (w 0xa3c4fb427d84fa 0x3d6c21b8e8893ef 0x179401681f70c4a 0x1bf40818aed9496))))) (q (q (q (q (w 0x1bec2b685bf0aee 0x2bb272ec66f0e12 0x341452886fb0b0e 0x29463378d5f0b7e) (w 0x277a576c57f1f01 0x3c72349df8536 0x30e14080c29c8f 0x33da734c0c91269)) (q (w 0x315c64a4cf78c62 0x308c67b8c958e92 0x13fc2458be09cff 0x13fc08d85b697c3) (w 0x3a262fa86a88237 0x3a2e2f98503172d 0xbd4634866d1655 0x247c472887f005a))) (q (q (w 0x3a3638385830b02 0x3d6451c8b1f1b81 0x1bf43fd81f103ee 0x23cc33683a1155a) (w 0x3a347458911005a 0x160c2c089030a9e 0x234c5508e690e0e 0x37062fc8dd4963f)) (q (w 0x254e321862912a5 0x2444499832110fd 0x2c7c481891f11ca 0x2c8c5d788f28643) (w 0x24cc18b87c91946 0xc5e17a823d123e 0xacc3ed8b230dad 0xc5e472823d062e)))) (q (q (q (w 0x24423e4c6431865 0x240c2a78321062e 0xc5e4698e69163e 0xc86383866d0df9) (w 0x140c69c47db868e 0x19dc7ac4b1f858a 0x1c2c01684010dfa 0x392a619c5830b02)) (q (w 0x30cc5504d39868e 0x249c734831711a6 0x1abc5c986a8862f 0x375610e8e889727) (w 0x122c5a9801116a1 0x15b45504b5389fa 0xc5e73483171c97 0x234a734c5f90da1))) (q (q (w 0xb0c5d44317862e 0xc5e18b89349753 0x33c2744c2af1e1d 0x36ac2628e8d82ba) (w 0x3a3e4af8a791596 0x2ff2748ce57188d 0x22f443f815900ca 0x1b4c13b89111122)) (q (w 0x3a663838e8b0be6 0x3a64328c6511221 0x3a8e1aa83209d33 0x189c3544ea5805a) (w 0x2e347528e989d4f 0x160c2c0854f1152 0x3a6655087070192 0x28ac2818b3910fd))))))) (q (q (q (q (q (q (w 0x1f1c563863a9673 0x1d6c3de89cb1d53 0x1ea43d287391332 0x83c5c882810f4e) (w 0x24085863a9723 0xf842cd89bd0c92 0x1f7c3d58813105a 0x200c3fe83bb08ee)) (q (w 0x2ce47ef88f30ffe 0x22f40ee8b911122 0x2394454802d1266 0x1fa2004c911123e) (w 0x18ee37b802d02ca 0x22a401683551d21 0x160474c854f0012 0x26f2004c0c90b06))) (q (q (w 0x25b23f4caf51612 0xaf45e44b09933a 0x240c0048aa09673 0x160c7524009862e) (w 0x266452b43178b02 0x244694b918ffe 0x30cc0644009924e 0x2600488d31542)) (q (w 0x395c1188ac504dd 0x26f43d08d7c958b 0x24d25e4c1130506 0x7bc0b840098012) (w 0x3220cec1a1033a 0xe1a0d0c8d31c96 0x1bfa0f7c38d03e2 0x1c1c7f68c339c46)))) (q (q (q (w 0x3fb4383906119ba 0x392e35d80091c47 0xacc47985f3177d 0x247c48886a3160e) (w 0x57c74646a39e8a 0x1ff45658dab098a 0x3a3c3f64bbf8f4a 0x1d4c3f384791a46)) (q (w 0x329419686f10caa 0x2efc40988690b2a 0x1f5c583c32b160e 0x1f5c3514bbf8d06) (w 0x23947a28bbf117a 0x24dc48f89271206 0x392c35d80091222 0x394c13a47d79152))) (q (q (w 0xf25dfc23704de 0x8ec1af81e51caa 0x3f408081031d3e 0x2472587d70b1a) (w 0x2c1c45e47d78d76 0x24dc48886830d46 0x1a8e7a288e5123e 0x240c351852920c5)) (q (w 0x392c35d8009124e 0x22a43eb802b0052 0x1f5e72f8c0e8d47 0x36243a98c9d0e8d) (w 0x211c4348da9065a 0x2c1e41683c11026 0x173c62f83bf0749 0x1dfc3e64c9d94e6))))) (q (q (q (q (w 0x173c2e88c9d0782 0x303c17386208eff 0x12747b985271cbe 0x16046b4841d0cea) (w 0x392e05d84529b13 0x140c3d7c5f90f5d 0x3a362c1862a9ca7 0x3a3e11d80bb1a81)) (q (w 0x17e443f8b2319a1 0xe5444889f70762 0x24bc7a78b37165a 0xf644938933123e) (w 0x1e643b287f11042 0x3a340164cd19056 0x3624752ce8f1d33 0x26fc097896c9d5b))) (q (q (w 0x1c9c1c887ed0c12 0x1f140238a65192e 0x190c4a38c1b0f1a 0x29dc40e404788de) (w 0x104c304812f0ba2 0x6c1df878f0fca 0x156c532882d0e9e 0x834103846f008e)) (q (w 0x211c62f868d0d16 0x3d8c6688643106a 0x24cc3ec8ead125e 0x247c493890311ca) (w 0x24169850f1222 0x2c62023c6a30d76 0x9c443f8f9304ee 0x22f411b82471b82)))) (q (q (q (w 0x295c02f899d029e 0x1e643fe882b1c6a 0x20b458383c1077e 0x24dc7a28a650fb2) (w 0x240c4728e711266 0x247c3908911124e 0x1a8c35d8009008e 0x1e644fb40479152)) (q (w 0x324a097c7f10eca 0xe741c942478b82 0x171457a844f0ba2 0x19441087fd1056) (w 0x10c04284a48723 0x2160898ca51836 0x2e521c9c3291835 0x104e32184771086))) (q (q (w 0x2902227cce71641 0x1d4c00d832f05fe 0xe3c1d287cd0f9e 0x17246398a590212) (w 0xa3441087871056 0x113c318862f041e 0x3224067401b8c8e 0x27b473f41098226)) (q (w 0x11343a4432f9472 0x1bc41b0868e889b 0x21a442388130b36 0x251c41c880c86c3) (w 0x81c1b0855f0aba 0xd8640988470d1e 0xb2087c10f0b2d 0x41842afc9a51a52)))))) (q (q (q (q (q (w 0x1a345a783688d47 0x160c1a986fe8e9f 0x1e361df85ce8ecb 0x1d1c005813d02f9) (w 0x3d14750413d8e82 0x8dc136478f926e 0xc9c103836684db 0x20760f281b28f8b)) (q (w 0x20d67478d691d31 0x196241cc2fd1835 0x2cc71f48419082 0x24ba421cdcf0046) (w 0x27de49988f30826 0x25602580950079 0xb6c20d851904a1 0x8cc54381530a4e))) (q (q (w 0x26ba28cc0bb093a 0x373a4d7c63f181e 0x27a449b4a418836 0x1b54591850694ef) (w 0x2c1e48182bd1672 0x32b40a481d520b9 0x2c1c6238a7683ab 0x2475680470e42)) (q (w 0x1e3c45e4b078d76 0x1ac01e478f91ca 0x301c3754b198096 0x2d3e05d849d007a) (w 0x93482e835f0a31 0x8cc0148b19169e 0x35aa28cc0bb093a 0xb483182eb1966)))) (q (q (q (w 0x1e3a639c0bb06b6 0x1e3e25287ed13ca 0x24dc4488dff1179 0x4062668c92711ca) (w 0x11c35d80090466 0xd3403b878899cf 0xb6c0bf8cd89a53 0x17d46598fd10d56)) (q (w 0x149c22c90631d8a 0x34a401680bb083a 0x1aac0bf89c299b3 0x41741288611005e) (w 0x17d415e823319b2 0x107429384591d8a 0x34a401680bb0d66 0x188416d878882ff))) (q (q (w 0x3d1c7918cb3005e 0xb4831841d02fe 0x34a476282bd0466 0x5fc1a58e9082ff) (w 0x247a0bfc6bb0012 0x1d4c3f384791b0e 0x204444088790cae 0x11443f689ed14f2)) (q (w 0x18463c78a7b094a 0xa0c6fc8761010d 0x22c45e088770656 0x153c30888d7120a) (w 0x106c83c85270a52 0xfec00284230c6a 0x374401f83d9090e 0x14645a78507033a))))) (q (q (q (q (w 0x1a0c01480e31632 0x17d436b85650d66 0x339c0bf80bb057a 0x240238233160e) (w 0x11cc49345198d76 0x6360c6840708e7 0x131c031806710e1 0x18443f68a791102)) (q (w 0x4c01f83d9094a 0x6340ce8f23012a 0x153c60286ab1206 0x2a94659842308fa) (w 0x1a640a982eb0a52 0x3b141ad802d20c6 0x1b5c35986830a32 0x5fc05d82bd0bea))) (q (q (w 0x11c1198b0719ce 0x18ca031c6bb0012 0x30040d785270836 0x242b280bb00c6) (w 0x1acc0238b070d76 0x2904293406399ce 0x25605d86b30c9a 0xeec3f68a7910f1)) (q (w 0x240c3088a7b094a 0xfc2118de50a52 0x40c6478dcf16c2 0x8cc0718b1906be) (w 0x2542a780bb0d66 0x240c2f9847282ff 0x14a465982290d56 0x418c0f282eb08b2)))) (q (q (q (w 0x153c05d835b005a 0x1a0c0bf8ec5012a 0x8cc6738063188e 0x2c1c35d8009008e) (w 0x2467380951802 0x2c1c71180470d76 0xbba031c6bb0012 0x18c7a0417f849a)) (q (w 0x8cc5d182f0831b 0x67635d8009069e 0x395c0ce90410365 0x1aec0048233069e) (w 0xd941c9868a833b 0x81c10687bd108e 0xa0c089874f0722 0x14cc47288bd10fe))) (q (q (w 0x23cc5158503123e 0x24cc49786431cce 0x2142ce4393924e 0xe44103820d1026) (w 0x21fc14181130e9e 0x24ba042c8e5117a 0x28ac28180850c86 0xe4c499892713ee)) (q (w 0x11c0318f6305e6 0xc471f4085923e 0x2147a38251028e 0x240c68233033a) (w 0x11c15e80630d76 0x41a449740859206 0x24cc49384c70ffe 0x5bc0fe8d650a9e))))))))) (q (q (q (q (q (q (q (q (w 0x38b40a7808500c6 0xd3c3c4805f054e 0x11c35d8009031a 0x23944138890808f) (w 0x3d8c45e892f0c86 0x18c02389271266 0x1c1c5c64047810a 0x24711818c80c7)) (q (w 0x11e48880470d76 0x1d4c09e820b0e8d 0x21ac64b8da90c9e 0xf044f688170f16) (w 0x20a441788311332 0x2d04416806500ce 0x9ec0ac8bfd0ba2 0x4f61568e2c810b))) (q (q (w 0x63620e849d0a49 0x17c0a78b911c69 0xce41568a2304da 0x1da413e419d926e) (w 0x2bd43fd8803147a 0x2145e28890840f 0x22f4103887f058a 0x39c465188f3033a)) (q (w 0x22a449b8f451266 0x1aec00482d3124e 0x216481891f008e 0x67635d80091d5a) (w 0xe2c1848b23024d 0x1c2c19f8b69070a 0x22f4103887e824f 0x49c1628e59040f)))) (q (q (q (w 0xcfc37e864105a6 0x1bfc2a789270e16 0x240c48f870b067e 0x38f433e813d03e6) (w 0x1bfc34f86fd0b02 0x674042870b067e 0x21602386bb0012 0x94419c802f0f11)) (q (w 0x49e15c8233060a 0x2bd418e87fd0fa9 0x4f6018887f129e 0xba40ac831d1625) (w 0x4f45e28cad1122 0x3d1445e8e710fb2 0xc141288bf9126e 0xae435d80090466))) (q (q (w 0x49c02380851206 0x11c35d8009124e 0x63c77b4127810a 0xcfc6018e37070a) (w 0xc1415c81270e16 0x1aec004808517f2 0x1b42834085808e 0x1c544eb89d10be6)) (q (w 0x8dc19c82ad04de 0x49e35d8009008e 0x17d43208ea70b89 0x6f45a08a39044e) (w 0x23cc23483a10ff6 0x22a47a28207163e 0x17d450a413d8e2a 0xb4c09e418f8e2a))))) (q (q (q (q (w 0x49c02386bb0012 0x249c481891f010a 0x21435d80091c46 0x63c6698148824f) (w 0x32b209ec30517f2 0xc4177419d97ea 0x2fe409e819d040f 0x94404287151c6e)) (q (w 0x1aec0048233060a 0x11e09380470572 0x2442042ccad05d1 0x1d0c1f14047808e) (w 0x18c41b087f10fba 0xe8423b8de10c5e 0x2ed473888f3123e 0x239449389371266))) (q (q (w 0x5cc04082c70e42 0x4f65258270824f 0x2ec03d834d1436 0x67611b82b10a8e) (w 0xd843f887991601 0x11dc6f0862f0c62 0x23cc2758e688417 0x39c4022828f0416)) (q (w 0x22a449b893310fe 0x247c39088e5124e 0x374a093c047024e 0x9b611b80750566) (w 0x2d6c576834b0481 0x82c47980470932 0xa34136887f008a 0x24cc53b88911ce2)))) (q (q (q (w 0x239449388a9126e 0x49e0238127123e 0x67a105c1d90635 0x38e428f427d83e6) (w 0x240a156c49909a2 0x26bc3104127824e 0x41746e7830b0836 0x3ef40168d43035e)) (q (w 0x2ec04a8a1b0afe 0x49c11986b90482 0x1e9a093c0470932 0x36c02e43099092) (w 0x1ec1a5803d05d6 0xd8605d849904da 0x22421c8c27904bd 0x22a447289331e2a))) (q (q (w 0x49c7a04393925e 0x149c7328520824f 0x11a61588bae8847 0x2462093c1271ea9) (w 0x11ce48d88e91572 0x123a23ec2c71501 0x141e20584090872 0x134426a83c91335)) (q (w 0x6747a045198932 0x20ec2e24565808e 0x11c417e82ff1316 0x12ac5248c690fe6) (w 0x1141d081130656 0x22a447288bd11e6 0x20ec393447190fe 0x14c42998c6905fa)))))) (q (q (q (q (q (w 0x11c4022832b0742 0x22a447288bd11e6 0x247c302868310fe 0x240c02385f508fa) (w 0x11c62b281271e82 0x292c016821d033d 0x2ec04a8a1b0afe 0x25435c44ab8482)) (q (w 0x184611984990acb 0x126411984ab0d71 0xaf423e8f410026 0x49c2fa804708e2) (w 0x7dc82e4471926e 0x90411d864d18e6 0x12ae24c84d500f2 0xcb437886550211))) (q (q (w 0xbf417f84ab0a9e 0x31a4409886905e6 0x239445e832b025e 0x240c493887f1152) (w 0x11f40ce891f0d06 0x13ac4f583d902e6 0x11c09385f508e2 0x6f2084c9371e82)) (q (w 0x4be48188f30742 0x11c08482d304da 0x5fa0cec1090b26 0x37d47998cad0062) (w 0x18820bfc233054e 0x41746e786350836 0x33440168641035e 0xcb6520862084db)))) (q (q (q (w 0x18442bd857f04d9 0x4240ce817f024e 0x2bb20bfcf41008e 0x11c24c8b5b06c2) (w 0x1b5c08482a7046e 0x5fc27581270be6 0x1d7c41d419d808e 0x28e451e8b2118c6)) (q (w 0x5641d18d170f46 0x239444888bd037a 0x9b648189271152 0x9b21b0c06f09a9) (w 0x22fa136c60505a6 0x24a444988ab1382 0xf41d8803f04da 0x8ec05d806f09ae))) (q (q (w 0xb2413b86830932 0x17cc36b819d0212 0x11c0bf84eb024e 0x224471788bc8213) (w 0x9b649388a911ca 0x3d02238ccaf05dd 0x92c23841098212 0x15fc755802d007a)) (q (w 0x8cc35c80bb012a 0xf247a0847d8932 0x4246e582bf176e 0x11c27586d7033a) (w 0x3d54093817f0be6 0xacc09e8c408213 0xfd4084407580ea 0x13ac5d74109808e))))) (q (q (q (q (w 0x4f60b8819e824f 0x5fe4998de111e5 0xbc120833b0dd5 0x134426a83c90932) (w 0x3d020cec4eb0932 0x7431f41098212 0x4247aa43f5803e 0x12ae1a781528213)) (q (w 0x190448f817f1205 0xd447478bad1ec6 0x15f40648e8d005a 0x21920bfc0470212) (w 0x3240bf84991b12 0x5fe02381090afa 0x1b422c9c33f0dfd 0x5fc38384b7141a))) (q (q (w 0x5fe02381090afa 0xb4308c35102a5 0x13ac7df83c91d1a 0x4242be80c902fe) (w 0xd340a94047808e 0x22440bd88bc8213 0x244449388f310fe 0x5fe743892682f7)) (q (w 0x54c293841d1f79 0x5fc48146338176 0x5fe023850f0b1e 0x140468785ff0da1) (w 0x148406b8bce8c9b 0x193e2dc907f024a 0x240c454897b10fd 0xbcc45e86559222)))) (q (q (q (w 0x1ac42d48ba08caf 0x2e8233ec0470e26 0x1b4433e82231f62 0x11c0bf87130bea) (w 0x195c35b467d82a6 0x19f431b8fb10caf 0x1c4c2fa87f51bae 0x5fc0a9831d0172)) (q (w 0x82c177467d808e 0x1c4c3684699839a 0x16a45bd469f8bea 0x74c7d847278912) (w 0x1c9c2dc86a70d5e 0x3d433e86810d3e 0x1c4c01480b902a6 0x74e0bf85f5008e))) (q (q (w 0x88c5f281d71bc5 0xb4241864f1f62 0x4c6eb81d306b6 0x5fc38985f50fea) (w 0x5fc3898b8d008e 0x2cc82141d3808e 0x38f417882e90336 0x193e013802b03f2)) (q (w 0x193c2d482df05d9 0x1c4c6ea86b103f2 0x269a16fc21d0bea 0xb7c3ae8fb11966) (w 0x16a63318f4085bf 0x193e02387131baa 0x2cc3278bd71e81 0x1fd400986d105be))))))) (q (q (q (q (q (q (w 0x74c02387130bea 0x2cc32b42df82fe 0x75c7d880230c7a 0x3cdc6ea8bcd0336) (w 0x375c16f831d1a86 0x1c4c2fa87f50026 0x74c10e8027008e 0x3cdc0a942df82fe)) (q (w 0x87416f82bd033e 0x4c6eb81d3004e 0x5fc38985f50fea 0x75c0a641d3808e) (w 0x1abc3588e3d0336 0x17d438986d10b42 0x4c10e856f0ad6 0x74c2b5856f005a))) (q (q (w 0x11c38985f50fea 0x7f435742df82fe 0xaf436c819f0b42 0x15bc016821d05be) (w 0x1fd400981d30ad6 0x5fc02387130bea 0x71c0e882e883a7 0x140436841fd8452)) (q (w 0xb7e0bf80470e26 0x22a444889f510fd 0xb7c2d0c90311e6 0x1adc31e42df83a6) (w 0xbbc73781cd1f62 0x8cc78084891b9e 0x2e842cc8dc88c9f 0x2e43278681075a)))) (q (q (q (w 0x2b740a9835b0052 0x5fc023871305be 0x15bc01642df83a6 0x1edc5eb43ad8ad6) (w 0x193e1ea90348b33 0x195e02383ad02a5 0xbbc685851b0c9d 0x2f54105864f824a)) (q (w 0x313c11b859915a2 0x198e24181090e26 0x74400e81c70c9d 0x120c33186ad0452) (w 0x8dc6278109005a 0xb4c09780470e26 0x5fc0e983ad05be 0x313c2d0464f808e))) (q (q (w 0x11c0bf81d30e26 0x17413586ea8b43 0x16ec29e8fb10a02 0xa407a86811a16) (w 0x1a5c34985a106b6 0xb7c38986570c9e 0x176023817f075a 0x373c3568cd30451)) (q (w 0x3cba135c29f0b32 0x1ab41868fb11362 0x7f459981e505e2 0x2cf20fec0b90466) (w 0x7f407a8d0b0a76 0x54a0fec7130052 0x9ac0fe830d86b6 0x6b459e41fd8e26))))) (q (q (q (q (w 0x2e43ae82ef1f62 0x120c0168dcf0466 0xeb416f81fd0912 0x5fc0e9805d188e) (w 0x372468541fd808e 0x54c34080f5053e 0x7f418686970052 0xeb416f805d188e)) (q (w 0x1760e9817f008e 0x25d2097c34b025d 0x6bc7258bd70166 0x1740bf80b39e82) (w 0x1740e982d3025e 0x4be02e817f0b52 0x2f340e9cdcf20b9 0x3d0414f81d283fb))) (q (q (w 0x2cc0f881f703fa 0x5fc389812f00ba 0x5fc02e85a9008e 0x4845ae802280bb) (w 0x4147d885b907aa 0x48624187131f3e 0x16a40bf80b30cad 0x16e2059c17f0cae)) (q (w 0x1abc11283751f62 0x166409084830ad6 0xeb42418f410cc2 0x2cc19e833b005a) (w 0x1740bf80470e26 0x298202ec0470342 0x15bc0a940b38476 0x4262b781088243)))) (q (q (q (w 0x424016856b02a5 0x8dc0d78a608213 0x42602381091e82 0x29dc02384fd0f5d) (w 0x1952097c10900ba 0x377a0bfc8e50656 0x1fd41638b510b62 0x74e27e85f9001e)) (q (w 0x21a43fe8af510fd 0x24440a9854f20d6 0x42409788bd126e 0x22a422788908213) (w 0x18ca097c93311ca 0xb42b58f41093a 0x11c084834b069a 0xd6c01581d283fb))) (q (q (w 0x13f400782c7014a 0xff429a8ac283a7 0xbfc17e87a313da 0x22a443f817f17b6) (w 0x244449b88e5117a 0x39c450e87a682ff 0x24dc45e826d1122 0x143c0bf426b924e)) (q (w 0x42418e80470b1e 0x74c53b417f83fa 0x17408481fd02fe 0x15bc543417f808e) (w 0x3d6c33f835b1f62 0xa7e29d8a9683a7 0x11c20e9c49d03a5 0xb46a181f7065a)))))) (q (q (q (q (q (w 0x2ec04a856b0ade 0x18fa04ac23303a6 0x25414f8dcf19a6 0x73482e4095808e) (w 0x42404a8f40839b 0x28d204ac17f03fa 0x17427e80950e26 0xe542c84095808e)) (q (w 0x444938933037a 0x331c16986d5058a 0xb40d780b28213 0x11c09081530ad6) (w 0x4847b181088243 0x17427e87171752 0x1b52084c095008e 0xb42b5847f06e2))) (q (q (w 0x13f4084833d0676 0x11c04a871700ba 0x94465682068213 0x2fe418282b90243) (w 0x2ea4084817f8466 0x25438b805d09fa 0x15ac6794109808e 0x42458f85f316a6)) (q (w 0x684023805d012a 0x38e4534405d808e 0x15a406484991cda 0x21fa04ac04700ba) (w 0xbcc3d18a3d1c56 0x1f8418e847104be 0x8ec05d806f0dd6 0x18cc01788bd0482)))) (q (q (q (w 0xf24432805f0932 0x39b448188a9012a 0x32424c84e709aa 0x256023805d0ad2) (w 0x2547a082330ac9 0x1742b480c90932 0x67428c4095808e 0x139c06480951852)) (q (w 0x176023805d0ad2 0xb6204ac45d0805 0x118422d8aab0a76 0x340432689a50cea) (w 0x1c2437d8d1b06a6 0x11c02e856d0192 0x1742b680c91c46 0x26c2024109808e))) (q (q (w 0x18e429e8105024a 0x11fc33a85b30b76 0x1b4436a85f3134a 0x26dc680810909fa) (w 0x346c1a987090df6 0x174023856d0192 0x178471e85dc808f 0x1b5c1f7819e80bb)) (q (w 0x3263388f408137 0x17452589b70bbd 0x2ec3038b3c8213 0x37c82e419d8eba) (w 0x68672f854d0366 0x1c920e9c01f17dd 0x3a7c59d41fd877a 0x6b431b861e840f))))) (q (q (q (q (w 0x11c7e38206853f 0xb6640e82f0840f 0x177216fc4c51219 0x239217ec46308ce) (w 0x22f2186c8a91c4e 0xb62196c8e50656 0x421b8c0270476 0x2edc26b86d70126)) (q (w 0x24e35983cd09d6 0xeb60e98bf120c9 0x275a1deccb30d55 0x293c4d143fd8e2a) (w 0x346c023856d0e12 0x644479444f840e 0x23ca0c8c8e51122 0xd44742445b9572))) (q (q (w 0x107420b81a08907 0x2ec3ae802d0a4e 0x11c1038483093a 0x122674181288343) (w 0x26a280c44f0341 0x1fe460a409b857a 0x22f443f820f0f96 0x23944888891123e)) (q (w 0xafc40245359266 0xec41e8809b0a6a 0x7b40fa83ad0bc6 0xd4474782f30166) (w 0x2ec01684710cf6 0x153c22780470476 0x81c28085810afa 0x247c703887e8a6b)))) (q (q (q (w 0x1596472889111e6 0x94c02585919266 0x3a3c76786cb075a 0xb40ea847106a2) (w 0x17bc2f6823b0176 0x14042a785810a6a 0x14061038047089e 0xcfc6808ecf12f9)) (q (w 0x14d610380470e16 0x3bd474782a70759 0x6841758581005a 0x140411b834f0176) (w 0x81c0238535089e 0x1c1c7f68c848343 0x81c74682070342 0x81e1e8805c8343))) (q (q (w 0x36f2227c6710bf5 0x160c6dc45018ce6 0x34bc56c45358e16 0xeec0ac828700ca) (w 0x41843ed802c8b33 0x28622d0c5350e16 0x34e401685a98b02 0x12ec6c78b428b63)) (q (w 0x18e408245b9897a 0x16e624a85b90b77 0x16e436884f70995 0x15f42b686fd03e6) (w 0xb421183470a9e 0xcc64985a11c4a 0x14d435c80390b62 0x98a0f9c4950e16)))))))) (q (q (q (q (q (q (w 0x160467e86fb0a7e 0x1c2c01c85b103e6 0x7ce24a86b90a6a 0x1c2c0168d390b81) (w 0x1bea0f9c1f30a6a 0x7cc2c08d010396 0x160452741cb8e16 0x72c6db802d03e7)) (q (w 0x34ca0e5c70b0a6a 0x39a2265c4952016 0x2cc7ac453589ee 0x16c60ff81f90b43) (w 0x16c437e83511eb1 0x16e66cc81048b63 0x3d622f0c651124d 0x31322d8c5b10abe))) (q (q (w 0x13ec68744b7896e 0x3d6417287c28c0f 0x1bfc37d84610a4e 0xb9624a85b10b02) (w 0x3b5c25b81cb0bc1 0x388c1728a7f062e 0x17d42828b92862f 0x29fc2c1856d062e)) (q (w 0xb948308ed70cbe 0x1ad40eb8a00862f 0x145442684af0c42 0x366431044b79d6e) (w 0x7dc25b8de91956 0x72c2c186f906b2 0x3ec2578dfa896f 0xd6473086011696)))) (q (q (q (w 0x12dc37d86771f9e 0x72c24a85ff0da2 0x29c2282c31705ca 0xf5c2028cb303ae) (w 0x213424786210d6a 0x3fa475b853f0a2a 0x160c37c835903ee 0x141427b86d10002)) (q (w 0xb9418b81cb15c6 0x19dc01641f7892a 0x1bf46b485830b63 0x65c37d45e18dfe) (w 0x420cbcc4d0afa 0x7dc2828dcb185e 0x7de0cb82e50bc2 0x72c0fb83171f69))) (q (q (w 0x15b400086d083ef 0x26920fbc1f709e6 0x19d44d243178b02 0x141418b86fa8a0b) (w 0xb940fb8835062f 0x14161ab897c83ef 0xd5c282896f0df5 0x376437f45059ca2)) (q (w 0xb940fb8e510a0a 0x14162d886fc83ef 0x42c08583096e 0x2ce415e8ae70daa) (w 0x3f5225bc1f705ca 0x125428b884d095e 0x22a451889108b63 0x239448f88bd10fe))))) (q (q (q (q (w 0x12dc0cb85e191a6 0x181c18e81cb0ada 0x16042c1850503ee 0x13cc2f0450585ca) (w 0x1bfc000831d0da2 0x72c0cb84b70a0a 0x166a0cbc1f70c0e 0xc5c17244b7901e)) (q (w 0x218bc2e5106a 0x394415886d312fe 0xb940fb8317032e 0x7de27b8a2a832f) (w 0x234c45e831f0bc1 0x21fc3f4891085cb 0x72c47288d3117a 0x1b5a18bc57d0a9e))) (q (q (w 0x13ec15f8941020a 0x376c02c82bf0032 0x12ea00cc4fb092a 0x8541004505809a) (w 0x62c6ef46078356 0x150475b8cf90c0e 0x254c4978819147e 0x1b5c47984770776)) (q (w 0xb457582c70f5e 0x249c499891f1222 0xc5c00c84fb1152 0x16042c186f70de6) (w 0x1c1c38481cb0afa 0x292c7214317832e 0x8b2319cae306b2 0x18cc31fc02702e2)))) (q (q (q (w 0x9f2319c001057a 0x149a13ec02d1c7a 0x9f46b484611746 0x18fc13ec7050002) (w 0x35a231fc001057a 0x18cc31f464d95c6 0x22406180051122 0x1ea43d287670f7a)) (q (w 0xa0c4de80650bc2 0x21fc488831f0226 0x24cc472891f117a 0x72c24a88d3124e) (w 0xc5c0cb87070e12 0x22a4101809a8c67 0x2afc1b3814f1122 0x26643de85d51962))) (q (q (w 0x44c12f87a70f4a 0x247c45e887f063e 0x234c493893311ca 0x1b5c02f83b104ee) (w 0x13844dc8edd18ee 0x1c1c38481cb0c66 0x26e18b8001032e 0x72c38380191f69)) (q (w 0x13ec36b82c7032e 0x26e04d83170002 0x12e218bc0bb0b51 0x35609480d501b2) (w 0xc5a06cc49510c9 0x3a340168317892a 0x364319ce8f0b53 0x15f463b409b8136)))))) (q (q (w 0x24447b189f68c7f 0x193e48f8707124e 0x18ee2c085830c75 0x21b2328c4951951) (w 0xd3c41a4655851a 0x5943038eb68caf 0x1bcc40c802d147e 0x42c085830dee)) (w 0x13ec15986d70bfe 0x65c04d86570e0e 0xcc7 0x0)))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,1049465171914481850),(1,27448066082),(4,69521499755592179791642744),(11,1144050660432199899),(12,1121516718034165913),(13,573056609681460785169772687012326843686948),(18,222656339492894),(32,10330469444392132485142),(35,136904634491092),(39,1117025214377279707),(46,8560329705973794521246),(49,1148554810351853737),(52,2877935295169348960279),(58,75263565298804501731590297),(66,7010609527555859218597),(73,616564265785075222772851482792),(74,70125667467950870230540484),(77,9408961000357622358198),(82,7969853728537095381128),(86,986400480124199067),(89,120409275457706),(97,53174170599556394358265782150764093481),(98,102770500966292360578662429),(99,589330491430671611160809824443),(100,139654017638607),(101,3925083617560566476540705699522339165423632412),(103,479136183784248833237107495046275626401817),(104,11843201544227201146905),(106,67707815851241258546897054),(108,1053968771340476603),(116,7951576108575361786147479936008270),(117,1270064574820999191),(120,113261375922331),(121,554662426678488025538321612936),(130,129758010237125),(132,8560329705973794463902),(135,12986944728738600034329),(139,29017097570010325697396760),(141,77379554490089513524912281),(142,633902376736029478472394195094),(144,56826413432932987768733861),(147,1121514518205628585),(151,8855301945476361601132),(152,1860009738398629923),(154,15237474504785585840163),(158,574473698252265859756737241224),(168,11437553318590417281059),(169,122060489081019),(171,9445881514499979567262),(189,69521130735124717541457985),(191,1121502422638174376),(193,46527523642119645642301005270222307348),(198,1058466873409659034),(199,136905372475561),(200,594278926082443364166816809020),(201,117660227297366),(203,9445881520548904394965),(206,8634076146023964197051),(208,136903896236219),(211,4464621033075992297528),(216,131957099798564),(222,8486322028005896519738),(223,1657386792661942317),(229,1148554808875720897),(230,1067473520828047533),(233,112712828297396),(234,120409073975461),(240,1396146674501820463),(242,855786745484386458),(243,886461786363329514319882158127),(247,9445602263833815408800),(249,1153061707843330255),(251,1121513418693976233),(254,1751948089105113122),(258,7464206541842138184950295105355804),(259,70126220951341723301773470),(260,10920765256401179451430),(261,1067458677488124060),(265,933443363427573647200905257001),(278,594281343638898662748470952072),(288,1058466323385270459),(291,128658297282743),(292,9445881516147971907742),(305,8818597631606459564186),(309,76775645018617812805386408),(310,93700237387198863527706751),(318,347126234067473262287482044996820642545800),(335,8892402629447102455981),(337,31133049939865333999656983),(341,869295345343127705),(342,69521425973122233628549320),(346,7527140876319328641172),(349,67405768890801585246396594),(359,8892389113699948421276),(360,5030513008111428601936143814164630),(364,8633932013241554550938),(367,12618653927983163359302),(370,554661822215587239718452133953),(380,6247170344760175767050932489363484),(381,11363460092572981239833),(382,1044962122311393487),(384,67103463621887390765170847),(387,1540357522706849865),(388,3023159),(390,11437846115792946913318),(392,112163139592373),(393,105565801365684),(394,14228742341),(395,9408897943915122516155),(400,1148554810351927471),(402,1612420065150820393),(406,105565331120191),(407,15386354534256239878197),(408,11437553315291949621286),(411,122106156644342787438133278),(416,869295345141883030),(431,1004406083547447455),(432,999917878962176153),(438,1531340433618862105),(440,1053946778959995034),(447,591806371546135859857825841326),(452,113262651236539),(456,11437274093764252966934),(457,8855491103258586710126),(459,1053941276435390516),(460,118211325837463),(468,1067475172176011466),(470,4746638510588601700802100813324468),(473,1477228511432826888),(475,12101501009351378804744),(478,72846562326917117067632816),(483,6653437517734143567478510691098649),(495,8892389109851255054537),(499,1053962723623739541),(502,77077691956553783096885399),(504,1148531167630713006),(506,16108069021),(508,8523251547150365376687),(510,1121528813937238199),(511,122060489179290),(512,140201558548671),(520,77077913389546309835964623),(521,34156139382774986936344649),(522,71286544731607926836138617457999380547),(529,8634076146023964197018),(530,810731500172943415),(537,9187347842953188278420),(550,973127259929517708889022799916),(551,72544220187048167406690508),(553,71939794188723605390835866),(557,1603391426090852437),(564,1121515067961434281),(566,1008921229322182856),(568,846779546229661850),(569,107603253436822848663191637),(574,39050514756261587397442264636648235160),(577,1148544913472184495),(580,67706930276905387436548254),(596,1531305793096949828),(597,1148539965468532919),(603,1544788004810915872),(612,71032472495102539003814066),(613,77077655067571434797875348),(614,122610110759111),(617,8302021239698682855574),(628,1013430327111508121),(634,1013430326977274009),(640,8671014676765800259753),(642,972894631594852505),(643,594281344819634416248291901576),(652,8634076146024366923977),(666,1153058408100339881),(674,123160135155924),(675,118210252177591),(684,693314129741782627919195471892),(687,9445881504054619103406),(688,1540281106178498585),(689,9408897946114548474043),(690,67707225460832215237533790),(691,38084705520614419095470110),(712,72543814219048262227394654),(713,1153061707239137467),(716,3800421132487614603289),(720,128657558847658),(723,1612349146651041871),(724,9408897943915122352302),(728,589330491319986643119193628822),(732,128107803115717),(733,1080992569067528389),(752,554661822215587239718452133950),(765,72544330885527008173482188),(768,999920078253891780),(769,5172628539734807906794770336891055),(771,71939757092565227463319718),(776,1148539965468532911),(777,38084705520614419095470103),(789,1148539965468532895),(793,1148547112294326459),(796,16108069098),(797,77682892754140642122588329),(799,77078208514929642492829896),(806,77077691956549384110817462),(807,636378258401218411387070103752),(808,999919528095285420),(809,1612347497383387183),(810,6198790591647723200536),(811,1148547112294113463),(813,38085258972482823352860702),(817,631424684338820613833282355353),(820,1085494518957334697),(842,9445881515050809278647),(844,586841613960504781871015755930),(849,9445881516150119424174),(850,990912328840544413),(866,206716306726967),(880,1785963),(883,38085074432970197226061852),(885,67103463608385387976048788),(886,986405429872664729),(887,29017724957491956652818462),(897,1148550411030372527),(910,8117540287063797563547),(914,26105888802),(916,26374324258),(917,22971951976621062603735068),(918,1013431976647631035),(919,26911195170),(920,220457182003228),(921,224855362748446),(922,8670965130571285889173),(923,4464621025928227291209),(924,3481897),(925,544987237797265430),(926,3547457),(927,1544788004811014176),(930,145690391314460),(931,213310356422684),(932,216059135492124),(933,179775251775516),(934,220457316237342),(936,14462756321575989264414),(937,213860246470686),(938,2878034374362090684444),(939,7933059328929609195673),(940,1878041731241902147),(941,3514711),(942,122060556427451),(943,1387144422915153961),(946,1153061707037761695),(947,3514649),(948,3547417),(949,999919527894007967),(950,3219739),(953,990910129817329860),(954,3088731),(956,3219749),(957,77078171666487937311948983),(958,15089670863666976956450),(959,2256101351876558969816100130252056310843849409019896987682),(963,3449129),(965,3547433),(966,1612349146651091011),(968,136355146842232),(970,968391030222356633),(971,2531625),(972,3449141),(975,122060287959190),(976,2547993),(978,3449143),(981,3547447),(982,3416379),(983,1121515067961319577),(986,29319255323512129057988617),(994,96718234826095758131191840),(995,56830501066711308511998836824147886121),(996,4169446102449846394953),(997,96717644530287597978984473),(1000,3187015),(1001,8117553797862075695257),(1003,1080994217731006676),(1004,72544035688075634573893717),(1006,3449161),(1007,3481929),(1008,864774695164502069),(1009,1071985919098699949),(1013,544758000333977082968960106549),(1015,4169401061505434820681),(1016,3449173),(1022,3449175),(1024,1387144423317872681),(1026,1121523314298650777),(1027,191869879681052),(1028,17784389666),(1029,1121523315104096440),(1030,34155032438498081972142108),(1035,3514721),(1039,66527701696548),(1040,3449189),(1041,59379802611785),(1042,2924865),(1043,34156213174254879254175785),(1045,3449191),(1046,495452590168531014),(1049,3416427),(1051,1148538865956937887),(1052,2292152470063406320353910269919260),(1053,4132561623149539852316),(1054,828761849185239188),(1056,38085295888491167932071966),(1057,8634062626977201168556),(1060,3481969),(1061,117110337872040),(1062,71939757254721205549359317),(1065,36573585135081779057991705),(1066,65289410679062857581273236),(1070,8781708649257691111597),(1071,195720250826797),(1072,15168348341),(1073,972894631594852509),(1074,128658297209019),(1075,869295344739205279),(1081,8855473100950074122326),(1090,1693453527530406009),(1094,1148548761762652315),(1099,71032472495104188405473458),(1114,8560194581487600410695),(1123,8855274891438910292004),(1130,886437612311621326649788203072),(1134,99140772654471251879985222),(1142,8781708649257825427661),(1143,8855473093253559672903),(1180,9408825884671951364297),(1181,864791196093849657),(1182,6715371514092491055158),(1183,614090803668666511792611557433),(1185,7969961829224420925593),(1186,196825936879654),(1187,215509513912350),(1188,351317057905901598),(1189,3800380596242677555230),(1190,8523409194030192017609),(1191,869299194237984922),(1192,9408897944465281007823),(1194,8670956115125022974135),(1195,8855491124151589601401),(1196,2809977),(1197,66526762426438),(1198,23892697253),(1199,3383607),(1200,680110068347633719),(1201,1697891148137685030),(1202,7121258459103539544200),(1203,188183208167241234436258545692),(1204,382843905034723356),(1205,342309858516942876),(1206,1612350796187099174),(1207,1148549312391004318),(1208,140203773485214),(1209,8781708649255677542556),(1211,3468402264857574424644),(1212,129208120131762),(1215,140202699612334),(1216,140200014823583),(1217,28413151353713248679927833),(1218,11437445230550160171049),(1219,186923151433801),(1220,11437373172956122243097),(1221,3481957),(1222,9150620994039832821928),(1223,7121289991998116454554),(1224,188023938146383),(1225,544759813722670512407171031194),(1226,6936804533563573993620),(1227,1148548761293119647),(1228,3481959),(1229,8634076146023964197015),(1230,31133049939862585220587543),(1231,544982288182976537),(1232,1085496716369977517),(1233,1148531167496462494),(1234,140201558532283),(1236,2941225),(1237,13245014472893621649444),(1238,34156213151715989725290537),(1241,1148554810352320734),(1242,77077802650524625250238646),(1244,1121518367436087446),(1245,9408915959963302158543),(1246,11437373174605591011353),(1247,3383655),(1250,544968544019193876),(1251,968391031363518614),(1252,933437922117682742450549350441),(1253,1612476689999913039),(1254,77682044212921552598540424),(1255,1040449725718405270),(1257,27649843256),(1258,188574364868663),(1259,1153058409375342775),(1260,8120729636),(1261,66525017341988),(1262,1148538315932745878),(1263,4464621033075992174633),(1264,3088743),(1265,66527836299334),(1266,3383679),(1267,486424497843773481),(1268,8855473088860211445887),(1269,1121523865061073065),(1270,3416405),(1271,4058747602715808292905),(1272,999917878962200774),(1273,1535758262815981588),(1276,544966344794513428),(1277,544986138151518264),(1278,1013431976647631002),(1279,544968544019193892),(1281,20871847992),(1282,986406529182982294),(1283,1148541614467752086),(1284,869299193969549462),(1285,1148524020402397338),(1287,986405429537317021),(1288,1121523865665339585),(1289,1153061708514517182),(1291,1148554809680863401),(1293,1058466323385409690),(1295,544996034964029478),(1296,1080995317913796767),(1297,869297544769233046),(1298,77682892619015061048082582),(1299,140202699579566),(1300,9371950397727291392174),(1301,1121515067961417897),(1302,4464404833902378024992),(1303,1121514519010992287),(1305,8523395679932774949014),(1306,1153058409979510985),(1307,819738703185780789),(1308,3416421),(1309,1013430327178879126),(1310,3416373),(1311,990912329042010314),(1313,815249400968618132),(1314,196825936937063),(1315,1153058409979633880),(1317,113262516822174),(1318,8781695141208057897161),(1319,1153061707843354831),(1320,1153061708111864023),(1321,1148521271623344282),(1322,8781695141208057634985),(1323,1612358493171146790),(1324,1612358493171146822),(1325,1148524020133961878),(1326,96717644530287048760139807),(1327,544992184458739750),(1329,1121523865061089461),(1330,3579091735398232530973),(1331,140754200231993),(1332,999919527894007995),(1333,23891517517),(1334,188573156950054),(1335,4464598501330470215708),(1337,1612349146651091017),(1338,34156250045203587925491742),(1340,3383639),(1342,71939646596776409353797790),(1343,1148554810352296158),(1345,544987237797380152),(1346,77380440014875341092094105),(1348,1071984270166999079),(1349,66526628192324),(1350,12986944727639021772832),(1351,8302007728900203421846),(1352,8707921672961711882405),(1353,66526628192276),(1354,66526158290964),(1356,911196413097328913449830744112),(1357,9408924972110828871846),(1358,1153061707239137463),(1359,77380661380308926490812592),(1360,2080827),(1361,77380144830941916288123055),(1362,14832795845),(1363,9408708772937214533798),(1364,999920078253891738),(1366,1540287703718486089),(1367,8121057348),(1368,195720318197833),(1369,1531274456545533977),(1370,7261382443688894397177301618114588),(1371,8892402627248079167657),(1372,1603343596932210761),(1373,1148548761762848943),(1374,11363739320698083385380),(1376,91817341993063),(1378,855785096552554671),(1379,96717644530285399425548319),(1380,1612420065150943270),(1381,11437373174605322559519),(1382,11437373169657520111641),(1383,11806208971939237896224),(1385,195720653922372),(1386,103366442524836),(1387,195720251088973),(1388,1612345296145539113),(1389,11437274092115052650518),(1390,1153058409375260853),(1391,13577312604388260913200),(1392,206716306726937),(1393,932350688801276086),(1394,8121057316),(1396,7010609527555859275949),(1397,72544035543945052127821877),(1398,122610245099694),(1399,106389641527147773230243913),(1400,13577312605488510672937),(1401,207264250781718),(1402,1540282755446136857),(1403,544986138151419924),(1404,544988887333396502),(1405,12986944728738600329241),(1406,1387139475112796180),(1407,29319919527919613718749209),(1409,89464679908407982143356936),(1410,4464548966684787482649),(1412,7261382444898742603541810717843479),(1413,1612349146650828835),(1414,12986944728738600034325),(1415,1071986469458731210),(1416,21545207955883678162951812450703038749917959345190395980324892),(1418,12987016787982039982109),(1419,1612349146650828841),(1420,7748447760357772181657),(1421,1121523864994128056),(1422,9187518998432739565704),(1424,195720317935657),(1426,5030565002197725974164590453653668),(1427,117110606307492),(1428,140754602672239),(1429,140754603065407),(1430,1612350796187099206),(1431,74962256302719313584382120),(1432,1544765462204956694),(1433,855787295844245658),(1434,1153061708312830135),(1435,1603343596931948585),(1437,15168323771),(1439,1040453574143418569),(1440,495452590168531017),(1442,762641793444602143909542846500),(1443,767553957406875633023147507767),(1444,4685909891719199383577),(1445,15168323765),(1446,1148554809748234456),(1450,1396220891603853334),(1451,12101573072443377524806),(1452,58337681405927365620793497),(1453,9187478466036227449015),(1455,1153061708111864030),(1456,71032767728592055201939643),(1457,29319587364913703173922841),(1458,1121520016971964612),(1459,1121528813870317761),(1460,1148554808674230456),(1461,124258908332215),(1462,855786745819873430),(1463,13577312604387119996969),(1464,195720653414436),(1465,34155954870292205582065737),(1466,77078171666487937311948987),(1467,495455339551440964),(1468,1153061708111790263),(1470,8191322758108935610527),(1471,9445881501855595847854),(1472,1153061706769293471),(1473,1121517267924459668),(1474,1153061707239055519),(1475,1153058409979502793),(1476,1153061708514156719),(1477,128655344173108),(1479,11437274092115052650534),(1481,633898146676441619514552549552),(1482,13208377722364716834889),(1483,1148554810352271576),(1484,9482495752530923241638),(1485,1540282755446349903),(1486,12988048112296238112800),(1487,8523251547150365376681),(1488,120960977461407),(1489,15705358491),(1490,71939757254703061325463722),(1491,1540300898059345942),(1492,9445854480807251943593),(1493,960734560577736262139922186265),(1494,1148548761561784510),(1496,855787295844245674),(1497,131406606221470),(1499,8560262144282467025032),(1500,1396207697464320022),(1501,66526762426390),(1502,140202632265839),(1503,75264118629071318339141782),(1505,60755311598650549368701076),(1507,846782120179434926642609709095),(1508,29319661151889998011899924),(1509,28412966809694825110355993),(1510,9445818464106941358256),(1512,1396176911138742319),(1513,1153061707440644286),(1515,132507057873052),(1516,1148538315932778694),(1517,11437373172956055117849),(1518,1914091971288031279),(1519,9408897943914786971846),(1520,72846340934452039373889689),(1521,1062978720179642575),(1523,9445818460807802511536),(1524,8670969634721742831774),(1525,544983387828838425),(1526,65289410679062857581273238),(1528,8265136757100646998196),(1529,96717644530288698296016921),(1531,128656686538949),(1533,1013431976647581901),(1534,3468379729814993813526),(1535,103371053648289039773073463),(1537,1148554809747972280),(1538,126458804224199),(1539,1004420376862851223),(1540,8892402627248079315142),(1541,8781708636061336756398),(1542,1058470172212977850),(1543,131957301944492),(1544,1008928922883293336),(1545,1148531167496429742),(1547,547233880191141913280371900569),(1548,72846562344929316084162736),(1549,34155733437280435375947804),(1550,8560293671679284551816),(1551,8781713157803979694253),(1552,864790095776915513),(1553,186923486978125),(1554,21945139234),(1555,58488323967010291819139297937610440727),(1556,8486502193434690511048),(1557,1153058409375260825),(1558,1153058408100274329),(1560,1153058409308422345),(1561,9445881505703886545070),(1562,1153058408100192409),(1563,1153058409979633848),(1564,1022421581367271574),(1565,13577312605486631624745),(1566,96718234970215894344867865),(1567,2679109),(1569,96718530190178667869995049),(1570,12986944728738533318729),(1571,1121522763334852776),(1572,8191327264458147291289),(1573,126038486647647107098779689),(1574,1153058409375523029),(1576,1121518367436087319),(1577,3394583746320766631961),(1578,11363739317399145783337),(1579,1769967986112372780),(1580,1153058408234492057),(1581,1085496718383702214),(1582,128657827389637),(1583,1657386792662081613),(1584,12101424440460393652249),(1585,11363577191111296720925),(1586,3568251274284779609753291598113765404778528796),(1587,1080995314088116392),(1589,1153058409308299417),(1590,1153058409308414153),(1591,6896259451301740873991538916704284),(1592,31240946833245014804959474163366823034998397091868),(1594,9149967902266351853593),(1596,8892402627248079429833),(1597,1121513417351692441),(1598,1121523865061089433),(1599,1071984270166614182),(1600,1612349146650828847),(1601,8117526762517664342170),(1603,8781690634857772146863),(1604,1585320401457225760),(1605,23576414872910430543773720),(1606,990912328639266975),(1608,96717644530288698228908057),(1609,15168397495),(1610,118789506000003337109807148),(1611,1531277205324603421),(1612,9187478468785610612949),(1613,128106796474565),(1614,61151749710963539121665049607547813957),(1615,881488270226984508902454239260),(1616,855785096552530079),(1618,12986944727638753157151),(1619,70125113998057619821199513),(1621,13624737989),(1622,11476992165),(1624,96718234970215894479085593),(1625,15906611389),(1626,1121528813870317752),(1627,34154552760098472675680297),(1628,33852911673072115048087580),(1629,213310087823369),(1630,986405430141468826),(1631,1013430876867567764),(1632,1697919189308506192),(1633,1013430327178862740),(1634,5050896939377620237924734133133460),(1636,959364587500806294),(1637,69521462848593783112138902),(1638,8892389116999288766630),(1639,25234964536),(1642,1396146674501804054),(1643,1148544913002586302),(1645,1148521271623344298),(1646,1148540515224502446),(1647,4766918444614664554833730048950426),(1648,8670983144970668122312),(1649,117579473290164895983525910),(1650,3023205),(1652,15168323733),(1653,7890704117940789910293919891177497),(1654,8670956116224199057566),(1655,12544222869319833788441),(1656,3800421131387498938398),(1658,7859159753297432559769),(1659,195720653479981),(1660,1008928924963709084),(1661,7084410014100092207259),(1662,990912328840634522),(1663,382843904430719004),(1665,9187528014428490023111),(1666,1153061708111863998),(1667,1535780805556273184),(1668,29319919527918514207105049),(1670,89464679908407982143356964),(1671,1153058408301404313),(1672,999917329072120009),(1673,1067470222293115053),(1674,1148554809949536449),(1675,11437553318590484504614),(1676,1062978720179380399),(1678,911217564834510601242796285999),(1679,8191322758109136625814),(1680,186922681475101),(1681,186922681638989),(1682,7121298999197572677802),(1683,140202833617055),(1685,1540282755446136863),(1686,122060489179323),(1688,1058467972921286843),(1689,990912328840544404),(1690,66526292525078),(1691,616566079247609641456335503534),(1692,1153061708111552687),(1693,12618009845614806229017),(1694,1121523315305283753),(1695,13422469189),(1696,9408897926320587399322),(1698,8707921675162345603239),(1699,6936804533563641110676),(1700,8670825501388973662362),(1701,11363487114170745593876),(1702,9408924972110828609702),(1703,77682892866741631346016448),(1704,4464548950739855515677),(1705,8781695141206178521257),(1706,11806208975238511042597),(1707,13577312605487772540976),(1708,111225344864155832655814697),(1709,1153061708514517055),(1710,195728975241289),(1711,1153061708313092311),(1712,1148550412104114359),(1713,131407075934375),(1714,1148548761762881719),(1715,1148550411768807614),(1716,1148547112294277310),(1717,8892393622247847977167),(1718,1540284404982276118),(1719,1148554809278374072),(1720,120960574890137),(1721,9408852888124015198361),(1722,140754602934335),(1723,1540284404982276166),(1724,12618036870511374032969),(1725,59156933626832069897632843642566017079),(1726,84628017358724685541613588),(1727,186930399248469),(1728,4868367635972626542575190657327306),(1729,342309858315640860),(1730,13134568211026828140572),(1733,9187325324955051458708),(1734,1148547113099509926),(1735,1008927823371681944),(1736,102266259726501),(1737,130306423562413),(1738,119860593516741),(1739,64382716206256697879199880),(1740,15906439365),(1741,995399983804268701),(1742,11806767423241572450336),(1743,8191345281055881576644),(1744,1540282755446251587),(1745,8117526774615043907737),(1746,8855491124149307170868),(1747,12986944728738130567197),(1749,11437274093764252966950),(1750,544997684500004920),(1751,72846082657525255842046112),(1752,8744806156658789417129),(1753,11437846119095172792358),(1754,1080994216992669877),(1755,1153061707843117231),(1757,1153061706769375391),(1759,8191327264458147291295),(1761,1013430327111753926),(1762,1121517267924459716),(1763,999920078253867167),(1766,1148554808674230453),(1767,112162871140533),(1769,8486331036855090610326),(1771,1153058409979240617),(1774,9408924974858399916207),(1775,972878685320454280),(1778,120960977551547),(1779,999920078253867159),(1780,990912328840544437),(1781,130870389374329168530317337),(1782,74961665934850811890303125),(1783,986391685037965482),(1784,8597038522895112151190),(1785,195728707903685),(1787,66528037658660),(1789,124804905746580),(1790,1657386792527847503),(1792,1747458785142210588),(1793,206716306726953),(1794,66526628192333),(1796,124258908299445),(1797,999919528095318213),(1798,195720317820963),(1799,129208120156338),(1800,70125667485965818562945160),(1801,4464548965035050205204),(1802,990909030104334515),(1803,15168364722),(1804,1153061708312879291),(1805,1148550412104114363),(1806,1148550411902787771),(1807,7859218298442515480729),(1808,229254349103172),(1810,1148554808472903833),(1811,11437553318590417379366),(1812,6678523088336269287572),(1814,1148520721666203814),(1816,11363487116369903132708),(1817,2793753),(1818,1540370724899528726),(1820,126457461932231),(1821,102266125508775),(1822,131405465313438),(1824,77378373745328265700458671),(1826,1523819),(1827,4543787174429467893747834472808596),(1828,1785915),(1830,1153061708111790287),(1831,1153061708111732943),(1832,1153061708111470767),(1833,136902687924377),(1834,864795044384964757),(1835,855784546662473897),(1837,131956429430987),(1838,1148554809949610209),(1839,123160135106733),(1840,7084410014100092207255),(1841,837761893560393765),(1845,8781695141208057634991),(1846,9187491980683735875782),(1848,139654083764327),(1849,1153061708514443471),(1850,72846082666532455566549145),(1851,4103759085442152755578015949273537178761412636),(1852,88255385108873683681992741),(1853,6715425557287482589209),(1854,7969961814928219381908),(1856,8191322759759008489673),(1858,1148544913472209071),(1860,7010587002960048496790),(1861,1148554810352017561),(1862,140202430914719),(1863,1148547112294113455),(1865,6287846589754574833312759378591799),(1866,6287846589754574833312759378567223),(1867,71939794188730202729169068),(1868,1148538315328676014),(1869,1785983),(1870,2080986),(1872,14093884489946221781047),(1873,1148554810351870127),(1874,1148547112294269115),(1876,255944016036587544484001965058831065670571072084623401),(1879,8744603467186022228116),(1880,12685050021),(1881,65289853400927223747420313),(1883,121510733455532),(1884,9408884439712907468966),(1885,1085494517682479270),(1886,1603450795893104685),(1888,9150593986731289845845),(1890,132507192090782),(1892,9408902456310104449197),(1893,112163139592379),(1895,1153061707843092655),(1896,11806641322452408827960),(1898,1148544913472151727),(1899,1148554810352115913),(1901,1121513418693992617),(1902,1121518367436087494),(1903,136901614297225),(1905,1040432131384615062),(1906,7527140876319328665753),(1909,206716306645045),(1910,72846488553457668425375913),(1911,77078171666487937311948992),(1912,1148549312122831006),(1913,140203773452446),(1914,9408879910273146044591),(1915,1080961229026295973),(1916,1148547112495603902),(1917,77078171666480240596091070),(1918,1040449724778659998),(1919,1040435979809628329),(1920,633898146676441610717519790248),(1921,9445818463005819003055),(1922,9408915964910835785879),(1925,9408879922918737649830),(1927,7010591510958125162646),(1928,7010587004609718722710),(1929,4787176090580830979885349832261781),(1930,4169459615445604016169),(1931,1148548761964175519),(1932,9408879927317589729454),(1933,70125519893996081396629640),(1934,105015575642279),(1935,968391031027835033),(1936,122060220711071),(1938,1148547113099706558),(1940,671102868958674997),(1941,544758000333977082968624529461),(1942,8634067138824910708890),(1944,10920765254751643549704),(1946,9187464955237546303636),(1949,7859182273494592667801),(1950,13135162773048992120900),(1951,1917055),(1952,2081002),(1954,139653010866271),(1956,71938096854073946102120617),(1959,195729177788484),(1961,11073953860),(1962,2080954),(1964,1917114),(1965,1062978719843868847),(1966,1523839),(1967,918837140468826260),(1968,1693459025222631545),(1969,16108044397),(1970,4464621031424040296501),(1971,76775977105064730318864568),(1972,990912328840503455),(1974,972895731106496667),(1975,869295345544528020),(1977,1148538865957069002),(1978,1013430326977437892),(1980,103371791689222865969561694),(1981,71333560143779537660231848),(1982,990912328639266965),(1983,6936791021115222990996),(1985,824258248953856148),(1992,1153061707239121071),(1993,12080971813),(1996,8634062630276407222431),(1997,11437945196087818256446),(1998,999919527894007959),(2001,14832697541),(2003,140201558532279),(2007,74961665822245425828266046),(2008,123709890977964),(2011,544992183921860649),(2012,9408902456311715061933),(2013,113262516879511),(2016,1058466322579832990),(2017,71939794188739547437023390),(2020,8080592741425252507796),(2022,1116994424627773462),(2023,999919527893991621),(2025,129208120131771),(2027,1013430327111753878),(2029,8523251546600273993878),(2031,1540357530760839262),(2032,1035945575462150238),(2035,855784546461073563),(2036,990910679573217461),(2037,117111679975573),(2039,945855437886111892),(2040,41210124826677110246065858751696650388),(2041,6678523090535762395284),(2042,131407344656581),(2043,16643883076),(2044,6936804533563976687785),(2045,631420150387336677060953809086),(2046,9408879933363896836265),(2047,62266690297158011813347483),(2048,9445881516151193452734),(2050,77077728922105571733528732),(2051,128657894359136),(2058,1013430877136019658),(2059,959372836052836505),(2061,98967321780332),(2062,51678789104298364001248999207747379241),(2065,1040455773703495846),(2066,98967321780292),(2067,4685968447312595968073),(2069,1040455772025512107),(2071,4827790424065085954034364730122400),(2075,8228243272802927886523),(2076,5608355187295238455361),(2077,7527140881267734954138),(2081,864795044384907420),(2084,70730351788228313427124396),(2086,5030592245342030360152408197726389),(2088,71334925378498971968291012),(2092,972894631594852503),(2094,120409141239978),(2095,117661166788679),(2096,1153061708514418895),(2098,8634067138824441004219),(2099,999919528095088794),(2105,8080633281519486935193),(2109,77380144799411771832705225),(2113,1058458075168858268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s1846902 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3e9c13e82391941 0x8424883d517be 0x198c00987090ca2 0x65c38384950cae) (w 0x193a13ece0b0136 0x22a2327c1970e12 0x2394623819105ea 0xac431d827c8323)) (q (w 0x1c1c0e586630322 0x23cc49383bb0136 0x18cc46987091222 0x38b20c8c1970c9e) (w 0x9f60008d651ac6 0x22a231dc5c116d5 0x239444888d313ce 0x125431d8f588c9f))) (q (q (w 0xbc137463b8136 0x193a331c4bb0472 0x1bdc33181050c4e 0x13dc0e586d704fa) (w 0x3b6c31d8c470cae 0x65c04d8191092a 0x198e1eb850684fb 0x22444698cb71151)) (q (w 0xc74499867191ca 0x1b2c76f86631ad2 0x195c623827d04ee 0x64427b8edb0c76) (w 0x65c38387090396 0x2d6c31f81918136 0x125404d81910afa 0xaec2eb87048137)))) (q (q (q (w 0x12541a78b6b046e 0x41425a864f0136 0x34f436b8f630c72 0x125427d8019196a) (w 0xb620c8c09b0396 0x8dc1378ef5006a 0x176c1384197869e 0x12ec11c8c93005e)) (q (w 0x9c604d84950dae 0x9f60f986950df5 0x8b22ebc09b0d92 0x6d47bd422d82d2) (w 0x212c18986510bb7 0x1c1c31c822d045e 0x72c76a85d70da6 0xd54767422d8136))) (q (q (w 0x1b2431dc02d0baf 0xfe231fc5830b02 0x1bcc016816b18fe 0x160c31f86d30dee) (w 0x4c138822d0b02 0x64604d8191032e 0x32d40cbc5bb0dad 0x17437b8c38845b)) (q (w 0xd431f83d10da6 0x3cb428f8c8d1ee6 0x644655822d095a 0x54a0c8c4950136) (w 0x8b624a84b50576 0x1b340f987650c75 0x26c1a78237045a 0x8bc31c8f12845b))))) (q (q (q (q (w 0x98c01589b3036a 0x6d60e584950846 0x160c01683551fb5 0x8e401781b50b02) (w 0x12d425d853f0062 0x6d624a809b0296 0x175c66e827d0135 0x8b40da86cd03e6)) (q (w 0x6d615382b10136 0x8b61d5853f1bc9 0x1b342eb42719956 0xeac29f8a3f005a) (w 0x32ac7e785810b06 0x64404d8495036a 0x6442df8c928323 0x3546ef41918136))) (q (q (w 0x1c14320839281ab 0x34f400a80d5014a 0x125427d8019196a 0x2966b7809b0396) (w 0x22a46588825166d 0x247c448892f10fe 0x54c18e893311ca 0x32d469e884b0396)) (q (w 0x3560528d6f0136 0x1fc3ae84af0079 0x125411d80bb0c56 0x9f60f9819c836b) (w 0x218c00a8cf91bbd 0x125427d80a51a7a 0x2966b7809b0396 0x29406a81910369)))) (q (q (q (w 0xfe633289b281ab 0x59c266c4cd0bc5 0x34f436986f3005a 0x79418d45d78bde) (w 0xf4238835100a2 0x125411d80bb005a 0x301c2c185810396 0x160c2eb884b0322)) (q (w 0x29406a809b0b02 0x3560888c1a814b 0x26d2315c707186d 0x344658463b8cf2) (w 0x2244469887f063e 0x34648f88bd1222 0x1a2a052c0a51eb1 0x21fc23b89bd0612))) (q (q (w 0x22f448888f311a6 0x1642184c8e5123e 0x160431585d70a9e 0x13ec2568c8d0a3e) (w 0x72c24a8cab032e 0x29404d862b1ade 0xc2c0e482ee814b 0x55a0cbc2331ebe)) (q (w 0x26c366830b9de2 0xb222ebc5830b02 0x1bdc81b463f80a6 0x72c31f85ef0da2) (w 0x125425a84bb0136 0x6442eb84bb009a 0x9f22ebc495014a 0x26c24a80a50d9a)))))) (q (q (q (q (q (w 0x2f6c3d0855884fb 0x22f4488887f1152 0x18fc15e8153063a 0x72c05282770322) (w 0x175c13e84bb007e 0x12ec026849516ca 0x9f624a85d704fa 0x160c1ac81fb0999)) (q (w 0xc22266c6fb0dfa 0x3d8c49984cd0c82 0x72c27d86cd0d9e 0x2d9405281910136) (w 0xf446a9430984fa 0x17bc36886f3005a 0x153c2c085830b22 0xc245b2809b0396))) (q (q (w 0x18ec01884228b23 0x64404d81cb0b22 0x125418484bb04fa 0x125418484bb009a) (w 0x19942668b968613 0xc242c8c7070bce 0x64404d81cb04fa 0xc2629f83aa84fb)) (q (w 0x1332138c27104f9 0x28fc366802d0cf6 0x72c2c085830612 0x9c465581910136) (w 0x3f3c052827d0b76 0x9c42c8827d092a 0x2960c8809b0396 0x81e2c08583040d)))) (q (q (q (w 0x26c138c4951fa5 0x16fc4268e1484fb 0x26c24a89790cde 0x7ec69b4309814a) (w 0x18ec1e88d8d0bba 0x133633785bf1e4a 0xf448158d990c3d 0x16042c18309005a)) (q (w 0x16fc337827d099a 0x26c0e58191014a 0x266c01b8978814b 0x15f44dc8edd079e) (w 0x29604d8495014a 0x2ec15d8f2d0969 0x17b436886f70476 0x125404d80a509ee))) (q (q (w 0x12540ce419184fa 0x1024259803c8613 0x1ebc0c380bb00fe 0x35940b686b50eba) (w 0x19e41e58eb914fa 0x64424183090052 0x17b4405849504fa 0x61e05284f70136)) (q (w 0x3d620c8c2e511c9 0x27c2f0427d830e 0x3c9418e8a4b01ea 0x12ec25c83e9109a) (w 0x99c0198861006e 0x25e42ee85df0796 0x61c13e85bf0cde 0x1c2424a880b0396))))) (q (q (q (q (w 0x13dc04d85ed0da2 0x15f459f409f814a 0x26e04d80a5013e 0x160c2b687230615) (w 0x40da04fc09b0b02 0x37b425a40a5867e 0x72e24a8d33030f 0x27c052809b0ada)) (q (w 0x12341de82ec813f 0x14fc28b81a90432 0x3e4c12240a59d6e 0x9f624686aa84cf) (w 0xb437b80a50395 0x15b404f866502ae 0x27e04d85810b06 0x2dd4052c6790339))) (q (q (w 0x12540e5c09b02af 0xbb608c8b5885cb 0x72a184c0b90845 0xb20e5c495013e) (w 0xd3c11b86790602 0x72a180c4831aca 0x7320e5c09f0e5a 0x5b411186ab03b2)) (q (w 0x149c22a845d0bc6 0x125475b81cd8176 0x1c141a9875d005a 0x120c18081cb0cca) (w 0x3174116409f813e 0x125404f8fcf013e 0x6a481d8722813f 0x72e75b853f0a2e)))) (q (q (q (w 0x72c05d81870995 0x15b424a83511d9e 0x27c2dc897f0136 0x61c24a8156830f) (w 0x55e0c3872d0136 0x11c4210904d03a5 0x8ec05d8de5020a 0x12545c4870f0d3a)) (q (w 0x27c0ab897f0136 0x40da0c3c5810ada 0x61c01681cb86a2 0x1d520c3c5810b06) (w 0x35445658155073e 0x22446d58f930b92 0x244447988e51152 0x214451c891f117a))) (q (q (w 0x8b635e884f12be 0x24d2185c053032d 0x1084223830b045a 0x14fc0db8a690a36) (w 0xcfc386875d1d6e 0xc046b386fb063a 0x55c33285eb030e 0x9c404d8495013e)) (q (w 0x1bf48178722813f 0x27e04f8f5882af 0x61e3148cc10d79 0x1c8a116c70f1b6d) (w 0x3a14185c6fb068e 0xc4c2ed439f8cf6 0x23944de88bc877b 0x6040ed44cb9222))))))) (q (q (q (q (q (q (w 0x1720c0c2210706 0x25fc04d83d10c06 0x16042c1809f0b7e 0x341434e861e80bb) (w 0xf446c68a4b03ea 0x81c266c66f0b7e 0x16042c1897f00ba 0x1c8a02ec09f0b7e)) (q (w 0x3adc42e839f07e2 0x1bec79285bf0136 0xfc630082078cde 0x7ec2f5835702d9) (w 0xf446c685dd1496 0x3c947e783f10822 0x19bc2df849500ba 0x292c6c6405d813e))) (q (q (w 0x254479280fb07a2 0x17429c856d13fa 0x27f202ec495013e 0x27e2be8fd7006a) (w 0x15f42c8c09b16e9 0x27c2be8495014a 0x108a04fcf5900ba 0xe4445e40a5816e)) (q (w 0x213c4af88e51152 0x65c2f58935110a 0x1484833853f039a 0x136c02f8035005e) (w 0xc044cb802d079e 0x26c2be84950906 0x357c3878bad063a 0x3d6404f805d0cca)))) (q (q (q (w 0x31c4cb802c813f 0x19bc2df857d0906 0x27f426e871c818f 0x12547e783f10a72) (w 0x65e04f805d0afa 0x234c4728c911151 0x1e547d741cd923e 0xd5c07a85eb0596)) (q (w 0x71c01686ab10c2 0x2f5c246861f1eb6 0x18042a08eb70a7e 0xc74337809b1f9e) (w 0x1c342be8f25018e 0x1c3c2df84950822 0x17404f8a51032e 0x27e24a886500bb))) (q (q (w 0x247449884131249 0x18a4478890f125a 0x1faa063c92d1262 0x42c406419785ea) (w 0x1a442cd8a6b0c8a 0x18a439b8b15030e 0x248448b892308ee 0x21244288a3911d6)) (q (w 0x1af442b8859102e 0x244453988f28603 0x104e38786fe87e3 0x19ac26ec0b90059) (w 0x8dc6b281e50cda 0x71c0e8905c8b77 0x98c29384550d56 0x104a131c0bb033a))))) (q (q (q (q (w 0xd3c2dd4455867e 0x27e04f8f588b77 0x1aaa2ebce8f0059 0x3f822edc621038e) (w 0x24d402e857d0a9e 0x19dc77746038136 0x18fe04d8603013e 0x19dc31f83470e09)) (q (w 0x164231fc603013e 0x19d474c45918c06 0x164631f809f0b22 0x26c39186030df5) (w 0x18fc04f896f0c8b 0x190453989108c9f 0x249c35e88571332 0x1946479805d0c8a))) (q (q (w 0x1bfc07f83d31409 0x191433a864f0ca2 0x27c02e809b0e46 0x12445ef46458c06) (w 0x12544a8853f07aa 0x1c121eac09f00ba 0x180c31f802d0692 0x249a1eac3d50c8a)) (q (w 0x26641f8449180ba 0x190424886bd10ae 0x67c46e43d587aa 0x2f643ef83b102e2) (w 0xb435e841d10ae 0x1bec1a4837706e6 0x27c04d877b175a 0x4c32280010c7e)))) (q (q (q (w 0x16443018c2909c6 0x1d4a1bbc3d500ba 0x173c0ef87470772 0x6fc6ab8a1f18be) (w 0x21fc14b82fb08ee 0x247c479893311a6 0x27720dfc0e31152 0x77e29083d301f2)) (q (w 0x28f44248999037d 0x249c35e885110ae 0xddc3208675005a 0x16441ea8c2909c6) (w 0x18fc301809f00ba 0x2d2c30a876a837f 0x27c04d84950ef6 0x335467542fb8c06))) (q (q (w 0x212a1bbc0650516 0x12bc01c8373056a 0x286c6b487230a7e 0x26c0168e4f12a2) (w 0x180c02e84951852 0xc9444843f1813e 0x23942008965175a 0x22f40b8859d0226)) (q (w 0x77c17d85291d6e 0x24cc23b83f10052 0x4c43f891f11e6 0x17424a8c2909c6) (w 0xd2439141df8c06 0x77a17dcbad0df6 0x215c42c8999102e 0x6fc1ea84910d7a)))))) (q (q (q (q (q (w 0x269438241bf8c7e 0x180c0efc65f062e 0x3a5445e4325813e 0xabc1d983b707ab) (w 0x66c0cc80050026 0x2af40998f93043a 0x23cc454870311ca 0x1c3c65288e48767)) (q (w 0x14a441f9061004a 0xb422389510cb2 0x17540a781e90766 0x1a0c30286e914e6) (w 0x13c24a88f30776 0x28f419288d3123e 0x215c4cc87df10a2 0x216440b884f12be))) (q (q (w 0x6fc02e89270d7a 0x7a604d809f0c06 0x11b431b82230d55 0x88e24a852720ce) (w 0x27c301865f1119 0x260445e43b3837e 0x197c111889102b2 0x27c301805d124e)) (q (w 0x17541d9814f0052 0x174493809b009e 0x215c4cc81e9037e 0x23cc48883bb0d7a) (w 0x9f20f4c05d124e 0x18042a0853f17ae 0x88e24a81f11f9e 0x125413ecfcf0c01)))) (q (q (q (w 0x180c11187048767 0x13c016809f0cbe 0xede0df805d0136 0x197c5d682230059) (w 0x176a111c09f0c06 0x3adc5ec8bd708ae 0x12544a8841d0a82 0x3fc4ee43f18cbe)) (q (w 0x2eb41f883d30446 0x13c04f865f03d2 0x7a60df805d0136 0x302c0298d911fe5) (w 0x88e015841d0c42 0x150475b8bd7076e 0x27c32f86030766 0xc960f481bf064a))) (q (q (w 0x1aac0e881cf164d 0x3adc29f8bd7091a 0x12540148dc70a82 0x197c02781e9064a) (w 0x27c02e809b037e 0x14e413e405d8c06 0x24d4301805d092a 0x6ec73c405d8136)) (q (w 0x27e321896d0d1a 0xdec80d85f10331 0x2cc23881f503da 0x840a6823b0176) (w 0x1bf483287231ec6 0xd442c0805d0136 0xd4439186fc829b 0x5360a680d8837f))))) (q (q (q (q (w 0x7a602e83a71bd1 0x373c17481a91085 0xd440a6823303d2 0x44203414d92fe) (w 0x5347ac41a98bfa 0x7a62ca891e829b 0x9f621584270b29 0x160c01681cb1eb1)) (q (w 0x5360a681cb8b02 0x395c37e8f6f0e45 0x1be42d0432586aa 0x249a0a6c14d03f2) (w 0x8cc15d41f98b9e 0x16040a6802c86f7 0x26c49a414d8b06 0x2f2445d414d829a))) (q (q (w 0xede58288e48767 0xfc608982831af9 0x36606c814d05c9 0x24cc4548f651179) (w 0x2e40f2414d925e 0x13e40da42e586a6 0x2ba20dac05d09be 0xb045f6442786a2)) (q (w 0x1246510888c88db 0x108a06cc0d91eb1 0x8d412844e388ba 0x1bec18883730b23) (w 0x3fec7fa8f9906b2 0x3dd406c45a18a3e 0x3c0b6460380ba 0x4cc40f89348c7f)))) (q (q (q (w 0xb9c16e893f03b6 0xef47b186391aca 0x13d4007822f1ff6 0x1c4406681250046) (w 0x11742d985b50816 0x414014802b08fe 0xe541d38ff517ee 0x27f428f86390c06)) (q (w 0x36429c856d09e2 0x33602e809b092a 0x225444e83f11131 0x22ba06cc89f10de) (w 0x60c06c819717fe 0x1d9c4278a791276 0x21f206cc6bd10b2 0x238c45d890f1792))) (q (q (w 0x49606c891d11a2 0x160c2c085d70199 0x34cc01989788307 0x15620cbc0cd092a) (w 0x2bd444a422f9276 0xef6795886f113a 0xef451b8e7b10dd 0xd1c100818105e6)) (q (w 0x3c4206cc21501b2 0x29e406c418186aa 0x60449a86bd109e 0x8c35c81ab0c1e) (w 0x144019802f1822 0x13e404d854f0352 0x106c01f805d096a 0x34cc7be8c051cb6)))))))) (q (q (q (q (q (q (q (w 0x15f40cb8183092a 0xce4bf80cd0cee 0x5947288aa70e45 0xce6f4803281b3) (w 0x12540cbc4f90a09 0x19dc2d8421580ba 0xc741a385e0877b 0x301c1de840302ae)) (q (w 0x16fc1eb81a901b2 0x3b244268cb30d6a 0x363c4bf86770356 0x160c2be80cd00ba) (w 0x123c28a8eb70306 0x26c2c080330a7e 0x32cc6894157842a 0x33428a8eb71d92))) (q (q (w 0x160c0198157005a 0x55e30080338b02 0x1c120c1c2cd0331 0x26c0ccc6770616) (w 0x7e2166c0cd042b 0xc2e35e88571332 0x2b321dec641126a 0x21fc45488bd052e)) (q (w 0x1af4427895f1222 0x317c14b8baa8b63 0x21fc45488bd06ee 0x24cc48f88d31222) (w 0x21244af8a79124e 0x214442b884f147a 0x16ce49a83778d7a 0x22a445e82971311)))) (q (q (q (w 0x213c4af891110fe 0x1c1418e89350d7a 0x65c3bd82978136 0x26c019849500ba) (w 0x185464985b28baf 0xb407180b70a4e 0x3adc0db86410cea 0x1740cb82cd0b52)) (q (w 0xcc0ab8207092a 0x65e2eb809b019a 0x3a0426f839909a9 0xb3402e8495032e) (w 0xc5c37541978066 0x3aba166c4951d1e 0x132c46943179966 0xe66427895f10fe))) (q (q (w 0xe64265c6bd1269 0x51c15a8f830733 0x6a22d4c053046a 0x88a2d9c48f07ae) (w 0xc5c2d485b30cea 0x14c25d84df059a 0x81c0cb9073046a 0xcc0ab8eb70a7e)) (q (w 0x33402e809b092a 0x55e3138ff68067 0x214451c8f930b91 0x2b48334197910a) (w 0xb361fd84b8815b 0x8c28a81571d91 0xe9c1ca86ed1ae2 0x3342c08583005a))))) (q (q (q (q (w 0x55e04d805d0066 0x181c0cd8feb0599 0x53c2d842cd874e 0x504448821b059a) (w 0xe544ec81331152 0x214451c84951be6 0x3b22166c6bd0322 0xb343138eb70a2a)) (q (w 0x19dc0c88347155e 0x26c2be8157126a 0x16042c1802d1d1e 0xcc1ca805d019a) (w 0x8e406c902482af 0xe5404d893502ae 0x16042c1802d0066 0x326c2f240d9819a))) (q (q (w 0x25447b48a4b0212 0x81c79285bf0cde 0x1741d380cd092a 0x3640cc80cc82af) (w 0x10747ce41918136 0xdcc1bc802d0142 0x1c1437d87230692 0x26c24a84f9009a)) (q (w 0x36414b80cd00ba 0x3c1bb42078322 0x6dc2568663032e 0x38c05b80ad0a42) (w 0x81c3208675005a 0x24d400083a7092a 0xe5402e80cd0c66 0x26c01980d902ae)))) (q (q (q (w 0x19d41bf41978322 0x6440cb877b1926 0x364066809b092a 0x1e40cc802c8323) (w 0x64474084df09aa 0x33402e809b092a 0xc5c60f40d981b2 0x307a0c8ceb70a2a)) (q (w 0x147405880231b26 0x6446b88c07007a 0x14c0168677064a 0x15f42c08583046a) (w 0xe9c066809b092a 0x64606c805d0066 0x3ada0cbc0cd042a 0xb45f486750446))) (q (q (w 0x198c2d48010840f 0x2c6401e84ad00f2 0xa405b80ad0a42 0x46da8197040e) (w 0x55c11a80530c66 0xcc1d380d90322 0x33402e809b092a 0x13c40188cc28067)) (q (w 0xcc2b6805d13fa 0x21643b385588067 0x3d22056c9351ec2 0x60416840cd843a) (w 0x391c16580a081b3 0x365c00782ca82af 0xd441bd41918142 0x21fc1db891e832f)))))) (q (q (q (q (q (w 0x205c0f442078f22 0x1b043c841e990b2 0x17a42f141e983d2 0x37740e942158cca) (w 0xbac2108487086e 0x2ec6f2823b06a2 0x1aaa10ec03300ba 0x8747ac422387d6)) (q (w 0x8762c08583005a 0x87206cc35501b1 0x88c10a41cb8396 0x301c12385e902d6) (w 0x12ec01e83170432 0x14c8398eb70a2e 0x12540e582351bd2 0xb4336857d00ba))) (q (q (w 0x85601985810b06 0x66a10ec5e9009d 0x11ac0f44223801e 0xc5c60b86ab04ee) (w 0x14a475b81970432 0x153c10e84951b46 0x16042c1802d0cda 0xcc02e8215074e)) (q (w 0x72c02982350136 0x8646c98c1883d3 0x3cb451f80b10046 0x7a41034297874e) (w 0xa5c0cb85290a9e 0x8543368c5d0396 0xcc2c08583005a 0x1aa20cbc09b00ba)))) (q (q (q (w 0x65c10c83170e1e 0x8d402982971d6e 0x19b410a8c5d0396 0x8742c08583005a) (w 0x65e04d805d0066 0x13e40ab41cb8c02 0x137c28c41578252 0x81e1cc81e980ba)) (q (w 0x1c1204ac4810129 0x254293421586a6 0x12540da819d0176 0x2562dd803300ba) (w 0xcc10e81cb1d6e 0x3d640cb809b00ba 0x72e2718526836b 0x36fa14bc1691d71))) (q (q (w 0x29401642cb89be 0xb3638786fa814b 0x3d84427895f1f35 0xc960cb875c85a3) (w 0xd411d869904c5 0x24d2131c033092a 0x7a4382831d05a2 0x12cc10a826302ae)) (q (w 0x359419285411d6e 0x26c0198197043a 0x55e02e81b5074e 0x12540ab866b0339) (w 0x55e7ac81970066 0xca0f4c00f1b2d 0x89431e421588aa 0x2fdc2408a9f0d4e))))) (q (q (q (q (w 0x3d62131c70f1fea 0x55e0cb8157042a 0x148405c89a30e09 0x9dc0564215892a) (w 0x8c6e780111ff2 0x120420b845d080e 0x26c019821d042a 0x1dcc5078da30a3e)) (q (w 0x34cc01f849500ba 0x65c6b281570466 0x13747ac40ad9eb2 0xcc056866d0cd6) (w 0x2b624a81970a42 0x8c410ac2691079 0x16847718eb91ff6 0x2fdc01a802b074e))) (q (q (w 0x1254290805d0a3e 0x2b41928ba307ce 0xcc10e84950a42 0x55c0cb809b00ba) (w 0xcc10e8094815b 0x2b475b81970136 0x65c103409580ba 0x25402e815720e6)) (q (w 0xa5c10a40958136 0xb412380531d72 0x17455d870506ae 0x51c7c142158462) (w 0x100c20384af0022 0x91c16583d6848f 0xb41ab86ff0d36 0x854332866d0cd6)))) (q (q (q (w 0xcc10e8495012a 0x2b475b81970136 0x25602e815720e6 0xc5c10c83f70d55) (w 0x4a401c802d1b2e 0x108c2598eb70a82 0x1c1201cc4951336 0x87424a80391f32)) (q (w 0x17404a809b0066 0x26d40cb8157015a 0x14fc04a84b31f92 0x65c0ab80ad1d6e) (w 0x85670f898c8073 0x19b4335852701e2 0x125401c86651fea 0x12cc7e4809b0066))) (q (q (w 0x3adc29f805d012a 0x81c0cb8157015a 0x2542598fc90136 0x55c0568eb70a7e) (w 0x12040164039832e 0x2aec38286ab1f32 0x3c6019805d092a 0x290c07886650b81)) (q (w 0xe41188e09062e 0x2b475b80950966 0x174019821d092a 0xe60ab81970136) (w 0x3adc1128a9f0149 0x6d41d382630a3e 0x65c01c87030e1e 0x17404d8495043a))))))) (q (q (q (q (q (q (w 0x9dc50f40398066 0x158c01c4095829e 0x8c02884bc814b 0x172056c4950432) (w 0x2c464140f18fa6 0x49601f812482af 0x76c0a584bd019a 0x1a945eb80230356)) (q (w 0x26c24a80ad01e2 0x17401c83df0cbe 0x294189857d0a9e 0x160401686f70066) (w 0x49425e40ad8b06 0x12540788e510a9e 0x2942be809b0072 0x160c2c0802d015a))) (q (q (w 0x14544d0897e815b 0xcc01c80ad1d6e 0x1bb40958156815b 0x3c61ef82190046) (w 0x8c0d58f5303b5 0xc4c1ca83df17ae 0xcc01c80ad014a 0xc4c078815700ba)) (q (w 0xe46b8812b014a 0x4962c1805d0066 0xfc01780d90765 0x30647dc84b90d6a) (w 0x197c24a8bd70046 0x26c43e88e307be 0x55c02e80331ae2 0x49448e88d1121e)))) (q (q (q (w 0x26c0788d710256 0x2b42c1857d0072 0xcc052831300ba 0x2b65eb9004814b) (w 0x2f5c01182190d51 0x3adc28a89a081b3 0xcc4bf80a501e3 0x86460c40a58072)) (q (w 0x2242092cbd70046 0x247c472887f0f96 0x24d4360885b0e7a 0x3064562820304ee) (w 0xf43078c071dda 0x55c05882f30a4a 0x218425c83f3024a 0x1bdc6f4823500a6))) (q (q (w 0xcc10e83df0cbe 0x4ac04d857d0072 0x1254052805d1b46 0x7c437e412b8b06) (w 0x283c25c83f30d5e 0x125409580d900b6 0xcc10e83df0cbe 0xe4052809b00ba)) (q (w 0x25fc01c803301e2 0xcc3878d38814b 0x3c611286a881b3 0xe405280d912fd) (w 0x36624a8d9f014b 0xac79285bf0211 0x2c4092412b804e 0xc41ef84950972))))) (q (q (q (q (w 0x29429080390cbe 0x17406c8033092a 0xfc3b3822e81b3 0x1fc7b0803d10b2) (w 0x17c7e64125926a 0x13e40268cc910aa 0xf9482c4125824a 0x55e26f84d109aa)) (q (w 0xc4c0ed81250295 0xf410a807e824b 0xc740ab812500a6 0x1ad428d86ab0e0a) (w 0x2b44d081ab0432 0x150475b8bd70252 0x1c0c55d812b01b2 0x197c24a80271d1e))) (q (q (w 0xcc10e803907be 0x2b6052809b00ba 0x2b40528dc70059 0x36624a803912a2) (w 0x176a092c1df0065 0x2f5c0168481083a 0x36432f8eb70a82 0x174019821d015a)) (q (w 0x642094c0390136 0x39842f084f9009a 0x1c1418e80f506ae 0x137c03c84d48297) (w 0x125409281290296 0x2b4052809b00ba 0x2b601980390cbe 0x14c01e80ff0e09)))) (q (q (q (w 0x2b409480b7046a 0xe432f80a5092a 0x1c3c07840a58066 0x150475b8bd7014a) (w 0x17404d821d01b2 0xe601980390cbe 0xe42b6870d20f5 0x23e2019c05d0066)) (q (w 0x2e5447d403988e6 0x17647a88ff11ce 0x6fc33d8957018d 0x222a04dcf590afa) (w 0x29648c889f166e 0x36841d287250f99 0x36b45358df70276 0x23f446b889b0522))) (q (q (w 0x214451c83d911ea 0x2b635e884f14f2 0x59c26283b10bc5 0x28e448380a50be2) (w 0x2964278a7910a2 0x50457e84a113b1 0x31e2f88d52816f 0x165206cc67b037d)) (q (w 0xa4452e859701aa 0x226c46280ad10be 0x77447c88fd11ae 0x216440b88511472) (w 0x2b635e885b0e7a 0x3566fb86e31cc5 0x178c1d884c50325 0x29e406a85f102ce)))))) (q (q (q (q (q (w 0x251a06ac6bd109e 0x1d1c3a48a5d03fa 0xa4409d81431846 0x23345a28c97098a) (w 0x77406a890b11be 0x29e44288a3d13da 0x1af442d873d109e 0x19ec05680a51716)) (q (w 0x233a052c54f0d7a 0x35649580ad8dc6 0x26c019857d014a 0x29606c879101b2) (w 0x36b4321813b0efd 0xa443148b211bee 0x23e447a88d711f6 0x49664b896881e3))) (q (q (w 0x28e456989ed123e 0x3c46fb86bd10a2 0x266442488511472 0x1af4427895f10ae) (w 0x33dc61186e68253 0x4a447e8919192e 0x21444f68a390dd2 0x25aa094c2d30d7a)) (q (w 0x1e346d3820d1c1a 0x227454c85d118be 0x36941cb88991142 0x4a444d88a3113e) (w 0x266442488511472 0x1af442c881710ae 0x3a2456588b88253 0x2dc43d8753111e)))) (q (q (q (w 0x32c067805f0e8e 0x131c4e5829110be 0x248c16f8c971846 0x243449588e1114a) (w 0xd4409488ff1236 0x28f44f68a3903ba 0x257c42b899910a2 0x216440b884f14f2)) (q (w 0x49480340b78d7a 0x27b451c8df715a6 0x28e407886bd10a2 0x215c4cc884910a2) (w 0x32e35e884f12be 0x2d1464b82911621 0x242c46f8921119a 0x28e406588fd1232))) (q (q (w 0x26644288a3d13da 0x21644278a7910ae 0x2dc06a8b8b0d7a 0x47445e40b783ba) (w 0x143c05b40cb8e46 0x26c1ec80330a9e 0x327a04dc57d014a 0x2db445d40b79472)) (q (w 0x25b402f814f133a 0xf043fd8829098e 0x2dc321882d077e 0x153c2be890f14ca) (w 0x24c449280331202 0x229c471800906a2 0x29404d892d123a 0x201a04dc0330afa))))) (q (q (q (q (w 0x2c5456f8537041a 0x383400140a58e6e 0xe142831f04ba 0xc45882311fb5) (w 0xd5445840b780be 0x1f3c5798003016e 0x9f46d080a5074a 0x214451c862915a6)) (q (w 0x29e44af88571092 0x1af442c8817109e 0x23e447a88d7118a 0xcc2a7857d0a1e) (w 0x29637188c88007 0xe740638d83110d 0x2ae45698ad71186 0x2946d386e3118e))) (q (q (w 0x216440b8a390cf6 0x29e426283b110a2 0xc2a786bd109e 0x2302001c09b01b2) (w 0x64c06c80030dc6 0x36405680d90afa 0x3643c84003925e 0x8344b340038006)) (q (w 0x2bc43468e0d133a 0xefc314864312da 0x369c56b89cb11de 0x3de402e84c5098e) (w 0x28e401c88d50602 0x215c4cc884910a2 0x216440b884f14f2 0x8343be40398d7a)))) (q (q (q (w 0x2bc43468e0d0f9e 0x2b4c321896d193a 0x23fc47d86291bee 0x28e447c88fd11ae) (w 0x215c4cc884910a2 0x272c584405d8d7a 0x17c49380cb014b 0xc2c1858106a2)) (q (w 0x232c05288ac815b 0x4420440a58dc6 0x60415285fd0a12 0x294118835504de) (w 0x2b4c1ca839d015a 0xe442b89991472 0x13141d8885103ba 0x8f402e84c700be))) (q (q (w 0x213c53c854f0136 0xc019857d0d7a 0x4e457240a59266 0x19c55a8cf10c62) (w 0x4428340ad877e 0x395c15285fd0a12 0x22dc118835504de 0x369c4e58c23015a)) (q (w 0x24ac48c88df1242 0x131c1d8805f014a 0x160401c805d098a 0x27b404d823d03ba) (w 0x29e442b899910a2 0x1af442c8817109e 0xcc2a780030afa 0xf0c106874a8073))))))))) (q (q (q (q (q (q (q (q (w 0x18a41ce846f0d1a 0x369c596818718be 0x21cc46c8f3d0f92 0x23d4483890b121a) (w 0x266440b80391212 0x215c42c8a391092 0xcc2a786bd10a2 0x25b2001c57d0006)) (q (w 0x24d201cc9cb0546 0x339456f40038006 0xcc0d08f588137 0x11c2001c003014b) (w 0xcc05d823b075a 0x2a5205bc5811eb2 0x2ec01e803f1a7e 0x213c53c84c700be))) (q (q (w 0x8cc24e854f0d7a 0xcc05b8903126a 0x32e7ac857d1222 0x1aac65984371bc9) (w 0x2ccc0f68dcf090e 0x19b41a880bb0166 0x33e26289108167 0x3d6206ac84f14f2)) (q (w 0x2dc065821d0166 0xfac55140b38006 0x7c452385e31726 0xc8438385e703f6) (w 0xc33680b3008e 0x240a001c5810066 0x116c49940b38066 0x2de49788511472)))) (q (q (q (w 0x3d8c80d80bb129d 0x29e426283b1018e 0xd1c05b854f109e 0x2cc001867b045a) (w 0x24447ac89350d7a 0x2c3425240b78afa 0xe445e40cb8a66 0x53c5b64039924e)) (q (w 0x17c493896d0072 0x29e426384c51eb2 0x1af442b884f1332 0xd1c2a78933125e) (w 0x322a01cc0b70006 0x166c57a80670a66 0x247c45e83c10b2a 0x131c26280d9924e))) (q (q (w 0x213c42c8a79102e 0xc6208ec35d01e3 0x3b2c18881d901ae 0x1b0206bc3850716) (w 0x240c06b8277023a 0x2f3435486af08d6 0x1c3c10f804f1ac2 0x7742a780390cda)) (q (w 0x2dc0198003068e 0xe649a857d1222 0xe4023870b1b6d 0x972001c0330006) (w 0x3542654039850a 0x34140fd8d8d0762 0xc2be854f0e46 0x316c60484cc816f))))) (q (q (q (q (w 0x19dc2c185810afa 0x35435e411d8b7e 0x4741d8857d0a9e 0x2de05b89350006) (w 0x4762848011176d 0x22cc1e083bf1d29 0x3c3c6104129922e 0xf54469413984ee)) (q (w 0x24441e083bf11ca 0x1af442780d512be 0x1c8c728814b924e 0x31d452e806882af) (w 0x9640ee88a90272 0x20ec6c2406980be 0xa6c0a78c230412 0x395c118889104ea))) (q (q (w 0x369c02f860500d2 0xefc2638355123e 0x29e440b873d0782 0x35451c89ed0e72) (w 0x215c427885910b6 0x249c469868310a2 0x240ab814b0166 0x15f40018e8f016e)) (q (w 0x2435e80330a9e 0x15f405b80031d1e 0x23942be89110066 0x2de0258fee80d3) (w 0x8142cd89911915 0x35664b8c551836 0x21fc06a80b71151 0x22f44488af500ce)))) (q (q (q (w 0x247c263805f1266 0x1894313851d11a6 0x3ff424e81f50c3e 0x205c26283b11b1a) (w 0x27b451e884914f2 0x214442b884f10b2 0x19dc74781dd0a9e 0x16fc034822d06ba)) (q (w 0x2de35e80b30006 0x2dc64383b112b5 0xc2df86770a9e 0x2de49a857d1222) (w 0x26644e580ad098d 0x213c53c84c510ae 0x36423a80cb0d7a 0x29e440b84c5098e))) (q (q (w 0x2144427885913da 0x24cc49388bd0d7a 0x3561ae81dd0197 0x11ac13b80f10d7d) (w 0x2f3435486af01ae 0x354387821f009e 0x19dc0ee854f123e 0x24034834706ba)) (q (w 0x3a3c2be8033016e 0x15f448880b30006 0x3561b68c26809f 0xbe463882d50269) (w 0xa5462a80d50a62 0xd044548891192e 0xf041df805f14b6 0x29e440b84c5098e)))))) (q (q (q (q (q (w 0x213c42c89ed147a 0x249c46986bd10a2 0x35841ae81dd1266 0x2cc027891f0cee) (w 0x1a405b8e8f0012 0x153c00180330afa 0x3632004c57d1222 0x7ec084804f9a06)) (q (w 0x16fc2c185810afa 0x1402034c033008e 0x2d2a05bc5bf0bde 0x16fc7478671093a) (w 0x341449980b70e16 0x1a41908033008e 0x22f4448831f0502 0x1c2c74788e511a6))) (q (q (w 0x11c05b80691a0a 0x1a600180090066 0x5ac6438d030bbd 0x16fc33b85810afa) (w 0x240348033008e 0x192c2e840038006 0x21444f68c23015a 0x252c35e88571332)) (q (w 0x3041e083bf00ce 0x129426384c50b2e 0x21644f68a79102e 0x2635e8851109e) (w 0x16042c180030059 0xd8c0dc82d68007 0xf045e3406985ee 0x257c3bf40ad877e)))) (q (q (q (w 0x4ec55788491332 0x18a442b884f1e2a 0x23e435e805d1bee 0x23fc321890106ba) (w 0x3c6a02ec8fb11fa 0x1e3474a40d59cb6 0x215c427899912be 0x184a06bc2850d8e)) (q (w 0x4a42628d351396 0x215c4cc89171192 0x1af44278a7912be 0x3c61ce841481b3) (w 0x1e4c64b87790289 0x5d40dd82110e56 0x18a456b812d0d1a 0x21444f68a391bee))) (q (q (w 0x25b435e88571092 0x1af442b89990c86 0x1754078894a8253 0x24f2078c55b0986) (w 0x2a6c2664135850a 0x9c01585bf0256 0x120c7ac8e8503f6 0x4e62608003073e)) (q (w 0x3bea0a2c55b1a55 0x4a4499415786a2 0x247c0ab835d125e 0x3a3c09c81dd124e) (w 0x2b92094c0b30006 0x34843a381c50382 0x55e35e885113da 0x5ae56b885f1929))))) (q (q (q (q (w 0xd44001866d0e09 0x6647ac41298252 0x35a0bac0030252 0x23942ab855b1082) (w 0x249c48f88d3117a 0x2aec7ac86050296 0x5d4341866d0e06 0x4a426081dd0dd2)) (q (w 0x1a206bc1390006 0x35c49a40eb81d6 0x4a6001861081af 0x2324459831f11b5) (w 0x52e0948f588273 0x3d6a0bac0030332 0x6062df812b0d3a 0xfac0cd895d1dd9))) (q (q (w 0x277426a83d307de 0x2634142825f00be 0x2aec01588bd11ca 0x7ec18e84990e06) (w 0x1bec0c0800103e2 0x214451c8677175a 0x35c488884f12be 0xc094814b02ea)) (q (w 0x4aa06bc9350d7a 0x7ec015814b009e 0xcc06b80471d0a 0x379c26a404f8006) (w 0x4ac7ad86c90fae 0x13c24c814b0b7e 0x3a1433d89b30df6 0xc01980d7008e)))) (q (q (q (w 0x35e2ab84c4809f 0x22c402e86431901 0x17634188fb11ae 0x1a343458d231019) (w 0x37dc197809e8253 0x57c4a387790c52 0x272c4b68851028a 0x21244278a791332)) (q (w 0x97204fc6bd10ae 0x35a095c15f064e 0x13c2af40d78782 0x52e3918003149e) (w 0x23f20bac6831eb2 0x27c45e405d80ba 0x174493892f013f 0x1af442b8999123e))) (q (q (w 0x176488803302ea 0x2fac203863f10fd 0x87475d83cb0902 0xc741ca83a111e6) (w 0xc0a0bac02d117a 0x1ec40f08363047e 0x70c62b8731128e 0x2a2c4ec85c5152a)) (q (w 0x2b5c22380c502ea 0x22f40168285028a 0x29e44af8a39063a 0x27b442d873d109e) (w 0x13c48f86bd10a2 0x1994382835305a6 0x24bc47280b30006 0x52e7ac89110296))))))) (q (q (q (q (q (q (w 0x2b920bac04f1d31 0xd8c63281bb0c5a 0x19ac382831d018a 0x1d4c0b5815702ea) (w 0x51456b8653128e 0xc48f892f01ae 0x28e449382d31266 0x216c39e88571332)) (q (w 0x213c53c885113da 0x239445e82850d82 0x1760a5805d0166 0x52e05c835305d5) (w 0x1767ac805d1221 0x1bfc391866b1d31 0x13c0018d65069e 0x17649a8f5900ba))) (q (q (w 0x6c20abc6650599 0x55c454814d12d2 0x21444f68c970006 0x22f4454827f0d82) (w 0x52c016414d923e 0x2dd418282330cf2 0x3d640018157009e 0x52e059805d029a)) (q (w 0xd1411b80b905b1 0x1dec33c802d1eb2 0x1740ab804f0296 0x104c499414b8006) (w 0x247c4978927013e 0x52c481833f0006 0x3d64488803300ba 0xc1a28152813f)))) (q (q (q (w 0x24d47ac805d013e 0xc698817480bb 0x2ac034409f80ba 0x1a6397896b0ede) (w 0x364142815f04b9 0x257c48b88db0272 0x3c92055c6bd109e 0x5b46c640d99826)) (q (w 0x4e62f485eb07a2 0x1b04427895f1b65 0xe445e414b9276 0x2f0a01cc84f12be) (w 0x3d8413b81350096 0x53c0a580390d82 0x316c2ef83d111ca 0x398407a87230272))) (q (q (w 0xb437d831d0692 0xc792866f0b7e 0xe604f805d009e 0x31ba055c0ab1165) (w 0x5744a3876d01d6 0x2e3c062825f02be 0x22f406b8145063e 0x1eb44af8a790e7a)) (q (w 0x2144427885b13da 0xa1445e40eb8d82 0x239448188d301d6 0x2ae48889270156) (w 0x3202075c70f2001 0x2c2c39441358c96 0x34d41df8bbd0273 0x1ccc4a387e501e2))))) (q (q (q (q (w 0x51461181350196 0x18142878933117a 0x266442c800300ba 0x213c53c80d710ae) (w 0x21444f68927123e 0x3ac059835d0d7a 0x143c374809f0156 0xe4019800300ba)) (q (w 0xe405584011222 0xcc04f86e90a1e 0x1c146a786fe8073 0x17401c8c130157) (w 0x472059c003009e 0x53c43382390556 0x7e43ec85d10762 0x1af442b8999005a))) (q (q (w 0x190449389030002 0x2cc1a280eb0e0a 0x13c001803901b2 0xe604f805d0066) (w 0x16fc5f181571b01 0xe4326841d0cea 0x2ce001805d013e 0x9941df85cd0271)) (q (w 0x251c3f280f11a6a 0x308c09a80cb0e66 0x266442889ed10b2 0x29e40a2895f10ae) (w 0x249c49986bd109e 0x143c481891f117a 0xc7422386050066 0x19d437d870f1ad2)))) (q (q (q (w 0xc326835d0166 0x244402e809f0072 0x32e24e84108167 0x397c0588bd71d2d) (w 0x19d401989510a4e 0x1acc06540f1883a 0x2cc1a2872301e2 0xe433a8d690df6)) (q (w 0x24d404f805d0006 0xc24c819c8073 0x72c4ee405d8072 0x27e24c80ff01f6) (w 0x347a02ec05d1eb1 0x53c6a640b380e6 0x3745a5814b1fe2 0x1484286841b0a9a))) (q (q (w 0xbec63c84d50a4e 0xd2407f80f501f6 0x3c9433785bf01b2 0x12640168e8d0066) (w 0x174001804f0072 0x12645a581cc8197 0x3ec07f8dfb063a 0x153406e885b0e7a)) (q (w 0x148443f85270836 0x2cc0198f6101f6 0x3a3406589dd07a6 0xb402e80ab01fe) (w 0xe40018499009e 0xc2c1d88f2080bb 0x1741a48bad0c82 0xc027802d0196)))))) (q (q (q (q (q (w 0xef45d6405d8072 0x1f44ee83b106ae 0x13c01680cb00ba 0x2b8c5d6405d8072) (w 0x2fc482e40ab9376 0x1d7472f81b32092 0xcfc02780030066 0xe424c805d19ae)) (q (w 0x32e01c849910ca 0x32c07ac0bb1435 0x3d64065c05d0072 0x397c6078e96823b) (w 0xcc08e841d12a2 0x2ac3878bad0932 0x17406589bb0df6 0x3d6208ec0030072))) (q (q (w 0x47424c877b01e2 0xe402e89bb175a 0x182201cc0cb0006 0xe449a405d9066) (w 0x18ea052c0a50073 0x68402381f30e16 0x34dc2ee40cb8066 0x16fc02780cb07a2)) (q (w 0xc02380a50cde 0x113a065c0330072 0x36420e8be30752 0x38ec30f40f18b7e) (w 0x20dc08ece5f0fae 0x16fc06585ed0bbe 0x1c2c1fc80f106b2 0x294792866f0df6)))) (q (q (q (w 0x6840278003008e 0x177a065c0330072 0x148426a811d0d92 0x33ec73080cb0932) (w 0xfe40d0804f01e2 0x1bec38585bf1e4a 0xcc02380a50cde 0x2e12001c0390006)) (q (w 0x5143aa40398b06 0x3af464b8c2301ae 0x28e44f68a3d14f2 0x9fc7758851109e) (w 0x173c4f086c4809f 0xc2b68610814b 0x139422d40cb9eb2 0x278c51c83b109a2))) (q (q (w 0x24cc49386bf10a2 0x15b40198903125e 0x21fc14e80030932 0x35e00184e911ca) (w 0x14840e585ab09a1 0x47624c80030ada 0xd9a09ccf9117a5 0x45e1078155022e)) (q (w 0x45c4488f0b08b5 0x9744c48067029e 0x314016844704be 0x163c382831d06a6) (w 0x24cc49780cb0ada 0x21444f68a390e1a 0x216c39e884f12be 0x239445e82850d82))))) (q (q (q (q (w 0xc48189110e22 0x318c537414b8066 0x41442078608829b 0x2ccc1788dcf0346) (w 0x11ac0a688a90466 0x18e47a781a7072a 0x19e401680b91ec6 0x20cc0a586410dea)) (q (w 0x1b044288a39147a 0x239406588bd050a 0x1c34499892f0e22 0x52e01980031206) (w 0x3d8c207805d10a1 0x21fc0d1852315c2 0xb946b982f11f62 0x190433c802d0172))) (q (q (w 0x15b41a78d65046e 0x24bc38888e50e1a 0x2ec08e405d8006 0x3d64065805d0296) (w 0x3a4c19486ee80bb 0xefc1e08653015a 0x12ac45e40ad8ba2 0x15b42c7850f015a)) (q (w 0x257c48889e30006 0x2664472884f14f2 0x249c32186bd10ae 0x24bc7228933125e) (w 0x2ec06b80aa815b 0x2b408e8491005a 0x24cc02e89270c86 0x15b43868711125e)))) (q (q (q (w 0x3d6202ec0cb0006 0x7cc37f802d06a6 0x2b2055c0030ada 0x2ac001856d0b26) (w 0x3d64065805d0d46 0x27c4dd802c8157 0x1740558bd30df6 0x17606580030ada)) (q (w 0xc2b689391851 0x2ae1a786fe813f 0x24d201cc0390059 0x12a4129405d80ba) (w 0xd8c343878c815b 0x112c61d40cb968e 0x17c444881171322 0x177c1d883d1098a))) (q (q (w 0x3140a780671b1a 0x1cf44de8db315b6 0x27b4424895f14f2 0x214442b884f10b6) (w 0x240c46982850d82 0x19bc45e891111ca 0x3c9418e858f0b7e 0x1c440198ea50ada)) (q (w 0x3d6a06bc05d0006 0x16ac2908cfb1aba 0x257c56d805f1476 0x1af4428884f1472) (w 0x240c46988f3050a 0x1c4401988bd11ca 0x12644a68f250b7e 0x3a9406b80030ada)))))))) (q (q (q (q (w 0xc386893300ba 0x10b421789fa81af 0x26446fe878d00d2 0x19c67884c50ace) (w 0x36cc12f815f02ba 0x257c53c873d018a 0x27b43d688491332 0x214442b884f10b6)) (q (w 0x234c35e831f050a 0x249c48888e51206 0x1a62c786e9117a 0x28ec4ee84e507a5) (w 0xc741f641178006 0x257c142805f04be 0x45c14286bf109e 0x1c44752850f00d2))) (q (q (w 0x1c4447280330006 0x35c49988bd0006 0x35e001870d00ba 0x366792835501b1) (w 0x260208bc6771575 0x3c5c32085d1029e 0x1af442b89990006 0x45c06c8927005a)) (q (w 0x17406b80030ada 0xc2b68d2c81af 0x15b407840d9883a 0x1312078c02b0006) (w 0xec455a8d3501de 0x6dc5ef83a3073a 0x14a47d885ad13f6 0x1c342fd86b30a3e)))) (q (q (w 0x2fec20e8675088e 0xc01989030ada 0x2444481831d018a 0x215c4cc885113da) (w 0x216c39e884f14f2 0x239407889270d7a 0x3640148d6906b2 0xc38687110056)) (w 0xc58066 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1049465171914481850),(1,17114595547),(4,2454451367624149564055693856251959),(11,1144050660432199899),(12,1121516718034165913),(13,573056609681460785169772687012326843686948),(18,222656339492894),(25,17114554581),(28,9445881504054619070638),(32,10330469444392132485142),(35,136904634491092),(39,299612622925977313427006595118),(46,140204377456859),(49,1148554810351853737),(52,347126234128308112302580899248420097499226),(58,75263565298804501731590297),(66,7010609527555859218597),(73,616564265785075222772851482792),(74,833257748405534823),(77,13171484234766650777648),(79,9408875425917187055823),(82,4464607518426269229111),(85,1153061707239088311),(86,841854843980283945456098779204),(89,8191322758109136674969),(91,1121525515335098537),(97,53174170599556394358265782150764093481),(98,5213210688590987383042518763315256),(99,8781690621113876734121),(100,139654017638607),(101,32704667676479630232951939221379161801389005799479),(102,72846562137745039782396073),(103,188030850416710),(104,554661821994208288736967270465),(106,594281344819616400200514977928),(107,9482775008145829380217),(108,1148547112294277307),(116,7951576108575361786147479936008270),(117,9408924974309583626430),(120,77077876496060911195906231),(121,554662426678488025538321612936),(122,1058466323385409723),(130,129758010237125),(132,8560329705973794463902),(135,12986944728738600034329),(139,1148547112495407279),(141,77379554490089513524912281),(144,56826413432932987768733861),(146,12544222866020225163301),(147,1121514518205628585),(148,61151384105179070044934180042745036828),(149,11437445232199427612719),(151,8855301945476361601132),(152,1860009738398629923),(154,1612350795918270511),(156,9445881507354227957935),(158,574473698252265859756737241224),(162,1540284404713578527),(168,11437553318590417281059),(169,122060489081019),(189,69521130735124717541457985),(191,1121502422638174376),(193,41210773863784427099555458809431621784),(198,1058466873409659034),(199,136905372475561),(208,136903896236219),(211,4464621033075992297528),(212,5030631862445380626379100524970136),(222,8486322028005896519738),(233,112712828297396),(234,120409073975461),(242,855786745484386458),(243,886461786363329514319882158127),(244,64382716246792943017574548),(247,9445602263833815408800),(251,1121513418693976233),(252,196828017311814),(260,10920765256401179451430),(261,1067458677488124060),(265,933443363427573647200905257001),(273,70125113921492577663877273),(288,1058466323385270459),(292,9445881516147971907742),(307,11364005089700745748500),(309,76775645018617812805386408),(310,93700237387198863527706751),(312,1058472920723660987),(318,1585320401457225797),(331,77077581330128137985908905),(335,8892402629447102455981),(342,69521425973122233628549320),(346,7527140876319328641172),(349,67405768890801585246396594),(359,8892389113699948421276),(374,58337681405927365620785305),(382,1044962122311393487),(387,1540357522706849865),(388,70730351788228314702241951),(390,11437846115792946913318),(392,112163139592373),(394,14228742341),(406,105565331120191),(408,11437553315291949621286),(411,122106156644342787438133278),(431,1004406083547447455),(432,999917878962176153),(440,1053946778959995034),(452,113262651236539),(456,11437274093764252966934),(457,8855491103258586710126),(468,1067475172176011466),(483,6653437517734143567478510691098649),(504,84628386433223247282774036),(506,16108069021),(508,1148554810352263390),(510,1121528813937238199),(511,122060489179290),(512,140201558548671),(530,810731500172943415),(531,9408686257138100986029),(537,9187347842953188278420),(550,973127259929517708889022799916),(553,71939794188723605390835866),(564,1121515067961434281),(566,65289410719595254227607702),(568,846779546229661850),(574,39050514756261587397442264636648235160),(580,67706930276905387436548254),(603,1544788004810915872),(612,71032472495102539003814066),(613,3080440),(617,8302021239698682855574),(634,1013430326977274009),(642,972894631594852505),(643,594281344819634416248291901576),(666,1153058408100339881),(674,123160135155924),(675,118210252177591),(688,1540281106178498585),(690,67707225460832215237533790),(691,38084705520614419095470110),(712,103366442524820),(713,1153061707239137467),(716,3800421132487614603289),(723,1612349146651041871),(732,128107803115717),(765,72544330885527008173482188),(789,1148554810352263352),(796,16108069098),(810,6198790591647723200536),(813,38085258972482823352860702),(820,1085494518957334697),(824,58035302341037919826329656),(842,9445881515050809278647),(866,206716306726967),(880,1785963),(897,1148550411030372527),(914,26105888802),(916,26374324258),(917,22971951976621062603735068),(922,8670965130571285889173),(923,4464621025928227291209),(924,3481897),(925,544987237797265430),(926,3547457),(927,1544788004811014176),(930,145690391314460),(931,213310356422684),(932,216059135492124),(934,220457316237342),(936,14462756321575989264414),(937,213860246470686),(939,7933059328929609195673),(940,1878041731241902147),(941,3514711),(942,122060556427451),(943,1387144422915153961),(947,3514649),(948,3547417),(954,3088731),(963,3449129),(965,3547433),(971,2531625),(972,3449141),(975,122060287959190),(976,2547993),(978,3449143),(981,3547447),(986,29319255323512129057988617),(994,96718234826095758131191840),(995,56830501066711308511998836824147886121),(1000,3187015),(1006,3449161),(1007,3481929),(1008,864774695164502069),(1009,1071985919098699949),(1015,4169401061505434820681),(1016,3449173),(1022,3449175),(1024,1387144423317872681),(1026,1121523314298650777),(1028,17784389666),(1029,1121523315104096440),(1030,34155032438498081972142108),(1035,3514721),(1039,66527701696548),(1040,3449189),(1041,59379802611785),(1043,34156213174254879254175785),(1045,3449191),(1046,495452590168531014),(1052,2292152470063406320353910269919260),(1054,828761849185239188),(1056,38085295888491167932071966),(1060,3481969),(1062,71939757254721205549359317),(1065,36573585135081779057991705),(1066,65289410679062857581273236),(1070,8781708649257691111597),(1073,972894631594852509),(1099,71032472495104188405473458),(1114,8560194581487600410695),(1142,8781708649257825427661),(1185,7969961829224420925593),(1186,196825936879654),(1187,215509513912350),(1188,351317057905901598),(1191,869299194237984922),(1194,8670956115125022974135),(1196,2809977),(1199,3383607),(1200,680110068347633719),(1201,1697891148137685030),(1205,342309858516942876),(1208,140203773485214),(1209,8781708649255677542556),(1211,3468402264857574424644),(1217,28413151353713248679927833),(1218,11437445230550160171049),(1219,186923151433801),(1220,11437373172956122243097),(1221,3481957),(1222,9150620994039832821928),(1223,7121289991998116454554),(1224,188023938146383),(1225,544759813722670512407171031194),(1226,6936804533563573993620),(1227,1148548761293119647),(1228,3481959),(1230,31133049939862585220587543),(1231,544982288182976537),(1236,2941225),(1237,13245014472893621649444),(1238,34156213151715989725290537),(1241,1148554810352320734),(1244,1121518367436087446),(1246,11437373174605591011353),(1247,3383655),(1250,544968544019193876),(1251,968391031363518614),(1252,933437922117682742450549350441),(1253,1612476689999913039),(1254,77682044212921552598540424),(1255,1040449725718405270),(1257,27649843256),(1258,188574364868663),(1259,1153058409375342775),(1260,8120729636),(1261,66525017341988),(1262,1148538315932745878),(1263,4464621033075992174633),(1266,3383679),(1268,8855473088860211445887),(1269,1121523865061073065),(1270,3416405),(1271,4058747602715808292905),(1272,999917878962200774),(1273,1535758262815981588),(1276,544966344794513428),(1278,1013431976647631002),(1279,544968544019193892),(1281,20871847992),(1283,1148541614467752086),(1284,869299193969549462),(1285,1148524020402397338),(1288,1121523865665339585),(1289,1153061708514517182),(1291,1148554809680863401),(1293,1058466323385409690),(1295,544996034964029478),(1296,1080995317913796767),(1297,869297544769233046),(1298,77682892619015061048082582),(1299,140202699579566),(1300,9371950397727291392174),(1301,1121515067961417897),(1302,4464404833902378024992),(1303,1121514519010992287),(1305,8523395679932774949014),(1306,1153058409979510985),(1308,3416421),(1309,1013430327178879126),(1310,3416373),(1314,196825936937063),(1315,1153058409979633880),(1317,113262516822174),(1318,8781695141208057897161),(1320,1153061708111864023),(1321,1148521271623344282),(1322,8781695141208057634985),(1323,1612358493171146790),(1324,1612358493171146822),(1327,544992184458739750),(1329,1121523865061089461),(1331,140754200231993),(1333,23891517517),(1334,188573156950054),(1337,1612349146651091017),(1338,34156250045203587925491742),(1340,3383639),(1343,1148554810352296158),(1345,544987237797380152),(1346,77380440014875341092094105),(1348,1071984270166999079),(1350,12986944727639021772832),(1351,8302007728900203421846),(1352,8707921672961711882405),(1353,66526628192276),(1354,66526158290964),(1358,1153061707239137463),(1360,2080827),(1362,14832795845),(1363,9408708772937214533798),(1364,999920078253891738),(1366,1540287703718486089),(1367,8121057348),(1368,195720318197833),(1369,1531274456545533977),(1370,7261382443688894397177301618114588),(1371,8892402627248079167657),(1372,1603343596932210761),(1376,91817341993063),(1379,96717644530285399425548319),(1380,1612420065150943270),(1383,11806208971939237896224),(1386,103366442524836),(1388,1612345296145539113),(1389,11437274092115052650518),(1390,1153058409375260853),(1391,13577312604388260913200),(1394,8121057316),(1397,72544035543945052127821877),(1398,122610245099694),(1399,106389641527147773230243913),(1402,1540282755446136857),(1403,544986138151419924),(1404,544988887333396502),(1405,12986944728738600329241),(1407,29319919527919613718749209),(1409,89464679908407982143356936),(1410,4464548966684787482649),(1413,1612349146650828835),(1415,1071986469458731210),(1418,12987016787982039982109),(1419,1612349146650828841),(1421,1121523864994128056),(1422,9187518998432739565704),(1424,195720317935657),(1426,5030565002197725974164590453653668),(1427,117110606307492),(1428,140754602672239),(1429,140754603065407),(1431,74962256302719313584382120),(1432,1544765462204956694),(1434,1153061708312830135),(1435,1603343596931948585),(1437,15168323771),(1439,1040453574143418569),(1440,495452590168531017),(1443,767553957406875633023147507767),(1444,4685909891719199383577),(1445,15168323765),(1446,1148554809748234456),(1450,1396220891603853334),(1451,12101573072443377524806),(1453,9187478466036227449015),(1455,1153061708111864030),(1456,71032767728592055201939643),(1457,29319587364913703173922841),(1458,1121520016971964612),(1459,1121528813870317761),(1460,1148554808674230456),(1461,124258908332215),(1463,13577312604387119996969),(1464,195720653414436),(1465,34155954870292205582065737),(1467,495455339551440964),(1468,1153061708111790263),(1470,8191322758108935610527),(1471,9445881501855595847854),(1472,1153061706769293471),(1473,1121517267924459668),(1475,1153058409979502793),(1476,1153061708514156719),(1481,633898146676441619514552549552),(1483,1148554810352271576),(1484,9482495752530923241638),(1485,1540282755446349903),(1486,12988048112296238112800),(1487,8523251547150365376681),(1488,120960977461407),(1490,71939757254703061325463722),(1491,1540300898059345942),(1492,9445854480807251943593),(1496,855787295844245674),(1497,131406606221470),(1499,8560262144282467025032),(1500,1396207697464320022),(1501,66526762426390),(1502,140202632265839),(1503,75264118629071318339141782),(1505,60755311598650549368701076),(1509,28412966809694825110355993),(1512,1396176911138742319),(1513,1153061707440644286),(1515,132507057873052),(1517,11437373172956055117849),(1518,1914091971288031279),(1520,72846340934452039373889689),(1523,9445818460807802511536),(1529,96717644530288698296016921),(1533,1013431976647581901),(1534,3468379729814993813526),(1537,1148554809747972280),(1538,126458804224199),(1542,1058470172212977850),(1543,131957301944492),(1549,34155733437280435375947804),(1550,8560293671679284551816),(1551,8781713157803979694253),(1553,186923486978125),(1554,21945139234),(1556,8486502193434690511048),(1557,1153058409375260825),(1558,1153058408100274329),(1560,1153058409308422345),(1561,9445881505703886545070),(1562,1153058408100192409),(1564,1022421581367271574),(1566,96718234970215894344867865),(1567,2679109),(1569,96718530190178667869995049),(1570,12986944728738533318729),(1571,1121522763334852776),(1572,8191327264458147291289),(1573,126038486647647107098779689),(1574,1153058409375523029),(1576,1121518367436087319),(1577,3394583746320766631961),(1580,1153058408234492057),(1581,1085496718383702214),(1583,1657386792662081613),(1584,12101424440460393652249),(1585,11363577191111296720925),(1587,1080995314088116392),(1589,1153058409308299417),(1590,1153058409308414153),(1597,1121513417351692441),(1598,1121523865061089433),(1604,1585320401457225760),(1605,23576414872910430543773720),(1606,990912328639266975),(1612,9187478468785610612949),(1613,128106796474565),(1619,70125113998057619821199513),(1621,13624737989),(1622,11476992165),(1624,96718234970215894479085593),(1625,15906611389),(1626,1121528813870317752),(1628,33852911673072115048087580),(1629,213310087823369),(1630,986405430141468826),(1631,1013430876867567764),(1633,1013430327178862740),(1634,5050896939377620237924734133133460),(1637,69521462848593783112138902),(1638,8892389116999288766630),(1639,25234964536),(1645,1148521271623344298),(1647,4766918444614664554833730048950426),(1648,8670983144970668122312),(1649,117579473290164895983525910),(1652,15168323733),(1654,8670956116224199057566),(1655,12544222869319833788441),(1656,3800421131387498938398),(1658,7859159753297432559769),(1659,195720653479981),(1662,990912328840634522),(1663,382843904430719004),(1666,1153061708111863998),(1667,1535780805556273184),(1668,29319919527918514207105049),(1670,89464679908407982143356964),(1671,1153058408301404313),(1672,999917329072120009),(1674,1148554809949536449),(1675,11437553318590484504614),(1676,1062978720179380399),(1678,911217564834510601242796285999),(1682,7121298999197572677802),(1683,140202833617055),(1692,1153061708111552687),(1693,12618009845614806229017),(1694,1121523315305283753),(1695,13422469189),(1696,9408897926320587399322),(1698,8707921675162345603239),(1699,6936804533563641110676),(1700,8670825501388973662362),(1701,11363487114170745593876),(1702,9408924972110828609702),(1706,11806208975238511042597),(1708,111225344864155832655814697),(1709,1153061708514517055),(1712,1148550412104114359),(1714,1148548761762881719),(1716,1148547112294277310),(1717,8892393622247847977167),(1718,1540284404982276118),(1719,1148554809278374072),(1722,140754602934335),(1723,1540284404982276166),(1724,12618036870511374032969),(1725,59156933626832069897632843642566017079),(1726,84628017358724685541613588),(1727,186930399248469),(1733,9187325324955051458708),(1734,1148547113099509926),(1738,119860593516741),(1740,15906439365),(1741,995399983804268701),(1742,11806767423241572450336),(1744,1540282755446251587),(1745,8117526774615043907737),(1751,72846082657525255842046112),(1752,8744806156658789417129),(1753,11437846119095172792358),(1755,1153061707843117231),(1757,1153061706769375391),(1761,1013430327111753926),(1762,1121517267924459716),(1766,1148554808674230453),(1767,112162871140533),(1769,8486331036855090610326),(1771,1153058409979240617),(1775,972878685320454280),(1778,120960977551547),(1781,130870389374329168530317337),(1783,986391685037965482),(1784,8597038522895112151190),(1785,195728707903685),(1790,1657386792527847503),(1792,1747458785142210588),(1793,206716306726953),(1794,66526628192333),(1798,195720317820963),(1799,129208120156338),(1800,70125667485965818562945160),(1801,4464548965035050205204),(1803,15168364722),(1804,1153061708312879291),(1805,1148550412104114363),(1806,1148550411902787771),(1808,229254349103172),(1810,1148554808472903833),(1811,11437553318590417379366),(1812,6678523088336269287572),(1814,1148520721666203814),(1816,11363487116369903132708),(1817,2793753),(1818,1540370724899528726),(1820,126457461932231),(1821,102266125508775),(1822,131405465313438),(1824,77378373745328265700458671),(1827,4543787174429467893747834472808596),(1828,1785915),(1830,1153061708111790287),(1831,1153061708111732943),(1832,1153061708111470767),(1833,136902687924377),(1834,864795044384964757),(1838,1148554809949610209),(1845,8781695141208057634991),(1846,9187491980683735875782),(1848,139654083764327),(1849,1153061708514443471),(1850,72846082666532455566549145),(1851,4103759085442152755578015949273537178761412636),(1852,88255385108873683681992741),(1854,7969961814928219381908),(1861,1148554810352017561),(1865,6287846589754574833312759378591799),(1869,1785983),(1870,2080986),(1872,14093884489946221781047),(1873,1148554810351870127),(1874,1148547112294269115),(1876,255944016036587544484001965058831065670571072084623401),(1880,12685050021),(1881,65289853400927223747420313),(1883,121510733455532),(1888,9150593986731289845845),(1890,132507192090782),(1893,112163139592379),(1896,11806641322452408827960),(1899,1148554810352115913),(1901,1121513418693992617),(1902,1121518367436087494),(1903,136901614297225),(1906,7527140876319328665753),(1913,140203773452446),(1915,1080961229026295973),(1916,1148547112495603902),(1918,1040449724778659998),(1919,1040435979809628329),(1920,633898146676441610717519790248),(1921,9445818463005819003055),(1922,9408915964910835785879),(1932,9408879927317589729454),(1934,105015575642279),(1935,968391031027835033),(1938,1148547113099706558),(1940,671102868958674997),(1944,10920765254751643549704),(1946,9187464955237546303636),(1949,7859182273494592667801),(1951,1917055),(1952,2081002),(1954,139653010866271),(1962,2080954),(1964,1917114),(1965,1062978719843868847),(1966,1523839),(1967,918837140468826260),(1969,16108044397),(1971,76775977105064730318864568),(1974,972895731106496667),(1983,6936791021115222990996),(1993,12080971813),(1997,11437945196087818256446),(1998,999919527894007959),(2001,14832697541),(2003,140201558532279),(2008,123709890977964),(2011,544992183921860649),(2013,113262516879511),(2016,1058466322579832990),(2017,71939794188739547437023390),(2025,129208120131771),(2031,1540357530760839262),(2035,855784546461073563),(2036,990910679573217461),(2039,945855437886111892),(2047,62266690297158011813347483),(2058,1013430877136019658),(2059,959372836052836505),(2061,98967321780332),(2062,51678789104298364001248999207747379241),(2065,1040455773703495846),(2067,4685968447312595968073),(2076,5608355187295238455361),(2077,7527140881267734954138),(2081,864795044384907420),(2094,120409141239978),(2095,117661166788679),(2099,999919528095088794),(2113,1058458075168858268)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s1846902 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x12c2d785ab0141 0x17ec3598f9d0a3e 0xa4414e88a910fe 0x2fec20e870d04ee) (w 0x1c44472856d0cea 0x4052062c0c50006 0x3c4062809f0b56 0x35a41ac841d0e1a)) (q (w 0x1c4401580d90052 0x24cc02e80d70006 0x38e204fc0030e1a 0x28ec4ee852709ca) (w 0x4e401680ff01f6 0xc2b6849917a6 0xe67288038818b 0x1a469c8d270059))) (q (q (w 0x2d7c75280c50072 0x143c01980030ada 0x3f7a01cc05d013e 0x57c4e58be10ace) (w 0x2b6c6d9887f00ce 0x26644af8a79137a 0x1b0442b884f07ae 0x239445e898d050a)) (q (w 0x2de449388d31222 0x163c374850f1266 0x3a940008039018a 0x15b402e809f16be) (w 0x100407540018006 0x4001856d1266 0x27c726805d0072 0x24d402e80030ada)))) (q (q (q (w 0x68472e8f588003 0xc0008033008e 0x97a001cf410003 0x1672019c0e701ca) (w 0x1f7c40883e30f6a 0x2c5a01cc7f313da 0x17614081591356 0xafc27d8eb3014d)) (q (w 0xe5445a405b80b6 0x205c2518d770b2a 0x213c42c89ed14f2 0x4645e1406990a2) (w 0xac1eb409f80d6 0x351c01140a782e2 0x47c21c80c58622 0x3c42a840b0812))) (q (q (w 0x14ac48a40d78582 0x213c53c8e3481b3 0x39648f89350d7a 0x13b427f850300be) (w 0x3ae6b6891481cf 0x213c53c8911123e 0x13fc281805f0996 0x39e073800109da)) (q (w 0x1af4295855100d1 0x240c488891f122a 0xc147ae4069926a 0xf2c23d840681df) (w 0x59c10d819e81e3 0x35c02c8bb6823b 0x474035802d0796 0x39c160800f0be2))))) (q (q (q (q (w 0x59403780a680d7 0xb04007821b033e 0x29e07380d700d6 0xe041ba870101c9) (w 0x11940368171033e 0x29c01683c9183a 0x215406b81231456 0x17c160800f005e)) (q (w 0x2152053c06b01ce 0xb040538119005e 0x36425240a781ce 0x5e000801681af) (w 0x1af44278a7901d5 0x1cfc6b640d99222 0x244c4878ec10aa2 0x23da06cc91f01b2))) (q (q (w 0x36447a890115f2 0x377c0838123123e 0x39c02f82c1001e 0x1ac05385f9002e) (w 0x10fc11a82b480d7 0x16424b84bb1b46 0x1ae03780e700d6 0x1be2c480010b19)) (q (w 0x21444f680d71205 0x35c2a88d06814f 0x2404489890f1d82 0x51c1108ca681b3) (w 0x39e3108f5881cb 0xb04007804b0145 0x29c35e40a380d6 0x1882053c91f01b2)))) (q (q (q (w 0x3540a98f590752 0x110420340d9814e 0x7d406c84870d56 0x1bc0cf8a4b1c7a) (w 0x5c05340d9805a 0x31410d80d901d7 0xb04007804b005a 0x13b427c84ff0a06)) (q (w 0x3c09e40c58146 0x39c434740d98582 0xe54203893308d6 0x249c42b8a951092) (w 0x448189350d7a 0x3ac1018227014e 0x9341a182ec8273 0x3ac09c8ca701b2))) (q (q (w 0x13b427c84ff0a06 0x46404e80270146 0x4f6035800f0582 0xb0402a811f1785) (w 0xdac128414780d6 0x4e406c8a090462 0xb040078bc301d6 0x13e427f850300d6)) (q (w 0x31401580a309da 0x3160258147027a 0x213c53c8f450989 0x36649a89110d7a) (w 0x3141d880a70002 0x13b427c84ff0a06 0x12c04e40a78146 0xb040538107018b)))))) (q (q (q (q (q (w 0x329a053c06b001e 0xb045e1825706fa 0x14ac54640eb80d6 0x4e64818911122a) (w 0x24d435e8859102e 0x165a09ec017123e 0x27647a288170942 0x1a435e800110b2)) (q (w 0x4cc49a8903123e 0x2f0c083813d01d6 0x13fc27c84ed001e 0xb0403580a30a06) (w 0x392034c0a7007e 0x942053c0690be2 0x12c2c840e586fa 0x19e406440eb8582))) (q (q (w 0x474025809f005a 0x3c03485f10582 0x3ac1828e3b01ce 0x35422080e5033e) (w 0xb45e183cb01e2 0x13fc11a804b013e 0x3c16085f1023a 0x29c011806b00d2)) (q (w 0x27e05184f9028e 0x3c433384410d55 0x46406240a3890e 0x27c11380a3005a) (w 0x17c408e80a70046 0x3c035814700d2 0x316c7a040698582 0x27e080806e80d7)))) (q (q (q (w 0x28e5ed87a107e1 0x245448f852b1205 0x316297810e814f 0x2522064c7151469) (w 0x380206ac3b50772 0x125474e40e58c5e 0x3ae66589b881cf 0x3c624984bb005e)) (q (w 0x3ae270849301d5 0x3d042948cdf1931 0x21fc08985971d3a 0x43e2708493123e) (w 0x205c018811d91ca 0x205c087413d8f82 0x66c0a78d170f52 0x9141b381330406))) (q (q (w 0x21fc45e81130656 0x22a40188013123e 0xb0c01f813d126e 0x239427086d704ee) (w 0x4e27086d70586 0x4c3ce88170239 0xc427086d70586 0x153c01789b88027)) (q (w 0x3e8c25d40138026 0x124c00984b9021f 0xe9c78f401389c2 0x3954175411d9b9e) (w 0x594553413d83ca 0x52e01780ea828f 0x22a0a6c5f513d5 0x139c368408b9c66))))) (q (q (q (q (w 0x34fc25341558e26 0x3d540d08e9c82af 0xf1c1c78c2482cb 0x1f740a883e118c2) (w 0x1d1a0a8c0070f4a 0x2d2449b416799c6 0x244443f88e5117a 0x5c60ea8b2682d7)) (q (w 0x10fc0bac01d0a91 0x5c425d84b91b16 0x5c61198053092e 0x60640987fd15e9) (w 0x61e24680210451 0x2ea20c8c4f31985 0x3c020c9c71709fa 0x2eda0c3cb93030e))) (q (q (w 0x13945194197879a 0x16fc32e829e8333 0x67674e8f411d6e 0x21c3b18a3d04cd) (w 0x13dc03288f3000e 0x1c5462686d11222 0x224402988a90592 0x9dc43f803f117a)) (q (w 0x5ac6ad80a2810f 0x22f427986cd123e 0x28e48888e510fe 0x291c0b58713123d) (w 0x28e051819f972e 0x5544e78b970025 0xfc01780a309c2 0x21c15e88a9031e)))) (q (q (q (w 0x179c0cf40138bce 0x284c18e89888147 0x245469d88030f56 0x1b3448f816b0002) (w 0x21fc48880a309e6 0x28e45e818f04ee 0x2e5c25c819d1ea9 0x28c24984e10026)) (q (w 0xf3403540a38bce 0x4c25d843f0756 0x5ac27086d70926 0xbcc0b84013923e) (w 0x9743d287bd06ca 0xa0c49b832b1eba 0x1384472887f0226 0x22440ac891f02d6))) (q (q (w 0x3cc2035c927117a 0x17cc39c88f3000e 0x9b413586d70f4e 0x56403588a90592) (w 0x22f447289371122 0x247c0b584e110fe 0xdc238406b924e 0x15fc2bd8035005a)) (q (w 0xd6a0aac4d109ae 0x417412081af145e 0x1b6c1798915125e 0x1e943de8bf30dba) (w 0x21fc49b832b061a 0x22a448f816b1eaa 0x30a20b8c8e5117a 0x55467684630792))))))) (q (q (q (q (q (q (w 0x15fc0a941558926 0x7440cd419d945e 0x3ac6f983e90046 0x17c25d8f3509ae) (w 0x1e941218391007e 0xd943de88210f32 0x55417981d31d62 0x239413c832b033a)) (q (w 0x124c2e588bd1152 0x5c40a78e9d1e82 0x21fc0b581131eaa 0x3ae472891f126e) (w 0x343c36b85f50e41 0x1c82075c0eb058e 0x17bc16386d10146 0x28e07589271a7a))) (q (q (w 0x28c15e814d1ecd 0x11dc2ae81508147 0x31b43de88f30aca 0x247c49987211962) (w 0x239443f89370656 0x3ae2e588910982 0x32d400980870971 0x28c03580eb0bce)) (q (w 0x247c0b588bd0926 0x20e41b4401382ca 0xd9a035cac70f8a 0x322043c7a50f7a) (w 0x154457f40a389ee 0x3ae2958c528193 0xb20a6c1130b39 0x1c2c69c8e4f1b76)))) (q (q (q (w 0x55629587ee82a3 0x2cfc0b8cc1d0a0d 0x66e27083cd0bda 0x676107829902ed) (w 0xf4a0cfc2a704a1 0xd6a0d1c4d509d6 0x15dc72641ab8056 0x38ec31241b1805a)) (q (w 0xd5c14b802c8367 0x3adc6d141b586aa 0x6fe0e3822a8373 0x36da0c1c2230305) (w 0x1c2c4eb41c18e22 0x7162df8ccc8387 0x11b20e3c1690bd6 0x18720e5c12309fe))) (q (q (w 0x124c28541cd8862 0x2df20e8c4bf097a 0x1fc46bf41d58206 0x19bc0d98d8c83b7) (w 0x75c0a441b38b7e 0xb40b6902283af 0x7862a0804683bf 0xd6a0a6c4770299)) (q (w 0x7ce17782e901f6 0x288a0fdc34b1a91 0x117431241fd8552 0x1b3426a84d90d66) (w 0xb42c286751c9e 0xbbc0f980fb006a 0x1b3426a40fb85d2 0xa41ad85851c9e))))) (q (q (q (q (w 0x40c0d181d483e7 0xc417581f3005a 0x32b412a849b005e 0x5fc11982a701f6) (w 0x3ec090824e81f7 0xc423840fb8466 0x107c60f41218466 0x5240eb847d0042)) (q (w 0x107a0bfc02b09ae 0x68e30f8625086e 0x107a0eac6b30932 0x13840108c1f0342) (w 0x7540bf814903ae 0xd4090825504a2 0x11c4174834b03fe 0x486119802b035e))) (q (q (w 0x48407d85bf1c2d 0xe6c3a440fb8466 0x13ac3cf41218e52 0x68601481aa82ff) (w 0x6ae32485a70d15 0xb20eac23b08e1 0x7c411541f38af2 0x1ba101c387071a)) (q (w 0x1bf4510820588ce 0x15dc0f942078dfe 0x8466a2827483e7 0x8560b8849b09a1) (w 0x393c7288b810059 0x8762bb802c8433 0x88609184ff0b79 0x87654e8d270439)))) (q (q (q (w 0x88e09187190719 0xb22113c70b1c31 0x13647828ef300e6 0xf3439086f30dae) (w 0x8a62758c6d0bda 0x26ca115c2bd04a1 0x8b6016806f0cda 0x50479883db0b91)) (q (w 0x1e8c51c815915b2 0x8be3d389990e72 0x2ab211ec04513e5 0x1ba11fc3bb14da) (w 0x34145af8103181a 0x1f8444c42418b7e 0x2d8c4694243884a 0x22f4454891f1206))) (q (q (w 0x23ca122c8e510fe 0x239443f891f029a 0x2acc481414d9266 0x1614739424790fe) (w 0x226414c8882849b 0xa4c147888884ab 0x1954437425584aa 0x261212ac25510ea)) (q (w 0x1e0c37e895f063a 0x5044d681770c82 0x506107815904f2 0x2cda131c6e1125d) (w 0x26e10786290136 0x98a0c0c1810b35 0xb1c69e42658006 0xa3c457426789f6)))))) (q (q (q (q (q (w 0x90e1218871112a 0x1c820b5c16b123d 0x3262134c6d70586 0x3ca136c5390ad2) (w 0x8e403a40f380b2 0x250c1e78c490206 0x126c159854709de 0x29345a6822880eb)) (q (w 0xcfc1c342298bda 0x1d7c3cb820884f3 0x47467a4297851a 0x9ec625411d8466) (w 0x32ac6cc861c84f7 0x15c2a084b88537 0xa7e3208a7280af 0xf12151c1f11ded))) (q (q (w 0x45422487710fa2 0x128c2cb85951b42 0x2f443784115898a 0x1f8c0d942a98666) (w 0x139454741b38b7e 0x244481388f28557 0xe1a15ac647123e 0x7ca151c38d0546)) (q (w 0x1c2437f86fd0cee 0xd4c1a881b08583 0x23920d8c7090582 0x44c43f417b82f6) (w 0x802089c91f11ca 0xcb449b42c1835e 0x247c2a889108587 0x394410e42cb922a)))) (q (q (q (w 0x1bc08b421d8e22 0x2c3a08bc02b004e 0x8dc0fd42cd8cde 0xb4624d8b5a83f7) (w 0x15a0dcc4950371 0x2d41b84057892a 0x6ce33781b285ab 0x24ca15ac2b5126d)) (q (w 0x129216bc91f08ee 0x1384037408b8116 0xfc01e42d99ade 0x15d4039819885bf) (w 0x16942498e6c80e7 0x17b41e68215032e 0x28ac0088c6d163a 0x211456f419789d6))) (q (q (w 0xe84318820d1c42 0x83653c81448333 0x1b5a172ca6b1c09 0x14ac5b942ed89f6) (w 0xbe63838dd685ef 0x2c0a17dc4f71861 0x13cc50842998532 0x90652882408603)) (q (w 0x3a2181c2b31009 0x3a63248685089a 0xce45118035129d 0x199470c42a18542) (w 0x7cc380430b8e1e 0xc4e1128022861b 0x178a18bc9ed01ad 0xb20b4c5eb02d2))))) (q (q (q (q (w 0x1bea18cc5710aea 0xc863868b8903e6 0x2d92192c27b0f45 0x125c5b5432b820a) (w 0x17bc52a432d8b7e 0x1b940d888d2865f 0xd440f941b184ca 0x2452199c6fd0df6)) (q (w 0x3eea0d8c0010362 0x27bc448434183fe 0xd0e47288bd124e 0x1d421a2c65f04c9) (w 0x8ec17443558c96 0xab429c804686af 0x139c0d88e9d0ad2 0xbc1d584ba808f))) (q (q (w 0x52c2ec8ce8855b 0x33121accc4d0926 0x31341ac849309ce 0x370c0d88e9c86b3) (w 0x28ec74e435986b2 0x139c0d88cbf005e 0x150c15689b886b7 0x139c1ac835b0b3e)) (q (w 0x7cc61943598926 0x1bf41a88a2686b7 0x8c40cf43638df6 0x6ec0f1872a833f) (w 0x264a0ddc68b0d22 0x117c01641e38172 0x11c4290852506cf 0x2e845b041e383c6)))) (q (q (q (w 0x7ec2928cfd005a 0x12545b5875d0176 0xdb6738892686d7 0x1b5a1b8c0011ea9) (w 0x3ca195c4f30656 0x16e15f84fb00b6 0x2e0a079c2b91805 0x43e24984e1021e)) (q (w 0x135438280ff0211 0xbb2084c5dd079e 0xacc1764373858a 0x194141816686eb) (w 0xdde025803c82cf 0x30f444881b51dfd 0x129401f819f05e6 0x206c45487f10e7a))) (q (q (w 0x29c09c8d091026 0xc0c43f82cb1206 0x8e45cf419f923e 0x30f20dac1b50562) (w 0x9ec414437985e6 0x188c230841e86f7 0xab426b437d8c3e 0x3c2156c49309c2)) (q (w 0x2ff2078c4e116ce 0xdaa1bfc065050e 0x2aa21c0c9550a7e 0xe3629c80b90ade) (w 0xe5e24e80db0079 0xe661e28c3f0749 0x263a1cfc5eb002d 0x742a543a18172)))))))) (q (q (q (q (q (q (q (w 0x32cc781401d8042 0x1c6409182230716 0xd1c0f9421f843e 0x135a111c6fd0df6) (w 0x2bc011438b928a 0x2e24335835a8747 0x321adc70d0642 0x2d2c12243a58e8a)) (q (w 0x4244cb8a2f09de 0x126c5138efd1e4a 0x16fc33785dd0362 0x21fc06489108213) (w 0x247c48a88e5117a 0xea62a88bca848b 0x22f4032828317f9 0x21fc48888e50596))) (q (q (w 0x53c05b81090002 0x285c2df832f0bbe 0xeae0d885ef0cde 0xb2c4818d3f12ed) (w 0x17741d880a71222 0x201400085bf0cde 0xcbc08482670362 0xb1c05b8a170b7e)) (q (w 0x2de1d585ef0cde 0xf2084ce4911a5 0x46a058c49d0162 0x3904513411b8aea) (w 0xcbe18282330b26 0x22421d5c7030059 0x87c18c43ad80d2 0x7ba10fc48b1cea)))) (q (q (q (w 0x15c4242802d0622 0xadc2db811b0442 0x74101411b8246 0xeb414488bc803b) (w 0x121429d85b483df 0x88611a8f3a8407 0xcec5d881ed0705 0xcec0d78bb08513)) (q (w 0x24dc36f88d3060a 0x15ac2b7802d0006 0xc441448f548007 0xadc09184ff0406) (w 0x8cc1d043198006 0xbba19dc3111eaa 0x95c0508cad006a 0x2bdc48143ad8466))) (q (q (w 0xadc1d6803f0767 0xb423f85b50a52 0x13d410183110676 0x13fc18c806903de) (w 0x3a747aa81230006 0x272406081148007 0x36842cb8a83041a 0x2bdc7a288911222)) (q (w 0x21444f6891f0946 0x216440b884f14f2 0xa22060c35d0d82 0x111c5ce802d020e) (w 0x11e208ac2330742 0x1d1c2cd813f16e2 0x4543a98c8b0fce 0x14c4299820d0552))))) (q (q (q (q (w 0x247c7ae8f451122 0x214451c80c11222 0x213c53c895f13ca 0xd743608859102e) (w 0x24dc077890307b2 0x7bc03482b70102 0xe74e8003117a 0xc0dc830f0441)) (q (w 0x2a4413140039d3a 0x12fc3598cb3086a 0x88418883a70976 0x16480b823504a6) (w 0x30600082b709f2 0x1c44084830504f1 0x3be00082b70246 0x6fa08ac0010595))) (q (q (w 0x165c48f41b983da 0xba40dc8383020e 0x234c1828233067e 0x40538e49022a) (w 0x41e3608859102e 0xe14112804b1329 0x1c3c15b8305067e 0xadc07781070212)) (q (w 0xc060800100d2 0x13b4268400383de 0x2ec23840c18932 0xc141e4802d01df) (w 0xc1407741078466 0x2bb406040ef8466 0x30608c810701de 0x8d426c808d04a1)))) (q (q (q (w 0x3041b840ef89da 0x12c73e40c18006 0x3d541d08106822b 0x41e0008003046a) (w 0x3040dcc2b70229 0x382060c00309da 0x85c01180551eda 0x3a7451383470706)) (q (w 0xe0a070c545056e 0x93c77281cf16aa 0x38411a84d900be 0xadc35f884f12be) (w 0x1d5c27688bd03de 0x6e2070c0c10006 0x135a0dcc00309da 0x3ba046c257011a))) (q (q (w 0x30474e40ef965e 0x17c5dc8200837f 0x13b404684d70392 0x257c5978217056e) (w 0x1c3c37986bf109e 0x289c10b8347070a 0x8c03482b70d76 0xf241d5408d823e)) (q (w 0x6fc04684d101de 0xadc35d81b90232 0x13b445e81ef00d2 0x319c382408d8006) (w 0x10340488383042e 0x1c0c1a383af091e 0x2cc26a83c9005a 0x1d5c03482b709a2)))))) (q (q (q (q (q (w 0x1544ca40b389da 0xadc1c182170046 0x3be513834700d2 0x13b426b809102e1) (w 0x3fbc04b8e108373 0x133c11a8427017a 0xe14387848f0372 0x3bc08f8023042e)) (q (w 0x16145138587068e 0x13b43ab82b70166 0x154189871a812f 0x40c05083870706) (w 0xadc2c584cf0232 0x13b435d83c906c2 0xc060808d012e 0x10241ca89da80ab))) (q (q (w 0x944127808f0266 0x7bc15b823509b2 0x154001808d09da 0x2ce02a80e08143) (w 0x162c60e809109ad 0x15405080b30232 0xc276808d012e 0x156001849b0182)) (q (w 0x15401080690291 0x42202ac2b715aa 0x1560608055060a 0x1a415b801d0235) (w 0x7609184ed0eae 0x7600e87111d39 0x48c276821f1b5d 0x424182801c811b)))) (q (q (q (w 0xadc0018055011a 0x273418a9014803b 0x93c04782a30812 0xc4408384d304a2) (w 0x15a400b8203046a 0x1d5c03486bb003a 0x154046812309da 0x1bea00ec2b70006)) (q (w 0x6fc2b987111de6 0xc02a801d00e6 0x762fb84028007 0xbc402ac0fd0409) (w 0x166443f40738dfa 0x236448891111e6 0x173a047c95f1309 0x8a048cb0b19e2))) (q (q (w 0xbac0f2841b072e 0x40c16a40978172 0x28624a80290612 0x40415d80971919) (w 0x28411d84950206 0x13426a816a8143 0x3fc24a803d095e 0x79419e8001069a)) (q (w 0x2aa41c6823b20ce 0x40ea050c0b90142 0x111401140b3835a 0x1c4c5cb8012817b) (w 0x2cc469d40c18da2 0x3f9c52940e180ca 0x840ba40ef869e 0x41e2c28d108043))))) (q (q (q (q (w 0x26cc0c384591e01 0x326c15641198e0e 0x1ec6e9411b887e 0x118c0d9407b8472) (w 0x9c037411f88be 0x8cc69241238056 0x5d625b8aac8293 0x3a8c1248101177d)) (q (w 0x23c3dc4187869e 0x992047c2831962 0x1d241aa41b9816e 0x73e16382ec8393) (w 0x89a0a5c14b1705 0x282c2c9832f00aa 0x15615c870b0362 0xb620d9c45f0365))) (q (q (w 0x17fc6828349023e 0xae46e6805509ee 0x15668a870b01e6 0x1d4a08fc29513f1) (w 0xac43a088bd0f8a 0x1fdc093800d0e7a 0xb2c2a985550116 0x240c684804519de)) (q (w 0x247c0008915014e 0xa3c0b983d90362 0x1160ed8812801b 0xec46c68f1d1e49) (w 0x1f7c55c83dd125e 0x35fc69f87f31316 0x1654488854f00ea 0x24540b9804515de)))) (q (q (q (w 0x4053893305ae 0x23cc0d8891f1206 0x1140dc8890808b 0x1d62498b3a808b) (w 0xec403a82cb019d 0x20040a788d30bca 0x1e1c3cc87fd1a1a 0x24bc2df828d108e)) (q (w 0x1d6499891f0136 0x218a045c4970969 0x421a8549092e 0x189c166808b0362) (w 0x19bc14d807516de 0x3e4c04d892f0b7e 0x224400a805b1152 0x4022826709f6))) (q (q (w 0x24cc1ae88f305ae 0x72200ac1b1123e 0x22a449381f919ee 0xf84622800500b6) (w 0x28e43ef89991026 0x42c3fd87ff0ffa 0x417c0ba8d790222 0x448a82cb1222)) (q (w 0x6c448f835d05ae 0x23cc4998015124e 0x114026810e808b 0x21246ac8038808b) (w 0x208c0cc87f30c5e 0xe64798d7f1a7e 0x11448180a705ae 0x6c448f89330002))))))) (q (q (q (q (q (q (w 0x2044074405b91e6 0x208c0cc89ed0c5e 0x29c481805b1afe 0x400a8927008a) (w 0x24cc47981b1123e 0x316417b8910802b 0x6c448f870b1266 0x2394712890311e6)) (q (w 0x1160008915002a 0x341411381b30801 0x24bc1d88d150cde 0x262c3ef8ab916ae) (w 0x1144938d7f0fe6 0x1c2c71280a71206 0x247c000801511ca 0x5649988f30362))) (q (q (w 0x318449780b71121 0x1fcc4c587df1572 0x29c4818d7f1a7e 0x6c443f82d70002) (w 0x11649988f3002a 0x22a47c9829302f1 0xa64472405b9122 0x36340a7805b00aa)) (q (w 0x1ce43ef83e10762 0x1c49981b105ae 0x902003c0b71122 0x20540a6870b044e) (w 0x23cc0d8866f000e 0x994022801510fe 0x37141654007924e 0x2dc33785650536)))) (q (q (q (w 0x24cc0d880010b7e 0x14a44938045002a 0x4243378227000e 0x1e000892704c6) (w 0xb2c4888b291681 0x6c43858151067e 0x116000810904c6 0x247c16581751221)) (q (w 0xd401b8d4080ab 0xec476e84d7144e 0x1384249882b0b9e 0x5542cd89031026) (w 0x40848263122a 0x20ac5228edc80b7 0x53401c88131206 0x245402d854f0a22))) (q (q (w 0x114089805511ca 0x247c00a80071266 0x40d888f305ae 0x97c62889028073) (w 0xa0c3f887a51afe 0x53418e88bd1026 0x153c2888bbd1aca 0x1544728109122a)) (q (w 0x21fc00380450226 0x6c447982d7002a 0x16e01c86410002 0x22f402f828304bd) (w 0x2ef46b289b9063a 0x10d42a440758c82 0x1bdc0d78d9b0c42 0x846078075144e))))) (q (q (q (q (w 0x240c409814b0f4a 0xd8c02d81550b36 0x44c02a80390c82 0x98c084804511ca) (w 0x21fc16b8001122a 0x24cc47981b1123e 0x1e00a80070b96 0x1c1c00083630211)) (q (w 0x560038345000e 0x22f44d981870211 0x8fc41681590c82 0x179c448892720be) (w 0xb2c00387070bea 0x23cc00a89110002 0x48c08c40218362 0xe60d8866507f2))) (q (q (w 0x417c6158ad91179 0x5400387071122 0x3a8c14f8118808b 0x1ffc4cc804502f6) (w 0x1c01c89271fbe 0x5448880010596 0xe601081b111e6 0xff4162808d1179)) (q (w 0x1c38389270da6 0xdbc5f34045802a 0xfe4509862b0802 0x1c3838039008a) (w 0x1160dc80398042 0x1eac3208b2b1f35 0xbe4401882d058e 0x249c7ef905f0da6)))) (q (q (q (w 0x8401c8063008a 0x416580070e0e 0x1e0d880151222 0x84200ac0011c91) (w 0x119c3068617013e 0x2ac37e820700e6 0x54469834f046e 0x17b42f985f90362)) (q (w 0x8641324015800e 0x30f465d4015802a 0x1ce43dd875302fa 0x19c43cd8a3d0646) (w 0x83c16982f51002 0x2244454828d1f26 0x17e403d402191ca 0x5436580070bda))) (q (q (w 0x45c0b78e2c8073 0x1b2c2fc81090362 0x17b401c8001002a 0x21fa00ac265000e) (w 0x22f40ac850306fe 0x22442f68927002a 0x21fa01cc0070bf2 0x2da453382c501c2)) (q (w 0x54416589110072 0x247c00089150e16 0x5445e81590362 0x17e444885ed124e) (w 0x8240b34039800e 0x200c23787390f56 0x60429784290ffe 0x21fc08982451a76)))))) (q (q (q (q (q (w 0xa040ac891f008b 0xb2c44888bd11ca 0x50445440559222 0x24540d88055057e) (w 0x17b449389330002 0x22f401c88e50be6 0x1c2fc8891002a 0x19041b1405b8d96)) (q (w 0x22a47c98aeb00ba 0x239410788bd124e 0x36ca031c8911266 0x1bf41b1831d010e) (w 0x289c6ba407391ca 0x44c0398677011e 0x16c0318a8510fe 0x5640d8891f0d96))) (q (q (w 0x24cc10785ed124e 0xe447282810be6 0x17e44488015117a 0xde407d405b800e) (w 0x20c44698f930e7a 0x249c58b834300ba 0x2244472820f117a 0xbc1c5406390fe)) (q (w 0x1ef424d883d1056 0x3ec11982f306d2 0x36cc18f8086805f 0x1ce47288bd11a6) (w 0x1e14481849304f5 0x22a47c9819d01d6 0x21fc0898073005e 0x6c448f8001122a)))) (q (q (q (w 0x83c2f6892702b2 0x239414085f31266 0x224400a88bd0072 0x1c275805b0bf2) (w 0xbfc1c78ab4805f 0x38c42ea8ac70c5e 0x28f44df87bf1642 0x1e0c39c81bd1472)) (q (w 0xb4c14b86490f0a 0x3e4c575805d1a1a 0x249c0ac891f1152 0x23941408933041e) (w 0x452039c891117a 0x1d64cb82330912 0x564469901d1b65 0x1ee45e88e50502))) (q (q (w 0x170c09989ed0159 0x2c5c413805d1052 0x1d405389030c82 0x1cc03d8233023a) (w 0x247c00084eb005e 0x22f42f689270362 0xe4472820f002a 0x17e444885f31266)) (q (w 0x1d4a017c05b000e 0x1a3c3a0832708de 0x211c3e380c3158e 0x20ac3ad878b0e7a) (w 0x83c58b882f1062 0x1cf4754405d8502 0x20bc418875b0f16 0xc5c3c240758502))))) (q (q (q (q (w 0xfc02c8b031206 0x1d4c3a0883d0016 0x83c0ac83d9158e 0x8cc040805b0502) (w 0x174325864900f6 0xbc165891100e6 0x22f401c88e50002 0x247c2fc8891002a)) (q (w 0x249c2f989330362 0x2022005c0070bda 0x1ff468687c7026e 0xefc00587bd0f0e) (w 0x192432580750baa 0x56448f807300ba 0x24cc10785ed124e 0xe447282810be6))) (q (q (w 0x17e44488015117a 0x24440d882cb000e 0x24440228001005e 0x2394140802f0596) (w 0x247c00089150072 0x5642f989330362 0x17b44938015117a 0x99400385f91122)) (q (w 0x239407988a88017 0x448a80c91306 0x5600581b1123e 0x2392017cc6b000d) (w 0x2b744548d090386 0xbc43f8015117a 0x29c48182cb1222 0x247c00082fb18da)))) (q (q (q (w 0xbe00580070362 0x16fc3378a890339 0x1e1c44882651f26 0x165c1228813036a) (w 0x1c1c499800b000e 0xbc385811311ca 0x247c43f80010596 0x383c13240398362)) (q (w 0xec41d488bd0472 0x24542ef85dd029e 0x2c0d8891f0002 0x9942df866f1152) (w 0x44888039014e 0x4201cc87f0362 0x3c640cd86f3018e 0xf3438381b11dba))) (q (q (w 0x340498228808b 0x22a401c84eb008a 0x1c1c499800b000e 0x6c4089887f11ca) (w 0x91201cc02f0e16 0x24cc00080a7033e 0x65c385811311ca 0x2c01787070072)) (q (w 0x3d7a022c1b1000e 0xfc18e82f3010a 0x35f46588c3d074e 0x11ac3b4873d081a) (w 0x34469d81811006 0x8d45318277117a 0x13dc40588910022 0xb2c488804503ee))))))))) (q (q (q (q (q (q (q (q (w 0x21fc0898039032e 0x6c448f8001122a 0x1c1c499800b000e 0xbe017870b11ca) (w 0xf2c0d181f502d9 0x16fc33785df0bba 0x394c13280398002 0x1c017800b0606)) (q (w 0x15840218128805f 0x1fc43fe884901ae 0xf0457d8813102a 0x20b4053890310fe) (w 0x247c48a84f70a06 0x6c400082cb000e 0x11601789271222 0x1c2348a63025d))) (q (q (w 0x11202cc00b0386 0x24cc003805909d6 0x11600581c311ca 0x53c0bb89a90ba5) (w 0xec4267823904ea 0x41c7d3850705a2 0x3b7c13b84eb0362 0x8f412340599636)) (q (w 0x83c02c80a71206 0x21fc44888a91f26 0x9dc15982b1054e 0x1c0d880011636) (w 0x70c47289271266 0x31f202cc00b005e 0x10c55a405b8a06 0x1ff441580d70ac2)))) (q (q (q (w 0xefc57d88130fe2 0x29c481882d0782 0x17648882cb123e 0x3be418e834f0ce1) (w 0x9541d8850702e2 0x3b6c4168a630022 0x16c43f805d09ee 0x18bc02c82cb1222)) (q (w 0x70c47280450c62 0x1c0d88001122a 0x249c49982650016 0xe940444045805e) (w 0x22a4121811319ee 0x6c429a81f70e16 0x2244040800707b2 0x29c00a890280b3))) (q (q (w 0x2c5c062805900bb 0x26643b4881318be 0x200c3fe8a391092 0x34ec03287fb0ffe) (w 0x448a82cb1222 0xbc49381b1123e 0x257c56d4075917a 0x350404488d30ec2)) (q (w 0x17c01a8037000a 0x27c44e38215144e 0x162002c4eb0362 0x166c60d80611912) (w 0x247c0008915018a 0x1d2201bc8bd0362 0x5fc4a3805f0082 0x317c2a785530aaa))))) (q (q (q (q (w 0x211c67b87c5006e 0x28e43b388170e7a 0x20a441788311056 0x245400283b103f2) (w 0x5cc13b88bd0002 0x2c6c15e88a9001a 0x247c03188e50016 0x544089802f000e)) (q (w 0x1d404081b104ca 0x2e0a002c933008a 0xc405781d30a92 0xafc039403785d2) (w 0x394c36886d70e16 0x1443f80418a06 0x2c00381b1008a 0x6c40204005805e))) (q (q (w 0x106017800b000e 0x17541798deb1061 0x85403d83b101f6 0x4402a82c902b2) (w 0x247c00089151122 0x24cc13280070362 0x10443f8927117a 0x1b4438588e50dae)) (q (w 0x3502022c02f0016 0xb41a881af006e 0x408389970476 0x1cf403540378362) (w 0x14bc0c088030d12 0xb2c48882451a76 0x239443f88bd123e 0xdc08440558226)))) (q (q (q (w 0x27ac454800d00aa 0x9dc4728113008a 0x6c436886d70e16 0x2c0038001122a) (w 0x24cc002864104ca 0x2442006c04110fe 0x13ac27b82cb00ba 0x22f4020887f001a)) (q (w 0x3600381b10002 0x20340418d9d0455 0x1584623803f0086 0x8c406b8c23098e) (w 0x22a43f887fd0e7a 0x4e468488131036 0x1432480a71206 0x70c08988e51266))) (q (q (w 0x249c00089150596 0x3402d887f1222 0x247c003800b005e 0xf5c0b840378362) (w 0x844698d65183a 0x13dc76d8a630022 0xf640d8891f006e 0x1432586490c82)) (q (w 0x16c0e189271266 0x1c005802f001a 0x82c20f86208023 0x350466d80af03a6) (w 0x35945138c1d035e 0xa9c01088d3046e 0x2c6c27582b11dbe 0x192c00681c30022)))))) (q (q (q (q (q (w 0x24cc00286410c92 0xf640d8891f0002 0xbc493800b000e 0xbe4780400584ca) (w 0x8b445e84810386 0x24440918103002a 0x21fc05389030596 0x2e1c53f865f0dfa)) (q (w 0x143838e8b1dae 0x1c0d8800104ca 0xad449940058016 0x9ac1388e9c800f) (w 0xb0c34186711e82 0x34640b6400b800a 0x15c13281c517ae 0x2a8446986dd122a))) (q (q (w 0xdcc13b800b1266 0xafc27d8005126e 0xc944c2400b85da 0x245424a800b124e) (w 0xb0c44889370dba 0x13ec13b800506e6 0x22f417682bf1152 0x3d047e98f5c8017)) (q (w 0x140738005126e 0x17cc11788f2801b 0x24dc454826b1c4e 0x22f44938159000a) (w 0x2c63d88e51122 0x9ec454400b801a 0x20a474e84950032 0x30b438a893314ae)))) (q (q (q (w 0x3449381590016 0x13ec0028937117a 0xe0448a400b9122 0x1449b86dd1e82) (w 0x4600580051eaa 0x24dc7ae832d04c9 0x3a7200ac00b000a 0x3a7200cc0050032)) (q (w 0x16e42824021800a 0xdd427d85f3005f 0xde0058021092a 0xdb409786270655) (w 0x6401080370e42 0xacc61a8011002a 0x2d92005c0050016 0x394c74e832b1b32))) (q (q (w 0x46002800b058e 0x1c249802f0041 0x99c2fa89270022 0x13ec0058e53039e) (w 0x153c614400b800a 0x296441788170b2a 0x14a429f82ad0762 0x24cc23b89370296)) (q (w 0x249c2c7800709c2 0x3d8a003c00507b2 0xe545bb84f319c2 0x247c1ac8b6520be) (w 0x141b683d9000e 0x21a47504007924e 0x27f47cd854f0f4a 0x239416188bd04da))))) (q (q (q (q (w 0x7dc0c98edb0062 0x6440058005126e 0x1b7c1b581bc8023 0x14e40c880531eaa) (w 0x23cc0088b65072a 0x141b68937000e 0x27a41538392802b 0x18e4082832b0602)) (q (w 0xdb45b28011002a 0x1449b800711e6 0x8cc02984328023 0x20c43d5833111a6) (w 0x4c1438159162e 0x2c43f8c47117a 0x23cc27b892706da 0x440028937000e))) (q (q (w 0xdec58b40159122 0x1ef400d89108033 0xbcc0168c3d1436 0x2ec6f788e503f6) (w 0x3adc29f81ad12aa 0x21fc24f893706d6 0x28449380050016 0x6445e8265046e)) (q (w 0x544548f931eaa 0x24cc493836d1122 0x1c47984f7092a 0x56008891f000a) (w 0x5429a85f904d1 0x1c47984f70022 0x1e0028e9d000a 0x1b7c4978fd311a5)))) (q (q (q (w 0x1449b80070db6 0x1e0028e9d092a 0x2ec31081fb1f81 0x3adc7628bd7035a) (w 0x3a6c1b580a103c2 0x1c49b82651eba 0x5aa008c00d000a 0x63c2fa80c109e6)) (q (w 0x44003800b000a 0x542cc8890802b 0x249c005887f1222 0x5600888bd001a) (w 0x1c54078811b0da1 0x17cc060401989c2 0x1c00584f70146 0x64009401b8022))) (q (q (w 0x5427080470296 0x34008801b11e6 0x1e002800b000e 0x2e48180a7130d) (w 0x16002800702c9 0x289a003c0b505d5 0xcc1b2400d8cee 0x1cf4427895f0652)) (q (w 0x2e245bf401190b6 0x9419b4013849a 0x6624b8fe8802b 0x69a00dc49b09b5) (w 0x21244c88dfd1736 0x864278a7910ae 0xb2017c1f30e45 0x70469382230cf2))))))) (q (q (q (q (q (q (w 0x10f40e640338e22 0xb420c83a2806f 0x1060d781ad016a 0x7fc021c1031765) (w 0x11e841837c808b 0xd611b803505e1 0x129c2158c630e8d 0x3c9202ac4a51a96)) (q (w 0x1ad442e4057867e 0x3b2c0d6804505de 0x107429f8eb70a4e 0x16624a8389031a) (w 0x107c6ca84350979 0x110c21a862080b7 0x186090894680bb 0x18e000835b0211))) (q (q (w 0x4c2035c66502d1 0x1d4c392815b034a 0x32e423c8acf0fce 0x1ac4938aad077e) (w 0x2e746bb859b0762 0x29e440b873d0ac2 0x216442d852f0a5a 0xb2c3608b05109e)) (q (w 0x2454031891f0226 0x239414e89110002 0x1449a868310fe 0x6bc1a580cc80c7) (w 0xf404c850880d7 0xec482f801d080e 0x76002849d073e 0x26640a78ac90c39)))) (q (q (q (w 0x9dc3ff82731872 0x10ec00e8a83098a 0x32345eb8023087e 0x127404b83971222) (w 0x153c2b7810115da 0x2e40a982eb03ca 0x24d4013834d0142 0x140e38927046e)) (q (w 0x1d600280d880e7 0x1c7c06e8bd70d4d 0x8dc1cf81fd007a 0x1474e849d1eaa) (w 0x120453c84c700be 0x1d435e905f109e 0x24d40e389271e8a 0x2ec0c680f51222))) (q (q (w 0x1cc762806b005a 0x1ee0028f551d3a 0x2ec03d856b0a4d 0x1ac016841d093a) (w 0x3a747aa80731d8a 0x37424e803c80e7 0x24dc79f818d059e 0x1a4479407b9d3a)) (q (w 0x9fc51c88a91562 0x1fc5d3873b0ff6 0x132403d8a2900be 0x37c31389030476) (w 0xb3c6b588ed109a 0xa42a78911031a 0x1074293856b123e 0x3d5401580f5093a))))) (q (q (q (q (w 0x1cc45e8e9d126a 0x1a600289371e7e 0xf40268aa50039 0x131c57a805f10fe) (w 0x1d435e884f14f2 0x1a435a85bf124e 0x24440c68073117a 0x149c2b584590a9e)) (q (w 0x3a7407a849d083a 0x24d449b8f3f1eaa 0x14c454401d800a 0xfc252811f1206) (w 0x1449a86b5007a 0xb9409f8cb880d3 0x189c4818ae51562 0xb3c6b5884d017e))) (q (q (w 0x131c2ca805f00d2 0x28e44f68a79102e 0x1af4428884f10b2 0x22442a7856b123e) (w 0x7429389110a52 0x198420e80f5031a 0x3cfc3418935088e 0x3a7424e8f55126e)) (q (w 0x8ec01e401d800a 0x22a414889c480d3 0xbcc7658dcf11ca 0x8ec01e81e3007e) (w 0x3d5449a85250836 0x1ce002849d0002 0x240c49a803f1525 0x1a47aa4075800a)))) (q (q (q (w 0x240a034c49d0002 0xfc29489351526 0x14fc059407b800a 0x1a202cceb700b2) (w 0x3d54039805900f6 0x9fc39d40698002 0x2bb40368911117a 0x267c293887f0a9e)) (q (w 0x22a417981af086a 0x253c17582f1112e 0x8ec02f849d126a 0x1ce00280011eaa) (w 0x1cdc45481bf11e5 0x15ac39d891f04fe 0x149c48889330a9e 0x286c00e88bd00fe))) (q (q (w 0xe2419c833d083a 0x3d5449a852900e6 0x240c02f849d0002 0x8ec44b4073800a) (w 0x63429283890836 0x164039407b893a 0x47aa806900f6 0x11c400e802c80b3)) (q (w 0x1a67aa80df01a6 0x1aa435585ad0e3d 0x3464229801703e2 0x16400e802d035e) (w 0x8ec0348bd70176 0x7600280011eaa 0x4405280d511e5 0xdb400b813b0306)))))) (q (q (q (q (q (w 0x9ac36089ff124e 0xa1468c88a92086 0x32cc6e78a4b03e2 0x17417888bd05e6) (w 0x7740d781fb03aa 0x3d5411d8935005a 0x1644728001003a 0x13403a4011800a)) (q (w 0x131c4ea88bc802f 0x5c01e805f00da 0x15ac48f8b0510fe 0x286c29389110a9e) (w 0x1644728011083a 0x8ec2948935093a 0x4600280011eaa 0x286c0368f452071))) (q (q (w 0x1cc01681a111ca 0x11c4264891f0162 0x37c29e80dd0a82 0x14a449a8011003e) (w 0x140008f550476 0x460008f550176 0x188c35980430a4d 0x79417781ff03b2)) (q (w 0x1d401e4017835a 0x6bc576809f003b 0x3ec475b804505e2 0x119c24e8de50a52) (w 0x47aa823b002e 0x14a400e401787fe 0xb4050849d0a42 0xbc47ad8341008a)))) (q (q (q (w 0x107430a86190c16 0x47aa823b002e 0x24d41798f28802f 0xe4200ec0051152) (w 0x127401e805f1406 0x24d40008f550476 0xb0c45e801d000a 0x7e47288a90002)) (q (w 0x1dc01680110319 0x47aa801703f6 0xb6c1a68fc28087 0xf406d813d0416) (w 0x7c0fd849d0086 0x5c0008f550476 0x2bdc08082de803f 0x127429485270022))) (q (q (w 0x106c65e8de51206 0x3d5411d801f1b9e 0x402c8935002e 0x12741bb401f800a) (w 0x21fc45488bd0086 0x7c14e8291050a 0x8ec49a805911ca 0x7e00280011eaa)) (q (w 0x3fc29387350079 0x78c008849d0206 0xbac17781ad093a 0x3d5411d8017003e) (w 0x1426540118002 0x3d5405d8010802f 0x258c36240018002 0x38744728011850a))))) (q (q (q (q (w 0x24d40848e9d029e 0x7e0028001117a 0x368448889cb1339 0x289a021c9110596) (w 0x4c38286a10582 0x3a741ad80430027 0x240a022c0010212 0x2bc01e8cff00a2)) (q (w 0x16605f849b0476 0x164488806700c1 0xd441a9802d088e 0x97c6aa805f008a) (w 0x29e439e85c70b8a 0x57451c899912be 0x215c427885b02be 0xa14362801110a2))) (q (q (w 0x3a7400f8e1b11ca 0x2f5c05f86270212 0x449a8927117a 0x35b4488401f800a) (w 0x53c12d8013008b 0xc741ad891f122a 0x4e00081091d3a 0x297c50f84511081)) (q (w 0xca44278a790026 0x239414286c5064e 0x3a7474d86051c36 0x449a86830212) (w 0x22f4493801f000a 0x34fc2f480388027 0x2c9451c89030b8a 0x75c42882331b9e)))) (q (q (q (w 0x24d40b98e032036 0xc2c47286350c4e 0x1400081091d3a 0x24445138f24803f) (w 0x29e412e8d77063a 0x448a8e9d12be 0x316c1d889d3029e 0x22446a68db10cd2)) (q (w 0x247c4728285003e 0x4c1ad830b0b7e 0x24d40848e9d117a 0x1431b86350002) (w 0xb46e7835e8027 0x39ac55b82fd2036 0x359411b89350b7e 0x140008e9d0212))) (q (q (w 0x6bc0b780ee803f 0x24d480d8dcf19b6 0x11201cc005046e 0x213c1378a7900be) (w 0x289c03186bd055e 0x1a7400f803900d6 0x358419086fd123e 0x4c11b834f1aca)) (q (w 0x189c49a81091d3a 0x1431a8001122a 0x28e44af8d7a8027 0x7e3618851109e) (w 0x39e40f482ff1da1 0x240c73b8777009a 0xe741cd875311e6 0x3a4c033801f10fe)))))))) (q (q (q (q (q (w 0x28e42e280111312 0x215c4248d1d10a2 0x207c42d873d1aaa 0x213c4af825f00be) (w 0x3edc44882850d8a 0x240a01cc005126a 0x281c15580599a7e 0x42474e83630e46)) (q (w 0x277c0b1405d800a 0xe4012865b0f02 0x17c02e891100ce 0x257c2e28d1d04be) (w 0x213c0968a391092 0x207c008885110ae 0x239422382850d8a 0xd441a9833f005a))) (q (q (w 0x3a7474d8605063a 0x449a89330212 0xbc382405d800a 0x3a74017c0050dfa) (w 0x189c00988bd00ba 0x18e000802b00c3 0x33c4001813b1151 0x22f449a813520be)) (q (w 0x6ea034c0051222 0x17c447982d7162a 0x15c2ee81df02e6 0xec403489270b7e) (w 0x35dc0a2827d10fe 0x266453c88171a76 0x215c42788591092 0x3a7448f82cb0d7a)))) (q (q (q (w 0x22f449a89330212 0x2454488802b0052 0xa6002835d0002 0x18c01487110619) (w 0x445e805d1d3a 0xa601586270026 0x21fc80b800300b1 0x9fc14588e51152)) (q (w 0x262c42b86bf050a 0x24d408480290b8e 0x143138001117a 0x143138935155e) (w 0xc51387048007 0x22f402e8e9d0056 0xe31380130002 0x98412e80ed14e9))) (q (q (w 0x213c0a7895f143e 0x9fc10d86bf0402 0x3f4c454901b124e 0x6bc391814906ba) (w 0x265c382802d0ae6 0x42474e83630936 0x448a89350dca 0xa6002805d1266)) (q (w 0xe7454189c91121 0x249c48183071c52 0x1ad42df80190096 0xd5c4b981d90636) (w 0x29e42e28af510fe 0x214442781331472 0x239414286c5103e 0x48c388859f0b46))))) (q (w 0x6bc37e87050a9e 0x24d41fa81091d3a 0xc014891100ba 0x43138013117a) (w 0x59800a 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1925339),(1,1071987019214348470),(2,249),(3,855787295844221087),(4,2454451367624149564055693856251959),(5,1531347033239748681),(6,1148549312391405783),(8,544971293200932902),(9,132507124998379),(10,38084041293694983679098910),(11,376),(12,120960776315061),(13,122060220711062),(14,103915929641016),(15,2454438988223387703303429597626423),(16,113945723119710774787432504),(18,222656339492894),(20,72544330885520959986303031),(23,9408920472357210407086),(25,140203236532417),(26,855786745819906199),(27,1071985919098757325),(28,279807093676046672351984074807),(32,1058457525413044379),(33,59489889950122466136420088598464094231),(34,1540348726815186966),(35,71335294344911141041823900),(39,299612622925977313427006595118),(42,960744240543699527912867143700),(43,9408897950512796147899),(44,1071987019214143663),(45,8043739798320541425812),(46,8855509141297333895223),(48,71939831082227146308370606),(55,1008928926440472734),(72,108202919603124121303891998),(74,833257748405534823),(79,1008928926440472727),(83,123159933780061),(94,71334740861515339832590492),(101,32704667676479630232951939221379161801389005799479),(114,213312839983132),(132,1786042),(144,1769952589660831772),(146,12544222866020225163301),(149,11437445232199427612719),(154,1612350795918270511),(158,58035449946522308326932629),(163,9408708772937214582953),(171,186930399191060),(212,5030631862445380626379100524970136),(213,13578415989046484197455),(229,8301940162808614428822),(232,614085967448973804700899147924),(233,112712828297396),(243,886461786363329514319882158127),(249,140202833862830),(252,196828017311814),(253,1058448729051619482),(254,869297544702009494),(265,933443363427573647200905257001),(270,1148547112696815799),(306,234),(318,1585320401457225797),(336,106115422937269),(341,1013428127551529110),(357,123159933796447),(358,1148547663124029642),(394,14228742341),(409,1153061708313141435),(429,140203907621051),(431,1004406083547447455),(435,122609171021982),(460,252565158334463871949644275778),(473,954829647630499860),(506,16108069021),(842,9445881515050809278647),(866,206716306726967),(926,3547457),(934,220457316237342),(937,213860246470686),(940,1878041731241902147),(954,3088731),(1035,3514721),(1060,3481969),(1065,36573585135081779057991705),(1187,215509513912350),(1196,2809977),(1199,3383607),(1200,680110068347633719),(1205,342309858516942876),(1208,140203773485214),(1220,11437373172956122243097),(1228,3481959),(1230,31133049939862585220587543),(1252,933437922117682742450549350441),(1253,1612476689999913039),(1270,3416405),(1285,1148524020402397338),(1295,544996034964029478),(1298,77682892619015061048082582),(1299,140202699579566),(1302,4464404833902378024992),(1308,3416421),(1310,3416373),(1321,1148521271623344282),(1340,3383639),(1367,8121057348),(1376,91817341993063),(1402,1540282755446136857),(1418,12987016787982039982109),(1434,1153061708312830135),(1443,767553957406875633023147507767),(1484,9482495752530923241638),(1490,71939757254703061325463722),(1501,66526762426390),(1518,1914091971288031279),(1538,126458804224199),(1564,1022421581367271574),(1569,96718530190178667869995049),(1639,25234964536),(1645,1148521271623344298),(1656,3800421131387498938398),(1676,1062978720179380399),(1695,13422469189),(1696,9408897926320587399322),(1714,1148548761762881719),(1723,1540284404982276166),(1724,12618036870511374032969),(1734,1148547113099509926),(1738,119860593516741),(1744,1540282755446251587),(1784,8597038522895112151190),(1798,195720317820963),(1801,4464548965035050205204),(1814,1148520721666203814),(1827,4543787174429467893747834472808596),(1865,6287846589754574833312759378591799),(1869,1785983),(1870,2080986),(1983,6936791021115222990996),(1997,11437945196087818256446),(2011,544992183921860649),(2031,1540357530760839262),(2047,62266690297158011813347483),(2061,98967321780332)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s1846902 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (w 0x18602c800100c1 0x21fc44881cb11e5 0x3edc00f805f0086 0xcd412e825f1312) (w 0x2f740d5874d0f66 0x244449a86e51d36 0x2664424835d122a 0x2c544b5401f800a)) (q (w 0x49409d81430732 0x9f40108a0b1152 0xb2c07e8d771b42 0x249c0198057123e) (w 0x24440848e9d003e 0x257c4f6885701c6 0x216440b884f14f2 0x448a89350b8e))) (q (q (w 0x144288a390b8a 0x7e00289350d7e 0x22a450580fd0e09 0xb4030801f04fe) (w 0x174001802900b2 0x189c0848e9d117a 0x449a80131266 0x25640224003800a)) (q (w 0x51c0fe8a2700be 0x874150891f2036 0x42411b8915126a 0x7e00280011d3a) (w 0x110455781a91a7d 0x6401182a51206 0xc6c2df83d71872 0x2e9401a8fff03b2)))) (q (q (q (w 0x16942cf85a319b6 0x9c0d781fb0ae6 0x7c01787230056 0x8dc1a78d65166a) (w 0x3a7400983f50006 0x189c00089350212 0x258426d4003800a 0x1466740138936)) (q (w 0x1d641ce89028033 0x3a4c0ae8cf1092e 0x124493803d0256 0x17c033887f1b1a) (w 0x97412f8989029e 0x64428884f12be 0x10420780131222 0x117422382e3063a))) (q (q (w 0x24d419f88e5050a 0x10640238d65117a 0x6bc74e8353005a 0xc30e81090c3e) (w 0xe200fc0050002 0x24cc47286490196 0x35dc48f870d0e22 0x57c0338cf10122)) (q (w 0x3a7412e825f02ba 0x1c1474e4021922a 0x22a200fc001003e 0xa1413f88e51416) (w 0x2444155891e804f 0x240c0328e1302ae 0xb4025805310fe 0x21444f6835106a6))))) (q (q (q (q (w 0x213c4af825f00be 0xcfc47282850d8a 0x22f4382831d126a 0x245474e81091aca) (w 0xa6002803f0002 0x14425784b10179 0xf2422b81571206 0xbe01f84db09aa)) (q (w 0x1343a980551205 0xbc4888f9b00ce 0x7417781ad0c36 0xf401f80291152) (w 0x111c35a86b30006 0x57c1a88353005a 0x214451e89ed0022 0x213c4af825f00be))) (q (q (w 0xa142df89270d8a 0xc7449a833f11ca 0x359445e801f0e0a 0x140008e9d0212) (w 0x48417f88a8803b 0x1d6443f89471efe 0x2624010806719e2 0x8c48881b71d26)) (q (w 0x103c22e84190026 0xb7417380310c42 0x1cf412f801d015e 0x216c4cc895f14f2) (w 0x57c4288857109e 0xa1400886c502ba 0xb44728891088e 0xd441a9833f1f6e)))) (q (q (q (w 0x1c1437d8927063a 0x22f400f86b50b7e 0x24d40848e9d1aca 0x4600280010006) (w 0x7ac454804f1205 0x224450f8f7f1c8e 0x2d1c4e4899d10fe 0x35e44af805f15ea)) (q (w 0x213c53c8d77077e 0x1448f8915126a 0x61435587228027 0x9d40b781fd1be2) (w 0x22a200ec00504de 0x4c13b827f04a2 0x29e47ef801d117a 0xb8437e86bd109e))) (q (q (w 0xb34310892705ce 0x111c22f84590aee 0xc49a8e9d0056 0x244400880fd0a9e) (w 0x424057823b00be 0x4e00280310002 0x17f40ca818b0401 0x29e47ef84050806)) (q (w 0x301435e8315109e 0x16942cf84b90c42 0x168c1a881af1a32 0x1bc016835b0666) (w 0x3a7401d80310026 0xc00089350212 0x1400880fd0a9e 0x187c020861c8027)))))) (q (q (q (q (q (w 0x24440098bba803f 0x1449a80110a9e 0x1af43ba85128027 0x1884207805b014e) (w 0x16145138573035e 0x7c35980310026 0x24d40848e9d0152 0x153c00089150006)) (q (w 0xd9a009c0050022 0x3504178862106a6 0x8637e8e9c803f 0x23cc04e804d0015) (w 0x21fc0c485f10316 0x2e12c8af502da 0x21fc0e880a710a5 0xa9444885e90496))) (q (q (w 0x37c4472872303a6 0x2c45e8a2504de 0x8ec6a085dd1b1a 0x24d448a8d770762) (w 0x24499400b800a 0x13e42fb8903014e 0x22440078405080e 0x22f457a887f0426)) (q (w 0x747ef8d79077e 0x35dc1d8800b124e 0x214442789ed14f2 0x3dc1af8021002e) (w 0x27c21a803706a6 0x117c6ca841f00de 0x7cc48f854f0c36 0x35045138911126a)))) (q (q (q (w 0x4c11d801f122a 0x3a7408480030022 0xeca004c0050002 0x12c05388a904fe) (w 0x21fc01e803f009a 0x8ec2638af500be 0x1448889350212 0x9bc125813c8017)) (q (w 0xd3c59a8a53144a 0x2c02f88bd007a 0x1af44278a79098e 0x2444004861d0d66) (w 0x8ec6a081f3144e 0xc49a81091d3a 0x4c008854f0002 0x25413a4003800a))) (q (q (w 0x14320893504de 0x1401389348013 0x22f45608e2c8017 0x42432082770016) (w 0xc3378927126a 0x2e00280011d3a 0x58408680e51c19 0x543c08a2d1886)) (q (w 0x23940f38753004a 0x29e439e8b991396 0x216c0a78a391332 0x287c4288857109e) (w 0x1a5443f89110032 0x3a6c080807100fa 0x38c33a86410dca 0x24d432f893312e2))))) (q (q (q (q (w 0xbcc001866f124e 0x474e8915117a 0xd4c45e8009000a 0x19bc493810912e2) (w 0x3e0008e9d0006 0x215c4cc81350121 0x3c008c9110d8e 0x3e4175800b00f2)) (q (w 0x25c41a980e30c82 0x249c49a865f1266 0x8ec74e80030cde 0x2e00280010212) (w 0x25c407186410021 0x249c49a865f1266 0x474e80030cde 0x3400d4011800a))) (q (q (w 0x474e80030022 0x42411d800f0016 0xc14454400d8002 0x22f4142827f11ca) (w 0xd4c49a800d0012 0xc337892712e2 0x4084823b1d3a 0x8ec00380050016)) (q (w 0x424001897106a6 0x5a002c0011d3a 0xec40fc899910ae 0x3a74001866f0c82) (w 0x13280050002 0x0 0x0 0x0)))) (w 0x0 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H1_R1_H1_R1_H1_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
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
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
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
  have Z530 := (m.upC 11 0 [10, 9, 27] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z564 := (m.upC 11 1 [9, 15, 3] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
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
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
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
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z993 := (m.upC 19 1 [17, 3, 51] (by decide))
  have Z996 := (m.upC 19 1 [23, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1005 := (m.upC 20 0 [21, 22, 16] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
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
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1214 := (m.lowC 23 1 [22, 19, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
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
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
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
  have Z1437 := (m.upC 28 0 [29, 20, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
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
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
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
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1619 := (m.upC 31 1 [30, 27, 15] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1632 := (m.upC 31 1 [27, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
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
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1835 := (m.upC 35 1 [34, 51, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1858 := (m.upC 36 0 [37, 32, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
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
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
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
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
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
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2354 := (m.lowC 45 0 [44, 41, 37, 61, 13] (by decide))
  have Z2356 := (m.upC 45 1 [44, 47, 41] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2406 := (m.lowC 46 0 [47, 44, 38, 62, 14] (by decide))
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
  have Z2435 := (m.sepC 47 (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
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
  have Z2594 := (m.sepC 50 (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2617 := (m.lowC 50 0 [51, 48, 54, 34, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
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
  have Z2723 := (m.lowC 52 0 [53, 54, 48, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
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
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3225 := (m.upC 62 0 [60, 54, 46] (by decide))
  have Z3226 := (m.upC 62 0 [60, 54, 30] (by decide))
  have Z3227 := (m.upC 62 0 [60, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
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
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3489 := (m.bitC 17 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3496 := (m.bitC 17 5 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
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
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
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
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3627 := (m.bitC 32 3 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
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
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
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
  have Z3871 := (m.bitC 60 4 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3884 := (m.bitC 62 3 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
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
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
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
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h44 h50 h52 h58 h59 h61 h62 h64 h73 h81 h97 h114 h122 h123 h126
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u62 := negOk (f:=f) (i:=62) (fun eq => h62 ((cell (p:=z) (x:=61) (s:=0) (by decide) (by decide)).mp eq))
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
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3935 u62 62) u126 126)
  have u3 := (R (R Z3975 u62 62) u126 126)
  have u8 := (R (R Z4011 u62 62) u126 126)
  have u72 := (R (R Z4012 u62 62) u126 126)
  have good : Claims4 f s1846902 := ⟨⟨⟨⟨⟨⟨(R u1 Z17 1),Z3722,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1158,Z1845,(R Z2697 u114 114)⟩,⟨⟨Z527,Z4031,Z527,Z527⟩,Z1380,Z2043,Z2858⟩,⟨⟨(R u71 Z730 71),Z4120,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1505 u62 62),Z2268,(R Z3261 u125 125)⟩,⟨Z979,Z1633,Z2422,Z3505⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3778,(R u70 Z279 70),(R u70 Z279 70)⟩,Z1200,(R (R Z1901 u69 69) u97 97),(R Z2750 u125 125)⟩,⟨⟨Z576,Z4057,Z576,Z576⟩,Z1402,Z2135,Z2900⟩,⟨⟨Z781,Z4153,Z781,Z781⟩,Z1536,(R Z2325 u125 125),(R Z3314 u126 126)⟩,⟨Z1003,(R u50 Z1707 50),Z2466,Z3572⟩⟩,⟨⟨⟨Z433,Z3825,Z433,Z433⟩,(R (R Z1291 u25 25) u58 58),(R u70 Z1950 70),Z2806⟩,⟨⟨(R u6 Z644 6),Z4077,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1418,Z2170,(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64)⟩,⟨(R u50 Z860 50),Z1565,Z2362,Z3351⟩,⟨(R u6 Z1074 6),Z1763,(R (R (R Z2537 u81 81) u97 97) u114 114),Z3618⟩⟩,⟨⟨⟨Z480,Z3871,Z480,Z480⟩,(R (R Z1346 u25 25) u59 59),(R u71 Z2000 71),Z2835⟩,⟨⟨Z682,Z4098,Z682,Z682⟩,Z1462,Z2252,(R u61 (R u57 Z3122 57) 61)⟩,⟨(R Z919 u3 3),Z1595,Z2395,Z3432⟩,⟨(R u7 Z1118 7),(R (R Z1824 u44 44) u52 52),(R Z2644 u123 123),Z3658⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3749,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,Z1174,Z1849,(R Z2723 u49 49)⟩,⟨⟨(R Z552 u44 44),Z4035,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1384,Z2051,Z2869⟩,⟨⟨Z746,Z4126,Z746,Z746⟩,Z1510,Z2272,Z3296⟩,⟨Z986,Z1637,Z2430,Z3512⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3786,(R u71 Z312 71),(R u71 Z312 71)⟩,(R Z1210 u72 72),(R u6 Z1920 6),(R u50 Z2754 50)⟩,⟨⟨Z580,(R (R Z4061 u62 62) u126 126),Z580,Z580⟩,Z1406,(R (R Z2142 u41 41) u58 58),Z2907⟩,⟨⟨(R Z789 u72 72),Z4157,(R Z789 u72 72),(R Z789 u72 72)⟩,Z1540,Z2329,Z3319⟩,⟨Z1032,(R (R Z1741 u66 66) u97 97),Z2472,Z3578⟩⟩,⟨⟨⟨(R u73 Z448 73),Z3829,(R u73 Z448 73),(R u73 Z448 73)⟩,(R Z1295 u58 58),(R u7 Z1965 7),Z2812⟩,⟨⟨(R u6 Z651 6),Z4082,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1422,(R (R (R Z2194 u41 41) u44 44) u59 59),Z3095⟩,⟨(R (R (R Z894 u66 66) u81 81) u114 114),Z1570,(R Z2379 u126 126),Z3373⟩,⟨(R u70 Z1089 70),Z1777,(R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58),Z3627⟩⟩,⟨⟨⟨(R (R Z495 u3 3) u9 9),Z3883,(R (R Z495 u3 3) u9 9),(R (R Z495 u3 3) u9 9)⟩,Z1353,Z2005,Z2839⟩,⟨⟨(R u7 Z695 7),Z4105,(R u7 Z695 7),(R u7 Z695 7)⟩,(R Z1476 u125 125),Z2256,Z3211⟩,⟨Z933,(R Z1613 u64 64),Z2409,Z3439⟩,⟨(R u7 Z1129 7),Z1829,Z2679,Z3690⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3759,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R Z1184 u8 8),Z1858,Z2733⟩,⟨⟨Z558,(R (R Z4046 u62 62) u126 126),Z558,Z558⟩,Z1388,(R Z2063 u72 72),(R (R Z2885 u52 52) u64 64)⟩,⟨⟨Z755,(R (R Z4130 u62 62) u126 126),Z755,Z755⟩,Z1519,(R u61 Z2279 61),Z3300⟩,⟨Z992,(R u1 Z1647 1),Z2437,Z3545⟩⟩,⟨⟨⟨(R u73 (R u65 Z399 65) 73),Z3792,(R u73 (R u65 Z399 65) 73),(R u73 (R u65 Z399 65) 73)⟩,(R u121 Z1246 121),(R u70 Z1935 70),(R u50 Z2766 50)⟩,⟨⟨(R u73 Z613 73),Z4066,(R u73 Z613 73),(R u73 Z613 73)⟩,Z1410,Z2158,Z2911⟩,⟨⟨(R (R Z814 u25 25) u49 49),Z4162,(R (R Z814 u25 25) u49 49),(R (R Z814 u25 25) u49 49)⟩,Z1547,Z2340,Z3327⟩,⟨(R (R Z1051 u69 69) u81 81),Z1746,Z2481,Z3602⟩⟩,⟨⟨⟨(R u73 Z454 73),Z3859,(R u73 Z454 73),(R u73 Z454 73)⟩,(R Z1318 u122 122),(R u7 Z1977 7),Z2818⟩,⟨⟨(R u70 Z667 70),Z4087,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1427,(R Z2217 u123 123),(R (R Z3099 u122 122) u123 123)⟩,⟨Z900,Z1575,Z2383,Z3380⟩,⟨(R u70 Z1097 70),(R (R Z1794 u67 67) u97 97),(R (R (R Z2616 u49 49) u52 52) u59 59),Z3642⟩⟩,⟨⟨⟨Z506,Z4017,Z506,Z506⟩,(R Z1372 u123 123),Z2022,Z2844⟩,⟨⟨(R u71 Z714 71),Z4110,(R u71 Z714 71),(R u71 Z714 71)⟩,(R Z1480 u125 125),Z2260,(R (R Z3236 u59 59) u64 64)⟩,⟨(R (R Z950 u67 67) u81 81),Z1619,Z2413,Z3469⟩,⟨(R u71 Z1144 71),Z1835,Z2683,Z3710⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z3763,(R u6 Z263 6),(R u6 Z263 6)⟩,Z1193,Z1881,Z2742⟩,⟨⟨Z568,Z4050,Z568,Z568⟩,Z1392,(R u121 Z2102 121),Z2892⟩,⟨⟨Z771,Z4142,Z771,Z771⟩,(R Z1532 u126 126),Z2307,Z3310⟩,⟨Z999,Z1698,(R Z2459 u64 64),Z3566⟩⟩,⟨⟨⟨(R u73 (R u65 Z411 65) 73),Z3816,(R u73 (R u65 Z411 65) 73),(R u73 (R u65 Z411 65) 73)⟩,(R u121 (R u73 Z1258 73) 121),(R u70 Z1944 70),(R (R Z2800 u114 114) u126 126)⟩,⟨⟨Z622,Z4073,Z622,Z622⟩,Z1414,(R Z2166 u122 122),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨(R u50 Z852 50),Z1561,Z2356,Z3335⟩,⟨(R u6 Z1060 6),Z1752,Z2485,Z3614⟩⟩,⟨⟨⟨Z463,Z3863,Z463,Z463⟩,Z1322,(R u71 Z1993 71),Z2830⟩,⟨⟨(R u70 Z674 70),Z4092,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1455,(R Z2221 u123 123),(R Z3103 u123 123)⟩,⟨Z907,Z1581,Z2388,Z3386⟩,⟨(R u70 Z1103 70),Z1799,Z2623,Z3652⟩⟩,⟨⟨⟨(R u73 Z513 73),Z4026,(R u73 Z513 73),(R u73 Z513 73)⟩,Z1376,(R Z2034 u8 8),Z2849⟩,⟨⟨(R u71 Z723 71),Z4115,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1486,Z2264,Z3257⟩,⟨(R Z975 u52 52),Z1623,Z2418,Z3489⟩,⟨(R u71 Z1152 71),Z1839,Z2693,Z3716⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),Z3724,(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9),(R (R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5) u9 9)⟩,Z1163,Z1846,(R Z2699 u114 114)⟩,⟨⟨Z530,Z4032,Z530,Z530⟩,Z1381,Z2045,Z2859⟩,⟨⟨(R u71 Z732 71),(R (R Z4121 u62 62) u126 126),(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1506 u62 62),Z2269,(R Z3262 u123 123)⟩,⟨Z981,Z1634,Z2424,Z3508⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3780,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,Z1202,Z1905,(R Z2751 u125 125)⟩,⟨⟨Z577,Z4058,Z577,Z577⟩,Z1403,(R (R (R Z2138 u41 41) u44 44) u58 58),Z2902⟩,⟨⟨Z784,Z4154,Z784,Z784⟩,Z1537,(R Z2326 u125 125),(R Z3316 u126 126)⟩,⟨Z1004,(R u50 Z1710 50),Z2467,Z3574⟩⟩,⟨⟨⟨Z434,Z3826,Z434,Z434⟩,(R (R Z1292 u25 25) u58 58),(R u70 Z1951 70),Z2807⟩,⟨⟨(R u6 Z647 6),Z4078,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1419,Z2188,(R (R (R (R Z3076 u44 44) u52 52) u58 58) u59 59)⟩,⟨(R u50 Z863 50),Z1566,Z2366,Z3352⟩,⟨(R u6 Z1076 6),(R Z1768 u3 3),(R u50 Z2560 50),Z3619⟩⟩,⟨⟨⟨Z481,Z3875,Z481,Z481⟩,(R Z1347 u59 59),(R u71 Z2002 71),Z2836⟩,⟨⟨Z686,Z4099,Z686,Z686⟩,Z1465,Z2253,(R u61 (R u57 Z3123 57) 61)⟩,⟨(R Z921 u3 3),(R Z1609 u64 64),Z2399,Z3433⟩,⟨(R u7 Z1120 7),(R (R Z1825 u44 44) u52 52),(R Z2645 u123 123),Z3663⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3756,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,Z1176,Z1850,Z2729⟩,⟨⟨(R Z553 u44 44),Z4040,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1385,Z2054,(R (R Z2880 u52 52) u64 64)⟩,⟨⟨Z749,Z4127,Z749,Z749⟩,Z1512,Z2274,Z3297⟩,⟨Z987,Z1638,Z2432,Z3515⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3787,(R u71 Z313 71),(R u71 Z313 71)⟩,(R Z1212 u72 72),(R u6 Z1923 6),(R u50 Z2759 50)⟩,⟨⟨(R (R Z602 u5 5) u9 9),Z4062,(R (R Z602 u5 5) u9 9),(R (R Z602 u5 5) u9 9)⟩,Z1407,(R (R Z2143 u44 44) u58 58),Z2908⟩,⟨⟨(R Z790 u72 72),Z4158,(R Z790 u72 72),(R Z790 u72 72)⟩,Z1541,Z2330,Z3320⟩,⟨Z1034,(R (R (R Z1742 u66 66) u97 97) u114 114),Z2473,Z3579⟩⟩,⟨⟨⟨(R u73 Z450 73),Z3830,(R u73 Z450 73),(R u73 Z450 73)⟩,Z1307,(R u7 Z1967 7),Z2813⟩,⟨⟨(R u6 Z653 6),Z4084,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1423,(R (R Z2195 u44 44) u59 59),Z3096⟩,⟨(R (R (R Z895 u66 66) u81 81) u114 114),Z1571,(R Z2380 u126 126),Z3375⟩,⟨(R u70 Z1091 70),Z1778,Z2594,Z3629⟩⟩,⟨⟨⟨(R u73 Z501 73),Z3884,(R u73 Z501 73),(R u73 Z501 73)⟩,Z1354,Z2011,Z2840⟩,⟨⟨(R u7 Z697 7),Z4107,(R u7 Z697 7),(R u7 Z697 7)⟩,(R Z1477 u125 125),Z2257,(R u61 Z3225 61)⟩,⟨Z942,Z1616,Z2410,Z3441⟩,⟨(R u7 Z1130 7),Z1830,Z2680,Z3696⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3760,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R Z1186 u8 8),(R Z1874 u5 5),Z2736⟩,⟨⟨Z561,Z4047,Z561,Z561⟩,Z1389,(R u121 Z2093 121),Z2886⟩,⟨⟨Z758,Z4137,Z758,Z758⟩,(R Z1529 u126 126),(R Z2298 u41 41),Z3307⟩,⟨Z993,(R (R Z1661 u41 41) u49 49),Z2450,Z3546⟩⟩,⟨⟨⟨(R u73 (R u65 Z402 65) 73),Z3803,(R u73 (R u65 Z402 65) 73),(R u73 (R u65 Z402 65) 73)⟩,(R u121 Z1249 121),(R u70 Z1938 70),(R Z2777 u62 62)⟩,⟨⟨Z616,Z4069,Z616,Z616⟩,Z1411,Z2161,(R u121 Z2942 121)⟩,⟨⟨Z845,(R (R Z4163 u62 62) u126 126),Z845,Z845⟩,Z1552,Z2342,Z3328⟩,⟨(R (R Z1053 u69 69) u81 81),Z1748,Z2482,Z3610⟩⟩,⟨⟨⟨(R u73 Z457 73),Z3860,(R u73 Z457 73),(R u73 Z457 73)⟩,(R Z1319 u122 122),(R u7 Z1978 7),Z2819⟩,⟨⟨(R u70 Z668 70),(R (R Z4088 u62 62) u126 126),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1428,Z2218,(R (R Z3100 u122 122) u123 123)⟩,⟨Z902,Z1576,Z2384,Z3382⟩,⟨(R u70 Z1099 70),(R (R Z1795 u67 67) u97 97),(R (R Z2617 u49 49) u52 52),Z3644⟩⟩,⟨⟨⟨Z507,Z4018,Z507,Z507⟩,(R Z1373 u123 123),Z2023,Z2845⟩,⟨⟨(R u71 Z717 71),(R (R Z4111 u62 62) u126 126),(R u71 Z717 71),(R u71 Z717 71)⟩,Z1481,Z2261,Z3245⟩,⟨Z951,Z1620,Z2414,Z3472⟩,⟨(R u71 Z1146 71),Z1836,Z2690,Z3712⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3764,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,Z1194,Z1886,Z2745⟩,⟨⟨Z570,Z4052,Z570,Z570⟩,Z1393,(R u121 (R u73 Z2106 73) 121),Z2893⟩,⟨⟨Z772,Z4143,Z772,Z772⟩,(R Z1533 u126 126),Z2311,(R Z3311 u126 126)⟩,⟨Z1000,(R u50 Z1699 50),(R (R Z2460 u44 44) u64 64),Z3568⟩⟩,⟨⟨⟨(R u73 (R u65 Z412 65) 73),Z3817,(R u73 (R u65 Z412 65) 73),(R u73 (R u65 Z412 65) 73)⟩,(R u121 (R u73 Z1261 73) 121),(R u70 Z1946 70),(R (R Z2801 u114 114) u126 126)⟩,⟨⟨(R u73 Z625 73),Z4074,(R u73 Z625 73),(R u73 Z625 73)⟩,Z1415,(R Z2167 u122 122),Z3052⟩,⟨(R u50 Z854 50),Z1562,Z2357,Z3337⟩,⟨(R u6 Z1069 6),Z1754,Z2486,Z3615⟩⟩,⟨⟨⟨Z466,Z3864,Z466,Z466⟩,Z1339,(R u71 Z1994 71),Z2832⟩,⟨⟨(R u70 Z676 70),Z4094,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1456,(R Z2222 u123 123),(R u61 (R u57 Z3116 57) 61)⟩,⟨Z911,Z1585,Z2389,Z3388⟩,⟨Z1105,Z1803,Z2624,Z3653⟩⟩,⟨⟨⟨(R u73 Z516 73),Z4028,(R u73 Z516 73),(R u73 Z516 73)⟩,Z1377,Z2038,Z2850⟩,⟨⟨(R u71 Z726 71),Z4117,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1487,Z2265,(R (R Z3258 u123 123) u125 125)⟩,⟨(R Z976 u52 52),Z1626,Z2419,Z3491⟩,⟨(R u71 Z1153 71),Z1840,(R Z2694 u114 114),Z3718⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z141,Z3733,Z141,Z141⟩,Z1170,Z1847,Z2700⟩,⟨⟨(R Z550 u44 44),Z4033,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1382,Z2048,Z2862⟩,⟨⟨Z735,Z4122,Z735,Z735⟩,Z1508,Z2270,(R (R Z3263 u123 123) u125 125)⟩,⟨Z982,Z1635,Z2425,Z3509⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3783,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,Z1204,(R u6 Z1912 6),(R Z2752 u125 125)⟩,⟨⟨Z578,Z4059,Z578,Z578⟩,Z1404,(R (R (R Z2140 u41 41) u44 44) u58 58),Z2903⟩,⟨⟨(R Z786 u72 72),Z4155,(R Z786 u72 72),(R Z786 u72 72)⟩,Z1538,(R Z2327 u125 125),Z3317⟩,⟨Z1005,(R Z1715 u2 2),Z2469,Z3575⟩⟩,⟨⟨⟨Z437,Z3827,Z437,Z437⟩,(R (R Z1293 u25 25) u58 58),Z1952,Z2809⟩,⟨⟨(R u6 Z648 6),Z4079,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1420,(R (R (R Z2191 u41 41) u44 44) u59 59),(R (R (R (R Z3077 u44 44) u52 52) u59 59) u64 64)⟩,⟨(R Z866 u2 2),Z1567,(R Z2376 u126 126),Z3353⟩,⟨(R u6 Z1077 6),(R Z1769 u3 3),(R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58),Z3620⟩⟩,⟨⟨⟨Z484,Z3880,Z484,Z484⟩,(R (R Z1348 u25 25) u59 59),(R u71 Z2003 71),Z2837⟩,⟨⟨(R u7 Z691 7),(R (R Z4100 u62 62) u126 126),(R u7 Z691 7),(R u7 Z691 7)⟩,Z1466,Z2254,(R u61 (R u57 Z3124 57) 61)⟩,⟨Z929,(R Z1610 u64 64),Z2401,Z3434⟩,⟨(R u7 Z1122 7),Z1826,(R Z2646 u123 123),Z3670⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3757,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,Z1178,Z1851,Z2730⟩,⟨⟨Z554,Z4042,Z554,Z554⟩,Z1386,(R Z2059 u72 72),(R (R Z2881 u52 52) u64 64)⟩,⟨⟨Z751,Z4128,Z751,Z751⟩,Z1513,Z2275,Z3298⟩,⟨Z989,Z1639,Z2433,Z3519⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3789,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R Z1213 u72 72),(R u6 Z1924 6),(R u50 Z2760 50)⟩,⟨⟨Z610,Z4063,Z610,Z610⟩,Z1408,Z2154,Z2909⟩,⟨⟨(R u1 Z795 1),Z4159,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1543,Z2331,Z3321⟩,⟨Z1039,(R (R (R Z1743 u66 66) u97 97) u114 114),Z2475,Z3591⟩⟩,⟨⟨⟨(R u73 Z451 73),Z3854,(R u73 Z451 73),(R u73 Z451 73)⟩,Z1312,(R u7 Z1973 7),Z2814⟩,⟨⟨(R u70 Z661 70),Z4085,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1424,Z2201,Z3097⟩,⟨(R (R (R Z896 u66 66) u81 81) u114 114),Z1572,(R Z2381 u126 126),Z3376⟩,⟨(R u70 Z1093 70),Z1780,Z2613,Z3632⟩⟩,⟨⟨⟨(R u73 Z503 73),Z4015,(R u73 Z503 73),(R u73 Z503 73)⟩,(R Z1370 u123 123),Z2016,Z2841⟩,⟨⟨(R u7 Z703 7),Z4108,(R u7 Z703 7),(R u7 Z703 7)⟩,(R Z1478 u125 125),Z2258,(R u61 Z3226 61)⟩,⟨(R (R Z945 u67 67) u81 81),Z1617,Z2411,Z3443⟩,⟨(R u71 Z1139 71),Z1833,Z2681,Z3707⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3761,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,Z1190,(R Z1876 u5 5),Z2738⟩,⟨⟨Z562,Z4048,Z562,Z562⟩,Z1390,(R u121 Z2096 121),Z2890⟩,⟨⟨(R Z760 u8 8),(R (R Z4138 u62 62) u126 126),(R Z760 u8 8),(R Z760 u8 8)⟩,(R Z1530 u126 126),Z2304,Z3308⟩,⟨Z996,Z1693,(R (R Z2456 u44 44) u64 64),Z3563⟩⟩,⟨⟨⟨(R u73 (R u65 Z405 65) 73),Z3805,(R u73 (R u65 Z405 65) 73),(R u73 (R u65 Z405 65) 73)⟩,(R u121 (R u73 Z1252 73) 121),(R u70 Z1940 70),Z2782⟩,⟨⟨(R u73 Z618 73),Z4071,(R u73 Z618 73),(R u73 Z618 73)⟩,Z1412,(R Z2164 u122 122),(R u121 Z2943 121)⟩,⟨⟨Z847,(R (R Z4165 u62 62) u126 126),Z847,Z847⟩,Z1558,(R Z2353 u62 62),Z3331⟩,⟨(R (R Z1056 u69 69) u81 81),Z1749,Z2483,Z3611⟩⟩,⟨⟨⟨Z459,Z3861,Z459,Z459⟩,(R Z1320 u122 122),(R u71 Z1988 71),Z2823⟩,⟨⟨(R u70 Z670 70),Z4090,(R u70 Z670 70),(R u70 Z670 70)⟩,(R u61 Z1437 61),(R Z2219 u123 123),(R (R Z3101 u122 122) u123 123)⟩,⟨Z903,Z1578,Z2386,Z3384⟩,⟨(R u70 Z1100 70),(R (R Z1796 u67 67) u97 97),(R (R (R Z2618 u49 49) u52 52) u59 59),Z3645⟩⟩,⟨⟨⟨Z510,Z4019,Z510,Z510⟩,(R Z1374 u123 123),Z2025,Z2846⟩,⟨⟨(R u71 Z720 71),Z4113,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1482,Z2262,Z3246⟩,⟨Z952,Z1621,Z2415,Z3477⟩,⟨(R u71 Z1148 71),Z1837,Z2691,Z3713⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z3775,(R u70 Z277 70),(R u70 Z277 70)⟩,Z1196,Z1892,(R Z2747 u125 125)⟩,⟨⟨Z574,Z4053,Z574,Z574⟩,Z1394,(R u121 (R u73 Z2109 73) 121),Z2896⟩,⟨⟨Z775,Z4144,Z775,Z775⟩,Z1534,Z2317,(R Z3312 u126 126)⟩,⟨Z1001,(R u50 Z1701 50),(R (R Z2461 u44 44) u64 64),Z3569⟩⟩,⟨⟨⟨(R u73 Z417 73),Z3823,(R u73 Z417 73),(R u73 Z417 73)⟩,Z1269,(R u70 Z1947 70),(R (R Z2804 u114 114) u126 126)⟩,⟨⟨(R Z630 u69 69),(R (R Z4075 u62 62) u126 126),(R Z630 u69 69),(R Z630 u69 69)⟩,Z1416,(R Z2168 u122 122),(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64)⟩,⟨Z856,Z1563,Z2359,Z3339⟩,⟨(R u6 Z1071 6),Z1757,Z2487,Z3616⟩⟩,⟨⟨⟨(R Z473 u66 66),Z3866,(R Z473 u66 66),(R Z473 u66 66)⟩,(R (R Z1344 u25 25) u59 59),(R u71 Z1997 71),Z2833⟩,⟨⟨(R u70 Z677 70),Z4096,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1457,Z2250,(R u61 (R u57 Z3117 57) 61)⟩,⟨Z913,Z1587,Z2390,Z3390⟩,⟨Z1110,(R (R Z1820 u44 44) u52 52),(R Z2641 u123 123),Z3654⟩⟩,⟨⟨⟨Z519,Z4029,Z519,Z519⟩,Z1378,Z2040,Z2855⟩,⟨⟨(R u71 Z727 71),Z4118,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1492,Z2266,(R (R Z3259 u123 123) u125 125)⟩,⟨(R Z977 u52 52),Z1627,Z2420,Z3496⟩,⟨(R u71 Z1155 71),Z1841,(R Z2695 u114 114),Z3719⟩⟩⟩⟩,⟨⟨⟨⟨⟨Z161,Z3746,Z161,Z161⟩,Z1172,Z1848,(R u61 Z2702 61)⟩,⟨⟨(R Z551 u44 44),Z4034,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1383,Z2049,Z2863⟩,⟨⟨Z739,Z4124,Z739,Z739⟩,Z1509,Z2271,Z3295⟩,⟨Z985,Z1636,Z2427,Z3510⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3784,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1207,(R u6 Z1918 6),Z2753⟩,⟨⟨Z579,Z4060,Z579,Z579⟩,Z1405,(R (R (R Z2141 u41 41) u44 44) u58 58),Z2906⟩,⟨⟨(R Z787 u72 72),(R (R Z4156 u62 62) u126 126),(R Z787 u72 72),(R Z787 u72 72)⟩,Z1539,(R Z2328 u125 125),Z3318⟩,⟨(R Z1025 u5 5),Z1730,Z2470,Z3577⟩⟩,⟨⟨⟨Z440,Z3828,Z440,Z440⟩,(R (R Z1294 u25 25) u58 58),Z1958,Z2811⟩,⟨⟨(R u6 Z650 6),Z4080,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1421,(R (R (R Z2193 u41 41) u44 44) u59 59),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64)⟩,⟨Z882,Z1569,(R Z2378 u126 126),Z3372⟩,⟨(R u70 Z1086 70),(R Z1772 u3 3),(R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58),Z3623⟩⟩,⟨⟨⟨Z493,Z3881,Z493,Z493⟩,Z1350,(R u71 Z2004 71),Z2838⟩,⟨⟨(R u7 Z694 7),Z4102,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1468,Z2255,(R (R u61 Z3129 61) u62 62)⟩,⟨Z931,(R Z1612 u64 64),Z2406,Z3437⟩,⟨(R u7 Z1127 7),Z1828,Z2678,Z3689⟩⟩⟩,⟨⟨⟨⟨Z187,Z3758,Z187,Z187⟩,Z1181,Z1852,Z2732⟩,⟨⟨Z555,Z4044,Z555,Z555⟩,Z1387,(R Z2061 u72 72),(R (R Z2884 u52 52) u64 64)⟩,⟨⟨Z752,Z4129,Z752,Z752⟩,Z1518,Z2276,Z3299⟩,⟨Z990,(R u1 Z1644 1),Z2435,Z3524⟩⟩,⟨⟨⟨(R u73 (R u65 Z396 65) 73),Z3791,(R u73 (R u65 Z396 65) 73),(R u73 (R u65 Z396 65) 73)⟩,(R Z1214 u72 72),(R u6 Z1925 6),(R u50 Z2765 50)⟩,⟨⟨(R u73 Z612 73),Z4064,(R u73 Z612 73),(R u73 Z612 73)⟩,Z1409,Z2156,Z2910⟩,⟨⟨(R u1 Z804 1),(R (R Z4160 u62 62) u126 126),(R u1 Z804 1),(R u1 Z804 1)⟩,Z1544,Z2333,Z3323⟩,⟨Z1045,(R (R (R Z1744 u66 66) u97 97) u114 114),Z2477,Z3598⟩⟩,⟨⟨⟨(R u73 Z453 73),Z3858,(R u73 Z453 73),(R u73 Z453 73)⟩,(R Z1317 u122 122),(R u7 Z1976 7),Z2815⟩,⟨⟨(R u70 Z664 70),Z4086,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1426,Z2214,Z3098⟩,⟨Z898,Z1573,Z2382,Z3378⟩,⟨(R u70 Z1095 70),Z1789,(R (R (R Z2615 u49 49) u52 52) u59 59),Z3641⟩⟩,⟨⟨⟨(R u73 Z504 73),Z4016,(R u73 Z504 73),(R u73 Z504 73)⟩,(R Z1371 u123 123),Z2019,Z2843⟩,⟨⟨(R u7 Z704 7),Z4109,(R u7 Z704 7),(R u7 Z704 7)⟩,(R Z1479 u125 125),Z2259,(R u61 Z3227 61)⟩,⟨(R (R Z947 u67 67) u81 81),Z1618,Z2412,Z3446⟩,⟨(R u71 Z1142 71),Z1834,Z2682,Z3708⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z3762,(R u6 Z261 6),(R u6 Z261 6)⟩,Z1191,Z1880,Z2739⟩,⟨⟨Z564,Z4049,Z564,Z564⟩,Z1391,(R u121 (R u73 Z2100 73) 121),Z2891⟩,⟨⟨(R Z761 u8 8),Z4141,(R Z761 u8 8),(R Z761 u8 8)⟩,(R Z1531 u126 126),Z2306,Z3309⟩,⟨Z998,(R u50 Z1696 50),(R (R Z2458 u44 44) u64 64),Z3564⟩⟩,⟨⟨⟨(R u73 (R u65 Z408 65) 73),Z3810,(R u73 (R u65 Z408 65) 73),(R u73 (R u65 Z408 65) 73)⟩,(R u121 Z1255 121),(R u70 Z1941 70),Z2783⟩,⟨⟨(R u73 Z619 73),Z4072,(R u73 Z619 73),(R u73 Z619 73)⟩,Z1413,Z2165,(R u121 Z2944 121)⟩,⟨⟨(R u50 Z849 50),(R (R Z4167 u62 62) u126 126),(R u50 Z849 50),(R u50 Z849 50)⟩,Z1560,(R Z2354 u62 62),Z3333⟩,⟨Z1057,Z1751,Z2484,Z3613⟩⟩,⟨⟨⟨Z460,Z3862,Z460,Z460⟩,(R Z1321 u122 122),(R u71 Z1991 71),Z2824⟩,⟨⟨(R u70 Z673 70),Z4091,(R u70 Z673 70),(R u70 Z673 70)⟩,(R Z1449 u25 25),(R Z2220 u123 123),(R (R Z3102 u122 122) u123 123)⟩,⟨Z905,Z1579,Z2387,Z3385⟩,⟨(R u70 Z1102 70),(R (R Z1798 u67 67) u97 97),Z2621,Z3651⟩⟩,⟨⟨⟨(R u73 Z512 73),Z4021,(R u73 Z512 73),(R u73 Z512 73)⟩,Z1375,Z2028,Z2847⟩,⟨⟨(R u71 Z721 71),Z4114,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1483,Z2263,Z3247⟩,⟨(R Z973 u52 52),Z1622,Z2416,Z3488⟩,⟨(R u71 Z1150 71),Z1838,Z2692,Z3715⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z3776,(R u70 Z278 70),(R u70 Z278 70)⟩,Z1198,(R (R Z1900 u69 69) u97 97),(R Z2748 u125 125)⟩,⟨⟨Z575,Z4055,Z575,Z575⟩,Z1395,Z2117,Z2897⟩,⟨⟨Z777,(R (R Z4145 u62 62) u126 126),Z777,Z777⟩,Z1535,(R Z2323 u125 125),(R Z3313 u126 126)⟩,⟨Z1002,(R u50 Z1705 50),Z2464,Z3570⟩⟩,⟨⟨⟨Z421,Z3824,Z421,Z421⟩,Z1286,(R u70 Z1949 70),(R (R Z2805 u114 114) u126 126)⟩,⟨⟨Z633,Z4076,Z633,Z633⟩,Z1417,(R Z2169 u122 122),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64)⟩,⟨(R u50 Z858 50),Z1564,Z2360,Z3341⟩,⟨(R u6 Z1073 6),Z1760,(R u121 Z2525 121),Z3617⟩⟩,⟨⟨⟨Z474,Z3868,Z474,Z474⟩,(R (R Z1345 u25 25) u59 59),(R u71 Z1999 71),Z2834⟩,⟨⟨(R u70 Z679 70),Z4097,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1460,Z2251,(R u61 (R u57 Z3118 57) 61)⟩,⟨Z916,Z1589,Z2392,Z3427⟩,⟨(R u7 Z1116 7),(R (R Z1823 u44 44) u52 52),(R Z2642 u123 123),Z3656⟩⟩,⟨⟨⟨(R Z525 u67 67),(R (R Z4030 u62 62) u126 126),(R Z525 u67 67),(R Z525 u67 67)⟩,Z1379,Z2042,Z2857⟩,⟨⟨(R u71 Z729 71),Z4119,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1493,Z2267,(R (R Z3260 u123 123) u125 125)⟩,⟨Z978,Z1632,Z2421,Z3498⟩,⟨(R u71 Z1156 71),Z1842,(R Z2696 u114 114),Z3721⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
