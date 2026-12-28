import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1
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
private def s2167779 : Store4 := (node (node (node (node (node (lf 141841429446674) (lf 127558852591782) (lf 141841429446674) (lf 141841429446674)) (node (lf 11476983971) (lf 140754603065566) (lf 11476983971) (lf 11476983971)) (lf 12416639145) (lf 50033081278531)) (node (node (lf 1812111379) (lf 16175177963) (lf 1812111379) (lf 1812111379)) (node (lf 127005338427555) (lf 3162395) (lf 127005338427555) (lf 127005338427555)) (lf 12685107357) (lf 16040714443)) (node (node (lf 101165808386184) (lf 131407411994799) (lf 101165808386184) (lf 101165808386184)) (node (lf 837765199746654370) (lf 1966192) (lf 837765199746654370) (lf 837765199746654370)) (lf 140200551866527) (lf 1794139)) (node (node (lf 14832345243) (lf 1040491) (lf 14832345243) (lf 14832345243)) (lf 106114751766697) (lf 565315) (lf 6376087631))) (node (node (node (lf 13020446866) (lf 131957033582760) (lf 13020446866) (lf 13020446866)) (node (lf 335909) (lf 17249067249) (lf 335909) (lf 335909)) (lf 103916399583387) (lf 129206509461699)) (node (node (lf 172051) (lf 15906726061) (lf 172051) (lf 172051)) (node (lf 6789194545579406164104) (lf 139649252048936) (lf 6789194545579406164104) (lf 6789194545579406164104)) (lf 1564735) (lf 7583965263)) (node (node (lf 120407194837147) (lf 9372026984762366017742) (lf 120407194837147) (lf 120407194837147)) (lf 15906218155) (lf 141300197744801) (lf 121510733373595)) (node (node (lf 10805829783) (lf 876603) (lf 10805829783) (lf 10805829783)) (lf 4026990628) (lf 1630279) (lf 14967070879))) (node (node (node (lf 1679517) (lf 130857723322570) (lf 1679517) (lf 1679517)) (node (lf 11544076450) (lf 141304291786944) (lf 11544076450) (lf 11544076450)) (lf 855787295844155546) (lf 14027432139)) (node (node (lf 1237015) (lf 62129856897071) (lf 1237015) (lf 1237015)) (node (lf 129204361732267) (lf 128655343566906) (lf 129204361732267) (lf 129204361732267)) (lf 106115691405487) (lf 131955422773452)) (node (node (lf 102815008776339) (lf 62129789599792) (lf 102815008776339) (lf 102815008776339)) (lf 12819243183) (lf 9445602264933595545776) (lf 999920078253801626)) (node (node (lf 12819095707) (lf 17248919773) (lf 12819095707) (lf 12819095707)) (lf 34088619008022) (lf 15503777987) (lf 17114587295))) (node (node (node (lf 1433759) (lf 130857655943338) (lf 1433759) (lf 1433759)) (node (lf 96218610196643) (lf 3178765) (lf 96218610196643) (lf 96218610196643)) (lf 106115557187757) (lf 14832738501)) (node (node (lf 1499287) (lf 140203907735759) (lf 1499287) (lf 1499287)) (node (lf 102816082649251) (lf 1785946) (lf 102816082649251) (lf 102816082649251)) (lf 140200686117023) (lf 1818774)) (node (node (lf 837756402579759250) (lf 141303419347177) (lf 837756402579759250) (lf 837756402579759250)) (lf 12819226791) (lf 13624713411) (lf 14832853197)) (node (node (lf 12953329823) (lf 2089087) (lf 12953329823) (lf 12953329823)) (lf 4362543159) (lf 15638077637) (lf 557092)))) (node (node (node (node (lf 1335443) (lf 130857387475110) (lf 1335443) (lf 1335443)) (node (lf 93469629776035) (lf 140754603065534) (lf 93469629776035) (lf 93469629776035)) (lf 12953526441) (lf 129206509478091)) (node (node (lf 14295127719955) (lf 132507057873101) (lf 14295127719955) (lf 14295127719955)) (node (lf 127005875298467) (lf 3187075) (lf 127005875298467) (lf 127005875298467)) (lf 12953559213) (lf 14966972615)) (node (node (lf 50029859659795) (lf 140203773485263) (lf 50029859659795) (lf 50029859659795)) (node (lf 1053937981860438178) (lf 2080894) (lf 1053937981860438178) (lf 1053937981860438178)) (lf 140200551833775) (lf 423388948615217178)) (node (node (lf 10805813397) (lf 1040475) (lf 10805813397) (lf 10805813397)) (lf 132503030833321) (lf 630853) (lf 8523604059))) (node (node (node (lf 1384585) (lf 131407546245323) (lf 1384585) (lf 1384585)) (node (lf 368677) (lf 17249067201) (lf 368677) (lf 368677)) (lf 105015911211163) (lf 129207314800843)) (node (node (lf 237589) (lf 1957999) (lf 237589) (lf 237589)) (node (lf 8560118005452542083208) (lf 128655075131446) (lf 8560118005452542083208) (lf 8560118005452542083208)) (lf 35738356244535) (lf 7583965261)) (node (node (lf 102814874558611) (lf 9372026984762366017710) (lf 102814874558611) (lf 102814874558611)) (lf 11879686309) (lf 106115557105825) (lf 122610245001371)) (node (node (lf 12819112095) (lf 745531) (lf 12819112095) (lf 12819112095)) (lf 4026990612) (lf 1630403) (lf 140202699612367))) (node (node (node (lf 1679533) (lf 130857723322538) (lf 1679533) (lf 1679533)) (node (lf 11544101029) (lf 3162371) (lf 11544101029) (lf 11544101029)) (lf 103366643761306) (lf 13758980293)) (node (node (lf 30238650327059) (lf 140203907735787) (lf 30238650327059) (lf 30238650327059)) (node (lf 102815948431523) (lf 1523770) (lf 102815948431523) (lf 102815948431523)) (lf 106115691405471) (lf 565269)) (node (node (lf 120407194820755) (lf 141303419363561) (lf 120407194820755) (lf 120407194820755)) (lf 11745452199) (lf 9445602264933595545760) (lf 120960977551514)) (node (node (lf 14966579355) (lf 1941725) (lf 14966579355) (lf 14966579355)) (lf 104465954168998) (lf 15503843527) (lf 51683221176352))) (node (node (node (lf 1695903) (lf 1941613) (lf 1695903) (lf 1695903)) (node (lf 127005338443943) (lf 3195149) (lf 127005338443943) (lf 127005338443943)) (lf 106115557187741) (lf 8707854109071898132676)) (node (node (lf 12282159251) (lf 140203907735727) (lf 12282159251) (lf 12282159251)) (node (lf 129204361715875) (lf 1884262) (lf 129204361715875) (lf 129204361715875)) (lf 105015911309487) (lf 1622166)) (node (node (lf 1946378261) (lf 141303419314385) (lf 1946378261) (lf 1946378261)) (lf 16040452263) (lf 13624729795) (lf 14832853149)) (node (node (lf 12953329821) (lf 69826371108926) (lf 12953329821) (lf 12953329821)) (lf 3825655849) (lf 15637979273) (lf 7382818886)))) (node (node (node (node (lf 1597587) (lf 15638257833) (lf 1597587) (lf 1597587)) (node (lf 1351717) (lf 140754602934462) (lf 1351717) (lf 1351717)) (lf 105565532897448) (lf 129206375243971)) (node (node (lf 10403094675) (lf 132507057873069) (lf 10403094675) (lf 10403094675)) (node (lf 1035927981531652258) (lf 128654135607336) (lf 1035927981531652258) (lf 1035927981531652258)) (lf 12953559197) (lf 16040845519)) (node (node (lf 10404224882845128286226) (lf 140203773485231) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11611234469) (lf 9371810785588483047582) (lf 122610379350219)) (node (node (lf 8117414157133615939732) (lf 1040443) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 132504104607917) (lf 13758931139) (lf 14967070927))) (node (node (node (lf 147339658756124) (lf 130307900137643) (lf 147339658756124) (lf 147339658756124)) (node (lf 95119098552483) (lf 141304358904001) (lf 95119098552483) (lf 95119098552483)) (lf 104466222637226) (lf 129207314768067)) (node (node (lf 10537312403) (lf 69826572574823) (lf 10537312403) (lf 10537312403)) (node (lf 8560118009301034123400) (lf 1490998) (lf 8560118009301034123400) (lf 8560118009301034123400)) (lf 69823350956087) (lf 14027448525)) (node (node (lf 120407060603027) (lf 8855513644349823500462) (lf 120407060603027) (lf 120407060603027)) (lf 15906349229) (lf 141300197630113) (lf 122060556427466)) (node (node (lf 14966595743) (lf 2105581) (lf 14966595743) (lf 14966595743)) (lf 3758391316) (lf 1695943) (lf 140202699612319))) (node (node (node (lf 13691617436) (lf 1071986469458493610) (lf 13691617436) (lf 13691617436)) (node (lf 56628540153895) (lf 3187075) (lf 56628540153895) (lf 56628540153895)) (lf 104466155389082) (lf 14832738507)) (node (node (lf 1237139) (lf 132507192090831) (lf 1237139) (lf 1237139)) (node (lf 129204227498147) (lf 139650460008506) (lf 129204227498147) (lf 129204227498147)) (lf 140200686117051) (lf 14966907031)) (node (node (lf 120409073901723) (lf 132507192074449) (lf 120409073901723) (lf 120409073901723)) (lf 12819226795) (lf 9445602264933595480224) (lf 122060489179290)) (node (node (lf 12819095703) (lf 1810621) (lf 12819095703) (lf 12819095703)) (lf 104465886920854) (lf 15637995717) (lf 884804))) (node (node (node (lf 1695919) (lf 7584194637) (lf 1695919) (lf 1695919)) (node (lf 127005875314855) (lf 3162383) (lf 127005875314855) (lf 127005875314855)) (lf 12953559227) (lf 14027448523)) (node (node (lf 101165137297544) (lf 140203773485287) (lf 101165137297544) (lf 101165137297544)) (node (lf 129205167055019) (lf 1917034) (lf 129205167055019) (lf 129205167055019)) (lf 105015911309471) (lf 14899789974)) (node (node (lf 10537361557) (lf 141303419314353) (lf 10537361557) (lf 10537361557)) (lf 16040583343) (lf 111063963566275) (lf 121510666272924)) (node (node (lf 105563922088092) (lf 141304358887647) (lf 105563922088092) (lf 105563922088092)) (lf 35737953558569) (lf 114362498449544) (lf 7382818854)))) (node (node (node (node (lf 1597603) (lf 16175145129) (lf 1597603) (lf 1597603)) (node (lf 303139) (lf 140203706269886) (lf 303139) (lf 303139)) (lf 105016045559963) (lf 129207314784459)) (node (node (lf 10403111059) (lf 15906726093) (lf 10403111059) (lf 10403111059)) (node (lf 128105521160357) (lf 1376296) (lf 128105521160357) (lf 128105521160357)) (lf 864795044787617948) (lf 8781650092566125297862)) (node (node (lf 102815008792731) (lf 140203773452463) (lf 102815008792731) (lf 102815008792731)) (lf 12684992683) (lf 35738221944865) (lf 122610379350171)) (node (node (lf 1302559) (lf 876635) (lf 1302559) (lf 1302559)) (lf 1080969475564880044) (lf 13691822274) (lf 17114587355))) (node (node (node (lf 1417373) (lf 131407411765419) (lf 1417373) (lf 1417373)) (node (lf 11275640994) (lf 17248952513) (lf 11275640994) (lf 11275640994)) (lf 104466222637210) (lf 1053955576194228418)) (node (node (lf 10470203538) (lf 62129856897103) (lf 10470203538) (lf 10470203538)) (node (lf 102816082665643) (lf 139650191573046) (lf 102816082665643) (lf 102816082665643)) (lf 106115691405495) (lf 16174948557)) (node (node (lf 120409073885339) (lf 9372026984762097385646) (lf 120409073885339) (lf 120409073885339)) (lf 8707709976289488486564) (lf 7121298999747529801888) (lf 122060556427418)) (node (node (lf 10671579287) (lf 2105565) (lf 10671579287) (lf 10671579287)) (lf 34088619008038) (lf 1892551) (lf 17114587343))) (node (node (node (lf 148439304618014) (lf 129758144315562) (lf 148439304618014) (lf 148439304618014)) (node (lf 56628540203047) (lf 3219847) (lf 56628540203047) (lf 56628540203047)) (lf 4362575901) (lf 15906480331)) (node (node (lf 1302679) (lf 132507192090799) (lf 1302679) (lf 1302679)) (node (lf 129205167038635) (lf 1572928) (lf 129205167038635) (lf 129205167038635)) (lf 140200686117039) (lf 1818822)) (node (node (lf 120409073868947) (lf 132507192074417) (lf 120409073868947) (lf 120409073868947)) (lf 16040452267) (lf 13356277955) (lf 761947)) (node (node (lf 14966841503) (lf 140753327849660) (lf 14966841503) (lf 14966841503)) (lf 1515577) (lf 15638077639) (lf 884772))) (node (node (node (lf 13825851550) (lf 7584194605) (lf 13825851550) (lf 13825851550)) (node (lf 100617059360931) (lf 3211535) (lf 100617059360931) (lf 100617059360931)) (lf 12685107373) (lf 14966972619)) (node (node (lf 101165808402568) (lf 131407411994831) (lf 101165808402568) (lf 101165808402568)) (node (lf 129205167022243) (lf 139653681234026) (lf 129205167022243) (lf 129205167022243)) (lf 140200551866543) (lf 14899789974)) (node (node (lf 12684861595) (lf 9445818464107209818288) (lf 12684861595) (lf 12684861595)) (lf 106114751783081) (lf 1613893) (lf 1826911)) (node (node (lf 11476967587) (lf 141304358756543) (lf 11476967587) (lf 11476967587)) (lf 4362543145) (lf 127557309071496) (lf 130857454854342)))))
set_option maxRecDepth 65536 in
private def p2167779 : Prog := (q (q (q (q (q (q (q (q (w 0x5a162c1590421 0x7ac0e642c7853e 0x52165c18b0593 0xa62166c229044e) (w 0xb3e00682930546 0xa6a149c2930001 0xa7c14bc00d052e 0xa7e12282128537)) (q (w 0x86406681970029 0x48416640cd8426 0xb460ec8014832f 0x6000808b059d) (w 0x43a077c09501dd 0x15c0e742cf8266 0xb5608581d485a7 0x8e416bc2890501))) (q (q (w 0xb6e057811085b3 0x6fa04ac09503f9 0x48c00a41bf83ce 0x7940c581d48247) (w 0xb7e08e810e85bb 0xa82170c0770289 0x36400f42a18546 0xb460ed82d085c7)) (q (w 0x1a6034807502a9 0x48a0ccc19902cd 0x2740564123824a 0xb9e0c9816685cb) (w 0xa5414942e982b2 0x3614c800c8527 0x7d214ac29b002d 0x28c101429982c6)))) (q (q (q (w 0xa6e11581fa8147 0x7e2076c08901d9 0xe401f42eb8112 0xbbe0d981f885db) (w 0x53a178c24f0421 0x5640c742f38206 0xa76151829c85eb 0x49e0088013024d)) (q (w 0x332079c09d01e5 0x33608a810d00be 0x432151c1e7050d 0x20408642f7817e) (w 0x24603f809085f3 0x5a17dc0bd0219 0x2dc0864017853a 0x88c1128014853b))) (q (q (w 0x896039810e8447 0x10217ec20d03a5 0x2c01f42ff8016 0xbd60c982f48603) (w 0xb7a048c0c50121 0x3f407742df825e 0x86207ec12b01df 0x842064c2110192)) (q (w 0x302095c25304b2 0x740cf82190192 0x86611182108193 0x94e05f82230425) (w 0x6a60d581a90529 0x6e20d5c0bf0199 0x67c17a42958072 0x55603681548607))))) (q (q (q (q (w 0x84a182c02b01d5 0x9941614307816a 0xc2e04080c08613 0xc360e6807303a5) (w 0xc3e10882710399 0x2188c0ff056d 0x22c0fb4001810e 0xc4e05e82128117)) (q (w 0x43218ac28b0509 0x83c08a4317823a 0xc1218cc05503aa 0x6d40be4117822e) (w 0x6d605e811482fb 0x842073c0d101cd 0x842182c1cd034a 0xc4a18dc18b046a))) (q (q (w 0xbbc07643138482 0x58400042ef8112 0x8f4101400182c6 0x31606280c082c3) (w 0xb320b1c0bf042d 0x15c0e9431d824a 0xc8602b8112863f 0x32191c18d0399)) (q (w 0xc0174325843e 0xca605f8212864f 0x3a2195c00500b1 0x1fc06240e981f2) (w 0x316069830a80ff 0x92a064c1a50191 0x7a124c249003a 0x91414140db81b6)))) (q (q (q (w 0x7bc12182808497 0x33605e80cc8617 0x1f4031800b0079 0x6740c881b080c7) (w 0xd401780408323 0x9e0138058833b 0x7540e6806100b1 0x6560ca818e865b)) (q (w 0x73a197c04f0225 0x9a198c07700e2 0x91c143402780de 0xee01d80f480df) (w 0x30e00381890185 0x85c10880d70181 0x62613182c28183 0x1dc11242478572))) (q (q (w 0xcce0308026844b 0xcd60ea81bf039a 0xbb219bc2cd0425 0x89400f42ed8202) (w 0x43414280d7034a 0x89614581350506 0x2dc19cc04f0029 0x7a19dc10d021e)) (q (w 0x5219ec235046e 0x5219fc121023e 0x7a08cc11b0232 0x47c14e40bb8176) (w 0x13c0c380148237 0x33a14ec1cf039a 0x97a12cc25d04b2 0x48c13b425d81a2)))))) (q (q (q (q (q (w 0xd0e0c682108683 0x86211ec23d050d 0x5210cc015030e 0x7940e643458242) (w 0x984161434785d2 0xbac1544349857a 0xa9617582a48553 0x20c042c08503f1)) (q (w 0xd2e13082bc85d7 0x162175c15f05d5 0x1c40e8434d80ba 0x35410941d180ee) (w 0x41c0e9434f81ba 0x20e05c8082820f 0x7c06a80d905d5 0xd3205cc3470662))) (q (q (w 0xcac0b34025804a 0x9fc13b812700be 0xafa02fc019026e 0xac2093c2b504d2) (w 0x49e093826504c2 0xba40e981cd00be 0x97e147825e80bf 0xba40e882c9003d)) (q (w 0xaba02fc05f024e 0x3c4155427f81e2 0xada078c27f04c2 0x6ea07cc2ad01f2) (w 0x3e40ba80f10062 0x4a4098813f0276 0x41c13b403180be 0x15e02b800880bf)))) (q (q (q (w 0x79400f40f183a6 0x73401881d1020f 0x564004403185d2 0xaae18482b284ff) (w 0x9fe169827f0399 0x732157c0dd0421 0x744157801f0192 0x2e601880b905d2)) (q (w 0xba410b810b03a5 0x162018c0b90062 0x33a030c06100e2 0x34413a8085810a) (w 0xb440f5801f01aa 0x39412f40b980ee 0x75405c812683a3 0xba40cc800500c2))) (q (q (w 0x75205cc03102be 0x97e00d807105ea 0x972030c06103a9 0x14030425d81ba) (w 0x1601882e90332 0x66400380c9003d 0x140e282af00ee 0x7a002c0b90062)) (q (w 0x3741014061834a 0x1dc0f282e3003e 0x85c0c5824e8173 0x3261a780b70426) (w 0x6da06ec1990061 0x41c0db427583ce 0x1dc0de42af827a 0x6f6157814500ea))))) (q (q (q (q (w 0x69a12fc07704bd 0x50400f81eb0472 0x69c00f41eb827e 0x964067825d04ae) (w 0x35406880848473 0x21608f81eb037a 0x23c0ea810b0471 0x4c40e8801f034a)) (q (w 0x1c0af825f010a 0x5e406e815702b2 0xc4168811f040e 0x2dc10b4007800a) (w 0xc41688007010b 0x1e06e8159000a 0xaba05cc0b9036d 0x71c08940d18276))) (q (q (w 0x47c0a280d5036e 0x7940d341bd85a2 0x3440de8131003e 0x97c05c82750492) (w 0x3740ab8159000a 0x1e0188179000e 0x42c0ea807700c1 0x56410b834f058a)) (q (w 0x1600280dd000e 0x732003c2650565 0x1cc012403185d2 0x1861838008804b) (w 0x960e6802503a5 0x12402980610029 0x14e05d82128093 0x18612280b10425)))) (q (q (q (w 0x12600c824f0091 0x85a030c0610029 0xaf2039c21101ae 0x79c09340b984d2) (w 0xc60cc80310177 0x74c02c80030181 0x59c17480110026 0x59a018c0310332)) (q (w 0x6c18682f5030e 0xaca018c1990062 0x40c0a840d18172 0x376026800881af) (w 0x13600f804d00c1 0x6c02481e9039d 0x1260c583048037 0x252030c07305e2))) (q (q (w 0x1cc1274095845a 0x20c00f410b8422 0x20c050801e8107 0x1f408280408143) (w 0x80c05182f9023a 0x24c00480a1034a 0xc7c18681cd005e 0x44009817b040a)) (q (w 0x140b382e902ea 0x47c08640938062 0xb9c0e640a18166 0x73c0c983388147) (w 0xc0c07840b3839a 0x9d2078c03104fe 0x284059410582ea 0xbfc05380828143))))))) (q (q (q (q (q (q (w 0x1f40f2801f0132 0xc34017811d0412 0xc0c0e9804f0006 0x1404980f10142) (w 0x79404140038062 0xc08682f90122 0x140508303061a 0xa92001c03101e2)) (q (w 0x4140af82a904c2 0x85a001c003040e 0x43a017c1d30212 0x64c095407d8396) (w 0x20e001827702ce 0xbe0178193067d 0x20e04180310006 0x14018807d0145))) (q (q (w 0x84413e827680fb 0x28c024807d0216 0xbc04980830006 0x7a001c0030062) (w 0xc34024802f80e6 0xab409682b68063 0x434057810680fb 0xc340028015023e)) (q (w 0xc0ac81d3009e 0x2ea041c00302ca 0xc0ac80830062 0xe0018159039a) (w 0xc60f281e9003d 0x20e00181c500e6 0xc4093811f05b5 0x1400181c705a2)))) (q (q (q (w 0x442001c08303ce 0x46406740058232 0x2dc17b808f01ca 0x5d40db40318232) (w 0x1540ea40038006 0x8dc0664083803e 0xd3c17d408f869e 0x2660b5815c8127)) (q (w 0x2861a78077003d 0x44a03ec07d0585 0x61c0cd40a3841a 0x2be168829c814f) (w 0x2ce19d811b0689 0x61c0d781d90335 0x63404c40bb8442 0x4c4099801e8133))) (q (q (w 0x852018c031019b 0x7c0c5823505aa 0x22078c13d0276 0xaca082c1ab0686) (w 0x1f407740318062 0xa9c15b82bb055a 0x1f407880b280fb 0x7a077c0030176)) (q (w 0x2cc03b813b0636 0xc05d80ef00fa 0x994018407d800e 0x48c13b831b05a2) (w 0xc05d807d051e 0x8841a540318696 0x23c04140318062 0x58a03ec18d0636))))) (q (q (q (q (w 0x2d40674083830e 0x2dc1908009011a 0x88403e811f011b 0x714042407d81c6) (w 0x1f4057408f85a2 0x282018c031000e 0x88419f833b0636 0x95402f810480fb)) (q (w 0x61c053831f04b6 0x884001808f00fa 0xc61a58031000e 0x17e11081870681) (w 0xc6c02f830d005d 0x354087402f8442 0x1de03b815480bf 0x35a03ec0b70225))) (q (q (w 0xb0a047c11d0262 0x24405440318062 0x76406480b28123 0xcba050c2d10452) (w 0x1a059c04f05fa 0x1a05ac01f0126 0x28601882770142 0xb340ed80b3000d)) (q (w 0x28601882910142 0xc7c0bb815d0011 0x7640c38083014e 0x1c0cb8003067e) (w 0x5f2041c34b0142 0x6c40e981cf05d2 0x9c01e40a185ba 0x4940c381d3004a)))) (q (q (q (w 0x282012c11d0246 0x1ec020803f00ba 0xf611382cd03b6 0x48c070808d000d) (w 0x17604c81d905a2 0x1240c3801b0169 0xc02e809900c2 0x9401882090106)) (q (w 0x40c005800300ba 0xf401882090106 0x82404181030016 0x20405240038062) (w 0xc1a5401b81a6 0x7dc00081f48007 0x60148000804b 0x22001c0030585))) (q (q (w 0x37402c4031806a 0xf607e82ac806b 0xaea024c2230635 0x3840a7403d807a) (w 0x1ac03a803e80b3 0x1340298034807f 0xc8c1658331030e 0x9bc136830f039e)) (q (w 0xd60018281050e 0x2026c143050d 0x9a415940018056 0xacc01a80b880a7) (w 0x7c01b81b8806b 0xd400182450486 0xccc0ea400381a2 0xb6400f4035839a)))))) (q (q (q (q (q (w 0x1cc03f821680bb 0x1ae04b81fc80c3 0xba03fc01d0185 0x474112402f851e) (w 0x20e0f383348103 0x22a046c0df011d 0x4dc125408b843e 0x7b40a08284811f)) (q (w 0x7540ca81ce812f 0x17e02f81128133 0x28610080db03fd 0x2960d181a503fd) (w 0x9a037c13f00dd 0xd40c780990022 0x29e03c82f2804f 0x3d2059c1030601))) (q (q (w 0xa1a04fc143013e 0x8ec16b40b58282 0x2ee09b83148173 0x6da061c16b036d) (w 0x8ac0f381fb02d2 0x22064c13f0546 0x9e00e8027013e 0x79c03780c90575)) (q (w 0x58204fc0d100df 0x91415180d902de 0xf400582a68193 0xd40c882e902fe) (w 0x27c06480030372 0x2e403782b70566 0xe40df400383ce 0xec196802702b6)))) (q (q (q (w 0x1340a1824501b6 0x79c00c801d0006 0xe0f380bb00de 0x6612680b5003d) (w 0x76144809700b9 0x2bc13880b70429 0x90c140818b0592 0x50418c80b4804f)) (q (w 0xcc2013c027003e 0x1aa01dc28104de 0x15404c403d8462 0x1360b98171003e) (w 0x9c026816d0031 0xc0f3801d036e 0x7615e80530033 0x8f403a816f037d))) (q (q (w 0xec1514027803e 0x9c15d829b003e 0xdc0df402782d2 0xc0f3801f004e) (w 0x5b40414003803a 0x6400e80030316 0x26c06f80ac8007 0x6401f801e8033)) (q (w 0xc9200ec00b0206 0x2dc19b4027843a 0x1b4031400f801e 0x2c14a803905da) (w 0x8fc120801e8073 0xfe05280a08077 0x13609c8137003d 0x7a029c0bf0225))))) (q (q (q (q (w 0x1c40a2405d83e2 0x6d2031c113021a 0x68410b406b8276 0x3fc076406d8426) (w 0xa1409c801e80df 0x90c122801e80e3 0x394063807680eb 0xb6016800880ef)) (q (w 0x22028c0510011 0x40401c40098096 0x8440cf804c8073 0xa3411982830502) (w 0x6dc01b803e8097 0x7bc02e40378376 0x13610282e4807f 0x43409e813b003d))) (q (q (w 0x84c058821880bb 0x1541674083846e 0x260048014812f 0xae2017c1d9005d) (w 0x474159802f04d6 0x12c123402f8246 0x7c03481b88133 0x12404181c501ca)) (q (w 0xbc13b82d103b6 0x12c123828f0442 0x88404c40498442 0x1dc01a81b88097) (w 0xcf402582d1012e 0x9dc0248211042e 0xbe1478221005e 0x14402381850029)))) (q (q (q (w 0xfa01ac0bf016e 0x1261418281069e 0xde102816f006d 0xab2006c2930019) (w 0x2b2025c2a701f6 0x32034c0ab0196 0x43a006c0290056 0x6cc037402b80a2)) (q (w 0x16c022405183f2 0x9c14c40218042 0x60c03f8008808b 0x2f405b8035003e) (w 0xc606180308013 0x17201ac11d01a1 0x85c10980630342 0xc15c405b8126))) (q (q (w 0xa24119804880bb 0x39c07940498442 0x13604e804d00d2 0x132031c1cd0571) (w 0xae2026c00b040a 0x22001c00304ce 0x81400e4009817e 0x1a60c382b8803b)) (q (w 0xae2037c18d0571 0x62c15c407783ca 0x20e0f482b880ff 0xae204bc1d90571) (w 0x13c15c405580aa 0x2660e482b8809f 0xae204dc1db0571 0x73c15c405780ae)))))))) (q (q (q (q (q (q (w 0x27e0e982b8813b 0xaf2050c1c103b9 0x1dc00f40038006 0x15408740838106) (w 0xc601881b8814b 0x43a056c2670579 0x13c04f40af867e 0x2ce0ce80b28163)) (q (w 0x84205ac06900c5 0x1bc04f40b980fe 0x13c0298065005a 0xc7403d809b005b) (w 0x98c15e82b3059a 0xb0c07c826104ca 0x19613582b280a7 0x1ee03d8153026a))) (q (q (w 0x17414582cd063a 0x2b407b80f900a6 0x52029c05300ba 0x2e205dc21100d2) (w 0x46401540b9847e 0x1bc03480cd003e 0xc4c194821100fe 0x2fe05e829e8057)) (q (w 0x8fc06680a5003d 0xae08e802b0626 0x26400240a5800e 0x1605b8085019a) (w 0x14c01ac03504ed 0x314055408581f2 0x10204cc061042e 0x4400580c1064e)))) (q (q (q (w 0xd413b811d0026 0x12c029819101ee 0x1cc042403581f2 0x6b401a8079003e) (w 0xd607c80530322 0xacc068826b00d1 0x66c07c8277023a 0x34201ac053006a)) (q (w 0x2c07b82050132 0xbfa020c04b00a6 0x6c19380a90296 0x34403082170182) (w 0x3dc01a81930082 0x4c008804b0016 0x3e40298277023a 0x3e40408188806b))) (q (q (w 0xd404b804180ca 0x18600580b2806b 0x1a00dc01b0121 0x5240a6801b062e) (w 0x46008800b00c2 0x53400d83170555 0xa2c02580f70292 0x3dc008406181f2)) (q (w 0xd414582c30096 0x1a404c401181f2 0xd2c13180130056 0xa2c161800b01ee) (w 0x3e40298205006a 0x29a008c04b0022 0x6405c801f003a 0x12009c00b040a))))) (q (q (q (q (w 0xaac00d801980da 0x2c07b834b0026 0x38413c812300a6 0x12c008809b002a) (w 0x282009c26301f2 0x48c02e828b00f6 0x6c00982c28037 0x4e00880f901ee)) (q (w 0x4c13b828b0691 0x3e402980110246 0x2dc03680cc8037 0xaac016801500b2) (w 0x6c13180a500c2 0x4c13b828b0586 0x3e407b80110246 0x2e025800b00a6))) (q (q (w 0xd22008c06f0421 0x17407c800b005e 0x94c02b400b8082 0x18a008c04f0022) (w 0x404026401380fe 0x4402a833c8037 0x76034809f0023 0x272016c2cd0175)) (q (w 0x8fc01ac01f00aa 0x6c15340418482 0x5c02282968037 0xc4400d4017858e) (w 0x224028401b81f2 0x12e05b805a808b 0x13c04e805f0105 0x3c016809b0242)))) (q (q (q (w 0x9dc05180b0809b 0xb404d8121009e 0x98c13282b3001e 0xa441a4822b001f) (w 0x12c00a402d8586 0x25c166833f0097 0x3c15980410136 0xb0c0ef81e304ca)) (q (w 0x27a020c3490522 0x45419f820f012e 0x8fc00f8055021e 0xacc131800f0482) (w 0x10413d82650252 0xd2401682910586 0xb604b80b4801f 0xcfc1a482cd0095))) (q (q (w 0xb403b810a8083 0x9da025c22700d2 0x10404d80b10416 0xa44026804b067e) (w 0x98c155800f0692 0x26c00a400f8586 0x2c2020c02d013a 0x7c00a807f0136)) (q (w 0x43c089813d016e 0x72025c06b067e 0x44025801d812e 0x1f4020404b8442) (w 0x1061108011067e 0x104057834f05c1 0xd2400782210022 0x3c1a48221003a)))))) (q (q (q (q (w 0x1a008c2c3000e 0x3c16180110096 0x2b2007c1890692 0xbbc15340118092) (w 0x8a00dc01b006e 0x9400080330086 0xfa000c1f703ea 0x86c1948031017e)) (q (w 0x17403380750002 0x6040e14001822e 0x3ac0438021001a 0x51c128400d81d2) (w 0x9c150800c803b 0x3ac0148025043a 0x78411781f3003a 0x75c00080170352))) (q (q (w 0x9ac08b803d0116 0xaf413582b300ba 0x174156800b04ce 0x11415340018576) (w 0x6c15b80010072 0x3c02e80110582 0x43c02382cc8003 0x408e813304ee)) (q (w 0x2c01d804c8017 0x36000802b04da 0x9cc00a80b90009 0x4006809b012e) (w 0x5405b8018800b 0x404d8097059a 0x2c403f801e801b 0x9b4166808d0016)))) (q (q (q (w 0xd2005c00d0002 0x2c04980830026 0x2e000811d001a 0x5410881a50059) (w 0x154027801f059a 0x46c18b80bd0012 0x98c000812f05be 0x23c01f80708013)) (q (w 0x2c003400d8616 0x12003c2c304c6 0x1616182ab04c6 0xab400280950575) (w 0x1c15382c30582 0xb0c00482aa800b 0x340014005800a 0xbc00240038516))) (w 0x400180010692 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok2167779 : (runProg 5 (evenMask 217) (s2167779,get4 s2167779 0) p2167779).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H3 := by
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
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z593 := (m.upC 12 0 [14, 8, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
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
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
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
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1105 := (m.lowC 21 1 [20, 23, 17, 29, 53] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1148 := (m.upC 22 1 [20, 18, 6] (by decide))
  have Z1150 := (m.upC 22 1 [20, 30, 6] (by decide))
  have Z1152 := (m.upC 22 1 [20, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1509 := (m.upC 29 1 [28, 31, 21] (by decide))
  have Z1510 := (m.upC 29 1 [28, 31, 13] (by decide))
  have Z1511 := (m.upC 29 1 [28, 31, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1522 := (m.upC 29 1 [31, 21, 61] (by decide))
  have Z1523 := (m.upC 29 1 [31, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1863 := (m.upC 36 0 [38, 32, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2298 := (m.lowC 44 0 [45, 46, 40, 36, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2902 := (m.upC 55 1 [51, 63, 39] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2923 := (m.upC 56 0 [60, 48] (by decide))
  have Z2924 := (m.upC 56 0 [60, 40] (by decide))
  have Z2925 := (m.upC 56 0 [60, 24] (by decide))
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z3116 := (m.upC 60 0 [62, 56, 52] (by decide))
  have Z3117 := (m.upC 60 0 [62, 56, 44] (by decide))
  have Z3118 := (m.upC 60 0 [62, 56, 28] (by decide))
  have Z3122 := (m.upC 60 0 [56, 52, 44] (by decide))
  have Z3123 := (m.upC 60 0 [56, 52, 28] (by decide))
  have Z3124 := (m.upC 60 0 [56, 44, 28] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  intro h26 h42 h44 h48 h50 h52 h58 h59 h61 h64 h114 h122 h123 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u44 := posOk (f:=f) (i:=44) ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mpr h44)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := posOk (f:=f) (i:=61) ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mpr h61)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u122 := posOk (f:=f) (i:=122) ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mpr h122)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u90 := (R u26 Z1269 26)
  have u106 := (R u42 Z2117 42)
  have u108 := (R u44 Z2223 44)
  have u43 := (R u48 (R u44 (R u42 Z2224 42) 44) 48)
  have u36 := (R u48 (R u44 (R u42 Z2234 42) 44) 48)
  have u60 := (R u48 (R u44 (R u42 Z2235 42) 44) 48)
  have u12 := (R u48 (R u44 (R u42 Z2236 42) 44) 48)
  have u112 := (R u48 Z2435 48)
  have u57 := Z2912
  have u121 := Z2913
  have u49 := (R u61 (R u57 Z2923 57) 61)
  have u41 := (R u61 (R u57 Z2924 57) 61)
  have u25 := (R u61 (R u57 Z2925 57) 61)
  have u125 := (R u122 (R u121 Z2931 121) 122)
  have u113 := (R u122 (R u121 Z2932 121) 122)
  have u105 := (R u122 (R u121 Z2933 121) 122)
  have u89 := (R u122 (R u121 Z2934 121) 122)
  have u124 := (R u126 (R u122 (R u121 Z2973 121) 122) 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3933 u60 60) u124 124)
  have u66 := (R (R Z3934 u60 60) u124 124)
  have u3 := (R (R Z3973 u60 60) u124 124)
  have u67 := (R (R Z3974 u60 60) u124 124)
  have u8 := (R (R Z4009 u60 60) u124 124)
  have u72 := (R (R Z4010 u60 60) u124 124)
  have u76 := (R (R (R Z4029 u12 12) u60 60) u124 124)
  have u100 := (R (R (R Z4110 u36 36) u60 60) u124 124)
  have u107 := (R (R (R Z4129 u43 43) u60 60) u124 124)
  have u137 := (R Z3401 u205 205)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2167779 := ⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R Z2644 u113 113) u123 123),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u65 Z830 65),(R (R Z3258 u123 123) u125 125),(R u65 Z830 65),(R u65 Z830 65)⟩,(R u76 Z1409 76),Z1863⟩,⟨⟨(R u1 Z373 1),(R u126 Z2781 126),(R u1 Z373 1),(R u1 Z373 1)⟩,⟨Z937,Z3441,Z937,Z937⟩,(R u126 Z1517 126),(R u71 Z2000 71)⟩,⟨⟨(R (R u76 Z579 76) u108 108),Z2845,(R (R u76 Z579 76) u108 108),(R (R u76 Z579 76) u108 108)⟩,⟨(R Z1051 u69 69),(R (R Z4162 u60 60) u124 124),(R Z1051 u69 69),(R Z1051 u69 69)⟩,Z1576,Z2276⟩,⟨⟨(R u70 Z668 70),(R u61 (R u57 Z3116 57) 61),(R u70 Z668 70),(R u70 Z668 70)⟩,Z1200,(R u50 (R u42 Z1701 42) 50),(R u48 Z2384 48)⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R Z2695 u114 114) u124 124),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u50 (R u26 Z860 26) 50),(R u126 Z3292 126),(R u50 (R u26 Z860 26) 50),(R u50 (R u26 Z860 26) 50)⟩,Z1462,Z1890⟩,⟨⟨(R u42 (R u26 Z431 26) 42),(R u126 Z2788 126),(R u42 (R u26 Z431 26) 42),(R u42 (R u26 Z431 26) 42)⟩,⟨Z998,Z4047,Z998,Z998⟩,Z1534,(R u48 Z2019 48)⟩,⟨⟨Z610,Z2853,Z610,Z610⟩,(R u70 Z1093 70),Z1623,Z2311⟩,⟨⟨(R u71 Z717 71),(R u61 (R u57 Z3123 57) 61),(R u71 Z717 71),(R u71 Z717 71)⟩,(R (R (R u26 (R Z1291 u25 25) 26) u58 58) u154 154),Z1746,(R u107 Z2421 107)⟩⟩,⟨⟨⟨(R u70 Z278 70),(R (R Z2747 u113 113) u125 125),(R u70 Z278 70),(R u70 Z278 70)⟩,⟨(R (R (R Z896 u66 66) u90 90) u114 114),(R (R Z3315 u112 112) u124 124),(R (R (R Z896 u66 66) u90 90) u114 114),(R (R (R Z896 u66 66) u90 90) u114 114)⟩,(R Z1478 u125 125),(R u70 Z1935 70)⟩,⟨⟨Z474,Z2813,Z474,Z474⟩,⟨Z1034,Z4085,Z1034,Z1034⟩,Z1562,(R (R Z2061 u72 72) u112 112)⟩,⟨⟨Z618,(R (R (R Z2884 u52 52) u64 64) u184 184),Z618,Z618⟩,(R u71 Z1144 71),Z1635,(R Z2326 u125 125)⟩,⟨⟨(R u71 Z726 71),(R u126 Z3198 126),(R u71 Z726 71),(R u71 Z726 71)⟩,(R (R (R Z1345 u25 25) u59 59) u155 155),(R u107 Z1786 107),(R u107 Z2427 107)⟩⟩,⟨⟨⟨(R u71 Z311 71),(R (R Z2752 u113 113) u125 125),(R u71 Z311 71),(R u71 Z311 71)⟩,⟨Z925,Z3372,Z925,Z925⟩,Z1509,(R u70 Z1949 70)⟩,⟨⟨(R u107 (R u76 Z510 76) 107),Z2840,(R u107 (R u76 Z510 76) 107),(R u107 (R u76 Z510 76) 107)⟩,⟨Z1041,(R (R Z4137 u60 60) u124 124),Z1041,Z1041⟩,Z1570,(R (R (R u107 (R Z2219 u105 105) 107) u108 108) u123 123)⟩,⟨⟨(R Z627 u69 69),Z2896,(R Z627 u69 69),(R Z627 u69 69)⟩,(R u71 Z1153 71),(R u65 Z1673 65),(R u126 Z2363 126)⟩,⟨⟨(R u76 Z771 76),Z3211,(R u76 Z771 76),(R u76 Z771 76)⟩,(R u26 Z1376 26),(R u100 Z1837 100),(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),(R (R Z2646 u113 113) u123 123),(R u65 Z31 65),(R u65 Z31 65)⟩,⟨(R (R Z840 u89 89) u113 113),(R (R Z3259 u123 123) u125 125),(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,(R u76 Z1418 76),Z1881⟩,⟨⟨(R (R (R Z391 u25 25) u41 41) u137 137),Z2782,(R (R (R Z391 u25 25) u41 41) u137 137),(R (R (R Z391 u25 25) u41 41) u137 137)⟩,⟨Z939,Z3866,Z939,Z939⟩,(R u126 Z1522 126),(R u71 Z2002 71)⟩,⟨⟨Z593,Z2846,Z593,Z593⟩,⟨(R Z1053 u69 69),(R (R Z4166 u60 60) u124 124),(R Z1053 u69 69),(R Z1053 u69 69)⟩,Z1578,(R (R Z2298 u41 41) u173 173)⟩,⟨⟨(R u70 Z670 70),(R u61 (R u57 Z3117 57) 61),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1202,(R u50 (R u42 Z1710 42) 50),(R u48 Z2385 48)⟩⟩,⟨⟨⟨(R u100 (R u76 Z187 76) 100),Z2729,(R u100 (R u76 Z187 76) 100),(R u100 (R u76 Z187 76) 100)⟩,⟨(R u50 (R u26 Z863 26) 50),(R u126 Z3294 126),(R u50 (R u26 Z863 26) 50),(R u50 (R u26 Z863 26) 50)⟩,Z1468,Z1892⟩,⟨⟨(R u42 (R u26 Z440 26) 42),Z2806,(R u42 (R u26 Z440 26) 42),(R u42 (R u26 Z440 26) 42)⟩,⟨Z1001,Z4072,Z1001,Z1001⟩,Z1535,(R u48 Z2025 48)⟩,⟨⟨Z612,Z2854,Z612,Z612⟩,(R u70 Z1095 70),Z1627,Z2317⟩,⟨⟨(R u71 Z720 71),(R u61 (R u57 Z3124 57) 61),(R u71 Z720 71),(R u71 Z720 71)⟩,(R (R (R u26 (R Z1292 u25 25) 26) u58 58) u154 154),(R u107 (R u100 Z1774 100) 107),Z2422⟩⟩,⟨⟨⟨(R u70 Z279 70),(R (R Z2748 u113 113) u125 125),(R u70 Z279 70),(R u70 Z279 70)⟩,⟨(R (R (R Z897 u66 66) u90 90) u114 114),Z3317,(R (R (R Z897 u66 66) u90 90) u114 114),(R (R (R Z897 u66 66) u90 90) u114 114)⟩,(R (R Z1479 u89 89) u125 125),(R u70 Z1938 70)⟩,⟨⟨Z486,Z2834,Z486,Z486⟩,⟨Z1035,(R (R Z4087 u60 60) u124 124),Z1035,Z1035⟩,Z1563,(R u44 (R u42 Z2132 42) 44)⟩,⟨⟨Z619,Z2890,Z619,Z619⟩,(R u71 Z1148 71),Z1636,(R (R Z2327 u105 105) u125 125)⟩,⟨⟨(R u71 Z727 71),(R u126 (R u122 Z3201 122) 126),(R u71 Z727 71),(R u71 Z727 71)⟩,(R (R Z1370 u89 89) u123 123),(R u107 Z1789 107),(R (R (R u48 Z2459 48) u64 64) u176 176)⟩⟩,⟨⟨⟨(R u71 Z312 71),Z2753,(R u71 Z312 71),(R u71 Z312 71)⟩,⟨Z931,Z3373,Z931,Z931⟩,Z1510,Z1952⟩,⟨⟨(R u107 Z516 107),Z2841,(R u107 Z516 107),(R u107 Z516 107)⟩,⟨Z1043,(R (R Z4155 u60 60) u124 124),Z1043,Z1043⟩,Z1571,(R (R (R u107 (R Z2220 u105 105) 107) u108 108) u123 123)⟩,⟨⟨(R u6 Z638 6),Z2902,(R u6 Z638 6),(R u6 Z638 6)⟩,(R u71 Z1155 71),(R u65 Z1679 65),(R u126 Z2365 126)⟩,⟨⟨(R u76 Z777 76),(R (R (R Z3236 u59 59) u64 64) u191 191),(R u76 Z777 76),(R u76 Z777 76)⟩,(R u26 Z1377 26),(R u100 Z1841 100),(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),(R u100 Z2683 100),(R u65 Z32 65),(R u65 Z32 65)⟩,⟨Z845,(R (R Z3260 u123 123) u125 125),Z845,Z845⟩,(R (R Z1423 u90 90) u124 124),Z1884⟩,⟨⟨(R u65 Z399 65),Z2783,(R u65 Z399 65),(R u65 Z399 65)⟩,⟨(R Z950 u67 67),Z4043,(R Z950 u67 67),(R Z950 u67 67)⟩,(R u126 Z1523 126),(R u71 Z2004 71)⟩,⟨⟨(R Z601 u5 5),Z2847,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u70 Z1089 70),Z1585,Z2304⟩,⟨⟨Z682,(R u61 (R u57 Z3118 57) 61),Z682,Z682⟩,Z1204,(R u100 Z1720 100),(R u107 Z2419 107)⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z2736,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨Z872,Z3299,Z872,Z872⟩,(R (R Z1476 u89 89) u125 125),Z1895⟩,⟨⟨(R u76 Z448 76),Z2811,(R u76 Z448 76),(R u76 Z448 76)⟩,⟨Z1002,(R (R Z4074 u60 60) u124 124),Z1002,Z1002⟩,Z1541,(R u100 Z2038 100)⟩,⟨⟨Z613,Z2855,Z613,Z613⟩,(R u70 Z1103 70),Z1633,(R (R Z2323 u105 105) u125 125)⟩,⟨⟨(R u71 Z721 71),(R u126 (R u122 Z3195 122) 126),(R u71 Z721 71),(R u71 Z721 71)⟩,(R (R (R u26 (R Z1293 u25 25) 26) u58 58) u154 154),(R u107 (R u100 Z1777 100) 107),Z2424⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R Z2750 u125 125),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨Z907,Z3318,Z907,Z907⟩,(R (R Z1480 u89 89) u125 125),(R u70 Z1940 70)⟩,⟨⟨(R u107 (R u76 Z504 76) 107),Z2835,(R u107 (R u76 Z504 76) 107),(R u107 (R u76 Z504 76) 107)⟩,⟨Z1037,Z4089,Z1037,Z1037⟩,Z1564,(R u107 Z2214 107)⟩,⟨⟨Z622,Z2891,Z622,Z622⟩,(R u71 Z1150 71),Z1637,(R (R Z2328 u105 105) u125 125)⟩,⟨⟨(R u71 Z729 71),(R u126 (R u122 Z3203 122) 126),(R u71 Z729 71),(R u71 Z729 71)⟩,(R (R Z1374 u89 89) u123 123),(R u100 Z1828 100),(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨(R u71 Z313 71),(R u50 Z2765 50),(R u71 Z313 71),(R u71 Z313 71)⟩,⟨Z933,Z3382,Z933,Z933⟩,(R u126 Z1511 126),(R u71 Z1988 71)⟩,⟨⟨(R (R u76 Z577 76) u108 108),Z2843,(R (R u76 Z577 76) u108 108),(R (R u76 Z577 76) u108 108)⟩,⟨Z1045,(R (R Z4159 u60 60) u124 124),Z1045,Z1045⟩,Z1572,(R (R (R u107 Z2221 107) u108 108) u123 123)⟩,⟨⟨(R u70 Z664 70),Z2903,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u71 Z1156 71),(R (R Z1687 u105 105) u113 113),(R (R Z2377 u106 106) u112 112)⟩,⟨⟨(R (R Z789 u72 72) u112 112),Z3245,(R (R Z789 u72 72) u112 112),(R (R Z789 u72 72) u112 112)⟩,Z1380,(R (R u100 Z1847 100) u108 108),(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),(R u100 Z2692 100),(R u65 Z33 65),(R u65 Z33 65)⟩,⟨(R u50 (R u26 Z854 26) 50),(R (R Z3263 u123 123) u125 125),(R u50 (R u26 Z854 26) 50),(R u50 (R u26 Z854 26) 50)⟩,Z1457,Z1886⟩,⟨⟨(R u65 Z405 65),(R u126 Z2787 126),(R u65 Z405 65),(R u65 Z405 65)⟩,⟨Z992,(R (R Z4045 u60 60) u124 124),Z992,Z992⟩,(R Z1528 u90 90),Z2005⟩,⟨⟨Z609,Z2850,Z609,Z609⟩,(R u70 Z1091 70),Z1601,Z2306⟩,⟨⟨Z686,(R u61 (R u57 Z3122 57) 61),Z686,Z686⟩,(R Z1213 u72 72),(R (R (R Z1744 u66 66) u106 106) u114 114),(R u107 Z2420 107)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z2742,(R u70 Z277 70),(R u70 Z277 70)⟩,⟨(R (R (R Z895 u66 66) u90 90) u114 114),(R u126 Z3305 126),(R (R (R Z895 u66 66) u90 90) u114 114),(R (R (R Z895 u66 66) u90 90) u114 114)⟩,(R (R Z1477 u89 89) u125 125),(R Z1901 u69 69)⟩,⟨⟨(R (R (R Z472 u66 66) u90 90) u106 106),Z2812,(R (R (R Z472 u66 66) u90 90) u106 106),(R (R (R Z472 u66 66) u90 90) u106 106)⟩,⟨Z1032,Z4076,Z1032,Z1032⟩,Z1561,(R u100 Z2049 100)⟩,⟨⟨Z616,Z2857,Z616,Z616⟩,Z1105,Z1634,(R (R Z2325 u105 105) u125 125)⟩,⟨⟨(R u71 Z723 71),(R u126 (R u122 Z3196 122) 126),(R u71 Z723 71),(R u71 Z723 71)⟩,(R (R (R Z1344 u25 25) u59 59) u155 155),(R u107 (R u100 Z1780 100) 107),(R u107 Z2425 107)⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R Z2751 u113 113) u125 125),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨Z916,Z3320,Z916,Z916⟩,(R u26 Z1493 26),(R u70 Z1941 70)⟩,⟨⟨(R u107 (R u76 Z507 76) 107),Z2836,(R u107 (R u76 Z507 76) 107),(R u107 (R u76 Z507 76) 107)⟩,⟨Z1039,(R (R Z4099 u60 60) u124 124),Z1039,Z1039⟩,Z1569,(R (R (R u107 (R Z2217 u105 105) 107) u108 108) u123 123)⟩,⟨⟨Z625,Z2892,Z625,Z625⟩,(R u71 Z1152 71),(R u65 Z1670 65),(R u48 (R u42 Z2330 42) 48)⟩,⟨⟨(R u71 Z732 71),(R u126 (R Z3208 u125 125) 126),(R u71 Z732 71),(R u71 Z732 71)⟩,Z1375,(R u100 Z1831 100),(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178)⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R u50 Z2766 50),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨Z935,Z3384,Z935,Z935⟩,(R u126 Z1516 126),(R u71 Z1999 71)⟩,⟨⟨(R (R u76 Z578 76) u108 108),Z2844,(R (R u76 Z578 76) u108 108),(R (R u76 Z578 76) u108 108)⟩,⟨Z1048,Z4161,Z1048,Z1048⟩,Z1575,(R (R u107 (R Z2222 u105 105) 107) u123 123)⟩,⟨⟨(R u70 Z667 70),Z2909,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1194,Z1693,Z2382⟩,⟨⟨(R u65 Z824 65),Z3247,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u26 Z1386 26),(R (R u100 Z1851 100) u108 108),(R (R Z2641 u113 113) u123 123)⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p2167779 ok2167779)
