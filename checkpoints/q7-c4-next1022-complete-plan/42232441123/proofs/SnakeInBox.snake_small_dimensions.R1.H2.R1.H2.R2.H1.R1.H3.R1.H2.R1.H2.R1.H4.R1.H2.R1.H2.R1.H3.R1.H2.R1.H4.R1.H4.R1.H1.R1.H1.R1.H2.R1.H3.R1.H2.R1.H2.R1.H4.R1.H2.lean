import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1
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
private def s2457498 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 12214902838) (lf 286725) (lf 286725)) (lf 129204361732267) (lf 1663051) (lf 16980484331)) (node (node (lf 139273) (lf 15704342545) (lf 139273) (lf 139273)) (lf 3691405331) (lf 6107586627) (lf 140754200461528)) (node (node (lf 10404224882845128286226) (lf 139652204838996) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 16711622825) (lf 53332555817045) (lf 3227925)) (node (lf 11476983971) (lf 105015911309487) (lf 6913024035) (lf 3490133))) (node (node (node (lf 303109) (lf 16912523388) (lf 303109) (lf 303109)) (lf 7315234853) (lf 1053962173398212802) (lf 13503516619794991923246)) (node (node (lf 10134659219) (lf 128654135607336) (lf 10134659219) (lf 10134659219)) (lf 29140480991253) (lf 990910679573102740) (lf 139104127525053)) (node (node (lf 4093878299) (lf 136355146301546) (lf 4093878299) (lf 4093878299)) (lf 105015911211163) (lf 121510733455565) (lf 3522851)) (node (lf 774711505958748292) (lf 1441185969645944864) (lf 1603340847549022244) (lf 3391845))) (node (node (node (lf 237585) (lf 14228185172) (lf 237585) (lf 237585)) (lf 4228259887) (lf 14027432133) (lf 140203773452463)) (node (node (lf 12147990677) (lf 109963377180726) (lf 12147990677) (lf 12147990677)) (lf 11437260579666835947558) (lf 14564368585) (lf 17249067257)) (node (lf 1302559) (lf 68723570860061) (lf 1843419) (lf 3424565)) (node (lf 127005875314855) (lf 4899512387) (lf 8121016393) (lf 3375481))) (node (node (node (lf 385041) (lf 12080021521) (lf 385041) (lf 385041)) (lf 16040452263) (lf 1695943) (lf 2007267)) (node (node (lf 12416376969) (lf 138550948364346) (lf 12416376969) (lf 12416376969)) (lf 3825655849) (lf 15101272265) (lf 3482023)) (node (lf 1564831) (lf 1135011022429847708) (lf 1843297) (lf 3547567)) (node (lf 6789194545579406164104) (lf 127007486189767) (lf 131407546245323) (lf 3383707)))) (node (node (node (node (lf 1204357) (lf 14227767301) (lf 1204357) (lf 1204357)) (lf 129204361715875) (lf 58829979607107) (lf 139104127639725)) (node (node (lf 1187977) (lf 16912449553) (lf 1187977) (lf 1187977)) (lf 12550840499) (lf 48933972369477) (lf 140754200232120)) (node (node (lf 102814874558611) (lf 136354072559706) (lf 102814874558611) (lf 102814874558611)) (lf 34638576115739) (lf 51133398294605) (lf 3211543)) (node (lf 15235113123) (lf 140200551866527) (lf 15504007363) (lf 3391835))) (node (node (node (lf 1351813) (lf 1187975) (lf 1351813) (lf 1351813)) (lf 12684992683) (lf 6241755211) (lf 16040943791)) (node (node (lf 801725406134829203) (lf 100067638165556) (lf 801725406134829203) (lf 801725406134829203)) (lf 11363464594523139899412) (lf 1777863) (lf 1153060608667254972)) (node (node (lf 6241361941) (lf 139654620758136) (lf 6241361941) (lf 6241361941)) (lf 855787295844155546) (lf 139103053766813) (lf 3457321)) (node (lf 30239321546787) (lf 5033730115) (lf 131407143526599) (lf 3441003))) (node (node (node (lf 9887797121271134814212) (lf 15435874311) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449468971) (lf 15906611405) (lf 17248919761)) (node (node (lf 1237015) (lf 126456051843126) (lf 1237015) (lf 1237015)) (lf 105015777091735) (lf 16711950553) (lf 17249050849)) (node (lf 2080595991) (lf 8389107757) (lf 2089185) (lf 3424567)) (node (lf 127005875364007) (lf 5704884293) (lf 991273) (lf 3506553))) (node (node (node (lf 647215) (lf 12482723857) (lf 647215) (lf 647215)) (lf 11215841098488869093392) (lf 53331750412361) (lf 16980582645)) (node (node (lf 828750302433935496) (lf 123158724870216) (lf 828750302433935496) (lf 828750302433935496)) (lf 8120639541) (lf 51133398278171) (lf 3178765)) (node (lf 10625756950164884652048) (lf 4228341791) (lf 1585320401323032608) (lf 3195211)) (node (lf 828759099802173576) (lf 8486430125394151096454) (lf 129207851638955) (lf 3506559)))) (node (node (node (node (lf 1335431) (lf 15033475168) (lf 1335431) (lf 1335431)) (lf 1053937981860438178) (lf 129206375243971) (lf 1957999)) (node (node (lf 1204243) (lf 98967321215016) (lf 1204243) (lf 1204243)) (lf 12282388643) (lf 51133264076821) (lf 208915598639164)) (node (node (lf 120409073868947) (lf 128657893703776) (lf 120409073868947) (lf 120409073868947)) (lf 11584834534455804051482) (lf 53332555767885) (lf 3195163)) (node (lf 3557072931) (lf 1144019321196232862) (lf 1053968771877191842) (lf 3277149))) (node (node (node (lf 319495) (lf 12080701492) (lf 319495) (lf 319495)) (lf 15906250925) (lf 6241755205) (lf 17114718415)) (node (node (lf 10182836931262867980292) (lf 119858847760436) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 103915996881045) (lf 1777753) (lf 210015244632126)) (node (lf 12684861595) (lf 4094124085) (lf 139103322218701) (lf 3309867)) (node (lf 56628540137507) (lf 13356277955) (lf 130857387704486) (lf 3342703))) (node (node (node (lf 1286277) (lf 16643981319) (lf 1286277) (lf 1286277)) (lf 11879702699) (lf 7449747535) (lf 130857723101360)) (node (node (lf 1237139) (lf 139650191573046) (lf 1237139) (lf 1237139)) (lf 855785096552530070) (lf 2040025) (lf 3187075)) (node (lf 10805829783) (lf 103916399665325) (lf 1794255) (lf 3440955)) (node (lf 8486322024707295297670) (lf 918844288368394372) (lf 61030211084331) (lf 3375485))) (node (node (node (lf 1695889) (lf 14227767313) (lf 1695889) (lf 1695889)) (lf 797232803100295312) (lf 15101206735) (lf 16980549813)) (node (node (lf 972878685320429704) (lf 138551887888456) (lf 972878685320429704) (lf 972878685320429704)) (lf 12416639157) (lf 1558296054712647706) (lf 3293453)) (node (lf 1335331) (lf 8523341879) (lf 15101206689) (lf 3457357)) (node (lf 58827831877675) (lf 110514274869385) (lf 1062978719843958954) (lf 1106053)))) (node (node (node (node (lf 1597603) (lf 15704563818) (lf 1597603) (lf 1597603)) (lf 7315234859) (lf 129207314768067) (lf 69826438324303)) (node (node (lf 5570207763) (lf 116559507521576) (lf 5570207763) (lf 5570207763)) (lf 6863008549520194945170) (lf 12544200348022960848916) (lf 141304224653501)) (node (node (lf 981886983818403986) (lf 128658296356966) (lf 981886983818403986) (lf 981886983818403986)) (lf 105016045559979) (lf 68725987057693) (lf 3178785)) (node (lf 88253503491431971867082756) (lf 4228259873) (lf 7315677221) (lf 3440993))) (node (node (node (lf 1368199) (lf 12483354682) (lf 1368199) (lf 1368199)) (lf 8707709976289488486564) (lf 14027432139) (lf 131407411994799)) (node (node (lf 14295408787) (lf 136351522422836) (lf 14295408787) (lf 14295408787)) (lf 9002839869819446395028) (lf 66526963769417) (lf 17249067199)) (node (lf 14832378013) (lf 33539064504365) (lf 8265136760400524181660) (lf 3260721)) (node (lf 100616656707747) (lf 15235342531) (lf 1071983720075411622) (lf 3424627))) (node (node (node (lf 1679517) (lf 17046683655) (lf 1679517) (lf 1679517)) (lf 11745452199) (lf 1712335) (lf 811091)) (node (node (lf 12282159251) (lf 123157785346106) (lf 12282159251) (lf 12282159251)) (lf 1515577) (lf 136903762026697) (lf 3260675)) (node (lf 12819095707) (lf 139100906021021) (lf 17114554527) (lf 3408193)) (node (lf 3288670245) (lf 12027628456416746422278) (lf 13355938164705535475786) (lf 3473789))) (node (node (node (lf 1433759) (lf 15033171985) (lf 1433759) (lf 1433759)) (lf 3557187619) (lf 8265082710607389065360) (lf 206716306915384)) (node (node (lf 50029859676187) (lf 126458065109076) (lf 50029859676187) (lf 50029859676187)) (lf 16711622839) (lf 14832853195) (lf 3293455)) (node (lf 6644129827) (lf 34638576148511) (lf 876643) (lf 3342673)) (node (lf 10994520702001000833058) (lf 936859236700815496) (lf 7315742797) (lf 11275378728))))) (node (node (node (node (node (lf 286727) (lf 12482723845) (lf 286727) (lf 286727)) (lf 102815948431523) (lf 58829979623499) (lf 15906726093)) (node (node (lf 270353) (lf 15704662122) (lf 270353) (lf 270353)) (lf 3959840803) (lf 6107586579) (lf 140754200461496)) (node (node (lf 10404368998033204142098) (lf 123159932829786) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 1116994424628740264) (lf 53332555817037) (lf 3277077)) (node (lf 12013854883) (lf 105015911309471) (lf 7181459523) (lf 3178841))) (node (node (node (lf 565253) (lf 17046683653) (lf 565253) (lf 565253)) (lf 7315365933) (lf 1679437) (lf 16040943847)) (node (node (lf 10403094675) (lf 136350717116456) (lf 10403094675) (lf 10403094675)) (lf 11363464596172608782372) (lf 1098999269854716052) (lf 1153060609204256988)) (node (node (lf 6241361947) (lf 138554169589866) (lf 6241361947) (lf 6241361947)) (lf 102816351084699) (lf 139103053766869) (lf 3178789)) (node (lf 810742502000967812) (lf 1441185969377509408) (lf 1892455) (lf 3424613))) (node (node (node (lf 368657) (lf 14630838362) (lf 368657) (lf 368657)) (lf 7449485359) (lf 15906513101) (lf 9372022478413690945710)) (node (node (lf 14295474325) (lf 116560447045686) (lf 14295474325) (lf 14295474325)) (lf 11437260579666835947542) (lf 16711885013) (lf 17249067233)) (node (lf 2214846491) (lf 4094074925) (lf 17114603739) (lf 3522869)) (node (lf 100617059360931) (lf 5704818755) (lf 8121016361) (lf 3408249))) (node (node (node (lf 647185) (lf 12080783412) (lf 647185) (lf 647185)) (lf 16040583343) (lf 16040714439) (lf 2007219)) (node (node (lf 14564139159) (lf 139650460008506) (lf 14564139159) (lf 14564139159)) (lf 8120639543) (lf 16711950553) (lf 3514795)) (node (lf 1318945) (lf 1135011022027194524) (lf 53332555800609) (lf 3424579)) (node (lf 828759099802173604) (lf 15503794375) (lf 131407546245291) (lf 3408255)))) (node (node (node (node (lf 1335429) (lf 14228168788) (lf 1335429) (lf 1335429)) (lf 129205167055019) (lf 12175256455500821782594) (lf 16980484301)) (node (node (lf 1319057) (lf 16912621692) (lf 1319057) (lf 1319057)) (lf 12148170915) (lf 48933972369429) (lf 2072701)) (node (node (lf 120409073885339) (lf 138553095848026) (lf 120409073885339) (lf 120409073885339)) (lf 32439015923739) (lf 68725718605909) (lf 3227927)) (node (lf 8338730055520019054755) (lf 140200551833775) (lf 15504007331) (lf 3440987))) (node (node (node (lf 1613957) (lf 11274616839) (lf 1613957) (lf 1613957)) (lf 15906218155) (lf 7315497035) (lf 17114718439)) (node (node (lf 1220629) (lf 102266661453876) (lf 1220629) (lf 1220629)) (lf 11363464596172608667668) (lf 1777815) (lf 1139544861982818492)) (node (node (lf 6241624093) (lf 139654889193596) (lf 6241624093) (lf 6241624093)) (lf 846779546229620890) (lf 123709890928845) (lf 3162411)) (node (lf 56627600613411) (lf 5033746499) (lf 131407143526567) (lf 3457387))) (node (node (node (lf 1286289) (lf 15436144742) (lf 1286289) (lf 1286289)) (lf 4228243495) (lf 8707854109071898132676) (lf 17248919729)) (node (node (lf 1252017190627065862) (lf 128655075131446) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 105015642841239) (lf 1843417) (lf 17249018081)) (node (lf 4228112411) (lf 8389107741) (lf 1843359) (lf 3522871)) (node (lf 6715398561535624495238) (lf 117111478853827) (lf 598057) (lf 3539321))) (node (node (node (lf 9961593105864873607174) (lf 12483436602) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702701) (lf 53331750395977) (lf 16712114389)) (node (node (lf 972865490509791368) (lf 126457259802696) (lf 972865490509791368) (lf 972865490509791368)) (lf 66524279119913) (lf 51133398212635) (lf 3195149)) (node (lf 15100813471) (lf 8523341883) (lf 1585320401054597152) (lf 3244363)) (node (lf 828759099802157192) (lf 1646665) (lf 1071986469458690250) (lf 3539327)))) (node (node (node (node (lf 1597575) (lf 15435874309) (lf 1597575) (lf 1597575)) (lf 1417261) (lf 129207314784459) (lf 69826438324327)) (node (node (lf 1543675923) (lf 100066832859176) (lf 1543675923) (lf 1543675923)) (lf 12282388627) (lf 12544200349672429731908) (lf 1711436585126035516)) (node (node (lf 837756402579759250) (lf 136354475212896) (lf 837756402579759250) (lf 837756402579759250)) (lf 11584834534455803985946) (lf 68725987057749) (lf 3244315)) (node (lf 29140078370853) (lf 1144019320927797406) (lf 893027) (lf 3318163))) (node (node (node (lf 581639) (lf 12214255623) (lf 581639) (lf 581639)) (lf 12684992677) (lf 7315497029) (lf 17114718383)) (node (node (lf 10182981046450943836164) (lf 123157382692916) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 6936804533563976614036) (lf 53332287332425) (lf 25636626494)) (node (lf 14832345243) (lf 4094124077) (lf 139103322218653) (lf 3178801)) (node (lf 56628540203047) (lf 13624713411) (lf 1071983720075411622) (lf 3482023))) (node (node (node (lf 1417349) (lf 16644104312) (lf 1417349) (lf 1417349)) (lf 11879702695) (lf 7449731147) (lf 1153052362329948336)) (node (node (lf 12282224791) (lf 109963645616186) (lf 12282224791) (lf 12282224791)) (lf 828762948696850582) (lf 123709622493385) (lf 3195139)) (node (lf 12819112095) (lf 103916399665309) (lf 2089179) (lf 3522875)) (node (lf 1384489) (lf 954875284410613892) (lf 59930565173291) (lf 3391869))) (node (node (node (lf 1302663) (lf 14228267092) (lf 1302663) (lf 1302663)) (lf 1466419) (lf 14027432137) (lf 16443416757)) (node (node (lf 972878685320413320) (lf 139651399532616) (lf 972878685320413320) (lf 972878685320413320)) (lf 136901614297269) (lf 1558296054712582170) (lf 3162383)) (node (lf 2885984291) (lf 8523341871) (lf 9445746396616225063072) (lf 3178833)) (node (lf 58827026554915) (lf 114912455614601) (lf 1071985919098699946) (lf 1089553)))) (node (node (node (node (lf 873787397950718084) (lf 16643981317) (lf 873787397950718084) (lf 873787397950718084)) (lf 3288703013) (lf 981897982156300482) (lf 69826438324271)) (node (node (lf 1812127763) (lf 119858042454056) (lf 1812127763) (lf 1812127763)) (lf 1482805) (lf 12544200349672429617172) (lf 141304224522429)) (node (node (lf 1286173) (lf 136354877866086) (lf 1286173) (lf 1286173)) (lf 103916399648923) (lf 68725718556701) (lf 3211553)) (node (lf 99517145063587) (lf 11806195463340117327904) (lf 892997) (lf 3490145))) (node (node (node (lf 1630343) (lf 13422362631) (lf 1630343) (lf 1630343)) (lf 1433647) (lf 13758980293) (lf 140203773485263)) (node (node (lf 99516339626131) (lf 138550545711156) (lf 99516339626131) (lf 99516339626131)) (lf 9002857884217955877012) (lf 1549291054346960968) (lf 140754603065534)) (node (lf 12684861589) (lf 33539064504349) (lf 9298167940976811278492) (lf 3309873)) (node (lf 127004935774371) (lf 15235375299) (lf 991335) (lf 3506547))) (node (node (node (lf 1679533) (lf 17046757502) (lf 1679533) (lf 1679533)) (lf 12819226795) (lf 16040730831) (lf 811059)) (node (node (lf 12282224791) (lf 126456320278586) (lf 12282224791) (lf 12282224791)) (lf 3825655861) (lf 14564368585) (lf 3350935)) (node (lf 1302683) (lf 139100905971885) (lf 2089167) (lf 3440961)) (node (lf 89462576903014139050622984) (lf 13490512067) (lf 13355938164705535475754) (lf 3506557))) (node (node (node (lf 1695903) (lf 15033573472) (lf 1695903) (lf 1695903)) (lf 3557187603) (lf 6107603027) (lf 141303956283577)) (node (node (lf 50031738724379) (lf 128657088397396) (lf 50031738724379) (lf 50031738724379)) (lf 12416622761) (lf 14832853147) (lf 3326223)) (node (lf 87650737709102135901454371) (lf 69823216705591) (lf 811075) (lf 3375445)) (node (lf 10994736874783114616866) (lf 972888033719779464) (lf 7315742765) (lf 12080021509))))) (node (node (node (node (node (lf 286739) (lf 12483338298) (lf 286739) (lf 286739)) (lf 129204227498147) (lf 58829174300739) (lf 15906726061)) (node (node (lf 401425) (lf 16643981329) (lf 401425) (lf 401425)) (lf 3959840787) (lf 1744981) (lf 1153058410180837560)) (node (node (lf 87421711769747) (lf 126458467762266) (lf 87421711769747) (lf 87421711769747)) (lf 1531963) (lf 68725987057755) (lf 3293461)) (node (lf 15235080355) (lf 140200551866551) (lf 7181459491) (lf 3227993))) (node (node (node (lf 1122437) (lf 17046741118) (lf 1122437) (lf 1122437)) (lf 11879686315) (lf 5436448843) (lf 17114718443)) (node (node (lf 10403111059) (lf 138549740404776) (lf 10403111059) (lf 10403111059)) (lf 11363464596172608782356) (lf 1098997070629994644) (lf 1153060609204256956)) (node (node (lf 2214830101) (lf 139653681234026) (lf 2214830101) (lf 2214830101)) (lf 855787295844221098) (lf 121510733455517) (lf 3227941)) (node (lf 810742502202318980) (lf 1441184869865881632) (lf 7449927719) (lf 3424615))) (node (node (node (lf 630801) (lf 15033171975) (lf 630801) (lf 630801)) (lf 3154468903) (lf 14832738501) (lf 17248936173)) (node (node (lf 14295670933) (lf 119858981978166) (lf 14295670933) (lf 14295670933)) (lf 11437260579116744491030) (lf 1777877) (lf 17249050873)) (node (lf 2214846487) (lf 4094074909) (lf 15101288607) (lf 3359031)) (node (lf 127005338427555) (lf 5167980613) (lf 6912811049) (lf 3424633))) (node (node (node (lf 385055) (lf 12214255633) (lf 385055) (lf 385055)) (lf 8781505959783715651750) (lf 1958095) (lf 1859763)) (node (node (lf 12416360585) (lf 116561655005256) (lf 12416360585) (lf 12416360585)) (lf 66524279136297) (lf 16711885001) (lf 3547567)) (node (lf 6509830175) (lf 1564735) (lf 1585320401323098192) (lf 3211591)) (node (lf 792726454291169416) (lf 15503777987) (lf 130307900334251) (lf 3441023)))) (node (node (node (node (lf 1597573) (lf 14630821978) (lf 1597573) (lf 1597573)) (lf 129205167022243) (lf 12175328513094859710530) (lf 16980484269)) (node (node (lf 1450129) (lf 17046683665) (lf 1450129) (lf 1450129)) (lf 12148170899) (lf 51132995625029) (lf 208915598770268)) (node (node (lf 102815008776339) (lf 139652607492186) (lf 102815008776339) (lf 102815008776339)) (lf 94902964506261946789871642) (lf 51133398294557) (lf 3277079)) (node (lf 1351717) (lf 140200551833759) (lf 15772442819) (lf 3490139))) (node (node (node (lf 1105927) (lf 11275395112) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 5436448837) (lf 16040911055)) (node (node (lf 46732801122323) (lf 109963242962996) (lf 46732801122323) (lf 46732801122323)) (lf 103916265447573) (lf 1630359) (lf 2089087)) (node (lf 10805813403) (lf 855786745484361882) (lf 139103322218709) (lf 3244331)) (node (lf 56628540153895) (lf 6644392003) (lf 127008828350631) (lf 3285391))) (node (node (node (lf 1417361) (lf 15704342535) (lf 1417361) (lf 1417361)) (lf 7449468967) (lf 1695823) (lf 140753462198480)) (node (node (lf 10671546515) (lf 136351656640566) (lf 10671546515) (lf 10671546515)) (lf 105015642742935) (lf 16711885001) (lf 1157564759124410592)) (node (lf 10551816850933027127318) (lf 68723570810925) (lf 17114603727) (lf 3359035)) (node (lf 8486285992611741450374) (lf 117111747289283) (lf 1925227) (lf 3187075))) (node (node (node (lf 1302673) (lf 13422362641) (lf 1302673) (lf 1302673)) (lf 11879702697) (lf 12396576851988690042896) (lf 16712114357)) (node (node (lf 972878685320429716) (lf 128656283091016) (lf 972878685320429716) (lf 972878685320429716)) (lf 8120639529) (lf 50033349713947) (lf 3244301)) (node (lf 15100813469) (lf 4228309039) (lf 15101305041) (lf 3260747)) (node (lf 1400875) (lf 5436416069) (lf 1071986469458690218) (lf 1105925)))) (node (node (node (node (lf 1335443) (lf 15436128358) (lf 1335443) (lf 1335443)) (lf 3288703019) (lf 129206509461699) (lf 61030076833871)) (node (node (lf 1812111379) (lf 102265856147496) (lf 1812111379) (lf 1812111379)) (lf 12550824099) (lf 12544200349672429731860) (lf 1711436585126035516)) (node (node (lf 981871590655615122) (lf 138553498501216) (lf 981871590655615122) (lf 981871590655615122)) (lf 11584825526706189451290) (lf 53332555767837) (lf 3277083)) (node (lf 3557105701) (lf 4228358177) (lf 811045) (lf 3375457))) (node (node (node (lf 1122439) (lf 12214919222) (lf 1122439) (lf 1122439)) (lf 15906218149) (lf 7315628109) (lf 140203773485287)) (node (node (lf 10537312403) (lf 126455917625396) (lf 10537312403) (lf 10537312403)) (lf 9002857885867424759972) (lf 66526963769429) (lf 210015244632126)) (node (lf 10805813397) (lf 4094124061) (lf 139103053717709) (lf 3211569)) (node (lf 88859811084653856798556166) (lf 15235326147) (lf 127008761233574) (lf 3359091))) (node (node (node (lf 1679493) (lf 16912449543) (lf 1679493) (lf 1679493)) (lf 12819243183) (lf 14027448523) (lf 140753461969072)) (node (node (lf 1302679) (lf 116560715481146) (lf 1302679) (lf 1302679)) (lf 855785096552431766) (lf 136904298930389) (lf 3219847)) (node (lf 1319071) (lf 139100906021045) (lf 1794207) (lf 3350935)) (node (lf 26940786663461) (lf 1630279) (lf 59930564976683) (lf 3416479))) (node (node (node (lf 1433735) (lf 14630469649) (lf 1433735) (lf 1433735)) (lf 3691421747) (lf 15101206733) (lf 1135043461982617780)) (node (node (lf 1269787) (lf 119860995244116) (lf 1269787) (lf 1269787)) (lf 12416639145) (lf 12765561280206010400794) (lf 3211535)) (node (lf 2886000675) (lf 8523341855) (lf 1859683) (lf 3211601)) (node (lf 58827831894059) (lf 972891882211819716) (lf 1941613) (lf 1187973)))) (node (node (node (node (lf 1089541) (lf 16644087928) (lf 1089541) (lf 1089541)) (lf 4094042157) (lf 1053955576194228418) (lf 69826438291535)) (node (node (lf 3422773267) (lf 123156577386536) (lf 3422773267) (lf 3422773267)) (lf 31339638579221) (lf 134705007206597) (lf 139104664527037)) (node (node (lf 2214830107) (lf 138553901154406) (lf 2214830107) (lf 2214830107)) (lf 105015911276715) (lf 105180088500219139439820828) (lf 3359011)) (node (lf 99517413499043) (lf 1441185969646010416) (lf 892965) (lf 3514795))) (node (node (node (lf 13490266249) (lf 13422878792) (lf 13490266249) (lf 13490266249)) (lf 3288719403) (lf 14832738507) (lf 140203773485231)) (node (node (lf 117108525670547) (lf 139650057355316) (lf 117108525670547) (lf 117108525670547)) (lf 9002857885867424645268) (lf 1549304248486494280) (lf 141304359002361)) (node (lf 14832345237) (lf 68723570860085) (lf 9298154428528259072156) (lf 3375413)) (node (lf 100617059377319) (lf 1017924579749298371) (lf 843849) (lf 3539315))) (node (node (node (lf 918828892453732484) (lf 11274616849) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452267) (lf 13893198023) (lf 679987)) (node (node (lf 12416376981) (lf 128655343566906) (lf 12416376981) (lf 12416376981)) (lf 31339772813353) (lf 16711885013) (lf 3416479)) (node (lf 12819095703) (lf 139100905971869) (lf 2089119) (lf 3473729)) (node (lf 97318121824421) (lf 127007083520195) (lf 13355929156955920744490) (lf 3539325))) (node (node (node (lf 1695919) (lf 15435874321) (lf 1695919) (lf 1695919)) (lf 3959873587) (lf 5704933443) (lf 136905641107641)) (node (node (lf 50031738740763) (lf 136353669906516) (lf 50031738740763) (lf 50031738740763)) (lf 136901614280873) (lf 120960977551514) (lf 3178773)) (node (lf 11208532131) (lf 69823216705583) (lf 811043) (lf 3391829)) (node (lf 10994736881380318609451) (lf 972891882211819656) (lf 8389501005) (lf 12080685108))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 13422862408) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 58829979639883) (lf 139104127639757)) (node (node (lf 663569) (lf 16644186232) (lf 663569) (lf 663569)) (lf 12282405043) (lf 51133264076883) (lf 136905573990584)) (node (node (lf 102815008792731) (lf 128657491050586) (lf 102815008792731) (lf 102815008792731)) (lf 33539064422427) (lf 53332555816989) (lf 3326229)) (node (lf 12013887651) (lf 140200551866543) (lf 15772475619) (lf 3359067))) (node (node (node (lf 1220741) (lf 1105937) (lf 1220741) (lf 1220741)) (lf 11611234469) (lf 5167996997) (lf 16040943823)) (node (node (lf 12013756563) (lf 139649252048936) (lf 12013756563) (lf 12013756563)) (lf 11363446580124630417428) (lf 1098999269653250196) (lf 1153060609204125884)) (node (node (lf 4093878293) (lf 138555109113976) (lf 4093878293) (lf 4093878293)) (lf 855787295844221082) (lf 139103053766861) (lf 3211559)) (node (lf 1368103) (lf 1597507) (lf 13208364209366475784230) (lf 3391851))) (node (node (node (lf 630829) (lf 15033491552) (lf 630829) (lf 630829)) (lf 4228243499) (lf 15906480325) (lf 17248936113)) (node (node (lf 7822230220957683957892) (lf 123157516910646) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 101717107957927) (lf 15101272265) (lf 141304224751841)) (node (lf 4228128799) (lf 8389107765) (lf 1843407) (lf 3408183)) (node (lf 127005875298467) (lf 5704851525) (lf 991305) (lf 3449251))) (node (node (node (lf 647199) (lf 12215001142) (lf 647199) (lf 647199)) (lf 1450033) (lf 53331750412365) (lf 16376414386)) (node (node (lf 12416458889) (lf 119860189937736) (lf 12416458889) (lf 12416458889)) (lf 3825639465) (lf 1794139) (lf 3383707)) (node (lf 6509830173) (lf 4228341815) (lf 1585320401323098144) (lf 3162443)) (node (lf 828755251310133384) (lf 15503843527) (lf 131407411962027) (lf 3473791)))) (node (node (node (node (lf 1204359) (lf 15033171973) (lf 1204359) (lf 1204359)) (lf 837765199746654370) (lf 129206509478091) (lf 1135037413930401964)) (node (node (lf 1712273) (lf 17046839422) (lf 1712273) (lf 1712273)) (lf 12550856883) (lf 51132995624981) (lf 208915598770236)) (node (node (lf 120409073901723) (lf 126458870415456) (lf 120409073901723) (lf 120409073901723)) (lf 11584834534455804051498) (lf 68725718605853) (lf 3162395)) (node (lf 29139809902627) (lf 860289795624386718) (lf 15772442787) (lf 3539291))) (node (node (node (lf 188423) (lf 12080021511) (lf 188423) (lf 188423)) (lf 12685025453) (lf 7315529805) (lf 16040911023)) (node (node (lf 46732801187861) (lf 116560312827956) (lf 46732801187861) (lf 46732801187861)) (lf 134702859493557) (lf 14497136790) (lf 25636626542)) (node (lf 10537361557) (lf 1548349) (lf 123709890928797) (lf 3260715)) (node (lf 30239724199971) (lf 97322144410151951708749891) (lf 130857387704518) (lf 3309935))) (node (node (node (lf 1679505) (lf 15704580202) (lf 1679505) (lf 1679505)) (lf 7449600047) (lf 5436465227) (lf 140753462198448)) (node (node (lf 12282159251) (lf 138550679928886) (lf 12282159251) (lf 12282159251)) (lf 855785096552530086) (lf 1777865) (lf 3162371)) (node (lf 10805829787) (lf 68723570810909) (lf 17114603679) (lf 3391803)) (node (lf 8486322021408760414342) (lf 117111747322053) (lf 61030211084363) (lf 3219847))) (node (node (node (lf 1433745) (lf 13422960712) (lf 1433745) (lf 1433745)) (lf 11879686313) (lf 114912858317001) (lf 16980549845)) (node (node (lf 972878684649324680) (lf 136352864600136) (lf 972878684649324680) (lf 972878684649324680)) (lf 101717107974313) (lf 1558296054712647754) (lf 3260685)) (node (lf 1008894837821505680) (lf 4228309023) (lf 17248821469) (lf 3342667)) (node (lf 58827026571307) (lf 5973352521) (lf 1071986469458493610) (lf 1089543)))) (node (node (node (node (lf 1597587) (lf 15704342533) (lf 1597587) (lf 1597587)) (lf 3020251173) (lf 129207314800843) (lf 61030076833839)) (node (node (lf 3422724115) (lf 109962437656616) (lf 3422724115) (lf 3422724115)) (lf 12550824083) (lf 12544182333624451366932) (lf 141304224653533)) (node (node (lf 981886983952629915) (lf 139653010145376) (lf 981886983952629915) (lf 981886983952629915)) (lf 11584834533905444192282) (lf 68725987057741) (lf 3522847)) (node (lf 3557138469) (lf 4228325409) (lf 7315677253) (lf 3408225))) (node (node (node (lf 1237127) (lf 12482723847) (lf 1237127) (lf 1237127)) (lf 15906349229) (lf 100344827939109294114947140) (lf 131407411994831)) (node (node (lf 12147925139) (lf 128654940913716) (lf 12147925139) (lf 12147925139)) (lf 9002857885867424759956) (lf 66526426865737) (lf 210015244632126)) (node (lf 12684894365) (lf 8389107771) (lf 139103053717661) (lf 3244337)) (node (lf 96218610196643) (lf 13624729795) (lf 130857387475110) (lf 3391859))) (node (node (node (lf 1417373) (lf 16912539772) (lf 1417373) (lf 1417373)) (lf 16040468655) (lf 14027448519) (lf 140753327751344)) (node (node (lf 1499287) (lf 119859250413626) (lf 1499287) (lf 1499287)) (lf 855784546461073558) (lf 15101272277) (lf 3227907)) (node (lf 10671579287) (lf 139100906021037) (lf 17114554575) (lf 3375425)) (node (lf 3288670247) (lf 43435608825923) (lf 61030076801099) (lf 3441021))) (node (node (node (lf 1695879) (lf 14630920282) (lf 1695879) (lf 1695879)) (lf 3959857203) (lf 15101206729) (lf 2039929)) (node (node (lf 32437673631771) (lf 123159530176596) (lf 32437673631771) (lf 32437673631771)) (lf 136901614297257) (lf 1558295504352788506) (lf 3244303)) (node (lf 3422904355) (lf 34638576148527) (lf 843875) (lf 3244369)) (node (lf 58827831861283) (lf 7969930299079227113608) (lf 8389501035) (lf 11274616837)))) (node (node (node (node (lf 172037) (lf 16912449541) (lf 172037) (lf 172037)) (lf 4094009381) (lf 1053962173398221003) (lf 69826438291503)) (node (node (lf 5570256915) (lf 126455112319016) (lf 5570256915) (lf 5570256915)) (lf 33538661834773) (lf 1098999269854716100) (lf 139104664395965)) (node (node (lf 1946378261) (lf 139653412798566) (lf 1946378261) (lf 1946378261)) (lf 105015911276699) (lf 139103322218715) (lf 3424547)) (node (lf 99517413531813) (lf 1441185969646010400) (lf 7315431461) (lf 3375461))) (node (node (node (lf 7379454313395251101828) (lf 14227767303) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3288719399) (lf 15906480331) (lf 140203773452495)) (node (node (lf 117110136283283) (lf 102266795671606) (lf 117110136283283) (lf 117110136283283)) (lf 1499191) (lf 15101272277) (lf 17249067261)) (node (lf 14832607389) (lf 68723570860077) (lf 9298167940976408625308) (lf 3391797)) (node (lf 127005338443943) (lf 1613893) (lf 843817) (lf 3252619))) (node (node (node (lf 253969) (lf 11275477032) (lf 253969) (lf 253969)) (lf 12819226791) (lf 1695947) (lf 203416228479026)) (node (node (lf 12416458903) (lf 136351925076026) (lf 12416458903) (lf 12416458903)) (lf 66524279136309) (lf 136904298930377) (lf 3449251)) (node (lf 1302679) (lf 851282596235411612) (lf 1144037465285836958) (lf 3522881)) (node (lf 101716705222823) (lf 13893181639) (lf 13355938164155175485482) (lf 3359103))) (node (node (node (lf 927837191354318982) (lf 15436226662) (lf 927837191354318982) (lf 927837191354318982)) (lf 3691405347) (lf 5704933395) (lf 141303956054201)) (node (node (lf 50031738707987) (lf 138552693194836) (lf 50031738707987) (lf 50031738707987)) (lf 16711622837) (lf 1810525) (lf 3195157)) (node (lf 11476967587) (lf 69823216705567) (lf 7181492323) (lf 3424597)) (node (lf 102816082665643) (lf 972891882211803272) (lf 8389500973) (lf 12214255621))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0xad417182e91151 0xbb4449492d85b2 0x16b62d682d6925f 0xf8c498c1c10b69) (w 0x24d606b84ae9267 0x24de1da83b30bd5 0x1aa49cc6df0fad 0x1f3c37a493b8dea)) (q (w 0x24f6003806b0da6 0x1ac249fc3470d1d 0x1994498494186f6 0x250e33786aa9263) (w 0x181e304860700b9 0x1d9c4a2c7cd0ee5 0x25164a286f28ecf 0x1ba24a3c7e10e89))) (q (q (w 0x252602486cf0f9a 0x10642f8494b800e 0x1b3c003494d8b1a 0x12436a86ea8d9f) (w 0x12ba37ac6f50dd7 0x10fc02e494f899e 0x25462f685f3046e 0x1724a9c3590c0d)) (q (w 0x65c4a449558a4e 0x161c3334949800e 0x2566055849492af 0x177a4adc43f0d45) (w 0x162c00d495d8af2 0x2586131807e92bf 0x17ca4b1c66d0ccd 0x118c4b049658c46)))) (q (q (q (w 0x258611e81f888c7 0x1b54369857b000d 0x256e21e895a8dab 0x259e13b833d0545) (w 0x1c54397c7ad0e5d 0x25ae365868092d3 0x18ac32a44c98992 0x25be26084ae92db)) (q (w 0x1f924b8c3e30b69 0xf8c4b749738f8e 0x8400f82a692df 0x1d324bbc27712eb) (w 0x25e6187874d8dce 0x1a424bdc4d50d01 0x1f843ef497d8a0a 0x1a1a4c0c7c112ff))) (q (q (w 0x1df24c1c66d05fa 0x1b8c3c049858faa 0xa1c17782d28dc7 0x26064c086788f03) (w 0x1b744c3c7c30cf1 0x1d0a3bec77d1313 0x262439f47438dca 0x262e4a3873c9313)) (q (w 0x1a024c6c4cd0d01 0x2646335898f8986 0x264e33682f30d0d 0x19ac4cac4c30d0d) (w 0x26663ea87d2932f 0x18ac35d499b8f86 0x267e289849a933b 0x197c39e87e10f69))))) (q (q (q (q (w 0x1b8637087289343 0xc9a394c3370d21 0x1f7c35949a386aa 0x269e39e89a58dce) (w 0x1c424d4c4d90d0d 0xa2419347118f9e 0x26b60b083929357 0x1c3a4d7c66d0d01)) (q (w 0x96c195470f8f9a 0x1b7c3e249b18726 0x1d143f087568dbf 0x26ce30985a68f8b) (w 0x1724b9c9730d61 0x1f543d049b58c1a 0x1cfe3ea873e8f43 0x1d62228c4510d5d))) (q (q (w 0x186435b49b78e7e 0x26ee12f807e9373 0x26f6357897f0f29 0x16ba4dfc1c10f01) (w 0x7042d849c187c6 0x26a633589a89387 0xc9a4e2c9390efd 0x24e43a049c7851e)) (q (w 0x272630589b49273 0x1a024e5c9390d21 0xbdc34349cd8962 0x274630e86ae939f) (w 0x1f7c35786110ca9 0x44419649d38dce 0x275e1d883e893ab 0xc424ecc6650bd9)))) (q (q (q (w 0x1b6c37d49db867a 0x7c4cf46db80d6 0xf8c1fe46fb8046 0x27762688686933f) (w 0x278633689df85fe 0x1aca4f1c4b10d0d 0xd1c4be49e586e2 0x27a64bf87d093cf)) (q (w 0xbfc34149eb8d1a 0xdc435849ed8cda 0x27c631585b093df 0x16ba4f9c28912ad) (w 0x6e416949f58c5a 0x6de0db81e693ef 0xff24fcc2e30cf1 0x11244da49fb88ee))) (q (q (w 0x131425749b58272 0x27fe1f085ae93fb 0x225a4aac52912a9 0x227a500c5bd0b7e) (w 0x280650088eb0b96 0x21ba501c5cb100d 0x172c4794a058b96 0x23c3078656940f)) (q (w 0x21fa504c04d009e 0x18bc32a4a0b8c56 0x283e22283d2941b 0x16bc2da862f0395) (w 0x27d2508c01907ca 0x256c20d49f587ce 0x18bc0e285b09427 0x285e0e081e8942b)))))) (q (q (q (q (q (w 0x1f4437387df1281 0x188c49049418d22 0x28662bb85791236 0x1a9c35285371391) (w 0x10ec1e94a1b8cde 0x100c4a54a1d8766 0x13bc07d80ff0812 0x287e0f881f709e2)) (q (w 0x188437c87930f5d 0xfe44374a2180d6 0x288e1a3869087f3 0x1a32504c08d1411) (w 0x1b443674a258bee 0x171c270886e8d9f 0x289e2e3886e8da3 0x28a6047808d0cad))) (q (q (w 0x25b2374c6e90091 0x28ae047808d0d7e 0x28b613b83310545 0x16ec43f4a2f85d2) (w 0x28ce198839e9463 0x221c51ac4e510dd 0xe8a51bc5bb0b7a 0x27ba51cc16506de)) (q (w 0x10ac2054a3b8c26 0xb0a205c5df0bb6 0x183c328442b84ea 0x1343158a2b147b) (w 0x28fe047808d009e 0x59c37ac6f500d5 0x1b4e3e786d29483 0x195430786990649)))) (q (q (q (w 0x9f4308886b0ca2 0xdc416086b104e6 0x1b9c3a287df0726 0x13c02686790f82) (w 0x23c046806f00da 0x223c16c88670962 0x70410881eb147e 0x1340f281a70376)) (q (w 0x634046808900de 0x1d2234cca3710fe 0x21ca3a2c2c112e6 0x1334261886f078e) (w 0x221c18081ea92e7 0x63404680890d32 0x28de36286568d33 0x28d251fc5f70d1d))) (q (q (w 0x290e34c885f0b96 0x2916145828d0035 0x291e23e847f1295 0x290c524c5c9110d) (w 0x19e234cc69910be 0xbdc0f54a4385b2 0xb0a525c08d0112 0x1b943af4a4d84fa)) (q (w 0x1d7e3f5839f0dcb 0x222a527c5910ccd 0x2342fa85f7146e 0x1afc3514a37811e) (w 0x294e35f86a494a3 0x221a52ac36b0d65 0x172c1fc4a57944e 0x16d21fcc08f0112))))) (q (q (q (q (w 0xbf43414a59838e 0x297619786aa94b7 0x23404482f7142d 0x2986308865094bf) (w 0xaaa531c3c70925 0xcbc3484a65832a 0x22416c80f094cf 0x16244af4a698116)) (q (w 0x14f24afc8290fea 0x13c025853f0a82 0x29b606b80f094d7 0x1252537c5870bd5) (w 0x1b8c249477d8efa 0x1f1c3d24a718fd2 0x1d263e387488f4b 0x13343434a738fca))) (q (q (w 0xf8c26683fc94eb 0xff253bc08f0112 0x29e60478089099e 0x29ee047808907f9) (w 0x21bc43f83e314f1 0x168253cc5c70b76 0x28dc340869912e6 0x19a436285790b9a)) (q (w 0x1b9c3cf8a79110e 0x1b1432a49738fbe 0x194253ec08f011a 0x23c04686550d2e) (w 0x25cc35786110d2f 0x219a4b9c883111e 0x221a4e3c86b138e 0x21fc3628a7f8b76)))) (q (q (q (w 0x23434b86230cae 0xcb234bc601011e 0x1a5c4b945e78bce 0x14e24b9ca6b0d2f) (w 0x12c4b985490aa6 0x19bc4c74973809e 0x14ec35f897314d7 0x12c02785490aa6)) (q (w 0xc0e06283029503 0x2a044438a2b1461 0x13c2a485530a76 0x35c4fe4a2b8096) (w 0x2a0e13a82a29503 0x3c2542c1950545 0x22406b8a8785f2 0x26643cb4a898116))) (q (q (w 0x2a362b386911517 0x1b2c2af84fb064d 0xdac435828f0d02 0x1b9c3ef86b306ca) (w 0x218c1a386910fa2 0x13402582f306c6 0x222c27f807100da 0x19ac515888f0d2e)) (q (w 0x130c34389730986 0x1b324b9c9730cd6 0x25cc51586970ade 0x2a3e4f486ae92e7) (w 0x2a4e3088a918d1a 0x2a5632b86550bea 0x13fc047808d12e6 0x28ac34b888b111e))))))) (q (q (q (q (q (q (w 0x2a5e4f4869092e7 0xcdc43189ab10d5 0x1f44348832f068e 0xe4c4f287df0dce) (w 0x219c447806f00da 0x15bc2af84fb1116 0x1a5c27f807100da 0xa8a373c9731456)) (q (w 0x6543efc7dd0e86 0x23454a49738d22 0x222c44784ff011e 0x1a5e3738a2b0d2e) (w 0x23432a86251411 0x1f4c51146e7811e 0x28263e186dd8dba 0x1a1a515c33d0d21))) (q (q (w 0xf8c5184a9585f2 0x1e6e3ce879a9463 0x282a54cc5bd10fd 0x1aa505c6550b82) (w 0x9dc15246f78dee 0xdac3584a9b8662 0x217c17d8862953b 0xdc41b589c6953f)) (q (w 0x6ec2d849c786ca 0x21bc4cf887e9543 0x37606e84a49547 0x44a14cc2990ccd) (w 0x35c43340a7814e 0x1d2e3b0874a954b 0xb0a553c5bf10bd 0x1942554c39f0f8a)))) (q (q (q (w 0x1f1c3d14aab8c86 0x2ab636286808f47 0x1dfa557c28f0ccd 0x188c2d7477f8f8e) (w 0x1fd44148a449563 0x2aae3078aaa948b 0xa8a559c38505ad 0xac2534ab584ee)) (q (w 0x4ec4e44ab7804e 0xecc20e4ab9804e 0x1bce3e686f29577 0x246255ec13109f9) (w 0x128a55fc5770af2 0x9d445f4ac18986 0x13443404ac384ee 0x19a4563c6c1158b))) (q (q (w 0x2b2e18086829593 0x19a45624acd8cd2 0x12cc23d8a62958b 0x9c01584a4959f) (w 0x2b4e360868095a3 0x2b5613686330ca9 0x2b5e31983870d75 0x197a4ddc0391375)) (q (w 0xd9c16047b78f6e 0x2b6e1708ad984fa 0x237256ec44308f1 0x5841c84adf866e) (w 0x16402d835e95c3 0x14c4299805c95c7 0x14dc29a805c8a63 0x29662c58a5895cb))))) (q (q (q (q (w 0xc42573c1c705ad 0xb3a574c27d06f6 0x4c44a84aeb8382 0x23e24a8c32d064a) (w 0x4b41934aed8b76 0x11b44a2806a95df 0x2bc630986ae928b 0x1a3a579c4cd0d11)) (q (w 0xffa3e9c7d50fa6 0x14143464af5807a 0xf427280f095ef 0x2bee108832495f3) (w 0x31a57ec17f0345 0xa9257fc0a3025e 0x82c1924b018156 0x90411f82c09607))) (q (q (w 0x27664ec8324960b 0x1952369c6d3000d 0x23d2221c64f0886 0x1e4c3784b078a0a) (w 0x4a415246f18092 0x93c12682c09613 0x14641a786909617 0x2c3e1158210961b)) (q (w 0x1a92379c6f300d5 0x81c1924b118ce2 0x180c302805c9627 0x1a944da86a6962b) (w 0x2c5e0ad8326936b 0x7a23e9c7d30f85 0x171c4724b19807a 0x2c760ee85b09637)))) (q (q (q (w 0x1d023d3c7d50f4d 0x2c7e15187418f8e 0x19e2590c03d01e5 0x19e2591c7d70dbe) (w 0x131c1fa47d38fa6 0x1ecc3d54b2587c6 0x2c9e01e83fc8f57 0x195a594c5870b71)) (q (w 0x195222dc64f08b6 0x1a22595c46508b2 0x16c1b14b2d89c6 0x14fe09f853f165f) (w 0x2872598c28f15d5 0x10ec55d4a1d8056 0x2bfe0138afe9577 0x68a0d0c0290341))) (q (q (w 0xac1e841a38052 0xf4e01583d287a3 0x7420e6c0390399 0xe40e741d18072) (w 0x5be045816e839f 0x72a0d2c0290349 0xec23141cb8072 0x258610a896088c7)) (q (w 0x31a138c08d04e1 0x23c23c40c7804e 0xfe01a803e88f3 0x283a1f4c03b07d1) (w 0xec4eb4a0f8056 0x2b063358ac093af 0x2b72544c4d11511 0x89c57e4add811e)))))) (q (q (q (q (q (w 0x2c600f80b095fb 0xf62236c08708d9 0xc40da40338066 0x66601081988063) (w 0x5a2059c01f0165 0x21413441698106 0x9a62c38964836b 0x2852065c02f0195)) (q (w 0x19b452d43d98b16 0x268e14489a292cb 0x2b9a50ac30115f1 0xc045794a5b8522) (w 0x26ce2bf89b295cf 0x28424dac08b1369 0x1b5c0034a118026 0x1e36c80068daf))) (q (q (w 0x12236cc6ef0091 0x1be403540498dda 0x53638b814c80d7 0x5ea376c71d02f5) (w 0x1c7c0bd46ef8e42 0xebe3b183ae82f7 0x197a21bc771086d 0x1ee432f46f98f6a)) (q (w 0x1c763dd865e8e2f 0x10da32fc7bd0cbd 0x1e743c644378f66 0x1c863b087528e3f) (w 0x1bba0a6c7610299 0x1f843c346ef8ec2 0x1bb63f086ec8ea7 0x1d3a37cc7e10df1)))) (q (q (q (w 0x1f543c4474f8faa 0x1d8e3ea87b68ec3 0xeba0bdc7c702f5 0x1f1c38b43af8f8e) (w 0x1cae3e6872a8e2f 0x1da237fc7cf0dfd 0x1efc38047698f9e 0x1c2e3df870a8e03)) (q (w 0x1e12392c7bf0e49 0x1efc36b47718f7e 0x1ce63d687388daf 0x1a3b6c7ad0ed9) (w 0x1eb436c40078f5a 0x1c163c987048db3 0x1c1a035c79300d5 0xdc00d47078eaa))) (q (q (w 0x1de03b801a806f 0x6a3aac7ed0035 0xd400d402d805a 0xe601c801a806b) (w 0x6a01dc03b0035 0x1d400d407380e6 0x1e16413801a80eb 0x6a3c3c8290035)) (q (w 0x20e400d47899086 0x1e4e416801a8f1b 0x6a3cec84b0035 0x20f400d47ad9062) (w 0x1ed6427801a8f67 0x6a3dbc85b0035 0x211c00d47b990a6 0x1ef642b801a8f77))))) (q (q (q (q (w 0x6a3dfc8350035 0x3c03f401b9082 0x46008807e801f 0x1fa009c01300fd) (w 0x9401f407f8fe2 0x1f1e0148afc807f 0xb23aac01d0ea9 0x9401a402d8fde)) (q (w 0x1e163f98784806b 0x1fa3c3c7f50f0d 0x20343c4407f8fea 0x1e36402878c8f13) (w 0x1e723c9c7f90f25 0x1ff43d6479d902a 0x1ece40387b28f5b 0x1eda3dac8190f69))) (q (q (w 0x20743dc47b7904a 0x1eee40887ba8f73 0x1efa3dec8210f79 0x202c00d47bf9002) (w 0x1f362c48a108037 0x17ca3e7c7c50739 0x2a12115c5eb0456 0x6823eac27705ce)) (q (w 0x1f8615c82b70466 0x22a23f6c19512cd 0xe42dc47f185f2 0x9c15e47f58076) (w 0x8942f6480d8052 0x209e06c82d09043 0x127a414c28d0ccd 0x127a416c4a5027a)))) (q (q (q (w 0xfa418c82d0a76 0x16242d7403f8112 0x20e62c68666906b 0x20f62c7828b0ccd) (w 0x210601480270571 0x22fa421c37b0d65 0xcdc51f484793ca 0x44a427c9251097)) (q (w 0x17dc492485382b6 0x211e52a884690af 0x216e01d8037095d 0x28462f9822b041d) (w 0x17b2542cb150bd5 0x16e257cc20d162a 0x172445341c5838a 0x245c282890c95fb))) (q (q (w 0x2cd60ad81149667 0x254259bc5f71195 0xcdc1ce4b39841a 0xee42574b3b86ce) (w 0x11841fe4b3d90b6 0x15740094b3f88b2 0x14144844b418ab6 0x8042f74b439226)) (q (w 0x2d1613e82c08403 0x224a3eac3310fa9 0x22a25a3c89105be 0xb965a382e505d6) (w 0x2d1e17682e91121 0x22525a4c7111275 0x269c3ea4b4b8b92 0x2bf449449a786d6)))))))) (q (q (q (q (q (q (q (w 0x103436b876a969b 0x2d462e48890969f 0x124a5a9c5bf1235 0x1ba45aac5110792) (w 0x2bc05683390d9e 0xa9c55a857b0afa 0x9dc4c2873f0ec6 0x197c3a187d496af)) (q (w 0x1d8c3f14b5984ee 0x7325aec84316b7 0x1c2c37b4b5f8522 0x2d8617c86828e17) (w 0x244a5b1c11d0201 0x2d9e44e8b658b92 0x23f25b4c2770ec5 0x22b25b5c8990b92))) (q (q (w 0x1bf40584b6d931a 0x172444f4b6f8d9e 0x2dce2e488b896e3 0x443c44b759122) (w 0x21de43b8013001e 0x2dde04380830ad5 0x1a8a5bcc7010091 0x3fc4a54b7b8c02)) (q (w 0x2dfe3f882d096fb 0x13745c0c2f90d09 0x2e162df891e9707 0x2e1e05980070e05) (w 0x2e261bf837d0de9 0x1aba5c5c0fb170d 0x184c3b18b8d8fc6 0xdec1614b8f8afe)))) (q (q (q (w 0x2cc38087129723 0x47404a81430206 0x2e4e1528311073e 0xc3a5cac6e50fd5) (w 0x2e5e3a8878b143e 0x24f25ccc79b0ac9 0x2e6e241848101fa 0x64e19c81930545)) (q (w 0x157a19cc0d705a1 0x27045cec46502be 0x11ac2b24b9f92de 0x2e8e262849e9743) (w 0x160e2c184810ec5 0x24ac57e8a6b1251 0x21f442486f495fb 0x2bf64d38afc974b))) (q (q (w 0x16242c580d10f25 0x225c44f896f173e 0x263c45185c70b76 0x263e57e88a50cde) (w 0x2dca57ec4830dad 0x263c44888bb14d6 0xbe41618892931f 0x1c2434280cb05b2)) (q (w 0x5e41d686d309a2 0xc3c27780ff01fa 0x1c5c3a787610622 0x1acc3f287e30e92) (w 0x1fdc13b836b0662 0x140423d86691056 0x3b21d6c89b1132 0x58c44b84cf01ae))))) (q (q (q (q (w 0x2ac1f682d905ca 0x124c33c85650ace 0x1dfc36f879b092a 0x295425a87e50fd2) (w 0x11ec28083ad1146 0xeb645288991136 0x298e23d850114c5 0x1b3a535c5111741)) (q (w 0x1f525d0c47d08fe 0x9dc0c9498b9316 0x263c4d383ac8327 0x1f0c0ca8b56875b) (w 0x24a417584b50cf2 0x2404486847b158a 0x216444688a71256 0xeb64c783ad1046))) (q (q (w 0x24525abc7210fd5 0x22745b283ad158a 0x113c5a743ad875a 0x13bc2b283c901fe) (w 0x15ec2be857909e2 0x1c5c3b0879b0926 0x1f943f187e90efe 0x1fec52a850108f6)) (q (w 0x1dcc2364b4f905e 0xf1c22786cf16cb 0x13bc2b283c30792 0x1dfc3b0879b0926) (w 0x11ec3f287e30fd2 0x295414282830a02 0x22c441787fb169e 0x19a44e688af1166)))) (q (q (q (w 0x22f444888bb16e6 0x2af21d6c98f075a 0x111c1e8805d0766 0x2adc25184a709b2) (w 0x263e11b86690a46 0x256c27e80a310a5 0x2adc4c7813b00ba 0x148c35386a3046e)) (q (w 0x12c1af495b8cd2 0x1a9c3518237060a 0x2aea4c7c6690a46 0x263c4ad49cd88be) (w 0x181c352498f860a 0x263c4d38898957b 0x223c4ad8900931f 0x2e4a4adc305131e))) (q (q (w 0x1d0413b836b0662 0x1b943f1874f0fca 0x264447f498f8fd6 0x128a4adc3ad12b6) (w 0xa9433c80ab0962 0x1f945a387410dbe 0xcbc13b88a314aa 0x2d3e33785230d4e)) (q (w 0x1f943a081951569 0x19bc29186a7065e 0x2d3c1738b4f14aa 0x2dce2e48898969f) (w 0x2d3e5a68b4f16d5 0x2dae45285c9124d 0x2e4e152811f0621 0x2e9e009800f0071)))))) (q (q (q (q (q (w 0xeb44ad8b4f16d5 0x40c11e8b4892b7 0xc3c152839d012a 0x9dc1b583310622) (w 0x1f8c3a787e50e82 0xa925a4c7eb0dca 0x9dc19d8b4f815e 0x1c5439c81b49753)) (q (w 0xa9403480950206 0xcc45a4839d0622 0x1f8c3a7827706d6 0x1d045d487eb0dca) (w 0x5941cf40698fca 0x65c03447398662 0x21742738ab50e72 0x1d04198836b1056))) (q (q (w 0x1a63f586e50fca 0x28b24dbc9b70549 0x25a40fd4a2d8e82 0x1f9452a49698206) (w 0x1aca516c195145a 0x2ad2034c36b00d2 0xdac198839d03b2 0x1f943a087eb0dca)) (q (w 0x2d2625a867883b3 0x32a5d5c4510ac9 0x1c2e1618b0b0e16 0x2482034ca2d00d1) (w 0xf8c2574a2d8af2 0xb9c0344b0b899e 0x2ebe2e38896975b 0x228a5d8c0d71615)))) (q (q (q (w 0x2b140348bad168e 0x2eb61b388d080d3 0x229c2e48ac51251 0x1a64ad83ad00d2) (w 0x22921d6c7e30d65 0x604107495b934e 0x11f423f86d29767 0x1a44ad892a976b)) (q (w 0x1bcc38c816880d3 0x269c44e411d823a 0x1a603489170e33 0x2db236ac57d0da9) (w 0x22da4adc6690b96 0x256c45c4b6d8af2 0x1a445d889116a2 0x256e3a087ec80d3))) (q (q (w 0x144c5a8ca2b0fae 0x11fc0568494976f 0x2eee4d287d09773 0x2efe2898bbd9456) (w 0x64c10c89790e79 0x1acc4ad87e48327 0x2efc44e82e712b7 0x2eda4bcc06906d6)) (q (w 0x245c4538bb785ce 0x22124bcc06912f2 0x35c0774bc18b92 0x174e2e981fa9787) (w 0x246a2b5c4690ad5 0x19ac5c14bc58c26 0x139c4c786b29707 0x2de65bc80b2978f))))) (q (q (q (q (w 0x2e4a0c9c2770325 0x1f5c3e887410e9a 0xb9c5e34b93961a 0x2f2638080b2978f) (w 0x2e4e13b833d1725 0xaa25e5c0110f71 0x2f3e04a8bcd8b3a 0x2f365e780b31799)) (q (w 0x2f325e7c0110f25 0x145c10c80490e02 0x2c343478311061e 0x1d044cc874f1456) (w 0x1fdc35987e50fc6 0xcf41b58bc710ba 0x2f1e4bc827700d2 0x147628e86d90f21))) (q (q (w 0xc4415287410ea1 0x64c28e81230252 0xcf4515868f086a 0x21e44078bbb04ee) (w 0x2f1c44e836b05ce 0x64e4bc84e700d2 0x19ac26e8b811759 0x229c2e489291202)) (q (w 0x40a3c8c9790326 0x234204dc1490136 0x1c5404d82c31706 0x1a3c10c85170db2) (w 0x1f74188830f1456 0x1cf43a189470e9a 0x2e4c2e489290fda 0x9dc034833d0f22)))) (q (q (q (w 0x2234411891709ce 0x25e40c98901114e 0x23445c189288293 0x524175c2dd05d6) (w 0x25e40c988a71202 0x64e2828bbc8293 0x256a3c8c13901e5 0x64a411c06906d6)) (q (w 0x256e44e889b06d6 0x208e0a480691046 0x208a4bcc513160d 0x524034895b05ce) (w 0x256e5db89169047 0xbac4538b3316a1 0x208c453895b1202 0x22a20a4c0690292))) (q (q (w 0x144c39442eb968a 0x4c00887ac9047 0x22ca4adc863001e 0x208e1b58bbb1046) (w 0x1ca2583c43908f1 0x1acc5a8c7e31332 0x17fc3474b8386d6 0x2ede0a48b749727)) (q (w 0x2eda5c8c27d1721 0x22f441188af1322 0xc42034c14900d2 0x2d1c33c41498662) (w 0x2c2619d8b089047 0x2dde3e4879b16ed 0x2472584c2771611 0x2ddc33c4bb78b86))))))) (q (q (q (q (q (q (w 0x2ef620085ea96ef 0x13f4333858f1575 0x16c255dc8530522 0x56c27e4bc78392) (w 0x2f460ad80a8979b 0x13c25e9c3e51069 0x163c3334bd581f6 0xea5ecc29117af)) (q (w 0x35c25783b11576 0x30c24f8ab70aa2 0x19bc26284a30172 0xb944c74abb8a46) (w 0x139c24283051576 0x2aee173898e85cb 0xb9424284e71146 0x1cea172cb6b14aa))) (q (q (w 0x6d405987058e0a 0x86c07d80ff047a 0xc44187839d054a 0x2d1c1b58331145e) (w 0x1d3c3f2874104ee 0x226c3f586e50fc6 0x295417284850b92 0x2f562838bd485cb)) (q (w 0xb9617289a71145 0x172444c84b51045 0x228a411c7e50dbe 0x2954172882303b2) (w 0xb9441188a305ce 0x28aa0eccb6714aa 0xb962898b491336 0x1a40ec868b0d99)))) (q (q (q (w 0x208e55d86b283b3 0x19ac2d882c70ccd 0x19ac54a42c78b0e 0x1d4c3ca4a9589ba) (w 0x2aee17c8a748f2b 0x2a1e06b84d1150d 0x1a40ec86c51149 0x4d40b749a7934e)) (q (w 0x208a5b3c0ef01e2 0x24e415248238326 0x2f7649c8a2a97b7 0x269c1b58bbf1045) (w 0x2efe4cc87469047 0x12144c782d91329 0xdac0c986b30cd6 0x29520ecc9a703b2))) (q (q (w 0x144c51587d112fe 0x269c41181d91132 0x208e3a082a483b3 0x1c620bcc1790ba5) (w 0x131425141d983b2 0x1c662bb891e8ba7 0x2d324c7c4c1093d 0x11ec249499583b2)) (q (w 0x24ac3628994934f 0x128a4cac1d900d2 0x61c3fa4bdf89fe 0x161c33389370bda) (w 0x2e42df891f0c46 0x209426e8bdf093e 0x144c480866b09fe 0x1a3c42785f5122e))))) (q (q (q (q (w 0x1fb43a187dd1456 0x229c2e48929067a 0x213e54585688fdb 0x229c4ca82e70fd9) (w 0x26565ba87ed83b2 0x2a2e1d9843b07a1 0x265252ec4ff14b9 0x1fb403488bb0d8a)) (q (w 0x14641a0869080d3 0xb1c0d382ea8683 0x26a42c385b105b2 0xbae2df88b4858f) (w 0x22dc1758623058d 0x1f943a4836b147e 0x1ca428988af066e 0x22b2163c7e31332))) (q (q (w 0x224435982c70b96 0x1a44ca836b1166 0x1aca034c7ed117a 0x142424942c7972a) (w 0x1fb62bc86f885d7 0x22c04786970ae5 0x152c2a38ba6932b 0x2f8626f868096eb)) (q (w 0x138c33486c70d01 0x1b8e371871c8d8f 0x2f8e07f80fb0165 0x13ba5f2c7210fb9) (w 0x7ea5f3c7d10ea6 0x13c25f4c173042e 0x188c2d84beb88f6 0x44009803697db)))) (q (q (q (w 0x28463328a1097df 0x1ed25f8c03d07f5 0x1d8a5f9c5890b16 0x2e4a5fac57d04f2) (w 0x161c558434d869a 0x25260c889489563 0x21ec008800f0f75 0x2fde1c283249727)) (q (w 0x2c3a5fcc65b0545 0x2fee4d5832b04b6 0x5d6122817503f1 0x2ff619382290659) (w 0x229a5ffc1330655 0x15ca600c91f0b7e 0x1d2c32f4c0388ee 0x172603c2c3180b))) (q (q (w 0x183a604c35b06ba 0x5ba605c05900ae 0xa243c64c0d82aa 0x280c3c94c0f8ffa) (w 0x1be43e84c118602 0x303e3948c0e9827 0x252e1e483c31295 0x1fa60ac9990d19)) (q (w 0x97c2d84c178c62 0x1efc14387fc9833 0x307630085ea9837 0x3cc077815102dd) (w 0x307e271868082a3 0x242688c110d0d 0x3046331800d0016 0x2418085bf0f25)))))) (q (q (q (q (q (w 0xf8c3ce800d0016 0x304426683fb0d0e 0x94006800b0012 0x2f0a608c6630056) (w 0x1b3a5e1c027004a 0x5422bdc57b0afa 0x30860288027004a 0x1c8e5d087230331)) (q (w 0x1fc0aa815f01d1 0x209435d86330c62 0x9c012836506f6 0xa1c4008289100a) (w 0x305e3198c169847 0x309631585bb0f39 0x303407484ab1841 0x14401380250a92))) (q (q (w 0x7840eb87928957 0x2d141ce81a704ce 0x1f943f587490dca 0x9401482e3108e) (w 0x30443dc8801100a 0x786006800b0012 0x3bc0b180c91551 0x7844124aa981e6)) (q (w 0x20341978c230956 0x7863318289050e 0x203601380251551 0xe7c064816301d1) (w 0x1f2c4a386e50586 0x203425886790f82 0x9cc013802506e2 0x2c0048c110f72)))) (q (q (q (w 0x26943e040e9801a 0xba4554c679101b 0x2c0048c110f72 0x2f0a611c36b001a) (w 0xa3c4028c230962 0x1ee417480e90f7e 0x3400580091822 0x3a4255882481d3)) (q (w 0x2400681e10f5a 0x155c29c40e98016 0x309e02880550a9a 0x1fc1c4815b0651) (w 0x2c56b8211184e 0x1a9430086a700a6 0x270440a40538cc6 0x1ac451d87b30c22))) (q (q (w 0x19943e0897f0b8e 0x2c0048c110f72 0x205251dc371001a 0x16ec3d983fb07c6) (w 0x28ec33c84b1096e 0x200440c8053104a 0x1e34352828f0c02 0xcbc1a383310f7a)) (q (w 0xac01282e901d2 0x1ee40f087ad0cc6 0x3400580091822 0x11dc1ff4053890a) (w 0x20661b58aa881d3 0x198c56884b105d2 0x2c0048c110f72 0x27944004a3b801a))))) (q (q (q (q (w 0x1e343e0828f12fe 0x12c41748a3b0cf2 0x30443dc866315a2 0x2094006800b0012) (w 0x1eb4029801b0956 0x34005800903c2 0x7862e3880680a7 0x2460886790f71)) (q (w 0x124a255c00d0016 0x165e4c287630b2e 0x1a3251dc5c90f25 0x201a2cbc9990b2e) (w 0xffc4058c27896e 0x9c01284b1094a 0x30443dc86630056 0x30a6006800b0012))) (q (q (w 0x246088c250f71 0x2002612c00d0016 0x2a743c6828f13de 0x209430887c112fe) (w 0x340058009184a 0x1ecc23b8810984b 0x129440585c7096a 0x309425584b11852)) (q (w 0x1ee4331802b004e 0x3400580091822 0x1eca029c05305b2 0x16ec2e388151382) (w 0x2460887b90cca 0x14e029800d0016 0x3aa612c3710581 0x32401380250962)))) (q (q (q (w 0x282433c4c2b82c6 0x129c25884ff1413 0xba4172801b15a2 0xa1c14787ad100a) (w 0x1ee4331802b004e 0x1ef436188111822 0x24005800d0d7e 0x288c6074c2d80a6)) (q (w 0x2c00686bf0f7a 0x6a607c0530012 0x2427f8513156e 0x198c55bc00d0016) (w 0x30c610585ec985f 0x1afc3de8c2f181d 0x2044004800b001a 0x6a607c0530d86))) (q (q (w 0x2d242588c2f894a 0x198c01580270956 0x200417186c31022 0x30443dc8053185a) (w 0x12ae006800b0012 0x12ac3e18999181d 0x12c425a8c2e8957 0x1ee4331802b004e)) (q (w 0x3400580091822 0x30442b086cc981f 0x30b634584ab00a6 0x1ee417482e31835) (w 0x3400580091822 0x202c23b8c269837 0x19e425884a51852 0x1ee4331802b004e))))))))) (q (q (q (q (q (q (q (q (w 0x3400580091822 0x309e61688111836 0x1efc1b5828f0f19 0x2c00489e50d66) (w 0x25fc2558825001a 0xa8a613cc270f82 0x2012614c1970686 0xa1c14787ad1846)) (q (w 0x204460784ab104a 0x3461387bd0d92 0x308e02980090016 0x20446078c1b1551) (w 0xdc460887b90d92 0x309c3de8c231002 0x14c004800b001a 0x3aa029c4ab104a))) (q (q (w 0xcf43e944ab981a 0x30462a98788981f 0x1aca60dc1e50ff1 0xda439c4c2386fe) (w 0x2423d8c108e73 0x1f02608c00d0016 0x266c5a44c278df2 0xb9616f82e4985b)) (q (w 0x782617c717172d 0x12d455441e189c2 0x3a45014c3386f6 0xc9a501c02b004a) (w 0x1acc278836501ea 0x30de30c86f2986b 0x1a3a61cc2590b61 0x9741964c3b97b6)))) (q (q (q (w 0x204261ecb3500fe 0xf0c36b4ab7956e 0xac01384a0987f 0xac01280e89883) (w 0x242e380e98f66 0x243dc800d0016 0x1e32621c00d0016 0xd9c5194c45864e)) (q (w 0x58c0754a3385b6 0xa40eb8c1a988f 0x75e13381a7004a 0x310a5a7c345169d) (w 0x2c00487b903c2 0xd1c1ce41e1801a 0x78636381e09837 0xb040eac1d51835))) (q (q (w 0x1d043a486e50546 0x9d416d87e50fd6 0xcb260dc34706e2 0x30f2621c20b070e) (w 0x1e342a6854f0a86 0x241b283670d76 0x14c028800d0016 0x98c1c94c3d9002)) (q (w 0x312e10585f29893 0xe8a626c4b70cf1 0x1f943594c4f83ae 0xe7a629c74918a3) (w 0x3240758163058e 0x941b88c530586 0x200413a82db004e 0x7843de83470996))))) (q (q (q (q (w 0x786004800b001a 0x209236ec6dd0eb1 0xb020f0c1e10a92 0x19e43e0894703ae) (w 0x30ac07584d10f72 0x3400580090192 0xe7413a8027004a 0x75e40082db073e)) (q (w 0x12d400d866f15a1 0x2b243dc86790962 0x2c004874b0f96 0x75a564c811001a) (w 0x1ee433c87cb0dca 0x32407584b109a2 0x2c0048ac90586 0xb6c0138025001a))) (q (q (w 0x2b260f0880104ea 0x1aec40283650662 0x5bc35f8c1715ae 0x7842ad807f00a2) (w 0x30ae105832c982f 0xb6c603c367180d 0x9642db4c5584ea 0x310c196859104ba)) (q (w 0x14c62a878d070e 0x1fc0288b351002 0x154c60885750ab6 0x202c004800d0016) (w 0x3ac25280c9095a 0x199c0158027004a 0x14c0f0805102de 0x19e46088c268b23)))) (q (q (q (w 0x134426287b91016 0x199c2ba85910962 0x200413a82db00a6 0x1646004800d0016) (w 0x266460b8a230f79 0x140425a86790f86 0x2c2a9878905b6 0x20444008009001a)) (q (w 0x14ec2504b3583c2 0x9c02a84c50cde 0x1e4a015c0510056 0x1ef4180834712e6) (w 0x207426886691842 0xac4058501166a 0x2044400827505b6 0x3400585530f12))) (q (q (w 0xae2c881e10012 0x12c42688aa90f71 0x156006800b0012 0x3ac0648c530585) (w 0x9d416d8027004a 0xdc40f0805102de 0x154400802b104a 0xac412837105b6)) (q (w 0x144c511402b9002 0xdc416d80548b23 0x131425540559002 0x2aa60288027004a) (w 0x14401280270955 0x1460f0802b01aa 0xe7c519832f1889 0x14c006800b0012)))))) (q (q (q (q (q (w 0x75a59ac80105b6 0x251c59a82c302c6 0x19e43e586e50f82 0x14426887b90962) (w 0x9d4006800b0012 0x20920ebc80105b6 0xcbc0eb83710aba 0xac4008053064e)) (q (w 0xe2402a882483af 0x156015805103ae 0x1540878a630f11 0x1f0c4c284cf100e) (w 0x2aa440582db0cf2 0x784408802b01aa 0x14426887b90962 0x2004006800b0012))) (q (q (w 0x58c56487bc80ab 0x30cc51982e5104a 0x15440283670662 0x1ee433c87cb0dca) (w 0x202c02884b109a2 0x2401580d51552 0x200416d800d0016 0x28aa015c1e11022)) (q (w 0x6fc2db40518a26 0xa8c10d839c80ab 0x32462341d78686 0x1ff4336896a83c3) (w 0x142c24a421b8056 0x15043c442e588f6 0x9c0128c46900b 0x2c2c3d948078192)))) (q (q (q (w 0x165c2bb84b7102a 0x2423d850b0ec6 0x313a531c00d0016 0x200416182c1100e) (w 0x19b417f82b8900f 0x1a42564c81d1553 0xa45544b358a16 0xac3fe8053004e)) (q (w 0xae417d8a3a9553 0x3400580090052 0xac3fe8053004e 0x298c4028810982f) (w 0x19e43de880b096a 0x1ee460b86710ce6 0x1d6c3ac86df1552 0x2416180c9100e))) (q (q (w 0x1ff4400800d0016 0x3a440848058056 0x19e440584b5096e 0x3400580090ce6) (w 0x172417d87f881d3 0xac3fe80e90572 0x201e02980270052 0x1d2c3e58a639592)) (q (w 0x14c0138029100a 0x20723a5c02b0ffa 0xb6417188410cda 0xac3fe880100a6) (w 0x20923a5c74b100b 0x1d2c4008371187a 0x1d2c1b888250d86 0x30442cb48419002))))) (q (q (q (q (w 0x20043a58371104a 0x12d433887bd0a26 0x210440886731016 0x1ee440288070f86) (w 0x2401587fd0cda 0x2072564c00d0016 0x1f5c36f880705fe 0xa415c88051823)) (q (w 0xac3fe8053004e 0x1ef455b8a671592 0x210456482bb06aa 0xa43a583670f1a) (w 0x9c006800b0012 0xac3fe880100a6 0x1b5c1e184928e97 0x17f43e18049130a))) (q (q (w 0x19b43dc80e9096a 0xcbc1a583490576 0x2401486910d1a 0x9c006800b003a) (w 0x1ff402987f30fde 0xa0432e88050056 0x76400874b04fe 0x743eb86df14c5)) (q (w 0x1ff402980270052 0x2072074c8050056 0x1f5c36f88070436 0x1fa10dc811100a) (w 0x189435d83890a9a 0x17dc3da86c315ae 0x3a4408821b0d1a 0x20043a5827d0f1a)))) (q (q (q (w 0x1fe004800d0016 0x1fc00d867315a1 0x1ff4006800b0012 0xd5415d407f8056) (w 0x9c014867101d3 0x150c3c4421b80a6 0x202c28988110a16 0x1ef403f84ff1882)) (q (w 0x1d2c13e878d0436 0x3401587fd1002 0x201a03fc0090016 0xdc44028543901a) (w 0x1fbe400807f104a 0x207417e8a030f25 0x24005800d0fde 0x14c01380290572))) (q (q (w 0x1ee23f7c02b0ffa 0x20143f7866d0a86 0x2c006802b0ffa 0x1fc41283710012) (w 0x266c00e407f9002 0x1ee440588070a26 0x1ef4402866d0ce6 0x1d2c13e878d0436)) (q (w 0x3401587fd1002 0x1fc40880090016 0xcbc6088690803b 0x7415c82bb156e) (w 0x14c013802900fe 0x1e3410d87bd100a 0x1ff4400874b04fa 0x24005800d0056))))))) (q (q (q (q (q (q (w 0x7426787b2803b 0x171c004800b001a 0x2c0048aa90f72 0x11fc3b1401d801a) (w 0x28ec3dc40278502 0x92c11f839c8057 0x1fe4cc875880a7 0x97c0e6421b8d1e)) (q (w 0x150e0a386b28497 0x79a3a5c4650bd5 0x20542e487f90382 0x7401280290b76) (w 0xa620b874a804b 0x1d2e00e84d11785 0x343a580250f71 0x1ac2012c00b0012))) (q (q (w 0x36c16b474b8c26 0xd0c0cb82aa8fdf 0x161c31c8c308687 0xbe417a802a8fe7) (w 0x340058009004a 0x2f744b34009803a 0x64413c82a68017 0x1efc559878c801b)) (q (w 0xdc139827504ee 0x16ca00ec0090072 0x16ec3ce85870c46 0x9600480390076) (w 0xae1e483c31291 0x6822d9c3470d29 0x1a5615b82bb05fa 0x1fe629686c90d45)))) (q (q (q (w 0x27f23fec6110b71 0x200600480370076 0x3aa402c43b0835 0xf3c4c7480789b6) (w 0x204622383d09017 0x205609f81330651 0x181a40ec00912a5 0x2402e46078012)) (q (w 0x2096004895480bb 0x286a420c0091391 0x2458a49498012 0x2546004895092a7) (w 0x2b92298c0090a61 0x244da49558012 0x26d60048b3c92cf 0xea3fac0090fe9))) (q (q (w 0x2442d403b8012 0xe6004803890b7 0xda03bc00900ed 0x2403940378012) (w 0x27260048a8480e7 0x2ce203ac00900e9 0x2457c4a038012 0x28ee0048ba69437)) (q (w 0x2fba531c0091579 0x245ba4a858012 0x260048c089553 0x2ade046808903c9) (w 0x2af60b385150acd 0x2b2613a82db0581 0x1db6206876d0e29 0xada568c59917f1))))) (q (q (q (q (w 0xaca572c0c50ce6 0x16ba159c2bd0cc6 0x1fd41448a11076e 0xaf614685870516) (w 0x4400780130f7d 0x175c38b4a1190ce 0x1f5c27884ef0612 0x16c22ebc7d10ea6)) (q (w 0xd743534af9837e 0xd644204b158c0e 0x1a9259cc6a70d46 0x14cc298884106ae) (w 0x18bc5544b3d9672 0x641da88350b6a 0x28441358a0c96eb 0x1740af856f0a8e))) (q (q (w 0x1114507852f12de 0xf8c23b8b2516ea 0x2842514ba790ce 0xf644e087bf0cc2) (w 0x57c2a38a110c5e 0x2c945ba8ba712de 0x219c1f184c708ee 0x16dc1298650974f)) (q (w 0x28425eec62f1787 0x111c5ee85470a96 0x2c945ba8ba707a6 0x2c9623b886707c6) (w 0x20d4068858b0071 0xf8c4b789c10b6e 0x2bf62408afc96eb 0x2e9e224813f00b9)))) (q (q (q (w 0x19ac5eec4c3093d 0x302638f87e897df 0x16643b14c1197d6 0xa5414b87be982f) (w 0xd441a9805c9843 0x30c610685f0984f 0x92e169824b05a1 0xd54619c2890649)) (q (w 0x310617b8682987b 0x311633980c50945 0x1344b281a3156d 0x311e3158a7c956f) (w 0xf42627c3b51021 0x19843404c55876a 0x316608884fc98af 0x194262dc3b507a5))) (q (q (w 0x220c3078a371526 0x234026804f0b0e 0x144c54c888b011e 0x222c447887b10de) (w 0x1b1436086cb07fe 0x224027848518b6 0xe7a51bcc57011e 0x163c5554a9380fe)) (q (w 0x13403880b90f0e 0x128c047808d00de 0xed462b86c10d8a 0x1a5c51b8873093e) (w 0x257a3c3c661009e 0x21cc25187870172 0x1e1e3308697146e 0x1340278a7d1479)))))) (q (q (q (q (q (w 0x7a251bc08f011a 0xfe442f8ab70cfe 0x162c51b85ab0b52 0x1e1c04680890b0e) (w 0x21fc2de8a3487f3 0x1e1c0278c5b07f2 0x16f41fc887e8b53 0x16a426c886f18aa)) (q (w 0x11b21fcc787009e 0x173c35745a98eea 0x166c249478789de 0x28de088832a946b) (w 0xfa251ec3f914fd 0x3444af4a7d8772 0x289a4afca3d10fe 0x257c1fc88871616))) (q (q (w 0x29a21fcca3d10fe 0x1e7a4afc2e3154a 0x1a642bc85a113a6 0x17d4047808d1106) (w 0x28a430083c7111e 0x135443984df10de 0x311c54c4699932a 0x265426f886f0d32)) (q (w 0x221c36889948d33 0x1a3a34cc6c90d32 0x2344b646d1866e 0x234505496d811e) (w 0x221c270886f011e 0x17aa4e9c99509c6 0x1a34505c4010bea 0x2d7c16a4a2789de)))) (q (q (q (w 0x1b0c4e94a2985a2 0x31344cf886e93a7 0x23c04484cb12be 0x21ac07a89aa933f) (w 0x1ca45f5832f10c6 0x21dc2858b351446 0x1c454485410726 0x1a64445806f00da)) (q (w 0x306c4f24a3d93a6 0x1d844cc8a3c94d3 0x274c44786b30fc6 0xdc45448866947b) (w 0x28f64e9888f147a 0xfdc3bf83bf0931 0x12dc4f2886f0fca 0x35c256877d10ce))) (q (q (w 0x22407980f10156 0xfde4af808f0116 0x288c43f85c3153d 0x1f8c36f8999133e) (w 0x142c23d83f70fca 0x1bc038854110ee 0x223c51e888700da 0x257e34c888b13a6)) (q (w 0x3ac1b18aff138d 0x1acc43380d705e2 0x11ec1fb895f13ca 0x1c42a088770a16) (w 0x1bc036804d0096 0x222c242808b0112 0x223c51e88870d32 0x146c348408b93a6))))) (q (q (q (q (w 0x22e265808a87ef 0x265426a84d314ad 0x221a26ac08b10e6 0x146e26a86cb0b8e) (w 0xa9234cc6cb110d 0x26561a3895f84ea 0x146c43784d314f5 0x21bc518808b10e6)) (q (w 0x22e26a86990a36 0x136426ac3010d0d 0xc040f4451b8cd6 0x2340448ac9034e) (w 0x13444c146998e92 0x1f94433869910c6 0xdc4358886706e2 0x27bc433487390ce))) (q (q (w 0x171c2588aa2933f 0x1f9436f86790b76 0x21cc44382e3133e 0x21ce433808f0112) (w 0x171c43f89c110dd 0x18444cfc3f90b76 0x5f40f449c790e6 0x274e046808903d6)) (q (w 0x1a644f7c7d7127d 0x27ac4f2469986e2 0x258a51ec5051463 0x7a44e981d1057a) (w 0x222c34c886305fa 0x194436285f50c1e 0x18444e388870caa 0x1bc026804f10e6)))) (q (q (q (w 0xfe4047808d0112 0x2914333469990ce 0x199a439c66d07f2 0x17cc27e88530646) (w 0xfe402580170832 0x19b432288730d2e 0x188c2df887e8097 0x28f402588768d2f)) (q (w 0x1c4045887b0bea 0x24fa025c06d00de 0x65413a83470fbe 0x12c32a407185c2) (w 0x218c34b808f011a 0x1a6442f85f500e2 0x267c443404b90ce 0x13c30786970096))) (q (q (w 0x222c34c885f009a 0x13e34b86508097 0x217c025808f011a 0x234530408b8d32) (w 0x30cc4354697811e 0x176c197833703da 0x1f8c4cc87a70d1e 0x220c2bc86970d62)) (q (w 0xe4c03888630116 0xdc403786ad00da 0x222c34c885f10ce 0x13c441406d8096) (w 0x222c025806d0bee 0x1a6442f808f011a 0x21bc2728aac8097 0x1a6442f86690b96)))))))) (q (q (q (q (q (q (q (w 0x1a6442f8a490096 0x21fc52f885e8097 0x133443785bd0b96 0x13e33682f30d0e) (w 0x217c43f82ef142d 0x13c44385c90b76 0x21ba027c08d0112 0x171c42f887f1266)) (q (w 0x1b61fc85c90b76 0x297c53b8a0510bd 0x68a037c06d110e 0x217c17b8a4b13a6) (w 0x221c037887f0b7e 0x136026804f00da 0xf4a027c21d0369 0x134025406d8762))) (q (q (w 0x136360896c8097 0x1be02586e7111d 0xe7c1d282410369 0x2261b38a4c80e3) (w 0x22e06286730575 0x221a046c3e31561 0x8342f6408f94f2 0x19c41aa86aa843b)) (q (w 0xfe60bf81a08483 0x21fc5538acd011d 0x23c025888f009a 0xbfc343404d80de) (w 0x23c360804c80df 0x72a025c04b111e 0xdc4564404d8306 0x1a5e19e868e811f)))) (q (q (q (w 0x1a6606282fb0571 0x1a32373c33d1875 0x44a3efc513185a 0xbc41694853802e) (w 0x290242fc28701ae 0xb6c541486382ca 0x28ea435c34710cf 0x12c4dd486f8022)) (q (w 0x228c0e0891a90e7 0x233c33488cc90f7 0x4c00887f490ff 0x1fd64ff804b001e) (w 0x4400780130f39 0x115c1ff479d8096 0x161c5f9445787f6 0x221e12c8bb29107))) (q (q (w 0x2fda0bcc21902f1 0x18d45944219851e 0x223e2c78c309117 0x712414c6731051) (w 0x18bc57c41c58b16 0x258e2598a6a9267 0x1a524b6c8131749 0x1ab40ec46958cda)) (q (w 0xae010802a83b3 0x267e025812f00b9 0x762413c293104d 0x12c43741d98536) (w 0xb4a4ddc26110df 0x3c42d8a850cfa 0xe2c43980110026 0x19f60258663071a))))) (q (q (q (q (w 0xf4a4e3c15d08c5 0xf4e1fd83fd0882 0x1ef21fec5bf1149 0x12c0088013001e) (w 0x274e2de88f08883 0x1aea502c4df07e9 0x15742204a178c7a 0x238251dc6690ab6)) (q (w 0x285a520c3890662 0x156c2204a178716 0x19a41c6838b148b 0x2b545738adc9493) (w 0x96c2f685bf114a 0x584312838f00fa 0x5842ad844115ae 0x292e3348a490cc2))) (q (q (w 0x242c280847b185d 0x207c56b88e10aa6 0x9d41b2888910aa 0x248c2bb8161148a) (w 0x21fc33588ff1496 0x22ec33b89151492 0x2caa40fc66d0cd2 0x291243fcae704e2)) (q (w 0x290419888e1070e 0x19a433688bb103e 0xcb40c081cc903f 0x18cc51d4a4185ee) (w 0x152448e881f0d76 0x4ec1b1481f8cd2 0x198410589509477 0x3ba4a8c04b0cc6)))) (q (q (q (w 0x29160b78135007a 0x207a524c1bd059d 0x142c481481f8d82 0x2a124bcc97911ee) (w 0x2252525c04b001e 0x304c3464a4d832a 0x22ac13e88a894af 0x295a530ca5714bf)) (q (w 0x16f445a4a6b84fa 0x93c2298a2094ef 0x1d4c35986af09de 0xc9c4554a2192fe) (w 0x29ee2df889094f3 0x28942fa85ed116d 0x1acc3f189990d1a 0x22ec330836504b6))) (q (q (w 0x193a53fc66d0cd2 0x17d445b85ed04a2 0x142c330868d144a 0x19b445786691176) (w 0x1b5452b4a838cd6 0x22ac2fa830901fe 0x20bc33089510bd6 0x19a445d850b0ff6)) (q (w 0xc26335866d115e 0x22d44558c390659 0xc2445b86130bae 0x100407a814b1276) (w 0x1abc27784f108a6 0x1f444bf87530d66 0x19842858a7f1506 0x19ac457882f0cc6)))))) (q (q (q (q (q (w 0x19b433488bb10c2 0x295445543098476 0x21ca2ebc66d12a2 0x19842d885af08c2) (w 0x150445846d582c2 0x289253fc8b30a16 0x144c53f4a85951e 0x19a445d866b115e)) (q (w 0x1f8c35b4a7f8cda 0x2a1254cc7631513 0x19b433488bb0c22 0x2a1445d4a9f94fe) (w 0x2a1653f866d0cd2 0x19b42a5854712b5 0x22b456788b09547 0x1f5c3bf89c10aaa))) (q (q (w 0x2a8c4ad88b30d1a 0x22ec2fb866b115e 0x16bc2308a7f0cd2 0x184c45a8661153e) (w 0x22aa552c66d150a 0xf9403487ad13aa 0x118433686630abe 0x22c423d8308954f)) (q (w 0x96455386cb0a82 0x2a9403c893307b2 0x22d42d885af0daa 0x198454f8a850c26) (w 0x19b445e866b115e 0x2a744f486d08613 0x19f453588a8950b 0x18cc56b86bb1156)))) (q (q (q (w 0x1574458895b08f6 0x19ac45785530ab6 0x19a445d85f70af2 0x19b41848a7f0d82) (w 0x2b5c1c58a608613 0x1b5453b4a6192b6 0x29ae33686c10d76 0x17b422f825b12b5)) (q (w 0xc2445b86610bd6 0x22c253bc1610cda 0x21fa54fc47b0aa6 0x2a7c53086c100fa) (w 0x22b453b85f50c0a 0x1b5445a857714d6 0x22bc36086bb02c2 0x22dc33488bb0cd6))) (q (q (w 0x21fe53f866d0612 0x10b42a183c71289 0x15945d585670926 0x218433588af105e) (w 0x1abc359824f14fe 0x2516336887f117a 0xd9418485d7116d 0x2d8a530c66d0d66)) (q (w 0x22c40348beb013a 0x58c0af8555142a 0x1a404e810094d7 0x22c401e811b17d6) (w 0x117c2a88b3f1392 0x24ec3888a6b12b6 0x19ac457882f0a86 0x29fc18488b710c2))))) (q (q (q (q (w 0x29844e886b3049e 0x1abc33089c1116a 0x12c336887f117a 0x2cfc01e8a7a94d7) (w 0x13bc212846c94f7 0x155437988b10ee6 0x15a453d895b0282 0x274452b8a6114d6)) (q (w 0x22b44e088b50aee 0x19844a284b10966 0x218433588af105e 0x1e6c3a987d70efe) (w 0x1abc359824f0fb6 0x29fc34687d112fe 0x21fc45e86691176 0x22aa4a2c5610cda))) (q (q (w 0x15544ad895106d6 0x251423d88b10aa2 0xc2445b866b115e 0x1f444bf86b306ca) (w 0x21fc45e8a7f0d1a 0x251633686691176 0x251445985d71545 0x1f444bf86b306ca)) (q (w 0x29fc18488b70d1a 0x19a445d887f117a 0x266454149458cda 0x175c2a087e31162) (w 0x22f418488b70d96 0x25142fa8a7710fe 0x19ec0f145d78cda 0x22ac2eb80690c9e)))) (q (q (q (w 0x21fc12c82510416 0x25142fa85ed0f8e 0x19b418488b70cc2 0x1ca41978a788baf) (w 0x27943f189990d22 0x19ec16888a914c3 0x21fc45e8a7f0cc6 0x57c33488bb14ee)) (q (w 0x117c2eb895b02b6 0x22dc4a285f50bd6 0x29ae33686610612 0x1f4453cc97f13c9) (w 0xc9c197869114f7 0x21fc45e8a7f0cc6 0x56c53b86691176 0x17ac22f85d712b6))) (q (q (w 0xc2445b89450bea 0x210a541c66d0cc2 0x29fc54188ab16a2 0x19a445d887f117a) (w 0x894138487f8cda 0xb4417b864f1507 0x57c535887f1152 0x29dc22f85d712b6)) (q (w 0x25142fa85eb0bda 0xc2445b86630cc2 0x5845bf45d78cda 0x198c314895b02be) (w 0x11943368309116e 0x22f243fc2bf0bae 0x21fc454862514c2 0x56c0b08a7f0cc6))))))) (q (q (q (q (q (q (w 0xc2445b862912b6 0x175c23286691176 0x1a445543098cda 0x33606680728baf) (w 0x22b222ac455160d 0x16ec45a487f8b8e 0x22e417188a8928b 0x29ae085832a94c3)) (q (w 0x142c3464a778cc6 0xa5c14a87ac94ff 0x2a7e06c82d68f5b 0x105600c84150421) (w 0x117622e83b70835 0x2a8e332815f17a1 0x2a960258b150d45 0x83e2c7825b041d))) (q (q (w 0x17ba37fc6ff0e11 0x1e32107c5eb041e 0x12c008800f0026 0x14ac297805c954f) (w 0x9840e5452b8096 0x14be33285b5106a 0x16c2555c161162d 0x12c16985b5138e)) (q (w 0x12c0098bce938f 0x12c30385ec955b 0x2c1e2898a24956f 0xaca03fc07f0da1) (w 0xd8258ac237046a 0x309a58bc233027e 0x6b44874b298096 0x11242534b2b918e)))) (q (q (q (w 0xb5a59fc661088e 0x1ee25a8c6bb1376 0x15742ad80111682 0x156c00747b98096) (w 0x1ee602587b90aba 0x2d7e02580131795 0x68a5b1c2f50671 0x3dc37b4b7f8466)) (q (w 0x13142524ba58092 0x1494290805c9767 0x18042f74bcb8096 0x29b617a8a6c979f) (w 0x4c008803b0b6d 0x2f46025886f001e 0xf8631683e10b6d 0x181a40ec04b1039))) (q (q (w 0x12c02e46078096 0x118e025846280bb 0x2102412c04b1049 0x12c4a448418096) (w 0x2ae60258ab89293 0x14c24a9c04b12a5 0x12c4aa45318096 0x2d060258b4092ab)) (q (w 0x3a009c04b0025 0x12c008400f8096 0x272602589c88023 0x286a501c04b1405) (w 0x12c5314a1b8096 0x2aa60258aa894c7 0x2ce2004c04b0011 0x12c59e4b398096))))) (q (q (q (q (w 0x12e0258ba6967b 0x3a5b8c5bb16e1 0xc925d3c6270c52 0x1740ac83570406) (w 0x1d3c5744bf3822a 0x6a46124bf78fc6 0x292a0d4c2e104fe 0x1b2459e4c2781a6)) (q (w 0xad418182ba967b 0x30b635f8b388607 0x1bd2617c35712a9 0xd5c02e4c318806) (w 0x8240084c3386b2 0x30e612a864e8413 0x26863ea85771341 0x1a8c623c60b0011))) (q (q (w 0x14d40044c578d4e 0x2b4a62ec6a50d46 0x311c62e4c5f89b2 0x2c4a623c9490cde) (w 0x111c02e4b1386ae 0x31865608bef0276 0x2102631c1c105a5 0x904632c2b70182)) (q (w 0x3192633c67106aa 0x292a350c6710d42 0x18c656b86bb0c62 0x15a261bc61b186d) (w 0x19045254c65937a 0x14ac251463f8c7e 0x7243fa4c6989ae 0x266457b47f58b62)))) (q (q (q (w 0x162c2c4803698d7 0xa1c1778a4898db 0xf9c007803a98df 0xbbc5754c7187ca) (w 0x1c940244c73850e 0x193411882708e4b 0x18bc52542318caa 0x18dc5254c758c5a)) (q (w 0x4c3db46378c72 0x9543294c77801e 0x31ee06c8c6c98f3 0xf942dc4c7d92de) (w 0xbd401f80ea98ff 0x1fbe1c687ee9903 0x18fc6368c7f006d 0x18fe3f782d7153e))) (q (q (w 0xb523f7c3e50075 0xf744984c8381a6 0x321e0de82d4990b 0x2a7a5f2cbe50621) (w 0x2a7e149800f0392 0xb5c31f84ad0389 0x1fbc2dc463f8392 0x72431f86650522)) (q (w 0x18fe2ae855b153e 0x84254fc5c9175d 0xa3c1968aab0452 0xa444004baf82b6) (w 0x1afc62348018526 0x162c2c487be9913 0x15742ad8a4a9917 0x19cc3334c8d92de)))))) (q (q (q (q (q (w 0x45e0988116991f 0x2df2648c3e30b6d 0x3145d94b7d81f6 0x67c1594c938ce6) (w 0x11144aa8009192b 0x131464980c50946 0x13146224c978ce2 0x161c31a89c09933)) (q (w 0x12c44c482a49937 0x2626253849f0156 0x3a6338828901d1 0x32761ad860d1621) (w 0x29f263bc01118ed 0xde449d4c9f88c2 0x55c196437786ee 0x2ca4535437982ba))) (q (q (w 0xa242f6860312a6 0x42c09d832a94d7 0x328e2c586669943 0x24821fec3fd1239) (w 0x2cac44e4bc5978a 0x249c5db88a49657 0x3c409a80c6976f 0x9dc4ed4ca581de)) (q (w 0x329e03488e093b7 0x2d2a089c12f0225 0x96c2f64ca983b2 0x16fc44c4cab84c6) (w 0x1f4a657c8f9195b 0x16c1b04cb1868e 0x12dc47d436180b2 0x16f448f4cb391da)))) (q (q (q (w 0x28c0894cb591e6 0xba416d88cc8227 0x32e617d82b6996f 0x248e49186131239) (w 0x1544009800f10b5 0x293652688aa9977 0x200a65ec07d071d 0x9dc0a4497792ee)) (q (w 0x22e413b83108293 0x8041074cbf91be 0x2ca415d4cc184c6 0x31e61318c789987) (w 0xad2662c0a900e5 0x4fc15d4cc785e2 0x1a44714cc9827a 0x33360ae8a4a9997))) (q (q (w 0x3312661c2891985 0x216a662c6650b1e 0x333e3338297052a 0x17c2668c4b51139) (w 0x289456f4cd3840e 0xdac46e4a258d22 0x33561b588e095bf 0x335e46984b911b1)) (q (w 0x44a66cc1c905ad 0x2b0c52f411382b6 0x336e08984fc94bf 0x17b2067c0cf006d) (w 0xc5266ec58f0412 0x2d5c1874cdf867a 0x338e1b888be99c3 0xdac52a8b570625))))) (q (q (q (q (w 0x33663318cd899cb 0x247224ec49d141d 0x16ec3ce4a0f8b76 0x17ac12e85f099cf) (w 0x33ae289890e99d3 0x2332050c0a1006d 0x1c940cc4ced84fa 0x1c964ba87fa8333)) (q (w 0xc54188824703f5 0x2a9c52a8c76848f 0x33be17488bc92eb 0x236a0c5c2090315) (w 0x144c46a420986d6 0x238a678c8e111b2 0x29401b4bad975a 0x33ce23083e8814b))) (q (q (w 0xb5267ac6130411 0x2b7a67bc86f1496 0x311256fc6b319ea 0x20043334cf589ae) (w 0xcdc1a388aa9003 0xcdc51188aa99f3 0x6b456d4cfb8d22 0x13f45e680a695b7)) (q (w 0x33ae675891c814f 0xd9c4644cfd91f2 0x2efe5df872899ff 0x2282680c1c9059d) (w 0x23ea681c9210b92 0x8341964d058a26 0x34261b888c89a0f 0x342e23084650b71)))) (q (q (q (w 0x2282686c3711195 0x341a687c89f0c26 0xc8c2f84d07852a 0x34463608ad68647) (w 0x2f340148ce90025 0x34564f288ca9a27 0x23a2497c2e3125d 0x6f41324d17896e)) (q (w 0x346e1b888cc9a33 0x347645781951131 0x23da56fcadf0d5d 0x237268fc8e50972) (w 0x184c68a4d218bee 0x341448846138d5e 0x231c28988c29a0b 0x348e14486669a2b))) (q (q (w 0x34962a885550025 0x22da693c2290be1 0xdac5d64d299446 0x34b61a388b89a57) (w 0x345e68f84b51a2d 0x63c13c81ab0dd9 0x6ae3148950831f 0xa3c61046ed9956)) (q (w 0x2d7e0078b5e9843 0x28da4f5c9eb0d61 0xe040084a37852e 0x144c4744d1f8706) (w 0x107462c4d2f91ca 0x346e68d892898b3 0x34c619e8277061d 0xfe2699c7ab0fcd)))))))))) (q (q (q (w 0xd3c1fb43f9844e 0xfde103805c869f 0x34d62ff83490d1d 0xc9c192810b07ed) (w 0x2e261a08b889a6f 0x34e633880090d55 0x2ab269dc4730895 0x2141d14d3d801e)) (q (w 0x14842254d3f8106 0x180c2098473079e 0x11b40b285688897 0xe045af45219276) (w 0xa545014d418706 0x82c0074a038b1e 0xa5c2a8832d0aaa 0x19bc4c74d438222))) (q (q (w 0x14863ba8520931f 0x1dd600d85130f75 0x236a6a2c413111d 0x10641154d478e52) (w 0x18a466e422b8b1a 0xa62c780290022 0xcfe2ff833f0d1d 0x126c24980af148d)) (w 0x25063088940948f 0x352628b85fd0d19 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,14794586003383372529668),(4,139101912670389),(5,4612100382032457539620),(6,1387139475112747028),(7,113261375897747),(8,113261375938718),(9,113262785314974),(13,954869784503271508),(14,9408713264989821378611),(18,1058452575932792953),(19,1878054926387961875),(20,1062978719373877406),(21,210470662604424519479910858758),(22,106663500726279),(24,10847144907794660253730),(25,1468216364308684866),(26,106663500726409),(27,106663500767378),(28,106663836401810),(29,109414427410578),(31,13423149193),(36,14610163604140780027908),(37,130306960498860),(38,819753550150434983),(39,1369127825113989160),(40,14020088499304699224117),(41,1441184869865873447),(42,1071983718196175017),(46,13691617436),(52,1144037462735388731),(53,14942214005766452543494),(54,116561924382917),(55,136905573990581),(56,96725281459813916304801824),(57,106663500832914),(58,106664373272722),(59,113812473921682),(63,176480005750843),(68,1396148323836420118),(69,959370086871089316),(70,15772475593),(71,1396185707164639270),(77,1270064574820999191),(80,106663500767381),(82,106663500800151),(83,8117553791813754970268),(88,1243022086335799314),(89,1243039678521843730),(99,954862087519248530),(101,152834129715218),(102,106663500832919),(103,106664910143639),(110,9002984002600916426903),(116,1139513522209980564),(137,12483518613),(139,981888635099136155),(142,237708063293524588113007083526),(164,1414164371814653978),(166,15975159608603635302422),(168,8265114223706931101832),(180,1297089471455674396),(183,123156108132508),(186,1342104577746755623),(188,1342132618984276011),(189,127243058301481241373081635),(197,581900130373797246123438792862),(199,124825391345871549815398435),(201,38388006895682099480059957),(204,1541591888941272553707278082113540),(208,94569275629730),(209,98967590576290),(210,98967590600869),(212,1396185707164540963),(213,1103511114074251439),(218,1369121227842879528),(219,6789190041979644567688),(226,1071983718196175011),(229,819750800968704162),(230,1035923583082487970),(231,1035927981128999074),(232,1035927981531652258),(234,792319406362154828956076138533),(235,96725429042773705840017453),(236,1008898684031033397),(240,972858892499558423),(256,8781713157803979694253),(260,1035930177400258623),(263,71939794188730202729169068),(268,1148521271623344298),(269,176480005750844),(270,8781713157805590405283),(277,1071985918628880557),(280,1153052360450621608),(288,1139540462862295221),(291,6369414459848786694579663816376346),(293,69520023853916902279889046),(308,129208120066218),(312,97318457409704),(332,73752813762583294704369810),(345,846777897163456660),(350,8781708652003919814830),(355,21542985790),(370,12544348970109601751060),(373,102762052371028396944760900),(385,5030641760827022220718437366562980),(388,16712114228),(401,71335294344902343807885467),(412,104465954169010),(415,208915598368813),(416,1711436584387567645),(417,1387139475112828948),(422,208915598319661),(423,1711436583582212125),(432,138552223965370),(443,118477608298068373619736582),(444,842270998262964375),(470,27918327870),(471,127243058445614023782727747),(488,112163609419970),(489,7969948313477736579208),(492,15503581347),(496,127007486189734),(500,1035941177416278210),(507,1058458075168858268),(508,11476992165),(510,138553901514876),(517,7343049350197241128486661276581930),(522,7637866384454172639403),(533,11437260579666835972118),(539,128452353245149422426865732),(544,1135020367473262716),(545,140753461944496),(549,1058466323251175625),(552,210015244394575),(554,123159329726664),(555,972891332455989384),(557,140753327743152),(558,119860459299015),(561,131404995747998),(566,1513254010252525640),(572,1008921229322191048),(590,134705007075522),(597,8265114208313365659784),(612,16712106209),(618,136905573990569),(653,136903493492905),(654,1947341606001797778061369811271684),(656,65139311441829538953525073843513851910),(661,123709890928812),(663,69822771871700018730959010),(664,139103322218668),(671,9298167940976408502452),(673,210015244001311),(693,12986944725439193096224),(701,1751954682080706564),(705,1878059874593038386),(712,1711436584387780661),(715,126035128795223068785655858),(724,1765455589385273416),(726,69823841800875090709463190),(729,1711436585126035509),(745,134155184283796),(747,9371954898027645567028),(755,72241988714110318246510746),(771,139104127639708),(777,1720503712730832999),(792,9445881488110425194647),(795,1076489519061254295),(799,9408911461309530693807),(815,237501088940082),(830,9408961008603086971063),(842,75262569062031781549850772),(843,1711436585125765173),(844,9002970474208640180388),(848,9335119975917104308402),(867,16980582625),(871,14351864145614343290884),(872,208915598770235),(873,14499438098204019703812),(874,134706148204735),(875,14647012050793696116740),(876,14794631044877875544068),(877,15089787958356128956422),(878,176480005619765),(879,3449209),(880,3481897),(881,187473309876274),(882,3547457),(883,37782916625420250870333460),(884,14315015698961427202052),(885,14499483139698522718212),(886,9039967574837524127919),(887,130869835760325128897200163),(888,14942204997467551956996),(889,14351918195407746891782),(890,1582216129875072045039775274549252),(891,14610172612439680614406),(892,227055728476210),(893,12544348973408136634373),(895,2285845),(896,3252501),(898,2498837),(899,3350805),(901,421968579602586680979013575409718811295750),(903,3186971),(904,3219739),(907,231453774987314),(908,139653412798563),(910,235302065684530),(911,3514715),(912,3547451),(913,1724210330074572507794143667339268),(914,1387207645035118597),(916,208915598639163),(917,3186987),(919,3285291),(924,11806353088777319522335),(927,3416373),(928,3449141),(929,3547445),(930,38387453335714659312222246),(932,3449143),(933,1720444883825385534),(934,3383611),(935,3416379),(937,3383643),(938,106663500726277),(943,1724912746170351648),(944,3416411),(945,229254751731762),(947,2761035),(948,3219787),(950,10441334570166161858626),(952,3252569),(954,67707668191693884584075357),(958,36573400640615597048528916),(959,3449173),(960,824258248953872534),(962,106663500726289),(963,945890766783391141358199332946),(964,981891382267494490),(966,873800593164091450),(968,8154433759264740901000),(969,873790697559441448),(970,2892123),(973,3514721),(974,1035941175671111782),(976,3416421),(977,3449189),(978,3449191),(979,3416427),(981,3481963),(982,873801144128135220),(985,900826588974825544),(986,1053948976305422442),(987,1144020968852832382),(988,140204376965240),(989,1008912980031717472),(990,1135013769598091388),(991,873798394140835894),(994,2629943),(995,12080996517),(998,127006680727720),(999,1400653572999675952),(1001,4612231013361833705528),(1002,169328750534697),(1007,4612231013362437890104),(1008,73751264213560905136619668),(1014,227056332455986),(1015,127006948999314),(1016,1121498024120860724),(1017,1062978720179380399),(1018,8781690634857973473438),(1020,1139544861982859477),(1022,1040455772025438319),(1024,1099002568188117175),(1026,981897982089142466),(1027,7859218286896368222344),(1029,1098999269653323977),(1030,25301082174),(1032,130305551278274),(1034,995399983804268701),(1036,572023679035596856),(1038,1139541013624758459),(1039,1148554810620690556),(1040,8781713157805590323373),(1041,15532428756830967447572),(1042,139103053766828),(1043,104465954168979),(1044,124259109609619),(1046,1098997070629994653),(1048,623995532539951399431013236932),(1050,130857387475139),(1052,134156190769330),(1054,134156190654627),(1056,16980484252),(1057,210015244214327),(1059,210019204644991),(1061,208915598762043),(1063,1715924790516776992),(1065,878304192523108507),(1067,1144042956669296749),(1069,118760276246674),(1071,12282405030),(1073,1967586873171628421755029856239620),(1075,1387141674270367780),(1077,1387177408398270500),(1079,113261375971486),(1081,113262516822174),(1083,981897980142665818),(1085,9150409311109021220904),(1087,109963243364404),(1089,127008827916394),(1091,102266125508775),(1093,1148547113099509926),(1095,1062978718233223331),(1169,9298212981914779746415),(1174,73751411792017094171631673),(1175,100066833408057),(1176,1040440377856123049),(1177,127008761045161),(1178,14497136823),(1179,1071986469458452675),(1180,3121461),(1181,14462598659850004201478),(1182,1582191371073917402547305542893572),(1183,208915598770229),(1184,72238003757969350398009399),(1185,1139540462862508220),(1186,126455917781044),(1187,3383607),(1188,140754468643004),(1189,1724175665335251888982071854546948),(1190,1062978719374139562),(1191,13490503830),(1192,9039976582034362949807),(1193,15906726044),(1194,139103053717676),(1195,134156191064242),(1196,12544457057050414456914),(1197,927840490963058740),(1198,1630363545428901930),(1199,11363464596172743024660),(1200,1342104578082299938),(1201,1585320400853246025),(1202,140754199945385),(1203,1153060609203863713),(1204,17614096474918247351157474233877225490),(1205,136905574064344),(1206,569483248557709473859642834972),(1207,127007888842902),(1208,127008761258150),(1209,37782326334113491792052265),(1210,14094456499881630875806),(1211,1387210943570026501),(1212,1008926177526521949),(1213,1153058410180911317),(1214,1711436584387829820),(1215,3383679),(1216,210564597612600),(1217,136903694655657),(1218,3416405),(1219,228706539470904),(1220,4949452701290824713888526644977714),(1221,170978017976361),(1222,140754200461513),(1223,1139531666299625668),(1224,17181909205),(1225,136903694672053),(1226,11363757330148522106900),(1227,16711852216),(1228,3416445),(1229,3121529),(1230,140754603008190),(1231,112161730027669),(1232,3800398606792762212393),(1233,1139515171880214682),(1234,27717001278),(1235,12544200351321898524740),(1236,136903493492920),(1237,855787295844245658),(1238,139650796011694),(1239,140754200232117),(1240,628931273101677823104461815962),(1241,13208440772759499882534),(1242,1022435873541767314),(1243,11843079942089057124372),(1244,1720444883825188926),(1245,131405465313438),(1246,23690469486),(1247,1040432131384615062),(1248,130857387704521),(1249,1071983720075288745),(1250,3121493),(1251,69823804871354847736512678),(1252,1071985919098699932),(1253,169882935853116),(1254,15705137349),(1255,1121530462130856105),(1256,210015244574799),(1257,138551887888487),(1258,8080529691030267969683),(1259,1035941177416278213),(1260,71939794188723605458084010),(1261,11585118262331840045082),(1262,16712106168),(1263,16712106165),(1264,2039989),(1265,136905573728345),(1266,25636626487),(1267,1711436584387829813),(1268,3137917),(1269,4686036005156035461182),(1270,17181909173),(1271,230905831325749),(1272,140203236540582),(1273,1099007517198344373),(1274,15503999183),(1275,6789226075724801400982),(1276,206716306915383),(1277,1013428676904665224),(1278,14295810198),(1279,1071983720075485385),(1280,15436677288),(1281,1071985916682657955),(1282,9187491972986214858948),(1283,139651399532585),(1284,4612231004565740650549),(1285,1071985919097937995),(1286,1153048512159940783),(1287,138553901154425),(1288,927841590474686518),(1289,77380587606835733886230722),(1290,1121506819476553878),(1291,1153061708111470767),(1292,136355481845859),(1293,8781708649255543267484),(1294,14228742341),(1295,57491281263333675548262985215131041796),(1296,68623971410890065032314454321093804038),(1297,208915598639157),(1298,1711496513744511068),(1299,7708172375834577498917506504155218),(1300,69520245219352135603650710),(1301,1711436584052023349),(1302,136355146301539),(1303,1387175209643450404),(1304,572025879401300023),(1305,1441184320042999840),(1306,12544276913065319637074),(1307,986391685037899923),(1308,11806353087127984930847),(1309,1135011022027194517),(1310,4686036004055785627703),(1311,208915598762044),(1312,41376886793488085464959554867162308762),(1313,206720602153048),(1314,554662427010529426012456075414),(1315,3791251922284464986053451287997968896386711556),(1316,7010591510958326538409),(1317,113261375897751),(1318,837768498012176421),(1319,9003065076739923656866),(1320,1148557009576886492),(1321,1148557009576886460),(1322,25636626491),(1323,4612172461069388365874),(1324,127006882062499),(1325,1040435979809480854),(1326,1139544861981777981),(1327,102266796671027),(1328,1116992775226073140),(1329,9445872510601205874844),(1330,11363464596172608708628),(1331,208919893876828),(1332,572025875844210729),(1333,71939757254719004244091050),(1334,972878136168677512),(1335,1071986469458731210),(1336,14130620340011451170884),(1337,3137847),(1338,136905573867704),(1339,9039890987802718191773),(1340,27717001271),(1341,25569517623),(1342,1035952722691031239),(1343,1711436585126027349),(1344,14295810231),(1345,97318457401512),(1346,572025879535648827),(1347,136901479891080),(1348,228706942304318),(1349,13624737989),(1350,4612122918174683791392),(1351,25569517678),(1352,572025879535648860),(1353,1715905546915610656),(1354,16711852215),(1355,210564866080828),(1356,4685968444562810060850),(1357,1387141124581662740),(1358,210015244632123),(1359,13423149177),(1360,1071983720075174051),(1361,124805241274515),(1362,9445872510601206137013),(1363,927843789497942074),(1364,123706736435362),(1365,103366643826847),(1366,7600842277073078861864),(1367,134155586724023),(1368,15772475590),(1369,9408681751339450286230),(1370,11363464597822077575204),(1371,9335124487216131555484),(1372,139104127262869),(1373,136905573867703),(1374,1585320401054638109),(1375,15705358435),(1376,136903963353236),(1377,102266795630643),(1378,17181942009),(1379,17114800372),(1380,1396149973036736550),(1381,140754200461481),(1382,140754468937897),(1383,12544222869869992517705),(1384,11363685296194319745077),(1385,140204444647640),(1386,1153061706299465897),(1387,140754602647727),(1388,1396148323836420134),(1389,1396172513293557801),(1390,1067476271016558792),(1391,1720503715952541823),(1392,139650796044462),(1393,112712626946228),(1394,959370087072440498),(1395,140754200109225),(1396,11585127268431583174682),(1397,8523251547150365376681),(1398,126458065264724),(1399,7010609527555859161245),(1400,210015244607591),(1401,140754200109240),(1402,972891882211803305),(1403,1711436585126076507),(1404,1071983720075223209),(1405,579413369298807706251911594146),(1406,14647124667723489001476),(1407,116560313409685),(1408,11363865418738669363250),(1409,8670825501939333480623),(1410,11437233557518980358191),(1411,1711436585058967637),(1412,11363613216609780801565),(1413,15503794326),(1414,1711436584387518493),(1415,1067481766225600674),(1416,1153060608666992821),(1417,9335110951675620638893),(1418,1067454278904684692),(1419,1135028614817333413),(1420,905324691983769766),(1421,116561655308372),(1422,8781690634856362746021),(1423,15532428756830967447588),(1424,7969898764534040232084),(1425,209465085984824),(1426,1040455222471082038),(1427,972891882211819689),(1428,112162871140533),(1429,8486511180289757937703),(1430,140754200305848),(1431,1135019818724262044),(1432,8523251548799699968169),(1433,9371954915616207380573),(1434,1711436583985127484),(1435,1053942376752324662),(1436,1153060609204125883),(1437,11806479189566885912624),(1438,139104597319867),(1439,1067477920552427668),(1440,17114357934),(1441,9150593986731625611357),(1442,11437260581316170539046),(1443,98967321780281),(1444,1693419986855043128),(1445,102265856663610),(1446,139654621102206),(1447,11363577186163293044765),(1448,633902376736029476273035395222),(1449,136354877866025),(1450,12544222867670566584397),(1451,3137851),(1452,441397847418904617),(1453,210563054059570),(1454,4685914392569645031474),(1455,1117005968963780728),(1456,140754200461495),(1457,104465887019177),(1458,1747441190875791432),(1459,8265114223707065335944),(1460,1878054926186668085),(1461,138555109474428),(1462,128654940856372),(1463,163423802475829895813851561988),(1464,15436415097),(1465,116559507824724),(1466,130857387598025),(1467,544988887131815953),(1468,207996897813956154959459385348),(1469,1153060609204248796),(1470,15121510078609214046209153087049875460),(1471,103915929772194),(1472,1153058410180837559),(1473,69827377725499),(1474,139653412798505),(1475,207993875130472236912331505668),(1476,4237314471934369254643708635904362918973587460),(1477,15121672337886042890606134695076872196),(1478,27918327918),(1479,572015983461023794),(1480,11437553315291949621270),(1481,8265069193209423577184),(1482,3137857),(1483,4683302147832440875226235008871917653831237636),(1484,1932097572630626384),(1485,15121652085187000624538223610226065412),(1486,1144045712025796759),(1487,76775312959227682126209225),(1488,14351949740946371952644),(1489,134155184283844),(1490,65798368007487139863547262943834980356),(1491,131407411396755),(1492,11363577187812761837597),(1493,115465402853035462873514063),(1494,1144016572148334655),(1495,70729171052477563660419231),(1496,15503794359),(1497,134154714382484),(1498,14499523693536048365572),(1499,1135043460975624316),(1500,12544200349672429494291),(1501,25569517630),(1502,1071986469458690123),(1503,170982447480891),(1504,16643334161),(1505,8781713155605359280303),(1506,9150639029325103300719),(1507,1071983720075288751),(1508,1787975233433673746),(1509,121510733455532),(1510,120960977551519),(1511,1139541563380678826),(1512,1071983718733037726),(1513,15973802179),(1514,12765583798204147130397),(1515,134156190630051),(1516,134156190671011),(1517,14056689230934203318292),(1518,1121530462399537348),(1519,1098997070629601373),(1520,1153058410180911305),(1521,10183012602437211217941),(1522,14056698240332883968026),(1523,1715922041670615114),(1524,1342130966160039973),(1525,1558296054712672282),(1526,129208120262822),(1527,136903963353284),(1528,972888033719779497),(1529,5131989433243117727418520215707794),(1530,229253677752355),(1531,14130777950603501297690),(1532,11363640238757300838436),(1533,586854307718535750471763902618),(1534,855786745484386458),(1535,8154307660125851435165),(1536,139653413142654),(1537,9445746396616225005728),(1538,170980635459634),(1539,29621708112329671178600470),(1540,3137883),(1541,138554371817629),(1542,15033704604),(1543,37783396461460141648576565),(1544,1724929240925380634),(1545,209463542431794),(1546,229256563884124),(1547,1878060973500547109),(1548,1071983720075354287),(1549,14130777986337360748585),(1550,1139541563380875466),(1551,140754200461537),(1552,106665178718262),(1553,210015244214303),(1554,11437553313642615029798),(1555,113261980008599),(1556,1387139475112869933),(1557,8670825501388973662362),(1558,1148557009576755387),(1559,1139532216055341243),(1560,145655974592827369775372087065332959723524),(1561,139101912670395),(1562,7748737179928536990979777603788882),(1563,117572721930475793989894150),(1564,1153052362329809071),(1565,37782916629923850497703956),(1566,1139515171880214698),(1567,119989023854011543407607812),(1568,1153058410180567209),(1569,9408897926320587399322),(1570,120960776315061),(1571,140754468642997),(1572,1144045709810909342),(1573,8781708649256550097071),(1574,1693419986049638456),(1575,130307363242181),(1576,28186763326),(1577,20871897150),(1578,124808261599429),(1579,1153060609204125877),(1580,579422437386238531228627591315),(1581,124808798503109),(1582,9445872510601273188533),(1583,1148554810553442505),(1584,9187546022779618304172),(1585,8523224525002509721750),(1586,4685968444013725483040),(1587,9335043396031741337778),(1588,1099002018432123028),(1589,1878069771338784859),(1590,127008827957394),(1591,855784546662473897),(1592,1040440927007817886),(1593,1040435979809628329),(1594,131407142961303),(1595,1144027566728003710),(1596,1153051260939133103),(1597,127008828219543),(1598,1040456322788171959),(1599,1071983720075387046),(1600,65289373790086006370910356),(1601,855785096552431775),(1602,8523301092793580413097),(1603,7010591510958125162646),(1604,140204712829109),(1605,1040456320707346486),(1606,1148544912868319406),(1607,124259109609650),(1608,130857387499686),(1609,14295793845),(1610,6936804533563641110676),(1611,1139527816062607529),(1612,14765695157),(1613,140203505017033),(1614,140754468380845),(1615,126459072544967),(1616,8080516175283046555797),(1617,134155922194595),(1618,65289816507438525834215560),(1619,76776087713450685401202812),(1620,8264979106920070586421),(1621,1062978719843868847),(1622,116559507677268),(1623,126458065649748),(1624,4612231013361833672757),(1625,8634031099576356520025),(1626,139653413404798),(1627,136351656124469),(1628,9002857884217955917972),(1629,986407077328208030),(1630,932350138709885086),(1631,777501304935034428973220593690),(1632,8707921659766834151599),(1633,9002929945110730014868),(1634,71032767597954677370699924),(1635,9002857885317668946084),(1636,9003006503005659103389),(1637,9371954898027645567102),(1638,113262516879511),(1639,1099002568389443771),(1640,8264898016285704233000),(1641,8707921672961711890605),(1642,1135009369202589759),(1643,8265042167210055508026),(1644,9039945032097489870998),(1645,990912328102264981),(1646,8781713157804248031390),(1647,94905288791508336031121434),(1648,14130485216627722174506),(1649,837769594772381754),(1650,571990141984653338),(1651,1035941175671111801),(1652,1062978719843958959),(1653,9298194964216057405525),(1654,1116992771199557683),(1655,1144013269855313977),(1656,9298167936026860560442),(1657,126457260597442),(1658,123709823819957),(1659,7600914343464887763102),(1660,102266662002749),(1661,1711470125062791260),(1662,9298194964223439454301),(1663,1035927976698961979),(1664,8523251547150365376687),(1665,136355146694762),(1666,8634085149369223168093),(1667,1058450378587398298),(1668,1035927978377003071),(1669,127008761307302),(1670,1053942376886517823),(1671,8634112146777865838632),(1672,140204444180655),(1673,71335294344912241560207555),(1674,8265096208206829166646),(1675,1008922878186299481),(1676,71938096854073946102120617),(1677,1144050657008746559),(1678,954862088324022309),(1679,927846539149631651),(1680,1053944575775580218),(1681,134155586724021),(1682,14698438830),(1683,8707921672961711906989),(1684,14020579437296499900508),(1685,1144016572147818555),(1686,1116991672023973949),(1687,8265096218102433816648),(1688,11585118262331840045098),(1689,3137899),(1690,25502392365),(1691,71032472495102539003814066),(1692,1139540462862434485),(1693,8707854107422429356228),(1694,927837192025522216),(1695,175926021652497),(1696,9150512907099087233144),(1697,1058466321707524243),(1698,8707921669113622519971),(1699,14020561426196525269084),(1700,208915598680141)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457498,get4 s2457498 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457498 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xe725c4c33f1711 0xcaa6a5c33105d2 0xd5c1038cd30cca 0x102e0ba840a9a9b) (w 0xc925c9c0131725 0x96c1934d4f83fe 0x198c53b810b1aa3 0x354e14a832a94ef)) (q (w 0xc5618a83690205 0x31126a2c6031a89 0x19843764d5589b6 0x355e04c80b28ddb) (w 0xada6accab90d45 0x10aa6adc135026e 0x67c02e42df85be 0x3040b68b209abb))) (q (q (w 0x22d20b6c4e105f6 0x2da45c64d5f85d2 0x9640c081d0971b 0x358e32e8b4e9ac3) (w 0x5a266dccdb094d 0x2b40154169828a 0x359606880368057 0x1dd46b3c7290f19)) (q (w 0x10646894d698f7a 0x17245564d138b1a 0x212c6824aad801e 0x1aea425ca2519e2) (w 0x1f5444c4d058716 0xe143188b509ad7 0x2b6c4664631851e 0x256c19e8aa69adb)))) (q (q (q (w 0x23e46758d469adf 0x35b66b6891a9ae3 0x22d26b9c3671421 0x50c4b44d758aee) (w 0x25a61ce839f047a 0x232a65ec07b1979 0x28bc45b4d7785c6 0x1b441b38be49af3)) (q (w 0xc425f2c27d066e 0x2bc0154d7b8ea2 0x24041e388f28057 0x35fe05087e09afb) (w 0x25a26c0c5bd11a5 0x3c65249698322 0x1f3c5644d839496 0x36162df889c8f9f))) (q (q (w 0x124a6c3c5bf1129 0x1a446d4d898dc6 0x23cc2e588a69b17 0x36606c824a9b1b) (w 0x363e2bb83c71b11 0x9cc32e8959056d 0x364626884d492b3 0x3142411c82318a1)) (q (w 0x301456d4d938e2e 0x360446d4d9584fa 0x2cb63658b2c9b03 0x234a6cbc5bd1181) (w 0x1a226ccc8950b96 0x138c4d74d9b8602 0x36762718d9a935f 0x11e26cfc70f0205))))) (q (q (q (q (w 0x243a6d0c65708b6 0x8bc6d04d859b0a 0x14a441288410d4a 0x147c4c688258a4e) (w 0x368e33486c516f6 0x5226d2c4cd1305 0x2d5e1b58a9d16ae 0x91a6d3c2ff14e9)) (q (w 0x16ec46f4da9812a 0x36b62dd891e9b57 0xe926d7c1650acd 0x12a6d8c083010a) (w 0xecc402404b846e 0x1eb614487ac900b 0x317a20ac07d0829 0xc146954c5f8cd6))) (q (q (w 0x286e2c78a1a9a57 0x2a92502c4771409 0x19c462e4aa58ce2 0x318611b8c6098bb) (w 0x63a66fc27719bd 0x9dc373418f8b02 0x14be00c852e8b03 0x2fea373cc8101d9)) (q (w 0xa246334bfb8512 0x2ebe03c8bae98cf 0x200231fc6410c7d 0x8439148018cde) (w 0x36614980d88e47 0x46228fc51f1049 0x19cc181411997e6 0x1f3e16d87ce8607)))) (q (q (q (w 0x1b2464e853118ad 0x12c63048258ce2 0x318617d8c9697e7 0x3532640c58d1989) (w 0x5845d746098c12 0x325e2b081d8975f 0x32ea31fc38b0c7d 0x5406c4cbb8aaa)) (q (w 0x46600a811881b3 0x331605785150929 0x2c9a1b4c3690291 0x2b4a593c4e108ee) (w 0x1b145664d4d89ca 0xa940c88b86959b 0x6a5c3c2db10ce 0x16fc4494db38022))) (q (q (w 0x4c00887b29b6b 0x123c15247b3801e 0x1b0431986ba9b6f 0x3c0098db29b73) (w 0x195456e864e9b67 0x300e26f8c0295bb 0x36e2643c2f5190d 0x299c4ac4db98716)) (q (w 0x25664c289990ec6 0x742533c1670161 0x7ae0f581e704a6 0x26ba5aec27d16b9) (w 0x27a45114dbb8d96 0x5bc09b8a769b7b 0x29de5dd893e826f 0x364a015c02b0545)))))) (q (q (q (q (q (w 0x280a5ddc27506e2 0x1acc35783650c22 0xb4452082d69b7f 0x21043524a41851e) (w 0x2ce429385291866 0x10642f94dc18d8a 0x371627284d49b87 0x2ce26e3c2750e2d)) (q (w 0x2ff41084b398a3e 0x28446108ab29b93 0x2ace43780131496 0x372e314820b14d5) (w 0x2ca26e6c32f152d 0x44087832b1a8a 0x8346e58a6b0c4e 0x28c2535c2890b1e))) (q (q (w 0x1b044b24d458bee 0xa0413f8c3e92cb 0x30fe3bf87170926 0x1a426e5c0cb0589) (w 0xe41694dcf97b6 0x21cc1694dd1806e 0x154468f824a9ba7 0xa3c06b82f90672)) (q (w 0xce41c08cba8497 0x35c4fb4dd589a2 0x8de11b836293ef 0x2282215c2db0855) (w 0x29226ebc9190b7e 0x32ea524c28f0702 0x32ee2a885550022 0xed61fd83b507a5)))) (q (q (q (w 0xa921fdc2f913b9 0x288c4544dd98916 0x377668486b29bb7 0x27dc6ea46138c26) (w 0x2ce26eac2f7051e 0x2f5a59cc6690d8a 0xd940d54bd7852a 0x25fc4f286b31422)) (q (w 0x144c6efca230fa2 0x1bb42fa8a769bc3 0x231c5c98de386e2 0x36ca6f2c9d31bc2) (w 0x36ce46188ff1bc6 0x379448e8cfd1bbd 0xc242a885551b66 0x34a267ecb391b22))) (q (q (w 0x36dc3484b07960e 0xeb44cc873f0ec6 0x9d41a3837105b6 0x2afc4e98d971a53) (w 0x2324694891c9b2f 0x28fa6cbcabf1b2e 0x230c47f834714f6 0x27741848d9711f6)) (q (w 0x375459c8cfd0602 0x33f64bf86129673 0x22da59ccb391969 0x32840634d978bee) (w 0x2854079825901a2 0x360c13681371632 0x13344c18301007a 0x36442a885550cc6))))) (q (q (q (q (w 0x29a445940c79672 0x2802079c8c7113a 0x172c4784137818e 0x193412b8270942b) (w 0x31c1254a698cae 0x1acc6e68a368497 0x350c00783650416 0x34943148c4a9673)) (q (w 0x22ba625c58d0832 0x345435988991836 0xff40798b390a26 0x216c6008d4306ca) (w 0x2f5c2a885551896 0x133412580c71b82 0x35441954b39826e 0x2c1e2898b069943))) (q (q (w 0x184c3f18999195e 0xff46c28c011a2b 0x92c6e080c71672 0x4dc266868705fe) (w 0xff46f080f2826f 0x3ce2aa85511b66 0x3cc1fe8d151b09 0xc24336824b1802)) (q (w 0x31e06381370cd2 0x225445f8c1b108d 0x329c66580690bae 0xeec14c40f39b22) (w 0x13f420e80170032 0x1a8c57188410262 0x368c4c6851f0d4e 0x15441fd80f30d8a)))) (q (q (q (w 0x16f448e40f3818e 0x231c56d889c826f 0x35c448e424b91b2 0x3ce4ef80f28533) (w 0xeee13681bd03d1 0xce220ec39119ed 0x147e06b82f91ba6 0x198c2aa85d78aa2)) (q (w 0x25a418749df81e6 0x2ad40eb8b398292 0x1d043a786e51752 0x1f943f187eb08fe) (w 0x15dc19882db16ba 0x335447088cf108e 0x17b2600c8ff1256 0x34c46b481ed174e))) (q (q (w 0x33c40148d131a56 0x24fc67d85f509fe 0x2c625d3c9990e9e 0x9b45648cf7834e) (w 0x25d45d688d1196a 0x1d1c3f18cb5908e 0x300448e4ba7974e 0x198427385cd174e)) (q (w 0x9b467b4ba794be 0x11044e982db0e8a 0x24ac66a8923119e 0x1d244bf8cb49247) (w 0xa624e9c7d70fa2 0x2e9c4e9884b1246 0xc242aa85510602 0x19b433489df14be))))))) (q (q (q (q (q (q (w 0x34a214cc0c701e6 0x332c46a88bf0aee 0xa6465380691b16 0x19a4184866d13be) (w 0x1bd2063c0c701e6 0x3ce40b884d1102 0x34f214cc2610be5 0x154c06346f58b96)) (q (w 0x9d416d8dce818f 0x212e39e8866902f 0x1952426c3bf0b41 0x8d40d1488184aa) (w 0x8d63658d9c8347 0x9c4112822f0649 0x248e2fb8d0c84e3 0x2d6a4e9c29713a9))) (q (q (w 0xa5403a49d584ea 0x176a4efcca1146e 0x22041c94a378afe 0x137c4b548819892) (w 0x2d6e4a985ee92d7 0x1e72063c541018d 0x26ec2d74ba78b7a 0xf7429749bb8b6a)) (q (w 0x96412e85b08a5f 0xe401d85b484bb 0x30063348dc08073 0x329e2ec8d330d61) (w 0x26ec43984630b61 0x3356101832a996b 0x17b202cc059165d 0x1c5a597c2070c0a)))) (q (q (q (w 0xa863d185a10542 0x307e3658661183d 0x33de12b82530b61 0x26ea686cdc90659) (w 0x344e4fa80170fde 0xe4007825d13a5 0x15544fa8cb51a26 0x15540084039818e)) (q (w 0x31c4fa803907b2 0x97654b86ae8073 0x34321ecc3d90021 0x2a5e03c8073052e) (w 0x34324e9c25913a5 0x1d242154d138726 0x307e60f80389a2b 0x6c3de85131a89))) (q (q (w 0x220c64587bb0f6e 0x1a1a3dbc58b0b12 0x13341da84af01c2 0x31621dac66107c6) (w 0x1a1a29fc0590a7e 0x12b425480a9055a 0x16dc43989d2855b 0x18bc650853f055a)) (q (w 0x1edc0888d1300fa 0x162c2c486650cc2 0x300406380390b0e 0x19942eb42ad983e) (w 0x2a5a156c2ad0072 0x161c156810f02c2 0x31c01c85890b16 0xab66ad816e8073))))) (q (q (q (q (w 0x34442ab862b17a1 0x328a29fc039018e 0x156429f4557852a 0x18e42f9453f8072) (w 0xbdc4e38aea8ab3 0x18e457c45d78382 0x19ac26e8ad28c73 0x2a2c62785f28f6f)) (q (w 0x1ba3ddca8b0bde 0x2a9a037c4dd0cd6 0x4e425148839ae6 0x78209ac16f026a) (w 0xb6c5ed416f8156 0x7861a385b304ea 0x1a0a2d9c347102d 0x89c19549d38d82))) (q (q (w 0xd461448cc306a2 0x249a553c167073d 0x30b257cc9210bee 0x162c0394bdb8cde) (w 0xe2c6434c018b12 0x30b62e388ea983f 0x27e44644c4f8b76 0x16f44774c598b76)) (q (w 0x17162e288a29917 0x228a661c65d0621 0x10b42b24d258faa 0x303c46d44318862) (w 0x62a607c91d116a 0x29820c5c6630cc2 0x19cc34c4a61996e 0x34661368d188d33)))) (q (q (q (w 0x34ce17a803d0775 0x2dc45a9cb531145 0x70c14882d69a87 0x18ac2db41c38716) (w 0x354601e81e49a8b 0x357a5f8c4db17e1 0xf44034d5b8b76 0x192c12885ec900f)) (q (w 0x35a6135864e84a3 0x9600780110049 0x28226b8c5c711a5 0x16ec4874a0985d2) (w 0x18e62c386389ae7 0x1e064ad87811a79 0xccc1ce82150619 0x235425a88d8842b))) (q (q (w 0xcce25a8d72861b 0xf1c4774d3d95da 0x362e11382109b07 0x1f86330858b0fc1) (w 0x303a6cec1810395 0x124a607c5bb1abe 0xae4c2873f0056 0x27c2125c24b121d)) (q (w 0x1d0443349f18376 0x34163198d049abf 0x102a6d1c1f7061d 0x1ed2205c72d0ed6) (w 0x1dae009800f0022 0x31623dac5bb1191 0x4726d9c7d70dbe 0x21bc3c0411d8286)))))) (q (q (q (q (q (w 0x208432741439496 0x360c47e47818c0a 0x51c0a282c29043 0xa8c0ea8c24828b) (w 0x1f743a087490dca 0xd1c1b88a2318a2 0x211c4f48cfa828f 0x2524322894283ab)) (q (w 0x3b406a8c768c8b 0x24cc055816313ea 0x1f7437288171466 0x240448b85131456) (w 0x175c468892b067a 0x238c33486630cc2 0x31c34383090072 0xc0434486cb0602))) (q (q (w 0x205e23d890c81db 0x27a60cd81b903cd 0x36de48e85bb124d 0x6dc00883df07a5) (w 0x14e200cc0190336 0x19941de4dc18892 0xa6644382989b93 0x175e33186610bad)) (q (w 0x208a62ec04b18b9 0x16143b14823868e 0x1b3c1a286e88b0b 0x152c2a388729b9b) (w 0x374e33182d305a2 0x242c48a850111fd 0x8d46c6497992f2 0x12cc48b8dd587d6)))) (q (q (q (w 0x2b344954ddf9202 0x3b26f0c4930a26 0x378423d890d09a2 0x375448b8a07114e) (w 0x24041f58d7d1bbe 0x171c49443eb8efe 0x33521f5c3eb1afb 0x338c3584cd5852a)) (q (w 0x26dc5194a9d953a 0x19ac6c849b78662 0xdc468a87e49bab 0x28ec1934d1593ca) (w 0x9d44db4a3b97fa 0x377e67b8a0c936f 0x23126f0cd2b1689 0x11d45344de386e2))) (q (q (w 0x379e1e388f09bcb 0x241e48585f7120d 0x233a42bc8571255 0x34ac6714b37966e) (w 0x184454e4bad975a 0xc940ac8c48953b 0x369c5034ce38656 0x264a503c66d114e)) (q (w 0x2ccc495499389a2 0x328e1458ca29667 0xc3a6d3c3e11495 0x15c29d4de983ea) (w 0x215c2a989069bd7 0x2e665cc87e89bdb 0x1d8a2cbc0970b2d 0x165c058829f0af6))))) (q (q (q (q (w 0x10cc37486d90e06 0x1a342498223024e 0x26644c2847b166a 0x21d42a9888c8867) (w 0xecc693805c8b2f 0x12c09f858d088a 0x101c30a85d89a4f 0x270406a8c748c2b)) (q (w 0x1fc59d4c759616 0xce40a982ac80ff 0xbfc3368287150e 0x26ec0af84ae82a7) (w 0x263433089f5055b 0x26ea543c4cd07c6 0xda59dc4ad02be 0xde06a80d107b2))) (q (q (w 0x37be48085131255 0xea6f8c2e31691 0xbec06a80d10032 0x2b0200cc4cf007a) (w 0x7926f9c4a5088a 0x16ec5af41e5845e 0x9600980249beb 0xbb417481430f7d)) (q (w 0x44007867913f2 0x26d42da4df78026 0x3c01d8a4b10de 0x26d625880110026) (w 0x37543c94df9974e 0xf4c4da879d0b7e 0x4c007803b006a 0x37e43d984b10022)))) (q (q (q (w 0x1e4e4da879d1bea 0x26d6337852d0945 0xdc416d82751045 0x3744147841c9047) (w 0x37e60098011001e 0x37e433186c116c1 0x4400782f91ba2 0x137c4fd4b618026)) (q (w 0x216e261885a93f7 0xf4a4bdc6cb12f5 0x198456543d3899a 0x3c01d886f0b6a) (w 0x1bd45d380110026 0x11ec53889e48deb 0x1e346b78940974f 0x31c01c85b713c2))) (q (q (w 0x31dc3ba8ba70f12 0x1b1436586c10882 0x1e4c01d886f0dea 0x6c1e38b611422) (w 0xe60088013001e 0x4c008800f10b5 0xd41e940398072 0x44009800f0076)) (q (w 0x3c42d80390f66 0x268201cc0130022 0x15e43b543d384ee 0x3c01d886f1116) (w 0x1aaa37ac0110026 0xe46fa47758c0e 0x2d7c3c98a428f13 0x318c67347b38072)))))))) (q (q (q (q (q (q (q (w 0x1efc3d9841d1842 0x292c0098011001e 0x27e401c8b5f0d5a 0x1efc1b282d6883b) (w 0x25d44f286b31842 0x440078a4b10de 0x1f044bf86ad0026 0xe45af8793083a)) (q (w 0x15c1a98afa883b 0x256c3d68d0d022a 0xd4e0098011001e 0x261a3d6c2f505a9) (w 0x1bd63ce86f50ec6 0x180408a81330481 0x256c00783531346 0x21bc3d6888286a7))) (q (q (w 0xaa3cec3651496 0x3c00e8785005a 0x140424a80130022 0x19e43e189851726) (w 0xd942a4879306a6 0x2d7c3ce8ab305c6 0x154c43b847b0072 0x159a1a9c41d18ee)) (q (w 0x21dc2808353072a 0x19e43e4879b1726 0xb8c2a487930aa6 0x107463b879d1566) (w 0x6a1a9c03916be 0xec525835313fa 0xd4e0088013001e 0x3c01d8a4b13f9)))) (q (q (q (w 0x2faa01dc0110026 0xcbc4ad89ab01ea 0x142c59a8a091ace 0x26643b0803b0036) (w 0xd4c2208df70f86 0x4c008800f06ca 0x21dc01c8b5f0f26 0xee20e8c770aa6)) (q (w 0x1e4c1a9c7890de9 0x31dc2a9887708f6 0xe45af82e3083a 0x47c1d48b6e8deb) (w 0x1d8424984f109de 0x1df433c87c3130a 0x1bd400e828104fe 0x440078755005a))) (q (q (w 0x21dc23d87930026 0xb8c20e8c770aa6 0x1f0a37ac03916be 0xcc43be86790056) (w 0x1e340a182e9003a 0xb437a87bf1566 0x4c008800f0f0a 0xe45af81d30f26)) (q (w 0x31dc2a9887708f6 0x741a9402b883a 0x3c3df814305d2 0x74c3c980130022) (w 0x21dc23d803916be 0x50e20e8c770aa6 0x5a41d18b050369 0x251c16f850103a6))))) (q (q (q (q (w 0x1bac39a871b0f82 0x1f2c372801d03ae 0x1e4c33c87c30e7e 0xe45af814305c6) (w 0x1d543c285090076 0x14340098011001e 0x31dc2a988770056 0x20944ad4143883a)) (q (w 0x1ef42808b930286 0x154c43b802b0a16 0x31dc0088013001e 0x6445c5402b883a) (w 0xa9415183110906 0x1cfc3a787630b06 0x1dac2bc86790f86 0xb45ed8b7b0f1a))) (q (q (w 0x154c43b87930eaa 0x2524197866f0076 0x7401c8b5f05d2 0x6c35f8c4712b6) (w 0x4c008800f0056 0x255200ec41d18ee 0x25245bf801d03ca 0xd443786bf188e)) (q (w 0xac00d841d18ee 0x3e0088013001e 0x460c88afd0ec5 0x11042fb80250ed5) (w 0x4e01c8b5f001e 0x4c57b85491725 0x1e4c6fb87c31332 0x3c220803916be)))) (q (q (q (w 0x107463b855310ee 0x4e2188492801f 0xe45af800f1559 0x25fc3a98c34801f) (w 0x128c223899e8037 0x1f41c9401d893e 0xae223849e804b 0x298a016c7d51135)) (q (w 0x3a01ac6a70a66 0x9bc32b4039871a 0x1abc12786b28077 0x7965e58cda8287) (w 0x93e2ae855b0f11 0x29121a9c0d512dd 0xf406b8a6d02aa 0x11063a987d0883b))) (q (q (w 0x34151812716f1 0x62093c191000a 0x11ec52b401987b6 0x1bd631589c08a67) (w 0x25fc3e187610f0d 0x69c3a247558f82 0x27041f186110b6a 0x1dae17883388b6b)) (q (w 0x3a3c2c9811085 0x156c2ae83e300aa 0x1e262c389c88f0f 0x332a3c6c58717d9) (w 0xbbc4e3479d9952 0x704331866118e6 0x18bc316800e8f5b 0x1ef60e0878c8f67)))))) (q (q (q (q (q (w 0x19323dfc5c711e5 0x3a23ac60308ea 0x69c3c6485b93ea 0x171c4e088f290df) (w 0x21de49486230b0e 0x16ba441c45d1561 0x1d400745e18bc2 0x21ca039c07300ee)) (q (w 0x1fbc2dc807582c2 0x10fc22e85e080ef 0x27d44dd45e18b0e 0x3c0e58d0a9117) (w 0x25062a382ac8397 0xfd24adc58907ca 0x261e1ee89758796 0x267e2828be715ed))) (q (q (w 0x28ea4d0c20d1aa5 0x2f403949bb95fe 0x27262ae800e817b 0xe261c48387001d) (w 0xe4a3b6c44f0ed9 0x27f6195832502b2 0xe42498c93118c5 0x128a1c8c07b00fa)) (q (w 0x30aa508c0c3027e 0x11142524a438702 0x292e0b0800e948b 0x106a536c6bb15ae) (w 0x10fe2f685f3087e 0x2ab63f18999127d 0x2ace13e8c051689 0x2bee31486271495)))) (q (q (q (w 0x9257fc2890655 0xd144a5402580f6 0xa9c00682ab04f6 0x18a40074b458686) (w 0x19ac4bd46278c4e 0x2d7e17a8c8292f7 0x31ec4e34b618f66 0x2dbe0e08aeb18c6)) (q (w 0x61c14bc29700e5 0x3a0c3c9df1942 0x1ca2a6c54d0a9e 0xbc415b40bb8176) (w 0xa2c14680728a9f 0xa3660484f08517 0x27223c8c0c10f21 0x29524efc55b142e))) (q (q (w 0x37043524a179732 0x373415546a58d4e 0x15ca1a1c00d0686 0x17dc4504b7989c2) (w 0xf8c23282ac9143 0x193a5bfc4cd055b 0x1d2a130c26104a6 0x9d46da4b8b86f6)) (q (w 0x205e40b89009727 0x1aea5ccc5bd11cd 0x1b145624bed82c2 0x2a8e5518c008d8b) (w 0x224a054c0a900e5 0x14045d34ac58b96 0x14b46ac89b4974f 0x12cc5d349b59292))))) (q (q (q (q (w 0x30061b38ab2974f 0x2b3a602c4071861 0x6ec4b84c098a02 0x18ec31e800e9843) (w 0x64e1bd81928c77 0x51e13a82e7028d 0x222a31ec4b31b1d 0x175c3434c2b8762)) (q (w 0x2dfc4e04c3185ee 0x31c2aa87b296ff 0x31ee3308d9098ef 0x31c2aa800f13ea) (w 0x6fc63d85b09907 0x31de0638c771906 0x31ee45e8857127d 0x22f2641cdd518ed))) (q (q (w 0x1ecc2db4ca986e2 0x339e062815099b7 0x1fbe3f784ad14b5 0x118c148829300ed) (w 0x24d41f381610a3e 0x209c3f7407789a2 0x1dc332851e88c7 0x24d41f3846302c2)) (q (w 0x2c7a03bc2f909a2 0xa8a231cc51068e 0x344636451f9396 0x1fbe5858b7f01a3) (w 0x209e1a3827512e5 0x9d40ca86f91095 0x272e0ca84629097 0x298a58fc7d71445)))) (q (q (q (w 0x272a531c6a70a6e 0x2b224e5c2e104ea 0xb844134c5398a6 0x31b639b8070904f) (w 0x2a426a9c3091b89 0x14942514a918a0a 0x35c6e945258186 0x3640a98ca49ab3)) (q (w 0x36606b82f9007e 0x245a0a9c295052d 0x20e403942979bde 0x32a445448299052) (w 0x32a62808dae994b 0x4526b3c38d10e5 0x5c08a4015802a 0x2460488072802f))) (q (q (w 0x1ca08ac29300e5 0x44403940a38146 0x2de05b80728223 0x1ca05cc0b900e5) (w 0x43403940b5816a 0x4160828072821b 0x1ca084c10900e5 0xa4408a4073817e)) (q (w 0x29ba08acc85017f 0xa1c3b542938c6a 0x1dae1478a428c6b 0x2a5a3c4c6230f11) (w 0xa444fb4a43821a 0x94612b82508523 0x1852076c55301d9 0xa2c6bf42578afe))))))) (q (q (q (q (q (q (w 0x27de15f8de08c2b 0x3624dbc2db136d 0x41405440d980ee 0x18de0af863694df) (w 0x37a254bc4c71281 0x1b5c36986f706ee 0x162c050437784fa 0x2b415340a18b12)) (q (w 0x133c20e42a784f6 0x234c6b7c2f5190b 0x35fe33488df0b8e 0x23826c7c5bb11b5) (w 0x19a446f8b4b1afe 0xb926bfc8bf11c2 0x19d2172c9850866 0x121433b868b0f5a))) (q (q (w 0x35fc45f8b4b1b1e 0x335c5d88d8e8867 0x150e2a185668f5b 0x35fc45f87ad1411) (w 0x10cc46a86731156 0x131466c8cba8f5b 0x24ec4e888db01ae 0x1bac0a1836506ea)) (q (w 0x1b7c2ff897f18a2 0xd1c33c87d30f82 0x200c434883705d2 0x146428b86731156) (w 0x141446b855311c6 0x10cc46a8d7f0f5a 0x1e7228bc8bf11b2 0x12c466b8cbb1a66)))) (q (q (q (w 0x19cc45588bf0a2e 0x235c2a9843311aa 0x35fc46c87ad0a0a 0x12b43fe86ae8867) (w 0x11840b0855e895b 0x35c19c80c7095e 0x198c17c807709a2 0x237c45f85178cd6)) (q (w 0x15745a845198866 0x156c06b82d10cf6 0x156c33e467b8cc6 0x237c45f85190cf6) (w 0xbe459644338866 0x19ee21988bf0a33 0x19f642f81bd1551 0x23544698d6512dd))) (q (q (w 0x162c1748b490b8e 0x171c46f479d8b12 0x1ff646989e10f5b 0x14145678dd511a9) (w 0x237c64188d7106f 0x1f5c3bf86df0f3a 0x36643fe88ab127e 0x23842c388dd0bee)) (q (w 0x20da3cec8d911a6 0x1f5c2e388df0efe 0x171c46f8c8311ae 0x35346c047fd91a6) (w 0x2aa638b8b1e906f 0x207c285867b04ea 0x236c2bb88370612 0x235406388d708f6))))) (q (q (q (q (w 0x22fc6ac8432906f 0x364436580d88867 0xbe42198b8114ea 0x22aa219c4d1117e) (w 0x10cc5dd8b1f93c2 0x235c23d88db0aee 0x31c41b88e311aa 0x10cc6ea8d868867)) (q (w 0x3174552443391b6 0x134406c483794c6 0x142c2a088d681b3 0x2cb646c86c711c2) (w 0x33c25a5c4e31305 0x121459685610d8a 0x2f3461581e4965b 0x2d461d98bdc83cb))) (q (q (w 0x129a053c66b014e 0x15c0f283b30186 0x19ac33380bf014e 0x1e8c426849e814f) (w 0x24fc3ce87d709b2 0x320c46e85f7149a 0x19ac27f85750b0e 0x235421989e11156)) (q (w 0x238428288d7165a 0x13fc05388d90d8a 0x1b14470850511ae 0x2cb446a843311b2) (w 0x128c0558822814f 0x22ac33584ff03cb 0x238c59688d513c2 0x238428288d70aa6)))) (q (q (q (w 0x29c45f88d90d8a 0x29e59688d509ba 0x29a3cec83d00e5 0x29e59688d512f6) (w 0x22fc17c867b0d0d 0x2dfc3fe467b89a2 0xc0434388d90cc2 0x209c5118895046a)) (q (w 0x134436288e1014e 0x29e58f84330cf6 0xb92219c3b50b69 0x198454b42e58a16) (w 0x198463a45b587c6 0x198415689c08cf7 0x236c0538daa855b 0xdd4359467b8cf6))) (q (q (w 0x208e1b88c508ffb 0x19843c68781110d 0x29c3d647818c46 0x24d233dc67b11a6) (w 0x271c16747ad8996 0x22ae22283d0909b 0x15942b3842f10c5 0x2940ab801690c7)) (q (w 0x2940ab8014814b 0x235e4f08d96814b 0x228417682e715f2 0x29364f088ba91c3) (w 0x229417682e715f2 0x17dc47648e191c2 0x2c7e2fb88fa952f 0x3ca596c5f71221)))))) (q (q (q (q (q (w 0x2fa2ffc5f70bfe 0x35c4988c6307ca 0xf941f380369263 0x354068888a806f) (w 0xbd44984b81895e 0x161613f85849263 0x31dc5e6c069014d 0x154c5eec9e10a7e)) (q (w 0x366c36085169857 0x215a62ec2351b22 0x366c59b86c10326 0x64e34584d118ba) (w 0x1a2c0c98c83120d 0x31762fb89188327 0xa6c2b0855300d1 0x14144b94c758326))) (q (q (w 0xcf413b8c75120e 0x1a2c0c988e11142 0x15542a8800e8327 0x1541f9865091c3) (w 0x3c3d982550776 0x4545758c6302ba 0x2a5a4b9c1c107c2 0x21cc2db4c759762)) (q (w 0x171c57c4cbb8f66 0x31d6345807718ea 0x3a678c1c10b6d 0x35fe2a38d598a96) (w 0x3c2ad86b310ad 0x210c6904d818d16 0x34863458c75166e 0x12e458f8b75152d)))) (q (q (q (w 0xd4c3d94d87896a 0x12e46c38b1f152e 0x279442b4353896a 0x1f044bf855d1b0f) (w 0x31d459b835313f2 0x14146f64d998d16 0x1f0c4cc8a251a42 0xd4c4fc87c112fe)) (q (w 0x28963458c75166e 0x17fc07a844f09e5 0x36042fe823b1942 0x15942b38165072a) (w 0x1e6c3e0897f0ec2 0xd2c1978d990f92 0x27e43e189990d22 0x365c1448c75166e))) (q (q (w 0xd4c48385051412 0x361c512868b0aa6 0xd4c4fc87c112fe 0xd4e3458c75166e) (w 0x152c3d98bc3001d 0x2a5c2a3847707c6 0xd4c59685f50b8e 0x1b0c56b854c86a7)) (q (w 0x198467b854c8bff 0x17d4360864f0992 0x27e6345835315f2 0x2826360845914d9) (w 0x29c0c989ed1b2d 0x19344fc8b2d1412 0xd4c57c85f50d82 0x69c3e741938d16))))) (q (q (q (q (w 0x198449185b1068e 0x64c42b84c90f9f 0x36ec6cb8c75166e 0x99c345835315f2) (w 0x22824fcc5f50c9e 0x31d459b8acb104e 0xd4c57c89ed1b2e 0x30ac4bc87cf0d16)) (q (w 0x27e44f68d971322 0x2be42fa864f04ce 0x2cdc0c9885706a6 0x2c1a3e7c68b18ea) (w 0x215c58f89e114f6 0x2cb463a8b370326 0xd4c57c87cf0d96 0x272c6cb47cf8d16))) (q (q (w 0x37544cb88a105fe 0x215c63a8923166e 0xd4c57c87cf0326 0x278457c41938d16) (w 0x2c7a3e7c68b06a6 0x306c59a88a11baa 0x26643e78d97068e 0x2be41b886b10fc6)) (q (w 0x18ac42b861106a6 0x1a2c63a8b370326 0x12624f6c68b120e 0x248c35849f98b3e) (w 0x64c31588570c22 0x365a491c68b18ea 0x31d459b87cf1836 0x22840c9862b10ae)))) (q (q (q (w 0xd4c57c89ed1906 0x193a0c9c9230d16 0x64c62e43538c66 0x248e23b86568f9f) (w 0x27224f6c5bb0f9d 0xf2c5f849c98ab6 0x2e40774a2587b6 0x25964b28a00960f)) (q (w 0x1f3a596c5bf1141 0x34441274bc38b7a 0x2a4e5498690849f 0x3152572c2f115c9) (w 0xf6c4ba4bf1888a 0x2dc06780ee92eb 0x138459383ff0762 0x27a601e89e908ee))) (q (q (w 0x5ac0cd81b70f25 0x6407780f1016e 0xf6c1ef803d0962 0x1e4e17d8ce6836f) (w 0xbe41a3884b166d 0x2c7c184847b1142 0x35344838d9b0d12 0x2afc2a986c118be)) (q (w 0x2f0c54b84e50326 0x228634589ed15f2 0x1a1c34486cb0a2d 0x2a5c2728b3705f2) (w 0x27b457c88a11786 0x2eec46b44e58d16 0x31c483847b09ca 0x27b457c8abf163e))))))))) (q (q (q (q (q (q (q (q (w 0x1a2c45088570326 0x2a5c28d8b2c8327 0x2be40c987cf1786 0x2b120c9c68b13da) (w 0x2eca272c9970602 0x168415583bf0156 0x6543eb87a30e82 0x224c3f88347127e)) (q (w 0x265c16c830105fe 0x64c54a88cb0af2 0x1b5435d451b8cd6 0x1f3e1318ccc8dab) (w 0x272242bc37114ed 0x1592450c6bb070e 0x199a233c50308ce 0x36a246bc53f0cd6))) (q (q (w 0x1aba483c0b3000a 0x127a4f6c7fd186e 0x21dc48f4a778cc6 0x17b254bc6770b76) (w 0x34244e54ac58c46 0x22ac2524b1f9192 0x145c6e388d0965b 0x1b2c3358be0966f)) (q (w 0x16c2248a689787 0x341c14c818a9837 0x152c054800f1102 0x29a40d28c0b07b6) (w 0x117429e80570266 0x26bc3628549018e 0x3840728bc305f2 0x198c3308a0508c2)))) (q (q (q (w 0x39c2b98c1b12d6 0x11dc26f868907fe 0x302c53440e58d96 0x188c2a2853d00ae) (w 0x3946ef8231001e 0x11844b586611836 0x28141ff80e70ae6 0x1b2c34484770d8a)) (q (w 0x12ba072cbc309be 0x12741d889fb01c2 0x39426f86cb0d12 0x27ea070c6cb17c2) (w 0x38460180e700da 0x2f0c26f86cb0d12 0x111c534406d81ca 0x11dc072806d00b6))) (q (q (w 0xe04007406d8d96 0x27f2070c3250706 0x3961928ce31832 0x3632073c0b90945) (w 0x14bc145418b80da 0x54c33341a5850e 0x62c5038ccb0533 0x363455883dd0b0e)) (q (w 0xbe446843dd8cd6 0x31ec3eb874110d6 0x36340ca89a907ba 0x22f4362892b114e) (w 0x1dc46843dd940e 0x24ac1ee8297104e 0x281c45e818b0d8a 0x62e4538b85114e))))) (q (q (q (q (w 0x2b621eec0cd14dd 0x2e425244478f8a 0x340461382d0893b 0xb5c0e48d5889bf) (w 0x1a44495452f81ae 0x2074353453d9666 0x30bc53145458d46 0xa0c37c45458a8a)) (q (w 0x19c441b457d8afa 0x1f166b280a88d4f 0x62a413c3b11069 0x22062a988379baa) (w 0x62c44084d101d9 0x150443c48818aa6 0x28ac28588750a26 0x171c43648a79332))) (q (q (w 0x26a6274876292d7 0x26be34b859d145d 0x273a4fdc73f1332 0x2ac4db886509ba) (w 0x13fc3ea885d1582 0x20c39f89991446 0x21c44fd88850cd6 0x17340c948a7914e)) (q (w 0xb411a8902936f 0x161c562402d8e7e 0x2cd401680c713f7 0x266419e848500a2) (w 0x128c16c8b00805b 0x1374502c66b0d0e 0x288c27f873f067a 0x23d2503c99904ee)))) (q (q (q (w 0x23e406385771352 0x64c01689fb140e 0x17d469889db03da 0x9dc49f836b1446) (w 0x28aa016c74f1332 0x19408149a992f2 0x2206016888093f7 0x266434585491351)) (q (w 0x2cd448049a99102 0x266419e89a9121a 0x14f2486c881005a 0x266419e868b12f6) (w 0xb64868881005a 0x34c40f687bb17dd 0x317c31286bb06ca 0xcf434884ff0d82))) (q (q (w 0x1a5c0c9874f121a 0x42016c02d1332 0x9dc1748a2f15a2 0x203c024873f067a) (w 0x10d45a1850f108a 0x1a5c348834d12fa 0xb44538999067a 0x26bc48440118aa6)) (q (w 0xb439f89990022 0x5cc66f40118aa6 0x24f229ec4e915fa 0x42407c8511036) (w 0x26dc34b48458a92 0x2fa469848819332 0x9dc29e8c16927b 0xcf434886970e9e)))))) (q (q (q (q (q (w 0x27ec0bc453d9332 0x40c0a58d3113b6 0x9dc24780ad0ec6 0xcf434886970e9e) (w 0x91c2858999069e 0x1c543818731120e 0xd345fa86d90de2 0x7c453874f04ee)) (q (w 0x1a440948697086a 0xcf41548999067a 0x1a5c0c985cd0e7e 0x1b620bcc2771332) (w 0x10d44538703069a 0x266419e86910d2e 0x5e424780990166 0x26643488129003e))) (q (q (w 0x1cfc13b833d0552 0x143c29e80488133 0x1a4421a8021114e 0x266434b8221067a) (w 0x220412341298132 0x147409484e90006 0x1d3c39f82a5091e 0x88437887310ac2)) (q (w 0x1a5c21a85990ec6 0x844cc833d0d22 0xe13b88a70132 0x40c032814b1279) (w 0x9dc51f8247013e 0x1cc436c87150e9e 0x10d445380210de2 0x1a5c110833d0d22)))) (q (q (q (w 0x13a404fc0991332 0x48c2cc87630207 0xdac69889db02e6 0x1a4404c874f04ee) (w 0x48e4cc8697067a 0x34c44ed81730205 0xcf434880990e9e 0x33bc58441039332)) (q (w 0x266419e829b0d22 0x48c01689290e7e 0x5cc18a4129908a 0x1d8c081809f000a) (w 0x10d436c85990e2a 0x25f434b86910442 0x266419e8277122e 0x26401088a70e9e))) (q (q (w 0x8609488450246 0x4a40108cef0005 0xb409189290536 0x2dfc38c4003908a) (w 0x19841f588f3166e 0x24ac51187d713ba 0x205c36282970602 0x20dc268818b01da)) (q (w 0x844f088bc8043 0x24a2010c18b046a 0x35f2016c021152e 0x2d3204cc8f30042) (w 0x18dc257409f8042 0x3b62c383e50b72 0xe6a081c3cb0949 0x48e042808306ce))))) (q (q (q (q (w 0x2f02094c2290a61 0xb9c0ed41798d8a 0x2060ca80850102 0x1b843ae82e71b61) (w 0x1e340d38081068e 0x278443081791112 0x86c6d840819782 0x2784430834705ce)) (q (w 0x22242fb86c51112 0x18c02080f30d8a 0x10c022805f00c2 0x127a040cbc10102) (w 0x16fc4b640f38796 0x18c02080450102 0x20602f80610086 0x29da0bcc3471b61))) (q (q (w 0x31a20c5c0bf0796 0x3143398699033e 0x21744f4896a83b7 0xba4430421b8102) (w 0x219210dc2d90436 0x1a4210dc21b05c6 0x20c0438505109e 0x1704642886c810f)) (q (w 0x10c42f81c112da 0x18402f80450082 0xb64040885d00c6 0x218417188650436) (w 0x70442f421b85d2 0x20442e85bb10fa 0x91e10d8b768443 0xd94434828f16c5)))) (q (q (q (w 0x1b946d883a30662 0x21404186790f96 0x218410d808110ba 0xbd420e42218442) (w 0x88425884b910da 0x886040885d10f2 0x321c1b282c71a7d 0x15242a3888d001e)) (q (w 0x20442e80d70a96 0xa8a110c2210436 0x42402e42978b3a 0x34fc5ca86b0858f) (w 0x884432821b06e2 0x3345854315911a 0x32442c585890f66 0x25ac2dd887d12e2))) (q (q (w 0x20c1b883a2867b 0x884432821b010a 0x19842c5849c869f 0x21a4223812287d7) (w 0x184431583148247 0x48a18ac5bb10fa 0x219410d832f1866 0x48e19e81a70442)) (q (w 0x22343a4875b069d 0x86c434854915b2 0xcf40d3822110ca 0x198c36a80e4883b) (w 0x48c20e8b3d0cc2 0x1934300860b161e 0x6fc11086c9062a 0x21742dd887d0376))))))) (q (q (q (q (q (q (w 0x21b423b833d0102 0x29e43ab40e58b8e 0x48e1108865069e 0x193443485f500fd) (w 0x48c44686c30bfe 0x219410d8085062a 0x171c43684770442 0x2e0203fc0e51112)) (q (w 0x16ec43e83e30982 0x91a042c5c710da 0x21e40428871096a 0x1b740bc407f80fe) (w 0x217416c82fd10c2 0x21603f88850102 0x1a0c072c62b0da9 0x165c28280850d82))) (q (q (w 0x1fc442854910f2 0x1af45654085911a 0x223404288890cd2 0x20442e807f110a) (w 0x1fc3628884810b 0x1fc26888848247 0x144c50288708377 0x1d6c549874109fe)) (q (w 0xdc416d8179068e 0x260c432886104ea 0x221404181bb1862 0x2224040885d00fe) (w 0x2172041c0850246 0x1fc4428081046a 0x25b2041c08310f2 0x10402280830b7a)))) (q (q (q (w 0x17c030804300c6 0x2214579804190da 0x1b2c442404380fe 0x21a021c04300fe) (w 0x19a41848889068e 0x21d4021887914ea 0x1fc4428083018e 0x1fc44289970082)) (q (w 0x217403f88850602 0x1b544e940418102 0x68c2f640438d82 0x1b1448440458f8e) (w 0x1ec07089fc80bf 0x104402e406180f2 0x834103810d020e 0x271c05082b680c7))) (q (q (w 0x70463982ef137e 0x9544ce407f850e 0x16ec4284081941a 0x20ec573882a8107) (w 0x20aa042c5bd0b7e 0x16f42df883b1b4a 0x37144154087905e 0x3862de85bf1076)) (q (w 0x20fc69485171065 0x1b2c42a80e10cd6 0x1b0442c85770d8a 0xa42043c083010e) (w 0x32ac4e440e185ea 0x21c04241078d76 0x1dc41940838106 0x20c424802f1a2a))))) (q (q (q (q (w 0x1b044f08859105e 0x366c2e5882a805f 0xbc543883b09a2 0x20ea017c0831092) (w 0x133c5c040858b8e 0x1ecc3fa408787c6 0x20c0438848821b 0xbe0178851010a)) (q (w 0x40a041c54b0f65 0xa2c33184db018a 0x140425a877c810b 0x48404d410388f6) (w 0x1932091c30f062e 0x294257417988ca 0x16242c580cc8347 0x17cc22f843e8377))) (q (q (w 0x86e67688de841b 0x19c41aa8bff0d49 0x228c6ca88cc8443 0x15dc48d824791be) (w 0x11ec12342919236 0x91e47e891b0aee 0x247217ec5c711e1 0xc5645a889f163e)) (q (w 0x280219ec23500d9 0x10450f434f80da 0x104374441d805e 0x111e02086ea886b) (w 0x1bc2024c0410091 0x10436c450f8082 0xbc020806a8a3b 0xbc02086da80d7)))) (q (q (q (w 0x10401786f28a7b 0xbc02086f68b2f 0xbc020893a8b73 0x18de01786ce8b83) (w 0x2e6a334c02f0dad 0x2e5a341c02f0082 0x1b4a34bc041005e 0xbc00346bd805e)) (q (w 0xbc020870a800f 0x1b4e0178ba08d9f 0x2bf236bc02f1769 0x10451046d9805e) (w 0xbc5d246db805e 0x10461b46dd8082 0xbc2bd46e1805e 0xbc0208b7c8af7))) (q (q (w 0x1040178a468dd3 0xbc02085208dd7 0x1bc601787228a43 0x1bce020802f1711) (w 0x2e1a37bc02f187d 0x1040cc470b805e 0xbc020811c8333 0xbc020894a823b)) (q (w 0x1040178b448e33 0x10401783428e47 0x49e02081268687 0x1d6e020802f1809) (w 0xdde017804106ed 0x1d76017804113d9 0x1fd6017804110c5 0xbe017804105c9)))))) (q (q (q (q (q (w 0x10d2020c041101d 0x18dc21a42e58b2e 0x205e1a28aa6901f 0x10d2415c0070e29) (w 0x20be0b381651b3e 0x13cc36c85070091 0x2f543ad483389ee 0x20ee10d86f8906f)) (q (w 0x20fe06b8c1f0f71 0x1a320c4c1890ccd 0x38c06e48458326 0x38e1c18d0c81bb) (w 0x3a424c07911c1 0x263a071c28f01c6 0xe2c01c484f879e 0x27945398c248073))) (q (q (w 0x21563b485c090a3 0x14d430583cf1a75 0x199c0268d0a90b3 0x1cc251404d80fa) (w 0x218617d8c9490bb 0x37aa431c28715c9 0x1a6c430486580b6 0x25d2434c0c512aa)) (q (w 0x2fc16b486d8982 0x215642a840c90e3 0x21d60fa81f10eb5 0x27044b7862d1675) (w 0x4f41ae82b690f3 0x37240a9413d8ce2 0x22062dd890490fb 0x18c40af815b1481)))) (q (q (q (w 0xe1435d84651b72 0x18c633b805e88cb 0x35bc442cd291189 0x8d41808a750612) (w 0x842bb86311216 0x2212444cb990d82 0xf1c24980770cb2 0x1dfc11a89030966)) (q (w 0x27844588a230fae 0x1b040108889120a 0x239a1e3c6311216 0x222448283c7010e) (w 0xf1c2688d9a878f 0xf1c6ea88f4878f 0xf1c11a8978878f 0xf1e33b805f1baa))) (q (q (w 0x18c62b0851707f5 0x226c0a389e11161 0x25e431888c5078e 0x8448584850ac2) (w 0x1ff45ca8a38828f 0x19dc02f81468c63 0x23146f189ca828f 0x22c454a83c71136)) (q (w 0x242c0a388f513c2 0x17e010867700be 0x226c2e5806d11cd 0x5c05b406d878e) (w 0x2bfc030812f002a 0xa2415b82b507f2 0x2216098876a825f 0x17e02f806d1205))))) (q (q (q (q (w 0x241431586d51a99 0x172c47386c10b7e 0x1b61e3805f1136 0xf1e1e7846f07fd) (w 0x7a60f3822d03d1 0x7a40dc80cf160d 0xf1c02e84570796 0x1e4a0f4c03d05ea)) (q (w 0xf417d8d550f22 0x30c09c8b20845b 0x358431485ec878f 0x4b4054445783a2) (w 0x11cc1ff412d81d6 0x18a633084a288df 0x148c619811919a9 0x127408cc53512aa))) (q (q (w 0x21023c9c66f0a6e 0x89c4aa48898a6e 0xf8c2aa888a911b 0x226e6b081e29117) (w 0x2b605680af101d 0x14ea453c1310149 0x82c40a85ef087a 0x2672458c553070e)) (q (w 0x12a465d48bd8d82 0x1a0445e855b0aba 0x12a6360862b0daa 0x207e254881f158d) (w 0x1b0431586d51595 0x240e12c8d9c91eb 0x1fbc50a443f887e 0x375445285bf123a)))) (q (q (q (w 0x11442cb8b64920b 0x1b2c5d3891488a3 0x22946cd8c8300be 0x23fc6f388f1142a) (w 0x207c49588cf120a 0x1dc09b48a589a2 0x170203bc8a511e2 0x13c209bc7fd0286)) (q (w 0x1dfc2868495023e 0x22963f187610fca 0x2eec46785171b89 0x1dc4958a4d07fa) (w 0x17c23d891d0aee 0x2414063881f11fe 0x17c19e807680bf 0x17c3f7807680bf))) (q (q (w 0x100c0f8880e80bf 0x1b1c02f40778812 0x118c2cc885687fb 0xdc413a82db1a52) (w 0x273a2ccc9e11166 0x166446380d90a2e 0x1666242802109a2 0x29c125890d0e8d)) (q (w 0x243c6cd80d9049e 0x166436084a909a2 0x36624289e11166 0x1b0431586d515a5) (w 0x22743608d9a8497 0x15dc5dd884b122e 0x1b043444599868e 0x166446382f90a2e)))))))) (q (q (q (q (q (q (q (w 0x1334156890f0612 0xab4063806d08f6 0x166606c84cd090a 0x314c6e284331655) (w 0x29d416c848504ea 0x2b4c01088c706e2 0x10ce06c84cd0b32 0x2aec21989e11165)) (q (w 0x8206cc59901b2 0x29c48687e3108e 0x7aa219cd53090a 0xc0401e8661008a) (w 0x1abc308829b1b22 0x184c6df80210c26 0x21c01084331aa6 0x3646a985131b7a))) (q (q (w 0x12141da8b7e808b 0xc0665089ac83d7 0x9cc27880f5064e 0x1f943f187170ec2) (w 0xed612e86af065e 0x111c1c981410b81 0x3d409083271942 0x35242788223065e)) (q (w 0x1d84139868d166a 0x1f943f187171332 0x1c5a090c47b0a26 0xd1c59a87d71726) (w 0x11ec09086b3194a 0x4862bb851303aa 0x7c3ff85b30ff5 0xed430f861d0242)))) (q (q (q (w 0x278418a81d50aee 0x1b423d868b0a26 0x7ac0108485018e 0x4ba022c0d9008a) (w 0x22b46c8812185fe 0x1dfc56783470612 0x139c348832f0fca 0x29c28987e31332)) (q (w 0x4be28980211706 0x1a4429f89e119f1 0x4bc03641d5890a 0x144c3f1899903aa) (w 0x7ae4f288c083ab 0x159c34883950d65 0x26143bf87970fae 0x144c0f584b3159e))) (q (q (w 0x51a0eac1d50042 0x121402281d51856 0x47c080404581b2 0x31dc0a341d5812a) (w 0x19b4242847b00d2 0x17342bb86da828f 0x175c63b8abf00da 0x840348c230df2)) (q (w 0x51c18482770cda 0x243402887e30fa2 0x11406c8513090a 0x1fb420640518612) (w 0x4041d4842704f6 0x1740ea811b0932 0x17045fe87110ed2 0xd9422980f500b2))))) (q (q (q (q (w 0x1ff427784f1186a 0x25fc3a986b30286 0x1f5c3e8825d0efe 0x144c3458a23068e) (w 0x14fc036814788f6 0x19b41848051014e 0x36401084850cc6 0xed62428bdc80a3)) (q (w 0xce2097cabb025d 0x29c14782bf0fe2 0x36428980211706 0x1acc1b28147008a) (w 0x29c1478051025e 0x841da806d1706 0x4be02280d90a26 0x13c455e80950161))) (q (q (w 0x1dfc3a9879b092a 0x11ec3eb87d10fb6 0x1dfc37d802e884f 0x282a219c7e50fc6) (w 0x1a3442284ef0aea 0x144c4cc876112b2 0x1c0421344cd88f6 0x2eac1ca85b9166a)) (q (w 0x184426687970ace 0x1acc35781430ffa 0x278c14d85130866 0xed4036812f05e6) (w 0x144022802101b2 0x1463608464808b 0xce4169855b1acd 0xbe406b83fb0cc6)))) (q (q (q (w 0x18fc4e4412f808a 0xbe6254804485e7 0x263452f863d1159 0xc2445a86c1049e) (w 0x1b423d80d90a26 0xbe409780450aa6 0x3642898aa8872b 0x1142a9806d08f6)) (q (w 0x1a4c2008be6876b 0x96c67c85f50be6 0x272445081070d76 0x1b42ba8abf0c4a) (w 0x23221fdc6c10aa6 0x93e13a8ac3049e 0x1b04213cad71391 0xfec12783b48867))) (q (q (w 0x1b423d80d90a26 0xbe409780450aa6 0x1144b280d9872a 0x19b40228d4d05f2) (w 0x7c24c404581b2 0xcf402240d98046 0x93e2648044825f 0x29a17cc2350089)) (q (w 0x3ac05589bb0b02 0x377c13085710bea 0x3c2d882d9006e 0x1ecc3448941196a) (w 0x1984242868b13ea 0xfc27183090cc6 0x152c365812f05f2 0x280201fc045049e)))))) (q (q (q (q (q (w 0xfe01f812f05f2 0x3ae0b580d301e1 0xb0a097c05b1bc9 0x2dc3f0416b8126) (w 0xfa127c58b0b12 0xd3a01fc0451b76 0xdc46294045846a 0xb0e13d810084c3)) (q (w 0x1b6427881d51b9e 0xd1c09b85b90e22 0x1d4c35983750286 0x150a17cca230fa2) (w 0x1f243cd87c112fe 0x100c28484ee867b 0x7a4699800e869f 0x17411580b883d3))) (q (q (w 0x254c22580290c4e 0x23aa014c8490186 0x243c25c83959ade 0x19e42b1839e876b) (w 0x1f943f586df0dca 0xfee171837113ca 0xb7c02480931791 0x1b943e0894703ae)) (q (w 0x1f0c39f82a50f96 0x12ba16fc2e304ea 0xf8c52c895b019e 0x119631a88ae8897) (w 0x2422225c4c70895 0xe7a264c06d0b8e 0x1f044a3836f028a 0xb020a2c7cb0dca)))) (q (q (q (w 0x35121b6c1b306da 0xbec1fc436f87c6 0x1a9435082211992 0x154c1aa828914a6) (w 0x2f6a110c67118ae 0xd4c52544cd985e 0xe21a9c889197a 0x2224266835308b6)) (q (w 0x35b21a9c955045e 0x60c33344e39316 0x228c6a881d1030a 0x18cc6d088b909c6) (w 0x311c4ce866f0c9e 0x60c68287b88307 0x2554117823306a6 0x133446f8ae31112))) (q (q (w 0x1c5c34b4183988e 0x26643b08a2683a3 0x138e143895686a7 0x1e3446b89ff087d) (w 0x16fc18a86230b0e 0x147c139851b1072 0xd1c0ec8195014e 0x1a1c16c82ff0fe2)) (q (w 0x136426a889311a2 0x1a2c01f88c30cd6 0x76601f88c318be 0x233c01f84e51185) (w 0xbe221fc8c10d8a 0x13bc12e811f08a6 0xaac32e827909e2 0x2e1a3851f0016))))) (q (q (q (q (w 0x1d044bf8753032a 0x14146ed87d70fa2 0x1b2c46888a9118e 0x1a0456982d905fe) (w 0x231433587ff132e 0x230c6ea889309ba 0xbe636288cf007e 0x2e51189390015)) (q (w 0x233c28d8029087d 0xa626e84a30d8a 0xa427f81d9087d 0x1b1446782f90d96) (w 0xa633584dd0d02 0x230c01f86c5119d 0xa2c41440298052 0x171c46041d98ce6))) (q (q (w 0xbfe266894885f3 0x10fe64486bf14be 0x1dd2266c67310b9 0xb344e344d58cde) (w 0x24240438880859b 0x34144e4406d80da 0x229c19244e58d7e 0x7a626d81e88a13)) (q (w 0xb1a116c4db0459 0x18c007840f082a 0x239a031c20b040e 0x1b42036c4c900da) (w 0x3cc26642c78326 0x1afc4ce40f38ce6 0x10560988014881f 0x272208cc5370231)))) (q (q (q (w 0x336a10cc2190416 0x1afc21344c987ce 0xbfe35f82fe8a37 0x32e22a1c58b13e1) (w 0x16822b1c673018a 0x1c0c28e821f0446 0x126c32c847f0162 0x87e4c287a10926)) (q (w 0xe2110c6bf0441 0x5aa111c6350ab6 0x163c10e416b812e 0x15c622385a8843b) (w 0xe9421181670869 0x1e4a1d2c32f1866 0x9bc11c459982a6 0x16a61748c288473))) (q (q (w 0x201c054814f0269 0x28940a980b91aca 0x171c04388f2826b 0x1024201880e829f) (w 0x187e01089288c3b 0xe7a31ec0a711bd 0x35ea31fc16506ea 0x196613b80fd0e2e)) (q (w 0xfc336c6c500bd 0x31042eb80448d03 0x14428b45d78d96 0xd9423245178bae) (w 0x175e4e8813688cb 0xa3c5b785171b21 0x42419542f785ee 0x14228bc58d0bca))))))) (q (q (q (q (q (w 0x2a028c385117a 0x1f444bf87531a3a 0x264c45782e71446 0x202429f806d12f2) (w 0x8417b803f1132 0x1464362805f00a2 0x14614789568017 0x2bdc34783471165)) (q (w 0x2e54a800a85ef 0x39a28cc70f0869 0x20e4073c66b09ba 0xd8e09f83628d0f) (w 0x61c02584f90401 0x39a025cbcb0456 0x312402584fd0832 0x21242a9800b0726))) (q (q (w 0x129a025c66b17ae 0x2bfc594843d0876 0x18ec62442018bd2 0x17bc59f8b288457) (w 0xc6434a443b95fe 0x804115843b040e 0x348c3ce80a902ba 0xa2441c800b17ae)) (q (w 0x130c6f942018cd6 0x2914073443b8cd6 0x320227cc66b09ba 0x2c115815d0172) (w 0x26c231dc66b0532 0x2a4432815d06c6 0x54c00580b901ce 0xd8e100804b12f6)))) (q (q (q (w 0x96c650881d0bdd 0x135418c85ee8d13 0x57464080bd0c0e 0x18244aa8689001e) (w 0x54c005802506c6 0x1edc31d866b0532 0x151434d80e68633 0x117c20d43638cd6)) (q (w 0x17a4195836300b2 0x19ac0a982990632 0x20c2100c2010096 0x10441d984dd12f6) (w 0x12e33582010096 0x16340258afb0be5 0x19ac1008839063a 0x19ac5eb404b8d8a))) (q (q (w 0x129a025c04b0403 0xc6620d8805087a 0x19ac4a985ef08be 0x28c08481590456) (w 0xc7c41c82010222 0x2c02583210cd6 0x129c26c87ba8097 0x8ae33586290403)) (q (w 0x8ac18ec97b0a75 0x12c02e86651626 0x128a115c05d165e 0x8aa100c66b0402) (w 0x8ae0258201102a 0xc7e224843d0bdd 0x28ea100c2010456 0x30cc332858d0146))))) (q (q (q (q (w 0x280c4ec85ed1652 0x12c40a831f12a6 0x2d442f9422b8402 0x8ac335866502a6) (w 0x20e4051832c8457 0x19ac100822b063f 0xcb2100c04b1406 0x54a115c8390222)) (q (w 0x80411586651b86 0x8060258a030cd6 0x12c501866b0d0d 0x111426e84a48643) (w 0x424051805d0642 0x280c3358839040e 0x13e2190c2010096 0x4fc02e88390172))) (q (q (w 0x8041038321064e 0x39c335804b1406 0x19ac0258a031072 0x112421e85ea81cf) (w 0x172190c49f1062 0x17ac49b8411105a 0xae224802a86c7 0x19ac6c881cb1401)) (q (w 0xf2c1d884af02be 0xd8c015805d105a 0x39c33281530986 0x280c10082070416) (w 0xae025866b0016 0x254c02b88150039 0x12c2f18bf30652 0x7633584c30056)))) (q (q (q (w 0x334c4a683b70345 0xc94194866502a6 0x8ac18e40e7840e 0x16c3358bd70636) (w 0x740738357040e 0x1a120afc04b0986 0x14ec25780dd0ade 0x334c4a68d27076e)) (q (w 0x57c5fe866502a6 0xd5c103805b0cd6 0x12c261801d01ce 0x54c1d98cd281bb) (w 0x127c560831f0cca 0x130c025820701ba 0x37600e866b17ae 0x20e42c684110645))) (q (q (w 0x364450040e78146 0x104443e83db07ca 0x37402e8839079a 0x179c14c415f8cd6) (w 0x39c0af81a382a6 0x12c06e805d0876 0x743358bd70056 0x31a45a08b9c81bb)) (q (w 0x33a425785250186 0x15c2c683b30762 0x39e33584c3105a 0x37407381090345) (w 0x12c3358bd7003a 0x1d8056 0x0 0x0)))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,229256563482677),(3,1805979736741134340),(4,139101912670389),(5,16711639223),(6,1387139475112747028),(7,13825851550),(8,15385733098532436926517),(9,871612549930657686858421125197),(10,981874339568910491),(11,981891931754954907),(12,7822324820191506407575),(13,1022595298863129988764095176786),(14,136904969986235),(16,17047691390),(18,139651869827254),(19,1878054926387961875),(20,16711598134),(22,17047576702),(23,15385147557460872699908),(24,10847144907794660253730),(25,1468216364308684866),(26,9445872510601206177980),(27,15503777943),(28,140201558532279),(29,1153051260938985641),(31,16711131221),(32,614054530138126393590352691218),(33,1148554810150936760),(34,16711991521),(36,1783467236833591300),(38,9003051563742890737832),(39,1369127825113989160),(40,1099007517198344375),(41,1441184869865873447),(42,1071983718196175017),(44,138552223965364),(46,13691617436),(47,16913473660),(48,9371792768990681841823),(49,8670884048183659610267),(52,1144037462735388731),(53,222656339492894),(54,1785946),(55,16711852213),(56,96725281459813916304801824),(57,959373385405841557),(58,13825990823),(59,2170443155347414701820859834843140),(63,9003051542850559189161),(64,1153061707843240111),(65,16040911073),(66,117111478722739),(67,1892553),(68,1396148323836420118),(69,959370086871089316),(70,15772475593),(71,1396185707164639270),(72,13020446739),(76,17047289982),(77,1270064574820999191),(79,17047027838),(80,127008827957397),(81,106663500800149),(82,119857237680279),(83,16711630906),(84,7158138430403755819156),(86,210472778704296257388619669508),(88,1243022086335799314),(89,1243039678521843730),(90,106663500816533),(91,106664775925909),(92,117111008805013),(93,873797844385112213),(94,959373384130732181),(95,13020618931),(99,136904634491092),(101,152834129715218),(102,106663500832919),(103,106664910143639),(104,15504007319),(108,1531274456545771525),(112,12282306723),(113,70729761348287922366070938),(114,140754603122919),(116,1139513522209980564),(117,8302007711856162234504),(118,1058472920522186918),(121,8117540287063193460898),(129,4464548965035050205204),(130,873787398823321755),(131,9445881514501993226466),(132,873801142919995547),(134,1040455772226904222),(136,986394983572717723),(137,12483518613),(138,1040442027123564713),(139,981888635099136155),(140,9335047913925221171363),(142,432388448268328987),(144,628948804592237186370552373416),(145,777511577262194832877031866391),(147,6247190154822971281194417232568324),(148,1139534415615467691),(150,534848736441306147973359632520),(151,1153051262080098472),(154,604182446987116810461181714594),(155,215529915670606),(158,9335047897981899915421),(161,25636626479),(162,13909115278344661123103),(163,31074355675946107822293860504396316725),(164,1414164371814653978),(166,15975159608603635302422),(167,139653479907449),(168,8265114223706931101832),(169,13020651699),(180,1297089471455658007),(181,11437260579666835709971),(182,1013420429225042077),(183,972852288517496853),(186,1342104577746755623),(188,140753327751375),(189,127243058301481241373081635),(193,5192928284428571857084376981938296),(195,8080547705979137286298),(196,134152365367459),(197,8117540287063193477299),(199,15237474504785585840163),(201,15704498285),(204,188182603630526434778720468996),(208,94569275629730),(210,1040442026989346984),(212,1396185707164540963),(213,1103511114074251439),(218,1369121227842879528),(219,557137098163348134175169650777),(221,127008828022935),(225,1148518522038804630),(226,1071983718196175011),(230,1035923583082487970),(231,1035927981128999074),(232,17780412347572880980241453911611162628),(234,1270046982769172501),(235,96725429042773705840017453),(236,8670987645270283952290),(237,1013427026294882473),(240,4612172457768370216980),(242,604181238061297155145915097141),(244,7859218299542027092124),(245,1720485021033160776),(260,1035930177400258623),(262,8781708649257623896234),(263,71939794188730202729169068),(266,792376528107145132633334587418),(268,1148547110213738679),(269,1116994974384062515),(270,1071986469458370723),(271,69287875479875415220895062933547220996),(272,9408979011457126981813),(273,17114259637),(278,1008923428009713833),(280,1153052360450621608),(282,16711950505),(283,1135037410910306460),(284,8707709974640019710116),(288,1139540462862295221),(291,614087780542433714377885417563),(293,140204444541144),(295,8523418180336443867304),(296,1157554312018534575),(299,13355929156956256428111),(302,572025879535517756),(304,69822679785510),(308,129208120066218),(312,7010605019008362463400),(325,13020602547),(326,1724929240925356058),(328,74961887156150512749838418),(329,1148547663124029642),(331,11363685274753574543410),(336,127243427452557489923858453),(339,11363577186163292930067),(342,134705678319817),(345,846777897163456660),(350,8781708652003919814830),(353,85231410343862726935412763),(355,208922913775675),(358,69823804871354847736512663),(367,62642323680923100840896280828242526212),(370,23576857594774246886965252),(373,102762052371028396944760900),(377,17114652855),(379,14020534401300226211931),(380,109963377582134),(382,138551887888505),(383,140204712829115),(384,76773837048544656140681370),(385,614082641722238621718240624804),(388,16712114228),(390,8265096210405583953978),(394,76170812957749643903492198),(396,73752518736288500973846676),(400,41875631364498632434733983338654769348),(409,1035951067718426709),(412,104465954169010),(414,13909417042062166655007),(415,208915598368813),(416,1711436584387567645),(417,6247170344760028166065747717668868),(422,208915598319661),(423,12765628834200622350413),(424,73752002110347100885827732),(425,1032513932521261816586691108946),(432,138552223965370),(433,4949497274085001769364023431159980),(436,1414162722144378906),(438,11437445227251558137903),(439,140203236335782),(443,427412432859333708665878816354712972050436),(444,842270998262964375),(452,140201558532283),(456,139651869827258),(458,8486511180839580909640),(466,64474048793096376893268679392244367364),(470,27918327870),(471,127243058445614023782727747),(474,69521499593437848087085145),(477,828762948495548552),(483,66801121486525338326737053),(488,112163609419970),(489,463915845555757097),(492,127007418769566),(494,7158138430404091420820),(496,127007486189734),(500,1035941177416278210),(501,8523418197930777542850),(507,1058458075168858268),(508,11476992165),(509,4686017983609693503543),(510,16711950460),(517,539067419000905798761328439263165797466151),(519,140204712976574),(522,981888633555632283),(526,856686849345768623773202079748),(531,17181958331),(533,1396149973036736534),(536,1585320401054572613),(537,17114800315),(538,1747438439814627332),(539,128452353245149422426865732),(543,1148557007496069171),(544,3121499),(545,140753461944496),(547,1769956437951479812),(549,127008694149303),(552,115457101611025164501631006),(554,123159329726664),(555,71335294362929936121258146),(557,140753327743152),(558,119860459299015),(561,38388006738036870464552996),(562,954863731954147380),(563,12986944727089064566861),(566,1513254010252525640),(567,972890232944361608),(570,1153052362262978765),(572,1008921229322191048),(590,9002984002600916500642),(596,17114800359),(597,8265114208313365659784),(598,14094352928083975266431),(612,127007485903006),(614,8117540287062723698850),(623,8523323608043005337778),(625,1099007517198311605),(626,17114833079),(644,65893467774016297914032279),(647,1823999633479925764),(651,586854611388841198776564859037),(652,1274560478940725252),(653,17114833083),(654,1805985234970443780),(655,37782326334113491792052260),(656,970651379850946947239712981038),(661,123709890928812),(663,8523409185232421052594),(664,139103322218668),(665,37782916801080430097506354),(670,224855362748446),(671,136903896236219),(673,140203236073635),(678,17114603694),(679,9002857885317668946068),(683,134155922268323),(684,8671010170415783207082),(689,959370086871089321),(693,12986944725439193096224),(696,24483625881584896529629188),(701,213861655527428),(702,227054654545955),(704,4612172439626495467540),(705,1878059874593038386),(706,1878059873988960291),(712,1711436584387780661),(715,213860246470686),(716,76472712524400505577291963),(724,1387175209240772653),(726,69823841800875090709463190),(729,563000534647611412),(730,134705678393545),(732,217708537167902),(736,215509513912350),(738,1116985074618523721),(745,134155184283796),(747,215529915670631),(752,1067482319807004875),(767,17114603707),(771,139104127639708),(777,1720503715952509055),(778,73751633161954827477205143),(782,264946674236677399775751061508),(783,17046683768),(787,16040943774),(788,1022438076189417620),(792,4685909874676098007071),(794,12752183477),(795,1751936541212688388),(796,129208119845033),(798,12483231802),(799,11806488217657130024991),(802,1139542112129949884),(812,242663753787876050948525039647),(815,237501088940082),(820,1787965338231652356),(822,2039932),(829,16443195450),(830,1013410533620392098),(832,2039893),(833,225330175238654026754770034692),(844,959366238378991780),(851,1153060608600088757),(862,1769950939722170372),(866,2072825),(871,6287821823397080316826903453614098),(872,208915598770235),(873,1751946989861617668),(875,1769961388371099652),(876,1787979085415464964),(877,1022576859755666032915032719390),(878,980472087971674499862600310788),(879,3449209),(880,1751970081485447198),(881,187473309876274),(882,3547457),(883,7969894260384052986004),(884,225328059175747842285173432324),(885,56494056020445599944195915579765571588),(886,1103511666849964207),(887,130869835760325128897200163),(888,25692736060538478311809058),(889,7707630123940124130319797833916420),(890,140203236540617),(891,8539877397150623018251541990006788),(892,227055728476210),(895,2285845),(898,2498837),(899,3350805),(901,51176981723552188949457165492177485828),(903,3186971),(904,3219739),(907,231453774987314),(908,25692219515670119061798916),(910,235302065684530),(911,3514715),(912,3547451),(913,762596756419363973098348118020),(914,1387207645035118597),(916,208915598639163),(917,3186987),(919,3285291),(924,11806353088777319522335),(927,3416373),(928,3449141),(929,3547445),(930,38387453335714659312222246),(932,3449143),(933,1720444883825385534),(934,3383611),(935,3416379),(937,3383643),(938,113945944462624711372398674),(941,264946674236686412472698241028),(942,213880648228971),(943,1724912746170351648),(944,3416411),(945,229254751731762),(947,2761035),(949,1058448729051619482),(950,10441334571815429300290),(952,3252569),(958,36573400640615597048528916),(959,3449173),(960,9445836476856116134059),(962,4686017978659609444407),(963,1148548762366976169),(964,129208120066204),(966,15772475558),(968,8154433759266351587464),(970,2892123),(973,3514721),(974,9003069570993702215829),(977,3449189),(978,3449191),(979,3416427),(981,3481963),(982,15101116599),(985,16040911006),(986,126456051998774),(989,1071985917353828522),(990,129208119910569),(991,139651399532665),(994,873796195117645972),(995,12080996517),(998,127006680727720),(999,131405465510039),(1001,4612231013361833705528),(1002,169328750534697),(1007,4612231013362437890104),(1017,1062978720179380399),(1018,7139678080733797925053331755335684),(1020,1139544861982859477),(1022,25636626463),(1024,1139534964834451639),(1029,1098999269653323977),(1030,25301082174),(1032,130305551278274),(1035,11806353090426586963997),(1036,572023679035596856),(1040,1117009269243183173),(1041,28186763319),(1042,16980385973),(1043,130857387466947),(1045,1274554980711415812),(1047,240187571256408378218071080964),(1049,7017953910736965965081660914614276),(1050,130857387475139),(1051,470968576210641518110219094886537719169028),(1052,134156190769330),(1053,124830741298040616528920658),(1054,134156190654627),(1055,1148554256703627384),(1056,16980484252),(1057,210015244214327),(1058,208922913775708),(1059,210019204644991),(1060,1794207),(1061,3615931166605556752425),(1062,8523413676736950714534),(1063,1139531666299658441),(1064,571987942693027878),(1065,878304192523108507),(1066,32039412254177979615526942),(1067,572025879400996917),(1068,1139527817472065737),(1069,127008761036958),(1071,12282405030),(1072,846776247359185044),(1073,117110606323893),(1075,1387141674270367780),(1076,9482765986102764806313),(1077,1387177408398270500),(1078,117111948648643),(1079,15772475431),(1080,873802793596797078),(1081,113262516822174),(1082,264946674236744958718098243588),(1083,1144050660566425726),(1084,127008761356489),(1085,9150409311109021220904),(1087,109963243364404),(1089,1058472920656478411),(1090,8670820997789681836189),(1091,102266125508775),(1092,139104127525077),(1093,127008761405641),(1094,1139532216055193765),(1095,1062978718233223331),(1101,69520023849412203342274724),(1106,14130615836411823800349),(1109,121509458256066),(1112,5172638442650769978507397606891695),(1131,1121520566727565490),(1136,1794222),(1146,140204444541097),(1153,100067035119783),(1169,1153051262080065712),(1174,73751411792017094171631673),(1175,100066833408057),(1176,15503646889),(1177,127008761045161),(1178,14497136823),(1183,208915598770229),(1185,1139540462862508220),(1186,126455917781044),(1187,3383607),(1188,140754468643004),(1191,13490503830),(1192,9039976582034362949807),(1193,15906726044),(1194,139103053717676),(1195,134156191064242),(1197,127008694272195),(1198,1630363545428901930),(1199,11363464596172743024660),(1200,1342104578082299938),(1201,1585320400853246025),(1203,1153060609203863713),(1204,29231214808625535312688619515614779011505802403858),(1207,127007888842902),(1209,8707903644818099069097),(1211,1387210943570026501),(1212,1135030266031145053),(1213,16711950549),(1214,1711436584387829820),(1215,3383679),(1216,210564597612600),(1218,3416405),(1219,8523368656685273522371),(1220,4949452701290824713888526644977714),(1223,1139531666299625668),(1224,17181909205),(1226,11363757330148522106900),(1227,16711852216),(1228,3416445),(1229,3121529),(1230,140754603008190),(1231,4612172460519565443146),(1232,1058449279075770522),(1233,1139515171880214682),(1234,27717001278),(1235,12544200351321898524740),(1237,855787295844245658),(1238,139650796011694),(1241,13208440772759499882534),(1242,9445872510600535015637),(1244,1720444883825188926),(1246,23690469486),(1247,1040432131384615062),(1249,1071983720075288745),(1250,3121493),(1252,2089134),(1254,15705137349),(1256,210015244574799),(1258,1724932538856038453),(1259,1035941177416278213),(1260,71939794188723605458084010),(1263,140754603040951),(1264,2039989),(1266,25636626487),(1267,1711436584387829813),(1268,8301940157861751857321),(1269,4686036005156035461182),(1271,230905831325749),(1273,1099007517198344373),(1274,15503999183),(1275,11438125272444625674278),(1276,102762716471829448997773332),(1278,76773726363573865208463530),(1279,1071983720075485385),(1281,1071985916682657955),(1284,1148554810150756539),(1287,138553901154425),(1288,1098997070629937309),(1289,77380587606835733886230722),(1291,4685909894469522161723),(1292,136355481845859),(1293,1071985916481134748),(1294,14228742341),(1297,208915598639157),(1300,69520245219352135603650710),(1302,136355146301539),(1303,1387175209643450404),(1304,572025879401300023),(1305,1441184320042999840),(1306,12544276913065319637074),(1307,13355938164705535516714),(1310,4686036004055785627703),(1311,208915598762044),(1313,8633950029289935356063),(1316,842274297670394025),(1319,9003065076739923656866),(1320,1148557009576886492),(1321,1148557009576886460),(1322,25636626491),(1323,4612172461069388365874),(1325,1040435979809480854),(1326,1139544861981777981),(1327,102266796671027),(1328,136351657132089),(1330,11363464596172608708628),(1331,10183039606441044516882),(1332,1153051260938977448),(1333,1058466321506148515),(1334,1153061708312985787),(1336,14130620340011451170884),(1339,990910679573102771),(1340,27717001271),(1341,25569517623),(1342,1035952722691031239),(1343,1711436585126027349),(1344,14295810231),(1345,97318457401512),(1346,572025879535648827),(1348,228706942304318),(1349,13624737989),(1350,4612122918174683791392),(1351,25569517678),(1352,4686036005156035502171),(1356,4685968444562810060850),(1357,1387141124581662740),(1358,1720506461778788479),(1359,13423149177),(1360,1071983720075174051),(1361,127008828022932),(1362,1153060608600146101),(1364,4612127421773908451378),(1365,103366643826847),(1366,210564866211893),(1367,134155586724023),(1369,29621708125842119395303462),(1370,11363464597822077575204),(1371,9335124487216131555484),(1372,139104127262869),(1374,1585320401054638109),(1375,15705358435),(1380,1396149973036736550),(1382,16980582569),(1383,12544222869869992517705),(1385,140204444647640),(1386,1153061706299465897),(1388,1396148323836420134),(1389,1396172513293557801),(1390,9445804945609732980912),(1391,1720503715952541823),(1392,139650796044462),(1393,112712626946228),(1394,959370087005331634),(1396,11585127268431583174682),(1397,8523251547150365376681),(1398,126458065264724),(1399,7010609527555859161245),(1400,210015244607591),(1402,972891882211803305),(1403,1711436585126076507),(1404,1135043461243666541),(1407,846779546430947482),(1409,8670825501939333480623),(1410,11437233557518980358191),(1414,1711436584387518493),(1415,1067481766225600674),(1416,1153060608666992821),(1418,1067454278904684692),(1419,1135028614817333413),(1420,905324691983769766),(1421,116561655308372),(1422,8781690634856362746021),(1425,209465085984824),(1426,1040455222471082038),(1427,123708548628649),(1428,112162871140533),(1429,8486511180289757937703),(1430,73752629430267590202638484),(1431,1071985919098577069),(1432,8523251548799699968169),(1434,1711436583985127484),(1436,239481111411989760565210092658486418263222117002870802),(1438,139104597319867),(1441,9150593986731625611357),(1443,98967321780281),(1444,1693419986855043128),(1445,136904298635433),(1447,11363577186163293044765),(1449,136354878259320),(1450,12544222867670566584397),(1451,572017629775437850),(1452,441397847418904617),(1453,1071985917487825052),(1454,572011034249224247),(1455,855784545857093791),(1456,8818584103212975202470),(1457,104465887019177),(1459,8265114223707065335944),(1460,1878054926186668085),(1461,138555109474428),(1462,128654940856372),(1463,1040432681274720425),(1464,15436415097),(1465,116559507824724),(1466,130857387598025),(1468,9445746396615688134816),(1469,1153060609204248796),(1472,15503917254),(1473,69827377725499),(1477,14093884488297558270007),(1478,4685968444562810036277),(1479,572015983461023794),(1480,11437553315291949621270),(1487,76775312959227682126209225),(1489,134155184283844),(1492,11363577187812761837597),(1493,115465402853035462873514063),(1494,139650460467263),(1495,1053945129424142495),(1496,15503794359),(1497,134154714382484),(1499,1135043460975624316),(1500,12544200349672429494291),(1501,572011034249191477),(1502,1071986469458690123),(1503,170982447480891),(1506,9150639029325103300719),(1507,1071983720075288751),(1510,9372067508909453508776),(1511,1139541563380678826),(1512,1071983718733037726),(1513,15973802179),(1514,12765583798204147130397),(1516,134156190671011),(1519,1098997070629601373),(1521,10183012602437211217941),(1522,563009331009085466),(1524,1342130966160039973),(1525,1558296054712672282),(1526,140754603065503),(1527,136903963353284),(1528,124809402450117),(1530,229253677752355),(1531,14130777950603501297690),(1532,11363640238757300838436),(1533,71637488735172821102379162),(1534,855786745484386458),(1536,3615931166055868063782),(1539,29621708112329671178600470),(1540,1531277205727518793),(1541,138554371817629),(1542,15033704604),(1543,76170812975764039258701912),(1544,1724929240925380634),(1545,209463542431794),(1546,229256563884124),(1550,1139541563380875466),(1552,1040455772226789539),(1553,210015244214303),(1554,11437553313642615029798),(1558,126457259958374),(1561,139101912670395),(1564,1153052362329809071),(1565,37782916629923850497703956),(1566,1139515171880214698),(1569,9408897926320587399322),(1570,120960776315061),(1573,129207314702523),(1574,1693419986049638456),(1575,15436677241),(1576,28186763326),(1577,571991241227935782),(1578,124808261599429),(1579,1153060609204125877),(1580,1693479915943305304),(1581,124808798503109),(1584,139102516584617),(1585,8523224525002509721750),(1586,4685968444013725483040),(1587,1139531664554655925),(1588,1099002018432123028),(1589,1878069771338784859),(1590,119695462328302229329870880),(1591,855784546662473897),(1592,1040440927007817886),(1593,1040435979809628329),(1596,1153051260939133103),(1598,1040456322788171959),(1599,1071983720075387046),(1603,855784546259771542),(1604,140204712829109),(1605,136352864600167),(1606,1148544912868319406),(1607,124259109609650),(1608,130857387499686),(1609,14295793845),(1611,756674562896650293),(1612,14765695157),(1613,140203505017033),(1614,140754468380845),(1615,126459072544967),(1616,846779546229661850),(1617,134155922219171),(1619,38387453542908282603651134),(1620,12986944727089064615967),(1621,1062978719843868847),(1622,116559507677268),(1623,126458065649748),(1624,4612231013361833672757),(1625,8634031099576356520025),(1627,136351656124469),(1628,9002857884217955917972),(1631,777501304935034428973220593690),(1632,8707921659766834151599),(1633,11584929111147557642266),(1634,102762273731957281459183645),(1635,9002857885317668946084),(1636,9003006503005659103389),(1639,1099002568389443771),(1640,8264898016285704233000),(1643,8265042167210055508026),(1644,9039945032097489870998),(1645,127006881923230),(1646,8781713157804248031390),(1648,14130485216627722174506),(1649,76775607935975732257636522),(1650,571990141984653338),(1653,9298194964216057405525),(1656,1071983718196240553),(1657,126457260597442),(1658,123709823819957),(1660,102266662002749),(1661,1711470125062791260),(1662,1860115304400994431),(1663,1035927976698961979),(1665,136355146694762),(1668,1035927978377003071),(1670,70729171052474814881349786),(1671,8634112146777865838632),(1672,140204444180655),(1673,5152311451789907329214400867582106),(1674,69822679785494),(1675,1008922878186299481),(1676,8781505963632006348969),(1677,1144050657008746559),(1678,954862088324022309),(1679,927846539149631651),(1682,11364311334479701958709),(1683,1058467421688979645),(1685,139650191056955),(1686,1116991672023973949),(1687,8265096218102433816648),(1689,110513200947369),(1690,25502392365),(1691,71032472495102539003814066),(1692,1139540462862434485),(1694,1035951073825595481),(1696,9150512907099087233144),(1697,16644882600),(1699,14020561426196525269084),(1700,208915598680141),(1701,11806461176817845182512),(1703,7010609527555859275949),(1704,905320293467472036),(1707,1243039682212888597),(1709,126455917781049),(1710,918833841128644764),(1711,1896048432163233828),(1713,11363577201006901370909),(1714,13020446871),(1716,1153052362329677997),(1717,11364149204890700701749),(1718,93700901641122298884218921),(1719,123158792691881),(1720,109963646017594),(1721,126458870571104),(1722,126455917600820),(1723,1053942376483864633),(1724,93095921997267403016724516),(1727,1843374),(1729,1117002666804420677),(1730,126458870956128),(1732,29622077177831479294066738),(1733,1053937981793280162),(1735,126456320434234),(1736,16712106153),(1737,572011034249248818),(1741,140754200232105),(1745,94904624722236330264117283),(1747,8523301081247567298711),(1750,139653412798585),(1753,1715997914080157784),(1755,138555109982332),(1757,16711950517),(1759,1720504262822486143),(1765,767606846989042977774929952786),(1767,37782326334113491792052244),(1770,16711852201),(1771,128658296864874),(1772,762597965935600999125800624178),(1774,1720501513707577446),(1775,1153048513368162479),(1784,1693419986855043127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457498 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x482015c6650a2d 0xcbc6c8801d0a7e 0x288c18488af0d22 0x844f287e31332) (w 0x14fc4bc800b0052 0x1b1402f803f003a 0x37637f80ca8097 0x1562025c4330095)) (q (w 0x161c10587f30bc2 0x240c22e85f281cf 0xfc00e8cac8243 0x16c20afc04b07fa) (w 0x1b2c23a85af0242 0x57c47c85870c46 0xfc00e800b0a7e 0x12a090c04b07fa))) (q (q (w 0x21bc629415f9696 0x4841b8815f115e 0x841fe803f003a 0x2c014804b0a92) (w 0x27ba00ec04b008a 0x17dc68e886b0e82 0x23ec00580290536 0x22ba025c1d3003a)) (q (w 0x2262025c04b13c2 0x82025c04b11ea 0x22bc2fb804b10ae 0x23ec005802913c2) (w 0x77c2db404b803a 0x8c4021865508c2 0x1b046888a6d1412 0x12c33640438c56)))) (q (q (q (w 0x9143ad404b8d02 0x57e6ea804a8243 0x12a037c06f0095 0x9d438541a392f6) (w 0x841b884628397 0x65416e84dd0496 0x1414459889d04ea 0x57c025800b0052)) (q (w 0x1b1402f81a300de 0x92c4f280208347 0x12c005802909ba 0x68c34687d112fe) (w 0x344a0d1c6c500be 0x13433285890222 0x2dd462a404d80fa 0x61c24e88d700b2))) (q (q (w 0x1ecc36281530222 0x10c2ab804d001e 0x19fc424801d0cd6 0x57c037804b1322) (w 0x2c0af87cd0016 0x12c0d1806d132e 0x10c0c9866c8087 0x2b3402f4043803a)) (q (w 0x64c51e404b807e 0x1b14219805f0042 0x23dc00e800b0052 0x114025853f00da) (w 0x32bc022cdd50086 0x1b1402f803f0086 0x27ac27f8c448097 0x8402283151a12))))) (q (q (q (q (w 0x64c021800b0866 0x17c02584c3003a 0x5cc0cc404d8d8a 0x34d42ed85a10256) (w 0x26643d383bf0d1e 0x10a45f781e50f46 0x1fdc27f87e50fc6 0x375c4f586b1194e)) (q (w 0x2afc01483710b7e 0x2c2198021008a 0x19ac00e81930086 0x1b1402f804b0986) (w 0x16fc6874029809a 0x10cc01080430052 0xc5200ec045003a 0x10c005801d13c2))) (q (q (w 0x1b142198021008a 0x760bf8d8a8017 0x118a014c66b15a5 0x22bc13b82e71a3a) (w 0x25ec1b588991b76 0x152401083fd007e 0x10e11a800b014e 0x93a022c00b1799)) (q (w 0x21d42ec404b8cca 0x140c279404d8bb6 0x154c036406f9066 0x29c6cd8d6a8257) (w 0x1b1402f803f0016 0x2e0c30f84d10d82 0x25e439487d70e82 0x29c33b88af018e)))) (q (q (q (w 0xfc4f080430016 0xa4063c6c500be 0x112014c0c709ba 0x3754021802913c2) (w 0x1f8c52a4029818e 0x22bc063c003008b 0x2c05389e11baa 0x84362805f007e)) (q (w 0x29c4f0804300d2 0x2e01484a90016 0x301a010c6e900dd 0x53c48f402984fa) (w 0xb5a01fc61f0b76 0x10e14781851a3e 0x1a646308b29162d 0x17e64984450ac6))) (q (q (w 0x248407f80fb0c39 0x29e005881b11be 0x57e10583811a31 0x2daa0bfc53d0f61) (w 0x2d405441878016 0x17b403185ea8333 0x68e13d861c80c7 0x79619284150659)) (q (w 0x1b447f897917d5 0xde40f242018aa6 0x84402b80a48457 0x9c432840579a1a) (w 0x16ac5218bd108b2 0x199c0c281cd0b12 0x296147838505ae 0x2c3c19282f1046d)))))) (q (q (q (q (q (w 0x302c147838505a2 0x56c19640a5814a 0x154c052818103ca 0x296147838505ae) (w 0xb420c0c5bb0769 0x616147838505ea 0x15c28440a5814a 0x62411540579a1a)) (q (w 0x154c1c280a500ae 0x4c400b4057851e 0x724192832d149e 0x35c16b81c304b2) (w 0xa3c2a9805700f2 0xfc42504057870a 0x15241f484ab0a76 0x2e42a98a81098a))) (q (q (w 0x4c402c8675002e 0x964192832d055e 0x154c03e80790386 0xe1416882d700ae) (w 0x73200bc00b051e 0xa3c1c282d7030a 0x6e46a14017802e 0xa3c1c282d7002e)) (q (w 0x64c17b40178016 0x7245d7885a814b 0xa3c16b801714b6 0x5e02b8661070a) (w 0x5a02bc3cb0779 0x2d0c348401781ae 0x2664001863d0bfe 0x2d4a0c2c00b0aa6)))) (q (q (q (w 0x62600582f3107e 0x16ec0dcc00b1915 0x17e02f8c988387 0x83a0e6c40109e5) (w 0x2a9400486bb087a 0x146c3128c9d1622 0x41a0f2c6010d7e 0x180435f86250cc2)) (q (w 0x16345098bce820f 0x8bc114845b156e 0x18942a9813f06be 0x2dec0f286010a36) (w 0x41c52986bf020e 0x22144e441078c02 0x1ae4581413f8432 0x22e459481e59392))) (q (q (w 0x109c09f88cd04ea 0x180c4a98a5704e6 0x154c2fa85491686 0x83e0058107124e) (w 0x22e2108c6d918d9 0xcbc59482198e16 0x120c23d865d1036 0x8a600588cd0902)) (q (w 0x197440d8d2d0431 0x2334240848308f6 0xac33342198016 0x8641448673107a) (w 0x11ec47e813f0452 0x2c08d855300da 0x39e073885a8453 0x15dc48d85750aba))))) (q (q (q (q (w 0x1f5c3a08229041e 0x154c03685f515ee 0x254c3018913124e 0x83e00581070a92) (w 0x1f0c4cc8af71ae5 0x4ec3e2422998b2 0x163c2c6802b0212 0x2472015c9530cca)) (q (w 0x154c01585bb01ce 0xae2ae820f020e 0x345a073c58701cd 0xedc1d983f50642) (w 0x82c4a8820d0be6 0x15242a98389001e 0x12c4312855d020e 0x1634084832c841b))) (q (q (w 0x834501820b0cca 0x8a42ad8389001e 0x4fc324802b01ce 0x1b4107855d084e) (w 0x17d42a486250aa6 0x2f43e2402b92a6 0x4262c7858d0cca 0x12c462d8af51a2d)) (q (w 0x4240998628827f 0x9940e7813f017a 0x12c42f2858d0b1e 0x236205ec00f0d72) (w 0x3162084c6d115ee 0x4243eb86df017a 0x2f62a9806d0bea 0x2f9405d80f50f89)))) (q (q (q (w 0x237c41d88cd0432 0x19942ba811b017a 0x1d043e8858d0b1e 0x1b42fa81090fae) (w 0x350a05ec00b0aa6 0x189405e838b1a32 0xac30189530a92 0x3c324864b0bca)) (q (w 0x2c0838db70016 0x3340828198817b 0x4142ad80bc820b 0x254c332858f0b1a) (w 0x4162678adc817b 0x4b453e83f30ca9 0x156c2a48105095e 0x2f435d89c904aa))) (q (q (w 0x19942c6858f0c4a 0x163c2c68d6512a6 0x254c2c7858d016a 0x277c35c8634816b) (w 0x36cc08440bd981e 0x154c03680bd141e 0x232438588b4817b 0x121453087250b76)) (q (w 0x1204241865d066e 0x416005855300da 0x7b418785bb19fd 0x324c64780850f76) (w 0x41619b865d020a 0x7b4187857719fd 0x9cc0428a570f76 0x32646498c8f09fe))))))) (q (q (q (q (q (q (w 0x35d42ca8bf8825b 0x4b452f8a610df2 0x1d343a08337020a 0x1f5c3e88d8f0016) (w 0x154c0368a0f0212 0x21c2082cd3d0236 0x4b61ef83db0072 0x1b9c4eb81390941)) (q (w 0x4b468b80c30ab6 0x12bc22e85f3110e 0x2f4258810501ae 0x7b43dd40bd8aa6) (w 0xc3c47e8c93045a 0xd9c451847b0432 0x86c4668d6d1076 0x1d043a4874d0312))) (q (q (w 0xcdc2bb87d70fa2 0x249c46f891b0212 0x154c03680b5017a 0x17d408385490c4a) (w 0x254c08d86050c06 0x9a205ac00b0056 0x2d42f0878d110e 0xae2a986050056)) (q (w 0x25f446c80111165 0x26642a9806d19f2 0x221c02d88828023 0x161c2f685530f1a) (w 0x2d601582930c4a 0x39a05ec5190201 0x2d62a980b50aba 0x1942073c00b0521)))) (q (q (q (w 0x33042c6841b0872 0x154c1c38cab04aa 0x272403e802b0c4a 0x46e0058246820b) (w 0x237c4518bbf1ad9 0x2d0a096cb710016 0x2c5db812d16e2 0x36142828b6a825b)) (q (w 0x1b42a48107016a 0x237a09cc00b0aa6 0x1f5c3a08b711a4a 0x4fe005818719f6) (w 0x2c09f8b711171 0x2d409681390c6a 0x4142a98549020e 0x2dc43488926825b))) (q (q (w 0x25e4279871f0fb6 0x310c07a80a30632 0xcbc332858d0802 0x25444ec85ed0bde) (w 0x3374082812d0416 0x1b44e4807d00f2 0x41c2a486250aa6 0x1f600580b50056)) (q (w 0x1a44200844109e5 0x310c19785ef01ea 0x1b44e481e50416 0x249c5a180a38aa6) (w 0x109c2a98549020e 0x2c312802b0512 0x11ec6b7883a820b 0x1f4448d857711fa))))) (q (q (q (q (w 0x8b400588df0e52 0x4b600589271686 0xb4415b8159022d 0x20e4067879d0152) (w 0x20f42a982ef050e 0x1eec64941178ce6 0x23341b3830f03da 0x2b3c47e81170436)) (q (w 0x1dfc3a6812d11de 0x1ca419b87d70fa2 0x1894036810511be 0x2d0c489807d016a) (w 0x154c2a48107124e 0x57c4e441058016 0x31b208bc07d0c4a 0x65c10c86d902ce))) (q (q (w 0x9d443387170322 0x15dc40d88cd14c2 0x1f5c3a088b91236 0x6240058d2d0d22) (w 0x34b445c81850eb2 0x244c4938b43020a 0x41c2a4855300da 0x2c03e81d3016a)) (q (w 0x4b66b78d16820b 0x4e62dd85c70729 0x23ac09fc22d11f1 0x243c46485c71be2) (w 0x14146a341598b76 0x26642dd890f123a 0x154c03681590f86 0x2d403e81050272)))) (q (q (q (w 0x5ba0c2c549020e 0x2242d98a33007a 0x236c46488b511d6 0x19e425884b90b76) (w 0x14143a387590f86 0x35cc2a9806d0022 0x614507800b14c2 0x2d408385490272)) (q (w 0x22d2008c10500fa 0x26642dd890f13ce 0x2722044c55300da 0x12e447581350dda) (w 0x12c4015821d121e 0x1f0c53086791a7a 0x4408b8a0f0112 0x2d4312807d020a))) (q (q (w 0x16ec0058549020e 0x22c40074089820a 0x874260855b01e6 0x2cb4266416f8aba) (w 0x16ec08241858ce6 0x1e2c36f81588313 0x310c07a80a30402 0x25e4144855d001e)) (q (w 0x41c2a4855b0aa6 0x109c082807d016a 0x18940158011022e 0x624616407d8112) (w 0x44044807d02de 0x41c2a48625020a 0x612008c0b50056 0x10942b2402b80e6)))))) (q (q (q (q (q (w 0x17f4635899f0f2e 0xd2c0b38a8c80fb 0x1ff40a185968113 0x10bc2cd821e8147) (w 0x288c34686910aca 0x1f8c3f489990f36 0x23f428980891036 0x18c4d540b58016)) (q (w 0x1a4445c85f5065e 0x161c4cc8a230d1a 0x27445d5891b0f2e 0x171422840638016) (w 0x1f6c3cd856516c6 0x206c21a83490d22 0xd940a187fd0112 0x2794466828f0d66))) (q (q (w 0x2260058b830c7a 0x228c45c818f0dad 0x10c45b186350926 0x1f443ed877f0f36) (w 0x144c40d86910fae 0x11ec03e41058016 0x4141978d3700da 0x224023842303fa)) (q (w 0x170439887af0c42 0xa3c031806b0146 0x36fc466861106ca 0x1ff435786b30286) (w 0x2e0c31e80b513ca 0x144c008861f0b9a 0x244c493800b11fa 0x2dc3e240638016)))) (q (q (q (w 0xa245358c4b0222 0x54c1b2832c80d7 0x36fc359820b0222 0x1f444bf88e11896) (w 0x187c0358d2d0d22 0x249c47e85130022 0x22e2035c00b1226 0xd941478635028e)) (q (w 0xc144f286b3119a 0x1f6005891300da 0x157c1c984611269 0xa244d58aab1942) (w 0x13c445c832f01ea 0x26643b08a230d22 0x1b423d807d0fc6 0x249c289861f00d6))) (q (q (w 0x244c03180110962 0x237a031c00b11fa 0x187c28980631706 0x44489892711fa) (w 0xb8c3c240638016 0x1f6005891a80d7 0x23f2044c00b1171 0x2c47740b58016)) (q (w 0x41e0058926820b 0x233208bc00b0d99 0x2c49041478016 0x5be005881a82b3) (w 0x228a0c2c00b1225 0x2c50c41898016 0x666005887a831f 0x340a0e7c00b0605))))) (q (q (q (q (w 0x2c65f41e58016 0x8060058cb683fb 0x346a106c00b1a59 0x2c6b6420f8016) (w 0x87e0058d408433 0x360a114c00b15f1 0x2c410422b8016 0x8d600588768463)) (q (w 0x10211bc00b1459 0x2c10d40418016 0x916005883e8437 0x2982123c00b1075) (w 0x2c0c1424b8016 0x2e0058bc48307 0xb5a127c33119c1 0x35944a74255819e))) (q (q (w 0x7242c4825484b3 0xb4a12ac6650b16 0x41a132c0d705ea 0x2dba134c8bb05d2) (w 0x17ca138c9c30cca 0x98c33280bf076e 0x6f4643826504b6 0x6f606b87ad1afe)) (q (w 0xb64631811510fd 0x92c17480d3168e 0x7046ad40d39ab6 0x369a12dcb470496) (w 0x45608a8c630776 0x171c456803d1ab6 0x92c16c825b01a6 0x1d413240d3968e)))) (q (q (q (w 0xba4069407596c6 0x70401e811481a7 0x96e3d98270822b 0xf427080eb0229) (w 0x45666b863c81d7 0x562131ccb302b1 0xc3431e42659aee 0x8d600882348523)) (q (w 0x462149c58b1841 0x14d44274119852a 0xa662258b24852b 0x27fa157c67118ad) (w 0x38433e43038c5a 0xc2633787f881c3 0x31fa16dc2db1329 0x35e40ac430d8b12))) (q (q (w 0xc6602d8350862b 0x27a218dc0230e31 0x7c056431d85e2 0xb2e16582cc815b) (w 0x2d2166c47b069d 0x1b244da431f95da 0xc8e4458b9e8643 0x1bca196c47b1149)) (q (w 0x8c39143499a92 0x600081268047 0x1b2093c2fb036d 0x106403641b78826) (w 0xd3e2a8806c8697 0x1b21a8c41700d9 0x1554036435f8a82 0xe16293806c86f3)))))))) (q (q (q (q (q (q (q (w 0x1b21c3c52300d9 0x42c036410f821e 0xe2627d806c8217 0x1b21c5c52900d9) (w 0x13f403641118222 0xe4e273842080db 0x107a1cac4e70835 0x139c00a43b189ce)) (q (w 0xece2738538802b 0xfaa1dac4e70abd 0xb2416543b78b12 0xb2e33783208593) (w 0xd8a000c2790001 0x97c31a43218b1a 0x704264425f90be 0x6fe0df8cda86c7))) (q (q (w 0x174307835d00fd 0x25cc1648b150cc2 0x1fe1778c730f7a 0x71e2c581c71099) (w 0x25cc03f860b06c1 0x3c30a82b70702 0x57433085890142 0xb4c16783e10592)) (q (w 0x62203fc287038e 0x576497814705c2 0x71e23d8c131669 0xd4a170c0871169) (w 0x159a177c50b08f6 0x2514044435382ce 0x22bc5ba88ac86bb 0x22433c8b490972)))) (q (q (q (w 0xef6272843e8777 0x4ac1de80a51175 0xeec3e189990022 0x2242b080d30c56) (w 0x15f408043bd86ba 0x102437e870f0c6e 0x13bc2788abd0162 0x12d428080971952)) (q (w 0x1e6c1de88af0206 0x1f0c3e087c90ec2 0x4431588b70776 0x34c1ae87fb0256) (w 0x13d2081c65d0112 0x197432d85dd0616 0x2221ddc7a70ec2 0x12c45c043bd8b8e))) (q (q (w 0x9621efc0890cf2 0x323432081c5106a 0x1f0c3b1847b115e 0x326c1f18b6d07be) (w 0x40c04480d30256 0x40e1ae83bd115a 0x40e08185491165 0xbc40678c630095)) (q (w 0x7162c58589050e 0x1d8c5f582830dd1 0x102427742598ec2 0x29a12cc76104b2) (w 0x622053c63d0506 0x18cc4e4435d8b7e 0x1aec61c89c8877b 0x8a435f85f5077a))))) (q (q (q (q (w 0x7dc24086e8877b 0x1d841878149083a 0xdac02282770e9e 0xf861f383b487bf) (w 0xfa630f80450c79 0x5242e884e91531 0xf7c1f4874f061e 0x15e40b7808904ee)) (q (w 0x18f41b585fb0bf2 0xf5c1d743df8c3e 0x1ba436c85c10782 0x17540fa81f701fa) (w 0x111c2bc830f0622 0xc462fc85fb0092 0x1d3c5ea80fb1985 0x7d40da43af8ec2))) (q (q (w 0x3ec17243c18742 0x186c2e784f301fa 0x120401043d78c32 0xfa62ef84ef03ee) (w 0xfae32e84ed062d 0x29e27880a71531 0x3f427b865d062d 0xf5c28384470b82)) (q (w 0x186430d85d10b9e 0x21621ebc7610e9e 0x113400481050726 0xc1c2e083df0622) (w 0x111c1d380fd0616 0x141c010806f0d56 0xfa40fa81f709fe 0x19bc2bc85f50bbe)))) (q (q (q (w 0x1d843a783050452 0xf5c35a87e50f4e 0x5bc0ac85f90bf6 0xef430f836b030a) (w 0x1aac19783128043 0xfac05384ff09d6 0x1d841eb80210baa 0x15e40b785f50e9e)) (q (w 0x19bc0ac85fb0bf2 0xdac18281850452 0x187c02283bd0c3e 0x29742774021877a) (w 0x1242e086d90c7e 0x1160008817088e 0x80417382710311 0x114053c08905b2))) (q (q (w 0x2d4337816f0112 0x25540628318808b 0x1d8437280450482 0x1f943f187eb0e82) (w 0x2d433785f50d66 0x11607a81850c3e 0x2abc0b882551a19 0x5c6147816f0db2)) (q (w 0x1d043728a6500e1 0x5c4277878b0f1e 0x141c0b38345023e 0x2240538733086a) (w 0x83c4d186e10b72 0x3d4022836506ea 0x19bc2fd85f902de 0x2d4010863d030a)))))) (q (q (q (q (q (w 0x2c30c86110452 0x173c1de861f0c36 0x16b4557404582b2 0x12c40b8c93501ae) (w 0x13cc3b087970fea 0x1b8414784350a0e 0x5bc1b28375041e 0x187c30d8619030a)) (q (w 0x1d841d643078b9e 0x1704372863e8617 0x111c3f5832f014e 0x141c35986ab0482) (w 0xc1c18584f309fe 0x2c30d85cf008a 0x5bc2fa86110c32 0x19bc0ac85fb0bf2))) (q (q (w 0x18f40c283bd0c3e 0x11611480b50042 0x1ecc35a80a70ebd 0x17040a0837502ca) (w 0x1aac1208447065e 0xc1e0b784ff0a0e 0x1fd429083ef0ad1 0x59435a87e90f36)) (q (w 0x5bc22385c106ea 0xc2e2fa866f060e 0x53406483e1095d 0x11b207cc14101f2) (w 0x3e429e877907de 0x1e6c3fa85690962 0x5bc35a87e90fd6 0x3e60c281670c3e)))) (q (q (q (w 0x12c40a6c28f02e1 0x5c44de87f482e3 0xc2c07c8365041e 0x17e40b785f5060e) (w 0x187c33781590bf6 0x8431e8185077a 0xb9c0da40f98452 0xdd40b2863f0742)) (q (w 0xcbc044873b0b82 0x1aac120850f088e 0x5c60b784ff0a0e 0xb960b3816505c9) (w 0x11b43bb87710979 0x1fd41728c650b7a 0x1fac3cd86e502e2 0x3e403e8af10fd2))) (q (q (w 0x17ec2fc816f0bea 0x187c114866f02b2 0x8431e8185077a 0x15a07cc045016a) (w 0xcac332815307b6 0x7b414a8c330762 0x41427985df01ea 0x1f8c23487610f4e)) (q (w 0x101c22686af18ca 0x59c05e405782b2 0x13bc27980570906 0x101c033863d02de) (w 0x56435787e30ec2 0x5cc05982a880af 0x1cc40fc800504f2 0x143c19780890e06))))) (q (q (q (q (w 0x141c35582410a3a 0x1e9c2ef805709fe 0x1abc3f287e30e82 0x5bc2fa80f9080e) (w 0x5642fd85f90af2 0x6141de861f0cde 0x8a405a80210c7a 0xb0c38b4057808a)) (q (w 0x177c0f986d900de 0x68c38b406580ca 0x205c36c804880cf 0x2241258bbb0002) (w 0x30f205ec14702de 0xd54144808b111a 0x187c01280bd0482 0xd545724025816a))) (q (q (w 0x19c03240f9851e 0x147402487150db2 0x1d042bc8001102e 0xd641e386aa8003) (w 0x16f408284db03d2 0xb9c0c4825b00fa 0x3e4044800105b2 0x15e40b7807b004a)) (q (w 0x1d0431e80b50cde 0x1fac37287a70fca 0xdcc35a87e30ec2 0xce2012c1850c3e) (w 0x3e4044800105b2 0x5640b7828f043e 0x182000c63d016a 0xa240458955044e)))) (q (q (q (w 0x405e824106aa 0x1d0431e81590af2 0x1fac37287a70fca 0x1ad43f18761016a) (w 0x8ec007861f06e6 0x840228057004a 0x17ec2fc81850bea 0x8a405a8159077a)) (q (w 0xd3c08880e28003 0x2abc2c582550b12 0x962de807c8043 0x94022c58b199d) (w 0x127c08283cd0172 0x19bc26282950ba6 0x92c4af4049870e 0x2e202bc089028e))) (q (q (w 0x30ca032c58b0b12 0xe1c35580498092 0x2fdc35940678cde 0xe1c03dc06d01ea) (w 0x1d3c0e281fc81c7 0x1acc0a387e31002 0x3d431e836b01c6 0x4c4429838700da)) (q (w 0x129c4e6806d02b6 0x19bc1c386ab065e 0x44c03640e38c3e 0x3e44e68ba281f3) (w 0x38e337838701c6 0x127c01284db0209 0x412089c0f9139a 0x7f400483cf004a))))))) (q (q (q (q (q (q (w 0x129c4e6806d01ea 0x1d2c3f1874f0226 0x18f41b580e300fa 0xe1c355832f00ce) (w 0xef430f85f50002 0x8a405a866f02b2 0x19e2e581888003 0x2b82071c1c50ccd)) (q (w 0xc1431a811384be 0x224182821b02b7 0x20dc277417184ee 0x2a643c5837d06fe) (w 0x68e23d85010e2e 0x12cc2b586690db9 0xc3c08281f503ee 0x20bc3a7879b1ade))) (q (q (w 0x1f8c3f4847f08fa 0x2e341b5833116ae 0x68c1828adf00d2 0x5640c2861f0016) (w 0x5c40ad808902de 0x17ec1de80010bf2 0x1bba0adc1590af2 0xc3a0d1c1f70362)) (q (w 0x10d419a81670782 0x68c36b86d30e6a 0x1d3c37285bf0b3a 0xdec3f187eb1532) (w 0x2c0ad81471716 0x15e40c2816f00fa 0xef400081710c3e 0x56e0ac85f90bf6)))) (q (q (q (w 0x68e25980870209 0x1fa421a879b157a 0x5bc54c86b70da6 0xcd467241e9830a) (w 0x1b4c33484350dba 0x2d740b7847f08fa 0x7a430c861b0ba2 0x159a0f4c14706f6)) (q (w 0x1aac27f882f0346 0x1e6c1878317065e 0x210c3f187e90e9e 0xdec0c2816f08f6) (w 0x7dc5ae80050ce2 0x17e42bc85f503d2 0x1f92002c1470bf6 0x64442383311abe))) (q (q (w 0x7a60448147060a 0xdec182824f108d 0x8ee04481f9828e 0xb7407b80311b95) (w 0x1d3c19d8ba915d2 0x1c9c21a87410e92 0x1b4c3f287e30e12 0x2a6435b847f0dae)) (q (w 0x7a411d81f50ba2 0x51c1bd80050112 0x17ec2fc857902de 0x622002c5a30c3e) (w 0x172c08240319262 0x4120f4c18901ef 0x24c40c485cb1762 0x93e33186a28477))))) (q (q (q (q (w 0x3a002c23b0009 0x33a12dc379069e 0x36c3e783d9061a 0x31cc4df81c10722) (w 0x5c4002815a819f 0x56411483bd0002 0x38e14380e2800b 0x7cc0c881af02f5)) (q (w 0x68c0c2415b8af2 0x10ac31880ca82e3 0x51c0ad81b50402 0x624386873b1262) (w 0x2bc2e5851d0a1e 0x5bc5dc86eb0936 0x4143a4877f030a 0x1b4a0adc4850462))) (q (q (w 0x80438b848f001a 0x9545e3400d8e82 0x5ee12d83810c5e 0x10d4006893100cd) (w 0x21c082815b0a2a 0x187c2bc818502de 0x31442fd85f902e2 0xef430f81590112)) (q (w 0x2dc18c400d8002 0xe142c4805d0222 0xa2465186670716 0x83a0adc6710482) (w 0x96a0d1c3650042 0x83c0d7c0d719b2 0x56c00683650346 0x1431e83bd0bea)))) (q (q (q (w 0x52c35b400d8452 0x2fac2e780950202 0x1c5c3c587e509de 0x147438a810188f6) (w 0x1c5c3c58beb023e 0x17e42bc816f092a 0x140423d861f0bf6 0x61423d85790dc6)) (q (w 0x5641de800d02e2 0x2e3a006c0050002 0x2e3c03e411f88f6 0xef4006861f02b2) (w 0xf544a781048297 0xb144d985bd0192 0x1adc3f287a50e92 0x6c4334840a8347))) (q (q (w 0x1adc3f187a70346 0x15e408f85fb02de 0x319208fc47d08fe 0x5d44ae844f02ce) (w 0x19a421a872d0a2a 0x5640b781b10da6 0x11f423f800b00fa 0x30320d1c61f030a)) (q (w 0xf407882410f22 0x4140c4824b099e 0x16f42df80c905b2 0x1e9c0d182c50582) (w 0x1adc3f287e30e92 0x17e42fa82bf023e 0x18f40ac82290bf6 0x34005807d000a)))))) (q (q (q (q (q (w 0x40a583bd0c3e 0x52e6b781b8823f 0xd7400681a380fa 0x47c0a3800d00fa) (w 0xa3c5b1835c823f 0x1f408f8365041e 0x1431e83bd001a 0x47e2df807c801b)) (q (w 0x9cc5b181890476 0x1820f9c20f06ca 0x1262030c079003a 0x1f94154c77f0b36) (w 0x2ac32e861f0d66 0x7215fc273056e 0xafa00ecaff1942 0xef4000800d03e6))) (q (q (w 0x90427f83550ce2 0x1431e82290bea 0x16c1d98388857f 0x16e09984850342) (w 0x540ce838500b9 0x67c02d40158266 0xe1460889e480b7 0x187c0a3805b00ba)) (q (w 0x5409980f509fe 0x9cc030801d05e2 0x5631e808906aa 0xbc40a382a91045) (w 0x17d412084ff0cba 0xafc00a80e90156 0x18f430f80890482 0xef40008005001a)))) (q (q (q (w 0x62200ac5f50452 0x167c0118d6f05ce 0x1f2011c4990456 0x5c402dcd6f06ba) (w 0xc6c24b84b3020a 0x8e0c280230a2a 0xb9403e80531365 0x102420283ab02f6)) (q (w 0x1b8439889610bbe 0xe741cf850f086a 0xa7405780ad0c7e 0x1e9c3728023053e) (w 0x1fac3bf87410f4a 0x51c35987e50fc6 0x5413a827904f6 0x15e40c2816f03e6))) (q (q (w 0xef430f85fb0bf2 0x1431e800102b2 0x1aba000c00d0cba 0x1592002c65d051a) (w 0x5c0a3400d88da 0x1aaa00ac2750c7a 0x44405440239866 0x51c0ae874480a7)) (q (w 0x1ab40a3820f035a 0xefc6c440618312 0x2be6798a808153 0x3a627787950acd) (w 0x42fa83090451 0xc3c2e886b682f7 0x441282288343 0x1f8c3a881a0835b))))) (q (q (q (q (w 0x187c11b8b690e2e 0x86c00081590a92 0x224198814706ce 0x2d423d863d035a) (w 0x686000835f02f6 0x6d20d6c61d09dd 0x7ce425839b047e 0x896112826b13f9)) (q (w 0x6540d482a70359 0x17ec13a8b4f08f6 0x8c408084988353 0x23c0d3877b1aa2) (w 0x17ec5a784350e1e 0x1c7c0d481890bf2 0x1d1c37c873d0e3a 0x92c23d82750ec6))) (q (q (w 0x5bc0a380b50112 0x1f1c671864e8203 0x13fc29882250202 0x1b2418285f50d52) (w 0x209430f8b3d0cc6 0x5a40f941018bfe 0x1c6c39a8101065e 0x23c2158b4f088e)) (q (w 0x1be43a387590e7a 0x17e42fd82750ec6 0x187c10780890496 0x5bc2ff8825046e) (w 0x5640a380010ac2 0x41c0bd80b508f6 0x2080c1a10326 0x5e2080c10106be)))) (q (q (q (w 0x14b4114416988e2 0x3c3d98d6882f3 0x5ee29886c90a96 0xdac31e828f17f9) (w 0x3d42e78a9906ca 0x1c5c3c584f109de 0xb644fc83428343 0x1d041d382d1015a)) (q (w 0x1e2c52181570efe 0x9ec13c8beb001e 0x22407a820303fe 0xd5c3388bfd064a) (w 0x40b78b3d043e 0x5642fd85f90202 0x96454440ad84e6 0x17e4056863d06d6))) (q (q (w 0x1ecc03e857f0342 0x84c13586530c22 0x11ec30f82290a62 0xd7c2a48d7f0a96) (w 0x5640b785f5016a 0x15b42b784ff0202 0x2b600081790002 0x1f8c3b082cd04b1)) (q (w 0x55e23d836b0d6e 0x2b600085470159 0x5e6238862d0c99 0x17d400086c914d1) (w 0x3c0b08b5e8343 0x4040d081c104da 0x17d400086c902f2 0x17d400086c90cae))))))))) (q (q (q (q (q (q (q (q (w 0x168c2e581988343 0xb4c17a81e88353 0x6a623b81050352 0xbd457587cf04e1) (w 0x11dc08281a900ce 0x93c0bc81010342 0x17d405680010d92 0x66417a81e282f3)) (q (w 0x22411b8b590312 0x8cc1ad822f0c7a 0x4042d1817906ae 0x17d400086c90d52) (w 0x11ec1af40ad815a 0x2d2056c001015a 0x42fa80ad0612 0x9b449140ad8452))) (q (q (w 0x16fc2de8189020a 0xb3c06f8b788203 0x11dc364824f05ae 0x1b2423b8c7904a6) (w 0x40206fc6c91246 0x8a403e85f50d92 0x1932080c0ad0002 0x190c0dc817988ee)) (q (w 0x8a436481010a92 0x2b403e85f50002 0x17d411486c902d2 0x42c03640ad8002) (w 0x5a63378ba28203 0x1f20d0c4cb12b5 0x6dc02e41a98aee 0x44419541ad8bd6)))) (q (q (q (w 0x2a820f1c6650b1a 0x16342f541f38b16 0x286c08841ff8696 0x14ca088c10b03fe) (w 0x63c2f642038a16 0xec1ae42138aea 0x14c430686c908ee 0x87c297403b8372)) (q (w 0x18b40bd42258a8e 0x14c430686c90c9a 0x5ea114c03b00fa 0x14c4306822908e2) (w 0x28da01dc03b00fa 0x55c3f181f10f4e 0x176a0abc36b0d6e 0x2b40b785d900ee))) (q (q (w 0x4ec35540778b9a 0x19bc02e89550946 0x5ee2dd88ea8277 0x1f2c372881705bd) (w 0x5ac059422985d2 0x8be17182f882d7 0x187a119c35b10c1 0x16f40cc423f9912)) (q (w 0x94e3138bce849f 0x63408280850115 0xefc0c485a10b96 0x8dc0568c9318c2) (w 0x1f943d1895506b6 0x8fc64c814713ca 0x31433785d2847f 0x3d40e68bce84b3))))) (q (q (q (q (w 0xa24103831919c6 0x6945458c92839b 0x2adc2f58227039e 0x18f410c85870c46) (w 0x1f8c3a48761039a 0x21a44f281890fca 0xe1c4aa85370d36 0x187c062825909fe)) (q (w 0x51c3378c890c02 0x218a0d2c23f0d4e 0x9640d2895506b6 0x7362e388e8834b) (w 0x2a7a0e7c7b31069 0x25540d280c50466 0x273424f42199932 0x250a119c66f01f2))) (q (q (w 0x16c45b8423f9082 0x18a4079817d0c8a 0x3142b184db034a 0x3ce10c80850116) (w 0xf2c6b2896f16e1 0x3cc4aa819d094a 0x136c04285630116 0x8640d2866f018a)) (q (w 0x19bc11984a2810b 0x245c1b588d88117 0x2429a8c9881e7 0x31542f84085810a) (w 0x12fc165417d9516 0x6962e381ea833b 0x43e088810f0c4d 0x17aa036c1b700da)))) (q (q (q (w 0x1cf2088c58d0822 0x7ae02b814714f2 0x184a10cc9e5118d 0xf3405c8045015e) (w 0x5a4061823f1866 0x19e43e0897f098a 0x19bc042838701a6 0x8ce33783870ba6)) (q (w 0x1d0415282750f69 0x11405786130fca 0xcbc61983cd0172 0x127c06180ab047e) (w 0x21fc11984b10946 0x214069866f070e 0x18040db8022808b 0xe1c337820b04a6))) (q (q (w 0x30c024823e8047 0x1141c3866f0ba6 0x2641bc825b0046 0x24d40a68c9e8047) (w 0x1acc1b281a5155e 0x2a8a022c4c50cde 0xf9c66783b500ca 0x16ec4758b8107ca)) (q (w 0x1f9436f86790972 0x34c26281cd008a 0x8c042819d0cde 0x11ac2818436808b) (w 0x75c05e83c50806 0x1f9c3f587410dca 0x83c4f282750fca 0x126044824b028e)))))) (q (q (q (q (q (w 0xed4021821f1485 0x24d406b84610772 0x6142628049155e 0x4140568159046e) (w 0x6743378485008a 0x242021c023010a 0x15ec597821d0642 0x2f421a8575031e)) (q (w 0x1d040eb816f090a 0x1b9440b82750fca 0x2240a389e50fd6 0x3b401240498496) (w 0x1aac103817d0b32 0x1242118c330276 0x83c13a8851034e 0x1804337824b028e))) (q (q (w 0x6740c28089020a 0x8c0218045098a 0x16340574023810a 0x10c0118aaf00a2) (w 0x3e2011c0990cde 0x19bc2e981691516 0x6d2021c023070e 0xa945f18b050e0a)) (q (w 0x16a419881491a96 0x2a7c45688c103a6 0x1b9433c81150972 0x1d043a486df0e9e) (w 0x211c3f287e30fd6 0x34c0e68a5f175a 0x26044988180808b 0x22b44698c9714aa)))) (q (q (q (w 0x11406981cd0b8e 0x2140ce80230086 0x1ce406e4045890a 0xebc372809302d6) (w 0x1f8c3f58d150e92 0x211c0a381eb0fca 0x18f41b580890662 0x9649880248093)) (q (w 0x614024863d00d2 0x4142428085033a 0xb9c012818880a3 0x41404480510496) (w 0x8c0428043008a 0x30c11f40238132 0x136c40584a31866 0x10e1c380258cde))) (q (q (w 0x11619180d112dd 0x19bc01281190269 0x6740118b710982 0x96011819d008a) (w 0x51c03e8c7d155d 0x329a022c9e515e2 0x1f400581b10c3a 0x75c064848312de)) (q (w 0x9d468a808f1776 0x92c1078147102e 0x564056808902de 0x1966b7818880a3) (w 0x31f402d408f8b7e 0x1d243728051155e 0x1143f287eb0e82 0x19bc0ac82370086))))) (q (q (q (q (w 0x6740128185010a 0x4d40c440438046 0x1aac08c84c10b7e 0x10c046860100fa) (w 0x19bc01282951866 0x9601f8023033a 0x22c4238bd90171 0xf2c260866f0946)) (q (w 0x22d2021c387131e 0x236a022c5bb011a 0x16ec05c88950526 0x22c0228a9b0b92) (w 0x263c1e580250982 0x34c0558023070e 0x10c3f28741010a 0x19bc1c384a3004a))) (q (q (w 0xb82021c0230982 0x31f42d740518b76 0x29543088d8f07c6 0x8c01286af108e) (w 0x16ec04388da8123 0x18dc2c18be88133 0x8f45f186fd0e56 0xa94187817301fe)) (q (w 0xcc451781491a96 0x25dc04c827706d6 0x1fac3a0874f0dca 0x121404887e50fc6) (w 0x94021805101a6 0x1d2021c0850046 0x1f5402b81890316 0xd4435987e50e82)))) (q (q (q (w 0x22c25180ab01f2 0xcc41b5866f070e 0x10c04480250c7a 0x14601184c1010a) (w 0x6246b7824b0091 0x1acc3f287410faa 0x18f40c2836b00a2 0x21424280430112)) (q (w 0xfc0128023033a 0x31e2012c2ff0047 0xf4423c89891112 0x2b8c439836f061a) (w 0x156c5f6838f065e 0x1afc4ce862b1292 0x67406981030cde 0x21401182f314be))) (q (q (w 0x24c1bb4043804a 0x1e6c23382a50856 0x1d3c2c28583128e 0x1f240a282290e7e) (w 0xcc433c87c30f82 0x1460b38d568093 0x18cc13688410c9d 0x1afc4a489c91422)) (q (w 0x19bc33c8b710962 0x1f2c372807080af 0x14402b87370662 0x64436c80070e06) (w 0x28bc15284830902 0x121439f87630b52 0xcc42e482770256 0x1cfc4bb8d8f0206))))))) (q (q (q (q (q (q (w 0x2afc6b980570f86 0x9401180110206 0x10c042819d01a6 0x10e1368adc804b) (w 0x18ac2ad89c90f0e 0x2ae42e940578d7e 0x1afc4a4818314a2 0x8c012819d0cde)) (q (w 0x9607e83688047 0xdda042cddd123d 0x1d3c3cd84671b46 0x51411484830902) (w 0x19e402487c30f92 0x1882024c3670662 0x181c0d6408b82fe 0x11ec1e482ea8123))) (q (q (w 0x2be33889f28127 0x331a05ec2e315b1 0x30e61e8c7307f2 0x1561f180551afd) (w 0x13e1d1804f073d 0xb9c068c1bd0311 0x2d8c1c08d7e81bb 0x16ec68440ed851e)) (q (w 0x1aa423a8c3281f3 0x18043648b2f0a62 0x35fa07ec5870c46 0x12c41568a9f1266) (w 0xbe208ac6610cf2 0xdc440641198532 0x92c08a8119026b 0x251208ac825167a)))) (q (q (q (w 0x2afc18f847b1776 0x4541af87b50233 0x23ca08ac8250046 0x45459e85c70b6a) (w 0x15208ac1151b5a 0x226447280838106 0x237209dc5c90b8e 0x1d8c2bc8595062a)) (q (w 0xeb439f813b08f6 0xd7c011882514be 0xf8c2a58cda828b 0x1f0c0d38c4d11e6) (w 0xb8c2bc87631566 0x2494471847b04fa 0xd7c0a2890111a2 0x45608a8bad0046))) (q (q (w 0x46204cc09911a5 0x4541af8023104a 0x4546d681150f6a 0x2dec0948034822b) (w 0x3f42f687810d92 0x180436486230b0e 0x35fa07ec115006b 0x46659e86010dda)) (q (w 0x352c133892302f5 0xc7c62689450132 0x269412587570f82 0x1b240118119175a) (w 0x3f408a88250c02 0x48204cc0fd1b5a 0x1ecc2ec85db0282 0x69c0cb85b10c22))))) (q (q (q (q (w 0x8ac6128b4f0b42 0x1d1c3cf873d0f52 0x1d8c37c87170b6a 0x92c13a835f08f6) (w 0x2cf441286610112 0x51c01180b502de 0x8dc30f8159015a 0x186436740fd8132)) (q (w 0x524012804d01fe 0x2094044824b1752 0x1d1c39e87210f52 0x1d8c37c865f0e2e) (w 0x18f410d835f08f6 0x8c05a816f01fa 0x5640568147041e 0x9604c82370c3e))) (q (q (w 0x9d41af847b1531 0x8c05a88250112 0x26430f8147041e 0x187c11b80250016) (w 0x1cbc38640258132 0x2ad407f80cb17d2 0x1d0c0d981fd061e 0x300401486590ea2)) (q (w 0xd7c23d87170cbe 0x15dc08c863d0662 0x8c05a803500fa 0x22413a824b0b9a) (w 0x83c0128147104a 0x4bc61940258132 0x7045b0404d8d52 0x26659e86611386)))) (q (q (q (w 0x270c04c83830f65 0x47204ccb3d0cc2 0x24c454f40fd8486 0x353a07fc0250896) (w 0x2bba08ac5310d3e 0x15cc06f88410d3a 0x151c0078381022a 0x152c14786c908ee)) (q (w 0x35fa06fc4c7167a 0x2dc462781159a66 0x1d8a07fc0ff004a 0x2dca08cc73f1bb2) (w 0x824359411d8f7a 0x377c555800e8243 0x172c08284770606 0xa3c36480990312))) (q (q (w 0x4a659e869d0cc2 0x132097c28f0449 0x9436480990252 0x6e201dc0ff0076) (w 0x9401d807d01be 0x15e45ac403b81fe 0x3fc4128088809b 0x26402680308133)) (q (w 0x2d4012835f08f6 0xec31e81590046 0x1e9c03b403181fe 0x143414182850fc6) (w 0x5bc0ab8a990d6e 0x5642bf836b015a 0x1f4005835f08f6 0x2d401d863d0062)))))) (q (q (q (q (q (w 0xc607f861f0046 0xd7c23d83d301a1 0xd403e803b0c7a 0x2d401888250112) (w 0x96011802501fe 0x345a018c3551621 0x83c3584035810e 0x1366b18cc48077)) (q (w 0xd54420810b17f5 0x1de3388ca302b6 0x26601280870399 0x1fa068c0251ae6) (w 0x21c472407f8382 0x21c11740df8b8e 0x37a094cb4901ff 0x21c17c41418046))) (q (q (w 0x52609c8b70828b 0x5362dd8df11191 0x73444e81c11921 0xd5406141578b92) (w 0x82061c28f0ce2 0x27940a24021835e 0x4a609487c112fe 0x21c2071c67101c5)) (q (w 0x72412a830d095a 0x1abc1b2861104b6 0x4a43e0897f0d66 0x34a0a2c0990282) (w 0x4a40a28b4901c6 0x1a204cc1410132 0x33f43e041299262 0x5040a68d728283)))) (q (q (q (w 0x946b7414195da 0x8c0a08b71189e 0x2a7a04cc099004a 0x23e446189311762) (w 0x25fc57889e50046 0x55c46341418f82 0x25fc35789e50c22 0x320a2c0250f82)) (q (w 0x261428084b51812 0x363e4879b0f86 0xb340068145121d 0x1d7430c87730282) (w 0x1abc3e1876115e2 0x50601287c112fe 0x11ec28085bb0db5 0x8c0a088fb1222))) (q (q (w 0x25fc04c80250ffa 0x37c57641418f82 0x12540ea8bea81bf 0x1e5c3bf81458ec2) (w 0x4dc2b387110f32 0x1ff452a8619072e 0x140423d86af0d66 0x2c43838778826f)) (q (w 0x159404b840708da 0x1e6c24a809309de 0xcb43bf87170ec2 0x4dc3f287e30fd2) (w 0x12d45a485c705d2 0x11ec2bc80d10a02 0x504011809901be 0x99403f88ec812f))))) (q (q (q (q (w 0x171c48c82d901a6 0x24440f285bb1692 0x9401180df012e 0x25e0a7807f8282) (w 0xad406083851ab9 0x19c417d8cb918ce 0x36b204cc28906aa 0x96a03fc07f012e)) (q (w 0xd94061409784be 0x51c52a86b30c7a 0x24c40f440c193ca 0x51c13a8d928187) (w 0x37e044861f041e 0x1f9438b80e30435 0x8dc30f80c100ee 0x8ec06f407780fe))) (q (q (w 0x1de03f823700ee 0x37e14580b70571 0x37c2c4893304b5 0x16840c4818d05f6) (w 0x21c082822b0b96 0x328c06087e50f46 0x94000861f0ce2 0x1fc01180b5046e)) (q (w 0x10d40c886d28183 0x41411589630b42 0x1b9402681d7010e 0x1e8c3bf87410f36) (w 0x1acc3f287e90fd6 0x6140b7820f0496 0x22405a865d0c3e 0xd3c10f802081bf)))) (q (q (q (w 0x30406f81290c7a 0x94011800100ee 0x940b8807f046e 0x86011807f016a) (w 0x62438b80990435 0x187c01d85bf0fca 0x1f4005809700ef 0x1fc30f82370042)) (q (w 0x51c4ea803a8183 0x1d41ae40e38c3e 0x38c1a78b8f04e6 0x8dc0ac80c10112) (w 0x187c010800b00fa 0xd4c18d40c180fe 0x7dc37885a1091a 0xa6c04c863d03e2))) (q (q (w 0x594027409988fe 0x1b5c38487350196 0x10ac564836d0362 0x28dc04c80890496) (w 0x1d243d3879b0dca 0x1f8c3f487eb0f46 0xec03085bf0fca 0x6140b7820f028e)) (q (w 0x11fc32e861f004a 0x622030c023016a 0x30403085bf0296 0x8dc0ac80250002) (w 0x187c010800b00fa 0x38c044406180fe 0x23c082407780ee 0x23e0c280b50966)))))))) (q (q (q (q (q (w 0x2b24065873902e9 0x1c2439682010856 0x85c36b86690de2 0x1b942d08a3702e6) (w 0x12243d187490f4e 0x1f8c3f5847d08fe 0xec03b85bf0fca 0x184047820f028e)) (q (w 0x5bc010807d0016 0x8c00080b5030a 0x187c0ac8237004a 0x32a40ea402180fe) (w 0x1e6c24a871317d6 0x1fa43bf86f70ec2 0x1acc5ae87e50fc6 0x187c0b7820f028e))) (q (q (w 0x2d411d850108f6 0x1860118025030a 0x15c40bb81ef0081 0x28dc65485650786) (w 0x1e6c5aa849304ae 0xcb404e877f0f4e 0x143f287e30fd2 0x2c5788b8f0b7a)) (q (w 0x11ec0ac816f00fa 0x8dc00080610a02 0x8c05a80210c3e 0x16012807f030a) (w 0x7b4290861b0bb5 0x10242038aff0d7a 0xb345f584ef01ea 0x9c2c2879b06aa)))) (q (q (q (w 0x18f404487610f4e 0x2d745dd87e30fd2 0x5bc10781470d66 0x2d4280847b0c3e) (w 0x10601281850046 0x35bc0c48bb1023d 0x12cc08280250082 0x56411b8021000a)) (q (w 0x1fc0c280b50002 0x230a000c0250046 0x1ac46a400593ca 0x140453840219186) (w 0x512020c47b0d66 0x19e2030c47b130a 0x1e5c3e18567072e 0x175c3fe871100c2))) (q (q (w 0x4a03bc5010d66 0x1e6c65440138a22 0x89c05b82ba80ff 0x34e41c58091040a) (w 0x17b40db828b0012 0x188c2c38c1d03fe 0x23e33880010c02 0x2bfc1c5838507ed)) (q (w 0x180408783550482 0x232403588da8123 0x23c00080910b76 0x30cc4d6832680d7) (w 0x7fc08787f302a6 0x188c2c385eb036e 0x1aca04cc0010c02 0x1f044bf8099175a))))) (q (q (q (w 0x26603580d30cf2 0x1f044bf80f90d65 0x26403580d30cf2 0xc7a035c001005a) (w 0x8c0358d17011a 0x23419980250002 0x94011806b1a2e 0x12d4463406b8002)) (q (w 0xe2c02e40999186 0xd441c58100813b 0xe0c103800f00ba 0xa3c61983270656) (w 0xe1403640c18ed6 0x180408780c10197 0x38e33884e28183 0x2bb407cc7bd00d2))) (q (w 0x304012802311aa 0x227a080c00100d6 0x236c40c82ed0272 0x1ac060802501c6) (w 0x40406884b50002 0x1c7 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,17047724266),(1,229256563482677),(2,1720491618102927444),(3,1805979736741134340),(4,139101912670389),(5,1053968765165699183),(6,933508343854573321159665369164),(7,13825851550),(8,2089195),(9,106398016348955037940727885),(10,77078319213354046896644147),(11,1148556459149582519),(12,7822324820191506407575),(13,1022595298863129988764095176786),(14,70729097265500169579045018),(16,64079931448095725503316052),(17,2072789),(18,17047724257),(19,1878054926387961875),(20,3615931166055868063766),(21,7969952816527339593890),(22,17047576702),(23,15385147557460872699908),(24,1153060608666984629),(25,1468216364308684866),(26,1040454673452965977),(27,15503777943),(28,140201558532279),(29,14094456486683531477102),(31,2080894),(32,38386973850990726257082430),(33,77380034114434932579623081),(34,1058456425431244852),(36,1349340741482880227794147074201314585573998596),(37,1040456320841851048),(38,841892317581233627177721176093),(39,96725281468821115693760544),(40,10183039624036586102805),(41,58639802135322886526894170),(42,1071983720008327337),(43,1148557008704372905),(44,138552223965364),(45,1035951073087905912),(46,13691617436),(47,117110136520873),(48,1032527225428900766135550951454),(49,1135036313747751032),(50,1008916829731487784),(51,11275272265),(52,1144037462735388731),(53,1144053405787824218),(54,8707921669663378333786),(55,856683826994249516966782124036),(56,96725281459813916304801824),(57,959373385405841557),(58,113261980041385),(59,7748194941938723098058588611584058),(61,544754672725336212506514251831),(62,15436021862),(63,15827743314440335564831),(64,1153061707843240111),(65,127008694149289),(66,1720514711068786790),(67,1892553),(68,12080578612),(69,4095654622004349616158),(70,15772475593),(71,1144053409076650074),(72,1139539910891839578),(73,1531273906991308877),(75,12282404954),(76,8265096208206560698422),(77,1270064574820999191),(78,1139532215451222106),(79,17047027838),(80,127008827957397),(81,213880648228942),(82,14020579461489446854747),(83,1071983716987764793),(84,59543212592238483861028914),(86,15704457325),(87,1139539913844678837),(88,1243022086335799314),(89,1243039678521843730),(90,14228062292),(91,106664775925909),(92,117111008805013),(93,873797844385112213),(94,1396182408898207782),(95,13020618931),(96,1139539910891855962),(97,127007016280184),(99,69827377455157),(101,9335115480015467667546),(102,106663500832919),(103,9371986423225238593705),(104,139654956261472),(105,12080586809),(108,1531274456545771525),(110,8670983125173015093301),(111,345765270793836461132016035603781991989331),(112,123707340529833),(113,76776124413251609290391642),(114,140754603122919),(115,8486340043503918055506),(116,29319845736440270149992480),(117,8523409182483239329961),(118,123707608981673),(121,1144037463137452095),(123,13422755881),(124,76776124656503170685919291),(126,4095609572811990114331),(127,127005807812665),(128,1144053401693929556),(129,17114234932),(130,13422755912),(131,16912449656),(132,14020534404598761095259),(133,102814874558554),(134,1040455772226904222),(135,1062978717226328154),(136,1071986469458518211),(137,1144019321196306613),(138,123708548505769),(139,141304291885280),(140,1032471614730490991758383947826),(141,69521056885098027919802459),(142,8671010162717926301780),(144,1720501513976012902),(145,777511577262194832877031866391),(147,68009899678143082583629913),(149,2089050),(150,8265096208759537999961),(151,1040455221531566200),(154,25301082167),(157,1040455223208779860),(158,9335047897981899915421),(159,69521499674509241670746196),(161,25636626479),(163,12214796342),(164,126458871079033),(165,1008906933187313767),(167,139653479907449),(168,8265114223706931101832),(172,15704457322),(174,12215189561),(175,8781708627814798188713),(182,1013420429225042077),(183,983045),(188,1153052362330087625),(194,15033368672),(195,16912810108),(196,11275272232),(199,16040001635),(201,15704498285),(204,824250549083619368),(208,15503990979),(209,1035951071879831672),(212,15436021859),(213,1103511114074251439),(219,129206375243866),(220,13422755943),(221,127008828022935),(223,1040440377319170206),(225,1638503),(226,127008828219573),(227,4612127421224354021426),(229,6247190151800804315119281420517380),(230,123158725075040),(231,127006882160798),(232,17780412347572880980241453911611162628),(234,1270046982769172501),(235,96725429042773705840017453),(236,8670987645270283952290),(237,1013427026294882473),(240,4612172457768370216980),(241,71032767570948473843105882),(242,15704850538),(244,13423149176),(249,130857387237539),(252,55010810805924744109899818),(255,1071986469458436186),(257,4612172461069321281586),(262,98964436090941),(263,139650191523903),(264,53170965736186749693061723313544626180),(265,1062978716085190755),(266,792376528107145132633334587418),(268,1720498215172694112),(269,102266796179507),(271,927846539149631608),(272,9408979011457126981813),(273,17114259637),(278,1008923428009713833),(279,109963377582137),(280,116561655300165),(282,15772475518),(283,15704457315),(284,8707709974640019710116),(285,15503646840),(288,1139540462862295221),(290,140200014848120),(291,15237848374478392541266),(293,12215287865),(295,824250549083381800),(296,1157554312018534575),(298,1040456321244520623),(299,13355929156956256428111),(301,1425498),(302,572025879535517756),(304,69822679785510),(305,1053958874459881561),(308,138550545711161),(325,13020602547),(328,1008922877246513210),(329,127007083274403),(331,11363685274753574543410),(336,127243427452557489923858453),(342,134705678319817),(343,140754468700341),(345,846777897163456660),(350,8781708652003919814830),(355,208922913775675),(356,1040455771555815575),(358,1558304301049880653),(365,1387177408398270484),(375,126039298403474342845046869),(379,14020534401300226211931),(382,138551887888505),(384,76773837048544656140681370),(385,127008761307337),(398,1013420429359358121),(399,15436775508),(406,1724928690968240157),(409,1035951067718426709),(412,104465954169010),(414,13909417042062166655007),(415,208915598368813),(416,1711436584387567645),(420,940872817863784683876055998468),(422,208915598319661),(430,11275272295),(431,1843290),(432,138552223965370),(433,1040445325658366110),(438,11437445227251558137903),(439,140203236335782),(444,1302618),(450,139103053652058),(453,139103053258842),(458,927853687049044059),(466,64474048793096376893268679392244367364),(473,8265136757101452034139),(474,1144037464480137307),(475,1040456322989596868),(477,1032474637709154357225894404147),(494,7158138430404091420820),(509,4686017983609693503543),(519,140204712976574),(538,1747438439814627332),(545,140753461944496),(547,1769956437951479812),(552,115457101611025164501631006),(554,123159329726664),(555,71335294362929936121258146),(561,38388006738036870464552996),(562,954863731954147380),(566,1513254010252525640),(567,972890232944361608),(572,1008921229322191048),(623,8523323608043005337778),(626,17114833079),(653,17114833083),(654,1805985234970443780),(655,37782326334113491792052260),(656,970651379850946947239712981038),(661,123709890928812),(673,140203236073635),(678,17114603694),(679,9002857885317668946068),(704,4612172439626495467540),(706,1878059873988960291),(712,1711436584387780661),(724,1387175209240772653),(736,215509513912350),(745,134155184283796),(767,17114603707),(782,264946674236677399775751061508),(783,17046683768),(787,16040943774),(788,1022438076189417620),(795,1751936541212688388),(796,129208119845033),(798,12483231802),(820,1787965338231652356),(829,16443195450),(833,225330175238654026754770034692),(862,1769950939722170372),(872,208915598770235),(873,1751946989861617668),(875,1769961388371099652),(876,1787979085415464964),(877,1022576859755666032915032719390),(879,3449209),(882,3547457),(887,130869835760325128897200163),(890,140203236540617),(892,227055728476210),(899,3350805),(907,231453774987314),(927,3416373),(928,3449141),(932,3449143),(933,1720444883825385534),(934,3383611),(935,3416379),(937,3383643),(938,113945944462624711372398674),(942,213880648228971),(944,3416411),(945,229254751731762),(947,2761035),(949,1058448729051619482),(950,10441334571815429300290),(958,36573400640615597048528916),(959,3449173),(963,1148548762366976169),(964,129208120066204),(966,15772475558),(968,8154433759266351587464),(973,3514721),(978,3449191),(981,3481963),(985,16040911006),(986,126456051998774),(990,129208119910569),(991,139651399532665),(1001,4612231013361833705528),(1007,4612231013362437890104),(1022,25636626463),(1030,25301082174),(1032,130305551278274),(1041,28186763319),(1042,16980385973),(1043,130857387466947),(1045,1274554980711415812),(1052,134156190769330),(1054,134156190654627),(1056,16980484252),(1058,208922913775708),(1059,210019204644991),(1066,32039412254177979615526942),(1067,572025879400996917),(1072,846776247359185044),(1075,1387141674270367780),(1077,1387177408398270500),(1078,117111948648643),(1079,15772475431),(1081,113262516822174),(1084,127008761356489),(1087,109963243364404),(1095,1062978718233223331),(1101,69520023849412203342274724),(1109,121509458256066),(1174,73751411792017094171631673),(1175,100066833408057),(1176,15503646889),(1177,127008761045161),(1183,208915598770229),(1186,126455917781044),(1187,3383607),(1193,15906726044),(1195,134156191064242),(1197,127008694272195),(1203,1153060609203863713),(1204,29231214808625535312688619515614779011505802403858),(1207,127007888842902),(1215,3383679),(1216,210564597612600),(1218,3416405),(1219,8523368656685273522371),(1228,3416445),(1229,3121529),(1231,4612172460519565443146),(1232,1058449279075770522),(1233,1139515171880214682),(1234,27717001278),(1235,12544200351321898524740),(1237,855787295844245658),(1238,139650796011694),(1244,1720444883825188926),(1247,1040432131384615062),(1249,1071983720075288745),(1250,3121493),(1252,2089134),(1256,210015244574799),(1259,1035941177416278213),(1266,25636626487),(1269,4686036005156035461182),(1274,15503999183),(1275,11438125272444625674278),(1287,138553901154425),(1291,4685909894469522161723),(1294,14228742341),(1297,208915598639157),(1300,69520245219352135603650710),(1304,572025879401300023),(1306,12544276913065319637074),(1311,208915598762044),(1313,8633950029289935356063),(1316,842274297670394025),(1322,25636626491),(1323,4612172461069388365874),(1327,102266796671027),(1331,10183039606441044516882),(1339,990910679573102771),(1341,25569517623),(1343,1711436585126027349),(1344,14295810231),(1345,97318457401512),(1346,572025879535648827),(1351,25569517678),(1352,4686036005156035502171),(1358,1720506461778788479),(1359,13423149177),(1364,4612127421773908451378),(1366,210564866211893),(1374,1585320401054638109),(1375,15705358435),(1386,1153061706299465897),(1389,1396172513293557801),(1390,9445804945609732980912),(1396,11585127268431583174682),(1398,126458065264724),(1400,210015244607591),(1403,1711436585126076507),(1414,1711436584387518493),(1420,905324691983769766),(1421,116561655308372),(1422,8781690634856362746021),(1425,209465085984824),(1427,123708548628649),(1428,112162871140533),(1429,8486511180289757937703),(1432,8523251548799699968169),(1436,239481111411989760565210092658486418263222117002870802),(1444,1693419986855043128),(1447,11363577186163293044765),(1450,12544222867670566584397),(1453,1071985917487825052),(1454,572011034249224247),(1455,855784545857093791),(1459,8265114223707065335944),(1464,15436415097),(1466,130857387598025),(1472,15503917254),(1473,69827377725499),(1480,11437553315291949621270),(1493,115465402853035462873514063),(1494,139650460467263),(1496,15503794359),(1497,134154714382484),(1500,12544200349672429494291),(1501,572011034249191477),(1502,1071986469458690123),(1513,15973802179),(1519,1098997070629601373),(1522,563009331009085466),(1525,1558296054712672282),(1526,140754603065503),(1528,124809402450117),(1530,229253677752355),(1536,3615931166055868063782),(1540,1531277205727518793),(1546,229256563884124),(1553,210015244214303),(1561,139101912670395),(1565,37782916629923850497703956),(1575,15436677241),(1580,1693479915943305304),(1588,1099002018432123028),(1591,855784546662473897),(1592,1040440927007817886),(1593,1040435979809628329),(1598,1040456322788171959),(1607,124259109609650),(1614,140754468380845),(1616,846779546229661850),(1617,134155922219171),(1620,12986944727089064615967),(1621,1062978719843868847),(1624,4612231013361833672757),(1628,9002857884217955917972),(1636,9003006503005659103389),(1640,8264898016285704233000),(1653,9298194964216057405525),(1656,1071983718196240553),(1658,123709823819957),(1660,102266662002749),(1675,1008922878186299481),(1683,1058467421688979645),(1685,139650191056955),(1687,8265096218102433816648),(1689,110513200947369),(1692,1139540462862434485),(1694,1035951073825595481),(1700,208915598680141),(1709,126455917781049),(1714,13020446871),(1719,123158792691881),(1720,109963646017594),(1721,126458870571104),(1727,1843374),(1735,126456320434234),(1750,139653412798585),(1753,1715997914080157784),(1767,37782326334113491792052244),(1774,1720501513707577446),(1784,1693419986855043127)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457498 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (w 0x7fc33d80bf12ad 0x304300862301f2 0x19e43e0897f0242 0x30401280e301a6) (w 0x34425a800100d6 0x401685bb0202 0x26c10a81fa80d7 0x19a4389872d0246)) (q (w 0x2e441b68abd0362 0x1d3c3cd86e513ee 0x1fac23e847f0e92 0x2d743f287e30fd2) (w 0x6140b785cd0d66 0x83c01180b5004a 0x1f42bb821b028e 0x4048863d011e))) (q (q (w 0x13a04dc06b0c3e 0xf439a80f102c6 0x3240c486d705f6 0x2e4456d836d0362) (w 0x1fac3a486e513ee 0x4143598b5d0fca 0x5bc04d84b10966 0x8c05a8025030a)) (q (w 0x15dc10d8147041e 0x24431e808f00fa 0x13e035861f0002 0x9bc0cf889b0471) (w 0x2469c838b00ba 0xcbc03d40098c02 0x241c281b70d56 0x18f402782d902ba)))) (q (q (q (w 0x1804338808f0122 0x51c107861f0002 0x274355400980d6 0xc9c1948663040e) (w 0x78c655404f9866 0x268402789ad0416 0x4300810f1866 0x13e00086010196)) (q (w 0x75c574802712d1 0x1b941098867169e 0x1fac0f687410e9e 0x1acc0fc87e50fc6) (w 0x9d4027863d0662 0x51c00480890496 0x430085cd041e 0x1ac01180b50c3e))) (q (q (w 0x18f2027c0970013 0x2ce203dc0c101f2 0x1340eb82a308fe 0x1d0438b874f0dca) (w 0x1f8c3f581190efe 0x1f435985770fca 0xdac0c285cd00f6 0x18f419882770c3e)) (q (w 0x1ef40d1404d8182 0x22402682e70312 0x1ac05a8009009e 0x2600080250046) (w 0x35ca026c5bb0109 0x34f44c0404f9be2 0x9401180af009a 0x2c64627404d8002))))) (q (q (q (q (w 0x4443c484570c8e 0xecc05b843d0b1a 0x24b415b813d0336 0x8c02682d902ba) (w 0xd543388009004a 0x430080310482 0xb8c4c0404d8512 0x238c45f82910d66)) (q (w 0x94011804d175a 0x3d418089a2809b 0xa243f1876109e2 0x140423d89e506aa) (w 0x187c05a81470c7a 0x94011804d030a 0xcf436d404d8012 0x86423d85bb0a02))) (q (q (w 0x19e43e0897f000a 0x1ae027831e800b 0x2344f287e50dbe 0x17340028d170132) (w 0x13ba03dc02d0496 0x15d40c78085977a 0x1f8c5dd808f8ec2 0x2244f2850108f6)) (q (w 0x61430f80b5028e 0x2034027407b80f6 0x345c04c808d063e 0x212048c5cd000a) (w 0x1f8c31185870ec2 0x16ec2808a551192 0x8423d82e3118e 0x262010c091060a)))) (q (q (q (w 0x244010808585c6 0x1f8a010cd2b005a 0x295423d8b5d011e 0x187c05a81470a02) (w 0x1ec0268021030a 0x430080250046 0x1dc36d40218012 0x1b6c52a8076809b)) (q (w 0x1194359407b8a02 0x23e3e0897f0536 0x1df4048c0ab0a9d 0x18041aa824109fe) (w 0x8414386710002 0x1aca04bc00908f6 0x1f044bf809701e6 0x9433c8021011e))) (q (q (w 0x23c23d807b0046 0x19e43e0897f0ffa 0x2400085cd0046 0x2ec45b8407b8042) (w 0x8c03d8d17025a 0x2bb203dc021004a 0x35ca047c8990f7a 0x1ec176889d0f7a)) (q (w 0x25e01280010042 0x1f0419e897f0099 0x3a2026c50108f6 0x1dc1cb808b08a6) (w 0x1ff435981430d5e 0x75203bc50108f6 0x32a42b283a90eda 0x125424984ef17d6)))))) (q (q (q (q (q (w 0x1dfc3b0879b0026 0x1dc3f287e30fd2 0x11b203bc50108f6 0xea4227840d0ece) (w 0x10b41f6876109de 0x295450b80410fc6 0x11ec280807706d6 0x1734011808f012e)) (q (w 0xbb401080090002 0x334444c404180f6 0x1ec1768041025a 0x10601080250046) (w 0x50c4e883a910a9 0x1e6c009849309de 0x26143b0897f0db6 0x1f0c3e087c9067a))) (q (q (w 0xb4000401388f6 0x24424a40418082 0x19c41aa801b0ef6 0x140430f8021050e) (w 0x2d423d8025030a 0x1de00480230082 0x103405887070edd 0x13bc1e18095089e)) (q (w 0x12542498b5517d6 0x1f8c196877f0ec2 0x18f452a8a170fca 0xa6c00085cd00ee) (w 0x187c01281850a02 0x8c02080b508f6 0x23402d40778012 0x1dc02dc4b3020a)))) (q (q (q (w 0x8c0208185016a 0x1060108001004a 0x35cc2e3808d11d1 0x13408e8aec80ef) (w 0x1f044bf8a550b9a 0x406980770cf2 0x10401280210012 0x20ac030404d8046)) (q (w 0x11ec24983c317ea 0x1340164061930a 0x4b45b8402d8002 0x8c0168d17011a) (w 0xb60108001004a 0x25fc3fe85bd0db5 0x140423d8c090ef6 0x26145dc8060809b))) (q (q (w 0x6c1cb83a480c3 0x114402380930ef6 0x159c2b280a30732 0x1843ac87971756) (w 0x11ec3fe81430d66 0x18200dc3050a02 0x6c3f187e900fe 0x6e2808305051e)) (q (w 0x1ef43f181a90ec5 0x18f40348a5504ee 0x5bc2e6804d0036 0x11ec30f8089030a) (w 0x61405a805b016a 0x240108041005a 0x601180250002 0x1c2b3870314cd))))) (q (q (q (q (w 0x9c3cd84930786 0x2003c9850b0a 0x23e2004c0230442 0x171c2dd88e506de) (w 0x2446a80bd034e 0xb8c33c87c1128e 0x6e00080231186 0x210466481330039)) (q (w 0x19c41aa82890062 0x1c3be401d855e 0x37c417187c30f92 0x15e440188d9117e) (w 0x24c006400788f6 0xeec203827d118e 0xf0c14186690eee 0x15e43b182850926))) (q (q (w 0x4ac23d898501b2 0xb8c02b88c8801b 0x433c85bb02ba 0x261451a800c8043) (w 0x11ec00380210f86 0xa6c00d80010256 0x435f82af09fe 0x1bd455f4007904a)) (q (w 0x1f0c47687630aea 0x8423d85c704fa 0x1c47d88cb11ba 0x74412812b0046) (w 0x2003c0010d7e 0x2003c00709ca 0xd4003c0070022 0x2094004400d8046)))) (q (q (q (w 0x6e222846e8013 0xbec01e879100ba 0x1afc44c82af193a 0x12c400088f90b86) (w 0x7600380231a2e 0x3bc07882b112cd 0xbec01e86bf03ce 0x300406481a71656)) (q (w 0x7423d84b50052 0x3455f80090522 0x209468b809905c6 0x19c4000812b0046) (w 0x400880070962 0x362a48000800f 0x1e0008223000d 0x21cc0c4836f01ed))) (q (q (w 0x156c207816100ae 0x7600388250002 0x542010c51b0001 0x133c01e82fb0f22) (w 0x125405586bf055e 0x8407382470ef6 0x140423d85bd020a 0x8c05a8825030a)) (q (w 0x1f42bb80010256 0x42728007003a 0x1e4400d83b28043 0xf417d86bf055e) (w 0x46c2de8105104a 0x8c00e807d0012 0x8425880010256 0x1e0008223000e))))))) (q (q (q (q (q (q (w 0x9d4024851b11a9 0x202447d88f71186 0x4081812b0046 0x26003800d01a6) (w 0x2fb4439836f153d 0x103c31580570ab6 0x6e000800d0d7e 0x2afc3b1851b14bd)) (q (w 0x11ec06986790f86 0x4ac003801b0012 0x1f0c03540098002 0x9d400d8abf0ec6) (w 0x8c00680090132 0x2600080070206 0x6c004847b063d 0x44000812b0046))) (q (q (w 0x2600084e50002 0x297c1b3833103a1 0x56411b81470c7a 0x140400884e50a36) (w 0x5bc05a818508f6 0x4ac011800d0012 0x600080070206 0x120c341861d00dd)) (q (w 0x1f443c8104800f 0xbf2004c5bf0b96 0x29fc1af400d8002 0x6e00088bb0326) (w 0x224445680eb0495 0x19e42e485c705b2 0x1f0c4cc801a803b 0x21c456401b803a)))) (q (q (q (w 0x6e00d84b7003b 0x32c2010c001030d 0x21c17e40238326 0xba401180258002) (w 0x80c1af40238036 0x24c44608275004f 0x64c2bc85c9112e 0x12dc04388f104c6)) (q (w 0x6e000801b0046 0x2a7c011c6391afd 0x6e09d80870036 0x1b0c23b80810a99) (w 0xb604381e88053 0x8c0568237004d 0x30c0a38275005a 0x2d40448107010e))) (q (q (w 0x251400dc0010036 0xc60008a0e804f 0x106000801b141d 0x227c08a88231191) (w 0x165424582a0808f 0x19e443582db0b3a 0x23243a086df077e 0x45448f804707fe)) (q (w 0x2dc42dd85c9007a 0x11dc27082e90062 0x6c62780270036 0x42c4a9810e804f) (w 0x9d408a88c8808f 0x64c5b885bb14ae 0x11ec08180410a16 0x9c0088abf0256))))) (q (q (q (q (w 0x2bb400d8c4f0036 0x142c1af40278036 0x12608a81888083 0x6c03e804d8b7e) (w 0x9c0448275028e 0x83414b868e80af 0x41c37c87d10e7a 0x269202dc0010112)) (q (w 0x288c08a87d1041e 0x430f8107091e 0x1740208dce80bb 0x224083805b041a) (w 0x16fc0c48577016a 0x9c00d800100fa 0x134125404180ae 0x6c013807d0082))) (q (q (w 0x413b80148083 0xf405483fe802b 0x15dc2df84e10312 0x142c23d847700fa) (w 0x4400a81070256 0x2d404480410002 0x1f40dc80270036 0x18f2020c0270036)) (q (w 0x9d40a3827701da 0x1f42df81890112 0x2aa2026c0270036 0x1be202bc4910916) (w 0xa946e7873d090e 0x224083820d00ae 0x15dc05a804d0002 0x6c020802700fa)))) (q (q (q (w 0x22417380488083 0x6e4020824b004e 0x6e00d802700fa 0x22cc3ef80450325) (w 0x243a013c0011176 0x21c01885bb0b22 0x19e43e18999004e 0x21c6b940278036)) (q (w 0x9e00d8027096a 0x9c020c08715d9 0x16440e6402781a6 0x19e43e18999001a) (w 0x6c0138d1710fe 0x9c58d404581a6 0x8ec06f4027808a 0x41411884b30926))) (q (q (w 0x18c11b80ad010e 0x144c51187d70efe 0x6140838089016a 0x11600080270036) (w 0x16fc01d80650209 0x11403e800b0b7a 0x1f444bf80630c3e 0x22405a85131446)) (q (w 0x9c00d8185020e 0x5410140458002 0x2b411b80450256 0x41c04480b500c6) (w 0x6e000801b004e 0x9e4b780cd0f65 0x2a7a00ec5c70039 0x1160108193011a)))))) (q (q (q (q (q (w 0x2274548861116e9 0x1363c184ba8093 0x1343ae808d03c9 0x24fc3e987d112fe) (w 0x2a7c0248561068e 0x11401085c90b8e 0x27c00e801b090a 0xa4c0138054808b)) (q (w 0x9e2698477130e 0xab442280a117bd 0x23443c84c112de 0x15641188c08093) (w 0x26640118193127d 0x16e22a85ea80af 0x161c311864d0092 0x45c17b80a50bea))) (q (q (w 0x6c3e1899900ae 0x40128045003a 0x25fc3ae804c8093 0x23b4026c93f0fa2) (w 0x121401380230326 0x94022801d0036 0x158402486790b8e 0x288c53d88c0804f)) (q (w 0x21c47485051262 0x7401285c7004e 0x2a7a00ec14f008a 0x290c6384027810e) (w 0x6ec0df825a808b 0x12643c83e312de 0x5e432882511505 0x161c31185ed08ee)))) (q (q (q (w 0x1b7c2e3805480af 0x18e412d40558cf2 0xd8c021800e80bb 0x10a030c3790f66) (w 0x2e041f3825b0c5e 0x12403080550962 0x16c32640438036 0xd7c08b804280ab)) (q (w 0x10e0008027003a 0x7400d8049004d 0x23c200ec0430f7e 0x18ac01085c70f0e) (w 0x292010c001003a 0x2dd2013c12b0022 0x7400d8a9f0c56 0x12667c868e8087))) (q (q (w 0x195423b8bd31021 0x1294295826f0c9e 0x16e2c080ab0946 0x12c402d802911a5) (w 0x1243eb86df0cf2 0x17fc361819301ca 0x10c081862b0022 0x6c00e80210b8e)) (q (w 0xedc45586288093 0x1e1c4e480b91266 0x1b7c33c84b117a6 0x18ac01385430fae) (w 0x10c024801d0036 0xe545ad401d8042 0x20e402c813106be 0xe0410581ab064a))))) (q (q (q (q (w 0x151c313800f0ed6 0x86000828f0a96 0x9e000801d141d 0x1674010886b1191) (w 0xc46d893f0e7e 0xd1c4cc8a3f1232 0x2462021c01d116a 0x15842428193009a)) (q (w 0x4840108ddc8093 0x1f8c33c801b0092 0x10c3e185c7116a 0x8600e8027123e) (w 0x82013c62702bd 0x2b542a640218b76 0x2dc4627804388ee 0x7401080498d86))) (q (q (w 0x96c023876a8043 0x14141fd81931192 0xc511893f11b6 0x448e83471332) (w 0x1f8c6b78ddc8007 0x247c5b88c4f0006 0x742dd890f116a 0x64410840038042)) (q (w 0x78443581cb024a 0x120c24083470b52 0x34cc464827514ae 0x1d043728c4f1392) (w 0x1f5c3ee85c916e2 0x4455f88450326 0x247448788130a0a 0xc09581030b76)))) (q (q (q (w 0x7400d84850042 0x430740038002 0x86000892a803b 0x2472026c0011229) (w 0x447f40598002 0x186000810680b7 0x45a032c001119d 0x41b040698002)) (q (w 0x1be0008cea80d7 0x18a00bc001002d 0x413440638002 0x188c2c380548003) (w 0x2f4c12a804480ab 0x18444e18cf103e6 0x1acc357814706ca 0x35bc0a3404593ca))) (q (q (w 0x16f4082818913ca 0x2ca03bc07d0b7e 0x1c0c15182ab04f6 0x2c34347851d0b3a) (w 0x1d044cc834d1a92 0x121403b87e50fc6 0x8340c2808902de 0x23402a407780c2)) (q (w 0x51a03dc5f5015a 0x240d3819904c2 0x1fe2d185870f1a 0x172c0048c7d0209) (w 0x279402281470312 0x22452a863d00fe 0xc30f80770c3e 0x1ec34740098036)))))))) (q (q (q (q (q (q (q (w 0x1dc00487e31332 0x184106861f0036 0x1c2004c0690006 0x18dc39b86fd00a2) (w 0x6540cb81910db2 0x1b941068c3b0a3e 0x295c3ee84830902 0x2b411b8015108a)) (q (w 0x5bc00d84850022 0x2409585050112 0x26001818500c2 0x562a580271afd) (w 0x182013c86f04c1 0x5431e4045818e 0x22430f8189008a 0x2c547893e802b))) (q (q (w 0x2240308015015a 0xc03e85bf0c3e 0x2ab435840158012 0x98423185a50b3a) (w 0x540a38275041e 0x1f430f808900c2 0x2b442b40158006 0x18430f8147004e)) (q (w 0x184063863d025e 0xc30f80090112 0x10c0824003802a 0x1f42df81890b7a) (w 0x152400140158d86 0x25fc57840038012 0x564056893f0fa2 0x1a42004c07d00c2)))) (q (q (q (w 0x34c00140279646 0x18f427f8b82808b 0x1d452489d714ee 0xb9c5b38189007a) (w 0x18416c837904b6 0x118430f84c501ae 0x93c08240519502 0xb54514803d03a6)) (q (w 0x1e40aa816101e2 0x2a042308051076a 0x6c16c80d7098a 0x11404480030496) (w 0x1466ad80028037 0x22430f80dd0011 0xc125801b00a2 0xb9c12281888013))) (q (q (w 0x40c001824b01a6 0x2a1431e40098012 0x2b430f8b5f0706 0x18ac3d981890332) (w 0x29c17386110c46 0x168c00080450112 0x6001824b0012 0x2bdc346850b11ed)) (q (w 0x41168c4e8007 0xa2c0ed400996e2 0x24627847710da 0x1bba00dcb710002) (w 0x19743698249049a 0x17041a484930d62 0x10d42cd859d0b26 0x308c5d58d49088e))))) (q (q (q (q (w 0xcfc3ef85130682 0x16ec46d890f11f2 0x1f0c4cc89850f96 0x1f243cd87c112fe) (w 0x204c48784b50cf2 0x49c593404591f2 0xd7c285802700a3 0xcdc5b88c4f008a)) (q (w 0x6c6c785bb11f2 0x6e6d680010062 0x9e3e189990005 0xcdc3e984b5027d) (w 0x313c2dd88db121e 0x124000819316e2 0x6e018801b0022 0x10a022c2230001))) (q (q (w 0x21c00d40438d86 0x9e01386788093 0x19cc41e8bd303b1 0x1c600086230b0e) (w 0x12454f805d0035 0x3c05d83dc80bb 0x27d40f98bd3057a 0x254c31185871266)) (q (w 0x77415c400f8002 0x2b74145807303be 0x1e340f98bd300d2 0x188c2c3802313ea) (w 0x2a7c00086730022 0x12039c01b0092 0x1742e680491a2e 0x8c00d87bd046a)))) (q (q (q (w 0x12454f80730036 0x1ce2e38d2e80bb 0x23ca013cd17004d 0x73425c8931108e) (w 0x1de19b8d7080eb 0x1d203cc0491ae1 0x12c44bf802b12b6 0x1dc36887d30fa2)) (q (w 0x6c6518079153e 0x17433981930092 0x1dc34740758002 0x2ba203cc1931332) (w 0xe7c4dc86b101fa 0x23cc460874d073a 0x158425b87d1175a 0x345c09d86d11262))) (q (q (w 0x2a7c6b8807704c6 0x1d643e187e30cf2 0x12400d807500f2 0xaa03ac05d0326) (w 0x1dc3e984b117a6 0x18ac02e81930092 0x400d80750a86 0x6c2a480268037)) (q (w 0x4ac02e81930092 0x6e0248a9f00ea 0x140433c87550025 0x32009c47b096a) (w 0x200dc01b0092 0xc74627404980be 0x1765b880010292 0x17e00d82e30f69)))))) (q (q (q (q (q (w 0x203ac2e300c9 0x17402f405180a2 0x17e067800080bb 0x6c16c81130671) (w 0x359203bc001050e 0xde06a8037039e 0x7203cc45908f1 0x1954326826f001e)) (q (w 0x198458e400f80f2 0x1ac2218cb90566 0x7cc14580b7001e 0x172007c00117a6) (w 0x7600d807701fe 0x24c46274045808a 0x1b7c0428c5880bb 0x1d40c981090fae))) (q (q (w 0x21c00e812b0036 0x740088043045a 0x6a021c001008a 0x10e0228043045e) (w 0x434181838d09bd 0xa1c16c8b710096 0x6c021801d125e 0x6e0218a9f0002)) (q (w 0x156c01c8c6f1391 0x2dc029401d8002 0x41448bd3006e 0x13fc308825c806f) (w 0x6c301806d0c9a 0x6c1978b2908e6 0x16ec03740398002 0xd601a8d3c8087)))) (q (q (q (w 0x106000822d0081 0xe465089ad1355 0x400d80470512 0x10c6d988448073) (w 0x10401c80870087 0x35bc1168069006a 0x17401ac03f0002 0x6c14480488073)) (q (w 0x17d460a40458002 0x313c33c80550f86 0x345c034822f00e6 0x19e44cd8844808f) (w 0x345c023822f00e6 0xd601a8039008a 0x2cc44df81c50591 0x14201cc00105f6))) (q (q (w 0x400d828903b6 0xd61af8034808f 0xe600d80390061 0x1d403281351691) (w 0x84116805b0072 0x860068001009a 0x8400680830061 0x12010c035001b)) (q (w 0x232402182e30b9a 0x10404385bb0666 0x35bc01f8001045a 0xc602e80058042) (w 0x73458d80130fbd 0x140108045045e 0x1600287bf0062 0x269c4c287c318b1))))) (q (q (q (q (w 0x76c57680470a16 0x20c18e801b0512 0x138401e83ff077e 0x14010800108ee) (w 0x23040c98a308027 0xba011c4b70046 0x19e43be87c3003e 0x8bc23d850b0046)) (q (w 0x76c627805d1636 0x1efc000801b0512 0x3401080050026 0x140438b70800b) (w 0x64a002c005153e 0x262006c5f500ae 0x1b7c18f8043009e 0x240c980030fae))) (q (q (w 0x4400d80170256 0x8bc0134009800a 0x2ecc5f88c8e8027 0x4c33980c50ba6) (w 0x5c0958289010e 0x1400881930036 0x162004c0010012 0x17fc00485bb004a)) (q (w 0x2002c0050036 0xbec00040098ce6 0x5e14480008027 0x200dc0c50001) (w 0x26fc000401f98e6 0x8e67a80008043 0x2012c16d0001 0xa2c00040198032)))) (q (q (q (w 0xc605b8000804f 0x201ac0e10001 0x8b4000403983b6 0x1064308000807f) (w 0xc2000c02b0001 0x14030402b911e 0x10e002816e8063 0x116002803f0371)) (q (w 0x187c056800b1509 0xd72023c0050062 0x11c03e8063008a 0x102022c0050c7a) (w 0x31a401384a51a4e 0x6c01c84d70046 0x11431e80470012 0x71c1af4023800a))) (q (q (w 0x1f42bb80350436 0x2d4022863d066e 0xd7400280310046 0x52a011c00500fa) (w 0x2c4f54041800a 0x2d40318513015a 0x1f4020820f0092 0x61401180170c3e)) (q (w 0x1f41ae80050062 0xac077400b800a 0x641ed8953143a 0x2c9c01e802507fe) (w 0x5c01c84cb08ee 0x1f8c3a540198026 0x14400c802f02b2 0x2d4107835f0386))))))) (q (q (q (q (q (w 0x1f430f8039006a 0x140058023002e 0x1f41ae80310086 0xd7400e800b800a) (w 0x1a00cc00500fa 0x3ec0f881f703ea 0xcdc1b38be5061e 0x15fc31e821b048e)) (q (w 0x95c3e887530e9a 0x141434687d90f56 0xc4021814700fa 0x5c0244007800a) (w 0x2b40c28007002f 0x2c095801102b2 0x1f41ae80050032 0x6cc2d34007800a))) (q (q (w 0x1d9429080330c2e 0x267c16684090d7a 0x1f443a987d70f4a 0x1eac12b87db0f36) (w 0x11ec282868d0fb2 0x15fc101828104fe 0x640a380310086 0x2d42de812b02b2)) (q (w 0x2b403e8185000e 0x54002800b0022 0x3a003c0050016 0x4c003805f153a) (w 0x2e002861f00d2 0x1f8c4cc8071058d 0xfc003863d0016 0x2e00b80050062)))) (q (q (q (w 0x2c01c81a1004d 0x21c07b400b800e 0x140058189000e 0x13145e980008017) (w 0x1c3158543007e 0x14003802d0016 0x441384a48023 0x18ac00d80090a86)) (q (w 0x135c003800b0052 0x44014810500ce 0x6002800b000e 0x7cc0098037001d) (w 0xec2e586110312 0x1c043823b020a 0x1f444bf80690c3e 0x2d40c28513108a))) (q (q (w 0x1400080630256 0x87a004c35f0062 0x7c02f80db06c6 0x19c00280070042) (w 0x62400680f68017 0x1c05687bd00c6 0x3601880050002 0x3022007cbb1000d)) (q (w 0x2d40c28003138a 0x2a001c0050062 0x3c08280030a92 0x140008009001a) (w 0x41404380068017 0x403180ad0006 0x1f8a001c0050012 0xc405a89e505de))))) (q (w 0x2b42c38623000a 0x400381470012 0x28c4002800b0c3e 0x51c05a80090a16) (w 0x14005861f0002 0x185490062 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H2 := by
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
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z21 := (m.upC 0 1 [1, 8] (by decide))
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z23 := (m.upC 0 1 [1, 32] (by decide))
  have Z25 := (m.upC 0 1 [2, 8] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
  have Z27 := (m.upC 0 1 [2, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z35 := (m.sepC 1 (by decide))
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
  have Z88 := (m.sepC 2 (by decide))
  have Z99 := (m.upC 2 0 [0, 6, 10] (by decide))
  have Z100 := (m.upC 2 0 [0, 6, 18] (by decide))
  have Z101 := (m.upC 2 0 [0, 6, 34] (by decide))
  have Z115 := (m.upC 2 1 [3, 0, 6] (by decide))
  have Z125 := (m.upC 2 1 [0, 6, 10] (by decide))
  have Z126 := (m.upC 2 1 [0, 6, 18] (by decide))
  have Z127 := (m.upC 2 1 [0, 6, 34] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
  have Z272 := (m.upC 5 1 [7, 21] (by decide))
  have Z273 := (m.upC 5 1 [7, 37] (by decide))
  have Z274 := (m.upC 5 1 [1, 13] (by decide))
  have Z275 := (m.upC 5 1 [1, 21] (by decide))
  have Z276 := (m.upC 5 1 [1, 37] (by decide))
  have Z277 := (m.upC 5 1 [13, 21] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z302 := (m.upC 6 1 [7, 22] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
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
  have Z368 := (m.sepC 8 (by decide))
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z583 := (m.upC 12 0 [13, 14, 28] (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z607 := (m.upC 12 1 [13, 14, 8] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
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
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1308 := (m.upC 25 1 [27, 29, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1350 := (m.upC 26 1 [27, 24, 18] (by decide))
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
  have Z1379 := (m.upC 27 0 [26, 25, 59] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1384 := (m.upC 27 0 [26, 19, 59] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1388 := (m.upC 27 0 [25, 31, 59] (by decide))
  have Z1390 := (m.upC 27 0 [25, 19, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1436 := (m.upC 28 0 [29, 20, 12] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1465 := (m.upC 28 1 [30, 24, 20] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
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
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1572 := (m.upC 30 1 [28, 26, 14] (by decide))
  have Z1573 := (m.upC 30 1 [28, 26, 62] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1864 := (m.upC 36 0 [38, 32, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z1999 := (m.upC 38 1 [36, 46, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2119 := (m.upC 41 0 [40, 43, 33] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
  have Z2247 := (m.lowC 43 0 [42, 41, 35, 59, 11] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2360 := (m.upC 45 1 [44, 41, 37] (by decide))
  have Z2361 := (m.upC 45 1 [44, 41, 61] (by decide))
  have Z2362 := (m.upC 45 1 [44, 41, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2409 := (m.upC 46 1 [47, 44, 42] (by decide))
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
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2488 := (m.sepC 48 (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2745 := (m.upC 52 1 [48, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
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
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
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
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2973 := (m.upC 57 1 [56, 59, 61] (by decide))
  have Z2975 := (m.upC 57 1 [56, 59, 41] (by decide))
  have Z2976 := (m.upC 57 1 [56, 59, 25] (by decide))
  have Z2978 := (m.upC 57 1 [56, 61, 41] (by decide))
  have Z2979 := (m.upC 57 1 [56, 61, 25] (by decide))
  have Z2982 := (m.upC 57 1 [56, 41, 25] (by decide))
  have Z2998 := (m.lowC 57 1 [59, 61, 49, 41, 25] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3094 := (m.upC 59 1 [57, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3727 := (m.bitC 43 2 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
  have Z3841 := (m.bitC 56 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3918 := (m.pairC 1 1 41 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3957 := (m.pairC 2 0 41 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3994 := (m.pairC 7 1 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h32 h50 h52 h58 h59 h61 h64 h76 h105 h107 h111 h114 h120 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u105 := negOk (f:=f) (i:=105) (fun eq => h105 ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u111 := posOk (f:=f) (i:=111) ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mpr h111)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
  have u123 := negOk (f:=f) (i:=123) (fun eq => h123 ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u96 := (R u32 Z1587 32)
  have u43 := (R u107 Z2170 107)
  have u47 := (R u111 Z2382 111)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457498 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3910,(R u1 Z6 1),(R u1 Z6 1)⟩,Z1034,Z1852,(R u120 Z2781 120)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z4005,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 Z1232 57),(R u57 Z2081 57),(R (R Z3099 u116 116) u123 123)⟩,⟨⟨(R Z601 u5 5),Z4122,(R Z601 u5 5),(R Z601 u5 5)⟩,(R u76 Z1421 76),Z2330,Z3415⟩,⟨(R u65 Z830 65),Z1571,(R u57 Z2503 57),Z3713⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3936,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1076 6),(R Z1904 u69 69),(R Z2829 u56 56)⟩,⟨⟨(R u65 Z396 65),Z4043,(R u65 Z396 65),(R u65 Z396 65)⟩,Z1277,(R Z2165 u105 105),Z3204⟩,⟨⟨(R u6 Z641 6),Z4159,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1468,Z2360,Z3486⟩,⟨(R Z894 u114 114),(R (R u32 Z1611 32) u64 64),(R (R u50 Z2566 50) u58 58),Z3776⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3958,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1118 7),(R u70 Z1944 70),Z2850⟩,⟨⟨(R u76 Z459 76),Z4065,(R u76 Z459 76),(R u76 Z459 76)⟩,(R Z1344 u59 59),(R u107 Z2251 107),(R u120 Z3295 120)⟩,⟨Z686,Z1491,(R u111 (R u107 Z2409 107) 111),Z3566⟩,⟨Z933,(R u50 Z1696 50),(R u52 Z2655 52),Z3858⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3983,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1155 71),(R u111 (R u71 Z2002 71) 111),(R u121 Z2932 121)⟩,⟨⟨(R u76 Z561 76),Z4088,(R u76 Z561 76),(R u76 Z561 76)⟩,(R u32 Z1380 32),(R u76 Z2267 76),Z3335⟩,⟨(R u111 (R u71 Z732 71) 111),(R Z1531 u96 96),Z2435,Z3620⟩,⟨Z998,Z1778,Z2729,Z3881⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3917,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1043,Z1869,Z2788⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z4011,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1249 121),Z2119,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨Z612,Z4137,Z612,Z612⟩,Z1440,Z2334,Z3424⟩,⟨(R u65 Z837 65),Z1576,(R u121 Z2528 121),Z3735⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3942,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1091 70),(R u6 Z1914 6),(R u120 Z2836 120)⟩,⟨⟨(R Z417 u105 105),Z4048,(R Z417 u105 105),(R Z417 u105 105)⟩,(R Z1294 u58 58),(R u111 (R u107 Z2201 107) 111),(R Z3208 u125 125)⟩,⟨⟨(R u6 Z651 6),Z4166,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1478 u125 125),Z2365,Z3512⟩,⟨Z900,(R u1 Z1647 1),Z2632,Z3805⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3967,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1126 7),(R u70 Z1951 70),(R u120 Z2899 120)⟩,⟨⟨Z474,Z4071,Z474,Z474⟩,Z1354,(R u107 Z2255 107),(R u120 Z3304 120)⟩,⟨(R u7 Z697 7),(R u32 Z1496 32),(R u111 (R u107 Z2414 107) 111),Z3575⟩,⟨Z942,(R u50 Z1710 50),(R u52 (R u50 Z2662 50) 52),Z3863⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3987,(R u7 Z297 7),(R u7 Z297 7)⟩,(R Z1186 u56 56),Z2016,(R u121 Z2973 121)⟩,⟨⟨(R u76 Z574 76),Z4105,(R u76 Z574 76),(R u76 Z574 76)⟩,(R u32 Z1388 32),Z2283,Z3372⟩,⟨(R Z761 u12 12),(R u32 Z1537 32),(R (R Z2459 u47 47) u64 64),Z3663⟩,⟨(R Z1002 u116 116),Z1795,Z2745,Z3885⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3924,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1053 u69 69),Z1884,Z2806⟩,⟨⟨Z368,Z4032,Z368,Z368⟩,(R u121 Z1257 121),Z2130,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z625,Z4142,Z625,Z625⟩,(R Z1451 u61 61),Z2340,Z3443⟩,⟨(R u50 Z854 50),(R Z1584 u96 96),(R Z2537 u114 114),Z3746⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3948,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1099 70),(R u6 Z1923 6),(R u120 Z2840 120)⟩,⟨⟨(R Z442 u12 12),Z4054,(R Z442 u12 12),(R Z442 u12 12)⟩,Z1312,Z2223,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u70 Z667 70),(R u32 Z1482 32),Z2369,Z3524⟩,⟨Z913,(R u65 Z1670 65),(R (R Z2642 u116 116) u123 123),Z3825⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3973,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1139 71),(R u7 Z1968 7),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u107 (R u76 Z504 76) 107),Z4076,(R u107 (R u76 Z504 76) 107),(R u107 (R u76 Z504 76) 107)⟩,(R Z1371 u123 123),(R u107 (R u76 Z2259 76) 107),Z3318⟩,⟨(R u71 Z717 71),Z1512,(R u111 (R u107 Z2419 107) 111),Z3593⟩,⟨Z950,(R Z1742 u114 114),Z2704,Z3873⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3993,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1210 u96 96),(R u120 Z2045 120),(R u121 Z2979 121)⟩,⟨⟨(R u76 Z578 76),Z4111,(R u76 Z578 76),(R u76 Z578 76)⟩,(R u76 Z1404 76),(R (R Z2299 u47 47) u61 61),Z3378⟩,⟨Z792,(R u32 Z1541 32),(R u111 Z2470 111),Z3675⟩,⟨Z1013,Z1829,(R Z2751 u125 125),Z3898⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3930,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1067 6),Z1895,Z2820⟩,⟨⟨(R u1 Z377 1),Z4037,(R u1 Z377 1),(R u1 Z377 1)⟩,Z1263,(R Z2142 u58 58),Z3199⟩,⟨⟨(R Z631 u69 69),Z4153,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1456,Z2345,Z3469⟩,⟨Z866,(R u32 Z1595 32),(R u50 Z2548 50),Z3760⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3952,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1105,(R u70 Z1935 70),Z2845⟩,⟨⟨(R u76 Z451 76),Z4060,(R u76 Z451 76),(R u76 Z451 76)⟩,Z1319,Z2240,(R u111 Z3247 111)⟩,⟨(R u70 Z674 70),Z1486,Z2377,Z3548⟩,⟨Z926,(R u65 Z1682 65),(R Z2646 u123 123),Z3837⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3977,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1148 71),(R u111 (R u71 Z1993 71) 111),(R u57 Z2926 57)⟩,⟨⟨(R u107 Z516 107),Z4082,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1375,Z2263,Z3323⟩,⟨(R u71 Z726 71),Z1517,(R u111 Z2424 111),Z3615⟩,⟨(R u52 Z964 52),(R Z1768 u43 43),(R Z2721 u61 61),Z3877⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3999,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1225 57),Z2059,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨Z584,Z4117,Z584,Z584⟩,(R u76 Z1411 76),(R u111 Z2304 111),Z3388⟩,⟨(R u1 Z811 1),Z1546,(R u57 (R u50 Z2493 50) 57),Z3696⟩,⟨(R Z1025 u5 5),(R Z1848 u116 116),(R u50 Z2759 50),Z3906⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3911,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1035,Z1860,(R u120 Z2782 120)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z4006,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 Z1234 57),(R u57 Z2083 57),(R (R Z3100 u116 116) u123 123)⟩,⟨⟨(R Z602 u5 5),Z4132,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1423 u96 96),Z2331,Z3417⟩,⟨(R u65 Z832 65),Z1572,(R u57 Z2505 57),Z3725⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3937,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1077 6),Z1905,(R u120 Z2833 120)⟩,⟨⟨(R u65 Z399 65),Z4045,(R u65 Z399 65),(R u65 Z399 65)⟩,(R Z1291 u58 58),(R Z2166 u105 105),(R Z3205 u125 125)⟩,⟨⟨(R u6 Z642 6),Z4160,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1471,Z2361,Z3488⟩,⟨(R Z896 u114 114),(R (R u32 Z1612 32) u64 64),Z2594,Z3778⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3962,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1120 7),(R u70 Z1947 70),Z2858⟩,⟨⟨(R u76 Z460 76),Z4066,(R u76 Z460 76),(R u76 Z460 76)⟩,(R Z1345 u59 59),(R u107 Z2252 107),(R u120 Z3298 120)⟩,⟨(R u7 Z688 7),(R u32 Z1492 32),(R u111 Z2411 111),Z3570⟩,⟨Z935,(R u50 Z1701 50),(R u52 Z2656 52),Z3859⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3984,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1156 71),(R u71 Z2003 71),(R u121 Z2934 121)⟩,⟨⟨(R u76 Z563 76),Z4089,(R u76 Z563 76),(R u76 Z563 76)⟩,(R u32 Z1382 32),(R u76 Z2268 76),Z3337⟩,⟨Z739,(R Z1533 u96 96),Z2448,Z3625⟩,⟨(R Z999 u116 116),(R u107 Z1780 107),Z2730,Z3882⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3918,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1045,(R Z1874 u5 5),(R u120 Z2793 120)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z4012,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1251 121),Z2121,Z3158⟩,⟨⟨Z616,Z4138,Z616,Z616⟩,Z1445,Z2335,Z3425⟩,⟨Z840,Z1578,(R u121 Z2529 121),Z3737⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3945,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1093 70),(R u6 Z1915 6),(R u120 Z2837 120)⟩,⟨⟨Z421,Z4049,Z421,Z421⟩,(R Z1295 u58 58),(R u111 (R u107 Z2203 107) 111),(R Z3209 u125 125)⟩,⟨⟨(R u6 Z653 6),Z4167,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1479 u125 125),Z2366,Z3517⟩,⟨Z902,(R u1 Z1653 1),Z2633,Z3806⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3968,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1127 7),Z1952,(R u120 Z2900 120)⟩,⟨⟨(R (R Z496 u12 12) u43 43),Z4072,(R (R Z496 u12 12) u43 43),(R (R Z496 u12 12) u43 43)⟩,Z1360,(R u107 (R u76 Z2256 76) 107),(R u120 Z3307 120)⟩,⟨(R u7 Z700 7),(R u32 Z1497 32),(R u111 (R u107 Z2415 107) 111),Z3579⟩,⟨Z945,Z1721,(R u52 (R u50 Z2663 50) 52),Z3864⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3988,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u120 Z1193 120),Z2022,(R u121 Z2975 121)⟩,⟨⟨(R u76 Z575 76),Z4107,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1390,Z2285,Z3373⟩,⟨(R u76 Z772 76),(R u32 Z1538 32),(R (R Z2460 u47 47) u64 64),Z3665⟩,⟨(R Z1003 u116 116),Z1799,(R Z2747 u125 125),Z3886⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3927,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1057,Z1886,Z2817⟩,⟨⟨(R u1 Z370 1),Z4033,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1258 121),(R Z2138 u58 58),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R Z627 u69 69),Z4144,(R Z627 u69 69),(R Z627 u69 69)⟩,(R Z1452 u61 61),Z2341,Z3445⟩,⟨Z856,(R Z1585 u96 96),(R u52 (R u50 Z2542 50) 52),Z3756⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3949,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1100 70),(R u6 Z1924 6),(R u120 Z2841 120)⟩,⟨⟨(R Z443 u12 12),Z4055,(R Z443 u12 12),(R Z443 u12 12)⟩,Z1316,Z2234,(R (R (R (R Z3234 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R u70 Z668 70),(R u32 Z1483 32),Z2371,Z3545⟩,⟨Z916,(R u65 Z1673 65),(R Z2643 u116 116),Z3830⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3974,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1142 71),(R u7 Z1974 7),(R u120 Z2909 120)⟩,⟨⟨(R u76 Z506 76),Z4078,(R u76 Z506 76),(R u76 Z506 76)⟩,(R Z1372 u123 123),Z2260,Z3319⟩,⟨(R u71 Z720 71),Z1513,(R u111 (R u107 Z2420 107) 111),Z3596⟩,⟨Z951,(R Z1744 u114 114),Z2707,Z3874⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3994,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1216,(R u120 Z2049 120),(R u121 Z2982 121)⟩,⟨⟨(R u76 Z579 76),Z4112,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1405,(R (R Z2300 u47 47) u61 61),Z3382⟩,⟨(R u1 Z798 1),(R u32 Z1543 32),Z2487,Z3689⟩,⟨Z1017,Z1832,(R Z2752 u125 125),Z3901⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3933,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1069 6),(R Z1900 u69 69),Z2821⟩,⟨⟨(R u1 Z379 1),Z4039,(R u1 Z379 1),(R u1 Z379 1)⟩,Z1269,(R Z2143 u58 58),Z3200⟩,⟨⟨Z633,Z4155,Z633,Z633⟩,Z1460,Z2348,Z3470⟩,⟨Z873,(R u32 Z1608 32),(R u52 (R u50 Z2553 50) 52),Z3762⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3955,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1110,(R u70 Z1938 70),Z2846⟩,⟨⟨Z453,Z4061,Z453,Z453⟩,Z1320,(R (R Z2245 u12 12) u43 43),(R (R Z3259 u123 123) u125 125)⟩,⟨(R u70 Z676 70),Z1487,Z2379,Z3550⟩,⟨Z928,(R u65 Z1685 65),(R u52 (R u50 Z2649 50) 52),Z3840⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3978,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1150 71),(R u71 Z1994 71),(R u57 Z2927 57)⟩,⟨⟨(R u107 Z519 107),Z4084,(R u107 Z519 107),(R u107 Z519 107)⟩,(R u32 Z1376 32),(R u76 Z2264 76),Z3328⟩,⟨(R u111 (R u71 Z727 71) 111),Z1525,(R u111 (R u107 Z2425 107) 111),Z3616⟩,⟨Z972,(R u107 Z1774 107),(R Z2722 u61 61),Z3878⟩⟩,⟨⟨⟨(R u71 Z312 71),Z4000,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1226 57),(R u57 Z2070 57),Z3091⟩,⟨⟨Z590,Z4118,Z590,Z590⟩,(R u76 Z1415 76),(R u111 Z2306 111),Z3390⟩,⟨Z814,Z1547,(R u57 (R u50 Z2496 50) 57),Z3707⟩,⟨(R Z1027 u5 5),(R Z1849 u116 116),(R u50 Z2760 50),Z3907⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3912,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1037,Z1864,(R u120 Z2783 120)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z4009,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 Z1235 57),Z2117,(R Z3101 u123 123)⟩,⟨⟨Z607,Z4134,Z607,Z607⟩,Z1428,Z2332,Z3418⟩,⟨(R u65 Z834 65),Z1573,(R u57 Z2506 57),Z3727⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3938,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1086 70),(R u6 Z1909 6),(R u120 Z2834 120)⟩,⟨⟨(R u65 Z405 65),Z4046,(R u65 Z405 65),(R u65 Z405 65)⟩,(R Z1292 u58 58),(R Z2167 u105 105),(R Z3206 u125 125)⟩,⟨⟨(R u6 Z644 6),Z4161,(R u6 Z644 6),(R u6 Z644 6)⟩,(R Z1476 u125 125),Z2362,Z3491⟩,⟨(R Z897 u114 114),(R (R u32 Z1613 32) u64 64),(R u52 Z2601 52),Z3787⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3963,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1122 7),(R u70 Z1949 70),(R u120 Z2887 120)⟩,⟨⟨(R u76 Z463 76),Z4068,(R u76 Z463 76),(R u76 Z463 76)⟩,(R Z1348 u59 59),(R u107 (R u76 Z2253 76) 107),(R u120 Z3301 120)⟩,⟨(R u7 Z691 7),(R u32 Z1493 32),(R u111 Z2412 111),Z3572⟩,⟨Z937,(R u50 Z1705 50),(R u52 Z2657 52),Z3860⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3985,(R u7 Z295 7),(R u7 Z295 7)⟩,Z1158,(R u111 (R u71 Z2004 71) 111),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z567 76),Z4102,(R u76 Z567 76),(R u76 Z567 76)⟩,Z1384,(R u76 Z2269 76),Z3339⟩,⟨(R u32 Z749 32),Z1534,(R (R Z2456 u47 47) u64 64),Z3644⟩,⟨(R Z1000 u116 116),(R u107 Z1786 107),Z2733,Z3883⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3922,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1048,(R Z1875 u5 5),(R u120 Z2794 120)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z4013,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1252 121),Z2122,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨Z618,Z4139,Z618,Z618⟩,Z1449,Z2336,Z3427⟩,⟨Z845,Z1579,(R u121 Z2531 121),Z3739⟩⟩,⟨⟨⟨Z88,Z3946,Z88,Z88⟩,(R u70 Z1095 70),(R u6 Z1918 6),(R u120 Z2838 120)⟩,⟨⟨Z431,Z4051,Z431,Z431⟩,Z1307,(R u111 (R u107 Z2214 107) 111),Z3211⟩,⟨(R u70 Z661 70),(R Z1480 u125 125),Z2367,Z3521⟩,⟨Z907,(R u1 Z1659 1),Z2636,Z3823⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3969,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1129 7),Z1958,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R u76 Z501 76),Z4074,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1365,(R u107 Z2257 107),(R Z3313 u96 96)⟩,⟨(R Z709 u47 47),Z1499,(R u111 Z2416 111),Z3589⟩,⟨Z947,Z1724,Z2700,Z3866⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3991,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u120 Z1196 120),(R Z2034 u56 56),(R u121 Z2976 121)⟩,⟨⟨(R u76 Z576 76),Z4108,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u32 Z1393 32),Z2294,Z3375⟩,⟨(R u76 Z778 76),(R u32 Z1539 32),(R u111 Z2463 111),Z3666⟩,⟨Z1004,(R u52 Z1811 52),(R Z2748 u125 125),Z3896⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3928,(R u65 Z31 65),(R u65 Z31 65)⟩,(R u6 Z1060 6),Z1890,Z2818⟩,⟨⟨(R u1 Z373 1),Z4034,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1260 121),(R Z2140 u58 58),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R Z628 u69 69),Z4145,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1453 u61 61),Z2342,Z3446⟩,⟨(R u50 Z860 50),(R u32 Z1590 32),(R u52 (R u50 Z2545 50) 52),Z3758⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3950,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1102 70),(R u6 Z1925 6),Z2843⟩,⟨⟨(R u76 Z448 76),Z4057,(R u76 Z448 76),(R u76 Z448 76)⟩,Z1317,Z2235,(R (R (R Z3236 u47 47) u59 59) u64 64)⟩,⟨(R u70 Z670 70),(R u32 Z1484 32),Z2372,Z3546⟩,⟨Z921,(R u65 Z1676 65),(R (R Z2644 u116 116) u123 123),Z3833⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3975,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1144 71),(R u71 Z1988 71),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u107 (R u76 Z507 76) 107),Z4079,(R u107 (R u76 Z507 76) 107),(R u107 (R u76 Z507 76) 107)⟩,(R Z1373 u123 123),Z2261,Z3320⟩,⟨(R u111 (R u71 Z721 71) 111),Z1514,(R u111 (R u107 Z2421 107) 111),Z3613⟩,⟨Z952,Z1746,Z2710,Z3875⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3997,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1220 57),(R u120 Z2051 120),(R Z2998 u114 114)⟩,⟨⟨Z580,Z4114,Z580,Z580⟩,(R u76 Z1409 76),(R Z2301 u61 61),Z3384⟩,⟨(R u1 Z804 1),(R u32 Z1544 32),Z2488,Z3690⟩,⟨Z1019,(R Z1846 u116 116),Z2753,Z3902⟩⟩⟩,⟨⟨⟨⟨Z35,Z3934,Z35,Z35⟩,(R u6 Z1071 6),(R Z1901 u69 69),Z2823⟩,⟨⟨(R u1 Z385 1),Z4040,(R u1 Z385 1),(R u1 Z385 1)⟩,Z1272,Z2160,Z3202⟩,⟨⟨(R u6 Z635 6),Z4156,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1465,Z2351,Z3477⟩,⟨Z876,(R (R u32 Z1609 32) u64 64),(R u52 (R u50 Z2554 50) 52),Z3763⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3956,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u7 Z1113 7),(R u70 Z1940 70),Z2847⟩,⟨⟨Z454,Z4062,Z454,Z454⟩,Z1321,(R (R Z2247 u12 12) u43 43),Z3291⟩,⟨(R u70 Z677 70),Z1488,Z2380,Z3563⟩,⟨Z929,(R Z1687 u105 105),(R u52 (R u50 Z2650 50) 52),Z3841⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3981,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1152 71),(R u71 Z1997 71),(R u57 Z2928 57)⟩,⟨⟨(R u76 Z556 76),Z4085,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1377,(R u76 Z2265 76),Z3331⟩,⟨(R u71 Z729 71),Z1526,(R u111 (R u107 Z2427 107) 111),Z3617⟩,⟨Z978,Z1775,(R Z2725 u61 61),Z3879⟩⟩,⟨⟨⟨(R u71 Z313 71),Z4003,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1229 57),(R u57 Z2072 57),Z3094⟩,⟨⟨Z596,Z4120,Z596,Z596⟩,Z1416,(R (R Z2327 u105 105) u125 125),Z3412⟩,⟨(R u65 Z821 65),Z1549,(R u57 (R u50 Z2497 50) 57),Z3708⟩,⟨(R Z1028 u5 5),(R Z1850 u116 116),(R u50 Z2770 50),Z3908⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3916,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1039,Z1866,Z2787⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z4010,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 Z1246 121),Z2118,(R (R Z3102 u116 116) u123 123)⟩,⟨⟨Z609,Z4135,Z609,Z609⟩,Z1436,Z2333,Z3420⟩,⟨(R u65 Z835 65),Z1575,(R u121 Z2525 121),Z3733⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3941,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1089 70),(R u6 Z1912 6),(R u120 Z2835 120)⟩,⟨⟨(R u65 Z411 65),Z4047,(R u65 Z411 65),(R u65 Z411 65)⟩,(R Z1293 u58 58),(R Z2168 u105 105),(R Z3207 u125 125)⟩,⟨⟨(R u6 Z650 6),Z4165,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1477 u125 125),Z2363,Z3500⟩,⟨Z898,Z1640,(R Z2620 u59 59),Z3803⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3964,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u7 Z1124 7),(R u70 Z1950 70),(R u120 Z2894 120)⟩,⟨⟨Z472,Z4069,Z472,Z472⟩,Z1350,(R u107 Z2254 107),Z3302⟩,⟨(R u7 Z694 7),(R u32 Z1494 32),(R u111 (R u107 Z2413 107) 111),Z3574⟩,⟨Z939,(R u50 Z1707 50),(R u52 (R u50 Z2661 50) 52),Z3861⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3986,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1163,Z2013,(R (R (R u121 (R Z2945 u105 105) 121) u123 123) u125 125)⟩,⟨⟨(R u76 Z570 76),Z4104,(R u76 Z570 76),(R u76 Z570 76)⟩,(R u32 Z1386 32),Z2276,Z3341⟩,⟨(R u32 Z755 32),(R u32 Z1535 32),(R (R Z2458 u47 47) u64 64),Z3661⟩,⟨(R Z1001 u116 116),(R u107 Z1789 107),Z2739,Z3884⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3923,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1051 u69 69),Z1881,(R Z2804 u114 114)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z4014,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1255 121),Z2124,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z622,Z4141,Z622,Z622⟩,(R Z1450 u61 61),Z2339,Z3441⟩,⟨Z847,(R Z1581 u96 96),(R u121 Z2532 121),Z3741⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3947,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1097 70),(R u6 Z1921 6),(R u120 Z2839 120)⟩,⟨⟨Z440,Z4052,Z440,Z440⟩,Z1308,(R (R u107 (R Z2220 u105 105) 107) u123 123),(R (R (R (R Z3232 u47 47) u59 59) u61 61) u64 64)⟩,⟨(R u70 Z664 70),Z1481,Z2368,Z3522⟩,⟨Z909,Z1661,(R (R Z2641 u116 116) u123 123),Z3824⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3970,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1130 7),(R u7 Z1962 7),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R u76 Z503 76),Z4075,(R u76 Z503 76),(R u76 Z503 76)⟩,(R Z1370 u123 123),(R u107 (R u76 Z2258 76) 107),Z3317⟩,⟨(R u71 Z714 71),Z1500,(R u111 Z2418 111),Z3591⟩,⟨Z948,Z1730,Z2703,Z3868⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3992,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u120 Z1202 120),Z2038,(R u121 Z2978 121)⟩,⟨⟨(R u76 Z577 76),Z4110,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1403,(R (R Z2297 u47 47) u61 61),Z3376⟩,⟨(R Z789 u96 96),(R u32 Z1540 32),(R u111 Z2464 111),Z3670⟩,⟨Z1008,(R u52 Z1816 52),(R Z2750 u125 125),Z3897⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3929,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1063 6),Z1892,Z2819⟩,⟨⟨(R u1 Z376 1),Z4036,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u121 Z1261 121),(R Z2141 u58 58),Z3198⟩,⟨⟨(R Z630 u69 69),Z4146,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1454 u61 61),Z2343,Z3467⟩,⟨(R u50 Z863 50),(R u32 Z1593 32),(R u50 Z2547 50),Z3759⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3951,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1103 70),Z1926,Z2844⟩,⟨⟨(R u76 Z450 76),Z4058,(R u76 Z450 76),(R u76 Z450 76)⟩,Z1318,Z2237,(R (R (R Z3237 u47 47) u59 59) u61 61)⟩,⟨(R u70 Z673 70),(R u32 Z1485 32),Z2374,Z3547⟩,⟨Z925,(R u65 Z1679 65),(R (R Z2645 u116 116) u123 123),Z3835⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3976,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1146 71),(R u71 Z1991 71),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u107 (R u76 Z510 76) 107),Z4081,(R u107 (R u76 Z510 76) 107),(R u107 (R u76 Z510 76) 107)⟩,(R Z1374 u123 123),(R u76 Z2262 76),Z3321⟩,⟨(R u71 Z723 71),Z1516,(R u111 Z2422 111),Z3614⟩,⟨(R u52 Z958 52),Z1747,Z2712,Z3876⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3998,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1223 57),(R u120 Z2054 120),Z3052⟩,⟨⟨Z583,Z4115,Z583,Z583⟩,Z1410,(R (R Z2302 u47 47) u61 61),Z3385⟩,⟨(R u1 Z809 1),Z1545,(R u57 (R u50 Z2490 50) 57),Z3691⟩,⟨Z1022,Z1847,(R u50 Z2758 50),Z3905⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3935,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1074 6),(R Z1902 u69 69),Z2824⟩,⟨⟨(R u1 Z386 1),Z4042,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1275,(R Z2164 u105 105),Z3203⟩,⟨⟨(R u6 Z638 6),Z4157,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1466,Z2358,Z3481⟩,⟨Z882,(R (R u32 Z1610 32) u64 64),(R u50 Z2560 50),Z3775⟩⟩,⟨⟨⟨Z190,Z3957,Z190,Z190⟩,(R u7 Z1116 7),(R u70 Z1941 70),Z2849⟩,⟨⟨Z457,Z4063,Z457,Z457⟩,Z1322,(R u107 Z2250 107),(R u120 Z3292 120)⟩,⟨(R u70 Z679 70),Z1490,Z2381,Z3564⟩,⟨Z931,Z1693,(R u52 (R u50 Z2651 50) 52),Z3854⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3982,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1153 71),(R u111 (R u71 Z1999 71) 111),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u76 Z559 76),Z4087,(R u76 Z559 76),(R u76 Z559 76)⟩,Z1379,Z2266,Z3333⟩,⟨(R u111 (R u71 Z730 71) 111),(R Z1528 u96 96),(R u111 Z2432 111),Z3619⟩,⟨Z982,(R u107 Z1777 107),(R Z2726 u61 61),Z3880⟩⟩,⟨⟨⟨(R u71 (R Z314 u69 69) 71),Z4004,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1231 57),(R u57 Z2074 57),Z3097⟩,⟨⟨Z599,Z4121,Z599,Z599⟩,(R u76 Z1417 76),Z2329,Z3413⟩,⟨(R u65 Z824 65),Z1550,(R u57 Z2499 57),Z3710⟩,⟨Z1032,(R Z1851 u116 116),(R u50 Z2771 50),Z3909⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
