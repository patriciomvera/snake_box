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
private def s2457498 : Store4 := (node (node (node (node (node (lf 548899) (lf 11363464596172608667668) (lf 7315677253) (lf 3383707)) (node (lf 1712273) (lf 139100906021021) (lf 16040911023) (lf 13422362641)) (node (lf 12819095707) (lf 13826097355) (lf 3187075) (lf 138551887888456)) (node (lf 10994736874783114616866) (lf 16711950553) (lf 3473729) (lf 10994736874783114616866))) (node (node (lf 188423) (lf 1515577) (lf 843817) (lf 12482723845)) (node (lf 1302679) (lf 69823216672799) (lf 140753461969072) (lf 17046839422)) (node (lf 3422904355) (lf 15906611405) (lf 3260685) (lf 128657893703776)) (node (lf 11879686315) (lf 53332555767837) (lf 3391829) (lf 11879686315))) (node (node (lf 1286289) (lf 12416622761) (lf 131407546245323) (lf 17046683653)) (node (lf 10404369013426501148690) (lf 1441185969377509408) (lf 1711436585126035516) (lf 12080283700)) (node (lf 30239724199971) (lf 1712209) (lf 3195163) (lf 30239724199971)) (node (lf 12819243183) (lf 12913153249393756454942) (lf 3408231) (lf 12819243183))) (node (node (lf 1433745) (lf 1548349) (lf 139104127639725) (lf 15033491552)) (node (lf 14832378013) (lf 127007486189767) (lf 140754603065534) (lf 138550679928886)) (node (lf 1384489) (lf 1826967) (lf 3506485) (lf 1384489)) (node (lf 3959857203) (lf 12986944727638820388896) (lf 3375481) (lf 3959857203)))) (node (node (node (lf 10872733828) (lf 101167217803412) (lf 1603340847549022244) (lf 3539327)) (node (lf 1812127763) (lf 1135011022027194524) (lf 131407411994831) (lf 1187930)) (node (lf 14966841503) (lf 5436448837) (lf 3260675) (lf 15435874388)) (node (lf 129204361715875) (lf 1558297154291458074) (lf 3260743) (lf 129204361715875))) (node (node (lf 1237127) (lf 8120639543) (lf 991273) (lf 1089620)) (node (lf 828750302433935496) (lf 140200551866543) (lf 2039929) (lf 109962437656616)) (node (lf 11476983971) (lf 6375989323) (lf 3244303) (lf 128658296356966)) (node (lf 12684992677) (lf 139103322218701) (lf 3391835) (lf 12684992677))) (node (node (lf 1417349) (lf 1116994424628740264) (lf 129758144315562) (lf 11275395112)) (node (lf 1946378261) (lf 5033746499) (lf 140754468831452) (lf 128654940913716)) (node (lf 88859811084653856798556166) (lf 14027432137) (lf 3178785) (lf 88859811084653856798556166)) (node (lf 16040452267) (lf 140202833862863) (lf 3457387) (lf 16040452267))) (node (node (lf 1695879) (lf 33539064504349) (lf 1957999) (lf 15704580202)) (node (lf 2214846491) (lf 99135164195684672269221896) (lf 141304359002361) (lf 123157785346106)) (node (lf 89462576903014139050622984) (lf 53332287332425) (lf 3424567) (lf 89462576903014139050622984)) (node (lf 3691405347) (lf 9445746397716005191840) (lf 3473785) (lf 3691405347)))) (node (node (node (lf 303109) (lf 11437260579666835947558) (lf 131407143297191) (lf 1089553)) (node (lf 46732801187861) (lf 8523341883) (lf 140203773452463) (lf 15436226662)) (node (lf 10625756950164884652048) (lf 14027432139) (lf 3482023) (lf 17046683732)) (node (lf 1053937981860438178) (lf 53332555817045) (lf 3244363) (lf 1053937981860438178))) (node (node (lf 13490266249) (lf 66524279119913) (lf 61030211084331) (lf 15033475168)) (node (lf 972878685320429704) (lf 860289795624386718) (lf 140754200232120) (lf 126455112319016)) (node (lf 29140078370853) (lf 14027448523) (lf 3178773) (lf 136355146301546)) (node (lf 3288719399) (lf 1826911) (lf 3318163) (lf 3288719399))) (node (node (lf 1679533) (lf 11584834534455804051498) (lf 7315742797) (lf 12214919222)) (node (lf 6241394717) (lf 5704818755) (lf 139104060407996) (lf 102266795671606)) (node (lf 100617059377319) (lf 51133264076821) (lf 3457321) (lf 100617059377319)) (node (lf 1450033) (lf 1843297) (lf 3482023) (lf 1450033))) (node (node (lf 927837191354318982) (lf 8389107765) (lf 69826438324271) (lf 17046683655)) (node (lf 4228112411) (lf 972891882211819656) (lf 141304358969569) (lf 138550948364346)) (node (lf 828759099802173576) (lf 15101272265) (lf 3440955) (lf 828759099802173576)) (node (lf 1482805) (lf 843875) (lf 3219847) (lf 1482805)))) (node (node (node (lf 1351813) (lf 104465954168982) (lf 130857387475110) (lf 12080021509)) (node (lf 1237015) (lf 8523341871) (lf 17248919729) (lf 16644186232)) (node (lf 1335331) (lf 14027432133) (lf 3260681) (lf 16643981402)) (node (lf 7315267629) (lf 68725718605909) (lf 3211601) (lf 7315267629))) (node (node (lf 630801) (lf 136901614297269) (lf 13355938164705535475786) (lf 15704563818)) (node (lf 50031738740763) (lf 4228325409) (lf 208915598770268) (lf 139649252048936)) (node (lf 774711505958748292) (lf 14966972615) (lf 3211543) (lf 139654620758136)) (node (lf 7449468967) (lf 69825498701903) (lf 3490145) (lf 7449468967))) (node (node (lf 647185) (lf 104466222637226) (lf 16980484331) (lf 1106004)) (node (lf 12684861595) (lf 13691822212) (lf 210015244501054) (lf 123157516910646)) (node (lf 127005338427555) (lf 1531274456545656852) (lf 3211569) (lf 127005338427555)) (node (lf 11879702697) (lf 12986944728738600517712) (lf 3473779) (lf 11879702697))) (node (node (lf 663569) (lf 103916399665325) (lf 16040943847) (lf 12080021521)) (node (lf 10805829783) (lf 58829979639883) (lf 17249050849) (lf 123158724870216)) (node (lf 58827831877675) (lf 1777865) (lf 3350935) (lf 58827831877675)) (node (lf 11363464596172608782372) (lf 7181492323) (lf 3441021) (lf 11363464596172608782372))))) (node (node (node (node (lf 9518817198302440767492) (lf 103915996881045) (lf 892997) (lf 3408255)) (node (lf 1543675923) (lf 139100905971885) (lf 17114718415) (lf 13422960712)) (node (lf 14966579355) (lf 1679437) (lf 3195139) (lf 139651399532616)) (node (lf 102815948431523) (lf 16711885001) (lf 3522881) (lf 102815948431523))) (node (node (lf 319495) (lf 3825655861) (lf 8121016393) (lf 12483338298)) (node (lf 1499287) (lf 105015911309487) (lf 140753327751344) (lf 98967321215016)) (node (lf 6644129827) (lf 5436465227) (lf 3293453) (lf 136354475212896)) (node (lf 11611234469) (lf 68725987057741) (lf 3424597) (lf 11611234469))) (node (node (lf 1417361) (lf 136901614280873) (lf 130307900137643) (lf 17046741118)) (node (lf 10604478619) (lf 1441184869865881632) (lf 141304224653533) (lf 12080332852)) (node (lf 56628540137507) (lf 53331750395977) (lf 3244315) (lf 56628540137507)) (node (lf 16040468655) (lf 15101321423) (lf 3359083) (lf 16040468655))) (node (node (lf 1695889) (lf 4094124085) (lf 16980484301) (lf 15435874311)) (node (lf 14832345237) (lf 15503794375) (lf 140754602934462) (lf 139650191573046)) (node (lf 26940786663461) (lf 14966907031) (lf 3522869) (lf 26940786663461)) (node (lf 3557187619) (lf 141302345474265) (lf 3408249) (lf 3557187619)))) (node (node (node (lf 1089541) (lf 103366241058964) (lf 1892455) (lf 1105925)) (node (lf 3422773267) (lf 1564735) (lf 131407411994799) (lf 15033171985)) (node (lf 1318945) (lf 6241755205) (lf 3350935) (lf 15704342612)) (node (lf 129205167055019) (lf 12765570287955624935450) (lf 3457353) (lf 129205167055019))) (node (node (lf 1368199) (lf 66524279136297) (lf 598057) (lf 737285)) (node (lf 972865490509791368) (lf 140200551866527) (lf 206716306915384) (lf 11274977320)) (node (lf 93469629776035) (lf 7449731147) (lf 3260687) (lf 136354877866086)) (node (lf 15906349229) (lf 139103322218653) (lf 3440987) (lf 15906349229))) (node (node (lf 1679493) (lf 1531963) (lf 130857655943338) (lf 12080021511)) (node (lf 4093878299) (lf 6644392003) (lf 140754468831420) (lf 136351522422836)) (node (lf 96218610196643) (lf 15101206733) (lf 3211553) (lf 96218610196643)) (node (lf 12819226791) (lf 140202833862815) (lf 3285391) (lf 12819226791))) (node (node (lf 1433759) (lf 68723570860085) (lf 69826438324327) (lf 16643981319)) (node (lf 2214846487) (lf 972891882211819716) (lf 17249067261) (lf 126456320278586)) (node (lf 828759099802173604) (lf 66526963769429) (lf 3522871) (lf 828759099802173604)) (node (lf 3691405331) (lf 9445746397716005126304) (lf 3506553) (lf 3691405331)))) (node (node (node (lf 565253) (lf 11437260579666835947542) (lf 15973802182) (lf 1187973)) (node (lf 10182836931262867980292) (lf 4228309039) (lf 9372022478413690945710) (lf 15704342545)) (node (lf 15100813471) (lf 13758980293) (lf 3514795) (lf 15033172058)) (node (lf 3288703019) (lf 68725987057755) (lf 3260747) (lf 3288703019))) (node (node (lf 7379454313395251101828) (lf 8120639529) (lf 59930565173323) (lf 15435874309)) (node (lf 972878685320413320) (lf 1144019321196232862) (lf 16711876792) (lf 128654135607336)) (node (lf 3557105701) (lf 14966989007) (lf 3227925) (lf 138554169589866)) (node (lf 4228259887) (lf 53332690034767) (lf 3375457) (lf 4228259887))) (node (node (lf 918828892453732484) (lf 11584834534455804051482) (lf 7315742765) (lf 12483354682)) (node (lf 4093878293) (lf 46734412161093) (lf 2089087) (lf 109963377180726)) (node (lf 127005338443943) (lf 1531274456747122756) (lf 3195179) (lf 127005338443943)) (node (lf 3288719401) (lf 53332690051105) (lf 3359091) (lf 3288719401))) (node (node (lf 139273) (lf 8389107757) (lf 69826438291535) (lf 17046757502)) (node (lf 6375596059) (lf 972891882211803272) (lf 17249067233) (lf 139650460008506)) (node (lf 828759099802157192) (lf 16711950553) (lf 3506491) (lf 828759099802157192)) (node (lf 31339638579221) (lf 876643) (lf 3375485) (lf 31339638579221)))) (node (node (node (lf 1613957) (lf 101167352037526) (lf 130857387475110) (lf 12080685108)) (node (lf 30238650327059) (lf 8523341855) (lf 140753462198480) (lf 16912449553)) (node (lf 2885984291) (lf 15906513101) (lf 3178765) (lf 16912449626)) (node (lf 4094009381) (lf 51133398294557) (lf 3244369) (lf 4094009381))) (node (node (lf 368669) (lf 12416639145) (lf 13355938164705535475754) (lf 16643981317)) (node (lf 50031738707987) (lf 4228259873) (lf 208915598770236) (lf 100067638165556)) (node (lf 810742502000967812) (lf 16040714439) (lf 3227927) (lf 139654889193596)) (node (lf 7449600047) (lf 69825498701855) (lf 3514795) (lf 7449600047))) (node (node (lf 385055) (lf 104466222637210) (lf 15906726093) (lf 737287)) (node (lf 14832345243) (lf 12027628456416746422278) (lf 1720444884026638398) (lf 126456051843126)) (node (lf 127005875298467) (lf 12544200349672429617172) (lf 3375413) (lf 127005875298467)) (node (lf 11879686313) (lf 12986944728738600517664) (lf 3506547) (lf 11879686313))) (node (node (lf 1187977) (lf 103916399665309) (lf 17114718443) (lf 12080783412)) (node (lf 12819112095) (lf 58829979607107) (lf 17249018081) (lf 126457259802696)) (node (lf 58827831894059) (lf 2040025) (lf 3375425) (lf 58827831894059)) (node (lf 11363464596172608782356) (lf 7181459523) (lf 3506557) (lf 11363464596172608782356))))) (node (node (node (node (lf 1335429) (lf 103366442524836) (lf 892965) (lf 3441023)) (node (lf 1812111379) (lf 139100905971869) (lf 17114718383) (lf 1187924)) (node (lf 12819095703) (lf 5167996997) (lf 3219847) (lf 737364)) (node (lf 129204227498147) (lf 52233044189211) (lf 3547567) (lf 129204227498147))) (node (node (lf 581639) (lf 66524279136309) (lf 8121016361) (lf 13422862408)) (node (lf 12282224791) (lf 105015911309471) (lf 811059) (lf 100066832859176)) (node (lf 11208532131) (lf 6376005711) (lf 3162383) (lf 138553498501216)) (node (lf 12684992683) (lf 68725987057693) (lf 3490133) (lf 12684992683))) (node (node (lf 1679505) (lf 16711622837) (lf 130857723322570) (lf 1105937)) (node (lf 1286173) (lf 5033730115) (lf 141304224653501) (lf 123157382692916)) (node (lf 56628540203047) (lf 12396576851988690042896) (lf 3277083) (lf 56628540203047)) (node (lf 11745452199) (lf 17114603743) (lf 3391851) (lf 11745452199))) (node (node (lf 1302663) (lf 8389107771) (lf 16980484269) (lf 15436144742)) (node (lf 14832607389) (lf 15503843527) (lf 1153061708313116862) (lf 109963645616186)) (node (lf 3288670247) (lf 122060287819926) (lf 3359031) (lf 3288670247)) (node (lf 3557187603) (lf 9445746397716005191888) (lf 3424633) (lf 3557187603)))) (node (node (node (lf 73733) (lf 1499191) (lf 7449927719) (lf 1089543)) (node (lf 1220629) (lf 4228341815) (lf 140203773485263) (lf 15033573472)) (node (lf 6509830175) (lf 7315497029) (lf 3416479) (lf 16643981396)) (node (lf 129205167022243) (lf 1558296054712582170) (lf 3162443) (lf 129205167022243))) (node (node (lf 1630343) (lf 3825639465) (lf 1925227) (lf 1089626)) (node (lf 972878685320429716) (lf 140200551833775) (lf 17181909208) (lf 11275026472)) (node (lf 1351717) (lf 6375989319) (lf 3293455) (lf 138553901154406)) (node (lf 1433647) (lf 123160135041180) (lf 3490139) (lf 1433647))) (node (node (lf 1417373) (lf 34638576115739) (lf 1941613) (lf 12080701492)) (node (lf 2214830101) (lf 1613893) (lf 140754468700348) (lf 138550545711156)) (node (lf 100616656707747) (lf 15101206729) (lf 3162407) (lf 100616656707747)) (node (lf 16040452263) (lf 17114587343) (lf 3309935) (lf 16040452263))) (node (node (lf 1695903) (lf 4094074925) (lf 61030076833871) (lf 16644104312)) (node (lf 4228128799) (lf 7969930299079227113608) (lf 141304359002337) (lf 128655343566906)) (node (lf 792726454291169416) (lf 66526426865737) (lf 3359035) (lf 792726454291169416)) (node (lf 3959840803) (lf 9445746397715736690848) (lf 3539321) (lf 3959840803)))) (node (node (node (lf 1122437) (lf 11437260579666835849238) (lf 15973802150) (lf 11274616837)) (node (lf 12147990677) (lf 4228309023) (lf 17248936113) (lf 15704662122)) (node (lf 15100813469) (lf 14832738507) (lf 3547567) (lf 15435874394)) (node (lf 3020251173) (lf 53332555816989) (lf 3342667) (lf 3020251173))) (node (node (lf 237585) (lf 101717107974313) (lf 59930565173291) (lf 15436128358)) (node (lf 1269787) (lf 1144019320927797406) (lf 140754200232120) (lf 136350717116456)) (node (lf 3557138469) (lf 13893198023) (lf 3277077) (lf 139653681234026)) (node (lf 7449485359) (lf 69825498701915) (lf 3408225) (lf 7449485359))) (node (node (lf 253969) (lf 11584834534455803985946) (lf 8389501005) (lf 13422362631)) (node (lf 85837127663781805736280084) (lf 5704851525) (lf 210015244632158) (lf 12214501430)) (node (lf 127005875314855) (lf 1531274456747122708) (lf 3260715) (lf 127005875314855)) (node (lf 11215841098488869093392) (lf 53332690018337) (lf 3391859) (lf 11215841098488869093392))) (node (node (lf 270353) (lf 8389107741) (lf 69826438291503) (lf 11274616849)) (node (lf 6375596055) (lf 1663051) (lf 17249050873) (lf 13422461000)) (node (lf 1400875) (lf 1843417) (lf 3522875) (lf 1400875)) (node (lf 33538661834773) (lf 811075) (lf 3391869) (lf 33538661834773)))) (node (node (node (lf 1105927) (lf 855785096552431766) (lf 991335) (lf 12214255621)) (node (lf 1252017190627065862) (lf 69823216705591) (lf 140753462198448) (lf 16912621692)) (node (lf 2886000675) (lf 14832738501) (lf 3195149) (lf 17046683738)) (node (lf 7315234853) (lf 53332555767885) (lf 3342673) (lf 7315234853))) (node (node (lf 630829) (lf 136901614297257) (lf 13355929156955920744490) (lf 16644087928)) (node (lf 10404224882845128286226) (lf 1441185969646010416) (lf 208915598639164) (lf 102266661453876)) (node (lf 1368103) (lf 16040845519) (lf 3277079) (lf 1368103)) (node (lf 11879702699) (lf 69825364451407) (lf 3375461) (lf 11879702699))) (node (node (lf 9961593105864873607174) (lf 103366643761306) (lf 15906726061) (lf 1106010)) (node (lf 10805813397) (lf 12027736546106338197510) (lf 141304358756543) (lf 128655075131446)) (node (lf 6715398561535624495238) (lf 1827033) (lf 3391797) (lf 6715398561535624495238)) (node (lf 797232803100295312) (lf 12986944728738600452128) (lf 3539315) (lf 797232803100295312))) (node (node (lf 1319057) (lf 139100906021045) (lf 17114718439) (lf 12215001142)) (node (lf 14966595743) (lf 12175256455500821782594) (lf 1157564759124410592) (lf 128656283091016)) (node (lf 58827831861283) (lf 136904298930377) (lf 3408193) (lf 58827831861283)) (node (lf 11363446580124630417428) (lf 7181459491) (lf 3539325) (lf 11363446580124630417428))))) (node (node (node (node (lf 1335431) (lf 103366442524820) (lf 7315431461) (lf 3506559)) (node (lf 3422724115) (lf 851282596235411612) (lf 140203773485287) (lf 737297)) (node (lf 14966579351) (lf 7315497035) (lf 3227907) (lf 15033172052)) (node (lf 102816082649251) (lf 1558297154291458122) (lf 3227975) (lf 102816082649251))) (node (node (lf 1122439) (lf 3825655849) (lf 991305) (lf 688133)) (node (lf 12416458903) (lf 140200551866551) (lf 24831082546) (lf 102265856147496)) (node (lf 11476967587) (lf 7449747535) (lf 3211535) (lf 139653010145376)) (node (lf 12685025453) (lf 68725718556701) (lf 3359067) (lf 12685025453))) (node (node (lf 1286277) (lf 16711622825) (lf 130857723322538) (lf 11274616839)) (node (lf 2214830107) (lf 6644342851) (lf 139104127525053) (lf 126455917625396)) (node (lf 88858040197222780681601030) (lf 15101206735) (lf 3391773) (lf 88858040197222780681601030)) (node (lf 12819226795) (lf 15101321375) (lf 3441003) (lf 12819226795))) (node (node (lf 1433735) (lf 33539064504365) (lf 1135037413930401964) (lf 15704342535)) (node (lf 1302559) (lf 5436416069) (lf 140203706269886) (lf 12482936890)) (node (lf 3288670245) (lf 1777753) (lf 3408183) (lf 3288670245)) (node (lf 3959873587) (lf 8302034753247350751392) (lf 3449251) (lf 3959873587)))) (node (node (node (lf 172037) (lf 93694038668630720082395158) (lf 13208364209366475784230) (lf 1106053)) (node (lf 46732801122323) (lf 4228341791) (lf 140203773452495) (lf 15435874321)) (node (lf 6509830173) (lf 7315628109) (lf 3449251) (lf 16912449620)) (node (lf 837765199746654370) (lf 1810525) (lf 3195211) (lf 837765199746654370))) (node (node (lf 9740061023700435124228) (lf 8120639541) (lf 61030211084363) (lf 15033171973)) (node (lf 972878684649324680) (lf 140200551833759) (lf 17181909176) (lf 123156577386536)) (node (lf 3557072931) (lf 7449862223) (lf 3326223) (lf 139653412798566)) (node (lf 3288719403) (lf 138553297830044) (lf 3277151) (lf 3288719403))) (node (node (lf 1679517) (lf 32439015923739) (lf 8389501035) (lf 12214255623)) (node (lf 4093911069) (lf 46734412128323) (lf 1153060608667254972) (lf 139650057355316)) (node (lf 127004935774371) (lf 8265082710607389065360) (lf 3227943) (lf 127004935774371)) (node (lf 16040583343) (lf 17114587295) (lf 3342703) (lf 16040583343))) (node (node (lf 1695919) (lf 4094074909) (lf 69826438324303) (lf 16912539772)) (node (lf 6375612447) (lf 972888033719779464) (lf 17249067257) (lf 136351925076026)) (node (lf 828755251310133384) (lf 66526963769417) (lf 3391803) (lf 828755251310133384)) (node (lf 3959840787) (lf 9445746396616225063072) (lf 3187075) (lf 3959840787)))) (node (node (node (lf 1220741) (lf 104465954168998) (lf 15503769766) (lf 11275378728)) (node (lf 98966516703364) (lf 8523341879) (lf 17248919761) (lf 16643981329)) (node (lf 1008894837821505680) (lf 15906480331) (lf 3383707) (lf 15704342618)) (node (lf 3288703013) (lf 51133398294605) (lf 3178833) (lf 3288703013))) (node (node (lf 368657) (lf 12416639157) (lf 61030076801067) (lf 15704342533)) (node (lf 50031738724379) (lf 4228358177) (lf 2072701) (lf 138549740404776)) (node (lf 99517145063587) (lf 16040714443) (lf 3326229) (lf 138555109113976)) (node (lf 7449468971) (lf 53332690034719) (lf 3440993) (lf 7449468971))) (node (node (lf 385041) (lf 11584834533905444192282) (lf 8389500973) (lf 13422878792)) (node (lf 10537361557) (lf 5704884293) (lf 210015244632126) (lf 12214550582)) (node (lf 100617059360931) (lf 1531272257522401300) (lf 3309867) (lf 100617059360931)) (node (lf 11879702701) (lf 53332555800609) (lf 3424627) (lf 11879702701))) (node (node (lf 401425) (lf 95509714816837451367415836) (lf 13503516619794991923246) (lf 11275477032)) (node (lf 10805829787) (lf 58829979623499) (lf 141304224751841) (lf 13422510152)) (node (lf 58827026571307) (lf 16711885001) (lf 3277117) (lf 58827026571307)) (node (lf 29140480991253) (lf 811043) (lf 3416479) (lf 29140480991253)))) (node (node (node (lf 73735) (lf 104465886920854) (lf 843849) (lf 12214902838)) (node (lf 12282224791) (lf 69823216672815) (lf 130857723101360) (lf 17046683665)) (node (lf 6644097059) (lf 15906480325) (lf 3244301) (lf 126458870415456)) (node (lf 7315365933) (lf 68725987057749) (lf 3375445) (lf 7315365933))) (node (node (lf 9887797121271134814212) (lf 16711622839) (lf 13355938164155175485482) (lf 16912523388)) (node (lf 10404368998033204142098) (lf 1441185969646010400) (lf 1711436585126035516) (lf 109963242962996)) (node (lf 56628540153895) (lf 8781650092566125297862) (lf 3162395) (lf 56628540153895)) (node (lf 11879702695) (lf 69825364451359) (lf 3424613) (lf 11879702695))) (node (node (lf 1302673) (lf 104466155389082) (lf 139104127639757) (lf 15033171975)) (node (lf 12684894365) (lf 13893181639) (lf 140754603065566) (lf 136351656640566)) (node (lf 8486285992611741450374) (lf 14967054535) (lf 3424565) (lf 8486285992611741450374)) (node (lf 3691421747) (lf 12986944728738332016672) (lf 3252619) (lf 3691421747))) (node (node (lf 1450129) (lf 139100906021037) (lf 16040911055) (lf 12483436602)) (node (lf 10671579287) (lf 12175328513094859710530) (lf 3162371) (lf 136352864600136)) (node (lf 10994520702001000833058) (lf 15101272265) (lf 3440961) (lf 10994520702001000833058)) (node (lf 11363464594523139899412) (lf 811045) (lf 3359103) (lf 11363464594523139899412))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x814114822f0d75 0x8cc352473d8442 0xb8c0aa84168e7f 0x1d0e0a784168e83) (w 0x1723a2c50f0bf1 0x17c429347478a4e 0x1d26001805d0a06 0x1be23a5c143028a)) (q (w 0x9c425d474d85aa 0x118422f80528e9f 0x16342f7859688bf 0x1d46300856488c3) (w 0xfc27f85ef0a35 0xa3aac0030ea7 0x141428e44ff89fe 0x14762938505807e))) (q (q (w 0x112c0d5831700a5 0x4d43a941ab888e 0x1d3438345278006 0xaac1e784e68e9b) (w 0x1d5e04683548ea7 0x1d6624184eb09bd 0x10fa3adc3170991 0x13bc26f475d87e6)) (q (w 0x1d860e780708ebf 0x17cc2e1c6010b85 0x1d9623c844a8ec7 0x5fa19dc33b0ec1) (w 0xc543ad41af835e 0x78413581f88eb7 0x15562e585548ec3 0xdcc3b3c4fb0959)))) (q (q (q (w 0x1dae23e84a08ed3 0x105a2c3c5df0b0d 0x145c2b6476d85c6 0x153e2ef854e8adb) (w 0x17843b7c6010bfd 0x1dce12184b28ee3 0x15823bac5f70b41 0x16922b0c5a50b76)) (q (w 0x8d410d45138a26 0x1dde3b884aa8b4b 0x14343bcc5e30955 0x14542b145a18b42) (w 0x1dee23484148ac7 0x1df61b8834d07d9 0x12b23bfc3b509b1 0x3c1ab478186ee))) (q (q (w 0x8e425947838026 0x1e1e2fb85f48f0b 0x11f427047898bc6 0xd6e1cf835a8f17) (w 0x129c2ad86010ba5 0x144628885508f1b 0x96a2a8c2650979 0x17fc26c478f84fa)) (q (w 0x15023c8c55b0a2e 0xcbc26b45418be2 0x17bc29f479389b2 0x143e28785e48a7f) (w 0x17962b286010af5 0xd92207c46b081d 0x1194029479585c6 0x15762fb855c8f2f))))) (q (q (q (q (w 0x136a193c32709a9 0x1c23ccc3bd08de 0x5542d2479b8396 0x1e7e17184128f3b) (w 0xf343d0c48f09bd 0x1e960aa84148f47 0x157a3d3c7450b45 0x118c3cb47458e8a)) (q (w 0x1eae1b384ac8f53 0x12823d6c47309a9 0x145c2ff84d508d2 0x174285852e8f5f) (w 0x4c007835a8a17 0x14be17182f086b7 0x12ca193c325064d 0x1ece12287b186f6))) (q (q (w 0x13623dac3670965 0x11ec3af47b7852e 0x1eee3b785f28f73 0x91425747bd8972) (w 0x1f0609e84148f7f 0x18da3e1c29709ad 0x11f420a47c5889e 0x1f260ad821a8f8f)) (q (w 0x162a3e5c47f0825 0x53410d458b8ba2 0x52e0a5816e8f9b 0xbc23e7c2290955) (w 0xc843cb47d1869a 0x174c253479781c2 0x1f4e2f985d38a2e 0x1f5620f84210d51)))) (q (q (q (w 0x1f5437d842b0d61 0x1f5e21586828fab 0x1a423ecc42b0e05 0xdcc1f647db88fa) (w 0xdce03e80810d1a 0xb623eec4810941 0xb943e547df863a 0x1d6e3ad83008fc3)) (q (w 0x1f8e24081590829 0x1cc23f2c15502e1 0xfc41f9872b08f2 0xc4e18982d88fcf) (w 0x1d522c6c5ef0b19 0x2dc05d82fb05ee 0x5e40be8389070e 0x14b42d885cc82fb))) (q (q (w 0x12f22e6c05d08ee 0x113c25c47e984e2 0x13fe28084fe8fd7 0x1406213837f0d05) (w 0x1fc25147ed8d32 0x146c01f47ef8102 0x1fc275876a8a37 0x98c0fc47f18102)) (q (w 0xafa3f9c22f03c2 0xe0c34147f584c6 0x107420f86990fef 0x10ec18382fc8ff3) (w 0x77c10942fd887e 0x1fc4233849e860f 0x1fc022804308fa 0x147402e47f18102)))))) (q (q (q (q (q (w 0x140e2f885028a3b 0x128423384c504b1 0x79c234867f093e 0xad414b821109ae) (w 0x178428b85650bfe 0x17c02280430956 0xd9c040807f00c2 0x1fc435082210cfa)) (q (w 0x53c0aa819102e6 0x184021816d027a 0x1a44096807f00f6 0xb5434244c58ff2) (w 0x5ca2b2c3770d06 0x1ec2628699048e 0x128a096c12d00fe 0x113c25d44c589ea))) (q (q (w 0x19dc21587f68fe3 0x10a434c47f7825a 0x4b433b87f70ff3 0x1fde0b182bc825b) (w 0x5ca3fdc2210955 0x1ff603f807b047a 0x160a3ffc1e70425 0x131434e45158a2a)) (q (w 0x20403f844d089e 0x160e27584c8898b 0x1dfa400c4eb0995 0x56c20b48038522) (w 0x201e0ad841a900b 0x1f92404c243095d 0x202e03f807b047a 0xd4a406c469093d)))) (q (q (q (w 0x98425e480f85aa 0x1ec11080b09023 0x1041d7481380fa 0x16841aa4815808a) (w 0x181c28983528b43 0x15a62f38568902f 0xbc240cc3770965 0x20403d82e306ee)) (q (w 0x1ec1bc82f09037 0x1a0c34882e30102 0x102240ec427083a 0x1314256812d0aca) (w 0x1a6427a83f3085a 0x17fc28b85bd103a 0x1fc27a84a0898b 0x130c24f45178102))) (q (q (w 0x130e040807f0942 0x1a8426284d508d2 0x96c33f44c58d2a 0x13d420e86988acb) (w 0x130c23c84a30d22 0x131422c808100fe 0xeb2261c8150762 0x11402084c3078a)) (q (w 0x13160ef81f88987 0x2c22ffc13303f1 0x1ec0518815847e 0x1e1c2da481f80fa) (w 0x12e43dd84d49043 0x20963dd84bc9047 0x4cc2fe856303f1 0x17d43f44827897a))))) (q (q (q (q (w 0x20a62f1850d8a1a 0x10ea415c26b0979 0x16ec2dc47638ec6 0x20b620f86908b73) (w 0x20be02080450759 0x108e25084230fb5 0x135a294c52900b9 0xdcc3f647db8522)) (q (w 0x130c41783d107c6 0x19dc120867a86e7 0x1fb627c83ec87c7 0x159614582910ac9) (w 0x1052417c46909ad 0x14bc3484831829e 0x11f426f48338d06 0x1fb41d7483589d6))) (q (q (w 0x1040228373075a 0x116261808100fa 0x15aa1b9c0a30cf9 0x15a410943af8b0a) (w 0x108433b456b8bf2 0x1fa4111856a8fdb 0x1794109456b83be 0x179c2df45e5857e)) (q (w 0x20de27a84ac8b7f 0x104a2d1c5e70b45 0xa9c10f483988f2 0x20f60f081f89077) (w 0x1ca2292c5ef0a49 0x1b4241fc3f107e6 0x12b2420c1e103be 0x2116277884386f6)))) (q (q (q (w 0x203a423c247095d 0x13bc256484986d2 0x76424284a09097 0x121415484e0909b) (w 0x1e6e015879a909f 0x8422eac5d5094d 0x89c428c1e7051a 0xc6e18d834e90a7)) (q (w 0x14a42ac2650dd9 0xf6a1d4c3a90756 0x16dc1d284bd019e 0x56c10f40cf8bf2) (w 0x79c14e8252874b 0x21660aa821690af 0x97c12c80d90355 0x216e20e87088357))) (q (q (w 0x12ea42ec46b09a9 0x12e22fac5f70bea 0x64412c485f8726 0x218e094825890c3) (w 0x962432c0d7012d 0x6c410848678316 0x140c00141b18366 0x140e1c987048367)) (q (w 0x148e01f85b10a45 0xa84434c3bb09b1 0x6ec0dc821090d7 0x21b61e284e28373) (w 0x14a292c52500b9 0x1332437c45b08ba 0x178a3cbc4cb0f2e 0xc40b845f58bea))))))) (q (q (q (q (q (q (w 0x21ce21386f490e3 0x157a2e2c5f70b89 0x21d60fc855f8bce 0x12aa43bc0310165) (w 0x12aa43cc5f90a1e 0xdc417545f58bea 0x17442e4487b85c6 0x174601882f08b93)) (q (w 0x106a43ec3810969 0x144144487f85ca 0xc4e00d83129103 0x4e2432c01710c9) (w 0x6409d41398032 0xb6600d82d88277 0x45a0afc02b02bd 0xac0ae411780fa))) (q (q (w 0xcee016833a82bb 0x7720d7c193035d 0x5c04b41dd80fe 0xd3e040834e812f) (w 0x1f7a019c0270065 0xdec40f47df8036 0xc6e040831a903f 0xd12049c00f0125)) (q (w 0x34017434580f2 0xbe01282dc801b 0x51a012c02505b5 0x8c0a441478046) (w 0x44603a81108293 0x2720eac07703a9 0xfe4207409d8042 0xb7603e879685b7)))) (q (q (q (w 0xa011c0230e95 0x1424001440f8a0e 0x141e290803e8007 0x17201fc51f007d) (w 0x14b402e45098a56 0x3562a380d480bb 0x129a28fc5d9094d 0x176c25345218bae)) (q (w 0x129e2ee84a68a57 0x15d2296c5bb0b59 0x18042d345478b0a 0x15be2fb856e8aeb) (w 0x3522c2c5f70b51 0x17dc2ea40d58bee 0x14862f385208b4f 0x154a2a6c5ef0a99))) (q (q (w 0x17c42c745538be2 0x14ce2ef85328b1f 0x103a29dc5df0a75 0x172c28c440f8bbe) (w 0x16262e585888a33 0xa2c9c5cb0b25 0x172c28340038b96 0x14262e585088a0f)) (q (w 0x14da02ec5b100b9 0xa400445378af2 0x1a603480088053 0x222bcc60b0011) (w 0x9c004401d803a 0xae0158008804f 0x22016c02d0011 0x19c004406580ca))))) (q (q (q (q (w 0x16a6322800880cf 0x222d6c65d0011 0x192400445b18ca6 0x172e33280088b77) (w 0x222eac64d0011 0x19a400445d78cae 0x176e33980088bb3 0x222eec66d0011)) (q (w 0x19bc00445df8cc2 0x17be32880088bcf 0x1c2004c6590011 0x183c0384007800e) (w 0x1cc00f800c80e3 0x7e00a8032801b 0x72019c00b0af1 0x54013401d8c1a))) (q (q (w 0x15e630885a8804f 0x16b2038c61300e1 0x188c2d845a98c5a 0x16c630b85ba8b5b) (w 0x17522ddc6350b95 0x18942eb45cb8c36 0x175e31c85d88bab 0x17722ecc6430bb5)) (q (w 0x18c42ef45db8c7a 0x177e31f85e68bbb 0x222f3c61f0bdd 0x8b42ff40098c52) (w 0x4cc3b045ef83c2 0x17de11f86ba8be3 0x7a2ffc1a1088d 0xa7426c401f80f6)))) (q (q (q (w 0x18063db86d0853b 0x1cd2305c2650fe1 0xa4426c460f889e 0x1ae2300c6010c27) (w 0xe4c38e462d8852 0x113c36e46398e4e 0x6ae0c681aa8c7f 0x191614682650579)) (q (w 0x192639183930e31 0x17ba326c1e70421 0x89435245ef84c6 0x8c435d46518d46) (w 0x1a8a115c6510456 0x17ba328c233045e 0x1ce2329c2910f22 0x103c2c846578c5a))) (q (q (w 0x1084395459185fe 0xe7416b83528cb3 0x99c27f851b0cbb 0xfd41fb8091011e) (w 0x15742d381fd107a 0x17ba133c1e10eea 0x19860f084a70ac6 0xa74332c5a70c05)) (q (w 0x14ee29d85288cd3 0x1c8a336c40f0a85 0x19ce357866f8852 0x169a38ec4290e31) (w 0x14c4049474b83c2 0x10a4358453189fe 0x1e5e21486ca8f23 0x1c2d448838d46)))))) (q (q (q (q (q (w 0x116426446898d12 0x221e05d8754910b 0x1cba444c23f0961 0x180c26a488b8842) (w 0x22361fc846b0b4e 0x15c42d5817d04a1 0x223e2dc83d882fb 0x12aa448c0a30431)) (q (w 0xd0c1ec48938462 0x1a3c331851c912b 0x8fc10986a4912f 0x14e4258809d0442) (w 0x48c16581b306f6 0x9441c380bb0172 0x14842b7858504a6 0x136430286030ad2))) (q (q (w 0x18540f0829104c6 0x1aac1c883b50c8e 0x28c05644b18d5a 0x8ac08586a906f2) (w 0xf6c04682e70442 0xd541a984ab07b2 0x181c2d1850f0b72 0x1ad4401836b0c0a)) (q (w 0x1ab41c883b50962 0xe4440740ad8d56 0x12c61ce88948457 0x1c6430ac3b50ca5) (w 0x185438d46539086 0x203e21480ac8c2b 0x22561d0839d0a09 0x2b6056880f0ca5)))) (q (q (q (w 0x12ac2f1813304cd 0x210c39c823106d6 0x19c434f86b90e22 0x19ba056c0ad0c82) (w 0x2b605686af1086 0xb5c05d83230b21 0xfcc1c4838707b2 0x16e41a983f507ee)) (q (w 0x181c2d185210b0a 0x184c1c886050c06 0x8c61da864b0c32 0x13fc133c5970689) (w 0xb4416b82d50646 0x16e41a9838707b2 0x180c30385a30b0a 0x7bc0f683910c0a))) (q (q (w 0x192c30c82310c26 0x1b0436286c3076a 0x1b3c35187970f56 0x117c26540ad815a) (w 0x164621486aa8463 0x190635b84290e6d 0x9a4329c09103f5 0xfec290426983c2)) (q (w 0xb54047835687f7 0xaf40b3883c86af 0x182428a829104c6 0x12aa0b3c6050abe) (w 0xc9c1ec466f86d6 0x6e429d809c8f2f 0xb3c1a9453b8426 0x1eae04785a0859f))))) (q (q (q (q (w 0x1aa2407c3f30e61 0xa343714899884e 0x157409987f29137 0x4a40c7489d8bc6) (w 0x14942a48110831f 0x6dc19780c7818e 0x135c26c82bf01e6 0x1dbc2be825304a2)) (q (w 0x7842ad855d0ada 0x17bc11682630522 0x1526357868b0cbe 0xd523cbc3b90f2d) (w 0x23c0ff489f811e 0x60401d8131017e 0x94c1288123086e 0x17cc2af85210ada))) (q (q (w 0x19aa01dc1e10bf2 0x10a434b40bf8852 0x4c605180ae8247 0x176a0ffc46b0e55) (w 0x1c2d84437800e 0x20ac3dd84d89143 0x2ca451c393076a 0xa4445140e181c2)) (q (w 0xe7c28148a58d5a 0x19ec00385ca8a07 0xd3e188834e8b97 0x224e1b5889d1125) (w 0x141244ec26304a5 0x194425548a7861e 0x1c1444987189153 0x224e30983b50d5a)))) (q (q (q (w 0x19ca455c4290d5d 0x103410848939126 0x22be17a8444915b 0x10a4355836b1151) (w 0x1ad2454c6050a1e 0x8b444988a902ce 0x19cc44988a90d6a 0x16ce2ba85b282cf)) (q (w 0x2052339c23f1031 0x1c6a40ac0a306f6 0x13d430a4893876a 0x1ada30ac167015a) (w 0x1854056816709ea 0x2c406e811682cf 0x1d140fd4615815e 0x22c63a2882a9153))) (q (q (w 0x14242ab85450075 0x15b412881b700ba 0x1c1201dc1e10be6 0x1a1c01d405d9146) (w 0x1e4c26b80f30cb6 0x15b43b7825309b2 0x1741cf882b0be6 0x9ac0f082911146)) (q (w 0xee0b388a502ce 0x152202ec55f03f5 0x13d432b803b8076 0x59e01d80ad0e76) (w 0x158c2fe86391055 0xf720dbc6b90be2 0x8b40db45499042 0xee01d86b902ce)))))))) (q (q (q (q (q (q (q (w 0x2b436684f51106 0xe7c36040ad8076 0x136430187870aa2 0x1b0a0b3c2910d8a) (w 0x1b140568167076a 0xd4a01dc03b0d9e 0x141416980ad872e 0x14243a385af0782)) (q (w 0x6de1fc85a682cf 0xf0603e808107d9 0xfba1f6c3f30ba5 0xf0403e80810986) (w 0xe0427b84ac8783 0x130e289852a87df 0x13de2f98575070d 0x46e08d81950301))) (q (q (w 0x6060fd83510955 0x10520cac3bd09a9 0xef43d6450988f2 0x14ae00380288a27) (w 0x15860fd856106a9 0x16be1fb81e30b4d 0x1772293c12f0a4d 0x9622eec68d000e)) (q (w 0x69412f45f1854e 0x36c12e463984b6 0x20861d784a68f5b 0xa1402948838426) (w 0x13423348a38506 0x3f408b4467809e 0xb5c168875481fb 0x2bc07c81168eab)))) (q (q (q (w 0xe0425648a58166 0x5c00a81309167 0xfd41fb84fe8263 0x5c00a88a487eb) (w 0x2642f243f7808e 0x5405980af0216 0xf243ac45e5802e 0x22de1a682f2916b)) (q (w 0x22e624183cd09bd 0xd4a45dc4270c49 0x10063ba85a70802 0x12e245ec4290b61) (w 0x842200c7870802 0xd9c05548bf852e 0x42c04c8017002a 0x230e0c584469183))) (q (q (w 0xa7e14f81b909ad 0x185a462c26b0be9 0x19bc2ed416d82da 0x1e263c4866e918f) (w 0x15da45dc37f1175 0x2d412d45778a0e 0x13641c4828b1193 0x21405e48cb876a)) (q (w 0x84c07a84d8919b 0x11bc29242a18542 0x2346168840e919f 0x175400d8015116d) (w 0x142ed8005084e 0x1c424681908037 0xa343fa40718392 0x5940b6448d8446))))) (q (q (q (q (w 0x74409e80150032 0x5b6137865282cb 0x142ed88bb0035 0x194e13882bc8037) (w 0x194a00dc3ef0035 0x73c15a416382c6 0x22de1b684aa8feb 0x3440da80ef0a39)) (q (w 0x135c3c9819d061e 0x7e432982bf09b2 0x15fc302874f0fd2 0x159c2b487870aba) (w 0x9c4308860d0016 0xa84041853a861f 0x1dbc0fd84d70f26 0xafc2bf857b0abe))) (q (q (w 0x84c04c80ab0216 0x5c00a8297061e 0x77c11186110c1a 0x177c13883750c3e) (w 0x15f2150c0050036 0xafc1cc830f8a1a 0x2ac08586290b52 0xdd400b8015000a)) (q (w 0x6042ed450d84e2 0x17b41f4862909e2 0x159c1d7838f0aba 0x26405382130ad6) (w 0xa8432183c50a1a 0x177c13883750bca 0x77c11180050036 0x28405540a78c3e)))) (q (q (q (w 0xdd400b80150226 0x96403884e68303 0x14145828d0b5a 0x29c038c61f0092) (w 0xa8432183c50302 0x11c0f8801b0512 0x1fdc107401b8092 0x157c2b4851503f2)) (q (w 0x77c11185f90bfa 0x18a42d8839f0fd2 0x18c430f8005048e 0x1302053c2710036) (w 0xafc3e783d7080a 0x15742bf85ed03f2 0x159c2b483af0f0e 0x26405385db0426))) (q (q (w 0x5400283f70156 0x187c0ef8223002e 0x29e138801b0c62 0x18a43e7839f1051) (w 0x29c1b3837b0bb6 0x142ef828900e2 0x18c430f81f10092 0x29e00d8047022e)) (q (w 0x17843a881650421 0xdec2ed81658956 0x1404c88c10156 0xaf40ef8017002a) (w 0x60630f8223057e 0x176c255836b0011 0x141d785ed108a 0x14540c0420f8c62)))))) (q (q (q (q (q (w 0xdec2ed84ab0bda 0x84c04c80ab06ce 0x5c00a8005041e 0x6c30f81df0446) (w 0x83e27584e28303 0x11c08b81810516 0xba0c0c0a70036 0x6cc1748143065a)) (q (w 0x12c416982cf001a 0x141428c85890686 0x27429c853d112a 0xd5c308860d0016) (w 0xde4124862502c2 0x26408680ab0152 0x145410982110582 0x1dd42c587510b72))) (q (q (w 0x17a42f085eb0bda 0x541b584ab0bc6 0x77c11181f1002e 0x12a400d86310c3e) (w 0x77c111836b02ca 0x18a400d86310c3e 0x1332006c26f04da 0x3431e84e9075a)) (q (w 0x12c0c0826100e2 0x29c00d8047022e 0xd741b080aa801b 0x97a017c017002a) (w 0xa34441404b8316 0x45c017800c80e3 0x14ea006c01b008e 0x1d4443584d70f26)))) (q (q (q (w 0x12ac3d585e10ede 0x141b3837b0bb6 0xbe0ef86110c1a 0x1364053c3b50b51) (w 0x26410985690c0a 0x88c00b80150156 0x18c4023811703be 0x3432182970036)) (q (w 0x22520a1c0050c3e 0x6e415f874704da 0x136426b879307a6 0x1dbc3a8851510d6) (w 0x176c25585e10bda 0x50c1b3837b005e 0x184430680050016 0x6c31881df0446))) (q (q (w 0x187c0068643052e 0xbe1cf87e8801b 0x36002800d0011 0xb2c044866d0179) (w 0x47c1c38389091a 0x14540b682130422 0x157c2b485210b0a 0x1edc30286030c12)) (q (w 0x18340058297076a 0x39c30f81df0446 0x2ac2d483910216 0x18c40028015002e) (w 0x6c00680a10c52 0x97c23d81908017 0x231a024c049000a 0x188c41585df09d2))))) (q (q (q (q (w 0x15f428787870092 0x1ac30f82230afe 0x142d4839101ee 0x138c27386290c62) (w 0x6c07e800b0c86 0x5c05580fb008e 0x22600680a1002a 0x22424680490b59)) (q (w 0x3dc005864309ce 0x2ac08580fd01f6 0x11c00b8015000a 0x34050806b0c3e) (w 0x8ac2d4400b8036 0x178c3ba83790c4a 0x18c431482230956 0xdec2ed83670036))) (q (q (w 0x2e30f80050016 0xaf2006c1530831 0x9b40fc801b832e 0x1261cc8354808f) (w 0x12f2044c2450411 0x6404440f78732 0x226005861b002e 0x6410482411179)) (q (w 0x2c30d8017000a 0x2e00280890bb6 0x82a00bc2d106a5 0xc941a2408984fa) (w 0x7ac2d340fd87c2 0x54e45e85da8287 0x59625d87870af9 0x60607680ef09b1)))) (q (q (q (w 0x10a430b815502dd 0x5400c841d0c6a 0xdec09840158016 0x542ed40198016) (w 0x135a00ac0050032 0x4d4100401988d6 0x122c461413184da 0x8fc11d8152832f)) (q (w 0x160058005002a 0x7f2005c8b10ec1 0x16b200ac12f03c6 0x77c0f085e71076) (w 0x4be002802b0052 0x54e16b82d10a4d 0x14a115c00508bd 0x143d44053800a))) (q (q (w 0xa86002886e8493 0xb72165c0050751 0x1401642dd800a 0xae002802a805b) (w 0xa2034c00500d1 0x140324029800a 0x19e002806680cb 0x8c20d5c0050355)) (q (w 0x142954231800a 0x1600288a285d3 0xc9608783a107b5 0xcb60ef82230421) (w 0xd0e17f85930a89 0xd5e0a181e9081d 0x1e4c0c081b50e8d 0x1c2f3435d89ae))))))) (q (q (q (q (q (q (w 0xa1426643618cfa 0xa0412443a18456 0x132a1d4c4cd0992 0xeac165824904fe) (w 0x1f7c43d43a98752 0x6fc24f43af869a 0xf4e24081bf8832 0xf0e23f83c3067d)) (q (w 0xf1c1f380f906c9 0xc7c1e983c306c2 0x21ec1d782d90626 0xc7e1a682e306e2) (w 0xebe1c4852d0c0d 0x9e613c827b00a5 0x145a1e1c18d0891 0x16641a243d388fa))) (q (q (w 0xe1c21784d487af 0xfde201835287d3 0x204a22fc1990579 0x16f21b9c22906e6) (w 0x4b41f984090f5e 0x1134040807f0d2a 0xec422c82d50d42 0x20403e804507d6)) (q (w 0x1a141be86830fde 0xf4c416412d8782 0xf041be8683025a 0x1a6428083c0825b) (w 0x12ea096c4f9025a 0x1fc3b543d384ca 0x1fc21144b18102 0x1a641bf86830102)))) (q (q (q (w 0x11121e0c3c10702 0xe1c25c82f5089a 0x85611482148847 0x1a0a1e0c4f30781) (w 0xdd41b988b70a5e 0x19fa260c08100f6 0x15441c482611192 0xad4344839901ee)) (q (w 0x18402f8063103e 0xec41e0812d0d3a 0x114040838107ce 0x180c2c2878700fa) (w 0x2041f383b109b2 0xe041e086a1008a 0x207c33e450180fa 0xf043508501052e))) (q (q (w 0x168c16683588a03 0x1edc341860505da 0xd8c2d0867d06da 0x2cc058808d0146) (w 0xdcc040807d00f6 0x10941f140b38762 0x1e1c26087e90d22 0x2cc30286030a1e)) (q (w 0x18403186890732 0x20402283e700be 0x1a84280869900fa 0xbb6096869d0782) (w 0x2ac14488650ac9 0x136433e80a3046e 0xe6405982ed0f6e 0x1141f386890762))))) (q (q (q (q (w 0x17c021804100c6 0x20403e807b00c2 0x140434c812d0d3a 0x12f2020c3c10d42) (w 0x102022c275074e 0x7ea020c68506ea 0xafa03ec27103be 0x91c25940b381a2)) (q (w 0x4f41238170825b 0x15a403f807b065a 0x19ec1bd87728513 0xa5c302867d0512) (w 0x19f414b84d70cfa 0xbb63e1867c8513 0x107421383671065 0xbb4302850f0956))) (q (q (w 0x1ec14486990452 0x1a0a144c67d0102 0x107421386910f3e 0xd8e1da87b685db) (w 0xbb6144846905d9 0x1ec0b9812502e1 0x17e43a7437380fe 0xe4c3de8362874f)) (q (w 0x1a741f1c6890783 0x128424f84f5089a 0xa2423482ed0d32 0x1fc030805f00c6) (w 0x19f4020868d0102 0x11e421086908513 0x1a3422683e285db 0x17c03080630082)))) (q (q (q (w 0x127a020c69d0cfa 0x20403f806385da 0xbb614486770082 0xf8e040807f1019) (w 0x9940ba82590cfd 0x171425d843b04c2 0xf8c26b86030f0e 0xad4176869507e6)) (q (w 0xa5c03084d300be 0x17e020869d0cfa 0x17c22780630d29 0x20403f869d0082) (w 0x20da020c2890cee 0x19dc21586830706 0x19dc3fc80410512 0x202c33b40418512))) (q (q (w 0x1a0c20f842b0d22 0x17e11c84b306ee 0x19dc34882350fc9 0x17c34c8429083a) (w 0x1a0a02fc07f00f6 0x109c33b86910e82 0x19da030c429083a 0x1a64405881b0fae)) (q (w 0xdcc09d406380c2 0x108433b823d0ffa 0x18434c80630d22 0x106020804300be) (w 0x1ffa021c4ef0961 0x53410b405f851a 0x18e171883880c3 0x111a03dc81d0d31)))))) (q (q (q (q (q (w 0x15dc13b407f831a 0x4ee13e84d08103 0x1ea09cc1270271 0x10c34887ed108e) (w 0x13bc03d80410d42 0x10602086a100f6 0x12e2021c13d0ef5 0x86a03dc39f0f12)) (q (w 0x131210bc0a3046e 0xa2613882778446 0x1e6a015c0070055 0x55439542ed8082) (w 0x1c2dd43738d6a 0x7140c743e38082 0x12c6243841a831f 0x54a259c633112d))) (q (q (w 0x12941ab40118022 0xae020802a82a7 0x41419d41cd839a 0xbc418c82d88677) (w 0x108435b42ef85de 0x10400385de85e3 0x97c094815e8633 0xe64389415f847a)) (q (w 0xba211ec5030e0e 0x41415842e98082 0x13063e984b886af 0x131635e81e70d75) (w 0xe1c0dd832b0b99 0x1dbc2ba84d909aa 0x140e3dd86128a03 0x14362d3860309b5)))) (q (q (q (w 0x77228bc76f0fb5 0x109c35f41a18342 0x149e20e86c68a33 0xe341c380f31199) (w 0x1b2c11486ba8a57 0x14e61cc84b88a5f 0x132219ac3350601 0x16b21d0c0410742)) (q (w 0x139a2b2c041000e 0x72615482590392 0x86c20b833b0829 0x104450433b8082) (w 0x10411584468ad7 0x15de1cf87ea8457 0x1c7a13cc04104f1 0x87a2c4c6d9027e))) (q (q (w 0x10da0e6c4e1039a 0x8ec44844378082 0x104c17082ec8b17 0x10622c9c47d0f8e) (w 0x14a170c47f05c2 0x10412440538082 0xa8602082a08493 0x1a165c0410595)) (q (w 0x1040d540078082 0x8c602082308357 0xea2002c0410009 0x10743c840418082) (w 0x6e0cd801a8753 0x17320cdc19f08bd 0x106a22fc4d70f26 0xce624784e70672))))) (q (q (q (q (w 0xfcc3f8844f0ec5 0x10627c80408837 0x14a2d4c2f70a39 0xafa140c28104fe) (w 0x624003410b8216 0x16c60e0849c8313 0x1e3228bc5170be5 0x122ddc5ef07e2)) (q (w 0x118e26684c908c6 0x229a2dec4ed10d9 0x1fa40cc835d01a2 0x181432982bf0e9e) (w 0x346138857f0bf2 0x86a0ccc3990719 0x254124435d82aa 0xba2263c4c7040e))) (q (q (w 0x173642784e10906 0x139a2edc471119d 0x8d442c45e5854e 0x183613882be8bd3) (w 0x2262308c09f0439 0xf1441a46178852 0x187e17184188c37 0x132a311c0b7110d)) (q (w 0x1762312c28308ca 0x3fc12f45d9800e 0xbc43964629820a 0x7fe0ff873085e3) (w 0x25a2c4c5890d5d 0x18c605780b101ba 0x18d615782ad000d 0x18f60e781c7088d)))) (q (q (q (w 0x4aa321c4210d55 0x9c42fa4187830e 0x194e1b6870a8beb 0x88c36f466d8dfa) (w 0x9041034677845e 0x19f603782b08cf7 0x94a33fc1e11139 0x1a0e37786cb03c2)) (q (w 0x137a342c77109ad 0x394105468d839e 0x414174420b81c6 0x1a461b586ae820b) (w 0x1a5625e87eb10a9 0x1b42262c8410989 0x10743964699852e 0x1a8620e83e28d3b))) (q (q (w 0x1b7a3a0c39f0e3d 0x694095476183ce 0x1ba41cf86e68257 0x226c37947638de2) (w 0x99413886bc8ed7 0x9943f486bc8ee3 0x4fc429477b897a 0x145e28b8550827f)) (q (w 0x1cb2281c5030aa1 0x61c00347418e82 0x1cc421486b2830f 0x1e361cf870a8f13) (w 0x1a3c8c2970db5 0xa5c36e415982b2 0x1ea6277884e8f37 0x1be239fc2290e7d))))))))) (q (q (q (q (q (q (q (q (w 0xa5c36f47af86da 0x1b0409986aa8f87 0x1bd41b787068faf 0x1f9622786ec86df) (w 0x1c82399c3f30e65 0x1fa4364478d8f1a 0x1fb6148876a8fd7 0x1eba3f7c2710d95)) (q (w 0x135a1b7c36f06d6 0x1f0c39c47af8f7a 0x1bac23586ec8f7b 0xd341b883e488d7) (w 0x1fc613782be8f87 0x12f209cc1a30271 0x178c3c382750166 0xb02059c5ed0a2a))) (q (q (w 0xf723fbc07500ee 0xf763a38345021a 0x1fe615282a3086d 0x1baa1eec59907b9) (w 0x115425c45998aa2 0x8bc15e43a38746 0x7842e947fd84c6 0x202e0e3825a8fff)) (q (w 0x37606e80df040d 0x21da06fc225060d 0xdfc1208095022a 0x89611786c6822b) (w 0x42406c0eb0221 0x15442d64011811e 0x206e214856a9027 0x1a543b1860b0f19)))) (q (q (q (w 0x1e3615684e08c17 0x7322f7c5ef0d55 0x169a0e6c2a70b9a 0xa341b045cd83ce) (w 0x19f6036867c903b 0x1b2240fc2290db9 0x15c412947f38fe6 0x4604880109053)) (q (w 0x1ae2415c4c306a5 0x20aa416c7030856 0x81a419c3f105aa 0xdec09647578eae) (w 0x17602e80d0906f 0x4fa429c52101a1 0x21f209fc1e71042 0x91c25a485589f6))) (q (q (w 0x206225ac381048f 0x10743974865848a 0x21de08683da90df 0x21f603a80770585) (w 0x118a3f6c24b0fd9 0x220e27c86250596 0x1742147c28f0cfd 0x212a2e8c37f069a)) (q (w 0x1084352484b8706 0x175600385d48d4b 0x221e277848509c1 0xc6e250831b0939) (w 0x1d5a250c2ad110d 0x1d5e3ba87871022 0x19a2408c10f0125 0x440fc466983ce))))) (q (q (q (q (w 0xa5c11188528023 0x11a40d5485383be 0x221e26c84d50516 0x57e10c815f043d) (w 0x138a44bc3830259 0x18e40c848998556 0xba441d83609137 0x77424f483b8056)) (q (w 0x22860f5840e913b 0x2342404c4ef1011 0x14841a981eb03d2 0x22a425e48a38b46) (w 0x1f3605187cc914f 0x1ec2183c223060d 0x1e4426c48a9847e 0x15de2bb87ea9163))) (q (q (w 0x1c02364c44f0d91 0x70c0ee47eb8856 0x97245dc4a30936 0xe7c2bb480b9016) (w 0x22f620f872c8aef 0x5460ec815102e1 0x18dc33386930a39 0x77c11188a682e3)) (q (w 0x18de2ad82768a3b 0x1e6a25ac4fb0969 0x77c332479b889e 0x23061fc843a8ccb) (w 0xf8a1bec37d0ecd 0x13c44594767883e 0xb6616c82ea89e3 0x1482027c04f1101)))) (q (q (q (w 0x7de2df840903ee 0x1352175c89b04bd 0x1f8c0034409904a 0x1f8e2b483068b7f) (w 0x112a06ec0dd022d 0x20742b241178916 0x1476138851c8917 0x1596398844f0e6d)) (q (w 0x207620e84270df5 0x209620e87cf0db5 0xf62440c41f0dfd 0x1baa185c30b0612) (w 0x226e39686c7118a 0x1ad2297c6770a5d 0x87a32cc3a90cb2 0x10620abc2ad02ae))) (q (q (w 0x107411248b388fa 0x12640de84469187 0x231621386e48933 0x15aa463c41d0e3d) (w 0x1ba22b5c5cb0b4a 0x231a2d2c6e706d6 0x233642d88c986d6 0x642467c2d50dfd)) (q (w 0x4a40ae41a38346 0x1074112889a82bb 0x15740088352844b 0x53c3e340118eea) (w 0x1e36242878c8f8f 0x21b2248c49109bd 0x1f04108468d8d1a 0x21b608882c08f83)))))) (q (q (q (q (q (w 0x138a2ebc0070bad 0x107436d489b854e 0x17e4287882491a3 0x31e07480c691a7) (w 0x3a6174802b0ad5 0x15ae22e85ff0939 0x84a2ffc8cf0e19 0x342075c0ed01d6)) (q (w 0x58c45f40ed8ad2 0x157c2b4851503f2 0xa5c3f480d10bfa 0x1eec3bd416384e2) (w 0x70412c42138c02 0x5ba2fec1dd037a 0xbba0a6c137029a 0x4dc0a5800705be))) (q (q (w 0xf9e3ef83e68c03 0x172190c3210759 0xff42d3405d84e2 0x132413f82ca8ef7) (w 0xe4438744c98996 0x8f611e871b0e4a 0x1eee3ed869909ad 0x1edc14b87e30c09)) (q (w 0xb5616a87008fc7 0x1c5e38d844f0e2d 0x1b82307c60f0e75 0x1fb434c463f8c7e) (w 0x4043fa46998ed6 0x1f623b5c25d04b2 0xd8a3ecc6b910ca 0xdec3c247f58ede)))) (q (q (q (w 0x219617082e88f0b 0x140a449c8930e75 0x223c30348bf876a 0x10060438400911f) (w 0x24c0fa83f50b4d 0x146c28385350802 0xd4c0cf80d3061a 0x1e1c3ba80f70972)) (q (w 0xbe4236843887eb 0x224407d80dc8803 0xa206ec245102a 0xe7c39d40298b7e) (w 0x8a4337446d8e22 0x284300802c8b7f 0x18061bc80310482 0x10da3cac3710f29))) (q (q (w 0x1d6c2224815883a 0x8bc07485e68eb7 0x1c25587cf0466 0xb40158416919f) (w 0xbba20bc767000e 0xd9c003802d004e 0x1723b3c4170baa 0x17614b822303be)) (q (w 0xd8a1bbc37705dd 0x9c1bb48d5902e 0x105c2ea8007005a 0x105e0f085ba86ef) (w 0xac25883f30bad 0x1f42258c007005a 0x1c016802706e2 0x1d9c34288ce86e3))))) (q (q (q (q (w 0x20522ddc377086e 0x1c053468586ee 0x1f4610f85e6814f 0xddc21b87670ff5) (w 0x1fec1ae86a08ff7 0x10dc17480070bce 0x1fee3e786a186ee 0x87e2f3828b043d)) (q (w 0xba401587b709b2 0x17843b780a7000e 0xddc21b87670ff6 0x10dc3b384aa814f) (w 0x10dc350822906ee 0x20bc20c46a186ee 0x1dbc003802d0056 0xa5c016c6a10bc2))) (q (q (w 0xcb420684d68ff7 0x1fec1f188830b96 0x1dbc05385dd052e 0x103635085e10ea2) (w 0x642eb84590eb5 0x17843b7802d07c6 0x29c2ee84f90d42 0x1c015821f105e)) (q (w 0x1a842f0876f05d2 0xa5c3e8421f881a 0x3442e5440d8516 0xac10e8221046a) (w 0x15e4019801d05d2 0xc64350850f000e 0x67c0b34235843e 0x1a2429c80f7077e)))) (q (q (q (w 0x741b885d50012 0x1d9c00385790066 0x1e1c3ba80a70bba 0x1dbc26c87930bc6) (w 0x87c18c86a10bc2 0x16ec01683e308ea 0x8d41b082290166 0x10dc350821f0632)) (q (w 0x8bc068402d86ee 0xb407482b4814f 0xc6405384d302c2 0x10dc350850f043e) (w 0x74019857906ee 0xba4015840d000e 0x9ec430402d800e 0x172c17580c3009a))) (q (q (w 0x8ec10e4167800e 0x12c42d38778843b 0x36c09d421f87c6 0x59c3c784590186) (w 0x87424541678b96 0xae14582e90056 0x4bc2bc801d0021 0x17741c88355000e)) (q (w 0x59c25585e30eea 0x8a414585bd0ece 0xddc21b802b1076 0x59e01685d90d12) (w 0xadc1ed83b1041d 0x1774344839102ce 0x1d9c25585eb0b72 0x20ec114828b0b7a))))))) (q (q (q (q (q (q (w 0x10dc01685d90056 0xae003800906ee 0x14941c483290331 0x146c1498295016a) (w 0x9cc41d830d04b6 0x204c25c835304c2 0x241cc80f7008a 0x178c3ba87870b0a)) (q (w 0xa2c0158319119e 0x1c2bc8033003a 0x1a241bb84370ece 0x169a015c02d0bb2) (w 0xca40a982ff0866 0x14fc2c6852b058a 0x67c186851b007e 0x154425c84bd1076))) (q (q (w 0x1241a980451026 0x178c3ba87870b0a 0x15e4019801d119e 0xddc21b8767000e) (w 0x11601685d90d12 0x169c08f82c709fd 0x146c097832d0f56 0x15e4019801d0102)) (q (w 0x1dd41a985e10ea2 0x168406984ab0bc6 0x50410840818452 0x1504207874702a6) (w 0x14ac04280f30a86 0x16141678305071a 0x172a079c77506a6 0x47e130826d0cf6)))) (q (q (q (w 0x17541d983710bb9 0x7404082d301e6 0xac00385790066 0xd4c2f08751008a) (w 0x34c25585e30eea 0xddc21b82290b42 0x1d9c01685d90d12 0x8a42d0808d023e)) (q (w 0x92c1bb84370ece 0x141c16985d48103 0x14ac2ee854506e2 0x15e401983290766) (w 0x54a069c689000e 0x149429581b1058a 0x3cc28d803f0a7e 0x15e4019801d01a6))) (q (q (w 0x1614114802b000e 0x10dc3b3877506a6 0x19ea01fc68906ee 0x6c13b85cb04fa) (w 0xaf406680ef007e 0xac1258081057e 0x23400380450bbe 0x1d442f1855d0b42)) (q (w 0x12ac2f685150bc2 0xddc21b87670452 0xecc2de85dc8037 0x12c416383e30046) (w 0x193407a80830b4e 0x16b4158805f03ce 0x1dd43a883530036 0x168425585e30bc2))))) (q (q (q (q (w 0x15e4019820d0452 0xddc21b802b0ece 0x177c01685d90d12 0x2a200dc007008a) (w 0x17b411d85150216 0x98c2d084ab011a 0x20ec2d680e9045e 0x9c174801b0bce)) (q (w 0xac0b08767000e 0xb42ec8377086e 0x8e342821e8037 0x8a401685d90ece) (w 0x14c2013c377086e 0xe241c380c9058a 0x178c3ba858506a6 0x7ac0f485a10956))) (q (q (w 0xcc00e8027025e 0x17643448767000e 0x10dc114801b005a 0x442f1401b86ee) (w 0x4bc13185a10956 0x20ec2d680e9045e 0x15e400e801b0bce 0x10dc0b08767000e)) (q (w 0x4601685d906ee 0x3a4117812f0045 0x5843b380070bce 0xb42ec8377086e) (w 0xb040d881d48037 0x37c1c88161101a 0x15642a585e10ea2 0x145409780470a0a)))) (q (q (q (w 0x12ac2f1855d0bda 0x10dc00d82290ece 0x15e41cb802b06ee 0x441cd80070066) (w 0x6e01685d90d12 0x177400d88830b95 0x441cc85df0722 0x1c00480070d12)) (q (w 0x261858352800f 0xddc21b80071035 0x4614184ca800f 0x232a00dc3c50d19) (w 0xad200ec76f0aea 0xeac118402380de 0xabc0034027899a 0xb60ed84a28057))) (q (q (w 0xce26a81bb09b1 0xfe1e783cd0d09 0x11627983c509c9 0xfa2023c47d0f3d) (w 0x17843b785e30b0a 0x20611b889080bf 0x1a041c7770539 0xf341e782e3001a)) (q (w 0x120423f8006801b 0x3360aa85088153 0x126a069c4270e05 0x1a06fc45b0696) (w 0x4f428440e98fc2 0x109c3cf870281df 0x20e2079c73908f2 0x110420940f5866a)))))) (q (q (q (q (q (w 0x1a403380068217 0xed4383406580ca 0xc5c19a810a80cf 0x1ce428b86ee80d3) (w 0x63412e410b8e6e 0x4be1da8822823f 0x1a0a0c3cf000d 0xd0a0a9c2ab0552)) (q (w 0x40415a41678646 0xaca080c25d04b2 0x12a0ccc06d00de 0x424003404b8546) (w 0x6c626f84e1109e 0xc020ddc6650f6d 0x7ae223844b062e 0x112210ec48910fd))) (q (q (w 0x193210fc447066e 0x8a118c1e71042 0x9bc3aa402380da 0x7f400a820103ca) (w 0x8ec30840158262 0x55419d88588263 0x15ca11ac23b03fb 0xf2c00342738a5a)) (q (w 0x8dc103427b8792 0x38604a80e0852b 0x184a0d5c1ab00c9 0xc84265429d911e) (w 0x9cc1c642af899a 0x113c359425784ae 0xace0ef86a484e7 0x137a163c41f0ded)))) (q (q (q (w 0x210a167c4e10212 0x1e3401542d389ea 0x2352174c8b50b7a 0x1c12180c3690722) (w 0xa34118406780ce 0xc3617c85a88617 0x217218bc3911091 0xb944034319876a)) (q (w 0x6240f543218c6a 0x58c393418980ca 0x8f439284ad09de 0x8fc36c81df05a6) (w 0x1b14357822d0f62 0xdec317868b0cbe 0x77c11681628653 0xcde1e284de82c7))) (q (q (w 0xca641b87690651 0x1a19dc3691065 0x1e8424882ab8556 0xa5c367434389c6) (w 0xd8605484188697 0x8fc05187c900c9 0x344138887486e3 0x9c40ef882681a3)) (q (w 0x4cc2e986368757 0x4cc06843b383be 0xf262fc87e881a3 0x34611381df01a1) (w 0xeaa076c0ed0659 0xe4c097432d844e 0x7c06e8630825f 0x1c9a00fc0a3047e))))) (q (q (q (q (w 0x22641bb40dd88da 0xd2c35d403f807e 0xdde1c888768697 0xd941e783cd0311) (w 0xb7c1bc83648757 0xf2e243844486cb 0x10020e1c1c30931 0x12dc30543e387f2)) (q (w 0x3b611180ec87d3 0x122200c41d0dd5 0xf6a024c77507ea 0x21520c0c3bb0302) (w 0x2843ca43f5847e 0x6d4292440d878e 0x14841e4432f865e 0x20dc27d801e8793))) (q (q (w 0x7e11f88891032 0x1af211fc37b0da2 0x1da437444378f66 0xe061c087728883) (w 0x11041e882d30ec5 0xcb409686a68883 0xdec16986f10882 0x122096c437047e)) (q (w 0xa6c26c40498732 0xa5c053423f877e 0x10de07f80c2814f 0x1594220c7b30d91) (w 0x11261398233045a 0x8b42b287b30d99 0x112622486b70466 0x1c2a236c44f0df9)))) (q (q (q (w 0x113c3904481889e 0x113c22b8170890f 0x12263a1806488af 0x1ca2245c1e90ef5) (w 0xe4c4134491889e 0x9cc13581e10e2e 0x9ae25b88370892 0x1126171880500c9)) (q (w 0x11b224cc7df07c9 0xbb420c44b18892 0x109c2b244198152 0x12c625b83710962) (w 0x1154435803308ad 0x134e1b58480899b 0x16e406787970999 0x17842f5850f0ede))) (q (q (w 0x1d4a067c3b50726 0x33c38b44cd88fa 0x1f3c26680cf8c1e 0x12dc258863f09a6) (w 0x1a541c98716899b 0x134c3e785e30f0e 0x139625b84b10c7e 0x115c05a83230715)) (q (w 0x6b622a81ad1016 0xe2e00382e50825 0xf641ed810d035a 0x2a42f585b90b0a) (w 0x12f413a8261099a 0x18fc3e785e30f0e 0x134c38b83930962 0xe2a0d6c4e5096e)))))))) (q (q (q (q (q (q (q (w 0x2a413083b10392 0xe4c25e84e5099a 0x134c3e785e30f0e 0x1c5c0d684b10c7e) (w 0x134c3e780cf096e 0x33e25b84b10c7e 0x6b622b83bf0e2d 0x1edc3cd879308aa)) (q (w 0x72625b84b10c7e 0x72402d81b510d9 0x8a43e785ed0a2a 0x12c431f879b09ae) (w 0x1f14282854b096e 0x11b20e4c455019e 0x11a423886530f3e 0x6b4258879b09ae))) (q (q (w 0x18fc3db879308aa 0x6b6258879b096e 0x7242f685150335 0x18fc11481ad0f9e) (w 0x6b6258879b096e 0x6b402a805708ad 0x12c43cd84550f26 0x2a407c83e6835b)) (q (w 0x3e61a6879f0f2a 0xf1c05481bf000d 0xd34171887b01f2 0xb0421481d481f3) (w 0x15642a580cf0222 0x1fdc22a819b0a0a 0x8a40d686090a2a 0x12c43cd84b70c7e)))) (q (q (q (w 0x75c2fe41bf8f8a 0x5241708161000e 0x98410a81e9027a 0xaf440680eb0fca) (w 0x127c0e882c10c8a 0x121c205844d069a 0x15343028569019e 0x66c282854b0a36)) (q (w 0x182428a87f708aa 0x12dc31f8229035a 0x2a43e284b10f36 0x21c2075c1bf01ce) (w 0x9cc12085d10822 0x7440e986c9093e 0x113408882c10c1a 0x11540cd85050a96))) (q (q (w 0x12c431f82290fee 0x121c1a687c5096e 0x11b4075805b019e 0x6b43048515084e) (w 0x1f2a02dc4b10f36 0xd9c23680f905c6 0x16c05987cf084e 0x18fc114844d0f36)) (q (w 0x33c24384b70962 0x19140d887e480b7 0x127424d81d1068e 0x137a059c4f3089a) (w 0x3ae279884f04f6 0x2ce24382290165 0x2cc2bf85690f81 0x12c431f81e70452))))) (q (q (q (q (w 0x183c23e80eb0fca 0x33c24384b700b6 0x11f407587e5051a 0x33c243805b0c1e) (w 0x16e25b84b10c7e 0x12dc02d87690ac9 0xd0c19981b08167 0x1efc36440cf89de)) (q (w 0x121c067812d04d6 0x1134277849b0166 0x33e25b805b0aca 0x18fc423832d04e5) (w 0x15943df86c90962 0x2cc11e84b700b6 0x1fd42f940b3896e 0x12043d985770e2e))) (q (q (w 0x12c431f80cf0c1e 0x159405984fb090e 0x1592059c4b700b6 0x16e25b805b0f66) (w 0x1b2413880f70901 0x135c301878700b6 0x11f43078469052e 0x12dc258863f0166)) (q (w 0x124402dc4b70e2e 0x33e1a684a28167 0x50207cc41d0165 0x20243ea4111879a) (w 0x2ce20f80b28283 0x13bc3d488b9007d 0xc40a68064807f 0x4dc0a587668293)))) (q (q (q (w 0x180405880650226 0x52e16f803106ce 0x11b20a6c29b10d1 0x3e42b280b31096) (w 0x7c31f419b896e 0x1594059846d0706 0x110200fc4b701f2 0x20fc3e2801f10a6)) (q (w 0x159422786930cce 0x66c307805b01f2 0xaac271401f896e 0x2ce0e7810480b7) (w 0x44207cc27b00b5 0x41626f84e10552 0x8fc29285db0329 0x1074079872e832b))) (q (q (w 0x1e4406840f38952 0x198c34786330db6 0x1054172815881a3 0x1a0acc0650826) (w 0x66e12c82a50546 0x1b8a0d6c37d1059 0x1cec06e832d06e2 0x1f6436781ad05a6)) (q (w 0x37635c888b0d72 0x1a020d6c3b706ed 0x18ec3a441b1884e 0x20dc06e41bf8cd6) (w 0x374079873881bb 0x1c9c1b5871081e7 0x3f607e83da8393 0xb2a0e7c0dd0cad)))))) (q (q (q (q (q (w 0x6f40ee41d3834a 0x6f6223849d0ad6 0x5a20eac2d30245 0x4cc03b8073045a) (w 0x1604116887c80e7 0x4f403982710a22 0x19e40ea869b0a12 0x21f2039c1230f66)) (q (w 0x19e4138822d02ca 0x113c169869b0f66 0xd40b882d30d36 0xe402a805700b2) (w 0x1ce0918073006e 0xe403984210965 0x15c01b8059006a 0x9c443e403580aa))) (q (q (w 0xe4c2a484bc806f 0xe603a8079076a 0x15611d87cd00c9 0x3e202bc40503f1) (w 0x13cc075884f0906 0x10743b6868e80b3 0x53c03240738362 0xd433a841d0d1e)) (q (w 0xc3c01b407380e6 0x19d411082430cf2 0xde0398697006a 0xe4c01b84ef095d) (w 0x1a5c278868b0d0e 0x211a01bc69f00e6 0x1a7c01b869b09d2 0xd433a80730d2e)))) (q (q (q (w 0x1cc1698696806f 0x1cc1bd869680eb 0x9c401c868680ef 0x1a5c03b87730cf2) (w 0x1a6c01a867500e6 0x19d201bc03700ea 0x1cc34b8035096a 0x1c6201ac0370d16)) (q (w 0x66c080403785a6 0x1e2a01cc06b00da 0x2282036c7dd0382 0x1074335407383d2) (w 0x195444b864680eb 0x1d603a841f0842 0x138426f863d0221 0x1f8c1b8864e80ef))) (q (q (w 0x1d43318021076a 0x192c32d84fb0cbe 0x8627787b30ce2 0xdec123842b0c8d) (w 0x8601087810caa 0x122203cc4270ca9 0x8405f40eb85c6 0x2fc0758646817f)) (q (w 0x19ac03c80750cc6 0xcf424d40218042 0x1e63b086ee80eb 0x2fe13e87ad055d) (w 0x1bbc35a813f0dbd 0x3e639583f10e56 0x1cb2080c4270e01 0x34636386b101a2))))) (q (q (q (q (w 0x146a091c37d0fa9 0xd42824133806a 0x53e01a8522827f 0x142a0b2c0350a0d) (w 0x14920b4c021006a 0x14a20b8c0350042 0x1d1a0d8c021006a 0x13fa0e0c021006a)) (q (w 0x8420741d58042 0xd4010817c83af 0x6ce01081b282fb 0x14ea001c0210005) (w 0x22520f4c021006a 0xd428041f9806a 0xd42ed42158042 0xd431142438042))) (q (q (w 0x8422f426b8042 0xd41ee4273806a 0x8442942758042 0x8445142a3806a) (w 0x8401a80c6854b 0x8401a805c818f 0xd4010801480bb 0x8401a8162802b)) (q (w 0x8401a80ec82c7 0xd4010832e81db 0xd4010830c8553 0x8401a81948557) (w 0x8401a8048832b 0x8401a80a68093 0xd601a81be814f 0x4ca010c02100e5)))) (q (q (q (w 0x754099407382e2 0x7560018544837f 0x12e2160c0790ba5 0xab401542e1803e) (w 0xab62c781c08057 0x2272092c1250411 0xbfa104c06f0906 0x5e415542ad855a)) (q (w 0x153c0a3430d82f6 0xa1410341478362 0x107438a40e381c6 0x41c081815e850b) (w 0x138419e84a1039a 0x12a401b4103854e 0x57e44b82c6820f 0x168c25a88490e25))) (q (q (w 0x1ecc36187e90bf2 0x1bda083c1070e36 0x57c38a810701d6 0x12d411e41078e0a) (w 0x41e2548037020e 0x18ac0b187b30d85 0x22a436b81070d5a 0x37438d83d1047a)) (q (w 0x1bda01bc4a9006e 0x41c356842b06fa 0xe406b80c282bf 0x81c102813904ba) (w 0x12e06c804a81af 0x57e01b815f0e25 0x1ab4215884b0ded 0x1c74083c10702be))))))) (q (q (q (q (q (q (w 0x7361a482f282c7 0x81e0478091037d 0x1e2a163c0d9086d 0xd7c20c430f89de) (w 0xc3c3af88b9079e 0xcb6277847d095a 0x572197c4ef108d 0x5c4133415d838a)) (q (w 0xc0439241c5864e 0x1adc123815f09f6 0x1c3c16a87010fd6 0xdec422873b0dc2) (w 0x1c041b888bc82bf 0xcc0e0415f82be 0x3241c44267847e 0x18142d1839b06aa))) (q (q (w 0x6ea16ac6030b0a 0xbc2180c6e10e66 0xc02178c15f112e 0x1b340af806306e2) (w 0x211439d82f10f66 0x1c94422889285e3 0x57e0af837d05e2 0xbec17b8179037d)) (q (w 0x10e421d81ed05e3 0x57a180c5c30ba6 0x1ecc194432787de 0x11a400f812e8653) (w 0xb8c3cf8839020e 0x192097c32901ba 0x113417a833d8786 0x161425c82e1070e)))) (q (q (q (w 0xed426a86030f0e 0xad407381c08687 0x32c12d880b027e 0xe240cf8261016a) (w 0x161425c80f70746 0xed41cf86030f0e 0x17e415985208197 0x13641a5827101ee)) (q (w 0xe7c1da82130196 0x147430c40cb87e2 0x11cc065800f0c3a 0x344109834308ea) (w 0xed425b839f0f66 0x225c09780dd020e 0x91406b40cb8652 0x9c435f80d1906e))) (q (q (w 0x98430285a31092 0xe7c3018787097a 0x3741da8503025a 0x4be08380d7873e) (w 0x13620cfc3630da5 0x17e41ed84bd056e 0x21243ba85a30b6a 0xe7c1da819f06d2)) (q (w 0x32c01b812f01ba 0x32405e40378652 0xfb417f40cb810a 0x2f4162830503ca) (w 0x14c06580c506b2 0x70431c85410b1e 0xa2c19580b5009e 0x8fc1c383891196))))) (q (q (q (q (w 0x1dbc2ba84d90066 0x17e42f984090b46 0xe7c25b87e904e2 0x19cc06b404f876a) (w 0x8342fb8890818b 0x1364145804f006e 0xed4281812d018a 0xca41cf80dd020e)) (q (w 0x214049404f806e 0x16e41aa8389064a 0x17cc2fd85a30aea 0xd6c02440c58bf2) (w 0x35e30286030b46 0x312097c39f0ead 0xadc0d880f70a66 0x4bc2da83db0f2e))) (q (q (w 0x35c26c8033047e 0x1ed40f883b5073e 0xca4083804f0472 0x226a01bc03701ba) (w 0x192027c4ef0206 0xcb401b40c58642 0x131419d86be81af 0x1b1c277803f0f02)) (q (w 0x22a401b8329073e 0xe7c1e4410381ae 0xbd427b412f8652 0x1dc4226844b097e) (w 0x41403b84e1038e 0x1ee423d83b10222 0x1de2778107107e 0x77c420803f0db5)))) (q (q (q (w 0x22e4088805a807f 0x416277805b909e 0xe7c03b803f025d 0x35c45480370652) (w 0x35c01b81410206 0xd6201bc0371096 0x2c201fc013001e 0x48a03bc113013e)) (q (w 0x64c09940d7896a 0x229c0f280bc8207 0x99c2a083890196 0x15d426c829b04e2) (w 0x602091c7e90be6 0x17ac2dc85e10ede 0xbdc1cb8386825f 0x60604086c08283))) (q (q (w 0x64e08384270e31 0x67e0a282930421 0x4e20e3c2e31165 0x131c05f820b0482) (w 0x118c13e8801055e 0x4e642486fe817f 0x108a0bec52102f9 0x48a106c7870b0a)) (q (w 0xe1c20480c90656 0x9c400582010712 0x1b82005c7e90e8a 0x48e36a803705a6) (w 0xc02100c4270da5 0xa12109c5a703de 0x1c640b186ad01d6 0x1d640154107820e)))))) (q (q (q (q (q (w 0x13ac3c68111041e 0x8e6163825882c7 0x1bda122c2c704bd 0x51a083c193020e) (w 0x8740cd41478842 0x64e032815b031a 0x9ca0cdc4eb0f15 0x364061421d853e)) (q (w 0x17940c5811081b3 0xb941b042718be2 0xa16275805a84e7 0xd9205fc4eb017d) (w 0x20401580a3079a 0xa7e09f83d68527 0xb0c181810f0265 0x1c0a140c2610502))) (q (q (w 0xace21382af81d6 0x6fe17d82f7037d 0x1bba15ac0dd0e71 0xa6c15f42b7825a) (w 0x1484414429b821a 0x57a161c1e10172 0xb9601b82c785a6 0x99a0c0c28b0301)) (q (w 0xc3c02742f78a26 0x1f5c005404f854e 0x1fa42f9876f0aea 0x19c3c286c1045a) (w 0xdc3558107047a 0x57c02780dd106e 0x218a005c3f505a6 0x342027c129048a)))) (q (q (q (w 0x1fa436084bd04c2 0x19c3db86030f0e 0x8f4005812301ba 0x414169815f006e) (w 0x65c034811680cf 0xcd422540d18316 0xdc321410582ba 0x105208bc067064e)) (q (w 0x13ec06f8413020a 0x2c08b870908f2 0x37e0338327006e 0x3b2082c38100cd) (w 0x189c08286c101de 0xc9c01b80df052e 0x48c03384f101ba 0x19e03380d70016))) (q (q (w 0x1f5c144855f074d 0x2c09181f1089e 0x35e0b080670e16 0x35e06b87b30d81) (w 0x35e06b832f0d55 0xfcc06b82a301b9 0x2c09187b30d82 0xb1c033870b0c4e)) (q (w 0x49c0d1400b85ca 0x10ec186843880cf 0x4b412385ee81af 0xb4c0af80370016) (w 0x22fc15a837b09de 0x154408385f90abe 0x4b425486c1047a 0x1ecc19487690016))))) (q (q (q (q (w 0x2e169815f006e 0x1cba01bc1e700e1 0xad4316841d0566 0x3760b485ce80e3) (w 0x97a06fc00b0c81 0x366314825901b2 0xbac0c8804d086d 0xa9c1d28064809b)) (q (w 0x862076c00b0cb2 0x3b607682a70476 0x136175804d0471 0x186153823b00c1) (w 0x2c39b841b0e61 0x1794199820881df 0x10dc0c384670906 0x184093818301fe))) (q (q (w 0x3b4026804f01b2 0xce41d440ff854e 0x184093809f030e 0x3b4026804f01b2) (w 0x4442f2404d854e 0x5d402680ef08d2 0x96c13080ed01b2 0x192026c2a701fe)) (q (w 0x13602680a302ae 0x1074027c00b1101 0x11ec279833680c3 0x1418a844481b3) (w 0x13ac23d84cb0742 0x694115400588b2 0xa1423d80e5050e 0x20042758885000a)))) (q (q (q (w 0x12c088400588b2 0x219a025c5e504e2 0x112a076c11109ba 0x97405a838d05ea) (w 0x1c3416f813881df 0x54c0778443067e 0x1b2c13c80ed09ce 0x125c02586df03be)) (q (w 0xa8423d84c100b6 0x17e42d1864908b6 0x1c8c42f85f30aea 0x1cdc083844d01b2) (w 0x3a2076c00b000a 0x3a63a980d181a2 0x11ec07683f10e56 0x217c46340ed8016))) (q (q (w 0x3be41285e30f0e 0x1420e80d10e59 0x3fe23d875301da 0x41623d87530311) (w 0xd9c1b782df05b1 0x3fc06880ef020a 0x1d4c02d804b092e 0x36423d810701da)) (q (w 0x12e22d82a1089a 0x3461e9885f0dd1 0x25410b812500c9 0x34204ac225046e) (w 0x41c04a869d11a6 0x15435a4095919a 0xb04076c00b0842 0x1cac06883f10be6)))))))))) (q (w 0x36408380950e6e 0x12c150844d000a 0x63c3b240958016 0x12c04a80690a12) (w 0x14407a404b88ba 0x11ec2238509031e 0x11ec074804b0796 0xd3)))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,1805979736741134340),(2,17114833131),(3,13825851550),(4,871612549930666696256900472909),(5,249),(6,9408911461311745433769),(8,1153060608666935469),(10,762596756419363973098348118020),(11,1531274456747122755),(12,1720444883825385534),(13,140754602959023),(14,124828527693225132896780379),(15,15704498285),(16,1787965339641208836),(17,139651869827254),(18,1468216364308684866),(19,1153060608600187068),(20,127007418728599),(21,140201558532279),(22,1153051260938985641),(23,1711436584387780661),(25,210015244501039),(26,614054530138126393590352691218),(27,441385202833874966),(28,1144017671995867295),(29,1144037462735388731),(31,186923151433733),(32,16980385979),(33,15503056935),(34,140203706294462),(35,17114652873),(36,15385147557460872699908),(37,17114702059),(38,1148556459149582519),(39,13422755943),(41,13691617436),(42,1499305),(43,11363685274753574543410),(44,17114603707),(45,17181958331),(46,4686035974915774119940),(47,113945944462624711506624603),(48,1638503),(49,15772475593),(50,162),(51,128654538793125),(52,17114685671),(54,1153061707843240111),(56,2080894),(57,23576857594774246886965252),(58,1153051261945905359),(59,8302007711856162234504),(60,1116994974384062515),(61,4612231013362437890104),(62,11363757330148522106900),(63,1071986469458370723),(64,12752183477),(65,38387859308217061452742711),(68,1139513522209980564),(73,1243022086335799314),(75,12080873621),(78,152834129715218),(83,126941897095547263136473092),(84,16040911006),(86,12544195846072802320452),(89,131405465510039),(95,1148557008234307765),(98,1148548762366894263),(99,432388448268328987),(101,1270046982769172501),(102,129208119910569),(103,1153051262080065712),(105,139651399532665),(106,126033911165968225795260436),(107,60149798141751235799932432834730622980),(108,17114685665),(110,201765618565150),(111,16912810108),(112,8154433759266351587464),(113,1139532214109118621),(117,15503794345),(118,12281905255),(121,17047576702),(123,1711436583985127484),(124,9150620990741029388408),(126,871611341004838072228642357280),(128,138551887888505),(129,14315015701711213002756),(131,90),(133,76776087821537072431087708),(136,17114587310),(138,1013420429225042077),(141,1342130966160039973),(143,1058449279075770522),(149,851275448470241443),(151,13909417042062166655007),(152,855784545857093791),(153,1747438439814627332),(157,1139540462862295221),(159,1769956437951479812),(160,12765628835850292469837),(161,229254751510547),(163,31132717790371871201706014),(164,905324692453630121),(165,68009493840758015381545049),(166,210015244525599),(167,1823999633479925764),(168,828762948495548552),(172,15973802142),(177,17114833079),(178,1805985234970443780),(179,10441334571815429300290),(182,11363577186163293044765),(184,213860246470686),(190,17780412352524943700879271995273265156),(192,100610951602228),(196,130857655976094),(201,1058472918643073207),(202,14353287334229856444462),(204,139651869827258),(205,140204712976574),(207,11437445227251558137903),(208,97318457401512),(213,130857655845051),(214,12986944727089064615967),(215,1342104578082299938),(216,217708537167902),(217,1769950939722170372),(219,229255355883570),(220,11437481256048577101871),(221,572011035054497845),(222,1153052362330169512),(223,264946674236677399775751061508),(224,215509513912350),(225,141303016202415),(226,115457101611025164501631006),(227,140203236335782),(228,1144037459111125081),(230,972890232944361608),(231,17047027838),(233,1139534415615467691),(234,1274554980711415812),(235,1787965338231652356),(238,97318457409704),(244,6287821823397080316826903453614098),(245,130857655976106),(251,15532644952703832072213),(252,14499577742232557813764),(254,127005942538409),(255,9150639029325103300719),(256,109963377582134),(259,210472778704296257388619669508),(260,9408902441467032993960),(261,121508182917277),(262,126039298403418815427477595),(263,140204712902846),(265,69294386187834501602953923266483552260),(266,1022576859755666034014611529758),(267,12282405030),(270,63476924660175675225109633277454860318),(271,129758144356522),(280,3615841094063320653862),(282,15503646889),(287,210015244476447),(289,1751970081485447198),(292,16980484252),(299,227808473021303581920022839322),(307,14463967798671241338958),(308,11363577187812761837597),(309,225328059175747842285173432324),(313,127007485903006),(314,7951576103739031241815518142332974),(315,1387141674270367780),(317,140202833862830),(320,64474048793096376893268679392244367364),(322,17114833083),(324,1387177408398270500),(327,1414162722144378906),(329,140201222922421),(330,103366375415956),(333,11806488217657130024991),(334,38386973864503724363874363),(335,24483625881584896529629188),(336,15906726044),(338,1042465502581863161407658713092),(340,1751961284318208030),(341,264946674236686412472698241028),(342,32039412254177979615526942),(343,1144041310287544392),(346,17046683768),(347,12483231802),(352,15238127599858473697378),(353,29622040167235996124356639),(357,139103322218668),(359,140754603065503),(362,14130629348860174704669),(365,13208440772759499882534),(366,140754468438177),(368,208922913775708),(372,1153061709319774391),(374,113262516822174),(375,118760746303624),(376,2170443155347414701820859834843140),(379,14463967798671845343323),(382,7343049350197241128486661276581930),(387,1396149973036736534),(389,441385202833874982),(393,1663173),(395,1531277205727518793),(396,14093884488297558581339),(397,9445804945609732980912),(399,1040455222471082038),(410,13691871431),(411,140754603065569),(414,129758144315579),(418,1513254010252525640),(423,1008921229322182856),(427,860289795624386711),(430,1040432681274646678),(432,127006881923230),(433,1720444883154198583),(434,122059683864726),(439,123158725075033),(441,9150409311109021220904),(468,15436415097),(469,9408911463510298902678),(471,1724930340504166426),(473,441385752522563625),(480,4686036004055785627703),(484,563003835665522738),(489,208915598770235),(497,13355929156956256428111),(500,1711496516295147645),(507,1531283802864418901),(509,231454378844210),(512,126456320434234),(518,127008694149279),(523,56628808687657),(548,15503794359),(560,2761035),(561,140754468700341),(565,8634112156673470488634),(580,15503769769),(581,229255355490339),(582,1441184320042999840),(588,9445746397715736690885),(595,28991832114),(608,563009333626634290),(609,22884925490),(610,102266796671027),(612,1153060608667295931),(646,4685968444563615367218),(647,3449209),(649,1720444883556851791),(650,3547457),(652,109963243364404),(655,28454961202),(656,28253634610),(659,126455917781044),(663,136351657132089),(667,3350805),(668,1711436585126027349),(672,3219739),(675,3547451),(680,208915598639163),(681,3219755),(682,3285291),(686,3416373),(687,3449141),(688,227807566732758231721431154708),(689,3547445),(690,1135043461243666541),(692,3449143),(694,3383611),(695,3416379),(705,140204713017564),(706,3416411),(707,3252551),(708,8486511180289757937703),(709,12752183465),(711,3219787),(712,11275280468),(713,1148544912062931102),(716,14020561426196525269084),(720,4464526445387645911060),(721,3449173),(722,1008908579233275962),(723,27985199154),(727,27984830499),(728,1153052362329809071),(729,2892123),(732,3514721),(734,140204712927422),(735,1693419986855043127),(738,3416427),(740,3481963),(742,229254751543351),(744,123708548628649),(745,27716763698),(756,1040435979809628329),(762,4612231013361833672757),(767,136352864600133),(768,905332938656522391),(777,210015244501051),(778,8265114223707065335944),(779,13423149177),(781,140204712976609),(783,130857387499686),(786,140754468380845),(804,1117015861279785053),(808,98967321780281),(812,16644882600),(814,1531277205526192205),(816,53880029618217),(820,572011035054530615),(822,1053952272088514649),(823,1693419986855043128),(827,136351656124469),(830,113812272791734),(831,1414164371814653978),(833,777501304935034428973220593690),(840,8264898016285704233000),(844,139650460467263),(846,138553901154425),(926,846776796510625849),(927,100066833408057),(928,9298194964216057405525),(933,229254751543349),(934,123158724870213),(935,208915598770229),(936,3383607),(937,140203705983135),(942,1630363545428901930),(949,9372022453122037629098),(951,3383679),(954,3416405),(955,210564597612600),(958,1153045214564786336),(959,1720444883154198590),(961,186922882998277),(963,3416445),(964,136355146694762),(969,210015244378174),(970,1040455223880523926),(971,115465402853035462873514063),(972,14093884488296753127486),(974,1040432131384615062),(977,140754603008207),(978,130857387352233),(979,3121493),(983,4686036005156035461182),(987,210015244501047),(989,1720477324451766382),(990,1144050657008746559),(993,1153045214564942025),(995,140203236073635),(1001,25569280050),(1005,210015244632123),(1011,136355481845859),(1012,208915598639157),(1014,139650191056955),(1015,1116991672023973949),(1016,11806195461140892614685),(1017,93095921997267403016724516),(1020,9150512907099087233144),(1022,11806461176817845182512),(1023,227055728287797),(1024,140204713017532),(1025,1720444883154198587),(1027,1071983718196240547),(1029,103366643802266),(1031,136355146301539),(1032,10183039606441044516882),(1035,1724929240724054084),(1038,15436677241),(1039,1053942376483864633),(1042,1693479915943305304),(1045,3615976217997006635058),(1048,130857387237539),(1050,140204712976606),(1054,11363464597822077575204),(1055,15705358435),(1062,1153061706299465897),(1064,1396148323836420134),(1067,11585127268431583174682),(1068,1040435979876753577),(1069,15436030036),(1070,1720444883825385566),(1071,1711436585126076507),(1074,8523301081247567298711),(1079,139653412798585),(1081,13422764116),(1084,209465085984824),(1089,16980385973),(1090,140754468823260),(1091,14094370921041806483550),(1094,572015983461122098),(1102,8781713142958693646504),(1103,12544200349672429494291),(1106,8265114223706931101832),(1109,123156577591392),(1110,93695846661222974798356530),(1111,130857723322443),(1112,14094348400292474437726),(1115,1693419986049638456),(1116,17181958351),(1117,1153051260938977448),(1119,4686035998008136130619),(1120,13355938164705535516714),(1121,126455917781049),(1122,109963646017594),(1123,126458870571104),(1124,1035951067718426709),(1126,126458870571097),(1128,126456051998774),(1129,1715997914080157784)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457498,get4 s2457498 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457498 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (w 0x139c1ab83790755 0xcc410440958222 0x19410f8445030a 0x139c015804b08f6) (w 0xd3c24f40d188f6 0x61422281dd012a 0x34433e81eb00ca 0x444273804b01b2)) (q (w 0x1fc032409588f6 0x11ec025809500ff 0x11ec0258444812b 0x144188889c81a3) (w 0x25402580d1066a 0x2c07c405188f6 0x1bc0358188812b 0x1fa028c47b00a2))) (q (q (w 0xb02037c04b08f6 0x17cc39583f100aa 0x192400586ef0aa2 0x1a4037800b0e6e) (w 0x1be06c800500a2 0x1c7c36d85bf0e11 0xe4c2cc40d1883a 0x1e1c20e871f0e5a)) (q (w 0x15408380d10bc6 0x14034805100de 0x11ec025807f01b2 0x12e0058658800b) (w 0x1460a6803302e1 0x192034c88700c9 0x984037c0b5023e 0x1e1c2c284bd0712)))) (q (q (q (w 0xad41da839f0c06 0x41c15a83b500d2 0x1c3439180050e6e 0x22fc08340698016) (w 0xad41cf80690dde 0x1439187370e1a 0x8a404140698016 0x346005872a8107)) (q (w 0x1c3206cc00b0d95 0x2c37f40e98016 0x3d6005873681df 0x1b7a07cc00b09f9) (w 0x2c39840ff8016 0x45e005863a820b 0x1ad208fc00b0e45 0x2c3f341238016))) (q (q (w 0x49e0058372824b 0x1a0a094c00b0f11 0x2c33b412d8016 0x54e00587ee8273) (w 0x1fe20abc00b0f79 0x2c2b2415d8016 0x58600585fe82bf 0x203a085c00b0215)) (q (w 0x2c01a41698016 0x1e60058078806b 0x14ba0c1c00b0581 0x2c0ff41858016) (w 0x1944110835c8017 0x27e4618185013e 0x19440c281551185 0xd740a88864830f))))) (q (q (q (q (w 0x1afc01888c302a3 0x8840c3809f084e 0x27e1178651030a 0x1dc0aa803102a1) (w 0x41203bc03106fe 0x207c08241518cda 0x6262d282b6830f 0xc7a0c5c4eb05d1)) (q (w 0x88c03e418f8892 0x6463f9810480fb 0x81a0a4c2370291 0x216c0744197801e) (w 0x4e00980148347 0x20200ac2410295 0x9ca0a5c2170396 0x89c09141a582aa))) (q (q (w 0x3da0e5c73f01fe 0xe6410640f78fa6 0x178c10985e083bb 0x81e29380d883ff) (w 0x129421e824f0719 0x362104c5c50b0a 0x1224351420d884e 0x1afc17180d90852)) (q (w 0x312103c207041a 0x9aa062c02b091e 0x16142d3838903da 0x83417d8386841b) (w 0x1084091420d8b0a 0x1e4201882a8427 0x13ac1f9816300b6 0x41c1c8810502be)))) (q (q (q (w 0x90404b4219823e 0x200405880ab01ca 0x28401880fb0b06 0x4440038095041e) (w 0x16c0b1848508fa 0x44204bc4eb1172 0x25c26f84e10b62 0x8641b3836901de)) (q (w 0x57c275811f089a 0x1e94091409781d2 0x28606c8139045a 0x1ce087810d00e5) (w 0x180a055c42b0245 0xed43098391041a 0xfcc08f8117020e 0x3a422882b5020a))) (q (q (w 0x3960828453012e 0x3ba086c2350245 0x83e09181398856 0x48c215844901dd) (w 0x2940144219846a 0xa62f4879d0332 0x6660a6824309ad 0x1cc09980a10fe1)) (q (w 0x1e4c0cc846908e2 0x28606c811709ae 0x21405e80f109b5 0x18141c38389085e) (w 0x5942a285210b56 0x14842d583890192 0x11441f9811706aa 0xe4415a83b508a6)))))) (q (q (q (q (q (w 0x2f608f83f30986 0x112423481570a19 0xda407782e30826 0x47c08383b5017a) (w 0x41404b82b507e6 0x223205ec0e501d2 0xb6a064c11f076a 0xbf400082c9028e)) (q (w 0x7042c783f30eba 0xb6c20f802481e3 0x3c40bf811d0002 0x7040d885530b0e) (w 0x171c06482970532 0xfcc2d385c10a42 0x2c44683b90776 0xad408f810501a2))) (q (q (w 0xfcc29086050032 0x344072810508a6 0x604b82b5017a 0x342012c0ed01a1) (w 0x48c10c80bd8842 0x3260ab828b0b16 0xe603580670071 0x1ae0a687930381)) (q (w 0x3c62d1840306b1 0x19e12e880b00cd 0x81407180390186 0x113409d827d012e) (w 0xe607282b702be 0x41c1da83af06c5 0xe3c15a811f01fe 0x9f40338237016a)))) (q (q (q (w 0x1aa061c2b701b2 0x41a035c4d708e2 0x3fc078860506c6 0x4ec1c7811f046e) (w 0x30c044808d089a 0xad406c813b0072 0x25c07480e5056e 0x15f201cc44d02be)) (q (w 0x24413780c101aa 0x4cc2a081f90142 0x3442388073076a 0x1e4c26c819900d6) (w 0x45c00c84d7029a 0x8b4091406b83e2 0xd64203801300aa 0x4c1c881068027))) (q (q (w 0xbec0834013823e 0x90c2ab81af087e 0xa6c15e814f0266 0x7d40f98091032e) (w 0x157c2e285150026 0x181430186090b46 0x78c0f280ff00d6 0x45c064803903be)) (q (w 0x114c22883f3023e 0x3a40828097056a 0x1352000c00101ca 0x3fa009c3b5075e) (w 0xd141ec403983be 0xadc02680fe80d7 0x16cc1ed408983be 0xef40b84097870e))))) (q (q (q (q (w 0x10c40bd813309b6 0x94c12880b9016e 0x4441815e8143 0x3fc0b483b2816f) (w 0x30609182b704c6 0x9dc0ce84510141 0x1484301855b0ae2 0xad40b4874b0ffe)) (q (w 0x408281170c36 0x98c07f828d00f2 0x30e15b80b701b2 0x60c2ad840504ed) (w 0x41406180d107f2 0x2dc06c826301fe 0x2de0af8107056e 0x2862b886050141))) (q (q (w 0x10d4219826b04ad 0x30e1fd852107fa 0x7c07a80410001 0xd1c03a40b7816e) (w 0x56c0d4812a80eb 0xb2c27c80650996 0x78406180a08193 0xadc06c82610522)) (q (w 0xad402088830996 0x13e4083845108a6 0x45c226815f0316 0xe3c05b8001020a) (w 0x16140a0820c8143 0x30e14884db0c06 0x3561a3847f0935 0x113400084f91175)))) (q (q (q (w 0x39608983ea81c7 0x1c07281090261 0x2dc071815503b2 0x427c80a101aa) (w 0x427c84a3089a 0x10ac0934007889a 0x8ec10740e38816 0xd3407780e30436)) (q (w 0x216405987a481c7 0x3bc07180ab0476 0x35405b8007069a 0x1e226800109f2) (w 0x48c093823b02d5 0xadc06c81690cc2 0x9fc0d48283034e 0x133c05b840b000e))) (q (q (w 0x284226800109f2 0x764067400782be 0x108420f812301de 0x57c068844d09f2) (w 0x126a059c0070002 0x124c02780d5869a 0x13e405980b70316 0x344226800102be)) (q (w 0xdfc02740b3800e 0x1d41a384f907ca 0x11340af84f90166 0x1c06880a10002) (w 0x1d61f880d0800f 0x84a050c3990981 0x119427c834d005a 0x1322016c04f0596))))))) (q (q (q (q (q (q (w 0x2ce165846509f2 0x13e424e81db0181 0x39c06b40b788ca 0x9a405b84690152) (w 0x1c08b81f1030a 0x156c29085c7056e 0x1e421681690ba6 0x4406c40b781d2)) (q (w 0xb2c23284f9016e 0x2cc01680d1020e 0xb2c23280c88023 0x46008802d01a2) (w 0x180c0bc85c51181 0xb614884db0186 0x10ea059c7c3009d 0x1c08b843905e2))) (q (q (w 0x9341c440b7885a 0x30e20e86fa8183 0x802064c3b70381 0x109c37c40e38452) (w 0x1c9c14886e881cb 0x3c63db86d881cf 0x1b1a089c0550245 0x1baa08ec41d00c6)) (q (w 0x10a420e86a701d6 0xe5409f80c8824f 0x1ce03983e107be 0x44400681d90635) (w 0x13ac41a847d0f46 0x2e605c828e801b 0x11da064c8b10e5d 0xb5c05640dd81ba)))) (q (q (q (w 0x8c0c681ea815b 0x64a011c1ab00ca 0x8a4428412b84fa 0x1940c6876a8263) (w 0x8e13e812b0046 0x1bd2095c18f0401 0x10a421386ab01d6 0x84402187ba8267)) (q (w 0x13140c285670c06 0xffc0c886ec8087 0x10c2ae85a707e6 0x10e441812b098a) (w 0xb8c3ca83c706c1 0x26409e88b70e06 0x169c01b82310bc6 0x1bcc0f3822907e6))) (q (q (w 0x10c38886e30e6a 0x11aa021c0410d32 0x17843b787bb0b9a 0x49c372412b8bc6) (w 0x1eec04781e8824f 0x156c1de83bf03f6 0x6ec13185670c06 0x149c09385a70ba6)) (q (w 0x1a6409581a3116e 0x220c2628185107e 0x234402181070082 0x10e021886f0086) (w 0x1dbc3a8823f0439 0x22140e98026811f 0x116423c844709f2 0x1eea095c043004f))))) (q (q (q (q (w 0x1dbc3a8808f115a 0x74406780c2827f 0x22dc29381270ffa 0x6142bd85e10346) (w 0x1b6c1f885d28187 0x1a6426280c3027e 0x116421684f90082 0x41c0218883030a)) (q (w 0x10e095886f0256 0x35c05d846f03d1 0x614134867f0172 0x151c2e3888301b2) (w 0x129c29085670ab6 0x1e408385a70ba6 0x3a408b8041056e 0x41400380ff02ae))) (q (q (w 0x2e60218169056a 0x27408d85550a79 0x4b4128883d0176 0xb0c2b88563028a) (w 0x1484253830b006e 0x10415b8263020e 0x10b401380d107e2 0x220c06c81df030a)) (q (w 0x10c0ab80b901fe 0x2760da80c68087 0x10c22482350c2d 0x2ee02a83a88173) (w 0x164205cc0b90086 0xfcc33040c3819a 0x2e444180d8818f 0x33c063810c819f)))) (q (q (q (w 0x10415b81050086 0x171405b40c78172 0xe6c0f681ef0c06 0x45c016850d09b6) (w 0x4141fc8291000e 0xb41d880b2805b 0x31c068800b020e 0x3a427c8041056e)) (q (w 0x2e415a81050022 0xadc20b81128023 0x36401380d10082 0x10c05c80111106) (w 0x9e13e84ca8023 0x192016c15709ad 0x187a020c2e3100e 0x10a407286af02aa))) (q (q (w 0x39407586ae8087 0xed400884290167 0x41c1da88c7020e 0x10430b40b78022) (w 0x11a438486d5046a 0x1dbc26a885d0f6e 0x10c36c40418bc2 0x1dbc26a87b708d2)) (q (w 0x1aa021c0110bc2 0x1dd41c8836b062e 0x1ae2f585b90bc6 0x50403580430e3d) (w 0x65423785970082 0x13542f1858510ba 0x442f0876f0066 0xe4420e82148083)))))) (q (q (q (q (q (w 0x2dc020870b0e42 0x1dbc0838011047e 0x4cc42d40418bc2 0x10a405988c68087) (w 0x32c1c440b38022 0x168c05cc58506aa 0xf6c2a085b70b6a 0x184c23782b904ce)) (q (w 0xe4426a84d9047e 0x24c29b859c818f 0xf6404382f9068a 0x16e41aa80ad070e) (w 0xb542d185210b0a 0x31c30286030c0e 0xdac3378427045e 0x10c1f980b30722))) (q (q (w 0x21e02080b7020e 0x1ca411081fd030d 0x1c84094841d0cde 0x1040088043010e) (w 0x1b8c11a886e8083 0x21bc15781ce8087 0x178c3ba8107062e 0x10438880110e4e)) (q (w 0x73c2df8042810f 0x1043888727010e 0x8d410740418022 0xe240d680ca8087) (w 0x16142dc83550a86 0x180c30385a3054a 0x3fc26c86690c0a 0xad41da811702ae)))) (q (q (q (w 0x47c07482190722 0x5dc01a40878022 0xf64168829f0242 0xd4c1f188c1035a) (w 0x168c2e285b90cba 0x180c30382d50116 0x223420f80130c0a 0x45c068800b0632)) (q (w 0x21c1c883b5020a 0x41c15a81690002 0x44020811f01d2 0x9d4238843a8027) (w 0xbe412e81b302ea 0xe241c380b505f6 0x122c2dc827d0282 0x3642c285c50286))) (q (q (w 0x6ec3018607056e 0x55c07f84d90cd2 0xe4415a83b5022e 0xd6008811f01d2) (w 0x15409184490179 0x4c1b480ef006a 0x40828169020e 0x44020811f01d2)) (q (w 0x1c1c1b186d48027 0x1b9c1da8082806b 0x205a020c7070daa 0x2e2041c77f0722) (w 0xae425540878eea 0x21c2da85e307b6 0x1dfc17b823f0a82 0x22045c391076a))))) (q (q (q (q (w 0x16e40d64009873a 0x5e00b80208167 0x8636a836b0db1 0x441da8023118d) (w 0x4c0798013020e 0x2de20e80c8816b 0x1dda05cc5bf118d 0x4401180b7119a)) (q (w 0x192011c0b50026 0x8c0e5873d026e 0x8a43bb402384fa 0x1b440c486e90efe) (w 0x4401186990de6 0x1bc1c44023820e 0xd8c13e86030b0a 0x3fc15b83b50722))) (q (q (w 0x8c08f82b501d2 0x8e08380130022 0x17842d383f1011d 0xdba037c2970bc6) (w 0x1bc25580b900c6 0x1c1c36c86c503be 0x23e0c2842d076a 0x10741c8812f0429)) (q (w 0x17843b7803501e2 0x2e40d140358956 0x1edc302850f016b 0xd41b7802100c6) (w 0x3cc0c2842d011e 0x2de4578386811f 0x6ec05ec585024a 0xd8c1da83910c06)))) (q (q (q (w 0xad407480ff01b2 0x1ba047c08f023e 0xd41da86d903ce 0x4fc2f0406f8956) (w 0x18c0f381a30172 0x10b4037836f0042 0x161405b406f8496 0x200c36d860308f2)) (q (w 0x1b6420e83b50722 0x1bc12580410452 0x10411480208083 0x1063f680f300de) (w 0x200c33480bd0c05 0x3a407f83b50722 0x8c020811f056a 0x4c22c8011011e))) (q (q (w 0x22c10a4023820e 0x854401808a8083 0x1dfa037c3b50722 0x1dbc0f887070302) (w 0x23414a408f8bc2 0x4ec1c785a1016f 0x8c009845904fa 0x9541548102817b)) (q (w 0xe142688261057a 0x231a063c38f0736 0x31c1a9874d00c6 0x1ba407384d90fb6) (w 0x14542b780ad017a 0x17843b7823f0bda 0x1164011808f0f06 0x12ac2f187750026)))))))) (q (q (q (q (q (q (q (w 0x23c03781070022 0x12ac2f0876f047e 0x41c009842d0022 0x11241d4406f8046) (w 0x1bc1b78055011f 0x216a037c0230022 0x231a05ec6ab019a 0x1bc11986af019a)) (q (w 0x31e00880130046 0x1784097876f0081 0x25a020c391076a 0x22c15c80dd0656) (w 0x8fc3bf803309aa 0x32a045c391076a 0x6b41ec82c502ce 0xd541a983870712))) (q (q (w 0x168c2c285b90012 0x22c30286030c0e 0xd12045c391076a 0xb1419182ff08c2) (w 0xc241738585070e 0x200c14e80830c06 0xed41c8808b0522 0x4c21680bd018e)) (q (w 0x1bc1198023020e 0x15434886aa8107 0x4403782330106 0xb14156406f8046) (w 0xd4c1c380330a26 0x1dbc10a85b90012 0x17ac09787750b0a 0x261da85e30bc2)))) (q (q (q (w 0x1be03780f30025 0x742cf80b706a9 0xe4415a802304fa 0x1bc0748011023e) (w 0x14dc2ca4083820e 0x21419182ff0126 0x19741c4838705a2 0x168c2c2835506a6)) (q (w 0xa74302860305aa 0x10b404182b71006 0xe441da81f10026 0x3a415a8011023e) (w 0x92041c10700de 0x2161b480ef00c6 0x1bc08f80e90106 0x1be01180130022))) (q (q (w 0x231c21380630df1 0x104061885a8107 0x17843b78803085a 0x4c04f80830956) (w 0x1bc0088023020e 0x16bc0ea80868083 0x20e3ba835305a2 0x106009804101e5)) (q (w 0x1041b780630175 0x10601180130022 0x1dbc11f841f0429 0xe441da83170b3e) (w 0x1dd444f8082810f 0x7415c82808107 0x71401e80ad0b3e 0xf6c1ec80510576))))) (q (q (q (q (w 0x20c2be85b50f2e 0xed411f803309b2 0x20a00ec24b0722 0x7430186070166) (w 0x761c883b50496 0x33430180750b4d 0xadc01d880303c2 0x45c2168087003a)) (q (w 0x3a415a80d9023e 0x10408f80e9010a 0x4c083802300de 0x14d440840118022) (w 0xb442cd800301fa 0x16e40568353002e 0x1dd424581430b4e 0x4e05f80108007))) (q (q (w 0x107437a81c70e11 0x1b9c098813d084e 0x12ac2f087510026 0x5e00886d50452) (w 0x92410580db00cd 0x76231827d004e 0x178c2f580030b41 0x1ba436885bf0452)) (q (w 0xe21383f30c42 0x137c087846903fd 0x1ac2dc83b101fa 0x1b6405684270bd6) (w 0x166c10482f903ce 0xd4c16881ed03ae 0xfc1f985a703de 0x1b6a011c1070eea)))) (q (q (q (w 0x10740e58229001a 0x8a013c0110956 0x9c2f1877507ee 0x4408384eb0006) (w 0x118c1c781f1002e 0xe441801109d6 0x1bf42d38047107d 0x9c21381e70bc6)) (q (w 0x220c00186dd0dda 0xe00884eb003a 0xc00bc1630021 0xc00280108007) (w 0x16441b588aa8007 0x3ac2c8401d8006 0xdbc075801c8047 0x220c009401d8006))) (q (q (w 0x9e18e81cc8027 0x90401880e100a6 0x13ac35584630c4a 0xd9c0088709084a) (w 0xb72019c00306de 0x5bc05780b10406 0x1624120803109d6 0xdc1858099027a)) (q (w 0x4c0c4803306d6 0x84114801d107e 0xd9c008888306de 0x7600880050006) (w 0xdba019c18b0021 0xc00e80330526 0x71c09c40038022 0x42400682ed0246)))))) (q (q (q (q (q (w 0x13ac45c819b106a 0x7600188830022 0x2292019c2850021 0xde4018824101c2) (w 0xd5404684eb08c6 0xcc04a81830b3e 0x47c1c8841f01de 0x4408380e91106)) (q (w 0xc00e80d107e2 0xeb201bc01102c6 0x13ac23180e1004e 0x3bc44180310482) (w 0x3440098095083e 0xdc1b38011003a 0xd9407740138006 0x52c1b4802b0222))) (q (q (w 0x220c08f80a30102 0xc07480110026 0x186c0084003806e 0x3ec3be881c8027) (w 0x16f400d80330562 0x4c00884ed078a 0x9da00dc0110316 0x6fa00ec13504da)) (q (w 0x10e408c82ab0136 0xa2c2348065060e 0x5b400e85bd066e 0x159c2ad85c9033e) (w 0x3440db85d30a3e 0x1c08281690026 0x41c074811709da 0x6c07f81df030a)))) (q (q (q (w 0x140088003040e 0x4e008818b0022 0xb3c17681c70c2d 0x66c23e800d1172) (w 0x36008801309d6 0x20fc2d382850989 0x3404f84ab0bc6 0x2d200dc0110006)) (q (w 0x3441f85a70bc6 0x4c00d802103be 0x440028003040e 0x1582006c01102c6) (w 0x3ba00dc09104de 0x47c3ba83170b26 0x1b40884027820e 0xd0400884eb106a))) (q (q (w 0xec401385b507b2 0x66c23e8835059e 0x47c074839109d6 0x440838013001a) (w 0x3fc0ef81b6804f 0x81c0b1802b81a2 0x1408280270006 0x1ca019c00d0022)) (q (w 0xb5c1f1801d053e 0x6c41585c90ac6 0x77c0cf851f094e 0x107c1f8811701fe) (w 0x5c0c280d10722 0x41401985670b6a 0x41c01380050002 0x3a40088003040e))))) (q (q (q (q (w 0x6009800d023e 0x5f42be83d50919 0xa3413180470056 0x5a407f82b7098a) (w 0x140b18285020a 0xe44000836901de 0x3408b80e9023e 0xc10381070026)) (q (w 0xe08080018022 0x1b3400f8539020d 0x1dc0c2400d8002 0x109c11086a30d7e) (w 0x32008c4ab0852 0x3600885e30f0e 0x4620680a902b1 0x36006836d0d7e))) (q (q (w 0x17d2009c00101bd 0x3ac0804017803e 0x8bc00b80010026 0x2840834017801a) (w 0x8d436981df0037 0x7c1f984290d52 0xdb4008870102a2 0x36000800d002e)) (q (w 0x11e400bc83100c9 0x440068617003b 0x11f419b400d8266 0x44107402789e6) (w 0x1c0b4801a8057 0x3fc0ef802b003a 0x36407a80110086 0x36000800d01d2)))) (q (q (q (w 0x434e401b8a4e 0x4006869c8057 0x15405386da8067 0xffc0fb40378d62) (w 0xb34144807d080a 0xdc17986db0abe 0xc402a872f0c66 0xac1d4841d0852)) (q (w 0x6c006834d06fe 0x1b6a00dc00d103a 0x107426081df00aa 0xcc1cc801f0752) (w 0x1441f8107040e 0x3442d800d0036 0x3fc00680248037 0xce00d80d903be))) (q (q (w 0x156c0a980570975 0x36407a85d30be6 0x3406883f10002 0x612019c0330036) (w 0x6c068803301da 0x784044400d801a 0xd441e4401b8002 0x1ec08e801e8067)) (q (w 0xde00086cd0d8a 0x4a01dc07b0d5d 0x18c00f403d81d6 0x1e1c01b803d0e9e) (w 0xf600684ab0bc6 0xac20e802f0e3d 0x178c3c38037007a 0x17201ec00d0956))))))) (q (q (q (q (q (q (w 0x841f881df0066 0x1abc07580550e3e 0xdac31787250852 0x11c46340338002) (w 0xf41b580330e4e 0x216a019c00d006e 0x8e04f80330046 0x1e1c001802f01c9)) (q (w 0xdbc28c84ab0bc6 0xbe04f800d0046 0x8e017802310e5 0x18c00381690981) (w 0x407a811f073e 0xbc2248038805f 0xda41a9402f81d2 0x168c01780ef02c2))) (q (q (w 0x3a41cf87e90bf2 0x3408f80f501b2 0xb2017c0010046 0x34400584210226) (w 0x1dbc03482b5005e 0x3a41cf87e90be6 0x3408f80f501b2 0x282016c0010046)) (q (w 0x5a401681070036 0x3640748069000e 0x4006802301ea 0x127c0e181a0801b) (w 0x11e4223834d01aa 0x7c23c81bc8037 0x43784023889a 0xbe00086b6805b)))) (q (q (q (w 0x1c92019c0010e75 0x439640378002 0xf6000870e8073 0x3e201fc00101e9) (w 0x43a040418002 0x146000810a8087 0x1a2026c0010099 0x21e425e40018002)) (q (w 0x12e41cc870680a7 0xe7c1fb405790be 0x107438f870900f6 0xdac25585e30eea) (w 0x174202ec7090e3e 0xe640298015802a 0xea440e805d020e 0x100420e870904ca))) (q (q (w 0x15a029c00d0056 0x126202ec5e30f0e 0xc442682f304f6 0x19e279834d06fe) (w 0x62424488031155 0x1dbc25581070392 0xfa42fc85f30a1e 0x14c171806300a6)) (q (w 0x17602e84aa80c7 0x44031804700a5 0x74029406380a6 0x172034c0630c2e) (w 0x994462405d86de 0x7c3c384bb00d7 0x135c04e885680db 0x15b415e82bf0f32))))) (q (q (q (q (w 0x17cc34c87030da6 0x8d408383d106da 0x5441b7813307a6 0x12ac30b88c500d6) (w 0x1b42be85e30c06 0x1a400f806300a6 0x1ae3e3806480d3 0x112034c06900a6)) (q (w 0x185a022c47d018a 0x22031c06300d2 0xed41c884ab00be 0x3042d3405f86d6) (w 0x178c3bf83f30b0a 0xe4425587770012 0x4401b836b076a 0xb40298107007a))) (q (q (w 0x18c00180630066 0x10a4035802e8013 0x18c0298009005b 0x2411488d08013) (w 0x5600a800c805f 0x32017c0bb005d 0x56c03240298052 0xce006802f042e)) (q (w 0x38c00480eb0e7d 0x260048033005e 0x2072017c469002d 0x10740214033846a) (w 0xf6075885a806f 0xde01b88d305c1 0xd2015c0eb0055 0xdc1da8229085a)))) (q (q (q (w 0x1074464871f0db6 0x154038803d01d6 0xf60198035820e 0x394439805f00f5) (w 0xf401a810701c6 0x209201ac03501a6 0xe641a987750bc6 0x3ac0a4885b002a)) (q (w 0xdfc01882f3059a 0xd4083800d069a 0xa5c01787ae806b 0xdb400e86d3003e) (w 0x178c0078048805f 0xe6401784ab0b42 0x2074019887301c6 0x3e083803501a6))) (q (q (w 0xe00780030056 0x8c214803b0d55 0xc047873f0752 0x3e00186170082) (w 0x6e226801b003d 0x3c00180110751 0xc00980030c2e 0xdc05c80208007)) (q (w 0x15c2fc850f0346 0x240268107003e 0x172007c003000a 0x134083804701c6) (w 0xc002801f0012 0xb401c400f801e 0x1640078003083a 0x32001c0030012)))))) (q (q (q (q (q (w 0x4dc00640098482 0x4e2f4800c801f 0x3200fc79d0019 0x18040064021822a) (w 0x8e001803e801b 0x41a015c003022d 0xfc402a807901ee 0x3a415b826501a2)) (q (w 0x34410980030046 0x2c3d7402d8006 0x3a4000839f000e 0x47c15a805502ae) (w 0x34410980030046 0xc4c19e400b8006 0xc401082f30542 0x62010c375069a))) (q (q (w 0x8402481050c06 0x55c0838061002a 0x34415a805501d2 0xac001800b005a) (w 0xc06882130046 0x17cc1fc81828017 0x8c06883930972 0xc01240158006)) (q (w 0x12543a986148033 0x3c1778173001a 0xde4004803100ca 0x41400c801500b6) (w 0x47c20f80ef020e 0x2c002800701a2 0xc06882130006 0x13c033804a800b)))) (q (q (q (w 0xc005800501a2 0x2940d2815c800b 0x1400f80130052 0x4e2004c0ab0006) (w 0x33400081230036 0x8c0018005000e 0x3622480048017 0x47c02b87a7062d)) (q (w 0x3e001802301d2 0x3c00280450011 0x41c005800d01de 0x11c00240098006) (w 0xf0415a800f01de 0x1c00480ff023e 0x8c00181070002 0x1edc0ee86028003))) (q (q (w 0x2e001802301d2 0x3742fc85690371 0xadc03c80510aa2 0x41c1cc80050816) (w 0x8c00480ff01d2 0xef41df807f0006 0x11e400e81cb0016 0x41c2268007089e)) (q (w 0x2415a800501fe 0x48a003c0030046 0x1ebc234842b002e 0xe6400880ef000e) (w 0x1400080e9020e 0xc0048157056a 0x400280270046 0x0))))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H3 := by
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
  have Z22 := (m.upC 0 1 [1, 16] (by decide))
  have Z26 := (m.upC 0 1 [2, 16] (by decide))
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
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
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
  have Z664 := (m.upC 13 1 [12, 9, 5] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z668 := (m.upC 13 1 [12, 5, 45] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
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
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1076 := (m.upC 21 0 [17, 5, 53] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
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
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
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
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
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
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1496 := (m.upC 29 0 [31, 21, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
  have Z1506 := (m.lowC 29 0 [28, 25, 21, 13, 61] (by decide))
  have Z1512 := (m.upC 29 1 [28, 25, 21] (by decide))
  have Z1513 := (m.upC 29 1 [28, 25, 13] (by decide))
  have Z1514 := (m.upC 29 1 [28, 25, 61] (by decide))
  have Z1516 := (m.upC 29 1 [28, 21, 61] (by decide))
  have Z1517 := (m.upC 29 1 [28, 13, 61] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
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
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1923 := (m.upC 37 0 [33, 45, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1925 := (m.upC 37 0 [45, 53, 5] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1938 := (m.upC 37 1 [36, 33, 5] (by decide))
  have Z1940 := (m.upC 37 1 [36, 45, 5] (by decide))
  have Z1941 := (m.upC 37 1 [36, 53, 5] (by decide))
  have Z1944 := (m.upC 37 1 [39, 33, 5] (by decide))
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1950 := (m.upC 37 1 [33, 53, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1997 := (m.upC 38 1 [36, 34, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2002 := (m.upC 38 1 [34, 46, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2005 := (m.lowC 38 1 [39, 36, 34, 46, 54] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2093 := (m.upC 40 1 [41, 42, 56] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2255 := (m.upC 43 1 [42, 47, 59] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2257 := (m.upC 43 1 [42, 35, 59] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2413 := (m.upC 46 1 [47, 42, 38] (by decide))
  have Z2414 := (m.upC 46 1 [47, 42, 62] (by decide))
  have Z2415 := (m.upC 46 1 [47, 42, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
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
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2655 := (m.upC 51 0 [50, 59, 35] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2834 := (m.upC 54 1 [55, 52, 62] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2841 := (m.upC 54 1 [55, 62, 22] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3262 := (m.lowC 62 1 [63, 58, 54, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3296 := (m.upC 63 1 [62, 59, 47] (by decide))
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
  have Z3355 := (m.bitC 3 3 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3378 := (m.bitC 5 4 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3595 := (m.bitC 28 4 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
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
  have Z3878 := (m.bitC 61 4 (by decide))
  have Z3879 := (m.bitC 61 5 (by decide))
  have Z3880 := (m.bitC 62 0 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3882 := (m.bitC 62 1 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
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
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3958 := (m.pairC 2 1 41 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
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
  intro h32 h50 h52 h58 h59 h61 h64 h76 h105 h107 h114 h120 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u105 := posOk (f:=f) (i:=105) ((cell (p:=z) (x:=40) (s:=1) (by decide) (by decide)).mpr h105)
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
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
  have u41 := (R u105 Z2064 105)
  have u43 := (R u107 Z2170 107)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u121 (R u105 Z2933 105) 121)
  have u113 := (R u121 (R u105 Z2942 105) 121)
  have u89 := (R u121 (R u105 Z2944 105) 121)
  have u5 := Z3893
  have u69 := Z3894
  have u106 := (R u121 (R u107 (R u105 Z2093 105) 107) 121)
  have u109 := (R u121 (R u107 (R u105 Z2102 105) 107) 121)
  have u97 := (R u121 (R u107 (R u105 Z2104 105) 107) 121)
  have u73 := (R u121 (R u107 (R u105 Z2106 105) 107) 121)
  have good : Claims4 f s2457498 := ⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z1295 u58 58),(R u50 Z2547 50),Z3881⟩,⟨(R u71 (R u70 Z345 70) 71),Z1517,(R u120 Z2839 120),Z3991⟩,⟨(R u71 Z726 71),(R (R (R Z1900 u69 69) u97 97) u109 109),Z3318,Z4111⟩,⟨(R Z1027 u5 5),(R u76 Z2268 76),Z3617,(R Z1027 u5 5)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1375,(R u52 (R u50 Z2651 50) 52),Z3911⟩,⟨(R u107 (R u76 Z507 76) 107),Z1553,(R u120 (R Z2910 u116 116) 120),Z4014⟩,⟨(R u1 Z809 1),(R u70 Z1951 70),Z3376,Z4142⟩,⟨(R u70 Z1086 70),Z2342,Z3708,(R u70 Z1086 70)⟩⟩,⟨⟨(R u70 Z271 70),(R u76 Z1415 76),Z2729,Z3937⟩,⟨(R Z606 u5 5),(R (R u32 Z1612 32) u64 64),(R (R Z3184 u58 58) u64 64),(R Z4052 u106 106)⟩,⟨Z909,Z2011,Z3443,Z909⟩,⟨(R u71 Z1144 71),(R Z2404 u43 43),Z3786,(R u71 Z1144 71)⟩⟩,⟨⟨(R u71 Z302 71),Z1481,Z2788,Z3964⟩,⟨(R u70 Z674 70),Z1778,(R (R Z3259 u123 123) u125 125),Z4075⟩,⟨Z951,(R u107 (R u105 Z2209 105) 107),Z3569,Z951⟩,⟨(R u57 Z1223 57),(R Z2461 u64 64),Z3858,(R u57 Z1223 57)⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u69 69) u73 73) u97 97),(R (R Z1319 u89 89) u122 122),(R (R u50 Z2566 50) u58 58),Z3886⟩,⟨(R u1 Z379 1),(R Z1533 u96 96),Z2844,(R Z3998 u109 109)⟩,⟨(R u71 Z732 71),(R u6 Z1918 6),Z3323,(R Z4117 u106 106)⟩,⟨Z1043,(R (R Z2299 u41 41) u61 61),Z3647,Z1043⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),(R u32 Z1382 32),(R u52 (R u50 Z2662 50) 52),(R Z3918 u106 106)⟩,⟨(R u76 Z574 76),Z1575,Z3052,Z4036⟩,⟨(R u65 Z830 65),(R u7 Z1973 7),Z3385,Z4153⟩,⟨(R u70 Z1100 70),Z2369,Z3735,(R u70 Z1100 70)⟩⟩,⟨⟨(R u70 Z275 70),(R Z1423 u96 96),(R (R Z2751 u113 113) u125 125),Z3946⟩,⟨(R u6 Z638 6),(R u1 Z1653 1),(R (R Z3205 u122 122) u125 125),Z4058⟩,⟨Z921,(R u120 Z2049 120),Z3469,Z921⟩,⟨(R u71 Z1152 71),Z2416,Z3806,(R u71 Z1152 71)⟩⟩,⟨⟨(R u71 Z310 71),Z1487,Z2806,Z3970⟩,⟨(R u7 Z688 7),Z1821,Z3291,Z4082⟩,⟨Z972,Z2234,Z3575,Z972⟩,⟨(R u57 Z1231 57),Z2484,Z3862,(R u57 Z1231 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1344 u59 59),Z2639,Z3901⟩,⟨Z440,(R u32 Z1538 32),Z2850,Z4004⟩,⟨(R Z761 u12 12),(R u70 Z1935 70),Z3335,(R Z4122 u106 106)⟩,⟨(R Z1053 u69 69),Z2330,Z3665,(R Z1053 u69 69)⟩⟩,⟨⟨(R u76 Z187 76),Z1390,Z2704,Z3924⟩,⟨(R u76 Z578 76),(R Z1581 u96 96),(R (R Z3101 u122 122) u123 123),Z4042⟩,⟨Z856,(R u71 Z1988 71),Z3412,Z4159⟩,⟨(R u7 Z1116 7),Z2382,Z3756,(R u7 Z1116 7)⟩⟩,⟨⟨(R u70 Z279 70),(R Z1450 u61 61),(R u50 Z2759 50),Z3950⟩,⟨(R u6 Z648 6),(R u50 Z1701 50),(R (R Z3209 u122 122) u125 125),Z4063⟩,⟨Z929,Z2130,Z3512,Z929⟩,⟨Z1163,Z2435,Z3830,Z1163⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u32 Z1494 32),Z2821,Z3977⟩,⟨(R u7 Z700 7),(R Z1850 u116 116),Z3296,Z4088⟩,⟨(R Z1002 u116 116),(R u107 Z2254 107),Z3593,(R Z1002 u116 116)⟩,⟨Z1269,(R u57 (R u50 Z2490 50) 57),Z3868,Z1269⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),(R (R Z1371 u89 89) u123 123),(R (R Z2645 u116 116) u123 123),Z3907⟩,⟨Z474,(R u32 Z1543 32),(R u120 Z2900 120),Z4010⟩,⟨Z792,(R u70 Z1944 70),Z3355,(R Z4137 u109 109)⟩,⟨(R u6 Z1073 6),Z2335,Z3690,(R u6 Z1073 6)⟩⟩,⟨⟨(R u6 Z257 6),Z1405,(R Z2721 u61 61),Z3930⟩,⟨Z596,(R u32 Z1593 32),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4047⟩,⟨(R Z894 u114 114),(R u71 Z2002 71),Z3424,Z4166⟩,⟨(R u7 Z1129 7),Z2390,Z3762,(R u7 Z1129 7)⟩⟩,⟨⟨(R u7 Z287 7),(R (R Z1476 u89 89) u125 125),(R u120 Z2781 120),(R Z3958 u106 106)⟩,⟨(R u70 Z667 70),(R (R (R Z1744 u97 97) u106 106) u114 114),(R (R (R Z3234 u59 59) u61 61) u64 64),Z4069⟩,⟨Z937,(R (R Z2142 u41 41) u58 58),Z3546,Z937⟩,⟨(R u120 Z1196 120),(R Z2456 u64 64),Z3839,(R u120 Z1196 120)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1512,(R u120 Z2833 120),Z3983⟩,⟨(R u71 Z717 71),Z1866,(R u120 Z3304 120),Z4105⟩,⟨Z1013,(R u107 (R u76 Z2258 76) 107),Z3613,Z1013⟩,⟨(R Z1291 u58 58),(R u57 Z2499 57),Z3876,(R Z1291 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1312,(R u52 (R u50 Z2553 50) 52),Z3882⟩,⟨(R u1 Z370 1),Z1525,(R u120 Z2840 120),Z3992⟩,⟨(R u71 Z727 71),Z1905,Z3319,Z4112⟩,⟨Z1035,(R u76 Z2269 76),Z3619,Z1035⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u32 Z1376 32),(R u52 Z2655 52),Z3912⟩,⟨(R u107 (R u76 Z510 76) 107),Z1571,(R u120 (R Z2911 u116 116) 120),Z4032⟩,⟨(R u1 Z811 1),(R u7 Z1962 7),Z3378,Z4144⟩,⟨(R u70 Z1089 70),Z2343,Z3710,(R u70 Z1089 70)⟩⟩,⟨⟨(R u70 Z272 70),Z1416,Z2736,Z3938⟩,⟨(R (R (R Z628 u69 69) u73 73) u109 109),(R (R u32 Z1613 32) u64 64),Z3198,(R Z4054 u109 109)⟩,⟨Z913,Z2022,Z3445,Z913⟩,⟨(R u71 Z1146 71),(R u107 Z2413 107),Z3801,(R u71 Z1146 71)⟩⟩,⟨⟨(R u71 Z303 71),(R u32 Z1482 32),(R u120 Z2793 120),Z3967⟩,⟨(R u70 Z677 70),(R u107 Z1780 107),(R (R Z3260 u123 123) u125 125),Z4076⟩,⟨Z952,(R u107 Z2214 107),Z3570,Z952⟩,⟨(R u57 Z1225 57),Z2473,Z3859,(R u57 Z1225 57)⟩⟩⟩,⟨⟨⟨Z35,(R (R Z1320 u89 89) u122 122),Z2594,Z3896⟩,⟨(R u1 Z385 1),Z1534,Z2845,Z3999⟩,⟨Z739,(R u6 Z1923 6),Z3328,(R Z4118 u106 106)⟩,⟨Z1045,(R Z2300 u61 61),Z3656,Z1045⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1384,(R u52 (R u50 Z2663 50) 52),(R Z3921 u109 109)⟩,⟨(R u76 Z575 76),Z1576,(R (R (R Z3075 u58 58) u59 59) u64 64),(R Z4037 u106 106)⟩,⟨(R (R Z840 u89 89) u113 113),(R u7 Z1974 7),Z3386,Z4155⟩,⟨(R u70 Z1103 70),Z2371,Z3737,(R u70 Z1103 70)⟩⟩,⟨⟨(R u70 Z276 70),Z1428,(R (R Z2752 u113 113) u125 125),Z3947⟩,⟨(R u6 Z641 6),(R u1 Z1659 1),(R (R Z3206 u122 122) u125 125),Z4060⟩,⟨Z925,(R u120 Z2051 120),Z3470,Z925⟩,⟨(R u71 Z1153 71),Z2418,Z3823,(R u71 Z1153 71)⟩⟩,⟨⟨(R u71 Z311 71),Z1488,Z2817,Z3973⟩,⟨(R u7 Z691 7),(R Z1846 u116 116),(R u120 Z3292 120),Z4084⟩,⟨(R Z999 u116 116),Z2235,Z3579,(R Z999 u116 116)⟩,⟨(R u57 Z1232 57),Z2485,Z3863,(R u57 Z1232 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1345 u59 59),(R (R (R Z2641 u113 113) u116 116) u123 123),Z3902⟩,⟨(R Z442 u12 12),(R u32 Z1539 32),Z2858,Z4005⟩,⟨(R u76 Z772 76),(R u70 Z1938 70),Z3337,(R Z4132 u109 109)⟩,⟨(R u6 Z1060 6),Z2332,Z3666,(R u6 Z1060 6)⟩⟩,⟨⟨Z190,(R u32 Z1393 32),Z2706,Z3927⟩,⟨(R u76 Z579 76),(R Z1584 u96 96),(R (R (R Z3102 u116 116) u122 122) u123 123),Z4043⟩,⟨(R u50 Z860 50),(R u71 Z1993 71),Z3415,Z4160⟩,⟨(R u7 Z1118 7),Z2384,Z3758,(R u7 Z1118 7)⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R Z1451 u61 61),(R u50 Z2760 50),Z3952⟩,⟨(R u6 Z650 6),Z1704,Z3211,Z4065⟩,⟨Z931,(R (R Z2138 u41 41) u58 58),Z3519,Z931⟩,⟨(R u32 Z1168 32),Z2439,Z3833,(R u32 Z1168 32)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u32 Z1496 32),Z2823,Z3978⟩,⟨(R u7 Z701 7),(R Z1851 u116 116),(R u120 Z3298 120),Z4089⟩,⟨(R Z1003 u116 116),(R u107 Z2255 107),Z3595,(R Z1003 u116 116)⟩,⟨Z1272,(R u57 (R u50 Z2493 50) 57),Z3873,Z1272⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R (R Z1372 u89 89) u123 123),(R (R Z2646 u113 113) u123 123),Z3908⟩,⟨Z486,(R u32 Z1544 32),(R u120 (R Z2906 u116 116) 120),Z4011⟩,⟨(R u1 Z798 1),(R u70 Z1947 70),Z3372,(R Z4138 u109 109)⟩,⟨(R u6 Z1074 6),Z2336,Z3691,(R u6 Z1074 6)⟩⟩,⟨⟨(R u6 Z261 6),(R u76 Z1409 76),(R Z2722 u61 61),Z3933⟩,⟨Z599,(R u32 Z1595 32),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4048⟩,⟨(R Z896 u114 114),(R u71 Z2003 71),Z3425,Z4167⟩,⟨(R u7 Z1130 7),Z2392,Z3763,(R u7 Z1130 7)⟩⟩,⟨⟨(R u7 Z295 7),(R (R Z1477 u89 89) u125 125),(R u120 Z2782 120),(R Z3961 u109 109)⟩,⟨(R u70 Z668 70),(R Z1768 u43 43),(R (R Z3237 u59 59) u61 61),Z4071⟩,⟨Z939,(R Z2143 u58 58),Z3563,Z939⟩,⟨(R u120 Z1202 120),(R Z2458 u64 64),Z3840,(R u120 Z1202 120)⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1513,(R u120 Z2834 120),Z3984⟩,⟨(R u71 Z720 71),Z1869,(R u120 Z3307 120),Z4107⟩,⟨Z1019,(R u107 (R u76 Z2259 76) 107),Z3614,Z1019⟩,⟨(R Z1292 u58 58),(R u57 Z2505 57),Z3878,(R Z1292 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R (R Z1317 u89 89) u122 122),(R u52 (R u50 Z2554 50) 52),Z3883⟩,⟨(R u1 Z373 1),Z1526,(R u120 Z2841 120),(R Z3994 u106 106)⟩,⟨(R u71 Z729 71),(R u6 Z1912 6),Z3320,(R (R Z4114 u106 106) u109 109)⟩,⟨Z1037,Z2280,Z3620,Z1037⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1379,(R u52 Z2656 52),Z3916⟩,⟨(R u107 Z519 107),Z1572,(R u57 Z2927 57),Z4033⟩,⟨(R u65 Z821 65),(R u7 Z1967 7),Z3382,Z4145⟩,⟨(R u70 Z1091 70),Z2345,Z3713,(R u70 Z1091 70)⟩⟩,⟨⟨(R u70 Z273 70),(R u76 Z1417 76),(R (R Z2747 u113 113) u125 125),Z3941⟩,⟨Z633,(R u1 Z1647 1),Z3199,Z4055⟩,⟨Z916,(R Z2034 u56 56),Z3446,Z916⟩,⟨(R u71 Z1148 71),(R u107 Z2414 107),Z3803,(R u71 Z1148 71)⟩⟩,⟨⟨(R u71 Z308 71),(R u32 Z1485 32),(R u120 Z2794 120),Z3968⟩,⟨(R u70 Z679 70),(R u107 Z1789 107),(R Z3262 u123 123),Z4078⟩,⟨(R u52 Z958 52),(R (R u107 Z2221 107) u123 123),Z3572,(R u52 Z958 52)⟩,⟨(R u57 Z1226 57),Z2482,Z3860,(R u57 Z1226 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1322,(R u52 Z2601 52),Z3897⟩,⟨Z421,(R u32 Z1535 32),Z2846,Z4000⟩,⟨(R u32 Z749 32),(R u6 Z1924 6),Z3331,(R Z4120 u106 106)⟩,⟨Z1048,(R (R Z2301 u41 41) u61 61),Z3661,Z1048⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),(R u32 Z1386 32),Z2700,(R Z3922 u109 109)⟩,⟨(R u76 Z576 76),Z1578,(R (R (R Z3099 u116 116) u122 122) u123 123),(R Z4039 u109 109)⟩,⟨Z845,(R u7 Z1976 7),Z3388,Z4156⟩,⟨Z1110,(R (R Z2377 u106 106) u109 109),Z3739,Z1110⟩⟩,⟨⟨(R u70 Z277 70),Z1440,Z2753,Z3948⟩,⟨(R u6 Z644 6),Z1693,(R (R Z3207 u122 122) u125 125),Z4061⟩,⟨Z926,(R u120 Z2054 120),Z3498,Z926⟩,⟨(R u71 Z1155 71),(R u107 Z2425 107),Z3824,(R u71 Z1155 71)⟩⟩,⟨⟨(R u71 Z312 71),(R u32 Z1492 32),Z2818,Z3974⟩,⟨(R u7 Z694 7),Z1847,Z3293,Z4085⟩,⟨(R Z1000 u116 116),Z2237,Z3589,(R Z1000 u116 116)⟩,⟨(R u57 Z1234 57),Z2486,Z3864,(R u57 Z1234 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),(R Z1347 u59 59),(R (R (R Z2642 u113 113) u116 116) u123 123),Z3905⟩,⟨(R u76 Z459 76),(R u32 Z1540 32),(R u120 Z2894 120),Z4006⟩,⟨(R u76 Z778 76),(R u70 Z1940 70),Z3339,(R Z4134 u109 109)⟩,⟨(R u6 Z1063 6),Z2333,Z3670,(R u6 Z1063 6)⟩⟩,⟨⟨(R u6 Z255 6),Z1403,Z2707,Z3928⟩,⟨Z580,(R Z1585 u96 96),(R (R Z3103 u116 116) u123 123),Z4045⟩,⟨(R u50 Z863 50),(R u71 Z1997 71),Z3417,Z4161⟩,⟨(R u7 Z1120 7),Z2385,Z3759,(R u7 Z1120 7)⟩⟩,⟨⟨(R u7 Z285 7),(R Z1452 u61 61),(R u50 Z2770 50),Z3955⟩,⟨Z656,(R u50 Z1707 50),(R (R (R Z3232 u59 59) u61 61) u64 64),(R Z4066 u106 106)⟩,⟨Z933,(R (R Z2140 u41 41) u58 58),Z3522,Z933⟩,⟨(R Z1186 u56 56),Z2442,Z3835,(R Z1186 u56 56)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R u32 Z1497 32),Z2824,Z3981⟩,⟨(R u7 Z704 7),Z1852,(R u120 Z3301 120),(R Z4102 u106 106)⟩,⟨Z1004,(R u107 (R u76 Z2256 76) 107),Z3596,Z1004⟩,⟨Z1275,(R u57 (R u50 Z2496 50) 57),Z3874,Z1275⟩⟩⟩,⟨⟨⟨Z88,(R Z1373 u123 123),(R u52 (R u50 Z2649 50) 52),Z3909⟩,⟨(R (R Z496 u12 12) u43 43),Z1547,(R u120 (R Z2907 u116 116) 120),Z4012⟩,⟨(R u1 Z804 1),(R u70 Z1949 70),Z3373,(R Z4139 u109 109)⟩,⟨(R u6 Z1076 6),Z2340,Z3696,(R u6 Z1076 6)⟩⟩,⟨⟨(R u6 Z263 6),Z1410,(R Z2725 u61 61),Z3934⟩,⟨(R Z601 u5 5),(R (R u32 Z1609 32) u64 64),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4049⟩,⟨Z898,(R u71 Z2004 71),Z3427,Z898⟩,⟨(R u71 Z1139 71),Z2396,Z3775,(R u71 Z1139 71)⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R Z1479 u89 89) u125 125),(R u120 Z2783 120),(R Z3962 u109 109)⟩,⟨(R u70 Z670 70),(R Z1772 u43 43),Z3247,Z4072⟩,⟨Z945,(R u107 (R u105 Z2197 105) 107),Z3564,Z945⟩,⟨(R Z1210 u96 96),(R Z2459 u64 64),Z3841,(R Z1210 u96 96)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1514,(R u120 Z2837 120),Z3986⟩,⟨(R u71 Z721 71),(R Z1874 u5 5),(R Z3313 u96 96),Z4108⟩,⟨Z1022,Z2266,Z3615,Z1022⟩,⟨(R Z1293 u58 58),(R u57 Z2506 57),Z3879,(R Z1293 u58 58)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),(R (R Z1318 u89 89) u122 122),(R u50 Z2560 50),Z3885⟩,⟨(R u1 Z376 1),(R Z1528 u96 96),Z2843,(R Z3997 u109 109)⟩,⟨(R u71 Z730 71),(R u6 Z1915 6),Z3321,(R Z4115 u106 106)⟩,⟨Z1041,(R (R Z2297 u41 41) u61 61),Z3645,Z1041⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u32 Z1380 32),(R u52 (R u50 Z2661 50) 52),(R Z3917 u106 106)⟩,⟨(R u76 Z559 76),Z1573,(R (R (R (R u57 (R Z2929 u41 41) 57) u58 58) u59 59) u61 61),Z4034⟩,⟨(R u65 Z824 65),(R u7 Z1968 7),Z3384,Z4146⟩,⟨(R u70 Z1097 70),Z2348,Z3733,(R u70 Z1097 70)⟩⟩,⟨⟨(R u70 Z274 70),(R u76 Z1421 76),(R (R Z2748 u113 113) u125 125),Z3945⟩,⟨(R u6 Z635 6),(R u1 Z1650 1),Z3204,Z4057⟩,⟨Z919,(R u120 Z2045 120),Z3452,Z919⟩,⟨(R u71 Z1150 71),(R u107 Z2415 107),Z3805,(R u71 Z1150 71)⟩⟩,⟨⟨(R u71 Z309 71),Z1486,(R Z2804 u114 114),Z3969⟩,⟨Z686,(R u52 Z1811 52),(R (R Z3263 u123 123) u125 125),(R Z4079 u106 106)⟩,⟨(R u52 Z964 52),Z2223,Z3574,(R u52 Z964 52)⟩,⟨(R u57 Z1229 57),Z2483,Z3861,(R u57 Z1229 57)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1343,(R Z2620 u59 59),Z3898⟩,⟨Z431,(R u32 Z1537 32),Z2849,Z4003⟩,⟨(R u32 Z755 32),(R u6 Z1925 6),Z3333,(R Z4121 u106 106)⟩,⟨(R Z1051 u69 69),Z2329,Z3663,(R Z1051 u69 69)⟩⟩,⟨⟨(R Z162 u12 12),(R u32 Z1388 32),Z2703,Z3923⟩,⟨(R u76 Z577 76),Z1579,(R (R (R Z3100 u116 116) u122 122) u123 123),Z4040⟩,⟨(R u50 Z854 50),(R u7 Z1978 7),Z3390,Z4157⟩,⟨(R u7 Z1113 7),(R (R Z2380 u106 106) u109 109),Z3754,(R u7 Z1113 7)⟩⟩,⟨⟨(R u70 Z278 70),Z1445,(R u50 Z2758 50),Z3949⟩,⟨(R u6 Z647 6),Z1698,(R Z3208 u125 125),Z4062⟩,⟨Z928,Z2059,Z3501,Z928⟩,⟨(R u71 Z1156 71),(R u107 Z2427 107),Z3825,(R u71 Z1156 71)⟩⟩,⟨⟨(R u71 Z313 71),(R u32 Z1493 32),Z2820,Z3976⟩,⟨(R u7 Z695 7),(R Z1849 u116 116),(R u120 Z3295 120),Z4087⟩,⟨(R Z1001 u116 116),Z2240,Z3591,(R Z1001 u116 116)⟩,⟨(R u57 Z1235 57),Z2487,Z3866,(R u57 Z1235 57)⟩⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),(R (R Z1370 u89 89) u123 123),(R (R (R Z2644 u113 113) u116 116) u123 123),Z3906⟩,⟨(R (R Z472 u73 73) u106 106),(R u32 Z1541 32),(R u120 Z2899 120),Z4009⟩,⟨(R Z789 u96 96),(R u70 Z1941 70),Z3341,(R Z4135 u109 109)⟩,⟨(R u6 Z1069 6),Z2334,Z3689,(R u6 Z1069 6)⟩⟩,⟨⟨(R u6 Z256 6),(R u76 Z1404 76),Z2713,Z3929⟩,⟨Z590,(R u32 Z1590 32),Z3158,Z4046⟩,⟨Z873,(R u71 Z2000 71),Z3420,Z4165⟩,⟨(R u7 Z1126 7),Z2386,Z3760,(R u7 Z1126 7)⟩⟩,⟨⟨(R u7 Z286 7),(R Z1454 u61 61),(R u50 Z2771 50),Z3956⟩,⟨(R u70 Z664 70),(R u50 Z1710 50),(R (R (R Z3233 u59 59) u61 61) u64 64),(R Z4068 u109 109)⟩,⟨Z935,(R (R Z2141 u41 41) u58 58),Z3524,Z935⟩,⟨(R u120 Z1193 120),Z2448,Z3837,(R u120 Z1193 120)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1506,(R Z2829 u56 56),Z3982⟩,⟨(R u71 Z714 71),Z1860,Z3302,(R Z4104 u109 109)⟩,⟨Z1008,(R u107 Z2257 107),Z3602,Z1008⟩,⟨Z1277,(R u57 (R u50 Z2497 50) 57),Z3875,Z1277⟩⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),(R (R Z1374 u89 89) u123 123),(R u52 (R u50 Z2650 50) 52),Z3910⟩,⟨(R u76 Z506 76),Z1552,(R u120 (R Z2908 u116 116) 120),Z4013⟩,⟨(R u1 Z808 1),(R u70 Z1950 70),Z3375,Z4141⟩,⟨(R u6 Z1077 6),Z2341,Z3707,(R u6 Z1077 6)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u76 Z1411 76),(R Z2726 u61 61),Z3936⟩,⟨(R Z602 u5 5),(R (R u32 Z1610 32) u64 64),(R (R Z3183 u58 58) u61 61),Z4051⟩,⟨Z907,Z2005,Z3441,Z907⟩,⟨(R u71 Z1142 71),Z2398,Z3778,(R u71 Z1142 71)⟩⟩,⟨⟨(R u71 Z301 71),(R (R Z1480 u89 89) u125 125),Z2787,Z3963⟩,⟨(R u70 Z673 70),(R u107 Z1777 107),(R (R Z3258 u123 123) u125 125),Z4074⟩,⟨Z947,(R u107 Z2201 107),Z3566,Z947⟩,⟨(R u57 Z1220 57),(R Z2460 u64 64),Z3854,(R u57 Z1220 57)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z1516,(R u120 Z2838 120),Z3988⟩,⟨(R u71 Z723 71),(R Z1875 u5 5),Z3317,Z4110⟩,⟨(R Z1025 u5 5),(R u76 Z2267 76),Z3616,(R Z1025 u5 5)⟩,⟨(R Z1294 u58 58),(R u52 (R u50 Z2545 50) 52),Z3880,(R Z1294 u58 58)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 6 217 checked0 prog1 ready1)
