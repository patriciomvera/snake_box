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
private def s2173218 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 117659019165736) (lf 286739) (lf 286739)) (lf 128104447402149) (lf 127008023109831) (lf 132507192058031)) (node (node (lf 1302673) (lf 15436021862) (lf 1302673) (lf 1302673)) (lf 8781505959783715651750) (lf 14966972615) (lf 141304358756543)) (node (lf 3246879176145877778440) (lf 105565532897448) (lf 122060556427466) (lf 3162439)) (node (lf 1318945) (lf 1581121) (lf 1892455) (lf 12482723847))) (node (node (node (lf 303109) (lf 139650191573046) (lf 303109) (lf 303109)) (lf 129204361732267) (lf 8560262142083443769540) (lf 1974385)) (node (lf 1319057) (lf 132504104607913) (lf 8855378520966094717072) (lf 17248821441)) (node (lf 87421711769747) (lf 1548349) (lf 1008927827197264028) (lf 3285391)) (node (lf 2617548835) (lf 106115557171377) (lf 131957033582792) (lf 983047))) (node (node (node (lf 79790579942186610048679940) (lf 128655746220096) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 4094009381) (lf 1053955576194228418) (lf 141303419314385)) (node (lf 237589) (lf 30790016876566) (lf 122060287959238) (lf 3293453)) (node (lf 4093878293) (lf 1564735) (lf 140202833862863) (lf 12214902838)) (node (lf 92370051022980) (lf 4899512387) (lf 7315742797) (lf 14362001425))) (node (node (node (lf 1417361) (lf 131955757547606) (lf 1417361) (lf 1417361)) (lf 3288719399) (lf 8707854109071898132676) (lf 2105581)) (node (lf 100615582834835) (lf 66524816023607) (lf 123709622509721) (lf 3244321)) (node (lf 4228128799) (lf 106115691372719) (lf 141302345490593) (lf 15704563818)) (node (lf 100617059377319) (lf 47834058006599) (lf 69826572574823) (lf 92369177608216)))) (node (node (node (node (lf 1335429) (lf 128654135607336) (lf 1335429) (lf 1335429)) (lf 128105521160357) (lf 1646665) (lf 131407411994831)) (node (node (lf 1433735) (lf 139653681234026) (lf 1433735) (lf 1433735)) (lf 62126769446953) (lf 1712209) (lf 140754602934462)) (node (lf 119309428007063) (lf 1531963) (lf 122060489179290) (lf 3211601)) (node (lf 106113677910169) (lf 292768064666533920) (lf 131407277777063) (lf 13422362631))) (node (node (node (lf 1351813) (lf 119859250413626) (lf 1351813) (lf 1351813)) (lf 102816082649251) (lf 8560262142083443769480) (lf 62129789829168)) (node (lf 1543675923) (lf 8855301943827363070096) (lf 6241689621) (lf 3187075)) (node (lf 120407060603027) (lf 4094124061) (lf 52232909938719) (lf 3187075)) (node (lf 11476967587) (lf 9445602264933595545760) (lf 1925227) (lf 10200743953))) (node (node (node (lf 6198790635083801870468) (lf 117661166649416) (lf 6198790635083801870468) (lf 6198790635083801870468)) (lf 11611234469) (lf 7315529805) (lf 9445818464107210014896)) (node (lf 30238247673875) (lf 104465954168998) (lf 999917878962077846) (lf 3244303)) (node (lf 10537361557) (lf 35738356211759) (lf 122610245099679) (lf 12885991488)) (node (lf 30239321546787) (lf 565315) (lf 13429734148749316948012) (lf 1835025))) (node (node (node (lf 1679493) (lf 126458467762266) (lf 1679493) (lf 1679493)) (lf 7449468967) (lf 7449747535) (lf 17248788669)) (node (lf 118209782161559) (lf 4362543129) (lf 123159866687640) (lf 3227943)) (node (lf 6375596055) (lf 140200686117023) (lf 9445746397716005191888) (lf 1089656)) (node (lf 127005338427555) (lf 56630151012419) (lf 69826572574767) (lf 109961363914776)))) (node (node (node (node (lf 1597575) (lf 105565330604086) (lf 1597575) (lf 1597575)) (lf 8560081976655523119240) (lf 396360752573218824) (lf 140203773452495)) (node (lf 1695919) (lf 106114751783085) (lf 123709085573321) (lf 17249067249)) (node (lf 7969714099905612644488) (lf 105016045559963) (lf 1567303803656044572) (lf 3277149)) (node (lf 123705863938201) (lf 106115691421881) (lf 1071984270166769830) (lf 14630838362))) (node (node (node (lf 188423) (lf 131953878499386) (lf 188423) (lf 188423)) (lf 837765199746654370) (lf 120410282221763) (lf 132507192107217)) (node (lf 10403094675) (lf 4026990612) (lf 50583441014804) (lf 3350935)) (node (lf 120409073901723) (lf 106115557187757) (lf 12913288357382577569822) (lf 1105925)) (node (lf 2751766563) (lf 1597507) (lf 131407411765419) (lf 12214255633))) (node (node (node (lf 630801) (lf 128656283091016) (lf 630801) (lf 630801)) (lf 12685025453) (lf 14027432139) (lf 9445818463007429755056)) (node (lf 47832447000599) (lf 104465886920854) (lf 8120901719) (lf 3162391)) (node (lf 12684894365) (lf 69823350956063) (lf 140202699579551) (lf 14362386518)) (node (lf 56628540153895) (lf 112713432342723) (lf 15906726093) (lf 15704342545))) (node (node (node (lf 918828892453732484) (lf 139652607492186) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819243183) (lf 7449862223) (lf 140753327849660)) (node (lf 6715326495144419672198) (lf 8120639513) (lf 6376104027) (lf 3309867)) (node (lf 12819112095) (lf 140200551866543) (lf 9445746397715736690848) (lf 1105937)) (node (lf 8486285992611741450374) (lf 98531217785703672605851654) (lf 69826438291503) (lf 126454038577176)))) (node (node (node (node (lf 873787397950718084) (lf 15033876534) (lf 873787397950718084) (lf 873787397950718084)) (lf 1400875) (lf 128107132035269) (lf 8855513644349823500462)) (node (lf 270353) (lf 132504104607919) (lf 132505178579145) (lf 141304358904001)) (node (lf 7969822190145161560200) (lf 104466222637210) (lf 14832853197) (lf 3342687)) (node (lf 8264866511433774596240) (lf 141300197744825) (lf 132506789404873) (lf 15436144742))) (node (node (node (lf 1237127) (lf 117660629778496) (lf 1237127) (lf 1237127)) (lf 3020251173) (lf 129206509461699) (lf 132507192074417)) (node (lf 1677893651) (lf 1499191) (lf 51682952798230) (lf 3178765)) (node (lf 1286173) (lf 12685107357) (lf 123710025195679) (lf 1089553)) (node (lf 3020234789) (lf 13624713411) (lf 129758144315562) (lf 12885426193))) (node (node (node (lf 630813) (lf 119861129461846) (lf 630813) (lf 630813)) (lf 15906349229) (lf 14027432133) (lf 876635)) (node (lf 47832447049751) (lf 3825655833) (lf 8120901705) (lf 3162395)) (node (lf 8117414157133615939732) (lf 106115691405495) (lf 123710025212121) (lf 1835141)) (node (lf 88859811084653856798556166) (lf 112163609419908) (lf 1080994218401956012) (lf 983057))) (node (node (node (lf 385055) (lf 1835128) (lf 385055) (lf 385055)) (lf 16040452267) (lf 16040730831) (lf 8523604031)) (node (lf 18143619768341) (lf 106115288719529) (lf 122610379350219) (lf 3277117)) (node (lf 14966579355) (lf 7084410014100092207262) (lf 884772) (lf 11274616839)) (node (lf 252227970163589156) (lf 127007486189767) (lf 132507192090831) (lf 139648178307096))))) (node (node (node (node (node (lf 548899) (lf 119858042454056) (lf 548899) (lf 548899)) (lf 128104984289447) (lf 7896134315035445444742) (lf 140203907735759)) (node (node (lf 1433745) (lf 139653412798566) (lf 1433745) (lf 1433745)) (lf 1450033) (lf 16040714439) (lf 140203773386943)) (node (lf 3246879176145877762056) (lf 105565532897432) (lf 122060556427418) (lf 3227975)) (node (lf 35736342749209) (lf 35738356260913) (lf 7382818886) (lf 12483354682))) (node (node (node (lf 565253) (lf 105565599039546) (lf 565253) (lf 565253)) (lf 102815948431523) (lf 7969930299079227113608) (lf 62129856946257)) (node (lf 1450129) (lf 7084346957107568115856) (lf 8855446076609906966672) (lf 141303419248833)) (node (lf 102815008792731) (lf 4362575931) (lf 1826911) (lf 3342703)) (node (lf 2885984291) (lf 106115557105825) (lf 131957033582760) (lf 1106040))) (node (node (node (lf 79791760533807327459983364) (lf 131954281152576) (lf 79791760533807327459983364) (lf 79791760533807327459983364)) (lf 7315234853) (lf 1679437) (lf 141303419314353)) (node (lf 86321931657363) (lf 105015777091751) (lf 999917878962077846) (lf 3326221)) (node (lf 6241361941) (lf 35738356244535) (lf 140202833862815) (lf 12482723845)) (node (lf 94569074278532) (lf 4899512387) (lf 7315742765) (lf 14362484822))) (node (node (node (lf 1679505) (lf 14362280022) (lf 1679505) (lf 1679505)) (lf 4228259887) (lf 1695823) (lf 2105565)) (node (lf 118207768879251) (lf 66524279136297) (lf 119311441666201) (lf 3277089)) (node (lf 6375612447) (lf 106115691372703) (lf 123709890896033) (lf 16107044869)) (node (lf 127005338443943) (lf 56630151028807) (lf 62129856897103) (lf 100065759117336)))) (node (node (node (node (lf 1597573) (lf 11275272232) (lf 1597573) (lf 1597573)) (lf 128105521225897) (lf 396360752573235268) (lf 131407411994799)) (node (node (lf 1695879) (lf 16107110512) (lf 1695879) (lf 1695879)) (lf 91880723694654925561987088) (lf 12396576851988690042896) (lf 1153061708313116862)) (node (lf 119309428007061) (lf 4228358203) (lf 1810525) (lf 3244369)) (node (lf 123705863954585) (lf 292768064666468384) (lf 128108608413863) (lf 13422878792))) (node (node (node (lf 1613957) (lf 15033909306) (lf 1613957) (lf 1613957)) (lf 129204361715875) (lf 8560262142083443753096) (lf 62129789599792)) (node (lf 1812111379) (lf 3825508373) (lf 6174736452) (lf 3195139)) (node (lf 120409073885339) (lf 4362575917) (lf 69825364418639) (lf 3195259)) (node (lf 11476983971) (lf 9445602264933595480224) (lf 131407546245323) (lf 10201735192))) (node (node (node (lf 7379382255801213173892) (lf 119860189937736) (lf 7379382255801213173892) (lf 7379382255801213173892)) (lf 12684992683) (lf 6241755205) (lf 8892402629997261095088)) (node (lf 47830433718291) (lf 104465954168982) (lf 122060220711062) (lf 3260687)) (node (lf 12684861595) (lf 35738356211743) (lf 140202699612367) (lf 13422362629)) (node (lf 56627600613411) (lf 5167980613) (lf 16175177963) (lf 1835153))) (node (node (node (lf 1417373) (lf 128657491050586) (lf 1417373) (lf 1417373)) (lf 7449600047) (lf 5302214727) (lf 1941725)) (node (lf 100615985488019) (lf 8120705081) (lf 119311374549144) (lf 3309863)) (node (lf 6375858207) (lf 105015911309487) (lf 8302034753247350751392) (lf 17046683653)) (node (lf 127005875298467) (lf 56630687883331) (lf 69826438324327) (lf 117657945423896)))) (node (node (node (node (lf 1335443) (lf 109963377180726) (lf 1335443) (lf 1335443)) (lf 8560118005452542083208) (lf 128106595147973) (lf 140203773452463)) (node (lf 927837191354318982) (lf 132503030849709) (lf 132505178595529) (lf 17249067233)) (node (lf 7969822190145161576596) (lf 103916399583387) (lf 123709890977997) (lf 3342685)) (node (lf 123708011454621) (lf 106115691421873) (lf 127558852591782) (lf 1835015))) (node (node (node (lf 319495) (lf 12483231802) (lf 319495) (lf 319495)) (lf 1053937981860438178) (lf 129206375243971) (lf 132507192107185)) (node (lf 10403111059) (lf 3758391316) (lf 1761367) (lf 3178761)) (node (lf 120409073868947) (lf 106115557187741) (lf 123710025195735) (lf 1089543)) (node (lf 2751766563) (lf 4765294659) (lf 130857723322570) (lf 12215001142))) (node (node (node (lf 237573) (lf 131954818023496) (lf 237573) (lf 237573)) (lf 15906250925) (lf 13758980293) (lf 1040491)) (node (lf 30238650327059) (lf 1515577) (lf 5973401625) (lf 3211543)) (node (lf 12684861589) (lf 69823216705591) (lf 8265145767599913156766) (lf 14630469637)) (node (lf 56628540137507) (lf 918844288368394372) (lf 15906726061) (lf 15704662122))) (node (node (node (lf 253969) (lf 15436873830) (lf 253969) (lf 253969)) (lf 16040468655) (lf 14027448523) (lf 2089087)) (node (lf 7895918115861830975622) (lf 35737953443865) (lf 6241869899) (lf 3178801)) (node (lf 14966595743) (lf 140200551866527) (lf 9445746396616225063072) (lf 1187975)) (node (lf 8486322024707295297670) (lf 118210990497987) (lf 110621361574202983892762670) (lf 128653061865496)))) (node (node (node (node (lf 1089541) (lf 128655075131446) (lf 1089541) (lf 1089541)) (lf 10994736874783114616866) (lf 128107668906181) (lf 9372026984762365821102)) (node (lf 401425) (lf 106114751766697) (lf 132506252353741) (lf 141304358772929)) (node (lf 1269787) (lf 855787295844155546) (lf 14832853149) (lf 3178861)) (node (lf 8265006124671624773776) (lf 106115691323553) (lf 132506789404841) (lf 15704342535))) (node (node (node (lf 1368199) (lf 119859653066816) (lf 1368199) (lf 1368199)) (lf 3288703013) (lf 129207314800843) (lf 141303419347177)) (node (lf 172051) (lf 34638307581975) (lf 48384350666774) (lf 3195149)) (node (lf 6241361947) (lf 12953559213) (lf 123710025162959) (lf 1187973)) (node (lf 335909) (lf 13624729795) (lf 130857655943338) (lf 12886089792))) (node (node (node (lf 630829) (lf 15034138710) (lf 630829) (lf 630829)) (lf 8707709976289488486564) (lf 15906513101) (lf 876603)) (node (lf 84022336846697872777953286) (lf 8120639543) (lf 5973286937) (lf 3244315)) (node (lf 1302559) (lf 106115691405487) (lf 141302345490649) (lf 15435874309)) (node (lf 96218610196643) (lf 1630279) (lf 1957999) (lf 1187960))) (node (node (node (lf 647199) (lf 17047486590) (lf 647199) (lf 647199)) (lf 12819226791) (lf 13893198023) (lf 69826371108926)) (node (lf 18143619768329) (lf 106115288719513) (lf 122610379350171) (lf 3309885)) (node (lf 12819095703) (lf 9371810785588751483038) (lf 557092) (lf 11275395112)) (node (lf 252224121671548936) (lf 127008023060679) (lf 132507192090799) (lf 100066832859176))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 15033761832) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 128105521160359) (lf 8486430125394151096454) (lf 140203907735727)) (node (node (lf 1695889) (lf 131957099724906) (lf 1695889) (lf 1695889)) (lf 62126769446959) (lf 16040845519) (lf 140754603065566)) (node (lf 101715631349911) (lf 101717040758936) (lf 999920078253801626) (lf 3342663)) (node (lf 35736342732825) (lf 35738356260897) (lf 7382818854) (lf 12885426183))) (node (node (node (lf 1122437) (lf 109963645616186) (lf 1122437) (lf 1122437)) (lf 129204227498147) (lf 8560226109437932765320) (lf 62129856946225)) (node (lf 1712273) (lf 8855234388183685070992) (lf 6241853509) (lf 1157564758318907584)) (node (lf 120407194837147) (lf 35738222026797) (lf 52232909938767) (lf 3252619)) (node (lf 23092294615075) (lf 7121298999747529801888) (lf 128108541313192) (lf 17046683655))) (node (node (node (lf 79791760605864921497911300) (lf 12885884992) (lf 79791760605864921497911300) (lf 79791760605864921497911300)) (lf 7315365933) (lf 5436448837) (lf 132506789224625)) (node (lf 85771907383428) (lf 105015777091735) (lf 122060287959190) (lf 3162383)) (node (lf 6241624093) (lf 35738356244511) (lf 122610245099727) (lf 12483338298)) (node (lf 94569275629700) (lf 5167947843) (lf 7584194637) (lf 14630469649))) (node (node (node (lf 1286277) (lf 139652339056726) (lf 1286277) (lf 1286277)) (lf 7449485359) (lf 5436465223) (lf 2105533)) (node (lf 100615985504407) (lf 66524279136281) (lf 123709622395033) (lf 3162407)) (node (lf 6375596059) (lf 140200686117047) (lf 141302345441489) (lf 16107217008)) (node (lf 127005875314855) (lf 56630687899719) (lf 62129856897071) (lf 102264782405656)))) (node (node (node (node (lf 1204359) (lf 139649252048936) (lf 1204359) (lf 1204359)) (lf 6789194545579406164104) (lf 396356904081195016) (lf 140203773485263)) (node (node (lf 1433759) (lf 139654083887216) (lf 1433759) (lf 1433759)) (lf 91882494582086001678942224) (lf 114912858317001) (lf 1153061708313116862)) (node (lf 119309428072601) (lf 279256166205571098) (lf 6241869901) (lf 3342673)) (node (lf 123708011454623) (lf 292768064398032928) (lf 130857454854342) (lf 14362001415))) (node (node (node (lf 1105927) (lf 126456320278586) (lf 1105927) (lf 1105927)) (lf 129205167055019) (lf 120410416455883) (lf 62129655382064)) (node (lf 14295127719955) (lf 4093943829) (lf 6174736404) (lf 3219847)) (node (lf 102815008776339) (lf 4362575901) (lf 69825364418591) (lf 3219847)) (node (lf 93469629776035) (lf 9445602264933327044768) (lf 131407546245291) (lf 11274616849))) (node (node (node (lf 237585) (lf 15034024008) (lf 237585) (lf 237585)) (lf 15906218155) (lf 7315497029) (lf 9445818464107209818288)) (node (lf 30238650343447) (lf 101167352037526) (lf 1777753) (lf 3293455)) (node (lf 14832345243) (lf 69823350956087) (lf 140202699612319) (lf 13422862408)) (node (lf 30239724216359) (lf 598085) (lf 132507057873101) (lf 15435874321))) (node (node (node (lf 1679517) (lf 131956025983066) (lf 1679517) (lf 1679517)) (lf 11879702699) (lf 6375989319) (lf 1941693)) (node (lf 118209782145171) (lf 3825541145) (lf 123159866572952) (lf 3326247)) (node (lf 10805829787) (lf 105015911309471) (lf 9445746397716005191840) (lf 17046741118)) (node (lf 127005875364007) (lf 56630687948871) (lf 61030076833839) (lf 119856968712216)))) (node (node (node (node (lf 1597587) (lf 117659958689846) (lf 1597587) (lf 1597587)) (lf 8560118009301034123400) (lf 128107132035271) (lf 9372026984762366017742)) (node (lf 1187857) (lf 106114751783081) (lf 132506252353743) (lf 17249067201)) (node (lf 7969822186296669536392) (lf 105015911211163) (lf 15101305051) (lf 3162463)) (node (lf 123708011454617) (lf 106115691421857) (lf 1071984270166769830) (lf 1835143))) (node (node (node (lf 581639) (lf 139650460008506) (lf 581639) (lf 581639)) (lf 1053944578930204834) (lf 129207314784459) (lf 141303419363561)) (node (lf 84672462880915) (lf 4026826772) (lf 52232641372183) (lf 3211529)) (node (lf 837756402579759250) (lf 12953559227) (lf 123710025195727) (lf 1106053)) (node (lf 3020202019) (lf 40686628405315) (lf 130857723322538) (lf 12482723857))) (node (node (node (lf 630789) (lf 13422755912) (lf 630789) (lf 630789)) (lf 12684992677) (lf 14832738507) (lf 1040475)) (node (lf 47830836371475) (lf 4362543159) (lf 66526426882121) (lf 3227927)) (node (lf 14832345237) (lf 69823216672815) (lf 9371954918370892693662) (lf 14630821978)) (node (lf 56628540203047) (lf 109964384813188) (lf 16175177933) (lf 16107044881))) (node (node (node (lf 385041) (lf 15705309290) (lf 385041) (lf 385041)) (lf 11745452199) (lf 14027448519) (lf 8523735135)) (node (lf 7896026205551422750854) (lf 66524816023593) (lf 6241869851) (lf 3211569)) (node (lf 10671579287) (lf 140200551833775) (lf 7315431461) (lf 10200743943)) (node (lf 1384489) (lf 127007083520195) (lf 132507192090855) (lf 131951596797976)))) (node (node (node (node (lf 73733) (lf 131953610063926) (lf 73733) (lf 73733)) (lf 10994736881380318609451) (lf 128106595131529) (lf 9372026984762097385646)) (node (lf 663569) (lf 132503030833321) (lf 132506252353737) (lf 17248952545)) (node (lf 10404224882845128286226) (lf 103366643761306) (lf 15101305037) (lf 3309933)) (node (lf 8265006124671624741008) (lf 141300197744817) (lf 128108608430249) (lf 15704580202))) (node (node (node (lf 1630343) (lf 15033958464) (lf 1630343) (lf 1630343)) (lf 4094042157) (lf 129207314768067) (lf 132507057856721)) (node (lf 1946361877) (lf 34088619008038) (lf 423386749323493398) (lf 3244301)) (node (lf 2214830101) (lf 12953559197) (lf 140202833862871) (lf 10201636888)) (node (lf 368677) (lf 111063963566275) (lf 1941613) (lf 13422362641))) (node (node (node (lf 9887797121271134814212) (lf 126458199326806) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1433647) (lf 14832738501) (lf 745531)) (node (lf 84023517438318590189256710) (lf 35737953558569) (lf 8120901657) (lf 3277083)) (node (lf 2214846491) (lf 106115691405471) (lf 141302345490641) (lf 15436128358)) (node (lf 100616656707747) (lf 47833655337027) (lf 62129856929895) (lf 17046683665))) (node (node (node (lf 647215) (lf 128658296356966) (lf 647215) (lf 647215)) (lf 16040452263) (lf 14966972619) (lf 141304358887647)) (node (lf 3246879176145877778452) (lf 101717107875993) (lf 121510733373595) (lf 3309887)) (node (lf 14966579351) (lf 9371810785588483047582) (lf 7248314404) (lf 12214255623)) (node (lf 252227970163589128) (lf 127007486173379) (lf 140203907735783) (lf 102265856147496))))) (node (node (node (node (node (lf 1204357) (lf 126455112319016) (lf 1204357) (lf 1204357)) (lf 128104984289445) (lf 8486466157489704943750) (lf 140203773485287)) (node (node (lf 1302663) (lf 15704457322) (lf 1302663) (lf 1302663)) (lf 62126769446957) (lf 8781650092566125297862) (lf 140754603065534)) (node (lf 119307817394327) (lf 105565532782744) (lf 120960977551514) (lf 3178833)) (node (lf 10625473221738958618640) (lf 292768064666533936) (lf 6912786470) (lf 12886007872))) (node (node (node (lf 1220741) (lf 117660227125306) (lf 1220741) (lf 1220741)) (lf 129205167038635) (lf 8560262138234951729288) (lf 62129789829200)) (node (lf 1204243) (lf 8855301943827497320592) (lf 5973254165) (lf 3162371)) (node (lf 102814874558611) (lf 4094124077) (lf 69825364451415) (lf 3162491)) (node (lf 11208532131) (lf 9445602264933595545776) (lf 131957033337000) (lf 17046757502))) (node (node (node (lf 110512261243017) (lf 139650862661696) (lf 110512261243017) (lf 110512261243017)) (lf 11879686315) (lf 6241787981) (lf 9445818464107210014928)) (node (lf 1237015) (lf 105015642742935) (lf 118761685827734) (lf 3211535)) (node (lf 10805813403) (lf 69823350956091) (lf 140202699612375) (lf 12885426181)) (node (lf 1368103) (lf 5167947843) (lf 7584194605) (lf 14630920282))) (node (node (node (lf 1417349) (lf 15034171482) (lf 1417349) (lf 1417349)) (lf 4228243495) (lf 6376005711) (lf 17248919773)) (node (lf 118208171548823) (lf 4362543145) (lf 123159866687688) (lf 3211559)) (node (lf 4228112407) (lf 140200686117039) (lf 141302345375905) (lf 983045)) (node (lf 100617059360931) (lf 47834057990211) (lf 69826572574799) (lf 105563317338136)))) (node (node (node (node (lf 1335431) (lf 102266795671606) (lf 1335431) (lf 1335431)) (lf 8560118009301034123428) (lf 396360752573235208) (lf 140203773485231)) (node (node (lf 1695903) (lf 17046683768) (lf 1695903) (lf 1695903)) (lf 97318524526761) (lf 123709085573325) (lf 140203706269886)) (node (lf 6789122479188201341064) (lf 105016045559979) (lf 6241869853) (lf 3195229)) (node (lf 106113677893785) (lf 292766964886405152) (lf 130857454854310) (lf 14362402902))) (node (node (node (lf 73735) (lf 128655343566906) (lf 73735) (lf 73735)) (lf 129205167022243) (lf 129206509478091) (lf 132507192107241)) (node (lf 10134659219) (lf 4026990628) (lf 5906137108) (lf 3227907)) (node (lf 120407194820755) (lf 11658630518499585654812) (lf 12913148743045081579550) (lf 3342715)) (node (lf 1351717) (lf 9445602263833815416992) (lf 130307900137643) (lf 11275477032))) (node (node (node (lf 368657) (lf 126457259802696) (lf 368657) (lf 368657)) (lf 11879686309) (lf 7315628109) (lf 9445818464106941382832)) (node (lf 47830836387863) (lf 855785096552431766) (lf 5973401673) (lf 3326223)) (node (lf 10805813397) (lf 69823350956079) (lf 140202699579599) (lf 14362001413)) (node (lf 56628003282983) (lf 630853) (lf 132507057873069) (lf 15436226662))) (node (node (node (lf 1679533) (lf 14630715482) (lf 1679533) (lf 1679533)) (lf 11879702695) (lf 7449731143) (lf 1810621)) (node (lf 118209782210711) (lf 8120639529) (lf 1794139) (lf 3162411)) (node (lf 10805829783) (lf 140200551866551) (lf 9445746397716005126304) (lf 1187847)) (node (lf 6715398561535624495238) (lf 98530627489893313900199942) (lf 69826438291535) (lf 15033630744)))) (node (node (node (node (lf 1597603) (lf 119858981978166) (lf 1597603) (lf 1597603)) (lf 8560118009301034107016) (lf 128107668906183) (lf 9372026984762366017710)) (node (lf 139273) (lf 132503030849705) (lf 123709085556937) (lf 141304358904033)) (node (lf 7969822190145161576584) (lf 104466222637226) (lf 123709890977949) (lf 3318163)) (node (lf 7084274890716363292816) (lf 106115691389105) (lf 130857387475110) (lf 15435874311))) (node (node (node (lf 1122439) (lf 109964048269376) (lf 1122439) (lf 1122439)) (lf 1417261) (lf 120410416439491) (lf 132507192074449)) (node (lf 1220629) (lf 32989107224596) (lf 51682952798278) (lf 3227913)) (node (lf 981871590655615122) (lf 12685107373) (lf 140202833862875) (lf 1187845)) (node (lf 303139) (lf 13356277955) (lf 1071986469458493610) (lf 12483436602))) (node (node (node (lf 368669) (lf 139651399532616) (lf 368669) (lf 368669)) (lf 15906218149) (lf 15906480331) (lf 1040443)) (node (lf 47832446984211) (lf 3825655849) (lf 66526426882073) (lf 3277079)) (node (lf 14832607389) (lf 96114251522628260181950494) (lf 9371950412022486253726) (lf 1835013)) (node (lf 88858040197222780681601030) (lf 112163408068740) (lf 16175177901) (lf 16107315312))) (node (node (node (lf 647185) (lf 16107962480) (lf 647185) (lf 647185)) (lf 12819226795) (lf 14966989007) (lf 8523735103)) (node (lf 1253401) (lf 66524816023577) (lf 423388948615217178) (lf 3326257)) (node (lf 12819095707) (lf 140200551833759) (lf 884804) (lf 10201653272)) (node (lf 26940786663461) (lf 118211393167559) (lf 140203907735787) (lf 10201530392)))) (node (node (node (node (lf 172037) (lf 12214796342) (lf 172037) (lf 172037)) (lf 102816082665643) (lf 128107668971721) (lf 9372022478413690945710)) (node (lf 1187977) (lf 132504104607917) (lf 8265082710607389065360) (lf 17248952513)) (node (lf 10404368998033204142098) (lf 104466155389082) (lf 15101304989) (lf 3342701)) (node (lf 1335331) (lf 141300197744801) (lf 132506789159081) (lf 16107233392))) (node (node (node (lf 1122313) (lf 126456722931776) (lf 1122313) (lf 1122313)) (lf 7315267629) (lf 981897982156300482) (lf 132507057660081)) (node (lf 204821) (lf 34088619008022) (lf 122609976533143) (lf 3260685)) (node (lf 6241394717) (lf 864795044787617948) (lf 123710025162911) (lf 11275378728)) (node (lf 95119098552483) (lf 1613893) (lf 7584194667) (lf 13422960712))) (node (node (node (lf 1286289) (lf 128657222615126) (lf 1286289) (lf 1286289)) (lf 3288719403) (lf 15906611405) (lf 1702429935492874298)) (node (lf 87421443301523) (lf 35737953558553) (lf 123709622509769) (lf 3211553)) (node (lf 2214846487) (lf 140200686117051) (lf 123710025113761) (lf 15704342533)) (node (lf 127004935774371) (lf 56629748359235) (lf 69826572574827) (lf 17046839422))) (node (node (node (lf 9961593105864873607174) (lf 131956831289446) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 16040583343) (lf 16040714443) (lf 141304358887615)) (node (lf 3246879172297385738248) (lf 106115288604825) (lf 122610245001371) (lf 3350935)) (node (lf 14966841503) (lf 9371806279240076607646) (lf 7248314404) (lf 12214919222)) (node (lf 252227970163572744) (lf 127008023044291) (lf 132507192058063) (lf 105564391079976))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21e4448c4d110b5 0xb6c17588109127 0x225e17e8116912b 0x20aa44cc3b90b65) (w 0x2dc05a489b8cba 0x1b1c03f489d818e 0x1aac39686c6913f 0x754450c00500fe)) (q (w 0xc5428148a383a6 0x2296342868f0cc6 0xc54453c6630d11 0x229423f85090a02) (w 0x196443d88670a96 0x10dc1de48a98ca6 0x22b61fd84c09157 0x10ec457c54b0a01))) (q (q (w 0x174c2e880709163 0x12dc1ed83bc9167 0x6b245ac85b09a2 0x22de17082bd038e) (w 0x22e62de81af0af1 0x17435387290d71 0x16e245ec0051177 0x1a9c00248bf887a)) (q (w 0x230e35480bb1183 0x21cc462c5dd0b09 0xabc0dd880503be 0xc8419a883d05d6) (w 0x9f404948c7838e 0x21d42da85b908fe 0x1f2c3ca81ad118e 0x21cc0f18280918f)))) (q (q (q (w 0x18b42ed85dd0506 0x201423084890c4e 0xabc2bb81bb077e 0xbac280854b0126) (w 0x20f403885190862 0x16fc43d8335066e 0x6445f88750ca6 0x1f2c3ca8759118e)) (q (w 0x4cc33688c78642 0xc4c0a583110262 0x17435686ba9193 0x24a363c6c71197) (w 0x1c2466c60f0c1a 0x19544338337086a 0x16d2467c7cb0eb2 0x1f2c3ca80930c1e))) (q (q (w 0x2346433865510f6 0x234e0e381af0359 0x23561758585055e 0x176c303887310f2) (w 0x234409680190b6a 0x20f40388433085e 0xc840a58335066e 0x16e43e587950eb2)) (q (w 0x2346433865510f6 0x1954433812b1165 0x183423f887b0b72 0x1e543ac827f0126) (w 0x21ea46bc1770f96 0x219c049865506e2 0x1f2c3ca843d0872 0x21ec1b9831691b3))))) (q (q (q (q (w 0x16ea46dc8670caa 0x236c18b88d711b2 0xaf4469857891b7 0x20f42de88d385c2) (w 0xdbc1af85b51032 0x6418b834111ae 0x219c32a887b11b6 0x236e43c87590f2a)) (q (w 0xc5c46b88b30b69 0x1d6446d812b11af 0x49c46b48db8f96 0x235e3e5875911b6) (w 0x1f2c3ac88b311a1 0x1c2468c8d70296 0x16d42dd825908ae 0x233c45985b891b7))) (q (q (w 0x4c446d88cd10f6 0x1d6446b814b11a2 0xc72468c7cb0f2a 0x235e2dc88b30672) (w 0xc74467c339119d 0x23443e5875911ae 0xce419b807091af 0x23763e587590866)) (q (w 0xc7a46fc3391165 0x235c43d88d106e6 0x238e1b8831e91c3 0x23342da875911bd) (w 0x1f2c46b887b11c2 0x2346468831d0f2a 0x141a46bc51900e1 0xce403888e18a32)))) (q (q (q (w 0x1f2c3ac865510ce 0x23964688313044e 0x22ee00281bd1175 0x239e35681d5113d) (w 0x1416886ab1032 0xfb41f581c70342 0x224425b8585055e 0x1f243c9875705d6)) (q (w 0xf942c1489190b6 0xb54165881891d3 0x2ec15848eb85a6 0x15440be88731122) (w 0x233430382eb02b6 0x16cc43c85230bb6 0x237c41e86650d12 0x1f2c3ca8759066a))) (q (q (w 0x21ec468830f0642 0x152c049489191ca 0x146c03848e58a9a 0x1f2c3ac850711c2) (w 0x23b6341831891c3 0x2d2477c8910631 0xef400c88b30186 0x31c06883bf0fde)) (q (w 0x216c16a82bf0aee 0x206441e84810a9e 0x5fc1b7835f0126 0x16cc2de88ef0682) (w 0x219c32a887b11da 0x1f2c3ca875911c2 0x2344116822f044e 0x19842d948e19122)))))) (q (q (q (q (q (w 0xdcc466868511df 0x219c32a887b0632 0x1f2c44888e10a12 0x198c34248918f2a) (w 0x216c1f2884c91c3 0xf6c1de84cb07a2 0x21cc03880190b06 0x48c096817902ea)) (q (w 0x1d642ed88cd0c0e 0x8bc11387cb0f2a 0x1a1a466c8d11122 0x224418a88cd11de) (w 0x121428048cd91a2 0x22cc03885b30a32 0x219c098812b0126 0x2244466887b0caa))) (q (q (w 0x89c3e587950eb2 0x21ca448c8d1045a 0x142cb86ab11ce 0x35c06c81c70342) (w 0xb8415f82bd0af2 0x1f243c9875710f2 0x74415e48cd90b6 0xf3426784aa91cf)) (q (w 0x23c606882be91df 0x1a3c0bc847d0125 0x1f2c3ca83190d4a 0x234444885b1045a) (w 0xafc44e84ae91e7 0xdbc46c88190032 0x21e435282eb06e6 0x224411787950eb2)))) (q (q (q (w 0x199447983150682 0x227646886210702 0x21ea47ac50310cd 0x19c418788cf0d0e) (w 0x234444885b10b5e 0x4cc1ae831891ef 0x10f421d80190126 0x1a5443d865510ce)) (q (w 0x8bc3e587950eb2 0x23e64688891045a 0x4cc28148fb91ee 0xc640bf850291fb) (w 0x64049813311ff 0x1954433843d0876 0x227443b869110f6 0x23dc33288fb107a))) (q (q (w 0x8bc3e587950eb2 0x22764688891045a 0x1154038814d0631 0x224411387cb0eb2) (w 0x74c00248f791a2 0x1aa42cb86a710e6 0x17415e86b9038e 0xf241e788cd0b8e)) (q (w 0x224c43b82e10956 0x1a14053869110f2 0x118c23d847d0032 0x20f404988d91032) (w 0xd041af837306de 0x1154038813911ee 0x1f243c987570a16 0x89c3e587950eb2))))) (q (q (q (q (w 0x22442d8822d045e 0xaca47bc4b311a2 0x31c2ba80b5016e 0x11ec00c82bf119a) (w 0x24c46c881908c6 0xdcc1b783c905d6 0x23cc44e8341062a 0x1a4441e88791126)) (q (w 0x1d6447b867111f2 0x8b411787cb0f2a 0x234444885b10b5e 0xd2403f489d8966) (w 0x36c0c383e70712 0x1b1436886df000a 0x1aec35486ad0d4e 0x6dc0de805d0d72))) (q (q (w 0xac415780c1017e 0x224c47584b9096e 0x1d5c347852302fa 0x12cc2d887c90f26) (w 0xcd441e830f0642 0x8bc46e8019014e 0x10bc049815b0886 0x1d6444e833900e2)) (q (w 0x23441168891044e 0x23fa353c7cb0f2a 0x24c03881330a36 0x10f421d84350032) (w 0x1d6432a88cf10ce 0x8bc11387cb0f2a 0x1ab644888d1045a 0x1aee1b985510d1d)))) (q (q (q (w 0x674331815900e1 0x10bc05780b3061e 0x1a3c34280e306be 0x10e423e84cb0032) (w 0x1d6435d809308f6 0x8bc11387cb0f2a 0x216a0cec5b1045a 0x2344448819d0d4e)) (q (w 0x12b20cec6ad10f6 0x132c05a8893016e 0x21e417082bf018e 0x206423d84370032) (w 0xdcc1b7883d0126 0x87c111834106be 0x13e427e831d0632 0x142c329887b0f2a))) (q (q (w 0x1d6428d8071066e 0x196443385190f96 0x142227ec19d10ea 0x35c45146a7862a) (w 0x16fc2bb46ad81b2 0x21dc1de83bf0d77 0x198c34284830c06 0x20123abc65310f6)) (q (w 0x22dc15e81bf03a2 0x146c038887905d6 0x219c28c87cb0eb2 0x1a4434247938cb2) (w 0x238244ec6031123 0x643c988730c22 0x21ec3ca87590eae 0xc7409983410ca6))))))) (q (q (q (q (q (q (w 0x24c40c88e50d4e 0xdcc1b78371107a 0x194c43d879506be 0x1d6428d8071066e) (w 0x196443385190f96 0x13f627e819d10ea 0x87c09888a90125 0x1e5427e83170632)) (q (w 0x1d6428d8071066e 0x196443385190f96 0x15ea27ec19d10ea 0xdc40494757877e) (w 0x87c18d479386e6 0x9e409880928637 0x1f2c3ca83170632 0x67443a865910ce))) (q (q (w 0x196446488669147 0xabc0d7819d10ea 0x219c28182eb0642 0x1a4443b84fd0cb2) (w 0x1a5441e88791146 0x21d4329887b0d12 0xc4c46a48a3833a 0x11fc28048a98642)) (q (w 0x196443388a3116f 0x228e27e819d10ea 0x1e5445188b70f25 0x21ec32c88670f96) (w 0x13f40ce88750ca6 0x231c45481c29147 0x19b418f88790266 0x21cc2a685db0eb2)))) (q (q (q (w 0xce430288770c26 0xc5c19a883d066e 0x196443388e504f2 0x228c34187950f96) (w 0x67443a865310f6 0x22a60e885849147 0x228c34386650631 0x196443388e506e2)) (q (w 0x194c43d87950f96 0x22d2463c19d10ea 0x8a400c8577077e 0x199443b83170b7e) (w 0x1d6434388790d22 0xdc42a385231146 0x21ec3ca87cb11ca 0x231c27f81330ca6))) (q (q (w 0x67443a865910ce 0x13f432c88f4916b 0x231e0ce8875116a 0x206421b88d30031) (w 0xd041b787930b7e 0x4cc28088a50d1e 0x20f443c8877118e 0x22d434286950d22)) (q (w 0x219c43d84fd1146 0x67443a86590ca6 0x6763e587950eb2 0x16ea27ec27f0125) (w 0x120c0494793845e 0x120c27e48a38c26 0x22961e6857a89fb 0x22d629283ed096d))))) (q (q (q (q (w 0x1b24381c7250e05 0x23261fd8592918f 0xfb425b84710b05 0x8400f82b2919b) (w 0x1ba639286e8919f 0x234601180210af5 0x132a1f1c3e30b05 0xcec03848d38a8e)) (q (w 0x23662a484ca91ab 0x2376011801f095d 0x1422470c5fd0d0d 0xeb2472c5450876) (w 0xcd418c48eb8542 0x1b6639486d891e7 0x1c247ac3fb0991 0x14cc26248f78bae))) (q (q (w 0x23ee26f84c491f3 0x24a480c3db0b05 0x1844342490384f6 0x163a483c54f120b) (w 0xd64165490983ca 0x24362f085849217 0x23da487c5e10b05 0x16f42be48f78baa)) (q (w 0x1fc35886ce8afb 0x1c52367c7190d63 0x145433847158e52 0x244e0e382cc9223) (w 0x163248ac1c70579 0x13942b8491787f2 0xbfc0ca81169233 0x24761b286889237)))) (q (q (q (w 0x1a361b386050d19 0x193a46bc51b11ad 0x11741eb491f8c02 0x248e28f80709243) (w 0xda427e492588be 0x15b2493c6850d12 0xb22494c1930a3e 0xcf446a492b85f2)) (q (w 0x24b60f2821491ab 0x24be1dc845307ad 0xac2498c3cd0aed 0xd7c3db4933817e) (w 0x1ecc1b283ac926b 0x24e61f284b6926f 0x1092354c6a91181 0x2fc25648c1877e))) (q (q (w 0x24f649887be9277 0x1a5449fc6530fbd 0x250605180a10756 0x194c32d89350fbd) (w 0x6ec45249359282 0x166c3df87af1283 0x148c2b749438b32 0x24d649a87d2928b)) (q (w 0x1eda35cc6b900b9 0x1f4c49a83350cb6 0x251e0f282d0926b 0x16fc1ed88c10aed) (w 0x139c3eb84b70b3a 0x14dc2a385fd0f86 0x27c34486870a46 0x1632460c4cd014a)))))) (q (q (q (q (q (w 0x139c1dd89498b3a 0x1a0c29b85470882 0x230418885030a0e 0x19640dd87c70f5e) (w 0x1f4c0428063055e 0x17c19f86650cde 0x1eec175832100c2 0x1f2a460c7db126a)) (q (w 0x252e1f287c30a7a 0xb2416881090f55 0x74415b87b3017e 0x1efc2cf87af0376) (w 0x160c32881c71296 0x1a1c2ed86190b0a 0x28c04280830d12 0xc84332866d014a))) (q (q (w 0x1f6c49a87bb05d6 0x1ab24a6c8c10f9e 0x151c1d887c3119a 0x2d40d685030032) (w 0x71c05b81af0f8e 0xac41578659018e 0xdbc3d982bf057a 0x25341a0830f0622)) (q (w 0x1dcc39d88c10f9e 0x1f4c3b78737012a 0x17c19f84cd0cde 0x1eec175832100c2) (w 0x1f4c49f87db126a 0x194434e87ca861f 0x16f42df87d71286 0xec605280a30af2)))) (q (q (q (w 0xd041a183170f6d 0x79411987b3057a 0x20c03081c703be 0x24fe2df89309183) (w 0x166c2ce87d70f7e 0x6ec3d788c10422 0x28c04f83b1035e 0xec63ed82eb0fa6)) (q (w 0x19c2460c6530fa5 0x156430c89438c5e 0x6bc34486870422 0xe143e582b70d26) (w 0x4243d580bf01fa 0x20c16882c9018e 0xec4051809f010a 0x24d43dd82eb061e))) (q (q (w 0x23043ef84cd0fb6 0x1a443eb494d8682 0x253e2ed85dd0d0e 0x1a443df894b0d11) (w 0x12e43e149518b3e 0x168434784e30a46 0x83418189510c32 0xaec11981a90422)) (q (w 0x25343db87b3062e 0x16142c181c70cb6 0x20c0308341129e 0x1f4c051809f010a) (w 0x1eec18783b10f9e 0x23043ef84cd126a 0xbf435687b2929b 0x151c3e184e90972))))) (q (q (q (q (w 0x1cdc04a86590f8e 0x254e29184cd0ede 0x1a4c1e481af041a 0x1a3c2bb857908ca) (w 0x18642df86270d0e 0x27c04280830fae 0x16140e385830146 0x1f4c46087df129e)) (q (w 0x1eec18783b10f9e 0x16f42bc4955926a 0x84445c865092af 0x71c4aa869112a2) (w 0x27c4a785850b06 0x1f3c3e980a50146 0x24d43dd830f0762 0x109245cc8c10fbe))) (q (q (w 0xefc3df87d70b3e 0x15e42bd88a50b7e 0xc0a4a7c0a5013e 0xafa084c109058a) (w 0x13a417e87b30d5a 0x167c30c86850d26 0x23341f283eb0f7e 0x21404184cb0f86)) (q (w 0x1f7c3b78737012a 0x834108894d1182 0xbac1ed894f035e 0xc3c1d887cf0fb6) (w 0x1f4c26689350f76 0x253605181c7013e 0x11942ac83c912a5 0x16fc31386710aee)))) (q (q (q (w 0x1efc2cf87d70bb2 0x4244a686811296 0x253c0d78211041a 0x16142c181c707b6) (w 0x28c04f806300c2 0xc3c1d887cf0fa6 0x23043ef89350f76 0x167c49e41099172)) (q (w 0x1a44326864f0b7a 0x4242ed85dd0fae 0x1f3c3e980a50146 0x24d43dd830f0762) (w 0xaba084c8c10fbe 0x4da45cc2eb0646 0x1a2416880b309f6 0x22e43db836f0632))) (q (q (w 0x16140e381d10f66 0x1a4432686710bb6 0x15e42de85bf0fae 0x28c040805f0376) (w 0x4243d7493d814a 0x1f3c46087df127a 0x24d43dd830f0762 0xe22084c7d30fb6)) (q (w 0x2fc257430f8646 0xb6c49b87ba8763 0x230605180a105d6 0x24d61a580d9057d) (w 0x24de15881450959 0x1fa172c2e50581 0x1cb435546c78d8e 0x24f60b488a08d57)))))))) (q (q (q (q (q (q (q (w 0x3f24a5c34105a1 0x12ba05ec185017a 0xf3c2bb494d879a 0x161a2e0c5c1129f) (w 0xd0c15f495183a2 0x10324aac0d112a7 0xe1a1e1c3c307ba 0x176c2c241f783ee)) (q (w 0x256e2f5858492b3 0x165a4aec4410a11 0x176c2c1495f83d6 0x258e1e684aa92c3) (w 0xaba4b2c5370add 0xa2431449678642 0x17dc2e5864c92d3 0x12e24b5c0a50146))) (q (q (w 0x134425c496d81a2 0x25c61e687be92df 0xaca4b9c0c70971 0x6ec2bd49758376) (w 0xefc211897092ef 0x134425b84ab07b6 0x29404f85590fb6 0x15663e185230a16)) (q (w 0x16124bcc3db096d 0x15643e5497b83a6 0x25f626e893a8ab3 0x25fe07482fb022d) (w 0xaba253c4a70af5 0x19543e349818376 0x1f7c2ac85331307 0x261e05f82b2930b)))) (q (q (q (w 0x1fa4c4c0bf0f55 0x16f42bb48c7918e 0xd0418c87b69317 0x16cc2ed867b0cae) (w 0x194c3e9866b0cde 0x148427c84fb0a46 0x1f7c4c2806300be 0x14f42a385208fa7)) (q (w 0x18c02f85590fa6 0x1f4e0dd85788ab3 0x160a4c2c3410579 0x18742d9498d8bba) (w 0x264606382be931f 0x1efa4c9c5bf0af1 0x4cc4ae49958846 0x1a5448e495d802a))) (q (q (w 0x266632a87de932f 0x266e02f80630a41 0x12ac4c484e512e1 0x266c266850b095a) (w 0x2626063810e92e3 0x1fa4cdc3e50975 0xb4c46046c98d92 0xafc35682bc9183)) (q (w 0x267e34e8570933b 0x12aa4d0c6930ae1 0x4443d549a389b2 0x260e4c187de934b) (w 0x269e34885fd0d09 0x25c429089a11331 0x28402f80630f8e 0x102a4b8c559014a))))) (q (q (q (q (w 0x181c3424999879a 0xffc07884ca9343 0x142c4be49a9802a 0x25c428a87ca9357) (w 0x26be16d82be935b 0x27c1ed83e51329 0x71c2c34995814a 0x26ce2e385789363)) (q (w 0x1b5a4dac36f05a1 0x1fc06d86cb0e42 0x26de19582ae8daf 0xee422049b98372) (w 0x1b1639486c49377 0x24a4dec65b1051 0x154434449bf8f46 0x181432749c186ee))) (q (q (w 0xdc434349c3852e 0xec48149c58c0a 0x271e32e886a9207 0xb2a4e4c3430579) (w 0xcfa4e5c36301ca 0x12da4e6c06d00de 0x147449149cf88ca 0x27461b684fc9247)) (q (w 0x1c024e9c1e50591 0x52c46d47018e52 0x193a4eac31f062e 0x16ca4ebc6a3093a) (w 0x51c18c49d98b96 0x5b40a3819893b7 0x27762a3868e8333 0x10aa4efc22f062d)))) (q (q (q (w 0x6ac18b49e1808e 0x2796023810e93c7 0x3120d4c1a90385 0xea24f3c0b10292) (w 0x8b418b49e9831e 0x98c13082bc93d7 0x1aae355800493db 0x1b024f7c1930755)) (q (w 0xaf2360c05d0e2e 0x1a224f8c26b04d2 0x1b1403f49f38a7a 0x27d611383168d8b) (w 0x27de2e685cf00e1 0xc624fcc49b0add 0x51c1d449fb82f2 0x16be2d7850693fb))) (q (q (w 0x23c24ffc0470231 0x11c2144a0185b2 0x10ec30485b29407 0x281e0c783ae940b) (w 0x45a504c4010b2d 0x91c1534a0b808e 0x283e26b896c941b 0x26ea497c02b125d)) (q (w 0x9c4f349bb88a6 0x666050819893cf 0x70a0e0c0290381 0xac1ec41c38052) (w 0xf4e01583d287b3 0x7c21ebc02b07ad 0xec0f941f18076 0x66e050819a83e7)))))) (q (q (q (q (q (w 0xa9a0e2c0290389 0xe407a42a78146 0x7be01d81ee81eb 0x3c2079c03901e5) (w 0xf427e40f18072 0x12e01b804a89fb 0x65a024c0370091 0x28c15441978142)) (q (w 0xa8e05182a28553 0x312152c0a30549 0x29425040c5804e 0x128e05284a28943) (w 0xf5224fc0a5093d 0xf420243d58056 0x100e01e8402880b 0x2482203c03d080d))) (q (q (w 0x1a444b549218056 0x28360518a0c92d7 0x1120d4c2490351 0x740204045803a) (w 0x10e00e80428083 0xfc2124c09d0915 0xd41f743f1806a 0x75e01981d687df)) (q (w 0x36a0ecc03303b1 0x26c14540db8062 0x61e04c81868517 0x372146c09b0519) (w 0xf445140dd8062 0x228e35089288917 0x272a346c6990d19 0xf44e8492985f6)))) (q (q (q (w 0x28462ee88e893a3 0x249a05ec2e90179 0x444d44927807a 0x1ab601886ac9353) (w 0x172002c6af0009 0x1af402e46af8d7e 0x176361805c8d7b 0x1fa35fc6cb00fd)) (q (w 0x1cbc32f407f8d9a 0x1b2e393865e8d87 0x1b4232fc72b0cbd 0x1ca437246cd8e52) (w 0x1b9639486ee8da3 0x1c3a365c7290d95 0x1cb432f46ef8e5a 0x1ade39286b68cbf))) (q (q (w 0x1236ac7250da9 0x1c8435740058e4a 0x1afe39086be8d5f 0x1bb203fc71700fd) (w 0x1bfc37b46ed8dfe 0x17637f805c8def 0x6201cc0390031 0x1cc400c408b8116)) (q (w 0xb601680188dff 0x6201bc0370031 0xf400c403b8076 0x21e0438018807b) (w 0x62044c0890031 0x1dcc00c470f8ee2 0x1c863c880188e2f 0x62392c7830031))))) (q (q (q (q (w 0x1e6400c47278ef6 0x1cae3bb80188e53 0x62396c78b0031 0x1e9c00c472f8f3a) (w 0x1dc63d180188e63 0x623b9c7950031 0x1e1c00c47778efe 0x1dfe3c780188ef7)) (q (w 0x24a00cc79f0031 0x3c049400d801a 0x460088092801f 0x112049c7350125) (w 0xbc0204045805e 0x10e01780428083 0x102022c0970089 0x25c0214041812e))) (q (q (w 0x12e012804a8087 0x2832024c0250091 0xa40d4473584da 0x1bfe00d86fe8353) (w 0xda016c7330059 0x1ce43874037804a 0x1c5e39d87168e1f 0x23ca049c73b0125)) (q (w 0x1d54390478386b2 0x1c963a287248e43 0x1ca2393c73f0e4d 0x1cf439547298eba) (w 0x1cb63a6872c8e57 0x1cc2397c7610e5d 0x1da43b847318eda 0x1dc63ac87728eab)))) (q (q (q (w 0x1dea3b9c7410eed 0x1d443bf47778e92 0x663b280188ef7 0x239a267c4cf1271) (w 0x9342dd477f85ba 0x10f41de424d8b66 0x1e2e17389808f0f 0x1e3e01e803b0b2d)) (q (w 0x16d23c8c06d0269 0x1e561528253048e 0x1e663f680d1102d 0x1e763b487db00e1) (w 0xbce17982dd0fc5 0xbcc3fd82df0fc1 0x1e7e0be80f285e7 0x1e8e31a863b0b65))) (q (q (w 0x1e9e04580870aa9 0x203444189511041 0x28360bc81348fc3 0x284e1a383531021) (w 0x285601e8039098d 0x8c250bc5990b19 0x24423e85bb049a 0x8bc4fb85b49433)) (q (w 0x286e0f4859693ef 0x287613c827d0359 0x275250fc179026d 0x12042144a21845e) (w 0x19544144a2388ee 0xc8c3c54a258cae 0xbbc16d87fa8f17 0xbac17787fe8ff7))))))) (q (q (q (q (q (q (w 0x289e05f89748fff 0x21c2514c3cf0955 0x28b632b8a2b8cba 0x44006800f0e41) (w 0xd4c15f47c78f8e 0x28c6144862a945f 0xc9e19381b9055d 0xe1a519c0e90595)) (q (w 0xc8c1584a358512 0x28e607484c4946f 0x28ee3e687970d8d 0x1c7e2e4805d0e3d) (w 0x26ea51ec2ef064d 0x6ec2bf4a3f88fa 0x290e19089809483 0x2916008800d0075))) (q (q (w 0xac2523c1730755 0xca61948a498182 0x20fa525c2250b69 0xf342bf4a4d8bc2) (w 0xf161e284aa949f 0x7e2528c0bb0959 0x7fa132c26504d2 0x2082529c0970136)) (q (w 0x7ea52ac8470686 0x1adc0e58a578086 0x1ae435e86a914b3 0x8c252dc0c10176) (w 0x195c43d4a5d8356 0x29861e6840c94bf 0x2602531c46f096d 0x3a408a498185de)))) (q (q (q (w 0x299e05484b894cb 0x1c9a534c00f0ea9 0xf2c2084a6b801e 0x103e20787bc94db) (w 0x7ea537c1e70591 0x7ee01780330376 0x1b8a538c1ed0b2d 0x5e42834a738d7e)) (q (w 0x29de06084ac94eb 0x110253aca750a01 0x104c1e94a7988f6 0x16fc42043d3876e) (w 0x16cc333850094f7 0xbb6176893294fb 0x12da539ca73030d 0x46c2844a7f87ba))) (q (q (w 0x2a0e35b86bc9503 0x22b20e5c1cb0b09 0xb9c42248ad89be 0x169c2c64a8585de) (w 0x2a2628684aa950f 0x2a2e1e785c51481 0xacc461c8c30d71 0x1c32193c3270652)) (q (w 0x15b2546c24900ba 0x12ea547c5150a66 0x15c2548c0350062 0x23e2549c0a1014a) (w 0x140c0c681350166 0x2a564518515151e 0x25fe0ca84e112fd 0x28405285590ae5))))) (q (q (q (q (w 0xbec1d44a939526 0x6ec5294a97832a 0x2944d6856e94a7 0x26c3154a998142) (w 0x1c1c1244a9b813a 0x2a7e0dd8992953b 0x15b42b984770941 0xeec23d84029543)) (q (w 0x1b3e367852e9547 0x1282552c0bf1299 0xba44994aa788e6 0x2aae05d80049553) (w 0x8e60d182390435 0x193254ac5331529 0xbbc5214aad853e 0x25c20887bc955f))) (q (q (w 0x17d42c74ab1813a 0x2ad60ca81189567 0x2ade00780110071 0xb0205cc0b90561) (w 0x3c255cc2bf04ce 0x1a6c4f94abb82ea 0x153c308868e957b 0x22ee0db88ba957f)) (q (w 0x14240ab845500e1 0x343b841578a06 0x20aa560c7cb001e 0x67444d4ac3833a) (w 0x2b161b783169137 0xc7a563c173032d 0x2032564c3190496 0x134c49d4acb8376)))) (q (q (q (w 0x2b3e26983b0959b 0x2282568c6591111 0x15e2450c3eb07da 0x5cc0cd4ad3837a) (w 0x624072810e82e7 0x1d1256ac027004a 0xf2445e4ad78cae 0x30456dc3cf15b3)) (q (w 0x29440de81b715bb 0x152c32e872095bf 0x2b8e303868695c3 0x25b2572c6550e41) (w 0x94532496d89a6 0xd9c0494ae7804e 0x2ba634385510a9e 0x1c9a575c28903f1))) (q (q (w 0x9bc1534aed92ee 0x940148213042e 0xf343a64aef80ce 0x2bce56b876c95e3) (w 0x85a57ac96f0ea1 0x6040874af78542 0x2bee2a0889c95f3 0x10aa57ec3fb0eb9)) (q (w 0xa457b4aff893a 0x12a41594af7804a 0x2c0e32987609603 0x16d2582c34d0579) (w 0x6f44db4b07845a 0x2c263098092936f 0x15b42b784e5154d 0xa541404aa7832a)))))) (q (q (q (q (q (w 0xa144f886289617 0x2c3e27184c4961b 0x2c460a281410959 0xe2409f813d0959) (w 0x111c255413f9622 0x27c43154b13888a 0x1a4c3424b15850a 0x2c6626884ac962f)) (q (w 0x2c6e2f3852b0cf5 0x12b2493c695124d 0xbc44994b1d8a16 0x31c0748af4963f) (w 0xd7c32d874495eb 0x2c86049860d0ec2 0x2c84591c6950d11 0xc5a590c093090a))) (q (q (w 0x2c9e1af8b25866a 0x24003865b0e4a 0x9e430787610016 0x148c50747619642) (w 0x1c3aa83691646 0x19c2590c00b0012 0xabc2de8b298642 0x1484595c1bb0af2)) (q (w 0x5f408782ff0e4e 0x1a5434485430a9a 0x1a4590873d0312 0xda40328027004a) (w 0x24003875505b6 0x150c34441898016 0x3fa590c3690d36 0x6243b040ff808a)))) (q (q (q (w 0x154459141898e82 0x1d841b481890ef6 0x6260058009000e 0x160a3b0c6950d09) (w 0x6243b04b2d87da 0x1d145708092965f 0x1a1c1af836706d2 0x24003800b0d2a)) (q (w 0x2ba20c4cb2f0312 0x1c0c1f84ae18d2a 0x6260c48af295d3 0x2ad601380251569) (w 0x43c270835d01e9 0x1a840ca8ab50752 0xcd40138025000e 0x1ab425c4b2f8312))) (q (q (w 0xbfc59787589663 0xcbc35786f8965f 0x12bc0a2844b0df3 0x137439c801b12fa) (w 0xacc1208b33817e 0xe0416d80bf1266 0x1c5724b358612 0x1caa572c00b0012)) (q (w 0x240038b2f166a 0x2cbe3a081890016 0x9424e84df0855 0xbfc55a4b358056) (w 0xc5c13a8232966f 0x1b04226857a9673 0x6c122832f0df6 0xabc0a083810e72))))) (q (q (q (q (w 0xb6c3e98b3b8566 0x232a59ec3090376 0x2cf439341b98372 0x2c0048007165e) (w 0x6263b481890e82 0x2cbe07e81810ad9 0x287c0498279063d 0x2cfe05f8102967b)) (q (w 0x1d525a0c4790125 0x1c004800b12fa 0x2d1626e84ac9687 0x137c1ed8a610e99) (w 0x2d1e29988f90996 0x1c842868ad9095d 0xa0c1c680fb168e 0x3240e3877b041a))) (q (q (w 0xafc15e80c701a2 0x1ccc012801b0052 0xcac07b83030e72 0x6dc26e8933065a) (w 0x2d0c15981bb0e7e 0x2400387550eb2 0x6243a482d50016 0x1dea56cc741017e)) (q (w 0x3f434980d113e6 0xd041a683850eda 0x24cc05f84dd15b2 0x2400387550eb2) (w 0x1d243a082d50016 0x5bc07a43858312 0x9400381150232 0x35c49e416f804e)))) (q (q (q (w 0x189c25d84b708e2 0x10ac213848907b6 0x2c3439683c90b3a 0x6c00389310aee) (w 0xac012800b0012 0xb5426887390e66 0x24f60c487490e82 0x1cb430383db1291)) (q (w 0x13c41e1876d096e 0x1428880410caa 0x1abc35e87110d6e 0x12ac25780c10176) (w 0x16fc2ba85c50e5e 0x2400d8007127a 0xe1439c87330016 0x13440db81bd03ea))) (q (q (w 0xfac27884b6927b 0x1af438880050a22 0x12bc06080bb0d5e 0x6c2ba85c50956) (w 0x6dc0de87390e66 0x35c09d80ac9293 0x1446580bb14a2 0x26741a586c9113e)) (q (w 0x15dc58683cf0792 0x24f439488cd1292 0x2c004801b000e 0x6dc0de87390e66) (w 0x6243a482d509a2 0x167c57f413b8e82 0xf0a49ec02b004a 0x1af435b80050082))))))))) (q (q (q (q (q (q (q (q (w 0x12bc22780c10176 0x1d341e688ef1262 0x6c09d8765127a 0x7d41c287390e66) (w 0x4ee26881b7037a 0x167439481d30b0d 0x1c211842b07b6 0xac012800b0012)) (q (w 0x84413982a68787 0x74c3ae859d0b1e 0x2c5410e81a5038e 0x642df83c30912) (w 0x240038029127a 0xb5403380250016 0x2bc43a081890e92 0x1af437880050af2))) (q (q (w 0x15ec1e783c90d82 0x22e4195832d0176 0x6c09d82af0566 0x1d2416a87390e66) (w 0x1c3aa87410312 0x5bc180800b0012 0x6241c2873d0966 0xb541a1830e8277)) (q (w 0x232c5898a6c82df 0x8761f084b6834b 0x6e4020430f8a56 0x12ac205840d088e) (w 0x1ce400d83c107ba 0x6d402081a48373 0x6c0dc86ab0362 0xabc05d87390e66)))) (q (q (q (w 0x15ea0d2c4d10562 0x232c1e584af055a 0x1ce400d81a50656 0xcb452441a589a2) (w 0xcac0da82ae8363 0xf2c1e086bd0d56 0x12ec23380d70816 0x1adc36283e1096e)) (q (w 0x1ccc00d81a50d66 0x13940d8874d0e72 0x13441c2873d0276 0x2c00480070eaa) (w 0x6243a4874105aa 0x12dc2338998836b 0x1ccc0da889f07c2 0x4ec272874d0e72))) (q (q (w 0x1d5426883850e7a 0x6d60058009000e 0x6920dcc2d51269 0x61c36f86e10d6e) (w 0x6d41a489ed071a 0x13943a681b10372 0x2400387550276 0x6243a482d50016)) (q (w 0x4ee3a083850e7a 0x2cf20d2c22d11c5 0x1c942a085430a6e 0xd041a186890d0e) (w 0x1940058009000e 0x6d60c487490e82 0x9c01289910229 0x13840c4874905aa))))) (q (q (q (q (w 0x2c004813b0ef6 0x1d041c2873d000e 0x13240c584fc8783 0x1cec01380250222) (w 0x2d042b843c389c2 0xf041e1810501ce 0x1a1434481b504fe 0x1dec270853d0d26)) (q (w 0x1c00580090276 0xdf20dac3850e7a 0x2b943b643c184fe 0x1dec27088f9036a) (w 0x1c00580090276 0xb544c883850e7a 0x1d040da876d069a 0x2c2209dc1890e92))) (q (q (w 0xb5415f41898c22 0x4ee09d8758836b 0xac21c2c22d063d 0x2ec05643c38656) (w 0x1b860f1859487bb 0xabc39dc23b070d 0xf9448747418656 0x23be56d857a91c7)) (q (w 0x24c249ac1811289 0x9841c3493d8b7a 0x25260d082ae928b 0x1cf2133c2671289) (w 0x1d443b884d7166e 0x13340058009000e 0x25161b2876c8ee3 0x12ea4c8c3650d0d)))) (q (q (q (w 0x139c1f281951312 0x9c012875109d6 0x1a644c849898e9a 0xc8c0fb88b89323) (w 0xc1a0fbc36f0e8a 0x4ec16482d101d2 0x27b41a081f693db 0x1c393813b038e)) (q (w 0x7de3a4800b0012 0x1d424f6c1c705a1 0x9f40f84a498976 0x2b6613d81f094db) (w 0x2b961ba83770125 0x23e2578c36f0d1d 0x1a2257fc0e909c2 0xa9a584c68f0c6a))) (q (q (w 0x152c34742a784e2 0x12142d94b158c1a 0x139455a4b378a02 0x2ad42728988967b) (w 0x262609d802512fe 0x2ad64c482f10e55 0xb4c0058009000e 0x2d0417587489683)) (q (w 0x274c153820c9683 0xbd439f8b4383ca 0x19c01280290e92 0x29225a3c2d30276) (w 0x165c06383db0802 0x2bca524c13b059a 0x2bce09d836506b2 0x1c9a5a3c621168e)))))) (q (q (q (q (q (w 0x1d745a389d305de 0x2c00480071682 0x2bda5a0c2d30276 0xb4c177873f0b36) (w 0x166c0f28212968f 0x2d1c3a482f50e7e 0xb4c09d80250052 0xb1c57c838a968f)) (q (w 0x4ec01380250682 0x3a427084c68717 0xbac55a877695f3 0x2d043b28b470e52) (w 0xb4c0058009000e 0xb2c2918af4956b 0x195c3b6899706ca 0x2d0619a87450276))) (q (q (w 0x1d625a3c2cb0275 0x24344a24ab5956a 0x24003801915de 0x84c0e3813b0016) (w 0x16ca4a2c0250052 0x24a5a4c43b0bf2 0x6245364b4b890a 0x2ad43b441898012)) (q (w 0x3a44cd875094db 0x2ad609d82cb018e 0x1a225a6c35915ad 0xa45a14b4f8d22) (w 0x2d0e09d8067004a 0xe2439e818113c9 0xdbc3a283231266 0x71c163890d0eda)))) (q (q (q (w 0xa41a082a7041a 0x4ec0338027004a 0x18845a187290e92 0x279600580070012) (w 0x2bd4049854f0f3d 0x1db4347852302fa 0x7842c2890d0bb6 0xb2409d8007038e)) (q (w 0x1ca42d089e5168e 0x1c3aa813b1686 0x1884536800b0012 0x24c3048a488f3f) (w 0x71c164836d06d6 0x1e2c0fc872f0e4a 0x168c0dd8289153e 0x4ec310879f0e4e))) (q (q (w 0x2c00480070e92 0x2fc52d479f94da 0x1ccc00d82b31372 0x27961e481bb0e72) (w 0x1664394857b079e 0x1c0dd89410e5a 0x1032524c00b0012 0x1ad4354804107be)) (q (w 0x1ccc00d88cb0d72 0x1acc020440d8e72 0x113c1e284110d52 0x2fc060840d0892) (w 0x90c0db84af0176 0x1ca41e68577114a 0x1cfc2cf859b0e9a 0x6c3cf87651492))))) (q (q (q (q (w 0x2400387490e66 0x24a1e2ca6d0016 0x149c25c440d81ca 0x161c06389128f3f) (w 0x1d62489c13b0976 0xac0128425093a 0xfe41b680929493 0x1d7416582cd03da)) (q (w 0xf6c25d8913018e 0x29261e2813b1492 0x79439483e51225 0x1d344a0873f0426) (w 0xf1409d80251492 0x24003800b0052 0x1cf41c58ab49493 0x229425780bf055a))) (q (q (w 0x79410b87290506 0xf344a0873f0426 0x1d2409d80250052 0xf140058009000e) (w 0xdb41b580928717 0x2cd43ac4a5b8276 0x29243bd838b0e5a 0xf140058009000e)) (q (w 0x1d4448987289493 0x10941ed83f707f2 0x1c01580250926 0x2ad61e2800b0012) (w 0xe1a572cae50275 0x1cfc10b8b358506 0x9401483411302 0xc8c1e2875514da)))) (q (q (q (w 0x1d2400480070016 0x103439e4b438e8a 0xac439f80bf03c2 0x2d0c16582c90f16) (w 0x4ec1c5872d156a 0x1c005832314da 0x29243a287490012 0xb2c52d8b42881b)) (q (w 0x12ec3ae80c707f2 0x6409d83db121e 0x2c0048007081a 0x17842c6875c9493) (w 0x10942448a310bb6 0x1dea55ac02b004a 0xf6c524890f15fa 0x645778727156a))) (q (q (w 0x2400383c5081a 0xb22524c7490016 0xfec57287291362 0x2400383db07ee) (w 0x1d624d8c13b0016 0x26c455ac42709be 0x8c24d8c02b004a 0x11cc34785b706de)) (q (w 0x19c004809108ee 0x15943434afd8276 0x1cbc57e8ae50946 0x28c42de85bf0bb6) (w 0x109421384890c5a 0xa24015802500d2 0x2c00480070032 0xb2c1fc8ae48acb))))))) (q (q (q (q (q (q (w 0x12ec48980c70eba 0x26c43a8856507b6 0x1c9c09d8a490eda 0x1c1e2840d15de) (w 0xf163a4800b0012 0xe2e1e2838b0e99 0x1a3a1e2c9410e99 0x176c07780930a9e)) (q (w 0xf942c282cb0ef6 0x24342c389450eda 0x2bdc0e387290032 0x1cfc10981e103ca) (w 0x240038029078a 0xe2c09d80250016 0x2bcc1c540298e9a 0x3a4552872a878b))) (q (q (w 0x1c09d83c50596 0xf163a6800b0012 0x1caa206c2310b69 0x2400384af017e) (w 0x15963a683cd0016 0x274c54b86a30b4d 0x140a489c13b06b2 0x1c4898945826a)) (q (w 0x2d0409d8ad500ca 0x265c3b6879f0e42 0x43c0638af50a46 0x15944c481950eba) (w 0xe2c09d8027004a 0xf143a884ab0a16 0x2400387550052 0x1d643a683cd0016)))) (q (q (q (w 0x1a1c13e8b4a8053 0xd944cb86950592 0x2cf43ac43c58276 0xeb22b2c0290716) (w 0x108c049855f04de 0xb2407984bf0a76 0xac01280070596 0x1d3609d8b4d0276)) (q (w 0x24c24889ab0ad1 0x1e7e350813b06c2 0x31c05f8b1d165d 0x4ec3a6879f0596) (w 0x24395802914da 0xe2c350800b000e 0x3cc4858ad68e9b 0xa409d874d09be))) (q (q (w 0xb2a014c0070716 0xd944cb83c502fa 0x243439443c58276 0x1a7c152801903ca) (w 0xa40cc83a9074a 0xb240ba8275038e 0x242c3c18335062e 0x159409d806706b2)) (q (w 0xe2c3aa83c50eda 0x2b5c0058009000e 0xa61c583c50eda 0x195c15782451665) (w 0x1cac1c0806794da 0x1c9c3e981bb05f6 0xa409d875505f2 0x6660058009000e))))) (q (q (q (q (w 0x1a1c31286990ec9 0x71c0c4858503f2 0x1c39380f305a2 0x4ec1b2800b0012) (w 0x6242a689968313 0x197459d41898276 0x6643b681890e42 0x1f4c0dd82fb0966)) (q (w 0x4ec53682f90e4e 0x2c00480070052 0x1d141d983268313 0x176c3c185830396) (w 0x1c4cb8ae1143e 0x1ce439980650036 0x11340dd857b0276 0x265a0ccc1bb0af6))) (q (q (w 0x66609d81990a8e 0x1dec0cc80670ed9 0x1c9c0dd87d30312 0xbec17c87550e56) (w 0x2c00480070702 0x19e0148a6d0276 0x15ec4a0844d13c9 0x19c3a48a6d0fa6)) (q (w 0x2400387270376 0x14a425c41898016 0x10142654199819e 0x1ad406580fe864f) (w 0x6c35c88cb0d52 0x227a07fc7390e66 0xe3c06786ab04c6 0x4fc05e81850172)))) (q (q (q (w 0xacc0db80ff065a 0x12bc1e783cd0792 0x1ce4399801b119a 0x1cac05f83c303ea) (w 0x4ec014818905fa 0x1d2400480070016 0x1a220c2ca6d00ce 0x1db429e836f0d26)) (q (w 0x1c443ac85110caa 0x1ce400d83cf0d5e 0x1dec25684af0276 0xc8c39281b1030a) (w 0x29b405f83c31266 0x19c3a482fd0e56 0x2409d80290312 0x2ad200dc0070016))) (q (q (w 0x3fc2ce877b07f6 0xf3c1e683c90e5a 0xacc0d881b7095e 0x940058009000e) (w 0x29b439f80bf0056 0x29b44ba801b0eba 0x2fc53683c3017e 0xbe44ba87268057)) (q (w 0x1c05f802b0eee 0x29b409d800b0012 0x166c484402b8052 0x3fe0ba80f280cf) (w 0x6162e585f50b65 0x1a1a0c4c6930d0d 0x148c25e42638d22 0x1d4434783db018e)))))) (q (q (q (q (q (w 0x7dc303859705a2 0x2a7c0fc872f038e 0xdbc00d875d0512 0x1d5453688b90e4a) (w 0x1c9c0dd82fb0e92 0xa4015873d05fa 0x1c00580090276 0x1d9434888e083ef)) (q (w 0x6c3ae836f03ee 0x1d243aa88b90e4a 0xbf439381bb05f6 0x4ec014802b0e7a) (w 0x7de003800b0012 0x29b417e8a430e4d 0x4ec014802b0e7a 0xe2e003800b0012))) (q (q (w 0x7e414481850ec9 0x39421f82d1038e 0xe2c18c8137011e 0x6c3ae806500d2) (w 0x1d5453688b90e4a 0x1c9c0dd82fb0e92 0xa4015873d05fa 0x1c00580090276)) (q (w 0x4c44b3831880cb 0x1c9c0dd88b90e4a 0xbec3a4875505fa 0x1c0048a6d0052) (w 0x4ec015873d0016 0x6163058b0680d3 0x28140c280690125 0x1d7403287d30b7a)))) (q (q (q (w 0x1d5445c87250036 0x1c9c0dd82fb0e92 0xa4015873d05fa 0x1c00580090276) (w 0x11ec4ec85a680cb 0x18242cb858f07f2 0x1d7403282c314b6 0x1d5445c87250036)) (q (w 0x1c9c0dd82fb0e92 0xa4015873d05fa 0x1c00580090276 0x6e0fb876d1606) (w 0x1c9c0dd84a712e9 0x13443bd8ae705fa 0x137439e813b099a 0x2400387550036))) (q (q (w 0x29943b840298016 0xbc43bb873f0e7a 0x2400382eb05de 0x4ec01380250016) (w 0xa43b482d3099a 0x6dc15940078036 0x32c27a80ac8013 0x1af438880050a22)) (q (w 0xacc58881bd0d5e 0x12bc1e483cf1266 0x2e17880bf0012 0x274a00dc3c30d71) (w 0x3f2012c2f906b2 0x3f2013c4b9126a 0xa606784b902c6 0xae0e782650b09))))) (q (q (q (q (w 0x19625d846d0971 0x22ea034c5f50b21 0x19ea049c3cf0792 0x1cba09dc52d06a2) (w 0x195c39241f78ca6 0xb0e32e872483f3 0xaba1c5c6070b2d 0x52c09a43a585b6)) (q (w 0x129e56f84ac878b 0x12f629184cd12f1 0x25439b8093056d 0x24c2bc42b78ede) (w 0xadc19086710b7a 0x1cdc4be850f095e 0x2fc460876f012a 0x1eac25c80cb8196))) (q (q (w 0x1f1c2ac8523099a 0x1e7404280810106 0x17e031806100be 0x18605280a112c9) (w 0x18401380cb0f8d 0x1eac05f893b0a16 0x20c040808509ca 0x2a4c26888c1014a)) (q (w 0x18e00388de804f 0x236a065c0071165 0x1c03842b7800e 0x156600388d680e3) (w 0x23da2b2c00711a9 0x1c4924591800e 0x1ce600389d48e67 0x1e3a39ec0071245)))) (q (q (q (w 0x1c01e473f800e 0x1d160038a14807b 0x22a01dc0070075 0x1c01c408b800e) (w 0x21e00380868073 0x2223a4c0070f4d 0x1c5104089800e 0x1d4600389f68e9b)) (q (w 0x2ada3acc0071489 0x1c0ab475d800e 0x55e14386c6800f 0xaf2030c69300c1) (w 0x34395428785aa 0x1d963d5800f0022 0x1da601180210afd 0x1db634f82a10ca1))) (q (q (w 0x3c00680110ee5 0xd9c34347718f66 0x1a543cec6130f1f 0x1e9e1b486888f3f) (w 0x166c459c1e30b1d 0x23060a381369177 0x16e2391c6b10e45 0x2b6416548d5845e)) (q (w 0x13644b148d7859a 0x6cc3598a5691b7 0xf944f888a10d8a 0x34415e81670b0a) (w 0x32a0d9c2c101ae 0x1bac0eb46b3867a 0x4ec1f6834f00fe 0x243448781f50cf6)))))))) (q (q (q (q (q (q (q (w 0x1f5c2d185230bc2 0x2544d6869d0ad6 0x16043b780a50142 0xefc214857b0342) (w 0xf944ca834d0f7e 0x2434487867b07b6 0x15ac3eb85230bc2 0x28404f89ad0d3a)) (q (w 0x237e35087bb014a 0x2a4a47bc6550f8d 0x1f2a46fc7cb11be 0x29405085230ad6) (w 0x27c4bc84289227 0x248e4d68913014a 0x16743d783bf12ed 0x29404f89790846))) (q (q (w 0x248c3e789ad1226 0x244c25c48df91be 0x2bc07a4913935a 0x2692491c119022e) (w 0x27c25780b7017e 0x1efc06383cd0142 0x19ea46fc91311be 0x237a1aac3550bd2)) (q (w 0x14f454c48df89a2 0x4cc28349138f86 0x24ce26a8938924b 0xb2a49ac1330639) (w 0xe1a49dc2d1040a 0xb443d94965847e 0x262622784aa92f3 0x26563e1853311ed)))) (q (q (q (w 0x204042856b11be 0x26b405280a10106 0x1eac55287be934b 0x13344d6c4e109be) (w 0x3ec3d549b1934a 0xa24272838d03fa 0x7943d785a705ea 0xf6c2c68597038e)) (q (w 0x178425b84b90f9e 0x13343eb867b0bb6 0x1f3c0f2830681f7 0xb4416581c70b0a) (w 0x25bc06383410cee 0x299c06d41fd8f86 0xf3436484af0daa 0x13943df830f12de))) (q (q (w 0xd3c1a881fd01ee 0xae44d887c301f6 0x1a843dd876f012a 0x1aaa07dc9a5099a) (w 0x29fc452889f0342 0x1f0c3df80d901ae 0x25439b84e109ca 0x102a0fec4cd0ede)) (q (w 0xf3449883db0c46 0x1f0c26f87bf0996 0x31c0fe87ab01a2 0x19ec2f382bf160a) (w 0x1ecc170834d06aa 0x2694266855b01f6 0x34635087bb0fae 0x3ee29988df0f85))))) (q (q (q (q (w 0x15aa0fec51512e1 0x3ee05280a101f6 0x29ca068c0d10fbd 0xe1c1c4813f050a) (w 0x230a205c76f012a 0x15ec15985c50792 0x6bc3a081b10af2 0xd041be81eb035a)) (q (w 0x8bc2da83170c3a 0x1edc0998717033e 0x140421e82eb0cae 0x4243eb87bb0a06) (w 0x19c42ad869d0d42 0x20439b808501f6 0x1f7c3b780950106 0x26b43e140fb83fa))) (q (q (w 0x133434e80d10a4e 0x294050856b0ade 0x3420f5c1fd0fbe 0x7ac29186710d3a) (w 0x20404280fb0f8e 0x169a07dc1fd0106 0x7ae2cb858d040a 0x6f40db85c51179)) (q (w 0x1efc53f82af1262 0x1eac08784e505a6 0x2c7c0a180b70176 0x25439b84ab095e) (w 0x31c3b780a1013e 0x8163eb84cd12de 0x1394293cb1f0f55 0x148c10283cd0f7e)))) (q (q (q (w 0x29405081fd0ade 0xaec4bc42059526 0x1f3c1a08585038e 0x19342ed85f50cf6) (w 0x4244b780c7040a 0x28c4c185330f86 0x2842b785231526 0x7f43388321014a)) (q (w 0x7ac08740a38fbe 0x31c3e780b70c0e 0x1efc25c8939129a 0x25ac013805f097a) (w 0x27c03089130212 0x15bc2918a93099a 0x9e05280a103fa 0xe3a02fc7db0146))) (q (q (w 0x9c3ed40618512 0x139400587aa804f 0x15dc2bc87bf094e 0x1dbc04a87371262) (w 0x17c2de8a93099a 0x20404289950fb6 0x2840fe856f0106 0x2e01387df014a)) (q (w 0x2a013c43d0a01 0xc84293405f8cc2 0x1f6c349805f01f6 0x19e420540818016) (w 0xc84175808101ee 0x1a843dd805f01f6 0x1f7c3eb852b0a5a 0x344291856b099a)))))) (q (q (q (q (q (w 0x2943ed86930d3a 0x17e00580a103fa 0x24f407d8321163d 0x13843d584df0f7e) (w 0x148c2b5805f0f86 0x2840fe80a501a2 0x2c34e87db0d26 0x119c23886268017)) (q (w 0x2062388a6280bf 0x12e2041c2f913a5 0x14c2042c0cf0a5a 0x16ca04ac6b10e32) (w 0xa140ab409f8b7a 0x28e0d085788143 0x239a052c3bb0809 0x16f43e940cf869a))) (q (q (w 0x3ee2e386b881a3 0x235a005c00b0f95 0x794166410981e6 0x30422686f8821f) (w 0x55e159857b048a 0x189a0f5c3651255 0x1c8c2f941fd8b7e 0x102e34a8378840b)) (q (w 0x1a1a04fc09f1261 0x17dc34c847186be 0x149e0ee82c8897b 0x1a1a298c9570ce1) (w 0x8bc2da45f392b2 0x1c6648084228e2f 0xac2391c34d050d 0x4d239bc0bf05b2)))) (q (q (q (w 0xdbc164476f802a 0x1ebe16a82ae8f57 0x1d621a9c3530579 0x2c4814759801e) (w 0x44007873e8f67 0x3fa3dbc00b001a 0x245c3db40ff8166 0x3400887768f77)) (q (w 0x1ca23bbc00b001e 0x2c007800d0022 0x1f0e0598aba8f7f 0x2972052c47b0149) (w 0x180445d47cb84ea 0x1f5e2428a188f9f 0x6623edc2e71371 0x1d6c51d419989a6))) (q (q (w 0x228601a88a08fbf 0x185a049c0210125 0x2b4a30ac6150122 0x2c3ac45c38b86) (w 0x1d6607784c48c2f 0x85245dc27d0c2d 0x5ec27e48bd808e 0x237e1fb84c09187)) (q (w 0x1a1a481c27f0c31 0x183434249138c1e 0x244a4acc54f122f 0x8b439c496b86ea) (w 0x11c08a49718016 0x260e0f082c892f3 0x265623984510945 0x1d724d2c93110a5))))) (q (q (q (q (w 0x1a124d6c00b001a 0x26c600586891186 0x4d24dcc0b30269 0x27562848501029a) (w 0x1ff24f2c17b06f1 0xb544a949f78376 0x286622a8440942b 0x69e0d38b0b0389)) (q (w 0x24aa50fc4810f65 0x91c1514a2183c2 0x5f40bf82ca9477 0x37e06f80869487) (w 0x19c2522c4890c4d 0xa7c24d873d0aca 0x292600586490c8e 0x193252dc17f0add))) (q (q (w 0x25cc16842938526 0x2976023842292e7 0x1a12531c59f0ca1 0x2c343624a658c06) (w 0x167c45e4a6d8d72 0x237e29d88de917b 0xc72549c2270b69 0x1a743234a978256)) (q (w 0x2a960bb85029533 0x2a924ccc4d91331 0x5d44dc4aa582fe 0x15bc26f84a09373) (w 0x16744644ab58ada 0x145c09285029193 0x2ade005843500e2 0x10e600b84390465)))) (q (q (q (w 0x10fa55dc5170a05 0x8c256ac47b0776 0xb844ce4ad784ee 0x1c9256fc34315b3) (w 0x2c007800d0022 0x16cc13c823095c3 0x19544474ae58b72 0x2bbe1a6867a95cf)) (q (w 0x4c1eb806f0385 0x5fc4fd4af3802a 0x2bd60a689b893f7 0x11fc28488d30a02) (w 0x164c461858e95ef 0x29aa461c00b059a 0x1412535c00b0022 0xc440388559086a))) (q (q (w 0x2bf60058339066e 0x1c42ac84310a01 0x138c0784b038016 0x16d2583c4c10996) (w 0x1302585c00b0196 0x27cc342837309fa 0x15c2586c00b0a7a 0x27940b884c9082a)) (q (w 0x27cc342827f06f2 0x22ec16841718a7a 0x15344df49e58d0e 0x29a24dfc00b0a96) (w 0x2e2534c00b0022 0xbf45194b2f85d2 0x266e26a899a9467 0x16642ff83f90b29))))))) (q (q (q (q (q (w 0x15e412282ae8b2b 0x113435e4b33837a 0xabc159857b0282 0x13ec00681369677) (w 0x1a2413c848513f6 0x1a1c33883170632 0x2cf6005869506be 0xc64113812b00e1)) (q (w 0x18a5a0c00b062e 0x2c06540638016 0xade00582b68197 0x13f2038c00b00e1) (w 0x2c02544fd8016 0x12600580488097 0x1562245c00b0915 0x2c2b245598016))) (q (q (w 0x164600585908acb 0x1ce2399c00b0e65 0x2c39e47398016 0x274600589d08e7b) (w 0x32008c00b0021 0x2c007400d8016 0x1d36005874c801f 0x1d723a8c00b0ea1)) (q (w 0x2c003475d8016 0x249e0058926800f 0x29aa005c00b0d65 0x16cc2dc82790bf2) (w 0x17e42fd800c8d67 0xb740e48b049687 0x1cee120873a968f 0x217a4b2c24512c9)))) (q (q (q (w 0xcdc0384b4b8cb2 0xcc40384b4d8672 0x1a0c2b743318666 0x8ac0074333872a) (w 0x2d462df885e872b 0x2d4e32d86591051 0x2b1e2b98ac70ad1 0x2d563f982f71081)) (q (w 0x27d25abc69313e5 0x10d403849f5866e 0x2d6628185010256 0x18ee321863b04b5) (w 0x242a25dc4d10975 0x14e455b464385f6 0x2d6e12782a4956f 0x44006800f0ef5))) (q (q (w 0x2d7e0a8819696bb 0x26b25b0c43d15c9 0x3a5b1c60b0c12 0x2d96242817f04fe) (w 0x2d9e00680110e61 0x19c25b4c2710c99 0xbe40874b6b8aca 0x2dbe1ff859696db)) (q (w 0x1fa626e84d90fd1 0x23225b8c43d0b65 0x3ac1684b7383ca 0x150458b40eb86ee) (w 0xb3e0f082ce96eb 0x165a5bbc60504c5 0x38418342c7858e 0x28d617a8a3496f3))))) (q (q (q (q (w 0x1a3a1abc6fd06ad 0x127448c46fd8c0e 0xfbc0b388c69233 0x6cc16082bd13e2) (w 0x6ce0e8858508de 0x231e14a83610759 0x2dee22c845d0ae5 0x14ec5b3c00f16cd)) (q (w 0x14cc4324b7d8a7e 0x3d25bfc4d110f6 0x1dc207ac1750166 0x2e0616982db059a) (w 0xf5a5c1c33900e1 0x5c2a58501085a 0x1fcc32987f8970b 0x218435d885e970f))) (q (q (w 0x2e1e1d88b869713 0x1a941cf83990232 0xc444498671018a 0x140428385450a6a) (w 0x106c20e88d50026 0xf5c49783d500da 0x2e165c28017077e 0x221c5c5c653111d)) (q (w 0x2e3e329887c971b 0x201a5c8c9771019 0x25dc4044b9392ee 0x2e4c33d85eb172b) (w 0x15ea5c9c3411722 0x2e660d68b97835e 0x1404291854b1725 0x194c4434b9391aa)))) (q (w 0x16642cf8b929737 0x5c1df892f07aa 0xefc5cc4b85970a 0x2e660dd88089727) (w 0xf5c03681350a0d 0x23c4978013002e 0xb85970a 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,14647012050793696116740),(3,999919526484476058),(4,3758383124),(5,130307900055741),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,960664442474356717831919370244),(18,1040437629345521833),(19,1058467972988494019),(20,3247018800928868474900),(21,463901551099191332),(22,106663500726279),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(32,145138219417609),(33,145140366901257),(34,145140367032329),(36,11275534473),(37,13423018121),(46,15089778950057228369924),(47,62129655504975),(48,4169256927623245013024),(49,130307900022971),(50,48384350740502),(51,1085498367583641769),(52,8892389116999288537254),(56,13691617436),(63,14942214005766452543494),(64,61028801634383),(65,1040437629546848425),(66,572005537026400281),(67,106663500832914),(68,106664373272722),(69,113812473921682),(73,2545817330752501710854),(74,311989605208896916046913601542),(79,130857655943241),(80,18776927656597554358921924727409786884),(81,7248076835),(82,126457461932231),(92,32989107134483),(94,396352503282868246),(98,10470203538),(101,15906726044),(103,4685936901221731721257),(104,1941545),(109,10256632915856673923090),(110,10256777031044749778962),(111,873787398823288983),(117,1148518521434792083),(120,819742003801809042),(121,963857191877664914),(122,117659959255191),(125,117269973957713831009583108),(127,117658147291287),(132,4665484102794038307563252797866130),(135,1040432681274646678),(157,572017631654584351),(159,396352505497714717),(171,269890273628090750554498793476),(183,35738087776288),(184,42540468456514307463182287748334043318),(185,1008928924963709084),(194,1062978720179380399),(195,1297054836638056472),(196,140203706294462),(203,864779649745649816),(204,50033617788953),(205,1008911880453079196),(206,1835195),(210,1148547110146531482),(211,589317796381188389223492001955),(212,1400997),(216,4362534941),(217,17115270955029689704737737296297639940),(218,35738289102870),(220,47833118335007),(224,11275640994),(225,11544076450),(226,11544101029),(229,60480052076579),(235,10846928735012546469922),(236,10847144907794660253730),(245,1148524020133863590),(247,819750800968704162),(248,1035923583082487970),(249,1035927981531652258),(251,1053948976305422463),(252,873800593164091519),(253,3758432263),(254,62129789821008),(258,2555858464789129534723152861593606),(270,423386749323567177),(284,1342130966160039973),(292,1513254010252525640),(294,130857655943341),(305,140203907727550),(306,499930348118155300),(307,292766964886396967),(323,35738289102886),(325,11215908654132681343016),(326,11216124826914795126824),(329,77380144857966262831407277),(337,864788446912544936),(338,1080961229026328744),(339,1080969476504428716),(340,1080969475564863656),(347,1071985916615409820),(353,873800593164091483),(355,8781690619464139595927),(359,7010591510958125162646),(370,544965794031935510),(374,4026867737),(377,819747501359243321),(391,572005537026793545),(397,7010609527555657932954),(403,69521425950597087592202390),(404,3959881757),(408,112163139592379),(409,5192928280196482920184237553868989),(425,571989592027619366),(426,572019281391706159),(427,122106156644342787438133278),(450,1058450378587496602),(453,1148547113099509926),(458,1058459173606678686),(466,66524480462884),(472,5906137113),(480,9372022455321329320094),(481,35737886367764),(482,851282594758877330),(489,128106796474565),(490,13423386818),(491,13691822274),(492,13691846853),(494,1745010707),(497,60480052387913),(503,12027664488512367419458),(504,12027736546106405347394),(513,963883583378350274),(514,1035941177416278210),(515,1035945575865442498),(517,77682892610007311970582686),(518,71939794188721405495181474),(519,7379093990236192120840),(540,7637866384454172639403),(568,1153061708312879291),(581,1148549312122773662),(591,1008921229322191048),(592,1080978823360118984),(593,1080987069898670284),(595,27808540788862160226795524),(605,66526292525078),(606,1148550411902787771),(615,56631157776457),(638,131404995747998),(659,855785096552456355),(664,140752253845540),(684,14832853164),(690,13691789501),(702,15905357860),(712,16175177884),(714,1085494517682479270),(727,8744815157811736830106),(736,876621),(737,876589),(761,1153061705090916390),(778,1144046262788374758),(779,113261375971486),(797,77682376290325531360313508),(801,869297544701878422),(815,1769983929903431738),(838,1148550411030372527),(851,8191340768108928786603),(852,14351864145614343290884),(853,14499438098204019703812),(854,2089303614319446410256819423412228),(855,14794631044877875544068),(856,15089787958356128956422),(857,596758434229790089760484769832),(859,3252489),(860,14315015698961427202052),(861,7584178244),(862,14610163604140780027908),(863,14794640053176776130566),(864,14942204997467551956996),(865,1837537924313989178),(866,14351918195407746891782),(867,1582216129875072045039775274549252),(868,14610172612439680614406),(869,1751969531393949754),(870,3186967),(871,235235811468354868127023104006),(872,3186983),(874,3252503),(875,1582161660512826952449269436645382),(876,3186971),(880,8781695141206178521257),(882,3186987),(884,3252519),(886,3350823),(887,3219805),(891,3350833),(892,188186231035255645813549957124),(894,1148547113099706558),(895,106663500726277),(896,3187015),(897,3252551),(903,106663500726289),(906,3187039),(907,1071986469458370723),(908,65289669010055924976304231),(911,277331515939561721611654660100),(912,981891382267494490),(913,69823350890534),(914,873800593164091450),(915,873790697559441448),(916,1035934577795940454),(917,873787398353469464),(918,900826588974825544),(919,1053948976305422442),(920,1144020968852832382),(921,130307229196460),(922,131954281685163),(923,4026982425),(924,1071985916682657962),(925,292768064398008357),(926,15101305004),(927,1071983717927633042),(928,35738289111085),(930,972895730032459922),(932,76775054691294352141205650),(934,1071985916682657955),(936,8892402629444485013660),(938,106663500726392),(939,1613860),(940,999917878961954975),(942,927837191354376338),(944,140203706269889),(946,927837191354384408),(948,884741),(950,8892393620597372362921),(951,878304192523108507),(952,927841590474686518),(953,873798394140835894),(955,927847088032825408),(957,963876983758012502),(959,463906499908263977),(961,106115422937242),(963,1058466322244468931),(965,4362559529),(967,1153061708312879279),(968,923340188796805266),(969,1071985917487964323),(970,8855509141296394911912),(972,8043600154838470156311),(974,1153061707843117231),(975,140203236270255),(977,1157557611157856458),(979,1153061707239137439),(981,1148520721666203814),(983,35738154885156),(985,113262516822174),(987,1071983718733037726),(989,8781695141206379839646),(991,1035941175671111782),(993,100065961246871),(995,981897980142665818),(997,102266125508775),(999,132506654728361),(1001,884777),(1003,1058468521871622306),(1005,4362444841),(1007,569483248557709473859642834972),(1008,9371981917425580884038),(1012,109961364316249),(1021,100066833408057),(1023,105564391546937),(1096,140203907727582),(1097,15034138713),(1098,105565331071033),(1099,65288746528717261354745992),(1100,1071986469458452675),(1101,1835099),(1102,140203907596495),(1103,14462598659850004201478),(1104,2089303612203088261587729672962052),(1105,1013431976446140573),(1106,598052),(1107,140202632519870),(1108,60480052191273),(1109,986402131136774339),(1110,1040455223880638665),(1111,1148538865957069002),(1112,1148547112361484495),(1113,1071984270166581417),(1114,463920795304517711),(1115,1076482371497976015),(1116,66524816039972),(1117,131405465313438),(1118,72845197051658138817970329),(1119,1062978719374139562),(1120,981873240057274514),(1121,8560329686730864517286),(1122,62129588461606),(1123,77378373727311667563667616),(1124,1040449724912836774),(1125,14499483139698522718212),(1126,56630755123279),(1127,458757),(1128,5),(1129,1148538315932745878),(1130,1062978718233223331),(1131,8486331036854419472534),(1132,986406529182982294),(1133,8120926281),(1134,720901),(1135,1013428677844263113),(1136,1153061708514517182),(1137,572019281995948105),(1138,1058466323385409690),(1139,463904850238169129),(1140,60480052453449),(1141,77380144655278989221634208),(1142,9408915960510977368218),(1143,108949605043994703552189612036),(1144,391847256200241177),(1145,106115624296602),(1146,8523395679932774949014),(1147,981897980142665855),(1148,1013430327178879126),(1149,1013431976379097238),(1150,999920078253678739),(1151,8117553784117240520858),(1152,13355565159),(1153,8855513644349823500479),(1154,1153061707843354831),(1155,1153061707843297487),(1156,1071984270166646953),(1157,869297544769233046),(1158,69826572509222),(1159,69826572509254),(1160,1153051262080213180),(1161,1153061708111528111),(1162,91813382127671),(1163,1153061708111790287),(1164,77380144799411770624311449),(1165,68010047216050380687458440),(1166,1153061707239137463),(1167,77380144830941916288123055),(1168,14832672962),(1169,534854781291855223646099546248),(1170,990912328102273171),(1171,140202632339649),(1172,106115154305177),(1173,869299193969451174),(1174,70126220762173494508462216),(1175,1663173),(1176,884809),(1177,544992186069606473),(1178,986391685037899923),(1179,48382269956116),(1180,463922444571959369),(1181,1049443179064270998),(1182,1941577),(1183,7584178249),(1184,598057),(1185,9445818464656764403900),(1186,67103500542394934978904210),(1187,1040435979809530006),(1188,32989107249187),(1189,100616455241791),(1190,5906178068),(1191,884813),(1192,56629546901545),(1193,292766415130648598),(1194,3210026235240592629785),(1195,1941540),(1196,1153061708111732943),(1197,69826169856038),(1198,70730351788226115544768659),(1199,1071983718196240547),(1200,16039862342),(1201,6174736457),(1202,490928097672495149),(1203,12684034084),(1204,508967238280683561),(1205,1153061708111470767),(1206,51682885427225),(1207,66526762426390),(1208,1071985916682657967),(1209,7010586998007212474455),(1210,3758432276),(1211,557097),(1212,65289410679062857111486612),(1213,60480052191267),(1214,8120926233),(1215,8302003213204337139848),(1216,8120664105),(1217,855785096552505513),(1218,105007118999590),(1219,3758391321),(1220,59929289924676),(1221,1941572),(1222,62129588461638),(1223,628946084214071732560241180846),(1224,1148550412104114359),(1225,7584178212),(1226,131956429430987),(1227,140202632290487),(1228,66525822787654),(1229,544992185599729686),(1230,17115575208504905251154860534378053636),(1231,8892344075504450142368),(1232,1153061708111864030),(1233,66526628094020),(1234,131954818023532),(1235,140203907670238),(1236,69823657405494696363671704),(1237,14832050201),(1238,113261375897751),(1239,66524614680598),(1240,1153061707239186583),(1241,7583670308),(1242,1148520721598955670),(1243,4362534957),(1244,102265051635863),(1245,128656686538949),(1246,119859250552922),(1247,1148540515224240248),(1248,1153061706769293471),(1249,77380661380308926557708457),(1250,1153061708514156719),(1251,128657491050555),(1252,292766415130648614),(1253,869295895434485913),(1254,112712828297402),(1255,423386749323583567),(1256,1076469725167837367),(1257,1040435979876753577),(1258,8191340768108593004690),(1259,72846562326919315621159088),(1260,132507124981962),(1261,855787295844081821),(1262,1148548761561784510),(1263,1058450378654703779),(1264,70125667467947571225632921),(1265,855787295844130979),(1266,77380661222659848177696918),(1267,1269909),(1268,77378373754336014710841497),(1269,1058450378654703791),(1270,104465886789671),(1271,77379554359468630784475293),(1272,61026653888559),(1273,1153061707440644286),(1274,129205368479917),(1275,102265856147493),(1276,77380144799411771899748512),(1277,122608164495519),(1278,77378373754336014710841499),(1279,65289410679062857581273236),(1280,47832917008409),(1281,70125667467947571359850649),(1282,1062978720179642575),(1283,77378373745326615895974041),(1284,1071983719337287846),(1285,65289410679062857581273238),(1286,1004404981955256466),(1287,544987237797257241),(1288,508965588677877833),(1289,864791192536604731),(1290,35738087776278),(1291,1085498367583789254),(1292,1053963822665654466),(1293,1071983718196175011),(1294,131403384914083),(1295,1004412131129745566),(1296,869299193969500329),(1297,8560293671679284551816),(1298,14631256191),(1299,3758432281),(1300,6174736461),(1301,139652607492155),(1302,17047437371),(1303,571989592027619350),(1304,508967236401635369),(1305,968378385771602073),(1306,4464621008333893500969),(1307,35738087784468),(1308,999917878961954969),(1309,864788446912536744),(1310,66524413272105),(1311,128657827389637),(1312,7248314409),(1313,122607896027295),(1314,114906549305452),(1315,77379480572492335946268831),(1316,77380144857966264442429633),(1317,1071986469458256035),(1318,8486367034861421453376),(1319,7248355364),(1320,6174736403),(1321,3758432273),(1322,9371810780636921716795),(1323,79791760677936261377589272),(1324,982955523689030385706866073624),(1325,77379554481075716529324191),(1326,65289669010057028514947225),(1327,17047486523),(1328,48383411142664),(1329,77380144848943669944123561),(1330,1153061708514443471),(1331,423386749323091987),(1332,927837191354335352),(1333,7600842277073078861864),(1334,10323059660070949977251214507322943974006377725956),(1335,855785096552505507),(1336,1071983718196240559),(1337,193132549993065123368197554182),(1338,120960977551519),(1339,6174736413),(1340,1053954476615459010),(1341,1053947873505157184),(1342,9482698439805539934410),(1343,423386749323518019),(1344,122060489179163),(1345,9777116656828877504516),(1346,12885368873),(1347,8855509139098915356840),(1348,50033685274692),(1349,7583932457),(1350,200569863221943472370722406404),(1351,9445746396066469306528),(1352,5906292743),(1353,1071986469458370733),(1354,77379554476576516559347898),(1355,986391685037899933),(1356,8892402629997261234384),(1357,7584202769),(1358,1747441190875791432),(1359,7584178217),(1360,633897843965317322347101356192),(1361,117661368910023),(1362,120960977461407),(1363,5192891137763953309658147859210393),(1364,4362567705),(1365,14647012050793897443332),(1366,77380144857966262831554733),(1367,12684566569),(1368,109957068914705),(1369,1085496718383702182),(1370,5192891137763953309664195374579872),(1371,8670983144969795371167),(1372,30790016950294),(1373,1013431976647172250),(1374,1148541614467588286),(1375,1148544913002586302),(1376,1008919579249197214),(1377,1835066),(1378,1148521271623344298),(1379,633893310309008307953239031960),(1380,104466155413658),(1381,139649252048933),(1382,6174728217),(1383,5839028249),(1384,139653681234011),(1385,884781),(1386,119860459299015),(1387,860289794953273506),(1388,164713781164942721221635172343550213931012),(1389,170849024859902946555495235588),(1390,170849024859871421358103642116),(1391,164713781164942721221635158832751331819524),(1392,927843789497942074),(1393,1153061708111863998),(1394,8707921659766498492578),(1395,17046634587),(1396,14647174204573161676866),(1397,4169256925423215099940),(1398,873790697559441476),(1399,572017632124346423),(1400,1148548761762881719),(1401,13221798035),(1402,121508518387863),(1403,631421661544606689548570247354),(1404,1013428126947401881),(1405,140203907621071),(1406,8670969634170108092603),(1407,1013430327111508121),(1408,51131921661988),(1409,999919526887129244),(1410,571992890562502694),(1411,67103315993896003271114898),(1412,1148550411768807614),(1413,130857655681180),(1414,9445881507353825304763),(1415,999917328266371222),(1416,5906079773),(1417,5906243661),(1418,1148547112294277310),(1419,140203706294494),(1420,66526628208660),(1421,572019280922140734),(1422,14831779860),(1423,8120664089),(1424,140202833617055),(1425,140202632290494),(1426,106115624296618),(1427,140200686084266),(1428,140753327849533),(1429,140752252764201),(1430,60480052453455),(1431,35738154639379),(1432,17115717210137279049449256822809690116),(1433,458797),(1434,797172872333721656),(1435,8707921669664318021834),(1436,70729171056983362176868514),(1437,119687677784282127782772740),(1438,9408902433219420840092),(1439,396347555681869832),(1440,8670956115124821655739),(1441,1085498917607686291),(1442,66526627700756),(1443,571992890495279139),(1444,1085497268340744399),(1445,128657222492246),(1446,13691756731),(1447,140203907596478),(1448,1053959968133062742),(1449,14631256171),(1450,8633941001195530043449),(1451,140202833797310),(1452,8670969634721742938284),(1453,1080961229026295973),(1454,963883581633183830),(1455,864795043109781656),(1456,71335294313373298058428578),(1457,1076489519061254295),(1458,131406606360739),(1459,1144027566728003710),(1460,77380144857966262831538351),(1461,1153051261744545985),(1462,1040437629076971670),(1463,1071983719337189542),(1464,1071986469458632899),(1465,1040449724912951465),(1466,140203706294479),(1467,140203907334319),(1468,7084382990852120830099),(1469,9445746394416463519904),(1470,9371959421970586910846),(1471,9371950412566335791193),(1472,62266099924775463050747961),(1473,112162871140524),(1474,584378126589245836465085604003),(1475,1144042958413824068),(1476,1080992567791370308),(1477,17046634603),(1478,17047568504),(1479,128658296528998),(1480,139649252048964),(1481,108313305202851),(1482,128654135607364),(1483,1351748),(1484,128654135607333),(1485,15704514680)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2173218,get4 s2173218 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2173218 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3123fac3b10fe9 0x53e08a8117029e 0x3a5cec1490269 0x14125cfc37706ea) (w 0x1932282c17f02ee 0x9dc2da4ba18d46 0x2c7c3f24ba384fe 0x22125d3c833174b)) (q (w 0x1aec4464ba98ca6 0xc442834bab9112 0x1a941888670975b 0x1fda5d7c5330a0e) (w 0xdcc0074bb192da 0x8a40d64bb386e2 0x9dc13d8b92976b 0x2e165c28aa5001e))) (q (q (w 0x2e4e20983b707a9 0x2ede20c845907b1 0xf541ec80150f21 0x2eee26c88509773) (w 0xf5a058c0b11739 0x19c44e6814b0ede 0x1dbe04683670d02 0x2e7641a865b1111)) (q (w 0x2ef632b8653105d 0x52c4dc4b9d973a 0x14043b78b9c977f 0x19323b7c92f0a0e) (w 0x1e441eb4bc18d3e 0x141c3c8c011001a 0x24bc28288af1787 0xe641c88670978b)))) (q (q (q (w 0x1dbc5e28b9c978f 0x2f1615f88208edf 0x2f1432982bf1035 0x207c16a8844978b) (w 0x6c438f4bc9912a 0x21042bb81bd1797 0x2ac443d857b0ca6 0x106c1ec8443179b)) (q (w 0x31c46884c7099a 0x188434e8555178a 0x1fca5e2cb93077e 0x44442f881b12da) (w 0x158407a841d0ca6 0x1a945d785a10ab6 0x165c5e48bc51756 0xc44291867113ce))) (q (q (w 0xdc41b585070a02 0x24413f827b06b6 0x14145c98341077e 0x7da5d7c76f125e) (w 0x625e2c011001a 0x2eb43384bcf801a 0x2eb434e819c975b 0x2eaa5e8c76f125e)) (q (w 0x14143528535178a 0x2f162808bad0d02 0xf543a4841b0e89 0x44c20d84e68e93) (w 0x151407a8893170e 0x4cc4f387490022 0x2f1c350839f0a0e 0xefc5e88bc506b2))))) (q (q (q (q (w 0x1a045d78505170a 0x1dbc4978501175a 0x106422c849e8227 0x20bc35d8830873f) (w 0x3ce05980f28833 0x139e20983b70805 0x1514008800d0e89 0x1dbe16d88208e93)) (q (w 0x22a5c3ca5f0831 0xde25d7c9bb0772 0x194c4204bc58122 0x4441628118978f) (w 0x209c50787e4858b 0x2f4e32b882697a3 0x2f564198657111d 0x2f5e006847d1249))) (q (q (w 0x2ebe47e8baf0a01 0x16ca0fbc1f70e61 0x24bc5e14bd984fe 0x2f6c3eb850097b7) (w 0x1416497850517b2 0x2b845edc65716cd 0x44c5c2850497bb 0x16e418a85068a0b)) (q (w 0x44e2828113125e 0x5360a681770269 0x96a282c4d10955 0x9c43378b85972e) (w 0x15642a5801104ee 0xa7c5e04b9782fe 0x14245cb8b9c9783 0x24bc4908015029a)))) (q (q (q (w 0x14225cbc113077e 0x2f7e04781771376 0x14220a6c14d0a11 0x2da25f0c4c91372) (w 0xbcc4224b6984fe 0x540a642f38ffe 0x2f8e089892f1242 0x248400b87d70021)) (q (w 0x2f8c27c8bd902fe 0x423ebcb970226 0x13443f54b97890a 0x6b404447eb89ba) (w 0x2f9644984aa97c7 0x165a5f3c27f0d09 0x15143d9801104fe 0x145c0384be982fe))) (q (q (w 0x5421e814c8a2f 0xb8e17188e6829b 0x26b25f5c22704b5 0x10ec30e4bed82f6) (w 0x2e8c11385b50b72 0x2fc6490811297df 0x1d225f9c5470981 0xdb42608545001e)) (q (w 0x5ec0bf84c88e93 0x2f7a5fac74906fa 0x180c2434bdf82fe 0xdc41b980110a96) (w 0x18e4243801097ef 0x18e631d825b16d2 0x18ee13b82711709 0x31416283070211)))))) (q (q (q (q (q (w 0x5c00a836d0336 0x2fdc31d8bf506fa 0xc5431c4109866e 0x4424281c10a12) (w 0x2f7c084835b1782 0xedc1dc8017077e 0x107420d8bb717e2 0x11741ec859f0b32)) (q (w 0x156419b851b0a2a 0x16e2084c7d70226 0x156408482c5844e 0x2fc41dc87d70226) (w 0xdc42a580108213 0x18ee5f484c08c73 0x141444386bb1115 0x18ee31d8b859712))) (q (q (w 0x2e125f4cbf31709 0xc723a4c36b0e92 0xdf413b84c109f6 0x121a5fac559066e) (w 0x2fd41ad80110a8a 0x2fa430a8749170a 0x142c1df8bdf0c76 0x2fc41db83b90fae)) (q (w 0xf6420d8bb70212 0x2e5a084c11308ba 0x226418a850902fe 0x4241dc85b91746) (w 0x2212084c7d717e2 0x21f2089c87f0bd6 0x44e08985e10bbe 0x2f0a18ac00d0269)))) (q (q (q (w 0x2ddc497854d0a96 0x18ee08489211612 0x343ae861705a1 0x1d760f682d08e93) (w 0x14023ebc6571065 0x5e4058487f925e 0x18ee31d8b9c8163 0x141a44cca4b010d)) (q (w 0xe2058c5010162 0x292e16882c916f2 0x494097889900e1 0xe561ca85b49133) (w 0x203a131c5f704c5 0x28325bcc823069a 0x141c53a85b31686 0xf5c497806d0a02))) (q (q (w 0xf5231dc9210c76 0x11fc4dd4b978b3e 0x165a5e1c68f0a02 0x3ca5efc61303c6) (w 0x78416482d105fa 0x21a5f4c74901e7 0x8842da4bf1825e 0x22625fbc60f17eb)) (q (w 0x20b244cc08d0c3a 0x195c4184bf98cae 0x2ff65fc85e117f7 0x1f8a5fbcbf700e1) (w 0x16e23f1c2db05e2 0x1fca5ffc5b304f2 0x1fd435d8809144e 0x196c4434a279126))))) (q (q (q (q (w 0x7b41798a269803 0x286c08882350502 0x184c4dc82a90336 0x106c20e859d0f3e) (w 0xf543c8806d00de 0x2c427383bf07ae 0x152c2a389bb0a0e 0x248443f863b0212)) (q (w 0x18ec1df8b86846b 0x194c40d4235846a 0xec432d87f28553 0x139e08882f38832) (w 0xbca513c8930336 0x1a1c13e820d05fe 0x224c5138695052a 0x152c2a3831515e6))) (q (q (w 0x2e744dc8135077e 0x24bc03685070162 0x168c20d841d07ae 0x18ec08482350b42) (w 0x2e7211ac92110fe 0x248443f82350a6e 0x4d40098ae4846b 0x24bc036806f0a0e)) (q (w 0xe2179c92107ae 0xbcc11a40af815e 0xbce5e8880e846b 0x21944108a0f0ff1) (w 0x207a179c2f30cae 0xf5a31dc8631762 0x23c53a89bb086a 0x1cfa11ac921046a)))) (q (q (q (w 0x20ca39fc7b71436 0x50c255487f9802 0x2241184a0f895e 0x27f2118c06b0252) (w 0x4a45fb49fd8296 0x134c3fb4a1b801a 0x1fba269c7eb10c6 0x8fc31347eb8762)) (q (w 0x18441e423f8c56 0x21d2030c80510ee 0x26ea513c82b0cb6 0x26ee28185070a96) (w 0x16d445d8be30c39 0x10ec29a850095cb 0x14e444c850295e7 0x15242814b8795e6))) (q (q (w 0x132244cc08f1132 0x2ec62998503177e 0x211a526ca4d1085 0x10ec59b4bbf85d6) (w 0x2f460ac8070966f 0x20d25f1c34d1045 0x2cc01c4a5594aa 0x300e32b882a97ef)) (q (w 0x20e2602c5330a01 0x1e2c41f4c078a0a 0x2cdc4c74c09900e 0x7b4164498f97fe) (w 0x30362f088a89817 0x303e2d98bff0c39 0x210440d834d0711 0x2ed65da800e9823))))))) (q (q (q (q (q (q (w 0x19320f3c00f03ce 0x3c5da8a1d04de 0x304e117831e943b 0x1cba395c1110e55) (w 0xa0260ac0190d76 0x162439f4c178402 0x16262a58c15176a 0x3a60ac6530e61)) (q (w 0x2eaa0f4cbb503d2 0x2c7c3f94c198ca6 0xc0408c8c19110e 0x278c19083350336) (w 0x14d4242859712be 0x7142c481f703d2 0x249453a8501018a 0x1bc20d841d0b3a))) (q (q (w 0xf544978b9300da 0x8d408483bf07ae 0x88c19b831683d3 0x1204242859683ef) (w 0x7a42cc83d48603 0x140422983d683d3 0x2bb449789248b13 0x16741ea495f877e)) (q (w 0xc7a4afc23512be 0x257c117800f0262 0x4240f48a05030a 0x4ac03841e9846a) (w 0x257e280850308a6 0x1cbc1df86bb0031 0x28165d78a3f124a 0x25b40cd841b0e55)))) (q (q (q (w 0xcd41ea80c50ee6 0x1dec348867113ca 0x29d429185470a6e 0x4ac04580370072) (w 0x28fc4928a050a0e 0x305411a8109175e 0x2ebc51f89250e5e 0x1aec3f943d5846a)) (q (w 0x44431d87f5163e 0x224c5f4863b81ea 0xc84593819b018a 0x14dc0078229062e) (w 0x2fcc5e185230a96 0x168420d841d0826 0x7a408483bf0b46 0x4ac09883d50026))) (q (q (w 0x2f0a114c2351376 0x2ddc007472b8212 0xf54084872b0a96 0x8a411a89bb0262) (w 0x7de0fb895e8453 0x53c26981970c75 0x76c07a82810416 0x14d4299800f17d2)) (q (w 0x53e00980c50a46 0x77416482090359 0xa06449863a83bb 0x76c4ff82091769) (w 0x1514263800f0f86 0x53c0cd81dd0502 0x106c30a85a3077e 0xc842918413083a))))) (q (q (q (q (w 0x29d406283350626 0x141c09580130b42 0xf5411481f7147e 0x53e11a810903d2) (w 0x194c15d858510f9 0x44c5c4867b0972 0x1a9449582a90337 0x151429a88931756)) (q (w 0xc5c4f181a9176a 0x28fc53a814f0ce2 0x4241df81f70a46 0x168c114823507aa) (w 0x194c5ca414f83d2 0x8a41df81db9722 0x16e20a7c14f172e 0xc620eec5070626))) (q (q (w 0x114c3d141f789fe 0x8a60a7867107ae 0xaee0ee84531699 0x8a61148235029e) (w 0x42411a81f70b11 0x16cc33e867083ef 0x162459b81f7181e 0xaec0f48229029e)) (q (w 0x420a7c14f046a 0x7a653a8b3717fe 0x7de23b84850c99 0x96a114c0110546) (w 0x24e215dc21f182e 0x214443e885f1776 0xf5626c884c8627 0x104e40f834d1089)))) (q (q (q (w 0x76a229c32104b5 0x76e1df83d90b3e 0x11de0a783b903d2 0x21ec2c4c65310e9) (w 0xee40f486710d3a 0x14d40ce463b829e 0x220c49988648e57 0x2e34189865310ae)) (q (w 0x2f323bdc5230a66 0x2254329875f1776 0x2c7c3fc47a390f6 0x2e343d18a330b12) (w 0xcd4395877b0aaa 0xf442d2863b0642 0x4241df84770886 0x53c1dc81e914ea))) (q (q (w 0x18ee2cc84778c42 0x2e2449d80c712dd 0x66e2d1819b0552 0x25bc06386430fd5) (w 0x16742cb81ef1712 0x1a945d58b9b0336 0x151429a88930c76 0xc5c10f8011090a)) (q (w 0x1c41ec83370ce2 0xedc00b8109077e 0x4ac0f48a750a46 0x66e0a783b90a0e) (w 0x19c431a8b390b2d 0xcd4332822883df 0x9bc332864c8453 0x7bc11486010b2e)))))) (q (q (q (q (q (w 0x5c08484770b36 0x2edc0f48a75076e 0x53c0cd806f0772 0x9d413c859683df) (w 0x2102114c3170466 0xaa42ed865315de 0x78c5d580f30b2e 0x29d429a85330022)) (q (w 0xcd41df85230b4e 0xf440f785a10452 0x7a40cd806f0a0e 0x53c00b83b70772) (w 0x16245d540f38212 0x7a41df81ef01e6 0xaea079c14f0772 0xcdc14786710cfa))) (q (q (w 0x16842d183d100e2 0x114c038419b96ee 0x106c20e83d10502 0x70413a826f03da) (w 0x2f7c2cb81730b4e 0x2ddc0cd86130f3e 0x152c2a385370022 0x5c08483bf01e6)) (q (w 0x7a453a8523076e 0x141c0958015018a 0x2e72079c14f0772 0x3d427341738d22) (w 0x66e44985a317d2 0xc8c42086bb1085 0x165c0f682810832 0x1a5433e87910336)))) (q (q (q (w 0x2e742a585470a6e 0x2ee420d841d02e6 0x28341e281470ce2 0x141c53a81e90162) (w 0x4241df852301e6 0x53c1db83b9002a 0x2c60a783b90a02 0x3ce18b826d074d)) (q (w 0x53e29a85390021 0x5ce2a285490021 0x2f920cdc9210161 0x5cc0f7c50b077e) (w 0x2c427c8bff029e 0x2b245ce42298336 0x4430282928503 0x152c2a68691073e))) (q (q (w 0x2c428a85590336 0x13ec08482808527 0xa4c05885590452 0x2e7419b831a8503) (w 0xefc5c2417382e6 0x2c414082290a16 0x15640b9819a8503 0x151c08480b109f6)) (q (w 0xf620b9c2290502 0xcc412d419b88ba 0x89c4ef81c1053e 0x65418241c18662) (w 0xeaa114c3ab074e 0x14145ae42818ac6 0x284c52a429394d2 0x156416281da860b))))) (q (q (q (q (w 0x76e49780b108ba 0x121c008828f0575 0x4c40ed85a30c2a 0xf4c0848337058a) (w 0x5cc2848559176e 0x24bc058845d07ae 0x142c1df84aa83b7 0x106c5f081ee8577)) (q (w 0x76c28a83d307b2 0x2c422e81730a36 0x5cc08488a7125e 0x13844d441098162) (w 0x13045c241db8982 0xf64162841b0b32 0x142c1df83d3125e 0x1564084817308ba))) (q (q (w 0x23640f7431b8162 0x14244dc8015026a 0xedc28d81730772 0x2c428a831b046a) (w 0x4409885088163 0x1d54171872682e7 0x420f7c7730e52 0x26b41934235886e)) (q (w 0x17ec4b8431b8022 0xe7e05284ca864f 0x145a193cba3064d 0x2e8c4f543b78a26) (w 0xf460068a688773 0xf4e2b7841f0ad9 0x18721ecc3f30779 0x6b421d85b504fa)))) (q (q (q (w 0x303a1f9c8d5045e 0x10f41de85b30906 0x2e8c0bf83d08833 0x1076301864c8837) (w 0x107e18c84fb1611 0x29aa21bc54b14c9 0x1dc43df8a6905c6 0x11765eb88fc88a7)) (q (w 0x140a209c413111d 0xb6c40944778252 0x132c20b84c4890f 0x3860708038882f) (w 0x130e29984df0985 0x15a2273c4d91049 0x65a27dc49d09be 0x15160b68517828e))) (q (q (w 0x2aac159454989ca 0x1f4c0e587db1676 0x6ec177857b0792 0x1c6c59985c88b4f) (w 0x2f2a30ac2ef0d8a 0x17bc30a835112ca 0x1f4c226802b0b4e 0xae0dd82ef0af6)) (q (w 0x1c7436080c10565 0x19c22d3c2ef0b92 0x156441785c9866a 0x1a7c2d38237147a) (w 0x15ec226802b1082 0x20243e981bb0b7a 0x1f443cd875f10fa 0x2462015c6210ca6)))))))) (q (q (q (q (q (q (q (w 0x3f22d3c6a3032a 0x262c08440fd89ba 0x10d42304109877e 0x10d42b281968c2b) (w 0x1394281850102da 0x19c41e9856902a2 0x172c28a869d093a 0x18ee2ac8b588c6b)) (q (w 0x161a321c2ef14a5 0x118233ec0350066 0x1c6e2e684350a26 0x15da38ec22700e1) (w 0x2c438d4727889e 0x27d42ac471b8b9a 0x1cae32b8ac28e53 0xac2d285230c6a))) (q (q (w 0x1e460d989508ef7 0x16d413682510545 0x292c3b9479f8c9a 0x3c535834103a2) (w 0x22ec33d8585029e 0x1e7c2ed85fb1686 0x1c6c29c85350aca 0x1a7424e86350ce2)) (q (w 0x2e0a0a7c5cb0a2a 0x11820e8cb4113ea 0x172c21a84990a32 0x1e7e23285828933) (w 0x29aa0a7c14f0e55 0x53c2d247a3801a 0x19c20a7c77b0056 0x172c28a869d155e)))) (q (q (q (w 0xac0a7880710e6 0x26404d838c8057 0x10e02181fe829f 0xf421ecc43d07b1) (w 0x2cb23bdc35b06ba 0x1dec0e047db8bde 0x17e435385b68383 0xdb41b583d10876)) (q (w 0x1d345b887548d4f 0x7060e088328ef7 0x220440f84130efd 0x742209c80b108a) (w 0x2c424c84130d4e 0xf42353c02b0b4a 0x7440bf836b1692 0x2c424c86a70826))) (q (q (w 0xac3eb85a50056 0x156432b81c08827 0x1a7c2b286711692 0x2c424c802b0826) (w 0x4c40cb41c18b4a 0x15a40a884e50a06 0x1a7424e856f0ce2 0x7045cd41518a2a)) (q (w 0x4ac28141c18056 0x7042e58b9a8827 0xedc5ac402b8056 0x6fc452872c8383) (w 0x1a9e12d8935035e 0x10f45a4832702e5 0x1fae21a88d48eff 0x1fd617f8195075d))))) (q (q (q (q (w 0x96a020c0410821 0xe52112c1bf044a 0x5c5b044118bf6 0x2d24208800e900f) (w 0x15bc0a385028823 0x24ae4a481d69233 0x266238dc49b0e35 0x2d02234c46f08d2)) (q (w 0x1a9a237c3590662 0x18ec19b829d044e 0x1c7a353c5cb0efe 0xc523bfc44f0486) (w 0x18dc2fd856f02da 0x52c038824b056e 0x19c45a486a70a06 0x167c28a869d0e36))) (q (q (w 0x254639586a78b96 0x257e19182eb070d 0x195c4b6c8db1049 0x26a649c872c9317) (w 0x262a4a8c9510055 0x142c2ac84f9058a 0x2d34338498b8b96 0x172c34e871b1377)) (q (w 0x24c24c5c98b0e56 0x229450784ab0efe 0x1ed42738825079a 0x18844c586570e86) (w 0xb123bfc5a90b3e 0x25424c5c55909f2 0x106a3bfc02b0efe 0x172c5a68b411692)))) (q (q (q (w 0x18dc5d6877a8837 0x10d430a89250c82 0x172c058898b0836 0x106e3bf89510fae) (w 0x2142020c6b50081 0x14541ea865312c6 0x194c60846418a16 0x65c083893b112a)) (q (w 0x126c2b785690302 0xc8419a8b4d0622 0x164428186710262 0x19042c4869d0826) (w 0x2e74015859f0836 0x14cc43a41078836 0x167c29186530626 0x2e6c20d802b020e))) (q (q (w 0x2fc258402b8836 0xc460088ac0820f 0x15a418a818b09d5 0x18dc2fd84cb0ade) (w 0x18d45a485b5080a 0x140c4dc824b004e 0x175c338833700d6 0x19c40a585028837)) (q (w 0x12c638d85cb00e2 0x13ae2eb833b0ce1 0x18d62e5843516d5 0x7745ff833d0629) (w 0x18d4338850714ea 0xc5a0eec5cb1692 0x145448c421f843e 0x18de13b83188c6b)))))) (q (q (q (q (q (w 0x1642320ca970256 0x1454338863d0c6a 0x18f60bf8a468c6b 0x193220dc41b0961) (w 0x13fc18f827904da 0x126c0588b6908c2 0x12c628a8b4d0cda 0x21ec35ac69d0c69)) (q (w 0x6bc50e471b8056 0x215c098842d114a 0x126c0a8800708c2 0x1cc45a685d50d3a) (w 0xcdc581855911fa 0x1754058887b0672 0x1e38d802b169a 0x20345ce86a710f5))) (q (q (w 0x1c190888f1302 0x1f82003c02b0e36 0x2e720a8c8210366 0x145431a841b066a) (w 0x542003c0070d3e 0xf243d2876b0fba 0x20340dd88830af6 0xebc0c7859082a3)) (q (w 0x21ea0d9c69f0ce2 0x19c2003c02b000e 0x1e2c2de88350962 0x2d9c34e85150fa6) (w 0x542216c5350a72 0x2e845b488bb12e6 0x1f4c42385bd0532 0x2d9c1778b7f085a)))) (q (q (q (w 0x14d429c849d10ca 0x2034291869d0a66 0x1c2d2887b0812 0x21920a8c02b111e) (w 0x2dfc29185331272 0x1c441888f10f6 0xac0a8859f10ae 0xae32b87e4800f)) (q (w 0x10540a8c4df0981 0x1054260442d8ad2 0x18d638985108963 0x14cc0a846a780ba) (w 0x179412486268e37 0x1ae446586c50e12 0x1cc624b86148e13 0x174c28c8bef03a1))) (q (q (w 0x11fc30e477b8ab2 0x1cd41478b0b0b72 0x1dec601428f8ba6 0x20fa3bfc0070a2a) (w 0x1fac03847e185d6 0x22fc00c8a97044a 0x15e441885bd126a 0x6bc0d482071172)) (q (w 0x89c147825a9233 0x195c21a883100e2 0x2f3a4a8c0cb131e 0x2e1c41883f30772) (w 0xfce20c8b370cae 0x13441e786a70959 0x56429980b710c2 0x1f54277812b16b2))))) (q (q (q (q (w 0x64403581390ec6 0x15e42bb81bd17f6 0x254403683f30b7a 0xfce42181091232) (w 0x15ec1e4897b0009 0x20b440785791676 0x233c54d86570f02 0xb240448895014e)) (q (w 0xee45d18237037e 0x10d42ed861d00e2 0x22fc4c78b371616 0x248a053c1af0196) (w 0x2adc2998b6514de 0x16e455d847f0c3a 0x4640a4806b0b6a 0x1ac0e189570322))) (q (q (w 0x6a41008209014e 0x16842728047035e 0x1c2d1877f07e6 0x88432b8ae0814f) (w 0x2e1c147825b044e 0x2bcc4c7843500e2 0x52606580b10832 0x2d044d6889706f9)) (q (w 0x2b92100c06d0c82 0x26b406180af0456 0x209a057c1170232 0x157415f8151096a) (w 0x203c211834d15de 0x160c32b83db1046 0xb4c17e8bf90bc2 0x2bcc5c38201015e)))) (q (q (q (w 0x11c05886710832 0x5240c8806d09ca 0x17840848718815f 0x14d429c82008213) (w 0x1ac272804716b2 0x122408442018322 0x168c02385e10c4e 0x8ae00385a109ca)) (q (w 0x2bc2de820117f2 0x168c1f980a70292 0x29e3bf80070b42 0x2be09585af152d) (w 0xa2c0a4c34d135d 0x1bd40eb83ef01aa 0x1b4438086a90d8a 0x11941d986b91196))) (q (q (w 0x8ec13084450146 0x189c33e890d121e 0x842bb8a9b0c52 0x168c0fa85e10af2) (w 0x2fe400385a10812 0x32c09c80af17f6 0x29c35286710b7a 0x2fea053c77f000e)) (q (w 0x10d45a6420180c6 0x1c100898f17f6 0x26ba100c0a70efe 0x1f6c1f5834d0d5a) (w 0x195c4118827101e 0xf6c1068bb105fa 0x2a6c486890f038e 0x1784128825511a2))))))) (q (q (q (q (q (q (w 0x208c0a4880e8477 0x44417e80c70cae 0xcfc0c881530232 0x1cc45a68bf90476) (w 0x1dfc2d180470162 0x16842728201014e 0x526053866d000e 0x263c21a8b4d1805)) (q (w 0x1c0a480a70efe 0x1f5a053c0a70cda 0x2bcc5c383d10772 0x168405887310832) (w 0xc720a4c515000e 0x14e41e88201845a 0x1f5c0958b590a6a 0x14540a480cb0ba6))) (q (q (w 0x19c43bd87d68293 0x2bc3eb423b800e 0x8ec065851b051f 0x1c05381490d4a) (w 0x10541de87548293 0x10d43f58615124a 0xcfe0588b4d0a32 0x29c0a487d700c6)) (q (w 0x3d2053c0070b42 0x279c08c811105fa 0x159c2ae85030982 0x11c487810907b6) (w 0x29c5d484e50a2a 0x2e3c00385a30b42 0x3d628a80a70ce2 0x1c053822b1751)))) (q (q (q (w 0x29c07a8b8f0b7a 0x20ba07ac0a70b12 0x42432b8497169a 0x2ea4023822b0b7e) (w 0x139407a85a3014e 0x29c5c780070b42 0x3d4053858881eb 0x248c46389ac814f)) (q (w 0xf4c54785350a72 0x1a840ca84e51236 0x3d617f80470a2a 0x1032084c48d181d) (w 0xa541ce861d03a2 0x1caa0a4c1c3041a 0x168c2d080a701ea 0x10643aa40a7800e))) (q (q (w 0x7ca115c92511aa 0x2e9a0d5c2750356 0x89c49a43bd8cae 0x103617887e487e7) (w 0x140c28b84b10ad5 0x1cc429984df170e 0x2e92246c0b107b2 0x10d4258cb4d0cae)) (q (w 0x1a943388321131e 0x16843bf80a7091a 0x2d3454a4517800e 0x1a8439884df0ce2) (w 0x117401b81488acf 0xe643d98bef001e 0x15943388b410772 0x226459b8c030293))))) (q (q (q (q (w 0xe66058856707b2 0x145c1cc8435131d 0x1dfc00385a10b46 0x156c2ae84228733) (w 0x3c22e863b006e 0x19c45a083b917de 0xf6620c8b87166e 0x1b1422580bd0035)) (q (w 0xec425a80bf04ba 0x209c570813b159a 0x6e32b846d1046 0x2f744138ba312e5) (w 0xbc400d82f30cae 0x243c4868a9b038e 0xf640158bfb0bc2 0x106459b8b87080e))) (q (q (w 0xef200dc67d11a2 0x134c00d8321169a 0x19c419084b08037 0x185200dc01b0d4a) (w 0x6c015c4350212 0x2d041ae81488037 0x1caa05ecb370aca 0x6c2b286710d42)) (q (w 0x29c058877f0732 0x1dfc01580070b42 0x6e05880070b42 0x1232084c9ab0fe1) (w 0x1efa0a4c0b10ace 0x2d045d18aa5166e 0x4240158bf9169a 0x29c00385a10036)))) (q (q (q (w 0x194c3f9401b8162 0x142c084c97d0057 0x1c22179c01b014e 0xf3c4c381b10aea) (w 0x217c3ed83b1010a 0x2fc1ed83c30e36 0x1d7c5aa890f09ba 0x21043f987d10f36)) (q (w 0x1a842048ba90ca6 0x2c7c01540858ce2 0x2e3c2c480850642 0x1c2d0801b05e6) (w 0x174c084401b814e 0x2a32042c50b0ab2 0x18d4528410988ca 0xbce1e7809300ba))) (q (q (w 0x243c0de84450211 0x15e42bb8a9b0c4e 0x2ba084c5e111a2 0x32c5fd806380c6) (w 0x1c053801b010a 0x16f406581390212 0x1c2d084090036 0xb841a5899c815f)) (q (w 0x1bdc0eb83ef0516 0x1c3436887010d8a 0x119412483b30e0e 0x243c48681b704c2) (w 0x15dc31486270cfa 0x13402980590af2 0x10b2029c10900ae 0x7d402940578a66)))))) (q (q (q (q (q (w 0x16f40578ba90226 0x168c2d084090036 0x6f41794053800e 0x137402cc5790aee) (w 0x195c031882c815f 0x6c05380850196 0x6e0298b8f00a6 0xf445d181d10fad)) (q (w 0x1cc420c8b37170e 0x6c00385a10162 0x18ec3eb40538a2a 0xf0c35340858a66) (w 0x42617480bf159a 0x4220e8c7db0d89 0xa3a084c577079e 0x13bc0848845067a))) (q (q (w 0x14543fb87d90ece 0x218c06581390b7a 0x29c02985d3010a 0xcfc3eb40538036) (w 0x6c2d086a50476 0x2f2029c053000e 0x8ac21e822b086a 0x15e40498576810b)) (q (w 0x1dfc04287d6814f 0x1c2d180b100a6 0x146c03140538036 0x14c3eb80638196) (w 0x137c02b40538036 0x14c5cd40578a2a 0x2bfc203401b8036 0x2cdc5c383b906fa)))) (q (q (q (w 0x2d341ec8b410832 0x14e28a80b10e62 0xf6420c8b37080d 0x2c43988149169a) (w 0x1cc45b540858a2a 0x2f635085150162 0x2854084c15f030d 0x219457f882102de)) (q (w 0x1b7c38985110a0a 0x24c2e288cb00ba 0x2ccc15880bb014e 0x20d419188b90652) (w 0x1f7427780f700a6 0x211c5df87a50ed6 0x28dc41a4053911a 0x14c3fc8085017e))) (q (q (w 0x1b0a029c847177e 0x2ec02e82b10646 0x6f42bb80a7079e 0x32c09c8bbf0af2) (w 0x13bc2d480530b7a 0x1e943b587dd0b42 0x6c4238007111e 0x75c0dc83ee80a7)) (q (w 0x1c1c36887010d8a 0x263414284650492 0x6dc1e783c90c52 0x15e435d85850c4e) (w 0x211c3d287dd0812 0x14c44485dd0b7e 0x22342d085a303ea 0x14e00d8883000e))))) (q (q (q (q (w 0x16f40658139015d 0x2282042c4ef017a 0x18a40a282610172 0x17744c688c5015e) (w 0x2404288890b7e 0x135c05f8acd0052 0x1fe402b886505e2 0x13bc02980f50d42)) (q (w 0x1dac3ee85a10b46 0x1c446888f0f4a 0x12aa003c01b1106 0x2ec04940298126) (w 0x15e2ba84ae80a7 0x98431440858566 0x21ea057c5e50b0a 0xe2003c01b000e))) (q (q (w 0x1534345401b81c6 0x151c34240b986d2 0x2d744d487be817b 0x10dc2918639001a) (w 0x3d61b980bd0d0a 0x2a4a07bc00d03dd 0x1aca0a4c0070bee 0x1ddc0068ae10f16)) (q (w 0x92c15b41ef97b2 0x15340f784f90ce2 0x1a4421b86850d0e 0x1c2fb806b0292) (w 0x12642ac89ba8293 0x169405880070d22 0x104456b40b18292 0x156413185b5154a)))) (q (q (q (w 0x1c2fb81490162 0x52625e80068163 0xd041b3801101ed 0x2ab424989910d0e) (w 0x17dc34c80b90822 0xd041b380f683df 0x201c4c884370d0e 0x1a6405c841103de)) (q (w 0x169405881490bee 0x14dc34240b1800e 0xf5407a40b98bee 0xdc41b980b90822) (w 0x1c13186910bee 0x1a05cc0b10b3e 0x10f40f440f58d22 0x5262fb868481ef))) (q (q (w 0x1c29b85150835 0xa7424f864c83d3 0x2b5a0f7c5590a32 0x7bc33885b50496) (w 0x1a14343854d0822 0x17dc07a81e9086e 0x2e4058859f000e 0x2e611881348163)) (q (w 0x4d61b8874d0111 0x2c20f4c1930add 0x105c1cf40b18b96 0x8ae254857a83df) (w 0x5ec0bb81ef0a11 0x26c426241ef8a8e 0x13344498bf30a8e 0x8ee1ba86868463))))))))) (q (q (q (q (q (q (q (q (w 0x2c2430281ef0635 0x9862a380bd086e 0x25b432d88db10a1 0x2a9411a84408517) (w 0x181433889cd0a02 0x10dc3428b090c5e 0xa3c285828a851f 0xa2e00380f50162)) (q (w 0x445ae88e90e59 0x18143df800f001a 0x24e441242b78bb6 0xc4c32d882d104e) (w 0x2c4130828b0a46 0xa2e00380f50462 0x10dc584860517d9 0x2022179c0bd082e))) (q (q (w 0x20ac32d88410f16 0xa2e14580b10b3e 0xa2c29b8515051d 0xa2e058800701ea) (w 0x9862a382f304c1 0xdcc21b82b70d09 0x3d4130828b1612 0x283c3534261800e)) (q (w 0x10dc0068452851f 0xd041b8836f06e6 0x9842cf80071612 0x67207ac28b01ea) (w 0x1c14580f50a6e 0x98632d8ae081eb 0xa2e3468b0906d2 0x1534130836716ed)))) (q (q (q (w 0x2c421b88750516 0x2c600380f50d32 0xcd420f89430d0d 0x3d434c80b106be) (w 0x126c19940b1800e 0x14542b28b171612 0x2c429b86990d6a 0xf42058c00701ea)) (q (w 0x1a440a440f5886e 0x986003887f0293 0x3004145c5cb1745 0x1c4198261137e) (w 0x52460042618162 0xadc5bb89be856f 0x2c4003883304c2 0xdc41b980f484c3))) (q (q (w 0x2dda07ac6910d12 0x98407a89bf06e2 0x1422058c0070162 0x5a404a40f588aa) (w 0x5b40a38314812b 0x133452e84d284c3 0x6b41018224856f 0xc2c4ce41bf837e)) (q (w 0xf2425382db055e 0x13f457b89ac844b 0x7be13f81ef082e 0xfdc5f942f38d12) (w 0xc4e2418af68617 0x61a18ac69b0f4d 0x23430c431b8dbe 0x1bfc2534333811e))))) (q (q (q (q (w 0x22e4149870f005a 0x301c46682248527 0x17144a742259072 0x1b9436086f3051a) (w 0x4f40d1821b0de2 0xc8c1c482b1061a 0x22e439d814f12be 0x89440841a3919e)) (q (w 0x86e41f87850f72 0x257c0d1825f0619 0x1dc20d1c83d0646 0x1c9a112c7770686) (w 0xe5405c425f8896 0x2a942da84351436 0x29f428180271162 0x1a1434786630cc2))) (q (q (w 0x2a0418640b9800e 0x6bc12d82190b62 0x257c19188b90506 0x1ddc1498ae084b7) (w 0x1a241bb8b9f001a 0x233c12d821a851b 0x53414688951056 0x8c417986890682)) (q (w 0x1564331866b0cde 0x183405885a10a16 0x24ea0a6c0070c1e 0x19c210dcaa502ea) (w 0x26b41e282d10cfe 0x86e10d88bb001a 0x21a0d1c2250345 0x4940978071037e)))) (q (q (q (w 0x6fc3328688837f 0x225441581a3154a 0x10d42d585b10436 0x140c01385010236) (w 0x18340fa85a9029a 0x53600380b90c1e 0x1a5434483690621 0x1834307814d0347)) (q (w 0x140a0a6c0070172 0x2c5c306860f04c2 0x534349851507a6 0x53605880070b42) (w 0x6fe3bb88b915c1 0x536058814d0b45 0x2f1210dc3750d1d 0x5345134231811e))) (q (q (w 0x11fc481868884b7 0x2c5c28a86930a02 0xa3623f844084c3 0x1c0a6826104b5) (w 0x304014414d8162 0xafa014c4ad0f5e 0x304029425b81ae 0x20ca149c4ad00a7)) (q (w 0x2e460042f38cb6 0x21e205cc14d1066 0x53400381ef16ae 0x7be05c80b10b42) (w 0x18341e88377114d 0x96c014433f8c1e 0xcfc40f8bc90686 0x1e8428585151126)))))) (q (q (q (q (q (w 0x20cc42283230fb2 0xa141c3402990c6 0xcfc4508582867f 0x207c5e4834304b6) (w 0x5d43aa819f1276 0x9c2818aa5025e 0x176c3ec87670052 0x183c30683d102b6)) (q (w 0x218c41988450646 0x2c42d1888b03de 0x53405c80071102 0x9c5f885028053) (w 0x534014887e8163 0xf441b48b228053 0x1c097c60d0c1e 0x21fc01480b9029a))) (q (q (w 0x2bd42844029829a 0xc4c48140b98a02 0x1d820a6c6850d12 0x195c412412f825e) (w 0x10d4289850083df 0xcfe1e6885684b7 0x22221ccc00f179d 0x25121cfc1130bba)) (q (w 0x2754146806d08aa 0x2552146c00d0022 0x8c434742df85be 0xf161918aa8877b) (w 0xf4e570865b0e5d 0x17b41eac1d50b09 0xd3c2f8867a87b3 0x10662f1889e882f)))) (q (q (q (w 0x106e04c809b071d 0x221c32b812f111d 0x5b4460412f8cb6 0x107e048843882db) (w 0x2c5a216c53d16f9 0x1a7c27544398a6e 0xc161848304888b 0x2f02229c2f9118d)) (q (w 0x16041cf44558bae 0x4d63078134873f 0x2cf20eec69f03b9 0x1a8c524448d866a) (w 0x104e28d84128927 0x76a079c35b01e5 0x6a40d341db87fe 0x126630b8b80834f))) (q (q (w 0x29b20b8c4df02e1 0x115c56a449f8ed2 0x1edc13b85bb1746 0x1a142a887b30b2e) (w 0x181c05e8ae3120e 0xe7e310839e894f 0x12620d3c1a70385 0x136408341c3935a)) (q (w 0xa4e2688292820f 0x280a24cc5c715a5 0x15b2258c4e5093a 0x1fda25ec4e50316) (w 0xf4442a84bd1552 0x176c307860d11d2 0x1f5c44784390d26 0x218c44082f3110e))))) (q (q (q (q (w 0x145441988450646 0x4bc41942f390f2 0x2944053412f85e6 0x1d944b587f285e7) (w 0x44007872c89af 0x197c44f44eb801a 0xd9c48944f981b2 0x145e4178ae10a27)) (q (w 0xb3a2acc28b16ed 0x14dc5ea42cf85fa 0xaba097c12f10f2 0x183c4b8455d80a6) (w 0x10f42dd456786e2 0x4d6307822d026a 0x1dda0b9c43d02e5 0x6922c4c37106e6))) (q (q (w 0x217a09ac1350266 0xdcc34441a58ca6 0x160a2d2c54d0b43 0xa141c645af87d6) (w 0xa2440645dd8692 0x17c656482328bdb 0x185c4d689b50ee1 0x18be3e9880c8c2b)) (q (w 0x19a45a684351249 0x71612a81c48c6b 0x260a31cc7c30a11 0x2864281464186d6) (w 0x24fc43a465f8a12 0x19ea334c877109a 0x19fe5fe865716f2 0x20ac41e83c50fdd)))) (q (q (q (w 0xafc5178be28d4b 0x109c22c84a28d5b 0x29431c44598852 0x26b2251c4c1098a) (w 0x9cc151463981de 0xc72359c6510c8e 0x78410a46378c6e 0xb644c346b5852e)) (q (w 0xf401c84ca8d87 0x1e6c3e886c68073 0xd7c34446c78ebe 0x23404781728de7) (w 0x11fc23d858c82e7 0x164c45d858c8deb 0x1c265e388468def 0x1c4e42b89411019))) (q (q (w 0x24404782350a01 0x440078038846b 0x1c6e1fe88aa8e33 0xee01d803d0b25) (w 0x1bdc3d984fd0b1d 0x3d607a895c8b27 0x23f2393c2230639 0x16d207ac13301ea)) (q (w 0x163a2e7c2270b9e 0x215a398c27504f2 0x1d564468889127e 0x1d96139826f0b1d) (w 0x16322f8c5f1063d 0x17c23b3c481090a 0x17c60988373011a 0x27523b4c60b0b75))))))) (q (q (q (q (q (q (w 0x182c459477b887a 0x1e162a589048eff 0x623cdcc091059 0xda3d2c00d0022) (w 0xb4201bc00d0022 0x18441de47af81fe 0x1c6e38d8010877b 0xa7410b82570c95)) (q (w 0x1fae34d868484af 0x282a1e9c00f07a5 0xc0c10747ef85fe 0xbf402386b4841f) (w 0x84602382108607 0x1ea2403c3730d1d 0x167437041018202 0x20460ce8a268dc3))) (q (q (w 0xaf243ac65b1045 0x27dc575487785c2 0x19842da487f8ffa 0x12dc1ed838b04ea) (w 0x216c408860f0a46 0x20442a3889315c6 0x225625b885a84eb 0x9d413d838b07b6)) (q (w 0x20442a388930a46 0x12e41f684f884eb 0x20b4413880f096e 0x151c44a44f98f02) (w 0xfac56f48998a46 0xd4439881907da 0x1f2427c88dd114f 0x20442d48135025e)))) (q (q (q (w 0x19cc291854704ba 0x22642a3885b09de 0x4d441544f9907a 0x57c36b48999022) (w 0x2c7c1678a6700c2 0xbac19186a50562 0x1f2412e887307da 0x25bc06380350572)) (q (w 0x225442d8375026a 0x148c09a8547025e 0x226441e881109f2 0x15642a382751126) (w 0x1a5428940619022 0x1b5a030c81100c2 0x1674212412f8062 0x152c2a68310826b))) (q (q (w 0xa24021406180c2 0x2c2c33384768087 0x232c192838684eb 0x2cc2167c14f0142) (w 0x2242192c3eb07da 0x18434744258c0a 0x12ec466809488ef 0x1f2441588a7096e)) (q (w 0x25654888dd10e6 0x20ac40c83431079 0x2343bd808889f3 0x9dc13a8ba28a8f) (w 0x151c307868f0d0a 0x151e330839484eb 0x1a1413a808d0122 0x1840ce88110c1e))))) (q (q (q (q (w 0x1e8c2448134833b 0x1aec4b48627077e 0xdc39780190b7e 0x1ddc2458011001e) (w 0x1c6a09ac6110bb6 0x14020cdc2350336 0x165c23d82358cc6 0x1a140cd808b03be)) (q (w 0xdcc5d987a48337 0x11ee39d857884eb 0xf4a245c8751081 0x1e321e9c00d0022) (w 0x12ee01a80310976 0x1b1435480d700c9 0x153606d80648a97 0x18a43138b130141))) (q (q (w 0xaf22acca9b11ba 0x1bca36bc1d50692 0x35c55c471b8d2a 0x1af435c80050a96) (w 0x1dee16d881c8a97 0x18ec33382270b6d 0xc443c6c43b115e 0x201c408819d0d0a)) (q (w 0x18d41f947a580c2 0x4c460980870c76 0x674344831102e6 0xdcc188417380c2) (w 0x1e94306819d02e6 0x1e3434241739022 0x75415e43f38c1a 0x20f427c809505c2)))) (q (q (q (w 0x13e63318aa4812b 0x5cc1bc878d8d0a 0x11dc0308761033a 0x25604a887288ef) (w 0xaee01382bb0f0d 0x19cc27780951031 0x11dc303889302e6 0x1840ce81a31022)) (q (w 0x181c1bb87b6812b 0xddc18841a38dfa 0x1840ce868f08ef 0x1e1e33180b08d1f) (w 0x149c1e282fd0fe1 0x1e1c416883f0f36 0x68c3df8689132e 0xaea1e2c061033a))) (q (q (w 0x6743a442bb9202 0x6bc45c88368e93 0x16c449781ad0842 0x13a441580b9132a) (w 0x3ac168808701ca 0x5244748585038e 0x101c3a485db132e 0x176c01483c50576)) (q (w 0x2540d181730d1e 0x224c4088061033a 0x216c04a819d08ee 0x10ec53e8684812b) (w 0x204404a860d00c2 0x2e62f283d4812b 0x21e2075c55d0955 0x4401c4095812a)))))) (q (q (q (q (q (w 0x197a0b9c3731766 0x1c6409885f1002e 0x2540ce806101ea 0x5cc4ef8038802f) (w 0x89c19b8935117e 0x1c6201cc63b0ba6 0x5c51340f5801a 0x1bf427c84a6802f)) (q (w 0x67404a801701ea 0x160c439417380c2 0x6b60738b0e8347 0x27742ed83db0345) (w 0x1a9215dc173012a 0x3d415d88d901ce 0x254591819d0072 0x1e3400bc01700c2))) (q (q (w 0x1840ce809501ea 0xe42ed81a28073 0x5cc0bd88d307b6 0x2540ce80f5002e) (w 0x66c543401780c2 0x227404780e309c6 0x100426088d30c22 0x3c433188fc8073)) (q (w 0x23c0ce83bd0072 0x100446987850d2a 0xb1c04a8061002e 0x2afc200861111a6) (w 0x8d201cc017012a 0x19a2071c68908fe 0x3c600b8061113a 0x25407884e30615)))) (q (q (q (w 0x13b425140f1802e 0x198c23f80bc82e7 0x2c1c3e188fd0a12 0x3c40b983f711a6) (w 0x5c047809500c2 0x102c4ee40bd8072 0x67405e8313029a 0x254030889d011e)) (q (w 0x2bc201cc039002e 0xe400b836f01c6 0xc3201cca2700c2 0x864415883d0646) (w 0x46c33383410b6e 0x22c458a83f30ec2 0x183421d895911ca 0x5c04a80610072))) (q (q (w 0xe61dd8402802f 0x5a030c6050475 0x184c13040958d26 0x5c29b8439084a) (w 0x38e5f389f2817b 0x14dc21c827f0d11 0x29cc1c640f1802e 0x16208dc289039a)) (q (w 0x24fc39640598362 0x2ecc00881350e5e 0x169438d827508ba 0x1a2428a8439017a) (w 0x5c29b89a70f0a 0x53628a8aa4826b 0x5ce00b85370d12 0x14dc3c281350519))))) (q (q (q (q (w 0x5cc00b8439017a 0x145445b8438826b 0x2b620cdc0170a6e 0xb42c183ed07d6) (w 0x162430a870f0dfe 0x1efc5ae8011001e 0x2f438d845d0336 0xd0421c85db0a2a)) (q (w 0x5cc00b85370d12 0x2bec1e9419b826a 0x14dc09a819b04c2 0x4d60b980bd002e) (w 0x234c602847f1359 0x1a240b984fd026a 0x5c29b84390a2a 0x189a09ac095017a))) (q (q (w 0x1cba0cdc05f139e 0x676008800d001e 0x1f920d1c36f0d11 0x2540b941cd8e6e) (w 0x2f609a80bd07a2 0x1e1400b853704c1 0x5ce05e80950c42 0x5cc44584370179)) (q (w 0x141205ec135012a 0x86a09ac44d089e 0x4d431341738c1e 0x441cc41359626) (w 0x86e24889e08433 0x8d60318afd0ce1 0x85a0a6c14d002d 0x6bc3d1828305fa)))) (q (q (q (w 0x135c0df8a35070e 0xdc19182eb163e 0x534570800f06f2 0x1a241a082350052) (w 0x10e428a80f10c0e 0xe042d480170a6e 0x96c2d58b6a8053 0x864014877713aa)) (q (w 0x1a2411a814d001a 0x10e428a814901e2 0x2f404a80170a6e 0x94c12c83aa8053) (w 0x25448b8028806f 0xa605e80170a6e 0x1a24307814d07a1 0x5c29b80bd0d0a))) (q (q (w 0x10e2014c029012a 0x5c05e80290c1a 0xa65d4888c802f 0x202204ac4d11071) (w 0x57c15f40bd8fa6 0x24c25740f182c2 0x131407380f48293 0x11e42428570829b)) (q (w 0x85e00b8006837f 0x1552129c54f0981 0x1eca130c553002e 0xb34165853f0a76) (w 0x226c43342759472 0xaee1d983ee851b 0x20d207dc5c501f5 0x21aa163ca251456)))))))) (q (q (q (q (q (q (w 0x20b2185c6530caa 0x7aa189c831121e 0x1d9448f41eb83c2 0x205c1a6883a8733) (w 0xef624d86b28767 0x203a1e2c79910b1 0xc145bc43d38cae 0x5dc1e0430594aa)) (q (w 0x20a21eac31d062e 0x100643883f38cae 0x205a201c5951359 0x1f72203c821002e) (w 0x1bda205c7c5002e 0x832210c4bf02fa 0x23d20d4c1a90e6a 0xf6c264442589be))) (q (q (w 0x19ec06385230b06 0x2c2a21bc34d057e 0x10b221cc06b044e 0x2d72216c7c70caa) (w 0x13343a283d109a2 0x1176007800d0022 0x185c1c586590339 0xb0e30a82c288ef)) (q (w 0x275a034c59b00d1 0x67223cc2a10b3e 0x1cf433844a38ca6 0x1a1c59389f50b5a) (w 0x1c940ce835f066a 0x3c006865d0cb2 0x5c3e3869b0022 0x167c21444a796ce)))) (q (q (q (w 0x10b42644429893a 0xf44d684df0986 0x10b60078011001a 0x1a8419a80631221) (w 0x195c390819d0e4a 0x3c00686550ca6 0x18e18884a70022 0x174428c81dd131d)) (q (w 0xb443b941dd886a 0x19ec253c341069a 0x440078617001a 0x128a261c777135a) (w 0x3401e861700d2 0x702034c00f0022 0x148c32a872113ea 0x135e32b84c30e4a))) (q (q (w 0x3c00685db0c36 0x19cc15c837d0022 0x148c21c81c089db 0x3432b84c30e4a) (w 0x1eda0e0c011001e 0x18c188806909da 0x12d40ea86ce89db 0x5a42c1858508da)) (q (w 0x178426182bf0caa 0x3c006870f005a 0xd341e882e10022 0x3426b41d58eee) (w 0x2cd226bc011001e 0x1c33886490642 0x13e647b869d0a2a 0x8642e584d70bb6))))) (q (q (q (q (w 0x1efc329819d03aa 0xb841a6837d09da 0x18c3bb86730572 0x13e20eac31107a2) (w 0x194c0ce85cb05d6 0x18c3bb867300d2 0x1dca276c31107a2 0x145411a44f99296)) (q (w 0x1c9429186550e42 0x187c32b84c309ae 0x13e403484ed0bb6 0x3c30b800d0d3a) (w 0x18c33989ad0022 0x2d62034c1d50622 0x82411a866117d6 0x43c28a8afd0416))) (q (q (w 0x195401d872105a2 0x195c26187250a46 0x185c2ed861b0c3a 0xc440318673135a) (w 0x4403481d50ee6 0x70201dc00f001a 0x185c2cb87bf0bc2 0x3c008800d007a)) (q (w 0x67432a87210383 0xc44031803b0ca6 0x3400880690032 0xb44112403b801e) (w 0x18c1a089ad0c2e 0x16bc4bd854a80d3 0x176c0d881350932 0x1c3c37f802d0d0e)))) (q (q (q (w 0x185c1c587bf0c2a 0xf44175845d007a 0x98c00c80630eee 0x2d9c007800d0022) (w 0x1a4c18841d58076 0xd2c32c819d03aa 0x1ddc03487250c2a 0x5c3e3834100c6)) (q (w 0x2d9c0078011001a 0x2d5c18840698076 0x2d9c0348b5d0682 0x74c56d40698076) (w 0x12ac06082870e82 0xe2c3df84ad14a2 0xb430b8659033a 0x3401e870f0dfe))) (q (q (w 0x1a422e800f0022 0xec5b380170f8e 0x18c3bb83d105c2 0xc8c07584ac83ab) (w 0x75430a872505d6 0x3c006870f005a 0x18c3bb845d0022 0x75601d8b6707a2)) (q (w 0x44007800d0585 0xec5b380170f8e 0xab42be86708413 0x12a408483890642) (w 0xc44349850b017e 0x1d0446586df135e 0x1ddc1e8820905c2 0x1c3c286806900c6)))))) (q (q (q (q (q (w 0x44007800d0dfe 0x5c3e381d50a1e 0x2d72105c03b16ce 0xf3406b84eb085a) (w 0x82c15984af0126 0x34387802d135e 0x143c0348011001e 0x5c3e381d50622)) (q (w 0x824170803b16ce 0xf4422e80630eee 0x1c943c886148077 0x15ec452865d0792) (w 0x1bfc01682ef0376 0x1f1c01d87a30e1e 0x3c00683d1002e 0x1a65ed802d8022))) (q (q (w 0x75601684a316cd 0x1c942c081dd08dd 0x195439081d500d2 0x3c008802d16ce) (w 0x19dc4734069801a 0xbbc03487711152 0x2d9c01d87a307a2 0x33c5b34069805a)) (q (w 0x1a43bb82f5005a 0x33e1e8803b0f46 0x160400c861d0381 0x1c840348653033a) (w 0x340168b670caa 0x1aca0e0c00f0022 0x1a7424e8671066e 0x67428a81c10b96)))) (q (q (q (w 0x1c9401d80690ca6 0x195439080070cae 0x34007801116ce 0x13ac1888581005a) (w 0x133c33a88e8800f 0x1e0168b67000e 0x434085822717a1 0x13fc1838b4d063a)) (q (w 0x172c4c585b3086a 0x19ec2ed85e10432 0x235c07a87450a46 0x1c84392800716ba) (w 0x194c0ce86550cae 0xb45b38581135a 0x33c3b9803b00d2 0x1e008800d001e))) (q (q (w 0x1c016867716cd 0xb42618b66819f 0x1c33c80cf00d2 0x1efa003c02d16ce) (w 0xa3a016c0070f6e 0x236c4b485c50b8e 0x176c2fa80190caa 0x1c3c37f83cd005a)) (q (w 0x1174008800f001a 0x1e8c25180070f7e 0x1cfa034c3d10076 0x1c3df803d0bb6) (w 0x33e0078011001a 0x28c409a89651519 0xb42fa801912d2 0x10945ae813f0a56))))) (q (q (q (q (w 0x33c26185230622 0x1c3c37f806909d6 0x1e8c17a838108ba 0x1efc25383d10076) (w 0x3c00889ad000e 0x66251800d0c2e 0xb615781570af1 0xabc0a082450df1)) (q (w 0xc2401640698566 0xf44177870f0dfe 0x6401d87a30376 0x7e40068011001e) (w 0x66008800f001a 0xf400384770f7d 0x1f1c0078011001a 0x1e00c8b67002e))) (q (q (w 0x1162006c53d01c5 0x1784436400f9446 0xdf2008c67b0caa 0xddc003403b8122) (w 0x25ac4ac8b57019f 0x1c2a0891681c7 0x43617f88ea8217 0x197442380171075)) (q (w 0x11c21441358cae 0x91c152415789ca 0x706108820e833b 0xfc20eac69b0f39) (w 0x12e425b80db00f6 0x7761fc8a1680f7 0x7e635085650751 0x82630085ff000d)))) (q (q (q (w 0x82e0f2859b1565 0x83e0ca84e50fdd 0x846198835d0755 0x8662e6849b0c8d) (w 0x173432584510b65 0x18d447f42258bea 0x48456a87cb0a36 0xeec01e806d00d6)) (q (w 0x10e44e4883480d7 0x1a7c42382e100e2 0x71c1058821111e 0x1f3c37a800700d6) (w 0x16cc559858d03be 0x166c2e585f50b6a 0xb844c2831880d7 0x1bc3e5812d0cca))) (q (q (w 0xeec01e800700d6 0x163437a81c703be 0x16d42d987cf1566 0x223c34f85cb108e) (w 0x82c410859b0bea 0x2d344fd8412807b 0x2acc2c687cb15aa 0x11442398071000e)) (w 0xa7432385b50b66 0x166c01e8649052e 0x1ec5cb0bea 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(2,14647012050793696116740),(3,13825851550),(4,3758383124),(5,130307900055741),(6,1153061707440644271),(7,594281344819665946943241633928),(8,8855419009925252890686),(11,2089179),(12,113261375897727),(13,968380583385440407),(18,1040437629345521833),(19,1058467972988494019),(20,139654084771952),(21,128653062037528),(22,2361444481001951723524),(27,9445800424966601416864),(28,963883583579685063),(29,9371878340133253464222),(30,9372031486162768306302),(32,118477977309518738930073624),(33,653666495553708809799954890776),(34,145140367032329),(36,11275534473),(37,13423018121),(41,310768716663095302),(43,59929289596948),(44,267422252563503190270701256708),(46,15089778950057228369924),(47,62129655504975),(48,1153061708514123951),(49,113262651097246),(50,48384350740502),(51,1085498367583641769),(52,269893900516230058884280221700),(56,13691617436),(61,443774399206795821082258019406799140225042),(63,14942214005766452543494),(64,61028801634383),(65,1040437629546848425),(66,59929289752596),(67,106663500832914),(68,106664373272722),(69,113812473921682),(73,2545817330752501710854),(74,963875881494454336),(79,130857655943241),(80,18776927656597554358921924727409786884),(81,7248076835),(82,126457461932231),(83,486404154126893062),(87,62129655570479),(88,8670969634721742733471),(92,62129319632943),(94,128654135623786),(98,10470203538),(101,15906726044),(103,1148531167496429742),(104,1941545),(109,10256632915856673923090),(110,10256777031044749778962),(111,873787398823288983),(112,873798943896707223),(113,9445881512851987423415),(117,27808540748340209276551174),(120,30790016835615),(121,9445602263834016809135),(122,999917328602087582),(123,1062978719441445059),(125,14315182367881767813124),(126,4464364285010708185108),(127,117658147291287),(128,45942428024532054315245576),(131,544986137346211865),(132,1297054836503805975),(133,9445881512851987087518),(134,77380144655278988214927513),(135,1040432681274646678),(137,1080992568865448047),(141,10322725131195962606478501224307352331762620563462),(151,193134968324319696343904960528),(154,12885426235),(157,572017631654584351),(159,396352505497714717),(164,26597733216695082241097734),(166,8191327264457878782105),(167,35738289111057),(168,1013431976379097286),(171,8892344063958369771673),(182,119857573224594),(183,35738087776288),(184,5192928278383094168240447297110198),(185,1148547112495407279),(194,1062978720179380399),(195,1297054836638056472),(196,140203706294462),(203,864779649745649816),(204,50033617788953),(205,4169459615996903612495),(206,1080961229026320552),(209,1153061707239088311),(210,128657222787158),(211,8781519478279179174053),(212,72542633555358405973295240),(213,126456052408487),(214,999917328266420377),(216,4362534941),(217,72845898068471934503747737),(218,35738289102870),(220,47833118335007),(223,9445809449759787311264),(224,574464933835221558874237878436),(225,927837191354130489),(226,12684951717),(229,60480052076579),(230,837753097601630263),(232,963155737759219735990345269254),(234,1148544913673560239),(235,10846928735012546469922),(236,10847144907794660253730),(237,69823768117495332001464478),(238,1085498367583838409),(243,7600900832114974679198),(244,77379554490089513994952861),(245,1148524020133912745),(247,109963646066760),(248,1035923583082487970),(249,1035927981531652258),(251,9445818463006825767088),(252,8301953673608906080416),(253,3758432263),(254,62129789821008),(256,1058449279075868826),(258,2555858464789129534723152861593606),(260,132507192058014),(263,8301940162808614428822),(264,77378779596215884910428319),(267,15638249691),(268,77380144857965714686615757),(269,574472188275695565923736166553),(270,423386749323567177),(271,855787295844196525),(274,8892389116999288594608),(276,633893309312767023386824409256),(277,6241419285),(280,932350688801276086),(284,1342130966160039973),(285,1153061708312797359),(287,62129789599789),(292,1513254010252525640),(294,130857655943341),(297,1148536666665377990),(299,596759038582046463027678879880),(301,1058469622390153421),(303,761933),(304,1008928926440472734),(305,140203907702974),(306,499930348118155300),(307,292766964886396967),(314,68010047315137820840108182),(320,633893310345870262656795377840),(325,132506923294895),(326,1835226),(329,36573400636103198307909638),(337,864788446912544936),(338,1080961229026328744),(339,1080969476504428716),(340,128655075303478),(347,64685206100249713927594073),(349,12027664488512367419461),(354,1062978718233223341),(355,17047437498),(359,4382250252102630294481007007933782284495273988),(367,391848905669009433),(369,544992183921860649),(370,544965794031935510),(374,4026867737),(377,3984911099467372036102),(384,127008559980710),(385,72846340826355751168843929),(386,1144019870952112191),(389,15705260159),(391,572005537026793545),(393,8855473085557984772154),(394,1148541614937350303),(397,1765429197884588056),(402,2089320948503085789934727953776644),(403,1085497268340482223),(404,3959881757),(409,1080995317913796767),(415,139651399532613),(425,571989592027619366),(426,572019281391706159),(427,122106156644342787438133278),(450,1058450378587496602),(453,1148547113099509926),(458,8781713157804248031390),(460,9445818460808339390639),(463,1144042955796766823),(466,66524480462884),(472,5906137113),(473,8043645207329901330495),(475,123709890977964),(476,1062978717293699247),(478,5192893616968946841758949233229992),(480,9372022455321329320094),(481,35737886367764),(482,8043744286523381202967),(489,102266796236854),(490,76775607953990680858509482),(491,13691822274),(492,58830784749615),(494,1745010707),(497,60480052387913),(503,12027664488512367419458),(505,119859250716762),(512,139652607983706),(513,72846303932862655343345815),(514,1035941177416278210),(515,100064014581814),(517,8456454161),(518,837753101695270969),(519,7379093990236192120840),(520,8892393622247377756318),(523,572013783833649199),(524,970579147049783329211019296774),(525,35738154893329),(526,77380661380311125581226160),(527,932356736383549611),(528,8560329704325131124887),(530,8523409194030191943830),(539,534855081420057012385010352183),(540,130857655820461),(546,132505916678317),(553,9445602261084432310432),(554,1085498366040219821),(564,66527903211593),(568,1153061708312879291),(572,8892402623947866644649),(573,486424498045124653),(579,900819989152989241),(581,128655746875456),(582,1148547660305096860),(585,8892402629997261234369),(588,925741),(591,1260139118661004635894923645913445309326950406),(592,1080978823360118984),(600,72846340934452039373889689),(605,14362288135),(606,77379554490089513524912281),(617,14362542169),(627,900822188176384058),(637,77380144799411771899830473),(638,131404995747998),(642,66526628208708),(649,1153061708111552687),(651,633902376736042988719842345018),(659,855785096552456355),(664,140752253845540),(674,105563922063512),(675,9482698439804465733790),(676,8302012224802242437275),(677,8039229191192908943108566340755218931939192913924),(678,688321261420792237570608267282),(684,2292184664665525649434984877096966),(690,13691789501),(691,140203504656559),(712,16175177884),(713,1044962120968954014),(720,1153061707239088287),(723,8892344075503443386521),(727,60480052453443),(736,876621),(737,876589),(740,1153051261744455867),(743,1085498367852109997),(750,4169256925424154697760),(758,9371702663458666848305),(761,1153061705090916390),(791,139649252049004),(795,103366643802266),(796,968387181864665239),(798,9445737374571684036767),(800,842274297670394025),(801,8120508433),(830,843783),(831,72544035543945052127486046),(838,1148550411030372527),(851,28110846062271158846357508),(852,14351864145614343290884),(853,14499438098204019703812),(854,7084387463657905643542),(855,14794631044877875544068),(856,15089787958356128956422),(858,72846340749794557503545480),(859,3252489),(860,14315015698961427202052),(861,7584178244),(862,14610163604140780027908),(863,14794640053176776130566),(864,14942204997467551956996),(865,3691282457),(866,14351918195407746891782),(867,579387977797812130688010534940),(868,14610172612439680614406),(869,1751969531393949754),(870,3186967),(871,235235811468354868127023104006),(872,3186983),(874,3252503),(875,463906499505610799),(876,3186971),(880,8781690621113876734121),(882,3186987),(884,3252519),(886,3350823),(887,3219805),(889,1153061707239137467),(891,1044962120969011358),(896,3187015),(897,3252551),(900,139653681774656),(905,139651399876734),(906,3187039),(907,1071986469458370723),(910,1058458075168858268),(911,277331515939561721611654660100),(913,69823350890534),(915,846779545894019226),(916,1058467423165333691),(917,1835135),(920,127558852403371),(921,130307229196460),(924,1071985916682657962),(925,292768064398008357),(926,15101305004),(928,35738289111085),(934,1071985916682657955),(936,8892402629444485013660),(938,1144046262452551806),(939,1613860),(940,999917878961954975),(942,1040435979809579158),(947,127558852796623),(948,1058472919582498986),(950,8892393620597372362921),(951,1144014369366941753),(957,1080963974248136761),(959,1058473471284469929),(961,106115422937242),(965,4362559529),(967,1153061708312879279),(969,1071985917487964323),(970,8855509141296394911912),(975,60480052404303),(979,1153061707239137439),(981,1148520721666203814),(983,7896062248093343768728),(985,113262516822174),(989,8781695141206379839646),(993,100065961246871),(995,981897980142665818),(1001,884777),(1003,12483289208),(1005,69825901289551),(1007,569483248557709473859642834972),(1008,1035933475532488761),(1009,100065759666233),(1012,109961364316249),(1013,1148548761964495041),(1018,77379554359467530467483801),(1021,100066833408057),(1023,105564391546937),(1032,1917152),(1083,544971293200932902),(1087,56221249227031518946721830),(1096,140203907727582),(1099,65288746528717261354745992),(1101,1835099),(1103,14462598659850004201478),(1104,2089303612203088261587729672962052),(1105,1013431976446140573),(1106,598052),(1108,60480052191273),(1110,1040455223880638665),(1114,463920795304517711),(1116,66524816039972),(1118,72845197051658138817970329),(1121,8560329686730864517286),(1122,62129588461606),(1124,1040449724912836774),(1125,14499483139698522718212),(1126,56630755123279),(1127,458757),(1128,5),(1133,8120926281),(1134,720901),(1135,1013428677844263113),(1136,1153061708514517182),(1137,572019281995948105),(1140,60480052453449),(1142,9408915960510977368218),(1143,108949605043994703552189612036),(1144,391847256200241177),(1145,106115624296602),(1148,1013430327178879126),(1149,1013431976379097238),(1153,8855513644349823500479),(1156,1071984270166646953),(1157,869297544769233046),(1158,69826572509222),(1159,69826572509254),(1162,91813382127671),(1165,68010047216050380687458440),(1166,1153061707239137463),(1167,77380144830941916288123055),(1168,14832672962),(1169,534854781291855223646099546248),(1171,140202632339649),(1172,106115154305177),(1173,88858261603195358521131047),(1174,70126220762173494508462216),(1176,884809),(1177,544992186069606473),(1179,48382269956116),(1180,463922444571959369),(1181,1049443179064270998),(1182,1941577),(1183,7584178249),(1184,598057),(1187,1040435979809530006),(1188,32989107249187),(1190,5906178068),(1191,884813),(1193,292766415130648598),(1196,1153061708111732943),(1197,69826169856038),(1200,16039862342),(1203,12684034084),(1204,508967238280683561),(1205,1153061708111470767),(1207,66526762426390),(1208,1071985916682657967),(1210,3758432276),(1211,557097),(1212,65289410679062857111486612),(1213,60480052191267),(1214,8120926233),(1215,8302003213204337139848),(1216,8120664105),(1218,105007118999590),(1219,3758391321),(1220,59929289924676),(1225,7584178212),(1227,140202632290487),(1228,66525822787654),(1229,544992185599729686),(1231,8892344075504450142368),(1232,1153061708111864030),(1233,66526628094020),(1234,131954818023532),(1239,66524614680598),(1240,1153061707239186583),(1241,7583670308),(1243,4362534957),(1244,102265051635863),(1245,1153051261744545979),(1246,119859250552922),(1248,1153061706769293471),(1249,77380661380308926557708457),(1250,1153061708514156719),(1251,128657491050555),(1253,869295895434485913),(1254,112712828297402),(1256,1076469725167837367),(1257,1040435979876753577),(1260,132507124981962),(1261,855787295844081821),(1263,1058450378654703779),(1266,77380661222659848177696918),(1268,77378373754336014710841497),(1270,104465886789671),(1271,77379554359468630784475293),(1272,61026653888559),(1273,1153061707440644286),(1274,129205368479917),(1275,102265856147493),(1276,77380144799411771899748512),(1278,9445602264933326889115),(1279,65289410679062857581273236),(1280,47832917008409),(1283,77378373745326615895974041),(1284,1071983719337287846),(1287,5906137117),(1288,508965588677877833),(1295,1004412131129745566),(1296,869299193969500329),(1298,14631256191),(1300,6174736461),(1302,17047437371),(1304,508967236401635369),(1305,968378385771602073),(1308,999917878961954969),(1309,864788446912536744),(1310,66524413272105),(1312,7248314409),(1313,122607896027295),(1314,114906549305452),(1317,58639986656818365231055010),(1318,8855473088856519991360),(1319,7248355364),(1320,6174736403),(1323,79791760677936261377589272),(1324,982955523689030385706866073624),(1325,77379554481075716529324191),(1327,17047486523),(1328,48383411142664),(1329,77380144848943669944123561),(1330,1153061708514443471),(1331,423386749323091987),(1336,1071983718196240559),(1338,120960977551519),(1339,6174736413),(1340,1053954476615459010),(1341,1053947873505157184),(1343,423386749323518019),(1345,9777116656828877504516),(1346,12885368873),(1348,50033685274692),(1349,7583932457),(1351,9445746396066469306528),(1356,8892402629997261234384),(1357,7584202769),(1358,1747441190875791432),(1359,7584178217),(1360,633897843965317322347101356192),(1361,117661368910023),(1363,5192891137763953309658147859210393),(1368,109957068914705),(1369,1085496718383702182),(1370,5192891137763953309664195374579872),(1371,8670983144969795371167),(1374,1148541614467588286),(1378,1148521271623344298),(1379,633893310309008307953239031960),(1381,139649252048933),(1382,6174728217),(1383,5839028249),(1384,139653681234011),(1389,170849024859902946555495235588),(1390,170849024859871421358103642116),(1392,927843789497942074),(1393,1153061708111863998),(1395,17046634587),(1396,14647174204573161676866),(1397,4169256925423215099940),(1399,572017632124346423),(1401,1058469622255935695),(1404,1013428126947401881),(1405,140203907621071),(1407,1013430327111508121),(1408,51131921661988),(1410,571992890562502694),(1414,9445881507353825304763),(1416,5906079773),(1417,5906243661),(1419,140203706294494),(1420,66526628208660),(1421,572019280922140734),(1422,14831779860),(1424,140202833617055),(1426,106115624296618),(1428,140753327849533),(1429,140752252764201),(1431,35738154639379),(1433,458797),(1439,396347555681869832),(1442,66526627700756),(1443,571992890495279139),(1445,128657222492246),(1446,13691756731),(1447,140203907596478),(1448,1053959968133062742),(1449,14631256171),(1451,140202833797310),(1453,1080961229026295973),(1455,864795043109781656),(1457,1076489519061254295),(1460,9445818463005819003055),(1462,1040437629076971670),(1463,1071983719337189542),(1465,1040449724912951465),(1466,140203706294479),(1467,140203907334319),(1469,9445746394416463519904),(1477,17046634603),(1478,17047568504),(1481,15637995717),(1484,128654135607333),(1485,15704514680),(1486,17047568570),(1488,72846562344933714600403120),(1489,129758144225455),(1491,102264782422074),(1492,131957099847792),(1493,1144046262451945540),(1502,15704998015),(1503,1144019866925080633),(1508,12886392889),(1513,117660227461206),(1519,1148544911861473449),(1530,1071986469458272429),(1531,106663500800151),(1533,131953878622320),(1535,129758144315567),(1541,1040435979876753583),(1542,572019281995685929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2173218 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x21c0458089000d 0x21ac4c9886c80d7 0x63452d83a8810f 0xa6c3fa40898d42) (w 0xeba045c0710a42 0xd740034121840e 0x82e3058006840f 0xd7418b42358c12)) (q (w 0xa1e0be8922848b 0x1fa43fb84db10a9 0xb0e3b386f6851f 0x14ec26384210981) (w 0x7a2188c3ff0982 0x8bc18e41e98d46 0xf46329886a8663 0x1a1f8c6591109))) (q (q (w 0xdc400343f98aa2 0x5dc1be43ff86e6 0xdea0bbc31d062e 0xe12209c08f0122) (w 0x5fc003438586d6 0x16ec22b843e8843 0x182450444298b6a 0x16d423f85b8885b)) (q (w 0x1aac1e388ca887f 0xee047803a88af 0x11662f1879f0c4d 0x2b6a173c2e712e9) (w 0x29d222ec6bd14b2 0x17ec003446f956e 0x5f400344778bf2 0x1a253c4810947)))) (q (q (q (w 0x121413044c38a86 0x130e2a084c2899f 0x1a130c17f04c1 0x135e4ac896b1382) (w 0x19c226dc541000d 0x13942b944eb8d42 0x1a27cc19509db 0x2c84343854104e6)) (q (w 0x136a27fc365132e 0x7da26dc91d1642 0x1a1a0fbc6710726 0xd9c1d64509899e) (w 0x1a8c1d742998532 0xda40034521832a 0x271c41745378d12 0x2504426454196a6))) (q (q (w 0x5fc3424543900a 0x2b4443845518d0e 0x73440745538616 0x2ddc2618b4e839b) (w 0x150600b85408aab 0x20a205ac0b500d5 0x33a2aec83b068e 0x18657d855500c2)) (q (w 0x1a067c5411739 0x14742b245419396 0x29c401c87688aab 0x77c464403984ee) (w 0x15f649f884a83bf 0x1626306860f000d 0x1a122cac54f14c9 0x2cc09b45a58a7a))))) (q (q (q (q (w 0x9e4562831f0672 0x1214199861913ca 0x68e1b781a30d0e 0x164a199c373000d) (w 0x1974418437382fe 0x9d607482748b27 0x1eea2d5c27116b5 0x3da2d6c6070aa2)) (q (w 0x8cc0b685d10e52 0x242c29380b300d6 0x27f40ce824700e2 0xcd407983a70752) (w 0x2ce1ac8b250f06 0x3ce00386090f75 0x5b60ca84e50ad5 0x1012119c4d1096d))) (q (q (w 0x101626284cb09be 0x11ba094c12900d5 0x1dfc07943b7876e 0xebc2d583a881e7) (w 0x25ac1bb810a875f 0xdde0c98aa08217 0x14a4237c0d912dd 0x16ae02388968a4f)) (q (w 0x136e34d896b09b5 0xf2e28683cb0955 0x4da286c4dd0761 0x5409b40138026) (w 0x5600a80c4826f 0x1aa062c13300d5 0x3b403540c38186 0x4b6096806a81db)))) (q (q (q (w 0xf2a035c12700d5 0x5c0d1412789b2 0x46e16e811a8267 0x115a0d1c4e11471) (w 0xb762bc8577036e 0x2b8c11883731341 0xdce4fb83a48463 0x171c43f81c911dd)) (q (w 0x1d0c3da878100d2 0x2ec1b981411516 0x27dc41982ef0566 0x7d44fb857903ea) (w 0x145c3068b7480d3 0x25ac261868886e7 0xc4a085c6930216 0x1c0403d431387b6))) (q (q (w 0x3ec1e4845d0d9a 0x1f4c452857b0b8e 0x1ee54582ef0376 0x10921e5c0bb0565) (w 0x18a22bc53f01ce 0x121431e83ab04fe 0x164439981e90326 0x167c23c86510bae)) (q (w 0x1a9a031c2a1093a 0x17142e387b50e86 0x13641e68a0f0aee 0x66a22ec833104a) (w 0x117446d419b8102 0x163c3fe859d104a 0x19fc58281c700d2 0xb6c32a82b91062)))))) (q (q (q (q (q (w 0xd3433d85db0702 0x31c4b7882688bb 0x54c20880b50036 0x92c03883b70296) (w 0xc844e685b5174e 0x1a742e5867101ee 0xd3433d85db08ba 0x14543398b9d0702)) (q (w 0x1ff200dc82b144a 0x1f9403d88250b56 0x1a9c53380bf11b6 0x16406385c5010a) (w 0x209c40784d112de 0x1584299855b0036 0x1e0432a8a250a46 0x6c424c87430f6a))) (q (q (w 0x208c175869d1062 0x20b203dc6570d42 0x176c305813b03a2 0x209c110825d0b6a) (w 0x2fdc262807115c2 0x67c27281290162 0x12ac56d87e5104a 0x1a9c05d80bf11b6)) (q (w 0x1642e2808501f6 0x1d0c3da87810caa 0x6c424c8af301ee 0x1ec281869d1062) (w 0x2e74350882305d6 0x145432b88330ce6 0x178421b4085944a 0x2bfc416880f0163)))) (q (q (q (w 0x13443f28827115a 0x21426684dd09ce 0x208c41882eb00f6 0x289441986a10d3a) (w 0x127418940b58cae 0x1ff4023842b084e 0x203c18282e307ae 0x2bfc12d882d042e)) (q (w 0x13443f28827115a 0x195c26684dd09ce 0x19cc5ce8515004e 0x2892013c381144a) (w 0x198404240f791f2 0x3dc4dc81470ada 0x289412d85150a06 0x143207bc673173a))) (q (q (w 0x138441287e5079a 0x3de32b80f709be 0x28a2094c0c1126d 0x96c042414784be) (w 0x15e42de867100f6 0x12ac07580930642 0x1ed43c08b1914a2 0x2e7428a88350252)) (q (w 0x15ea042c4d1002e 0x21435381bd1602 0x1d0c3da8829028e 0x203a049c4d10252) (w 0x20d44b780d70216 0xacc32a84f10292 0x1ed43c080930252 0x12440e141d189a2))))) (q (q (q (q (w 0x15b42b9845302fa 0x13940ca86a1041e 0x10343fe880f1046 0x74417782db05d6) (w 0x142c1e684a9104a 0x2f7c2ce85ac83a3 0x29fc1f58825105a 0xf6c4fb81b70d52)) (q (w 0x20d425b8a670d26 0x1a9c35c865509e2 0x12bc2bd85770486 0x1e0426881d1141e) (w 0x13020e8c7430f6a 0xed441a83db0a7a 0x1ae4354865509e6 0x15ec0de81b70d4e))) (q (q (w 0x1ed43c081430176 0x13f4260420f8e86 0x14f45ab8b17097a 0x6444dc421789be) (w 0x14cc54788f90a06 0x137c10b8835144a 0x1ec01380f6842f 0x1a843498823106a)) (q (w 0x85e28687e5042e 0x744413850b104a 0x734270820e8443 0x20d434980e3055a) (w 0x15dc12186a70caa 0x13644528a0f095e 0x1ed40e888270442 0x3dc41a41cd8e86)))) (q (q (q (w 0x2b8207bc0170a66 0x14f40068959097a 0x3dc51288350d26 0x38c064880e81ef) (w 0x13d441a80ad0d26 0x9040a486a70caa 0x2e9c2068987028a 0x12a441280f70fca)) (q (w 0x73441383cd094a 0x1ed43c0825f03a2 0xde2056c50b0e86 0x172c1318ba30aa2) (w 0x162064c0610bee 0x195400d8523004e 0x1663a187b50f02 0x6e4071c3cf093d))) (q (q (w 0x27cc416882708b2 0x6f402c883515c6 0x32c09c87b50f02 0x20c441185770af2) (w 0x20cc40782db0b96 0x17c07140598b7a 0x6c356873b02d2 0x1ed43c08835060a)) (q (w 0x208c2bb8579101e 0x5c40e0401b9062 0x24c41498825104e 0x6bc3da8781015a) (w 0xa9c2bc89f70aee 0xd0415e81c70ba6 0x4e400d869300b2 0xb6c2e585bd0196))))))) (q (q (q (q (q (q (w 0x1f9200dc80f1066 0x2144be882715fe 0x20d451280ad05d6 0x20cc411801b0216) (w 0x2b8422987fc8037 0x289457983b70fa6 0x64c2de810b106a 0x174c39e86a10196)) (q (w 0x14cc55a40598036 0x19545798093104e 0x2c841b9405f944a 0xb6c02f8835010b) (w 0x64c4198059101e 0x174439e801b0d42 0x16a42e585d30196 0x1a842d480848037))) (q (q (w 0xedc5ff8ae080b3 0x19c42b2833b086a 0x20d4512851515e6 0x16600d86a100b2) (w 0x209c299802701d5 0xbac04982b1015a 0x1ed43c086710642 0x20cc02c88230caa)) (q (w 0x9e00d8a250a2a 0x9c05a807b04b5 0x9e00d8a251066 0x14142738217104d) (w 0xe94158805301d6 0x1e043388321015a 0x203c16a801b0f6a 0x1a4c02c88230216)))) (q (q (q (w 0xde200dc027106a 0x14f45ab800d035a 0x1674118400d8d26 0x177436288cd105a) (w 0x1ae446586df030e 0x209c26881b9028e 0x1e0403487fd001a 0x1cf411b87430f6a)) (q (w 0x20940d8897d0fca 0xb54064883111b6 0x20d4349810b101e 0x142c02c8823004e) (w 0x3606788330036 0xeb200dc59f1385 0x20aa013c19505f6 0x11f41304059801a))) (q (q (w 0x12ac5288adc80bf 0x172c54c40699632 0x21617d827480f7 0x24e0ca86a30219) (w 0x12743b6866d00c5 0x2b617d852080c7 0x21205ac5ef07c5 0x2904020408589c2)) (q (w 0x16c227844705ba 0x38e46182c88083 0x1ae407d81bd0afd 0x43614e8a6281ef) (w 0x4de5fb8175026d 0x4de09b81750025 0x4e634c85fd08e1 0x1a0a4c4c30d15))))) (q (q (q (q (w 0x43a0b8c36106c6 0x39c161417581d2 0x1072073c4c70982 0x14fc00341ad8d32) (w 0x130c34241af8a76 0x73634b89c50383 0xa840e8c49d14c5 0x153c1fc420f8d46)) (q (w 0x161c1348582842f 0x8c629f87588443 0x1fb2125c3330d11 0x8ec003425b817e) (w 0x130a12fcb750aa2 0x986343868506e2 0x92a131c5e50831 0x1844309824b8986))) (q (q (w 0x20da134c69304c2 0x1674484427587ca 0xb0e2ce892c853b 0x21aa16ec39f1105) (w 0x155a189c86d0bbe 0x1a1b9c091011a 0xde618b836d06d6 0xf540bb827b0b1d)) (q (w 0xde41ea439f862e 0x9540a98070874b 0x1c270823082a7 0x7b607482d103da) (w 0x1bec35b8043065d 0x26cc021c6c10d7a 0x223a12ac1bb05de 0x9a1dac80d05de)))) (q (q (q (w 0x1ec43d482a106ca 0xbbc16d82f10f5a 0x11dc28981c0876f 0xd9c26143d59642) (w 0x1a1ebc6870d0a 0x1a6c1eb8b210c1a 0x9a1f1c69b0a26 0x1c21f5c2a10d46)) (q (w 0x2d8c16643f98536 0x3bc5b1440d8b2e 0x106632187d88823 0x19c220ec3cd1561) (w 0x194c3ee442b8a16 0x111e32a87dc886f 0x2a6a227c6570f69 0x11c4bf445d8bc2))) (q (q (w 0x10643d682f10f52 0x1ec2238c4d10f82 0x11c6238847985b6 0x11c623884d90f79) (w 0x11c623882eb0f71 0x1f4220ec41d0f79 0x1f7224fc7dd0216 0xedc1ac84a5889e)) (q (w 0x10643d686a30126 0x103a1dbc2eb0f72 0x165c48483db0b3a 0x2742f087cd03ca) (w 0x176c20c87ad012e 0xd942298148881f 0x176c20787dd0d36 0x6541db87d51536)))))) (q (q (q (q (q (w 0x10643d682eb0f72 0xbc43d443b788e2 0x117c0d643b7876e 0xda426180070ade) (w 0x6b624d86a30532 0xa663e483b708f1 0x265a1b4c40f1535 0x1eb40f5c1eb0986)) (q (w 0x1ea21dbc7c90832 0x25c04c83eb167e 0x1f52207c4190f5a 0x103e14c840f06d2) (w 0x1f242078359089d 0x12921dbc3b70fba 0x1ea2207c35906ca 0x1eb4519844f89ba))) (q (q (w 0x13443e0445f8832 0xedc207845f08e3 0x103e32d86c6876f 0x111a080c0c70201) (w 0x2bfc3e281a30a7a 0x111e238844f0f92 0x1f241b488c5093d 0x7943ef81c7088e)) (q (w 0x13402884190f5a 0x1cc03a804f00ee 0x167c24e807a86d3 0x176c3e8841d00f7) (w 0x1843ee858512b6 0x71c22387c90d3a 0x10643d681e50fbe 0x13c03b804d00a2)))) (q (q (q (w 0x1f52227c07300ea 0x4021b4c44f06d2 0x26416482d105fa 0xda420c87ad012e) (w 0x1ee4223838d0682 0xa6404d8099076e 0x1ae0358070812f 0x53a04cc2ff1179)) (q (w 0x19743da41018532 0x11743ee414f8816 0xda634f86950faa 0x1eb42cf80630f91) (w 0x1f22031c3690832 0x176c2f087dd07ae 0xda403187d50c56 0x262031c09b013a))) (q (q (w 0x176c13040998542 0x1ed43ee86930c56 0x2740808343069a 0x1f2404b87b10136) (w 0x92a04dc7b90faa 0x1a5c0e689c50c06 0x1ed4064840e813b 0x144026804f013a)) (q (w 0x1a7403b807500e6 0xd34080409b8136 0x1ec404d87dd039b 0x1ec204dc7b9012e) (w 0x1f220e6c097039a 0x702031c0630136 0x167434b85fd1386 0x2acc3638437093a))))) (q (q (q (q (w 0x1eb403187cd0b3a 0x1d402680730832 0x26e027807700a2 0x18c3e6859d0b1d) (w 0x2a6a031c4190f5a 0x26c3ea80630bb6 0x136420e80638f92 0x1a031c0630f7a)) (q (w 0x1a4c3e4409b892a 0x1ec414c89850d0e 0x92e03181c7012e 0x25c3d8891500c5) (w 0x92c3ee86770532 0x26a1b4ca9b0bb6 0x1a8c0c9864f0422 0x78c2e780710f92))) (q (q (w 0xa8411285f500c6 0x26e20c87ad0b36 0x1f741a0869911c1 0x26c3da8353057a) (w 0x71c04b87b10532 0x92c3ee409b80c6 0x17d404d87b9039a 0x7ca04dc3690faa)) (q (w 0x176c04b874d12e2 0x71c04d87df0b0a 0x1d403b804d00c6 0x2614027805100e6) (w 0x18c0e380970f62 0xd4c0a7409b8532 0x25c3d8809b0f6a 0x26e14c8063038e)))) (q (q (q (w 0x4e41af85f30fbd 0x13403181c70d32 0x144039807500ee 0xc5a09cc7dd009e) (w 0x106c19080970356 0x92a031c0630532 0x4041a080630bfa 0x33c3ee81390f72)) (q (w 0x194c1b487d50136 0x1dc026809b0d8e 0x13c028807300ea 0x2a0c022404d8fb2) (w 0x5da00ec04d003a 0x116046808f06f2 0x4b4091843300e1 0x2122027c22f044e))) (q (q (w 0xe2028c4d109b2 0xe6209837b04fe 0x2382031c4d11029 0x1ce2cc891f04e2) (w 0x1a1c3428ba3042d 0xfec27180e680eb 0x136453040778b3a 0xbe3d0802f006a)) (q (w 0xd63d082ef03f5 0x1e22046c4bb0f41 0x1e5c0468077005e 0x1de01a87790cfa) (w 0x1e245b982e50ef9 0xcc01884bb005e 0xd43bc867d0f2e 0xbe3d080770eea)))))))) (q (q (q (q (q (q (q (w 0x20d2018c68d000d 0x134443040338cba 0x1de136819c806b 0xc2046c65700b1) (w 0x82a018c6990b2a 0x1674079408f885a 0x19345b482a2812f 0x39e24285568137)) (q (w 0x232a079c04d0d71 0x13435e4101809a 0x176026805c825b 0x1aba09cc04d0d81) (w 0x13403f414f809a 0x13435f407f805e 0x134358419d805e 0xbc36241ab805e))) (q (q (w 0x13436441cd809a 0x13444f41e3805e 0xbc35441f3805e 0x16017800483f7) (w 0xa4a105c04d1141 0x1b3a108c04d005e 0x29a112c04d005e 0x1a9a053c04d005e)) (q (w 0xbc029424b809a 0x1340504053809a 0x13438f40a1805e 0x4be026812e84db) (w 0x3aa149c02f0ab1 0x46a075c04d005e 0xb3a08dc04d005e 0x1342a54299805e)))) (q (q (q (w 0x13419242cf805e 0xbc0268ada85cb 0x1340178204864b 0xb6026802c840b) (w 0xbce017804d05e5 0x98a07dc04d01f5 0x1a2131c02f009a 0x3da034c04d005e)) (q (w 0x13402040f7809a 0x134021402f805e 0x10e02682548083 0x3ca026c1cd01e5) (w 0x24e4425425583f6 0x82c2c1435390d2 0xb5c40f436992f6 0xcca16bc7fb1016))) (q (q (w 0x2c5c5ab860f0c1a 0xdee2c288828667 0xede44382db1035 0x287a205c1cd1539) (w 0x1594275440f82fe 0x62c06f81108827 0x78c37481d681bf 0x1a1c02f85b28223)) (q (w 0x10662f381f280bf 0x85220dc2fd13fd 0xa32109c213049e 0xbbc4ba424f802e) (w 0x26643118930851b 0x2ec0608254883b 0x52e0a5813684ab 0x176124805d0e19))))) (q (q (q (q (w 0x1422219c3cf1511 0x45a21bc6891486 0x1932223c18b01ca 0xef2227c5b51476) (w 0x2a415f43bd80de 0x115622a873c8153 0xc6a22ec2ff140d 0x5841c7431b8202)) (q (w 0x3c41c44161870e 0x5c406445f8696 0x85c2d044719006 0x11e62ca89c5000e) (w 0x1a1abc07f06ad 0x5ac4b7449f845a 0x129606c82bf02d7 0x21c434e80c9019d))) (q (q (w 0x20a41c0865710ce 0x12f608580ce8977 0x12ee43683090975 0x4e4271c0fb129d) (w 0x13ae3a986f10dca 0x53c07d83c70aed 0x1b6c36e86d9000a 0xc340ae80ab023e)) (q (w 0x1d4c0db84eb0472 0xa1432d813d0646 0x12ec3a08389070e 0x22e417583230562) (w 0x42c43340ab90de 0x21c41a18817019e 0xc241c080ab0aba 0x47e0d081108157)))) (q (q (q (w 0x4cc34486130985 0x42e349810b04c2 0x79430584a305a1 0x52c168415d890a) (w 0x9e413e8385062e 0x16143ed811e8297 0x274c42c88690bc2 0x200c12d82fd1466)) (q (w 0x28c15e411f8572 0xc361a581f28473 0x13e21a1c1af0345 0x18440034385892e) (w 0x1a6c0ea8b2107ae 0x6ec22a853083ab 0xe4c1ce82a11006 0x165c101858c878f))) (q (q (w 0x1c008848110d2 0x1cf42b780890a46 0x194c43587950536 0x80c1eb88708407) (w 0x9c41ce8341078e 0x80e1cd8393072e 0x19c42da82470e79 0x18b431585bd0626)) (q (w 0x124a123c28310da 0xe7412386450c7e 0x21c410184890726 0x7061ce82710382) (w 0x80e1b384c30fd5 0x212c329809f10d5 0x81a04fc49108e6 0x116c338420786b6)))))) (q (q (q (q (q (w 0x81c163435b8a3a 0x27e1018871013e 0x32a1b3c335058d 0x1a84338856f0326) (w 0x4418088688727 0xe4c15e8523038e 0x81c40b84390e7a 0x28b4006830b06b2)) (q (w 0x21c41a0862106ce 0x154a15ec09f0406 0xaf44368ba10b96 0x27e10181c1013e) (w 0x1cf428e833b0115 0xb1a045c6a10a3e 0xb6c40b836506b2 0x100204fc86f013e))) (q (q (w 0x9c1d484ff066a 0x1a8404f82fb032a 0xc4c141862a804f 0x1c0c685b3075a) (w 0x27c247845b08a2 0x70635084890c42 0x7e41d3819307f1 0x8320fcc6a10aca)) (q (w 0x1bc14a81e1034e 0x21c2037c2f903f2 0x12c03781490382 0x27c17c81f9092e) (w 0x1c2013c0270d42 0xeac435819313ea 0xcd41ad8247153e 0x200c12f887107e6)))) (q (q (q (w 0x1224310809f004e 0x91c11440278d42 0x1a8404f83f3066a 0x15941d081c08097) (w 0x1224013804b052a 0x122435082470c42 0xc4c0fe40278c42 0x1c433885d310d6)) (q (w 0xd6c1d581930ac6 0xd9c35084890c42 0xf5c04f8871004e 0x107c03540278d42) (w 0x89c0278007085e 0xbfc1e2404b845a 0xeac4b7879505f2 0x6bc0c989fd10b2))) (q (q (w 0x19c41c980cb0a46 0x25c421c83190e7a 0x9c310809f066a 0x21c41f9886f0d42) (w 0x154a013c6a107ae 0x9e350802707ae 0x115433881e90b21 0x1914140404f8d46)) (q (w 0x126c35184930826 0x164431f89ee80d7 0x13e351804f00d6 0x17542b783a30c99) (w 0x13c2b2851d0936 0x2604401404f8d46 0x126c2ea864d0542 0x1a8c43783210aca))))) (q (q (q (q (w 0x200a037c02710da 0x64c1d582a10fa6 0x115433885bd0b22 0x9c43686a3013e) (w 0x18fc1d5414980de 0x1bc0a4806b0abe 0x9c436804f0d46 0x27e42094027813e)) (q (w 0x5c40fb804f8d46 0x1fb41f581950116 0xbbc17888171006 0x1ae351886f05b6) (w 0x1a8c03083590801 0x1c301855280df 0x9c13f818d08ee 0x1fb41e68106813f))) (q (q (w 0x41e437850b0116 0xe440d6817f06fd 0x9fc037809f009e 0xcd420982a1004e) (w 0x13e35181070ce2 0x13c049825b0561 0x1a8c08386710642 0x259c338404f80d6)) (q (w 0x13c4a0880280d7 0x1fb40568816809f 0x9c2ed897d1152 0x19442cc886910de) (w 0x142c39e833b053e 0x83c401849d0d46 0x1fb2037c04f1096 0x19c427c832105da)))) (q (q (q (w 0x200c24e86a300de 0x13e027884b041e 0x9fc0bf8485000d 0x64c1d5856f00df) (w 0x17542c885650a3e 0x13c31886330d46 0x32c1e8404f804e 0x29142b7409f8a3e)) (q (w 0x21b401385db013e 0x27e2de86a1009e 0x27c0c980cb0615 0x19c419a8a24813f) (w 0x2d12056c6a1013e 0x142c04587ed04b6 0x81a045c86f015a 0x21ac4fa82c508fe))) (q (q (w 0xcd4338873d153e 0x9c045880307e6 0x1a8404f804f10da 0x162437980ce809f) (w 0x21c4013869b062a 0xcd45a9404f809e 0x22c18b89bc8117 0x130c13c860f10d6)) (q (w 0x22e02780270d06 0x1c13c8b25058d 0x9c0278485031a 0xd9c1d5409f8116) (w 0x13c01381af04e6 0xb1a04fc09f0116 0x27c073817911e6 0x22e0458027009e))))))) (q (q (q (q (q (q (w 0x22a04fc27f0841 0x9c027806f0d42 0x13e175886e804f 0x27b2037c0271076) (w 0x64434858502fa 0x176c1e8814b02ba 0xecc33d4019890a 0x9c2ed85230032)) (q (w 0x2ec1054019944a 0xd3c0e5858310b2 0x21a40d7815b051a 0x17d42fd84770cf6) (w 0x176c29187530616 0x200c013883b10de 0x229402082ae8117 0x6ec22480bf0182))) (q (q (w 0x12645188969051a 0xbd43398753145a 0x21b443780271076 0x176c00c88030116) (w 0xf6c15b82e48033 0x16142c183bf0912 0x42c40b86bb03fa 0x212c40180ab1052)) (q (w 0x1d4c2df8a1112d2 0x21b4013883b10b2 0x184c307886910d6 0x21c429e84c30c0a) (w 0x27c2ed85230032 0x3444014019890a 0x21a42cb81e50b66 0x21c4329801110d6)))) (q (q (q (w 0x10600c85230c42 0x21b432989d910d5 0xdf423e84810082 0x9c26187c710e2) (w 0x1060bf83410032 0xc2a045c36b07e5 0x27e02088710516 0x8e4002821d03c5)) (q (w 0x1653f86490b7a 0x9c41d878b1051 0x200c2cd8352815b 0x36406b8005015a) (w 0x1d4c20484d512a6 0x9c412e83410a46 0x205c013883b05c2 0x21641b8882906ea))) (q (q (w 0x10404f86810a7a 0x21a2002c86f0032 0x6c039880305c6 0x205c002884b093a) (w 0x21bc04f868106ea 0x20a2002c0410682 0xdc4013883b0156 0x2dbc214401b8082)) (q (w 0x2bbc008831310d2 0x21c42ab808b102e 0x9ec13b80050036 0xd040bf80410122) (w 0x6429180271076 0x20a44b883d0800b 0x6bc00280190156 0x9c41d853d10e2))))) (q (q (q (q (w 0x200c0dd8aea8037 0x1062cb81c703ca 0xe340d086250af1 0x1b8c08d818703b2) (w 0x78c0ce8b050dd2 0x23c406c8b1b027e 0x205c1d9835515de 0x8cc4b783db0082)) (q (w 0x216400c852309a2 0x21bc013883b0036 0x20ec027886d0b02 0x1c8c40b4041804e) (w 0x16342cb893b038e 0x8cc4b783db018e 0x6844c3404f90de 0xae43a9812f0416))) (q (q (w 0x112c124407387da 0x44425684af1462 0x1c34039800114ce 0x105c09d81ab00de) (w 0x160c25c83ed0b0a 0x23a4013883b09a2 0x2164291886d0bc2 0x21bc02088690036)) (q (w 0x178457788170572 0x9c41d804110d2 0x622020c86d0a46 0x21c4039c0050032) (w 0x134442c40418082 0x113a045c86f0036 0x194c43585cb00f6 0x6c1b98019093a)))) (q (q (q (w 0x9c03988710d3a 0x25dc40140418082 0x212c1a983cd009e 0x1400c85230082) (w 0x1cc438801b10b2 0x1604580271076 0xafc05884b510b1 0xecc2f08aef0b06)) (q (w 0x21bc41d881705c2 0x3e409e831a8033 0xe24158845f0886 0x6e0da8321169a) (w 0x131407a81370c6d 0x6440c5866f11be 0x267c2b488590fda 0x21bc26684d109ba))) (q (q (w 0x10624e869d000a 0x1a40868b471005 0x15a4285873d0cd6 0x23ec42c83c509ca) (w 0x1040da8741018e 0xae40028753093a 0xd3434e886f05c2 0x2ac414809d10e2)) (q (w 0x12aa020c0271076 0xf343a0801b0856 0x10442584d9127a 0x1a7404e8871069a) (w 0x21b43a980ab1052 0x21bc013883b05c2 0x112c0d880f28037 0x134458c83c3095e)))))) (q (q (q (q (q (w 0x15ec0de824a8083 0xf0c125404f8956 0xcac13640738952 0x2c6410880eb0af2) (w 0x13440a3804f00e6 0x51c125407b8362 0x96c26e897d0786 0x21640d1808b8fda)) (q (w 0x1bc32981b100f6 0x1d4c34e806110e2 0x205c002883b10de 0x6e013886d0036) (w 0x734589807301ed 0xd3c1a8819b0c5a 0x6c2688b110ea6 0x20ec1c1886f10b2))) (q (q (w 0x142c33885bd004e 0x1a2443840618642 0xd040028061013f 0x66c205862c80c3) (w 0xd3c1a883cd079e 0x19c42de868910e2 0xc841a084d1000a 0x6c03085050706)) (q (w 0x216443780271076 0x15744fa855280c3 0x1a241a0802710e2 0x1403080ad8e7a) (w 0x1405640618682 0x47c02040ad8682 0x66c0e685790376 0xecc1a783510083)))) (q (q (q (w 0x19c434485bd10e2 0x13440028753015a 0x20ec00d88590682 0x102056c86f004e) (w 0x6c42c84d10ea6 0x10643780271076 0x283c06085750565 0x1cc0758b1881a3)) (q (w 0x110c02080d1009e 0xd3c1a8855d169a 0xd0426887530766 0x21bc013883b10b2) (w 0x1404f80ad00c2 0x102030c06f0682 0xd3c1d9806f0682 0x1a4c438883b06a2))) (q (q (w 0x1532020c02700c2 0x1b4c0f98acd14a2 0x171406881010496 0x13443a980410932) (w 0x21bc00d885900de 0x21c41a8834f069a 0x9c41d80610d26 0x1860b3816a8083)) (q (w 0x21c1b489a110d1 0x2c6c04088710d26 0xe242ee80a1055a 0x1b7c58c8187071a) (w 0x143a981010496 0x6e4268813f0c42 0x1d040da80d71402 0x6c42c82eb0082))))) (q (q (q (q (w 0x1be43780271076 0x35c09f85c5014d 0x13440378041036a 0x20ec00d885905d6) (w 0x51a037c86f004e 0x21e437885909a2 0xe344b7852d0141 0x11c08a8181018e)) (q (w 0x200c58d82fd0836 0x212c02186cb09ca 0x2dc12d82af1326 0x2c645668211079a) (w 0x1264079824b0a0a 0x134409f80ab0ea6 0xbac020801b10b2 0x205c013883b10de))) (q (q (w 0x1cf2020c08700de 0x1cec02e406f8872 0x92a043c5791262 0x12bc4d180bb005e) (w 0x27e26c83cd0a1a 0x143a988ad1096 0x892056c86f0082 0x137c0b4884b016a)) (q (w 0x21a400c86d70022 0x1d040d882bf015a 0x12cc31082b9069a 0x20ec00d82eb0082) (w 0x46438886f004e 0x1d4c00cc499013d 0x27e437884b0036 0x27c056c2eb0361)))) (q (q (q (w 0x27e013883b10de 0x21bc01380ad1075 0x92c244823e816b 0x1434285844b0ad6) (w 0x17840d187ed12fa 0x21bc00d80050ea6 0x137c4388011102e 0x39e05a8041013e)) (q (w 0x1d4c21280e90115 0x20ec1758041000a 0x4440b886f004e 0x3f2045c0b5013e) (w 0x6043f6825b018e 0x21a407381a311f6 0x4440b809f0116 0x20ec1758041000a))) (q (q (w 0x15f2008c86f004e 0x1a4c4358b0d09be 0x4402080050666 0x20ec00d80ab1052) (w 0xc2002c867004e 0x1e3a008c6990f4e 0x1a6400882170c0a 0x133c0bc88ec8023)) (q (w 0xd7c379801b8d0e 0x2d3a013c3350d2a 0x1a7c19a835f0036 0x10b40b880828037) (w 0x50407d403183ca 0x6ec3e9828d055e 0x22e17589b68083 0x16d40bb847f06f1))))))))) (q (q (q (q (q (q (q (q (w 0xeba04fc3b90b72 0x5c00240ab8242 0x1a1411d8216816b 0xb2413e821681cf) (w 0x39e21b868901ce 0xf5207ac59d0e61 0xeec21440f98d2e 0x1ecc13b838b0ed2)) (q (w 0x5c4d0817f0986 0x1a5c04e80c881fb 0x1d402f40c981f2 0x1a4406485f71122) (w 0xbf4166405f8b96 0x68c0d781e101d2 0x84c15389d280eb 0x15a2064c1e50586))) (q (q (w 0x120432382570e66 0x12c434e80070906 0xc0c0238447093a 0x100a074c83d0b3e) (w 0x167408780c90d6a 0x41e09a882281f3 0x322086c5010009 0x41a064c0470b3a)) (q (w 0xbac41e41078f56 0x79402380f8822b 0x41e0f2810681f3 0xe6184803913a5) (w 0x2a8c1fe879301c1 0x43c20681c313a2 0xe441189d30c82 0x5d4204810703ca)))) (q (q (q (w 0x1c2416982f10fce 0xb4c5e487ff020e 0xe4072810e8073 0x2f243ff82f10fce) (w 0x111c07c403985a6 0x20da070c04709ca 0x2f2416980e10072 0xbc43f381150ffe)) (q (w 0x5c32c80048073 0x3864208709002f 0x223a072cbbf111d 0x139c41940f98ede) (w 0x43e2438854820f 0x211208dc7e11101 0x17c01e4095812a 0x47e349825e807b))) (q (q (w 0x12a031c063103d 0x137c46f404b845e 0x4de2ff81dc8243 0x6a085c09d0215) (w 0xd84510401b813a 0x506272821a827b 0x112011c0230649 0x7c12a4045848a)) (q (w 0x52617d8540803f 0x12b2036c06d06ed 0x112c01740eb81d6 0x52e21a8004805f) (w 0x120aec43d0009 0x145400241678876 0x5d6299800482d7 0x120bbc5350009))))) (q (q (q (q (w 0x146400241798a72 0x5fe218800482fb 0x12098c1310009 0x494002412b8256) (w 0x60628d8004824b 0x12062c0c50009 0x141c00241898a06 0x4e2778012800b)) (q (w 0x6a085c36f0215 0x15401740118022 0x6a45a683788037 0x11c21184970922) (w 0xaac2bd402f89ca 0x71c01783bf095e 0x42c4238a4d0b0a 0x2be404a81351046))) (q (q (w 0x1ffc01c883f07b6 0x45417887e705a6 0x243c421402f9792 0x47c4234055907e) (w 0x20fc4b08055023f 0x4d632a817680ab 0xe408a802f00a9 0x178408f402f9792)) (q (w 0xd0c41c88e90bb6 0x211a02ac8430fce 0x24cc291817311c6 0x20dc02a884301c2) (w 0xbc401c883f005e 0x20e2017c1151792 0x454017805580ea 0xbc43f387ff1792)))) (q (q (q (w 0x55c13a8838805f 0x122a070c3db15f2 0x4ba02fc05f013a 0x161c11081110002) (w 0x24e44cd830f02d2 0xb6c02f884709aa 0x1f9c01780e1150a 0x1ffc01c883f05e2)) (q (w 0x3a2000c1151792 0xb4c000883709ca 0x1ffc17887e7005e 0x1f9c02a81151792) (w 0x4545e487ff05e2 0x18a4224862a8003 0x1f8c04982d6805f 0x2dd407e8ae28073))) (q (q (w 0x210a02ac6070d26 0x5c443405f94f6 0x38634f85c88127 0x2fc1748057130d) (w 0x221c0498b8a80af 0x3f61dd8a7881d3 0xa8a08ac2d90fed 0x193432382510b36)) (q (w 0x24604884950bfe 0x47e003820914e1 0xb24183810509d9 0x41624e869d05a2) (w 0x12745b4829704de 0x9f4082412f8d3a 0x2da409781d10c9a 0xa8a082c69d093a)))))) (q (q (q (q (q (w 0x193432382510b3e 0x2d7c2b6412f893a 0x6220b9c1a30462 0x18e4165418d818a) (w 0x5ac08641919816 0x55c20780988327 0xb5c5e480390b4e 0x1a842b840398fc6)) (q (w 0x1ecc14a8215082a 0x248c1fb84bf000e 0x2f240ca891b02f6 0xb5c02384e505a6) (w 0x55400a89208133 0x1394023816d0846 0x54c35080aa802b 0x1ecc055c215041a))) (q (q (w 0x125c2488007052a 0x54e16b8bc905a6 0xa543508b7b0155 0x5429d81af0f66) (w 0x248c04c81530846 0x65408c891b02f6 0xb4c16b80471792 0x1a841d6401589ca)) (q (w 0x1a8439e85728133 0x65404c829b0157 0xb5c5e482d309ca 0x2663f18039002a) (w 0x26400a849703f1 0x207c5e482d30072 0x19641db401585ae 0x1f8c00a88188073)))) (q (q (q (w 0xa1c2b64015903e 0x195c2034099822e 0xcd408bc80f0cba 0x236c08741199792) (w 0x5640f850b002a 0x6ca087c14b0219 0x2f2416b82a1002a 0x207c3f182d30232)) (q (w 0xea41af8116802b 0x4643f182d3032a 0x20645e48695103e 0x15bc09a8006822f) (w 0x16f431684890112 0xa6c14a873d0ce2 0xb4c35087f50506 0x45c07c811905ae))) (q (q (w 0x20640ca80150ef6 0x5640f87e31792 0x2260b381770219 0x45e14d82590fe9) (w 0x2ac036845b00e1 0x12036c73d0d42 0xcc40ac80c302ba 0x116c05540c38256)) (q (w 0x45e35081170bb2 0x30a08cc2db0029 0x32c005818f0302 0x195c32a88871066) (w 0x3e408c8bc90ca6 0x45e0ca81168187 0x228c14a81af0131 0x32c005845d0cd6))))) (q (q (q (q (w 0x20ca04cc1950d42 0xea41af81358cba 0x1a54065800b031e 0xb4c5e480c3016a) (w 0x30c05a80390232 0x45c2e9806c8017 0x45201cc19509c2 0x2c00ac0150fc6)) (q (w 0x1a840b586708017 0x30e0d7814c80db 0x1cf208ac14b00e1 0x1a843fa86710536) (w 0x45608a85b2829b 0x4d20a9c5e90831 0x27a209ac0b50232 0x4d41af848d066a))) (q (q (w 0x545e482d30d2a 0xcd43eb41358016 0x4d407c8879029a 0x2c00a82d71792) (w 0x125c2b2400b8232 0x1a840a6855509f2 0x89c21f8206802b 0x4d60ae85b281f3)) (q (w 0x4ac09a87510189 0x5560b3810c826b 0xc320abc14f0e21 0xb841e941598692) (w 0x211c17a880c82cf 0x13144d884c082db 0x1c9c022801282f7 0x149425b40138446)))) (q (q (q (w 0x195442b886507c2 0xec220810c808b 0x88c009831702ea 0x32009c071169a) (w 0x14f40bd403b8cba 0x5ee1758000821b 0x11da064c2fd0191 0x1409ac1350262)) (q (w 0xcb407d40058296 0x6763298754831f 0x1d7c05686550031 0xa442888411112) (w 0x64a00ccb8d033a 0x57c4b740ad82ea 0x2fd4038415f8a52 0x52c09580070196))) (q (q (w 0x5ac056818902aa 0x6760ad865502ea 0x269450782430495 0x195446d8147114a) (w 0x214c26c8763079a 0x6340958330834f 0x52c0ae8b4d00e2 0x5d4038c16b0326)) (q (w 0x10e40c9c655031b 0xdac39c41a98bb6 0x5e40bb8007045a 0x4520d5c43900e2) (w 0x11ec08041158196 0x19540d541ad81f6 0x4fc07d89308357 0x283c28841b391a2))))))) (q (q (q (q (q (q (w 0x7061e688db028e 0x283c0e1c0fb0aed 0x72e1e681cd0e9e 0x6ce00581cd0365) (w 0xb8409f81470359 0x7340d9874b1026 0x1442f485e702a6 0x6ce296846e835b)) (q (w 0xce40958201000d 0x10e4038811502ee 0x176c0d6865502b6 0x4fc0a38510835b) (w 0x1bbc0e585050caa 0x54c0f78167079a 0x72e02885e90bce 0x72c1e981b317a5))) (q (q (w 0x195c00641ad835a 0x176c0e8c1ab0397 0x6b600c81a7035a 0x40407d873b149d) (w 0x70446e8127141e 0x7bc37784d9079a 0x54c0e681a902ce 0x18b2093c5e70bd2)) (q (w 0x54e07d82490142 0x49e2ed81d1024d 0x72a0b3c6251261 0x6b42ed8127033a) (w 0x622093c1a70032 0x182c30480070262 0x67421c8070833b 0x840ab407182d6)))) (q (q (q (w 0x229450785110b8e 0x51c1e688db1262 0x17602e862a8043 0x55e14980a10b8e) (w 0x4ec0ab82eb027d 0x843a588491636 0x6a60288655028e 0x2d3406583a50e2d)) (q (w 0x574025812b018a 0x2b40c481550296 0x1954006852302d6 0x49c0d486570cf6) (w 0x1a006c019034e 0x3ec149404b82f2 0xf341878a0f039a 0x6a632a8020824f))) (q (q (w 0x6ac40941ad80a2 0x12c0ce41ab835a 0x55a025c60b0c12 0x5ec0d8819d828e) (w 0x5ac025884f119a 0x6b43a588490caa 0x20920d5c0510356 0x6ac4138743024e)) (q (w 0xd1c1a880510cee 0x64a093c34d069e 0x3bc4a341ab93ea 0x64400381ed060e) (w 0x49a077c60b0c12 0x6a2093c3410356 0x640938825020e 0x360068347034e))))) (q (q (q (q (w 0x210c083c4d90351 0x1a006c00d106e 0x5dc19c812b0c6e 0x10e4038811502f2) (w 0x149c4f88204824f 0x229415683868323 0x211c4a680e502ce 0x70a0b3c85709b2)) (q (w 0x21945078061039a 0x283a0d3c26b0ed6 0x14343fc41a989b2 0x5644108af90357) (w 0x10741ed81a90202 0x69c2bb85c70b8a 0x211c3b5846902ce 0x56619f885709b2))) (q (q (w 0x61a025c04b024d 0x2294156838902be 0x1264567814f0dc6 0x220c025843301ca) (w 0x236c50788e90a16 0x211c3b58865095e 0x56419f885709b2 0x1c60ba8070824f)) (q (w 0x37445282ad08bd 0x6d407b850d0d9a 0x1dac41082e10152 0x283c4a684b3108e) (w 0x1d456540a989b2 0x2a428687f9114a 0x2a626c80710866 0xf7c0d0801f1299)))) (q (q (q (w 0x16142e385c5114a 0x136444185770b06 0x49a0b3c88d10ae 0x2a619f88570152) (w 0x22940c382ad071d 0x1140a780a10dc6 0x10cc0728499159e 0x283c030850b0096)) (q (w 0x1dac43284af11b6 0xcfc42b84d9108e 0x6ec0ec40458152 0x37445282c10342) (w 0x143405d86cd0da2 0xb841a4834b01ee 0x12cc423876b1042 0x28626c8a0f129a))) (q (q (w 0x143411683430ff1 0x10cc05080ef0e72 0x2a41a0804500e2 0x640ac81670b02) (w 0xcfc446885709b2 0x13640104045801a 0x20d444688570cba 0x1072006c00d008a)) (q (w 0x12a010c8e907ca 0x12e32a804582d6 0x1c600f824b0959 0x64050c04b0395) (w 0x2202054c00d111e 0x222c44780a911c6 0x2a6006885510c6 0xe5206ec5d30325)))))) (q (q (q (q (q (w 0x1c062831704fe 0x57419b82270262 0x6340ba818902aa 0x374077c16b015a) (w 0x6432a86571066 0x36054800d111e 0x84200cc70702a5 0x15e42bb80a98496)) (q (w 0x126432a81470252 0x2ea446884d102f6 0x18409f40dd834a 0x19640d8807281ef) (w 0x15e41e780531632 0x222443280e51756 0x2e3406e876b108e 0x1eec1fa80de80e7))) (q (q (w 0xe7c07a84270c36 0x167406480470282 0x2dc19080431012 0x3ac1df84e5033e) (w 0x13c3f980691632 0x34432a80570496 0x10242df85c70b8a 0x23442688309001a)) (q (w 0x4ec0ab40dd81d2 0x34443e81130fb6 0x2ea42df85c501ba 0x17c20484d111a2) (w 0x3403980e902f6 0x3765a8886081a3 0x34444485bf1119 0x1c2a039c07301ba)))) (q (q (q (w 0x34615d82490e06 0x3b413c83c1063d 0xc4426386e117ee 0x77c2ce853f035e) (w 0x3761fd84df115a 0x108a05ec6530179 0x176c51884890eae 0x7fc0e3803f0b2e)) (q (w 0x202414481bb15d6 0x17c3ff8ba90b7e 0xfec06e80bd01d2 0x1bb4382403f89be) (w 0x2c41e483ef03ae 0x2bc2bb890f08b2 0x5ec2bc8585036e 0x12cc329884110fa))) (q (q (w 0x2e6c05e81f50226 0xfc26f84091752 0x15a05ec00d00e6 0x2be43f9405789ba) (w 0x2c41ed881b00ae 0x2ea42df887d121e 0x2f4074805f02f6 0x3403984df007e)) (q (w 0x160c22c80d0807f 0x37416e88830c4e 0x1f4c5d5880d079e 0xfc444888d0b7e) (w 0x3420480730966 0x5dc003403f819e 0x5ec32a807a80bf 0xfc2d4876310c2))))) (q (q (q (q (w 0x4b41e48ae880e7 0x12641198147009e 0x1d6c08d84d1027e 0x19d433b804510ba) (w 0x179c2f084090caa 0x13e039803f001a 0x444051818f1291 0x36a020c1cd0082)) (q (w 0x1944be8a5115de 0x55c12586d50a56 0x134424c81b1025a 0x5ec468800d0812) (w 0x134432a813b028e 0x1041128aee8147 0x14bc38a80fa8083 0x16140208417015e))) (q (q (w 0x75c00183ee8083 0xa2407d86d10e02 0x26bc1ee838d014e 0x19ec0b2816902c6) (w 0x160c020807906a2 0xe0c49540038b0a 0x19ec518862b0da2 0x11b423280fb15de)) (q (w 0x1614001807d08b2 0x6c4022885d0b06 0x28c3a7817b0caa 0x1cc01f800d0812) (w 0x11344c44003809e 0x6dc12580688083 0x12640168129028e 0x20e404a86550002)))) (q (q (q (w 0xc2400187471086 0x178402588808007 0x12e01f80031116 0x7cc0e684e30201) (w 0xbe017805c809f 0x12640d8804f050a 0x1f6c46884090276 0x17632a80451102)) (q (w 0x1ce2918155000d 0xad40db81d71219 0x13c375832d0182 0x1e624c82d500fe) (w 0x5ac12e8073082d 0x2a1409d807880e7 0x1394023844700e6 0xfc32a82d31792))) (q (q (w 0x1fdc40587db001a 0x220402e82e9150a 0xfc0068655008a 0x176445884511a2) (w 0x172039c5c7005d 0xe00188630096 0x4fc07d894f0531 0x16740f280e28097)) (q (w 0xe00181ca80bb 0x16a42c081910089 0x734094801880f3 0x220c2f28147094a) (w 0x223c268876b00f2 0x1840af838c80f3 0x8140dd826480fb 0xa74406828900fa)))))))) (q (q (q (q (q (q (w 0x223c2d48581008a 0x354053407f8bb6 0x14a403e896f0c4a 0x51c02780f30d96) (w 0x2043b584990252 0x1794447886509a2 0x1e4410807f1106 0x13442d484090102)) (q (w 0x1e6184888f10ca 0x223c28780c11631 0x8ac27b407f808a 0x7ec08e81b70012) (w 0x35c23583e70db2 0x66c032823301f6 0x10cc03f81570a4a 0x3420480450a4e))) (q (q (w 0x223426888470ed6 0xb3a04ac309111e 0x12640a384a50252 0x25444185af12f6) (w 0x223c43284d10ed6 0xc423888d00f2 0x17b204ac00d007e 0x223c0ad807d012e)) (q (w 0x20341b6894680fb 0x11940c28a31000e 0x19411985bd018e 0x55c23185250336) (w 0x11403f843300fa 0x211c3b5800d0812 0x1f6447888d09a2 0x1fe1ab813f009d)))) (q (q (q (w 0xa14133832d005d 0x139417e89788147 0x25bc3fc80b7018e 0x75c29481990012) (w 0x40407986e70d96 0x28c03f81470252 0xc243b5840903ea 0x134424c88cd1042)) (q (w 0x1fa004c88f10ca 0xa240e7802f01ee 0x233424c8009101a 0x208403e888306f6) (w 0x342048079012a 0x211c3b5803f0b52 0x223c446886509a2 0xc07283090006))) (q (q (w 0x27c43a0804e8013 0xc14410813f094a 0x223c26888470ed6 0x1e63c5880c805f) (w 0x6203ec5db053a 0x12c0d383cf0652 0x1dac2048263039a 0x223c43284d10102)) (q (w 0x12e03e88830bca 0x19740a3824b01d5 0xd1409f87410646 0x2194268876b0096) (w 0x62025c835111e 0x660e6804f00b6 0x34040804b005d 0x223443284d1108e))))) (q (q (q (q (w 0xca40ce402f911e 0x223c268876b0812 0x25a414480728097 0x25240a3807080b7) (w 0x16bc3a083230cba 0x203404b888306f6 0x56c1a2813f00b6 0x1dac00684090096)) (q (w 0x223443284d1108e 0x240178835111e 0x5ba025c03f0006 0xb7c08086df0212) (w 0x1dac1828821027e 0x20d444784d1108e 0x1c602b87f880b7 0x1ce44788470192))) (q (q (w 0x1f623284670465 0x203403988cd1105 0x171402d807d1462 0x12c0cd80650b8e) (w 0x1344423800d005e 0xc447888d10ca 0xe00180e50012 0x260c685d301dd)) (q (w 0xc01f802f8caa 0x2234032c1cb0097 0x29c40d788ac80e7 0x115c038407d87f6) (w 0x165c2ed808f12d2 0x20340dd8aeb038e 0xc03983fb01ba 0x1c6025800d007e)))) (q (q (q (w 0x34c31280230aed 0xafc1c6823d03a6 0xd2c078845f10ee 0x10242f181b10032) (w 0x220c41080b90ed6 0x12c006807300e2 0xafc06384c68047 0x7c158838300ff)) (q (w 0x11641f4862b0b8a 0x160c1ed897b08ca 0x641a5807e803f 0x12641ed81b1003e) (w 0x208405c80230b06 0x3403984df0812 0x1c444180030ed6 0x143c053401f8096))) (q (q (w 0x72011c05712fa 0x60c05f81030866 0x7d403a87f909ba 0x58405f8042803b) (w 0x203414482e71516 0x12640d88019003a 0xc2420485e30bca 0x76441876b0012)) (q (w 0x143c5978383010d 0x10cc22c86270c52 0x137402b897d0046 0x160c1ed8af90ff2) (w 0x1c4441801f003a 0x1cc004804b0ed6 0x26006803f0006 0x7603e84110849)))))) (q (q (q (q (w 0x23ea00fc0090395 0x254c063865d02ea 0x2400f88351042 0x6ba011c00d0006) (w 0x7603e801d0c16 0x151407685470ad9 0x55451c84c502ba 0x5d405681890462)) (q (w 0x137c2ed865d02d6 0xc0118009106a 0x12e00f800d007e 0xcc02bc1750981) (w 0x220c025858307b6 0x2400f8023003a 0x3401f800309be 0x195c01788228013))) (q (q (w 0x24423803f0006 0x3601781ca8013 0x1fe200fc1190011 0x7c006816d00ea) (w 0x24001803f05ee 0x223a000c0090002 0x217a000c00100ca 0x195432988cf00f6)) (q (w 0x2c00080038c42 0x196412540098e12 0x236c2e185c1141e 0x1dac42b833f1112) (w 0x62200fc0510012 0x8e0b5813102f2 0x15a42b785490311 0x1c32c8022805f)))) (q (q (q (w 0x127434e81370732 0x4a4026403f8b32 0x6e42e083d90b86 0x33c01f8883119a) (w 0x208444484d105c2 0x243b5884710ca 0x113a004c01f0002 0x2d3424d82190b36)) (q (w 0x6142e7873d0ce2 0x7e2fa85cb0d3a 0x211c01e80791069 0x2400fc01f0396) (w 0x144dd403d8002 0x162e5869d02d6 0x4004803f8caa 0x4a4599804c8097))) (q (w 0x149c36b8147119a 0x2194410888309a2 0x14025876b108e 0x4004800b007a) (w 0x13440a3805a8013 0x21944108741036a 0x2418281cb108e 0x98016)))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,139654084698304),(1,72846414671848051212558392),(2,1085496717913579610),(3,13825851550),(4,9371959417021241147513),(5,1491001),(6,129207717519487),(7,594281344819665946943241633928),(8,140203907358907),(9,2832513181897827181316279499887098850819989660),(10,8707876623220938711193),(11,2089067),(12,279798025588602333276844294148),(13,28110772279814406554189842),(14,8671010169866900021431),(15,9372031486162768765120),(16,544997684231725129),(17,123707608784986),(18,1040437629345521833),(19,1148541064644665531),(20,139654084771952),(21,128653062037528),(22,288262265747308548),(23,633893310382813298647190995034),(24,8671010164367865340073),(25,139650460008539),(26,1080981566434181209),(27,9445800424966601416864),(28,594282856013797915783480025241),(29,15101018203),(31,1085496717913579647),(32,7315587149),(33,20106865536720714103322861248767524868),(34,1058472921126101082),(36,11275534473),(39,34155032303378547003850756),(40,117661166936153),(41,4630814741),(42,140203505017057),(43,1013428677844189274),(44,1523770),(46,1040442027190706345),(47,1013432523383095386),(48,66526292467743),(49,117659958714422),(51,1085498367583641769),(52,36573400640616694009839620),(53,1153051261743333412),(54,1062973220071112794),(55,1071985919031746747),(59,131953275003048),(65,1040437629546848425),(66,1013428126611857561),(68,1058469622255837274),(69,8120705069),(70,1523839),(72,633898146602650140169909829821),(73,17114677368),(75,1058472919515340958),(76,39383146298523297671277200295121330312),(77,5192893617573557248950512939008168),(78,140203907621051),(79,76775497467183221668536490),(80,129208120254591),(82,126457461932231),(83,7247986706),(84,2454394417545864282237053677305860),(85,8302007725050972962976),(86,123709488185434),(89,9445813935765282291895),(90,2089050),(92,62129319632943),(97,8302007728900136091801),(98,873801142919979098),(101,15906726044),(103,1917114),(112,1085497267333898427),(114,139650862661689),(115,9445881506802324406455),(117,50583440949304),(124,8707921654819031834797),(126,128656552321223),(127,117658147291287),(130,596758433860936291223810269359),(131,69827109462089),(133,140202833567927),(134,1153061707440652503),(135,1058467972988379226),(137,1080992568865448047),(138,1071985915474444378),(139,594282856345884353902618681497),(143,8892371088304913178782),(144,123709488226505),(146,87421711769690),(148,5906038813),(149,102814874558554),(150,1783467236833591300),(151,5192893617573557325516654473879726),(153,77380661375806427918459063),(154,8892393622245230207066),(156,1823999633479925764),(158,106115154436265),(163,720973),(164,927847638392750233),(165,129206375243866),(166,8707876618822556655769),(168,1013431976379097286),(170,1058467972988395610),(174,129206240960602),(181,15101304922),(184,113262651236535),(185,5192853998656006578554282232488119),(186,123710025162842),(187,123710025097306),(188,123710024704090),(189,12885893177),(190,14832738394),(191,112713566543962),(192,14832345178),(196,122060555894874),(203,864779649745649816),(209,1013431976378949785),(213,1143997876692525124),(215,123710025162926),(216,4362534941),(217,572023678968455199),(218,35738289102870),(223,9445809449759787311264),(226,12684951717),(229,15101018239),(234,140203236532417),(237,69823768117495332001464478),(243,7600900832114974679198),(245,1148541612991111337),(248,1035923583082487970),(259,113262651236539),(260,132507192058014),(267,140202699579566),(271,855787295844196525),(280,1013428677844066463),(282,131407411994782),(293,3431499763460834820100),(294,130857655943341),(295,2089184),(297,1148536666665377990),(304,1153061708313141435),(308,140203236532411),(310,33853944816841030470172676),(327,13423018073),(338,1080961229026328744),(340,128655075303478),(359,119793850052251054988929127764034553348100),(377,59379802636316),(403,1085497268340482223),(404,3959881757),(415,139651399532613),(417,1013428125940695193),(450,77379554481074067933241497),(457,71032693937112710827745468),(472,5906137113),(474,139649252048953),(478,633898146602654643769402982568),(485,3758391315),(497,140203504967873),(504,131957099724891),(511,140201558532283),(514,69521536662591675446083734),(518,71032915189935411398230174),(521,1062973221883183297),(533,140753327587421),(537,6107627597),(540,130857655820461),(546,132505916678317),(553,9445602261084432310432),(568,92367433187368),(571,132507192090782),(572,1153061708514386107),(588,925741),(591,1058459174680486046),(592,1080978823360118984),(595,122608902586519),(606,140202833559735),(609,140202833862830),(617,14362542169),(619,1153061708111732919),(621,1148547112696815799),(636,77379554481075717200683161),(637,77380144799411771899830473),(642,66526628208708),(649,1153061708111552687),(659,544985588529815583),(667,9445881505703886594222),(673,15034024104),(674,105563922063512),(682,123709890764989),(690,13691789501),(691,140203504656559),(708,140203773485214),(712,16175177884),(713,131953878499419),(720,1153061707239088287),(722,1153061708313141463),(736,876621),(737,876589),(791,139649252049004),(795,103366643802266),(859,3252489),(865,3691282457),(867,579387977797812130688010534940),(905,139651399876734),(910,1058458075168858268),(917,1835135),(926,15101305004),(938,1144046262452551806),(942,1040435979809579158),(961,106115422937242),(983,7896062248093343768728),(993,100065961246871),(1005,69825901289551),(1032,1917152),(1101,1835099),(1108,60480052191273),(1110,1040455223880638665),(1114,463920795304517711),(1126,56630755123279),(1128,5),(1140,60480052453449),(1149,1013431976379097238),(1153,8855513644349823500479),(1158,69826572509222),(1171,140202632339649),(1172,106115154305177),(1176,884809),(1196,1153061708111732943),(1205,1153061708111470767),(1227,140202632290487),(1239,66524614680598),(1245,1153051261744545979),(1261,855787295844081821),(1263,1058450378654703779),(1271,77379554359468630784475293),(1274,129205368479917),(1310,66524413272105),(1317,58639986656818365231055010),(1319,7248355364),(1323,79791760677936261377589272),(1327,17047486523),(1339,6174736413),(1349,7583932457),(1359,7584178217),(1361,117661368910023),(1363,5192891137763953309658147859210393),(1374,1148541614467588286),(1379,633893310309008307953239031960),(1383,5839028249),(1395,17046634587),(1420,66526628208660),(1422,14831779860),(1426,106115624296618),(1428,140753327849533),(1429,140752252764201),(1433,458797),(1445,128657222492246),(1446,13691756731),(1451,140202833797310),(1462,1040437629076971670),(1477,17046634603),(1478,17047568504),(1481,15637995717),(1484,128654135607333),(1489,129758144225455),(1492,131957099847792),(1493,1144046262451945540),(1502,15704998015),(1513,117660227461206),(1533,131953878622320),(1542,572019281995685929)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2173218 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (w 0x15a42b784e1032d 0x4ac06280130936 0x5d4011818903b6 0x4e000869d02d6) (w 0x1f0a01ec0090caa 0x29402b84cb09c2 0x5d4056818909f6 0x1954025c69d02d6)) (q (w 0x4004803d009b 0x2432c8012807b 0x12a009c03d1112 0xf444480130cb2) (w 0x4e06780090002 0x13400fc001003e 0x6aa01ec0010012 0x23ec262833f09c2))) (q (q (w 0x24c4221826c809b 0x13ec3388857169a 0x6d41a089f50e7a 0x1340638b330362) (w 0x1a743108327035e 0xcc3b585cb0b52 0x12c01e88471042 0x24009800b003e)) (q (w 0x4e5c680098002 0x4c00fc03f0395 0x260008009111e 0x4ac31b805f0311) (w 0x8c0b585910cda 0x292c0bf84608027 0x47c04d858b1726 0x71424d83bd03ce)))) (q (q (q (w 0x19c419b8b4d0122 0x8c10480670026 0x33c32a869d02d6 0xa019c0090002) (w 0x414003400382f6 0x126c011802f02ee 0x1a740098671169a 0x17ac474402382d6)) (q (w 0x210441f8839106e 0xcc00480230006 0x26ea001c0cf0002 0x33c0b5869d0026) (w 0x68c2a2856f0936 0x5ac00181750312 0xe00480010d3a 0x87a017c50f14ed))) (q (q (w 0x276a019c73d0cde 0x15cc08285910cda 0x484003836b0066 0xce118869d093a) (w 0x92a001c6550005 0x8c19f84ab0362 0x394423876b0012 0x17042e186590002)) (q (w 0x8e06780031112 0x219442b8033019d 0x8c26684d109b2 0xe00180090002) (w 0x6bc23b812f00a1 0x2b1c2b985690316 0x19c45a683390936 0x400f80028047))))) (q (q (q (q (w 0x133434e8022803f 0x27a011c5cb064e 0x8c39e866f044e 0x8e00080030b96) (w 0x5ac0ba81730ce1 0x142c59482b08067 0x15e42bb82f300a6 0xf4045826c807b)) (q (w 0x18840028433005e 0x1dac2e585a90d3a 0xc00f80e5108e 0x10413640058002) (w 0x20d4194808b007a 0x16a434e8621000a 0x394423876b0b96 0x16001801f0002))) (q (q (w 0x219441a865d0065 0x1426684d10046 0x1a7400185cb003e 0x2e34001c0090002) (w 0x4001888f007e 0x6001888f0396 0x6000872b10f5 0x1c72001c17d021d)) (q (w 0x1618e818102fa 0x33a004c69108f1 0x7e000805504d2 0x2e445a80191081) (w 0x217c43e80210a4e 0xbc32c88851036 0x274067401991a2 0x7c00080b50032)))) (q (q (q (w 0x132427087f28033 0x2e402780c7019a 0x206c43e8499057e 0x23440178659110a) (w 0x241ff84630906 0x14f400f817b016a 0x2d5c1a086930b4a 0x2606780010032)) (q (w 0x98426185a10b11 0x6601d86930ace 0x2600080b50012 0x2d400fc4d11695) (w 0x1a4c08680090002 0x6400484cd0002 0x12f2004c001016a 0x24c00080090216))) (q (q (w 0x405a80190002 0x2412780008013 0x194c08388508003 0x72a004c7550052) (w 0x2840044019808a 0x92c19a803a8013 0x15dc2de85c70ce2 0x2b3c0a180bb0036)) (q (w 0xcfc42b84ab095e 0x243b5888d10ca 0x32a004c0010d42 0xc0c48413024a) (w 0x1145fd400382f2 0xc6409180ca8037 0x419a835d0ce2 0x221432a801a8043)))))) (q (q (q (q (q (w 0xb3a00dc88d0ca6 0x15dc0db81bd0792 0x6cc0a3802d0252 0x19c42de865310be) (w 0x41c08309066a 0xaa400588d1019e 0xce09480a88047 0x15e42e085c30cb2)) (q (w 0x222443285bf1756 0x435080230ed6 0x284011c01b0016 0x16f42ba806a807b) (w 0xe0018000807f 0x1a40e486b714ad 0x28f4361824b025a 0x25c23881bb1516))) (q (q (w 0x11441a83290006 0x18ba020c76b0812 0x8433880970b7a 0x2194020803b066a) (w 0x6c011803d1042 0x2c00086a10012 0x2432a816a8013 0x1bec32e832e8037)) (q (w 0x3041e780eb0272 0x1dac4328b190a0a 0x5ac39e82370036 0xe0400580090a16) (w 0x945cc40098002 0x194c32b81cb005a 0x234400480010702 0x5c425381548037)))) (q (q (q (w 0x2db4041813d081a 0x6a011c2f903ca 0x2cc0e540198032 0x1a84004801905a6) (w 0x32a00cc6550002 0x1d74152801b93de 0xcd41ac89f50ce2 0xb60008b6d0d42)) (q (w 0x2a7c41a80251019 0x223400088890cb6 0x141401f8578804b 0x6ec5458a3d0496) (w 0x20d4011832908e2 0x1a840b580450006 0x3fa011c0010ed6 0x1e0c059802d05f6))) (q (q (w 0x27d439e80010d42 0x8a016c00106b2 0x93439e40238076 0x120423a8aa30ade) (w 0x5c40ca8235081a 0x17404187f906c6 0xb4c1da82f103ca 0x2194012802d0046)) (q (w 0x1a840048019111a 0x6cc02740098002 0x4a424c87db0172 0x2344329887d10be) (w 0x24014800b0552 0x8e08b80148033 0x2cc0e382fb0f5d 0x20bc48683590f06))))) (q (q (q (q (w 0x432b865310fa 0x645d480010d42 0x126401940198012 0x19645d585c10af2) (w 0x22242df876b0016 0xbe40594025911a 0x196c54f8835101a 0x94014c88d0002)) (q (w 0x1a8400c88651112 0xf3c12540198002 0x1b42de857705e6 0x19540e58129066a) (w 0x2c46880011666 0x8b40f887ae804b 0x2c944ef82fb05f2 0xcd41ac87830166))) (q (q (w 0x5ac044402d8002 0x1a8401681ca8067 0x6400480250002 0x36403089ae804b) (w 0x4a405c88cd009e 0x1dac410800b0932 0x4f45958470807b 0x5ac0018033000e)) (q (w 0xfe00086a10076 0x24a4003803b0065 0xed4178813d0ff2 0x220c01e802d007e) (w 0x64012888d10ca 0x1e00086a10012 0x22b42de893110a1 0xcd40ba806d0ca6)))) (q (q (q (w 0x72c00386550002 0xac4120832e8013 0x41c080bb0796 0x5d40a888508033) (w 0x160c1ed8655020e 0x44c003865310fa 0x92a004c0091752 0xac432c84ad028a)) (q (w 0x17042bc85c300a6 0x22242df800b1756 0x96004876b111a 0x1fe40ca84530685) (w 0x2222016c3b505e2 0x1a8401280090052 0x15941c940098002 0xcc0a588ad0942))) (q (q (w 0x40b580ad02ea 0x2a9c3e18404804b 0xcc0c4814b02ba 0x1a840b580ad02ea) (w 0x3400340298002 0x8424f403d8012 0xbe403b801a8083 0xd640598b250ce2)) (q (w 0x6e00086a1066a 0xe419f83b10ff1 0x10a01cc001012e 0x6ec36182af149e) (w 0x19c42de8039101a 0x1a8418483350042 0x10cc410888d0ed6 0x94000800b005e))))))) (q (q (q (q (q (w 0x8601e80070012 0x1cf433580f913e9 0x94000803b0042 0x1c4a010c0070012) (w 0x1c0108031003a 0x7601e80010012 0x29c07585bd0855 0x4e437d8019065e)) (q (w 0x197424c802f066a 0x2c01484330076 0x1dac00386a10702 0x740008009111a) (w 0x6c01f400b807a 0xb43fc80bf163a 0x2401e800b010a 0x1e00086a1000e))) (q (q (w 0x4028802309a5 0x45c0a64009899a 0xcd426e802b0002 0x3f2005c4cd0002) (w 0x5d402b856908a2 0x4350816b015a 0x1c00581ca8033 0x5417f80988017)) (q (w 0x133402884d3008e 0x1cf402040158002 0x1a8410389f5164a 0x81c01b401b8002) (w 0xe1427c85d90922 0x654350816b00da 0x2ef400ec001066a 0x1c02884d30caa)))) (q (q (q (w 0x133432a80188043 0x2aa00cc0070042 0x6c30484910872 0x134c0ca808d0002) (w 0x400384cd00a2 0x2002011c019001a 0xd4268885d181a 0x1c010801500c6)) (q (w 0x22a443e40158046 0x2c329881b1012 0x15b2005c0230226 0x6c29d81bf00de) (w 0x2a010c0010d42 0x2f4a005c015001a 0x134c17d80b309a2 0x3600380010d42))) (q (q (w 0xa3c090801b0119 0x400c800d010a 0x33a005c00b000e 0x215c4448659003a) (w 0x1c26e87f909b2 0xec0ba400d8016 0x65401086a10ada 0x2e8c1d540158002)) (q (w 0x155439e866b0522 0x3409080c3002a 0x215c0ca84cd0d42 0x426e87f909b2) (w 0x2c00384d110ca 0x21ea005c72b000f 0x226a003c00b000e 0x1c00080b503aa))))) (q (q (q (q (w 0x3612780068017 0x256428982170a6d 0x661f18000802b 0x455e835f019d) (w 0x2e4363401d8032 0x10cc45a85270932 0x196440d885f10fa 0x6405a801d005e)) (q (w 0x2200ec007001a 0x6400e84cd021a 0x1c34a800b001a 0x9c2c940098002) (w 0x1a5405a80150032 0x241f880070002 0x39a004c007016a 0x434a82f906ca))) (q (q (w 0x4003800903d6 0x240c26682528013 0x14f42d2801d124e 0x40ea8695157a) (w 0x56003800d0032 0x2d400a801f0039 0x1c00681d50032 0x3400c83f10002)) (q (w 0x150a006c007016a 0x168c2c183db001e 0x52443984e90092 0x176c26d84d712d6) (w 0x1a541b28687090a 0x4003800d132e 0x33a004c0090016 0x3400580090266)))) (q (q (q (w 0x1e00380010d2a 0x221c00380171715 0xcf423b81148013 0x5ac03684450006) (w 0x1b2001c0010b96 0x33c00083350026 0x3652f80588017 0xcd409a800501c1)) (q (w 0x204400685cb0002 0x21e4003889b016a 0x2224008803a800b 0x195400280010cb2) (w 0x10e2005c0050016 0x38400d873d0bf2 0xc01d80010b96 0x22000c00b000a))) (q (w 0x2b9a001c001000e 0xc00080070032 0x72c4474009800a 0xcc003801b0032) (w 0xc0008009000a 0x0 0x0 0x0))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H2_R1_H2_R1_H4_R1_H3_R1.H1 := by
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
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
  have Z260 := (m.upC 5 0 [1, 37] (by decide))
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
  have Z262 := (m.upC 5 0 [13, 37] (by decide))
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
  have Z370 := (m.upC 8 0 [9, 10, 0] (by decide))
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z487 := (m.upC 10 0 [8, 14, 42] (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z528 := (m.upC 11 0 [10, 9, 15] (by decide))
  have Z532 := (m.upC 11 0 [10, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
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
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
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
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z790 := (m.lowC 15 1 [14, 11, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z850 := (m.upC 17 0 [16, 21, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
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
  have Z1055 := (m.lowC 20 1 [21, 16, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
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
  have Z1215 := (m.lowC 23 1 [21, 19, 31, 7, 55] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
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
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1418 := (m.upC 27 1 [31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1432 := (m.upC 28 0 [29, 30, 60] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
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
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1621 := (m.upC 31 1 [30, 23, 15] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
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
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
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
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1774 := (m.upC 34 1 [35, 32, 42] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1777 := (m.upC 34 1 [35, 38, 42] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1780 := (m.upC 34 1 [35, 42, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1795 := (m.lowC 34 1 [35, 32, 38, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1833 := (m.upC 35 1 [34, 43, 51] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1842 := (m.upC 35 1 [39, 43, 51] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1847 := (m.lowC 35 1 [34, 33, 39, 43, 3] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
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
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1947 := (m.upC 37 1 [39, 53, 5] (by decide))
  have Z1949 := (m.upC 37 1 [33, 45, 5] (by decide))
  have Z1951 := (m.upC 37 1 [45, 53, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1958 := (m.sepC 38 (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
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
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2039 := (m.upC 39 1 [38, 37, 47] (by decide))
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
  have Z2117 := (m.sepC 41 (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2218 := (m.lowC 42 1 [43, 40, 46, 34, 10] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2227 := (m.upC 43 0 [42, 41, 11] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2233 := (m.upC 43 0 [42, 59, 11] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2238 := (m.upC 43 0 [41, 35, 11] (by decide))
  have Z2239 := (m.upC 43 0 [41, 59, 11] (by decide))
  have Z2254 := (m.upC 43 1 [42, 47, 35] (by decide))
  have Z2256 := (m.upC 43 1 [42, 47, 11] (by decide))
  have Z2258 := (m.upC 43 1 [42, 35, 11] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2270 := (m.lowC 43 1 [42, 41, 47, 35, 59] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2279 := (m.upC 44 0 [45, 46, 60] (by decide))
  have Z2284 := (m.upC 44 0 [45, 36, 60] (by decide))
  have Z2286 := (m.upC 44 0 [45, 60, 12] (by decide))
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
  have Z2329 := (m.sepC 45 (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
  have Z2357 := (m.upC 45 1 [44, 47, 37] (by decide))
  have Z2358 := (m.upC 45 1 [44, 47, 61] (by decide))
  have Z2359 := (m.upC 45 1 [44, 47, 13] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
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
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2478 := (m.upC 47 1 [43, 39, 63] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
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
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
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
  have Z3129 := (m.lowC 60 0 [61, 62, 52, 44, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
  have Z3203 := (m.upC 61 1 [57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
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
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3310 := (m.upC 63 1 [55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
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
  have Z3401 := (m.bitC 8 0 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3471 := (m.bitC 15 2 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3506 := (m.bitC 18 5 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3551 := (m.bitC 23 5 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3621 := (m.bitC 32 0 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3749 := (m.bitC 45 5 (by decide))
  have Z3750 := (m.bitC 46 0 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3865 := (m.bitC 60 0 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3867 := (m.bitC 60 1 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3872 := (m.bitC 60 5 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3964 := (m.pairC 2 1 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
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
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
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
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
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
  intro h26 h42 h48 h50 h52 h58 h59 h61 h64 h114 h122 h123 h126 h188
  have u26 := posOk (f:=f) (i:=26) ((cell (p:=z) (x:=25) (s:=0) (by decide) (by decide)).mpr h26)
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := negOk (f:=f) (i:=48) (fun eq => h48 ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mp eq))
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
  have u62 := (R u126 Z3158 126)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u137 := (R Z3401 u205 205)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u161 := (R Z3621 u205 205)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u171 := (R Z3716 u205 205)
  have u173 := (R Z3733 u205 205)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u184 := (R Z3828 u210 210)
  have good : Claims4 f s2173218 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4038,(R u1 Z15 1),(R u1 Z15 1)⟩,Z981,Z1789,Z2839⟩,⟨⟨(R u71 Z301 71),(R Z4155 u124 124),(R u71 Z301 71),(R u71 Z301 71)⟩,Z1158,(R u71 Z2002 71),Z3247⟩,⟨(R Z552 u140 140),(R (R Z1423 u90 90) u124 124),(R (R Z2323 u105 105) u125 125),Z3642⟩,⟨Z739,Z1587,Z2594,Z3951⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z4076,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1034,Z1846,Z2859⟩,⟨(R u71 (R u70 Z343 70) 71),Z1207,Z2060,(R u126 Z3306 126)⟩,⟨Z607,Z1481,(R Z2377 u106 106),Z3823⟩,⟨(R u1 Z795 1),Z1624,(R (R Z2694 u114 114) u124 124),(R Z3973 u124 124)⟩⟩,⟨⟨⟨Z162,Z4097,Z162,Z162⟩,(R u6 Z1074 6),(R Z1901 u69 69),Z2902⟩,⟨(R u42 (R u26 Z440 26) 42),(R (R (R Z1346 u25 25) u59 59) u155 155),(R (R Z2217 u105 105) u123 123),Z3378⟩,⟨(R u6 Z650 6),Z1534,Z2416,Z3910⟩,⟨(R (R Z895 u90 90) u114 114),(R u42 Z1695 42),(R u50 Z2759 50),Z3995⟩⟩,⟨⟨⟨(R u70 Z272 70),Z4128,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1116 7),Z1952,(R u126 (R u122 Z3195 122) 126)⟩,⟨Z503,Z1382,Z2256,Z3471⟩,⟨(R u7 Z694 7),Z1565,Z2471,Z3930⟩,⟨Z929,Z1751,Z2811,Z4015⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z4043,(R u65 Z22 65),(R u65 Z22 65)⟩,Z992,Z1799,Z2844⟩,⟨⟨(R u71 Z309 71),Z4161,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1181,Z2011,(R (R Z3260 u123 123) u125 125)⟩,⟨Z563,Z1428,(R (R Z2328 u105 105) u125 125),Z3690⟩,⟨Z771,(R (R Z1610 u64 64) u160 160),Z2627,Z3955⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z4081,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,Z1041,Z1850,(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z370 1),Z1215,(R u42 Z2135 42),Z3318⟩,⟨Z613,(R u26 Z1487 26),Z2395,Z3866⟩,⟨(R u65 Z824 65),Z1636,Z2700,Z3979⟩⟩,⟨⟨⟨Z188,Z4103,Z188,Z188⟩,(R u70 Z1089 70),(R u6 Z1921 6),Z2907⟩,⟨Z477,(R (R Z1370 u89 89) u123 123),(R Z2221 u123 123),Z3385⟩,⟨(R u70 Z664 70),Z1539,Z2421,Z3914⟩,⟨Z900,(R u50 (R u42 Z1701 42) 50),(R Z2777 u62 62),(R Z3999 u48 48)⟩⟩,⟨⟨⟨(R u70 Z276 70),Z4134,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u7 Z1129 7),(R u7 Z1968 7),(R u126 Z3200 126)⟩,⟨Z510,(R u26 Z1387 26),(R (R Z2272 u106 106) u124 124),Z3501⟩,⟨(R u7 Z704 7),Z1570,Z2482,(R Z3934 u124 124)⟩,⟨Z937,Z1758,Z2815,Z4020⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z4064,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1000,(R (R Z1825 u52 52) u164 164),Z2849⟩,⟨(R u71 Z313 71),Z1191,Z2042,(R u126 Z3292 126)⟩,⟨Z575,Z1457,(R (R Z2353 u48 48) u62 62),Z3746⟩,⟨Z778,Z1614,(R Z2643 u113 113),Z3962⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z4086,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R Z1051 u69 69),Z1883,Z2888⟩,⟨(R u65 Z399 65),(R (R (R u26 (R Z1292 u25 25) 26) u58 58) u154 154),(R (R (R u42 Z2143 42) u58 58) u170 170),Z3328⟩,⟨Z622,Z1509,(R Z2406 u48 48),Z3896⟩,⟨(R u26 Z847 26),Z1640,Z2742,Z3985⟩⟩,⟨⟨⟨(R u6 Z257 6),Z4108,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1097 70),(R u70 Z1935 70),Z2911⟩,⟨Z484,(R (R Z1374 u89 89) u123 123),(R u42 Z2226 42),Z3422⟩,⟨(R u70 Z673 70),Z1544,Z2427,Z3920⟩,⟨Z907,Z1720,(R u126 Z2787 126),Z4005⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z4139,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1144 71),(R u7 Z1978 7),(R u126 (R Z3208 u125 125) 126)⟩,⟨Z521,(R u26 Z1391 26),(R u61 Z2279 61),Z3524⟩,⟨(R u71 Z720 71),Z1575,Z2486,Z3941⟩,⟨Z947,Z1769,Z2824,Z4026⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),(R Z4069 u48 48),(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1004,Z1837,Z2855⟩,⟨(R u7 (R u6 Z317 6) 7),Z1198,Z2049,Z3299⟩,⟨Z579,(R (R Z1477 u89 89) u125 125),(R u126 Z2363 126),Z3757⟩,⟨Z787,Z1620,Z2679,Z3968⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z4092,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1063 6),Z1890,Z2892⟩,⟨(R u26 Z424 26),Z1322,(R (R (R Z2193 u41 41) u59 59) u171 171),Z3372⟩,⟨Z633,(R u126 Z1517 126),Z2412,Z3901⟩,⟨(R u26 Z856 26),(R u65 Z1673 65),(R (R Z2751 u113 113) u125 125),Z3989⟩⟩,⟨⟨⟨(R u6 Z262 6),Z4123,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u70 Z1103 70),(R u70 Z1944 70),(R u61 (R u57 Z3122 57) 61)⟩,⟨Z493,(R u26 Z1378 26),(R u42 Z2237 42),Z3441⟩,⟨Z682,Z1561,Z2462,(R Z3924 u48 48)⟩,⟨Z921,(R (R Z1745 u106 106) u114 114),(R Z2802 u114 114),(R Z4009 u124 124)⟩⟩,⟨⟨⟨(R u7 Z295 7),(R (R Z4144 u48 48) u124 124),(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1152 71),(R u71 Z1994 71),(R u61 Z3227 61)⟩,⟨Z528,Z1406,Z2304,Z3602⟩,⟨(R u71 Z727 71),Z1581,(R (R (R (R u50 (R Z2563 u49 49) 50) u52 52) u58 58) u178 178),Z3945⟩,⟨(R (R Z973 u52 52) u148 148),Z1778,Z2835,Z4031⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z4039,(R u1 Z17 1),(R u1 Z17 1)⟩,Z984,Z1794,Z2840⟩,⟨⟨(R u71 Z302 71),Z4157,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1163,(R u71 Z2003 71),Z3257⟩,⟨(R Z553 u140 140),(R (R Z1424 u90 90) u124 124),(R (R Z2325 u105 105) u125 125),Z3645⟩,⟨Z745,Z1589,(R (R (R (R Z2615 u49 49) u52 52) u59 59) u179 179),Z3952⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z4077,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1035,Z1847,Z2862⟩,⟨(R u71 (R u70 Z344 70) 71),Z1210,Z2061,Z3310⟩,⟨Z609,(R u26 Z1482 26),Z2382,Z3825⟩,⟨(R u1 Z798 1),Z1627,(R (R Z2695 u114 114) u124 124),(R Z3974 u124 124)⟩⟩,⟨⟨⟨Z163,Z4098,Z163,Z163⟩,(R u6 Z1076 6),Z1905,Z2903⟩,⟨Z448,Z1353,(R Z2218 u105 105),Z3380⟩,⟨(R u6 Z651 6),Z1535,Z2418,Z3911⟩,⟨(R (R Z896 u90 90) u114 114),(R u50 Z1696 50),(R u50 Z2760 50),Z3996⟩⟩,⟨⟨⟨(R u70 Z273 70),(R Z4129 u124 124),(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1118 7),Z1958,(R u126 (R u122 Z3196 122) 126)⟩,⟨Z504,Z1384,Z2258,Z3472⟩,⟨(R u7 Z695 7),Z1566,Z2476,Z3931⟩,⟨Z931,Z1752,Z2812,Z4017⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4045 u124 124),(R u65 Z23 65),(R u65 Z23 65)⟩,Z995,(R (R Z1820 u52 52) u164 164),Z2845⟩,⟨⟨(R u71 Z310 71),(R Z4162 u124 124),(R u71 Z310 71),(R u71 Z310 71)⟩,Z1184,(R Z2033 u48 48),(R Z3261 u125 125)⟩,⟨Z569,(R u61 Z1432 61),Z2329,Z3691⟩,⟨Z772,(R (R Z1611 u64 64) u160 160),Z2630,Z3956⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),(R Z4082 u48 48),(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1043,Z1851,(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨(R u1 Z373 1),(R u26 Z1283 26),(R (R (R u42 (R Z2138 u41 41) 42) u58 58) u170 170),Z3319⟩,⟨Z616,(R u26 Z1492 26),Z2399,Z3867⟩,⟨(R u65 Z830 65),Z1637,Z2729,Z3980⟩⟩,⟨⟨⟨Z189,Z4104,Z189,Z189⟩,(R u70 Z1091 70),(R u6 Z1923 6),Z2908⟩,⟨Z478,(R (R Z1371 u89 89) u123 123),(R (R Z2222 u105 105) u123 123),Z3386⟩,⟨(R u70 Z667 70),Z1540,Z2422,Z3915⟩,⟨Z902,(R u42 Z1704 42),(R u126 Z2781 126),(R Z4000 u48 48)⟩⟩,⟨⟨⟨(R u70 Z277 70),Z4135,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u7 Z1130 7),(R u7 Z1971 7),(R u126 (R u122 Z3201 122) 126)⟩,⟨Z512,(R u26 Z1388 26),(R (R Z2273 u106 106) u124 124),Z3505⟩,⟨(R u7 Z706 7),Z1571,Z2483,Z3937⟩,⟨Z939,Z1760,Z2817,Z4022⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z4065,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1001,Z1828,Z2850⟩,⟨(R u71 (R Z314 u69 69) 71),Z1193,Z2043,(R u126 Z3293 126)⟩,⟨Z576,Z1462,Z2357,Z3749⟩,⟨Z781,Z1615,(R (R Z2644 u113 113) u123 123),(R Z3963 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),(R Z4087 u124 124),(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R Z1053 u69 69),Z1884,Z2889⟩,⟨(R u65 Z405 65),(R (R (R u26 (R Z1293 u25 25) 26) u58 58) u154 154),Z2170,Z3351⟩,⟨Z625,Z1510,Z2409,Z3897⟩,⟨(R u50 Z849 50),(R u1 Z1644 1),(R (R Z2747 u113 113) u125 125),Z3986⟩⟩,⟨⟨⟨(R u6 Z258 6),Z4109,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1099 70),(R u70 Z1938 70),(R u61 (R u57 Z3116 57) 61)⟩,⟨Z486,Z1375,(R u42 Z2227 42),Z3424⟩,⟨(R u70 Z676 70),Z1547,Z2430,Z3921⟩,⟨Z913,(R Z1742 u114 114),(R u126 Z2788 126),Z4006⟩⟩,⟨⟨⟨(R u7 Z285 7),(R Z4141 u48 48),(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1146 71),(R u71 Z1988 71),Z3211⟩,⟨Z522,Z1392,(R u61 Z2284 61),Z3545⟩,⟨(R u71 Z721 71),Z1576,Z2487,Z3942⟩,⟨Z950,Z1774,Z2832,Z4027⟩⟩⟩,⟨⟨⟨⟨Z35,Z4072,Z35,Z35⟩,(R Z1027 u5 5),Z1839,Z2856⟩,⟨(R u7 (R u6 Z318 6) 7),Z1200,Z2051,Z3300⟩,⟨Z580,(R Z1478 u125 125),(R u126 Z2365 126),Z3810⟩,⟨Z789,Z1621,Z2680,Z3969⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z4093,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1069 6),Z1892,Z2896⟩,⟨(R u42 (R u26 Z431 26) 42),Z1339,(R (R (R Z2194 u41 41) u59 59) u171 171),Z3373⟩,⟨(R u6 Z642 6),(R u126 Z1522 126),Z2413,Z3902⟩,⟨(R u50 (R u26 Z860 26) 50),(R u65 Z1679 65),(R (R Z2752 u113 113) u125 125),Z3990⟩⟩,⟨⟨⟨(R u6 Z263 6),(R Z4124 u48 48),(R u6 Z263 6),(R u6 Z263 6)⟩,Z1105,(R u70 Z1947 70),(R u61 (R u57 Z3123 57) 61)⟩,⟨Z495,(R u26 Z1379 26),(R u42 Z2238 42),Z3445⟩,⟨Z686,Z1562,Z2467,Z3927⟩,⟨Z925,Z1746,Z2806,(R Z4010 u124 124)⟩⟩,⟨⟨⟨(R u7 Z296 7),(R Z4146 u48 48),(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1153 71),(R u71 Z1997 71),(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z532,Z1407,Z2306,Z3603⟩,⟨(R u71 Z729 71),Z1584,(R (R (R (R u50 (R Z2565 u49 49) 50) u52 52) u58 58) u178 178),Z3946⟩,⟨(R (R Z975 u52 52) u148 148),Z1780,Z2836,Z4033⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),(R Z4040 u48 48),(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z986,Z1795,Z2841⟩,⟨⟨(R u71 Z303 71),Z4158,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1172,(R u71 Z2004 71),(R (R Z3258 u123 123) u125 125)⟩,⟨Z559,(R (R Z1425 u90 90) u124 124),(R Z2326 u125 125),Z3651⟩,⟨Z751,Z1590,(R (R (R (R Z2616 u49 49) u52 52) u59 59) u179 179),Z3953⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z4078,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1037,Z1848,Z2863⟩,⟨(R u71 (R u70 Z345 70) 71),Z1212,(R u42 Z2128 42),(R Z3315 u124 124)⟩,⟨Z610,Z1483,Z2393,Z3854⟩,⟨(R (R (R Z814 u25 25) u49 49) u145 145),Z1634,(R (R Z2697 u114 114) u124 124),Z3977⟩⟩,⟨⟨⟨Z164,(R Z4099 u124 124),Z164,Z164⟩,(R u6 Z1077 6),(R u6 Z1918 6),Z2904⟩,⟨(R (R Z472 u90 90) u106 106),Z1354,(R (R Z2219 u105 105) u123 123),Z3382⟩,⟨(R u6 Z653 6),Z1537,Z2419,Z3912⟩,⟨(R (R Z897 u90 90) u114 114),(R u42 Z1698 42),(R u50 Z2765 50),Z3997⟩⟩,⟨⟨⟨(R u70 Z274 70),Z4131,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1120 7),(R u7 Z1965 7),(R u126 (R u122 Z3197 122) 126)⟩,⟨Z506,Z1385,Z2267,Z3498⟩,⟨(R u7 Z701 7),Z1567,Z2478,Z3932⟩,⟨Z933,Z1754,Z2813,Z4018⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4047,(R u65 Z25 65),(R u65 Z25 65)⟩,Z998,(R (R Z1823 u52 52) u164 164),Z2846⟩,⟨⟨(R u71 Z311 71),Z4164,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1186,Z2038,(R Z3262 u123 123)⟩,⟨Z572,(R (R Z1449 u25 25) u157 157),(R u42 Z2334 42),Z3696⟩,⟨Z775,(R (R Z1612 u64 64) u160 160),(R (R Z2641 u113 113) u123 123),Z3959⟩⟩,⟨⟨⟨Z88,Z4084,Z88,Z88⟩,Z1045,Z1880,(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R (R (R Z391 u25 25) u41 41) u137 137),(R u26 Z1286 26),(R (R (R u42 (R Z2140 u41 41) 42) u58 58) u170 170),Z3320⟩,⟨Z618,(R u26 Z1493 26),Z2401,Z3868⟩,⟨(R (R Z840 u89 89) u113 113),Z1638,Z2730,Z3981⟩⟩,⟨⟨⟨(R u6 Z255 6),(R Z4105 u48 48),(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1093 70),(R u6 Z1924 6),Z2909⟩,⟨Z480,(R (R Z1372 u89 89) u123 123),Z2223,Z3388⟩,⟨(R u70 Z668 70),Z1541,Z2424,Z3916⟩,⟨Z903,(R u50 (R u42 Z1707 42) 50),Z2782,Z4003⟩⟩,⟨⟨⟨(R u70 Z278 70),Z4136,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1139 71),(R u7 Z1976 7),(R u126 (R u122 Z3202 122) 126)⟩,⟨Z516,(R u26 Z1389 26),(R (R Z2275 u106 106) u124 124),Z3506⟩,⟨(R u71 Z714 71),Z1572,Z2484,Z3938⟩,⟨Z942,Z1763,Z2819,Z4023⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z4067,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1002,Z1831,Z2853⟩,⟨Z315,Z1194,Z2045,(R u126 Z3294 126)⟩,⟨Z577,Z1468,(R u126 Z2358 126),Z3750⟩,⟨Z784,Z1616,(R Z2645 u123 123),(R Z3964 u48 48)⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z4089,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R Z1055 u69 69),Z1886,Z2890⟩,⟨(R (R Z417 u89 89) u105 105),(R (R (R u26 (R Z1294 u25 25) 26) u58 58) u154 154),Z2188,Z3352⟩,⟨(R Z627 u69 69),(R u126 Z1511 126),Z2410,Z3898⟩,⟨(R u26 Z850 26),(R (R (R Z1661 u41 41) u49 49) u161 161),(R (R Z2748 u113 113) u125 125),Z3987⟩⟩,⟨⟨⟨(R u6 Z260 6),(R Z4110 u124 124),(R u6 Z260 6),(R u6 Z260 6)⟩,(R u70 Z1100 70),(R u70 Z1940 70),(R u61 (R u57 Z3117 57) 61)⟩,⟨Z487,(R u26 Z1376 26),Z2231,Z3425⟩,⟨(R u70 Z677 70),Z1552,Z2433,Z3922⟩,⟨Z916,(R (R Z1743 u106 106) u114 114),(R u126 Z2793 126),Z4007⟩⟩,⟨⟨⟨(R u7 Z286 7),(R Z4142 u48 48),(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1148 71),(R u71 Z1991 71),(R u61 Z3225 61)⟩,⟨Z526,Z1393,(R u61 Z2286 61),Z3546⟩,⟨(R u71 Z723 71),Z1578,(R u50 Z2560 50),Z3943⟩,⟨Z951,Z1775,Z2833,Z4028⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z4073,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R Z1028 u5 5),Z1841,Z2857⟩,⟨(R u7 (R u6 Z319 6) 7),Z1202,Z2054,(R u126 Z3304 126)⟩,⟨(R Z601 u5 5),(R (R Z1479 u89 89) u125 125),(R u126 Z2369 126),Z3816⟩,⟨Z790,Z1622,Z2683,Z3970⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),(R Z4094 u48 48),(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u6 Z1071 6),Z1895,Z2897⟩,⟨(R u26 Z433 26),(R (R (R Z1344 u25 25) u59 59) u155 155),(R (R Z2195 u59 59) u171 171),Z3375⟩,⟨(R u6 Z644 6),(R u126 Z1523 126),Z2414,Z3904⟩,⟨(R u50 (R u26 Z863 26) 50),(R (R Z1687 u105 105) u113 113),Z2753,Z3991⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z4126,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1110,(R u70 Z1949 70),(R u61 (R u57 Z3124 57) 61)⟩,⟨Z496,Z1380,(R u42 Z2239 42),Z3446⟩,⟨(R u7 Z688 7),Z1563,Z2469,Z3928⟩,⟨Z926,Z1748,Z2807,Z4013⟩⟩,⟨⟨⟨(R u7 Z297 7),Z4153,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u71 Z1155 71),(R u71 Z1999 71),Z3245⟩,⟨(R Z550 u140 140),Z1409,Z2311,Z3611⟩,⟨(R u71 Z730 71),Z1585,(R (R (R u50 (R Z2566 u49 49) 50) u58 58) u178 178),Z3949⟩,⟨(R (R Z976 u52 52) u148 148),Z1784,Z2837,Z4034⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4042,(R u65 Z21 65),(R u65 Z21 65)⟩,Z990,Z1798,Z2843⟩,⟨⟨(R u71 Z308 71),(R Z4159 u124 124),(R u71 Z308 71),(R u71 Z308 71)⟩,Z1178,Z2005,(R (R Z3259 u123 123) u125 125)⟩,⟨Z560,(R (R Z1427 u90 90) u124 124),(R (R Z2327 u105 105) u125 125),Z3689⟩,⟨(R Z761 u48 48),(R (R Z1609 u64 64) u160 160),(R (R (R (R Z2618 u49 49) u52 52) u59 59) u179 179),Z3954⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z4080,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,Z1039,Z1849,(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨Z368,Z1213,(R u42 Z2132 42),Z3317⟩,⟨Z612,(R u26 Z1486 26),Z2394,Z3865⟩,⟨(R u65 Z821 65),Z1635,(R (R Z2699 u114 114) u124 124),Z3978⟩⟩,⟨⟨⟨Z187,Z4101,Z187,Z187⟩,(R u70 Z1086 70),(R u6 Z1920 6),Z2906⟩,⟨Z474,Z1365,(R (R Z2220 u105 105) u123 123),Z3384⟩,⟨(R u70 Z661 70),Z1538,Z2420,Z3913⟩,⟨Z898,(R u50 Z1699 50),(R u50 Z2766 50),Z3998⟩⟩,⟨⟨⟨(R u70 Z275 70),(R Z4132 u48 48),(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1127 7),(R u7 Z1967 7),(R u126 Z3198 126)⟩,⟨Z507,(R u26 Z1386 26),(R (R Z2270 u106 106) u124 124),Z3500⟩,⟨(R u7 Z703 7),Z1569,Z2481,(R Z3933 u124 124)⟩,⟨Z935,Z1757,Z2814,Z4019⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z4063,(R u65 Z26 65),(R u65 Z26 65)⟩,Z999,(R (R Z1824 u52 52) u164 164),Z2847⟩,⟨⟨(R u71 Z312 71),(R Z4166 u124 124),(R u71 Z312 71),(R u71 Z312 71)⟩,Z1190,Z2039,(R (R Z3263 u123 123) u125 125)⟩,⟨Z574,Z1456,(R u42 Z2336 42),Z3743⟩,⟨Z777,(R (R Z1613 u64 64) u160 160),(R (R Z2642 u113 113) u123 123),Z3960⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z4085,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1048,Z1881,Z2886⟩,⟨(R u65 Z396 65),(R (R (R u26 (R Z1291 u25 25) 26) u58 58) u154 154),(R (R (R u42 (R Z2141 u41 41) 42) u58 58) u170 170),Z3321⟩,⟨Z619,(R Z1505 u62 62),(R Z2404 u48 48),Z3872⟩,⟨Z845,Z1639,Z2736,Z3982⟩⟩,⟨⟨⟨(R u6 Z256 6),Z4107,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1095 70),(R u6 Z1925 6),Z2910⟩,⟨Z481,(R Z1373 u123 123),(R u42 Z2225 42),Z3390⟩,⟨(R u70 Z670 70),Z1543,Z2425,Z3919⟩,⟨Z905,(R u50 (R u42 Z1710 42) 50),Z2783,Z4004⟩⟩,⟨⟨⟨(R u70 Z279 70),(R Z4137 u124 124),(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1142 71),(R u7 Z1977 7),(R u126 (R u122 Z3203 122) 126)⟩,⟨Z519,(R u26 Z1390 26),Z2276,Z3517⟩,⟨(R u71 Z717 71),Z1573,Z2485,Z3940⟩,⟨Z945,Z1768,Z2823,(R Z4024 u48 48)⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4068,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1003,Z1833,Z2854⟩,⟨(R u7 (R u6 Z316 6) 7),Z1196,Z2048,Z3298⟩,⟨Z578,(R (R Z1476 u89 89) u125 125),Z2359,Z3756⟩,⟨Z786,Z1618,(R (R Z2646 u113 113) u123 123),Z3967⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z4090,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1057,Z1889,Z2891⟩,⟨Z421,(R (R (R u26 Z1295 26) u58 58) u154 154),(R (R (R Z2191 u41 41) u59 59) u171 171),Z3353⟩,⟨(R Z628 u69 69),(R u126 Z1516 126),Z2411,Z3900⟩,⟨(R u50 (R u26 Z854 26) 50),(R u65 Z1670 65),(R Z2750 u125 125),Z3988⟩⟩,⟨⟨⟨(R u6 Z261 6),Z4112,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u70 Z1102 70),(R u70 Z1941 70),(R u61 (R u57 Z3118 57) 61)⟩,⟨Z490,(R u26 Z1377 26),Z2233,Z3427⟩,⟨(R u70 Z679 70),Z1560,Z2434,(R Z3923 u48 48)⟩,⟨Z919,(R (R Z1744 u106 106) u114 114),(R u126 Z2794 126),Z4008⟩⟩,⟨⟨⟨(R u7 Z287 7),(R Z4143 u48 48),(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1150 71),(R u71 Z1993 71),(R u61 Z3226 61)⟩,⟨Z527,Z1394,(R (R Z2298 u41 41) u173 173),Z3551⟩,⟨(R u71 Z726 71),Z1579,(R (R (R (R u50 (R Z2562 u49 49) 50) u52 52) u58 58) u178 178),Z3944⟩,⟨Z952,Z1777,Z2834,(R Z4029 u124 124)⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z4074 u124 124),(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1032,Z1842,Z2858⟩,⟨(R u71 (R u70 Z342 70) 71),Z1204,Z2059,(R u126 Z3305 126)⟩,⟨(R Z602 u5 5),(R (R Z1480 u89 89) u125 125),(R u126 Z2371 126),Z3817⟩,⟨Z792,Z1623,Z2692,Z3972⟩⟩,⟨⟨⟨Z141,Z4096,Z141,Z141⟩,(R u6 Z1073 6),(R Z1900 u69 69),Z2901⟩,⟨(R u42 (R u26 Z437 26) 42),(R (R (R Z1345 u25 25) u59 59) u155 155),Z2214,Z3376⟩,⟨(R u6 Z648 6),(R Z1528 u90 90),Z2415,Z3906⟩,⟨Z872,Z1693,(R u50 Z2754 50),Z3992⟩⟩,⟨⟨⟨(R u70 Z271 70),Z4127,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1113 7),(R u70 Z1951 70),(R (R u61 Z3129 61) u62 62)⟩,⟨Z501,Z1381,Z2254,Z3470⟩,⟨(R u7 Z691 7),Z1564,Z2470,Z3929⟩,⟨Z928,Z1749,Z2808,Z4014⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z4154,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u71 Z1156 71),(R u71 Z2000 71),Z3246⟩,⟨(R Z551 u140 140),Z1418,Z2317,Z3613⟩,⟨(R u71 Z732 71),Z1586,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178),Z3950⟩,⟨(R (R Z977 u52 52) u148 148),Z1786,Z2838,Z4035⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
