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
private def s2457643 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424565) (lf 286725) (lf 286725)) (node (lf 26940786663461) (lf 138553901154406) (lf 26940786663461) (lf 26940786663461)) (lf 13624729795) (lf 1153045214430691536)) (node (node (lf 1433759) (lf 3441003) (lf 1433759) (lf 1433759)) (lf 7449468971) (lf 129206509461699) (lf 131407411765419)) (node (node (lf 12416458889) (lf 16912523388) (lf 12416458889) (lf 12416458889)) (lf 11437233557518980268054) (lf 48933972369477) (lf 1859763)) (node (node (lf 10805829787) (lf 123156577386536) (lf 10805829787) (lf 10805829787)) (lf 4094074925) (lf 14765744330) (lf 3187075))) (node (node (node (lf 1089541) (lf 3473729) (lf 1089541) (lf 1089541)) (lf 58827026571307) (lf 918844288368394372) (lf 15504007363)) (node (node (lf 3422724115) (lf 3424633) (lf 3422724115) (lf 3422724115)) (lf 3288719401) (lf 7315628109) (lf 139104127639757)) (node (node (lf 10404369013426501148690) (lf 14227767303) (lf 10404369013426501148690) (lf 10404369013426501148690)) (lf 3825655849) (lf 990910679573102740) (lf 1153058410180837560)) (node (node (lf 2885984291) (lf 139650057355316) (lf 2885984291) (lf 2885984291)) (lf 1135011022429913244) (lf 53332555767837) (lf 3244301))) (node (node (node (lf 1630343) (lf 3342667) (lf 1630343) (lf 1630343)) (lf 129205167022243) (lf 15503777987) (lf 13208364209366475784230)) (node (node (lf 10537312403) (lf 3408255) (lf 10537312403) (lf 10537312403)) (lf 3959840787) (lf 7449747535) (lf 16040943791)) (node (node (lf 2214830107) (lf 11274616849) (lf 2214830107) (lf 2214830107)) (lf 16711622825) (lf 15101272277) (lf 139104664527037)) (node (node (lf 29140078370853) (lf 128655343566906) (lf 29140078370853) (lf 29140078370853)) (lf 69823216705567) (lf 139103322218709) (lf 3162391))) (node (node (node (lf 1679517) (lf 3539291) (lf 1679517) (lf 1679517)) (lf 12684992683) (lf 972888033719779464) (lf 598057)) (node (node (lf 1237139) (lf 12482723845) (lf 1237139) (lf 1237139)) (lf 11363464596172608782356) (lf 12396576851988690042896) (lf 17248936145)) (node (node (lf 14832378013) (lf 15435874321) (lf 14832378013) (lf 14832378013)) (lf 102816351084699) (lf 136904298930377) (lf 140754603065534)) (node (node (lf 56628540203047) (lf 136353669906516) (lf 56628540203047) (lf 56628540203047)) (lf 4228325409) (lf 69825498701855) (lf 3227941)))) (node (node (node (node (lf 548899) (lf 3408183) (lf 548899) (lf 548899)) (node (lf 97318121824421) (lf 139653681234026) (lf 97318121824421) (lf 97318121824421)) (lf 1613893) (lf 1153045214162190496)) (node (node (lf 1187857) (lf 3309935) (lf 1187857) (lf 1187857)) (lf 11879702699) (lf 1053955576194228418) (lf 1071986469458493610)) (node (node (lf 972878684649324680) (lf 1187847) (lf 972878684649324680) (lf 972878684649324680)) (lf 101717107859607) (lf 51133264076821) (lf 16712114357)) (node (node (lf 12819095707) (lf 138549740404776) (lf 12819095707) (lf 12819095707)) (lf 8389107741) (lf 14698496154) (lf 3260675))) (node (node (node (lf 565253) (lf 3424579) (lf 565253) (lf 565253)) (lf 58827831861283) (lf 1630279) (lf 1053968771877191842)) (node (node (lf 3422773267) (lf 3539321) (lf 3422773267) (lf 3422773267)) (lf 11879702697) (lf 14832738507) (lf 1135037413930401964)) (node (node (lf 102814874558611) (lf 15033171975) (lf 102814874558611) (lf 102814874558611)) (lf 8120639541) (lf 1769670) (lf 68726792364093)) (node (node (lf 87650737709102135901454371) (lf 119858981978166) (lf 87650737709102135901454371) (lf 87650737709102135901454371)) (lf 4228341815) (lf 68725718556701) (lf 3162383))) (node (node (node (lf 237585) (lf 3244369) (lf 237585) (lf 237585)) (lf 3288703019) (lf 5436416069) (lf 130857387704518)) (node (node (lf 117108525670547) (lf 3539327) (lf 117108525670547) (lf 117108525670547)) (lf 12148170899) (lf 7449862223) (lf 17114718415)) (node (node (lf 2214830101) (lf 12214255633) (lf 2214830101) (lf 2214830101)) (lf 32439015923739) (lf 15101272265) (lf 1153060609204125884)) (node (node (lf 95119098552483) (lf 116561655005256) (lf 95119098552483) (lf 95119098552483)) (lf 105015911309471) (lf 139103053717709) (lf 3162395))) (node (node (node (lf 385041) (lf 3375457) (lf 385041) (lf 385041)) (lf 15906250925) (lf 58829979623499) (lf 59930565173291)) (node (node (lf 10671546515) (lf 14228168788) (lf 10671546515) (lf 10671546515)) (lf 103915996881045) (lf 15101206735) (lf 140753462198480)) (node (node (lf 8117414157133615939732) (lf 16643981329) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 846779546229620890) (lf 1794139) (lf 141304359002361)) (node (node (lf 100616656707747) (lf 126458467762266) (lf 100616656707747) (lf 100616656707747)) (lf 1441185969646010400) (lf 1843297) (lf 3162411)))) (node (node (node (node (lf 1597573) (lf 3391803) (lf 1597573) (lf 1597573)) (lf 101716705222821) (lf 46734412161093) (lf 876643)) (node (node (lf 663569) (lf 3391859) (lf 663569) (lf 663569)) (lf 11745452199) (lf 5436448843) (lf 8389501035)) (node (node (lf 32437673631771) (lf 12080021511) (lf 32437673631771) (lf 32437673631771)) (lf 855785096552530070) (lf 12544200348022960848916) (lf 1135043461982617780)) (node (node (lf 6509830175) (lf 109963242962996) (lf 6509830175) (lf 6509830175)) (lf 103916399665309) (lf 68725987057755) (lf 3449251))) (node (node (node (lf 1613957) (lf 3227975) (lf 1613957) (lf 1613957)) (lf 102816082665643) (lf 12027736546106338197510) (lf 7315677221)) (node (node (lf 10403111059) (lf 3391869) (lf 10403111059) (lf 10403111059)) (lf 3691421747) (lf 15906513101) (lf 69826438324303)) (node (node (lf 120407194820755) (lf 15704342535) (lf 120407194820755) (lf 120407194820755)) (lf 12416639157) (lf 1622166) (lf 1711436585126035516)) (node (node (lf 11476983971) (lf 136351656640566) (lf 11476983971) (lf 11476983971)) (lf 4228309023) (lf 139103322218715) (lf 3293455))) (node (node (node (lf 630829) (lf 3424597) (lf 630829) (lf 630829)) (lf 3288703013) (lf 119310502125765) (lf 1071983720075411622)) (node (node (lf 14295670933) (lf 1089553) (lf 14295670933) (lf 14295670933)) (lf 12550824099) (lf 13893198023) (lf 140203773485263)) (node (node (lf 6241361941) (lf 13422362641) (lf 6241361941) (lf 6241361941)) (lf 11584834534455803985946) (lf 1777865) (lf 69826438225983)) (node (node (lf 774711505958748292) (lf 128656283091016) (lf 774711505958748292) (lf 774711505958748292)) (lf 140200551833775) (lf 9298167940976811344028) (lf 3391773))) (node (node (node (lf 647215) (lf 3514795) (lf 647215) (lf 647215)) (lf 8707709976289488486564) (lf 12175256455500821782594) (lf 13355938164705535475754)) (node (node (lf 14563860629) (lf 15033475168) (lf 14563860629) (lf 14563860629)) (lf 9002839869819446395028) (lf 8265082710607389065360) (lf 140753461969072)) (node (node (lf 4228128799) (lf 17046683665) (lf 4228128799) (lf 4228128799)) (lf 4094124077) (lf 52232909905947) (lf 141304358969569)) (node (node (lf 127005875314855) (lf 139652607492186) (lf 127005875314855) (lf 127005875314855)) (lf 1597507) (lf 53332555800609) (lf 3309867)))) (node (node (node (node (lf 1335443) (lf 3350935) (lf 1335443) (lf 1335443)) (lf 828755251310133384) (lf 97926090784102505085681668) (lf 6913024035)) (node (node (lf 1712273) (lf 3539315) (lf 1712273) (lf 1712273)) (lf 16040452263) (lf 5436448837) (lf 8389500973)) (node (node (lf 50031738740763) (lf 12482723847) (lf 50031738740763) (lf 50031738740763)) (lf 1515577) (lf 134705007206597) (lf 141303956283577)) (node (node (lf 15100813471) (lf 126455917625396) (lf 15100813471) (lf 15100813471)) (lf 139100905971885) (lf 51133398294557) (lf 3383707))) (node (node (node (lf 581639) (lf 3162443) (lf 581639) (lf 581639)) (lf 129205167038635) (lf 127007486189767) (lf 1603340847549022244)) (node (node (lf 46732801122323) (lf 3506557) (lf 46732801122323) (lf 46732801122323)) (lf 3959873587) (lf 8707854109071898132676) (lf 13503516619794991923246)) (node (node (lf 981871590655615122) (lf 16912449543) (lf 981871590655615122) (lf 981871590655615122)) (lf 16711622839) (lf 66526426865737) (lf 141304224719037)) (node (node (lf 8338730055520019054755) (lf 116560715481146) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 34638576148527) (lf 121510733455517) (lf 3227925))) (node (node (node (lf 1679505) (lf 3359067) (lf 1679505) (lf 1679505)) (lf 7315234853) (lf 114912455598217) (lf 8121016361)) (node (node (lf 30238650327059) (lf 12080021509) (lf 30238650327059) (lf 30238650327059)) (lf 31339638579221) (lf 1712209) (lf 9372022478413690945710)) (node (node (lf 10537361557) (lf 14630469649) (lf 10537361557) (lf 10537361557)) (lf 103916399648923) (lf 15101272277) (lf 1720444884026638398)) (node (node (lf 56627600613411) (lf 119860995244116) (lf 56627600613411) (lf 56627600613411)) (lf 1144019321196298398) (lf 53332690034767) (lf 3359011))) (node (node (node (lf 1695889) (lf 3408231) (lf 1695889) (lf 1695889)) (lf 4228259887) (lf 120410282221763) (lf 130307900334283)) (node (node (lf 14564139159) (lf 15704563818) (lf 14564139159) (lf 14564139159)) (lf 34638307680295) (lf 6107586627) (lf 679987)) (node (node (lf 6375596059) (lf 102265856147496) (lf 6375596059) (lf 6375596059)) (lf 33539064504349) (lf 12765570287955624935450) (lf 17249050849)) (node (node (lf 6715398561535624495238) (lf 138553498501216) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 97322144410151951708749891) (lf 12986944728738332016672) (lf 3260721))))) (node (node (node (node (node (lf 155655) (lf 3506485) (lf 155655) (lf 155655)) (node (lf 3288670247) (lf 139653412798566) (lf 3288670247) (lf 3288670247)) (lf 15235342531) (lf 1013430876934635680)) (node (node (lf 1695903) (lf 3457387) (lf 1695903) (lf 1695903)) (lf 4228243495) (lf 129207314800843) (lf 129207851638955)) (node (node (lf 828750302433935496) (lf 17046683653) (lf 828750302433935496) (lf 828750302433935496)) (lf 11437260579666835849238) (lf 48933972369429) (lf 16376414386)) (node (node (lf 10805829783) (lf 126455112319016) (lf 10805829783) (lf 10805829783)) (lf 4094074909) (lf 14765744282) (lf 3195139))) (node (node (node (lf 73733) (lf 3522881) (lf 73733) (lf 73733)) (lf 58827831877675) (lf 954873085387358340) (lf 15504007331)) (node (node (lf 5570207763) (lf 3449251) (lf 5570207763) (lf 5570207763)) (lf 3288703017) (lf 100344827939109294114947140) (lf 139104127639725)) (node (node (lf 87421711769747) (lf 14228185172) (lf 87421711769747) (lf 87421711769747)) (lf 8120639543) (lf 1098999269854716052) (lf 136905573990584)) (node (node (lf 2886000675) (lf 102266795671606) (lf 2886000675) (lf 2886000675)) (lf 1135011022429847708) (lf 68725987057741) (lf 3260685))) (node (node (node (lf 9740061023700435124228) (lf 3457357) (lf 9740061023700435124228) (lf 9740061023700435124228)) (lf 837765199746654370) (lf 15503843527) (lf 131407143526599)) (node (node (lf 12147925139) (lf 3441023) (lf 12147925139) (lf 12147925139)) (lf 12282405043) (lf 6375989323) (lf 17114718439)) (node (node (lf 1946378261) (lf 11275477032) (lf 1946378261) (lf 1946378261)) (lf 1116994424628740264) (lf 14564368585) (lf 139104127525053)) (node (node (lf 3557105701) (lf 136351925076026) (lf 3557105701) (lf 3557105701)) (lf 69823216672815) (lf 123709890928797) (lf 3211543))) (node (node (node (lf 1679533) (lf 3277149) (lf 1679533) (lf 1679533)) (lf 15906218155) (lf 972891882211819656) (lf 1925227)) (node (node (lf 12282224791) (lf 12483338298) (lf 12282224791) (lf 12282224791)) (lf 11363446580124630417428) (lf 114912858317001) (lf 17248936113)) (node (node (lf 12684861589) (lf 15436226662) (lf 12684861589) (lf 12684861589)) (lf 855787295844221098) (lf 15101272265) (lf 17181958334)) (node (node (lf 88858040197222780681601030) (lf 138552693194836) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 4228259873) (lf 69825364451407) (lf 3211559)))) (node (node (node (node (lf 9518817198302440767492) (lf 3424567) (lf 9518817198302440767492) (lf 9518817198302440767492)) (node (lf 92919941079177) (lf 138555109113976) (lf 92919941079177) (lf 92919941079177)) (lf 4899512387) (lf 9445746396616225063072)) (node (node (lf 139273) (lf 3342703) (lf 139273) (lf 139273)) (lf 11879702695) (lf 1053962173398221003) (lf 1062978719843958954)) (node (node (lf 972878685320429704) (lf 1187975) (lf 972878685320429704) (lf 972878685320429704)) (lf 105015642841239) (lf 12544200349672429731908) (lf 16980549845)) (node (node (lf 12819095703) (lf 139649252048936) (lf 12819095703) (lf 12819095703)) (lf 68723570810925) (lf 1810525) (lf 3326211))) (node (node (node (lf 1122437) (lf 3490115) (lf 1122437) (lf 1122437)) (lf 10994520702001000833058) (lf 43435608825923) (lf 893027)) (node (node (lf 5570256915) (lf 3187075) (lf 5570256915) (lf 5570256915)) (lf 11879686313) (lf 15906480331) (lf 1957999)) (node (node (lf 120407060603027) (lf 15033491552) (lf 120407060603027) (lf 120407060603027)) (lf 66524279119913) (lf 1769622) (lf 208915598770268)) (node (node (lf 11208532131) (lf 123157516910646) (lf 11208532131) (lf 11208532131)) (lf 4228341791) (lf 105180088500219139439820828) (lf 3211535))) (node (node (node (lf 368657) (lf 3342673) (lf 368657) (lf 368657)) (lf 3020251173) (lf 5973352521) (lf 130857387704486)) (node (node (lf 117110136283283) (lf 1089543) (lf 117110136283283) (lf 117110136283283)) (lf 12550856883) (lf 14027448523) (lf 17114718383)) (node (node (lf 4093911069) (lf 12215001142) (lf 4093911069) (lf 4093911069)) (lf 94902964506261946789871642) (lf 16711950553) (lf 1153060608667254972)) (node (node (lf 99517145063587) (lf 119860189937736) (lf 99517145063587) (lf 99517145063587)) (lf 140200551866551) (lf 139103053717661) (lf 3195163))) (node (node (node (lf 647185) (lf 3408225) (lf 647185) (lf 647185)) (lf 12684992677) (lf 58829174300739) (lf 59930564976683)) (node (node (lf 12282159251) (lf 14630469637) (lf 12282159251) (lf 12282159251)) (lf 6936804533563976614036) (lf 14027432137) (lf 140753462198448)) (node (node (lf 1302559) (lf 16644186232) (lf 1302559) (lf 1302559)) (lf 855786745484361882) (lf 52233044189211) (lf 17249067261)) (node (node (lf 127004935774371) (lf 128657491050586) (lf 127004935774371) (lf 127004935774371)) (lf 1441185969645944864) (lf 53332690051161) (lf 3195179)))) (node (node (node (node (lf 1204359) (lf 3440955) (lf 1204359) (lf 1204359)) (lf 6789194545579406164104) (lf 5167980613) (lf 811075)) (node (node (lf 1187977) (lf 3424627) (lf 1187977) (lf 1187977)) (lf 12819226795) (lf 5167996997) (lf 7315742797)) (node (node (lf 50029859676187) (lf 12080701492) (lf 50029859676187) (lf 50029859676187)) (lf 828762948696850582) (lf 12544200349672429617172) (lf 2039929)) (node (node (lf 6509830173) (lf 116560312827956) (lf 6509830173) (lf 6509830173)) (lf 139100906021045) (lf 53332555816989) (lf 3482023))) (node (node (node (lf 73735) (lf 3260743) (lf 73735) (lf 73735)) (lf 129204361732267) (lf 13490512067) (lf 892997)) (node (node (lf 12013756563) (lf 3416479) (lf 12013756563) (lf 12013756563)) (lf 3959857203) (lf 14832738501) (lf 69826438324271)) (node (node (lf 120409073901723) (lf 15704580202) (lf 120409073901723) (lf 120409073901723)) (lf 136901614297269) (lf 1777753) (lf 1711436585126035516)) (node (node (lf 12013854883) (lf 138550679928886) (lf 12013854883) (lf 12013854883)) (lf 8523341879) (lf 123709890977949) (lf 3326223))) (node (node (node (lf 9887797121271134814212) (lf 3490133) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 4094042157) (lf 110514274869385) (lf 991335)) (node (node (lf 117110136348821) (lf 1187973) (lf 117110136348821) (lf 117110136348821)) (lf 12550824083) (lf 16040714443) (lf 140203773485231)) (node (node (lf 6241624093) (lf 13422960712) (lf 6241624093) (lf 6241624093)) (lf 11584825526706189451290) (lf 2040025) (lf 210015244632158)) (node (node (lf 810742502000967812) (lf 136352864600136) (lf 810742502000967812) (lf 810742502000967812)) (lf 140200551833759) (lf 9298167940976811278492) (lf 3522847))) (node (node (node (lf 9961593105864873607174) (lf 3375461) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 1433647) (lf 12175328513094859710530) (lf 13355938164155175485482)) (node (node (lf 12416458903) (lf 15435874309) (lf 12416458903) (lf 12416458903)) (lf 9002857884217955877012) (lf 6107603027) (lf 140753327751344)) (node (node (lf 6375612447) (lf 17046839422) (lf 6375612447) (lf 6375612447)) (lf 4094124061) (lf 50033349713947) (lf 17249067233)) (node (node (lf 127005338427555) (lf 126458870415456) (lf 127005338427555) (lf 127005338427555)) (lf 5033730115) (lf 12986944728738600517712) (lf 3178801)))) (node (node (node (node (lf 1597587) (lf 3375425) (lf 1597587) (lf 1597587)) (lf 828759099802173576) (lf 117111478853827) (lf 7181459523)) (node (node (lf 1204243) (lf 3252619) (lf 1204243) (lf 1204243)) (lf 16040583343) (lf 7315529805) (lf 16980484331)) (node (node (lf 50031738707987) (lf 12483354682) (lf 50031738707987) (lf 50031738707987)) (lf 3825655861) (lf 121510330671253) (lf 141303956054201)) (node (node (lf 15100813469) (lf 128654940913716) (lf 15100813469) (lf 15100813469)) (lf 139100905971869) (lf 68725718605853) (lf 3260681))) (node (node (node (lf 1122439) (lf 3195211) (lf 1122439) (lf 1122439)) (lf 102816082649251) (lf 15503794375) (lf 1892455)) (node (node (lf 46732801187861) (lf 3539325) (lf 46732801187861) (lf 46732801187861)) (lf 3691405347) (lf 1695823) (lf 16040943847)) (node (node (lf 981886983952629915) (lf 16912539772) (lf 981886983952629915) (lf 981886983952629915)) (lf 12416622761) (lf 66526963769417) (lf 141304224653533)) (node (node (lf 1351717) (lf 119859250413626) (lf 1351717) (lf 1351717)) (lf 34638576148511) (lf 139103053766861) (lf 3277077))) (node (node (node (lf 1286277) (lf 3391835) (lf 1286277) (lf 1286277)) (lf 7315365933) (lf 972891882211819716) (lf 6912811049)) (node (node (lf 1252017190627065862) (lf 12080685108) (lf 1252017190627065862) (lf 1252017190627065862)) (lf 33538661834773) (lf 53331750412365) (lf 17248936173)) (node (node (lf 12684861595) (lf 14630920282) (lf 12684861595) (lf 12684861595)) (lf 105015911276715) (lf 136903762026697) (lf 1720444884026638398)) (node (node (lf 56628540153895) (lf 123159530176596) (lf 56628540153895) (lf 56628540153895)) (lf 1144019321196232862) (lf 69825498701915) (lf 3424547))) (node (node (node (lf 1302663) (lf 3424615) (lf 1302663) (lf 1302663)) (lf 7449485359) (lf 129206375243971) (lf 130307900334251)) (node (node (lf 14563942549) (lf 16643981317) (lf 14563942549) (lf 14563942549)) (lf 93694038668630720082395158) (lf 6107586579) (lf 203416228479026)) (node (node (lf 6375596055) (lf 109962437656616) (lf 6375596055) (lf 6375596055)) (lf 68723570860085) (lf 12765561280206010400794) (lf 17249018081)) (node (node (lf 8486285992611741450374) (lf 139653010145376) (lf 8486285992611741450374) (lf 8486285992611741450374)) (lf 13356277955) (lf 12986944727638820388896) (lf 3309873))))) (node (node (node (node (node (lf 286727) (lf 3522869) (lf 286727) (lf 286727)) (node (lf 3288670245) (lf 136355146301546) (lf 3288670245) (lf 3288670245)) (lf 15235375299) (lf 1153045214430691488)) (node (node (lf 1695919) (lf 3539307) (lf 1695919) (lf 1695919)) (lf 7449468967) (lf 129207314768067) (lf 1071986469458690250)) (node (node (lf 972865490509791368) (lf 17046741118) (lf 972865490509791368) (lf 972865490509791368)) (lf 11437260579116744491030) (lf 51132995625029) (lf 16980582645)) (node (node (lf 12819112095) (lf 128654135607336) (lf 12819112095) (lf 12819112095)) (lf 8389107765) (lf 120960977551514) (lf 3219847))) (node (node (node (lf 172037) (lf 3547567) (lf 172037) (lf 172037)) (lf 58827026554915) (lf 954875284410613892) (lf 15772442819)) (node (node (lf 1812127763) (lf 3473785) (lf 1812127763) (lf 1812127763)) (lf 11215841098488869093392) (lf 14027432139) (lf 16980484301)) (node (node (lf 102815008792731) (lf 14630469639) (lf 102815008792731) (lf 102815008792731)) (lf 66524279136297) (lf 1098997070629994644) (lf 140754200232120)) (node (node (lf 3422904355) (lf 109963377180726) (lf 3422904355) (lf 3422904355)) (lf 1135011022027194524) (lf 68725987057693) (lf 3293453))) (node (node (node (lf 13490266249) (lf 3178833) (lf 13490266249) (lf 13490266249)) (lf 1053937981860438178) (lf 8486430125394151096454) (lf 131407143526567)) (node (node (lf 14295408787) (lf 3473791) (lf 14295408787) (lf 14295408787)) (lf 12550840499) (lf 7449731147) (lf 16040911055)) (node (node (lf 4093878299) (lf 12080021521) (lf 4093878299) (lf 4093878299)) (lf 1531963) (lf 16711885013) (lf 1153060609204256988)) (node (node (lf 3557138469) (lf 138550948364346) (lf 3557138469) (lf 3557138469)) (lf 69823216672799) (lf 139103322218701) (lf 3227927))) (node (node (node (lf 918828892453732484) (lf 3318163) (lf 918828892453732484) (lf 918828892453732484)) (lf 11879686309) (lf 972891882211803272) (lf 61030211084363)) (node (node (lf 1302679) (lf 13422862408) (lf 1302679) (lf 1302679)) (lf 11363464594523139899412) (lf 14027448525) (lf 17248919761)) (node (node (lf 14832345237) (lf 15704342545) (lf 14832345237) (lf 14832345237)) (lf 855787295844221082) (lf 16711950553) (lf 140754603065534)) (node (node (lf 88859811084653856798556166) (lf 139652204838996) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 11806195463340117327904) (lf 69825364451359) (lf 3227943)))) (node (node (node (node (lf 1204357) (lf 3522871) (lf 1204357) (lf 1204357)) (node (lf 101716705222823) (lf 139654620758136) (lf 101716705222823) (lf 101716705222823)) (lf 46734412128323) (lf 1859683)) (node (node (lf 270353) (lf 3482023) (lf 270353) (lf 270353)) (lf 12819243183) (lf 1053962173398212802) (lf 1071985919098699946)) (node (node (lf 972878685320413320) (lf 11274616839) (lf 972878685320413320) (lf 972878685320413320)) (lf 105015642742935) (lf 12544200349672429731860) (lf 16980549813)) (node (node (lf 855771900802187414) (lf 100067638165556) (lf 855771900802187414) (lf 855771900802187414)) (lf 68723570810909) (lf 53332555817045) (lf 3350935))) (node (node (node (lf 1220741) (lf 3178821) (lf 1220741) (lf 1220741)) (lf 10994736874783114616866) (lf 12027628456416746422278) (lf 811045)) (node (node (lf 10134659219) (lf 3219847) (lf 10134659219) (lf 10134659219)) (lf 797232803100295312) (lf 14027432133) (lf 69826438324327)) (node (node (lf 120409073885339) (lf 15435874311) (lf 120409073885339) (lf 120409073885339)) (lf 8120639529) (lf 14497136790) (lf 208915598770236)) (node (node (lf 11476967587) (lf 126456051843126) (lf 11476967587) (lf 11476967587)) (lf 8523341883) (lf 123709890978005) (lf 3244303))) (node (node (node (lf 630801) (lf 3375445) (lf 630801) (lf 630801)) (lf 4094009387) (lf 99135164195684672269221896) (lf 127008761233574)) (node (node (lf 12147990677) (lf 1106053) (lf 12147990677) (lf 12147990677)) (lf 12282388643) (lf 14027448519) (lf 140203773485287)) (node (node (lf 6241394717) (lf 12482723857) (lf 6241394717) (lf 6241394717)) (lf 11584834534455804051498) (lf 1843417) (lf 1139544861982818492)) (node (node (lf 99517413499043) (lf 123158724870216) (lf 99517413499043) (lf 99517413499043)) (lf 140200551866543) (lf 9298167940976811344076) (lf 3244315))) (node (node (node (lf 385055) (lf 3440993) (lf 385055) (lf 385055)) (lf 15906218149) (lf 58829979639883) (lf 61030076801067)) (node (node (lf 12282224791) (lf 14630821978) (lf 12282224791) (lf 12282224791)) (lf 9002857885867424759972) (lf 15101206733) (lf 130857723101360)) (node (node (lf 2214846491) (lf 16912449553) (lf 2214846491) (lf 2214846491)) (lf 1548349) (lf 51133398278171) (lf 141304359002337)) (node (node (lf 100617059377319) (lf 136354072559706) (lf 100617059377319) (lf 100617059377319)) (lf 1441185969377509408) (lf 53332690051105) (lf 3244331)))) (node (node (node (node (lf 1335431) (lf 3473723) (lf 1335431) (lf 1335431)) (lf 828759099802173604) (lf 5704851525) (lf 811043)) (node (node (lf 1319057) (lf 3473779) (lf 1319057) (lf 1319057)) (lf 16040452267) (lf 6241755211) (lf 7315742765)) (node (node (lf 32437539397651) (lf 12214255623) (lf 32437539397651) (lf 32437539397651)) (lf 855785096552431766) (lf 121510599237829) (lf 206716306915384)) (node (node (lf 10625756950164884652048) (lf 119858847760436) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 139100906021037) (lf 51133398294605) (lf 3514795))) (node (node (node (lf 188423) (lf 3342663) (lf 188423) (lf 188423)) (lf 102815948431523) (lf 127007083520195) (lf 892965)) (node (node (lf 801725406134829203) (lf 3441021) (lf 801725406134829203) (lf 801725406134829203)) (lf 3557187619) (lf 15906480325) (lf 69826438291535)) (node (node (lf 120409073868947) (lf 16643981319) (lf 120409073868947) (lf 120409073868947)) (lf 12416639145) (lf 53332287332425) (lf 141304224719085)) (node (node (lf 15235080355) (lf 139650191573046) (lf 15235080355) (lf 15235080355)) (lf 8523341871) (lf 121510733455565) (lf 3178773))) (node (node (node (lf 1286289) (lf 3178841) (lf 1286289) (lf 1286289)) (lf 7315267629) (lf 119311039013063) (lf 843849)) (node (node (lf 7822230220957683957892) (lf 11274616837) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 6863008549520194945170) (lf 16040714439) (lf 140203773452495)) (node (node (lf 85837127663781805736280084) (lf 14227767313) (lf 85837127663781805736280084) (lf 85837127663781805736280084)) (lf 11584834533905444192282) (lf 123709622493385) (lf 210015244632126)) (node (node (lf 1368103) (lf 138551887888456) (lf 1368103) (lf 1368103)) (lf 860289795624386718) (lf 9298154428528259072156) (lf 3178785))) (node (node (node (lf 1302673) (lf 3391845) (lf 1302673) (lf 1302673)) (lf 3288719403) (lf 120410416455883) (lf 131407546245323)) (node (node (lf 12416376969) (lf 15436128358) (lf 12416376969) (lf 12416376969)) (lf 9002857885867424645268) (lf 5704933443) (lf 811091)) (node (node (lf 2080595991) (lf 98967321215016) (lf 2080595991) (lf 2080595991)) (lf 8389107771) (lf 12765570287955625001034) (lf 17249050873)) (node (node (lf 127005875298467) (lf 128657893703776) (lf 127005875298467) (lf 127005875298467)) (lf 5033746499) (lf 12986944728738600517664) (lf 3211569)))) (node (node (node (node (lf 1597603) (lf 3408193) (lf 1597603) (lf 1597603)) (lf 828759099802157192) (lf 117111747289283) (lf 7181459491)) (node (node (lf 1543675923) (lf 3375481) (lf 1543675923) (lf 1543675923)) (lf 8781505959783715651750) (lf 6241755205) (lf 15906726093)) (node (node (lf 10404224882845128286226) (lf 13422362631) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 31339772813353) (lf 134705007206549) (lf 140754200461528)) (node (node (lf 1008894837821505680) (lf 136351522422836) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 851282596235411612) (lf 53332555767885) (lf 3178765))) (node (node (node (lf 1237127) (lf 3244363) (lf 1237127) (lf 1237127)) (lf 129204361715875) (lf 13893165251) (lf 7449927779)) (node (node (lf 10182836931262867980292) (lf 3359103) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3691405331) (lf 5436465227) (lf 17114718443)) (node (node (lf 981886983818403986) (lf 17046683655) (lf 981886983818403986) (lf 981886983818403986)) (lf 136901614280873) (lf 1549291054346960968) (lf 141304224522429)) (node (node (lf 29139809902627) (lf 123157785346106) (lf 29139809902627) (lf 29139809902627)) (lf 69823216705591) (lf 139103053766813) (lf 3293461))) (node (node (node (lf 1417349) (lf 3440987) (lf 1417349) (lf 1417349)) (lf 11879686315) (lf 7969930299079227113608) (lf 991305)) (node (node (lf 10671546515) (lf 12214255621) (lf 10671546515) (lf 10671546515)) (lf 29140480991253) (lf 53331750412361) (lf 16040960209)) (node (node (lf 14832345243) (lf 15033171985) (lf 14832345243) (lf 14832345243)) (lf 105015911276699) (lf 14564368585) (lf 141304358887615)) (node (node (lf 30239724199971) (lf 126458065109076) (lf 30239724199971) (lf 30239724199971)) (lf 1144019320927797406) (lf 53332690034719) (lf 3522851))) (node (node (node (lf 1433735) (lf 3359083) (lf 1433735) (lf 1433735)) (lf 3154468903) (lf 129207314784459) (lf 130307900137643)) (node (node (lf 12416360585) (lf 16644087928) (lf 12416360585) (lf 12416360585)) (lf 11437260579666835947558) (lf 1744981) (lf 2007267)) (node (node (lf 6375858207) (lf 116559507521576) (lf 6375858207) (lf 6375858207)) (lf 68723570860077) (lf 12765570287405265141786) (lf 1157564759124410592)) (node (node (lf 8486322024707295297670) (lf 128658296356966) (lf 8486322024707295297670) (lf 8486322024707295297670)) (lf 13624713411) (lf 123709890961617) (lf 3375413))))) (node (node (node (node (node (lf 286739) (lf 3359031) (lf 286739) (lf 286739)) (node (lf 89462576903014139050622984) (lf 138554169589866) (lf 89462576903014139050622984) (lf 89462576903014139050622984)) (lf 1017924579749298371) (lf 1153045214430625952)) (node (node (lf 927837191354318982) (lf 3285391) (lf 927837191354318982) (lf 927837191354318982)) (lf 7449600047) (lf 981897982156300482) (lf 1071986469458690218)) (node (node (lf 972878685320429716) (lf 139271) (lf 972878685320429716) (lf 972878685320429716)) (lf 105015777091735) (lf 51132995624981) (lf 16712114389)) (node (node (lf 10671579287) (lf 136350717116456) (lf 10671579287) (lf 10671579287)) (lf 8389107757) (lf 120960977551514) (lf 3227907))) (node (node (node (lf 303109) (lf 3391811) (lf 303109) (lf 303109)) (lf 58827831894059) (lf 954875284611965060) (lf 15772442787)) (node (node (lf 5570224147) (lf 3506553) (lf 5570224147) (lf 5570224147)) (lf 11879702701) (lf 13758980293) (lf 16980484269)) (node (node (lf 120407194837147) (lf 14630838362) (lf 120407194837147) (lf 120407194837147)) (lf 3825639465) (lf 1098999269653250196) (lf 2072701)) (node (node (lf 6644129827) (lf 116560447045686) (lf 6644129827) (lf 6644129827)) (lf 1564735) (lf 68725718556749) (lf 3326221))) (node (node (node (lf 7379454313395251101828) (lf 3211601) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 1417261) (lf 1646665) (lf 127008828350631)) (node (node (lf 99516339626131) (lf 3506559) (lf 99516339626131) (lf 99516339626131)) (lf 12148170915) (lf 6375989319) (lf 16040911023)) (node (node (lf 6241361947) (lf 12080783412) (lf 6241361947) (lf 6241361947)) (lf 33539064422427) (lf 1777877) (lf 1153060609204256956)) (node (node (lf 88253503491431971867082756) (lf 139650460008506) (lf 88253503491431971867082756) (lf 88253503491431971867082756)) (lf 105015911309487) (lf 139103322218653) (lf 3277079))) (node (node (node (lf 253969) (lf 3342687) (lf 253969) (lf 253969)) (lf 12685025453) (lf 1663051) (lf 61030211084331)) (node (node (lf 1499287) (lf 14227767301) (lf 1499287) (lf 1499287)) (lf 11363464596172608667668) (lf 14027448521) (lf 17248919729)) (node (node (lf 14832607389) (lf 15704662122) (lf 14832607389) (lf 14832607389)) (lf 855787295844155546) (lf 16711885001) (lf 17114710206)) (node (node (lf 96218610196643) (lf 123159932829786) (lf 96218610196643) (lf 96218610196643)) (lf 1441185969646010416) (lf 12913153249393756454942) (lf 3457321)))) (node (node (node (node (lf 1335429) (lf 3359035) (lf 1335429) (lf 1335429)) (node (lf 101716168335497) (lf 139654889193596) (lf 101716168335497) (lf 101716168335497)) (lf 5704818755) (lf 843875)) (node (node (lf 401425) (lf 3359091) (lf 401425) (lf 401425)) (lf 16040468655) (lf 1679437) (lf 1941613)) (node (node (lf 1269787) (lf 11275395112) (lf 1269787) (lf 1269787)) (lf 855785096552530086) (lf 12544182333624451366932) (lf 16443416757)) (node (node (lf 1318945) (lf 102266661453876) (lf 1318945) (lf 1318945)) (lf 103916399665325) (lf 53332555817037) (lf 3416479))) (node (node (node (lf 1351813) (lf 3211591) (lf 1351813) (lf 1351813)) (lf 10994736881380318609451) (lf 12027736546106405347334) (lf 7315677253)) (node (node (lf 10403094675) (lf 3375485) (lf 10403094675) (lf 10403094675)) (lf 1466419) (lf 14832771277) (lf 61030076833871)) (node (node (lf 102815008776339) (lf 15436144742) (lf 102815008776339) (lf 102815008776339)) (lf 101717107974313) (lf 14497136790) (lf 208915598639164)) (node (node (lf 15235063971) (lf 128655075131446) (lf 15235063971) (lf 15235063971)) (lf 4228309039) (lf 123709890977997) (lf 3260687))) (node (node (node (lf 368669) (lf 3391829) (lf 368669) (lf 368669)) (lf 7315234859) (lf 114912455614661) (lf 130857387475110)) (node (node (lf 14295474325) (lf 139269) (lf 14295474325) (lf 14295474325)) (lf 12282388627) (lf 16040730831) (lf 131407411994799)) (node (node (lf 4093878293) (lf 12483436602) (lf 4093878293) (lf 4093878293)) (lf 11584834534455804051482) (lf 16711885001) (lf 2089087)) (node (node (lf 99517413531813) (lf 126457259802696) (lf 99517413531813) (lf 99517413531813)) (lf 140200551866527) (lf 8265136760400524181660) (lf 3277083))) (node (node (node (lf 647199) (lf 3490145) (lf 647199) (lf 647199)) (lf 15906349229) (lf 58829979607107) (lf 13355938164705535475786)) (node (node (lf 12416376981) (lf 15033171973) (lf 12416376981) (lf 12416376981)) (lf 9002857885867424759956) (lf 15101206729) (lf 1153052362329948336)) (node (node (lf 2214846487) (lf 16912621692) (lf 2214846487) (lf 2214846487)) (lf 4094124085) (lf 51133398212635) (lf 17249067257)) (node (node (lf 127005338443943) (lf 138553095848026) (lf 127005338443943) (lf 127005338443943)) (lf 1441184869865881632) (lf 53332690018337) (lf 3260715)))) (node (node (node (node (lf 1597575) (lf 3522875) (lf 1597575) (lf 1597575)) (lf 792726454291169416) (lf 5704884293) (lf 7181492323)) (node (node (lf 1450129) (lf 3506547) (lf 1450129) (lf 1450129)) (lf 12819226791) (lf 7315497035) (lf 8389501005)) (node (node (lf 50031738724379) (lf 12214919222) (lf 50031738724379) (lf 50031738724379)) (lf 855784546461073558) (lf 134705007239381) (lf 141303956283609)) (node (node (lf 123705863954589) (lf 123157382692916) (lf 123705863954589) (lf 123705863954589)) (lf 139100906021021) (lf 68725718605909) (lf 3547567))) (node (node (node (lf 319495) (lf 3457353) (lf 319495) (lf 319495)) (lf 129204227498147) (lf 13893181639) (lf 7315431461)) (node (node (lf 1220629) (lf 3473789) (lf 1220629) (lf 1220629)) (lf 3557187603) (lf 15906611405) (lf 69826438291503)) (node (node (lf 837756402579759250) (lf 16644104312) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297257) (lf 66526963769429) (lf 141304224719069)) (node (node (lf 12013887651) (lf 109963645616186) (lf 12013887651) (lf 12013887651)) (lf 8523341855) (lf 139103053766869) (lf 3195157))) (node (node (node (lf 1417361) (lf 3227993) (lf 1417361) (lf 1417361)) (lf 4094009381) (lf 119311039013061) (lf 843817)) (node (node (lf 1237015) (lf 11275378728) (lf 1237015) (lf 1237015)) (lf 1482805) (lf 1071971074416656582) (lf 140203773452463)) (node (node (lf 10805813403) (lf 14228267092) (lf 10805813403) (lf 10805813403)) (lf 105016045559979) (lf 136904298930389) (lf 210015244501054)) (node (node (lf 30239321546787) (lf 139651399532616) (lf 30239321546787) (lf 30239321546787)) (lf 1144019321196298414) (lf 9298167940976408625308) (lf 3211553))) (node (node (node (lf 1433745) (lf 3424613) (lf 1433745) (lf 1433745)) (lf 3288719399) (lf 129206509478091) (lf 131407546245291)) (node (node (lf 14563860617) (lf 15704342533) (lf 14563860617) (lf 14563860617)) (lf 1499191) (lf 5704933395) (lf 811059)) (node (node (lf 4228112411) (lf 100066832859176) (lf 4228112411) (lf 4228112411)) (lf 33539064504365) (lf 12765570287955625000986) (lf 141304224751841)) (node (node (lf 127005875364007) (lf 136354475212896) (lf 127005875364007) (lf 127005875364007)) (lf 6644392003) (lf 12986944728738600452128) (lf 3244337)))) (node (node (node (node (lf 873787397950718084) (lf 3440961) (lf 873787397950718084) (lf 873787397950718084)) (lf 1400875) (lf 117111747322053) (lf 15772475619)) (node (node (lf 1812111379) (lf 3408249) (lf 1812111379) (lf 1812111379)) (lf 1450033) (lf 7315497029) (lf 15906726061)) (node (node (lf 10404368998033204142098) (lf 13422878792) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 66524279136309) (lf 1098999269854716100) (lf 140754200461496)) (node (node (lf 1335331) (lf 138550545711156) (lf 1335331) (lf 1335331)) (lf 1135011022429913260) (lf 68725987057749) (lf 3195149))) (node (node (node (lf 1368199) (lf 3260747) (lf 1368199) (lf 1368199)) (lf 129205167055019) (lf 127007486173379) (lf 7449927719)) (node (node (lf 10182981046450943836164) (lf 3383707) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 3959840803) (lf 6376005711) (lf 16040943823)) (node (node (lf 1286173) (lf 17046757502) (lf 1286173) (lf 1286173)) (lf 16711622837) (lf 1549304248486494280) (lf 139104664527069)) (node (node (lf 3557072931) (lf 126456320278586) (lf 3557072931) (lf 3557072931)) (lf 69823216705583) (lf 123709890928845) (lf 3326229))) (node (node (node (lf 1417373) (lf 3490139) (lf 1417373) (lf 1417373)) (lf 11611234469) (lf 936859236700815496) (lf 991273)) (node (node (lf 12282159251) (lf 12214902838) (lf 12282159251) (lf 12282159251)) (lf 11363464596172608782372) (lf 53331750395977) (lf 16040960177)) (node (node (lf 10805813397) (lf 15033573472) (lf 10805813397) (lf 10805813397)) (lf 105015911211163) (lf 16711885013) (lf 17181958382)) (node (node (lf 56628540137507) (lf 128657088397396) (lf 56628540137507) (lf 56628540137507)) (lf 4228358177) (lf 69825498701903) (lf 3178789))) (node (node (node (lf 1695879) (lf 3391851) (lf 1695879) (lf 1695879)) (lf 4228243499) (lf 120410416439491) (lf 131407411962027)) (node (node (lf 14564139157) (lf 16912449541) (lf 14564139157) (lf 14564139157)) (lf 11437260579666835947542) (lf 51133264076883) (lf 2007219)) (node (node (lf 86441664369572614550798358) (lf 119858042454056) (lf 86441664369572614550798358) (lf 86441664369572614550798358)) (lf 68723570860061) (lf 121510733373595) (lf 3162371)) (node (node (lf 1384489) (lf 136354877866086) (lf 1384489) (lf 1384489)) (lf 15235326147) (lf 141302345474265) (lf 3391797))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x56409b807500c9 0x2632508c02d015e 0xbb4509c3230652 0xcb44bb4a158632) (w 0x28660688524942f 0x1932323c647062d 0x287621d8a1b83e2 0x1a1250fc0e70a59)) (q (w 0x22d2510c3ff07fa 0x1eac0394a238f22 0x1e0c45687aa944b 0x784513c00b00e6) (w 0x11fc2034a2983be 0x28b620a89cc9457 0x1cb2517c43b0a51 0xef43aa4a31870a))) (q (q (w 0x286e3808a1a9467 0x160251ac70b0e99 0x1a840324a378906 0x22ac42246a18d46) (w 0x1da43af4a399072 0x28f645f88069477 0x14c3bf88ab0f39 0x189c00f4a3f8016)) (q (w 0x12143454a418c4a 0x1dfc0054a438c4a 0x14c3c2879e8eff 0x6e23cfc7ab0f0b) (w 0x15442964a45852e 0x9bc2558064948f 0x7a524c6870d1a 0x1a82525c2d105a6)))) (q (q (q (w 0x16ec0324a4d872e 0x294630f8702949f 0x294e3c787ff05c1 0x276a52ac5330a51) (w 0x12dc3424a2d945a 0x296609a858294af 0x143252dc3cf0ecd 0x22cc44f4a5d816e)) (q (w 0x29863b5875e94bf 0x12ac3a24a638d92 0x299e308867294cb 0x1d7a534c623003d) (w 0xa6c0434a6b8ede 0x29be45f887c94db 0x28c43378a71915e 0x19ba539c6110d22))) (q (q (w 0x1c0a53ac6110d22 0x1aec3464a778e12 0x29ee120868c94f3 0x20b2536c4d514d9) (w 0x8aa416c8391156 0x15142954a7d84ea 0x29962548a6494ff 0x2a06159837b05bd)) (q (w 0x1f3c3f7c8870fdd 0x2a163bd871c9507 0x13cc4734a878a96 0x297e52f87fe9513) (w 0x14b2545c6c30de1 0x13cc2874a8d8a86 0x20c644d8830951f 0x2a32548c8a31185))))) (q (q (q (q (w 0x941714a8d8876 0x2a561598a93804e 0xd34407c799101d 0x1f9644d87e4952f) (w 0x2a6616782cd003d 0x1cba2abc5570e39 0x22fc45e4a9b8b22 0x1c8a54fc89d153b)) (q (w 0x213a550c709067a 0x21c44014aa39166 0x1e544294aa590a6 0xb0c19783128f2b) (w 0x2a9e54f871490a7 0x2aa63c7889f0e29 0x1e5c4024aab909e 0x2ab62428588900b))) (q (q (w 0x1ffa557c36f0699 0x1c52554c2e31552 0x1822558c799113a 0x2ad62a48ab389de) (w 0x1ff255bc5db0ead 0x153c38e4ab9947a 0x2af62a2871c9577 0x945474abf8e0e)) (q (w 0x15143904a8f8052 0x2b0e2a287229583 0x22cc4584ac58e0e 0x14c2564c89f158f) (w 0x167c2894acb8882 0x2b3e2418588959b 0x1cba3c9c7930fcd 0x1c2438f47e786ea)))) (q (q (q (w 0xe4c1b24ad18666 0x1e6445e875695a7 0x156c3914ad58ffa 0x1f2e45687ca95af) (w 0x1eae039811f0f56 0x1d5256cc2c506c9 0x1c7256dc7570992 0x1c2438e4add8e0a)) (q (w 0x2284451881e95bf 0x1f2645587c895c3 0x2b8e1ee829306d1 0x206a572c7911141) (w 0x1902573c807117e 0x10ec29746418d5a 0x2a46548875495d3 0x21d2575c6a700c9))) (q (q (w 0x152429548759166 0x1ffe45987fe95db 0x2072260c4c10ea5 0x1e444364aef8ffe) (w 0x2bce14b808695e3 0x2bd63a98a9d10d1 0x1922429c1f110a5 0x7c43254af78876)) (q (w 0x2b5e3838ad695f3 0x200257dca2310a1 0x1a945754a239446 0x2bfe511872e95fb) (w 0x1c8a580c5330e39 0x1ad43a94b03866e 0x2c1e3808686960b 0x1eca584c37b069d)))))) (q (q (q (q (q (w 0x219c3c6c0730f1a 0xa40128acc8f67 0x2b3621d846290cf 0x2aa2260c4bf0981) (w 0x2aa601380250562 0xcfc585c5530e45 0x1c8a587c709161b 0xecc3ab4b118a66)) (q (w 0x2c561c28a9a9627 0x154c58bc0d70a55 0x1af45354b1991f6 0x2c763848b0a9637) (w 0x22ba58fc5530a55 0x2c8e3958b21953a 0x1c7a592c61f0c91 0x1d52593c709067e))) (q (q (w 0x1a4447b4b298766 0x2cb6361864a9657 0x2942597c1f50625 0x1b143244b31858a) (w 0x20de44688369667 0x86259ac1e90625 0xc8c38a4b3783ce 0x2cee27784629673)) (q (w 0x2bae0b084b715d5 0x1bc259ec4390c91 0x293a59fc6c909ce 0x11542984a4f8b7a) (w 0x16f409b44558a56 0x16242c085310162 0x195432b897a9683 0x273c33089829687)))) (q (q (q (w 0x19844724b439686 0x2d1e3308952968b 0x1bca5a4c66113ad 0x15c02c80990d52) (w 0x257c2a586089697 0x1bc25a6c0950132 0x12cc2124b4f8d8e 0x193436381f896a3)) (q (w 0x2d4e00e84410c92 0x12dc03285c70d51 0x2cce2218b3296ab 0x2d5e36381f30c95) (w 0x28ca5acc1f10435 0x1cbc4578799117a 0x27fc35d8a048f33 0x2bf25adc60f0c22))) (q (q (w 0x1c2c3a487470b96 0xe8402f839e96bb 0xff42538424873f 0x20e645588388743) (w 0x46c2378469147d 0x8a42bb8575022e 0x21944444b5f8446 0x2d8603986b90f62)) (q (w 0x1d543ab84c90bc2 0x117e22f895296c7 0x2d2a5b2c3850e5d 0x1a443954b4b812e) (w 0x1dfe3c0877e96cf 0x254a3c0c58112b5 0x2da64b5865d0ac6 0x254a5b5cb4b0e2e))))) (q (q (q (q (w 0x1b0c3be4b6d8cba 0x2d2c32989630dda 0x2dac04c80970e26 0x2dae02c80570d52) (w 0x2dac4b587170de5 0x25c02c80570d52 0x176c3c04b6b8132 0x2dbe34786f28f03)) (q (w 0x2dc604c80970de5 0x2dc23cec79d00a5 0x1ce65b587390e82 0x2a2a3a0c363129d) (w 0x2dce04c80970ed6 0x87c1d383ad0e81 0x1a3c35586710eaa 0x26404b86f30de2))) (q (q (w 0x252a3a0c8bd10fa 0x1aac3aa83b3143a 0x22f43a087350dda 0x1bfc37e8099012e) (w 0x2ac45b989730c22 0x197432f89531286 0x1c144b5832912ce 0xb7a39ac70d128e)) (q (w 0xca43a0c2b306de 0x22f6329896290fb 0x1c144b587390e6a 0xfa239ac53316d6) (w 0x159c4a9473986de 0x6441d883ec9563 0x2dd63568b2896d7 0x19cc338849708e1)))) (q (q (q (w 0x2dde15882fe892f 0x2dcc5bcc6a90dd9 0x25c02c80570d86 0x1e7c0394b738132) (w 0x1e0a5bdc1930f3f 0x2a444054783915a 0x1dd43794a9185fa 0x2dfe348872c96fb)) (q (w 0x2e0616382c9003d 0x2e0e27a84f7147d 0xf9a5c2c65f12d5 0xcdc10e4b878402) (w 0xbfa5c4c0970126 0x1e5c4114b8b8572 0x208e46483e90f2f 0x1a3c3488b7d12dd))) (q (q (w 0x1d125bec099012e 0x1dac3a34b8d8ed6 0x2e461d68ab6971f 0x1d225c9c4890b11) (w 0x198422f4b958b62 0x193222fc0990126 0x7d43284b9783ea 0x2e6e19e871e9733)) (q (w 0x2d625cec36d0e99 0x2e7e04b8093066e 0x1bb25d0cab905fd 0x10542854ba38d56) (w 0x2e9e2328952974b 0xb9a5d4c1c305c5 0xdb43974bab8386 0x2bc657888a0975b))))))) (q (q (q (q (q (q (w 0x29a25d7c6c31179 0x29a648588d30c42 0x2ec600c801b0c51 0x2dc639b873f16e1) (w 0x14325d9c61f0d09 0x1e542854aab9556 0x228c43d4bb5918e 0x202a5dbc8c310f7)) (q (w 0x153c391480b9146 0x10ec2a784629773 0x118a5ddc0990126 0x10ec04c80930aa2) (w 0x1974329895312c6 0x25c3ba86f0977b 0x1cec3764bbf8132 0x2f0604c80970de2))) (q (q (w 0xdaa5e1c65312d5 0x1c2c55e467f8cfe 0x2f1e0688342978b 0x252c07385470215) (w 0x25404983190646 0x2f2e15882de9793 0x42a5e6c1c305bd 0x25404980e70672)) (q (w 0x2f46563886a979f 0x2e9a5e9c5f50e5e 0x2e9e04c80930cba 0x1cac5eacb210ea5) (w 0x1cba5ecc6ab17af 0x3440864bdb9642 0xc7c4a3854717bb 0x2f7e04a80930632)))) (q (q (q (w 0x2f8645d880505bd 0x2b025f1c72f0386 0x1af45a54ac18e0e 0x2d2e04c80970de2) (w 0x227c3c788b116c9 0x2f9e1bd872e97cb 0x24c19f855f17b9 0xce43914bdd812a)) (q (w 0x25ac5d7876697d3 0x29c43384baf8ede 0x6c09a8b9297d7 0x1a0c5d6836897db) (w 0x234c52081350b12 0x1c044b7858b1216 0x2fbe44f878f1162 0x22c45f78b6712cd))) (q (q (w 0x25bc2c5889f0f1e 0x14a421d88bc97df 0x1c54299853b12a6 0x29ac4b5832317de) (w 0x2ebc1e5894b0eba 0x1c544b54bef92be 0x2dc29285330abe 0x1e4444f880105c2)) (q (w 0x1cbc45888b50f1e 0x16241c2831b07fa 0x292c162835d128e 0x175c5f78703055e) (w 0x242c02c805511a6 0x2ebc1e5894b0b16 0x174a3c7c77312de 0x16402a878f0ee6))))) (q (q (q (q (w 0x1e46438886e8f1f 0x173a437c65512c5 0x2fbe02a80590a8e 0x1d523d6c7ad00e5) (w 0x2d345b44bf1875a 0x2d365f785e90bfe 0x90a5b4c7790c11 0x1aac3aa4bef9496)) (q (w 0x2fd60f5864a97e7 0x1a4437686bb12cd 0x2fde04c80970d1e 0x2b364a98acd12c5) (w 0x2d34049865d0ca6 0x18243bd896b0132 0x25402a80590ba6 0x1dd45fcc099169a))) (q (q (w 0x1a6c36c8bc097f7 0x25c379807700f2 0x2fec38e4bfd8132 0x2fe65a68bf90e16) (w 0x25aa16ac2d50e05 0x1d7a5fdcbf9117a 0x30063b58bff8d86 0x110421d8421174d)) (q (w 0x234c02c8bfb0a52 0x2e9e5fc896b169a 0x2e9c2e78b690ba9 0x25402a8059169a) (w 0x242c54c45d58132 0x2cc09b4a9991a6 0x2d3603a80550167 0x252a5b4cbaf0ec5)))) (q (q (q (w 0x28bc4a94ba78766 0x2db25d7c5330a76 0x2dcc30f86490876 0x2dce32989630d86) (w 0x2fe600d80b11725 0x1bba5fdc0d70a61 0x25c39f87350d76 0x190c5e047358132)) (q (w 0x1c0c39b87348e7f 0x22f42208a990e7e 0x2f0607385310a56 0x1aec34381b70485) (w 0x2d342c484890d36 0x1cfc5b887031496 0x242c03c80590882 0x175403b805711a6))) (q (q (w 0x12140db8bee8e7f 0x2d3638186850d0e 0x203239fc73f1179 0x1cd445e480d904a) (w 0x38452047358e6e 0x1d544b386ab169a 0x228445188c316ea 0x2ff439d83230e2a)) (q (w 0x15c469890b12c6 0x16dc4ab853700ee 0x14a42988ba70e6a 0x16c44af894b0e7e) (w 0x1cd65b989730baa 0x253c3318bed14d1 0x75415c8b630ca2 0xc0c17f86ab050a)))))) (q (q (q (q (q (w 0x22fc46188070eaa 0x1c54450889d1146 0x2424044807900b2 0x2e9c39a83230c76) (w 0x252c39f853101ae 0x14dc5b989731782 0x16c44af85b712ae 0x202c17f40898baa)) (q (w 0x2fdc3954735916a 0x162c44f88b31162 0x24265d787148e7f 0x17542d6895f0e7e) (w 0xbfc37c8ba4969b 0x22cc45f884f100e 0x14e438a889f113a 0x35c21d83b312a6))) (q (q (w 0x175c2ff852b0a52 0xc8c45e8b4d12ae 0x25bc02a80590b16 0x201e4a58b7312e6) (w 0x22cc4588b6f0e55 0x18242998715113e 0x15402c858b0bae 0x25bc04c8097012a)) (q (w 0x1a444b3484f900e 0x25c34786ef0d76 0x24244af4b4d8132 0x22842ea884f0b5a) (w 0x2d3439588b51146 0x213e4b7858b100e 0x175c450c54d0c11 0x25402a805917be)))) (q (q (q (w 0x201e403894b0132 0x201e403884f1179 0x1cfe4b7873f1179 0x14cc427c0e70a55) (w 0x22f439f8714917b 0x17fc427473f900e 0x228604c80951142 0x175a484c543145d)) (q (w 0x201c39f88a11792 0x22602a80590112 0x11045348a990e05 0x201e32b89428e7f) (w 0x1cfc3918963066e 0x2e4a39fc5450e0e 0x1cfa450ca410806 0x151453f852901d6))) (q (q (w 0x25ac02a80590bae 0x152c5e7473f8112 0x1cfe044896b0e7e 0xac45b2831b0e69) (w 0x175c3bd86088e6b 0x26404a805500b2 0xbfa54cc08912d6 0x25aa5a6c3e915ce)) (q (w 0x2d8e54c808917ba 0x1c72450c8a10e05 0x1e3e044896b0f1e 0x1e3c36cc6d90dd9) (w 0x29a452081370d52 0x16407087031142 0x154469890b00f2 0x25c03b807500ae))))) (q (q (q (q (w 0x2a6438385290132 0x1754044896b0a56 0x25cc1d987348f1f 0x10042c4835d16d2) (w 0x14a4469890b1496 0x17544a5852b01ae 0xea439a45d58b16 0x251c3c785d5129e)) (q (w 0x162c29580d716c6 0x175639f894b12de 0x1642a2854b0bad 0x1754044896b00aa) (w 0x2244b58add0bab 0x2244b585d50eea 0x226044896b0aa6 0x1c722eac8a310ed))) (q (q (w 0xb2c381473f8eea 0x214645188508f1f 0x2e0243bc6bb0c91 0x1b62450c8d31216) (w 0x22d439846d98d52 0x292e15982de9483 0x2a6601680310a4d 0x2d8e016816315f9)) (q (w 0x1ea25b4c3fd0911 0x18444fe47a99156 0x62c2984b6f8c1e 0x2dce1e9876296e3) (w 0x268a5c0c5450a45 0x1c725d3c2b30562 0x2f063b78baf8aa6 0x99c1ce4bc98e0a)))) (q (q (q (w 0x2f761a0871e979f 0x1c145d74bdf8e0a 0x14d42798ba497df 0xb4018852497ef) (w 0x300e3b7871c97fb 0x301615486cb0de1 0x301e36583cd0ec1 0x1bea579c03f15e5)) (q (w 0xea417e48919122 0xc84605c2b91813 0x303e25884f0981b 0xe72608c3751381) (w 0x192609c06100c6 0x19260ac5c50b8e 0x29b260bc5cb0b92 0x188c5cb4c198792))) (q (q (w 0x1cbc0a585f4972f 0x52e45a886d0b4a 0xf5e1ec808107ad 0x1921ecc18b14fd) (w 0x1604137815b14ca 0x16dc3a4886d8b06 0x306e0fa831694cb 0x307615c83bd069d)) (q (w 0x292260fc1f1061d 0x29261b5836302b6 0x101a610c65313b9 0x1ab43a94c238902) (w 0x309e2a78724984b 0x22c645988b10e59 0x74a614c5910e55 0x56406a4c2b835a)))))))) (q (q (q (q (q (q (q (w 0x2dc17040d5815e 0x30be1b68362985b 0x30c613c827705f9 0xd8a619c43b1649) (w 0x1e0c0054b07960e 0x1bac25886f08f07 0x30d62c889d88963 0x1e9602988650f49)) (q (w 0x1d5a61bc15105c1 0x30ee1e28c398bc2 0x30f6143828505f9 0x30fe2d2838d0e5d) (w 0x1ca620c2630489 0x1c343a347a98f52 0x311611c83629887 0x311e34e869f00c9))) (q (q (w 0x2bae3a38aeb0e91 0x86a458c8b1113d 0x19744e44c49808a 0x3136104864a9897) (w 0x200243fc8b310fd 0x313e16f88019146 0x1c52628c0450219 0x1c52629c8b515ca)) (q (w 0x223444148b19162 0x315602284629107 0x133e37584cf0de5 0xe9262bc5650e49) (w 0x59c2eb8c5980c6 0x31761658c1e98b7 0x317e0e581cf0489 0x2da21d0c0310741)))) (q (q (q (w 0xb406a4b69894e 0x74601781d081ab 0x109a0e9c02f03a5 0xc421044278062) (w 0x109601884248843 0x7f20fdc03f03f5 0x2540ce41fd807e 0x7e601f81f8833b)) (q (w 0x29f2536c04114d9 0x25c1564a7d8492 0x13c604c84f0855b 0x108a023c03b008d) (w 0x10422244238062 0x2d460188b50888b 0x303a5c0c7071701 0x97c6154c0f8132))) (q (q (w 0x2f601280bc9857 0x10a270c09109c1 0xa420c40238046 0x106601c842e8087) (w 0x10b2217c0390861 0xdc0f140398072 0x79601b81e483c7 0x2fa0e3c027038d)) (q (w 0x2340ca40bf804a 0xa9604782a4832b 0x36a216c61f14f1 0xc7c55440db806a) (w 0x29e63118b568863 0x2b4a554c7091735 0xb3460d4ad3858a 0x2e6e0208c1896af))))) (q (q (q (q (w 0x190260cc341184d 0x25457546418c2e 0x28a601b8a2895d7 0x29ea5a9c01716a5) (w 0x1e1c0054a7b8c4e 0x1e263c4800a8f0f 0x14a005c78b0015 0x1e84029478b8f46)) (q (w 0x14e3d380528f43 0x1ca3d1c7af00e5 0x1f440aa40738f62 0x5fe3e9817e82ab) (w 0x6a23d3c7d90351 0x1f6c0d447af8fba 0x1ec641583f88353 0xfe23e8c82907f1))) (q (q (w 0x210c25143f9904e 0x1f4e44a86fa8947 0x1bea3ecc88f0df5 0x225c37d47db9126) (w 0x1bee44c86fa8fbb 0x217a251c88d0945 0x21c43d8482790e2 0x205e41288168f63)) (q (w 0x1eba0bfc82502fd 0x22fc42c47af904a 0x1e9e45f87a6904b 0x20423ecc8bf0fb1) (w 0x22cc42d48119166 0x55645981549053 0x22421fcc8b307f1 0x228c0d4482b9166)))) (q (q (q (w 0x1f4645187d08353 0x1f023edc8a30fb5 0x22ac3f447c19156 0x1ede45687b68fd3) (w 0x20ea3f5c8ad0fd5 0x226c3dc483b915a 0x1f1644d87c48f73 0x215a3f0c89b0fc1)) (q (w 0x226c3c348439136 0x1e6e443879a8f0f 0x20ca3fcc8870ff1 0x221c41f4833910e) (w 0x1e264438788907f 0x1e8a3c5c8870f15 0x21943de47a3910e 0x1ce43280728f7b))) (q (q (w 0x2a3dfc8190f7d 0x2064029400b9032 0xf601e801e80a7 0x7a03fc07f003d) (w 0xfc00f403b8076 0x106020801e807f 0x7a03dc07b003d 0x242c00f407d80fa)) (q (w 0x215e493801e9033 0x7a42cc91b003d 0x24bc00f485b921e 0x2196489801e90bf) (w 0x7a438c91f003d 0x24fc00f48879266 0x223e49b801e911b 0x7a448c92b003d)))))) (q (q (q (q (q (w 0x245c00f48939276 0x7e491801e912b 0x21a009c013010d 0x5c0434015802a) (w 0x21e4668086802f 0x8e04580330045 0x30aa019c02b008d 0xac01d4047805e)) (q (w 0x206646988188077 0x215a043c8d3010d 0x238c42c485791da 0x216e46b885a90b3) (w 0x219242fc8f510bd 0x2394438486591b6 0x221e47c888690e3 0x223a446c9051119))) (q (q (w 0x23c4448488f91fa 0x224e48088929123 0x7a44ac8df1129 0x18845a9401f91d2) (w 0x226657383e6912f 0x98e34282630d19 0x226e1d4832107cd 0x228e15983271799)) (q (w 0xbc4177826b03a1 0x22b60e18a809157 0x1942459c3391319 0xbd245fc041007e) (w 0x41a466c02f005a 0x97434348ed81a2 0x242e16487029203 0x243e29281650a3d)))) (q (q (q (w 0x244e48785d30a3d 0x1922019c0930065 0x189438149178c42 0x189c16387029237) (w 0xbc01682f0923f 0x249e1de87569247 0x2dfa495cb131345 0x2822497ca0906ea)) (q (w 0xeb43ab49338d22 0x14b2495c92b126f 0x90a49dc041007a 0x1a1249fc68d04c6) (w 0x311c3434ae7988e 0x7cc3284b538482 0xa5414c81b8979b 0x30ae32f898a9837))) (q (q (w 0x31864fd859113e1 0x318e4c0853b12f5 0x2dfa632c691135d 0x22544438b391592) (w 0x115c3764c67911e 0x31a61208a4888af 0x31ae49d84030a59 0x31b64fb859113d9)) (q (w 0xbf2637c2330d11 0xdbc4514c718572 0x25d418f89769147 0xc94195898c98e7) (w 0xca44ba432598e6 0x289263ac32d18e7 0x197c4bc4c778f96 0xeb456a88a298f3))))) (q (q (q (q (w 0x31ee6158a0c95ab 0x31f623987871079 0x27fa63fc65f12e9 0x105c2854c818cae) (w 0x1dfc3ce8c838b3a 0x185405d80b906ee 0x20ac1718a4b0c26 0x32161598aa30ffe)) (q (w 0x249c643c82b1181 0x1f163e287ac9913 0x27da645c3390e3d 0x323e4c08c8d8cbe) (w 0x2782648c2b31055 0x32564be8c938cbe 0x260a64bcabb1321 0x197c4ce4c998cbe))) (q (q (w 0x215a64ec9751937 0x256c00b8013002a 0x24404685f892b7 0x32863dc87a0993f) (w 0x28fa651c69b0e89 0xce43904ca58236 0x280a654c55f194f 0x1e243dd4cab8cae)) (q (w 0xefc3cf4cad817e 0x13342784caf8782 0x32ce46087529963 0x32d630b86ad1056) (w 0x1f3265bc3bd05fd 0x47c05f8cb98f72 0x50404f816d1977 0x32f6170834f07d2)))) (q (q (q (w 0xd3265fc7971191 0x3306409885d16be 0x289a661c7910be5 0x331627d84f90232) (w 0xdde1bb81c105bd 0x1c52663c0e70621 0x137c2f94cc98656 0x33362a3851e9997)) (q (w 0x333e30d84f91055 0x2832668c547109d 0x30ae5078c2b178a 0x334e4b0892d0f3d) (w 0x2b542ed8abd13d9 0x282a66ac70b0cbe 0x30ac66a865f157e 0x25ec48489829857))) (q (q (w 0x2af44c3865d0ca6 0x2af661589890e16 0x326a615c4fb0f0d 0x2af44ba899f178a) (w 0x26045e28c8c957b 0x25da55ecabd13f2 0x36c18c833905fe 0x1e0c2a987c30e42)) (q (w 0x46c08c81a707ee 0x20a41a7834d0aea 0x230440587db1022 0xeb41b787571186) (w 0x176c48688d50566 0x25f42c684f30e0a 0x39c08343f792fe 0xc940c7897b0aa2))))))) (q (q (q (q (q (q (w 0x17d405b84490632 0x143428587150be6 0x231c4288ae50f22 0x261c5c885371186) (w 0x13cc2c685db07ee 0xfde4c4897d12fe 0x1c86279858d1749 0x1dfa5d2c59d1995)) (q (w 0x2b525e2c4f509ee 0x33564f68ccb8bb6 0x1c1466a4cd7975e 0x2ae44514cd599ae) (w 0x335466589ee9573 0x335632f83f69997 0x1e121bbc2b306ed 0x332a66bc5a10b3a))) (q (q (w 0xfde55e83f719aa 0x1c5444f81c31909 0x2fbc506832b0a6e 0x283c4f289f109e6) (w 0x240c49e89711316 0x23221fbcabd07ee 0x2fbc4fc4c85902e 0xfdc4c08c8d07ee)) (q (w 0x46c25e8c7c87ef 0x15dc2ba85f3082e 0x142c30986150c22 0x21443ed88290f22) (w 0x13cc46188c1118e 0x244446c89370b1a 0x21142704c7d8bb6 0x105425e877f108b)))) (q (q (q (w 0x15d42f9840f082e 0x214441487910a16 0x13cc46188c1118e 0x323616082bf0b1a) (w 0x332e28584151321 0x236463e8c8d126d 0x265c4ca85db1222 0x326c3828b011326)) (q (w 0xfdc4d08975133e 0x2a6453243f7957a 0x2af638285b70e8a 0xe72580cc85069d) (w 0x1d14137834500aa 0x2af438285b70e92 0xe76350874680ab 0x228a63ec09f1975))) (q (q (w 0x21b43a24c8d9002 0x32c4294486d8e92 0x1aac2a98abb0dde 0x1d1c13383ad0eaa) (w 0x32344618afd0e0a 0x21b452785bd0b76 0x326e4ab88e90e0a 0xa8405f87b90f59)) (q (w 0xf9c1f4809f0282 0x1eaa658c2e1069e 0x326c4be4cd58502 0x2af44f2405580aa) (w 0x32f202ac05512e6 0x200415983ad06de 0x1e5c46088111186 0x2afc4f14abd9192))))) (q (q (q (q (w 0x1561fb80551937 0x16dc54c894310d9 0x2e145324cbd8e16 0x1c2c2db87451532) (w 0xdbc6584a65997a 0x25f2658c2b3075a 0x299464a4cbd8cbe 0x262432f8a0a94cb)) (q (w 0xb840a1834e992b 0x5c009803e99b3 0x1545328c9499b7 0x9d463b405587ee) (w 0xb841f3809f023e 0xeb41b7834f069a 0x204446188010566 0x299646487971182))) (q (q (w 0xde463bc0bb05c1 0x1fe41524cdd8566 0x1c404f811f0f9e 0x29941f3834f05c2) (w 0x204415983ad06de 0x337446487971182 0xfa2038c8c31002 0x1c23fcc36f0322)) (q (w 0x15a452587f9038a 0xdbc1d6890d1282 0x23243cb88c31002 0x189c11b868680e3) (w 0x2bbe57782e099bf 0x186e27a861b0fb5 0x1d02670c54f08c9 0x2a0c11647419002)))) (q (q (q (w 0x230c49b4a83823e 0x1a1a3a0c1c30e82 0x2e42874ce38c3e 0x2e466a4ce5882a) (w 0x3374170834f069a 0x17842ef87ff1022 0x1c543aa8757113e 0x14dc1d6836f00e2)) (q (w 0x15a44a0890d130e 0x81452540718566 0xeb41b783e7040b 0x230c40088c90f2e) (w 0x33a629b871499cf 0xd32675c4c10be5 0x33b6408834f19aa 0x36a677c84f1361))) (q (q (w 0x1f1617f8c3d0f8a 0x25a43e28ced1011 0x337417080b9126a 0x2941a74ced8566) (w 0x28f440782ff0f8a 0x24d44b48ced0ffa 0x70c0384ced8566 0x11542784cf197de)) (q (w 0x1624073848f0996 0x1bbc3d489b10f3a 0x1c5447d893519da 0x2342f7829f0546) (w 0xf9c08781410502 0x20741a7834d07d2 0x20143ff880f1152 0x17846788a4b0ffa)))))) (q (q (q (q (q (w 0x1d5435587410bbe 0x15a45f7807119ce 0xa8e15983ad06de 0x43c34d86a51725) (w 0x14c41a784410886 0x1ff44ff80e7101e 0x228c32b8ced1362 0xdbc3aa82a30cbe)) (q (w 0x15a467382b3075a 0x1c43a085df0bc2 0x1034285407197de 0x2e455542a389ea) (w 0x105c289440d89ee 0x1ea4512879d19ae 0x33c6140879e8e83 0x160a679c5510a51))) (q (q (w 0x18445024cf5821e 0x7d42218cda99ef 0x33ee2a88ae899f3 0x25ea67ec32700e1) (w 0x39c67d497b8cba 0x33f463a898699ff 0x26d2038cbef00e2 0x2fbc5064cfd8752)) (q (w 0xfdc038898b0cbe 0x70c43e407180aa 0x1c541fbc89f0ffe 0x2c5c17f4d018a6e) (w 0x26ca682c8091a07 0x154c2958d0501ce 0xeb44518d078ffe 0x26241598d011416)))) (q (q (q (w 0x90a680c989064e 0x13dc3c14d098362 0x34045074d0b89ea 0x65202ac05500e2) (w 0x1c60a087a90faa 0xfa40bc82810992 0xd3c1a687550eae 0x1ffc4078a9d103a)) (q (w 0xdbc1d682b30ffa 0x257449488a3064e 0x1544fd87d59302 0x1e74151878280ab) (w 0x1c143308c969a03 0x267c4ba8c7f133a 0x3404512405580aa 0x177c6754c978f52))) (q (q (w 0x22b2680cc9719d7 0x343e45a8d0d9002 0x344e2cf8d1197ce 0x25a40de80b91a01) (w 0x33741bb82e1126a 0xacc1bd8ce91496 0x22bc54e8ae51002 0x214443388b90f22)) (q (w 0x34062cf8be7116a 0x345627b80b90a19 0xb9428681bd1a15 0x1f2c68a811f0176) (w 0xcac49a8969144a 0xacc1bd88671a02 0x2f9c45a880110a2 0x2e408f4d018b3e))))) (q (q (q (q (w 0x345e1598cdd05c2 0x1f2c68b831d19dd 0x14dc49a8969144a 0x15a41bd8d010a66) (w 0x167c5f388b51002 0x261c6398ce89a03 0x2f9c45a8ae51a02 0x31ce2ef85e10b3e)) (q (w 0x186c07389150f0d 0x154c1168d050a56 0x6f43e687cf0fde 0xacc52583771a2e) (w 0x1d5414088010ad2 0x214468a87570bc2 0x34662a9884e9a03 0x340268dc0bb05c9))) (q (q (w 0x6846854d01864e 0x47c05d82e50a1a 0x24343d18a250f9e 0x219c68a8d011282) (w 0x20044288ac70ad2 0xd34140834f116a 0x1d541bd82b3101e 0x2a743ab85df0bc2)) (q (w 0x34062cf8be7115e 0x1fbc68ec66d0459 0x6f428187cf0fb6 0x292c1bb82e11a2e) (w 0x347e14088010566 0x347c690c3190e49 0x14cc45a856906f6 0x1f3c6908d169a3f)))) (q (q (q (w 0x347c4a0890d0f46 0x177c6398d010a66 0x1d543ab82810bc2 0x203c54e834f069a) (w 0x2f9c45a88af1002 0x15a4159837b0b3e 0x203c68b834e98e7 0xacc45a88af1002)) (q (w 0x2a5e54b87fc9a03 0x1e7468fc377049e 0x2f9c39685a70b52 0x1e8c3d487cf1a02) (w 0x1e72680c2b306f6 0xd3c2d38d170f92 0x204466e837717ce 0x230c4608801158e))) (q (q (w 0xdec6808adb1a43 0x2e41724d018566 0x8b402781c1023e 0xd3c1a681a70cda) (w 0x22bc40087db101e 0x3402027c2b3116a 0x23bc4948569064e 0x204a0e0c98112ba)) (q (w 0xa041a68d019a1a 0x1d52691c2b306f6 0xacc1bd8d231a42 0x704193895d11de) (w 0xd3a0e0c9810ad2 0xacc1bd81791a02 0x1d5c68688c29a03 0x26040e083271a02))))))))) (q (q (q (q (q (q (q (q (w 0x70602a83ad18e6 0x262c639c3271a25 0x70602a81c113f6 0x1e2c04f87cf023d) (w 0x3406159837705c2 0x422686c65f12d1 0x34644d34d1381ce 0x19a6334822c9a43)) (q (w 0x27fa692c4dd0bf1 0x1c1c6544d278d5a 0x168c2f08d009953 0x2f9c61f834f0eae) (w 0x2b1c3ff8811153a 0xacc1bd889f113a 0x34ae17b8d209a53 0x347a650cca1017d))) (q (q (w 0x34041a74d1f8566 0x230c46088011022 0x1e145128d230eaa 0x2f9c39685a31a3e) (w 0x177c2f082b306f6 0x2b1c2a98d049a5b 0x239c2b482b31a5a 0x3402697c92112aa)) (q (w 0x2f9c1a781750b46 0x202c563881105fe 0x1d5c46188c11002 0x15a4159837b1a5e) (w 0x3362680c95511ce 0x22d44578801101e 0x269c6808cd9987e 0xc9c159837b1a56)))) (q (q (q (w 0x24d2695cc931a03 0x17ac6948d2d0e2a 0x1ee405f4d2997ce 0x27c2f08cba9a5f) (w 0x2a74170834f0eae 0x22d44578801101e 0x10c621888dc9977 0x2f9c69485eb11f6)) (q (w 0x1e8404f8d2e9a53 0x204454982e1069e 0x1d5c46188c11002 0x168c68f8d0d1a52) (w 0xacc1bd8be70e5a 0xdec6688cbb0ad2 0x336265dc5690566 0xd3a66cc2b306f6))) (q (q (w 0xbfc08f88091022 0xc01a89150f9e 0x33641598d2d0f16 0x1cb468f8be70b46) (w 0x2372001c5e106f6 0x2c6658c8a931742 0x2e0468280b714a5 0x2c6400189490a8a)) (q (w 0x1c4c159837b19a2 0x3282001cbe70b16 0x27c2918533193e 0x2a4c170834f016e) (w 0x231c40088110f22 0xc3ab88c31182 0x1cb42c585a31a3e 0x3364159837b17ce))))) (q (q (q (q (w 0x32ec68780038e0e 0x294e695856919b2 0x2b0458cccd11361 0x327e00a888e9743) (w 0xc6418e832b1741 0x33c2529cd2b14a6 0x292c1a6875504b2 0x22743ff8811153a)) (q (w 0x261a5d0c2b3113e 0x17ac5d08715157e 0xdec5f3872d0b46 0x336448688d51282) (w 0x33525d0c5df0bc2 0xd3c1a68755013e 0x20044078a9d05c2 0x177c5d088b5115e))) (q (q (w 0x2504159837b0bc2 0x8b25d0ccd9121a 0x1f3c08f8b7f00da 0x168c3d2878b0fe2) (w 0xd3412581a1013e 0x292c1708be7069e 0x23044008ac71022 0x33645d087571186)) (q (w 0x23544a082b306f6 0x32ee66883249743 0xc6465d8ac1130d 0x33c600a885a9583) (w 0x294c4be8ac11741 0x7042b48055075a 0x16ac3c5886294a7 0xb8440088128b57)))) (q (q (q (w 0x16ac0a38151069e 0x2f9c39684a11a3e 0x1eaa431c2b306f6 0x50c04f8d2302f2) (w 0xd3c3aa875715b6 0x20044078a9d05c2 0xdec43188b5115e 0x257447789290566)) (q (w 0x294c4c083ad064e 0x1eae0e0856900aa 0x1c1c2af8ca719f9 0x262c32f8a0d13ca) (w 0x47a431c1c10f56 0x26d2529c175014a 0x1f3c52982ff1952 0x1cb412785a30f16))) (q (q (w 0x22ec1a7834d17ce 0x1ff44028a3d101e 0x336432f8a0d115a 0xacc02a837b10c6) (w 0x25c448189fb0ad2 0x7043d589e51316 0x26d46548a0c90c7 0x218c481c31d0656)) (q (w 0x7043d5898b13ca 0x2f9c59087568383 0x4323d5c5910bb6 0x34b43ab486382c2) (w 0x1ff44028a9d1176 0x23ac4928959115a 0x1541d68cd90f56 0x15ac5f34ac18382)))))) (q (q (q (q (q (w 0x2a7445d834f0eae 0x22b43fe8805101e 0xdec56089e7075a 0x2b060e082b300aa) (w 0x26044bf83ad0f55 0x70402a8ac11743 0x30d62cf8c349583 0x1545d083271581)) (q (w 0x31cc4fd4ac18382 0x262c6308d109743 0x262c5d089e51206 0x70602a81c11582) (w 0xefc51286970f09 0x251448888d90782 0x1adc61989989207 0x1e144cd8991144a))) (q (q (w 0x236434b86910cc2 0x178435589451222 0xdfc48187550eae 0x1cbc3958ceb06fa) (w 0x229c5638a9d0f22 0x33a429b889f113a 0x1f9a481c9970b3e 0x544324ac18b3e)) (q (w 0x2e864a38013002e 0x3412560cac1132d 0x34642a9898d0572 0xeb45608ac71867) (w 0x240e4ba8903133a 0x2672560c4a509e1 0xc844c64c739a32 0x240c4ba8c73194f)))) (q (q (q (w 0x1a64396490398fe 0x31fe0e08c9c98e7 0x31fa654c2b9196d 0x26844818993157e) (w 0xd3202ac1c100aa 0x7061be872d049e 0xcac38a8a5f19b9 0x227c3ff82049207)) (q (w 0x2a9468a42059992 0x28943e5811f1a2e 0xd3c1508205126a 0xacc1b7832707ce) (w 0x204c2ef85e10ad2 0x338c2444205903e 0x10042688551088a 0x14ac298873b0b76))) (q (q (w 0x43c07385830b12 0xd341a78a0b043e 0x204c10283791206 0x81664686ab0566) (w 0x1cee2fd8af11991 0x814048808d12d2 0x15445e83ad0eaa 0x325a102c9371926)) (q (w 0xd340d0824b0502 0x1ffc408887d19ba 0x103438a889f1546 0xeb43aa8c7506de) (w 0x250415985e10bbe 0x24dc29b890d11aa 0x816102898712fa 0x3322481c7ff1751))))) (q (q (q (q (w 0x33b21fbc53707ee 0xef418e8a3306de 0x17842b483f71362 0x2745d44a5f8bbe) (w 0x1ffc51e87c505fe 0x297e52f8c9295e3 0x103444e8a3d0f89 0xc9438a83bd1466)) (q (w 0x261c4be89770a6e 0x177c52f8941121a 0x81449b82b30bc2 0x297e1b7834e840b) (w 0x203c40d832707d1 0x43c1d6836f069e 0x17b42c582b30b06 0x31fe25087849753))) (q (q (w 0x9341408cd71449 0x1c52646c355069e 0x204c5728c9398ea 0x17841d68755191a) (w 0x23544a085eb0bbe 0x25f42c1810f121a 0x162c1598ba9130e 0x30de1bc8c369753)) (q (w 0x8161028ba9126d 0x25fc4ec83f713d9 0x81610289370bb6 0xd3405c817919a9) (w 0xfde15982e1069e 0x28d2102c205191d 0x129c1b680650d4e 0x147c4088c1d019e)))) (q (q (q (w 0x151c44f89770a46 0x250c65d871519a2 0x2ea63858a990cbe 0x244046873b1281) (w 0x16040878ba88e77 0x32de2db8ba98b06 0x26cc51e83bd1a05 0x33246688547113a)) (q (w 0xacc65b89890656 0xef45788a32996f 0x33244d4889f113a 0x24944bf8cd10656) (w 0x176c159873b196e 0x30da39dc5df0bc2 0x162c5d44af18566 0x227c05b89029753))) (q (q (w 0x151c1958cc90a46 0xacc3858ba912fe 0x1cee39d858b0bb6 0x20ac1aa866d0d71) (w 0x29c05281db1112 0x1f1417f82fd00e6 0x28f41de8a33187a 0x227c44e89b31022)) (q (w 0x26241958cc919a2 0xacc39d893912da 0x19b62ef85e1040a 0xdb424486a11469) (w 0x129c170808300ea 0x564057813707fa 0x148c2c18581016e 0x1c2c2db8a990a3e))))))) (q (q (q (q (q (q (w 0x15c57e8a348e77 0x203c1a78a1106da 0x1ff408784a702b2 0x160c2c0851f0a46) (w 0xd142db873b1532 0x27a2481c70b0566 0xeb448189cb1212 0xbf2195c32b0cb2)) (q (w 0xef451989038c7e 0x1ff44bb8983147a 0x318c39d8cd11212 0xd14195897f1976) (w 0x14ec29985db0566 0x284632c8a008657 0xcac4c489d51212 0xcae102866d0a76))) (q (q (w 0x151c39d87ff1a09 0x176c4f68b19063a 0x19b64c38a0b075a 0x81415983450656) (w 0xcae2338684840b 0x24da39dc441122d 0x45c2bb4205840a 0x30de31387029753)) (q (w 0x2af2102c205191d 0x15a427e8cd1064a 0x318e1938abc864b 0xc9427e8569130e) (w 0x1ef43fd4325840a 0x9d415280bf0f7b 0xb8412881170236 0x21f41a7834d07ce)))) (q (q (q (w 0xacc63a83ad06de 0x230440888c31002 0x197c4bf88c90f2e 0xc96102832509fa) (w 0x261a5d4c5931751 0x19b265bc32515aa 0xacc1a28cb7064a 0x19b61678702864b)) (q (w 0x197c4be85371925 0x261a649c8c315ca 0x8141928c9319ce 0xc946498987064e) (w 0x2f9a102cc8f040a 0xc962cf8ce91592 0x15410287270ef9 0x323e2688488840b))) (q (q (w 0x324e102877500a9 0x28f4408881b1961 0xc7417f8d051a0e 0x29fc06b8cd11366) (w 0x1d5c56d85e10a8a 0x25b449c84fd0566 0x15a41d68c9318c6 0x8b2658c20509fa)) (q (w 0x1ed43f4877f199e 0x1c1c5f44cb7817e 0x20944344be98abe 0x46c1508cb690d3) (w 0xd3c1f381bd022e 0x292c1708377069a 0x232440088110f2e 0xc9c3ab88c31182))))) (q (q (q (q (w 0x27bc2ed83ad06de 0x32c4649893911fe 0x28ba150c2b309fa 0xce45dc43778a9e) (w 0x341440883f691ff 0x33744d98a651466 0x177c6838d190aa6 0xc9c56a85db0bc2)) (q (w 0x25b44f183ad06de 0x15415087751272 0x2622150c2050566 0xa8402a82050eea) (w 0x42c0af819c8543 0x9c1724a658212 0x2b1c6824ad5804a 0x1eac63187569927))) (q (q (w 0xd3a631c4fd075a 0x200440782e118fa 0x336400188b5115e 0x176c2f083ad064e) (w 0x81415984fd18c6 0xb82001c2a106f6 0x34644a44c639446 0x288e5118be698fb)) (q (w 0x342c08f81bd1a35 0x1fc43e7804f09ee 0x2b5403987a3144a 0xa041a788b51002) (w 0xacc457880f069a 0x1e8e68c8914809f 0xde01a8037060a 0x24563d58d0113b1)))) (q (q (q (w 0x13c047889b18f9 0x2b6c3aa8179006e 0x2a743cb834f0eae 0x22bc45d880b101e) (w 0x24542cf8be7116a 0xacc00183ad0f56 0xe150837b040a 0x13f455e83191585)) (q (w 0x206c1f440378e0e 0xbfc39a8a3d0bda 0x35c66889770636 0x1eac01b875714fe) (w 0xdec10282b3075a 0x25da01bc0030542 0x1f2c68b831b1a32 0x1d540bc8281144a))) (q (q (w 0xd3c1a6875715b6 0x203c54e83ad0f56 0x2f9c45a88af1002 0x243401b897d0b3e) (w 0xa841bd80031282 0xb82001c2050566 0x69c33440379002 0xe00187d4809f)) (q (w 0x280a0d3c5470a45 0x27406d42058c1e 0x19a62a1851e8543 0x142a3d5c00318f5) (w 0x1dd43d547d589e6 0x1eae0018055141e 0x22fa44dc58b0a45 0x1c0c5108687036e)))))) (q (q (q (q (q (w 0x195c50186bb0c3e 0x157c44d851f018a 0x2794383858b120a 0x24bc34789fb0b3e) (w 0x201445d8be70e5a 0x197c506837b115a 0x2f442fb489b9316 0x1eac193889a915b)) (q (w 0x26523d5c0031316 0x1eac64e489b8bb6 0xff42538420922b 0x213a55ec51f125f) (w 0x32345554ac38aa2 0x1f1427b809d014a 0x2b5629b82b905fe 0x24525cec58b1739))) (q (q (w 0x1eac02a899f0eea 0x16941bf872e80ab 0x2f46330897486ff 0x329c6194c7d9322) (w 0x29fc07787229867 0x264c38385451702 0x30ca077c58b0b3e 0x3bc3f38ac71a32)) (q (w 0x265c02a8915075a 0x1563d589a112ea 0x142a077c549145d 0xde468d47ab8b2a) (w 0x185c41549158566 0x323630887d89867 0x1d5264ec5610e39 0x1ecc2f34ca7990e)))) (q (q (q (w 0x1c143bb871c8bcf 0x1e543ee47778aca 0x46c08b80be8f67 0x32de40b88ba9963) (w 0x32ee45788250ae9 0x33260bc82811449 0x33560d0824b0459 0x336617085090e29)) (q (w 0x1d4a671c4f30aed 0x1aec3254ce78bc6 0x34062f18b0499db 0x341e00a80170079) (w 0x118249fc701127d 0xa0c1804d0f808a 0x2a94286430185fe 0xad44154aa585c2))) (q (q (w 0xe2c6394d118c2a 0x21de30f88768717 0x16240b384a900c9 0x4c4484c738b06) (w 0x10a68bc95f002a 0x1bdc16f40438926 0xc041d887a89a37 0xa4c6204d1f85fe)) (q (w 0x8aa620cad906d2 0xdaa691c27d0346 0xda2694c36504c2 0x195c4c54d2b82ba) (w 0x13bc3054d2d9406 0x34c640686fa8c17 0xe6c0324d3385fe 0x6143b14d358732))))) (q (q (q (q (w 0x236c16288589a6f 0xd045a2885a9a73 0x6740c085829a77 0x34fe3ec88ae9a7b) (w 0x28fa69cc7e71a71 0x1caa51fc417081e 0x1b240434d41958e 0x225416188da9a87)) (q (w 0x351e34d86849a8b 0x43408481830339 0x352e2b2871c9a93 0x342a98d3b0e45) (w 0x34ee37f8011001e 0x341a0865710b5 0x10ec42f8011001e 0x34ec2a784610e46))) (q (q (w 0xac008800f001a 0x344a69dc6ff0062 0x1dfa689c02d0056 0x352230ac6130c2a) (w 0x353602d802d0056 0x1f7e5e287df038d 0xe9c1de87631209 0xb0c46f82c511c6)) (q (w 0x350e3658d429a9f 0x3546361865310bd 0x3469d888f0ebe 0x216a6a9c011001e) (w 0x75414f82130406 0x202c3cb8c7107ce 0xc8c49588c31192 0x237c471802b005e)))) (q (q (q (w 0x3c0068d3b111e 0x176c47842138022 0x149c2db85c110ae 0xb4008800f001a) (w 0x294a6aac6ff0062 0x1e1464b87cb0b2a 0x2940a08249144a 0xf9c0bc82810346)) (q (w 0x2b6c63882ff07d2 0x1e5c60e834d0eaa 0x2a8c4088a9d147a 0x1c5444f889d1152) (w 0xabc46888cb0042 0x3469d888f0646 0x2d320a0c011001e 0x434084818f01ae))) (q (q (w 0x23a40a08533169b 0xe8c10983231aaa 0xdb46a78d53120a 0xb0c46688e311be) (w 0x16c016802b058a 0x223c15786ff00ba 0x44007800d1a76 0xb40158b4c8283)) (q (w 0x35c0c781028427 0x28f43cb82ff07d2 0x14cc38a889d1152 0xb401583b30426) (w 0x3469d888f055e 0x325a466c011001e 0xa040bc83f70ad6 0xf9c05c81a104a2)))))))) (q (q (q (q (q (q (q (w 0xd3c3aa875715b6 0xb8416f8cdd069a 0x1ffc4088a9d0f2e 0x227c44e88a91546) (w 0x234446580210e2a 0x34ec4478329055e 0xeb4008800f001a 0x2d342998d12969b)) (q (w 0x233444a82cb11c6 0x3469d888f0652 0x237a466c011001e 0x1d8c68983a70426) (w 0x350c3af4c97855e 0x34dc0ce4d4381ca 0x325c2a68d430206 0xca402d802d0056))) (q (q (w 0x23344828d3b111e 0x34008814110ca 0xf3c3b148cd801e 0x301c5318087192f) (w 0x1aac57b88f49a6f 0x19743aa8b7510e2 0x223c380889d153a 0x44007800d1a76)) (q (w 0x10ec47a4b758766 0x14e4329887108c2 0x24145ba87150a66 0x1a6c46f88f91a6e) (w 0x224c42c87470596 0x23341b6838506de 0x1bfc018802b0652 0x34ec447814110ca)))) (q (q (q (w 0x2336008800f001a 0x1d7a47cc4ef08c9 0x35544494b758d92 0x2b1c54e872f0eae) (w 0xeb438a889f113a 0x2ff4299832906de 0xc401685270b16 0x3469d888f0dfe)) (q (w 0x2c4a69bc011001e 0x237c5b288931aaa 0x22741658ac7153a 0x34dc38a8859113e) (w 0x162c5fe85330652 0x1bfc018802d0a4e 0x3c0068d3b111e 0x354c4828d378022))) (q (q (w 0x50443288cd003e 0x506008800f001a 0x223a466c65d11c9 0x3c0068d3b0e2a) (w 0x18bc2854d438022 0x216a6a7caa31056 0x353c3954d538cbe 0x14e44724d4f958e)) (q (w 0x149423288e91aaf 0xc4016802b0a66 0x3469d888f0dfe 0x223a6acc011001e) (w 0x3c0068d3b1aa2 0x2ca446f4d518022 0x2a745f888590596 0x354448286ab113a))))) (q (q (q (q (w 0x3546008800f001a 0x14dc43884ef11e1 0x356429288e90cba 0xb46a88d430a66) (w 0x34ec44786ff0062 0xc64008800f001a 0x2bdc43841418282 0x1c04329865d11ea)) (q (w 0x3c0068d3b111e 0xbf20a0c1410022 0x75446f8d518766 0x23d446b864b15f2) (w 0xabc38086530cbe 0x3c0068d3b111e 0x14cc0824d5b8022 0x63c06b802d0056))) (q (q (w 0x357e5f287149abb 0x2ff429385330b16 0x238c1948325003e 0xb416182cb10ca) (w 0x34ec44786ff0062 0x1dac449877311e2 0x504006800f0022 0x224c5b28d389ac3)) (q (w 0x3400780110ed6 0x2a6400f4d398282 0x3c006858b0b3e 0x358e37f8a998022) (w 0x34e26b2c23f0d0d 0x443b588931ac6 0x1dcc478800d001e 0x149400f4d398282)))) (q (q (q (w 0x350c67485331ac7 0x23c437f8031005a 0x358446f83230ee6 0x3469d888f0282) (w 0x34e26a1c011001e 0x34e66a1889f158e 0xb429985371ac5 0x34ec44786ff0062)) (q (w 0x350e008800f001a 0xf0e1e18c3d0ea9 0x50469d85e90ef9 0x35126b0c7271a72) (w 0x34ec44783290646 0x3516008800f001a 0x356447484ef1aad 0xb438a85330a4a))) (q (q (w 0x34ec44786ff0062 0x3514008800f001a 0x21626abcd6111e2 0x1d5c44a83ad0596) (w 0x44007800d1626 0x227454e8d39120a 0x1e146644d599aae 0xd341f4814d0b4e)) (q (w 0x1f9c0e08adb069e 0x841d6837517e2 0x1e7a0e0c8d11196 0x2b6c0b7828504b2) (w 0xfa40a685a70eaa 0xecc17f82fd05be 0x237c1c28b651462 0x216416282cb10ca)))))) (q (q (q (q (q (w 0x234446580210382 0x44007800d055e 0x2b1c6a28d39120a 0x2a7444f88110ffe) (w 0x22a43cb889d147a 0x149a0e0cd591aae 0x70400f8bfd0bfe 0x3c0068d6111e2)) (q (w 0x1bfc018802d0022 0xb0c49541c18282 0x34dc6aa88db058a 0x227454e8d39120a) (w 0x23c46a18d450e2a 0x5040e088930ef2 0x3c0068d3b111e 0x1aac6ad45ff8022))) (q (q (w 0x34e44828a9d17e2 0x350c38a889d147a 0x34ec447877911e2 0x440e088931a8a) (w 0x33260a0800d001e 0x33ac61d87c50ea9 0x2a7415788d11196 0x229c3c8889d147a)) (q (w 0x162c16288651a2a 0x351438a889f1546 0x17fc4748d3b111e 0xecc3bc88f11a86) (w 0x332442c82cb11be 0x3c00881c11126 0x34e44828141001a 0x7141c082de9993)))) (q (q (q (w 0x238c1b78b4c9a6f 0x241416182cb10ca 0x1de44788d431a72 0x3c00881c11126) (w 0x17fc4748141001a 0x2b6c61e8a24969b 0x843c18c3b0eaa 0x2a7415788d11196)) (q (w 0x351438a889d147a 0x223c3bc88f11a86 0x2d3446f83b31a76 0x3c00881c11126) (w 0x34e44828141001a 0x13d430987d89aab 0x351438a889d055e 0x224c3bc88f11a86))) (q (q (w 0x34ec44781410382 0x23a4008800f001a 0x1b8c3254d578bfe 0x77c46b88f5042e) (w 0x1c04015802f03ae 0x28f415782fd03aa 0x23c46a18715113a 0x351469d888f0ef2)) (q (w 0x224c5a688df0766 0x3400780110382 0x356669c89050282 0x215c2a88d3d0209) (w 0x2aac20a858d10e2 0x355427b809d0a1e 0xbfc06b8d571ab2 0x33245a688df0766))))) (q (q (q (q (w 0x2a8c51e85ff11d2 0x351438a889f113a 0x224c3bc88f11a86 0x50469c89050382) (w 0xabc02d802d0056 0x3c0068d3b111e 0xdec45841418022 0x17fe10b88d68383)) (q (w 0x30e25a6c5510a55 0xeac3fc4cc98782 0x34e6674888e8ff3 0x11c269dcac919d1) (w 0xc7c1924d3d87e6 0x29063ed8a409a87 0x2b526a2c5631199 0x28f4664875515b6))) (q (q (w 0x227c44e8811153a 0x232c01085370e2a 0x2d1256ac3bd11a2 0x2d16018802b11f2) (w 0x15dc1d3810f06c9 0x4726aac5db0eae 0x5ec3ab4d57813e 0x1ea21e2c3c505fe)) (q (w 0x318c3964d598d62 0xb438385249ab7 0x23c26b0c5450062 0x2b2459c4a999532) (w 0x1d5c56d85e69ac7 0x35a620787869acf 0x35ae018802d0a41 0x21c4018802b11f1)))) (q (q (q (w 0x3c006865d11f3 0x3c006888f0022 0xd9442c4d6d8022 0x21c36882449adf) (w 0xea439c4087852a 0x63c08247398636 0x1c5457083e89ae3 0xbc10185fe95c3)) (q (w 0x80e14f81d50056 0x35b22ffc38318ed 0x3c006888f1a8a 0xe141f34c778022) (w 0x31de3bb8c769a8b 0xbf4100c2011a89 0x2004405879705be 0xac418d88c31192))) (q (q (w 0xdaa6b6c3850766 0x1d8a6b9c23f079a 0xa6c1ee4d75874e 0x35e629c87149aef) (w 0x23946bc8add11f9 0x5cc3cf4add8876 0x964250814d04f6 0xfa43ab875515b6)) (q (w 0x28c45b282df1a8a 0x2b1c3ff881f1186 0x232c01088091016 0x1f126bdc38511a2) (w 0x1d5456d83c5013a 0x206c4008a9d05c2 0x4140c783e9103e 0xecc6bd82ff01ae))))))) (q (q (q (q (q (w 0x2344465802d0056 0x153446f82b10636 0x4463b8893070a 0x14aa6bec00d001e) (w 0x33644474d7f8a9a 0x35ac30288e90ee2 0x20342c587ff1152 0x3cc17f87351012)) (q (w 0x35f44828d7f01ae 0x224c1c2854d0426 0x34007801118ee 0x3ce46f82b10636) (w 0xac0cc80e50209 0x1d9a109c54d005a 0xea442c8363010e 0x44007800d074e))) (q (q (w 0x21e46f814100ba 0x35f4482821301e6 0x16c16b8c77074a 0x2e1c17d40f380ba) (w 0x2004405879705be 0xac418d88b51176 0x23a442d859f16ca 0x3c0068d610682)) (q (w 0x3cc47888df0022 0x18d43994213870a 0xb7c1f48b390be2 0x2b1c3ff881f1152) (w 0xbfc404880b101a 0x41406b8213111e 0x44007800d1a9a 0xac418d802d0056)))) (q (q (q (w 0xe1407988f111be 0x2ce42cf8be48427 0x154c2a3888f11d2 0xe9404382130a66) (w 0x44007800d1126 0x23c446f82d700ba 0x84e079805b033a 0x227451e820305f9)) (q (w 0x154c44782038e2a 0x3406b8d5d020a 0xb40158011001e 0xc6c1f483e70562) (w 0x1c2c5fe42fb91be 0x14cc29b801f170f 0x22a45e4888f0e2a 0x44007800d101a))) (q (q (w 0x1e5c17d4bc991e2 0x223c38a88a917cb 0x35c08285330aa6 0x3c0068bc905fe) (w 0xc6c016802b0022 0x2f2607988df0562 0xe9c63bc76b0ec5 0x3cc02d819d1792)) (q (w 0x131c2174cd98426 0x8c3c1844d03be 0x137c5d284110546 0x335c3c2879b1066) (w 0x8406d87c30f8e 0x3392011c8d11196 0x23940ff802309ee 0x41408185510686))))) (q (q (q (q (w 0xbf41f680d70322 0x28f43c8879705fe 0x229c4548aa3106e 0x1c5444f88a5113a) (w 0xb5c016802b0a6e 0x23c446f82b10636 0x2e1a011c71301e6 0x80c01142a38a8e)) (q (w 0x237c158831b0a6e 0xa8c47480f311e2 0x14a2011c3830702 0x1da451d876314da) (w 0x21c01188fd0aa6 0x6744698cd906da 0x8e10980f300b6 0x34ca101c23f06d5))) (q (q (w 0x2f9445d42138752 0xe1454c872f0e6a 0xecc079805b033a 0x104646f8023120a) (w 0x30ec3aa8adb0f89 0x103444e8a9d147a 0x14cc2a9888f0e2a 0x232c008800f001a)) (q (w 0x2b72206c2b111a2 0x10be35688f50eea 0x221c30f865710bd 0x1c0c294885b085e) (w 0x44007800d0682 0x241446f831b0282 0x1d5469c80f31a9a 0x202c40688c31152)))) (q (q (w 0xac08280d705fe 0x674158831b005a 0xecc07988f100b6 0x224c46f8023120a) (w 0x3400780110822 0x28941c08cd68823 0x2b6c2f68c3d07d2 0x1e5c61d87570eaa)) (q (w 0x22744548a9d147a 0x154c206888f0e2a 0x8400684110a66 0x23444658011001e) (w 0x3cc47882b10636 0x237c01189050766 0x823 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,76775054497614274899697717),(5,15089733908562725355524),(9,927837191354343568),(10,927837191689978000),(11,927848737300267152),(15,954869784503271508),(17,1148517971141894197),(25,13423149193),(27,15532428756830967447572),(28,1468216364308684866),(29,106663500726409),(30,873787398286360708),(31,873790147803627652),(32,896322989347455108),(33,11953868503369007013954),(35,12080996517),(39,10994750414719189090347),(41,15089778950057228369924),(42,1144037462735388731),(56,237708063293524588113007083526),(57,14942214005766452543494),(61,873787398823231620),(62,873794545850138756),(63,932351786366419076),(67,9408686254387979395135),(68,1810577),(89,837767947586076827),(94,1243022086335799314),(95,1243039678521843730),(106,116560313409685),(109,152834129715218),(119,15503990985),(121,123707273027637),(160,1466501),(165,15495828025202067570717),(170,126033911165968225795260436),(191,130869688240410236721250326),(202,1297089471455674396),(206,123156108132508),(211,134155184283796),(212,127243058301481241373081635),(224,37783396461460141648576565),(227,10773132750418941878306),(232,94569275629730),(233,98967590576290),(241,10846928735012546469922),(242,10847144907794660253730),(252,819750800968704162),(253,1035923583082487970),(254,1035927981531652258),(256,792319406362154828956076138533),(257,8670825501388973662362),(258,139653412798563),(265,29621708112329671178600470),(305,1071985919098699949),(336,152834129715221),(337,16980287621),(338,1369121227842879528),(342,97318457409704),(362,73752813762583294704369810),(381,792336637170992957989272854551),(384,11437233557518980341782),(402,37783396411918896480059445),(405,1071986469458690123),(443,16711999689),(447,1711436584387567645),(453,208915598319661),(462,633901773675274883290908196996),(463,138551150198964),(464,14228742341),(481,115463853326510728799469615),(482,115463853326510728799469599),(491,139650796044470),(492,136903493410975),(507,1925044882429983957060518835195988198909772343714011807750),(508,126034132625999394608021571),(518,36058007260609218548878145695892561973),(520,9002830849972787388469),(524,1468229558850879559),(528,112163609419970),(529,116561655931074),(530,116561924366530),(531,116561924391109),(534,129208120066218),(536,819721658540924933),(546,1035941177416278210),(554,14027399318),(555,8781713147908308115632),(559,108864805675049),(587,7343049350197241128486661276581930),(593,128452353245149422426865732),(600,140753461944496),(608,210015244394575),(615,140753327743152),(624,1513254010252525640),(632,1008921229322191048),(683,1153058410180911317),(725,1947341606001797778061369811271684),(746,3449189),(755,237713202851774099552966148102),(767,11363577186163293044765),(773,9445746396616225005728),(778,1751954682080706564),(781,1896074272699867186),(800,13208440772759499882534),(803,69823841800875090709463190),(820,1098999269653291204),(822,134155586691219),(831,72241988714110318246510746),(848,9335119983611806351492),(876,42208100612816658480601907049971171500),(893,237501088940082),(912,12544222869320035377225),(922,4612100383681657872406),(924,1441184320042999840),(925,15973802179),(927,139104933019864),(928,31057991499217333532818073915550196949525066727428),(955,16980582625),(959,14351864145614343290884),(960,8117477199280048185439),(961,14499438098204019703812),(962,14499483139698522718212),(963,14647012050793696116740),(964,14794586003383372529668),(965,14794631044877875544068),(966,15089787958356128956422),(967,134155586724023),(968,3514721),(969,3481897),(970,3514709),(971,3547457),(972,38388006954229444257472567),(974,14315015698961427202052),(975,1582216129875072045039775274549252),(976,14610163604140780027908),(977,16710549511),(978,14942204997467551956996),(979,124825206662251983023669283),(980,14351918195407746891782),(981,102762052371028396944760900),(982,14610172612439680614406),(983,130869835760325128897200163),(984,129660910084843282132140099),(985,187473309876274),(987,3219733),(988,3252501),(990,2498837),(991,3350805),(992,3186967),(994,421968579602586680979013575409718811295750),(996,3186971),(997,3219739),(1000,127243058445614023782727747),(1001,233103042428978),(1002,12544200351321898524740),(1004,227055728476210),(1005,231453774987314),(1006,235302065684530),(1007,1724210330074572507794143667339268),(1008,3252517),(1010,3252519),(1011,208915598639163),(1012,3186987),(1013,3219755),(1015,3285291),(1020,11806353088777319522335),(1023,3416373),(1024,3449141),(1026,3547445),(1027,11275477095),(1029,3449143),(1030,3547447),(1031,3383611),(1032,3416379),(1035,3547451),(1036,106663500726417),(1041,1724912746170351648),(1042,3383643),(1043,3514715),(1044,3416411),(1045,229254751731762),(1046,2711877),(1048,3252551),(1052,3187019),(1053,3219787),(1055,3285323),(1057,3252569),(1058,1747441190875791432),(1063,1769655),(1064,3449173),(1065,1040432131384615062),(1067,981891382267494490),(1068,873800593164091450),(1069,873790697559441448),(1071,1035934577795940454),(1073,8154433759264740901000),(1074,873797294629208116),(1075,12544348973408136634373),(1076,2892123),(1078,77380587606836834269790340),(1079,15436226633),(1080,900826588974825544),(1082,3416421),(1083,15772475590),(1085,3449191),(1086,1387175209643450404),(1087,3416427),(1089,3481963),(1091,1053948976305422442),(1094,1144020968852832382),(1095,1116999371088609400),(1096,1008912980031717472),(1097,1135013769598091388),(1098,873798394140835894),(1099,127006680727720),(1100,1400653572999675952),(1101,8043591133895789895732),(1104,106664776065169),(1105,169328750534697),(1109,73751264213560905136619668),(1110,14056855885013754445856),(1112,4612231013361833705528),(1113,1121498024120860724),(1118,1499225),(1119,71939609680752668994322564),(1126,13422862457),(1142,7969952807730373984406),(1148,68010047220550131554230344),(1151,136905573867703),(1152,8781713157805590323373),(1153,93695846661222974798356530),(1156,15503892681),(1157,134155586674835),(1159,1098997070629994653),(1161,623995532539951399431013236932),(1162,11363577187812560371741),(1163,130857387475139),(1165,134156190769330),(1167,134156190654627),(1169,1098979476296319109),(1171,1720444882952609847),(1173,1720477324451766366),(1175,13624737989),(1177,1144042956669296749),(1179,210015244501051),(1181,972884183012753540),(1183,71939757146614470708412578),(1197,981897980142665818),(1213,109962438058024),(1288,1135033558257049641),(1289,100067638714425),(1290,73751411792017094171631673),(1291,819747499278802998),(1292,1098997070629994677),(1293,1040440377856123049),(1294,1040455772226904233),(1295,14497136823),(1296,1071986469458452675),(1297,1391681010508718133),(1298,14462598659850004201478),(1299,1582191371073917402547305542893572),(1300,2089281327771555914135819929124868),(1301,8338914723447854104771),(1302,1008922878186094661),(1303,15503917257),(1304,208915598770229),(1305,1720444884026351671),(1306,1139540462862508220),(1307,129207382008015),(1308,2761035),(1310,3383607),(1311,1724175665335251888982071854546948),(1312,37782916801080429493321778),(1313,1062978719374139562),(1314,68311356266199657768845475),(1315,13490503830),(1316,4827795385798881102874204657811588),(1317,11363464597822077575204),(1318,76473302905766062459060356),(1319,9335047917222749143172),(1320,134156191064242),(1321,1270064574820999191),(1322,1622105),(1323,8781708649257825312970),(1324,120960977428627),(1325,140203705983135),(1326,12544457057050414456914),(1327,11584834533905645584410),(1328,17114833134),(1329,17114833103),(1330,8265114223707065335944),(1331,1630363545428901930),(1332,127008827916433),(1333,17114800366),(1334,1076469725167599760),(1335,3383659),(1336,3121515),(1337,563010433742094389),(1338,1630371791967707210),(1339,136904365744306),(1340,15503581347),(1341,1071985917487964323),(1342,1342104578082299938),(1343,16711852182),(1344,11363757331797856657444),(1345,17614096474918247351157474233877225490),(1346,136905574064344),(1347,16712106209),(1348,116554340130821),(1349,1153061707843240112),(1350,127007888842902),(1351,1531273906991308805),(1352,38387453335714659312222246),(1353,1387139475112869893),(1354,1387141124581662725),(1355,11400367093718708535338),(1356,1099001463307214941),(1357,1711436584387829820),(1358,3383679),(1359,3137913),(1360,136903694655657),(1361,3416405),(1362,1866199586675567109017255218135060),(1363,210564597612600),(1364,140754199945385),(1365,36573400640615597048528916),(1366,129207314702490),(1367,11584834533905645584426),(1368,136903761469512),(1369,1153045214162133152),(1370,140752589496480),(1371,1720444883154198590),(1372,170978017976361),(1373,140754200461513),(1374,9003002018649834348744),(1375,17181909205),(1376,1008921229322182856),(1377,1646775),(1378,16711852216),(1379,3416445),(1380,3121529),(1381,15503745174),(1382,7969930268288740016200),(1383,129207314800794),(1384,140754199961781),(1385,1139515171880214682),(1386,329330438309232879334234456119),(1387,136903493492920),(1388,855787295844245658),(1389,210015244378174),(1391,140754200232117),(1392,4464508416693807546400),(1393,628931273101677823104461815962),(1394,3449209),(1395,71939757254709656314577028),(1396,127008090169494),(1397,9445872510598051537028),(1398,15101141142),(1399,11843079942089057124372),(1400,11363613216609780801565),(1401,927846537807249552),(1402,194072326029406),(1403,130857387704521),(1404,1071983720075288745),(1405,3121493),(1406,1139541008322789508),(1407,169882935853116),(1408,14130485216627722174490),(1409,1121530462130856105),(1410,1720444883556876367),(1411,71939794188723605458084010),(1412,94905288805022433649508378),(1413,16712106168),(1414,16712106165),(1415,2039989),(1416,136905573728345),(1417,210015244501047),(1418,1711436584387829813),(1419,1769495),(1420,136353737015350),(1421,17114800363),(1422,16711614645),(1423,2039958),(1424,3137917),(1425,210564866211932),(1426,130857656180934),(1427,17181909173),(1428,210015244632119),(1429,128651249950725),(1430,140203236540582),(1431,8523224525002509672598),(1432,1099007517198344373),(1433,15503999183),(1434,6789226075724801400982),(1435,6789190041979644567688),(1436,206716306915383),(1437,1013428676904665224),(1438,1071983720075485385),(1439,1153061706232570032),(1440,9335038900679390740638),(1441,15436677288),(1442,123709554729001),(1443,13422960681),(1444,139651399532585),(1445,140754603180177),(1446,1646742),(1447,1153048512159940783),(1448,121510263562434),(1449,589330491430513954383700557956),(1450,71637488901824698408632452),(1451,1040435979809480854),(1452,8523224525002375504008),(1453,136355481845859),(1454,9445872493555621167236),(1455,470968576149796767899684002923542193684484),(1456,274854729019061305799199555590),(1457,1139541010537422992),(1458,208915598639157),(1459,208915598762076),(1460,128656686538949),(1461,11806353087127984930847),(1462,13422960761),(1463,15705358435),(1464,13289119903),(1465,140754602614943),(1466,17181958351),(1467,11437260579666835972118),(1468,76171108339857399458693292),(1469,16118471665021980031017212279567466500),(1470,136898929336427),(1471,208915598762044),(1472,136903963353236),(1473,1724210337328127398455371941068804),(1474,16644186153),(1476,1121496923871936657),(1477,11437260581316170539030),(1478,1148557009576886492),(1479,1148557009576886460),(1480,1720444883154198587),(1481,8634062628077853753498),(1482,9445872510600535040188),(1483,127006882062499),(1484,8781690634857772146851),(1485,8818439988574923710608),(1486,1139544861981777981),(1487,1121523313090568337),(1488,927840490963058740),(1489,129756332163183),(1490,106389051217824416216490057),(1491,102266795630643),(1492,104575662488404121520398365),(1493,11363464596172608708628),(1494,208919893876828),(1495,17181909236),(1496,128658297348243),(1497,1071986469458731210),(1498,14130620340011451170884),(1499,3137895),(1500,136905573867704),(1501,136904701452433),(1502,1187961),(1503,139104932970641),(1504,17114800372),(1505,16644186215),(1506,14351949740946371952644),(1507,9150544428997608276117),(1508,631425891308970057386194075701),(1509,11363464596172743024676),(1510,8781690634857772081315),(1511,851282596235452572),(1512,98967321387060),(1513,37782510954696409776357408),(1514,209465488818270),(1515,4686036005156035477596),(1516,8818115693112566988892),(1517,210564866080828),(1518,140754200461481),(1519,140754468937897),(1520,14056689230934203318308),(1521,37782326334113491792052265),(1523,1711436584052023349),(1524,16711852215),(1525,14056914439506498437162),(1526,8634062628077853696147),(1527,17181942009),(1528,210015244632123),(1529,210022760964158),(1530,1071983720075174051),(1531,12544222869869992517705),(1532,8634062628077853401235),(1533,1622039),(1534,134154915848325),(1535,17181958375),(1536,17114833127),(1537,140204444647640),(1538,1153061706299465897),(1539,140754602647727),(1540,11437247068867953836070),(1541,1396148323836420134),(1542,1396148323769196582),(1543,1067476271016558792),(1544,1053944575775555645),(1545,112712626946228),(1546,9335065932720770252932),(1547,9335047913924214259844),(1548,140754200109225),(1549,8818561578617231671459),(1550,11585127268431583174682),(1551,8523251547150365376681),(1552,126458065264724),(1553,8670987641972017627331),(1554,1720444883825385566),(1555,140754200109240),(1556,1711436585126076507),(1557,119989245278008415965200388),(1558,11363865418738669363250),(1559,855786745484361789),(1560,11437233557518980358191),(1561,1878059875398467634),(1562,981901275388715101),(1563,134156190630051),(1564,1720444883153960991),(1565,1720444883153903647),(1566,11437481256048577101871),(1567,1711436584387518493),(1568,586854307718535750471763902618),(1569,1153060608666992821),(1570,8670825501939333480621),(1571,1067482314773233796),(1572,905324691983769766),(1573,116561655308372),(1574,8781690634856362746021),(1575,15532428756830967447588),(1576,7969898764534040232084),(1577,209465085984824),(1578,972891882211819689),(1579,140754200305848),(1580,1135019818724262044),(1581,9298167940976408502452),(1582,8523251548799699968169),(1583,8633891473697612832933),(1584,9371954915616207380573),(1585,14056689230934203318292),(1586,1053942376752324662),(1587,5030616996283617418923328731283516),(1588,4827795385798881102874204188049540),(1589,8375794676054157836420),(1590,9150593986731625611357),(1591,8781713157803979694253),(1592,11437260581316170539046),(1593,8080525179182692565124),(1594,98967321780281),(1595,17114833086),(1596,102265856663610),(1597,139654621102206),(1598,109963243749428),(1599,118780983586204341577580548),(1600,136354877866025),(1601,12544222867670566584397),(1602,3137851),(1603,210563054059570),(1604,38387010757986372278476850),(1605,140754200461495),(1606,227056332455986),(1607,1053954476615459010),(1608,1878054926186668085),(1609,14057391795774809366578),(1610,138555109474428),(1611,140754602647711),(1612,126455112474726),(1613,1153060059783069780),(1614,1153058410180911305),(1615,614080526323379183558149144696),(1616,207996897813956154959459385348),(1617,1153060609204248796),(1618,123875410563966681466545386598760192196612),(1619,4685968444562810060850),(1620,11437553315291949621270),(1621,139653412798505),(1622,207993875130472236912331505668),(1623,21103076649220553042591711637287256068),(1624,10183012602437211217941),(1625,228706942304350),(1626,4685954936513512489010),(1627,3121467),(1628,2318613),(1629,14056842373115293614154),(1630,116559507824724),(1631,3137857),(1632,38365611197765780921311502653806152128594427559940),(1633,15827743316089871466576),(1634,15121652085187000624538223610226065412),(1635,104465954169010),(1636,1720444883153936415),(1637,841859679646281564475512995892),(1638,134155184283844),(1639,1878059874593038386),(1640,1745079),(1641,4665206772184756009858194104090628),(1642,1342130966160039973),(1643,118780540864369113610452996),(1645,62266099929281262238433412),(1646,11363577187812761837597),(1647,1071986469458256035),(1648,1121510669915029640),(1649,12765570287955625025562),(1651,1720444884026613839),(1652,1693419986855043128),(1653,115465402853035462873514063),(1654,129208120262822),(1655,136353938341942),(1656,510089935508051612032952303656),(1657,1646790),(1658,14765744155),(1659,136355146301539),(1660,571988448961663563937520681092),(1661,15503794326),(1662,1144014369366466619),(1663,15503794359),(1664,1720444883556851791),(1665,11437954137308053037106),(1666,15348663880934477979698),(1667,62266099888742817472839812),(1668,837765199746654375),(1669,14499523693536048365572),(1670,16643334161),(1671,972888033719779497),(1672,229253677752355),(1673,118759605330053),(1674,12544200349672429494291),(1675,8265069193209423577184),(1676,2039991),(1677,11363640238757300838436),(1678,90069069184355891866329122),(1679,7890624882220976496232911356428294),(1680,136903425425462),(1681,1342104577746755623),(1682,106389051217824415813804064),(1683,9150620958301275152491),(1684,855786745484386458),(1685,8154307660125851435165),(1686,139653413142654),(1687,1787975233433673746),(1688,170980635459634),(1690,9334971339537013407876),(1691,1387139475112869933),(1693,1715937984991895608),(1694,12175256455500821782597),(1695,209463542431794),(1696,229256563884124),(1697,37783396411918896480051253),(1698,11806479191216153337904),(1699,1139541563380875466),(1700,8265114223706931101832),(1701,140754200461537),(1703,126035128795223068785655858),(1704,11437553313642615029798),(1705,873790697559441529),(1706,63477654977974575030106340879084773458),(1707,10404224882845128286229),(1708,963155738054457713162245505030),(1709,37782916629923850497703956),(1711,4612231004565740650549),(1713,209465085984823),(1714,8781713157805590405295),(1715,7748194934382456952470509958856710),(1716,119989023854011543407607812),(1717,120960776315013),(1718,14130777986337360748585),(1719,480378166155936743065899909178),(1720,972859992817336353),(1721,9408897926320587399322),(1722,17181958207),(1723,1144045709810909342),(1724,1693419986049638456),(1725,770038905905044696171580661810),(1727,1843350)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457643,get4 s2457643 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457643 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2e466b838105c1 0x232c01087c5144a 0xecc07988f111a2 0xac461e889f0ffe) (w 0x237c18d889d147a 0x35c6bd82fe885f 0x154c38281051126 0xac008800f001a)) (q (w 0x674158831b005a 0x24141d980f300b6 0x2d92226c8df0046 0x10bc20644c78b3e) (w 0xc6c61d875515b6 0x237c1d980f311e2 0x2332206c89d153a 0xbfc06b81050aa2))) (q (q (w 0x14dc38a889d147a 0x34208844d111e 0xb40158011001e 0x16c0ce82b10636) (w 0x24141d980f311e2 0x1cd2208c8df0046 0x414449858b01ae 0x7c2a382a30a42)) (q (w 0x8c48283b30822 0x44007800d033a 0x16c018802d0056 0x14aa011c0f311be) (w 0x39429542a38a8e 0x35ba217c0230823 0x341f4873906da 0xc6c0a08011001e)))) (q (q (q (w 0x63c17d444d91be 0x227451e844d05fe 0x14cc38a88a90f2e 0x342178553111e) (w 0xc6c1588011001e 0x31dc48242fb91be 0xdb41d282fb0766 0x50402e805b06ca)) (q (w 0x241202dc2d711be 0x1c5402d83cf081a 0x10bc2a9888f0a66 0x23a4008800f001a) (w 0xc6c01180e50546 0x1c8442b405b91be 0x1544472805b0266 0xc6c38a889f1546))) (q (q (w 0x8c07282a311d2 0x223c29980f311e2 0x3c006842f0aa6 0x224a02dc8df0022) (w 0x350c482818f1792 0xea41b78ad50e72 0x22a43cb805b11c6 0x14cc2a9888f0e2a)) (q (w 0x39415188e9085e 0x44007800d0046 0x3cc47888df0636 0x16e2cf8be68047) (w 0xf9a079c1bf05bd 0x9461c082df04a2 0x2a1217dc0d71ae1 0x103601188db0e12))))) (q (q (q (q (w 0x10be27985970a19 0x1136384833f05e1 0x165c397472191fa 0xb4017844c8f37) (w 0x113601188db0282 0x23c2419cd0311bd 0x23a429b853911f2 0x3c006870f0e2a)) (q (w 0xcec46b48378022 0x236c41b82f10cbe 0x504016802f0046 0x22a4390c721114b) (w 0xb40178833101a 0x20ce01188db0282 0xc8c491870911f9 0x236c46f81410632))) (q (q (w 0x20ce41988cd8046 0x237c1d98d751209 0xecc48287731066 0x30ba469c8df1066) (w 0x1b2c35e8c67048a 0x223c47485370ece 0x1c34384870f1126 0x8c46d814100ba)) (q (w 0x21641d98905074e 0x3c46f88330752 0x234c478800d0022 0x229419f88fc80bb) (w 0x2334471c8b515ca 0x504016802f05e2 0x2eb402e802311b6 0xbcc1c988931532)))) (q (q (q (w 0xea442c88d300ba 0x3c006802f1066 0x237c0a0802d0022 0x142a02ec02311b6) (w 0x2a8c3c38833881e 0x14dc34b889f0f42 0xbcc384888f106e 0x1cac1b68389070e)) (q (w 0x84006802f0e5e 0x232c0168011001e 0x8c46d814111a2 0xaec15e86f9119a) (w 0x1c82469c8df00ba 0xbc46988b515ca 0x8c46d8141005a 0x103447e4721919a))) (q (q (w 0x233445a8ae5114a 0x1af43af440d91e2 0x221c47cc77311cb 0x23c4206872b0d22) (w 0x34008800f0e42 0x7c3878bfc881b 0x44007800d081a 0xbca206c02311b6)) (q (w 0xbc38687218726 0x1812443c141005a 0x23341f4818f0ee6 0x18e432f81c68c0b) (w 0x1e843f08787081e 0x1e5c30283870e52 0x21c44f88a910ea 0x160c4478133106e)))))) (q (q (q (q (q (w 0x8401782f30e12 0x50446888cb005a 0xaec15e86f7119a 0x165c42b85a70b52) (w 0x35ac474859f11e2 0x221c449840d0b16 0x237c02e82b910b2 0x3c008802311b6)) (q (w 0x1dc456f4087801a 0x18143b98d74906f 0x223c45288a90f2e 0x23c4043836d106e) (w 0x162c6b588e90b3e 0x221c44988cd081a 0x237c02e82b910b2 0x3c008802311b6))) (q (q (w 0x9543cf4087801a 0xfa41f3827b02e6 0x1cb43aa8adb0eae 0x22a45638a9d0f2e) (w 0x84452889f113a 0xecc46688d11196 0x169c2d48087120a 0x224c2c58d6b11d2)) (q (w 0x17415c8859110e 0x4401188db11be 0x216a043c00d001e 0x21c47e833d168a) (w 0xbc4006800f0022 0xb401782f306da 0x103601188db0282 0x2b944528a8511f9)))) (q (q (q (w 0x2334206872f116a 0xae442c88871126 0x34007801100ba 0xbc179836d11be) (w 0x8c46d8141005a 0x119c20783f8881b 0x11742c087870852 0x21c442b87a109de)) (q (w 0x19742c585970b4e 0x3c010800d0e56 0x232c018802b0022 0x1442018cac711a2) (w 0x1ee43c3840f017a 0xc439486970f42 0x232c0108389070e 0xaf437c86f711a2))) (q (q (w 0x216444388930576 0x8c46d88df0572 0x2a8c006800f0022 0x84043872e8043) (w 0x23a4452889f158e 0x1034384870f111e 0x21644438893119a 0x8c46d805d0572)) (q (w 0x237c006800f0022 0x167c56488d28043 0x1c3c44788e9114a 0x221c44988cd0e12) (w 0x237c02e82b910b2 0x3c008802311b6 0xc601088f1001a 0x2a641b688e30e5d))))) (q (q (q (q (w 0x8401882f105e6 0x23340a0802d005e 0xae442c88871126 0x8c46d88df00ba) (w 0x86006800f0022 0x8e2fd84bf09c1 0x44010855110e1 0x223c32e800d001e)) (q (w 0x44007800d089a 0xaf427b882a8043 0xc66a9888e805b 0x176141827707cd) (w 0x1cb4043cac71039 0xa0e14b81fa8283 0x1d5a1fcc0e71afd 0x1d9a0b9c17102e6))) (q (q (w 0x7c410c440d8da2 0x194c47a865f11ae 0xae010802b005e 0xbe24186bf0d09) (w 0x113601085531a25 0x44226802b111d 0x1d52015c00f001a 0x3b418b444d8d5a)) (q (w 0x12fe222853088bb 0x169e1c081c505cd 0x3592302c6dd0c0d 0xc236ec61f0d9e) (w 0x340158339066a 0x360108011001e 0xb8a007ca231501 0x181a008c1bf056a)))) (q (q (q (w 0xe143994021831e 0xbcc19e81d08057 0x1de43a2403185de 0x129c24346078b82) (w 0x1cce2ae81048e53 0x108241bc41f0cd1 0x5741b34887896a 0x3452648a582ce)) (q (w 0x1a8600686a09197 0x293a032c00d00c9 0x3457e48cd801a 0x234e0068b5491a3) (w 0x311a46bc00d16b9 0x3452448db801a 0x238e0068c1491bf 0x2baa474c00d182d))) (q (q (w 0x3463548f1801a 0x22fe00688be91eb 0x24ea020c00d0081 0x3401f48fd801a) (w 0x1fe006807e807f 0x1ea01ec00d0079 0x34573407b801a 0x1f6006807c920b)) (q (w 0x2d4a491c00d18d1 0x3466d493b801a 0x28ee0068cf89447 0xe72436c00d10d9) (w 0x34683439d801a 0x29360068d349493 0x85a006c00d18e5 0x17d2527c0970126))))))) (q (q (q (q (q (q (w 0xbf2540c1930b42 0x1f3a542c2b10636 0x346a41fc473107e 0x1c3c1774a998c62) (w 0x1bfc1754ad581a2 0x100432442eb85ea 0xb1c45f82c5127e 0x26ca17ac2c90c3e)) (q (w 0x289249fc9c51812 0x1d5456d817304f6 0x1c542f783e895bb 0x22d445d8ae50f2e) (w 0x17b42f58ae095cf 0x2b86573872f0bd7 0x5400980171129 0x7bc32548959296))) (q (q (w 0x13bc2aa860095cf 0x1a841cd874895d7 0x1d141cb88d095fb 0xe543a34b458e92) (w 0x2d142e388e311a2 0x384311803e96a7 0x2a3457b864f122e 0x13e46154b558876)) (q (w 0x12dc0b3806496bb 0x2f262a2851e970f 0x209c4634be58e0e 0x20aa604cce317fb) (w 0x291446f4c158c62 0x2916313867504da 0x305e1c7839100c9 0xd8a615c2410d15)))) (q (q (q (w 0x311e1c98c2f858a 0x268a633c3370e3d 0x3442914c6986ea 0x74c5274c6b8e1e) (w 0x221a527c0571552 0xffc210488787fe 0x336637e871c98e7 0x160c31380b11031)) (q (w 0x1e04201895b0912 0x257c294852b0bb6 0x1d403c80590c06 0x1e0604c809500ee) (w 0x1bb266dc3ff0849 0x259c3548b7d17b2 0x25c02b80590c3e 0x1e04437896f0132))) (q (q (w 0x25cc4af89530b3e 0x1dbc3bd846512de 0x16427e8cdb0eea 0x336404480990126) (w 0x21e04383e88f03 0x31440c86270db1 0x25c03b805700f2 0x1dbc3ba85230132)) (q (w 0x255c28f83ff19b2 0x1bf402c80890f02 0x1b640628a688db3 0x2243c089570a46) (w 0x2efc5bc46d98dfa 0x26404b805700b2 0x293c38d821a8f03 0x1914321845f1286))))) (q (q (q (q (w 0x24c30f86230f02 0x2ac222fc6d9012e 0x336c22f89630caa 0x258a321c6d900b2) (w 0x254c639865508be 0x1b6402c86430ab6 0x190e42384e088bf 0x19162ba86650ea5)) (q (w 0xda236cc6330a15 0x117c5e14781826a 0x100e20184449033 0x20644b180e114d1) (w 0x25ac67d8b6c90df 0x20644b1886f08be 0x2066382874488bf 0x1cb2437c4850b01))) (q (q (w 0x25c545495786ea 0x1a3c3424a4f8132 0x15d43958a6988ce 0x2ac619183029517) (w 0x26404a80890c05 0x16a62d4872e812b 0x153404a4b6d8712 0x2de615882e0812b)) (q (w 0x5341f44b7d870a 0x2f0e1a08722977f 0x86a5ecc7070ab6 0x24c54281d50682) (w 0x2a8266cc80b012e 0x33644a38cdb8aa6 0x252c1d988c31296 0x33964a583b30eaa)))) (q (q (q (w 0x2b32594cb291295 0x1c54329865d0a66 0xc8c59488c315ca 0x2640498ce512d6) (w 0x2bdc4a94acd9296 0x117c329865d12c6 0x339620084449653 0x2ca267cc5db1625)) (q (w 0x86a681cacd0d56 0x25c049821d0356 0x336445a8a309a0f 0x2c8c67c4cd98766) (w 0xbd453b4d138b22 0xcf410d8d0703fa 0x1aa44b78cd9128e 0x1bc437687750d1e))) (q (q (w 0x2b343558d0312d6 0x24c03b805700b2 0x252c22f8099012e 0x117c4508702959b) (w 0x22443748a18e12 0x195c4b140899142 0x2244ad48a18d76 0x2544af868f1a26)) (q (w 0x1e603a807700f2 0xac41c28be11461 0x251a044c3210386 0x250c347808900f2) (w 0x25aa03cc94b159a 0x1aa445080791652 0x2b344a1805700b2 0x2284376405992de)))))) (q (q (q (q (q (w 0x16404c809700f3 0x2e8a04acacd1286 0x253a450c099012e 0xdb41ba821f185e) (w 0x2b1c43f872d0ce2 0x184445087551182 0x2244a3809512ce 0x1dc3a7807507ba)) (q (w 0x2b344a1894b0766 0x259a03ac05912de 0x16403a869100f2 0x250c04c809712de) (w 0x159c39f4059959a 0x250c382866112a6 0x250c5c28059159a 0x2e7c4a14059959a))) (q (q (w 0x254c32a866112c6 0x1c2419987230a9e 0x258c1978b5880eb 0x25ac32f86531286) (w 0x1d604b809300ea 0x250c4b18a1d12a5 0x117c32f86530cba 0x2eec5a3894280ef)) (q (w 0x1e603b896b173e 0xcdc5c48d0703a5 0x1e44b186571286 0x15c03a807712d6) (w 0x1d62ef8d2480af 0x109203bc2530549 0x15c02c407987f6 0x1665ed875480af)))) (q (q (q (w 0x25ca044c76f149d 0xa92049c0571696 0x2561f483ef04f2 0xcec2ae80d118a1) (w 0x2661d48b8a812f 0xbca129c1e9061d 0x21da13cc0d10e1e 0x2ef44b5445f8876)) (q (w 0x228612086868e7f 0x1d324a1c55d0a45 0x7424a3c70d0726 0x2f7c39f494b835a) (w 0x25cc0448963100e 0x226049873f00ae 0x222049c33f0e45 0x15c4b9873f0ede))) (q (q (w 0x2260d981f880af 0x1cb20d9c3b31509 0xcec178473f86f6 0x177c582480781a2) (w 0x167c69d872a929f 0x39c198831292a7 0x6445bd495b8586 0x258e18d8bca92bf)) (q (w 0xef46384967870a 0x25be00a8a2292d7 0x2d24b9c05715e5 0x7c44ff4a1d818a) (w 0x5445f4a23930e 0x293e02b8013002e 0x5c42f4acd967a 0x217e02b80150026))))) (q (q (q (q (w 0x2bce23084cd08c9 0x3422582c4d119c9 0x93c0274b298522 0x10e1f98042809f) (w 0x242a127c6271855 0x188c5e6490b8e1e 0x2d2e3638ae6968f 0x334a5acc5351749)) (q (w 0x1c240184b7b91e6 0xe3a780028063 0x17362e680610ba1 0x174602b815900c9) (w 0x25ba001c2d70005 0x3b4295496f80ae 0x2e2614c896e970b 0x14a45c5c18b14d9))) (q (q (w 0x15c2a5852b0ebe 0x2e8e146821a973f 0x2e7e3b88b9f0ec5 0x118423184ad0849) (w 0x12b632b898888c3 0x5400b80131125 0x19544ea489380ae 0x2eee21b8528974b)) (q (w 0x1d7a5dec6d30ec1 0xf445de4bcb8da2 0x14ac2a78ba4977b 0xa6c36488930316) (w 0x28043b187050ebe 0x58c1d24bcd8e0a 0x1bf411f88de97c3 0xc3a46fc0570dfe)))) (q (q (q (w 0x12cc2eb4c2b83da 0xe842c4858102ba 0x2f363b78bcc985f 0x30d44ed859713cd) (w 0x15c0098a48986b 0x1d7a669c0e51493 0x336602b87631716 0x175a672c0b1026d)) (q (w 0x57409b4d0380be 0xf52683c5890b02 0x70c4bc4d098316 0x34ce69f872a9a4b) (w 0x263269ac4a90911 0x265269cc98f0572 0xd3c233856f0b12 0x22bc4098a750e62))) (q (q (w 0x1f4c3ec87db1106 0x263c4c682b906ea 0x1a441e7818907a6 0x1b245b7899b1742) (w 0x1c144cf8b1b0d86 0xa6c35583a70e12 0x34ee32a89908e63 0x2d826a1c6551331)) (q (w 0x1d4c2ba8287098a 0x353654e88250eae 0x1f26a9cb21126d 0x4b409a8065148a) (w 0x291602b848508fa 0xd8a6aec6491331 0x1a1c14d8c1b04d6 0x194432823d148a)))))))) (q (q (q (q (q (q (q (w 0x120c23e84851742 0x4b409986ff0dfa 0xd8a522c057026a 0x1c2438286ff074a) (w 0x29ac4d0423b8476 0x1bf46ae899b0d5a 0x16044ca4c1b8e12 0x1c1c4c9858b0b2e)) (q (w 0x35763848705133e 0x1d6a5eacbd516cd 0x31f26b0c82b1182 0x1c2437e8b4b15ee) (w 0x1ba415388d298fb 0x13bc30080570de2 0x31f44cc86551322 0x1c243bd86630a96))) (q (q (w 0x359654e8bf098fb 0x2d9c1b188af131e 0x1bcc2c588d304de 0x1bfc27785610c02) (w 0x26843318705133e 0x35ae02b87090ef6 0x34ea6b7c54b0a51 0xa6c36389991ad6)) (q (w 0x31f4355828f052a 0xbe46994c7d8e12 0x195c0d181e31a16 0x14a43f284290c82) (w 0x177c2a78a250f5a 0x11345ea899102fa 0x1b1c33889990caa 0x251446c89110d56)))) (q (q (q (w 0x22d443d82730c22 0x22bc54e88b71106 0x31f44cb859f0e56 0x1a444d087071326) (w 0x5f63848705133e 0x341c02080630475 0x16240ae80b10bae 0x14ac4ca84330b02)) (q (w 0xe9c23385db0a52 0x1ab42268a7517aa 0x2a7445b88830102 0x265c2cf872b115e) (w 0x1a44383899318fa 0x1c244d08705133e 0xbe637e8af68477 0xbe44cc854f0475))) (q (q (w 0x25d20bec17d0e12 0x19544cc86611696 0x1c2437e817d1322 0x3a409880b482fb) (w 0x100460d423b8dfe 0x12a453a84890d56 0x61c2c4858308ce 0x2ccc4ca8ba1163e)) (q (w 0x2144441850b09e6 0x1cac29a88b5116e 0x1a4433186fd0b3e 0x10540be8705133e) (w 0x1c2438389931322 0x152c2088ba0963f 0x1c240be86fd1666 0x29d45388b669837))))) (q (q (q (q (w 0x16242c184670b16 0x29d6590895694e3 0x306c4cb4c7d97e2 0x26446a18709163e) (w 0x29c444d4b1f8e12 0x1c1c4c9859f17aa 0x26643568705133e 0x2e840c389a1145e)) (q (w 0x1c240be8529086e 0x226e58f854f0a56 0x265c538c77b1565 0x10dc5d081831136) (w 0x1c242a7852b0a52 0x2c120becb1f02fa 0x14ac29885890a9e 0x62c0c484f3132a))) (q (q (w 0x1b243658ba10e62 0x264c53587630d86 0x1c240be876f0e0e 0x1cc612e82ac82fb) (w 0x265206ec0dd00f5 0x132c560489b89e6 0x1c2469d89989567 0x2e8411e88fc9583)) (q (w 0x5f44cd80e501c2 0x10cc21b852b0e12 0x2e8258fc54f0a52 0x5f44cd86c101ca) (w 0x14a421b852b0e12 0x85402a4bd58a9e 0x2f5458f86869837 0x1c240be899b0dfa)))) (q (q (q (w 0x28cc4c74b1f8d1e 0x23f44578241153a 0x3b4074872b131a 0x1b043408ba11aba) (w 0x2684382899f0d56 0x1c240be899b1636 0x226c6994bd58a56 0x1c1c4c98d5d0b12)) (q (w 0x1c243078705133e 0x2b6c14287ac9137 0x2a743c383050eaa 0x22bc27b84f51016) (w 0x34ee3958d33116a 0x162c2cb85831329 0x34ee1de82b91a76 0x23f40cf8241131e))) (q (q (w 0x3b40c380e9131a 0x1c1c4c9891102d6 0x1c144cf894511b2 0x266c58d89a10c1e) (w 0x14ac06b870902fa 0x1c643bd8c1a9a87 0xae444d867d0dd6 0x219407580b1131a)) (q (w 0x8f41488289131e 0x2f546a18ba1047e 0x5f44cd8b1b008e 0x314244dc52b0e12) (w 0x59402a8bd58682 0x15260dc5b302c2 0x3540ab8bd514e2 0x1c1c3848c1b0b06)))))) (q (q (q (q (q (w 0x2f5612482a494e3 0x121c46d8b1b14e1 0x1b0434686870d3a 0x10cc58f889b0dfa) (w 0x266c2a78529086e 0x29c602b870902fa 0x263c522800d06d1 0x1a7c34e848714e2)) (q (w 0x1bf436086870d1a 0x226c0be899b0dfe 0x14a421b8433163e 0x29c602b854f0e12) (w 0x23f44c7819f1a75 0x3a40c5898d06d6 0x2e840b580ed030e 0x10cc58f889b14e2))) (q (q (w 0x14ac29480d7086e 0x244437f8ac10a9e 0x251446c87071326 0x26643078705133e) (w 0x5f44cd8b1b1342 0x7cc5d0489b8e12 0x14ac07080e511fa 0x1104599864b0a66)) (q (w 0x226c35d86fd10ee 0x7ce384817d1336 0x202c392831918e1 0xef4461877b0a96) (w 0x263c4c6892700aa 0x2e845a588df03ee 0x75458d89a112e6 0x5f44cd86bb0c96)))) (q (q (q (w 0x226c38486fd1666 0x23f40f58bd094e3 0x1104325852b01d2 0x1bf457b899110ee) (w 0x5f44cd889b0d76 0x3a62a98a710e12 0xd94538c18b0169 0x29142c1800d02ca)) (q (w 0x121c5d0807b00ca 0xa440d8825d1652 0x1a1c3758401094a 0x1aec32586ff0d0a) (w 0x266c43b84cd0dfa 0x15c384889b02fa 0x16cc17c8c0e948b 0x226c43b84cd0d76))) (q (q (w 0x1c240be899b11b6 0x29e443242f980ae 0x160c093812b1742 0x1334200848705f2) (w 0x1a7446d889b10ee 0x15c384817d1336 0x2bdc0f98cca85f3 0x21442c4899509e6)) (q (w 0x2ca445a8ba1024a 0x3574216872b0522 0x1a3c34f88db05f2 0x1c1c4c984cd148a) (w 0x192c43b8705133e 0x226c0be899b0d76 0xbe602b86fd0e12 0x265c2a581970c11))))) (q (q (q (q (w 0x7ac02a41978bb6 0xda44c7823b00f6 0x100433e85b302ca 0x49c2c48583001a) (w 0x268437f8197132a 0x1bf432588771636 0x1ba446d869f01d2 0x266c44d86bb05f2)) (q (w 0x3a602b870902fa 0xa2c0748b331741 0x1aec32582f90de2 0x1c2444d817d1336) (w 0xecc18240e98dfa 0x19844ba8af9131a 0x2144405850b0df2 0x192c0ea872b116a))) (q (q (w 0x7cc382899f0b3e 0x105438b852b01ae 0x1dec4cb8af71322 0x1bf458d89a101d2) (w 0x5f44cd889b0d76 0x65e38487071326 0xa440d880dd1741 0x14ac0cb868f0d0e)) (q (w 0x3a438b8b330882 0x266c35d864b10ee 0x1bf4384889b02fa 0x5f632e899081d3) (w 0x355a0cbc6531331 0x5e62bd857502f2 0x7ce4ce83231319 0xda217cc6ad1335)))) (q (q (q (w 0x226e37f8865825a 0x19224bac5970e55 0x61c6724a4589a2 0x2c7e36b87669583) (w 0x2f4600e84810489 0x306e2688401090d 0x2bf602b8afd0e89 0x332e31382930485)) (q (w 0x1a223dbc7b70f85 0x2162665c6851996 0x15c00a8013002e 0x16fc2e1806499cb) (w 0xa640fc45bf80ae 0x170e380864d122e 0xf341b182950ecd 0x34ee0ae8ac0852b))) (q (q (w 0x350e2c485310b02 0x2e2c3254d5789a6 0x2e2e02b83130c9a 0x33c602b801719e1) (w 0x1a1a302c6db0c09 0x2d9a6aec0570d42 0x59c1d14d6b8b3e 0x305a6bac26b1ae3)) (q (w 0x76c4f94c1780ae 0x12dc2934d7b9356 0x327a6bec6fd096a 0xbca64fc057002e) (w 0xcd46634d8184da 0x1e8408887ac9b07 0x361e2a385249b0b 0x15c2dc85b500c9))))))) (q (q (q (q (q (q (w 0x362e34d86889b13 0x5c00a80410c9d 0x363602b896f0026 0x1b146c7c4390c9d) (w 0x13d427b8a289b23 0x232e02b88ca9453 0x192350c0570d41 0x15c536406580ae)) (q (w 0x233602b88cc94db 0x234a468c05711a1 0x15c46b48d380ae 0x2d8e02b8b6291af) (w 0x238a46dc05711b5 0x15c5cd48e380ae 0x23a602b88e89737 0x4a00bc057002d))) (q (q (w 0x15c00a401380ae 0x241602b8904802b 0x24ea491c0571245 0x15c51d493b80ae) (w 0x21b602b886c9477 0x29321cec0570739 0x15c0064a4d80ae 0x2d1602b8b44801b)) (q (w 0x2e1a5a9c05716a5 0x194c64c405780ae 0x32660628942970f 0x6241ca823506c5) (w 0x35426c9c13900ca 0x75e19082bb03ae 0x2d863aa8adb16c1 0x2faa6cac0e31491)))) (q (q (q (w 0x2fae3088b7f0d22 0xbca5a9c77916a5 0x2d125e3c2ed178e 0xe544744d978ed6) (w 0x366e234879e9b33 0x36761cb839500c9 0x22ba11ec23d0029 0x1a945264d659aca)) (q (w 0x36863a487451b3f 0x1d1c3a285c91499 0x36962ad8c029b47 0x235c3858d9f1b45) (w 0x369e3b687629b3f 0x14a2622c3951889 0x53463f4da98a8a 0x28c45b2825515ba))) (q (q (w 0x22d44618d4507d2 0x1920a6c385103e 0x160c2c0812d08fa 0x58c25a806484ab) (w 0xc4a56ecb8117ca 0x3344684c7f83e2 0xe4c4a38dab85de 0x1d0c6d54dad8e1a)) (q (w 0x1acc6ac47438e1a 0x36ae57a85f69ab3 0xe8a6d7c3cb0ecd 0x16fc2914db184d6) (w 0x7dc5664db38ab2 0x2b1c6144db58c96 0x188c310803c9b6f 0xb0c1978c2a9b73))))) (q (q (q (q (w 0xd3c2c58cf49857 0x28ec2984cf58fce 0x4c0204dbb83ee 0x307a6dec4410886) (w 0x1e826dfc2c3065e 0x1b1c52447e18fc2 0x3ac2984dc18d8a 0x4c00b888c9b87)) (q (w 0x36e60758db8911b 0x11043284dc5951a 0x37265c4864c9b8f 0x2e6c1e383c91b19) (w 0xe141f44b9b8886 0x11761e9845c9b97 0x363a6e6c4410081 0x7a422e4d8f8daa))) (q (q (w 0x10d450d445d859a 0x37462a18bba9b9f 0x1d8c3af83d314d9 0x374e073854d0a5e) (w 0x1cfc65bccb7069d 0x197c4bd4dd586f6 0x367e3b58d9e92f7 0x4ea6ebc70f0e05)) (q (w 0x10ec327413b82b6 0x329608b8ca49bb3 0x361a6edc0e10a61 0x334a6eec70f01a2) (w 0x377e294852b0886 0x29346f0c1cf05d5 0x34429184b311d2 0x378e38685471bba)))) (q (q (q (w 0x1d9a6f2c54718d5 0xb143904de78d9a 0x1a9c62147218e1a 0x544464de98732) (w 0xee41dd8a24911b 0xeee60b88648773 0xb14343869d11b6 0x19423e890490cb)) (q (w 0x37b631187029bd7 0x28126f7c4ad1401 0x35ec4c04d279a4e 0x282c50889889af7) (w 0x37c61598b089423 0x4da6f9c0551389 0xf4400a4df582b2 0x6242c24df787a6))) (q (q (w 0xa6c14986868b0b 0x37ee32b897c9bf3 0xf3c00a4dfd93ba 0xe144584dff879a) (w 0x380e0e682709c03 0xe8e03080630745 0x38164eb86551405 0x26c26fac0af1be9)) (q (w 0x1d5a703c3290636 0xcec1774e099182 0x281c3568a009c17 0x3ac21e8040940f) (w 0x14ac075c5291492 0xbe617c89989c1b 0x1d6a707cd25131d 0x2141ea4e118d5a)))))) (q (q (q (q (q (w 0x2a5654a88e09c27 0x43608283070219 0xd3a52fc2b314bd 0x38564e1899d0566) (w 0x113270bc2b31ba9 0x31bc6654bb7976e 0x305c1794c6f8536 0x386e54f87549c33)) (q (w 0x57470ec189026d 0x6245b485889c3f 0x387c2c44e218106 0xb34167807e9c3f) (w 0x162400d8e1c9c47 0x109c49784210b72 0x2d403d44278966 0x1ec16780b49c3b))) (q (q (w 0xbb2712c18b0312 0xa6c3af4e278662 0x5940b382f29c53 0x279422689dc9c57) (w 0x16cc0324e2d93be 0x38c602a89c69c5f 0x387e00d84851c3d 0x1c0c48f82c900f5)) (q (w 0x38d60c58a489c67 0x1d7a70cc2c51c31 0x387271bc52914da 0x23f270ec7010c4e) (w 0x38e638182d305a2 0x135a71dc2390d15 0x2d9c608475d8eba 0x16b45a84c118e5e)))) (q (q (q (w 0x38fe00981369c7b 0x1602720c3ad1381 0x390e49784210966 0x39164db853b1379) (w 0x1ea69ccba71a71 0x37c01e4e4799be 0x4c4723806481bf 0x8f43434e47824e)) (q (w 0xdec1a9423d8c4e 0x392e642834c9c93 0xd42726c3b31345 0x393e1d68937190a) (w 0x2d42728c4d316d1 0xcd418745198a32 0x39563298a009ca7 0x1a1a72bc13100f5))) (q (q (w 0x1cca119c6d30466 0x194c42f4e59833a 0x39762cf89f29cb7 0x22fa056c0ad0079) (w 0x26c25a3ca4f168e 0x1f840e34e5f8572 0x1f8654988d8838f 0x4ac549c23300c9)) (q (w 0x9fc1164e618026 0x2682731c353069e 0xeb44df4e658652 0x26f42cf89b89ccf) (w 0x33f44e34e69938a 0x39ae058803c99fb 0xc52736c6ad1ccd 0x390218ac96f1492))))) (q (q (q (q (w 0x31aa720c7571cda 0xeb44db4e6d8ab2 0xdd41c2898e9cdf 0xdd45b2898e9ce3) (w 0x76c6064e738e5e 0x35966b287e6981b 0x1d8a6a9cd530fcd 0x397450047718ee2)) (q (w 0x26b273ac9dd1cbb 0x20c6fa4e778752 0x16042c18b691cf3 0xc3e0fb830e9cf7) (w 0x26126f5c6bd1bd5 0xdaa73eca050cbe 0xecc4d64e7f8482 0x3a0e1d989ae9d03))) (q (q (w 0x3a164c186ad1309 0x1a2a73fc2d11cfd 0x1dbc603436186c2 0x3a2658989ae9d0f) (w 0x27fa50bc323142d 0x2732745c9d30caa 0x7b414e45398a72 0x3a361d989b0853b)) (q (w 0x3a3e4c981c312f9 0x276a720ce410ea5 0x2702748c9c90a76 0x1ab47444e938d22) (w 0xb143814e898ea6 0x3a5e16187029d2b 0x288274cc2610d15 0x2d944cd4e9b8d7a)))) (q (q (q (w 0x3a7e1d68cfc9d3b 0x27f2750c3851339 0x15342944b6796ce 0x5c09985889d47) (w 0x3a9e13583a49d4b 0x2b641b482930489 0x3aa62c484a9182e 0x14e674885370a71)) (q (w 0x5a681c0631a05 0x11fc03f4e9188fe 0xad40ec87a69d57 0x1adc3d441bd837a) (w 0x5c52484be83b3 0x1e9e36088de897f 0x1e9a46fcb050a61 0x16bc7174ead9bf2))) (q (q (w 0x3abe0098c9e9c5f 0x34a437f800d06c9 0x12a42eb400d8dfe 0x16246c48e2f02ce) (w 0x4d452c8d2906ca 0x4b423c80649d63 0x149223cc5830b02 0x10cc2034eb3815a)) (q (w 0x4d47548a589d6b 0x2c8c3aa4ea9858a 0x1e0616987809647 0x217c64f865919e1) (w 0x3aae7558580993f 0x327e1e683cf193d 0x3ade4e4859f1399 0xf3c1e68013193d))))))))) (q (q (q (q (q (q (q (q (w 0x3ae675b89d4993f 0x283275dcd890b05 0xacc1a64e8d9d1a 0xc7c4d24ebd86f6) (w 0x5742c44ebf9322 0x28662ae8a189d83 0x2702761c8831189 0x2baa762c9bf0d5a)) (q (w 0xac44154ec78b5a 0x13bc2a486009d93 0x3b361c183e89d97 0x252a50cc70f1431) (w 0xe342d4494b84be 0xe245df872e871b 0x22a43cb889f158e 0x2efe11c80648b53))) (q (q (w 0x1e142d283890e5d 0x3b3e2ef85e1144a 0x3b4634c83870e59 0xd941b1812d177d) (w 0x32be1bf8cae9da7 0x3b563868a4d0e99 0x33c276bc4eb0971 0x16d425c4cf18026)) (q (w 0x1a7423e84eb083e 0xb1460b8ed29db3 0x18942428eb49db7 0x380e11b8e029d6b) (w 0x17da76ecd8904a9 0x3b7e51284e10322 0x3b861e483c71d5d 0x248a771c2d31d61)))) (q (q (q (w 0x19a2491c62705a2 0x211c76f46698e16 0x8e40e782709dbf 0x192772c38f0556) (w 0x16221ddc2c50776 0x29c40094ee7825a 0x2242538c2d31d62 0x192448c01f0b3e)) (q (w 0x93a758c47d02ca 0x1f9c4db4ee988fa 0x3bb63f389be9dd7 0x3bbe312848504c5) (w 0xbc00a86c10479 0x1fc2444ef18c4e 0x1a641be872c9de7 0x1e740ec875486fb))) (q (q (w 0x177c2f0837f195e 0x3b9634f8ee483b3 0x144c28580bb1705 0x1e6635587989707) (w 0x168e2d186970e55 0x94a657c37d195d 0xca41f34253859a 0x1c041b44ef586de)) (q (w 0x3bde1ca82391c76 0x125a77ccd9d0e95 0xb4c3814efb9a46 0x5c68b4efd9762) (w 0x23440ad85829a2f 0x1c2c46b87451dff 0xacc3ec4f018b6e 0x3c1614983649e07))))) (q (q (q (q (w 0x226e37f889b025a 0x3bc2783c2d106d1 0xeac08f4f0991b6 0x1a74774435386a6) (w 0x3c2e2ae8c6a9dd3 0x2fa756c6fd1d59 0x2d8c3a24f0d8146 0x3c4618f8b769e1f)) (q (w 0x192131c2631db9 0x66c6284f13839e 0x3c562b1833b019a 0x1fa78bc3291331) (w 0x32446594f19826a 0xa440d881fc9967 0x3c7637c85fe9e37 0x250a0cac16f0329))) (q (q (w 0x38401e4f1f819e 0x275475c8eea9e43 0xf34491807c9d73 0x3c8e1e887609dd7) (w 0x2e4e71f80171725 0x20aa792c8a312f9 0x30344d84f278572 0xbe46d802e9e53)) (q (w 0x98a795c76b11c9 0x3b0451b42638906 0x149a760c483005e 0x37d2796c5831bea) (w 0x3cbe2c185270312 0x2e865d0837b19c9 0x2772672c4a90b11 0x55c71f4f318b3e)))) (q (q (q (w 0x39747764e3f8302 0x3b8c03d4f3393ba 0x3ca44ff4f35879e 0x295e23e8a569e53) (w 0x8f611e8e6100f9 0x2fe42c484a90b05 0x13546ab4bf98162 0x398630789989aaf)) (q (w 0xfa413a816d1505 0x20c7094a8387ce 0x3cde26984889c27 0x32da79cc87d1335) (w 0xae41ba89570752 0x3cee409834e996f 0x34ee2c08d3b0b11 0x268279eca631d5d))) (q (q (w 0x2c1469d42f985f2 0xbca79fc52b0a52 0x275a7a0c26504ce 0x26da7a1c9e5082a) (w 0x6fc5414f458caa 0x226644c8a849507 0x25e27a3c6571301 0x1ecc2854f498cae)) (q (w 0x3d3602a89be9e97 0x275c7a7c6611315 0x183c20a8f4a9ea3 0xd0402a8f489ea7) (w 0x3d5e1a080549eab 0xd0469c8d2505bd 0xe1445a88011a32 0xc647ab89c51ce6)))))) (q (q (q (q (q (w 0x3d567aa87249a4b 0x1c947aa83411e99 0x2ebe5d787090aa6 0xabc37c8a5d05dd) (w 0x1c8c5868f5694bb 0xcf47a44f558aa6 0x3d64692898e9eb3 0x162c2a987231eaa)) (q (w 0x3d6662880549eab 0x31444d18e0f12c5 0xe1445a88011a32 0x5847ac89c51ce6) (w 0x34ec25485d702ca 0x1c640748f3f0a56 0x162c7aa87090e2e 0x154c5e14719975e))) (q (q (w 0x2c365868f4d1eab 0x346406b87351359 0x2c3438b80e90a56 0x162c5008a031cce) (w 0x24da38ccbaf0e32 0x1a6446088bb03b2 0x375440888170d2e 0xeb42c1810f1612)) (q (w 0x255449089930566 0x25e20ecc9b911ce 0x1b9432b8465008a 0x55c2448ef11eb2) (w 0x100426888fd00c2 0x3540588ac1030e 0x160c61785811e7e 0x154c392852b0a52)))) (q (q (q (w 0x3412058cb1d0e32 0x154c4d680d58636 0x26641598ac71a32 0x280c73a8e671dda) (w 0x2c7405889bf1402 0xde01b814c8163 0x27920abc7db0299 0x32a445941d983b2)) (q (w 0x14ac06b8d25131e 0x22d440583190aa6 0x38c239ac59f1ce6 0xcfc0ec87350682) (w 0x12b20ecc0b10e32 0xd046f944ad867a 0x76605881d9095a 0xcfc69c8d051359))) (q (q (w 0x3bb45638d190aa6 0x28045018e751cce 0xcf47a344ad8632 0x12b40ec89bd1eae) (w 0x4dc2c140b18162 0x341c79b80610952 0x14c20ecc013002e 0x12a479b833d8802)) (q (w 0x6240c585890b06 0x1dbc5ba876303b2 0x2c453586cb1636 0x62c46f85888163) (w 0x7662a784bf0312 0x12b615c8d311819 0x315a38ccf45137d 0x269239ac0b10ef6))))) (q (q (q (q (w 0xfec71e4b098caa 0x1804080846508c6 0x2c363bd84ef156a 0x1cd42b283411686) (w 0x19844db40b18162 0x2c34392473592f2 0x384c3b34b0d8ef6 0x2ebe1a08724963b)) (q (w 0x2eba56fc56515bd 0x1b2c0ec4c578aca 0x7663af876316ea 0x13c2692c7c9023d) (w 0x1d1c13386f3099e 0x16ec2de88cd11a2 0x1c143ba886c9bab 0x21b455d8dd490db))) (q (q (w 0x21b605887050eea 0x16c45ca8eff1031 0x2c4382877510da 0x20662a78aa08163) (w 0xeb45f88c8514bd 0x2e5619f8bb890db 0x27f2642c09f1cc5 0xa941f54df38ca6)) (q (w 0x39d632989c29c7b 0x1d6277fc6531405 0x17d279fc3b50d6e 0x23c1f74f458322) (w 0x9bc02b4f47811a 0x1ca61fe872880af 0x2f4269ec4931a79 0x1c1c6d24bd1810a)))) (q (q (q (w 0x3a7e1a28e9e9b4b 0x28ea49dc6271275 0x1c3457e4a3b83ee 0x368e3868da295fb) (w 0x2b725ccc6231731 0x387c437426f84de 0x39261598e4895bb 0x3baa0dec6190379)) (q (w 0x16e478f46198da6 0x170e00e85c29dd7 0x310273dc51b1cf5 0xb146d64c41858a) (w 0x3c7e2208ea29b5b 0x37523efc0270fbd 0x364c09e4dd58b62 0x2f1e3878bc6827b))) (q (q (w 0x29c244cc31b1131 0x13241fb4a71826a 0x37a44718da087ef 0x1d7a6c9c70d0ef2) (w 0x15c1374f4d8d9a 0x378e19d8de284df 0x3bda70ec6251c39 0x17a400146a38d46)) (q (w 0x4f600c813c9def 0x1d7272cc0451cb1 0x2ec286475d88fe 0x2ec2d0850c9eaf) (w 0xeae1d58a5e9eb3 0x31562b184ef18a9 0x2f7a7adc5671805 0x6fc6564bdf8eea))))))) (q (q (q (q (q (q (w 0x32b618d896305c2 0x21c27aec65712ed 0x21c60098017002a 0x1baa7afc50705c1) (w 0x182a607c6f1181e 0x2eb452e460b8ac2 0x2eb65518ac71056 0x7f27b0c1930179)) (q (w 0x3d8e10e82190516 0x2b7a644c2b91911 0x2c845b24adf8ef6 0x1214120807a9ecb) (w 0x122400e82449ecf 0xda40b28a711ece 0x12a462d8d030bae 0x20409985830b12))) (q (q (w 0x95462d889a94e3 0x226e756869f11b6 0xbe2418ee7005d 0xac41d9831b02ad) (w 0xe9c355892282af 0x1d1a773c7570ea6 0x16ec2de8d9d11a2 0x1a327b3c775168a)) (q (w 0x18643128f69890a 0x3a9230cc6d3047e 0x159c5e14f6b890a 0x2047b58f349edb) (w 0x35ca79ac1331cfe 0x186630c82d3026a 0x19b26b9c3cf1e69 0xac43ed466d9762)))) (q (q (q (w 0x2d166ea8b449763 0x1926eacd290489 0x8fc4324a5794ae 0xab43764f358d82) (w 0xda47748c169edf 0x219435f80150266 0xb1431382411e6a 0x3ba615e878690cb)) (q (w 0x35a2554c76f1551 0x1f6c28582bd0576 0x36c1824d6990a2 0x3dc609685d69e6b) (w 0x252a7b9c5810b12 0x318c3974c5f98be 0xf401f83129eeb 0x2cd60738b348627))) (q (q (w 0x26125bbc31b16ed 0xc5a7bbc9fd0cae 0x34d42c141b5836a 0x9141b34d358b12) (w 0x3dee5b2898c9ef3 0x3a247bece810ead 0xbc53884be9d13 0x1c143ba8b44897f)) (q (w 0x30de1688c36968b 0x1bfc37e889b097d 0x3a7225fcb451eaa 0x3d7c3974d6b9ad6) (w 0x341456387ff1056 0xac41c283b30636 0x2dbc5d28b091d3b 0x26b474e8a009613))))) (q (q (q (q (w 0x324a584cb6f1612 0x2e961d982b10636 0x269c4f1838516fe 0x2c2c0748b0913be) (w 0x2d1425f85530682 0x2a7474444bf9a32 0x381466d84be9613 0x14ac5388a48897f)) (q (w 0x226e37f889b1776 0x3122585c6911335 0x292447e82a903ce 0xd04538843301c2) (w 0x2a845dd85290a56 0x3d5438286ff0a9e 0x12fe5a181e7897e 0xab25a2c66113a9))) (q (q (w 0xab637986e9051e 0x30bc2958eb51e41 0x153c7b38c371777 0x3c141b44cdb897e) (w 0x13ac2448f729c0b 0x3d421b843319c2 0x3d9c617852b0a52 0x35aa670c54f0e46)) (q (w 0x336c6704d6b8b3e 0x3d744d64cdb897e 0x34b46fe8b6f1d3a 0x153c0f3889b1bde) (w 0x1c1438480e9097e 0xb520f3cd1919b6 0xb5600d801d080a 0x26020f3c1e70161)))) (q (q (q (w 0x10164de89ab181a 0x86a25fcf331401 0xc520f6c2a903da 0xf4298431587b6) (w 0x25943cf489b8082 0x33c23cfc8f71262 0x20c53848f78cc2 0x1dbc0ec871c99b7)) (q (w 0x38dc3b14ce183ce 0x1c2466d876f03b2 0x79c05886ff0e0a 0x159430040b199c2) (w 0x2040418f6a83b3 0x3b8c73f807a83cf 0x3dd266dc1e70266 0xfa2670c2b10636))) (q (q (w 0x38bc12a4cf182e6 0x37be3fe89629a5b 0x11e271bc4090c71 0x9b40e944799c5e) (w 0x315e3bd8c5683a7 0x1a447414e7f8162 0x39fe73f8b429d07 0x1f2643c2b1190d)) (q (w 0x3ad6702878105a2 0x116a782c6170ce1 0x1aac02c4f3389a2 0x152c5868e7e9ebf) (w 0x195442f40b18162 0x1096212845a961b 0x135632584d50c99 0x1922522c4d31489)))))) (q (q (q (q (q (w 0x170a73fc64d1712 0x37245a345c3886a 0x1b7400b80150082 0x226a5a3cee319b6) (w 0x226a6e4c6210c46 0x19327b5c017002a 0x29da01fc03f0082 0x10fc5154a77858a)) (q (w 0x3d9e3828f669ee7 0x4cc53b8c5b06cd 0x19243638b89048a 0x3d9c68180b10c9a) (w 0x22fc0968aac9713 0x3b8c5a386bb11b6 0x39fc2008040917f 0x2d1e2c085830266))) (q (q (w 0xa2c25b84af0dd9 0x1b1c096864b0bae 0x2e242008ea50b12 0x2c445f803f168e) (w 0x32145cf671dc6 0x29e46f680150266 0x3724599828b05a2 0xa2e0588f671dc6)) (q (w 0x22fe3378ec30ea9 0x39fc4b98a6d0c95 0x29c653b8a7094db 0xda253bcce517d9) (w 0x13445cc4b89846a 0x59c3c044d389a6 0x1ea5f6c5d7048a 0x29c42c482d3067a)))) (q (q (q (w 0x2c4536818b0266 0x3c6219ecf670516 0x29143248589087e 0xcf6058833d0d8a) (w 0x10fe4d58a85132d 0x160a62cc06118b1 0x29c45364ce598b6 0xcf41688f670516)) (q (w 0x7d41ee4a718162 0x29e4538808309aa 0xa2e058828b067a 0xcf609a8a7714b1) (w 0x340c042847517d9 0x4d452c833d0b12 0xa2c311861f1b92 0x1a1a145c0b11ece))) (q (q (w 0x34b4538c2390d3e 0x315c0fc4a778d76 0x343268bed8792 0x3a9438e81330802) (w 0x1bcc36385fd002e 0x1dec13380570dd6 0xcf45a3803f08f2 0x34b6058828b14ee)) (q (w 0x2225f6cbed06c9 0x4cc5f682cb18ae 0x192473f864d0d8e 0x2fb669680b10516) (w 0x17f41b186ff0e39 0xa9c5a7823114da 0x2fb2118c77b0102 0x34b41188ea50802))))) (q (q (q (q (w 0xcf401f8479168e 0xfe14580b114ee 0x54118c1331a69 0x29dc01f801d14f2) (w 0x1f6a01fc28b0162 0xb762ea863905ba 0xeea23cc4431add 0x38bc0ec4a77839a)) (q (w 0x13a437886e904d2 0x2c401f877b0d8a 0x1bf46a5403f8516 0xfe145803f0ef6) (w 0x26ca0eccdd506d5 0x2f6c3a9428b8766 0x2d3e53c8014968f 0x20403d82d303b1))) (q (q (w 0x2fb61ee81d897b7 0x2dda466c8cd18b5 0xf3458f4c5b9016 0x2dd43618d8c963f) (w 0xfc058876f1d0e 0x33946818f789a5b 0x2040ec82c50b06 0x37b2672c133079e)) (q (w 0x1da46728d4b85a2 0x325c6f38771001a 0xfc69683cf0266 0x1b3c346400d8162) (w 0xcdc5c58c1e8ed3 0x1b3c573477183e2 0x162416a8d348d9f 0x300a16ac3d50312)))) (q (q (q (w 0x1a32573c7070abe 0x24bc344892f110e 0x157c3838092910f 0xf544b98ba28127) (w 0x5842914ba39c26 0xea0afc19d02be 0x3c62696c013002e 0x120c13185890c4a)) (q (w 0x2dc17d4d6f8da2 0xac418d8c6285f7 0x3382015c3850056 0xf443b34c63870a) (w 0x3a442698ef29bab 0x1b0c53544d39a0e 0x39fe36a8b1c9c5f 0x34d42c48401122d))) (q (q (w 0xda2748c7670312 0xb1470c838f04be 0x3b0e0c983e89d4b 0x122469a80611581) (w 0x1a4450540619a76 0x1c2c6cb4ee3940a 0x18847b980169b2f 0x3c063b58f009de7)) (q (w 0x3cbc0c486fd14d9 0x197475f4f198b06 0x3c6437e8a449d7f 0x1d9a522c5811e5e) (w 0x3afc38a4f198d86 0x3a460418e909d7f 0x363422185470a51 0x3cbe3618b1f14b6)))))))) (q (q (q (q (q (q (q (w 0x1d9c2c0892f1489 0x1c0a7b3cf2f0d86 0x184059852b0a2e 0x16e432884411a6a) (w 0x134a7b9c76712e6 0x2142218e7f1b86 0x34d40578d869b87 0x3dcc37e86211b92)) (q (w 0x3d9c21385b51b86 0x3a4479786c30ece 0x296c6c644278d86 0x1b3430f8b1f04c6) (w 0x29165228de684c7 0x1a1c58fc25d0dd9 0x36242da88db09e2 0x1b347218a450b72))) (q (q (w 0x1dcc6f3826315ba 0x109c7a6861f1d82 0x109e32e89ce84c7 0x3a2c1318a458ca6) (w 0x3042131c26315ce 0x2ce44d64e438b16 0x73c10e4e7f8ca6 0x19544e94ec18556)) (q (w 0x3ca419d89869e5f 0x196e32d89869e9b 0x1a227b3c3310621 0x32dc4d64b1f963e) (w 0x3dce3298a01137e 0x35ba7bcc6f9069d 0x35be368848314f6 0x11f409388db1c8d)))) (q (q (q (w 0x3dfe43785810b06 0x3aba76eca711db9 0x15742904f819ae6 0x127424c85f29f07) (w 0x10c4168d3c893b 0xf3c0998d288087 0x13442008d34905b 0x26640e089be9a7b)) (q (w 0x381c0f941c19402 0x20c2418d0683e7 0x360602b8d809f0b 0xa72403c70f100d) (w 0xd0c083429d8552 0x1140f64e599cb2 0x1141a14f87866a 0x261a7c4c1070e66))) (q (q (w 0x193a640cb871902 0x11410b4f8b8d86 0x3e0a7c7c1ef1f1b 0x160c3b383cd1bea) (w 0x3e0e365808104c6 0x3e4636583cd0ecd 0x3204687c55d1a1d 0x16e409b8d3d122e)) (q (w 0x2047c88d070912 0x1b2c0428f830b6a 0x396209bcae704c6 0x37d472cc19d0aba) (w 0x4dc00d8bf91a6a 0x3e0c2dc8f911baa 0x98c04280810d96 0x139c799413795ce))))) (q (q (q (q (w 0x5c00a88fc97f3 0x4dc2ae8dd11e67 0x2fe42c44f8384c6 0x116a5fcc33d026a) (w 0x16243b18d3d0dc2 0x3e0c09983cf14b6 0x2fe6131855d17f2 0x14840678ac10a55)) (q (w 0x2fe413185830aba 0x3e0e1ea87669583 0x6247c9cd3d0b11 0x3a446408d0f0ece) (w 0x2fe409b8ae71f06 0x14743994e9184c6 0x1d8c66c82d5030a 0x343c02284650dc2))) (q (q (w 0x1b0c3648c811726 0x2fe409b8ae71d22 0x157456085b50b72 0x3c5a09bccd104c6) (w 0x37445b442d58ca6 0x1b8613181370b02 0x1d9c1e68dd11491 0x146c52d8e5904c6)) (q (w 0x2b9c6d786e10b72 0x3cca370c263026e 0x162419e85150266 0x394436586c90b02) (w 0x3202370c1370dc2 0x118c37e8045159a 0x39ec573855d1286 0x21404184d10dc2)))) (q (q (q (w 0x4dc2c08b6909ce 0x18472c446384c6 0xc3450e49439c26 0x32042bf8d8f09a6) (w 0x11640228e2309ae 0xf440868b9308a6 0x1d9c710819d1286 0x98c20f841b15ce)) (q (w 0x14542dc86e11cf6 0x1cca086c13708c6 0x38fc6408453808a 0x1b2c36485891a76) (w 0x39ec08686c31ca2 0x98c09b8ae70dc2 0x363472d8eae821b 0x4347858262826f))) (q (q (w 0x98c50c810c88c7 0xec01e873289a7 0x20b40e68135033a 0x98c1628e191d4a) (w 0x116437646e18e1e 0x2e4c3998d81054e 0x16e4387819d0166 0x34d428d85b51b12)) (q (w 0x1d9a059c41b00c2 0x146c37080b31c42 0x16d413184d30836 0x43423185b91b12) (w 0x106c28d86e1163a 0x36242da826309a6 0x2ce08684630b72 0x202c5c38f4d1385)))))) (q (q (q (q (q (w 0x25c5088e43116a 0x162469d8e3f11da 0x1b0c72886cb0d92 0x2b9c78085150166) (w 0x134c20d851b0dc2 0x16e46c485b504c6 0x2e4a04bc10d08c6 0x1d9c3768e2109ce)) (q (w 0x6d2059c2631baa 0x1b243148d3b1bee 0x3d0405986c31ca2 0x25c1618e971b02) (w 0x134c20d851b0dc2 0x118c2dc8d890b6a 0x25e086870f04c6 0x33c46d82331bd5))) (q (q (w 0x157428f85210dfa 0x1f2059c09704c6 0x43664c8eeb1e12 0x6d637382890d0d) (w 0x1baa119c8db1525 0xa9c22b4289854e 0x29b222cc8db00ca 0x2040428de70c3e)) (q (w 0x134e3478f7288c7 0x1164095807d1de2 0x37d40878ed90a46 0x134c11e45158102) (w 0x21476c85150dfa 0x375423186190102 0x43c04b886f0d7a 0x98c0598f010b06)))) (q (q (q (w 0x43437e823c8167 0x26c41d48e170d1e 0x2b9c4ce89c31416 0x2141318ed91e02) (w 0x1af46ea86190102 0x160c087809710de 0x247c03e40b38166 0x3cb429184590256)) (q (w 0x160c6fa80b30e1e 0x2041318ed910de 0x1f604b86bd0c32 0x14a4295844f1d65) (w 0x3bc437e86ed0a86 0x236c1198eef054e 0x20403e85b91b12 0x98c04b8ed90d7a))) (q (q (w 0x28dc573813680fb 0x25c35e8f7f00fa 0xaac75382168167 0x1d9c2bf8c9f06d2) (w 0x1c044b78d2d0d12 0x3b746b982391b1a 0x337c7808ae71ade 0x362435e85b911b6)) (q (w 0x139c2418b1e821b 0x3bbc009889a826f 0x16e446d813719be 0x1f405986bd1b12) (w 0x3e2209bc09704c6 0xf4c684855d018a 0x4dc03d8767030a 0x1f45738263021a))))) (q (q (q (q (w 0x16e446d8cdf1dde 0x2cc6c480970d7a 0x2d40c5876680fb 0x1ec72382c90196) (w 0x98c76c807d026e 0x16e446d8cdf1dde 0x2cc6c480970d7a 0x1ec3b98ec680f7)) (q (w 0xffc211407b84c6 0xca43488e0080fb 0x27844ef899313c6 0x2ce32e89b6812f) (w 0x357a086ce5d16cd 0x358c4d641378652 0x8f632984bf0467 0x1b3a131c65313e5))) (q (q (w 0x100468343ff8c3e 0x113e00d86210ca2 0xd2a22cc3710f09 0xd2e1b883e70492) (w 0x28021b8c6cb14c1 0x4363298233021a 0x182119c43319e5 0x14e4294852b0866)) (q (w 0x3ae225fc07b0a66 0x36c410a44d38cba 0x3afc4bd83191c16 0x134c45a8ae50e2a) (w 0x373437e87010256 0x37d421d8a7914da 0x113c0308d350a62 0x375404284bf0102)))) (q (q (q (w 0x1b2c3b3828d052e 0x18603d8f9106e2 0x21425fc4bf0479 0x1ec11e451580f6) (w 0x15fe1ba8cf48a37 0x1b2c6ea80610a29 0x15fa030c3711f22 0xae444f8ac71022)) (q (w 0x278c4dc89a71672 0x118c28d451580f6 0xdc403086d31baa 0x14dc4de451b9f22) (w 0x14dc131457f9372 0x146c314cc210c33 0x18603d806108c6 0x261a28dc6cb0ecd))) (q (q (w 0x3ca407b80f91746 0x34f422785310a52 0xa6c04080851a6a 0x16241e689c3052e) (w 0x11943728ef081ef 0x274c2a880451776 0x27fc79489870caa 0x3dc56e846316a2)) (q (w 0xae41a7810f0b06 0x1d7c1d380811362 0x22d440583750536 0x270c3f388af101e) (w 0x282c2cf851b079a 0x1ec1b889e113ee 0x18628d83d100c2 0x18405886d714d5))))))) (q (q (q (q (q (q (w 0x10544e9406180f6 0xb0c0718f6681ef 0x1dac64b8f3c86e3 0x118e12f8244889f) (w 0x146e37e86231155 0x293a367c6bd0ecd 0x379c366861f07a6 0x6c60d881f88daf)) (q (w 0xbf42cf87e71345 0x2b1c51e893f087e 0x284c38a889f113a 0x236c66541f99a72) (w 0x28dc2c48d030256 0x1b4403d843f9f0a 0x3c5c0e046e18906 0x39429841c18ca6))) (q (q (w 0x226a373c5891a7a 0x1cce1e78dff002e 0x4cc672801d1a69 0x1ccc63b8f6b105b) (w 0xcf6030807b067a 0x14c2399c0131ed5 0x22ae0c581891f26 0x23b603087331e32)) (q (w 0x31dc476833d097d 0x1ec03087331156 0x3c5c1928998897f 0xdc432989f31402) (w 0x2e1a192cc210166 0x34d4098804108ba 0x31dc19e83250866 0x14c445588ed00f6)))) (q (q (q (w 0x18439984bf01da 0x27ca192cf2b0263 0x3945a6433d880a 0x7e40ea8b2c86e3) (w 0x10160f58b2c83f3 0x1c5444f8ac709a5 0x14e401981030632 0x38cc11d8dcd080a)) (q (w 0x14542eb816503f2 0x16242c1853908fa 0x6140c48af70a62 0x1b5c1d38add0316) (w 0x1ec6f386cd0c3e 0x18439983251ae6 0x14cc11e40338262 0x35cc019818b0a56))) (q (q (w 0x18439981310d9e 0x1b3a019c07b064a 0x1ccc098803307a6 0x1cdc336403380c2) (w 0xca098cd070b02 0x355c58e41f994c6 0x370c23a8b408477 0x1e0211ec0830886)) (q (w 0x340c1228ea9119a 0x18403d807f14b2 0x9143118648848b 0xc9622186d51de6) (w 0x30bc019808300c2 0x25a22ec07b03f2 0x4346104097821a 0x7e401984370a72))))) (q (q (q (q (w 0x3dc2086c45d00f6 0x11fc3ae858909ca 0x11fe03d807f1d56 0x1c0c0d782f1012d) (w 0x1d9c3af847f05a2 0x3e429981f900f6 0xcc22e8efd01e2 0x1b2408685290a62)) (q (w 0x317c53b40978066 0x135a0d7cc1705d6 0x11d42c084af0d92 0x91407c80f1035e) (w 0x25c37e87111456 0x7e4617803300c2 0x434294853100f6 0x3c646d8a42812f))) (q (q (w 0x4b409a835f00fe 0x120c567840d14f6 0x1fe01980970da2 0xcc03f86c91b5d) (w 0x25e019823b00ff 0x110c6e184751a85 0x82c14140f98106 0x256c19882eb0206)) (q (w 0x37d40958711033a 0x643368d031ae2 0x341c2c085891a76 0x3e4041807b09a2) (w 0x3e66ab87670dc2 0x3e4081c0e70a61 0x1fc019809703f2 0x11041188eae8067)))) (q (q (q (w 0x184227407f8886 0x20b475740978066 0x3e6019806100f6 0x1fe03f84371d15) (w 0x3e40418c2f0649 0x436030807b012e 0x27fc32a8cf313a5 0x18407c807f021a)) (q (w 0x223a03fc033012e 0x4b409a835f01e2 0x120c567840d14f6 0x18403f8f810da2) (w 0x274a03fc0970066 0x22ac63b409786e2 0x3c601980611d5e 0x8ec04184d10261))) (q (q (w 0x40c6ab875f047a 0x3cac03f80f10476 0xcc32a809681e3 0x18475788ed13fe) (w 0x110c74540978066 0x3e604b8033086e 0x3e429880e70475 0x2f204bc07f012e)) (q (w 0x2a1408f80f99972 0x192c28981d5013e 0x37ac1a7813f01ee 0x340c428880b101e) (w 0x3dfc15c88b5115e 0x26c429a87e706ea 0x293c36b89d302d6 0x187c221843b074e)))))) (q (q (w 0x1842b48de70d9a 0x282c2cf807f1386 0x27dc03d89e101e2 0x1112086c0970066) (w 0x3dfc3678e1f06e2 0x43404b807f0d7a 0x43603080331d5e 0x10343688483087d)) (w 0x13180f6 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,1008898684031033397),(5,15089733908562725355524),(6,136903896236219),(7,4612100382032457539620),(8,1387139475112747028),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,954869784503271508),(16,1153045214430625825),(17,7140240105511744186182476296159264),(21,4612172457768370216980),(22,1878054926387961875),(23,1058470171944542395),(24,75262569062031781549850772),(25,1148554259455500409),(27,172884212840928843907943289145971823394820),(28,1468216364308684866),(29,106663500726409),(30,106663500767378),(31,1144051209248342203),(32,109414427410578),(33,3320792278522405650501),(35,12080996517),(39,1342132618984276011),(41,15089778950057228369924),(42,1144037462735388731),(43,15906611389),(44,4686036005154961473596),(45,14020088499304699224117),(46,1441184869865873447),(48,140202766721199),(50,13691617436),(56,237708063293524588113007083526),(57,14942214005766452543494),(58,106390158035979637269012512),(59,1369127825113989160),(60,116561924382917),(61,17114554581),(62,124808798470341),(63,1148554259455500475),(67,1715905546915610656),(68,819753550150434983),(73,16711852213),(74,96725281459813916304801824),(75,1148554260126630107),(76,1396148323836420118),(86,106663500767381),(88,136904634491092),(89,109963646017594),(94,1243022086335799314),(95,1243039678521843730),(106,15348663880934410854450),(109,152834129715218),(110,106663500832919),(111,106664910143639),(116,16712114228),(117,7969817694242719645847),(119,15503990985),(120,1148557009845223643),(121,11363464596172608782371),(123,1117002666804420677),(124,1274547283727392786),(129,1622199),(134,9408956493459460047047),(152,77078319217914831934447802),(155,563016480049528885),(157,981888635099136155),(158,76472601789873624123146395),(160,176480005750844),(165,15495828025202067570717),(166,8518926508084899576100688876322820),(170,126033911165968225795260436),(171,2576175534295291583223646478450692),(175,9003020033048343486622),(185,210015244001311),(188,7018411948854286449054533474811925),(190,109963243364404),(191,130869688240410236721250326),(202,1297089471455658007),(203,126455917781044),(211,134155184283796),(212,127243058301481241373081635),(216,819750801170038951),(217,1396185707164639270),(218,9482698439805808025775),(222,15237474504785585840163),(224,76170812975764039258701912),(227,1541591888941272553707278082113540),(232,94569275629730),(233,130304208838818),(235,1396185707164540963),(236,70729171052474814881349786),(241,10846928735012546469922),(242,10847144907794660253730),(243,1058466322043068575),(246,828762948495548552),(249,136351657132089),(253,1035923583082487970),(254,1035927981531652258),(256,792319406362154828956076138533),(257,8670825501388973662362),(258,139653412798563),(265,29621708112329671178600470),(280,8634062628077182607519),(281,1646787),(295,1062978718233223331),(296,96725429042773705840017453),(297,855785096552456355),(298,1058466873409495212),(305,126458870571104),(311,136905104203965),(316,959370086871089316),(321,1035932928931324066),(324,1153052362329677997),(325,1135007170179334207),(330,1148521271623303343),(334,8781505963632006348969),(336,152834129715221),(337,1745046),(338,1369121227842879528),(342,1153051260938977448),(362,126455917781049),(366,127243427452557489923858453),(373,846777897163456660),(378,8781708652003919814830),(380,9371999958213174616116),(381,972852288517496853),(384,11437233557518980341782),(391,8523251547150365376687),(393,7158165463548002844818),(394,76774390441858018972123294),(405,1071986469458690123),(414,93700237531316250761035872),(421,792376528107145132633334587418),(425,52177918696914427649436388845980712978),(432,71335294344902343807885467),(440,1646751),(443,16711999689),(446,208915598368813),(447,1711436584387567645),(453,208915598319661),(454,1711436583582212125),(462,9445872510601205874844),(463,138551150198964),(464,14228742341),(465,138552223965370),(469,1414162722144378906),(476,118477608298068373619736582),(477,8080592741425252499626),(481,115463853326510728799469615),(482,115463853326510728799469599),(491,139650796044470),(492,136903493410975),(507,234990830374753901008364076009824521238251360695222278),(508,1843383),(511,129208119845033),(513,1035952722691031239),(514,1148544913740472483),(520,1769631),(524,1468229558850879559),(528,112163609419970),(529,116561655931074),(530,65289816615538114453618882),(531,126457259958374),(534,129208120066218),(535,12544348970109601751060),(536,819721658540924933),(550,1720444883825385534),(553,7859218291844841652372),(554,14027399318),(555,8781713147908308115632),(556,118779765956988535008526340),(559,15772475593),(560,7969948313477736579208),(561,1053937981793280162),(572,136904701649103),(587,7343049350197241128486661276581930),(590,12986944728738331992133),(593,128452353245149422426865732),(598,3800470677031586553897),(600,140753461944496),(608,210015244394575),(611,1711436584387780661),(615,140753327743152),(618,127008761307302),(624,1513254010252525640),(632,1008921229322191048),(652,134705007075522),(653,69823841733316148160954516),(668,1008922878186299481),(683,1153058410180911317),(703,8265096210405583953978),(706,990912328102305951),(721,208915598680141),(723,1387139475112828948),(724,1697925783156621341),(725,1947341606001797778061369811271684),(735,123709890928812),(737,8523301092793513304232),(742,1135030266232520916),(744,112161730027669),(746,3449189),(755,237713202851774099552966148102),(757,36573585139585928240005176),(767,11363577186163293044765),(770,1076490618170736800),(771,1139544861982859477),(773,9445854485756329402528),(778,1751954682080706564),(780,1035951067718426709),(781,1896074272699867186),(788,1035951073825595481),(800,13208440772759499882534),(801,1765455589385273416),(802,7748737161489540230007468514304082),(803,69823841800875090709463190),(813,1116985074618523721),(820,1139531666299625668),(831,72241988714110318246510746),(848,139104127639708),(849,9335110958272690364570),(871,17114685630),(876,12544276913065319637074),(878,1062978720179380399),(883,128657558593690),(893,237501088940082),(908,126457260490810),(912,1139513522209980564),(916,119860593516741),(920,97318457401512),(921,13825851550),(922,109963646402618),(924,1441184320042999840),(925,15973802179),(927,1711436585125765173),(928,31057991499217333532818073915550196949525066727428),(929,9335119975917104308402),(948,8671010170415783207082),(952,9187519004478375608489),(955,16980582625),(959,14351864145614343290884),(961,14499438098204019703812),(962,14499483139698522718212),(963,14647012050793696116740),(964,14794586003383372529668),(965,14794631044877875544068),(966,15089787958356128956422),(967,134155586724023),(968,3514721),(969,3481897),(970,3514709),(971,3547457),(972,72238003757969350398009399),(973,1711436583985127484),(974,14315015698961427202052),(975,579387977797812130688010534940),(976,14610163604140780027908),(977,16710549511),(978,14942204997467551956996),(979,1103511114074251439),(980,14351918195407746891782),(981,102762052371028396944760900),(982,14610172612439680614406),(983,130869835760325128897200163),(984,129660910084843282132140099),(985,187473309876274),(987,2285845),(988,3252501),(990,2498837),(991,3350805),(992,3186967),(994,421968579602586680979013575409718811295750),(996,3186971),(997,3219739),(1000,127243058445614023782727747),(1001,233103042428978),(1002,12544200351321898524740),(1004,227055728476210),(1005,231453774987314),(1006,235302065684530),(1007,210474893807931214330339803142),(1008,1387207645035118597),(1010,3252519),(1011,208915598639163),(1012,3186987),(1013,3219755),(1015,3285291),(1020,11806353088777319522335),(1023,3416373),(1024,3449141),(1026,3547445),(1027,959366238378991780),(1029,3449143),(1030,3547447),(1031,3383611),(1032,3416379),(1035,3547451),(1036,136902688022697),(1041,1724912746170351648),(1042,3383643),(1043,3514715),(1044,3416411),(1045,229254751731762),(1048,3252551),(1049,12544200349672429731907),(1051,1098999269653323977),(1052,3187019),(1053,3219787),(1055,10441334570166161858626),(1057,3252569),(1058,1747441190875791432),(1063,1769655),(1064,3449173),(1065,1040432131384615062),(1067,981891382267494490),(1068,873800593164091450),(1069,873790697559441448),(1071,1035941175671111782),(1073,8154433759264740901000),(1074,1058466321506148515),(1075,12544348973408136634373),(1076,2892123),(1078,572017629775437850),(1079,129207382008003),(1080,927851486079336520),(1082,3416421),(1083,15772475590),(1085,3449191),(1086,1387175209643450404),(1087,3416427),(1089,3481963),(1091,1071985917353828522),(1094,1144027566728003710),(1096,67707668191693884584075357),(1097,1135020367473262716),(1098,927841590474686518),(1099,127006680727720),(1100,2287666511357753557030),(1101,13020446866),(1104,8781713157805590405283),(1105,169328750534697),(1106,995399983804268701),(1109,128657558855839),(1110,14056855885013754445856),(1112,4612231013361833705528),(1113,1121498024120860724),(1118,1499225),(1119,38387453542908282603651134),(1125,1139541013624758459),(1128,16980484252),(1129,1067481769648562348),(1131,140754468643004),(1133,15906726044),(1135,126457461932182),(1137,139103322218668),(1138,17181958379),(1140,139103053717676),(1144,1153060609203863713),(1146,1022435873541767314),(1147,927837192025522249),(1148,17114685665),(1150,118760276246674),(1151,136905573867703),(1152,8781713157805590323373),(1153,93695846661222974798356530),(1154,1071985919098699932),(1156,15503892681),(1157,124259109609619),(1159,1098997070629994653),(1161,623995532539951399431013236932),(1162,11363577187812560371741),(1163,130857387475139),(1165,134156190769330),(1167,134156190654627),(1169,1071985916682657955),(1171,1720444882952609847),(1173,1720477324451766366),(1175,13624737989),(1177,1144042956669296749),(1179,210015244501051),(1181,1071985916481134748),(1187,1139540462862295221),(1189,11476992165),(1191,1720444883556900943),(1193,4612231013362437890104),(1195,208915598770235),(1197,12282405030),(1199,1967586873171628421755029856239620),(1201,1387141674270367780),(1203,1387177408398270500),(1205,11437553315291949621286),(1207,113261375971486),(1209,113262516822174),(1210,1711436585126027349),(1213,13423149177),(1283,9298212981914779746415),(1290,73751411792017094171631673),(1291,100066833408057),(1293,1040440377856123049),(1295,14497136823),(1296,1071986469458452675),(1297,9150409311109021220904),(1298,14462598659850004201478),(1299,1582191371073917402547305542893572),(1300,2089298664070889265111775794298884),(1302,1008922878186094661),(1303,15503917257),(1304,208915598770229),(1305,1720444884026351671),(1306,1139540462862508220),(1308,2761035),(1309,1040440927611838622),(1310,3383607),(1311,1724175665335251888982071854546948),(1312,37782916801080429493321778),(1313,1062978719374139562),(1314,15436677241),(1315,13490503830),(1316,113261375897751),(1317,11363464597822077575204),(1318,139101912670389),(1320,134156191064242),(1321,1270064574820999191),(1322,1622105),(1323,71939757254720105903128732),(1324,120960977428627),(1325,140203705983135),(1326,6896623436807041948625028531265587),(1327,1414164371814653978),(1329,17114833103),(1330,8265114223707065335944),(1331,1630363545428901930),(1332,1071985919097937995),(1333,17114800366),(1335,3383659),(1336,1071985919098577069),(1337,563010433742094389),(1338,210564866211899),(1341,1071985917487964323),(1342,1342104578082299938),(1343,16711852182),(1344,12986944728738332057629),(1345,29231214808625535312688619515614779011505802403858),(1346,1396149973036736550),(1347,16712106209),(1348,116554340130821),(1349,63145348102836858871132214381618356306),(1350,127007888842902),(1351,1531273906991308805),(1352,38387453335714659312222246),(1354,1387210943570026501),(1355,11400367093718708535338),(1356,11363685296194319745077),(1357,1711436584387829820),(1358,3383679),(1359,3137913),(1360,136903694655657),(1361,3416405),(1362,1866199586675567109017255218135060),(1363,210564597612600),(1364,140204444131497),(1365,36573400640615597048528916),(1366,129207314702490),(1367,11584834533905645584426),(1368,11437526295343385591830),(1369,123159329726664),(1370,140752589496480),(1371,1720444883154198590),(1372,170978017976361),(1373,140754200461513),(1374,9003002018649834348744),(1375,17181909205),(1377,1646775),(1378,16711852216),(1379,3416445),(1380,3121529),(1381,15503745174),(1383,129207314800794),(1384,140754199961781),(1385,1139515171880214682),(1386,959370087072440498),(1387,136903493492920),(1388,855787295844245658),(1389,210015244378174),(1391,16711950517),(1392,37783396411924394239557688),(1393,628931273101677823104461815962),(1394,3449209),(1395,17114800341),(1396,127008090169494),(1397,1153045214430666953),(1398,15101141142),(1399,11843079942089057124372),(1400,11363613216609780801565),(1401,972891332455989384),(1402,194072326029406),(1403,130857387704521),(1404,1071983720075288745),(1405,3121493),(1406,1153060608600146101),(1407,169882935853116),(1408,14130485216627722174490),(1409,1121530462130856105),(1410,126457461932231),(1411,71939794188723605458084010),(1412,15238064573652946378846),(1413,1053941277240696884),(1414,1035941175671111753),(1415,2039989),(1416,136905573728345),(1417,210015244501047),(1418,1711436584387829813),(1419,1769495),(1420,136353737015350),(1421,17114800363),(1424,3137917),(1425,4686036005156035461182),(1426,130857656180934),(1427,17181909173),(1428,102266125508775),(1429,128651249950725),(1431,8523224525002509672598),(1432,1099007517198344373),(1433,15503999183),(1434,828762948696875171),(1435,6789190041979644567688),(1436,206716306915383),(1437,1013428676904665224),(1438,1071983720075485385),(1439,1153061706232570032),(1441,15436677288),(1442,138551887888425),(1443,4686036005155095937084),(1444,139651399532585),(1445,127008761045161),(1447,127007418769566),(1448,121510263562434),(1449,139104597319867),(1450,130857387598025),(1451,1040435979809480854),(1452,12986944728738130665545),(1453,136355481845859),(1454,14647124667723489001476),(1455,470968576149796767899684002923542193684484),(1456,7748194937405214223364851924860934),(1457,139104127262869),(1458,208915598639157),(1460,128656686538949),(1461,11806353087127984930847),(1462,208915598581789),(1463,15705358435),(1464,13289119903),(1465,140754602614943),(1466,17181958351),(1467,1396149973036736534),(1468,11363464596172743024660),(1469,569483248557709473859642834972),(1470,11363757330148522106900),(1471,208915598762044),(1472,136903963353236),(1473,3791251922284464986053451287997968896386711556),(1474,14497013919),(1475,15436415097),(1476,6936818042713255731354),(1477,69823804871354847736512678),(1478,1148557009576886492),(1479,1148557009576886460),(1480,1720444883154198587),(1482,136905573867701),(1483,127006882062499),(1484,1071983718196240547),(1485,1040440928148873399),(1486,1139544861981777981),(1487,17114800353),(1488,62266542709692423493099581),(1490,1715990213807235125),(1491,102266795630643),(1492,104575662488404121520398365),(1493,11363464596172608708628),(1494,69290958643848673845179311053771284562),(1495,140754200232105),(1496,1896069324696117301),(1497,1071986469458731210),(1498,14130620340011451170884),(1499,1616862092395864126),(1500,136905573867704),(1502,1153061708111470767),(1503,1058458075168858268),(1504,17114800372),(1505,136905573990569),(1506,14351949740946371952644),(1507,614082641722238621718240624804),(1508,1121530462399537348),(1509,140754603040975),(1510,1148554810620690556),(1511,851282596235452572),(1512,932356736383549611),(1513,37782510954696409776357408),(1514,1369121227842871336),(1515,4686036005156035477596),(1516,136903493492905),(1517,70729318639943150436868250),(1518,140754200461481),(1519,16980582569),(1520,1135011022027194517),(1521,37782326334113491792052265),(1522,136903963353284),(1523,1711436584052023349),(1524,16711852215),(1525,563010433741979690),(1526,5152311451789907329214400867582106),(1527,17181942009),(1528,210015244632123),(1529,210022760964158),(1530,1071983720075174051),(1531,12544222869869992517705),(1533,1622039),(1534,3137883),(1535,17181958375),(1536,17114833127),(1537,140204444647640),(1538,1153061706299465897),(1539,140754602647727),(1540,14130629349410131845146),(1541,1396148323836420134),(1542,1396172513293557801),(1543,9445804945609732980912),(1544,1711496513744511068),(1545,112712626946228),(1546,1878060973500547109),(1547,112162871140533),(1548,140754200109225),(1549,119860459299015),(1550,11585127268431583174682),(1551,8523251547150365376681),(1552,126458065264724),(1553,8670987641972017627331),(1554,1720444883825385566),(1555,140754200109240),(1556,1711436585126076507),(1557,855784546662473897),(1558,11363865418738669363250),(1560,11437233557518980358191),(1561,1878059875398467634),(1562,1008926177526521949),(1563,134156190703779),(1564,1720444883153960991),(1565,1720444883153903647),(1566,11437481256048577101871),(1567,1711436584387518493),(1568,71637488735172821102379162),(1569,1153060608666992821),(1570,9335110951675620638893),(1571,1139515171880214698),(1572,905324691983769766),(1573,116561655308372),(1574,8781690634856362746021),(1575,15532428756830967447588),(1576,7969898764534040232084),(1577,209465085984824),(1578,123708548628649),(1579,16711950505),(1580,138552223965364),(1581,1896049531674861590),(1582,8523251548799699968169),(1584,9371954915616207380573),(1585,563000534647611412),(1586,1053942376752324662),(1587,1153058410180567209),(1588,837769594638147638),(1589,120960776315061),(1590,9150593986731625611357),(1591,8707921659766834151599),(1592,11437260581316170539046),(1593,124808261599429),(1594,98967321780281),(1595,17114833086),(1596,102265856663610),(1597,139654621102206),(1598,572025879535648827),(1599,8523224525002509721750),(1600,16644882600),(1601,12544222867670566584397),(1602,52178243255081260601996605983754985491),(1603,1724932538856038453),(1604,4685914399168258334775),(1605,140754200461495),(1606,227056332455986),(1607,1053954476615459010),(1608,1878054926186668085),(1609,14057391795774809366578),(1610,138555109474428),(1611,140754602647711),(1613,1153060059783069780),(1614,1153058410180911305),(1616,207996897813956154959459385348),(1617,1153060609204248796),(1618,15121510078609214046209153087049875460),(1619,4685968444562810060850),(1620,11437553315291949621270),(1621,139653412798505),(1622,419241834279339531873953099711917963919364),(1623,517250301749800934404749589343792422502404),(1624,10183012602437211217941),(1625,38387453497865138430500917),(1626,4685954936513512489010),(1627,563009331009085466),(1629,14056842373115293614154),(1630,116559507824724),(1631,3137857),(1632,38365611197765780921311502653806152128594427559940),(1633,15827743316089871466576),(1634,15121652085187000624538223610226065412),(1635,104465954169010),(1636,1720444883153936415),(1637,71939794188730202729169068),(1638,134155184283844),(1639,1878059874593038386),(1640,1745079),(1641,13825851543),(1642,1342130966160039973),(1643,118780540864369113610452996),(1644,140754602746007),(1645,9298217479471321538719),(1646,11363577187812761837597),(1648,4612100382582146244628),(1649,12765570287955625025562),(1651,1720444884026613839),(1652,1693419986855043128),(1653,115465402853035462873514063),(1654,129208120262822),(1655,136353938341942),(1656,115464222261395501860978719),(1657,1646790),(1659,136355146301539),(1660,1720444883154198583),(1661,15503794326),(1662,1144016572148334655),(1663,15503794359),(1664,1720444883556851791),(1665,1135030266232471725),(1666,15348663880934477979698),(1668,860289795624386711),(1669,14499523693536048365572),(1670,16643334161),(1671,959377234837668009),(1672,229253677752355),(1673,4686036004055785627703),(1674,12544200349672429494291),(1675,1008919577906888800),(1676,2039991),(1677,11363640238757300838436),(1678,90069069184355891866329122),(1679,7890624882220976496232911356428294),(1680,136903425425462),(1681,1342104577746755623),(1682,14351972229807048187922),(1683,9150639029325103300719),(1684,855786745484386458),(1685,8154307660125851435165),(1687,1787975233433673746),(1688,170980635459634),(1689,4612172461069388365874),(1691,1387139475112869933),(1692,102266796671027),(1695,209463542431794),(1696,229256563884124),(1698,11806479191216153337904),(1699,1139541563380875466),(1700,8265114223706931101832),(1701,134155922268323),(1702,562167573798011413349219853654847337398278),(1703,126035128795223068785655858),(1704,11437553313642615029798),(1705,572025878461775931),(1706,63477654977974575030106340879084773458),(1708,117572721930475793989894150),(1709,37782916629923850497703956),(1710,9335124487216131555484),(1712,38387453497865138430525490),(1714,572025879535517755),(1715,7748194934382456952470509958856710),(1716,69958675637457903765516631982135623684),(1717,14020579437296499826773),(1718,14130777986337360748585),(1722,1135028614817333413),(1723,1144045709810909342),(1724,1693419986049638456),(1725,8486511180289757937703),(1726,1067477920552427668),(1727,1843350),(1729,104465887019177),(1730,65798368007487139863547262943834980356),(1731,134154714382484),(1732,121510733455532),(1733,1139541563380678826),(1736,127007486189734),(1737,16980385973),(1738,113261980008599),(1739,1148557007966085307),(1740,1139532216055341243),(1741,145655974592827369775372087065332959723524),(1742,139101912670395),(1743,140204712829109),(1744,1153060609204125877),(1745,1153060608667197621),(1746,140204444393673),(1747,140204712927422),(1748,16711852230),(1749,38387453493361539474391072),(1750,1139531664554655925),(1751,140203705983159),(1753,1099002018432123028),(1754,8781690634857973473438),(1755,1878069771338784859),(1756,127008828219543),(1757,1040432130445000854),(1758,1040440927007817886),(1759,1040435979809628329),(1760,131407142961303),(1762,1040456322788171959),(1763,1071983720075387046),(1764,15504007314),(1765,11806479191216153337888),(1767,8523301092793580413097),(1768,14295883977),(1769,140754602959031),(1771,124259109609650),(1772,130857387499686),(1773,1622163),(1774,14295793845),(1775,15503917230),(1776,6936804533563641110676),(1777,139102516584617),(1778,14765695157),(1780,140754468380845),(1782,134155922194595),(1783,1855516035516899364),(1784,11585118262331840045082),(1785,128658296479850),(1786,102265185853589),(1788,1062978719843868847),(1789,116559507677268),(1790,126458065649748),(1793,71335294173754012357468323),(1794,846779546229661850),(1795,136351656124469),(1796,228706942173246),(1797,9002857884217955917972),(1798,972878136504238238),(1799,837768498012176421),(1800,14093884488297558556734),(1801,113812272791734),(1802,777501304935034428973220593690),(1803,4612172441275964235802),(1804,9002929945110730014868),(1805,207266465562686),(1806,8670992119180412764308),(1810,7158196988744320671892),(1811,9002857885317668946084),(1812,140754602680495),(1813,9003006503005659103389),(1814,115461787773155301506318398),(1815,17114800359),(1816,9371954898027645567102),(1818,113262516879511),(1819,1603389776487792676),(1820,1099002568389443771),(1821,8707921672961711890605),(1822,792373505792600594162064359456),(1824,14094366441083222614110),(1826,8265042167210055508026),(1828,11585118260682169860122),(1829,14130485216627722174506),(1830,837769594772381754),(1831,4685896366076507537434),(1832,131407344656581),(1833,855784546461098150),(1834,138553901154425),(1835,986394981894971547),(1838,9298194964216057405525),(1839,1116992771199557683),(1840,126455917600820),(1841,6369414459848786694579663816376346),(1842,1144013269855313977),(1843,1035930177400258623),(1844,9298167936026860560442),(1845,106663500800151),(1846,123709823819957),(1847,900822188578897983),(1848,102266662002749),(1849,1711470125062791260),(1850,136351924936762),(1851,1035927976698961979),(1852,113811936993429),(1854,136355146694762),(1855,1693479915943305304),(1856,1035927978377003071),(1857,8633895951455629451327),(1858,8634112146777865838632),(1859,140204444180655),(1860,14094366441082954178654),(1862,1144050657008746559),(1863,954862088324022309),(1865,1053944575775580218),(1866,134155586724021),(1868,8707921672961711906989),(1869,1148547663123751107),(1870,65286680295188532856021045),(1871,139650191056955),(1872,1116991672023973949),(1873,1843398),(1874,73752002110347100885827732),(1878,1103511666849964207),(1879,1117005968963780728),(1880,8670965130571285889173),(1882,66195846807381092649484442),(1883,8265096218102433816648),(1885,120410818838682),(1886,11585118262331840045098),(1888,828761848849703048),(1889,11806353090426855424029),(1890,8634112156673470488634),(1892,1878054926186635317),(1893,140752589652169),(1894,11806195461140892614685),(1895,517250301749800939542684246136526412496900),(1896,25502392365),(1897,71032472495102539003814066),(1898,1139540462862434485),(1899,8707854107422429356228),(1900,1058466323251175625),(1901,8670956115124821647541),(1903,533621239331472539098748720103356195012614),(1904,9150512907099087233144),(1905,1135043461243666541),(1906,1058448728917385385),(1907,14094370921041806483550),(1908,119988322814695694584037380),(1910,14020561426196525269084),(1911,1071985918628880557),(1912,1062978719373877406),(1914,11806461176817845182512),(1915,756674562896650293),(1916,9445872506202152861883),(1917,4036884103174352600383045021661798129329340455),(1919,139653412798585),(1921,1860040527677186101),(1922,13355938164705535516714),(1923,846779545692692634),(1925,120960574890165),(1926,1243039682212888597),(1927,9445872510600199250069),(1928,11437526295343385714710),(1929,918833841128644764),(1930,1013420429225042077),(1933,126456052408487),(1934,11363577201006901370909),(1935,15503990979),(1936,13020446871),(1937,1153061708312797359),(1938,11364149204890700701749),(1939,1878054926186668087),(1940,93700901641122298884218921),(1941,17114833131),(1943,136352864600167),(1944,8486457105753718923357),(1946,767606846989042977774929952786),(1947,1076488967493869762),(1948,93095921997267403016724516),(1949,15495544278082228994074),(1951,1720444883556876335),(1953,1144030867007455301),(1954,12986944728738600517663),(1955,175925887434769),(1956,102265856516154),(1957,29622077177831479294066738),(1959,139649252048969),(1960,139651399876734),(1961,31133234452349765762490418),(1962,16712106153),(1963,102762089264516544363667485),(1964,102762273731957281459183645),(1965,140204444647625),(1966,100066833260598),(1967,8818115693111492984892),(1968,10183039606441044516882),(1969,69520023849408354581758088),(1970,210564866080821),(1972,8781708649257691013290),(1974,136905573867689),(1975,8781713142958693646504),(1978,37782326334113491792052244),(1979,128658296864874),(1980,11584929111147557642266),(1981,14020345250115876519990),(1982,14094348400292474437726),(1987,110513200947369),(1989,140203236311206),(1990,905320293467472036),(1991,8523301082347682996388),(1993,128657558921370)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457643 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x434298818b0d9d 0xcc03f81311d5e 0xce078809700c2 0x2ffc05840618ede) (w 0xce03d803300c2 0x3c8a030c80112c5 0x8a41a6407b8d96 0xce3b9803280ff)) (q (w 0xcc04bce290ec5 0x1fb441e8efa81e3 0x4c632989ac821b 0x67645a8ae51cfd) (w 0x3c43b188ab0e65 0x3c60198b750066 0x2ca038c16d00e1 0x2404375416d8572))) (q (q (w 0x239407841af8d3e 0x3dc4f040338066 0x5c40b782fe81e3 0x5c6405814c82df) (w 0x1e5c16f82011aa1 0x53445d88011016 0x7e61c283b316ca 0x8064958b211ce5)) (q (w 0x82e46b86db1469 0x2ccc08380e51119 0x1ce45a580b7031e 0x2f9c45d879719c2) (w 0xdec4f289fb0b3e 0x1bf43b889b5141e 0xfc4e387050dfe 0xd04058872301d2)))) (q (q (q (w 0x8ee1a087250ef6 0x27c211eccd30a55 0x7a410c424589e6 0x194c50543258396) (w 0x118221fca01081b 0x72c59b8015086e 0x12dc2e74445803a 0x11763808406889f)) (q (w 0x11d637f86fd0ee1 0xda23fc0571b45 0x18744154037870a 0x1d141ca88e2895f) (w 0x16344f144bf8e8e 0x134e61a89ef13f2 0x13962238c571ea1 0x14564f2853513f6))) (q (q (w 0x142c2cf8bdf141d 0x27c42a9823a8baf 0x2d244c585d709e6 0x3d0c28a84e513f6) (w 0x111e42889e5088e 0x111c272c65d1419 0x2b141a08f4e888f 0xb445c4451589ca)) (q (w 0x2fc472687548baf 0xdbc57787388c3b 0x1b3e3838f548cdb 0x1b5e4d585db1351) (w 0x2c4c1d98c5b1185 0x34a45f083648dc3 0x19b6158866c8e6f 0x26a23aece9f18e1))))) (q (q (q (q (w 0x10544ea47718766 0x27bc34889ea8f03 0x223e4998a0e905b 0x3932455cc651365) (w 0x1872466ccfd1d3e 0x6246bb48e58d56 0x26ca476c36906c6 0x2e545a4490198d2)) (q (w 0x33e2499c7091316 0x3184507493f953a 0x27ae1638dec9287 0x27ba508cd911491) (w 0x1162509ca0f0bb6 0x89c1a6445986e6 0x28762ed8d529433 0x20b2515c05f0ba5))) (q (q (w 0x231a51bc88f0066 0x2846a74a4f9986 0xb6c30a882a94c3 0x1e2c3dd8a61017a) (w 0x96c0a7849f0f3a 0x13cc3cd872b0a16 0x19224fcac71546 0x189425983fd1d32)) (q (w 0x19ba530c05702ce 0x3702357c46d0d5e 0x33ec57b8a6d81ca 0x19246ed8dc894ef) (w 0x3845a7803c94f3 0x167c507403d81ca 0xc8c6744a9393ca 0x38422280409583)))) (q (q (q (w 0x1544022833b01ca 0x11162a48ae881c3 0x2b3629284b31701 0x193256ec6531d5d) (w 0x104524896f11ea 0x14cc00a80170026 0x216a524cb0d11eb 0x23d442f86570d9e)) (q (w 0x4c020803b08c2 0x21c42998015002e 0x23d442f8add1492 0x1c2c2e0852290b7) (w 0xc6c158803690bf 0xb2c18a48f58766 0x5c00a80130626 0x29262e08ca2862b))) (q (q (w 0xc5437f876f1915 0x5400983390626 0x158459d4313802e 0x23f62a288fc862b) (w 0x1f622abc77b0aad 0x153c2304add89e6 0x193437e8bdc8a9f 0x5c009804112de)) (q (w 0x193647b8b0d002a 0x23de2798bb519f1 0x2c3c42c8ba10f31 0x215c058803f0c9e) (w 0x345c446889111ee 0x1dd43bd876f1126 0x216c020896f0c9a 0x7c20a8313112a)))))) (q (q (q (q (q (w 0x7e00a80170026 0x5c00a801311f9 0xec2a7401f803e 0x5400b80130082) (w 0x4c47e801f10e2 0x1d32009c017002a 0xca40a640158d42 0x6fc5ae882a802f)) (q (w 0xee24e850a803f 0x355201fc3991885 0x1742020ca9d104a 0xc4e28f8523096a) (w 0x147a2a7c08507b9 0x228c4bf464d896a 0x1d242e3839c8f33 0x21661e9873290af))) (q (q (w 0x1d5a438c2ab0de5 0x2a32143c753050e 0x53c650488d81ca 0x6fc003801105be) (w 0x38621980e09123 0x1d92449c4f31a65 0x1b0c57b47658ee6 0x227c4148644912b)) (q (w 0x331a322c89d153a 0x2a9c49348fd8662 0x241630f890492df 0x2e2a574c61f19d9) (w 0x1bfc37e8dbf065e 0x1b143994aef83e2 0x7c457446c78d8e 0x2c7632e89d6961b)))) (q (q (q (w 0x2c7e34e84ed0dd1 0x2ba2590cb330e65 0x2bdc4eb4b2d83aa 0x283435d861f0cba) (w 0x2d0660d88769677 0x276a5a4c6750c91 0x306c5a44b4d8bb6 0x14a25a4c61f0956)) (q (w 0x35944e14b678882 0x116a5c4ca0b141a 0x2e4e21a845b8836 0x2e562c88cbb1851) (w 0x226a5d0c2411e0d 0x226a437c86f14b2 0x176c5eb40c98192 0xf3c1e6873294b3))) (q (q (w 0x2eee68887869747 0xf7241fc4bd107d 0x2f5e1b483630312 0xf6a50dca1b18fd) (w 0x80a5f0c083010a 0x12cc2924203878e 0x30be6438b1297f3 0x1a1c34684ab090d)) (q (w 0x183c15888928957 0x280c4da89f113ca 0x283262fc0591342 0x22bc54e87551dfe) (w 0xe9c630c43f0e5a 0x13cc64d4c6586da 0x27141c8899e98d3 0x31a441582b90562))))) (q (q (q (q (w 0x176c3ad860f1182 0x27bc4fc8a011366 0xe441eb4c69941e 0xf642698c5e8723) (w 0x31946348391074e 0x31821c8c36d074e 0xe441e4839f15a2 0xdb402b85850c0a)) (q (w 0x1b6c355868f074e 0x13cc6534391830a 0x1c1c2c489e313de 0x195c159898918ce) (w 0x283c2068ad1133e 0xe7e50089c50c1e 0x161430280d31869 0xe9c591858b02d2))) (q (q (w 0x6140c486ab0d1e 0xe9c53a875481a7 0x29021ecc6ab0d1e 0x27944f884f30b2e) (w 0x161663387070b12 0x1614520c6531419 0x268432b82b31316 0x29022c2c3750c1e)) (q (w 0xe7c1ec858515a2 0x1a3c35586db0312 0x28c22c2c3c9074e 0x263c520c8c1158e) (w 0xe9c4e380d30eaa 0x34e1e486ab0d1e 0x34c1ec85851405 0x1b6c0c483c9073e)))) (q (q (q (w 0x2662069c3a70d56 0xda416287551482 0x1aac34783a707ae 0x34c4638439f8312) (w 0x3f40b443d98572 0xd0c59182170b16 0x3fc2e6816881fb 0x3f438e85650abe)) (q (w 0x194c63640fd8dfe 0x1c7c591858b0c0a 0xb142c481d301fa 0x2e841b481fd0dfe) (w 0x1a3c1d3839f07ae 0x1b7c36d86770d56 0xe4406981850312 0x19d436086bf0e66))) (q (q (w 0x1af435d869b11b6 0x22d428a844681fb 0x26847c68a3113ae 0xb140e986571316) (w 0x1a3c5d0836903fa 0x19d41c880d31406 0x1afc399818911b6 0x19dc35d86df0d7a)) (q (w 0x3f41eb869b0d82 0x1afc399839101a6 0x1a6c46d86750d82 0xda207ec6bd0d76) (w 0xe7e1eb8169858a 0x262410a83410819 0x2e840fe81d30cae 0x3f4500839f07ae))))))) (q (q (q (q (q (q (w 0x1ccc0c4839101a6 0x1aec36f86750d7a 0x1a6c36086770d7e 0x20c2a740d391b6) (w 0x6140c1831681fb 0x1afc36087328307 0xe7e38385568723 0x307c63f8db91715)) (q (w 0xb4c44d440d83e2 0x3ad470281b705a7 0x31e063889a836f 0x33428ac33105dd) (w 0xb1c164889a8a9f 0xb265fe8576858f 0x1cca2abc0cd10c5 0x16165e58bbd16e6))) (q (q (w 0x1d1a302ca4f126d 0x2612227c749089e 0xef470846758d22 0x1b6e1588f5c8d7f) (w 0x272a122c24513c9 0x1dd45f746df8caa 0x2d605a889a8e3f 0x298c6d3807b10b1)) (q (w 0x1d1e330897680f7 0x217a3bac58d11ed 0x217e46b85c11e1e 0x27623bac5350ee9) (w 0xea41ec4863969a 0x23de2368d9a87b3 0x30924c2c58d17ed 0x1b4c3994a4f8bb6)))) (q (q (q (w 0xc9c0fc46d18da2 0x14d47a941f98562 0xf3e1e787328da7 0xcde19b84750e45) (w 0x1b1c208c5530821 0x1bf47aa4a758162 0x10443998b3315a3 0x2b4432544118162)) (q (w 0x2c453a841103de 0x26844478a3083df 0x29d636781ee8823 0x193a568c3b31341) (w 0x3446a44b4d8d8e 0x5341c28c4e96e7 0x2bfe57f82de977b 0x2f2e1c282b117c5))) (q (q (w 0xac40e187d91bdd 0x2fbe0e18bbc97c7 0xe725fec8b516c9 0x2fba1cec7490b96) (w 0x2a125f7c3210562 0xc845e5417182e2 0x307e3fb80949797 0x296261ac0e91ed9)) (q (w 0x14dc2864a598b22 0xb441694c4f8df2 0x4ae095889a85a7 0x226a549ca9313f5) (w 0x4a485c90b1236 0x2b444c64013992e 0xa2e1458a0e95a3 0x180a62fc58d1e89))))) (q (q (q (q (w 0x10dc5234c61831e 0x6600c813898cb 0x226a00dc01b0271 0xb3c44d409b8136) (w 0x2be057889a8273 0x226a09ac1351135 0x31444d40c38186 0x306060889a818b)) (q (w 0x226a097c12f1135 0x4a444d41238246 0x32e065889a8253 0x373c09cc2cd0271) (w 0x1b363668bb2859f 0x80a44dc2c311f9 0x1aec48242038596 0x153e161854e91fb))) (q (q (w 0x2cd2482c12f17b5 0xa3c0da42cd859a 0x8ee019823a836b 0x1d72147c6170d5d) (w 0xc6c33646af85ee 0x5c618d81708cdb 0x2d21fbccdd07ed 0xee450c475d8246)) (q (w 0xae43c387830f5a 0xadc05c82e28773 0x197456189b69433 0x26fa59ac7051386) (w 0x2cd44e24bb38ca6 0x127c2174b359346 0x2bbc388442f9546 0x2ecc27e87130e4e)))) (q (q (q (w 0x127e59a89a318f2 0x5ce2f081730be9 0x268c24f8cd11371 0x1c4668c89a2893f) (w 0x1d5224fc49f1386 0x9ec3d44aef876a 0x3c845464b358992 0x33a432e89b9136e)) (q (w 0x2f6e31086230652 0x2c3c633c65d1385 0x1b3c4dc4c69936e 0x26ec638c59117ee) (w 0x2b945ed89c314ea 0x263c51888b510a2 0x2704348873518d2 0x26f44db89c50c3e))) (q (q (w 0x270c4288c708e6b 0x29d44dd88b50cba 0x2f6e4db865d1386 0x2ff238ccf5b0e31) (w 0x127c1588bfd8fb6 0x1c640748bcd0b2e 0x26ec27989bf0c1e 0x3d2224fc9b90162)) (q (w 0x263a38cc9bf18ae 0x176c6178c69961e 0x183c3888719137a 0x26e44dd84f3137e) (w 0x127e058849f138e 0x26fc24f86cf1e91 0xe7423f8afc893f 0x37c0768b4e88ff)))))) (q (q (q (q (q (w 0x316c0a64719893e 0x1c644d188cd0636 0x2714295847901ae 0x2e7c3bb8b67138e) (w 0x23844a689190a96 0x2b7c4c789bd093e 0x1594550414d937a 0x17a438f8e6888f3)) (q (w 0x2f220a6c4fd029a 0x1c1c2c0871987fa 0x2bf638387030272 0x156c2ea8e370a3d) (w 0x383c5188735116a 0x187c53a89c10d22 0x263c383858b0c1a 0x5344dc849f161e))) (q (q (w 0x1c7c4e285911376 0x26ec2c58afd137a 0x26f438f89c50b22 0x23d239ac14d1372) (w 0x253448c8523016e 0x263c383858b11c2 0x271c0a689b9161e 0x27142c889bb0066)) (q (w 0x1cd44d189bd0e3e 0x1cd60a689b90abe 0x1cd248cc91f0195 0x5360a689b9073e) (w 0x315c4de837717b5 0x5345e58b6512f2 0x127c388871f138a 0x165c217414d98d2)))) (q (q (q (w 0x127e37e8a76885f 0x1c464df814d1ce9 0xedc3ab449f893e 0xecc00b47358bca) (w 0x2ba40d78b28929b 0x319a0d7c6bb0dfa 0x127e24f89b7029a 0x10824bcc7791491)) (q (w 0x126c4af44218966 0x14a24afc5f30bea 0x26ee2a0898f8886 0x271673581870035) (w 0x61e4e281870031 0x271638a8a9f156d 0x2c2a273c4e70dd1 0x2c3c4cf4a49961e))) (q (q (w 0x2a7e34889d094ef 0x27d257ec69113bd 0x1a643cf4bc98d22 0x110409c4bdb8d22) (w 0x286e0738a1b18fe 0xf622084430079 0x12ba50dc3351435 0x1540a644af8576)) (q (w 0x2c3c00681ef18b7 0x152634c03318cf 0x1a444fe4c719806 0x322e5a8860098f3) (w 0x3b8a64bccff153d 0x1c9c68c8c970cba 0x32661438bda992f 0x1942327c1f10c9d))))) (q (q (q (q (w 0x2e6406f830d0c42 0x1a444988b608ca3 0x1a5c2f08bdb0092 0x32625cccadb0eae) (w 0x2e6264cc6971876 0x1c5444e8a3d0786 0xae41de8bc90c76 0x1c9c64b88ab1d26)) (q (w 0x2bf45aa8a9e9733 0x326264dc5370a76 0x2a743c8814b19d6 0x164444e88a715ca) (w 0x2234363414b8bb6 0x14ec64d8afd153e 0x1b0c52d488d8a6e 0x14c422082309933))) (q (q (w 0x3264447814b105a 0x223407280831672 0x52e3938c971156 0x30445cc8591146d) (w 0x227c56385e90646 0x223459c889d153a 0x28de3938c971156 0x1ccc53cc44314f1)) (q (w 0x4dc58582c5052a 0x28dc0a586c706da 0x227c56385910e5e 0x325c455888d1672) (w 0x4de3938033105a 0x1ccc558844317f5 0x2b6c5ed8273050a 0x3a0c61d85a90eaa)))) (q (q (q (w 0x28dc0a58137111e 0x2ce444e8a9d147a 0x22ac1918697111a 0x2a7a09bc727192e) (w 0x4dc5e4865d01de 0x52e3b9875e826f 0x1c9c09b8a6b1dc5 0xe140ea8898852b)) (q (w 0x16a637e8e830c96 0x22ac14a888f150e 0x3b8c56f8b0b192e 0x1bac14f8727026e) (w 0x2f2c33a488d8d1e 0x2c2c64b88ab17ba 0x1c9c09b8ee3164e 0x2afc63484d30b52))) (q (q (w 0xa7c4468b271616 0x4dc771868f0dd6 0x325c4558295111e 0x24fc45745a98e4e) (w 0x2c3c6348d6b105a 0x22ac14a888f15fa 0x16a43bd8bc9192e 0x223639381371dc6)) (q (w 0x36a46a581351f25 0x53467c882d0e76 0xcfc58580551ada 0x22ac3678ac50cea) (w 0x2f2414a888f192e 0x223438385a90ef6 0xa5639381371dc6 0x1c9c09b8b0f1dc5)))))))) (q (q (q (q (q (q (q (w 0x19d43678afc8b53 0x2c2c1c28d6d0f36 0x1d544608ac70b52 0x1aac09b8ee30766) (w 0x22ac14a86c3111e 0x1c9c4168727192e 0x1aac7418754911b 0x325c14a86c3111e)) (q (w 0x35b458548998e4e 0x223c64b88ab0b52 0x29d433a82950d86 0x1c9c09b8ee3111a) (w 0x1b2c37541379132 0x16a609b8c78852b 0x2baa446c4ef0de5 0x194c2d448998b7e))) (q (q (w 0x10cc20d8d0e946f 0x2ac60628108950f 0x19d2554caa91685 0x19542d44aeb8cae) (w 0x3a1c5ba80129617 0x21c39740138ede 0x2b561988ad4810f 0x31ca593c3b719e1)) (q (w 0x10cc22d4b398966 0x30c06f810888b7 0x158c62a846507f6 0xc96022832509de) (w 0x6640e58b3710b5 0x384084810b0186 0x10cc21b80450a66 0x2cde1db8c3890b7)))) (q (q (q (w 0x1cca5b9c33b16e5 0x2f266e88b9986e2 0xfbc377c29f0ddd 0xe145f188aa97b7) (w 0x3a427986750672 0x20b45d7872515fa 0xcc3b78da51eb6 0x2a7c2b3813716de)) (q (w 0x1c9c51b8ee31616 0x3b8c68c88aa8ceb 0x2922455c727146e 0x20b427988ab02ae) (w 0x2dbc5958afd0162 0x3b8c34889651262 0x19d44478137146e 0x2f6457541378e4e))) (q (q (w 0x4dc2d48b0b153e 0x4de3938a371dc6 0x55e56283410e8d 0xb9c20480b71b0d) (w 0x22d42ea88010c72 0x22cc1c28a310386 0xc641a0833f12ee 0x2fa44d78611158a)) (q (w 0x1d8a2d4c707026e 0xa6c71a43cf879e 0xecc6498a308537 0x136c2f946758562) (w 0x1c0a26dc5d90b1e 0x32123a3c00d0e0e 0x339a3b1c0bf000e 0x20b639a87a91ab2))))) (q (q (q (q (w 0x1c4c3298b3b1405 0x22ae35d8686911f 0x23cc4d68e8117dd 0x21ca498c92d12c2) (w 0x10842924965901e 0x292606180b4946f 0x2a7e68c8bb11369 0x2bae3bd87071939)) (q (w 0x13bc23281010c11 0x2bf62b0877b0e4a 0xfec18a80f50a59 0x15843bd87250a32) (w 0x3d63bd8c9d15fa 0x182c08080790629 0x15843bd872501ea 0xab203ccafd15d6))) (q (q (w 0x2bf403c8063096a 0x1cca03cc77b09de 0x3d61b183c9078e 0x3d42080c0c50a45) (w 0x170c16342ad80f2 0xb4c38143158586 0xab44998e31096b 0x3d4443b84350c3e)) (q (w 0xce44da44358e0e 0x104445a880112ce 0x3d440e18ad7086a 0x268438f8a0f1316) (w 0x34644da43399266 0x283c19c8a931796 0x24cc4d082ad0e3e 0xab64c58cab1316)))) (q (q (q (w 0x149219cc0dd0eb9 0x36541884411818a 0x1cbc507430f861e 0x232c3a444359286) (w 0x36641ce45198e8a 0x177462f439d8a32 0x11fe386847e8a33 0xda22b0cf210169)) (q (w 0xfec48b45c385a6 0x1c9636782ac8c17 0x154c11d47458066 0x1d1601982ad0e8a) (w 0xb0c4ad8283198d 0x233c3098bba8507 0x184e159882b120e 0x1fb408f804f1c91))) (q (q (w 0x12440886130f9a 0x2b1c39f806900ce 0xb92309c2b31056 0x20ac30980b90c62) (w 0x165c563873f0ffe 0x2522309c2b306f6 0x141c17083f9063e 0x1ffc1bd82b30c26)) (q (w 0x2502309c59f12ba 0x25a43ff8c571146 0x2f9c2cf895d0c26 0x15b44154613958e) (w 0x1cfc31a887c8e93 0x233e3ff8ac70ebb 0x19b44a4855f1605 0x228c4a08b81016e)))))) (q (q (q (q (q (w 0x1ffc5638b650b16 0x233c4b48707011a 0x4da309c61312aa 0x315c4f3466d8cc6) (w 0x22aa3ccc7ff0f32 0x1e6405888ab8c3e 0xdec27e805b0f36 0xc646164799958e)) (q (w 0x233e38387230a46 0x162c3ff837b0abe 0x241e56382b316ca 0x2c4307874913b1) (w 0x1e64455890713ba 0x3af46f8821f026e 0x28c41d68b650d1e 0x1d264088ac70566))) (q (q (w 0x47a3ccc4d317cd 0x1d243a248ab80da 0x1c9c5cf87988e8b 0x27923ccc745158e) (w 0xdec3cc89f10f36 0x1e663a28749158e 0xdec393839f0869 0x1e643a28749158e)) (q (w 0x87c4438be4886b 0x1af43b083a71d7a 0x1cbc2c5876f1b4a 0x4dc408879906f6) (w 0x10d621a8ac70e7e 0xca443e8a99003d 0x1e843ff837b0566 0x31b42cd892911de)))) (q (q (q (w 0x1cbc1c58a9b0942 0x184c563837b0e7e 0x27b200fc033086a 0x1ffc563801f0eba) (w 0x392200fc033086a 0x1d162b68b5d0342 0x1d2649a88fb144d 0x7a3aeccd90a51)) (q (w 0x2b1c39f813711f2 0x2b1c336873e8ec3 0x241e66a8ebc8cdb 0x204415987451829) (w 0x2b1c1bd872f0e7e 0x37c4455804e8e8b 0x20ac08f81771d7a 0x204415985070172))) (q (q (w 0xe341bd872f0e7e 0x1d8c7318597158e 0x1e943e787bb0fe2 0xacc1c58d110f16) (w 0x128401286131022 0xdec39781510e7e 0x1ffc1bd82e5158e 0x2b1c39f81370cc6)) (q (w 0xe2c3c5404f8566 0x1cfc25086130f76 0x2fc563837b0e5e 0x9402785070146) (w 0xb94563872f02a2 0x13e3ff82b306f6 0x184c2cd87450f41 0xdec39784a1004e))))) (q (q (q (q (w 0x13c563873f04b2 0x143368e628147 0x141c2d580a30ada 0x17a440887ff05c2) (w 0x20ac12c87a50fe2 0x1cbc39f84a10c62 0x13c0138ac706f6 0x241a002c2b30c26)) (q (w 0x2ac08f806d02ee 0x20441598b7f1cc6 0x1e943f8878b0f9e 0x1cbc2508613004e) (w 0x2b1c39f825906f6 0x2ae2b680a3809e 0x6840a386311056 0xacc1d68ebd1be2))) (q (q (w 0xdec397804f1022 0x2aa0a3cac70e7e 0x204475e8df10342 0x2b1c1bd872f009e) (w 0x1cbc7328af08157 0x1ffc563837b05ae 0x1d840a38435141a 0xe36204852082a3)) (q (w 0x28c00381a106a5 0x18c43e7882b0156 0x1cbc12c84a10f16 0xacc4fd8a9b0e7e) (w 0x184c4088ac706f6 0x1d840a3804f004e 0x3994002402782a2 0x283416b8151004e)))) (q (q (q (w 0x163b08435028e 0x275c54f83770409 0x283c5b288b5088e 0x8ec122871f1526) (w 0x9e3928553055a 0x315c0138b0f1341 0x223c5064027855a 0x9c272404f804e)) (q (w 0x8e41b440a393ae 0x8e01185f48157 0x14920a3c02718f5 0x98447141518836) (w 0x8ee38f8d0c840b 0x23c0458327040d 0xc9c7a3408b8386 0x22c1c287931042))) (q (q (w 0x8ec4b68ae903aa 0x22e6868b0f128a 0xe1419381411e8d 0x1c7c4b68b0f128a) (w 0x1e7c38f896d0d22 0x19c034806b0092 0x3434045804b009a 0x23e20d851e8117)) (q (w 0x134045865716f5 0x1a4025806b0092 0xe147a3408b80ce 0x201c0e78db28283) (w 0x1cba103c0d10e1e 0x2442ed8591115a 0x18d416f4091811a 0x91609480648477))))))) (q (q (q (q (q (q (w 0x52c60386c9079d 0x188c208414b8ee6 0x10ec67942618dfa 0x258432e8951055b) (w 0x38bc4b443538ca6 0x25a221ac97106a6 0x25a2223c3530e3e 0x2552250c3530aa6)) (q (w 0x20042c5859f119e 0x5041c2881f010e 0x251415883b30636 0x128419b8aa11292) (w 0x25041a98969011a 0x10d4223896d0116 0x22c62b8940810f 0x21c4ae835312d2))) (q (q (w 0x21c32a8b7a810f 0x12c0358049009a 0x1264a8806700d2 0x12e1a98969184e) (w 0x12c1a9877b12d1 0x2443b78970809b 0x1c14074896d070a 0x1344ae804b1772)) (q (w 0x25a404380b112b2 0x25a4562804906a6 0xd4c4b4834106a6 0x1a1a024c08b1282) (w 0x27b2025c04703a6 0x3d45eb404d8e3e 0x192033c0810106 0x8e4097812508f6)))) (q (q (q (w 0x4ac05a40698482 0x21e15d8ee880d7 0x2432045c6531269 0x195432b891d1832) (w 0x247440c890c811b 0x24648886550cae 0x195c48e8f6d1219 0x3a743d141258caa)) (q (w 0x49438387171242 0x24f4307871f1272 0x24604580910ede 0x232092c3350599) (w 0x1e8a045c08b0122 0x24a401a85db0dc2 0xddc48e40358ef6 0x236045892d0cc2))) (q (q (w 0x24940468a751219 0x2c3c49e8911006a 0x198448640358ede 0xddc48e8553175e) (w 0xd6045892d006a 0x36d2046c65d1239 0xab449640918d8e 0xd449a808d0116)) (q (w 0x15740688150806b 0x294a045c2c70dfe 0x2361a68355028a 0x30741aa824d1a39) (w 0x29c05287f11056 0xf1426487c500e6 0x249c1de8ca90786 0xd440882b91466))))) (q (q (q (q (w 0x61c29640a58092 0x4ae72f89c2814f 0x1c341c98d2b089d 0x261c25689b08283) (w 0x183c4ff81519386 0x13cc0a8418793fe 0x5464f089ff0c1e 0x28020e9c65d13a9)) (q (w 0x9364cc89831262 0x2d0a166cc5700f1 0x1245af433780f2 0x1243ce4353806a) (w 0x111e0248784886b 0x14a250c0490f41 0x1243d240538092 0x1396024878a895b))) (q (q (w 0x1ce01a804900e5 0x148601a80490f19 0x166e02480350f51 0x16ae01a80490f59) (w 0x184e01a80491449 0x1e1a336c0350efd 0x1246624705806a 0xd46604717806a)) (q (w 0xd43c147258092 0x1d1601a87888e7f 0x1f12005c0350015 0x1d023b0c0350092) (w 0xfda3a0c049006a 0x335a1fbc049006a 0xd45e247638092 0x1e0e01a8d0a8eff)))) (q (q (q (w 0x1e1602480351a3d 0x35323c3c03516b9 0x28a23c4c0350092 0xd46c2478b8092) (w 0x1246ac478d8092 0xd430a4793806a 0xd40248ca48c2b 0x12401a8b608f3b)) (q (w 0x12401a8b828f3f 0x12401a8ece8f43 0x12401a85e68f47 0xd40248ede8bcf) (w 0x1ea601a87de8f4b 0x1eb60248035195d 0x32b23e2c0351ad1 0x1240e347df806a))) (q (q (w 0xd40248070838f 0xd4024803680e3 0xd402488f4806f 0xd40248a3e9033) (w 0x12401a80169043 0x223e0248890802f 0x7e222cc04908b1 0x2ef20fcc0350092)) (q (w 0x5c2448c049006a 0x2fba0b8c0350092 0x2cd2455c049006a 0x23da467c049006a) (w 0xee247ac049006a 0x20b21dcc0350092 0x257a416c0350092 0x359a47bc0350092)))))) (q (q (q (q (q (w 0x10ba483c0350092 0x2532217c0350092 0x1d22486c0350092 0xd404340498092) (w 0x21e2cd8434806b 0x3b0a3a4c66d0869 0x1d143e749118706 0x6446928434923b)) (q (w 0x3c8429549218326 0x1e1c2c984a0924b 0x23d2494c57d0af2 0x4ac3ec492d9752) (w 0x8c604182309263 0x62c61b80c50169 0x3aec1698d290462 0x83c1a149338266))) (q (q (w 0x2d40dc8107020a 0x1bf4383851d0a2e 0x19c1c7826b1266 0x8e40c2818b0792) (w 0x8c42c18ebb1a52 0x41e099803305a6 0x41a0dcc1370e55 0x4cc373410783ce)) (q (w 0x107c3344107820e 0x8c61e88858841f 0x9ae09c83090169 0x3b5a184c83b0c25) (w 0xd0e2e486a5083e 0x214381808909a9 0x135606585228113 0x2b5228bc33b1bc1)))) (q (q (q (w 0x18c515451d8586 0x2143648f6e8dcf 0x23a439e85168d93 0x150c22d485981a2) (w 0x24ce09c831688b7 0x11ca41cc8390869 0x88c47a43098612 0x1a943a54935844e)) (q (w 0x66406e81048d4b 0x16ac3f281e2820b 0x5941cd82ee83c7 0x117416941658e1a) (w 0x117632989e88737 0x26a23f2c7130099 0x3a456189399d3a 0x27bc1a085671772))) (q (q (w 0x1dbc013860f0fca 0x1bd449c45678dbe 0x105428585531a32 0x214462b89e70a6a) (w 0x2c3c4ca8b65116a 0x1f944f7876f004e 0x105415689ca882b 0x2eba20ac56713d2)) (q (w 0x276220ac4150aa6 0x134a20ac4150d9e 0x134367841518ae 0x2c3c4ca44158e26) (w 0x10544bf88eb03f2 0x17a42698d191352 0x7e601389ef09fa 0x159e59b8cbf16d5))))) (q (q (q (q (w 0x7e6389804d03f1 0x23ac4d487711155 0x26545f4841512fe 0x27bc0fc89d9161e) (w 0x1360138713009a 0x25fc33080791395 0x6c0614079882a 0x5a403381590032)) (q (w 0xb1417782ed1296 0x13403c89e682b3 0x195c5ff89e8809b 0x1054026897f0ede) (w 0x107c271846480f3 0x864132821a882b 0x7a406f8ab08437 0x194579841b0436))) (q (q (w 0x86e0228335082a 0xcec785855716e5 0x5846284265808a 0x1b043434161819e) (w 0x11920fec1fd1e36 0x1bf4291441589d6 0x367409e85d689c7 0x4f62e488e90b6e)) (q (w 0x13ae38585cb0822 0x23a2360c5cb11a1 0x3c6c10a46df84be 0x1dc621e8c22842b) (w 0x1f9605c80bb0e91 0x174a475c7eb0c25 0x8fc45286890952 0x2f0249cc033079a)))) (q (q (q (w 0x6c249ece2f179a 0xa4625581b18522 0x195c50083771689 0x2112255c6cf1312) (w 0x10d2260c4c10b36 0x1dd44fc48458f26 0x2ebc53a804d0ef6 0x1e044ea8b451312)) (q (w 0x283c4d984ab13c6 0x1dd668c8553127a 0x1e0639a82870c25 0x166428681430aed) (w 0x230441488c310a2 0x30bc68c89b29283 0x28043078a0f14ee 0x284c4f1804d09e6))) (q (q (w 0x12ac058893d13f2 0x1341668774809b 0x1341bb8774809b 0x11a41118748809b) (w 0x19bc33882bf08de 0x132255ca6f0fb2 0x18c433a47758eee 0xac418d8e9d1122)) (q (w 0x2c3c4cb88ef0766 0x18c468c89aa8c63 0x2022318c0270aa6 0x4c0a6833d0f32) (w 0x38bc2a98baf1a32 0x2c3c4cb86310ede 0x24ac013433d89fa 0x176c53a81f88c63))))))))) (q (q (q (q (q (q (q (q (w 0x5343cc88c10c62 0x30d419e802709fa 0x1bf40258f628c63 0xb5c7aa8341008a) (w 0x176c74487530d56 0x30d47448ee7004e 0x18c400680790bb6 0xab419e802709fa)) (q (w 0xcf461a859f1eca 0x38141b883dc8097 0xabc2bb810f06ca 0x230c46087db1052) (w 0x176c5a3875306da 0xf740b586128c63 0x5141b28e05088e 0x15dc12d836d021e))) (q (q (w 0xabc395879b0b46 0x23043ed8ac71052 0x176c279859f1186 0x22d436d87da828b) (w 0x1d5c56883850f36 0x176c10084f3028a 0x23620a2c60f0b3e 0x51401288dd18c6)) (q (w 0x183c31886b70d6a 0x167c587824d0402 0x1e42ed84f30e4e 0xddc01384fd0162) (w 0x562025c33d0096 0x26447aa8145867e 0x21445fb838501d2 0x15a4397836d1186)))) (q (q (q (w 0x5342cf88c1158e 0x167c01385db1aa6 0x345878e7082b3 0x1e2100c4fd0e5e) (w 0x2304563820102b2 0x33e44d242018b3e 0x1cbc1ef875686ef 0x214443588b50bea)) (q (w 0xddc29a8bf71546 0x804013859f0bb6 0x80463481f88403 0x12e19e84fd0096) (w 0x80604f81430239 0x13cc02a81ef03f1 0x1e220fcc70909fa 0x1e433185db0c1e))) (q (q (w 0x1f6423a81ef16de 0x1c2401380551992 0x22bc0fc80e90566 0x13f43cc805b1182) (w 0x3a4025833d0b3e 0xadc646847280b7 0x144408e83f30926 0x20ec0328201027e)) (q (w 0x31643098d290f96 0x35541d384c5021e 0xa1c39a85750aee 0x214454e88250eae) (w 0xe1445a88af168e 0x13cc2cf872716ca 0x3403c81ef8bb6 0x1c24074805b029a))))) (q (q (q (q (w 0xcf401384fd0dfe 0x7e627e8c6680b7 0x331a0acc8ff02b1 0x53416582f71166) (w 0x7e403c85db1aa6 0x12c19e859f004e 0x5643ab83a703de 0x354c0a682cb00b6)) (q (w 0x9c0fc80790bb6 0x566025833d0b3e 0x15dc540809f0179 0x214441287910a1a) (w 0x13cc45a88af1172 0x2144433842e83df 0x29a217bc8c31182 0x1cac0dc85750c1a))) (q (q (w 0x167c5638829175a 0x7ba23ac5db09e6 0xf7c2d5879b0f72 0x11d443585f519d6) (w 0x1d4c14387350d56 0x176c2cf82f70eae 0x5641998b1105ae 0x9c19e81f900f2)) (q (w 0x14c2025c05b0096 0x12a02dc4430ca2 0x1b4c4c841599c5e 0x1dbc0098abb1a72) (w 0xcf42cf80e91332 0x12c019807909e6 0x2ff20f7c1591a32 0x1e4279833d0b3e)))) (q (q (q (w 0x2dba0fcc04b0066 0x4c5d342f79636 0x301c5ba83ce8667 0xbdc19981f8867b) (w 0x7bc0ac8d190096 0x5640258aa903df 0x7bc384804b1eb6 0xa401285108097)) (q (w 0xac41d980d482b3 0x7be166804a81ab 0x1f643ca862f0a21 0x7e617187fd1006) (w 0x14aa166cc570095 0x1594171c529007a 0xb345a1404b8096 0xbfa025c04b03de))) (q (q (w 0x30c28d41ef813a 0xcda166c6230c42 0xecc0b842f798ae 0x206405b85228667) (w 0xf3e1248434866f 0x3dd41efc2b70239 0x1f2c3c385770402 0xa1c1c287810b56)) (q (w 0x22bc4128757076e 0x2a740b9447596ca 0x5ce4538791113a 0x124e23485950ae9) (w 0x1cca28dc86510dd 0x31210dc21b1f0e 0x3bc41c880651dde 0x41c06788db1db2)))))) (q (q (q (q (q (w 0xc0615883008acb 0x14ec2cacac3139d 0x17c41f4463193e6 0x232457287970e2a) (w 0x17ac58945f19186 0x17ae19183b30be2 0x3c44250809d1a5d 0x1e5c44e8a3d04a2)) (q (w 0x227c3ff82e11152 0x14b22f8c3230562 0x10ec5cb8b6701be 0x1ad644d89928ca3) (w 0x27b2328c5490ca1 0xfa2369c0790cba 0x227451e83b102de 0xbf20b7c8a90f2e))) (q (q (w 0x1e1a36dc1e1075e 0x13cc61947099512 0x10ec7c5477793c2 0x38ac19d894a8f2b) (w 0x2e3c22787430282 0x36840198393058a 0x2fdc4e941418e1a 0x1d0e6cc8d96889f)) (q (w 0x1b0414a8d090545 0xa8e5318230852b 0x23a41338743052a 0xa5655c8f2884cf) (w 0x1c92133c26718ed 0x20a454546c18fb6 0xb0c5284725958e 0x1d1c59e82908e87)))) (q (q (q (w 0x93435d861f15d2 0xabc2d4891b0cae 0xc0e1814d15fe 0xc6419f88b3070a) (w 0x2f0c4bb89b50e46 0x12c4d387070ab6 0x12c4d38da50e4e 0x12c0ab89a68007)) (q (w 0x55e4d2871f1366 0x2d1c0a184c508e9 0x1be415a85770aea 0xe1457f800f05ce) (w 0x200454e88250386 0x16447bd88b5115e 0x26d44c689ab0dae 0x300c18c833f0ef6))) (q (q (w 0x1c1c46e8ac50e3a 0x1b3c4bb855f1352 0x1c7c4d9804b134e 0x159402a89a2801f) (w 0xd0419f85a902ae 0x148c38f89b30066 0xc0ab42918abe 0x3c3bd82910b16)) (q (w 0x157c38e871f1366 0x1c7c4d940038e0e 0x1c8a007c9a70096 0x3c2af87070006) (w 0x1c3c163890a8007 0x55e32e89a4801f 0xa4641582c10955 0x7ac39980c50209))))) (q (q (q (q (w 0x7ae02282171f1e 0x5210bc70f09a9 0xc345c540158e16 0x27b4156845c861b) (w 0xa8c63b407980f2 0xcfe3f982a48547 0x242a1a0c7731ba5 0xec4309445d8e1e)) (q (w 0x86e2ae821a8763 0x912132c55d04c9 0x1a4399847717a2 0xf0a034c23f0472) (w 0x1e44e542458562 0x4dc4ab40798da6 0x1c3c047821688eb 0x78e32b81e2811f))) (q (q (w 0x28f4255c3c30f3d 0x13562f0889d153a 0x2d3209ec5cb0279 0x8cc79045658886) (w 0x1b4e3b5833c8b53 0x382a202c6230809 0x18e236bc70f01a2 0x1eec272825704b6)) (q (w 0x144c37a84f7017a 0x95e55188750a16 0x31920a0c76b0281 0x96e44d823101ce) (w 0xae405280070ec1 0x3c4c17640a595b6 0xb0c3868a4d0a9e 0x313c27b87608deb)))) (q (q (q (w 0xc0a38ec5371556 0x1f042cd82a1050a 0x28605081ee8543 0x28405e814f1d85) (w 0x28ea0a7c2a10f6a 0x2d5c07f826b025e 0x11045cd8cc7062e 0x39c165884f0a62)) (q (w 0x37c6dd831681ff 0x29443118621120a 0x2282097c2cb0f1e 0x111c32141ef8c4e) (w 0x123c0c9843484d7 0xa861b68d9d07de 0x9c2181c2d309d5 0xca469b42718556))) (q (q (w 0x2d40c0815e87df 0xb4c0628f2108a6 0xab44eb415f950e 0x11a43a441818cba) (w 0x9c506445388de 0x190e0a689c289d7 0x1c8e0c883b707d1 0xacc08c87db1e75)) (q (w 0x1d2638f804c8e4f 0xe9c35a47998096 0x1e0668087808d6b 0x189433d812906d1) (w 0x1cb41c289968f73 0x30dc06f48039852 0x10d2433c2cb1236 0x157c08048a18f92))))))) (q (q (q (q (q (q (w 0x22ce48d81018e0e 0x29fa1d2c1670749 0x30dc6c48eef1e42 0x121408048dd8e0e) (w 0x34646bb88dd0b0e 0x1c1c61b81070066 0x12a4253852691bb 0x23fe3418169182e)) (q (w 0x305a368c6d11aed 0x242e0b486891afa 0x242c11c83570061 0x2d40c588ff0da2) (w 0x346461b8e951232 0xc638382c51236 0x23fe38385451599 0x1c1c2af8bf90201))) (q (q (w 0x62c0628e1c9217 0x1c1c25a8d190da2 0x62c1d28ae2927b 0x31408080b50dce) (w 0x23741cf82d31a32 0x232c34440318062 0x1a22149c2931c0a 0x324350801506ae)) (q (w 0xa4c399818b1c3a 0x3f401886a311d2 0x1c1c25a82d31a32 0x40200acae7127a) (w 0x326383839d0e7a 0xda40648b1b0061 0xb4c25a80150d06 0xe7c48940158e0e)))) (q (q (q (w 0x237423d83fd0abe 0x1a2a018c707002a 0x1894018868d01a6 0x1c1c00a891b06b6) (w 0x1c1c61b40158e3e 0x3f200ac0150063 0x12a429340c994d6 0x1a2406484870e52)) (q (w 0x624368870711b6 0xc409a80af0252 0xd7c383835d1236 0x221a00acd19002a) (w 0x138c018c5270ab6 0xe7c2e940c98e0e 0x1c0462280c901a7 0x194538801500ca))) (q (q (w 0x1c1c01885228193 0xc445280c88063 0x12a434440c9802a 0xc40648293896e) (w 0x189405787368063 0x1a1c60b8d9d0e02 0xa4c46d8923160e 0x3260188015114a)) (q (w 0x1c0416987190d19 0xdaa064c0c90e0e 0x324149c91b015e 0x5449187070062) (w 0x246c09a836a8063 0x1c047b482d28193 0x248c38380310192 0x1c1c4594031802a))))) (q (q (q (q (w 0x14921abc0151246 0x1941ab84b30abe 0x246c11c8129015e 0xc400a89230e0e) (w 0x246c062890a86af 0xd5c1b2816700ca 0x5449180310472 0x248c48d81010e0e)) (q (w 0x192080c707002a 0x1a14510847b121e 0xd5e25b864c82cf 0xd6e48783fb0a51) (w 0x15140b3835700ca 0x8e4080870105a6 0xc4a018c7070062 0xd9c46d805f114a))) (q (q (w 0xc400a867704de 0x29a02fc7070a8a 0xb4c71d8a430802 0x8e41b183670e02) (w 0xd6406480d2814f 0x8e40318707186e 0x151402f80a7072a 0x100429440a7802a)) (q (w 0x34a438082d31c76 0x542a2805f014e 0xb4c1fe8e3a814f 0x147c5c082930e02) (w 0x151400a8239014e 0x29e02f8707186e 0x246c312847b06c1 0x3d545a140c9815e)))) (q (q (q (w 0x11ec1cd84330882 0x29c032891b083a 0x19fc25a40d38e0e 0x324069810185a6) (w 0x54053806511fe 0x17c3838c370062 0x1c1c2a2835a80bf 0x29c0948100814f)) (q (w 0x543838c3700be 0x1c043dc40158062 0x5400681448063 0x264c397836d1eaa) (w 0x23045638b6501d2 0xc01388631626 0x5400684d31a32 0x17e38f804d0096))) (q (q (w 0x17a053c7b701b5 0x2d243b4405f8026 0x32630f823f0dba 0x34e0d88c1b0d19) (w 0x1dd402580151bf5 0x34c32540e980be 0x1aec3bd8b1f0c92 0x3407489dd0c3e)) (q (w 0x1dd402580151a32 0x11e402f40d380be 0x264c596817081d3 0x34c1d988e701d2) (w 0x9c3ba804b002a 0x3464001805f173e 0x19d200ac05f05ee 0x9c68989db0a96)))))) (q (q (q (q (q (w 0x264c18d86911c5e 0x1e468c8003161e 0x1d2400a89df001a 0x9f447a405f8f32) (w 0x3a6367805e81a7 0x17a080c09300bd 0xac43ef4145873e 0x9c1d9889082e3)) (q (w 0xac40e1831d1c5e 0x164447789971302 0x4040748d190006 0x6c638f804d028a) (w 0x23bc4cb88ab1301 0x38bc01383b319f2 0x5140748d190006 0x6c439588af153a))) (q (q (w 0x516080871f009a 0x1c04310813517d9 0x31ca044c0850112 0x10443a38c5916aa) (w 0x1c7c1698135036e 0x352c04487330d8e 0x41c00a87071c5e 0x40402f8abf0e36)) (q (w 0x3a444b8d1901d2 0x51403c8ac51a32 0x4dc3a4405f80be 0x13202fc01500be) (w 0x344a044c04b17be 0x4c0268027026e 0x5468c80030e3e 0x224006807913b6)))) (q (q (q (w 0x36367805f05ee 0x134025805f1bfa 0x162c63540898e3e 0x341268e811646) (w 0x17c68c8013004e 0x2242a28015026e 0x71a074c71f009a 0x19c431c81530342)) (q (w 0x21fc204872d1da2 0x2f9419b85d5158e 0x162c46188c1092a 0x2c8c3aa88bf11aa) (w 0xc1d986571eee 0x4c013800d16de 0x5409b805f1a32 0x13404485450e0e))) (q (q (w 0x3a12001c0e90e3e 0x9c02f80030cae 0xe00680150026 0x34640018b0f0499) (w 0x4c013800d00be 0x23ac11540038e3e 0x4e0d68462801b 0x224200ac7071805)) (q (w 0x264c15983271d1e 0xeb4473897d15be 0x9c3ba804b073e 0x315c001814d173e) (w 0x12c36789da80bf 0x532044c05f009a 0x157c383800318e2 0x224049804b13b6))))) (q (q (q (q (w 0x17c026804b13b6 0xc62d40898e3e 0x3a638082cc8127 0x40633889350cdd) (w 0x41e494858f0af1 0x3c920a2c03300f1 0x12c001814d175e 0x154c3b7871f009a)) (q (w 0x22d44008a1d09d6 0x2c426987e700f2 0xc0a687131326 0x12c587808900be) (w 0x54044c71f009a 0x24a00ac0890abe 0x1b3c02f8015161e 0x154c06a40158112))) (q (q (w 0x1b3c4c980051a42 0x12c001814d161e 0x154013871f009a 0xc0a68b0f00be) (w 0x41a001c0151c5e 0xae410940158f3a 0x194c0c08a02804f 0x305c6ba404b89d6)) (q (w 0x12cc36b88071bc6 0x45c229404d9bba 0x23ec4e18a050236 0xf1c14e405f8006) (w 0x189409a4089847e 0x2d2017cacf005e 0x24e0c585891d62 0x2c63128eef14ad)))) (q (q (q (w 0x32520a6c5211115 0x30405a41538006 0x1a1c0348684835b 0x6c615b845280d3) (w 0xc420dbc6530c61 0x71e16583cb066a 0xc5058beb1409 0xc5c14c8dae8427)) (q (w 0x7ea126c2cb0796 0xb2c1e58317038e 0x7a464041c7849a 0xb2c1e58317038e) (w 0x4dc40141c78006 0x71c3618dae83d3 0x7ee20d8406838f 0x1cba0e3c0e7038d))) (q (q (w 0x14321814b18da 0x9360018033158e 0x2782137c7730b09 0x2b0c4e9853519a2) (w 0x9be001826f13ee 0x22d442880f10a15 0x27841ba872f09e6 0x31b46d78cd11386)) (q (w 0x1e42c2876b1416 0xa4e00186bd0066 0x134414ccf210a61 0x7bc11f87330902) (w 0xc797423f94b6 0x379217bc653059b 0x119c2bc404d809a 0x29ec018868c8627)))))))) (q (q (q (q (q (q (q (w 0xda4087857b08ce 0x278421b844e866b 0x19ec33e845d09ae 0x1d9c5d183350482) (w 0x26c4158899d182e 0xabc19e86e51b5e 0x1a7446d86bd1a66 0x209445a885118da)) (q (w 0x23e44fb8c29115e 0x282c01980790d1e 0x307a19ac0031e56 0x1f7c4ce43378f0e) (w 0x23ec1b68c1706af 0x13e427d84f30df2 0xd5a1acc0031362 0x13cc37c88fb1d42))) (q (q (w 0xc4d884f909f6 0x247c018870286af 0xd641ab82c50e1e 0x1e427989e11b5e) (w 0xd66001813f0066 0x296c064c0c91641 0xcd430789ff0c1a 0x30a445a880106b2)) (q (w 0x282c01980790d1e 0x23e446d869d13ee 0xcd600186bd1e56 0x227c5638c2904c5) (w 0x58c2b043599cfe 0x189c31280310252 0x2802018c8db0e02 0xcc01886530192)))) (q (q (q (w 0x1af452d83351e56 0x32630f80c88063 0x1af4094cba30ecd 0x10dc119842486b7) (w 0x3c821aec5330a72 0x14ac582843d14f6 0x14cc1ae8dd10a52 0xc4064835906b6)) (q (w 0x296c19e8daf0dca 0x1af40198079066a 0xc634e868f11f2 0x189431385331249) (w 0x255c61489bc866b 0x2b9419a8e7e86b3 0x1e43478359116a 0x43c2b043358066))) (q (q (w 0x26c41ab8cb7018e 0x4fc19a89c31262 0x189431387010c1a 0xd6445a8801115e) (w 0xc01980790d1e 0xf4414e8c80866b 0x236c47c86bd066a 0xc399867b0062)) (q (w 0xa760018f2b087e 0x48e06e81230359 0x56c2a781c10525 0x14ac29980c1016a) (w 0x135c709843701be 0x1a3c372829d0ece 0x189409186790dfa 0x236c01887010c4e))))) (q (q (q (q (w 0x1d7c35e88f91e56 0x306c29840c18d7a 0xcc4ad8b290d1a 0xd62091c1c101ce) (w 0x1e40918e55033a 0x1f7c4cc41238066 0x7cc3f08653135a 0x13ec37c837509fa)) (q (w 0xc019807909f2 0xd343298e768383 0x375c0458887043e 0xdd437c81c11bba) (w 0xd343078e768383 0x22c6998887043e 0x37746eb858b055e 0x18b468d429d9bca))) (q (q (w 0x34e40f987d91cc2 0x20041ba81c1053a 0x22bc5d98003101e 0x1e472a8359116a) (w 0x706314813f0066 0x10dc21982311265 0xa746688538853b 0x14b460d868d1652)) (q (w 0x48c29981c101ce 0x2b0c14941238066 0x221a0e0c8f904de 0x27846ee8265043e) (w 0x261c2798357069a 0x26c479489310752 0x202c40781c10256 0x183c45a88af1002)))) (q (q (q (w 0x270c4ff835906ea 0x1e406081231416 0x3cac47c86bd0066 0x4fc34f869d0d1e) (w 0x306001803111b6 0x2d245748b290859 0xcc34f80310182 0x26f400f89968063)) (q (w 0xcc03c8e711536 0x18c5a0401f958e 0x1a1c0198ae91652 0xc436686bd0c3e) (w 0x48e450811c8183 0xcc0608a5b0191 0x132c36440c18d7a 0x40c5b883d48193))) (q (q (w 0x322081c6bd0ece 0xc435e868514e2 0x3243128f208193 0x40c0f78ba30a62) (w 0x32635e87670062 0x1a24376825d0d91 0xc435e84d1099a 0x97422a86ec8207)) (q (w 0x1a143448ccb0806 0x1d9c5d180c10062 0x12947b741c18d7a 0xcc0e08c1b00c6) (w 0x40c399818b0062 0x32635e87670192 0x1bb2081c003030d 0x31bc3128487094a)))))) (q (q (q (q (q (w 0xcc1e68df9051a 0x32404280310d7a 0x3260018150810b 0x21635e80850ecd) (w 0x2e8c797843719e5 0x1af406089ff0ece 0x2b0c49841518006 0x27fc30789e109e6)) (q (w 0xc4e187e7115e 0x282c6368265030f 0x62409d41c18006 0x246405a831105de) (w 0xcbc161891b01be 0x4ee387891f0066 0xd3410f88871bb9 0x4ec09589b10752))) (q (q (w 0x7044e98bf713c2 0x22d44578851101e 0x5444e187e706ea 0x21406086bd00f2) (w 0x3cac5058c6d13ee 0x4ee001803311f2 0x7cc1ab83a91221 0x27fc30789311362)) (q (w 0x22d440088af133a 0xc4e18ea10e5e 0x27dc060807919a2 0x207401988f918da) (w 0x4ec750899d049a 0x5460018f2b1416 0x307a0c4c6bd1b5d 0x7141ab87870326)))) (q (q (q (w 0xac44b187db037e 0x183c47d89b103e6 0x22d4400899d13fe 0x7060018ea10e5e) (w 0x5440c3826f0525 0x93440e81c10312 0x31b409d8ea1133a 0xcc03c89f71416)) (q (w 0x7fc0608f2b11f2 0x14e209dc003010a 0x19742ca41519586 0x9944ee41878ca6) (w 0x197456089cf0383 0x93632989f3135a 0x27cc50085911dd9 0x93444f8ac70ca6))) (q (q (w 0x4ec0c3803300f2 0x23e479580c1010a 0x1ce402282fa849b 0x26644e7809918c6) (w 0x14ec32989bf135a 0x207444f87150a66 0x1e400f85911012 0xc0f982630066)) (q (w 0x23e40c3824d1caa 0x4ec04280c11e56 0x27cc58a8998803f 0xcc03c8ac70ca6) (w 0x57c7568bc88133 0x7bc4f9853b139e 0x1c5431485330062 0x395404c889f03e6))))) (q (q (q (q (w 0x21409d801f0312 0x23e479580c10d7a 0x26609d86530006 0x374404789390e65) (w 0x62652d81ef0a86 0x85e3878a37042d 0x1f2126c6530275 0x11dc25c84d708a2)) (q (w 0xbbc10886ec80fb 0x84660b82c51c32 0x12d403e8065018e 0x3b9435e803103de) (w 0x1734042801f0132 0x1f601988f91e56 0x8fe343823f0d09 0x2b421184b90421))) (q (q (w 0x14a4295843709a2 0x8fc37e81ef00fa 0x2140198f2b0b9a 0x23e4018801f0132) (w 0x133414c40338d7a 0xc400f81ef0066 0x3a6c3b840338d7a 0x7c09480330c4a)) (q (w 0x109a019c6bd0062 0x2640198189049a 0x23e435e813b003e 0x7e06080311e56) (w 0x17ca018c0cb042d 0x36dc5ca886b0922 0x64c5e940338d2e 0x11cc2bd407d8712)))) (q (q (q (w 0x2660018c80810b 0x2b659b82870b35 0x17cc24d863304ad 0x1e445b2872b0e5e) (w 0x23ec46088c7158e 0xc4f0859f00fa 0xdb40348ad88183 0x1cac397899d0d1e)) (q (w 0x21ac30f8ac716ca 0xc4a78ceb13fe 0x360c32d84c08253 0x1cbc45c87910be6) (w 0x1f447d8435070e 0x1d5c1d38287166e 0x190c58989b10596 0x1e0a03ec0031aa6))) (q (q (w 0x142c4c3899d037a 0x1e4424e8d831136 0x22d445788b910a2 0xc2cf88fb0e5e) (w 0x1e427980328277 0x8bc09d836d1da6 0x1ae403e8051091e 0x2b430987f11112)) (q (w 0xe9c165812900e6 0xa1c77389b10d56 0x2c4c59b87530eae 0x198c6a986430182) (w 0x27842cf801f09d6 0x79c04940338006 0x1ccc039ccdb0266 0x168c3d18273005e))))))) (q (q (q (w 0xb1428d88651a06 0x1cbc4ce8643070e 0x167c47d8b650fce 0x176c03c8a0b13c2) (w 0xc4fb801f09d6 0x2ab40498732805f 0x4d203ecacf1c0a 0x1f2049c12d0162)) (q (w 0x162423e8edb182e 0x146c4328d030126 0xb4c03e40b1858a 0x24c68183a5155a) (w 0x15c12a407d90de 0xb44538812d06d2 0x189c0f7893b0482 0x2ab4169836480af))) (w 0x24c03e8d03074a 0x15e058805710de 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,249),(2,229256563482677),(5,1842008533760098308),(6,23576193511987594215571486),(7,8670987645270283952290),(8,1387139475112747028),(9,128654538793125),(10,470966914614799556340997362478123650924548),(11,126941897095547263606235140),(12,981874339568910491),(13,981891931754954907),(15,2089195),(16,1153045214430625825),(17,871611341004838072228642357280),(19,3615931166055868063766),(21,4612172457768370216980),(22,1878054926387961875),(23,114857251080871993173540959),(24,7969952816527339593890),(25,71032213884862647493181528),(26,1787965339641208836),(27,314474551197998042845618012164),(28,1468216364308684866),(29,7140250009032021575736528674111565),(30,15503777943),(31,1153060608666935469),(32,8377100688286760867958216534483026),(33,3320792278522405650501),(35,12080996517),(36,614054530138126393590352691218),(37,2080894),(38,117110136520873),(39,17047576702),(41,1842014031989407748),(42,1144037462735388731),(43,76171108344369796186013883),(44,4686036005154961473596),(45,1071983718800285879),(46,1441184869865873447),(47,579412157863798495400436187163),(48,1896048432163233828),(50,13691617436),(51,9371792768990681841823),(52,71939794188743396600070299),(53,66195846762331351272308884),(56,432388448268328987),(57,5111749118739917125447454995792031),(58,106390158035979637269012512),(59,1369127825113989160),(60,1785946),(61,1153061709319774391),(63,94904624722236330264117283),(66,57495804275337913534358072170318938138),(67,23576857594774246886965252),(68,8781708627814798188713),(69,117111478722739),(70,777511577262194832877031866391),(71,8117540287063193460898),(72,1040455772226904222),(74,96725281459813916304801824),(75,17181958319),(76,1884328),(77,13020446739),(80,11437260579666835709971),(81,17047289982),(82,69293757928318546660377865760627154974),(83,152284373901330),(85,8670816494189718904986),(86,14353287334229185380430),(87,106663500800149),(89,109963646017594),(90,7158138430403755819156),(94,1243022086335799314),(95,1243039678521843730),(97,106664775925909),(98,117111008805013),(99,873797844385112213),(100,69521056885098027919802459),(101,959373385405841557),(105,2170443155346861299501397461663748),(106,1873616200765202485),(109,152834129715218),(110,106663500832919),(111,106664910143639),(112,7822324820191506407575),(116,1040456320841851048),(117,7969817694242719645847),(119,15503990985),(120,1117009269243183173),(121,11363464596172608782371),(122,7600905337914900496554),(123,1117002666804420677),(124,1274547283727392786),(126,139651869827254),(127,15503679671),(128,60149798141751235799932432834730622980),(129,8486340043503918055506),(130,68010047220550132426768520),(131,7017953911644213732114844082192388),(134,539067419000905798761328439263165797466151),(145,188184417019210815777936654340),(146,12282306723),(149,1116994974384062515),(151,1099005315423625399),(152,126456051998774),(154,986394983572717723),(155,15704498285),(156,13020618931),(158,9335047913925221171363),(160,9408979011457126981813),(162,2089050),(163,17047027838),(165,17114603707),(166,201765618565150),(167,435612939495225548672492431849952580452373),(168,1008922877045448793),(169,16912810108),(170,126033911165968225795260436),(171,109963377582134),(172,1531274456545771525),(175,604182446987116810461181714594),(176,66801121486525338326737053),(178,9335047897981899915421),(179,4949497274085001769364023431159980),(180,846779546430947482),(182,900822188176105523),(183,13909115278344661123103),(184,6247190151800804315119281420517380),(185,13909417042062166655007),(188,7018411948854286449054533474811925),(190,109963243364404),(191,130869688240410236721250326),(192,139653479907449),(193,824256599485063327),(195,15436537977),(202,1297089471455658007),(203,126455917781044),(206,1715997914080157784),(211,134155184283796),(212,127243058301481241373081635),(214,7158138430403957178518),(215,9445836476856116134059),(216,2170443155347193376926270300061700),(217,1396185707164639270),(218,1157554312018534575),(219,1035951071879438425),(220,208922913775708),(224,69521499674509241670746196),(227,17114292407),(232,94569275629730),(233,138551887888505),(235,1396185707164540963),(236,70729171052474814881349786),(241,31132717790371871201706014),(242,10847144907794660253730),(244,14020579461489446854747),(245,38386022455304747328085463314986246308),(246,828762948495548552),(247,1071986469458370723),(249,136351657132089),(252,2211010453457959771250509704626196),(253,8338887699101512155331),(254,71335294362929936121258146),(256,1270046982769172501),(257,1058448729051619482),(258,1139534415615467691),(259,1013427026294882473),(261,1139542112129949884),(263,1139531666299658441),(265,9298212921440498843690),(266,69520023849412203342274724),(269,7859218299542027092124),(280,140201558532279),(281,1646787),(285,11363685274753574543410),(286,14497202350),(290,115463853326510728799494191),(295,1062978718233223331),(296,96725429042773705840017453),(297,855785096552456355),(301,140201222922421),(304,8523418197930777542850),(305,126458870571104),(306,1008923428009713833),(307,9445881522747323621565),(309,24483625881584896529629188),(312,8707709974640019710116),(316,959370086871089316),(321,8486331036855291936930),(323,210015244501039),(324,1153052362329677997),(325,1144052856032034879),(327,13355929156956256428111),(328,567659611650740237131398539411679724404740),(330,74961887138102022064480297),(333,131405465510039),(336,64474048793096376893268679392244367364),(337,17114833079),(338,1369121227842879528),(342,1892553),(355,13020602547),(356,14130629349410131820570),(358,13422755943),(359,1040442027123564713),(361,13020651699),(362,126455917781049),(366,127243427452557489923858453),(369,1892568),(373,846777897163456660),(378,8781708652003919814830),(379,1638503),(380,9371999958213174616116),(384,11437233557519181668374),(385,76472712524400505577291963),(388,32039412254177979615526942),(390,69823804871354847736512663),(391,8523323608043005337778),(393,12766061181414587195418),(394,1040442026989346984),(402,8301940157861751857321),(405,1071986469458690123),(409,4686035974915774267396),(411,53170965736186749693061723313544626180),(412,7158138430404091420820),(414,17181958331),(415,1747423596542001192),(416,17114603703),(417,1139527817472065737),(421,792376528107145132633334587418),(425,7017978670445036409790575547867140),(428,14020534404598761095259),(440,1646751),(443,115459795290551527685185608),(446,208915598368813),(447,1711436584387567645),(453,208915598319661),(454,990910679572709445),(456,16040943774),(464,14228742341),(465,138552223965370),(469,1414162722144378906),(472,1765453939111026734),(476,427412432859333708665878816354712972050436),(477,8080592741425252499626),(481,115463853326510728799469615),(482,115463853326510728799469599),(487,14315015701711213002756),(491,139650796044470),(492,3615931166055868063782),(495,85231410343862726935412763),(503,1387175209240772653),(507,427445830382119131187872109894350653554741),(508,1843383),(511,129208119845033),(514,140203236073635),(518,1040432681274720425),(522,972890232944361608),(524,1468229558850879559),(528,121509458256066),(535,15385147557460872699908),(536,819721658540924933),(538,1747438439814627332),(546,127008694149270),(547,1769956437951479812),(550,1720444883825385534),(553,264946674236677399775751061508),(555,8781713147908308115632),(556,1769956439092584452),(557,117111948648643),(559,15772475593),(560,7969948313477736579208),(570,208922913775675),(575,1153060608600088757),(585,104576031423285595912945741),(587,7343049350197241128486661276581930),(591,16443195450),(592,1783467236833591300),(593,128452353245149422426865732),(597,63476924660175675225109633277454860318),(598,1823999633479925764),(599,1878059873988960291),(600,140753461944496),(607,9445872510601273286843),(608,115457101611025164501631006),(611,1711436584387780661),(615,140753327743152),(618,62642445429857943788732766692066123826),(621,12986944727089064566861),(624,1513254010252525640),(625,1022438076189417620),(626,1805985234970443780),(627,1153052362329940169),(629,17046683768),(632,1008921229322191048),(650,9002857885317668946068),(651,846776247359185044),(652,12986944727089064615967),(653,1058466873409495221),(654,117110606323893),(656,224855362748446),(668,1008922878186299481),(683,8154433759266351587464),(690,127007485903006),(691,4685909874676098007071),(703,8265096210405583953978),(717,213860246470686),(721,208915598680141),(723,1387139475112828948),(724,13490208919),(725,217708537167902),(735,123709890928812),(737,873801694353637530),(744,112161730027669),(746,3449189),(747,846779545894019226),(755,3542202753600092225566),(757,4686017983609693503543),(760,62642323680923100840896280828242526212),(767,11363577186163293044765),(770,38386973864503724363874363),(771,1139544861982859477),(773,130857387466947),(777,215509513912350),(778,213861655527428),(780,1035951067718426709),(781,1896074272699867186),(782,1720477324451766382),(788,1035951073825595481),(800,13208440772759499882534),(801,12483231802),(802,933445177037821636662268747858),(803,69823841800875090709463190),(807,1071983718196240553),(808,127008694149303),(820,1139531666299625668),(822,1751936541212688388),(848,139104127639708),(850,1153060607593390268),(855,11438125272444625674278),(858,954863731954147380),(863,115457101728133599696740407),(864,145657137991884338798340874955976585134084),(867,16040911006),(873,17114833083),(875,959370086871089321),(876,12544276913065319637074),(877,11437445227251558137903),(878,1062978720179380399),(879,1139532216055193765),(880,572008833413980182),(887,1153052362329948209),(890,9334971336788368859305),(893,237501088940082),(898,1787965338231652356),(900,1788045606406217762),(904,15436562490),(907,225330175238654026754770034692),(910,31060366573502569854212510969555304217459577569300),(912,1139513522209980564),(913,11806488217657130024991),(914,8458354135214176801479273143296082),(915,242663753787876050948525039647),(920,97318457401512),(921,13825851550),(922,210015244476447),(924,1441184320042999840),(925,15973802179),(927,1769950939722170372),(928,462800137686987720918924717836829974495236),(929,1099007517198311605),(930,1805979736741134340),(942,140754602885271),(944,6287821823397080316826903453614098),(945,14499577742232557813764),(946,140203706294462),(955,1032516953986783234313620774962),(959,1751946989861617668),(960,14463967798671845343323),(961,1769961388371099652),(962,117579473290159948114051094),(963,1787979085415464964),(964,8376949635118416150647697652203550),(965,255041340828965974745089818628),(966,980472087971674499862600310788),(967,134155586724023),(968,3514721),(969,1751970081485447198),(970,140203236335782),(971,3547457),(973,1711436583985127484),(974,225328059175747842285173432324),(975,115457101723629448165965854),(976,56494056020445599944195915579765571588),(978,7951576103739031241815518142332974),(979,1103511114074251439),(980,25692736060538478311809058),(981,102762052371028396944760900),(982,7707630123940124130319797833916420),(983,130869835760325128897200163),(984,129660910084843282132140099),(985,187473309876274),(990,2498837),(991,3350805),(992,3186967),(994,8539877397150623018251541990006788),(996,3186971),(997,3219739),(1000,127243058445614023782727747),(1001,233103042428978),(1002,12544200351321898524740),(1004,227055728476210),(1005,231453774987314),(1006,235302065684530),(1010,210472778704296257388619669508),(1011,208915598639163),(1012,3186987),(1013,3219755),(1015,3285291),(1020,11806353088777319522335),(1023,3416373),(1024,3449141),(1025,14020534401300226211931),(1026,3547445),(1029,3449143),(1030,3547447),(1031,3383611),(1032,3416379),(1035,3547451),(1036,4686035974915774119940),(1040,25692219515670119061798916),(1041,1724912746170351648),(1042,3383643),(1043,3514715),(1044,3416411),(1045,229254751731762),(1046,14353287334229856444462),(1048,3252551),(1049,12544200349672429731907),(1051,1098999269653323977),(1052,1490733261054509060),(1053,3219787),(1055,10441334571815429300290),(1057,3252569),(1058,314470321617926425320769159172),(1063,1769655),(1064,3449173),(1065,1040432131384615062),(1067,9445872510601206177980),(1068,9482765986102764806313),(1069,557137098163348134175169650777),(1071,9445872510600535015637),(1074,1058466321506148515),(1075,1099007514245521559),(1076,2892123),(1078,572017629775437850),(1080,1153051260938985641),(1082,3416421),(1083,15772475590),(1085,3449191),(1086,1387175209643450404),(1087,3416427),(1089,3481963),(1094,1153051262080065712),(1095,6247190154822971281194417232568324),(1096,314474551197998042845618143236),(1097,37782916801080430097506354),(1098,140203236540617),(1100,1153045213960806572),(1101,12752183477),(1105,169328750534697),(1110,14056855885013754445856),(1112,4612231013361833705528),(1118,1499225),(1119,38387453542908282603651134),(1126,139650460467263),(1127,1751961284318208030),(1128,16980484252),(1129,1067481769648562348),(1131,140754468643004),(1133,15906726044),(1135,126457461932182),(1137,139103322218668),(1138,1720506461778788479),(1140,139103053717676),(1142,76775607935975732257636522),(1144,1153060609203863713),(1147,58488242837371877212565707232567984132),(1150,129208120066204),(1152,1135009372893061174),(1153,93695846661222974798356530),(1154,8633950029289935356063),(1155,115457101678586854822494238),(1156,15503892681),(1158,126941897095547263136473092),(1160,11806353090426586963997),(1162,11363577187812560371741),(1163,130857387475139),(1166,1274554980711415812),(1167,134156190654627),(1168,240187571256408378218071080964),(1170,14497104034),(1171,1720444882952609847),(1173,1720477324451766366),(1174,3858174576317636185872762697997317640739340292),(1175,13624737989),(1176,124830741298040616528920658),(1179,210015244501051),(1181,1071985916481134748),(1183,1860056471602683959),(1184,115758115625862551181082653),(1187,1139540462862295221),(1189,11476992165),(1191,1720444883556900943),(1193,4612231013362437890104),(1195,208915598770235),(1197,12282405030),(1201,1387141674270367780),(1202,2924859),(1203,1387177408398270500),(1205,11437553315291949621286),(1207,38387859308217061452742711),(1209,113262516822174),(1210,1711436585126027349),(1212,1139544861915750613),(1213,13423149177),(1218,1531277205727518793),(1223,15503917263),(1245,127008694247631),(1250,38387859321729511548502072),(1269,134155922219171),(1283,9298212981914779746415),(1288,8523301081247567298711),(1290,73751411792017094171631673),(1291,100066833408057),(1292,11363577186163292930067),(1293,15503646889),(1295,14497136823),(1297,9150409311109021220904),(1302,1008922878186094661),(1303,15503917257),(1304,208915598770229),(1306,1139540462862508220),(1308,2761035),(1310,3383607),(1312,210564866211893),(1314,15436677241),(1315,13490503830),(1316,7158151949999267856534),(1317,11363464597822077575204),(1318,139101912670389),(1319,14093884488297558581339),(1320,134156191064242),(1321,1270064574820999191),(1322,1622105),(1324,4686036005156035502171),(1325,140203705983135),(1326,6896623436807041948625028531265587),(1327,1414164371814653978),(1328,1058467421688979645),(1330,8265114223707065335944),(1331,1630363545428901930),(1334,16040910999),(1336,1071985919098577069),(1337,563010433742094389),(1340,15973802191),(1341,1071985917487964323),(1342,1342104578082299938),(1344,12986944728738332057629),(1345,29231214808625535312688619515614779011505802403858),(1346,1396149973036736550),(1350,127007888842902),(1351,1531273906991308805),(1352,38387453335714659312222246),(1354,1387210943570026501),(1355,11400367093718708535338),(1358,3383679),(1361,3416405),(1362,1866199586675567109017255218135060),(1363,210564597612600),(1365,36573400640615597048528916),(1366,129207314702490),(1367,11584834533905645584426),(1369,123159329726664),(1370,140752589496480),(1371,1720444883154198590),(1374,9003002018649834348744),(1376,1693419986855043127),(1377,1646775),(1379,3416445),(1380,3121529),(1381,15503745174),(1383,129207314800794),(1385,1139515171880214682),(1386,959370087005331634),(1388,855787295844245658),(1389,210015244378174),(1390,1860040528281378866),(1392,37783396411924394239557688),(1394,3449209),(1396,15772475558),(1398,15101141142),(1399,210015244632111),(1402,194072326029406),(1403,130857387704521),(1404,1071983720075288745),(1405,3121493),(1407,37782326334113491792052260),(1408,14130485216627722174490),(1410,126457461932231),(1412,15238064573652946378846),(1414,129208119910569),(1417,210015244501047),(1419,1769495),(1420,136353737015350),(1422,139651399532665),(1423,1153052362262978765),(1425,4686036005156035461182),(1426,130857656180934),(1427,14094753694017871347743),(1430,15772475431),(1431,8523224525002509672598),(1432,1099007517198344373),(1433,15503999183),(1435,210015244525599),(1436,124809402450117),(1437,1144050660566425726),(1438,1071983720075485385),(1439,1153061706232570032),(1445,127008761045161),(1447,127007418769566),(1448,121510263562434),(1449,139104597319867),(1450,130857387598025),(1452,12986944728738130665545),(1453,136355481845859),(1457,139104127262869),(1458,208915598639157),(1459,15503917251),(1460,128656686538949),(1462,208915598581789),(1463,15705358435),(1466,17181958351),(1467,1396149973036736534),(1468,11363464596172743024660),(1470,11363757330148522106900),(1471,208915598762044),(1474,14497013919),(1475,15436415097),(1476,76776087821537072431087708),(1478,1148557009576886492),(1480,1720444883154198587),(1481,8523368656685273522371),(1484,13826072750),(1486,1139544861981777981),(1488,1058449279075770522),(1490,1715990213807235125),(1492,104575662488404121520398365),(1493,11363464596172608708628),(1497,126456320434234),(1498,14130620340011451170884),(1499,1616862092395864126),(1503,1058458075168858268),(1507,614082641722238621718240624804),(1508,14295834798),(1511,851282596235452572),(1514,1369121227842871336),(1515,76773726363573865208463530),(1517,792359005176811855153662984224),(1520,139651869827258),(1521,3615931166605556752425),(1525,563010433741979690),(1528,210015244632123),(1529,210022760964158),(1530,1071983720075174051),(1534,4612127421773908451378),(1535,17181958375),(1536,17114833127),(1538,1153061706299465897),(1540,14130629349410131845146),(1541,1396148323836420134),(1542,1396172513293557801),(1543,9445804945609732980912),(1545,112712626946228),(1547,112162871140533),(1550,11585127268431583174682),(1552,126458065264724),(1554,1720444883825385566),(1556,1711436585126076507),(1557,855784546662473897),(1559,4685914399168258302005),(1560,11437233557518980358191),(1565,1720444883153903647),(1566,11437481256048577101871),(1567,1711436584387518493),(1568,71637488735172821102379162),(1569,1153060608666992821),(1571,1139515171880214698),(1572,905324691983769766),(1573,116561655308372),(1574,8781690634856362746021),(1577,209465085984824),(1578,123708548628649),(1582,8523251548799699968169),(1584,1013430876934635553),(1586,13893181590),(1593,124808261599429),(1594,98967321780281),(1598,572025879535648827),(1599,8523224525002509721750),(1601,12544222867670566584397),(1603,1724932538856038453),(1604,4685914399168258334775),(1605,77379554463063518184251586),(1607,1053954476615459010),(1608,1878054926186668085),(1617,1153060609204248796),(1620,11437553315291949621270),(1624,10183012602437211217941),(1625,38387453497865138430500917),(1626,4685954936513512489010),(1627,563009331009085466),(1630,116559507824724),(1635,104465954169010),(1636,1720444883153936415),(1638,134155184283844),(1639,1878059874593038386),(1640,1745079),(1642,1342130966160039973),(1645,9298217479471321538719),(1646,11363577187812761837597),(1649,12765570287955625025562),(1652,1693419986855043128),(1653,115465402853035462873514063),(1655,136353938341942),(1659,136355146301539),(1660,1720444883154198583),(1661,15503794326),(1663,15503794359),(1664,1720444883556851791),(1665,1135030266232471725),(1666,15348663880934477979698),(1672,229253677752355),(1674,12544200349672429494291),(1677,11363640238757300838436),(1681,1342104577746755623),(1683,9150639029325103300719),(1684,855786745484386458),(1689,4612172461069388365874),(1692,102266796671027),(1695,209463542431794),(1696,229256563884124),(1698,11806479191216153337904),(1699,1139541563380875466),(1700,8265114223706931101832),(1704,11437553313642615029798),(1705,572025878461775931),(1709,37782916629923850497703956),(1710,9335124487216131555484),(1712,38387453497865138430525490),(1724,1693419986049638456),(1725,8486511180289757937703),(1727,1843350),(1729,104465887019177),(1731,134154714382484),(1733,1139541563380678826),(1737,16980385973),(1742,139101912670395),(1743,140204712829109),(1744,1153060609204125877),(1747,140204712927422),(1749,38387453493361539474391072),(1750,1139531664554655925),(1753,1099002018432123028),(1758,1040440927007817886),(1759,1040435979809628329),(1762,1040456322788171959),(1763,1071983720075387046),(1765,11806479191216153337888),(1768,14295883977),(1771,124259109609650),(1772,130857387499686),(1774,14295793845),(1775,15503917230),(1777,139102516584617),(1778,14765695157),(1780,140754468380845),(1785,128658296479850),(1786,102265185853589),(1793,71335294173754012357468323),(1794,846779546229661850),(1795,136351656124469),(1796,228706942173246),(1797,9002857884217955917972),(1798,972878136504238238),(1802,777501304935034428973220593690),(1803,4612172441275964235802),(1805,207266465562686),(1810,7158196988744320671892),(1811,9002857885317668946084),(1813,9003006503005659103389),(1814,115461787773155301506318398),(1820,1099002568389443771),(1822,792373505792600594162064359456),(1824,14094366441083222614110),(1826,8265042167210055508026),(1829,14130485216627722174506),(1831,4685896366076507537434),(1832,131407344656581),(1833,855784546461098150),(1834,138553901154425),(1835,986394981894971547),(1838,9298194964216057405525),(1843,1035930177400258623),(1846,123709823819957),(1847,900822188578897983),(1848,102266662002749),(1851,1035927976698961979),(1852,113811936993429),(1854,136355146694762),(1855,1693479915943305304),(1856,1035927978377003071),(1862,1144050657008746559),(1871,139650191056955),(1872,1116991672023973949),(1873,1843398),(1874,73752002110347100885827732),(1883,8265096218102433816648),(1888,828761848849703048),(1890,8634112156673470488634),(1892,1878054926186635317),(1893,140752589652169),(1894,11806195461140892614685),(1898,1139540462862434485),(1904,9150512907099087233144),(1905,1135043461243666541),(1910,14020561426196525269084),(1914,11806461176817845182512),(1915,756674562896650293),(1916,9445872506202152861883),(1919,139653412798585),(1921,1860040527677186101),(1922,13355938164705535516714),(1926,1243039682212888597),(1929,918833841128644764),(1930,1013420429225042077),(1934,11363577201006901370909),(1935,15503990979),(1936,13020446871),(1939,1878054926186668087),(1940,93700901641122298884218921),(1944,8486457105753718923357),(1946,767606846989042977774929952786),(1947,1076488967493869762),(1948,93095921997267403016724516),(1951,1720444883556876335),(1957,29622077177831479294066738),(1963,102762089264516544363667485),(1964,102762273731957281459183645),(1967,8818115693111492984892),(1968,10183039606441044516882),(1978,37782326334113491792052244),(1980,11584929111147557642266),(1982,14094348400292474437726),(1987,110513200947369),(1990,905320293467472036)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457643 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x2c3406f8ac311bd 0x7cc2c48aad024a 0x15470a83f7021e 0x27dc2ed8079133a) (w 0xdd400f84eb075a 0x1f60018a0b1386 0x1940638f2100d5 0x160c23e82c71a06)) (q (w 0x122035c589155a 0xafc140850b081e 0xd3c1a886f90582 0x1432049c0031386) (w 0x1f2c3c1811f013e 0x4ac0768b2e8163 0x27fc1f3834d0632 0x1adc13d82810e66))) (q (q (w 0x4fc058861304e6 0xb1c681819f00ca 0x2ab42c1806b08fa 0x24c0878acf0b12) (w 0x2e241d6837500fa 0x203c3cb80571386 0x22bc45d88511002 0x167c47d802f116a)) (q (w 0x176c03c85e10bbe 0x282c4f0803309d6 0xbe001801f13ee 0x1a0468183bb1d41) (w 0x16242c1805908fa 0x2e2466d8133074e 0x1e401786ab0722 0x7c27580330bb6)))) (q (q (q (w 0x27dc50589e10b3e 0x340c039402f8006 0xb1402b851b0722 0x3a347af403390ca) (w 0xcc750884f00ae 0x27842cf801f09d6 0xce00189f71416 0x213c08e816b07b9)) (q (w 0x1f6c70287c90152 0x43c1628ad9086a 0xdb41c385a30c1e 0x1cbc5b68577133a) (w 0x2304563882916ca 0xd142cf88fb1186 0xc27585db09e6 0x15c67c8cee80af))) (q (q (w 0xcc03c800309d6 0x27fc00f85331416 0xbc29a89d308be 0xce00189e113ee) (w 0x3ca41f58bd50699 0x203c3cb87f30256 0x22ec2cd884f1016 0x17bc2f088b5115e)) (q (w 0xdd43f384c90d6e 0x270c5c48d53075a 0x274c22f89ff0066 0x167c01785330a6a) (w 0x27dc50589e109d6 0x25ba017c003003e 0xc4ff40338646 0x166001899c80af))))) (q (q (q (q (w 0x274a035c00313c1 0xc50540738006 0x24e001877c80fb 0x2812058c0031361) (w 0xc47d40c18006 0x4a600189f6824b 0x2d6a09dc003130d 0xc58c413f8006)) (q (w 0x6f60018a228313 0x39f20f3c003178d 0xc70a42118006 0x8be0018e06842f) (w 0x3a3211fc0031d41 0xc794424d8006 0x95e0018ee084ab 0x3da137c0031dc5))) (q (q (w 0xc07840f78006 0xa360018b3a81e3 0x33da149c0031711 0xc02442998006) (w 0x4ae001812a8093 0x7ca14ec0031261 0xc3bb41f38006 0xa56001829485f7)) (q (w 0x392a001c0031a4d 0x37c18b433586de 0x1c0431181f70c42 0x2be4380840c83ef) (w 0xd5e2c48078862f 0xc6463f82cf02f9 0x7cc19480e318ea 0x7c416a40e385aa)))) (q (q (q (w 0x28421adcc7503e6 0xb541678c7f03da 0x38c32e8991008a 0x31d40f9831906b6) (w 0x1b1c18b40e38652 0xb3e722864283db 0xa3216ac57f0c85 0x1dac03d428d803e)) (q (w 0xd6e385897880f7 0x83a09ec2d10279 0x10c4092420f8b92 0xd763868da085a3) (w 0x139a1afc6c51679 0x1c2c30343618d8a 0x3d616580f486cf 0x371a18dc31b16f9))) (q (q (w 0xcc437a436b8c42 0xe2679c80c0870f 0x20821cac0631d49 0xcc419240298052) (w 0xa0e1988282864b 0xc321cdc0250fc9 0x13cc249430b8616 0xe76610806a861b)) (q (w 0x25021cfc77910bd 0x168c3d643a589e6 0x91618f82448777 0x216a000c001111d) (w 0x11f403c431f8676 0xf3624280788797 0x1e21e8c48300f1 0x16bc03c43fd8b5a)))))) (q (q (q (q (q (w 0x101e2d880788807 0x1e2206c5b300f1 0x16dc03c44118b76 0x4ce09980788847) (w 0x1e2096c12d00f1 0x16f403c4127824e 0x109e2dc8078884b 0x1e2216c5b500f1)) (q (w 0x395c03c4135826a 0x10de2c180788863 0x1e221ec58100f1 0x15a424640798b0e) (w 0x113e2b4848a887f 0x6200dc5690035 0x15a42e740198ad2 0x986310826088a3))) (q (q (w 0x1a2183c3070615 0x1c2c1cf406983de 0x615a80008617 0x180a0b3c62502cd) (w 0x226a0cdc19b081a 0x159214bc95b052e 0x414363439f83e2 0x9b40e486ed018a)) (q (w 0x13bc5c982ab03d6 0x41662a8439008a 0x285c05883210275 0x13cc69f879a8393) (w 0x3ae07680ea83d7 0x1c92136c2ad1331 0x2272190c59709e6 0x8a148c89f0522)))) (q (q (q (w 0x65c02c44398326 0x264c5aa899088ab 0x16438a8ce90a76 0x7c0f4899e88bb) (w 0x1b0c22e889f158e 0x115402c85e901c6 0x117622a8c01028a 0x265c231c77317fd)) (q (w 0x3a222ac45508ba 0xb0c19880df18fe 0x16a22ec6230c42 0x297202dc2310daa) (w 0x11de386858b0e7a 0x17e32182bf00bd 0x3d2a23cc6570275 0xa8c19e812b0c66))) (q (q (w 0x304137876b0c22 0x4a40a2858d09e6 0x2dd43658b9888fb 0x14d4039875f0ed6) (w 0x9bc3b5812908fa 0x235c1338b8c88fb 0x1dac23e806b0e16 0x1e7223ec26f0d1e)) (q (w 0x297c1a9822909f2 0xacc4088829069a 0x12064608b9086a7 0x4a21a9c3ad06a6) (w 0x120e27586430902 0x297c333856d1ac1 0xd4c2418811069a 0x4a409280590566))))) (q (q (q (q (w 0xeb434a86930c22 0x1f421a9c4eb0c86 0x1e1c309840b0856 0x89c11481190f3a) (w 0x18441a6834f0cd6 0x1a4c34a84a1088e 0x2ea408b8f788817 0xa92215c8291022)) (q (w 0x21a241c3eb044e 0x19942bc8119022e 0x52242c6b10d66 0x19cc2ba822909f2) (w 0x1be42b98354890f 0x15dc02f8d608917 0x15f437c835480bf 0x164c22386130232))) (q (q (w 0x1acc3338665090a 0x20a440885db0d62 0x1cc21f8342890b 0xd4c20584bb149a) (w 0x4641a483470c26 0x41c3a6844707e2 0x8a42c58593002a 0x1a3c3398487044e)) (q (w 0xd14137870b0c22 0x230c43f88291022 0x1a4c34a84850eb2 0x4a42ed81250182) (w 0x5623e84eb075a 0x15bc3a6836d06a1 0x19ac245805f0b16 0x20444148485002a)))) (q (q (q (w 0x1a4c30881250d1e 0x9bc38580c10d2a 0xeb41a281290bb6 0x13ac240847d09d6) (w 0x15d200ac12908fa 0x184c3c38723173a 0x448884470942 0xc5c09d405f8bb6)) (q (w 0x16418c822f064e 0x49402c805f062f 0xe5202fc06b0e16 0x17c4a388e901a2) (w 0x232440088290f2e 0x1a3c3ab88c31182 0x13ac2ed806b0e16 0x76202fc10f0252))) (q (q (w 0x1e1c3c7819f03ee 0x2520cfc2cb024a 0x218440087971756 0x50c0cf857510ba) (w 0x10d42c981930706 0x16ac02c83170fe6 0xedc1268ad30f26 0x494087805f074e)) (q (w 0x176c38586950d26 0x1ac00a86430252 0xc35886ab04de 0x199423e84eb0d66) (w 0x191c3c7405f8182 0x14cc0cfca1f01ce 0x15e4414886b11ee 0x1e4c16584350b26))))))) (q (q (q (q (q (q (w 0x4941d383b7049a 0x1acc35881290bb6 0x38220ecc66509d6 0xd0e09485db1052) (w 0xc5c30987970e45 0x251c22388c906da 0x162c2c987570e9a 0x17c0ec83430af2)) (q (w 0x1ac400186b30cca 0x1a4c092868f0d56 0x176c38580c10d2a 0x190c094847d09d6) (w 0x17e137806b002a 0x1b1c3ac83171045 0x184c0b583b70322 0x1d344a3844706da))) (q (q (w 0x176c092858b0b26 0x1e9422585f683b3 0x1d64463879111ee 0x111c30983b70322) (w 0x1c2c0ec85db024a 0x2c5c0bf43438d1e 0x4a427585db0226 0x212c22584e08227)) (q (w 0x17dc29981130a42 0x231c464879111ee 0x13ac2ed81250eb2 0x67a089c1290326) (w 0x23da0bfc5330596 0xe9c126817f15ea 0x1a3c0ec83430226 0x30434a8693024a)))) (q (q (q (w 0x11f427585db0e16 0x9bc00a86430252 0xfac19382a48227 0x184c1db81910e46) (w 0x111c1b680590ff6 0x164c3a68947095a 0x21a0bfc1250b16 0x14fa043c1930322)) (q (w 0x195427088491086 0x5fc47b80871b56 0x231c46487910f2e 0x1a3c0898057184a) (w 0x30434a8693024a 0x13ac2ed826f0e16 0x54321812908fa 0x7ea089c05f00d6))) (q (q (w 0xda438082d30866 0x87c1078d9d089e 0x1cc2bc8673021e 0x230426e882910fe) (w 0x12ec2ed87531b56 0x48a0bfc0c108da 0x15e40bf84fb0326 0x1bc32181250aea)) (q (w 0x1d4c460882908da 0xb92037c0c10bb6 0x1c15a81a1017e 0x1643dd87f10456) (w 0x251c27284ad06da 0x1bc2c585930e9a 0x2304400887f0ce6 0x44c23687531186))))) (q (q (q (q (w 0x1a4c30881250d1e 0x176c38580c10d2a 0x190c094847d09d6 0x17c137806b002a) (w 0x41c1ef87da80df 0x1b433982250f0e 0x44e0d887da80db 0x448887870941)) (q (w 0x49402c81f3185e 0x311a091c0b10bb6 0xe4c16282790dbe 0x13ac07e8123128e) (w 0xe4c56a417f80d6 0x44c036419f8596 0x139425087cf0f0e 0x200430880011222))) (q (q (w 0xe5c0b0874c8003 0x1954039855d0436 0xc9c09d81ed00ae 0x67c02c80010632) (w 0x1844092808302fe 0x2004321806b0e16 0x23243cb887f1186 0xed43ac88c11052)) (q (w 0x1b609484eb0bb6 0x1640008319198d 0x4941658257033e 0x6321806b0182) (w 0x9e4474825f00cd 0x48c4a38393058a 0x190c06086110002 0x1e5c43f88c31002)))) (q (q (q (w 0x2304414806b1192 0x13ac2ed83b50eb2 0x1bc03682730e66 0x4a4347801500be) (w 0x30423e86950d26 0x15a000c26f00d6 0x188c71c40158caa 0x1074062801500bf)) (q (w 0x83c0d3851f00e6 0x1b6211870b0a8e 0x16405881f316f1 0x1d340368d9c80df) (w 0x2f3a036c70b0846 0x10dc76a845702b6 0x10f4253892f1ca2 0x108c3a685270a46))) (q (q (w 0x39e421b40838e16 0x10f4666811396d2 0x1b438584230106 0x9bc035868f0002) (w 0x1b6330813a8003 0x1c0a041c81706a9 0x4ac157815b88ba 0xacc02c870d068a)) (q (w 0x19541b8807282c3 0xd1444d829707b6 0xd14095805702ff 0x5860b082b300b2) (w 0xefc1e0892d0ae9 0x16343ed8d6110ba 0x1c143c6419f89e6 0x89c114853500ea)))))) (q (q (q (q (q (w 0x1e44561834d00e6 0x13dc27a89211022 0xdbc43688c1118e 0xd147208cb3075a) (w 0x4a42758003033e 0x5fc02c81250182 0x4349816100ae 0x304308869508fa)) (q (w 0x77c3d7407584de 0x120c1a6417f8452 0x1fd421a83730326 0x18d40bf87830efe) (w 0x358440887970cae 0x1afc1de88c11192 0x15c00180750162 0x13ac3088129024a))) (q (q (w 0x9bc23e800102c2 0x1d606086930d2a 0x5fe29a82ad00e5 0x231c21a87911502) (w 0x4946b0875b0efe 0xdcc727419f8252 0x1dfc38284350f1a 0x322409284f709ea)) (q (w 0x67c35886b30cce 0x17d20cfc0b1077a 0x1d342c5892102fe 0x1e441a6835506da) (w 0x249c46088c71022 0xef4094812509e6 0x8a464480070e1a 0x1a4c308868f033e)))) (q (q (q (w 0x230a003c0b10d2a 0x6fc495836f00c2 0x18602c80b1068a 0xef41a283351255) (w 0x6c602c819f8162 0xc7408881e51e69 0x20441bc8cdd183a 0x1f8c21a88011016)) (q (w 0x1dfc46188c10f86 0x35843ad84f70f06 0x1840d882270cce 0x2c41de800700b2) (w 0x1a543498611024a 0x4ea003c63b09d6 0x18dc48a40619436 0x2ec42888010a22))) (q (q (w 0x6c633080728223 0x228c03041d98276 0x198467f807280c3 0x1c0f2ca1b0276) (w 0x2d3c1b580de800f 0x7c45f080ed0536 0x1d20f6cdbf10a6 0x11f40008161000e)) (q (w 0x56a003c0c104de 0x27ac79040758586 0x7ee38687030c42 0x202c40e81d71c79) (w 0x3d2c40988110f06 0x11643b187f3183a 0x9cc309859b010e 0x2d408784311b7a))))) (q (q (q (q (w 0x14ac06180f10a66 0x18840fd8cfb0a62 0x13f409481250e06 0x2c438689eb075a) (w 0x14c4536873a8437 0x86c16382978882 0x177c2f0861100ea 0x13ac38681290bb6)) (q (w 0x125c1b988388437 0x8a4024429b869a 0x13dc14d82e5844e 0x1f6c30d881110fe) (w 0xc22688c31182 0x4941d6821b00ae 0x176c0b080c10c22 0x13ac09485df0bc2))) (q (q (w 0x13dc172834c8537 0x23043ed861b1022 0x2fc41d6836f1186 0x111c0df891485cb) (w 0xc7609286130092 0x19cc087846706ad 0xc172433586aa 0x177c2f080c10c22)) (q (w 0xb9602c812909d6 0x110c52a83171549 0x10441f884891e6e 0x45421b83570092) (w 0x2ec1bc8217021e 0x184c3c18763088e 0x30409282270452 0x45602c83450252)))) (q (q (q (w 0xd3419a83791089 0x4944098881022a 0xc7208ac0590182 0x1acc3ed861b09ee) (w 0x1e0a18ec8010c22 0x111c0888915037e 0x125a088c8010ec6 0x205400588831082)) (q (w 0xde448a834d037e 0x2e27a84f70c22 0x125c08f80831109 0x14c27288410f9e) (w 0x184427b84f50016 0x44430982270fb6 0xeb408a8801063a 0x177c14d805905ca))) (q (q (w 0x58400385db0bc2 0x1a4c3088129024a 0x11f4275826f0d2a 0x6a2003c0010182) (w 0x184411281bf03ba 0x14e0bf81288017 0x8bc5bb856701b5 0x286c058800b054a)) (q (w 0x12b409d87c70ff6 0x144c05d866109ca 0x4a40928d150f42 0x3c4039880b10a2) (w 0x443bf400b89fa 0x200411787db0a0e 0x4450d806c8023 0x1cc00585a1086a)))))))) (q (q (q (q (q (q (q (w 0x18440948125055a 0x1a54349805309d6 0x2cdc3c987548017 0x10d418b8ecc8023) (w 0x4435586b3010e 0x164092875515b6 0x2c40f88c30107 0x1a54349812900b2)) (q (w 0x423e84eb0182 0x4d406183948017 0x1094208862100ca 0x251c16289eb0e06) (w 0x3fc12641118e1a 0x11f434781110016 0x2e13780070c86 0x27c08e81770eb5))) (q (q (w 0x230c2ba8ce30cca 0x45627987db10ba 0x338c0a184e50f9e 0x49428687db10ba) (w 0x176c34a86930c22 0x1ecc2c684f309d6 0x14c09484f30c22 0x4060847d0016)) (q (w 0x13cc65a400b800e 0x190208ec1290bb6 0x125c00483f503c6 0x184c41d861114ce) (w 0x190432a8038823f 0x47c11581a30012 0x184c2d587eb1062 0x220408e83b3076a)))) (q (q (q (w 0x184441588790fb6 0xc65a85df0bc2 0x13ac09480c100ae 0x18443ed88c3089a) (w 0x1c00080c10d2a 0x11f4275800b00ae 0x299c3d788848013 0x1e0c2908471044a)) (q (w 0xe441788351076 0x184432086550c6a 0x1e2c5db84f50d26 0x1ca01cc11d024a) (w 0x195406b8429148e 0x202c08fc3050c82 0x17843ad88c310f6 0x1c1408641438252))) (q (q (w 0x230443f814303be 0x49401c85e10eb6 0x184408e86950252 0x36aa01cc4f509ee) (w 0x348c53384bd0326 0x1c1421a87ed0b42 0x30409281df0efe 0x13d427b800300ae)) (q (w 0x47c27581290bbe 0x2304405887b10fe 0xe42ef875b1186 0x30434a86930252) (w 0x2c0018057000e 0x4004847d09d6 0xe656182cc8013 0x2c4005810d80ae))))) (q (q (q (q (w 0x360c23c40098012 0x241d3824d0596 0x190c23e800b00ae 0x195c02b4009800e) (w 0xabc6c1813b03ca 0x19a005c24d074e 0x15a040c0810026 0x213454e844d02b6)) (q (w 0xe4c2c588bd14ba 0x184a08ec2af0e1a 0x144208fcb3715b6 0x230c0a1c8510c66) (w 0x9cc1f8873f023e 0x97c0e68bd70186 0x1be42758129024a 0xabc17780b705da))) (q (q (w 0x56e05882bd0576 0x4e0b48e050025 0x104400d80190185 0x4c08e815b00ca) (w 0xbb417781650102 0x2400582af09d6 0x1c34060847d0002 0x1a3c4a3858b0726)) (q (w 0x476003864304de 0x4d4330823300e5 0x13f40e8806308a2 0x192031c13b02ba) (w 0x640e6815b8822 0x73c031416182ba 0x176c6048cf880c7 0x2c403180650822)))) (q (q (q (w 0x43c2c584eb0252 0x4c198816102ba 0x1641c982af0102 0x1acc08f40638c86) (w 0x44402b40818eaa 0x50c461844d19f2 0x1be409483310162 0x2dc34789470b16)) (q (w 0x251c08e80630e42 0x2c32184eb00b2 0x11f400080070012 0x18e34780c104de) (w 0xe0c09081551039 0x1f2c3b180830176 0x1acc04385db086a 0x1d5c008808100ae))) (q (q (w 0x11343aa8b3715b6 0x3da008c2d7024a 0x1ca08ec5111586 0x48629a811f9586) (w 0x4742d080290a1e 0x174320411d8252 0xfd407f808700ae 0x1fc453e867308d6)) (q (w 0xfa425684350f26 0x2ec1cd872307ce 0x1e5c08e82db05b2 0x2324428887b10fe) (w 0x2c400888c31182 0x18c15882b5056e 0x184409481250016 0x11f427586950d26)))))) (q (q (q (q (q (w 0x1c32180010182 0x1d4a000c0090df2 0x1e37c85db0592 0x2c2004c4670879) (w 0x2e1588643038e 0x2d2008c5a90a55 0x10940ad405d826a 0x3613f800c80c7)) (q (w 0x76c05881c91521 0x4ec3a780b1049a 0x50e2048f4a823b 0x5562ba88690be9) (w 0x4347836704dd 0x586087843682b7 0x10d43ad85e30b35 0x46408b8667044e))) (q (q (w 0x9ba0bbc34f069a 0x2f8a0bfc0011b26 0x190c1b780b10532 0x6a609d806b09e6) (w 0x258c12c869302ed 0x1f6c46087fd1026 0x13ac14c8c911e06 0x4ac06081251802)) (q (w 0x1641b780b10752 0x1ac279864302fe 0x18d44b1417782b6 0x15c30b829d0ffa) (w 0x1ac06084f302ee 0x1641b780b102b6 0x85a0bbc64302fe 0x1f24409802714a6)))) (q (q (q (w 0xe6c21a861b09ea 0xdbc1d481250176 0x85a0e8c64300b2 0xb843fe880f02c2) (w 0x2a5c4b1416180b2 0x5840e881bf0452 0x101c14c86930d2a 0x1ac00080c102ee)) (q (w 0x2c41d4812b02b6 0x5fc02c836f03e6 0x323a0b0c26f0c86 0x114c0bc41778802) (w 0xf9413b82a482f3 0xa9c5eb417f97c6 0x28640bc41d184ba 0x13cc0e181d703f2))) (q (q (w 0xac42ff84350f92 0x36a0bcc6930d2a 0x144405c81150bca 0x7544268f8d01e2) (w 0x10d43e087c90366 0x4ec34986950bfe 0x1ff43ee882702f2 0xac441588090fb2)) (q (w 0x1ac02c81f309e6 0x1baa08ac1250162 0x74408a804711da 0x1a3c3a5858b11c6) (w 0x2d4c37f8779068a 0x20ac4048b7709d6 0x16403584f30562 0x52c12680b11b26))))) (q (q (q (q (w 0x4560ca817e808f 0x1f5c3fa804706da 0x6cc5bb85ff088e 0x1f64404881d0ffa) (w 0x1a4c34a82b11056 0x13ac126805903e6 0x4940a58d930532 0x30405880010bd2)) (q (w 0x1f40ad806b09e6 0x251a023c161026e 0x4347826f080e 0xf920bcc04702c2) (w 0x75c0ee82a50042 0x1ffc51e881d05fa 0x13ac0df89630ffa 0xbfa010c2b1028a))) (q (q (w 0x207c40482fd022a 0x843bf87db1056 0x10d422387d70fea 0x8615885e9024a) (w 0x28f417f80d71afd 0x13b401085ff0ffa 0x1de43a5836d1b3a 0xa6420386930d2a)) (q (w 0x1640f982b104de 0x4347824d02f2 0x5840ad806b0162 0x860608047028a) (w 0x11e201840d00c9 0x17f433088710275 0x4563288073170a 0x45439986c70511)))) (q (q (q (w 0x208ac8e30ef2 0x1ba2010c02107f2 0x4d421b415b89de 0x5e6096807882c3) (w 0x10da0bfc3cb0879 0x15a0cac065025a 0xf2c03241db8c1e 0x78e3428a7103bb)) (q (w 0x22b20eec1dd0d09 0x24920fccc3f0b4a 0x8f2112c54d1e3e 0x1b7411e42338a9a) (w 0x4d41b442598a9a 0x2fd2137c7010c4a 0x189434242778c46 0x24ec09a427f879a))) (q (q (w 0x224a144c12d04fe 0x8a41aa429b8b2e 0xabe1e5868a854f 0xaee306813f0d0d) (w 0x11e215ec3d10879 0x1a9c3bc84ef10e2 0x3d2164c2cd11c6 0x13bc1b086f304ba)) (q (w 0x133c12b8e5281eb 0x6c409d81bd0556 0x17146ce805701ea 0x1a9c3bc84bf0dfe) (w 0x9f402440f591c6 0x26c17e85e50346 0x6c00c83a70aee 0x19c1b48363021e))))))) (q (q (q (q (q (q (w 0x19c4236846f043e 0x1d3c33180210cde 0x1aac0e886ea8037 0x217444088090036) (w 0x2c415887db1056 0x1bfc02c80f503e6 0x367425f8d930532 0x162c3bc874f0cc6)) (q (w 0x238c35385c70b8a 0x101c2e0806b09e6 0xaac0d4401b8592 0x3d635387790dd6) (w 0x1aac363816b0201 0xb5c0f98cdd01ea 0x22043218021024a 0xa643ec87fd0fb6))) (q (q (w 0x1ac279812b0cc6 0x3d401f805881eb 0x170447186a70ef2 0x6c1648057080e) (w 0x1ba436281148037 0x15c47186a70ef2 0x45201fc01b0592 0x238c353803f09d2)) (q (w 0x6e00d82c900ae 0x1d3201fcecb0599 0x194474852302c6 0x194c4e740f58e16) (w 0x1e5c48885f0822b 0xec20b1c3291152 0x177430941a3875e 0x74605080be8353)))) (q (q (q (w 0x145a12ec32302ad 0x367c275427d8732 0x1cc04582788593 0x4ec31c86610376) (w 0x846ee8de30812 0x175447483990532 0x108c0588cf91186 0xb666c981291bca)) (q (w 0xb2216dc75d0a55 0x1c2c0d342c985b2 0xc4c6c542d981a2 0x8e41ca88ed021e) (w 0x24bc6ee42e5858a 0x1a1412f81e7062a 0x95430f86bb1aba 0x202c41482e50c86))) (q (q (w 0x176c09d88c31182 0x172c39e885919f2 0xb642c5842311d2 0x1a6c09484eb01a2) (w 0x2c4385835b1b3e 0x14720f3c2c908fe 0xb640f388e90732 0x95632e89cc83cf)) (q (w 0x25ea164c6c7122d 0x23a40f380d104fa 0x44c28f427d9bca 0x62089c70b087a) (w 0x6611a85d700ce 0x2e1a033c8d11469 0x23c0d5820b0c96 0x1b5c2ae81e709c6))))) (q (q (q (q (w 0x9f4045827901a2 0x3c845468b86811f 0x23a40e685250836 0x22c36b8279011e) (w 0x79c38580d10aba 0x44c291408b84fa 0xeb44de408f8e16 0x17246f2411393f6)) (q (w 0x10f2045c08b149a 0x31cc34541ab957a 0x122421e41cd925e 0x8d400c836301fa) (w 0x6603282d31b3a 0x27320f3c5410615 0xe42105c65d06ee 0x1e411ac2890266))) (q (q (w 0x11ec34240798796 0x24fc3fe42798c4a 0x26aa13ec06f0162 0x151c0d542899626) (w 0x14c216cc70b0846 0xf1c1e480df1b7a 0x37e3c7812f0c42 0x14ac220805f1e41)) (q (w 0x79c105405f8a52 0x273a097ccd105b2 0x1c5429d865300be 0x95409788c315ca) (w 0x79c38580e30a8e 0x163c251405f8116 0x48c209846909be 0x2324400879704a2)))) (q (q (q (w 0x33e415888c3118a 0x1640f980b1049a 0x30414c812919a2 0x13f402f80730042) (w 0x4be16c808b03ce 0x29c40f781670135 0x10d4306813f0c2a 0x94409284fd0246)) (q (w 0x244415888c31002 0x2c467c88c90f2e 0x5204dc1f300b2 0x8e40e6830316ce) (w 0x123c6ce80f50e9a 0x1a6c385824d0136 0x151c0f3812900e6 0x22c16c812f00be))) (q (q (w 0x188c06f405f99a2 0x17c051409b8f1e 0x37e2ed825480bf 0x32c461887bd0549) (w 0xdbc52f8ef505c2 0x26444d281ff07de 0x1c54167853b12f6 0x202c57288110f2e)) (q (w 0x230c46088c91002 0x95469c88cd1256 0x6da06fc0e301be 0x3bdc5c88aa71436) (w 0x95432e8991136e 0x17c16c80df01c6 0x37e27e808b03ce 0x2740e887f9014d)))))) (q (q (q (q (q (w 0x1b84405842b0f2e 0x9f446188c11192 0x1641b7892b0162 0x29e2ed8643075a) (w 0x15407aca1b0029 0x79c09480a70c86 0x48e03984fd0116 0x7cc19380f50275)) (q (w 0x37c03980590246 0x28c02f808b05b2 0x3674067806680bf 0x1c2c2ae88370a46) (w 0x98a067c4230147 0x4f40af40df9212 0x2e1c2a1870b0146 0x17c48481e700be))) (q (q (w 0x15c6e2878e8147 0x3d65898c250162 0xc0ef8453117d 0x35c27d8a8d00ae) (w 0x1b840d98c2f04a2 0x93405889110562 0x8402c812503e6 0x1e5c56185db0182)) (q (w 0x230c46488011016 0xa6406785db01ea 0x4a4045870b0182 0x33e02f81e70146) (w 0x150c32b815f0275 0x1a6c02b874d027a 0x83c6ce80cf08be 0x17c0f3870b0146)))) (q (q (q (w 0x2c045f840a38096 0x35741b686ab0e22 0x8dc0338d39119a 0x1744093884f0c4e) (w 0x10dc0878df5015e 0x23c107808b1212 0x150c38585230146 0x17c21186690836)) (q (w 0x194c22f899880cf 0x2be2ed80de811f 0x1922067c65304d9 0x1aac5d9843b1b8a) (w 0x2bc3a9892b126e 0x79c02f80a300ce 0x194c15689be815f 0x19b46678cd481bf))) (q (q (w 0x9d465887b50fd2 0xb841a681a10236 0xdbc43e8a5f1dea 0x2a5406f82b3075a) (w 0x232440088110f2e 0x13f405788c31182 0x28c03380cf01c6 0x29a057c08b00be)) (q (w 0x4a40338ac303e6 0x79c04584fd015e 0x17e02580a300be 0x17e42c984470351) (w 0xee2033c0870bf6 0x136c1708b77013a 0x12bc6678a3d0f22 0x5bc0b187ff1022))))) (q (q (q (q (w 0x1c5444f889d114e 0x64c786408b86de 0x28e1548c0e813b 0x99c5c68b63034d) (w 0x17c385876b11ae 0x29e08c83aa80bf 0xee2057cf7d1405 0x20443c884db00fe)) (q (w 0x5bc0b184fb09f2 0x1c54045889f114e 0x10f203fc3a906de 0x53435c408b880e) (w 0x3d635081dc819f 0x46627984170f55 0x302a091c70d1661 0x252c71341278646))) (q (q (w 0x932097cc471b7e 0x2fc209ec3a71136 0x1dc1f4414d87ee 0x13b4377407787da) (w 0x1d2c1b68d9d07ce 0x58e3298e8082bf 0x36720b3c133086d 0x29c4471874b163e)) (q (w 0x187c35d869b0ef2 0x101c03c8ef882df 0x18020d9c69b0ef2 0x4d400c84ed0a9a) (w 0x101c21b8f1f025a 0xac40be40198ef2 0xf0c308879e826b 0x13cc09a882b036f)))) (q (q (q (w 0x1cd43558af71896 0x227454e8a3d0eaa 0x4d631d81f3113e 0x2ccc4bd8b4b0479) (w 0x1bf438a8533145e 0x7460778156839b 0x7340e883b30269 0x17c00c81f30dfa)) (q (w 0x3a8a09acd9316a6 0x101c0458ecb160a 0x3b2417c41cd8ef2 0x2a74716875509e6) (w 0x3520eec89f113a 0x13cc0cb82b11056 0x77438a839d0a66 0x4c45b781f30766))) (q (q (w 0x364c02f8135039a 0x197407789d6826b 0x4d609a8eff026a 0x3a8a0eecc130d49) (w 0x101c04581dd02ee 0xa9a045c7791b26 0x16ac41587090ae2 0x277c4dc86b30572)) (q (w 0x5b441541779022 0x6da0b6c17709e6 0x2b6c39a816d0dee 0x2a7451e861d1256) (w 0xc8c31d889f113a 0x3bc4e4416d81de 0x7cc68241778cba 0xe244e041b79a72))))))))) (q (q (q (q (q (q (q (q (w 0x13cc41586110c5a 0x14cc0db87ff02ee 0x34e40f9816d0e2a 0x22c02f8d9303a2) (w 0x35e422289d682db 0x20ac013889f01ae 0x13cc15c83230c22 0x27944da8a09138e)) (q (w 0x233402f808b02da 0x3c9c762416d826a 0x2a74716861d09e6 0x5de466889f113a) (w 0x1d8206fc0df136d 0x1794170861d0172 0x202446087fd0bc6 0x20ac3ec8c2f06de))) (q (q (w 0x35e4279819701be 0x2dbc4668177073a 0x17c6c98d3903e6 0x4c40b681cd026a) (w 0x2e60b68eff02da 0x2a7451e87350955 0x328c1028856826b 0x5bc34381af0ef2)) (q (w 0x1a6c3bc86bb0c3e 0x57a0b7c0b902db 0x1d543558a7111c6 0x22744548a9d0f2e) (w 0x2d4c37e869b0ef2 0x7bc00889ce82bf 0x230c3aa86ab0c7a 0x20ac06b82ff1016)))) (q (q (q (w 0x14cc15880d50a56 0x1c546bc84f3032e 0x17c1d9815f073a 0x1a6c0e68d9303e6) (w 0x240c30e415f8262 0x5de54e8a3d026a 0x3bd414f888d0229 0xe746bc819701be)) (q (w 0x37e0f9881b113a 0x269c4d6860f15b9 0x233469c80df02ee 0x198c3bc805f02be) (w 0x2e46c981f30d36 0x5bc77f816f039a 0x19c40b580d28173 0x192c35586c70cde))) (q (q (w 0x17fc31c81d5038a 0x1ff444080f71aa2 0x1f6c077880910e6 0x64279882b0fb2) (w 0x1bf402c81f30562 0x1ac0928b531b26 0x30401080b100be 0x6605c829909d6)) (q (w 0x40408d86b10ec1 0x7cc66e8a5f014e 0x205c4408d9300b2 0x1bec3ed88090ffa) (w 0x22c279882b0fb2 0x49400c86430256 0x2c4126805f00d6 0xa6427580c10042))))) (q (q (q (q (w 0x1de401f40198172 0x2e402b84eb0036 0x6605c80c10032 0xbfc06b8aed0599) (w 0x6cc27986fb101a 0x183c6c980590562 0x33543f787c68037 0xd34525811b01b6)) (q (w 0x204c40281e1042e 0x1bec1ec80270e4e 0xdbc0e684f30fb6 0x15c307801b0c86) (w 0x198c02f806b02da 0x364c02c82b103e6 0x2e412680190162 0x6e57c897a8033))) (q (q (w 0x3d5a00cc3f90031 0x32f201fc4f30b32 0x9ec77a408b961a 0x26fc4cc879f0eaa) (w 0xe4c62140a79cce 0x34e15685388173 0x236206fc24d0ea9 0x3c747ac410185a2)) (q (w 0x46e208817e822b 0x18e1ae8de900c5 0xe4c468812d1881 0x44638689eb0222) (w 0xb8a0afc2ad04a9 0x5be38a816d8a66 0x98c0afc01902bd 0x2f438e41af8032)))) (q (q (q (w 0x2920d9caa3005a 0x227c44e8a9d147a 0x197415689c8814b 0xb1c0fd8cfa836f) (w 0x197439d89b7039b 0x1cec0e689a483a3 0x33a40e880a50cba 0x1c3403a81b70d56)) (q (w 0xab412e40a580be 0x1c3403a80a5039b 0xac43b040a58222 0x26920d9c02d0366) (w 0x64c2f681b3055a 0x227c32e865f00ee 0x22a43cb889d147a 0x1fcc3da861119d2))) (q (q (w 0x1bf457b801a83a3 0x154059401b8136 0x74400d8a1b19fe 0x17842ef86b30f26) (w 0x270200dc7510d56 0x91477a89af01fe 0x6c067899b04f6 0x22a454e8a3d0f2e)) (q (w 0x38c0db8ce9113a 0x6402f8751014a 0x18ec0d785e10bbe 0x26e0e68ce88037) (w 0x18744618ae5036e 0x17c386811100ea 0x6de02f81b6814b 0x2ca0abc2ad02ad)))))) (q (q (q (q (q (w 0x55a0e8c0ff19fe 0x227454e87550766 0x2fc40e880e319d2 0x6dc674889d153a) (w 0x6bc00d80a501c6 0x64c2f681b28037 0x28f43cb865f00ee 0x2b0444f889d1152)) (q (w 0x26b43da87f30646 0x177c35686b30f26 0x61c6f987510bc2 0x2b044d640a596de) (w 0x58c70d81b38ca6 0x17c61080a5030e 0x106200dc1af0036 0x103c23787b10cba))) (q (q (w 0x227c453882b006a 0x1c52052c4f30c22 0x23bc19180a501a6 0x3762052c63b13b6) (w 0x197c12a898103e2 0x78650d898083bb 0x20d40ee80a51355 0x1aac35985210b56)) (q (w 0x2962ed85e50bc6 0x1d544618ae502dd 0x7820b7c3b30646 0x2940b789ab0cbe) (w 0x176c00c805f13ea 0x6c2ed82630036 0xe4c097401b8032 0x55a052c2cb0e1a)))) (q (q (q (w 0x26c44e8a9d1626 0x4be38680748137 0x227454e893703a1 0x6c0af81b70136) (w 0x33a409780e282af 0x57c00d809b02ae 0x286c02a409b836e 0x57e584889c82af)) (q (w 0x30840af81b304c5 0x6c00c805f030e 0x804671401b8136 0x60204dc8290a1a) (w 0x1044789415f8036 0x382c6d682ed019a 0xb141c9870d0676 0x6c0af8efe819b))) (q (q (w 0x444095882a8037 0x29203ac70d00ea 0x24dc3ab8643074e 0xd32052cb130162) (w 0x320c10d84590446 0x1f643ed884d1026 0x93409586430102 0x1d409781111182)) (q (w 0x17c0358129024a 0x6427580c10532 0x320c04140758036 0x230442687fd04a2) (w 0xac441587d9103a 0x13ac12680b103e6 0x1ff4030408380b2 0x20c07f86431e06))))) (q (q (q (q (w 0x4a403a806180b2 0xa64060805f00d6 0x4aa03ac01b0032 0x44446187db025e) (w 0xa6403a84eb014a 0x1ac09480610036 0xa64060801900be 0x30c17840618036)) (q (w 0xcec14b8075858e 0x198431c813b0376 0x21d4156807301ee 0x17c035870d13d6) (w 0x18e44b2834c8107 0x1d470581bb06da 0x33ec19d80c301ee 0x4ec39d82c703f6))) (q (q (w 0x1aac3c1822903ae 0x202446080df0102 0x6409481250106 0x1c344f586f909d6) (w 0x2c4126805f00d6 0x4088812f0c86 0x18414c80c10032 0x202c18040758036)) (q (w 0x1f0c04080db1186 0x13d409287830092 0x1d8406f408189ee 0x18e44398a9d147a) (w 0xab407b8081037e 0x13ac09485df0bc2 0x93403584f70df2 0x6fc3bf40818162)))) (q (q (q (w 0x3dc5ac8639086a 0x45412882ad00e6 0x214440087910f2e 0x230c46388c90baa) (w 0x9340f980810eae 0x1be42758129024a 0x190a040c05900d6 0x206040815701fe)) (q (w 0x17c000806100ea 0x6c14c80c10032 0x6c035801900a6 0x334095405380be) (w 0x195c461813b0fb6 0x1d52030c4eb01be 0x10f203ac4eb027a 0x19bc233833108ee))) (q (q (w 0x230442887db10fe 0x18c03080751186 0xa6402980570006 0x13ac03580010182) (w 0x18e02f80190036 0x13ac0588c8701bd 0x18c02c803900eb 0x14c00180570532)) (q (w 0xa2031c01b09d6 0x195420b85050872 0x1ea43c18639108e 0x33432182230452) (w 0xa627b812505ae 0x1fd406d819100ed 0x1b6c0ef87830f86 0x1640f98b77150a))))))) (q (q (q (q (q (q (w 0x1e443cb8f050052 0x23242ea880b10fe 0x195c46188c1118e 0x93405880df023a) (w 0x13ac00c8129024a 0x17c03584f70df2 0x6400080630072 0xc02b82990182)) (q (w 0xa600d84eb00a6 0x186030807500b1 0x18e094812100d5 0x2a1406d87f91a45) (w 0x1f0c3f6822f16ee 0x92c3c187050f52 0x1e5c31c8f050342 0x14042ea880b10fe))) (q (q (w 0x230446484f509ee 0x37c03086571186 0xa4031824d0162 0x49402980570006) (w 0x17c000806b0252 0x13ac06082990032 0x146410040298036 0x1e4428687cd19c6)) (q (w 0x231c42887c51052 0x1d5c64488c31182 0x176c092824d0162 0x7942c684f309d6) (w 0x17c00c812900d6 0x694110804880a7 0x14642f9840f04d6 0x320c285828f1e0a)))) (q (q (q (w 0x2a4428887f0f22 0x230c46088c7074a 0x293c65a8655000e 0x30409280570006) (w 0x14c2c684f30bb6 0xa427582990002 0x6c094805f00d6 0x1acc33840078032)) (q (w 0x5a439f821f0f4a 0x15d4087846f08da 0x1e441c9830d19c6 0x20a443f802d095e) (w 0x2304463864300b2 0x2c43ab8c89185e 0x13ac2ed8125049a 0x17c035858d09e6))) (q (q (w 0x1cc56180190252 0xa6401480070a6a 0x4a403580010182 0x1e00c805f0036) (w 0x6e4ed8cf9134d 0x269c4dc85db0065 0x16345da402993b6 0x26a019c4f3156e)) (q (w 0x1c52024c4f31546 0x21ac44f85f507c2 0x1e0439a87cb0092 0x14e2c685db156e) (w 0x146201dc59d0075 0x30c17940618f22 0x109407a823704be 0xf2c1638a4d1daa))))) (q (q (q (q (w 0x187c6a3827f0d0e 0x1c34003869b0d76 0x10942088bbe80c7 0x8d41c9894702d2) (w 0x13544b740758d36 0x26fc0d983230572 0x20cc01a4083935a 0x194c04140358df2)) (q (w 0x233413186630107 0x18c0038075073a 0x58204dc01900be 0x9fc0f781e3084a) (w 0x1c34d86bb0c3e 0x26f45578996814b 0x268c77a898c8153 0x2cdc3cf8c3d04f6))) (q (q (w 0x34e4071861d0152 0x1a1c10f80a5119a 0x198c31d86bb0c3e 0x227c40880070d36) (w 0x1e5c44e8a3d153a 0x26c07187151152 0x8e413740a98032 0x104403281e31b3a)) (q (w 0x9fc0f78161084a 0x58c34d87550d56 0x38c38a889d153a 0x26e00380a90136) (w 0x23341ce808304c5 0x6402f80a90136 0xfa2041c0070cc6 0x13a04dc19306e6)))) (q (q (q (w 0xe72041c0070106 0x17c041853908be 0x117c30c8019000e 0x6402f80830a72) (w 0x14dc4d54083800e 0x109403240a9934e 0x5e2066c11b086e 0x1ccc03283d1084a)) (q (w 0xd941b483c90472 0x36e10182cb1b3a 0x36c07ac41100f1 0x1d0a06dc69b046a) (w 0x2c3402a80f78e1a 0x17c4dc8c2101ff 0x1c04180db0032 0x45608d8ed48223))) (q (q (w 0x104448f83870505 0x1a6c07b870d022a 0x294207bc0070106 0x3fc13f849f0272) (w 0x45606d869b0d76 0x26fc1b7814d126d 0x204454e81151332 0x1c5444f889d0ffe)) (q (w 0x36c00c80f701c6 0x6bc29b80070106 0x2eca07bc6530222 0x6407b83ad022a) (w 0x13c003808301b6 0x1e2c3574083800e 0x1d0207bc80b0fb6 0x25ac4048aa3017a)))))) (q (q (q (q (q (w 0x105c7a584f70f16 0x183c2cd87b5086a 0x44435b8bf08223 0x3dc40f88c30136) (w 0x162c2128065048e 0x177c2f0811b1daa 0x6409481250d36 0x2c4126805f00d6)) (q (w 0x15c307812b05ae 0x1c03a864300c6 0x8b204dc08309d6 0x1fb40468a530696) (w 0x2a040ef87050f9a 0x1e5c3578ca90db6 0x13dc40588110f22 0x230446388c909ea))) (q (q (w 0x26c3ab8c891186 0x6409481250cc6 0x2c4126805f00d6 0x18c02b860f0256) (w 0x13ac00380750c86 0x380c008408d8106 0x10941f68065053e 0x3dc5268ed5103e)) (q (w 0x17bc2ef85e10236 0x2c412681250d36 0x18c02b860f0256 0x13ac00380750c86) (w 0x23429a80730a66 0x64094805f00d6 0x63c03b409b8106 0xcec02287f50216)))) (q (q (q (w 0x77c06b813b0f06 0x1abc6548c0d0db6 0x230c464880b0f2e 0x1cc04d87571912) (w 0x49404685330a6a 0x17c03580190252 0x183c09580b1049a 0x1d4321806300ae)) (q (w 0x1d604184eb000e 0xaac0e7821504e1 0x293476a842500ca 0xc640e4811b0d36) (w 0x18e003806300ea 0x9dc37682ab0485 0x190c55980551696 0x29422f86870d0a))) (q (q (w 0x1a6c00c86bb0c3e 0xf342e14075800e 0x367406683570472 0xcfa03bc69b046a) (w 0x2fc41408249119e 0x207c461834d07ce 0xa541b780f71026 0x15c30780770c86)) (q (w 0x177c2f0811b00ea 0x640948125000e 0x93402f806b09d6 0x18c02c82b103e6) (w 0x1a03ac0830162 0x1c34d80f500ee 0x30740168a8280ef 0xaec4b185ff04a2))))) (q (q (q (q (w 0x87c40088110f2e 0x67c46188c11192 0x1dc321836f0eae 0x1640f982b100ea) (w 0x198c12680b100c6 0x1ac27580070d36 0x190a031c08300be 0x1cc00a80db01fe)) (q (w 0x1c031884f0aa2 0x98a00ac0830032 0x5400c85db0246 0x18e003804f000e) (w 0x98a03ac653015d 0x18a455340779582 0x6402f812300ea 0x2912031c063000e))) (q (q (w 0x23f40fe86e31892 0x30c254862504f2 0xbbc0b281cb08a2 0x18c18c81c9142a) (w 0x1c3400a801900be 0x1a6c05c89470726 0x2a9a031c2c5000e 0xb544de8ab70646)) (q (w 0x18c46689c71346 0x18e00a801900be 0x143402480a101f1 0x214446084f3074a) (w 0x292203ac8c31016 0x20e299852f0866 0x1d405b831905dd 0x5ac0c580830a1a)))) (q (q (q (w 0x2b4c5d08e0507ba 0x26142bb8073021e 0x230c46088511052 0x13cc67c8393058a) (w 0x2c432185db0b1a 0x4a4275806b049a 0x17c16b870d00c6 0x18e00a80070032)) (q (w 0x2274415860f0269 0x14e203ac3b3113e 0x1d438a807708be 0x26ac4cb84f30562) (w 0x7cc33185db13b6 0x16340b987888107 0x6c14484f30ca6 0x6e38a889d153a))) (q (q (w 0x2b94046c0770739 0x2a422f8b131186 0x198c041801b0a72 0x15d2041c04f03e6) (w 0x183409f809b8656 0x230461780a59052 0x33e42ed858d09e6 0x13ac03580b100b2)) (q (w 0x1d2041c0830252 0x176c27989ab0572 0xd1438a801b0052 0x1dc0bb889c80eb) (w 0x2a422f82b9073a 0xd1433180750a72 0x187c414809a80eb 0x2e444d688c10d76)))))))) (q (q (q (q (w 0x26ac32985db0b1a 0xd1401484f30646 0xc8c054402980ea 0x13c03a80290137) (w 0x29446040299d3e 0x16345c884f31912 0x13ac03580b10bb6 0x20c03180290252)) (q (w 0x1c34d801900be 0x14c3c44029802a 0x1e245c8805280c7 0x2ada03ac5db0b1a) (w 0x2a7416b89db0d6a 0x2dc28a4083913a 0x251c2c58aab014b 0x1c34003869b0726))) (q (q (w 0x5427980290586 0xd4446783ce815f 0x15ac3a6836d07ce 0x98a066c58b0b32) (w 0x3342858a2d08be 0x26f4089875717e2 0x20443868119015e 0x2a7439a88a90f2e)) (q (w 0x20c54784f3113a 0x2a8c003869b0052 0x5400c8715113e 0x20c279807500be) (w 0x1c5444e8a9d0e6a 0x1c331801900be 0x17c0a88029002a 0x308203ac0290032)))) (q (q (q (w 0x98a041c97d161a 0x1d41968981161a 0x2be00c80070052 0x22740b98a9d00c5) (w 0x18e2c685db09e6 0xf8406784c502a9 0x2adc143875300a6 0x16342ed84f30e6a)) (q (w 0xfcc41f820080a7 0x15d467185190be6 0x1e4401d850d0a16 0x230446388511052) (w 0x176c27980531186 0x28e427040538b1a 0x15d41f984bd08e6 0x230424c84491052))) (q (w 0xeb45c886050066 0x13cc2ed858d00a6 0x198c02f8083015e 0xcb40148015000e) (w 0x6402f815100ea 0x338052 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,128657893818477),(1,1053968765165699183),(2,229256563482677),(3,17047724266),(4,14764687435),(5,1148483879569891379),(6,23576378033471526839533598),(7,8670987645270283952290),(8,14497161378),(9,70729097265500169579045018),(10,17047724122),(11,126941897095547263606235140),(12,17047724257),(13,37222684203462180754677158126067318840),(15,2089195),(16,15704457325),(17,871611341004838072228642357280),(19,3615931166055868063766),(20,17047724214),(21,4612172457768370216980),(22,1878054926387961875),(23,1135036313747751032),(24,7969952816527339593890),(25,1144053405720764537),(26,983027153281856454812456345604),(27,314474551197998042845618012164),(28,12281905255),(29,871612549930666694057675866189),(30,15503777943),(31,12544195846072802123805),(32,8377100688286760867958216534483026),(33,3320792278522405650501),(35,123709890592858),(36,8458463031318054892990345362489374),(37,2080894),(38,117110136520873),(39,17047576702),(42,1144037462735388731),(43,15436021862),(44,12080578612),(45,140203236253879),(46,58639802135322886526894170),(47,2072789),(48,15827743314440335564831),(49,7646782893920575426403294612463674),(50,13691617436),(51,58487999433599539089599739758186430468),(52,8781713157805590405275),(53,14228062292),(54,11275272265),(55,11364014103501365280788),(56,432388448268328987),(57,13422755912),(59,13872987494497301209143),(60,8707921669663378333786),(61,140204712927415),(62,16912449656),(63,1349340741482880227794147074201314585573998596),(64,345765270793836460525339462463876974182483),(66,57495804275337913534358072170318938138),(67,29319329160029119577333764),(68,8781708627814798188713),(69,8671010162717926301780),(70,13872987494503408410679),(71,1058456425431244852),(72,1040455772226904222),(73,141304291885280),(74,96725281459813916304801824),(75,17181958319),(76,1884328),(77,8265096208206560698425),(78,10183039624036586102805),(80,11437260579666835709971),(81,77380034114434932579623081),(82,9002857885317668945941),(83,63477127739311541228979347174701449246),(84,8265096208206560698422),(85,8670816494189718904986),(86,14353287334229185380430),(88,12214796342),(89,109963646017594),(90,7158138430403755819156),(92,1153060608666984629),(94,1243022086335799314),(95,1243039678521843730),(96,15704457322),(97,106664775925909),(98,117111008805013),(99,873797844385112213),(100,69521056885098027919802459),(101,959373385405841557),(103,4095654622004349616158),(105,1040454673452965977),(106,1873616200765202485),(110,106663500832919),(111,14094456486683531477102),(112,7822324820191506407575),(113,12080586809),(116,1040456320841851048),(117,972878136504238231),(119,15503990985),(120,116561655300165),(121,11363464596172608782371),(126,139651869827254),(128,100067638444037),(129,8486340043503918055506),(130,69823768090472635128193193),(131,7017953911644213732114844082192388),(134,15436537976),(140,1531273906991308877),(143,12281905224),(144,824224709016756309),(146,983045),(147,1396182408898207782),(148,15033368672),(149,102266796179507),(150,102814874558554),(152,126456051998774),(153,102815008776282),(155,15704498285),(157,11275272232),(160,9408979011457126981813),(161,59543212592238483861028914),(162,2089050),(163,17047027838),(165,17114603707),(167,435612939495225548672492431849952580452373),(168,1008922877045448793),(169,16912810108),(172,1531274456545771525),(173,1153052362330087625),(176,990898583200088154),(179,120958829715546),(180,846779546430947482),(182,1892441),(184,6247190151800804315119281420517380),(185,13909417042062166655007),(190,109963243364404),(191,129207381893210),(192,139653479907449),(193,824256599485063327),(195,15436537977),(196,14295171126),(202,990904080758308954),(203,126455917781044),(205,1013428677374091354),(206,1715997914080157784),(209,215509514051639),(211,134155184283796),(212,14462684255185053270062),(213,9003002018649834324058),(214,7158138430403957178518),(216,13422755881),(218,1157554312018534575),(220,208922913775708),(222,824250549083619368),(224,69521499674509241670746196),(227,17114292407),(228,12215189561),(230,127005807812665),(233,138551887888505),(236,13423149176),(237,15436021859),(241,71939794188743396600021082),(242,15503646840),(244,14020579461489446854747),(245,4612127421224354021426),(246,9371986423225238593705),(249,12215287865),(251,1040456321244520623),(252,37782510954689810357551133),(256,1270046982769172501),(257,1058448729051619482),(259,1013427026294882473),(264,15704850538),(265,9298212921440498843690),(274,15503990946),(280,140201558532279),(281,15101182126),(282,1062978717226328154),(285,11363685274753574543410),(287,98964436090941),(294,139650191523903),(295,1062978718233223331),(297,855785096552456355),(298,123158725075040),(299,927846539149631608),(300,8707921675712034619579),(301,140201222922421),(302,109963377582137),(304,1040456322989596868),(305,126458870571104),(306,1008923428009713833),(309,24483625881584896529629188),(315,130857387237539),(323,210015244501039),(325,1144052856032034879),(326,15772475518),(327,13355929156956256428111),(328,62642100633847953061627083719086145540),(329,9372080998813184933980),(332,15704457315),(333,4612172461069321281586),(334,15237848374478392541266),(336,64474048793096376893268679392244367364),(337,17114833079),(342,1892553),(343,8707921672961913077850),(350,129207381909594),(355,13020602547),(356,127006882160798),(358,13422755943),(359,1008916280176746554),(361,13020651699),(362,1008922877246513210),(365,17181958360),(366,127243427452557489923858453),(369,1892568),(373,846777897163456660),(378,8781708652003919814830),(379,1638503),(381,126038338654803130382508082),(387,1040455771555815575),(388,32039412254177979615526942),(391,8523323608043005337778),(397,1387177408398270484),(399,68009899678143082583629913),(400,1032513932521261816586825326677),(402,1013420429359358121),(409,4686035974915774267396),(411,53170965736186749693061723313544626180),(412,7158138430404091420820),(414,17181958331),(415,1747423596542001192),(416,17114603703),(427,13557252186),(428,14020534404598761095259),(430,140754468700341),(431,127008761307337),(446,208915598368813),(447,1711436584387567645),(453,208915598319661),(454,990910679572709445),(456,16040943774),(462,15436775508),(463,1040445325658366110),(464,14228742341),(465,138552223965370),(466,14130629348860174704669),(477,940872817863784683876055998468),(481,115463853326510728799469615),(482,115463853326510728799469599),(485,129206375243866),(486,129206240960602),(488,129206509461594),(491,139650796044470),(492,3615931166055868063782),(503,1387175209240772653),(508,1843383),(510,123709890928730),(511,129208119845033),(514,140203236073635),(522,972890232944361608),(528,121509458256066),(531,121510330343514),(534,121510330736730),(535,15385147557460872699908),(536,873787398823305306),(538,1747438439814627332),(539,14765211738),(542,14765604954),(547,1769956437951479812),(550,1720444883825385534),(552,8265136757101452034139),(553,264946674236677399775751061508),(554,17114234932),(557,117111948648643),(558,127008828219573),(559,15772475593),(560,7969948313477736579208),(561,17114652897),(570,208922913775675),(572,11275272295),(597,63476924660175675225109633277454860318),(599,1878059873988960291),(600,140753461944496),(608,115457101611025164501631006),(611,1711436584387780661),(625,1022438076189417620),(626,1805985234970443780),(629,17046683768),(632,1008921229322191048),(651,846776247359185044),(668,1008922878186299481),(683,8154433759266351587464),(717,213860246470686),(721,208915598680141),(723,1387139475112828948),(735,123709890928812),(746,3449189),(755,3542202753600092225566),(757,4686017983609693503543),(770,38386973864503724363874363),(773,130857387466947),(777,215509513912350),(780,1035951067718426709),(788,1035951073825595481),(801,12483231802),(802,933445177037821636662268747858),(807,1071983718196240553),(822,1751936541212688388),(864,145657137991884338798340874955976585134084),(867,16040911006),(873,17114833083),(876,12544276913065319637074),(877,11437445227251558137903),(893,237501088940082),(898,1787965338231652356),(907,225330175238654026754770034692),(910,31060366573502569854212510969555304217459577569300),(920,97318457401512),(921,13825851550),(922,210015244476447),(924,1441184320042999840),(925,15973802179),(927,1769950939722170372),(930,1805979736741134340),(944,6287821823397080316826903453614098),(946,140203706294462),(959,1751946989861617668),(962,117579473290159948114051094),(963,1787979085415464964),(964,8376949635118416150647697652203550),(968,3514721),(969,1751970081485447198),(970,140203236335782),(971,3547457),(973,1711436583985127484),(975,115457101723629448165965854),(979,1103511114074251439),(983,130869835760325128897200163),(991,3350805),(1001,233103042428978),(1002,12544200351321898524740),(1004,227055728476210),(1006,235302065684530),(1011,208915598639163),(1013,3219755),(1023,3416373),(1024,3449141),(1025,14020534401300226211931),(1026,3547445),(1029,3449143),(1031,3383611),(1036,4686035974915774119940),(1042,3383643),(1043,3514715),(1044,3416411),(1045,229254751731762),(1046,14353287334229856444462),(1064,3449173),(1065,1040432131384615062),(1075,1099007514245521559),(1083,15772475590),(1087,3416427),(1089,3481963),(1096,314474551197998042845618143236),(1098,140203236540617),(1100,1153045213960806572),(1101,12752183477),(1112,4612231013361833705528),(1126,139650460467263),(1127,1751961284318208030),(1128,16980484252),(1129,1067481769648562348),(1133,15906726044),(1138,1720506461778788479),(1144,1153060609203863713),(1152,1135009372893061174),(1154,8633950029289935356063),(1155,115457101678586854822494238),(1156,15503892681),(1158,126941897095547263136473092),(1166,1274554980711415812),(1167,134156190654627),(1171,1720444882952609847),(1179,210015244501051),(1191,1720444883556900943),(1193,4612231013362437890104),(1195,208915598770235),(1197,12282405030),(1201,1387141674270367780),(1203,1387177408398270500),(1209,113262516822174),(1210,1711436585126027349),(1213,13423149177),(1218,1531277205727518793),(1223,15503917263),(1245,127008694247631),(1250,38387859321729511548502072),(1283,9298212981914779746415),(1291,100066833408057),(1293,15503646889),(1304,208915598770229),(1310,3383607),(1312,210564866211893),(1314,15436677241),(1319,14093884488297558581339),(1324,4686036005156035502171),(1325,140203705983135),(1328,1058467421688979645),(1330,8265114223707065335944),(1337,563010433742094389),(1340,15973802191),(1341,1071985917487964323),(1351,1531273906991308805),(1358,3383679),(1361,3416405),(1362,1866199586675567109017255218135060),(1365,36573400640615597048528916),(1369,123159329726664),(1370,140752589496480),(1376,1693419986855043127),(1377,1646775),(1379,3416445),(1380,3121529),(1381,15503745174),(1388,855787295844245658),(1389,210015244378174),(1392,37783396411924394239557688),(1394,3449209),(1396,15772475558),(1399,210015244632111),(1404,1071983720075288745),(1405,3121493),(1407,37782326334113491792052260),(1414,129208119910569),(1417,210015244501047),(1422,139651399532665),(1425,4686036005156035461182),(1426,130857656180934),(1427,14094753694017871347743),(1430,15772475431),(1433,15503999183),(1435,210015244525599),(1436,124809402450117),(1439,1153061706232570032),(1445,127008761045161),(1447,127007418769566),(1448,121510263562434),(1450,130857387598025),(1458,208915598639157),(1459,15503917251),(1463,15705358435),(1471,208915598762044),(1474,14497013919),(1475,15436415097),(1480,1720444883154198587),(1488,1058449279075770522),(1490,1715990213807235125),(1497,126456320434234),(1508,14295834798),(1517,792359005176811855153662984224),(1520,139651869827258),(1525,563010433741979690),(1528,210015244632123),(1529,210022760964158),(1534,4612127421773908451378),(1536,17114833127),(1538,1153061706299465897),(1543,9445804945609732980912),(1547,112162871140533),(1552,126458065264724),(1556,1711436585126076507),(1557,855784546662473897),(1565,1720444883153903647),(1566,11437481256048577101871),(1567,1711436584387518493),(1573,116561655308372),(1574,8781690634856362746021),(1577,209465085984824),(1578,123708548628649),(1582,8523251548799699968169),(1584,1013430876934635553),(1586,13893181590),(1598,572025879535648827),(1601,12544222867670566584397),(1605,77379554463063518184251586),(1627,563009331009085466),(1635,104465954169010),(1636,1720444883153936415),(1640,1745079),(1649,12765570287955625025562),(1652,1693419986855043128),(1653,115465402853035462873514063),(1664,1720444883556851791),(1666,15348663880934477979698),(1672,229253677752355),(1674,12544200349672429494291),(1677,11363640238757300838436),(1684,855786745484386458),(1689,4612172461069388365874),(1692,102266796671027),(1695,209463542431794),(1696,229256563884124),(1698,11806479191216153337904),(1700,8265114223706931101832),(1709,37782916629923850497703956),(1725,8486511180289757937703),(1731,134154714382484),(1737,16980385973),(1747,140204712927422),(1753,1099002018432123028),(1758,1040440927007817886),(1759,1040435979809628329),(1765,11806479191216153337888),(1768,14295883977),(1771,124259109609650),(1775,15503917230),(1780,140754468380845),(1794,846779546229661850),(1797,9002857884217955917972),(1798,972878136504238238),(1803,4612172441275964235802),(1810,7158196988744320671892),(1813,9003006503005659103389),(1834,138553901154425),(1838,9298194964216057405525),(1846,123709823819957),(1847,900822188578897983),(1848,102266662002749),(1851,1035927976698961979),(1855,1693479915943305304),(1856,1035927978377003071),(1883,8265096218102433816648),(1888,828761848849703048),(1910,14020561426196525269084),(1919,139653412798585),(1930,1013420429225042077),(1935,15503990979),(1936,13020446871),(1944,8486457105753718923357),(1951,1720444883556876335),(1957,29622077177831479294066738),(1968,10183039606441044516882),(1978,37782326334113491792052244),(1987,110513200947369)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457643 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0xa1c68083f30611 0x1e4401d850b0aea 0x2a8c4148a9d0f12 0x227c44e88a702e6) (w 0x1a01dc5db09e6 0x1432019c033009e 0xe4c020884d014a 0x13ac01482c30e1a)) (q (w 0x13cc00c81290b1a 0x5402f803300d6 0x2f43df884080a7 0x103c04f84bd08e6) (w 0x142c6418ce30aea 0xe9442888290a1a 0x2e4430288c31182 0x1c33180530c86))) (q (q (w 0x4a42c685db05ae 0x1ac27984eb0032 0x48400a805f0066 0x17c019812900d6) (w 0x2732019c0290032 0x14e131865d08be 0x198c031808b1841 0x1c5444e8a9d1722)) (q (w 0x5400380e300a6 0x17c01980190052 0x344448e804880a7 0x2a8c279850b081e) (w 0x1c029804e8093 0xa400c805f02a2 0x1cd432a8788809f 0x176c4c2884d153a)))) (q (q (q (w 0x122029c58d09e6 0xa82024caa31a2a 0x464426804107c2 0x2b41f184c100a2) (w 0x21ac67585f50be6 0xa1c3ab8049103a 0x163427985db0e6a 0x1840244041868a)) (q (w 0xb2c02088c1118e 0x1062c685db068a 0x2c3446081db1055 0x190c02a8b910566) (w 0x49433180530082 0x13cc27580590252 0x4a4035812100d6 0x540148033009e))) (q (q (w 0x1e02f8019000e 0x1d1401187bb1ec1 0x142c01a840f1092 0xb441587910232) (w 0x1a00acaa3095e 0x277200cc05f0282 0x197432989c90f2a 0x644dc812703aa)) (q (w 0xc8c38a889d147a 0xa6003805f134e 0x2344715815d0025 0x1c341c982c50172) (w 0x54555401386ba 0x2b04191889f114e 0x184447089bd1346 0xa4200ac4f30cba))))) (q (q (q (q (w 0x8c3af81930d56 0x46432e88a70f22 0x1c1442482b91356 0xb04285840f057e) (w 0x2a8c0ac86111056 0x26b2011c14509e6 0x1c5432983231802 0x1b64011402d800e)) (q (w 0x54016889f1546 0x1c0a284f30ed6 0xd742c582d70052 0x566c980070ed6) (w 0x20ac306889516dd 0x197415c889f13a2 0x26bc4e0802d09e6 0x51402f801513be))) (q (q (w 0x4e003876b0026 0x4c00ac2a3000d 0x4c00f80068027 0x20f410080848027) (w 0x20ac15c80350f9a 0x143454781191052 0x13cc551850b081e 0x17c06980128047)) (q (w 0x666c980188053 0x194016c4b30829 0x37a419d80450aae 0x19643b5897d06ba) (w 0x14e4299800713ba 0x23c2019c01300be 0x864084810b05d2 0x35ec19d80450ed6)))) (q (q (q (w 0x9c1ec80d703aa 0xb5401984f30a6e 0xc8c0148b6f0032 0x17c6c985390152) (w 0x14cc3868007028a 0x9e003801f0026 0x14e2014c07b000d 0x4c013802904b6)) (q (w 0x6a2009c00700be 0x300400340278bb2 0xce36980068053 0x11419d85571a91) (w 0x2dc3b5835d0aa2 0x40c14e884d0a1a 0x13cc32a80730066 0x1ac6c981290b1a))) (q (q (w 0x183c003814500be 0xa8c009802900ae 0xb42284035800e 0xcec3b5835d0aae) (w 0x19540398d93008a 0xa402b80190192 0x14cc003814500be 0x1ca00cc013006a)) (q (w 0x226c29a823118ca 0x646c9812901ce 0x17c009806b000e 0x2ad45224013806a) (w 0x25c01983d5030a 0xa4003876d1b4e 0x258a00cc00700f6 0x114a016c1c50702)))))) (q (q (q (q (q (w 0x5ec17e857d03be 0x166c0d1817501b2 0xb421a84470f0a 0x1b6c01f8119051e) (w 0x21343fe88271106 0x1f643ee87d31012 0x494014805705f6 0x7cc02f806b09e6)) (q (w 0x4c22a80b10562 0x6406082990042 0xb6a00cc007028a 0x1c3b680190a66) (w 0x1c03d8007003e 0x1fc36989b88033 0x277c4ed89a70562 0x11540a2805f11ce))) (q (q (w 0x4c00c80e3000e 0x20ac3698d388067 0x38c38a889f16de 0x4c014803309e6) (w 0x232019c007028a 0xa45b7882b113e 0x6401980a90562 0x1c009845500be)) (q (w 0xcc279839c8067 0x1c0a2805f0052 0x1c1518007003e 0x2ec1c18aa48067) (w 0x2c415882fa806b 0x17c151803f80ae 0xa40098455028a 0xcc003801f0182)))) (q (q (q (w 0xb413580668083 0x220c4028417051e 0x1f4c37d80351e96 0x49405882b10db6) (w 0x163427986550c1e 0x21ac00a81f300ae 0x406080411012 0x11540a28029003e)) (q (w 0x17c03580070026 0x600c80330252 0x1b0440e85ef0e71 0xea41b782ad007e) (w 0xa6405886431a72 0x7c15186d30182 0x1634000853500e6 0x494035812909e6))) (q (q (w 0x51402f80190066 0x6003801308aa 0xaf421b81330e65 0x4e2c58436800f) (w 0x1c5c2298027020d 0x5627c84fb0e7e 0x198402b890900e5 0x40e940198cae)) (q (w 0xa61568990804f 0x74a016c00102a5 0x892019c001055a 0xfe35d803584ee) (w 0x1ba413488d30c01 0x7c2b184ef0de2 0x762020c7730d86 0x15341714049855a))))) (q (q (q (q (w 0x3952028c197009f 0x13c72a40538002 0x24344d640558002 0x140c16e405f87f2) (w 0x259c18d86350c5a 0x200457284090e2a 0x23cc02f8465135a 0x194c02283f91406)) (q (w 0x158c1948053170e 0x2914028804f09de 0x236c11a4051809e 0xfe44d6405f825a) (w 0x4dc3298d330562 0x13cc22a80550b2e 0x14400f8b6f028a 0x1460278c21009e))) (q (q (w 0x16415883f90161 0x8ec396406180a2 0x1f6445787fd047e 0x18e000805900fa) (w 0x2a741e286db120d 0x22bc058824d1016 0x141c5b283f9116a 0x13cc275807d0bd2)) (q (w 0x2b0c05840678002 0x18c033881900eb 0x1ac02c807d024a 0x402b84eb0c1e) (w 0x18e0308051009e 0x18c033c3f903e5 0x2e159800a80c7 0x4ec022814308c9)))) (q (q (q (w 0x15c30786570ac6 0x5142cb84f309de 0x18c000800b00fa 0x144027806b00b2) (w 0x1440278057059a 0x14242818bfc80c7 0x1ff427f87d880f7 0x8fc03d82e11eea)) (q (w 0x184000805900fa 0x14402b860f00d6 0x146033804f00c6 0x265c4a9808f026d) (w 0x27ca030c001133e 0xab40298653098e 0x1c5444f8ac700c2 0xab4131406180a2))) (q (q (w 0x18602880610a6e 0x184031c2ad1841 0x131c12a406181c6 0x1c5444f8ac7004e) (w 0x144030853902fa 0x184625406781c6 0x204285406180ce 0xab403980f10a6a)) (q (w 0xbc14c80c10042 0x167c5b288b510a2 0x4a403e805900d6 0x19e000806100a2) (w 0xc32a811f01bd 0xbc275806700ae 0x167c5b288af153a 0x4a403e805900d6))))))) (q (q (q (q (q (q (w 0x19e000806100a2 0x19c0a2800b0535 0x1ac01780210532 0x144030807d00b2) (w 0x66c03240518002 0x1140828465083e 0xa2030c55509de 0x117c4bd40298cba)) (q (w 0x2d52033c02d026e 0x1ee4c08a590d56 0x1cd4416879315dd 0x20642a853c80ff) (w 0x20e03f845f0421 0x346c05b838d0c71 0x91c0e285a70b7e 0x2a740418080810b))) (q (q (w 0xe1451888b1115e 0x19744bd807b0bd2 0x13f4033802d0cbe 0xb60a3802900a2) (w 0x14aa033c90d1349 0xffc13b8dbd01ba 0x1ee5b386bb10ee 0x150403d81371461)) (q (w 0x1a12041cac700a2 0x1ba4484808b9566 0x7a4347861f0d76 0x2b1c04180931006) (w 0xb40148051113e 0x202041c0010066 0x28c44578a9d00fe 0x1ec09b89d100ff)))) (q (q (q (w 0xa402884fd01de 0x14cc32e8033005a 0x2062f480830e2a 0x286c5b28ba51349) (w 0xab429989cd0b22 0x20c38a865d0102 0x60401680290066 0x206156897a805b)) (q (w 0x1cc2041c9051b79 0x13bc0ad86ed036a 0x23630f86bb0d0e 0x58421b8133169d) (w 0x632047cb6707fa 0x4cc07683c90306 0x24240e940978596 0x1c204fc00100a2))) (q (q (w 0x2fc46e58adb0d66 0x26dc73789d11c2e 0x22ec54e87970cba 0x1c609b872d115e) (w 0x1c4052c54100f5 0x1440148e7100c2 0x18402840af8bd2 0x150437e81aa80c3)) (q (w 0xff40b386c715f2 0x2b9432e8066816f 0x23a033c7150202 0x14403385331376) (w 0xa40578061016e 0x34144d2406180a2 0x2b1c50d8e6f0566 0x1cb4299853b059e))))) (q (q (q (q (w 0x1c609b80711162 0x1c540808ae5002d 0x1c458688cd02da 0xa403089091ce2) (w 0x28c399401780a2 0x7c404b86c7073e 0x1c40b6806680e3 0x1ba2033c0511212)) (q (w 0x19c00b408b8116 0xa404f80610126 0x5e0008081005a 0x5c58e890900a1) (w 0x51400f81e8802f 0x25ec3618b548053 0x5a016c01700a2 0x1084271406188c6))) (q (q (w 0x377c0628b4b04c2 0x1c54299873b1212 0xa420288b515ca 0x18400b80510d86) (w 0x14aa00bc09f005a 0x1ccc1e387a710ce 0xa62a08b851ba2 0xb600080171ca9)) (q (w 0x18d401489671359 0x28c43ff8051148a 0x2dfc4fe8005137e 0x5c4cc8385158e) (w 0x4dc03f89fc80c3 0x12aa033c5e909fa 0xa44d68e810562 0x1440338663014e)))) (q (q (q (w 0x230459387151012 0x197440e8999070a 0x280c030889f148a 0x3a02014c017005a) (w 0x180c0c78dcb07f2 0x14cc277802907fa 0x207444f8715148a 0x1444cc8a0300c2)) (q (w 0x222014c02d002e 0x194c014402d8722 0x2cfc0cc87328053 0x301444c86090556) (w 0x14cc52284ef00c3 0x4dc1c28b871162 0x4500801f0ee6 0x14401484550ca6))) (q (q (w 0x17c1014029802e 0x1a7403c4007800e 0x1c4d64067885a 0x162c2c885eb026e) (w 0x145b28a31137e 0x45008385158e 0x3a045708b12800f 0x1c4608ac3135a)) (q (w 0x26645018385148a 0x5c3298a0113e6 0xcda003c0010052 0x259c0b88149037e) (w 0x13e41c283ef0056 0x26b41588d3309f6 0x1e5c5228bc91f0e 0x22ec32f8b871002)))))) (q (q (q (q (q (w 0x2dbc0dc8137116a 0x27cc4798591003e 0x51422a86531402 0x14427e8029000e) (w 0x1aa2003c001002e 0x450740178002 0xae00089f88053 0x278a03cc0011401)) (q (w 0x403e407f8002 0x20600089b280fb 0xe8a044c0010125 0x472e408f8002) (w 0x25e0008a068127 0xa4a04fc0011201 0x414540a38002 0x2be0008212814f))) (q (q (w 0x111a000c001005d 0xbe1c585a3187e 0x22ec26c879717b5 0x1aac21a802f03f2) (w 0x1d4c05680870c26 0x1a3c59b894f1e7e 0x1d82017c6970d32 0xdc0c480878142)) (q (w 0xeb449b88090992 0x494159800517e2 0x22a01bcb3700fa 0x20a045c6bb0c3e) (w 0x193c13b873b03ee 0x2c41d386ab15f2 0x20e58987570ea6 0xac469482570161)))) (q (q (q (w 0xf4457f806505a6 0xd5c2c58427079a 0x176c033805f086e 0x4940108635005e) (w 0xbe01b864300fa 0x1d60398b1300e9 0xaac1d38bf30dd5 0x236c03282d31a52)) (q (w 0x10dc1ab8427079a 0x1d42ed806700be 0x4a401b86430276 0x6fc115406580b2) (w 0x184c31c87eb038a 0x29cc5f583b50086 0x3040018a4f089a 0x28c445a85d500ca))) (q (q (w 0x16427e8037005e 0x1954307807d047e 0x2cdc02b894f0cae 0xadc05f402f8252) (w 0x18d43dd82df05ce 0x168c61f872d09ca 0x23044008ac70716 0x49427e802f1186)) (q (w 0x1f411f812900b2 0x8422f808a805f 0xccc05840438d1e 0x2ba400c81d5037a) (w 0x19631d807d024a 0x6604180190275 0x1bc06f82b1010d 0x4ec03880b1049a))))) (q (q (q (q (w 0x177c48480730cc2 0x202c03280190bb6 0x10c51888b51002 0x8fc02c80370c86) (w 0x4a459b808900fa 0x13ac044802f09d6 0x1cb200cc051000e 0x644608ac70086)) (q (w 0x8fc2758051005e 0x66044800700fa 0x1fdc3da809d0129 0x7140df87870cda) (w 0x8fc6ad8aff0386 0x22ec27d84f90f2e 0xa6400581b91a66 0x14427e801f0042))) (q (q (w 0x5142c88059024a 0x1c094807d0032 0x70c0e2833e8017 0x224459388cf04f6) (w 0x23043ab8d450eaa 0xacc00283ad103a 0x14a42688a7a800b 0xe440168e0d0e66)) (q (w 0xcca00cc541170a 0xb6092807d165a 0x1f4092837b0009 0x1400c8642800b) (w 0x6602c84eb0276 0x130c00682b501e5 0x2145938753089a 0x17544008a9d0f2e)))) (q (q (q (w 0x29cc45a88af1176 0x30400180af1462 0x1411f80190042 0x195c275805900fa) (w 0x15c32a80730aaa 0x160058051000e 0x18fc31a8a410ea9 0xac412683331122)) (q (w 0x1f409280050162 0x1c02b84eb00b2 0x2b1c2a080d4800b 0x2c401680211462) (w 0x1441fc807d09d6 0x14003800b00b2 0x13bc2aa8060800b 0x195c09d865500e6))) (q (q (w 0x2c3b9805100ae 0x142318007000a 0x162c63040058016 0x19bc2c58008800f) (w 0x26563887f0e56 0x142005cc530e5d 0x1600281f319a2 0x30a4395859713b5)) (q (w 0x11c0bf8194801b 0xb616b80048033 0x2e1c00282651489 0x116c1638206805f) (w 0x140178a4509de 0xa143d74037970e 0x1d5437c877f0502 0x18ac30983bb0a16)))))))) (q (q (q (q (q (q (q (w 0x111c21a86330c6a 0xdfc6648ceb0b46 0x27741be89530b3e 0x22a432989bf13e6) (w 0x2a7444f8ac71546 0x1c544538791113a 0x27cc7988eec8087 0x1c5444f8ac70ca6)) (q (w 0xfe4029803702a2 0x2b6c1e285e680a3 0x2a7451e89270786 0x10a02cc3bd0572) (w 0x277447989f30a6e 0x3bb400383e88087 0xdd402c88af1036 0xc7c62a40078bd2))) (q (q (w 0x1c2cb800b00b3 0x2914021854909de 0x26b44ee8375170e 0x233401b8bb30ca6) (w 0x3bfc002805100a6 0x227c563800c800f 0x22c429b81c08017 0x194c4df89f306ea)) (q (w 0x1409b8b87148a 0xfa41a08e76806f 0x1e5c2998609031e 0x255c1ba88bb1162) (w 0x29142778653137e 0x7c09b80370ee6 0x12003c053000e 0x2264645403784b6)))) (q (q (q (w 0x11423283fb1d82 0x1dcc277856318aa 0x1a021c0050676 0x2c38a4051855a) (w 0x1cbc1ba89b88017 0x227c5518ac70a16 0x1cec00740618e2a 0x1aec30f870f123e)) (q (w 0xf143cf400f800a 0x19615c83bd0786 0x14ac0c680fb0169 0x36f416380dd0862) (w 0x2c9439d8b4b04ee 0xf5c00286bb0c3e 0x19e0038145161a 0x7d44b980c31c49))) (q (q (w 0x1be002889b12b6 0x19e028806712f5 0x27944dc8065134d 0xce2032c0070c76) (w 0x1cec17a8733018e 0x187c5a58b3304ee 0x1c600288db0d76 0x32c106820905e1)) (q (w 0x1cec0448c0f058e 0x2945998ae904ee 0x1c3c00f86bb0c3e 0x1c028897b000a) (w 0x27c317802280eb 0x165c3cd897500c2 0x28f40328adb09e6 0x227c44e8ac7153a))))) (q (q (q (q (w 0x5ac03d85330e2a 0x2d2c4668b330e66 0x187c3318b0d051a 0x1d4003801f00ce) (w 0x3ada011c05112f6 0x14e400540618cba 0x1961ba80b28017 0x1c032816d1161)) (q (w 0x1e011813700a2 0x8e361805b0ec9 0x163438a86450075 0xee27985370bb6) (w 0x1e0038051004d 0x4c2026c04d0009 0x202028c0070646 0x164002405b8646))) (q (q (w 0x1460c3805080b3 0x1ba032c1ed0009 0x331c5f080e71596 0xb0c02880070632) (w 0xb247904067800a 0x13c201ec0e5007a 0x1c400b406f94f2 0x1bc37886e90556)) (q (w 0xbac37e8c4c802f 0x5c04784b11c16 0x1cec13b82c70186 0x7340284017800a) (w 0xdc028c00700ce 0x19e50d8a44806f 0x26c73f4037806e 0x4dc1ac88b515ca)))) (q (q (q (w 0x1440a2800700b6 0x7c0218265055a 0x1be002803700a2 0xdc037825d000d) (w 0xd7c1e9830e806f 0xc645c380e90122 0xdc0288a170586 0xdc4bd8005000e)) (q (w 0x30ac0758310800f 0xb0c6e8823104a6 0x30c02e4037800a 0x14162873b007a) (w 0x17c1e58356807b 0x140038c17000e 0x176329809280a3 0x189c60b869d055d))) (q (q (w 0x18a2037c2411742 0x994031407181a6 0x6b40f14063800a 0x1a0434183cd0cfa) (w 0x2b641ee83570316 0xb1402881691c0a 0x1bc002800700be 0x146002800700be)) (q (w 0x17602e819d0371 0x1c40318051055a 0x1460028ac304ca 0xb14026406f80ce) (w 0x3502038c005000e 0x1c54045889f0d1e 0x22412e8061148a 0x2b240dc40758a72)))))) (q (q (q (q (q (w 0x1d412e80610e2a 0x14403780710a72 0x214c22e830680a3 0x186002833b18ba) (w 0x1c162820700b1 0xe8421e406f800a 0x13bc7608465008e 0x81c19d80450ac6)) (q (w 0x1400382c500a2 0x11c0278a44808f 0x184029404780a2 0x17c0094051800e) (w 0xab40a780970e3a 0x1e5c61d875515b6 0x22a45518a9d147a 0x204674889f113a))) (q (q (w 0x1fc028805b014e 0xac014800704ca 0x4e0138005005a 0x4a016c0ef00a5) (w 0x6a009c04700aa 0x1742ed83230cc6 0x194c30c89f3135a 0x141328063055a)) (q (w 0x6e0098ac30096 0xec4a9404780ce 0x1c412e82551896 0x2c74023801b0026) (w 0x227c73f401b8036 0x1bc2cb87d51546 0x1c16282071842 0x119420480ef064a)))) (q (q (q (w 0x142778563008a 0x10ba01dc01b0026 0x1c54555889f004a 0x974279859702da) (w 0x81c52280671896 0xec0028007058a 0x271200dc0130036 0x1fc02d80a70a6e)) (q (w 0xa4009826500a2 0x9c002801b0056 0x6c01640138036 0x4e00d80270026) (w 0x25ec00982ad170d 0x23409b40138026 0x1dc054401b8d1e 0x22d4572839d00ba))) (q (q (w 0x5140178137001a 0x4c00f8007038e 0x2e12e800a804b 0x69c6c38b391bad) (w 0xab4005870f01a2 0x1c0e38145058a 0x94009801f026e 0xcc03c400b800a)) (q (w 0x1c0a5800b0ca6 0x1c3c00240078026 0x4e19d80048017 0x12012c32f0009) (w 0xe3c00240278396 0xae16280048053 0x12016c0d10009 0x36fc002402f95b2))))) (q (q (q (q (w 0xee42980048067 0x12023ce6d0009 0x384002404b9e2a 0x14e163800480a3) (w 0x1202ac0c30009 0x994002405b840e 0x18628b800480bb 0x152002c0310009)) (q (w 0x2ac00c4031849e 0x64014802b00be 0xa6003807c8033 0xb3202ac0070249) (w 0x31f202fc00700ba 0xa427580210006 0x17c23c4063800e 0x190c03180570002))) (q (q (w 0x2984030405f800e 0x11c6d980530a4a 0x2c016805b0ab2 0x1c02f864300c6) (w 0xe845a8843c808f 0x3154022846507f6 0x4ac0f582cd09de 0x15c30783f90a9a)) (q (w 0x1ac02f864306ea 0x11e40038029008e 0xe2023c00700ae 0xc5914039800e) (w 0x1ac000859f0042 0x15c01c824d009a 0x4a4023802b09d6 0x15c23c80070052)))) (q (q (q (w 0x244604039800e 0x3040108003089a 0x1c01480570032 0xe8401881088007) (w 0x1194028843311b6 0x13bc62a80450096 0x4c015805b0a9a 0x304460844c8013)) (q (w 0xbdc02c8009085e 0xfe4035824d0006 0x15c30784eb00b6 0x1c01c80470056) (w 0x15c23c802900aa 0x150c01b4003800e 0xc02b82cd004a 0x1c02b8479000e))) (q (q (w 0x8a411380148013 0x32dc1a681170446 0x4ac14e83750752 0x209440786170c86) (w 0x22dc441828f115e 0x2c402b85910e56 0x56003802900aa 0x5400cc02b0099)) (q (w 0x7c06080210252 0x1c0048003028a 0x26003805708f2 0x2992012c0070219) (w 0x87402886e314b6 0x4400e802708c2 0xcf42a88013008a 0x5140608025002a))))))) (q (q (q (q (q (w 0x4a4004865500e6 0xc00f802100ae 0x1c02b8479000e 0xb3402180988013) (w 0x1c001800900ae 0x19447280168007 0x13ac04480130006 0x3c23a4009800e)) (q (w 0x190c00488c1158e 0x1c014805d0006 0x3c7c02940098032 0x26001800900b6) (w 0x4ec00182ad0361 0x12004c0070012 0x101402e85470e76 0x12400480030d86))) (q (q (w 0x1492007c0070006 0x2c20280050c16 0x2402086c3005a 0x1cc03685590006) (w 0x24001800f0082 0xf400b4005800e 0x1aac09d82770026 0x79403980df0cc2)) (q (w 0x2242758003055a 0x167c0dc88af153a 0x40a2806b0252 0x260148007000a) (w 0x26004804f0005 0x190c0958d3f08e9 0xe7c12b400b8532 0xec019806501da)))) (q (q (q (w 0x3e03680070006 0x409d801b0361 0x140018021161a 0x2612008c029000e) (w 0x1ac094800d15f6 0x3a006c0070052 0x1cc00680030046 0x1400480111586)) (q (w 0xab4001400f800e 0x4010800d00e6 0x60038009000a 0x1ac58983211181) (w 0x30f2006c0070052 0x1f9c06788b51016 0x18ec321812b0146 0x1ac00485970006))) (q (q (w 0xa400780b1000a 0x263c12c4011800e 0x342f185e50022 0x187c35d803f0392) (w 0x2434780210d22 0xc29980010162 0xa400784eb000a 0xd409d4011800e)) (q (w 0x4459186ab0cc2 0x242cb82ad00e6 0x14001800100d6 0x1c007824d09d6) (w 0x400184630052 0xbc07e82328023 0x190c1b6827300d2 0x1d543f3872f019e))))) (q (q (q (w 0x21344288a9d116a 0x3c42f185e50faa 0x187c35d845f001a 0x18ec34780210d22) (w 0x1403580090b2e 0x13ac00880010162 0x1c001800f049a 0x3c43ea400d8052)) (q (w 0x1cac45a80ef10a2 0x242cb8003001a 0x44000800500d6 0x2a001c029000e) (w 0x4001801f0296 0x1ac00484f3001e 0x148007000a 0x0))) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H4_R1.H1 := by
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
  have Z9 := (m.upC 0 0 [2, 8] (by decide))
  have Z10 := (m.upC 0 0 [2, 16] (by decide))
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
  have Z376 := (m.upC 8 0 [9, 0, 24] (by decide))
  have Z377 := (m.upC 8 0 [9, 0, 40] (by decide))
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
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
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z486 := (m.upC 10 0 [8, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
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
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z606 := (m.lowC 12 0 [14, 8, 4, 28, 44] (by decide))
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
  have Z630 := (m.lowC 12 1 [13, 14, 4, 28, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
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
  have Z674 := (m.upC 13 1 [15, 5, 45] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z679 := (m.upC 13 1 [5, 29, 45] (by decide))
  have Z682 := (m.lowC 13 1 [12, 15, 9, 29, 45] (by decide))
  have Z686 := (m.sepC 14 (by decide))
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
  have Z704 := (m.upC 14 0 [10, 6, 46] (by decide))
  have Z706 := (m.upC 14 0 [6, 30, 46] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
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
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z988 := (m.upC 19 1 [17, 23, 27] (by decide))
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
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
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
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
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
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1771 := (m.lowC 34 0 [35, 38, 42, 50, 2] (by decide))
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
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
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
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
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
  have Z2013 := (m.upC 39 0 [38, 37, 47] (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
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
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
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
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2339 := (m.upC 45 0 [44, 61, 13] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2342 := (m.upC 45 0 [47, 41, 13] (by decide))
  have Z2343 := (m.upC 45 0 [47, 37, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2348 := (m.upC 45 0 [41, 61, 13] (by decide))
  have Z2351 := (m.lowC 45 0 [44, 47, 41, 37, 13] (by decide))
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
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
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
  have Z2595 := (m.upC 50 0 [51, 48, 54] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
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
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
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
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2846 := (m.upC 54 1 [52, 62, 38] (by decide))
  have Z2847 := (m.upC 54 1 [52, 62, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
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
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
  have Z3091 := (m.upC 59 1 [57, 63, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3195 := (m.upC 61 1 [63, 57, 53] (by decide))
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3197 := (m.upC 61 1 [63, 57, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
  have Z3202 := (m.upC 61 1 [57, 53, 29] (by decide))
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
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3452 := (m.bitC 13 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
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
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3594 := (m.bitC 28 3 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3647 := (m.bitC 34 3 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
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
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3809 := (m.bitC 52 5 (by decide))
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
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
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
  have u111 := negOk (f:=f) (i:=111) (fun eq => h111 ((cell (p:=z) (x:=46) (s:=1) (by decide) (by decide)).mp eq))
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
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457643 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3566,(R u1 Z6 1),(R u1 Z6 1)⟩,⟨Z952,Z4156,Z952,Z952⟩,(R u65 Z1679 65),(R Z2482 u111 111)⟩,⟨⟨(R u71 Z311 71),Z3805,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u7 Z1126 7),Z1890,Z2742⟩,⟨⟨(R u76 Z570 76),Z3936,(R u76 Z570 76),(R u76 Z570 76)⟩,(R Z1346 u59 59),Z2119,(R u121 Z2943 121)⟩,⟨⟨(R u71 Z714 71),Z4040,(R u71 Z714 71),(R u71 Z714 71)⟩,(R u32 Z1492 32),(R (R (R Z2323 u105 105) u111 111) u125 125),Z3318⟩⟩,⟨⟨⟨Z35,Z3617,Z35,Z35⟩,Z1008,(R Z1742 u114 114),(R u121 Z2528 121)⟩,⟨⟨(R u1 Z376 1),Z3860,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u32 Z1168 32),(R u6 Z1925 6),Z2787⟩,⟨⟨(R Z606 u5 5),Z3957,(R Z606 u5 5),(R Z606 u5 5)⟩,(R u32 Z1380 32),(R Z2165 u105 105),(R Z3101 u123 123)⟩,⟨⟨(R u1 Z798 1),Z4062,(R u1 Z798 1),(R u1 Z798 1)⟩,(R Z1530 u96 96),Z2342,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3670,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1048,(R u107 Z1786 107),(R Z2620 u59 59)⟩,⟨⟨(R u76 Z448 76),Z3882,(R u76 Z448 76),(R u76 Z448 76)⟩,(R u57 Z1235 57),(R u7 Z1968 7),(R u120 Z2836 120)⟩,⟨⟨(R u6 Z635 6),Z3981,(R u6 Z635 6),(R u6 Z635 6)⟩,(R u76 Z1421 76),(R u107 Z2250 107),Z3202⟩,⟨⟨Z856,Z4085,Z856,Z856⟩,Z1550,Z2367,Z3422⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3741,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1091 70),(R Z1849 u116 116),(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨(R u107 (R u76 Z504 76) 107),Z3911,(R u107 (R u76 Z504 76) 107),(R u107 (R u76 Z504 76) 107)⟩,(R Z1292 u58 58),(R Z2034 u56 56),(R u120 Z2893 120)⟩,⟨⟨(R u70 Z674 70),Z4003,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1471,Z2266,(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z916,Z4120,Z916,Z916⟩,(R u32 Z1593 32),Z2392,Z3491⟩⟩⟩,⟨⟨⟨⟨(R u1 Z17 1),Z3574,(R u1 Z17 1),(R u1 Z17 1)⟩,⟨Z978,Z4161,Z978,Z978⟩,Z1693,(R Z2486 u111 111)⟩,⟨⟨Z315,Z3824,Z315,Z315⟩,(R u71 Z1139 71),(R Z1901 u69 69),(R Z2750 u125 125)⟩,⟨⟨(R u76 Z577 76),Z3940,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1356,Z2130,(R u121 Z2976 121)⟩,⟨⟨(R u71 Z726 71),Z4046,(R u71 Z726 71),(R u71 Z726 71)⟩,(R u32 Z1497 32),(R (R (R Z2328 u105 105) u111 111) u125 125),Z3323⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3625,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1022,Z1746,(R Z2537 u114 114)⟩,⟨⟨(R u1 Z385 1),Z3864,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u120 Z1196 120),(R u70 Z1940 70),(R Z2804 u114 114)⟩,⟨⟨Z612,Z3963,Z612,Z612⟩,(R u32 Z1388 32),(R (R (R u107 (R Z2217 u105 105) 107) u111 111) u123 123),Z3178⟩,⟨⟨Z814,Z4068,Z814,Z814⟩,(R u32 Z1535 32),Z2348,Z3382⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3691,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u6 Z1060 6),(R u52 Z1811 52),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z454,Z3886,Z454,Z454⟩,(R u121 Z1252 121),(R u7 Z1978 7),(R u120 Z2840 120)⟩,⟨⟨(R u6 Z644 6),Z3985,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1445,(R u107 Z2254 107),(R Z3207 u125 125)⟩,⟨⟨Z872,Z4102,Z872,Z872⟩,Z1572,Z2372,Z3441⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3758,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u70 Z1099 70),Z1860,Z2707⟩,⟨⟨(R u107 Z513 107),Z3918,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1312,(R u120 Z2045 120),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨Z682,Z4009,Z682,Z682⟩,(R Z1479 u125 125),Z2276,Z3291⟩,⟨⟨Z926,Z4134,Z926,Z926⟩,(R (R u32 Z1610 32) u64 64),Z2435,Z3517⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3591,(R u65 Z23 65),(R u65 Z23 65)⟩,Z988,Z1704,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3835,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u71 Z1148 71),(R u6 Z1909 6),(R u50 Z2758 50)⟩,⟨⟨Z583,Z3947,Z583,Z583⟩,(R Z1371 u123 123),(R Z2142 u58 58),(R Z2998 u114 114)⟩,⟨⟨(R u32 Z749 32),Z4051,(R u32 Z749 32),(R u32 Z749 32)⟩,Z1513,Z2332,Z3333⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3645,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,Z1032,(R Z1772 u43 43),(R u50 Z2548 50)⟩,⟨⟨(R u65 Z405 65),Z3874,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u57 Z1220 57),(R u70 Z1947 70),Z2820⟩,⟨⟨Z619,Z3969,Z619,Z619⟩,(R u76 Z1404 76),(R (R (R u107 (R Z2222 u105 105) 107) u111 111) u123 123),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u65 Z830 65),Z4074,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u32 Z1540 32),Z2358,Z3388⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3710,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u6 Z1069 6),Z1827,(R Z2646 u123 123)⟩,⟨⟨(R u76 Z463 76),Z3901,(R u76 Z463 76),(R u76 Z463 76)⟩,(R u121 Z1260 121),(R u71 Z1997 71),Z2846⟩,⟨⟨(R u6 Z651 6),Z3991,(R u6 Z651 6),(R u6 Z651 6)⟩,(R Z1452 u61 61),(R u107 (R u76 Z2258 76) 107),Z3231⟩,⟨⟨(R Z894 u114 114),Z4108,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1578,Z2378,Z3452⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3763,(R u7 Z297 7),(R u7 Z297 7)⟩,Z1105,(R Z1874 u5 5),(R Z2722 u61 61)⟩,⟨⟨(R u76 Z557 76),Z3924,(R u76 Z557 76),(R u76 Z557 76)⟩,Z1319,Z2059,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u7 Z694 7),Z4013,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1483 32),Z2289,Z3296⟩,⟨⟨Z933,Z4139,Z933,Z933⟩,Z1640,Z2448,Z3524⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3613,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1001 u116 116),Z1715,(R u57 Z2503 57)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3841,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u71 Z1155 71),(R u6 Z1918 6),(R u50 Z2771 50)⟩,⟨⟨Z596,Z3951,Z596,Z596⟩,Z1375,Z2160,Z3091⟩,⟨⟨(R u76 Z772 76),Z4057,(R u76 Z772 76),(R u76 Z772 76)⟩,Z1525,Z2336,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3661,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,Z1039,Z1778,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨Z431,Z3878,Z431,Z431⟩,(R u57 Z1229 57),Z1952,(R Z2829 u56 56)⟩,⟨⟨(R Z628 u69 69),Z3975,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u76 Z1411 76),Z2237,Z3197⟩,⟨⟨Z840,Z4079,Z840,Z840⟩,Z1545,Z2362,Z3415⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3733,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u6 Z1076 6),Z1838,(R u52 Z2656 52)⟩,⟨⟨Z486,Z3907,Z486,Z486⟩,Z1272,Z2011,Z2858⟩,⟨⟨(R u70 Z664 70),Z3997,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1460,(R u76 Z2262 76),(R (R Z3236 u59 59) u64 64)⟩,⟨⟨Z902,Z4114,Z902,Z902⟩,(R Z1583 u96 96),Z2384,Z3477⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3786,(R u71 Z303 71),(R u71 Z303 71)⟩,(R u7 Z1118 7),Z1883,Z2732⟩,⟨⟨(R u76 Z563 76),Z3930,(R u76 Z563 76),(R u76 Z563 76)⟩,Z1333,(R u57 Z2081 57),(R u57 Z2928 57)⟩,⟨⟨(R u7 Z701 7),Z4034,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1487,(R Z2300 u61 61),(R u120 Z3304 120)⟩,⟨⟨Z945,Z4145,Z945,Z945⟩,Z1661,(R Z2460 u64 64),Z3548⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3569,(R u1 Z9 1),(R u1 Z9 1)⟩,⟨(R u52 Z958 52),Z4157,(R u52 Z958 52),(R u52 Z958 52)⟩,(R u65 Z1682 65),(R Z2483 u111 111)⟩,⟨⟨(R u71 Z312 71),Z3806,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u7 Z1127 7),Z1892,Z2745⟩,⟨⟨(R u76 Z574 76),Z3937,(R u76 Z574 76),(R u76 Z574 76)⟩,(R Z1347 u59 59),Z2121,(R (R (R u121 (R Z2945 u105 105) 121) u123 123) u125 125)⟩,⟨⟨(R u71 Z717 71),Z4042,(R u71 Z717 71),(R u71 Z717 71)⟩,(R u32 Z1493 32),(R (R (R Z2325 u105 105) u111 111) u125 125),Z3319⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3619,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1013,(R Z1743 u114 114),(R u121 Z2529 121)⟩,⟨⟨(R u1 Z377 1),Z3861,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u32 Z1174 32),Z1926,Z2788⟩,⟨⟨Z607,Z3958,Z607,Z607⟩,(R u32 Z1382 32),(R Z2166 u105 105),(R (R Z3102 u116 116) u123 123)⟩,⟨⟨(R u1 Z804 1),Z4063,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1531 u96 96),Z2343,Z3376⟩⟩,⟨⟨⟨(R Z162 u12 12),Z3675,(R Z162 u12 12),(R Z162 u12 12)⟩,(R Z1051 u69 69),(R u107 Z1789 107),Z2632⟩,⟨⟨(R u76 Z450 76),Z3883,(R u76 Z450 76),(R u76 Z450 76)⟩,(R u121 Z1246 121),(R u7 Z1973 7),(R u120 Z2837 120)⟩,⟨⟨(R u6 Z638 6),Z3982,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1423 u96 96),(R u107 Z2251 107),Z3204⟩,⟨⟨(R u50 Z860 50),Z4087,(R u50 Z860 50),(R u50 Z860 50)⟩,Z1552,Z2368,Z3424⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3746,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1093 70),(R Z1850 u116 116),Z2700⟩,⟨⟨(R u76 Z506 76),Z3912,(R u76 Z506 76),(R u76 Z506 76)⟩,(R Z1293 u58 58),Z2038,(R u120 Z2894 120)⟩,⟨⟨(R u70 Z676 70),Z4004,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1476 u125 125),(R u76 Z2267 76),(R (R (R Z3260 u111 111) u123 123) u125 125)⟩,⟨⟨Z919,Z4121,Z919,Z919⟩,(R u32 Z1595 32),Z2396,Z3500⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3575,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,⟨Z980,Z4165,Z980,Z980⟩,(R u50 Z1696 50),Z2487⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3825,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u71 Z1142 71),(R Z1902 u69 69),(R Z2751 u125 125)⟩,⟨⟨(R u76 Z578 76),Z3942,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1360,(R Z2138 u58 58),(R u121 Z2978 121)⟩,⟨⟨(R u71 Z729 71),Z4047,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1499,Z2329,Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3629,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R Z1025 u5 5),Z1747,(R u52 (R u50 Z2542 50) 52)⟩,⟨⟨(R u1 Z386 1),Z3866,(R u1 Z386 1),(R u1 Z386 1)⟩,(R u120 Z1202 120),(R u70 Z1941 70),Z2806⟩,⟨⟨Z613,Z3964,Z613,Z613⟩,Z1390,(R (R (R u107 (R Z2219 u105 105) 107) u111 111) u123 123),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z821 65),Z4069,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u32 Z1537 32),Z2351,Z3384⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3696,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u6 Z1063 6),(R u52 Z1816 52),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨Z457,Z3897,Z457,Z457⟩,(R u121 Z1255 121),(R u71 Z1988 71),(R u120 Z2841 120)⟩,⟨⟨(R u6 Z647 6),Z3986,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1449,(R u107 Z2255 107),(R Z3208 u125 125)⟩,⟨⟨Z873,Z4104,Z873,Z873⟩,Z1573,Z2374,Z3443⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3759,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u70 Z1100 70),Z1864,Z2710⟩,⟨⟨(R u107 Z516 107),Z3921,(R u107 Z516 107),(R u107 Z516 107)⟩,Z1316,(R u120 Z2049 120),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨Z686,Z4010,Z686,Z686⟩,(R Z1480 u125 125),Z2280,(R u120 Z3292 120)⟩,⟨⟨Z928,Z4135,Z928,Z928⟩,(R (R u32 Z1611 32) u64 64),Z2436,Z3519⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3593,(R u65 Z25 65),(R u65 Z25 65)⟩,Z998,(R u50 Z1705 50),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3837,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u71 Z1150 71),(R u6 Z1912 6),(R u50 Z2759 50)⟩,⟨⟨Z584,Z3948,Z584,Z584⟩,(R Z1372 u123 123),(R Z2143 u58 58),Z3052⟩,⟨⟨(R u32 Z755 32),Z4052,(R u32 Z755 32),(R u32 Z755 32)⟩,Z1514,Z2333,Z3335⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3647,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,Z1034,(R u107 Z1774 107),(R u52 (R u50 Z2553 50) 52)⟩,⟨⟨(R u65 Z411 65),Z3875,(R u65 Z411 65),(R u65 Z411 65)⟩,(R u57 Z1223 57),(R u70 Z1949 70),Z2821⟩,⟨⟨Z622,Z3970,Z622,Z622⟩,Z1405,Z2223,(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u65 Z832 65),Z4075,(R u65 Z832 65),(R u65 Z832 65)⟩,(R u32 Z1541 32),Z2359,Z3390⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3713,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u6 Z1071 6),Z1829,(R u52 (R u50 Z2649 50) 52)⟩,⟨⟨Z466,Z3902,Z466,Z466⟩,(R u121 Z1261 121),(R u71 Z2000 71),Z2847⟩,⟨⟨(R u6 Z653 6),Z3992,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1453 u61 61),(R u107 (R u76 Z2259 76) 107),(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨(R Z896 u114 114),Z4110,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1579,Z2379,Z3467⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3775,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1110,(R Z1875 u5 5),(R Z2726 u61 61)⟩,⟨⟨(R u76 Z559 76),Z3927,(R u76 Z559 76),(R u76 Z559 76)⟩,Z1320,(R u57 Z2070 57),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u7 Z695 7),Z4014,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1484 32),Z2294,(R u120 Z3298 120)⟩,⟨⟨Z937,Z4141,Z937,Z937⟩,(R u1 Z1647 1),(R Z2456 u64 64),Z3545⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3614,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1002 u116 116),Z1721,(R u57 Z2505 57)⟩,⟨⟨Z368,Z3854,Z368,Z368⟩,(R u71 Z1156 71),(R u6 Z1921 6),(R u120 Z2781 120)⟩,⟨⟨Z599,Z3952,Z599,Z599⟩,(R u32 Z1376 32),Z2161,Z3097⟩,⟨⟨(R u76 Z778 76),Z4058,(R u76 Z778 76),(R u76 Z778 76)⟩,Z1526,Z2339,Z3355⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3663,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,Z1041,(R u107 Z1780 107),Z2594⟩,⟨⟨Z440,Z3879,Z440,Z440⟩,(R u57 Z1231 57),Z1958,(R u120 Z2833 120)⟩,⟨⟨(R Z630 u69 69),Z3976,(R Z630 u69 69),(R Z630 u69 69)⟩,(R u76 Z1415 76),Z2240,Z3198⟩,⟨⟨Z845,Z4081,Z845,Z845⟩,Z1546,Z2363,Z3417⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3735,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u6 Z1077 6),(R Z1846 u116 116),(R u52 Z2657 52)⟩,⟨⟨(R (R Z496 u12 12) u43 43),Z3908,(R (R Z496 u12 12) u43 43),(R (R Z496 u12 12) u43 43)⟩,Z1275,Z2013,(R u120 Z2887 120)⟩,⟨⟨(R u70 Z667 70),Z3998,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1465,Z2263,(R (R Z3237 u59 59) u61 61)⟩,⟨⟨Z907,Z4115,Z907,Z907⟩,(R Z1584 u96 96),Z2385,Z3481⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3787,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u7 Z1120 7),Z1884,Z2733⟩,⟨⟨(R u76 Z566 76),Z3933,(R u76 Z566 76),(R u76 Z566 76)⟩,Z1343,(R u57 Z2083 57),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u7 Z704 7),Z4036,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1488,(R Z2301 u61 61),(R u120 Z3307 120)⟩,⟨⟨Z947,Z4146,Z947,Z947⟩,(R u65 Z1670 65),(R Z2461 u64 64),Z3550⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3570,(R u1 Z10 1),(R u1 Z10 1)⟩,⟨(R u52 Z964 52),Z4159,(R u52 Z964 52),(R u52 Z964 52)⟩,(R u65 Z1685 65),(R Z2484 u111 111)⟩,⟨⟨(R u71 Z313 71),Z3809,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u7 Z1129 7),Z1895,(R Z2747 u125 125)⟩,⟨⟨(R u76 Z575 76),Z3938,(R u76 Z575 76),(R u76 Z575 76)⟩,(R Z1348 u59 59),Z2122,(R u121 Z2973 121)⟩,⟨⟨(R u71 Z720 71),Z4043,(R u71 Z720 71),(R u71 Z720 71)⟩,(R u32 Z1494 32),(R (R Z2326 u111 111) u125 125),Z3320⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3620,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1017,(R Z1744 u114 114),(R u121 Z2531 121)⟩,⟨⟨(R u1 Z379 1),Z3862,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1186 u56 56),(R u70 Z1935 70),(R u120 Z2793 120)⟩,⟨⟨Z609,Z3961,Z609,Z609⟩,Z1384,(R Z2167 u105 105),(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R u1 Z809 1),Z4065,(R u1 Z809 1),(R u1 Z809 1)⟩,(R Z1533 u96 96),Z2345,Z3378⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3689,(R u76 Z187 76),(R u76 Z187 76)⟩,(R Z1053 u69 69),Z1795,Z2633⟩,⟨⟨(R u76 Z451 76),Z3884,(R u76 Z451 76),(R u76 Z451 76)⟩,(R u121 Z1249 121),(R u7 Z1974 7),(R u120 Z2838 120)⟩,⟨⟨(R u6 Z641 6),Z3983,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1428,(R u107 Z2252 107),(R Z3205 u125 125)⟩,⟨⟨(R u50 Z863 50),Z4088,(R u50 Z863 50),(R u50 Z863 50)⟩,Z1553,Z2369,Z3425⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3756,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u70 Z1095 70),(R Z1851 u116 116),Z2703⟩,⟨⟨(R u107 (R u76 Z507 76) 107),Z3916,(R u107 (R u76 Z507 76) 107),(R u107 (R u76 Z507 76) 107)⟩,(R Z1294 u58 58),(R u120 Z2040 120),(R u120 Z2899 120)⟩,⟨⟨(R u70 Z677 70),Z4005,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1477 u125 125),(R u76 Z2268 76),(R (R Z3262 u111 111) u123 123)⟩,⟨⟨Z921,Z4122,Z921,Z921⟩,(R u32 Z1608 32),Z2398,Z3501⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3579,(R u65 Z21 65),(R u65 Z21 65)⟩,⟨Z982,Z4166,Z982,Z982⟩,Z1698,Z2488⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3830,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u71 Z1144 71),(R Z1904 u69 69),(R Z2752 u125 125)⟩,⟨⟨(R u76 Z579 76),Z3945,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1365,(R Z2140 u58 58),(R u121 Z2979 121)⟩,⟨⟨(R Z735 u111 111),Z4048,(R Z735 u111 111),(R Z735 u111 111)⟩,Z1500,Z2330,Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3632,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1027 u5 5),(R Z1768 u43 43),(R u52 (R u50 Z2545 50) 52)⟩,⟨⟨(R u65 Z396 65),Z3868,(R u65 Z396 65),(R u65 Z396 65)⟩,(R Z1210 u96 96),(R u70 Z1944 70),Z2817⟩,⟨⟨Z616,Z3967,Z616,Z616⟩,(R u32 Z1393 32),(R (R u107 (R Z2220 u105 105) 107) u123 123),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z824 65),Z4071,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u32 Z1538 32),Z2356,Z3385⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3707,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u6 Z1065 6),Z1821,(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u76 Z459 76),Z3898,(R u76 Z459 76),(R u76 Z459 76)⟩,(R u121 Z1257 121),(R u71 Z1991 71),Z2843⟩,⟨⟨(R u6 Z648 6),Z3987,(R u6 Z648 6),(R u6 Z648 6)⟩,(R Z1450 u61 61),(R u107 (R u76 Z2256 76) 107),(R Z3209 u125 125)⟩,⟨⟨Z876,Z4105,Z876,Z876⟩,Z1575,Z2376,Z3445⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3760,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1102 70),Z1866,Z2713⟩,⟨⟨(R u107 Z519 107),Z3922,(R u107 Z519 107),(R u107 Z519 107)⟩,Z1317,(R u120 Z2051 120),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u7 Z688 7),Z4011,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1481,Z2283,Z3293⟩,⟨⟨Z929,Z4137,Z929,Z929⟩,(R (R u32 Z1612 32) u64 64),Z2439,Z3521⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3594,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z999 u116 116),(R u50 Z1707 50),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3839,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u71 Z1152 71),(R u6 Z1914 6),(R u50 Z2760 50)⟩,⟨⟨Z586,Z3949,Z586,Z586⟩,(R Z1373 u123 123),Z2154,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R Z761 u12 12),Z4054,(R Z761 u12 12),(R Z761 u12 12)⟩,Z1516,Z2334,Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3651,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,Z1035,Z1775,(R u52 (R u50 Z2554 50) 52)⟩,⟨⟨(R Z417 u105 105),Z3876,(R Z417 u105 105),(R Z417 u105 105)⟩,(R u57 Z1225 57),(R u70 Z1950 70),Z2823⟩,⟨⟨Z625,Z3973,Z625,Z625⟩,(R u76 Z1409 76),Z2234,Z3195⟩,⟨⟨(R u65 Z834 65),Z4076,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u32 Z1543 32),Z2360,Z3412⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3725,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u6 Z1073 6),Z1830,(R u52 (R u50 Z2650 50) 52)⟩,⟨⟨Z472,Z3905,Z472,Z472⟩,Z1263,(R u71 Z2003 71),Z2849⟩,⟨⟨Z656,Z3993,Z656,Z656⟩,(R Z1454 u61 61),Z2260,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z898,Z4111,Z898,Z898⟩,(R Z1581 u96 96),Z2380,Z3469⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3776,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u7 Z1113 7),Z1880,Z2729⟩,⟨⟨(R u76 Z561 76),Z3928,(R u76 Z561 76),(R u76 Z561 76)⟩,Z1321,(R u57 Z2072 57),(R u57 Z2926 57)⟩,⟨⟨(R u7 Z697 7),Z4032,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1485 32),(R Z2297 u61 61),(R u120 Z3301 120)⟩,⟨⟨Z939,Z4142,Z939,Z939⟩,(R u1 Z1653 1),(R Z2458 u64 64),Z3546⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3615,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1003 u116 116),Z1724,(R u57 Z2506 57)⟩,⟨⟨(R u1 Z370 1),Z3858,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1158,(R u6 Z1923 6),(R u120 Z2782 120)⟩,⟨⟨(R Z601 u5 5),Z3955,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1377,Z2162,(R (R Z3099 u116 116) u123 123)⟩,⟨⟨(R Z789 u96 96),Z4060,(R Z789 u96 96),(R Z789 u96 96)⟩,(R Z1528 u96 96),Z2340,Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3665,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,Z1043,(R u107 Z1783 107),(R u52 Z2595 52)⟩,⟨⟨(R Z442 u12 12),Z3880,(R Z442 u12 12),(R Z442 u12 12)⟩,(R u57 Z1232 57),(R u7 Z1962 7),(R u120 Z2834 120)⟩,⟨⟨(R Z631 u69 69),Z3977,(R Z631 u69 69),(R Z631 u69 69)⟩,Z1416,(R (R Z2245 u12 12) u43 43),Z3200⟩,⟨⟨Z847,Z4082,Z847,Z847⟩,Z1547,Z2365,Z3418⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3737,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u70 Z1086 70),Z1847,(R u52 (R u50 Z2661 50) 52)⟩,⟨⟨(R u76 Z501 76),Z3909,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1277,Z2016,(R u120 Z2888 120)⟩,⟨⟨(R u70 Z668 70),Z3999,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1466,(R u76 Z2264 76),Z3246⟩,⟨⟨Z909,Z4117,Z909,Z909⟩,(R Z1585 u96 96),Z2386,Z3486⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3801,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u7 Z1122 7),Z1886,Z2736⟩,⟨⟨(R u76 Z567 76),Z3934,(R u76 Z567 76),(R u76 Z567 76)⟩,(R Z1344 u59 59),Z2117,(R u121 Z2932 121)⟩,⟨⟨(R u7 Z706 7),Z4037,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1490,(R Z2302 u61 61),(R Z3313 u96 96)⟩,⟨⟨Z950,Z4153,Z950,Z950⟩,(R u65 Z1673 65),Z2472,Z3563⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3572,(R u1 Z15 1),(R u1 Z15 1)⟩,⟨Z972,Z4160,Z972,Z972⟩,(R Z1687 u105 105),(R Z2485 u111 111)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3823,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u7 Z1130 7),(R Z1900 u69 69),(R Z2748 u125 125)⟩,⟨⟨(R u76 Z576 76),Z3939,(R u76 Z576 76),(R u76 Z576 76)⟩,Z1354,Z2124,(R u121 Z2975 121)⟩,⟨⟨(R u71 Z723 71),Z4045,(R u71 Z723 71),(R u71 Z723 71)⟩,(R u32 Z1496 32),(R (R Z2327 u105 105) u125 125),Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3623,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1019,(R Z1745 u114 114),(R u121 Z2532 121)⟩,⟨⟨(R u1 Z383 1),Z3863,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u120 Z1193 120),(R u70 Z1938 70),(R u120 Z2794 120)⟩,⟨⟨Z610,Z3962,Z610,Z610⟩,(R u32 Z1386 32),(R Z2168 u105 105),Z3158⟩,⟨⟨(R u1 Z811 1),Z4066,(R u1 Z811 1),(R u1 Z811 1)⟩,Z1534,Z2346,Z3380⟩⟩,⟨⟨⟨Z190,Z3690,Z190,Z190⟩,Z1057,Z1799,Z2636⟩,⟨⟨Z453,Z3885,Z453,Z453⟩,(R u121 Z1251 121),(R u7 Z1976 7),(R u120 Z2839 120)⟩,⟨⟨(R u6 Z642 6),Z3984,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1436,(R u107 (R u76 Z2253 76) 107),(R Z3206 u125 125)⟩,⟨⟨Z866,Z4089,Z866,Z866⟩,Z1571,Z2371,Z3427⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3757,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u70 Z1097 70),Z1852,Z2704⟩,⟨⟨(R u107 (R u76 Z510 76) 107),Z3917,(R u107 (R u76 Z510 76) 107),(R u107 (R u76 Z510 76) 107)⟩,(R Z1295 u58 58),(R u120 Z2043 120),(R u120 Z2900 120)⟩,⟨⟨(R u70 Z679 70),Z4006,(R u70 Z679 70),(R u70 Z679 70)⟩,(R Z1478 u125 125),(R u76 Z2269 76),(R (R (R Z3263 u111 111) u123 123) u125 125)⟩,⟨⟨Z925,Z4132,Z925,Z925⟩,(R (R u32 Z1609 32) u64 64),(R Z2404 u43 43),Z3512⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3589,(R u65 Z22 65),(R u65 Z22 65)⟩,⟨Z985,Z4167,Z985,Z985⟩,(R u50 Z1701 50),(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3833,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u71 Z1146 71),Z1905,Z2753⟩,⟨⟨Z580,Z3946,Z580,Z580⟩,(R Z1370 u123 123),(R Z2141 u58 58),(R u121 Z2982 121)⟩,⟨⟨Z739,Z4049,Z739,Z739⟩,Z1512,Z2331,Z3331⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3644,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1028 u5 5),(R Z1771 u43 43),(R u50 Z2547 50)⟩,⟨⟨(R u65 Z399 65),Z3873,(R u65 Z399 65),(R u65 Z399 65)⟩,Z1216,(R u70 Z1946 70),Z2818⟩,⟨⟨Z618,Z3968,Z618,Z618⟩,Z1403,(R (R (R u107 Z2221 107) u111 111) u123 123),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u65 Z828 65),Z4072,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u32 Z1539 32),Z2357,Z3386⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3708,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1067 6),Z1826,(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u76 Z460 76),Z3899,(R u76 Z460 76),(R u76 Z460 76)⟩,(R u121 Z1258 121),(R u71 Z1994 71),Z2845⟩,⟨⟨(R u6 Z650 6),Z3988,(R u6 Z650 6),(R u6 Z650 6)⟩,(R Z1451 u61 61),(R u107 Z2257 107),Z3211⟩,⟨⟨Z882,Z4107,Z882,Z882⟩,Z1576,Z2377,Z3446⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3762,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1103 70),Z1869,(R Z2721 u61 61)⟩,⟨⟨(R u76 Z556 76),Z3923,(R u76 Z556 76),(R u76 Z556 76)⟩,Z1318,(R u120 Z2054 120),(R u120 Z2909 120)⟩,⟨⟨(R u7 Z691 7),Z4012,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1482 32),Z2285,(R u120 Z3295 120)⟩,⟨⟨Z931,Z4138,Z931,Z931⟩,(R (R u32 Z1613 32) u64 64),Z2442,Z3522⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3596,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1000 u116 116),(R u50 Z1710 50),(R u57 Z2499 57)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3840,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u71 Z1153 71),(R u6 Z1915 6),(R u50 Z2770 50)⟩,⟨⟨Z590,Z3950,Z590,Z590⟩,(R Z1374 u123 123),Z2155,Z3090⟩,⟨⟨Z769,Z4055,Z769,Z769⟩,Z1517,Z2335,Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3656,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,Z1037,(R u107 Z1777 107),(R u50 Z2560 50)⟩,⟨⟨Z421,Z3877,Z421,Z421⟩,(R u57 Z1226 57),(R u70 Z1951 70),Z2824⟩,⟨⟨(R Z627 u69 69),Z3974,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1410,Z2235,Z3196⟩,⟨⟨(R u65 Z835 65),Z4078,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u32 Z1544 32),Z2361,Z3413⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3727,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u6 Z1074 6),Z1836,(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨Z474,Z3906,Z474,Z474⟩,Z1269,(R Z2005 u111 111),Z2850⟩,⟨⟨(R u70 Z661 70),Z3994,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1456,Z2261,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨⟨Z900,Z4112,Z900,Z900⟩,(R Z1582 u96 96),Z2381,Z3470⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3778,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u7 Z1116 7),Z1881,Z2730⟩,⟨⟨(R u76 Z562 76),Z3929,(R u76 Z562 76),(R u76 Z562 76)⟩,Z1322,(R u57 Z2074 57),(R u57 Z2927 57)⟩,⟨⟨(R u7 Z700 7),Z4033,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1486,(R Z2299 u61 61),Z3302⟩,⟨⟨Z942,Z4144,Z942,Z942⟩,(R u1 Z1659 1),(R Z2459 u64 64),Z3547⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3616,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1004,Z1730,(R u121 Z2525 121)⟩,⟨⟨(R u1 Z373 1),Z3859,(R u1 Z373 1),(R u1 Z373 1)⟩,Z1163,(R u6 Z1924 6),(R u120 Z2783 120)⟩,⟨⟨(R Z602 u5 5),Z3956,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1379,(R Z2164 u105 105),(R (R Z3100 u116 116) u123 123)⟩,⟨⟨Z792,Z4061,Z792,Z792⟩,(R Z1529 u96 96),Z2341,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3666,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1045,Z1784,(R u52 Z2601 52)⟩,⟨⟨(R Z443 u12 12),Z3881,(R Z443 u12 12),(R Z443 u12 12)⟩,(R u57 Z1234 57),(R u7 Z1967 7),(R u120 Z2835 120)⟩,⟨⟨Z633,Z3978,Z633,Z633⟩,(R u76 Z1417 76),(R (R Z2247 u12 12) u43 43),Z3201⟩,⟨⟨(R u50 Z854 50),Z4084,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1549,Z2366,Z3420⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3739,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1089 70),(R Z1848 u116 116),(R u52 (R u50 Z2662 50) 52)⟩,⟨⟨(R u76 Z503 76),Z3910,(R u76 Z503 76),(R u76 Z503 76)⟩,(R Z1291 u58 58),Z2022,(R u120 Z2889 120)⟩,⟨⟨(R u70 Z670 70),Z4000,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1468,(R u76 Z2265 76),(R (R (R Z3258 u111 111) u123 123) u125 125)⟩,⟨⟨Z913,Z4118,Z913,Z913⟩,(R u32 Z1590 32),Z2390,Z3488⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3803,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u7 Z1124 7),Z1889,Z2739⟩,⟨⟨(R u76 Z569 76),Z3935,(R u76 Z569 76),(R u76 Z569 76)⟩,(R Z1345 u59 59),Z2118,(R u121 Z2934 121)⟩,⟨⟨Z709,Z4039,Z709,Z709⟩,Z1491,Z2311,Z3317⟩,⟨⟨Z951,Z4155,Z951,Z951⟩,(R u65 Z1676 65),Z2473,Z3564⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
