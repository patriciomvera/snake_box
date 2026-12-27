import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1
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
private def s2472829 : Store4 := (node (node (node (node (node (node (lf 548883) (lf 138553901154406) (lf 548883) (lf 548883)) (lf 16040452267) (lf 62128917192781) (lf 3187075)) (node (lf 1812127763) (lf 12953526441) (lf 121510733373595) (lf 3342661)) (node (lf 14832378013) (lf 4228341791) (lf 8302034753247350751392) (lf 3473791)) (node (lf 88859811084653856798556166) (lf 1646665) (lf 8389501005) (lf 123156577386536))) (node (node (lf 565253) (lf 864788446778294416) (lf 6107586579) (lf 3244301)) (node (lf 12147990677) (lf 103366643761306) (lf 68725987057749) (lf 3359063)) (node (lf 10671579287) (lf 141300197744817) (lf 7315677253) (lf 15033475168)) (node (lf 828759099802157192) (lf 129206375243971) (lf 7449927759) (lf 138550545711156))) (node (node (lf 630801) (lf 11363464596172608782356) (lf 990910679573102740) (lf 3277083)) (node (lf 972865490509791368) (lf 68723570810925) (lf 123709890928845) (lf 3391845)) (node (lf 8265006124671624773776) (lf 6644342851) (lf 843817) (lf 15033171975)) (node (lf 3020251173) (lf 100344827939109294114947140) (lf 206716306915384) (lf 128655746220096))) (node (node (lf 1433735) (lf 4362543157) (lf 123709622493385) (lf 3424565)) (node (lf 981871590655615122) (lf 139101174472861) (lf 123160269275294) (lf 3424633)) (node (lf 29140078370853) (lf 117111747322053) (lf 130307900137643) (lf 14630920282)) (node (lf 3288719403) (lf 7449731147) (lf 1153060608667254972) (lf 136353669906516)))) (node (node (node (node (lf 1335429) (lf 16643981424) (lf 1335429) (lf 1335429)) (lf 8781505959783715651750) (lf 123709085573321) (lf 3260675)) (node (lf 10403094675) (lf 1531963) (lf 122060556427418) (lf 3195211)) (node (lf 8117414157133615939732) (lf 106115691405471) (lf 843875) (lf 1187845)) (node (lf 127005338427555) (lf 972891882211819716) (lf 138554371817676) (lf 136350717116456))) (node (node (lf 1613957) (lf 3557187603) (lf 51133264076821) (lf 3162383)) (node (lf 7822230220957683957892) (lf 35738222026797) (lf 68725718556749) (lf 3359067)) (node (lf 14966579351) (lf 106115557105825) (lf 1892455) (lf 917509)) (node (lf 58827831861283) (lf 129207314768067) (lf 131407411994799) (lf 119859250413626))) (node (node (lf 1679517) (lf 103915996881045) (lf 188022394601494) (lf 3162407)) (node (lf 1269787) (lf 106115557187757) (lf 139103322218653) (lf 3457387)) (node (lf 2886000675) (lf 13356277955) (lf 991345) (lf 1106032)) (node (lf 11879686315) (lf 15906480331) (lf 2072701) (lf 116561655005256))) (node (node (lf 1695919) (lf 8120705081) (lf 14564368585) (lf 3408183)) (node (lf 4093878299) (lf 9298023808194401632412) (lf 1585320401323098192) (lf 3187075)) (node (lf 99517145063587) (lf 1630279) (lf 129758144315562) (lf 15436226662)) (node (lf 3154468903) (lf 14027448519) (lf 25636487230) (lf 128657491050586)))) (node (node (node (lf 1597575) (lf 62126769446953) (lf 696403) (lf 3416479)) (node (lf 46732801122323) (lf 11584834534455804051482) (lf 53332555817045) (lf 3490127)) (node (lf 4228128799) (lf 35738356260921) (lf 7181492323) (lf 12080021509)) (node (lf 1384489) (lf 972891882211803272) (lf 1957999) (lf 109963242962996))) (node (node (lf 1122439) (lf 3959840803) (lf 12544200348022960848916) (lf 3326223)) (node (lf 10671546515) (lf 68723570860085) (lf 123709890977997) (lf 3277149)) (node (lf 53330676293661) (lf 7121298999747529801888) (lf 56631493189671) (lf 16912449541)) (node (lf 102815948431523) (lf 5167996997) (lf 131407076245678) (lf 12483166266))) (node (node (lf 385041) (lf 103366241058964) (lf 6510288981) (lf 3162411)) (node (lf 10404224882845128286226) (lf 103916399665309) (lf 8265136760400524181660) (lf 3359091)) (node (lf 6644129827) (lf 1613893) (lf 991273) (lf 11274616849)) (node (lf 11879686309) (lf 14832738501) (lf 1711436585126035516) (lf 13422690376))) (node (node (lf 663569) (lf 66524279119913) (lf 16711950553) (lf 3391803)) (node (lf 6241361941) (lf 4362592315) (lf 141302345490653) (lf 3416479)) (node (lf 774711505958748292) (lf 6912794691) (lf 68727060930667) (lf 16644186232)) (node (lf 7449600047) (lf 14966972619) (lf 141304224751809) (lf 126458870415456)))) (node (node (node (lf 873787397950718084) (lf 106114751766697) (lf 745555) (lf 3547567)) (node (lf 10537312403) (lf 103916399583387) (lf 51133398294605) (lf 3391829)) (node (lf 10805829787) (lf 11806208975238779568176) (lf 7181459491) (lf 14227767301)) (node (lf 6789194545579406164104) (lf 58829979639883) (lf 7584210991) (lf 126455917625396))) (node (node (lf 13490266249) (lf 33538930286629) (lf 990910679573102740) (lf 3277077)) (node (lf 14563860629) (lf 35738221977629) (lf 139103053766869) (lf 3440993)) (node (lf 15100813471) (lf 9445602264933327044768) (lf 130857387475110) (lf 12080021511)) (node (lf 129205167055019) (lf 6241787981) (lf 203416228479026) (lf 116561118134336))) (node (node (lf 9961593105864873607174) (lf 1396149973103820822) (lf 8120967257) (lf 3244337)) (node (lf 102815008776339) (lf 106115557138605) (lf 123710025195727) (lf 3539315)) (node (lf 93469629776035) (lf 97926090784102505085681668) (lf 59930565173291) (lf 12483436602)) (node (lf 15906218149) (lf 5436465227) (lf 140754468831452) (lf 123159530176596))) (node (node (lf 1712273) (lf 136902151184565) (lf 1558296054712647706) (lf 3350935)) (node (lf 12684861595) (lf 4362592303) (lf 141302345474257) (lf 3359103)) (node (lf 2751782947) (lf 127007083520195) (lf 8389533805) (lf 105564391079976)) (node (lf 12819243183) (lf 16040845519) (lf 141304157634752) (lf 138553498501216))))) (node (node (node (node (node (lf 548899) (lf 15704391786) (lf 548899) (lf 548899)) (lf 12819226791) (lf 62128917192777) (lf 3195139)) (node (lf 3422740499) (lf 136902151184553) (lf 122610245001371) (lf 3162439)) (node (lf 12684861589) (lf 516143) (lf 9445746397716005191840) (lf 3506559)) (node (lf 96218610196643) (lf 44535120453701) (lf 8389500973) (lf 126455112319016))) (node (node (lf 1122437) (lf 434227) (lf 1744981) (lf 3260685)) (node (lf 14295474325) (lf 104466155389082) (lf 53332555767837) (lf 3408215)) (node (lf 12819095707) (lf 141300197744801) (lf 892965) (lf 15435874309)) (node (lf 1400875) (lf 129207314784459) (lf 7449927727) (lf 105565599039546))) (node (node (lf 9887797121271134814212) (lf 11363446580124630417428) (lf 5973368855) (lf 3178785)) (node (lf 972878684649324680) (lf 68723570810909) (lf 139103322218709) (lf 3424613)) (node (lf 1335331) (lf 5033746499) (lf 7584145481) (lf 15435874311)) (node (lf 7315234859) (lf 14027432139) (lf 17249018073) (lf 12885819456))) (node (node (lf 1695879) (lf 3825639465) (lf 136904298930389) (lf 3473717)) (node (lf 981886983818403986) (lf 139100905971885) (lf 1843297) (lf 3449251)) (node (lf 3557105701) (lf 918844288368394372) (lf 130857723322570) (lf 15033171985)) (node (lf 3288719399) (lf 7449731143) (lf 3129454) (lf 138552693194836)))) (node (node (node (node (lf 1597573) (lf 16912449648) (lf 1597573) (lf 1597573)) (lf 35737416622121) (lf 123709085556937) (lf 3293443)) (node (lf 10403111059) (lf 33539064487979) (lf 120960977551514) (lf 3260747)) (node (lf 1302559) (lf 105565935485086) (lf 876643) (lf 1187973)) (node (lf 1035920284480454790) (lf 936859236700815496) (lf 138554371817644) (lf 138549740404776))) (node (node (lf 188423) (lf 483379) (lf 12544200349672429731908) (lf 3211535)) (node (lf 1237015) (lf 68723839311931) (lf 68725718556701) (lf 3391835)) (node (lf 14966841503) (lf 141300197728433) (lf 7449927751) (lf 1089648)) (node (lf 10994520702001000833058) (lf 1053955576194228418) (lf 131407344877774) (lf 123157785346106))) (node (node (lf 1679533) (lf 103366442524836) (lf 1540279456575832086) (lf 3211559)) (node (lf 50031738724379) (lf 106115557187741) (lf 139103053717709) (lf 3285391)) (node (lf 3422871587) (lf 13624713411) (lf 925769) (lf 16643981319)) (node (lf 11611234469) (lf 14027432133) (lf 208915598770268) (lf 119860189937736))) (node (node (lf 927837191354318982) (lf 8120639529) (lf 16711885013) (lf 3424567)) (node (lf 6241361947) (lf 9298023808193998979228) (lf 1585320401323098144) (lf 3219847)) (node (lf 99517413499043) (lf 5302198343) (lf 130857655943338) (lf 917521)) (node (lf 7449468971) (lf 14966989007) (lf 25636487230) (lf 14630649946)))) (node (node (node (lf 1335443) (lf 91882494582086001678942224) (lf 6107603027) (lf 3449251)) (node (lf 46732801187861) (lf 11584834533905444192282) (lf 53332555817037) (lf 3178833)) (node (lf 2080595991) (lf 35738356260897) (lf 6913024067) (lf 12482723845)) (node (lf 26940786663461) (lf 1663051) (lf 7584211051) (lf 116560312827956))) (node (node (lf 1237127) (lf 1482805) (lf 12544200349672429617172) (lf 3391763)) (node (lf 86871553228934) (lf 68723570860077) (lf 139103322218715) (lf 3318163)) (node (lf 10625612834976808796176) (lf 9445602264933595545776) (lf 16040911015) (lf 1187975)) (node (lf 129204227498147) (lf 6241755211) (lf 811091) (lf 136351925076026))) (node (node (lf 647185) (lf 846777897163456660) (lf 5973385289) (lf 3260715)) (node (lf 10404368998033204142098) (lf 139100906021045) (lf 9298167940976811344028) (lf 3391859)) (node (lf 11208532131) (lf 5704818755) (lf 598057) (lf 11275477032)) (node (lf 12685025453) (lf 15906480325) (lf 141304224653533) (lf 136352864600136))) (node (node (lf 1187977) (lf 66524816023593) (lf 16711885001) (lf 3440955)) (node (lf 6241624093) (lf 4362592303) (lf 141302345490649) (lf 3441021)) (node (lf 810740302977712260) (lf 6912860231) (lf 8389501035) (lf 16912449553)) (node (lf 91277957943850287122169894) (lf 16040714443) (lf 141304224555201) (lf 128657893703776)))) (node (node (node (lf 1089541) (lf 797232803100295312) (lf 680003) (lf 3383707)) (node (lf 12147925139) (lf 104466222637226) (lf 68725718605909) (lf 3424597)) (node (lf 10805829783) (lf 11806208975238779568160) (lf 893027) (lf 14630469637)) (node (lf 792726454291169416) (lf 58829979607107) (lf 7449960551) (lf 128654940913716))) (node (node (lf 7379454313395251101828) (lf 33538930286613) (lf 120960776315028) (lf 3162395)) (node (lf 14563942551) (lf 68723839311925) (lf 121510733455517) (lf 3490145)) (node (lf 12953329821) (lf 9445602263833815416992) (lf 925799) (lf 12482723847)) (node (lf 129205167022243) (lf 7315529805) (lf 2040039) (lf 119859653066816))) (node (node (lf 1302673) (lf 1396146674166186006) (lf 8120901705) (lf 3260721)) (node (lf 120409073901723) (lf 106115557138589) (lf 123710025195679) (lf 3252619)) (node (lf 1351717) (lf 112713432342723) (lf 13355938164705535475786) (lf 12885426193)) (node (lf 15906349229) (lf 5436465223) (lf 140754468831420) (lf 126458065109076))) (node (node (lf 1543675923) (lf 12416622761) (lf 1558295504352788506) (lf 3375425)) (node (lf 14832345243) (lf 4362592287) (lf 141302345474209) (lf 3383707)) (node (lf 6912548903) (lf 127007486189767) (lf 7584194637) (lf 109962437656616)) (node (lf 16040468655) (lf 8781650092566125297862) (lf 141304157438144) (lf 128658296356966))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 136355146301546) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 16040452263) (lf 101553901283135817486237712) (lf 3219847)) (node (lf 82814444134824463330082835) (lf 16711688377) (lf 122060556427466) (lf 3227975)) (node (lf 14832345237) (lf 516127) (lf 9445746397716005126304) (lf 3539327)) (node (lf 127004935774371) (lf 110514274869385) (lf 139104127639757) (lf 128654135607336))) (node (node (lf 1220741) (lf 3959857203) (lf 51132995625029) (lf 3293453)) (node (lf 14295670933) (lf 1548349) (lf 68725987057741) (lf 3424599)) (node (lf 14966579355) (lf 106115557171361) (lf 565285) (lf 15436128358)) (node (lf 58827831877675) (lf 120410416439491) (lf 110620845065368920025317422) (lf 109963645616186))) (node (node (lf 1286289) (lf 11363464594523139899412) (lf 5570617367) (lf 3211553)) (node (lf 972878685320429704) (lf 95507501207548606221221916) (lf 123709890928797) (lf 3457381)) (node (lf 2617548835) (lf 6644359235) (lf 7584145449) (lf 15436144742)) (node (lf 3288703013) (lf 13758980293) (lf 17249018041) (lf 136352327729216))) (node (node (lf 1433759) (lf 8120639541) (lf 15101272277) (lf 3522869)) (node (lf 2214830107) (lf 139100905971869) (lf 53332555800609) (lf 3506553)) (node (lf 3557138469) (lf 954875284410613892) (lf 130857723322538) (lf 15033573472)) (node (lf 4228259887) (lf 12322920481182758551622) (lf 25636487230) (lf 123159932829786)))) (node (node (node (node (lf 1204359) (lf 138555109113976) (lf 1204359) (lf 1204359)) (lf 62126769446959) (lf 941365585509941392) (lf 3326211)) (node (lf 84672462880915) (lf 34638576115739) (lf 122060489179290) (lf 3342667)) (node (lf 2214846491) (lf 105015844126878) (lf 811075) (lf 11274616837)) (node (lf 1035923583082487942) (lf 972888033719779464) (lf 130307833036972) (lf 102266661453876))) (node (node (lf 319495) (lf 417827) (lf 12544200349672429731860) (lf 3244303)) (node (lf 188435) (lf 33539064504365) (lf 105180088500219139439820828) (lf 3440987)) (node (lf 1318945) (lf 141300197728417) (lf 61029808365639) (lf 16643981317)) (node (lf 10994736874783114616866) (lf 1679437) (lf 131407344877742) (lf 126456320278586))) (node (node (lf 918828892453732484) (lf 103366442524820) (lf 188021991850006) (lf 3227943)) (node (lf 50031738740763) (lf 139101174472891) (lf 139103053717661) (lf 3342703)) (node (lf 6644097059) (lf 13624729795) (lf 925737) (lf 16644104312)) (node (lf 12684992683) (lf 14832771277) (lf 208915598770236) (lf 123158724870216))) (node (node (lf 270353) (lf 35737953542185) (lf 136904298930377) (lf 3522871)) (node (lf 4093911069) (lf 1564735) (lf 1585320401323032608) (lf 3375485)) (node (lf 99517413531813) (lf 6912811079) (lf 1941613) (lf 1187952)) (node (lf 4228243495) (lf 16040730831) (lf 25636487230) (lf 136354072559706)))) (node (node (node (lf 1597587) (lf 97318524526761) (lf 5704933443) (lf 3482023)) (node (lf 10182836931262867980292) (lf 105016045559979) (lf 68725987057755) (lf 3342673)) (node (lf 4228112411) (lf 35738356228129) (lf 6913024035) (lf 12885426181)) (node (lf 3288670245) (lf 43435877294147) (lf 7584211047) (lf 119858847760436))) (node (node (lf 1368199) (lf 33538661834789) (lf 121510330671253) (lf 3178773)) (node (lf 10134659209) (lf 68723570860061) (lf 123709890977949) (lf 3375457)) (node (lf 10625756950164884652048) (lf 9445602264933595545760) (lf 131407143297191) (lf 11274616839)) (node (lf 129205167038635) (lf 7315497035) (lf 811059) (lf 138550948364346))) (node (node (lf 385055) (lf 4228325399) (lf 8120901717) (lf 3309867)) (node (lf 102815008792731) (lf 139100906021037) (lf 9298167940976811278492) (lf 3424627)) (node (lf 11476967587) (lf 5704851525) (lf 8121098281) (lf 12080021521)) (node (lf 15906250925) (lf 15906611405) (lf 141304224522429) (lf 138551887888456))) (node (node (lf 1319057) (lf 106115288703145) (lf 1794139) (lf 3522875)) (node (lf 10805813403) (lf 4362592287) (lf 141302345490593) (lf 3506557)) (node (lf 810742502000967812) (lf 98531217785703672605851654) (lf 68726792478797) (lf 98967321215016)) (node (lf 11879702699) (lf 14966972615) (lf 141303956119745) (lf 15033303136)))) (node (node (node (lf 172037) (lf 864788446912544912) (lf 679955) (lf 3178765)) (node (lf 14295408787) (lf 104466222637210) (lf 51133398294557) (lf 3490133)) (node (lf 12819112095) (lf 11806208975238511067168) (lf 811077) (lf 14630821978)) (node (lf 828755251310133384) (lf 12175328513094859710530) (lf 7449960527) (lf 12080513076))) (node (node (lf 237585) (lf 31339638464533) (lf 118761551593620) (lf 3195163)) (node (lf 12416458901) (lf 68723839311917) (lf 139103053766861) (lf 3514795)) (node (lf 15100813469) (lf 4765294659) (lf 991335) (lf 12885426183)) (node (lf 837765199746654370) (lf 7315497029) (lf 2031846) (lf 123158187999296))) (node (node (lf 1695889) (lf 1396149972701069334) (lf 53332287332425) (lf 3375413)) (node (lf 120409073868947) (lf 139101174472885) (lf 123160269373646) (lf 3375481)) (node (lf 29139809902627) (lf 117111478853827) (lf 13355938164705535475754) (lf 14227767313)) (node (lf 8707709976289488486564) (lf 7449747535) (lf 140754468700348) (lf 128657088397396))) (node (node (lf 1812111379) (lf 136901614280873) (lf 122610379350219) (lf 3522881)) (node (lf 10805813397) (lf 516155) (lf 141302345375905) (lf 3408255)) (node (lf 6912532515) (lf 1035941177416278150) (lf 68727060930637) (lf 116559507521576)) (node (lf 11745452199) (lf 1712209) (lf 141303889002688) (lf 15435956326))))) (node (node (node (node (node (lf 1204357) (lf 138554169589866) (lf 1204357) (lf 1204357)) (lf 16040583343) (lf 114912858317001) (lf 3227907)) (node (lf 10134659219) (lf 16711622825) (lf 999920078253801626) (lf 3342663)) (node (lf 14832607389) (lf 106115691405487) (lf 9445746396616225063072) (lf 1105925)) (node (lf 127005338443943) (lf 114912455614601) (lf 139104127639725) (lf 11275206696))) (node (node (lf 1351813) (lf 3557187619) (lf 46734814781461) (lf 3326221)) (node (lf 117110136348821) (lf 35738222026805) (lf 68725987057693) (lf 3490135)) (node (lf 12819095703) (lf 141300197728441) (lf 1603340847549022244) (lf 15704342533)) (node (lf 58827831894059) (lf 129207314800843) (lf 131407411994831) (lf 116560715481146))) (node (node (lf 1417373) (lf 11363464596172608667668) (lf 188022394601542) (lf 3277089)) (node (lf 972878685320413320) (lf 106115557187765) (lf 139103322218701) (lf 3391851)) (node (lf 2885984291) (lf 6644392003) (lf 8121016361) (lf 917511)) (node (lf 7315365933) (lf 14832738507) (lf 140754200232120) (lf 138551351017536))) (node (node (lf 1695903) (lf 4362543145) (lf 136903762026697) (lf 3359031)) (node (lf 1946378261) (lf 7084401006900703232156) (lf 53332555735073) (lf 3539321)) (node (lf 95119098552483) (lf 954875284611965060) (lf 1071986469458493610) (lf 15435874321)) (node (lf 7449485359) (lf 14027448523) (lf 3129406) (lf 126458467762266)))) (node (node (node (lf 1335431) (lf 62126769446957) (lf 1008921229322190992) (lf 3350935)) (node (lf 1220629) (lf 11584834534455804051498) (lf 1810525) (lf 3391821)) (node (lf 2214846487) (lf 1581121) (lf 811043) (lf 11275378728)) (node (lf 1035923583015338118) (lf 972891882211819656) (lf 138554371571884) (lf 105565196386356))) (node (node (lf 581639) (lf 417811) (lf 12544182333624451366932) (lf 3260687)) (node (lf 253975) (lf 33539064504349) (lf 123709890978005) (lf 3490139)) (node (lf 53330676293663) (lf 141300197630113) (lf 61029808365607) (lf 16644087928)) (node (lf 129204361732267) (lf 5436448843) (lf 131407344681134) (lf 128655343566906))) (node (node (lf 253969) (lf 101167217803412) (lf 1777753) (lf 3309863)) (node (lf 50031738707987) (lf 103916399665325) (lf 9298167940976811344076) (lf 3482023)) (node (lf 3422904355) (lf 111063963566275) (lf 991305) (lf 16912449543)) (node (lf 15906218155) (lf 15906513101) (lf 208915598639164) (lf 126457259802696))) (node (node (lf 401425) (lf 66524816023605) (lf 15101272265) (lf 3359035)) (node (lf 4093878293) (lf 4362592315) (lf 1585320401054597152) (lf 3391869)) (node (lf 6641602578041397330052) (lf 5302181955) (lf 7584194667) (lf 16643981329)) (node (lf 7449468967) (lf 13893198023) (lf 141304224751841) (lf 138553095848026)))) (node (node (node (lf 1597603) (lf 106114751783081) (lf 5704933395) (lf 3514795)) (node (lf 10182981046450943836164) (lf 105016045559963) (lf 53332555816989) (lf 3375445)) (node (lf 4228112407) (lf 35738222010401) (lf 7181459523) (lf 13422362629)) (node (lf 97318121824421) (lf 58829979623499) (lf 7584211023) (lf 123157382692916))) (node (node (lf 1630343) (lf 33538661834773) (lf 120960776315076) (lf 3227925)) (node (lf 12416376981) (lf 35738221977645) (lf 121510733455565) (lf 3408225)) (node (lf 12953329823) (lf 9445602264933595480224) (lf 15503777959) (lf 11275395112)) (node (lf 102816082649251) (lf 5436448837) (lf 679987) (lf 109964048269376))) (node (node (lf 647215) (lf 1396149973103820838) (lf 6510288969) (lf 3457327)) (node (lf 120409073885339) (lf 139100906021021) (lf 9298167940976408625308) (lf 3506547)) (node (lf 11476983971) (lf 5704884293) (lf 1925227) (lf 12482723857)) (node (lf 12684992677) (lf 8707854109071898132676) (lf 139104127525053) (lf 119860995244116))) (node (node (lf 1450129) (lf 12953526453) (lf 1558296054712647754) (lf 3277117)) (node (lf 10537361557) (lf 532543) (lf 141302345474265) (lf 3539325)) (node (lf 1368103) (lf 113812943986883) (lf 68726792478765) (lf 102265856147496)) (node (lf 11879702695) (lf 16040714439) (lf 141304157634784) (lf 136354475212896)))) (node (node (node (lf 303109) (lf 864788446912512144) (lf 6107586627) (lf 3195149)) (node (lf 117110136283283) (lf 855787295844155546) (lf 53332555767885) (lf 3539285)) (node (lf 14966595743) (lf 11806208974138999439392) (lf 811045) (lf 15033171973)) (node (lf 828759099802173576) (lf 120410282221763) (lf 7449960495) (lf 136351522422836))) (node (node (lf 368657) (lf 11363464596172608782372) (lf 120960574849172) (lf 3244315)) (node (lf 828750302433935496) (lf 68723839311901) (lf 139103053766813) (lf 3375461)) (node (lf 15101075617) (lf 5033730115) (lf 843849) (lf 14630469639)) (node (lf 1053937981860438178) (lf 7315628109) (lf 2039929) (lf 126456722931776))) (node (node (lf 1302663) (lf 1515577) (lf 66526963769429) (lf 3391797)) (node (lf 837756402579759250) (lf 139101174472877) (lf 123160269373598) (lf 3408249)) (node (lf 3557072931) (lf 117111747289283) (lf 131407546245323) (lf 14630469649)) (node (lf 1433647) (lf 5302214727) (lf 139104060407996) (lf 14227996756))) (node (node (lf 3422724115) (lf 16711622837) (lf 122610379350171) (lf 3547567)) (node (lf 12684894365) (lf 4228341807) (lf 9445746397716005191888) (lf 3441023)) (node (lf 6912598055) (lf 1035941177349128326) (lf 68727060930605) (lf 119858042454056)) (node (lf 12819226795) (lf 62128917192783) (lf 3162371) (lf 136354877866086))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x203e3f084510fed 0x203c22a84590fb1 0x14f42a487fc901f 0x1ffc29d88089023) (w 0x1e3a408c8111027 0x1f3240ac26504d2 0x1fd240bc45908b6 0x9a43e148198a92)) (q (w 0x207630986f29037 0x18ac02c481f8b96 0x180c375862a9043 0x5fc411c00500b2) (w 0xe941a7417f82fa 0x1732412c377074b 0x20a62bc88278576 0x132415c2fd0bc9))) (q (q (w 0x199a416c5870b0a 0x1ba430e46678df6 0x20be00280430bfe 0x12418c3a90ad1) (w 0x181430f45ff8bfe 0x20d631588338086 0x13241bc20302b1 0x15942b581db0792)) (q (w 0x20ee16b882c9073 0x1a5a41ec4bd0099 0x14ec3f8483f8c36 0xdb43e648418fea) (w 0x211641f86a09087 0x1222423c17b04ad 0x4ac244484981ba 0x23c216484b853a)))) (q (q (q (w 0x2bc056817e909b 0x21461e485d8909f 0x132429c3c90915 0x157242ac3c9039e) (w 0x15aa42bc50b0ade 0x143400248598376 0x2142302c6050c06 0xb640264851878e)) (q (w 0x41c1e8804c90b7 0x217621d843d049a 0x217e11282b1047d 0x176a329c6cb0ca5) (w 0x104c217486185ba 0x1a1636d868490c7 0x1b8c37f48658c5a 0x90a434c6a510cf))) (q (q (w 0x19ba435c01f003a 0x21b6147866f8c36 0x1be2326c6db0c99 0x21c636e886f8df6) (w 0x1a72439c6f10d31 0x21c42e046178c2e 0x21d616f804c8d3b 0x184630886df0b81)) (q (w 0x197a332c6190cc9 0x199c32e46118c22 0x8400e886290ef 0x21e637886ee90c7) (w 0x1be42f1487b8dbe 0x21f6121865d0c36 0x173a43fc4a10865 0x104421748818556))))) (q (q (q (q (w 0x179a441c021003a 0x178a442c61b0df2 0xf8c2f148878b2e 0x21c42f34889888e) (w 0x1972446c5c11117 0x1bac31e488f910a 0x2246095830a8c7b 0x1b8231dc6e90c75)) (q (w 0xd8421b48938c26 0x179244bc4c1112b 0x1bc4360486790ce 0x197e378865e8d83) (w 0x13bc1eec3dd0bc5 0x226e21887189133 0x1ae241fc83f0df1 0x80c03546138c26))) (q (q (w 0x227e43786b4913b 0x1a6a450c8830e31 0x207433048a3903a 0x178a452c5cf103b) (w 0xb742ee45a18b42 0x22a616985de914f 0x149a455c5790b95 0x198c2d986150d8a)) (q (w 0x15b43888247085e 0x17742ec82a505ba 0x10cc24784a10e62 0x10ce010801f003a) (w 0x185634c86f10d6d 0x183e02c860f0c61 0x21fa318c2c70495 0xa42331c021003a)))) (q (q (q (w 0x15e42e646998556 0x21fe0eb824e8d8b 0x6c052885d049a 0xfbc1bf47098e12) (w 0x12141c783910696 0x1c6c06284f509fa 0x1cc401c84f58936 0x1ca42a285ef0e1a)) (q (w 0x10c438b871f091e 0x1c2438c845308a2 0x8400e85bb0e46 0x113c13f80ab0e0e) (w 0x1be430d86970886 0x171a42ec2f70bce 0x2174456c44f04fe 0x220c41f85e690bb))) (q (q (w 0x22c623588af8e32 0xbdc4588709115d 0x217642e88af84fe 0x113c22887090e31) (w 0x1c542fa871f04fe 0x184c27448b190ba 0x220c25084030d36 0x11ac23987190e2e)) (q (w 0x220c41f85e28c27 0x1c2439187190b2a 0x184c41fc27f0b76 0x1c7c39887291162) (w 0x217438a85f50be2 0x22c637d86a08c27 0x10cc459c845088d 0x1c5c38f836d0822)))))) (q (q (q (q (q (w 0x11cc23887230e32 0x22b42e385bb08d6 0x9fc42e87150c26 0x184e37186a48867) (w 0x179c352c869088d 0xbdc2f3485d86da 0x88c2ca887c915b 0x7c00e85bb0e46)) (q (w 0x1cb421987110e52 0x113c23588a08867 0x13ec27a843090fb 0x186c06287310d2e) (w 0x1c7c37c80390bde 0x114438688ad0e2e 0x74457826708a6 0x97c05587070042))) (q (q (w 0x114441f44318822 0x1c542fa871f0e52 0x170c38487190862 0x97c39687110b76) (w 0x21bc37644318866 0x63a27dc5cb09eb 0x6840cf815503fa 0x314191832f0536)) (q (w 0x1c4c2a187170072 0x197412282a50562 0x1ca42f386f90c36 0x1c3438a85f10e62) (w 0x88c12a826304c2 0x10c42dd85c30e46 0x2ac383801f003a 0x7e219825f0e5a)))) (q (q (q (w 0x10c630d86a1088d 0x1c5c34b841106da 0x11ac239887d0e32 0x16ec2e38723089e) (w 0x1cb4219801f04be 0x10ce17b85e4803f 0x179a37cc8730dbd 0x9a42e0470785fa)) (q (w 0x1c5e22a88828e13 0x31241fc2dd0499 0x20f243ec281027e 0x15043bd483d897e) (w 0x154c3c148a18a7e 0x1e1a450c8a10f9e 0x20f2457c7d10aa6 0x22d62ec85db05be))) (q (q (w 0x22bc2a5854d0ef5 0x22be1e883648ef7 0xd9243ac2e110e9 0x17a245bc34b078a) (w 0xaec2e745e985e2 0x22ee2a4876c9173 0x111a45ec5730b95 0x18042ff48bf86da)) (q (w 0x180640f86e08bff 0x96230ec61d0085 0x20d402c46e18446 0x180e3758602903f) (w 0x19aa41ac0050c96 0x1732433c25710ce 0x106c2ff48c18ae6 0xcdc16687589187))))) (q (q (q (q (w 0x17423acc2ed05fa 0x1044250842d1146 0x14ec2dd87688ba3 0x186630c867c8ed3) (w 0x177233ec8bb0ee1 0x104421648bb8966 0x1da63b4876c918b 0x178a3b6c2ed0bcd)) (q (w 0x104421548c78b26 0x232e152823e9193 0x1b72466c3550855 0x1ad427548cf9162) (w 0x231230dc6a10c36 0xa942e746a19166 0x111c422842a9167 0x2116208836d06aa))) (q (q (w 0x234635186f10da5 0x234e38186170855 0x1bfc335c6e30cd5 0xbdc456825711ab) (w 0x236620184e891af 0x219402c48db88ba 0xc4e18984ea90cb 0x8fa46ec0c908f1)) (q (w 0x58c11f48df8446 0x238e43c86b691c3 0x178a472c4eb0b9e 0x23a62e588e789ea) (w 0x158a475c4f50b9d 0x16542f148ed8b62 0x23c645886b491df 0x172a479c2b10b9d)))) (q (q (q (w 0x1af435d48f58ae2 0x23de44f84ea8d77 0x95a316c62d00b1 0x10aa427c259109e) (w 0x115c46c46f98df2 0x1dc03a875891b3 0x23e643885e28eb3 0xcc233ec7690cf9)) (q (w 0x19fc33648fb8502 0x1af438185e28cdb 0x1b8c36148fd8d4e 0x1a6e371869a8d87) (w 0x23fe2e588a30855 0x8fa480c57906aa 0xa421f4903844a 0x23442234905804a))) (q (q (w 0xd2c1d548d18b72 0x18a637486288757 0x1fea483c0f90915 0xb9a484c5090a16) (w 0x104c466490b83a6 0x1eac3d488cd88ba 0x10f23d2c7a70f4a 0x2272486c0250052)) (q (w 0x1b4c2dc489d806a 0x8ac17782568da7 0xaac3e0490f84ce 0x114446449118f5e) (w 0x12402582e69227 0x13bc1ed8446922b 0x131c264804c922f 0x1334265804c9233))))))) (q (q (q (q (q (q (w 0x84417883189237 0x24763c087f50f56 0x13aa48fc3050bcd 0x1ae425385cf01da) (w 0x214402649218de6 0x122424281db01f2 0x249625c85dd1247 0x249e02480470b19)) (q (w 0x24a611582fd0521 0x162a341c6e90d05 0x20e22c4c5890096 0x3e6151829b01f2) (w 0x1f5a2c5c53d0fb5 0x15e43ef492b8832 0x24be29d87de925b 0xa6a2c5c58b0fc1))) (q (q (w 0x166c2f149318376 0x24d60ad81a09267 0x173249bc40b0a01 0x172a49cc6f10dde) (w 0x11cc062493b892a 0xe405f493d8072 0x25060aa8174927f 0x176a4a1c4730b8d)) (q (w 0xa9414d4945859a 0x25260dc829a928f 0x23d2301c6030009 0x1a8a4a5c8c709ea) (w 0x12543eb494d90f2 0x25462b885cc929f 0x1bbe37886ef0d89 0x18924a9c419088d)))) (q (q (q (w 0x95a312c0430d66 0x10a0f7c1f103de 0x172c16182c1094a 0xb0c2e749558b9a) (w 0x73c0df4957894e 0x18a6314805892b3 0xa724adc1b50535 0x15243f0495d824a)) (q (w 0x24e436f495f8b76 0x258601c819e9273 0x25542bb85750085 0x16431586eb0c3e) (w 0x1f6a2bbc9570b3a 0x187e3ef853b0b76 0x162a315c6f10d8d 0x15243ef458b8c3e))) (q (q (w 0x198637186608c3f 0x162a363c5610915 0x178a4aac7df12be 0xe4063469d8d3a) (w 0x24e649c85c092bf 0xfea364c6cf0d91 0x4fc2824963874e 0x25962a187c88a0b)) (q (w 0x8724b3c0390189 0x5b40df41c98392 0xa445b496982d2 0xeae1e283aa916f) (w 0x5ca0b7c02702dd 0x9c0b84173804e 0x5d6013817482e3 0xd8a1b3c02906cd))))) (q (q (q (q (w 0xa41b243638052 0x63e01a818e86cb 0x5020c5c0350315 0x1dc10e414180ea) (w 0x2ce01980b2843b 0x8820c6c0350319 0x1dc10f422180ee 0x86e03b821a843f)) (q (w 0x1032012c0250151 0x1e420740a980f2 0xc6018803a80f3 0xdfa01dc03706f9) (w 0xa4457437d806e 0x72603b81c88053 0x25021bfc5f11289 0x7404a440d8396))) (q (q (w 0x10160388404812b 0xdd21acc02106b1 0xb40c04375805e 0x25e00e80968303) (w 0x4ca09ac06d0269 0x1bc109413380da 0x84e143893c80df 0x5fa207c2871285)) (q (w 0xf54026417f805a 0x181e3038004915f 0x12304c6090009 0x1834002460b8c16) (w 0x18363118042800b 0x10a310c6210085 0x18bc02c40438c4e 0x216319808480b3)))) (q (q (q (w 0xf020f9c65703e5 0x1a441f243c18d1e 0x188e36885b887cb 0x16e2313c6d50b71) (w 0x1b642dc462f8dae 0x7ce36781f28b73 0x1aba319c6bd0d4d 0x1af41f246578d7a)) (q (w 0x19d633f867487cb 0x188a33fc6fb0d51 0x1bc433846238df6 0x1a3e37886aa8ce3) (w 0xf02042c6f10109 0x1bc436943c18de2 0x189e37186268d23 0x1942324c6e90c91))) (q (q (w 0x1bac34446518dd2 0x18de36d86368d13 0x196a303c6db0c0d 0x1b2c345465b8d96) (w 0x182636586088d17 0x162306c6cb0c19 0x1acc30540598d96 0x1633c80048c17)) (q (w 0x62021c6790085 0x18c00c40338066 0xd601a801880c7 0x6201bc0370031) (w 0x18400c405f80be 0x19e6399801880c3 0x62353c7370031 0x1d3400c46a98e8a)))))) (q (q (q (q (q (w 0x663a480188d57 0x1aa006c00d00d5 0x44035400f801e 0x8e01180308023) (w 0x1032018c1f50391 0x1c2c33c4027804e 0x72638786a680d7 0x1aaa0fac7250d51)) (q (w 0x1cac00c440d8e5e 0x19e622988448033 0x5ba2e8c4510ba1 0x73c2b5416f8396) (w 0xea41a746a78ac6 0xbbc13383188d53 0x89413688e08d57 0x9340eb81708d5f))) (q (q (w 0x1af604f86b3849e 0x217a365c53b0f05 0x5540b746cf82c6 0x158c353858e82df) (w 0x1b3c40e85cc8da3 0x1af2369c2b10af2 0xd7c36846bd8026 0x1cc01146d58696)) (q (w 0x18c02f84e08047 0x137c03384dc80e7 0x137e03284e089bb 0x200a36bc3f90b62) (w 0x1e8a2b9c5790ae6 0x16c27046d9915a 0x49406f405b80ba 0x1b6638386d880bb)))) (q (q (q (w 0x1b6e1fa83f1069d 0x562371c7070f65 0x932374c201040a 0x1e02375c0a705b6) (w 0x1bc62e0855108b2 0x1f0a37dc1bb01f1 0x1cce3bc870b8a9a 0xfae1f583f5071d)) (q (w 0x1aba39bc22b04ad 0x9943ba46af854e 0x224c378874584d6 0x1e3a3a4c7070dfe) (w 0x1dd23a6c77904e2 0x9be3a6827304de 0x13ac44c849f103d 0x1d3620c844884e7))) (q (q (w 0x1dda422c63d1041 0x223c35747778aa2 0x190c099489985e2 0x1f407385ff019a) (w 0x1434287847909d6 0x24f6156882e91c3 0x23123a4c7490eed 0x189c34786bb11c2)) (q (w 0x1bfc37e87030d36 0x104c11288990dc6 0x1fb43d9879f0922 0x1cb43fb87890e96) (w 0x1b8e40787490fc2 0x1f6a3a4c5090d21 0xd5c21547778a12 0x17fc30e849f11c3))))) (q (q (q (q (w 0x143c0498091055a 0x1a4412189030a1a 0x250611288730cbe 0x25044a1c6fd0e0d) (w 0x11443af873f0e36 0x1dfc131841102c6 0x1434349458fca 0xbc1ef896b86ea)) (q (w 0xe74345864692db 0x13a427583d90266 0x25b422388b10d6a 0xd5c0498091019a) (w 0x1434287850b06aa 0x1abc23c84770a12 0x1a44431842b118a 0x894439865f0d1e))) (q (q (w 0x191a4b7c4910826 0x25ce09989718c1a 0x240c06583af055a 0x199423c84770d5e) (w 0x89431385b90d5a 0x25d603881630826 0x23141aa809112d5 0x1434284802f0856)) (q (w 0xebc49e496b8a1e 0x11dc48180cb019e 0x1a7c33f866508f2 0x1434287896b0d2e) (w 0xbc0b1841312ea 0x43c131807107b6 0x112427484eb003e 0x25bc35186b7088e)))) (q (q (q (w 0x1fc234fc4130922 0x1a44284893d8b76 0x16fc34f8943044a 0x1a4437e469f8826) (w 0x14244bac70712df 0x11442dd87f112ef 0x1a7e209869f044a 0x14244bcc5bb0f05)) (q (w 0x25f64a1869112f7 0x8944a284130d3e 0x1774170882c8d3f 0x154c4b649458bb2) (w 0x16ec4bb87da92ff 0x89434f87d70832 0x1424287896c8d3f 0x8c42a0896c9303))) (q (q (w 0x180a4c1c9810d22 0xf8441086910a1e 0x179c2f182ff051a 0x260c22386330e06) (w 0xd541a980cd019e 0x1a3c215847908ee 0x104c228894310e6 0x1ce43aa87950922)) (q (w 0x1e4c3ba87970e22 0xd4c1ba428d8d3e 0x12443d2842b0702 0x1e9c3d484130f56) (w 0x20407280d08d3f 0x16542024739821e 0x10ac34f838106ae 0x11e4356869b0f4a)))))))) (q (q (q (q (q (q (q (w 0x1a1c34a86410e72 0x43c0f8860f00b2 0x13ac2f385e307b6 0x1bf4223844909d2) (w 0x1d5c39d86a30d6e 0x11443d484130922 0x18fa343c7a70f56 0x344113869f8c0e)) (q (w 0x11244c081130d22 0x21140684943888e 0x4441f081f11307 0x1ad42f385e309d6) (w 0x250c31988b10e06 0xe041a980930122 0x10ac462847908ee 0x1a1c439868f0f4a))) (q (q (w 0x1ea4248841308a2 0x1c4c39d87570f1a 0x1b8c14687ab0f4e 0x1dfc2a887ec851b) (w 0x1b8e11286908d0f 0x1c4e3be85510fc1 0x1e7a39dc5510f05 0x11da3abc7750aa2)) (q (w 0x1e9634784791286 0x1ea641688750bb5 0x250e4a284cd0996 0x250c3f9850b12e9) (w 0x1e5c44c82250f7a 0x1fe439087650f02 0x1c403684ee930b 0xf8c432837480e3)))) (q (q (q (w 0x219601782ff0bc6 0x20024c3c9431211 0x1ec04b49898b76 0x124c30e82ad048a) (w 0x4ca4c5c225092e 0x262c23c84eb0196 0x16431486390c8e 0xbc17f85e307c6)) (q (w 0x18824c5c11700e2 0x25c156898d8c6e 0x98c05689030486 0x58c11284970926) (w 0x240a4c7c5bf003e 0x19842ee82a504c6 0x26240b185e70dfe 0x11224c8c48f0a12))) (q (q (w 0x19743198071131e 0x2644311862f0d6a 0x18ce11284190846 0x11dc00f80cf12fd) (w 0x1a3c223844908f2 0x106437f86fd0c26 0x1ad6287850d0a12 0x189a4bfc6fd0bcd)) (q (w 0x18cc2f386ff0d6a 0x89420c85bf05fa 0x1ad646387868c67 0x1064112863312f9) (w 0x263e2a6879c8c67 0x264637f822b0c4d 0x1dd24c9c2fd0bce 0x2614319898f931e))))) (q (q (q (q (w 0x24344c346338832 0x1efa3b4c7690b76 0x14243b4890d8b76 0x226438386ff0c4e) (w 0xa142e34769844a 0x8943b4897c930b 0x264a3b4c44f0832 0x16ec3cc897d8a12)) (q (w 0x20023b4c4190ed2 0x1e8411285bb12ee 0x18ce20c86330ed2 0x1da604b86090c71) (w 0x240c1218179055e 0x107417e826304ae 0x198433586270836 0x1fa428587070dfe))) (q (q (w 0x58c11287bb1286 0x1d843ca87ef1132 0x1c6c39f871d0efe 0x1a420bcc4230c66) (w 0x1b7c3f986338a16 0x9c43de86f11286 0x1f943fb88990832 0x89439087650f02)) (q (w 0x111c4c584488e43 0x1a3c39fc8b10d76 0x1b7c36e86e50cbe 0x201439382710de2) (w 0x154c43247278bce 0x1a8c35b844700e2 0xc0428685090b66 0x1cfc37245538bce)))) (q (q (q (w 0x1cbc13886f10dba 0x232a00dc5e70036 0x1dc3b8833704e2 0x1a3c00d894300ea) (w 0x108c39385530cbe 0x58c28585b3044a 0x6e2f382ed1132 0x1cbc3b889431009)) (q (w 0x1bc4438801a80eb 0x142c03a827108b2 0x11244c585e68037 0x22c443786bb088e) (w 0x1b74372865f0d1e 0x116437880778dbe 0x6c3e2871504e2 0x16cc21181631132))) (q (q (w 0x1bc4178888a8037 0x1e144a1826f0ef2 0x6c3a9870f0f12 0x22643dd401b8a16) (w 0x1dfc3b087e91286 0x1c84285801b0e3a 0x154e13886f08037 0x1a1c112841912e9)) (q (w 0x1da00dc7570036 0x11642a981631132 0x2034398878b0832 0x6c3f787f90f42) (w 0xa24146842302f2 0x1de37e85e28037 0x5e6288859b0d22 0x18fa146c2fd04b1)))))) (q (q (q (q (q (w 0x43406980970c6e 0xa4418d80e500fa 0x9b418c40e58482 0x235439b45538422) (w 0x1c1c17e826302f6 0x114422b87c88d0f 0x1f6422987cc8de3 0x10c436e46f18de2)) (q (w 0xab40b0823e8863 0xab620f869082c3 0x1d0c40f471d8a2e 0x108430347218ece) (w 0xebc1ec839c8843 0x1914346813309da 0x142c2878603000a 0x33c06683471132))) (q (q (w 0x1623c84770196 0x3363f3853b0fd5 0x12276c8770d5d 0x1c0c313868f0d76) (w 0x582002c6ff0dfa 0x127c4194161844a 0x58c4a046038946 0x19d633a87048d5f)) (q (w 0x241a393c5931055 0xf4c1b1804d0696 0x241421d843f08ce 0x17239fc1db0972) (w 0x2144245805d8112 0x249439f8103009a 0x17742ec81db120a 0x19d4148473f8972)))) (q (q (q (w 0x12243ac80c90bce 0xa24022805b05ce 0x17742ec81db054a 0xfc41d540458972) (w 0xa24022873e80b7 0x20b42ed4045844a 0x12f425f87a88ceb 0x15343ef4759928a)) (q (w 0x177449185d88ec3 0x1143b0877c8ecb 0x16ec3438800808b 0xa9c07247618f16) (w 0x1bfc330822505e2 0x1c1430c86fd0ce2 0x6c022876081cb 0x23c227843a808b))) (q (q (w 0x198444982410b82 0x250c35a87848ec3 0x1d4c2f382f10ef2 0x10fa35ac4b9120a) (w 0x21441e9848b00ba 0x9bc02ec2e110ea 0x1d9435a86ff0ec2 0x89414487530f12)) (q (w 0x177415285d9120a 0x58c481426f8972 0x177415286ff0cc2 0x231c40446b58972) (w 0xbc4399855100ea 0x9bc35a826f0bce 0x9c42a6880880eb 0x1d6389826f00ea))))) (q (q (q (q (w 0x9be3c585511019 0x9c612080e70521 0x1ad6008800d0069 0x6c022807504dd) (w 0x34c0f08844808b 0xa3c120831900fa 0x89417882a70522 0x1bf433886ff0cc2)) (q (w 0x90203ac7050c32 0x89415781e18126 0xabe3ac878484df 0xe542bd84010781) (w 0x18341a9806f093e 0x18fc32086070cb6 0x15c03e814701a6 0xa4414789030482))) (q (q (w 0xbc415380750632 0x186437e8671044a 0x1bfc330826f0e0a 0x1e1c29d897880af) (w 0xa9c097831a80eb 0xf062088448872b 0x1d4c3c38593055d 0x59402b42af8e1e)) (q (w 0x1d4423a8903072a 0xa9c17887350e1a 0x1c1430c86ff0cc2 0xbc42f3826100af) (w 0x145c313457b8ef2 0x16ec3fe4415882a 0x1c4e2dd87248cb7 0x153432dc5410cb5)))) (q (q (q (w 0x1cce2ca87be8e4b 0x1d236cc2890db1 0x15c2f340758e4a 0x6b202bc77905e2) (w 0x19043038653082a 0x65448146538c7e 0x186417882a70632 0x65637f86610e0a)) (q (w 0x6543e2845f0b81 0x13a20cac6ff1126 0x18a4301872587ba 0x9cc09986430c8a) (w 0x197c35d826f02c2 0x117c2e086df0dca 0x1f143ad873d0e2a 0x179c18082ff05e2))) (q (q (w 0x15e03a8057032a 0x656157845f0d39 0x109c293856d1169 0x6543c442738b66) (w 0x1abc1398242832b 0x1bfc37e86c30cc2 0x1dc4397872d044a 0x58c2f3876f0e96)) (q (w 0x2012139c423101e 0xbf413942af8a16 0x1d402b81950aa2 0x1e1a0cac26300af) (w 0x1d143c442738a92 0x6c03a8057032a 0x1abc37e401b808a 0x104417e80578bce))))))) (q (q (q (q (q (q (w 0x1cc43b9874f08a2 0x15e2288056832b 0x1e2c13181950f15 0x109e0ab81bc832b) (w 0x6e022801b0329 0x6c3c0854d0fe9 0x11628786048037 0x6562a085bb0f31)) (q (w 0x117e3ce85950f31 0x17642ee805d0ec9 0x6c4c7405d8972 0x180e33086ce8037) (w 0x1a942d046058de6 0x1a961f184468b43 0x1abe20b80910859 0x9bc120809101a5))) (q (q (w 0x22143764731844a 0x12843b0c8f30e9f 0x70c436865c8ee3 0x18ec30e477382c2) (w 0xa4425487310f53 0x19c4137816111e6 0x1bfc37e866110f2 0x189432a81ac84df)) (q (w 0x12ac2ac81510386 0x23cc2e6828f0952 0x1bf431388790ce2 0x1fa620885e70dfe) (w 0x1d8c38f82250562 0xa3c3018672908b 0x7ae11282b103d6 0xac40f5826f0bc9)))) (q (q (q (w 0x98c3b1871f044a 0x7ae3c08475108a 0x1d8c0f580550fd1 0xac417e87710e3e) (w 0x34a02ac2250036 0x904306807d0c82 0x11220f5c22502c2 0x6b2137c41d0102)) (q (w 0x25cc27745598ab2 0xf7639283dd094a 0x58c122808f0875 0x20cc1ee882082c7) (w 0x1dc64c6809687bb 0x7aa3b9c2250ee5 0x23cc1488113094a 0x19ac43c867104b2))) (q (q (w 0x179c37f86fd0cc2 0x1c6423a82250562 0x19bc13841eb8eba 0x255c37986ed0cc2) (w 0x89415881eb04e3 0xac413841eb84c6 0x1c43b84271844a 0x23c03e843b089e)) (q (w 0x1aec43582410522 0x1bf438186610ce2 0x12943b985e70dfe 0xac447985cd091e) (w 0x7ac3028271044a 0x9c6007840c83d7 0x9120f5c26303d5 0x19be03e86058a46))))) (q (q (q (q (w 0x181633780970c09 0x1812337c00f0391 0x12940e186210c6e 0x255c2e68291051e) (w 0x198443c867111e6 0x1c342f386ff0dfa 0xac417e81eb0ea2 0x7ae02a82250036)) (q (w 0x12b6256860d0d61 0xa4412086610ce5 0x1dcc25680eb01e2 0xac447985cd077e) (w 0x1d8c38f874f044a 0x7ac3c082fd04c6 0x15602a84750036 0x34e089808101a5))) (q (q (w 0x31a0f5c4950ec1 0x223c36746058202 0x7aa358c01b05fa 0x1e043bf81eb85fa) (w 0x15400d86b10d9f 0x1d46250894e8d63 0x6c36782630d61 0x43c099405580aa)) (q (w 0x13ac1de860d0c8e 0x184c35d89130892 0x179c37f87030d36 0xbf43aa87110822) (w 0xad415988810b96 0x1e5c22884a10b9e 0x1732358c2fd0e9e 0xeec40f46cf8b06)))) (q (q (q (w 0x172c27487250566 0x179c17f83010b9e 0x1d3e02a875685ff 0x25c2146c22b0519) (w 0x13ac27481330776 0xeec22187488777 0x1e640bd825d015e 0x1c442dd822b05fa)) (q (w 0x220415982b50eaa 0xeee43c85cf0b96 0x9643c780d30d31 0x171c115825f050a) (w 0x1d54388861d0c76 0x18ee17e84a7094a 0xacc2e681c3051d 0x1a64235863a8d33))) (q (q (w 0x1aec1dd822b05fa 0x1c0c33588790ce2 0x1d3c38386ff0dfa 0x1e4c3cb877508ea) (w 0x18ee02a801b0d62 0x1c0c33586bb0775 0x1d5c38386ff0dfa 0x1e5c31d8795092a)) (q (w 0x6e00d80550eea 0x15627783b909d5 0xee609980590c8d 0x11ea1ddc1250915) (w 0x11e231dc4790766 0x154413946478196 0x20242a687888d63 0x1d3e13680e48e23)))))) (q (q (q (q (q (w 0x191a358c6b10e21 0xeec2424497892e 0x191e15282408777 0x11d4211874f0bcd) (w 0x6c35885f10e16 0x5ec4c4470b85fa 0x1bfc335826304ae 0x89417e870b0bce)) (q (w 0xfa403c470b8d62 0x1c4617885e687d3 0x6c35885f10db1 0x17fc38e81ac8e9f) (w 0x6b604b86350ca2 0x4c4105807d02ba 0x240c148828f02c2 0x9b418d83190482))) (q (q (w 0x1ca43e182f1054e 0x19c411287eb0e8e 0x17c4343890c8ca3 0xbc415385528e3b) (w 0x1864328871d0aa7 0x1bfc37e87050cc2 0x1ac400d85f10e9e 0x151440046518846)) (q (w 0x194438ec80b0b76 0x1cc2328c6b10e16 0x82c03e815d0ca6 0x240c148828f02c2) (w 0x9b41ca83190482 0x1ca43e182f1054e 0x198411287df0e8e 0x5861a2837482bb)))) (q (q (q (w 0x1d6c38a841100ad 0x1ee417e82630e7a 0x19c430c815d0aa6 0x1b6437f86fd0e0a) (w 0x22643e1405788ea 0x124400286d882bb 0x1eec38a873d0826 0x19ea002c2250f72)) (q (w 0x84418c820b910a 0x1417882a704da 0x162f8805702ba 0x1c7202bc411088d) (w 0x1ac400d8651000a 0x11d413080e4800b 0x7040d640e58846 0x240c12081e90292))) (q (q (w 0x32c147826111ae 0xbc43388291019e 0x3943bf8225054e 0x179c37f86fd0cc2) (w 0x1de417887350e1a 0x6c358878b0be2 0x189a072c423000a 0x15ec3bf841312f6)) (q (w 0xbc411285e70dfe 0x3943be85f10ef2 0x1ac400d80050f16 0x8942358162800b) (w 0x198443c88f3091e 0xac438386ff0dfa 0x13a2072c6b1000a 0x111a0aec8f311c6))))) (q (q (q (q (w 0x128449641638836 0x9020d6c8f30b9a 0x21e40d641c1903a 0xbf415885e70dfa) (w 0x1bf2072c00501ca 0x1e1c2f382b10dde 0x39400281ad85fa 0x3964378706800b)) (q (w 0xa9c136820b1239 0xa242f887bd05e2 0xac4362420b8f02 0xe56330824084db) (w 0x15622bdc2630da5 0x15ec3fa455982a2 0x1ac410587f90f02 0x10ea002c0050036))) (q (q (w 0x123c21d401b8972 0x15ee00287568417 0xd2e1a583c506c5 0x1e62328c54d0ee9) (w 0x6543ba46538a76 0x2022002c0050af6 0x106431941958aa2 0x18ce02186948af7)) (q (w 0x112a34ac5110d21 0x2462225c02f0056 0xb7e4a2867505be 0x1792362c4c30875) (w 0x132416f46d38b32 0x1a1c3fe42df928a 0x1326358854d0b76 0xb9a343c4af0875)))) (q (q (q (w 0x1cfc3bf46d983b6 0x5e420884190efa 0xb7c3c285bb0f06 0xa242f7870f0ea6) (w 0x60446b46ef844a 0x4d428486430c92 0x1b143be84110c4e 0x39c0a3810d041a)) (q (w 0x240c18d8319011e 0x1bfc33084e30482 0xa4414787050c32 0x8942f386fd0ce2) (w 0x1bbc3bc82a705e2 0x1bbc3bc82610f0e 0x4fc281410d88e2 0x1324086878a8c93))) (q (q (w 0x11da086c0050d62 0x180a264c6ed0cfe 0xbf42f386ff04c6 0x12b607584ac8c07) (w 0xf02301c6030219 0x180c0d6467f88aa 0x104c23c410d821a 0x3c0088032835b)) (q (w 0x1bae375885a8ddf 0x1c2e28782270d21 0x189a367c2c10d9d 0x2562386c50f044e) (w 0x1c3e14e82a103fe 0x1c7614e81cd0545 0x19a2398c1cf0541 0xd241be47358d22))))))))) (q (q (q (q (q (q (q (q (w 0xb5c1e9804c8e9f 0x12e42ee85d905aa 0xf4c2ec47538e7e 0xb5416b891b009a) (w 0xb8c172804c8eab 0xdc41b988228eaf 0x1dc6052824c8ec3 0x764457477384fe)) (q (w 0x92c2ed85dd0142 0xfc42454775849a 0x1e1631186ec8eff 0xfa61c683e90721) (w 0x104445f88f111b5 0x30c08d81408fd3 0x14ec0fa481d818e 0x84610886aa908b))) (q (q (w 0x17fa355c8450031 0x10aa422c50d0a1e 0x172c43986910a42 0xbdc12b452190f2) (w 0x216e0dc856490a3 0x7be18181ef0bc9 0xc62432c2170411 0x179a076c31d01da)) (q (w 0x14ec00c43018602 0x21c631186dc90db 0xb1630686770589 0x103433bc5490031) (w 0x2216057844890ef 0x223e23885f51309 0x22662e080e50db9 0x172a072c0e50cb9)))) (q (q (q (w 0x142446848af8952 0x235622a85c09197 0x11e417680c90539 0x147c12148e38bce) (w 0x10bc29282429207 0x18bc2dc86170cca 0x2400386768a4b 0x167431440078016)) (q (w 0x1c4c29d872a8013 0x238a003c0070e5e 0x1c22005c5cf054a 0x2ca2cec8b910f6) (w 0x164c2f2411b8236 0xdae1b584468ccb 0x9620f0c2b903c1 0x88c13082f5015e))) (q (q (w 0x64c15d831885eb 0x19ac30c823f04ae 0x98437f87050cc2 0x64e15d82f70446) (w 0xc62389c2070615 0x71615b823f038a 0x22b215bc8350301 0x126c216472b8dfe)) (q (w 0x126c2e7472f8826 0x1ee03d882e906b 0x105e11784170d21 0x8fa0f1c1e30631) (w 0x78a18cc14b028a 0x4442f341e383da 0x7b61fc85628223 0xbec40f482f890a))))) (q (q (q (q (w 0x24162c8856490f7 0x216a483c36d12a5 0x89c121485b8b52 0x17cc16f422782be) (w 0x41412642df800e 0x10342aa81c8921b 0x17720e4c27904ea 0xcea2aac2dd0202)) (q (w 0x6416e85550392 0x660e480188aab 0xf542c681d90495 0x1ac2aa86750bb6) (w 0x177400382dd0032 0x1ac3ba401985ba 0xf542c6406b800e 0x1ae16e806a8393))) (q (q (w 0x9d410d81d50bb5 0xb74030801900d6 0x17c443b4019800e 0x72c0de40198032) (w 0x30623480c080d7 0x20ea2aac3d306c5 0x1c4164775800e 0x20e60038838905b)) (q (w 0x2152026c0070099 0x1c41e483b800e 0x21560038874907b 0x246207cc00701f1) (w 0x1c48d4875800e 0xde00380369233 0x18a01ac0070069 0x1c0194063800e)))) (q (q (q (w 0x17e003805e8067 0x182039c00700e5 0x1c37d4061800e 0x246e00389448df7) (w 0x1ad202ec00700b9 0x1c45a46b5800e 0x1d660038758916b 0x250a3b2c0070ec9)) (q (w 0x1c33a491d800e 0x1bbe00386ee8ceb 0x1baa3abc0070ead 0x1c3aa46eb800e) (w 0x1e00387528eab 0x207a0b1c33d02c5 0x128c275420f841e 0x127c274433d8262))) (q (q (w 0x98412b44018802 0x88c46547538446 0xe7434586409197 0xcf430a88c48d17) (w 0x1222491c4510126 0xb942ee477f8efe 0x3ac4c14925905a 0x3ae23d8477022a)) (q (w 0x11406882310d21 0x18b441086410c0e 0x1f407381f100b2 0x6b42f383e1022a) (w 0x108202cc68f08ee 0x41c0264115883e 0x195c381423187aa 0x41c0e6804c87c3)))))) (q (q (q (q (q (w 0x15a220fc29d0546 0x3e2210c2a10906 0x11ee2af81d9106e 0x178c22383e306e9) (w 0x24b60ed804c906f 0xb4616782d10099 0x40c49649418496 0x15a2496c24f0496)) (q (w 0x15bc2ad49438376 0x253e169829a928b 0xe42170c2e11059 0x66a4acc38f0e9e) (w 0x29421d419b830a 0x25ce20284ee92e3 0x31406380870165 0x1b4e18186d292eb))) (q (q (w 0x10644bbc96f0bcd 0x25ee06e848a92f3 0x101247fc57111fd 0x37415046338c66) (w 0x261e1d484849307 0x17924c4c2ab0b99 0x22222d1c2f90b46 0x83a444c8b110de)) (q (w 0x1154384420f841a 0x173a4c5c6ff1126 0x265615f898d8956 0x265e2f381170891) (w 0x6624ccc2230481 0x184c395499b831e 0x224c22c85c08e57 0x13ec456499d8dfe)))) (q (q (q (w 0x22f624a88bc933f 0x172a4d0c4510781 0x10442508447129a 0x268e25085ca929b) (w 0x1ba12dc22304b5 0x1be18d831f03ca 0x9ec23480a512bd 0xc7e052825083cb)) (q (w 0x10ea4d2c1bb0ac9 0x5540b849a788d2 0x26ae17b87529353 0x93a4d6c2b10b99) (w 0x8424d7c0a504f6 0x14b42f142118556 0x237e13088de8a5b 0x128448949b18576))) (q (q (w 0x26d617e87369367 0x1ad24dbc2cd0bb9 0x19f444e46b5801e 0x3400881f4913b) (w 0x1aa0fac67d001e 0x7f4213406b82aa 0x70e0e18558884f 0x25b22acc3471301)) (q (w 0x142c4a2496d8686 0x1c863918720928b 0x4321dcc06d0771 0xbc3b0410d8466) (w 0x1d8620c87a4805f 0x133e267804909a5 0x134e2d580690b59 0x16ae33e80f70099))))) (q (q (q (q (w 0x25aa2d6c1910c05 0x15343c146038822 0x1ad633e86b48f4b 0xe40d0496b840a) (w 0x7e60fc819e9303 0x26e63e7854b0ff9 0xe341c783cb06c9 0x1e2a4dec37d1377)) (q (w 0x14ec40549bf8a82 0xbaa4e1c8011383 0xe406149c58206 0x84a4e3c14101fa) (w 0xf4426b49c9825a 0x22dc246848501f6 0xf9c1e180789397 0x273e2a587ce939b))) (q (q (w 0x14fc3e849d18a76 0x27564e887fd13a7 0xe161c2838707ad 0x1d443ec849b0fc9) (w 0x150429d8786870f 0x1d443d287fc8ea3 0x19f400686ee8ea3 0x194e329879c8ddf)) (q (w 0x1e743cc85430f21 0x14fc29d87d093af 0x276e04580de93b3 0x1eb24eec5790f61) (w 0x172a4efc7b10a76 0x278e20889e18f0a 0x1c423c6c22b0f19 0x279e4c489e589ea)))) (q (q (q (w 0x374026847b00c1 0x19f41d483a301ae 0x2536228894c93d3 0x27ae34886fd0bd9) (w 0x1e724f6c1850339 0x13d445649ef8a76 0x1044229890093e3 0xbf4115825c9203)) (q (w 0x27d6143895e93e7 0x3bc1b985830c65 0x172c2e784e906ae 0x1aec46488c5088e) (w 0x1c0c34d861310f2 0x114420886ff0dfa 0x1e72319c4a10cf2 0x27e63cf89f78a92))) (q (q (w 0x172a4fdc0d70541 0x4844ed49fd8936 0x19f42f8875893b7 0x19f449285d88eb3) (w 0x12fc3ab8674924b 0x122a4ffc67d097a 0x115c45f4a01896e 0x1304262804c9407)) (q (w 0x11841b14a058cfa 0x5d21b1c43b087e 0x5400983650096 0x2576095895c86cb) (w 0x19ba4edc0fb13b5 0x1592337c67d0022 0xba2503c67d105a 0x93c37581d7020e))))))) (q (q (q (q (q (q (w 0xb42375c67d0ee2 0xbdc3e142d18cfa 0x19f400882709413 0x282e0eb817484e3) (w 0x132375c0a50dd5 0x283633e84bb096e 0x283e208887111a9 0x1dd2162c1c70589)) (q (w 0x19f441647758cfa 0x20e633e8838905b 0x20ea026c67d0099 0x19f441e483b8cfa) (w 0x215633e8854907b 0x21d207cc67d01f1 0x19f448c48758cfa 0x4633e80109233))) (q (q (w 0x3a006c67d0019 0x19f437d400f8cfa 0x246e33e891a8df7 0x22d202ec67d00b9) (w 0x19f439f48b58cfa 0x1d9633e87648e7f 0x19d248ec67d1239 0x19f43ab46758cfa)) (q (w 0x1d5633e87548eaf 0xb7a003c67d000d 0x19f44a042df8cfa 0x24b633e892c9283) (w 0x8c220fc67d083d 0x19f423d42318cfa 0xb8633e82e088f7 0x19f63fb84910fd9)))) (q (q (q (w 0x269a39dc53d0e75 0x6c414d4a11813a 0x384026812305aa 0x1bf433889289427) (w 0x285e16a8918942b 0x1321cbc397103d 0x13240fc2d705aa 0x382165c2cb0592)) (q (w 0x157250cc2a10246 0x1bf431586270516 0x5a4125428b8dfe 0x28762f8891c9437) (w 0x176c45381d90391 0x1ea0e4c2dd0496 0x90418c80f1077e 0x96445c8827038a))) (q (q (w 0x19ac43c861904ae 0x1bfc37e87050cc2 0xaec13082230bca 0x1764265875680f7) (w 0xb544ad40f18bb6 0x189c289884e92b7 0x1bfc2f3484f8cd6 0x14bc289807a943f)) (q (w 0xe8c026407b85ee 0x14be244848501ae 0x288616d82d90099 0x23542f3831509d5) (w 0x1bd4449886f0d76 0xc5625086f30dda 0xc4418b88f70bcd 0x1aec18985e68623))))) (q (q (q (q (w 0x235436e86e510de 0x128418a85cf0622 0x284126431188b2 0x262cf80088627) (w 0xcd410c81010099 0xa7218ac2830666 0xf540ea804d01f6 0x288e0e7829a862f)) (q (w 0xc5c19b8101009a 0x234218bc3d50be2 0x281421d4a258822 0x21e449d4a2788ca) (w 0x6740e8821c9277 0x3401b421d833e 0x2a605485069453 0x662515c6850c41))) (q (q (w 0x13c421b4a2d842e 0x22dc1c544f189e6 0x94e0b68252945f 0x28c601c846f018d) (w 0x27b2519c3d11441 0xf0c1a749ed82d2 0x9021e1c35b0716 0x10dc047844f0c22)) (q (w 0xeac2454611887e 0x126c3f3477f8efe 0x22c0594a359002 0xb444fd408b8242) (w 0x28de43681f493f7 0xa820bfc17f04ad 0x202a51cc0d70206 0x128447f4a3b8a92)))) (q (q (q (w 0x28f613d824a91ff 0x28fe40585491019 0x177c2ec82cd0bf9 0x1f8447f87f69483) (w 0x1f4247fc809100a 0x2002521c7fd06da 0x26fc4004a458a86 0x291e13e824a937f)) (q (w 0x29163ea8a451015 0x1dc250dc27d1435 0x10443ef427784ee 0x31407e80249493) (w 0x115c3fb40fd8186 0x37a40bc8170fa6 0x14ec3d840df81ee 0x293600289de9497))) (q (q (w 0x121e0958123090d 0x293e10381ff0ac9 0x29463ed85410ef9 0x15cc403856f1015) (w 0x6de0db815894a7 0x23fa52ac5730b99 0x203c3f0880d0822 0x37e04480de91ff)) (q (w 0x205640a82610f89 0x1ec252bc27b0499 0x296e3d98a598a92 0x1edc3df85430f85) (w 0x1e7c112829094bb 0x64c3ce4a5f8f66 0x9420c9c7870f86 0x8ac507425185a2)))))) (q (q (q (q (q (w 0x298e510824c94c3 0x16c2532c4b50099 0x11f623e856307f2 0x16c2533c0630b61) (w 0x6d42b28569074e 0x1841854a69949e 0x29b60da856894d7 0x1eda537c2790499)) (q (w 0x166c4014a7191b6 0x164c3fd4a738ffa 0xa2539ca730b2a 0xbc43e04029895e) (w 0x46c0614a758f5e 0x1ed208dc0c70d7a 0x49406f46bd85fa 0x29de3bf801b024b))) (q (q (w 0x122a3c6c2230f19 0x1e8a53cc485024a 0x13640074a7b85ee 0x20544fc4a7d89b6) (w 0x1efc29d87c294ff 0x2a0e0b6824a9503 0x30406182810281 0x7d4007886c8183)) (q (w 0x1c1c3d6486d801a 0x165438387b0950b 0x8042b44a87950a 0x12843f842018ac6) (w 0x21e04380329513 0x1f223b1c0710ec5 0x2a2e3ed87d91406 0x1212546c22b11a1)))) (q (q (q (w 0x1212547c3a709b2 0x1ccc3e14a918dae 0x7b61d381ec8e67 0x10ea417c3a7105d) (w 0x231c3d84a938146 0x2a1e54385e2952b 0x2a5e3d682f10f7d 0x1ed43d584a10f4d)) (q (w 0x1c1c54a87ae8f6b 0x2a6623289708f5f 0x1cce38887330bc5 0x2202487c17b121d) (w 0x9fc12549e593ca 0x2a2654488009537 0x2a7640584a10fe9 0x23b254fca890fb5))) (q (q (w 0x37a476c201105e 0x29e43bf83ab00ce 0x137e03484de81bf 0x2a862b182010b61) (w 0x3a551c45b0f9d 0x12843ee41b7836e 0x9de1638276954b 0x1f7a553c1bb0545)) (q (w 0xbdc3df4aa9953a 0x239e53988e69557 0x6260db8189001d 0x178a0dbc2f70f81) (w 0x8040084aad94e6 0x1f02417c3bb105e 0x9ac3bc4aaf915a 0x104445f477984d2))))) (q (q (q (q (w 0x2ace17b87c49563 0x179c55788c71411 0x178c2cd8aae956b 0x2ade29d8a088b37) (w 0x16ba3f9caa50fe5 0x11ac4b845af87f2 0x22d62f888b4954b 0x1e7a55cc2cb053d)) (q (w 0x123255dc7c50576 0xbaa55ec01101b6 0x7fc0df42eb83ae 0x10da55fc29d0542) (w 0x12c45324ac1895e 0x2526527894894cb 0x1402138c00d04e1 0x2542561c4ff065a))) (q (q (w 0x2094031495190f2 0x2b162348436904b 0x299408383c709ad 0x1c7414e848d141a) (w 0x17921e3c0dd1092 0x8142d844d789f6 0x6ec0ac83a70aca 0xfdc5504ac79286)) (q (w 0x2b261d4834f0ac6 0x288a565c2d51079 0x29cc2f242c98592 0x28242ca8aaa9447) (w 0x132566c5e70bc6 0x12bc54c4acf875a 0xac4112828e95a3 0x17940d1890495a7)))) (q (q (q (w 0x19ce33986ff051e 0x1c02482c2650f25 0x136c24446c98d92 0x2b5e41587b095ab) (w 0xa2e37e828b12a1 0x26a243dc99510f5 0x118456049518396 0x2636161898c9353)) (q (w 0x1732560c1b50099 0x2b0256cc583057a 0x2b0614e829b01ae 0x18a427786930809) (w 0x19be006866e880b 0x21ea56dc2d11581 0xe8c165487b85f2 0x13256ec9431262))) (q (q (w 0xe8c2b449fb93f6 0x4140264adf93f6 0xa0409f833a95c3 0x59c0d981dc95c7) (w 0x160c15985cc8367 0x12942c085ca8b07 0x2b9e1658ac095cb 0xa72574c08f1189)) (q (w 0x55456f41ff83fe 0x11a44b84aeb82e2 0x2bbe0dd815895db 0x28b20ccc0270331) (w 0x5b402641838306 0x27fe4ff8924945b 0x177c52b80a11059 0x28409e895e95e3)))))))) (q (q (q (q (q (q (q (w 0x27ea09ec46f04f6 0x19ca363c0d70d8e 0x19ce17882a7044a 0x281c2b483f30b61) (w 0x8562c38031042a 0x63a03bc6e300ed 0x260a0abc1fd02ae 0xfb42b14af3836a)) (q (w 0x177257ac9cd00f2 0x20b425f8af78eea 0xf2453c843e95f3 0x1764169875707a6) (w 0x17257dc4b90bba 0x43c09a405d936e 0x269e05189a6826b 0x1eae3de88810f55))) (q (q (w 0xce2417c3a9105d 0x1fcc40348818502 0x184611186108fe7 0xcc2403c22b0d21) (w 0x29244034afd8432 0x1ff454f88aa900f 0x298e13a8a629157 0x27742bc82ab0f85)) (q (w 0x312155c5cb0b9e 0xba208ec11d024e 0x1b42174c839039a 0xe9c35349dd874e) (w 0xfcc1a7806295ff 0x14243cc43f787ee 0x2c0e28487be9603 0x502582c5490f85)))) (q (q (q (w 0x243c3c340f581ea 0x2c263fe8b078f86 0x12324f1c4a113c5 0x1e7a4edc48513b6) (w 0x12e43b24b0b84c6 0x2c3e22a87de961b 0xd2588c6330e0d 0x11ac08d403582a6)) (q (w 0x1fd208dc0a504fe 0x14ec394876b1622 0x19a44874b11925e 0x14ec3c388070f86) (w 0x2c4e2318436921f 0xf542c74b15895e 0x6bc018899a962f 0x165440541af804e))) (q (q (w 0x2c66101818e9337 0x1f6c4008a9f1201 0x1e062a087809203 0x7262f882790391) (w 0x2c1a58dc0050f59 0x1ff43ce87c309da 0x2432276c7870f62 0xbc223490d85b6)) (q (w 0x16dc426824c805f 0x10444c88710909b 0x2c7e37186fc963b 0xe5450f4b218e22) (w 0x27045888a4a9647 0x111c3928602964b 0x1c8c228841113c6 0x1bb44378a848c07))))) (q (q (q (q (w 0x22ae59288011156 0xa42487c509121d 0xa2256c699095a 0xa61c8838f0692) (w 0xd261b483fd0711 0xe241a683ef06f9 0x14ec2764b25916e 0x11b42e3828704fe)) (q (w 0x13f41c84b279156 0x22c23680390426 0x2ca62428489116e 0x2ca4014c4f90051) (w 0x2c9c487803909f3 0x171a487c8ab08da 0x1e0c143803909f2 0x1bdc30c846d0422))) (q (q (w 0x1ff43df85791312 0x2764108c8ab121e 0x8464ef82111372 0x13e62fa846d1309) (w 0x1e0e4ec88ab0422 0x22ac10884f91371 0x15043c342118f06 0x84610889c289f3)) (q (w 0x1ae100806b0ad1 0x11c43c1c2870b8d 0x243e23989f49157 0x230a12ec53104b9) (w 0x1e043f84531883a 0xfbe1f7838e8f03 0x1bf2461c3c90b19 0x200c56b8511100e)))) (q (q (q (w 0x273459245118f62 0x14424c2c473090a 0x1a42288ca730a76 0x104411586fd1212) (w 0x14443d687db1056 0xbc442e451194e6 0x1ec452487c30fa2 0xe4445b85689057)) (q (w 0x8540d98af5035e 0x12fc41e85d50ba6 0x103c3ac8985097a 0x6be14384730072) (w 0x8561088511149a 0x20c42b2806114cd 0x92c04d81cb02d6 0x20f42ea85d3049a))) (q (q (w 0x8544ff827f130a 0x1ff210ac5110422 0x14ec415c6f11056 0x8442888759042a) (w 0x1d6410a882b139e 0x1d9210ac2110a22 0x84410a85ef0966 0x85609784ea8423)) (q (w 0x2602017c12f005d 0x1e1447945118502 0x8c23b2c2250942 0x8cc40a423183b6) (w 0x205625c84368f0b 0x2ac2415c457120d 0x12ec4d3483188a6 0x37e21a80de920f)))))) (q (q (q (q (q (w 0x10022d6c2330b59 0x128c491440188a2 0x11ee0dd847a9247 0xc5a4c2c56113d1) (w 0x4443643178bae 0x21b653b88148baf 0xa24d3c4b91589 0xdcc2d0402989ee)) (q (w 0x117622e87e889ef 0x2172071ca1301c5 0xb403d445788ae 0x30623480c080f7) (w 0x20da2d0c6c70099 0x1b401746c788b2 0x16600e8058805f 0x5fa036c07105fd))) (q (q (w 0x1c612c80af015a 0xdfa0bfc58714d9 0x12e443642ff862e 0x4e00980e2862f) (w 0xa2a060c0390181 0x167c2bb40e38ae2 0x16620980588517 0x10b203bc59500ed)) (q (w 0x2042251c0930946 0x4e428145718422 0x210c468457788de 0x167e11284110eca) (w 0x1da21b6c36d1449 0x98446f824102be 0x1cce58f87328ecb 0x1384094811f0425)))) (q (q (q (w 0x1da6239803907d6 0x24bc399c4110e65 0xdb43ea47e99496 0x1da437882250b3e) (w 0x2ab21b6c233000a 0xdb43ac86270dfe 0x292c4978411044a 0x1f3a1b6c5710fd2)) (q (w 0x2c843df459f881e 0x1fa63ed84110f5a 0x1d643fd88c70ff9 0x2a240368800906f) (w 0x1bcc30b84a3106e 0x189c31786b70dfa 0x104411287e90dc6 0x1f6c39187ad08a2))) (q (q (w 0x1b61b687430fe2 0x111a1b6c7591211 0x1a6c30989b30706 0x23cc3b486f30f9e) (w 0x2a244008b1b02ba 0x11443d685b30466 0x57628487db0fe2 0x9bc06981510d3d)) (q (w 0x111c148828f068a 0x1bf430986711342 0x2a5c38889230dfe 0x5741b687bf054e) (w 0x1f6c39187ad08a2 0x16d428487430fe2 0x15c423a806d0b66 0x21e433884ac80db))))) (q (q (q (q (w 0x279c38883bf0dfa 0x1f8c15389e505e2 0x8943dc875d0e32 0x138c23a873302a3) (w 0x1dc521415d911e 0xe0e112841111a2 0xe0c22980770fa1 0x57403640778822)) (q (w 0x1df4487896482bb 0x17b438286190aa6 0x1ee43ef82f10b2a 0x2c1c2ca85ec8707) (w 0x19b437e890f05fa 0x104411285b90d22 0x40c1c180770706 0x76c11982e701fe))) (q (q (w 0x17bc25985d90bba 0x141c19285c680ef 0x21541e789d908da 0x17bc2ec85dd00ee) (w 0x1de036815d0966 0x292a0aec78d0c4d 0x1c443df407780ee 0x104437186fd111e)) (q (w 0x1b403b87db0f5a 0x1ee03d885080ef 0x70a192c8310fa9 0x1a6456986250caa) (w 0x12ac37e88790ce2 0x27944f385e70952 0x1efc40081df152e 0x1424391876703ea)))) (q (q (q (w 0x136c271847502a2 0x2a20a8c5b509b2 0x3fc0868471081e 0x17640ed891505ce) (w 0x54425985ef1176 0x171a054c4d90466 0x223c05440ff8506 0x2a428487ac8153)) (q (w 0x1b62b8806d00ee 0x10444c940779022 0x5460ae86fe8153 0x21e434888b31099) (w 0x15143c5415d90e6 0xe0e054892e8387 0xefe37f86131341 0x1efa229c3831495))) (q (q (w 0x114c3ed87ad163a 0x12b642786fe88a7 0x24a22a2c50908a5 0x187431f82a901a6) (w 0x2b428788450c0e 0x111c200833d068a 0x184c33886bb1342 0x1c4437f86fd0e06)) (q (w 0x1eb43df84510ffa 0x1fc43ed87230ece 0x114c2d985450e86 0x5442f142a988ea) (w 0x1e4c208879d0b2a 0x7263ac81c8868b 0x115c3ea87690385 0x1fe440586bd0822))))))) (q (q (q (q (q (q (w 0x7241088b110fc6 0x2a120e1c3451496 0x1f6c20887ad1322 0x1dc28481c38386) (w 0x1bf454242118552 0x20042288521068b 0x8443f887db1512 0x70c2d985b506da)) (q (w 0x63a03bc0770552 0x70e0d0819d03ee 0x17b203bc0771021 0x1e4c208845f02a2) (w 0x546580878f05e2 0x1ff20fbc5090705 0x264a108c9e70af2 0x12cc2f789251212))) (q (q (w 0x1efc20882111002 0x277c0a881f70fb6 0x88c3134151911e 0x168c01784ea83ef) (w 0x21bc35d86630d5e 0x1bd434d86130e1a 0x104445c86f30dda 0x232a017c4510942)) (q (w 0x178c20884510a56 0x1c543ad82118c66 0xbdc4bb402f805e 0x164437d42a98446) (w 0xdb62f385e305da 0x200c1c1c53b0ff5 0xbe29d802e88a7 0x1f3c22fc40f0f49)))) (q (q (q (w 0x162c01787fd1202 0x2af2017c8410bf6 0xbc4e1452b8752 0x2b2c2ed402f8ca6) (w 0x98403845458bb2 0xdc42a9c22305ee 0x19ac309844706e6 0x11443b587290822)) (q (w 0x6be3b481ae8ae3 0x24cc40189d9005e 0x1fd43fe85710dfe 0x15c63fe84f90b16) (w 0x5407e45a38a76 0xe414384731376 0x268422380ab06d2 0x1f3c22884110c26))) (q (q (w 0x231c0d787fa81fb 0x1fc43e780fd0dfe 0x15c42d187a50a96 0x194c540858b005e) (w 0x3f603289c6805f 0x88c130807b0551 0x6be06b82a280f7 0xa8e179820d0639)) (q (w 0xb4402680d7157d 0x22a42c285a085e7 0x256a2b8c16d107a 0x15c40b881d914d2) (w 0x16862e2824a8ae3 0x15c616989ff0ae2 0x2b24100847d1395 0x138223ec3a911da))))) (q (q (q (q (w 0x261c1dd85a38db6 0x11f42c78b1707a6 0x2b84126447d8752 0xf1c24682950746) (w 0x214a14ac0dd0a5e 0xb422dcc58f162e 0x1384550895d0746 0x16e456f829503da)) (q (w 0x5b423e86ab01ba 0xa6a14ac07704fa 0x25440ec81d714d2 0xa5603b829502e2) (w 0x16e424681ed1541 0xe8c23e86ab01ba 0xa5454d82d1059e 0x7b603b802f0ae2))) (q (q (w 0x20b454d8a6915d5 0x253c50d82a101ae 0x14ba14ac1bb05a6 0x2c5c1e488590dae) (w 0x5a40b58aeb13f6 0xbc0f682950376 0x17444e1447d80ee 0xa94127808f1082)) (q (w 0x162c2b68a4704fa 0x80c10280f88ae3 0x2b1c0ac8571031a 0x7b40dd829508fa) (w 0x8720f6c077005e 0x1044350420384fa 0x12142d18072840b 0x22a41e983c901b6)))) (q (q (q (w 0x5b441e82f3157e 0x1ce03b82d3148e 0x231434b886f1445 0x11442e286b3011e) (w 0x22a42ed848f0f02 0x5c44a781d905da 0x1cc5288a9b12a2 0x1dc01782d303da)) (q (w 0x72c2d085da80e7 0x3744c18abf0e1e 0xbc16981ed00e6 0x2744521407380ee) (w 0x2a720b8c411088e 0xa562c58a890a76 0x1bf40ae840f1489 0x9f420884510bf6))) (q (q (w 0x21044848295159a 0x21bc566415d8b16 0x26fc25085cb0dda 0x294c420858b02ba) (w 0x7b4017807302bb 0x5c4239838880e7 0x1a437f837d0c26 0xbb4243830b1446)) (q (w 0x230c4a783d3079e 0x2a6c0b5815513f6 0x294422880171152 0xb4c50d878103da) (w 0x5c6039802f00ee 0x5c441e816b1535 0x1cc03b802f05a6 0xbe0f6802f02ba)))))) (q (q (q (q (q (w 0x1ff2039c9d90f9d 0x5763d2853b09f2 0x5ae0fa85410cdd 0x8420b8c15b0a4d) (w 0x14ec3ce876b0e52 0x1bcc34d860283db 0x268c35186b70dfa 0x1ff411185790a42)) (q (w 0x104422881ed0f32 0x21042c589c30942 0x288a0f6c02f0eb2 0xcec176812d11ee) (w 0x26dc24782cd0666 0x7b414284510be2 0x26dc45a883d03aa 0x162c01780770be2))) (q (q (w 0x152c20787cc83eb 0x17c40fa87f50f02 0x239c2e541f5805e 0x162c4e184a10423) (w 0x7b40fa8a531082 0x7b40e489c083db 0x248416241f5805e 0x11441e08763003e)) (q (w 0x1bcc25085cf0b96 0x1adc37985cb0b02 0x1a5c439869b1162 0xa240fa84a1118a) (w 0x9340478233061e 0x9e42df8077058e 0x7b42c5884108a2 0x228c4d141f5805e)))) (q (q (q (w 0x200454f8579118a 0x162c42084510ffa 0x23c0e481f5052b 0x9e403b82c7049a) (w 0x1bfa017c1ed005e 0x25a44a8407783ee 0x7060e085ce8393 0x67a0f6caf90a89)) (q (w 0x23ac56641f583f6 0x288c49981b683f7 0x24ca0dbca231556 0xa6a1e0c4ef113e) (w 0x98437043c98616 0x121e35a821c88fb 0x13be3838a7b0bd5 0xa3612c828d14f5))) (q (q (w 0x1e22b8cb090f61 0x16061c7838d0796 0xa822d0c1750385 0xbfc4db41ff83fe) (w 0x63c0cf42ff8be2 0x54c505829a8b47 0xe4288819f004e 0xf3c23884fe8b8b)) (q (w 0x12cc45d8545103e 0x19c29544ff8bde 0x2a9c02f452b80ca 0x14ae29580db078e) (w 0x70611182610381 0x10ca2e8c0db15a9 0x1bb44378a5d14e6 0x6d411882a08867))))) (q (q (q (q (w 0x10cc2e545eb94d2 0x107c52285eb14a6 0x122424784b114ca 0x180e01784ff01b6) (w 0xea319c82713ad 0xd9c36886a907ee 0x1aac1d489870962 0xfde55b8aaa86cf)) (q (w 0x261c532823114d9 0x18cc52e46638752 0x25240eb8ac68c67 0x14bc1b3800f08f6) (w 0x11ee4248485151e 0x107c11884810ad1 0x2614368441f9582 0x1c4c1858a690bd6))) (q (q (w 0x12c453281b5083e 0x14ec401441f88f6 0xe4c2ad845288f7 0x172c315848f090a) (w 0xfdc51184330dfa 0x107c529890914e6 0xbc27f8603148a 0xf3c2388ac2883f)) (q (w 0xbc5738add1262 0x10ce42489870d56 0xe9c42c83ed0a09 0x10cc18483070bae) (w 0x17d442489870d56 0xd9a1f6c02f083e 0xd9e5328af31262 0x27742b6859109ad)))) (q (q (q (w 0xc1c2eb82ed14d2 0x299416583670612 0xfb4522848f0962 0xd9e20f802f09fe) (w 0x17d409f84710a05 0x22821f6c02f083e 0x21bc51182ed062a 0x12c416585cb0dda)) (q (w 0x294c52283ed091e 0x13fc20f85f506ce 0x21e43194367805e 0x20021f6caad0dfa) (w 0x21e42e687e3064a 0x2b3437f86fd0c26 0x107e2f781ec864b 0x14243df88290ff9))) (q (q (w 0x21e44eb82230c4e 0x2b3437f86fd0822 0x251c19244338b16 0x2b7c2b5856d0e26) (w 0x1082229c04b0746 0xb444fd894103b2 0x2914219827f08a6 0x136420f85d70372)) (q (w 0x1086017836709b6 0x17bc23887831141 0xd442934433805e 0x2282229c909069e) (w 0x56c22986ab02d2 0x7fc06e84831536 0xc9437f82a50d86 0x294c52281b707da)))))))))) (q (q (q (q (w 0x136c21084330bae 0xbc1b384d90076 0x54201dc02f111e 0xbc01d806d80da) (w 0x5460ec81748077 0x5ae26c84db02d5 0x1732192c1b901f1 0x122a1b3c5e709ea)) (q (w 0x6bc17543ed8532 0x136c295416f82de 0x13fc207816a835f 0x29f40c7416b8bde) (w 0xa1c014821d1652 0xa601780391156 0x7742f2856d09f5 0x123c5328591036a))) (q (q (w 0xddc4c389630cc6 0x102426c86ab02e6 0x6ec0b7815882e7 0x13641e381731262) (w 0x56610f81af0bae 0x64c31382230ca1 0x5644848a230dfe 0x6344df83f70822)) (q (w 0xbc0b5858b0052 0xdf41c440298076 0xfb4104818b002e 0x230c110840b07a6) (w 0x103c16a881f09a6 0x12cc2ee85d903da 0xbc01d846d0bde 0x25d20acc02900d2)))) (q (q (w 0x22ac143895909fa 0x1e620b5c46d0072 0x14ec1b387bf0576 0xfdc56681930af2) (w 0x5640b5816f937e 0x194034803b005e 0xaec4c740298052 0x1bf443c85cd1502)) (w 0x294c53989bf0bca 0x2b3 0x0 0x0))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(2,123157383282747),(3,9445872513348911407301),(4,14352066847730554765318),(5,945901050732883060657507491922),(6,113261375897747),(7,113261375938718),(8,113262785314974),(9,9335034398176925941915),(12,9334926305739763105938),(13,1139531116745236628),(15,8053252101),(17,13423149193),(18,954862087519248530),(19,12080996517),(20,616563660879375991048964104372),(23,1121522766086627540),(24,12886352043),(25,106663500767378),(26,106663836426386),(27,109414427410578),(29,1121522765751025864),(33,15089778950057228369924),(34,1769969080590188548),(38,13691617436),(42,1585320401054572576),(43,188022394626118),(44,69293757435607832186108712034486059014),(45,128657827389637),(46,9445872497405992804545),(47,106663500832914),(48,106664373272722),(49,113812473921682),(53,1062978718233215141),(54,9187514500331408621754),(55,6491123774564741343056225133461536),(56,6287802016356599351717242263961604),(57,15436677192),(58,2039976),(59,210563054059573),(60,123159329751244),(61,767560607089197337690463404036),(66,126033542186047456325828627),(67,106663500767381),(69,1269911),(74,1243022086335799314),(75,1243039678521843730),(84,6577365051),(89,10604437650),(96,554661520316097154998514925716),(102,15436824666),(105,1270064574820999191),(111,8634062631925674623125),(113,948299853193923863182257569851),(114,2531387),(117,470965917450381615364382445435432260993030),(118,11806208975238511067165),(120,1153060608667197621),(122,1008911880453079195),(124,1071985916682657962),(126,4543794602070552273360911252856982),(127,1153058408301600937),(134,11274772533),(136,25635856415),(138,14647124667723489001476),(141,1121513417351692424),(142,972882535221813384),(146,122608030015637),(153,1297071879269629980),(154,1297089471455658007),(158,1013420429225042077),(160,1008911880453079196),(168,130304208838818),(171,15436439719),(172,76170960747881613569097790),(174,15436415089),(176,12027736557651680100423),(177,188022394495043),(181,75264118786707751865491614),(183,1135033562820935848),(184,1603372184301748292),(186,98967590576290),(188,58830784970802),(191,1139539911898521773),(192,10847144907794660253730),(193,58337459986447837324140680),(196,8523323606392395554974),(199,126455515504802),(202,16643915817),(204,55617229322867031479206024),(205,8523188488507969790088),(214,1558296054712672282),(215,76170997618866606929567903),(217,71335294173751263377039523),(219,210022426263744),(224,4612100385331260858388),(225,8486331029157569642632),(226,792374714829109685930913316909),(228,1053941830285353125),(240,93090424349583742737989661),(241,11806208974138999431207),(242,959377233696596128),(245,563003285842649141),(247,1720545485716340783),(249,128452426897000134244384806),(250,8818372425783212032136),(251,231453774987317),(252,7047484994707095077000),(253,1035933475800842300),(255,103366643802266),(256,129758144315567),(257,75262716635982172001714312),(258,414379549934534676),(261,118761551200349),(263,18776927656597554358921924727409786884),(264,1053968765031383132),(265,1121506819476553878),(266,12986944727638820266015),(269,97318457409704),(270,7084378482304758366344),(275,1387139475112747028),(280,15906611389),(296,918837140468826260),(297,6936804533563641110676),(301,1396146674367512598),(302,93695551495308345140985878),(310,1711436585461309493),(311,188022394150931),(312,1117005968963780728),(313,11275280424),(315,117110941900981),(325,63140865375838991487669998701407944708),(326,11437846119086717026326),(330,9298194964223439454228),(337,11806425149669892284448),(340,53881573220405),(341,1711473424000327772),(342,1878054926790713394),(343,136355146301539),(347,2068969201561778894192116961951748),(354,2210970833029067331860461986643972),(356,1067459227311104173),(357,112163139592379),(360,112162871140533),(367,139103993340097),(368,1139541013624791229),(372,76171108344352201986490524),(377,70730241040197231972810914),(378,170428664815647),(383,1139547607875961019),(384,25636069407),(392,563016480385048641),(393,103366442524829),(394,633900563900765432433706762409),(395,76473192171274919294443706),(396,11363464596172608692259),(399,117110606307492),(402,1071985916682657967),(414,12986944725439595683869),(418,228713855139942),(420,972888033584619591),(421,13624737989),(428,11953868503918762827842),(433,8302025742198999892116),(434,954871434978828435),(435,68726725001276),(437,1540279456575905865),(438,210022493020323),(442,12027736546106405347394),(446,126457663250626),(447,1139547610761666747),(449,128658296414314),(450,71334740848004541286244489),(451,1008926177526521949),(458,15532428756830967447572),(459,145655974592827369775372087065332959723524),(466,986402131136774339),(469,128656686538949),(476,23576414872910430543773702),(477,120960977551519),(479,210562986975254),(480,3948067155867683389472),(481,923348437818695816),(484,7084396503850429005982),(494,285878490665677215307728821092288865527967407467970564),(496,3137883),(498,15827801855187573358662),(500,8265114234705067671688),(501,1004421478052601992),(503,7969930302378097582216),(507,15436611647),(512,1585329197751640141),(514,3925083617560444747420762689396539651040346118),(518,1116999371088609400),(519,140754200109225),(522,1896074272699867186),(523,229254751756307),(527,9335174026811965923515),(531,102266125508775),(536,207263848087622),(549,188022394601479),(555,463924093436633150),(558,4169428084752466485321),(559,9445854488503832682598),(573,15704342631),(574,1396151622773940246),(579,62266764088635707255668872),(587,12765583798204147130397),(593,102762273731957281459183645),(598,63638879589437766321256774138148732932),(612,1715922041670615114),(615,1135030266232520916),(619,563010433809350718),(622,15034212570),(623,15034212527),(630,8486367067301511233648),(631,210019607330926),(632,1157548814259364036),(634,3137917),(635,56630755082319),(636,11275206759),(648,905329639786094756),(656,126035128795223068785655858),(658,242662847204281874212022796308),(662,210013633929287),(663,8670969634721742938284),(664,1751945887061426180),(674,1153060608667246779),(681,767553957074780195950487011332),(682,130305551278274),(684,3652793136153727483908),(696,11438017259179817107568),(697,15704498285),(699,9445746397716005068959),(701,229255355785266),(704,8265114235804579315848),(705,208915598368813),(708,16913375466),(709,15436775508),(717,210022425952359),(718,4612231004565740724277),(719,9445854488501685108808),(720,69520023840402804930003080),(721,69520023822389505932148872),(725,112161730027669),(726,3959857193),(727,131407344820398),(732,1135037412923506842),(738,497710233474124298674226200745),(744,1013430877135790239),(747,126457663045790),(756,210014103412795),(767,14351864145614343290884),(768,207266331328604),(770,8154433759264740901000),(771,14647012050793696116740),(772,14794586003383372529668),(773,14942159955973048942596),(774,14794631044877875544068),(775,15089787958356128956422),(776,66498779274552056322916405),(777,3449175),(778,2892117),(779,3514709),(780,3547457),(781,1544788004676763680),(782,14315015698961427202052),(783,14228070484),(784,14610163604140780027908),(785,227055728476210),(786,14942204997467551956996),(787,231453774987314),(788,14351918195407746891782),(789,3416427),(790,14610172612439680614406),(791,235302065684530),(792,869297544769216676),(795,3252501),(797,1558295504352813082),(798,3219739),(803,11364045560524539576340),(804,9445746397716005191873),(806,3252519),(809,15436513332),(811,3514715),(813,16711024681),(815,3416373),(816,3449141),(818,210014305083454),(819,3383607),(821,3449143),(824,3416379),(825,15496328000625061617717),(826,1153060608599883932),(827,106663500726393),(828,56631023542345),(830,9150593986731289845845),(831,188024609218582),(833,3187015),(834,3252551),(835,1013430327178862740),(836,3219787),(837,10441334570166161858626),(839,3416411),(840,229254751731762),(842,1878059875398467634),(845,3449173),(846,66527836176440),(847,10441154401987918348292),(850,1540292101362303055),(851,130857655943341),(853,126456857641106),(855,12544200349672429494291),(856,2031784),(858,113261375971486),(861,3514721),(864,3416421),(865,3449189),(866,1139534415280119956),(867,7748727318113728172134490251526210),(868,3137899),(869,126455112409128),(871,208915598319661),(872,1135037963753324746),(873,25636511791),(874,9298230999067840258243),(875,131407076393183),(876,8744621485983115149468),(884,131403384914083),(885,76170481055981100928008373),(887,113261375897751),(888,123159531028569),(892,13909259411126936551492),(893,1071985916682657955),(899,3129403),(900,206716306915393),(901,229253677752355),(902,231452701007907),(904,25636118587),(907,186925097590789),(910,104466155413658),(912,569483248557709473859642834972),(914,14094897792715420532815),(915,210014305083451),(917,2809921),(919,12544348970109601751060),(920,1067456478330593434),(922,170980635459634),(923,1396149973305196582),(924,1270046982970499095),(925,15436415097),(927,9445872513348911407290),(930,98967321780281),(932,229255087276082),(934,188022595977238),(935,126457663250629),(936,1884328),(937,1396151622773940262),(938,9445872493556225515707),(939,139101912670389),(940,1139547610694770881),(944,38094199975604638822628474969489062136851554418692),(945,193529079595025),(946,419241834279351912785503228032953423544324),(948,1121519467484487849),(950,3129535),(952,117110606332085),(953,136903493386421),(954,1139541013624758459),(955,126458065084500),(956,105564391546937),(957,1638568),(959,1053963273782206618),(962,136352327213109),(966,12483723315),(980,10441199443482421362692),(981,114856217869528184902123612),(983,25637503162),(986,9298167936026860560442),(1017,9298212978621948969053),(1027,1878117600363036731),(1031,136354475966553),(1032,2031846),(1033,16644882552),(1034,1139531116745236676),(1035,136354475868249),(1036,15033376864),(1037,105561237356601),(1038,67707815756651370304929928),(1039,139101912670395),(1040,14462598659850004201478),(1041,1582191371073917402547305542893572),(1042,8080606259921722556562),(1044,1711436585461358645),(1045,1540287703919845449),(1046,139104127639708),(1047,1062978719441445059),(1048,188023401259081),(1049,14499483139698522718212),(1050,1711436583985127484),(1052,1071985916615409820),(1053,130305752391836),(1054,139103053766828),(1055,1139516820946329748),(1056,15436873824),(1058,1751954682080706564),(1059,11437445230550160130089),(1061,8117553784117240520858),(1064,1396151622371262502),(1065,1067474072664383642),(1066,139101912703165),(1067,1630365194897940522),(1068,1071985917487964323),(1069,1062978720179380399),(1071,11363757331797856657444),(1072,1153060608667033781),(1073,1531273906991308805),(1074,71938207566063035659657382),(1075,495430047629721638),(1076,3137879),(1077,1387139475112869893),(1079,3383679),(1080,207264519176242),(1081,3416405),(1082,139103322218668),(1083,136352462291090),(1084,3416445),(1085,517249968631458561703352963798508599558148),(1086,8302007716803024961672),(1087,851281496790900884),(1088,9445602264932790116512),(1089,186922882998277),(1090,188022394601503),(1091,25636511823),(1092,227055057387599),(1093,3088446),(1094,66526359568440),(1095,16711950529),(1096,122608432963758),(1097,3449209),(1098,990910679573176521),(1099,1013428677710029001),(1100,66526359543864),(1101,102766516501106982958301189),(1102,113262516822174),(1106,169882935853116),(1107,1153060607593291957),(1108,1139540462862295221),(1110,3129409),(1111,1711436585125978189),(1112,3383639),(1115,14228742341),(1116,1711436584052072501),(1118,1711436585058967643),(1119,1540287703315791945),(1120,208915598762044),(1121,130307833028780),(1122,1531274456747122708),(1123,25636511851),(1124,1531274456747122756),(1126,12544222869869992517705),(1127,3088727),(1128,441401147497431090),(1129,14130620340011451170884),(1130,206716306890808),(1131,35737886408742),(1132,1585329197751697481),(1133,12987016787981905862729),(1134,1558330689396105298),(1136,12544200349672429731917),(1137,115465181766875633651769426),(1138,4612122918174683791392),(1139,25570394342),(1140,68726859595868),(1141,210564866080828),(1142,8707921675161943367882),(1143,25636511847),(1144,2892119),(1146,1711436585461702748),(1148,3088494),(1149,7121298999746992873632),(1150,2809966),(1151,76171477274747670279159876),(1153,11363640236558076231700),(1154,954862085169905721),(1155,120410819076253),(1156,15705358435),(1157,7084401006900703273116),(1158,995401632870473885),(1159,1121506819476553876),(1160,8633941019887496151101),(1161,1531277205794627652),(1163,106398090135931332577583136),(1164,139103053717676),(1165,1153060608600146113),(1166,1153060608600088769),(1167,3129375),(1168,1891580569482625053),(1169,436895897461628957),(1170,1153060608600146101),(1171,15906717853),(1172,172627352576026),(1173,119860995194963),(1174,1067465274222354596),(1178,828759099801927717),(1179,68010268698602297154412704),(1180,4612231013361833705528),(1181,1878069771338784859),(1182,136904230879328),(1183,7416419872882147115156),(1184,918837140670292132),(1185,1062978718233223331),(1186,1630365194897940554),(1188,1062978717293699247),(1189,68727060914268),(1190,563009333559468102),(1191,1139515171880214698),(1192,11476992165),(1193,188022595977286),(1194,1736788),(1195,1711436584387518493),(1196,8486475165788941131912),(1198,122608164495519),(1199,7969898764534040232084),(1200,905324691983769766),(1203,7969898764534040232086),(1205,131405465313438),(1206,30830375736082308503060484),(1207,210563054059570),(1208,120960776315061),(1209,7140240110045289778693734471893024),(1210,972878685320495240),(1212,53882177175602),(1213,990912328102273171),(1214,6912884795),(1215,3407934),(1216,905324691983769764),(1217,986391685037899923),(1218,71637525768281353465749659),(1220,1711436585125814331),(1221,210564597588033),(1222,1711436583582212125),(1225,6577340475),(1226,1711436583582310429),(1227,1720563080050130975),(1228,1387141674337476628),(1229,138546787508327),(1230,210564597686328),(1231,68726725247041),(1232,188022998605846),(1233,1711436585126076501),(1234,1071986469458370723),(1235,1139531116543811780),(1236,1013430326977437892),(1237,170428664815654),(1238,1711436585125765173),(1239,117110136447140),(1240,1387177409069359140),(1241,1531292599292960836),(1242,170428262187046),(1243,1153060607593291963),(1246,69521204576157404262580360),(1247,138553901514876),(1249,16913318012),(1250,9298023808193998979221),(1252,1121506819476471841),(1254,15034097867),(1255,126457259892838),(1256,15436677233),(1257,13422690407),(1258,1884360),(1261,999919527357005975),(1262,9298230999068242993356),(1263,15436562490),(1264,4612172461069388365874),(1265,4612172461069723934770),(1266,68725651284027),(1267,68726725025851),(1269,495449840583950386),(1270,8523224523902394065032),(1271,12080439348),(1272,3121217),(1273,170428262039574),(1275,12080586804),(1276,16644472884),(1278,1711436585126027349),(1280,986405430141468826),(1281,1540287703919771721),(1282,123709890928812),(1283,1139541563380416668),(1284,12885819455),(1285,103915929772194),(1286,121510733455532),(1287,544989436686303282),(1288,120960574890131),(1290,210560503734298),(1291,1139532216055341243),(1292,65893504672012992762839186),(1293,1121499673456353443),(1294,1139547610694721729),(1295,3440702),(1296,112163139592373),(1297,210022426263614),(1299,123709353722004),(1300,7600954881358488158366),(1301,12064512921968861904900),(1302,918833841128644764),(1303,7822356347589263671432),(1304,8301940157860812161172),(1305,995403832497774773),(1306,9298194960917522522197),(1307,69520835560193541975294098),(1308,986391134141128853),(1309,16912449657),(1310,103366241099940),(1311,16913465468),(1312,9335169523762027266235),(1315,1121499673456353444),(1316,14227996755),(1317,12483092538),(1318,1035951072081248424),(1319,129758144225455),(1321,16913350765),(1322,208922913775676),(1323,103366241099924),(1324,12483239994),(1325,16644522042),(1327,777501304935034428973220593690),(1328,544989436686327864),(1329,918840439003750548),(1333,7158201496741994545298),(1334,1062978718233223341),(1335,1121502422705283220),(1336,871570241031947129382568108096),(1337,15705358447),(1338,1053947878404079679),(1340,990912328102264981),(1341,105565599031354),(1343,136352328220729),(1344,15436611648),(1345,846777897163530409),(1346,210022157467750),(1347,25637470394),(1349,103371644088247579017117778),(1350,441401147497431099),(1351,1058469622255935695),(1352,8818579618307528941770),(1353,120960776315037),(1354,210019204030522),(1355,1035933479894564927),(1356,123709823819957),(1361,1035937873578999897),(1362,136903963353269),(1364,1135030265627672669),(1365,126456722931775),(1366,25637503206),(1367,210022425952362),(1369,136352327729215),(1370,25637503168),(1372,7527140881267734954138),(1373,9150449850652828827709),(1376,8670956115124821655739),(1378,120960574890180),(1382,25637470400),(1383,11544002637),(1384,123709756711093),(1388,208915598417965),(1389,8670956115124821647541),(1393,9445746381770938777769),(1394,208915598680141),(1395,8670956115125022998715),(1396,1531305793096974421),(1398,120960574890165),(1399,1058448727910678691),(1400,9335110968168362188969),(1402,1062978719709798604),(1403,9445872506752915439803),(1405,1153060607526346933),(1406,58337681405931763935813792),(1407,1071985918628978861),(1408,126455917600820),(1409,126456722907200),(1410,12885893184),(1413,1116991671687913513),(1414,1153060607727722709),(1415,116556353634393),(1417,1121520017039073476),(1418,1121520016971964612),(1419,138554371711148),(1420,126456656355490),(1425,2287666511907509387284)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2472829,get4 s2472829 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2472829 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x474185806902d5 0x5ce2368039050e 0x5ba0c5c2a90f39 0xec0148173083e) (w 0xa5c429416f805e 0x12cc2ee85d9103e 0x5cc0b781590bde 0xec017802905da)) (q (w 0x171c2f789c28053 0x5aa0acc46d04fa 0x2b6c0d784b1151e 0x11b413e85c70bde) (w 0xe7c1eb416b805e 0x1aac179835b0816 0xa7450d816d01ba 0x172c152848f148e))) (q (q (w 0x288c37e887914aa 0x17bc2c48a5307ee 0x5ac236827d0b8e 0xa4017803b02b2) (w 0x1d44017803b02e6 0xbc036802f111e 0xbe14389608053 0x179201dc5f1136d)) (q (w 0x15bc285855b0d92 0x6c4150406d8b26 0x5ae2dd802882b3 0x178a0b7c2f70f8d) (w 0x19ac23e417391d6 0x1e61e68078831b 0x20520c9c7f30409 0x29e421d4007800e)))) (q (q (q (w 0x121c4b581f4835f 0x7d6047820a83db 0xa82104c74f0b01 0x82e12882cf0396) (w 0x23ea10fc1310635 0x1d542ee4221826e 0xb3e49386d8852f 0xbae2ec85dd15f6)) (q (w 0xe2629e854f0f9d 0xa6614c883b0bbd 0xa421cfc4650c91 0xb542ef42918b6e) (w 0x269a1e3c4b90b0e 0xcb44ba43ed86c2 0x11a421c4409864e 0x10861b08ac4883f))) (q (q (w 0x1632219c379069d 0x17642ee83ed03b6 0xac43d844398972 0x259a229c80b0f3a) (w 0x15443c344718502 0xcdc05e83328907 0x1f6441887cc817b 0xb3c2ec43338fe2)) (q (w 0x153c3e842cf8bba 0x43e08783b8866f 0x43a243c8930e11 0x112c27484eb07b6) (w 0x1aec49080570cfe 0x1b7437288931162 0x2342087c4a10822 0x2734517444b8a16))))) (q (q (q (q (w 0x13ee2a4833689a7 0x1f4a27ec03909a5 0x202227fc5490a96 0x14ae27f8505866e) (w 0x16de2a685490f11 0x17ae2ff80ad0891 0x15a301c223141d 0x72c0df437386e6)) (q (w 0x19262f5861c8c67 0x142c301c2650c05 0x14440a9818e8ca3 0x198e27f833682a7) (w 0x187a336c1371101 0x15f4457461f88aa 0x17f421c84fe8cdf 0xa943084439947e))) (q (q (w 0x2bec14b85dd0f3a 0x202c3e182690972 0x10e62fe84391012 0x76414d818914d5) (w 0x207c2d585df039e 0x13fc308c35d06c2 0x16c3bf868712f6 0x136425784f109e6)) (q (w 0x119440a405b89b6 0x28fc257805b052e 0x2844308405b8872 0x1f4434384370efe) (w 0x224c2e0854f089e 0x1f0c13488ad0dfe 0x136c02d88091016 0x16e21c84af09b2)))) (q (q (q (w 0x17f2175c4b905d5 0x28fc18b82eb09e6 0x8c4398405b80b6 0xada175c47f107a) (w 0x105430c831903c6 0x1c1446b84170cc2 0x231c11186ff0dfa 0x1f843e2879f14fe)) (q (w 0x1524285872d0e96 0x152440241e38a9a 0x177415282d303c6 0x17f4294854505d6) (w 0x1ecc28580a883c7 0x2a62a487e1100a 0x7e44a741e383c6 0x1e7c0d1827b0072))) (q (q (w 0x1a4431582230aba 0x164c20881870dfa 0x9c4285856f118e 0x2a42a487e1100a) (w 0x136426d84ff0b6e 0x2a651f805b03c6 0x1f7c3e1898b1159 0x16c054880903c7)) (q (w 0x2a622a87b880b7 0x163202dc05b1021 0x290417683ed0592 0x9c625c87af0bce) (w 0xade1328aed0f39 0xadc3fa899d04e1 0x152425c854f0fa2 0xf4c45442eb80b6)))))) (q (q (q (q (q (w 0x260c41e82f3104a 0x13840e4816d02d2 0x1e7413a895d0c62 0x264c3d882cd0c06) (w 0x142c3ef84df1492 0x153c3c387d11006 0x16c17585490aa2 0x17cc259805c8393)) (q (w 0x1f7c328879c80bb 0x17413ac5491006 0x16c25985f3114e 0x18a0e4ca3b0392) (w 0x12e44d3835d1422 0x16bc1fa8539030a 0x12e41dd84df09c2 0x164c31589450726))) (q (q (w 0x13fc2db88051012 0x201440488c70dfa 0x189c116896c85d7 0x1cb4407841100ae) (w 0x152c20b87e10c26 0x204429482eb0fc2 0x18ac4a286ff0a16 0x20242c988c70dfa)) (q (w 0x7dc3cf42eb900a 0x17445387e10822 0x1bfc17584b30be6 0x203440488c70a16) (w 0x16e02d81c9100a 0x1a440f82990791 0xf1406f80f700ce 0x11844d4801b0756)))) (q (q (q (w 0x3de2fe86630972 0x170436e886f04e1 0x1742a787d1056e 0x12e4244848501ee) (w 0x15243fa8459161a 0x122424280f700ba 0x28ec02d8b0d0972 0x3de3358a1e80bb)) (q (w 0x176c2ec84c70ead 0xde41e141c98bde 0x2c409b893e84e3 0x24fc194819e8533) (w 0xa0401c8033006a 0xcac2078810806b 0x16f215bc281049a 0x5405942eb921e))) (q (q (w 0x63c034858106fa 0x1ad4203838e802b 0x2ec00a81870a6e 0xbf452c40158072) (w 0xd4402d88ff06ce 0x294c1fd838b09ba 0x1ad441c84fd080e 0xa940c385330a6e)) (q (w 0x103c16c82c7084e 0x5416d80c1107e 0x4fc09b824d065a 0xa04531824f02d2) (w 0xcb420785bd0072 0xce200ac281049a 0xd414c830d0bee 0xbac0c385370786))))) (q (q (q (q (w 0x54487895f08de 0x298c41f8039032e 0x93c0b4824d058e 0xe1c0b940158502) (w 0xd444ed88ff1476 0xe2c2c885a707f2 0xdec20384d30a72 0x2c41388032806b)) (q (w 0x298c41f80350dde 0x93c0b482c7054a 0x794195840f042e 0xca44af846f017e) (w 0x93401c8015033e 0x540cf82b70502 0x13200ac0390502 0x4ec1e58a2104a6))) (q (q (w 0xe44af838f071a 0x227419840338502 0x1a40328217033e 0x2e400a40358b46) (w 0xdec203838a80b7 0x61c10b819e8173 0x288457e804c8177 0x2841c7838d0796)) (q (w 0x4dc02f895f06f2 0x27b402d80b1024e 0x2ca058c2810072 0xdec01980b38136) (w 0xe405d80b10dde 0xd2019c05b0502 0xd6c510804d0432 0x2cc00a4035810e)))) (q (q (q (w 0x81454687b48163 0x162c42084510822 0xa7403585df1212 0x13420583cd079e) (w 0x5b41248369069a 0x21c01a81c3071a 0x19c4ac8121024e 0x23c0f280330072)) (q (w 0x2c409b895f0142 0x26f201ac05b0502 0x4dc0f28035002e 0x16c01c80b100ce) (w 0xb7451e40178066 0x233c33f403382d2 0x16e09d895e806b 0x1342043c2810142))) (q (q (w 0xd6c1c640b187aa 0x5b410c85108167 0x2cc0b9c04d0183 0x26c04380330032) (w 0xe414080170186 0x2f42f888108167 0x4410b837905ba 0xcc00c813706ee)) (q (w 0xe414080c30136 0x204205ec01708e2 0xde405e889d005e 0x4dc1bb8011042e) (w 0x26c019801908e2 0x5c01c82810186 0x60c00740198166 0x286c2d1402f82d2))))))) (q (q (q (q (q (q (w 0x20442078409065e 0x11c409b82810072 0x5ca019c069002e 0xe41bd838f080e) (w 0x64a019c033010e 0x162c14a84510782 0x1341e785671082 0xff40b6896b03fa)) (q (w 0x23c4ac81c3033e 0x4410b8369025a 0xbc01b8379069a 0x29400c8033026e) (w 0x30c04d887d010e 0x5c23880390502 0xe443e80330b02 0x11cc4084019802e))) (q (q (w 0x54c0cf402f8032 0x24fa019c2810072 0x5c14080a10276 0x11bc2698432802f) (w 0x6401c802f08d2 0x27b400c847310ee 0xde01782810072 0x21da043c35b10ed)) (q (w 0x11cc043803706f2 0xa0401c89ed0032 0x5c060804d005e 0x5c04d8014802f) (w 0x1f8433e88c4802b 0xd9429b838a802f 0x2fc0ba8047004a 0x1ad408e812708d2)))) (q (q (q (w 0xc84191819f0a22 0xe414080bb002a 0x67410c8174804b 0x9944fb4037833e) (w 0x19ac00b8257010f 0x1e343d786ff0d36 0x14cc269856b091a 0x9420782ed0a6e)) (q (w 0x23c091812b02ee 0x6f40938137017e 0x2ec01b86b50612 0x5e00a80390502) (w 0x86428881d70675 0xdc35a8137002e 0xe414080bb002a 0xde45144017804a))) (q (q (w 0x5a012c38f023a 0x94227846908de 0x5e01c82810176 0x1102012c12909c1) (w 0x2942ea875706c2 0x8c407840b38ee6 0x3063b88971017b 0x1a42061c2bb1645)) (q (w 0xb5443a40f18a32 0x1f8a095c5db0bb2 0xe1c3f787f90922 0x17742c3887482a7) (w 0xbdc0c686fe82e7 0x3a41624175915a 0x60e2e585cf076a 0x63638e89c50539))))) (q (q (q (q (w 0x24aa0c9c99b0bc5 0xbdc3dd41bd8822 0x7f617e8a7a83cb 0x15a10bc59109dd) (w 0x1a1a138c5e710d2 0xf4426a429988c6 0xb161e98854856f 0x1a4203fc07f0a41)) (q (w 0x1fc04a8237108a 0xef430e860d0c72 0x172c21581c701de 0x21e44398413106a) (w 0x17d423680fe80ff 0x3fe519843c81df 0x24da02cc0590bc5 0xd446a41c78982))) (q (q (w 0x106c28b8690806b 0x11c0da8a06846f 0xb562c88538808f 0x44007800d0ced) (w 0xb6c2dd840c85b7 0x175c0078011001a 0x98411180c285b7 0x234c45642dd85ee)) (q (w 0x16ec51b42eb8826 0x36006800f0022 0x5ca007c8fd0e99 0xee427540118eea) (w 0x177a186c72502e7 0x440954317905a 0x12a42ba85ca8023 0xc6630a88cc8257)))) (q (q (q (w 0x236a191ca19129d 0xb4c19143198632 0x18402f800c8647 0xc2c14e400d80c6) (w 0x16c2070c0e103fe 0x19c1d085630b76 0x6fc416800d009a 0x72c2f880e100ca)) (q (w 0x26c191824b02aa 0x934050877102d6 0x1772006c2d304fe 0x13400685db07aa) (w 0x28404d83230396 0x1dc4125824d02d6 0x5aa006c2d304fe 0xf4c2d540e18972))) (q (q (w 0x10da0dfc4370876 0x14ec3f3432387a6 0x1f4420787868653 0xcbe2fa85c6865b) (w 0x1164275433184f2 0x178c0f885e68673 0xd9626185dc869b 0xae015802d04b5)) (q (w 0x1d32016ca0d15d9 0x1b1212dc5e710d2 0xdee052837788ca 0x11c21bec54f0f6d) (w 0x10fa1c3c13f08de 0x18416d43a187a6 0x1faa02fc05f00c6 0x164c40440618a92)))))) (q (q (q (q (q (w 0x542dd852a80c7 0xf0e18482da8783 0xf262d385a905b5 0x25d21f6c3090535) (w 0x131421d43f98252 0x1940f640a7814e 0x144c15641ed843a 0x6ee0dd82a0855b)) (q (w 0x2a020c9c1931001 0xb3414d43fb8576 0xb2407d804c87fb 0x236c2cf40fb853a) (w 0x1ff42f387030d76 0x104c0fb42c98fe2 0x10264188790880f 0x343098509080e))) (q (q (w 0xbb4164840f143e 0xdfc1ea82cd062a 0x123c26785f10b76 0x1f2a203c95502d6) (w 0x101c3f58543081e 0xc542dd82ed0592 0xb341bf85f107aa 0x5ac267848f12aa)) (q (w 0x17942ca893c8593 0x22fa18ac2f710de 0x6f437888d911e2 0x181a1bfc7c90fb2) (w 0xd04068863f0e16 0x101e3478691035a 0x5e6111817908f5 0x1f342dd86790fe1)))) (q (q (q (w 0x16ec3958a8a881b 0xb240de87b9081e 0x1ea439c441582d6 0x9840ba8863038a) (w 0x1e6220bc2f70446 0x13ac1d784170812 0x11dc3b1833d09d2 0x1a3c35d8619035a)) (q (w 0x1c1434d86610c26 0x22b437f86fd0e06 0x1f2c33c87e6875f 0x19e43df43af875e) (w 0x16ec37883af0f6e 0xb240de8289081e 0x5ac24784cf001a 0xd543b043af882a))) (q (q (w 0x1bf41a980ad0c26 0xbac49181750dfe 0x103c20642eb915a 0xd562478415075e) (w 0x11dc06883470d3d 0x1bf40f0868f035a 0x2bc056814d0cba 0xc5417b8979115a)) (q (w 0x5d4111826111ae 0x1c7c3f287bd0fea 0xf6434541e18e82 0xc5610a84e901a2) (w 0x19ac17a802b080d 0xd041d883150d72 0x88c34881ad08ee 0x1abc48988830d1e))))) (q (q (q (q (w 0x98443984510946 0x123c16481bd03c2 0x101a015c28902d6 0x158c2c8800f015e) (w 0x1cf43e084770726 0x244c35784a30056 0x7842e984511106 0xb241aa84cf037a)) (q (w 0x88c144816b091e 0x1f0a015c68f10e6 0x4b410988ad14e2 0x114422484eb0156) (w 0xac35186b70dfa 0x123c16481bd03c2 0xdd2015c28902d6 0x7141ed85531456))) (q (q (w 0x58c46c840109d2 0x184c35d8619088e 0x1bfc38187050cd6 0x21cc32f8913115a) (w 0x248c22882f712fe 0x1d7c3dd87eb04c2 0x784111802b0e36 0x5ac24782c9037a)) (q (w 0xe42d0402b8512 0x1f244a1817f0b76 0x1aec23b88d90726 0x22b437e87030d1e) (w 0x1f643eb87df0fba 0x34247802b0f72 0x133c1aa85d30592 0xae143816b037a)))) (q (q (q (w 0x1f0c3db845d0f7d 0x3f410e417f8f7a 0x11cc0bb80ab018a 0xdfc46b81750072) (w 0x1f7c3ed82610446 0x256207ec2870f72 0x3d414e407980f2 0x19c034830b12ea)) (q (w 0xa1c01c847300f2 0xa6c091830a80cf 0xbac3f340f58542 0x5fc0bc87230e86) (w 0x19c2ab81bd0de2 0x123c14480fd03c2 0x133c1aa85d50592 0x16ec015816b037a))) (q (q (w 0x2ac4e487908057 0x1aec22488d909d6 0x22b437f87030c26 0x1e743cb878f08a2) (w 0x34247802b0f26 0x5ac0de84cf0592 0x1ff418c87ce8057 0x28c083843a80cf)) (q (w 0x41e1e8843c81fb 0x48e2b283f30ad1 0x5e611587350e6d 0x172a0bfc50f0301) (w 0x9fc18941e18992 0x2860508604843b 0x176a164c3bf118d 0x141a058c5dd0162)))))))) (q (q (q (q (q (q (q (w 0x3ea175c13f08de 0x1e6207dc3d50462 0x17a17ac5bb0446 0x131c42a408d811a) (w 0xc56112862e8627 0x233218cc399072d 0x11ac00343418922 0x5044ba435582d6)) (q (w 0x17bc06d803b01ae 0x1dfc05a80b706aa 0x2d600d84b9086e 0x2d40ae821313a1) (w 0x35c06d81410b76 0x12e401d84370efe 0xd542e183550bde 0xe4c3b484848077))) (q (q (w 0x15b42a0855b0f0e 0x1f44210881f0bbe 0x29cc37e862b0a7e 0x12e42dd8aad0ffa) (w 0xec28583550bde 0x200c2dd83828077 0x170c00d403b8076 0x2d601d873f01be)) (q (w 0x40c0eb824905cd 0xec2e1873e816f 0xee0b580b5102a 0x5062dd80b59386) (w 0x50452988e70b99 0x50615285bb0076 0xeac1f3803907dd 0xfec1b342138696)))) (q (q (q (w 0x194c4e1824987ee 0xec2dd85f514a6 0xbcc1af805e86ab 0x2241aa8a831436) (w 0x12bc2e380df0efe 0x5ac2318299162a 0x59c0d040df8282 0x17c10c80390283)) (q (w 0x1dfc1ae85ab0112 0x59e21b843b06c2 0x17ec0b3848f0421 0x294c4ea84670b8e) (w 0x16ec06f803b016a 0x207206fc28702d6 0xd842d54167814a 0x283421b843b0efe))) (q (q (w 0xbce452823e82d7 0x248448f834d02e5 0x1a6c43788890d6e 0xc5a0b9c69710e6) (w 0xec25c801b0146 0x3943d8435588d6 0xd84152881f0482 0x6c40a8355011e)) (q (w 0x11cc50489790fd6 0x88c2dd87fd0a12 0x19d2072c7c304c2 0x21421bfc5dd099a) (w 0xe0e13082230cd2 0x1a54401801109d9 0x103c196817b0706 0x11443fa85ef0446))))) (q (q (q (q (w 0x8cc07287df1492 0x1f0c1c085bb0ffa 0x19a4060880682f7 0x9fc239840f0ae2) (w 0x1ff4284800d0f62 0x2cc3ef43838b76 0xe0c2f787f508a2 0x5ee239817b0f3a)) (q (w 0x1c4437e80b3100d 0x341c187b10a12 0x1f0c23985bb0ffa 0x88c13084ac8167) (w 0x1ca427b8a09159a 0x1f0c3fe876b0e8e 0x1e740728a4902f6 0x2ce40585bb0166))) (q (q (w 0x1d4a072c65b0f0d 0x25c40c540f781ee 0x11cc24d87df0832 0x16ec3fe85090f86) (w 0xb720bdc0b3091e 0x1a1c3ce818b811e 0x1fac014838395a2 0x11cc2dd85fb02f6)) (q (w 0x103c05985c90f86 0xe0c2fd417b81ca 0x1f0c23985bb0052 0x39420780b30b92) (w 0x4b432c806e8707 0x189c30c890f022a 0x1bdc047816502be 0x22e40e082f30de6)))) (q (q (q (w 0x1ca415d822304c2 0x3940c887c30e8e 0x142405983830fd6 0x1be0bd85bb0ffa) (w 0x252450d818f0405 0x292c2b68573054a 0x25e4115899f03f6 0x5ec037879d1412)) (q (w 0x1f0c2dd87fd0a12 0x1fac07280390166 0x6427c406f8706 0x11cc2dd87fd0f3a) (w 0xcac471401980de 0x1bf43568a4b0b8a 0x1a44313899305da 0x88c119841912f2))) (q (q (w 0x1fd424a82850032 0x1bc2f8880b0bea 0x13e42dd87fd0a12 0x11cc2e385bb0ffa) (w 0xda00cc06f050a 0x16441b68325031e 0x179c2f18a8705da 0x15043c3803901be)) (q (w 0x643f587fd0466 0x1bf403782850b76 0x29416c824c8167 0x1e72072c285005a) (w 0x16ec01480e50166 0x2ce03780190fd6 0x181c10c8acf0c41 0x4560ad815f0a22)))))) (q (q (q (q (q (w 0x2c6422981970b89 0x50c12280370386 0x1ca431b8607012e 0xde01c879d0e8e) (w 0x45401b8ae50c41 0x255c20d841d0d9e 0x3bc2f887f51016 0x1a442a08787065a)) (q (w 0x88c05988790cbe 0xe043b587470e52 0x1e743fe85090846 0xa4483828501ca) (w 0x1bc00c87eb0b76 0x1b542aa85628033 0x1ff400c89d2806f 0xd2c01b40198b76))) (q (q (w 0x8e011811a806f 0x1be05184bb0875 0xd32059c0190a09 0x116436e810f10de) (w 0x1e1c00a879c81cb 0x64404826b04ca 0x116405985c1021f 0x120a08ac0191012)) (q (w 0x640ca411b802a 0x1544b941438f0e 0xc0c31483b90d26 0x1ca411184a300e2) (w 0x1e1a02ac76b0e8e 0x1543ce80150a8e 0xe04187837306e2 0x1aec33386df10e6)))) (q (q (q (w 0x2924442810f0dca 0x202422c88b100ae 0x2cc23487df0032 0x202202ac1150dba) (w 0xdd2038c0190236 0x4cc1ed86430d06 0x244c19c84e902c6 0x101208dc45900ae)) (q (w 0x56e3b587470772 0x190c04782270bd5 0xdbc0968133017e 0xe40f7815b122e) (w 0x46c24f81430502 0x1c43ce82230946 0x1d1c394805700aa 0x197c4398381061e))) (q (q (w 0x1aec333886f0dbe 0x221408780ab0dca 0x1b7445889a11492 0x2cc23487df022a) (w 0x15600c880908b2 0x115420886f911a9 0x104422a888880e3 0x115421888d48167)) (q (w 0x28d43ed40bf8822 0x4562488214821f 0x17a044c08900bd 0x26c02f40dd81ba) (w 0x27604e805e8137 0x17a04cc09900bd 0x27c02f40d981b2 0x27e3ac803a80bf))))) (q (q (q (q (w 0x60208dc45104e1 0x24412141338c9e 0x1fc39741438452 0xbe42f2407f90e6) (w 0xbec2f3415b8b32 0x21ec00485e482c7 0x264ca812b0c3a 0x12a403883bd0b95)) (q (w 0x1c646a86df10f2 0x247a095c2811461 0x40c416416590de 0x68401c834a82f7) (w 0x6bc05b82e703a6 0xd5425c88150036 0x6e235806f050e 0x10dc2ee82c50bb1))) (q (q (w 0x2de2f784c308c6 0x2f61bf80bd1249 0x63e24a861b1055 0x3c20c8c5bb13bd) (w 0x36c14e40f1845a 0x28141cf41958612 0x59e13d8166832f 0x1bcc37f891f0515)) (q (w 0xac414d81908383 0x36c42541c3854a 0x122c1f882da83a7 0x74e0e981ff0912) (w 0x1f1a0fdc99b1001 0x29ca101c7bb092a 0xf4c3ab42158b76 0x17bc58983650392)))) (q (q (q (w 0xa5c16741c98986 0x130c2f780b71626 0x1e0038028816f 0x1dc2113c6e90b61) (w 0xa401680a510fe 0xd84168402d84fe 0x8b60528771087a 0xd44274834900ad)) (q (w 0x172a122c91308a2 0x9ae29d8579146a 0x9c60eb81030099 0x1762145c4af0ba1) (w 0x285c1bf429795ee 0x156423b4297852e 0xeec27084848537 0xb1619f839c8563))) (q (q (w 0xc1c10083a315cd 0xb3e1ff84e88403 0x1e2168c85b05b5 0xce01c803300d2) (w 0x1e623b855900ad 0x217a16cc5f31239 0x21e44d682650a46 0x21e413642e78cbe)) (q (w 0x21e4136801885e7 0x1d2c396882284db 0x9b41798808865b 0xa5c39f426d85ce) (w 0x10f407e82b685cf 0x2740a0804c81fb 0x1be143806f0072 0x22520a0c0d703a5))))))) (q (q (q (q (q (q (w 0x225a143c04d140a 0x6d415042b788c2 0x14ec39042f38b72 0x26bc0b68a268673) (w 0x3ec2ed433f814a 0x19b21a4c2cd136e 0x4a409381970432 0xa0409f838712ea)) (q (w 0x15243b541978072 0xd542dd876e86ab 0xf4020833886ab 0x13c028803f00a6) (w 0x238201ec3550ed6 0x5442b2403f8952 0x14d40f64027804e 0x6840c28a0a8083))) (q (q (w 0xe72027c32b033e 0x19407a40518d1a 0x19629d874680a7 0xa423185ef000d) (w 0x1942dd8742800f 0x54635b84e880cb 0x1943a585490e8d 0x154400a827280cb)) (q (w 0xa4c07480d283db 0x248418640d3851e 0x1ffa139c065069a 0x1eca147c7b312fa) (w 0x12bc01442938456 0xcae1e3804c861b 0x38616b80e10281 0x23b42458587037d)))) (q (q (q (w 0xb9c2e188150696 0x16ec014803b0972 0xdc1a58a908283 0x5042dd8029086e) (w 0x1aec46c80188283 0x1db457341bf8e06 0x6fc3838191159a 0x16ec014848f096e)) (q (w 0x27741d38a9085cf 0x2b9c183830905b6 0xe9404443098b76 0xfd41e98859087e) (w 0x14bc47682b10dae 0xc2402583a31402 0x502158c5bb0052 0x1cc01482e708d6))) (q (q (w 0x1dea0a0c5bb1082 0xb20a0c14101be 0x5c40ee42e78b76 0x6c42e381c30642) (w 0xd441ae8089050a 0x123c21b843b03a6 0x92447485cd0596 0x24241738653149a)) (q (w 0x854233816b0096 0x1b0c2c48a5301be 0x2ab437e88790dfe 0x16ec01d80290282) (w 0x50201dc5bb016a 0x225205ac5bb005a 0xe4104416b896e 0x10ec1588a79074e))))) (q (q (q (q (w 0x50401d8467086e 0x5c604f85bb0052 0x5c450682190065 0x16ec014814108ce) (w 0x15b426b89be8067 0x283457f8a6d0b22 0xb6c1d382ed091e 0xb2c0ca8ac1060e)) (q (w 0x27c01980050322 0x504233816b016a 0xac401d85bb0052 0x2d401980050322) (w 0xcaa002c03b013e 0xce2dd802901c2 0x103a04fc15d0031 0x1d400281410bf6))) (q (q (w 0x2d4019801a816b 0x119c0b5803b00ea 0x142dd80290282 0x162dd8141005a) (w 0x63413882270111 0x252410085650746 0x1c41788ed149e 0xa2c16d81b90532)) (q (w 0x16ec1868a8f0052 0x261410386d08037 0x1340ed82f31582 0x6e451c801b07a6) (w 0x4340c8828b05b6 0x2c5414c80070ca6 0x16ec1868a8f0052 0x16ec0148ad1000a)))) (q (q (q (w 0x89c174402d800a 0xe8c0b48a1b1282 0x20bc476833100be 0xc345478299000e) (w 0x16ec0148463014e 0x28b4496403384fa 0x29c13e803307a6 0x16ec0148463162a)) (q (w 0xdc36a806e8067 0x754016829908c6 0xa458a83d30b1e 0xde00285bb000e) (w 0x157c1038ac1035d 0x163c0ed80370b62 0x118c58a800707a6 0x16ec1868a8f0052))) (q (q (w 0xa9c1ca4007800a 0x3bc54082610ce6 0x23b400d834b0322 0xcc3298223000e) (w 0x23c58a830d005a 0x16ec01480050532 0x16ec06f809e800b 0xf430e4005800a)) (q (w 0x6e01e8832800f 0x10a014c03d0c41 0xf4312402d807a 0xde01e860c8067) (w 0xee032803d0c1d 0x10e01e80650c51 0x17e032803d0c59 0x1be032803d1041)))))) (q (q (q (q (q (w 0x181a044c0650bfd 0x194304409f80ca 0x2d6032860a814f 0xf7206fc0650771) (w 0x112070c065007a 0xf4075404580ca 0x19442240eb80ca 0x19401e820e81df)) (q (w 0x1ee01e807a8283 0x1d920aec03d0aa5 0x194298416b80ca 0x19401e864882e3) (w 0x60e01e8182831b 0x166032803d00b1 0x26032803d0011 0x1fe032803d00fd))) (q (q (w 0xc620b9c06502e5 0x7020cac03d00ca 0xcb2032c065007a 0x118c197403d807a) (w 0x6bc1418074835f 0x17740bd80b6835f 0x17bc0e484c30bb2 0x25e205bc4630d8a)) (q (w 0x5ee40087ef0a12 0xbdc32982231172 0x7064a480f48363 0x9fc011822d0dd5) (w 0x2dc2608463067e 0x30c0bd4023954a 0x984247843b011e 0x8c32981b10446)))) (q (q (q (w 0x2b3417b86fd10f2 0x16ec0d780b71502 0x7da011c463000a 0x1fbc3d085090832) (w 0x10c00340b79002 0x642dd89ce8087 0x16ec03980190a86 0x21e4135880080e7)) (q (w 0x1f6c00c85e70dfa 0x117a061c5bb000a 0x2aac00c80c30bde 0x14ec03980230b76) (w 0x22400340238032 0x287c335807a80e7 0x11dc38381828187 0x1ab437986ff08f2))) (q (q (w 0x8e447802282f7 0x1f9c400810f02f5 0x6fc14d811a821f 0x9643f887e7015a) (w 0x1984131886b108e 0x1bf434786ff0cd6 0x103c03341838d96 0x60c28487f10fce)) (q (w 0x243441640679602 0x123c033827910c2 0x8c2dd89091236 0x19e00c85f1000a) (w 0x16ec4848a1d0eed 0x60e4f585ed00ce 0xbb417e83490321 0x19e03381af8be2))))) (q (q (q (q (w 0x2a120d8c5090ff9 0x6c42ca87db00ce 0x60c10a8a1d0b76 0x19e0c88993035e) (w 0x86c08082850675 0xbfc02383070162 0x246c033802b059a 0x60c2c88215143a)) (q (w 0x6bc2f88023000a 0x19e20c87948057 0xac00c84190651 0x87a015c0050b76) (w 0xecc1f240b18572 0xffc044800709d2 0x111422181c50162 0x9840ae859502fa))) (q (q (w 0x7943f589ab08fa 0x1f9438d87e70f76 0x19c20c841d0836 0x1aec37f866b0cc2) (w 0x2b3438286190e06 0xd1c053864080cf 0x124c31d847701a2 0x90415385090fce)) (q (w 0x7140588007012e 0x2bc0568b030c6a 0x1a3c12b8259029a 0x98458140a78846) (w 0x16ec58040a7814e 0x57612e844c8163 0x14542898089015a 0x3ba044c6130cd6)))) (q (q (q (w 0x2243df847d015a 0x198400285bb014e 0x1c52044c6270cd6 0x2c4044801f02ea) (w 0x1fc2044c6270b7e 0x186437e80890a12 0x1bfc03386270e0a 0x1401185bb159a)) (q (w 0x2242848aaa8113 0x2b3437f80670c4e 0x19e00280230b76 0x175406040898056) (w 0x11ac13f8aa50ee6 0x236403c40898112 0x11444d08491015a 0x1c8c3f887e70fb6))) (q (q (w 0x1a3c37f86130a12 0x2b3438186bb0dfa 0x1400c81bd0b76 0x2240de86270046) (w 0x16ec0158acd0dfe 0x27bc17a402b800a 0x8ac0c8800d0446 0x16ec329400d8056)) (q (w 0xf7c01680508057 0x15fc2be80e90686 0x172c2e7847908ee 0x1a3c43c815311ea) (w 0x11ac07f8aa480a3 0x14403cc773014a 0x3c4a9801f0032 0x184c37e84190b7e))))))))) (q (q (q (q (q (q (q (q (w 0x3401185e30dfe 0x41c375400f800a 0x9e44b88277014a 0xbc03a4089801a) (w 0x22403ac6f1005f 0x8c2dd800f089e 0x280c01787d4801f 0x184c00788010ff2)) (q (w 0x10642dd85e30dfe 0xd12007c023001a 0x23c0288a6f058e 0x5cc309842d00ae) (w 0x1c8c3f8810f0fb6 0x106418780190b2a 0x140a9800f03f6 0x8c006802b00ea))) (q (q (w 0x3e01580790b76 0xbe00285bb0199 0x2442ac400f801e 0x1c8c0f089e3129a) (w 0x15e42c58841052a 0x88c2dd80190a76 0x54c007802f0832 0xe040118005001a)) (q (w 0x1adc37e827280a3 0x25e43488627060a 0x1d611185090832 0x1c7c199807f0d45) (w 0x37a03cc6f100ea 0x1bfc49081110606 0x1f24309818f08ae 0x13dc03c87d91516)))) (q (q (q (w 0x1e618786f10832 0x1f6c3e781731199 0x14437880790fe2 0x3401185bb02a6) (w 0xbc20c830f000a 0x2c5c1914051801e 0xe4c2b186a70da2 0x23a40f082110b22)) (q (w 0x3423580190af2 0xbc24a80510832 0x14601185bb0fe2 0x8c2dd84951081) (w 0x184c0ae4079805e 0xa7437f82ed0cd6 0x11e415280c911c6 0x106443c868f0b9e))) (q (q (w 0x1bf4296844c80ff 0x1fe20c807f0d46 0x1bf432b86f30015 0x1fc348862f0c4e) (w 0x106411181eb0322 0xbc03c85bb1082 0x2e007802300a2 0xb0c16083b50051)) (q (w 0x172c2e78477013e 0x21e434782ad0a2a 0x22637f86fd0c4e 0x2b404488ef0031) (w 0x16fc03c800b003e 0x144111802f0832 0x2dc37f400b801e 0x8cc00285bb0326))))) (q (q (q (q (w 0x2e006800b001e 0x1dcc05280fd1549 0x268403f87da801f 0x16ec11780ad0d22) (w 0x6f437f86130dfa 0x8c002800d02a6 0x254010889a8033 0x18fc3208637006e)) (q (w 0xc2c085801901a2 0x3241da829d03fe 0x1bfc34d847908ee 0xa940c881bd0d1e) (w 0x1bf443c81530b9e 0x8c006800b000a 0x1144574824c8033 0x643ca87d704fe))) (q (q (w 0x22e415282bd057e 0x54c4f2899f0b9e 0x1a6c011800d000a 0x22b437e88790dfe) (w 0x8c002800e8033 0xb72007c46b001a 0x143ca88b903ea 0xaa010c00f08d6)) (q (w 0x3c01084951172 0x22b437e88790032 0x1e3c11180668033 0x860058019001e) (w 0x11cc37a86bb0489 0x20ac15287b70b9e 0x23c13f8613049a 0x1d4397878f02f6)))) (q (q (q (w 0x843dc845102e6 0x1eec3df82030832 0x142dd80190e2a 0xd3a00cc00d0016) (w 0x474026835b070a 0xc2c0e581550136 0x7fc150824d0496 0xe4c13f821d053a)) (q (w 0x15b43cb82a50192 0x173c23c847708e6 0xccc4cf807b0f56 0x1fc438f8153099e) (w 0x19ac3f284190b76 0x1a3c43c86ff0c26 0x643de88ad0dfa 0x14011800d0016))) (q (q (w 0x3c06187968043 0x1ef420c82f70042 0x6438f87e50fe2 0x2c01180050b76) (w 0x1bfc00780b68033 0x1400587c7115a 0x3e00680190b76 0x3c0a982450fc5)) (q (w 0x1a6c30986bb08e6 0x115c37f87030faa 0x1fbc0b788ad0832 0x6440087f90f8e) (w 0x14011800d0016 0x2c2c3c440058b76 0x2304406400b8e8a 0x3e0318804801b)))))) (q (q (q (q (q (w 0x6640282650f35 0x422007c215001d 0x1a2403740218146 0x174c549882c8047) (w 0xbe13d82528057 0xe72028c81f0bbd 0x1a1402f40238046 0x69c0d2819480c7)) (q (w 0x52c0a781f280cf 0x1e62cb806e80eb 0x94270811f0189 0x7440cf402587d6) (w 0x484062407b833a 0x2840b3407f8232 0x2062044c03904f6 0xa0402d409588b2))) (q (q (w 0x56402e801280b7 0x4e04e85c90b7e 0x43402ec0390335 0x4c52d89f71022) (w 0xdec04e81d503b2 0x2542df89270b1a 0x20b2009c35d07a6 0x113c21b80130146)) (q (w 0x177a009c0950986 0x14aa050c0950986 0x4e2df80a10026 0x1fd202dc0a300b5) (w 0x2d409940a18af2 0x2440498072814f 0x10b4073847880e7 0x1a3c37f869b093a)))) (q (q (q (w 0x126446440918dfa 0x36414e409386ae 0x10b41a980588163 0x184c43986ff1192) (w 0x39c06840598d46 0xbdc07b407d80fa 0x1704272831a816b 0x1bfc38288930c32)) (q (w 0x2de13482f7115a 0x24fc22780ab0e99 0x10a060c27b12be 0x170436e888900e2) (w 0x1403087ec8087 0x11a40448aec80c3 0xf0a044c01500e3 0x88c0f740c3860e))) (q (q (w 0x3660da8874819b 0x295a073c0951119 0xae412040e9814a 0x3f60c887b281ef) (w 0x3fe09782fb0635 0xa7a083c3d50645 0xa5c2ea8919036a 0x1f407b80d08217)) (q (w 0x44c1a3809f0c7e 0x1a3c23c84770102 0x1bf400f814d0cc2 0x5d415488d70dfe) (w 0x7e1118261115a 0x18ca040c22302d5 0x1942f140d182aa 0x19c2ad40658dfe))))) (q (q (q (q (w 0x1451f40678aba 0xee01d86cc81ef 0x1ac2086c40b0715 0x143c0c6410f800a) (w 0x22440b41118a1a 0x144084113800a 0x47e00287fe8233 0x1f82090c0050f3d)) (q (w 0x144074133800a 0x54e00287d28297 0x20220aac0051019 0x144024159800a) (w 0x59e00285fc82bb 0x1cb20b5c0050f89 0x143fb416f800a 0x5ee002878882eb))) (q (q (w 0x27e20bec0050bf1 0x1440b4183800a 0x63e0028a5e831b 0x1e120c8c0051025) (w 0x1455d4193800a 0x66e0028ab2832b 0x14aa0d2c0050b6d 0x1415741a7800a)) (q (w 0x6c6002828e835f 0xa4a01ec0050079 0x1400641bd800a 0x2e002800a801b) (w 0x620dfc00514fd 0x9b437e4005800a 0x1c5c0b740198e0e 0x726551811e8387)))) (q (q (q (w 0x5aa0e8c9050265 0x206c0ac40a98152 0x44e089814a83a7 0x16a0e3c461038d) (w 0x12c105405b88d2 0x14e1f6805283ab 0xa1a00ec01d00e5 0x104c048407388c2)) (q (w 0x13e193804e8123 0x3320cbc469032d 0x106402c40cd84ca 0x7761d1806080b3) (w 0x1820f2c3a900c1 0x12bc03041eb874e 0x7ce258806083df 0x1820fac4b300c1))) (q (q (w 0x136403041fb896a 0x80e26d80608403 0x182103c4bd00c1 0x36c03042098972) (w 0x35e06b806081b7 0x182105c48100c1 0x12ec030420f897e 0x85625b80608423)) (q (w 0x18206ec0dd00c1 0x1214030421b8912 0x1862458060843b 0x22210fc47509a1) (w 0x16cc0884089867e 0x9a4133817a8223 0x11dc34482c4844f 0xedc09784e700de))))))) (q (q (q (q (q (q (w 0x5742b78158825f 0x125c06582908457 0x2662065c68f0ce2 0x179a116c121037e) (w 0x82403080c9142a 0x8740928060845f 0x8ce2488476824b 0x176c2ec820710a9)) (q (w 0xa840ff80d08483 0x91606e806081a3 0x86a124c0db0539 0x132126c0db0406) (w 0x86a0f9c1f303f6 0x7d410e41fb81ba 0x5644a5815484a7 0x1a94031425782ba))) (q (q (w 0x178c1a689970d8e 0x182031c41908b2 0x21d4283425981ae 0xfe4281425d8be6) (w 0x80410e40c5818a 0x7ac2b1426183d6 0x8640ed8ae284c7 0x844fe81d084cb)) (q (w 0x3f424780d50492 0x4fc43c826d0b96 0x182010c121037e 0x6ec084809903ca) (w 0xf3c12e409981ae 0x3562f982650b1a 0x13c2058afd0b1d 0x2c5a124c5030a02)))) (q (q (q (w 0x4a4124823115fa 0x11bc1c38975023a 0xe42118c039027e 0x584226424987a6) (w 0x1b4c02f82550d0a 0x1bf4443891f0bce 0x2120b0c5b30d46 0x9410d80ad0192)) (q (w 0x123c11d8469013e 0x2b944ab81330052 0x26cc36785cb0b9a 0x58443988791276) (w 0x16cc286850f0a3a 0xe04111816f04be 0x149a014c53b02ea 0x8e4340808586b2))) (q (q (w 0x2b944ab841b005a 0x21e434886cf0b9a 0x9220b0c9e30d82 0x68410c858f079e) (w 0x3f417686fb004e 0x178c38385e70b22 0x4cc23481610dfa 0x5542c4802913c6)) (q (w 0x5640b7856d04be 0xe41c081210446 0x16c099402782ea 0x57412a882d1342) (w 0x1a8c37e88c70bce 0x94109821c8053 0x16c2348437105a 0x104420c81330412))))) (q (q (q (q (w 0x22c08442138072 0x10bc247808f127e 0x16c0e8814b1192 0x147441682e10276) (w 0xa44398691035e 0x48411181bf04be 0x97c109800b02ea 0x2c043802702b2)) (q (w 0x3542c44027837e 0x8c40c84029827e 0x9c237802905be 0x2c04381bf04be) (w 0x3560838854804f 0x100c24a893b02a1 0x54c0ac8175031a 0xeb4011410782aa))) (q (q (w 0xe4c43786d1123e 0x16442cc85970a1a 0x23a44f081e10dda 0x155c0aa81590b96) (w 0x2b401e40238832 0x9c0d3403d815e 0x2be11e8526804f 0x386181830501c1)) (q (w 0x1340cb804f15f9 0x25d40948127038e 0x5460ee804c8213 0x2b8c2f0821910e9) (w 0x5442b141978be6 0x71e2d3826282a3 0x247c2f1859701bd 0x1e42f140df8da6)))) (q (q (q (w 0x1e20f0c6d3123e 0xb2c05840798b32 0x7940ee80c305b6 0x216c4d2856303d6) (w 0x30c1058ab88163 0x2152105c1b514da 0x65c18982eb0816 0x6bc4c941978be6)) (q (w 0x3f40e880870822 0x6fc01385e1059a 0x109c0ce4213810e 0x84c035c06b0ad2) (w 0x1784166803904be 0x9c0d38197139a 0x67602581bf0016 0x672109c0870321))) (q (q (w 0x6760d383cb158a 0x484111844b0009 0x8cc0ee4231810e 0x15c351868f0462) (w 0xe2c0a583690822 0x5d401c83d70726 0x9c00581a7032e 0x7440ce8087037e)) (q (w 0x1afc057842e833b 0x6bc18a86230c2e 0x52c208806b0456 0xe4090822304be) (w 0x6fc0058027032e 0xf140e8808701fa 0x12c0d3819d06a2 0x6fc01385e1059a)))))) (q (q (q (q (q (w 0x46a025c1a70842 0xcd416680fd05fa 0x4dc047893f024e 0x52c1b482db040a) (w 0x84c05d838b0172 0x132c1e683d103a2 0xe412f804b091e 0x9c0d3819702ea)) (q (w 0x12e04381bf0016 0x52c1b4805900ad 0x74400580390716 0x132c10383cd07a2) (w 0x9c0d38197091e 0x66202bc1bf0016 0x1084099406b82ae 0x25bc46340af8822))) (q (q (w 0x4841118005035e 0x13c18b8005810e 0x12c024803902b2 0x2c10980af037e) (w 0x12604381a700ae 0x113c05580590e99 0x4ec082895f127e 0x882025c48f043e)) (q (w 0x71c57a82db002e 0x82a00bc0390176 0x6c403580578246 0x104400281b3002e) (w 0xe4043815904be 0x215401381a7032e 0x124107804d0432 0x97c02581bf0016)))) (q (q (q (w 0x2c01381a7032e 0x5e0e881bf0092 0xe4063843507d1 0x2374085404b88d2) (w 0x264c17686ad01fa 0x10644bc8627000a 0x123c0ac81210446 0x16604380170412)) (q (w 0x6bc50383c9023d 0x12c09b80590a12 0x16c024808704be 0x9c0d38197002e) (w 0x1442025c1bf0016 0x246410c804b0396 0x2c0d381bf002e 0x6fc02488550bbe))) (q (q (w 0x13d406f4017804e 0x128c11d88e50b9e 0x10442508173085a 0x6fc18781d10296) (w 0x5c0aa81590242 0xb6a024c08702ea 0x12540e3821b00fe 0x1c1c07e404b891e)) (q (w 0x1bb42c8886f0162 0x12c2e5802311d2 0x6442bc80bb004a 0x97c0ba804908d2) (w 0x4841118027037e 0x56400581a70072 0x96043801702aa 0x1c1c07e80230161))))) (q (q (q (q (w 0x16442ca886f023e 0x6fc2e588e90dda 0x5640908223004e 0x15e4043801702aa) (w 0x21c00b815502b2 0x1c1c04c80fc804f 0x840e886fd0936 0x13c57e804d00b6)) (q (w 0x140420581910af2 0x4a4013848f0aee 0x11bc1c38975024e 0x6fc12f8025027e) (w 0x56400581a70072 0x86043801702aa 0x840ac84110009 0x4241c34005810e))) (q (q (w 0x11a402d8039027e 0x178c0b086fc804b 0x14099802502ea 0x8ac0078191035e) (w 0x2c0df825f0042 0xe04090822302de 0x21c00b8155034e 0x1654058811e800b)) (q (w 0x2e2c88159001e 0x10ca00bc1eb0439 0x10840d3402186ba 0x56403b88c6804f) (w 0x9e26580268093 0x246421d81030bbd 0x5aa025c58d009a 0x5aa027c2270ef2)))) (q (q (q (w 0xb4c3b8405986fa 0x93c0b4808c80d7 0x132c064843f06be 0x1dc415287571252) (w 0x22b437e867101fa 0x224052805904d2 0x16612f806b009e 0x13c044826906f9)) (q (w 0x1fe171802e80ef 0x182043c0ab00b1 0xbbc02c825b0116 0x1dc0b580fd010e) (w 0x1fc48c843f0696 0x2241bd806b0226 0x16612f80a5009e 0x1772030c361083d))) (q (q (w 0x19c117406b82ce 0xc6c07f80fd0262 0xbdc0b782a505a6 0x294017406782ea) (w 0x59c03385dd1232 0xe4c11581af00b2 0x18642a6817b00da 0x199437e862b0e0a)) (q (w 0x5640ae816b05ee 0x2f2017c37b001e 0x1ca017c02f02ce 0xba033c2e305ca) (w 0x294030402f86f6 0x1c4454a8a7480c3 0x231c3e140778bce 0x223203bc0770f82)))))))) (q (q (q (q (q (q (w 0x118421d407f83fa 0x253c0fe40878986 0xc7c4a880e705da 0x164052808701d2) (w 0x69a043c1a7005e 0x1ec2033c08700ce 0x7f4445408b85e2 0xb4c02c807e811b)) (q (w 0x1840178067031a 0xbe04387570996 0x85a02cc86f1569 0x6240db406190de) (w 0x3d436e806910de 0x73c04e85c100a6 0xd742ef801303b2 0x108421b881f0096))) (q (q (w 0x119400284c306ee 0x4a025c02f034e 0x170421d808f0c8e 0x1dc37f86611126) (w 0x130c0c1804b0f1a 0x4e232802f000a 0xa5c210802b00a1 0x46402e810e8057)) (q (w 0xc5c0eb809d1216 0x10dc051804d06ba 0x130c01783770842 0x130c009802b08ca) (w 0x29a009c1a708ca 0x215c0f481490a76 0x8dc315816f0a9a 0x2b40ae86650dfa)))) (q (q (q (w 0x219c37f866b08fa 0x140ae800f0cca 0x88c0ac819b02d6 0x12e01780130242) (w 0x8b450380610cb9 0xc5c03982a7039a 0xac04780a301fa 0x69c23284c306ee)) (q (w 0x4c017812102d6 0x22b43de40138096 0x12e0cd85e68057 0x1aa028c167052d) (w 0x108440f40538412 0x69c029c20900a6 0xe6c075405d8026 0xae437802a80c3))) (q (q (w 0x1064031800100c1 0x2224028859b155e 0xa240d383810832 0x7c445886df0d1e) (w 0x1b7443785e70bc6 0xbc0df80950b82 0x170436e802b0026 0xbc00981bf012a)) (q (w 0x4c029400180ba 0x1064154816a8057 0x6bc01781210056 0x4c0288001034e) (w 0x860f280208003 0x2542e080010119 0xae0178013037e 0x82421d808f0459))))) (q (q (q (q (w 0x4840b580fd054e 0x202028c469005e 0x25e406580cf0a1a 0x1984338818f00a2) (w 0x108c38886ff0dfa 0x4c0ba816f034e 0x3f415382f1044a 0xac090816b0002)) (q (w 0x14340534001805e 0xae04a869c8027 0x6ea017c03b0b49 0x207c02681fb01ae) (w 0x7d412981dd03ca 0x14641681508077 0x14e16d80db0435 0xea02ec5a90b4e))) (q (q (w 0xee0fa805d008e 0x169c02e820305b5 0x35c0ff405d8b52 0x11c02882db05ae) (w 0xec02e82030402 0x71400e403b83ea 0x19ec32e842f0126 0x143428784130d2e)) (q (w 0x22a406c81c080a3 0xd6c086405d85a6 0x76404d85ab06f2 0xe412589ed01a2) (w 0x43c169827b14ae 0x5b451e4061834e 0x22a443a810f05a6 0xb4c51e406180c2)))) (q (q (q (w 0x186030811880c7 0x19e0ac819b0cc9 0x19a034c41103ed 0x6bc09080690dfe) (w 0x19e13a815d0266 0x1f7a030c0610002 0x74c3d8800114c2 0x152403088030a16)) (q (w 0x1bfc0de862680e7 0x6bc07e84110bd2 0x1cc0b58133001e 0x2352030c0610002) (w 0x40f140739116 0x2060e988d480ff 0x43a03fc54900fd 0x11c43a82d315e2))) (q (q (w 0x29a023c0610b22 0x143428f88d70286 0x64c2a680690b6a 0x198402381210e1a) (w 0x16542cc804b0dfe 0x10440ac816b02de 0x11e000807f0266 0x174c2a68af102f5)) (q (w 0x44169815900ba 0x4a008c07f00c2 0x1d4c2a682a9015a 0x5ac0b7819b08fa) (w 0x10a400f40138822 0x14740cd824300a2 0x64c03485b50a3e 0x5ac14480610076)))))) (q (q (q (q (q (w 0x48400081330822 0x178c37f866110de 0x46403f80470022 0x152404585e68023) (w 0x25542a48080803f 0x1bfc023c8930077 0x2c140088001003e 0x146286803c803f)) (q (w 0x3f202ec13d044d 0x142034c16b0e22 0x6f4313828d0a1e 0x4cc20880518cd6) (w 0x5dc4f940818002 0x1434018803d033e 0x189c01c8a070a1e 0x5ac0de822700ba))) (q (q (w 0x4099841101fa 0x64c090825f0cd6 0x166403486ff0102 0x1840d385910b2e) (w 0xf600f81590022 0x83415180ed0269 0x1a42a680a680d3 0x143405680450c8a)) (q (w 0x189c146814d0a12 0xbc40b781bd10ce 0x1c1430c86ff0cd6 0x138c0b580fd0bd2) (w 0xf400081330822 0x1a600f81590022 0x67c0d0816d084d 0x48c02040318062)))) (q (q (q (w 0x15942b488b7071a 0x1424416811f0062 0x189c02e846f0072 0x40de8005044e) (w 0x1bfc034825f02d6 0x3f4208803d0bd2 0x4400f816b0266 0x4603081a70002)) (q (w 0x235200fc1430089 0x1aa01ec7df11f2 0x4033801105a6 0x764031810e8083) (w 0xf540008067009a 0x176a020c041124e 0x4020806705a6 0x1bfa020c01102ce))) (q (q (w 0x2c1404a8077090e 0x1792020c0110082 0x231c0ae405d8336 0x25b2030c04102b2) (w 0x111c3488083029e 0x5bc0a584110592 0x156c2ae813302ea 0x1bfc37e86130c56)) (q (w 0x5640d7854b00c2 0x574007822b0002 0x46429480110082 0x81c3ab86748083) (w 0x142030c925041e 0x3044a88251009e 0x20b42c281050202 0x54c1c985630ad6))))) (q (w 0x184c347834108ee 0x22b437f86fd0d36 0x2494030848f0826 0x4cc0ba816b02ce) (w 0x16642cb85910002 0x10403f81590022 0x9f 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,16980287680),(2,1474617),(3,1747438439814627332),(4,63478344423896472289235456177719197700),(5,8707732500331382038618),(6,1711506404919828540),(7,15704457327),(8,16980385984),(9,6288022382379047429462637555335202),(10,110513872085161),(11,1058467972988395610),(12,8389091381),(13,1769956437951479812),(14,25692477869176789232009237),(15,973113961819257385869864370180),(16,8671010163268890681434),(17,76170997145927616582869042),(18,571996308086417314935064658089),(19,16980287693),(20,8744810656960687382697),(21,123153423384632),(22,1842014031989407748),(23,33854018603831621241389086),(24,58035302359059469054582920),(25,1823999633479925764),(26,66526158192662),(27,1805985234970443780),(29,206722414674041),(30,954829648973119544),(31,12544348968460132958285),(32,16980459712),(33,170161289818967998297336030377689489833988),(34,216060678782980),(35,231461426299001),(36,540490785733886005),(37,25637159032),(38,13691617436),(39,139101107298415),(41,8191345273907310870618),(42,119309964542049),(43,4787230565080937023368633322389594),(44,27717877952),(45,959377234501902493),(46,210019606790254),(47,217708537167902),(48,1153060608599826522),(50,15495828030699826749444),(54,62129588224062),(55,215509513912350),(56,8265100722256314015913),(57,66526158241848),(58,128452426897001783578976291),(60,215511863255070),(61,828757450534731912),(62,1270046982769172501),(63,16980115577),(66,7221340036690064667120945852858404),(68,117111478722729),(72,1724928690968240157),(73,1531273906991308877),(74,15033376857),(75,1243039678521843730),(78,117111008805013),(79,1787965338231652356),(80,123153691811936),(84,116561118175296),(89,227057272004687),(90,4362510374),(91,544988887467434044),(95,66526158307384),(97,113262651236539),(98,77379554481080114106073224),(102,1720545490078441519),(105,777511577262194832877031866391),(106,9335119973170271494333),(109,102815008776282),(110,873801142919979098),(112,520009945222549895893696559319190419505156),(113,948299853193923863182257569851),(114,13909408048057386967104),(119,213861655527428),(120,229255355711523),(122,864794495098929322),(123,2064508),(124,1071985916682657962),(125,1067474620675244219),(126,12483231802),(131,9298167929425361731675),(135,168),(136,103366810428735940532076548),(138,106389051204313617334280223),(140,230),(142,972882535221813384),(144,12080578612),(146,990902981179383898),(149,8301940162808614486164),(151,470968410057142044995956428420578411921441),(153,14228062292),(160,279798025736176287515788148740),(161,11363577186163292930067),(165,15034122329),(170,16912449656),(172,983152),(173,210014304739375),(174,15704457322),(177,25636118559),(178,3383327),(179,17248813248),(181,12885884992),(183,983045),(184,213860581916676),(186,15033368672),(188,3615931167705336840230),(190,17249042624),(191,10847144936932121051175),(192,10847144907794660253730),(193,1474612),(197,81922005409845),(200,1884280),(202,864790092891226173),(203,9335115474517641142441),(205,12885884991),(210,1376369),(211,200),(214,1558296054712672282),(215,15704457315),(225,22817710085),(226,792374714829109685930913316909),(227,1062978720179544154),(228,126457259802713),(233,12885819449),(234,842272647731691668),(240,26309804145),(242,129206240960602),(245,129206509461594),(246,110513872085113),(247,123709890928730),(249,123709890592858),(252,7047484994707095077000),(253,8191345267310241005658),(255,103366643802266),(257,123710024704090),(259,139103053652058),(260,139103053717594),(263,139103053258842),(264,121510330343514),(266,121510330736730),(269,122060555894874),(270,122060556288090),(277,15704457325),(288,1153060608667033690),(290,8117477226222110130266),(294,1013430874988077146),(299,138554169557084),(300,990902981246558298),(304,1058469622255837274),(311,188022394150931),(340,53881573220405),(341,1711473424000327772),(347,123709353992393),(359,12987016787981905887311),(360,8707921675710759395486),(362,127006881923183),(364,1139539913442238657),(365,13825851550),(367,139103993340097),(384,25636069407),(392,563016480385048641),(395,1139539913106489500),(402,1071985916682657967),(411,13422764144),(414,12986944725439595683869),(415,123709353795753),(416,1531277205727518793),(422,3129391),(428,11953868503918762827842),(433,8302025742198999892116),(434,1153060607929000124),(435,68726725001276),(437,1540279456575905865),(438,210022493020323),(452,15436677241),(464,1067474072261730452),(480,127006546501801),(484,131407411994782),(496,3137883),(500,8265114234705067671688),(510,1139516821349032106),(512,1585329197751640141),(549,481933544143765554),(619,563010433809350718),(637,1638521),(658,242662847204281874212022796308),(684,3652793136153727483908),(697,15704498285),(701,229255355785266),(705,208915598368813),(718,4612231004565740724277),(726,3959857193),(768,207266331328604),(769,66527030845493),(777,3449175),(780,3547457),(783,14228070489),(787,231453774987314),(789,3416427),(798,3219739),(806,3252519),(815,3416373),(816,3449141),(819,3383607),(821,3449143),(823,1711436585461522509),(824,3416379),(839,3416411),(840,229254751731762),(845,3449173),(861,3514721),(865,3449189),(871,208915598319661),(873,25636511791),(899,3129403),(902,231452701007907),(910,104466155413658),(915,210014305083451),(925,15436415097),(932,229255087276082),(966,12483723315),(1044,1711436585461358645),(1046,139104127639708),(1066,139101912703165),(1067,1630365194897940522),(1068,1071985917487964323),(1074,71938207566063035659657382),(1079,3383679),(1080,207264519176242),(1081,3416405),(1084,3416445),(1091,25636511823),(1092,227055057387599),(1096,122608432963758),(1097,3449209),(1100,66526359543864),(1112,3383639),(1118,1711436585058967643),(1121,130307833028780),(1123,25636511851),(1137,115465181766875633651769426),(1153,11363640236558076231700),(1160,8633941019887496151101),(1167,3129375),(1168,1891580569482625053),(1170,1153060608600146101),(1178,828759099801927717),(1180,4612231013361833705528),(1193,188022595977286),(1194,1736788),(1195,1711436584387518493),(1198,122608164495519),(1206,30830375736082308503060484),(1216,905324691983769764),(1220,1711436585125814331),(1222,1711436583582212125),(1225,6577340475),(1227,1720563080050130975),(1232,188022998605846),(1233,1711436585126076501),(1240,1387177409069359140),(1242,170428262187046),(1243,1153060607593291963),(1267,68726725025851),(1269,495449840583950386),(1272,3121217),(1275,12080586804),(1278,1711436585126027349),(1284,12885819455),(1287,544989436686303282),(1295,3440702),(1309,16912449657),(1316,14227996755),(1321,16913350765),(1322,208922913775676),(1324,12483239994),(1355,1035933479894564927),(1356,123709823819957),(1364,1135030265627672669),(1388,208915598417965),(1394,208915598680141),(1399,1058448727910678691),(1402,1062978719709798604),(1410,12885893184),(1415,116556353634393)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2472829 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (w 0x4a028c07f0095 0x56433584110e1a 0x1fc09080010266 0x166402780510dfe) (w 0x4e03f81590b2a 0x25b431382f900e9 0x9bc0a08559025e 0x254c275842b059e)) (q (w 0x244049811509d2 0x184c380816f0296 0x1a6c1a087030d76 0x1a3c23b81ad0dfe) (w 0x4cc20981750dfa 0x2494030848f0bc6 0x5ac020855702ce 0x1fc00081590022))) (q (q (w 0x442009c5290026 0x1411182a9038a 0x66c208812102de 0x5ac0a5833d0802) (w 0x4cc0ac801102ea 0x198403f80130002 0x1c0c35d86ff0c26 0x46402887050c32)) (q (w 0x10b403e81ac8003 0x4620988730d1e 0x240a009c54903a5 0x4941d0401d803a) (w 0xd940ed88c310aa 0x130c4db82d90482 0x43a020c0010be6 0xb52027c0010782)))) (q (q (q (w 0x5e44f5836902ee 0x142c17e84190896 0x1e3400288030f62 0x26dc16c804f0a92) (w 0x10400085f30986 0x7b400040418232 0x4fc095404f834e 0x142c3c38525011e)) (q (w 0xb7c40140518aa2 0x29243ce822300a2 0x1402080010fbe 0x1062a481a7009e) (w 0x7c41f18117005d 0xf403980bf006a 0x5fc4da40358fbe 0x88c3a4403d8b5a))) (q (q (w 0x1762027c79d0ffa 0x42f9836501aa 0x152458784c3089e 0xb7c01440418082) (w 0x1ec2014c001032e 0x30c1fe40519132 0xc5c12c81eb0ac2 0x18600082cd0bbe)) (q (w 0x20b402681b500ad 0x184000820f040e 0x178c31e807880af 0x5c02940118022) (w 0x124448f8010802f 0x14e0f684fa8023 0x222429480cd005d 0x13c437866702ca))))) (q (q (q (q (w 0x170420c86df0dba 0x1e7400280950056 0x15c2ab80410057 0x13e00080530a92) (w 0x2542e0841910e1 0x10da030c2230a16 0x156104800100aa 0x1f4410c81d91301)) (q (w 0x1541e9854f0b1a 0xa0403082090bbe 0x200c02087f50002 0x1f7a02ac79d021e) (w 0x1e741118055141e 0x142c00082cd000a 0x13e2a4804f1006 0x152402781ed066d))) (q (q (w 0x254028404f8002 0x15240278041000a 0x43a020c00100a6 0x11bc014404f802a) (w 0x4402b4029834e 0x184c37f870701fa 0x4cc0ba81590d46 0x782008c14b0082)) (q (w 0x1564022847707c2 0x3f416688e280a3 0x189c4c986ad0dfe 0x564000849100a2) (w 0x34a028c04102de 0x26d431f803d03d2 0x19ac338809f0c96 0x1bf4287850d008a)))) (q (q (q (w 0x1c1c17e89930dfe 0x88c028805701fa 0x2b400a8121000a 0x104400889a1088e) (w 0x5bc00081330296 0x69c1c081750a52 0xe3a008c0290082 0x13457a807b0a6e)) (q (w 0x9c234805b105a 0x400882810072 0x482008c1a70052 0x4cc2088049002a) (w 0x149a01ec0410002 0x1341a88219126a 0x9c234805b07d2 0x1bfc36182810072))) (q (q (w 0xf40ac8001118e 0x44115815d035e 0x4640208029034e 0x1c740f94001821e) (w 0x2605980088023 0x9e10e81e503f5 0x22c443789970085 0x72014c5c10dba)) (q (w 0x16cc287850d007e 0x3842f3401d8b6a 0xfe0008a3a807b 0xfc367801d0c05) (w 0x1b7c32f887910e6 0x407b401d8b82 0x187c00e81828083 0x6a00ec955000a)))))) (q (q (q (q (q (w 0x50a00dc6cf0cde 0x88c34880ef0a3e 0x1b3c33780070822 0x5bc43c865f131a) (w 0x782022c00102aa 0x5540b7898d0036 0x147c00f401b8002 0x247c369862700de)) (q (w 0x5bc20888870446 0x1bf400d86f30cc2 0x4cc0908159008a 0xba00dc005003a) (w 0x178c4cb836b03e2 0x21bc22d84190bce 0x4405401d9162 0x961408024803f))) (q (q (w 0x14a400d801d0fa2 0x88c36e86df0af6 0x1fd445e802a803b 0x1b7c43c810f003a) (w 0x287a00ec01f13ee 0x76449801d1412 0x960d380250035 0x742e0810f012a)) (q (w 0xd9c28d82a8803b 0x1f0c15d84191412 0x7600e801f13ee 0x147c11a81710d21) (w 0x2b9401e402b82be 0x21bc35d89210d9e 0x1b74372889310f2 0xc3c04a85c10dbe)))) (q (q (q (w 0x9400f87f50e52 0x1bb200fc10f13ee 0x1f0c15d8a5500b2 0x440589f7003e) (w 0xadc0c58362805f 0x202c4fb802f0042 0x740f7801f0f86 0xb4200ec0010036)) (q (w 0xf6126802f838e 0x167200ec01d034d 0x1f0c15d8095016e 0x7400087f51016) (w 0x4642a4801f13ee 0x7e0008154803b 0x294a022c00102f9 0x455440518002))) (q (q (w 0x36000800c80a7 0x8a02ac001020d 0x412b40238002 0xc1c0dc88648003) (w 0x7a02bc1870b52 0x3ec12240198032 0x3e400580210ac2 0x1254011400b8b22)) (q (w 0x8e00f81590af2 0x178c1b682ed0015 0x2164122400b8bce 0x257427083c903d6) (w 0x172c152848f002e 0x2c37e88790b9a 0x5d402b80230042 0x64400f81590af2))))) (q (q (q (q (w 0x1a0401580848017 0x34367802d000e 0x1bf420d86c310f2 0x12403284a5094e) (w 0x5740d78001118e 0x6407e82230016 0x43c0d385790a96 0x5bc00d842302b2)) (q (w 0x740ba8121003e 0x91c11480968003 0xdc2918639047e 0x1b3c57289570b9a) (w 0x1bfc37e866110f2 0x4840b784230096 0x6c00f819502ea 0x132000c001003a))) (q (q (w 0xb6a005c211042a 0x72006c24d04c2 0x5140c04017800a 0x401281188033) (w 0x1400b8159034a 0x2d400c89b08003 0x221c0ad805f0c9a 0x1bb4330886f02c6)) (q (w 0x14a42a688290de6 0x5ac090801f0232 0x600b81590002 0x1eb444c81ed0391) (w 0x2002c0010a7a 0x1cc3ed40178112 0x2a5c39d8389002e 0x1c62002c0050a7a)))) (q (q (q (w 0x2b6400440198386 0x21bc3d187a702c6 0x10441a680428013 0x262415987b90602) (w 0x1b7443788790012 0x170436f88730032 0x2004c93901e6 0x7bc54c401b867e)) (q (w 0xa941b3401d8002 0x8e22a87a6803f 0x14a012c04f0001 0x2624011402b8af2) (w 0x22408740238152 0x4e41e440378002 0x9ec01880c50aca 0xac000846f0072))) (q (q (w 0x1b7c43c82ab091e 0xdc0128045000a 0x187c2e040058ada 0x29644c48b048057) (w 0x9401586df10f2 0x140874031806e 0x1601b802b0062 0x295401180091221)) (q (w 0xac36f88790556 0x940028573006e 0x10440144005834e 0x16002803e8013) (w 0x43c0008015034d 0x1600280130047 0x2012c0e50f79 0x5a4000402984f6))))))) (q (q (q (q (q (w 0xde0ea80008063 0x200ac0150001 0xbc028400180e2 0x40d3402f8ada) (w 0x92000c10f0046 0x255401d80230622 0x9605080010046 0xee000854900a5)) (q (w 0xec2e580470de5 0x60008023004a 0x96000801b021d 0xf406d811d0021) (w 0x462b68051005e 0xc742f281e70011 0x1f0c5048b0f057a 0x1b9c30c86dd10de))) (q (q (w 0x12ac2e688730032 0x123c062812d12aa 0x1b7c43c80110b96 0x11bc00e80130056) (w 0xe401180450002 0x4640028029034e 0xd2000c10f0a92 0x14400985570a92)) (q (w 0x9408c85290046 0x126c300802a800b 0x401189550026 0x60208005004a) (w 0x16018818515dd 0x7fc14e88910435 0x46000816e8013 0x22009c01f0081)))) (q (q (q (w 0x40cd801301ba 0x4e4f380fc8013 0x10200cc00102b1 0x4c00ec0190af2) (w 0x104000801502d6 0x2401b800a8027 0x464010809d01ba 0xc940c381f88013)) (q (w 0x172c0ba848f001a 0xa401c801d1346 0x27c402080010232 0x14004813302d6) (w 0x2e08c8001003a 0x3600a80130b22 0x5d410183c90015 0x135c24784a1004e))) (q (q (w 0x140048133001a 0x7400a819b0026 0x69c02081190002 0x5c00d8054800b) (w 0x260008005003a 0x1bb443780150095 0x74004813313fa 0x69c0208001000a)) (q (w 0x40ae4005821e 0x6a40b84009800a 0x160c42b82b5000e 0x21e431583b314aa) (w 0x1bf407184d700da 0x6bc007872705fa 0x7400c80010012 0x1e00280410022))))) (q (q (w 0x149c2a5842506b1 0x6ac00180f1028e 0x3d432a868103be 0xafc0d18033005a) (w 0x2b6452a8857054a 0xecc36188790c56 0x135c03686ff0dfa 0x8c0b5819b00ba)) (q (w 0x3c0d7800701fa 0x44004801d0032 0x80050082 0x0) (w 0x0 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H1 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z40 := (m.upC 1 0 [0, 5, 9] (by decide))
  have Z41 := (m.upC 1 0 [0, 5, 17] (by decide))
  have Z42 := (m.upC 1 0 [0, 5, 33] (by decide))
  have Z62 := (m.upC 1 1 [0, 3, 5] (by decide))
  have Z66 := (m.upC 1 1 [0, 5, 9] (by decide))
  have Z67 := (m.upC 1 1 [0, 5, 17] (by decide))
  have Z68 := (m.upC 1 1 [0, 5, 33] (by decide))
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
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z271 := (m.upC 5 1 [7, 13] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
  have Z301 := (m.upC 6 1 [7, 14] (by decide))
  have Z303 := (m.upC 6 1 [7, 38] (by decide))
  have Z308 := (m.upC 6 1 [2, 14] (by decide))
  have Z309 := (m.upC 6 1 [2, 22] (by decide))
  have Z310 := (m.upC 6 1 [2, 38] (by decide))
  have Z311 := (m.upC 6 1 [14, 22] (by decide))
  have Z312 := (m.upC 6 1 [14, 38] (by decide))
  have Z313 := (m.upC 6 1 [22, 38] (by decide))
  have Z314 := (m.lowC 6 1 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z555 := (m.upC 11 1 [10, 9, 3] (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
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
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z808 := (m.upC 16 0 [18, 0, 48] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z892 := (m.lowC 17 1 [16, 19, 21, 25, 1] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z948 := (m.lowC 18 1 [19, 16, 26, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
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
  have Z1034 := (m.upC 20 1 [21, 22, 52] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1037 := (m.upC 20 1 [21, 16, 52] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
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
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
  have Z1129 := (m.upC 22 0 [18, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1132 := (m.lowC 22 0 [23, 20, 18, 30, 54] (by decide))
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
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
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
  have Z1269 := (m.sepC 25 (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
  have Z1283 := (m.upC 25 0 [27, 17, 9] (by decide))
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
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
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
  have Z1428 := (m.sepC 28 (by decide))
  have Z1433 := (m.upC 28 0 [29, 24, 20] (by decide))
  have Z1440 := (m.upC 28 0 [30, 24, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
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
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
  have Z1540 := (m.upC 30 0 [31, 26, 14] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1552 := (m.upC 30 0 [26, 22, 62] (by decide))
  have Z1553 := (m.upC 30 0 [26, 14, 62] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1625 := (m.upC 31 1 [29, 27, 15] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1656 := (m.upC 32 0 [34, 48, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1853 := (m.upC 36 0 [37, 38, 32] (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1914 := (m.upC 37 0 [36, 45, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1920 := (m.upC 37 0 [39, 45, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1979 := (m.lowC 38 0 [39, 36, 34, 46, 54] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2185 := (m.upC 42 0 [40, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2196 := (m.lowC 42 0 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2224 := (m.upC 43 0 [42, 41, 47] (by decide))
  have Z2225 := (m.upC 43 0 [42, 41, 35] (by decide))
  have Z2226 := (m.upC 43 0 [42, 41, 59] (by decide))
  have Z2228 := (m.upC 43 0 [42, 47, 35] (by decide))
  have Z2229 := (m.upC 43 0 [42, 47, 59] (by decide))
  have Z2231 := (m.upC 43 0 [42, 35, 59] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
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
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2324 := (m.lowC 44 1 [45, 46, 40, 36, 12] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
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
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2448 := (m.upC 47 0 [45, 43, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2484 := (m.lowC 47 1 [46, 45, 43, 63, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2648 := (m.upC 51 0 [50, 49, 55] (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2653 := (m.upC 51 0 [50, 55, 35] (by decide))
  have Z2654 := (m.upC 51 0 [50, 55, 19] (by decide))
  have Z2656 := (m.upC 51 0 [50, 59, 19] (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3306 := (m.upC 63 1 [61, 47, 31] (by decide))
  have Z3309 := (m.upC 63 1 [59, 47, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3312 := (m.lowC 63 1 [62, 61, 59, 55, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3540 := (m.bitC 22 3 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3686 := (m.bitC 38 4 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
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
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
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
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3917 := (m.pairC 1 0 41 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3923 := (m.pairC 1 0 47 0 (by decide))
  have Z3924 := (m.pairC 1 1 47 0 (by decide))
  have Z3927 := (m.pairC 1 0 50 0 (by decide))
  have Z3928 := (m.pairC 1 1 50 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3963 := (m.pairC 2 0 47 0 (by decide))
  have Z3967 := (m.pairC 2 0 50 0 (by decide))
  have Z3968 := (m.pairC 2 1 50 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4004 := (m.pairC 7 1 50 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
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
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  intro h27 h43 h47 h50 h52 h58 h59 h61 h63 h64 h76 h114 h120 h123
  have u27 := posOk (f:=f) (i:=27) ((cell (p:=z) (x:=26) (s:=0) (by decide) (by decide)).mpr h27)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u47 := negOk (f:=f) (i:=47) (fun eq => h47 ((cell (p:=z) (x:=46) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u120 := negOk (f:=f) (i:=120) (fun eq => h120 ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u12 := (R u76 Z527 76)
  have u91 := (R u27 Z1322 27)
  have u107 := (R u43 Z2170 43)
  have u116 := (R u52 Z2647 52)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u125 := (R u123 (R u121 Z2935 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u127 := (R u63 Z3211 63)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2472829 := ⟨⟨⟨⟨⟨⟨(R u1 Z16 1),Z4156,(R u1 Z16 1),(R u1 Z16 1)⟩,(R u71 Z1152 71),Z2025,Z3318⟩,⟨(R u1 Z379 1),(R u76 Z1418 76),Z2311,Z3641⟩,⟨(R u70 Z674 70),(R u63 Z1550 63),Z2483,Z3884⟩,⟨Z921,Z1799,(R u50 Z2770 50),Z4040⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R Z1215 u120 120),(R u57 Z2083 57),Z3375⟩,⟨(R u76 Z459 76),(R (R Z1479 u89 89) u125 125),Z2341,Z3716⟩,⟨(R u71 Z723 71),Z1622,(R u50 Z2547 50),Z3924⟩,⟨(R Z1003 u116 116),Z1884,(R u63 Z2823 63),Z4061⟩⟩,⟨⟨(R u6 Z257 6),(R Z1292 u58 58),(R Z2169 u122 122),Z3446⟩,⟨(R u76 Z575 76),Z1499,Z2366,Z3776⟩,⟨Z789,(R u1 Z1650 1),(R u52 (R u50 Z2651 50) 52),Z3963⟩,⟨(R u6 Z1063 6),Z1926,(R (R (R Z3075 u58 58) u59 59) u64 64),Z4097⟩⟩,⟨⟨(R u71 Z309 71),(R u27 Z1376 27),Z2260,Z3566⟩,⟨(R Z628 u69 69),Z1523,(R (R Z2433 u107 107) u127 127),Z3860⟩,⟨Z856,Z1730,Z2736,Z3998⟩,⟨(R u7 Z1113 7),(R u7 Z1974 7),(R Z3210 u122 122),Z4120⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),(R Z4162 u120 120),(R u65 Z22 65),(R u65 Z22 65)⟩,Z1158,Z2042,Z3323⟩,⟨(R u65 Z399 65),Z1428,(R (R Z2325 u105 105) u125 125),Z3663⟩,⟨Z682,Z1563,(R u57 (R u50 Z2490 50) 57),Z3900⟩,⟨Z937,(R Z1846 u116 116),(R (R Z2800 u114 114) u120 120),Z4045⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),(R u57 Z1226 57),Z2130,Z3382⟩,⟨Z472,Z1483,Z2346,Z3733⟩,⟨(R u71 Z730 71),Z1627,Z2594,(R Z3931 u120 120)⟩,⟨Z1022,Z1895,Z2845,Z4081⟩⟩,⟨⟨(R u70 Z278 70),Z1312,(R (R (R u43 Z2193 43) u47 47) u59 59),Z3498⟩,⟨Z580,Z1509,Z2371,Z3806⟩,⟨(R u1 Z804 1),(R u65 Z1670 65),(R u52 (R u50 Z2658 50) 52),(R Z3972 u120 120)⟩,⟨(R u70 Z1086 70),(R u70 Z1941 70),Z3158,Z4102⟩⟩,⟨⟨(R u71 Z313 71),(R u27 Z1382 27),(R u76 Z2264 76),Z3574⟩,⟨(R u6 Z641 6),Z1531,(R (R Z2456 u47 47) u64 64),Z3866⟩,⟨Z873,Z1746,(R (R Z2751 u113 113) u125 125),Z4004⟩,⟨(R u7 Z1122 7),(R u71 Z1991 71),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64),Z4135⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1181,(R u57 (R u43 Z2067 43) 57),Z3331⟩,⟨Z431,(R Z1451 u61 61),Z2330,Z3686⟩,⟨(R u7 Z694 7),Z1588,(R u57 Z2499 57),Z3907⟩,⟨Z951,(R Z1851 u116 116),Z2806,Z4051⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),(R u57 Z1234 57),(R Z2142 u58 58),Z3390⟩,⟨(R u76 Z501 76),Z1488,Z2357,Z3746⟩,⟨Z755,Z1634,Z2610,Z3935⟩,⟨Z1035,(R u6 Z1912 6),(R (R Z2857 u120 120) u127 127),(R Z4086 u120 120)⟩⟩,⟨⟨(R u7 Z286 7),(R (R Z1320 u89 89) u122 122),(R u43 Z2224 43),Z3517⟩,⟨(R Z601 u5 5),Z1513,Z2377,Z3833⟩,⟨(R u1 Z811 1),Z1693,(R u52 (R u50 Z2662 50) 52),Z3981⟩,⟨(R u70 Z1095 70),(R u70 Z1949 70),(R (R Z3183 u58 58) u61 61),(R Z4109 u120 120)⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z1390,(R u76 Z2268 76),Z3591⟩,⟨(R u6 Z651 6),(R u63 Z1538 63),Z2464,Z3875⟩,⟨(R Z894 u114 114),(R u43 Z1760 43),Z2755,Z4010⟩,⟨(R u7 Z1130 7),(R u71 Z1999 71),Z3303,Z4141⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1200,(R u57 (R u43 Z2076 43) 57),Z3339⟩,⟨(R u76 Z448 76),Z1462,Z2334,Z3708⟩,⟨(R u71 Z714 71),(R Z1609 u64 64),(R u57 Z2506 57),Z3917⟩,⟨Z998,Z1866,(R u63 Z2815 63),Z4057⟩⟩,⟨⟨(R u76 Z187 76),Z1280,(R Z2165 u105 105),Z3417⟩,⟨(R u76 Z557 76),Z1493,Z2361,Z3760⟩,⟨(R u76 Z772 76),Z1638,(R (R Z2643 u113 113) u116 116),Z3947⟩,⟨Z1045,(R u6 Z1920 6),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),Z4091⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),(R (R u27 Z1345 27) u59 59),(R u43 Z2229 43),Z3547⟩,⟨Z618,Z1518,Z2410,Z3841⟩,⟨(R (R Z840 u89 89) u113 113),Z1715,Z2707,Z3988⟩,⟨(R u70 Z1102 70),(R u7 Z1962 7),(R (R Z3205 u122 122) u125 125),Z4115⟩⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z1414,(R (R Z2299 u47 47) u61 61),Z3613⟩,⟨(R u70 Z667 70),(R u63 Z1543 63),Z2475,Z3880⟩,⟨(R u27 Z900 27),Z1775,(R u50 Z2764 50),Z4035⟩,⟨(R u71 Z1144 71),(R u71 Z2004 71),(R (R Z3312 u120 120) u127 127),Z4145⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),(R Z4158 u120 120),(R u1 Z17 1),(R u1 Z17 1)⟩,(R u71 Z1153 71),Z2028,Z3319⟩,⟨(R u1 Z382 1),Z1419,Z2317,Z3642⟩,⟨(R u70 Z676 70),(R u63 (R u27 Z1552 27) 63),Z2484,Z3885⟩,⟨Z925,Z1800,(R u50 Z2771 50),Z4042⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u57 (R u27 Z1220 27) 57),Z2117,Z3376⟩,⟨(R u76 Z460 76),(R (R Z1480 u89 89) u125 125),Z2342,Z3718⟩,⟨(R u71 Z726 71),Z1623,(R u52 (R u50 Z2554 50) 52),Z3927⟩,⟨Z1004,Z1886,(R u63 Z2824 63),Z4077⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R Z1293 u58 58),(R u43 Z2174 43),Z3469⟩,⟨(R u76 Z577 76),Z1500,Z2367,Z3778⟩,⟨Z792,(R u1 Z1653 1),(R u52 Z2653 52),Z3967⟩,⟨(R u6 Z1067 6),(R u70 Z1935 70),(R u123 Z3084 123),(R Z4098 u120 120)⟩⟩,⟨⟨(R u71 Z310 71),(R u27 Z1377 27),Z2261,Z3568⟩,⟨(R Z631 u69 69),Z1525,Z2435,Z3861⟩,⟨(R u50 Z860 50),(R Z1742 u114 114),(R (R Z2747 u113 113) u125 125),Z3999⟩,⟨(R u7 Z1116 7),(R u7 Z1977 7),(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),(R Z4163 u120 120),(R u65 Z23 65),(R u65 Z23 65)⟩,Z1168,Z2048,Z3325⟩,⟨(R u65 Z405 65),Z1433,(R (R Z2327 u105 105) u125 125),Z3666⟩,⟨Z686,(R (R Z1585 u91 91) u127 127),(R u57 (R u50 Z2493 50) 57),Z3902⟩,⟨(R Z948 u91 91),(R Z1848 u116 116),(R (R Z2801 u114 114) u120 120),Z4046⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),(R u57 (R u27 Z1229 27) 57),(R Z2138 u58 58),Z3384⟩,⟨Z474,Z1485,Z2348,Z3735⟩,⟨(R u71 Z732 71),Z1628,(R u52 Z2600 52),(R Z3932 u120 120)⟩,⟨(R Z1025 u5 5),(R Z1901 u69 69),(R (R Z2853 u120 120) u127 127),Z4082⟩⟩,⟨⟨(R u70 Z279 70),(R (R Z1317 u89 89) u122 122),(R (R u43 Z2194 43) u59 59),Z3500⟩,⟨Z590,Z1510,Z2372,Z3823⟩,⟨(R u1 Z806 1),(R u65 Z1673 65),(R u52 (R u50 Z2659 50) 52),Z3973⟩,⟨(R u70 Z1089 70),(R u70 Z1944 70),(R (R (R Z3179 u58 58) u61 61) u64 64),Z4104⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u27 Z1384 27),(R u76 Z2265 76),Z3575⟩,⟨(R u6 Z642 6),Z1533,(R (R Z2458 u47 47) u64 64),Z3868⟩,⟨Z876,(R u43 Z1751 43),(R (R Z2752 u113 113) u125 125),(R Z4007 u120 120)⟩,⟨(R u7 Z1126 7),(R u71 Z1993 71),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64),(R Z4136 u120 120)⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),Z1186,(R u57 Z2070 57),Z3333⟩,⟨Z440,(R Z1454 u61 61),Z2331,Z3689⟩,⟨(R u7 Z697 7),Z1590,(R u57 Z2502 57),Z3911⟩,⟨Z952,Z1852,(R u63 Z2808 63),Z4052⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1269,(R Z2143 u58 58),Z3403⟩,⟨(R (R Z526 u91 91) u107 107),Z1490,Z2358,Z3756⟩,⟨(R Z760 u12 12),Z1635,(R u123 Z2638 123),Z3942⟩,⟨Z1037,(R u6 Z1914 6),(R u57 Z2926 57),Z4087⟩⟩,⟨⟨(R u7 Z287 7),(R Z1321 u122 122),(R u43 Z2225 43),Z3522⟩,⟨(R Z602 u5 5),Z1514,Z2378,Z3835⟩,⟨(R u65 Z821 65),(R u50 Z1701 50),(R u52 (R u50 Z2663 50) 52),Z3982⟩,⟨(R u70 Z1097 70),(R u70 Z1950 70),Z3198,Z4110⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z1393,(R u76 Z2269 76),Z3593⟩,⟨(R u6 Z653 6),(R u27 Z1539 27),Z2467,Z3876⟩,⟨(R Z895 u114 114),(R u43 Z1763 43),(R u50 Z2758 50),Z4011⟩,⟨Z1132,(R u71 Z2000 71),Z3306,Z4142⟩⟩⟩,⟨⟨⟨Z35,(R Z1212 u120 120),(R u57 (R u43 Z2078 43) 57),Z3341⟩,⟨(R u76 Z450 76),(R (R Z1476 u89 89) u125 125),Z2335,Z3710⟩,⟨(R u71 Z717 71),(R Z1610 u64 64),(R u52 (R u50 Z2542 50) 52),Z3921⟩,⟨(R Z1000 u116 116),Z1869,(R u63 Z2817 63),Z4058⟩⟩,⟨⟨Z190,Z1281,(R (R Z2166 u105 105) u122 122),Z3441⟩,⟨(R u76 Z560 76),Z1494,Z2362,Z3762⟩,⟨(R u76 Z777 76),Z1639,(R u52 (R u50 Z2648 50) 52),Z3951⟩,⟨Z1048,(R u6 Z1921 6),(R u123 (R u121 Z3027 121) 123),Z4093⟩⟩,⟨⟨(R u71 Z301 71),(R (R u27 Z1346 27) u59 59),(R u43 Z2231 43),Z3548⟩,⟨Z622,Z1519,Z2412,Z3854⟩,⟨Z845,Z1720,(R Z2721 u61 61),Z3989⟩,⟨(R u70 Z1103 70),(R u7 Z1965 7),(R (R Z3206 u122 122) u125 125),Z4117⟩⟩,⟨⟨(R u1 Z370 1),(R u76 Z1415 76),(R (R Z2302 u47 47) u61 61),Z3614⟩,⟨(R u70 Z668 70),(R u63 Z1544 63),Z2477,Z3881⟩,⟨(R u27 Z907 27),Z1778,(R u50 Z2765 50),Z4036⟩,⟨(R u71 Z1146 71),Z2005,(R (R Z3314 u120 120) u127 127),Z4153⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z4159,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,(R u71 Z1155 71),Z2034,Z3320⟩,⟨Z391,(R u76 Z1420 76),(R (R Z2323 u105 105) u125 125),Z3645⟩,⟨(R u70 Z677 70),(R u63 (R u27 Z1553 27) 63),Z2485,Z3886⟩,⟨Z928,Z1829,Z2787,Z4043⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),(R u57 Z1223 57),Z2122,Z3378⟩,⟨(R u76 Z463 76),Z1481,Z2343,Z3719⟩,⟨(R u71 Z727 71),Z1625,(R u52 (R u50 Z2557 50) 52),Z3928⟩,⟨Z1013,Z1889,Z2829,Z4078⟩⟩,⟨⟨(R u70 Z271 70),(R Z1294 u58 58),(R u43 Z2185 43),Z3470⟩,⟨(R u76 Z578 76),Z1502,Z2368,Z3780⟩,⟨(R u1 Z795 1),(R u1 Z1656 1),(R u52 Z2654 52),Z3968⟩,⟨(R u6 Z1069 6),(R u70 Z1938 70),(R u123 Z3085 123),Z4099⟩⟩,⟨⟨(R u71 Z311 71),(R u27 Z1379 27),(R u76 Z2262 76),Z3570⟩,⟨(R u6 Z635 6),Z1526,Z2448,Z3863⟩,⟨(R u50 Z863 50),(R Z1744 u114 114),(R (R Z2748 u113 113) u125 125),Z4000⟩,⟨(R u7 Z1118 7),(R Z1979 u47 47),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64),Z4132⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z4165,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1172,(R Z2060 u120 120),Z3327⟩,⟨(R (R Z417 u89 89) u105 105),Z1440,(R (R Z2328 u105 105) u125 125),Z3670⟩,⟨(R u7 Z688 7),(R (R Z1586 u91 91) u127 127),(R u57 (R u50 Z2496 50) 57),Z3905⟩,⟨(R Z949 u91 91),(R Z1849 u116 116),(R (R Z2802 u114 114) u120 120),Z4049⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),(R u57 (R u27 Z1231 27) 57),(R Z2140 u58 58),Z3385⟩,⟨(R u43 (R u27 Z490 27) 43),Z1486,Z2351,Z3737⟩,⟨Z739,Z1629,Z2606,Z3933⟩,⟨(R Z1027 u5 5),Z1905,(R (R Z2854 u120 120) u127 127),Z4084⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R (R Z1318 u89 89) u122 122),(R (R (R u43 Z2196 43) u47 47) u59 59),Z3501⟩,⟨Z596,Z1511,Z2374,Z3825⟩,⟨(R u1 Z808 1),(R u65 Z1679 65),(R u52 (R u50 Z2660 50) 52),Z3974⟩,⟨(R u70 Z1091 70),(R u70 Z1946 70),(R (R (R Z3180 u58 58) u61 61) u64 64),Z4105⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z1386,Z2266,Z3579⟩,⟨(R u6 Z647 6),Z1534,(R (R Z2459 u47 47) u64 64),Z3873⟩,⟨Z882,(R u43 Z1754 43),Z2753,(R Z4008 u120 120)⟩,⟨(R u7 Z1127 7),(R u71 Z1994 71),(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63),Z4137⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),Z1190,(R u57 Z2072 57),Z3335⟩,⟨(R Z442 u12 12),Z1456,Z2332,Z3696⟩,⟨(R u7 Z700 7),Z1593,(R u57 Z2503 57),Z3913⟩,⟨(R u52 Z964 52),Z1853,(R u63 Z2811 63),Z4054⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1274,Z2161,Z3412⟩,⟨(R u76 Z555 76),Z1491,Z2359,Z3758⟩,⟨(R Z761 u12 12),Z1636,Z2639,Z3945⟩,⟨Z1039,(R u6 Z1915 6),(R u57 Z2927 57),Z4088⟩⟩,⟨⟨(R u7 Z295 7),(R u27 Z1328 27),(R u43 Z2226 43),Z3524⟩,⟨Z609,Z1516,Z2379,Z3837⟩,⟨(R u65 Z824 65),(R u50 Z1707 50),(R u52 Z2665 52),Z3983⟩,⟨(R u70 Z1099 70),(R u70 Z1951 70),Z3200,Z4111⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z1412,Z2276,Z3596⟩,⟨(R u70 Z661 70),(R u27 Z1540 27),Z2471,Z3878⟩,⟨(R Z896 u114 114),Z1769,Z2761,Z4032⟩,⟨(R u71 Z1139 71),(R u71 Z2002 71),Z3309,(R Z4143 u120 120)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),(R Z1213 u120 120),(R u57 (R u43 Z2080 43) 57),Z3372⟩,⟨(R u76 Z451 76),(R (R Z1477 u89 89) u125 125),Z2336,Z3713⟩,⟨(R u71 Z720 71),(R Z1612 u64 64),(R u52 (R u50 Z2544 50) 52),Z3922⟩,⟨(R Z1001 u116 116),(R Z1875 u5 5),(R u63 Z2820 63),(R Z4059 u120 120)⟩⟩,⟨⟨(R u6 Z255 6),Z1283,(R (R Z2167 u105 105) u122 122),Z3443⟩,⟨(R u76 Z565 76),Z1496,Z2363,Z3763⟩,⟨(R u76 Z778 76),(R u1 Z1644 1),(R u52 (R u50 Z2649 50) 52),Z3953⟩,⟨(R Z1051 u69 69),(R u6 Z1924 6),(R (R u123 (R (R Z3050 u91 91) u107 107) 123) u127 127),Z4094⟩⟩,⟨⟨(R u71 Z303 71),(R (R u27 Z1348 27) u59 59),Z2234,Z3563⟩,⟨Z625,Z1520,(R (R Z2429 u107 107) u127 127),Z3858⟩,⟨Z847,Z1721,(R Z2722 u61 61),Z3993⟩,⟨Z1105,(R u7 Z1968 7),(R (R Z3207 u122 122) u125 125),Z4118⟩⟩,⟨⟨(R u1 Z373 1),Z1416,Z2304,Z3619⟩,⟨(R u70 Z670 70),(R u63 (R u27 Z1547 27) 63),Z2481,Z3882⟩,⟨(R u27 Z913 27),(R Z1797 u107 107),Z2767,Z4037⟩,⟨(R u71 Z1148 71),Z2011,(R (R Z3315 u120 120) u127 127),(R Z4154 u120 120)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z4160,(R u65 Z21 65),(R u65 Z21 65)⟩,(R u71 Z1156 71),Z2038,Z3321⟩,⟨(R u65 Z396 65),(R u76 Z1421 76),(R Z2324 u105 105),Z3651⟩,⟨(R u70 Z679 70),Z1562,Z2487,Z3896⟩,⟨Z931,Z1832,Z2788,(R Z4044 u120 120)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),(R u57 Z1225 57),Z2126,Z3380⟩,⟨Z466,Z1482,Z2345,Z3722⟩,⟨(R u71 Z729 71),Z1626,(R (R u50 Z2566 50) u58 58),Z3929⟩,⟨Z1019,Z1892,Z2844,Z4079⟩⟩,⟨⟨(R u70 Z277 70),(R Z1295 u58 58),(R (R (R u43 Z2191 43) u47 47) u59 59),Z3472⟩,⟨(R u76 Z579 76),Z1508,Z2369,Z3803⟩,⟨(R u1 Z798 1),(R u1 Z1659 1),(R u52 Z2656 52),(R Z3971 u120 120)⟩,⟨(R u6 Z1077 6),(R u70 Z1940 70),(R (R Z3104 u116 116) u122 122),Z4100⟩⟩,⟨⟨(R u71 Z312 71),(R u27 Z1380 27),Z2263,Z3572⟩,⟨(R u6 Z638 6),Z1528,Z2450,Z3864⟩,⟨Z872,(R Z1745 u114 114),(R Z2750 u125 125),Z4003⟩,⟨(R u7 Z1120 7),(R u71 Z1988 71),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64),Z4134⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1178,(R Z2061 u120 120),Z3328⟩,⟨Z421,(R Z1450 u61 61),Z2329,Z3672⟩,⟨(R u7 Z691 7),Z1587,(R u57 (R u50 Z2497 50) 57),Z3906⟩,⟨(R Z950 u91 91),(R Z1850 u116 116),(R (R Z2805 u114 114) u120 120),Z4050⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),(R u57 (R u27 Z1232 27) 57),(R Z2141 u58 58),Z3386⟩,⟨(R u43 (R u27 Z493 27) 43),Z1487,Z2356,Z3739⟩,⟨Z749,Z1633,Z2607,Z3934⟩,⟨Z1034,(R u6 Z1909 6),(R (R Z2856 u120 120) u127 127),Z4085⟩⟩,⟨⟨(R u7 Z285 7),(R (R Z1319 u89 89) u122 122),Z2223,Z3505⟩,⟨Z599,Z1512,Z2376,Z3830⟩,⟨(R u1 Z809 1),(R (R Z1687 u105 105) u113 113),(R u52 (R u50 Z2661 50) 52),Z3975⟩,⟨(R u70 Z1093 70),(R u70 Z1947 70),(R (R (R Z3181 u58 58) u61 61) u64 64),Z4107⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z1388,(R u76 Z2267 76),Z3589⟩,⟨(R u6 Z650 6),(R u27 Z1535 27),(R (R Z2460 u47 47) u64 64),Z3874⟩,⟨Z892,(R u43 Z1757 43),(R u50 Z2754 50),Z4009⟩,⟨(R u7 Z1129 7),(R u71 Z1997 71),Z3302,Z4138⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1194,(R u57 Z2074 57),Z3337⟩,⟨(R Z443 u12 12),Z1457,Z2333,Z3707⟩,⟨(R u7 Z703 7),Z1599,(R u57 Z2505 57),Z3915⟩,⟨Z978,Z1860,(R u63 Z2814 63),Z4055⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1275,(R (R Z2164 u105 105) u122 122),Z3415⟩,⟨(R u76 Z556 76),Z1492,Z2360,Z3759⟩,⟨(R u76 Z771 76),Z1637,(R u123 Z2640 123),Z3946⟩,⟨Z1041,(R u6 Z1918 6),(R u57 Z2928 57),Z4090⟩⟩,⟨⟨(R u7 Z297 7),(R (R u27 Z1344 27) u59 59),(R u43 Z2228 43),Z3540⟩,⟨Z616,Z1517,Z2381,Z3840⟩,⟨(R u65 Z830 65),(R u50 Z1710 50),Z2700,Z3987⟩,⟨(R u70 Z1100 70),Z1952,Z3204,Z4114⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R u76 Z1413 76),(R (R Z2297 u47 47) u61 61),Z3602⟩,⟨(R u70 Z664 70),(R u63 (R u27 Z1541 27) 63),Z2473,Z3879⟩,⟨Z898,Z1773,Z2762,Z4034⟩,⟨(R u71 Z1142 71),(R u71 Z2003 71),(R (R Z3311 u120 120) u127 127),Z4144⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R Z1214 u120 120),(R u57 Z2081 57),Z3373⟩,⟨Z457,(R Z1478 u125 125),Z2340,Z3715⟩,⟨(R u71 Z721 71),(R Z1613 u64 64),(R u52 (R u50 Z2545 50) 52),Z3923⟩,⟨(R Z1002 u116 116),Z1883,(R u63 Z2821 63),Z4060⟩⟩,⟨⟨(R u6 Z256 6),(R Z1291 u58 58),(R (R Z2168 u105 105) u122 122),Z3445⟩,⟨(R u76 Z574 76),Z1497,Z2365,Z3775⟩,⟨(R u76 Z784 76),(R u1 Z1647 1),(R u52 (R u50 Z2650 50) 52),Z3961⟩,⟨(R Z1053 u69 69),(R u6 Z1925 6),Z3052,Z4096⟩⟩,⟨⟨(R u71 Z308 71),Z1375,Z2235,Z3564⟩,⟨(R Z627 u69 69),Z1522,(R (R Z2431 u107 107) u127 127),Z3859⟩,⟨(R u50 Z854 50),Z1724,Z2729,Z3997⟩,⟨Z1110,(R u7 Z1971 7),(R (R Z3209 u122 122) u125 125),(R Z4119 u120 120)⟩⟩,⟨⟨(R u1 Z376 1),(R u76 Z1417 76),Z2306,Z3620⟩,⟨(R u70 Z673 70),(R u63 Z1549 63),Z2482,Z3883⟩,⟨(R u27 Z916 27),(R Z1798 u107 107),Z2768,Z4039⟩,⟨(R u71 Z1150 71),Z2019,Z3317,Z4155⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
