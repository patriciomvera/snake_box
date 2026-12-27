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
private def s2457613 : Store4 := (node (node (node (node (node (node (lf 286725) (lf 3424615) (lf 286725) (lf 286725)) (lf 10994736874783114616866) (lf 4899528771) (lf 893027)) (node (node (lf 1433735) (lf 16912449541) (lf 1433735) (lf 1433735)) (lf 12953460909) (lf 13758980293) (lf 1135037413930401964)) (node (node (lf 50031738724379) (lf 138549740404776) (lf 50031738724379) (lf 50031738724379)) (lf 94902964506261946789871642) (lf 121510599237829) (lf 17249050873)) (node (lf 15101075617) (lf 516143) (lf 68725987057749) (lf 3309873))) (node (node (node (lf 873787397950718084) (lf 3408249) (lf 873787397950718084) (lf 873787397950718084)) (lf 7315234859) (lf 5436416071) (lf 61029808136231)) (node (node (lf 1543675923) (lf 14227767303) (lf 1543675923) (lf 1543675923)) (lf 33538930286613) (lf 7449731143) (lf 17248936173)) (node (node (lf 4093878299) (lf 126456320278586) (lf 4093878299) (lf 4093878299)) (lf 35738222026781) (lf 6510288981) (lf 3260675)) (node (lf 3557072931) (lf 11806208975238511067168) (lf 123709890928845) (lf 3277117))) (node (node (node (lf 1368199) (lf 3441023) (lf 1368199) (lf 1368199)) (lf 15906349229) (lf 1663051) (lf 61030211084331)) (node (node (lf 12147925139) (lf 12080021521) (lf 12147925139) (lf 12147925139)) (lf 1396149973103820838) (lf 114912858317001) (lf 811059)) (node (node (lf 14832345237) (lf 128656283091016) (lf 14832345237) (lf 14832345237)) (lf 106115557187757) (lf 136904298930377) (lf 3162383)) (node (lf 6912532515) (lf 9445602264933595480224) (lf 123160269373598) (lf 3195211))) (node (node (node (lf 1679517) (lf 12885426181) (lf 1679517) (lf 1679517)) (lf 12819226795) (lf 981897982156300482) (lf 130857655943338)) (node (node (lf 12416376969) (lf 15704342545) (lf 12416376969) (lf 12416376969)) (lf 106115288703145) (lf 6107586579) (lf 208915598639164)) (node (node (lf 14966579355) (lf 136354475212896) (lf 14966579355) (lf 14966579355)) (lf 9298023808194401697964) (lf 122060556427466) (lf 3211553)) (node (lf 97318121824421) (lf 4899512387) (lf 141302345375905) (lf 3490135)))) (node (node (node (node (lf 286739) (lf 3285391) (lf 286739) (lf 286739)) (lf 129204227498147) (lf 6912860231) (lf 7315677221)) (node (node (lf 1695919) (lf 1105937) (lf 1695919) (lf 1695919)) (lf 3959857203) (lf 14832771277) (lf 7449960495)) (node (node (lf 10404368998033204142098) (lf 116560312827956) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584825526706189451290) (lf 990910679573102740) (lf 17249050817)) (node (lf 2885984291) (lf 105565935583406) (lf 68725718556749) (lf 3473717))) (node (node (node (lf 303109) (lf 3539321) (lf 303109) (lf 303109)) (lf 4094009381) (lf 99135164195684672269221896) (lf 15503777959)) (node (node (lf 1812127763) (lf 15033171975) (lf 1812127763) (lf 1812127763)) (lf 11363464594523139899412) (lf 16040730831) (lf 17248936113)) (node (node (lf 6241394717) (lf 109964048269376) (lf 6241394717) (lf 6241394717)) (lf 68723570860085) (lf 8120967257) (lf 3449251)) (node (lf 3557138469) (lf 141300197744829) (lf 139103322218653) (lf 3440961))) (node (node (node (lf 13490266249) (lf 1105925) (lf 13490266249) (lf 13490266249)) (lf 7449485359) (lf 12175256455500821782594) (lf 13355938164705535475786)) (node (node (lf 117110136283283) (lf 12885426193) (lf 117110136283283) (lf 117110136283283)) (lf 1396149972701069334) (lf 14027432137) (lf 2031846)) (node (node (lf 2214846491) (lf 123159530176596) (lf 2214846491) (lf 2214846491)) (lf 103916399665309) (lf 1117015867454554312) (lf 3293455)) (node (lf 127004935774371) (lf 4765294659) (lf 1585320401323098192) (lf 3178833))) (node (node (node (lf 385041) (lf 14227767301) (lf 385041) (lf 385041)) (lf 16040583343) (lf 1679437) (lf 7315742765)) (node (node (lf 14563844233) (lf 16912449553) (lf 14563844233) (lf 14563844233)) (lf 136901614280873) (lf 51132995625029) (lf 141304224522429)) (node (node (lf 8191210140627843104918) (lf 138553901154406) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 9298023808193998979228) (lf 122060489179290) (lf 3457315)) (node (lf 828759099802173604) (lf 5704851525) (lf 9445746397716005126304) (lf 3490139)))) (node (node (node (node (lf 1335429) (lf 3359091) (lf 1335429) (lf 1335429)) (lf 129205167055019) (lf 127007486189767) (lf 7315431461)) (node (node (lf 270353) (lf 12080021511) (lf 270353) (lf 270353)) (lf 417827) (lf 15906611405) (lf 16040943847)) (node (node (lf 102815008776339) (lf 128654940913716) (lf 102815008776339) (lf 102815008776339)) (lf 104466222637226) (lf 990910679573102740) (lf 141303956119745)) (node (lf 6644129827) (lf 1581121) (lf 123709890977997) (lf 3408183))) (node (node (node (lf 1351813) (lf 3391869) (lf 1351813) (lf 1351813)) (lf 11611234469) (lf 119311039013061) (lf 843817)) (node (node (lf 10403094675) (lf 15704342535) (lf 10403094675) (lf 10403094675)) (lf 103366442524820) (lf 14966972615) (lf 17248690353)) (node (node (lf 10805813403) (lf 126456722931776) (lf 10805813403) (lf 10805813403)) (lf 35738221977629) (lf 66526426865737) (lf 3383707)) (node (lf 99517413499043) (lf 106115557171377) (lf 8265136760400524181660) (lf 3424579))) (node (node (node (lf 630801) (lf 1089553) (lf 630801) (lf 630801)) (lf 4228243495) (lf 120410416455883) (lf 131407546245323)) (node (node (lf 117110136348821) (lf 14227767313) (lf 117110136348821) (lf 117110136348821)) (lf 8120639541) (lf 696403) (lf 17249018073)) (node (node (lf 4228112411) (lf 138552693194836) (lf 4228112411) (lf 4228112411)) (lf 106115557138605) (lf 50033349713947) (lf 3277077)) (node (lf 1035923583082487942) (lf 6644392003) (lf 12986944727638820388896) (lf 3391829))) (node (node (node (lf 385055) (lf 15033171973) (lf 385055) (lf 385055)) (lf 11215841098488869093392) (lf 7315497035) (lf 8389500973)) (node (node (lf 828750302433935496) (lf 105564391079976) (lf 828750302433935496) (lf 828750302433935496)) (lf 16711688377) (lf 51133264076821) (lf 139104060407996)) (node (lf 10625612834976808796176) (lf 4362592303) (lf 68725987057755) (lf 3227943)) (node (lf 828759099802157192) (lf 117111478853827) (lf 876643) (lf 3408225)))) (node (node (node (node (lf 1597575) (lf 3506547) (lf 1597575) (lf 1597575)) (lf 1053944579064430763) (lf 1035941177349128326) (lf 7449927719)) (node (node (lf 1319057) (lf 12885426183) (lf 1319057) (lf 1319057)) (lf 1482805) (lf 5436465223) (lf 16040911023)) (node (node (lf 981871590655615122) (lf 109963645616186) (lf 981871590655615122) (lf 981871590655615122)) (lf 104466155389082) (lf 1540279456575832086) (lf 3187075)) (node (lf 11476983971) (lf 35738222010401) (lf 139103053766869) (lf 3359035))) (node (node (node (lf 319495) (lf 3539325) (lf 319495) (lf 319495)) (lf 12685025453) (lf 936859236700815496) (lf 598057)) (node (node (lf 46732801122323) (lf 16912449543) (lf 46732801122323) (lf 46732801122323)) (lf 4228325427) (lf 1712209) (lf 1153052362329948336)) (node (node (lf 10805813397) (lf 116561655005256) (lf 10805813397) (lf 10805813397)) (lf 68723570810925) (lf 15101272277) (lf 3244301)) (node (lf 1368103) (lf 141300197728417) (lf 9298167940976408625308) (lf 3227975))) (node (node (node (lf 1679505) (lf 12080021509) (lf 1679505) (lf 1679505)) (lf 11879702695) (lf 129207314784459) (lf 130857723322570)) (node (node (lf 253975) (lf 15033171985) (lf 253975) (lf 253975)) (lf 35737953542185) (lf 745555) (lf 2072701)) (node (node (lf 12819112095) (lf 136354072559706) (lf 12819112095) (lf 12819112095)) (lf 139101174472861) (lf 1558295504352788506) (lf 3244315)) (node (lf 2751782949) (lf 13624729795) (lf 141302345490641) (lf 3359063))) (node (node (node (lf 1302673) (lf 15704342533) (lf 1302673) (lf 1302673)) (lf 11879702697) (lf 6241755205) (lf 139104127639757)) (node (node (lf 972878685320429704) (lf 123156577386536) (lf 972878685320429704) (lf 972878685320429704)) (lf 33539064487963) (lf 12544200349672429731860) (lf 3129406)) (node (lf 123708011454623) (lf 4362592287) (lf 51133398294557) (lf 3260715)) (node (lf 58827026554915) (lf 954875284410613892) (lf 6913024067) (lf 3375461))))) (node (node (node (node (node (lf 155655) (lf 3457383) (lf 155655) (lf 155655)) (lf 10994736881380318609451) (lf 5302198343) (lf 811077)) (node (node (lf 1695879) (lf 16912523388) (lf 1695879) (lf 1695879)) (lf 12953460905) (lf 14832738507) (lf 1957999)) (node (node (lf 50031738740763) (lf 102266661453876) (lf 50031738740763) (lf 50031738740763)) (lf 11584834534455804051498) (lf 119311307415701) (lf 141304224751841)) (node (lf 8265006124671624773776) (lf 516127) (lf 53332555767837) (lf 3375413))) (node (node (node (lf 1089541) (lf 3424633) (lf 1089541) (lf 1089541)) (lf 3288703013) (lf 5436416069) (lf 13208364209366475784230)) (node (node (lf 1812111379) (lf 14228185172) (lf 1812111379) (lf 1812111379)) (lf 11363464596172608782372) (lf 14027448523) (lf 16040960209)) (node (node (lf 6241361947) (lf 128655343566906) (lf 6241361947) (lf 6241361947)) (lf 68723839311931) (lf 5973385289) (lf 3326211)) (node (lf 29140078370853) (lf 11806208974138999439392) (lf 139103322218709) (lf 3350935))) (node (node (node (lf 1630343) (lf 3506559) (lf 1630343) (lf 1630343)) (lf 8707709976289488486564) (lf 58829979623499) (lf 59930565173291)) (node (node (lf 14295408787) (lf 12080783412) (lf 14295408787) (lf 14295408787)) (lf 1396149973103820822) (lf 14027448521) (lf 679987)) (node (node (lf 14832607389) (lf 136352864600136) (lf 14832607389) (lf 14832607389)) (lf 106115557187741) (lf 15101272265) (lf 3211535)) (node (lf 6912598055) (lf 9445602264933327044768) (lf 123160269275294) (lf 3244363))) (node (node (node (lf 1679533) (lf 12885991488) (lf 1679533) (lf 1679533)) (lf 16040452267) (lf 1053955576194228418) (lf 1941613)) (node (node (lf 14564139159) (lf 15704662122) (lf 14564139159) (lf 14564139159)) (lf 12953526453) (lf 1744981) (lf 1711436585126035516)) (node (node (lf 12819095703) (lf 138553498501216) (lf 12819095703) (lf 12819095703)) (lf 9298023808194401697948) (lf 999920078253801626) (lf 3277089)) (node (lf 101716168335525) (lf 5704818755) (lf 9445746397716005191888) (lf 3359067)))) (node (node (node (node (lf 548883) (lf 3309935) (lf 548883) (lf 548883)) (lf 129205167038635) (lf 98531217785703672605851654) (lf 892997)) (node (node (lf 927837191354318982) (lf 1187975) (lf 927837191354318982) (lf 927837191354318982)) (lf 3557187619) (lf 15906513101) (lf 7449927759)) (node (node (lf 102815008792731) (lf 119858847760436) (lf 102815008792731) (lf 102815008792731)) (lf 11584834533905444192282) (lf 120960776315028) (lf 141304224555201)) (node (lf 6644080675) (lf 105565935583390) (lf 68725718556701) (lf 3506485))) (node (node (node (lf 565253) (lf 3187075) (lf 565253) (lf 565253)) (lf 7315234853) (lf 110514274869385) (lf 130857387475110)) (node (node (lf 3422740499) (lf 15033491552) (lf 3422740499) (lf 3422740499)) (lf 11363464596172608667668) (lf 13893198023) (lf 17248919761)) (node (node (lf 4093878293) (lf 116561118134336) (lf 4093878293) (lf 4093878293)) (lf 68723570860077) (lf 8120901705) (lf 3482023)) (node (lf 88253503491431971867082756) (lf 106115691389105) (lf 139103053717709) (lf 3522881))) (node (node (node (lf 7379454313395251101828) (lf 1089543) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 3154468903) (lf 12175328513094859710530) (lf 13355938164705535475754)) (node (node (lf 12147990677) (lf 12886089792) (lf 12147990677) (lf 12147990677)) (lf 1515577) (lf 15101206733) (lf 2039929)) (node (node (lf 2214846487) (lf 126458065109076) (lf 2214846487) (lf 2214846487)) (lf 139100906021045) (lf 1794139) (lf 3326223)) (node (lf 127005338443943) (lf 5033730115) (lf 1585320401323098144) (lf 3211601))) (node (node (node (lf 647185) (lf 14228168788) (lf 647185) (lf 647185)) (lf 8781505959783715651750) (lf 5436448843) (lf 68726792478797)) (node (node (lf 14564139157) (lf 16912621692) (lf 14564139157) (lf 14564139157)) (lf 16711622837) (lf 51132995624981) (lf 140754468831452)) (node (node (lf 1318945) (lf 136355146301546) (lf 1318945) (lf 1318945)) (lf 1564735) (lf 1810525) (lf 3522851)) (node (lf 792726454291169416) (lf 5704884293) (lf 9445746397715736690848) (lf 3277149)))) (node (node (node (node (lf 1597573) (lf 3391859) (lf 1597573) (lf 1597573)) (lf 129205167022243) (lf 927851487757353094) (lf 1603340847549022244)) (node (node (lf 401425) (lf 12080701492) (lf 401425) (lf 401425)) (lf 417811) (lf 8707854109071898132676) (lf 16040943823)) (node (node (lf 120409073901723) (lf 136351522422836) (lf 120409073901723) (lf 120409073901723)) (lf 104466222637210) (lf 5973368855) (lf 17248821441)) (node (lf 87650737709102135901454371) (lf 35738356260921) (lf 139103322218715) (lf 3424567))) (node (node (node (lf 1613957) (lf 3416479) (lf 1613957) (lf 1613957)) (lf 12684992683) (lf 114912455598217) (lf 6912811049)) (node (node (lf 10403111059) (lf 15704580202) (lf 10403111059) (lf 10403111059)) (lf 101167217803412) (lf 16040714439) (lf 140753462198480)) (node (node (lf 10537361557) (lf 128655746220096) (lf 10537361557) (lf 10537361557)) (lf 68723839311925) (lf 66526963769417) (lf 3178761)) (node (lf 99517413531813) (lf 141300197728441) (lf 9298167940976811344028) (lf 3227973))) (node (node (node (lf 9887797121271134814212) (lf 1187973) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449468967) (lf 129206509478091) (lf 131407546245291)) (node (node (lf 7822230220957683957892) (lf 14228267092) (lf 7822230220957683957892) (lf 7822230220957683957892)) (lf 4362543145) (lf 6107603027) (lf 17249018041)) (node (node (lf 4228112407) (lf 123159932829786) (lf 4228112407) (lf 4228112407)) (lf 106115557138589) (lf 1558296054712647754) (lf 3293461)) (node (lf 1035923583015338118) (lf 97322144410151951708749891) (lf 123710025212121) (lf 3424597))) (node (node (node (lf 647199) (lf 15033475168) (lf 647199) (lf 647199)) (lf 106114751783085) (lf 5436448837) (lf 16980484331)) (node (node (lf 972865490509791368) (lf 109962437656616) (lf 972865490509791368) (lf 972865490509791368)) (lf 16711622825) (lf 48933972254741) (lf 1153060608667254972)) (node (lf 10625756950164884652048) (lf 4362592287) (lf 53332555816989) (lf 3408169)) (node (lf 1400875) (lf 117111747289283) (lf 811075) (lf 3440993)))) (node (node (node (node (lf 1335443) (lf 3539315) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 1646665) (lf 61029808365639)) (node (node (lf 1450129) (lf 12886007872) (lf 1450129) (lf 1450129)) (lf 33538661834789) (lf 7449747535) (lf 131407411994831)) (node (node (lf 1286173) (lf 116560715481146) (lf 1286173) (lf 1286173)) (lf 1548349) (lf 188022394503190) (lf 3195139)) (node (lf 93469629776035) (lf 11806208975238779568176) (lf 121510733455517) (lf 3391803))) (node (node (node (lf 581639) (lf 3359103) (lf 581639) (lf 581639)) (lf 15906250925) (lf 972888033719779464) (lf 8120770601)) (node (node (lf 46732801187861) (lf 16912539772) (lf 46732801187861) (lf 46732801187861)) (lf 4228325399) (lf 53331750412361) (lf 140753461969072)) (node (node (lf 12684894365) (lf 119860189937736) (lf 12684894365) (lf 12684894365)) (lf 68723570810909) (lf 136903762026697) (lf 3260685)) (node (lf 2751782947) (lf 7121298999747529801888) (lf 123710025195727) (lf 3342663))) (node (node (node (lf 1286277) (lf 12080685108) (lf 1286277) (lf 1286277)) (lf 12819243183) (lf 129206509461699) (lf 130857723322538)) (node (node (lf 10671546515) (lf 15033573472) (lf 10671546515) (lf 10671546515)) (lf 66524816023605) (lf 680003) (lf 68726792364093)) (node (node (lf 14966595743) (lf 138553095848026) (lf 14966595743) (lf 14966595743)) (lf 139100905971885) (lf 122610379350219) (lf 3277083)) (node (lf 3288670247) (lf 111063963566275) (lf 141302345490593) (lf 3408215))) (node (node (node (lf 1433745) (lf 15704563818) (lf 1433745) (lf 1433745)) (lf 12953460911) (lf 7315497029) (lf 139104127639725)) (node (node (lf 972878685320413320) (lf 126455112319016) (lf 972878685320413320) (lf 972878685320413320)) (lf 33539064422427) (lf 12544182333624451366932) (lf 25636487230)) (node (lf 12953329821) (lf 516155) (lf 68725718605901) (lf 3309867)) (node (lf 58827831894059) (lf 954875284611965060) (lf 6913024035) (lf 3391845))))) (node (node (node (node (node (lf 286727) (lf 3391851) (lf 286727) (lf 286727)) (lf 102816082665643) (lf 6912811079) (lf 811045)) (node (node (lf 1433759) (lf 139271) (lf 1433759) (lf 1433759)) (lf 7084346957107568115856) (lf 15906480331) (lf 7449960551)) (node (node (lf 50031738707987) (lf 105565196386356) (lf 50031738707987) (lf 50031738707987)) (lf 11584834534455804051482) (lf 121510330671253) (lf 141304224751809)) (node (lf 1335331) (lf 106115691405487) (lf 68725987057741) (lf 3391797))) (node (node (node (lf 73733) (lf 3449251) (lf 73733) (lf 73733)) (lf 4094042157) (lf 5973286981) (lf 16040911015)) (node (node (lf 3422724115) (lf 14630469639) (lf 3422724115) (lf 3422724115)) (lf 11363464596172608782356) (lf 14027448519) (lf 16040960177)) (node (node (lf 2214830101) (lf 136351925076026) (lf 2214830101) (lf 2214830101)) (lf 33539064504365) (lf 8120901717) (lf 3350935)) (node (lf 3020234789) (lf 106115691421881) (lf 123709890928797) (lf 3375425))) (node (node (node (lf 1122313) (lf 3539327) (lf 1122313) (lf 1122313)) (lf 1433647) (lf 58829979639883) (lf 59930564976683)) (node (node (lf 99516339626131) (lf 12482723857) (lf 99516339626131) (lf 99516339626131)) (lf 1396146674166186006) (lf 15101206735) (lf 203416228479026)) (node (node (lf 8117414157133615939732) (lf 138551887888456) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 139101174472891) (lf 16711950553) (lf 3244303)) (node (lf 88859811084653856798556166) (lf 9445602263833815416992) (lf 122610177917086) (lf 3260747))) (node (node (node (lf 918828892453732484) (lf 13422362629) (lf 918828892453732484) (lf 918828892453732484)) (lf 12819226791) (lf 1053962173263995074) (lf 8389501035)) (node (node (lf 14563942549) (lf 16643981329) (lf 14563942549) (lf 14563942549)) (lf 136902151184565) (lf 51133264076883) (lf 141304224653533)) (node (node (lf 14966579351) (lf 128658296356966) (lf 14966579351) (lf 14966579351)) (lf 9298023808194401632412) (lf 122060556427418) (lf 3391779)) (node (lf 97318121808009) (lf 46734412161093) (lf 8302034753247350751392) (lf 3391835)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342703) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 102816082649251) (lf 113812943986883) (lf 892965)) (node (node (lf 1187857) (lf 11274616839) (lf 1187857) (lf 1187857)) (lf 3557187603) (lf 14832738501) (lf 7449927727)) (node (node (lf 102814874558611) (lf 123157382692916) (lf 102814874558611) (lf 102814874558611)) (lf 105016045559979) (lf 118761551593620) (lf 17249018081)) (node (lf 2886000675) (lf 105565935485086) (lf 105180088500219139439820828) (lf 3522869))) (node (node (node (lf 1122437) (lf 3219847) (lf 1122437) (lf 1122437)) (lf 7315365933) (lf 119311039013063) (lf 991335)) (node (node (lf 5570256915) (lf 15435874311) (lf 5570256915) (lf 5570256915)) (lf 103915996881045) (lf 14966972619) (lf 17248919729)) (node (node (lf 6241361941) (lf 119859653066816) (lf 6241361941) (lf 6241361941)) (lf 68723570860061) (lf 53332287332425) (lf 3514795)) (node (lf 95119098552483) (lf 141300197744817) (lf 139103053717661) (lf 3547567))) (node (node (node (lf 237585) (lf 139269) (lf 237585) (lf 237585)) (lf 4228243499) (lf 12175328519692063703115) (lf 13355929156955920744490)) (node (node (lf 14295474325) (lf 13422362641) (lf 14295474325) (lf 14295474325)) (lf 4362543157) (lf 15101206729) (lf 8120901689)) (node (node (lf 4228128799) (lf 128657088397396) (lf 4228128799) (lf 4228128799)) (lf 139100906021037) (lf 51133398278171) (lf 3178773)) (node (lf 127005338427555) (lf 5033746499) (lf 1585320401323032608) (lf 3342673))) (node (node (node (lf 253959) (lf 14630469637) (lf 253959) (lf 253959)) (lf 1450033) (lf 5167996997) (lf 68726792478765)) (node (node (lf 12416458889) (lf 98967321215016) (lf 12416458889) (lf 12416458889)) (lf 12953526441) (lf 46734814781461) (lf 140754468831420)) (node (node (lf 53330676293663) (lf 138554169589866) (lf 53330676293663) (lf 53330676293663)) (lf 4362592315) (lf 53332555817045) (lf 3227941)) (node (lf 828755251310133384) (lf 97926090784102505085681668) (lf 9445746396616225063072) (lf 3318163)))) (node (node (node (node (lf 1204359) (lf 3424627) (lf 1204359) (lf 1204359)) (lf 837765199746654370) (lf 1035937878814244998) (lf 1892455)) (node (node (lf 663569) (lf 12482723847) (lf 663569) (lf 663569)) (lf 3959840803) (lf 1695823) (lf 16040943791)) (node (node (lf 120409073868947) (lf 138550545711156) (lf 120409073868947) (lf 120409073868947)) (lf 855787295844155546) (lf 188022394601542) (lf 1157563659344150720)) (node (lf 11208532131) (lf 35738356260897) (lf 123709890977949) (lf 3506487))) (node (node (node (lf 73735) (lf 3441021) (lf 73735) (lf 73735)) (lf 15906218155) (lf 972891882211819716) (lf 991305)) (node (node (lf 84672462880915) (lf 16643981319) (lf 84672462880915) (lf 84672462880915)) (lf 103366241058964) (lf 16040845519) (lf 140753462198448)) (node (node (lf 12684861595) (lf 136352327729216) (lf 12684861595) (lf 12684861595)) (lf 68723839311917) (lf 123709622493385) (lf 3178765)) (node (lf 774711505958748292) (lf 106115557105825) (lf 9298167940976811278492) (lf 3342661))) (node (node (node (lf 1286289) (lf 11274616837) (lf 1286289) (lf 1286289)) (lf 7449600047) (lf 120410282221763) (lf 130307900137643)) (node (node (lf 1237015) (lf 14630469649) (lf 1237015) (lf 1237015)) (lf 8120705081) (lf 5704933443) (lf 16711884985)) (node (node (lf 10805829787) (lf 126458467762266) (lf 10805829787) (lf 10805829787)) (lf 139101174472885) (lf 1558296054712647706) (lf 3162395)) (node (lf 1384489) (lf 13356277955) (lf 141302345490653) (lf 3490133))) (node (node (node (lf 647215) (lf 15435874309) (lf 647215) (lf 647215)) (lf 11879702701) (lf 6241787981) (lf 15906726093)) (node (node (lf 972878685320429716) (lf 116559507521576) (lf 972878685320429716) (lf 972878685320429716)) (lf 1116998273120764072) (lf 51132995510293) (lf 3129454)) (node (lf 12953329823) (lf 532543) (lf 51133398294605) (lf 3162411)) (node (lf 32438747504683) (lf 117111747322053) (lf 811043) (lf 3490145)))) (node (node (node (node (lf 1597587) (lf 3252619) (lf 1597587) (lf 1597587)) (lf 3288703019) (lf 44535120453701) (lf 61029808365607)) (node (node (lf 1712273) (lf 13422362631) (lf 1712273) (lf 1712273)) (lf 33538661834773) (lf 5302214727) (lf 131407411994799)) (node (node (lf 2214830107) (lf 119859250413626) (lf 2214830107) (lf 2214830107)) (lf 35738222026805) (lf 188021991850006) (lf 3219847)) (node (lf 1351717) (lf 11806208975238779568160) (lf 139103053766861) (lf 3440955))) (node (node (node (lf 1122439) (lf 3383707) (lf 1122439) (lf 1122439)) (lf 12684992677) (lf 972891882211819656) (lf 1925227)) (node (node (lf 10182836931262867980292) (lf 11274616849) (lf 10182836931262867980292) (lf 10182836931262867980292)) (lf 3825524759) (lf 53331750395977) (lf 140753327751344)) (node (node (lf 14832378013) (lf 123158724870216) (lf 14832378013) (lf 14832378013)) (lf 95507501207548606221221916) (lf 14564368585) (lf 3293453)) (node (lf 6912548903) (lf 9445602264933595545776) (lf 123710025195679) (lf 3408201))) (node (node (node (lf 1417349) (lf 12482723845) (lf 1417349) (lf 1417349)) (lf 16040468655) (lf 129207314800843) (lf 1071986469458493610)) (node (node (lf 86871553228934) (lf 15435874321) (lf 86871553228934) (lf 86871553228934)) (lf 66524279119913) (lf 679955) (lf 208915598770268)) (node (node (lf 10671579287) (lf 126458870415456) (lf 10671579287) (lf 10671579287)) (lf 139100905971869) (lf 122610379350171) (lf 3326235)) (node (lf 3288670245) (lf 1613893) (lf 141302345474265) (lf 3424599))) (node (node (node (lf 1695889) (lf 16643981317) (lf 1695889) (lf 1695889)) (lf 106114751766697) (lf 7315628109) (lf 16980484301)) (node (node (lf 1269787) (lf 128654135607336) (lf 1269787) (lf 1269787)) (lf 34638576115739) (lf 12544200348022960848916) (lf 25636487230)) (node (lf 15100813469) (lf 4228341807) (lf 68725718605853) (lf 3211569)) (node (lf 58827831861283) (lf 1630279) (lf 7181459523) (lf 3424613))))) (node (node (node (node (node (lf 548871) (lf 3441003) (lf 548871) (lf 548871)) (lf 102815948431523) (lf 6912794691) (lf 7315677253)) (node (node (lf 1695903) (lf 1187847) (lf 1695903) (lf 1695903)) (lf 434227) (lf 14027432133) (lf 7449960527)) (node (node (lf 10404224882845128286226) (lf 109963242962996) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 11584834534455803985946) (lf 120960776315076) (lf 17249050849)) (node (lf 2617548835) (lf 106115691405471) (lf 68725987057693) (lf 3424565))) (node (node (node (lf 172037) (lf 3506553) (lf 172037) (lf 172037)) (lf 7315267629) (lf 5973352521) (lf 131407143297191)) (node (node (lf 5570207763) (lf 14630838362) (lf 5570207763) (lf 5570207763)) (lf 11363446580124630417428) (lf 14966989007) (lf 17248936145)) (node (node (lf 4093911069) (lf 138550948364346) (lf 4093911069) (lf 4093911069)) (lf 33539064504349) (lf 6510288969) (lf 3416479)) (node (lf 3557105701) (lf 106115691421857) (lf 139103322218701) (lf 3408193))) (node (node (node (lf 9740205138888510980100) (lf 57349) (lf 9740205138888510980100) (lf 9740205138888510980100)) (lf 3288719403) (lf 58829979607107) (lf 61030076604459)) (node (node (lf 117108525670547) (lf 12483436602) (lf 117108525670547) (lf 117108525670547)) (lf 1396149973103722518) (lf 123709085556937) (lf 2040039)) (node (node (lf 1302559) (lf 119860995244116) (lf 1302559) (lf 1302559)) (lf 103916399665325) (lf 16711885001) (lf 3260687)) (node (lf 96218610196643) (lf 1597507) (lf 1843297) (lf 3342667))) (node (node (node (lf 253969) (lf 13422862408) (lf 253969) (lf 253969)) (lf 16040452263) (lf 1053962173398212802) (lf 7315742797)) (node (node (lf 12416360585) (lf 16644186232) (lf 12416360585) (lf 12416360585)) (lf 12416622761) (lf 48933972369429) (lf 141304224653501)) (node (node (lf 14966841503) (lf 136354877866086) (lf 14966841503) (lf 14966841503)) (lf 9298010295745849426076) (lf 120960977551514) (lf 3424547)) (node (lf 6789194545579406164104) (lf 5167980613) (lf 9445746397716005191840) (lf 3440987)))) (node (node (node (node (lf 1204357) (lf 3482023) (lf 1204357) (lf 1204357)) (lf 129204361715875) (lf 127007083520195) (lf 565285)) (node (node (lf 139273) (lf 11275395112) (lf 139273) (lf 139273)) (lf 483379) (lf 15906480325) (lf 13503516619794991923246)) (node (node (lf 120409073885339) (lf 126455917625396) (lf 120409073885339) (lf 120409073885339)) (lf 103916399583387) (lf 120960574849172) (lf 17249018049)) (node (lf 3422871587) (lf 105015844126878) (lf 123709890978005) (lf 3359031))) (node (node (node (lf 1220741) (lf 3375485) (lf 1220741) (lf 1220741)) (lf 11879686315) (lf 114912455614601) (lf 843849)) (node (node (lf 10134659219) (lf 15436144742) (lf 10134659219) (lf 10134659219)) (lf 103366442524836) (lf 16040714443) (lf 15906513073)) (node (node (lf 6241624093) (lf 123158187999296) (lf 6241624093) (lf 6241624093)) (lf 35738221977645) (lf 66526963769429) (lf 3547567)) (node (lf 99517145063587) (lf 141300197744801) (lf 9298167940976811344076) (lf 3391811))) (node (node (node (lf 368657) (lf 1187845) (lf 368657) (lf 368657)) (lf 7449468971) (lf 113813212455107) (lf 13355938164155175485482)) (node (node (lf 14295670933) (lf 13422960712) (lf 14295670933) (lf 14295670933)) (lf 3825639465) (lf 8265082710607389065360) (lf 206716306915384)) (node (node (lf 2080595991) (lf 136353669906516) (lf 2080595991) (lf 2080595991)) (lf 139100906021021) (lf 51133398212635) (lf 3227925)) (node (lf 783718705347707014) (lf 6644359235) (lf 1585320401054597152) (lf 3375445))) (node (node (node (lf 647175) (lf 14630821978) (lf 647175) (lf 647175)) (lf 35737416622121) (lf 6241755211) (lf 8389501005)) (node (node (lf 14564139169) (lf 102265856147496) (lf 14564139169) (lf 14564139169)) (lf 136902151184553) (lf 51133264076869) (lf 140754468700348)) (node (node (lf 53330676293661) (lf 138555109113976) (lf 53330676293661) (lf 53330676293661)) (lf 4362592315) (lf 53332555817037) (lf 3162407)) (node (lf 828759099802173576) (lf 112713432342723) (lf 843875) (lf 3375457)))) (node (node (node (node (lf 1335431) (lf 3473779) (lf 1335431) (lf 1335431)) (lf 1053937981860438178) (lf 1035941177416278150) (lf 7449927751)) (node (node (lf 1187977) (lf 12483354682) (lf 1187977) (lf 1187977)) (lf 3959840787) (lf 5436465227) (lf 16040911055)) (node (node (lf 837756402579759250) (lf 105565599039546) (lf 837756402579759250) (lf 837756402579759250)) (lf 103366643761306) (lf 188022394601494) (lf 3162371)) (node (lf 11476967587) (lf 35738356228129) (lf 121510733455565) (lf 3522871))) (node (node (node (lf 188423) (lf 3506557) (lf 188423) (lf 188423)) (lf 11879686309) (lf 7969930299079227113608) (lf 991273)) (node (node (lf 1220629) (lf 16644104312) (lf 1220629) (lf 1220629)) (lf 846777897163456660) (lf 8781650092566125297862) (lf 130857723101360)) (node (node (lf 14832345243) (lf 138551351017536) (lf 14832345243) (lf 14832345243)) (lf 68723839311901) (lf 136904298930389) (lf 3195149)) (node (lf 810742502000967812) (lf 141300197728433) (lf 9298154428528259072156) (lf 3162439))) (node (node (node (lf 1417361) (lf 11275378728) (lf 1417361) (lf 1417361)) (lf 11879702699) (lf 129206375243971) (lf 131407411765419)) (node (node (lf 188435) (lf 14630920282) (lf 188435) (lf 188435)) (lf 8120639529) (lf 5704933395) (lf 140754200232120)) (node (node (lf 10805829783) (lf 128657491050586) (lf 10805829783) (lf 10805829783)) (lf 139101174472877) (lf 1558296054712582170) (lf 3195163)) (node (lf 26940786663461) (lf 13624713411) (lf 123710025179345) (lf 3539285))) (node (node (node (lf 9961593105864873607174) (lf 15436128358) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 106114751783081) (lf 7315529805) (lf 15906726061)) (node (node (lf 972878684649324680) (lf 119858042454056) (lf 972878684649324680) (lf 972878684649324680)) (lf 1531963) (lf 12544200349672429731908) (lf 25636487230)) (node (lf 15100813471) (lf 4362592303) (lf 68725718605909) (lf 3244331)) (node (lf 58827831877675) (lf 918844288368394372) (lf 7181492323) (lf 3514795)))) (node (node (node (node (lf 1597603) (lf 3375481) (lf 1597603) (lf 1597603)) (lf 3020251173) (lf 4899528773) (lf 56631493189671)) (node (node (lf 1204243) (lf 13422878792) (lf 1204243) (lf 1204243)) (lf 33538930286629) (lf 7449731147) (lf 1076488969238724782)) (node (node (lf 1946378261) (lf 123157785346106) (lf 1946378261) (lf 1946378261)) (lf 35738222026797) (lf 1777753) (lf 3227907)) (node (lf 2751766563) (lf 11806208975238779502624) (lf 139103053766813) (lf 3522875))) (node (node (node (lf 1237127) (lf 3408255) (lf 1237127) (lf 1237127)) (lf 15906218149) (lf 972891882211803272) (lf 61030211084363)) (node (node (lf 10182981046450943836164) (lf 11275477032) (lf 10182981046450943836164) (lf 10182981046450943836164)) (lf 4228276247) (lf 12396576851988690042896) (lf 811091)) (node (node (lf 12684861589) (lf 126457259802696) (lf 12684861589) (lf 12684861589)) (lf 106115557187765) (lf 16711885013) (lf 3326221)) (node (lf 3154436131) (lf 9445602264933595545760) (lf 123160269373646) (lf 3424585))) (node (node (node (lf 1417373) (lf 12483338298) (lf 1417373) (lf 1417373)) (lf 11745452199) (lf 129207314768067) (lf 129758144315562)) (node (node (lf 14563860629) (lf 15436226662) (lf 14563860629) (lf 14563860629)) (lf 66524816023593) (lf 6107586627) (lf 208915598770236)) (node (node (lf 12819095707) (lf 128657893703776) (lf 12819095707) (lf 12819095707)) (lf 7084401006900703232156) (lf 121510733373595) (lf 3178785)) (node (lf 89462576903014139050622984) (lf 46734143692867) (lf 141302345474209) (lf 3473751))) (node (node (node (lf 1302663) (lf 16644087928) (lf 1302663) (lf 1302663)) (lf 11879686313) (lf 14027432139) (lf 16980484269)) (node (node (lf 50029859676187) (lf 136350717116456) (lf 50029859676187) (lf 50029859676187)) (lf 32439015923739) (lf 12544200349672429617172) (lf 25636487230)) (node (lf 123708011454621) (lf 4228341791) (lf 53332555767885) (lf 3260721)) (node (lf 10994520702001000833058) (lf 43435608825923) (lf 7181459491) (lf 3457381))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x25c64a7852112c1 0x25c429285291291 0xb4416a890492e3 0x25d616582af12e7) (w 0x25de294852b1279 0x20d24bcc9710d9d 0x1d0c03b497b8e52 0x1c6c416874292fb)) (q (w 0x70c4bfc00d00ee 0xccc36f49818382 0x26161bd86f69307 0x1924c3c33f0625) (w 0x1e3a33cc67b0cf2 0x20ac39a4989907a 0x344c5c0530e2e 0x263e22f865e931b))) (q (q (w 0x1cda38bc7170019 0x1d0c4c8c0530e3a 0x90424280649327 0x1924cac65b0cc2) (w 0x6a44c549978b3a 0x1cc43e7498b801a 0x266e38d800c9333 0x13e44cec9990fb1)) (q (w 0x6f4160499f8a2e 0x268e39587fe9343 0x15924d2c1150ac9 0x13e24d3c31302ce) (w 0x203c40149a9816e 0x36406b89809007 0x26ae24286ea9303 0x26b62f886650c91)))) (q (q (q (w 0x19824d7c6970115 0x17cc00649b18426 0x26aa4d9c71d0e36 0x123403249ab8906) (w 0x14341588143136b 0xca415149b78a16 0x20243bc49b98512 0xd5437647798eb6)) (q (w 0x26f61aa83c49377 0x1ee24dfc4d309f5 0x27063a287b9903a 0x270e3ee88251081) (w 0x27160148027054d 0xc0c3ccc7310f31 0x1dc640e8770938f 0x20ea4e4c5710dc1))) (q (q (w 0x273640f89cb907a 0x1e2a4e7c8330fa1 0x1cb43ea49d18fee 0x27564e686ce93a7) (w 0x1b3a4ebc35700c9 0x276e39389d99042 0xa0c0f749dd8fa2 0x1e324f0c2ef13bf)) (q (w 0x276c3c2478d8e5e 0x1bda4f1c2a713b7 0xf124f2c7311076 0x26243c149e78506) (w 0xa1c15382c113d3 0x26fa4f5c029004e 0x20c24dfc02b004e 0x27be41089ed9066))))) (q (q (q (q (w 0x1f5a4f8c5ab0dd5 0x160427f49f38e5e 0x27de19186e093eb 0xac01384d109f5) (w 0x27ee1a5831293f3 0x1be24fec2830785 0x1bd24ffc7311076 0x1be2500c5150942)) (q (w 0x28163678a03939a 0x1e0a227c44f07b5 0x20b43ab4a0793fe 0x28260b3838c8eaf) (w 0x282e41188250f51 0x208a3aac82b0ea9 0xfd428347298e52 0x188a507c5a1141b))) (q (q (w 0x19fc0324a118d0a 0x1fee41987fa9427 0x1bd23c2c8330f09 0x28562e7849b8936) (w 0x1e9a50bc4fd10d1 0x266441d4a198f0a 0x286e132808a9333 0x21a250ec9cb0fdd)) (q (w 0x25ec3c34a1f93f2 0x288633e8a1292f7 0x1bd2511c97b0dc1 0xd54377468b8d16) (w 0x1bd434186ba944b 0x1bc2513c7311076 0x1ffc3094a298696 0x13ec3c486bf0e56)))) (q (q (q (w 0xd5433188590556 0x220437786eb0636 0x9c27f856b0b02 0x1fc227fc02b0052) (w 0xc12395c7d11066 0x1c943a547ff8652 0xa0c1dd472580ee 0xcfc157474b85c2)) (q (w 0xac01389f49457 0x28b617089e693eb 0x278a517c3230609 0x278e0148027050e) (w 0xac4518c23d0565 0x213c01180cf136e 0xf5c2558418936f 0x17842b0843d087e))) (q (q (w 0x15dc43680f90bb6 0x148438688708bb7 0x147c17589b710d2 0x28ce17586d68bc3) (w 0x17862f08a358a3e 0x21a44fc89990df1 0x28da51cc53f146f 0xbac1ba8a39136e)) (q (w 0x21822f0c5e1146f 0x28ee2f08a398e1e 0x145251ec83d0fb1 0x134427f8a3f933a) (w 0x21a44328871080a 0x14fc2a3854510ea 0x28ec51a86d70d8e 0x13fe17585e110c2)))))) (q (q (q (q (q (w 0x14522f0c8250fb9 0x28ee37c8a359386 0xdd437c4a41880a 0x2916398883b1487) (w 0x9c14382a70f06 0x28e427f88590052 0x14fc50f4a4790fa 0xdd44f54a1f8a3e)) (q (w 0x21543638875037a 0x27ae17882f310c2 0x1cb43ea8a1f0dad 0x27ac14382a70f16) (w 0x13fc42c8029004e 0x13f227fc87d148e 0x22043e785df0bb6 0x124381873101f2))) (q (q (w 0x290c43288711076 0xb4c291852110aa 0x21240158027146e 0x28e426882cb01aa) (w 0x1b1c36889b710d2 0x13fc165887d10b2 0x1e2e4e5882e8bb7 0xb3451c49b78dba)) (q (w 0x176e27f887d0bb6 0x27ae39887d90a29 0x21943e784d1080a 0x14fc2a38a1f10d2) (w 0x1b1c36b88750a3e 0x21f427f85db0596 0x176e1ba86f689ff 0xe8250fc9cf1041)))) (q (q (q (w 0x199443c4a378492 0x291e1bd86f89473 0x1aca524c2d50d9d 0x27e2525c6bd04ba) (w 0xb6c3674a4d8a4a 0x294614183bc949f 0x284e09e84911425 0xac24d7c699135d)) (q (w 0x150c2f54a5386aa 0x12bc25186ba94ab 0x265e2cf899694af 0x2966317863111e5) (w 0x296449f863911f5 0x1bb41ab899694b7 0xd643774a5d8dd6 0x19f44cb806514bf))) (q (q (w 0x219a530ca5d0cfe 0x18e44674a638c72 0x299e24683f894cb 0x124403285a90d01) (w 0x275e1ac89d694d3 0x17c44b3869112d5 0x16b45104a6b8bde 0x27c2536c6ef0dda)) (q (w 0x1c2453689d70cfa 0xd8c02f836093e3 0xf5c24083f886c3 0x1bee1b786fa86c7) (w 0x41422384431319 0x7f42aa85530202 0x1fb44054a6f83ee 0x29c603b868f0e92))))) (q (q (q (q (w 0x1b72539c3330dc1 0x101428a4a758cca 0x1c5e38c871694ef 0x1c661fe83dd0871) (w 0x14a53cc635119d 0xc7415147358e6a 0xe7253dc2db0512 0x151c4674a7d863a)) (q (w 0x29fe316862f11ce 0x1da540c2870585 0x2a0e0b789939326 0x1c7638e83e31335) (w 0xc4238dc82d0e35 0x1adc35d86810dce 0x1bdc1478683118e 0x232c1c683750582))) (q (q (w 0x1cc43c7883b05da 0x16402b86cf103e 0x27404d807b00f2 0x85c0f882cb0a3e) (w 0x15c0f581b90392 0x67404d809700f6 0x7c23c7ca7f11be 0x25c3c788e705e6)) (q (w 0x1b123c7c19d0136 0x199436f499b851e 0x231c1a588eb14ff 0x2dc15a831b1336) (w 0x238c2f8851f09f6 0x233c29d88d309a2 0x1f440ce860f0c72 0x69c46188311026)))) (q (q (q (w 0x239a307c78f117e 0x22fc307899b8c6e 0x136c38b460f8f1e 0x2a1616586ce8f1f) (w 0x25c31b88bf03e2 0x231a543c19d0136 0xdac1bd83c1068a 0x1c9c4108a869513)) (q (w 0x7c2307c51f0c1e 0xf0a543c09b012e 0x26403d8079071e 0x1b544734a8b8136) (w 0x151c5324a8d8c1e 0x2a340ce8a87117e 0x237a307c60f11ce 0x1cbc3d54a658d8e))) (q (q (w 0x21143d5c39d0e5f 0x18dc0f888be950f 0xaaa546c09b012e 0x164c3774a8f93b6) (w 0x2a4e53c88e69523 0x13e254ac6830de9 0x150c53c4a9789a2 0x2a6e18d86f09533)) (q (w 0x13da54ec36b0df1 0xc6c1514a9f89a2 0x2a8e34186b69543 0x233a552c3e909ed) (w 0x10f453c4aa7887a 0x2aae51e881e9553 0x3724cfc4d1133d 0x1e44458aad815e))))))) (q (q (q (q (q (q (w 0x2ac621f88ce955f 0x2ace04e8097087d 0x2acc55ac3e9119d 0x1cc43e784f707ba) (w 0x134429285170fb2 0xbac07d4ab381aa 0x25c5578ab311ce 0x6f45324aaf8132)) (q (w 0xfe421b4ab3858a 0x147429183fd119e 0x1e5439687e10a2e 0xb2c17988bf1566) (w 0xa1c00e80af01f6 0x222c02c885301ba 0x27404c809700f2 0x230c06a88d309a2))) (q (q (w 0x1cb6469856b155e 0x1cc440f8a8501f5 0x145c4cf87d9016e 0x25c39688e70a4a) (w 0x234c268856b0132 0x1fbc2e5472d81aa 0x2a5a4cfc7d90e62 0x27cc54b4a3f947e)) (q (w 0x233c16085230f2e 0x10640de843d06ea 0x7414386c711be 0x2dc06988bf1196) (w 0x230c07982f305e2 0x15442982cb05d6 0x26404b807d1116 0x1cb4469856b013a)))) (q (q (q (w 0x27ce18d86e090a7 0x1cb404c885301f1 0x18ec5534853812e 0x1cc43ec851507fa) (w 0x2dc45f8a970f9e 0x25c07c80f305da 0x1494268809d0132 0x214c473872d0ad6)) (q (w 0xb2c07c463b91a6 0x13da3ecc099012e 0x13da38cc5150e32 0x10141f48515133a) (w 0x20cc409499d89a2 0xc4c4634a858fb6 0x1b841b5836f0636 0x1c9c41d88310df2))) (q (q (w 0x1b3c40f88210e62 0x239c46585250fb2 0x1cb4429863b11d6 0x17142e985930aba) (w 0x15ac03e80790b86 0x26f446545d391a6 0x26c04c82cb05aa 0x1cb64ee84f88c77)) (q (w 0x1cc642189d309ed 0x1e4a3ecc8251001 0x20064208793904a 0x214e1ba8a430582) (w 0x1aea4dec9c100ed 0x270604e809b0e02 0x26c35d86e50d6d 0x1bd434186e5813a))))) (q (q (q (q (w 0x2a9e06782f493bb 0xa8a1cac3950b95 0x69c1514aaf850e 0x2ade4f687f09567) (w 0x2ac255cc5cb0dc2 0x2ac604e80970c6a 0x1b8255dc78b0de9 0x18dc45f4abd8f16)) (q (w 0x170c2c785c4957f 0x174e2e9807d00f2 0x1c9e39388310db9 0x3ea560c3290dc1) (w 0xc4a561c0cf05c6 0x198c35b4ac58636 0x10de21b88ce958f 0x172a3fac7f70fe9))) (q (q (w 0x18bc46f4a1d943a 0x145421085c89593 0x209441e87dd0fde 0x13644ee88411076) (w 0x14f4467856b0a3e 0x16446d85b10b6a 0x16da210c8d700aa 0x15402c89dd8a72)) (q (w 0x150c55a4acb8842 0x2b2c2d188d309ee 0x1b3c41088330fa2 0x235c26c851f0ad6) (w 0x18ec46147d18842 0x1f444ee85dd05a2 0x1776210805500b2 0xb0231dc74500ed)))) (q (q (q (w 0xc0a3a2c2c31302 0x1f4641981f30f36 0x20f441d8a951381 0x233c1f484f70f9e) (w 0x14dc2a088d30b6e 0x15ac26c85dd11ce 0x147c46b805500b2 0x274415244218842)) (q (w 0x287c27b45dd8faa 0x20ee34186f68fab 0x199435b869111c5 0x260604e809b0cc6) (w 0x1f7428e80d501e5 0x260436e8835104a 0x237c21e83fd09b2 0x18d43168505119e))) (q (q (w 0x23ac04b856b1562 0x274210809911ae 0x16d42f5870d11ce 0x108404c805500b2) (w 0x1c044e0c5d3013a 0x26c04c8a8893a3 0x19cc34f86e493bb 0x26c35e807b00fa)) (q (w 0x27444e08a1f813a 0x273437a49d18d8e 0x10fc1f884189513 0x25c445807d087a) (w 0xff45544ab5813a 0x210441287dd0a2a 0x25c37286830dea 0x235c26c8421013a)))))) (q (q (q (q (q (w 0x27042d188db0a52 0x17aa4e0c9d111ce 0x27042d885b70e0e 0x26402a80590842) (w 0xeea210c5d3013a 0x1eb43cb49c185da 0x274633186bc8f2f 0x22fa3dfc8250f7d)) (q (w 0x18bc4674aa98c62 0x1ff641287fc9597 0x2b2a566c8250fa5 0x16e438685eb0a82) (w 0x27404c805500b2 0x2b2e36388df0ba6 0x25c1fe8405086d 0x2ad44674437813a))) (q (q (w 0x2b462b589f6959f 0x1b1c46f862f159d 0x2b2e565853f1596 0x2b2c38086c7143d) (w 0x3e455680fa943f 0x2b2e14482a2955b 0x20943e987dd0e31 0x1b9434186f51082)) (q (w 0x234c2688635119e 0x15ac2c9859912e2 0x239c210809d012e 0x14f455646e5943e) (w 0x209441186cf0596 0x233c4c086dd106a 0x25c03c888b0c6a 0x16e447588e70132)))) (q (q (q (w 0x1642b585c70a52 0x287c47388df00aa 0x150c55847198dca 0x20943e984f707ba) (w 0x233c4c086dd106a 0x234c26885250c6a 0x15ac38c88db0b1e 0x23ac50f88e70842)) (q (w 0x143a38cc8df0dca 0x14523e9c02f0066 0x28823eec6c5150a 0x118a445c02f027e) (w 0x20ac3a04a8587ae 0x2ac609a85668e83 0x2b3e2f785f112c9 0xd7a569c62f1271))) (q (q (w 0x134c5524ad58472 0x247c48e8aa58a5a 0x143256bc91b1232 0x286a56cc02f0066) (w 0x204c3624a1b8082 0xa3c1b682c09027 0xc8c4994adb85a6 0x148454f4add9246)) (q (w 0x169c2d4806495bf 0x16b42d5806495c3 0x2b961c186f895c7 0x161c37081270b95) (w 0xe22573c8350fe6 0x172a1c4c38b010a 0x26ac032438b8ad6 0x15942b08241026a))))) (q (q (q (q (w 0x2bae2cc86ef15d3 0x2bb6147837b0609 0xeea3dbc82b0f6d 0xb2c1688909067e) (w 0xc4409a899495df 0x18b44a549958632 0x2bce42086f495e3 0x1ada57ac6750cb1)) (q (w 0x1b7c03286630992 0xc6c1a1834112a2 0x21ac1e183bb0e12 0x133435d4af791a6) (w 0x13644a34af98e26 0x2bf6578894e95f7 0x1bd257fc33f077d 0x274436f4b018d0a))) (q (q (w 0xd044a880650992 0x274618d83450686 0x2c0e41988310dbd 0x3e2582c5710db9) (w 0xc42583c0490a8e 0x1240784b098332 0x2c360cb81b69617 0x1bb2587c5470dad)) (q (w 0x20743d94b11868a 0x1c6e38d800c8f67 0x2746469886b13a1 0x1aea589c9ed0fb5) (w 0x251a245c6b50916 0x136428a4b158ae2 0x14c3f6873c962f 0x2c662b089468e7b)))) (q (q (q (w 0xb0258dc12d0549 0x14a129c25504a6 0x1b7419d83390b0a 0xcec3704b1d8dbe) (w 0x85a590c587163f 0x1d0403b4b23846a 0x19d433b80648e83 0x1bb450986ee964b)) (q (w 0x2c9e26585e89427 0xc4a594c1610625 0x2c0c4104b2b82aa 0x2cb6316894e9607) (w 0x194045810b0625 0x1324261820b0422 0xeea597c6b70622 0x2cbc59282ed02f6))) (q (q (w 0x1a0c45188d310d6 0x2cac0454b2f8506 0x18ac21781ee9657 0x130c1dd8b2b0396) (w 0x1240f74b2b8506 0x72c59183109663 0x2cac35b8b311612 0x2534342894b05da)) (q (w 0x1a0c45188d3165e 0x14a597c9390506 0x1cdc58e866d0cd6 0x1a1c03b8743105a) (w 0x18d4597466d9642 0x25e239bc70f129e 0x2bdc41a88251046 0x25e64a786830e87)))))))) (q (q (q (q (q (q (q (w 0x25e457bc6351271 0x1cdc1d983b915de 0xa0c3878713129e 0x25e617683bc8e6f) (w 0x122c0324b1d8e6e 0xd0c469886b0682 0x1cde39b8683163a 0x1cda58ec131077d)) (q (w 0x20cc40247378506 0x2bf63878afc900b 0x72435b8b251645 0x2cc459581310396) (w 0xbb418883130776 0x2bf445188d310d6 0x253c38987429647 0x1e1e41287868e87))) (q (q (w 0x2bbc3a14b2b8546 0x253c59183b30772 0x1c3c4a78af70e1e 0xa0c4bc83b38506) (w 0x2c8e4ea86f48e87 0x122a597c94f12e2 0x21ac1a180650766 0xa0c3a1834111a6)) (q (w 0x1b1c31a894e8767 0x1d0e49c862f1296 0x252c59682ef14a1 0x2aec53f4a5195fa) (w 0x132435e8675129a 0xd044a880650506 0x294418d83450686 0x1cdc469886b15fa)))) (q (q (q (w 0x2bf602480fa94a3 0x1b3a599c6c714a1 0x1bda59ac8350e52 0x5d41dd4b378702) (w 0x29441d989af0506 0xece17688d31146 0x253c5778713165d 0xecc1dc83b71666)) (q (w 0x2c0c3674a518e6e 0x1cdc55d89d095df 0xece14183b314a2 0x1cde31a870f129d) (w 0x10f21d9c3b30e85 0x12a435e47438092 0x129c35d49d18d6a 0x5ec1e24a51896a))) (q (q (w 0x2cbe33986ec9607 0x2c62599c1810bd1 0x20c436e856b0ae2 0x20c637c883f1066) (w 0x284e1a28a130789 0x254441885451291 0x1b5c3318a511426 0xa0c3878a5713a2)) (q (w 0x22c1b5886b05de 0x228c4698385070e 0x11742b04b198766 0x24e40248aac9673) (w 0x2ab6451851f0a56 0x3e2596cb191659 0xfbc2274b3b8092 0x8449c8065081e))))) (q (q (q (q (w 0x1cdc0d781b30196 0x242451582b10182 0x209441186cf05a2 0xebc55686f91082) (w 0x22c1b5886b0752 0x228c4698385070e 0x252c1d98b19129e 0x20c44a443a9965a)) (q (w 0x295c5288663098a 0x26bc1d486b50d76 0x22c1b58b2d1296 0x228c4698385070e) (w 0x284a1d4c2830766 0xea44a883b38e12 0xbb414188d310d6 0x6bc0d982168753))) (q (q (w 0xd8e0198362889f 0x6d239bc4811509 0xc40db41b58062 0xfee01983fa836f) (w 0xfe21fbc03307ed 0x1040e943f98066 0x60e04c818283a7 0x73a06ec03f01b9)) (q (w 0x1040e841cf8082 0xa1604d828483a3 0x133a069c02f01a5 0xf402544cf813a) (w 0x105e02184168097 0x104a20ac0430829 0x10c20c44138086 0x208e0198a668833)))) (q (q (q (w 0x2c42418c2e51455 0x8c458649af8e0a 0x2f601380bc9427 0x11a25fc095097d) (w 0xac1f64025804a 0xfb601d840a808f 0x6aa0e2c0390389 0x9c05f41ab8052)) (q (w 0x5ce0488172817f 0x9c20b8c09102e1 0x14a452742718126 0x278e16889e28817) (w 0x2c3a527c2f3160d 0x17dc5084a5785e6 0x299e29d8ab49423 0x32530c70914c1))) (q (q (w 0x1c84006471f8e3e 0x36391800c8e43 0x14a391c73b00a5 0x1cfc02947398e72) (w 0x1cee3a3807680a7 0x64a03bc74900ed 0x1d9c0c9473f8ed6 0x1d263b281928e8f)) (q (w 0xf4a0c9c7690325 0x1ebc1e947658f62 0x1d9e40b86c487a7 0x1b123b4c8110d89) (w 0x2064362476b902a 0x1b1640d86c48f5f 0x1f820c9c80f0325 0x1fdc3f447b18fee)))))) (q (q (q (q (q (w 0x1e7e3d6879e8fc3 0x1f8a39fc7ad0e7d 0x20f43b447ad907a 0x1e6e419879a8ed3) (w 0x1d223f1c8330fc9 0x20cc1e947499066 0x1f96419881287a7 0x1d923a3c8250e8d)) (q (w 0x20943b54765904a 0x1dbe415876e8ed7 0x1f023bac82b0ee9 0x20743a747c1905a) (w 0x1db640e876c8e9f 0x1dfa38fc81d0e3d 0x20243e2477f9012 0x1c8640487208f8b))) (q (q (w 0x1cea391c8090e45 0x1fb43a9473b9012 0x1de3f680768ea7 0x323aec7a30eb9) (w 0x1e8c029400d8f46 0xfe01f802080a7 0x82041c0830041 0xf401047a39092)) (q (w 0x1060208020807b 0x82021c0430041 0x204010407f80fe 0x1fa644480208103) (w 0x823f6c8a70041 0x223c01047f7912e 0x203e45780209013 0x82408c8930041)))) (q (q (q (w 0x22cc0104813913e 0x205e45b8020902b 0x8240cc8ab0041 0x226c010481b9176) (w 0x864518020903b 0x22a00ac0150115 0x640454017802e 0x23c01a80248033)) (q (w 0xd6016804a804b 0x1e8a025c0311425 0xb401e408b8046 0x23e42887e8807b) (w 0x1fda3d1c86f0fd9 0x215c40447e990be 0x1fde43b880e8fdb 0x204a404c85b1021))) (q (q (w 0x21ec40a480f90ce 0x204e43f88169023 0x206a40ac8731031 0x218c40e48179106) (w 0x8643580209033 0x198240dc5231339 0xf6a11ac659046a 0xb64559481d88be)) (q (w 0x8f40da48258512 0x324415c2b30562 0x166c11a8064905b 0x69c4dc455b8ab6) (w 0x243429489129067 0x20b600d882c907b 0x196a424c5291029 0x165c2ad485f845e))))) (q (q (q (q (w 0x25c01a455b8ba6 0x21ee0b280dc806b 0x16fe2e080870b7d 0x170a2e0ca43122d) (w 0x45a441c07d00f2 0x291c2e0488982c2 0x223e25884188b83 0x12b433082350429)) (q (w 0x2c9432c48938112 0x84c592865a912f 0x227e52389249137 0x228e06883530561) (w 0x23e2218c4310d6d 0x229e36786370a52 0xe6a455c2131329 0x10f2457c36d0646))) (q (q (w 0x2562253c4a70962 0xb02459c9610ae2 0xc7441248b7851e 0xb5c16888ec904b) (w 0x210439488a71177 0xb74482499d948e 0xb6c4764a1391e2 0x264a509ca1305be)) (q (w 0x2a162e58a150afe 0x25f2556c4d90a2d 0x18dc4774ab38eae 0xdbc5038824956b) (w 0x40c3af8170960f 0x172c051811f0e2e 0x2c362f985f50aaa 0x2ad258cc3251319)))) (q (q (q (w 0x2c3454b499d933a 0x2b343b587e30fea 0x227c420883f1086 0x15b42698289160e) (w 0x22d44ac89251226 0x253c43e896111fe 0x23da44fc971133a 0x17bc3f2499d8c6e)) (q (w 0x2cb631b88ec961b 0x15fc59ec3eb09ed 0xc9438b8735167f 0x17cc2fa80bb0172) (w 0x1e143f282a71596 0x291a5a0c289139e 0x21b45a08b43907e 0x69c29088d5114a))) (q (q (w 0x254c47b82cf09a2 0xfb400687ba968b 0x127601d849d168f 0x5c422587c50ec5) (w 0x1fbc2e485cb092e 0x40c24e8515147a 0xfa41f580bb0172 0x17bc2f985f50be2)) (q (w 0x2a5c41285550aa6 0x1f8c3f289bf09ee 0x134c14489cf0f0a 0x1c8c3b144978ada) (w 0xc945a4c1710f8b 0x2094565810108d6 0x1f9c3c685550aa6 0x134c144876b0d8a))))))) (q (q (q (q (q (q (w 0x2d1a5a5c095034e 0x13dc54b83e90172 0x17d42f985ef0076 0x4142358b18968f) (w 0x15542a98acb0202 0x1f3c3eb87ad0f1a 0x2d2c2f985f5168e 0x126401d81a709a6)) (q (w 0x13fc0a582cf012a 0x145428b85c90b96 0x15b424b87db0fe2 0x1b1c4ae449789a6) (w 0x2d0c14487e50bde 0x125e26986cb092e 0x291c3c6c7e5107d 0x257458cc5ef0faf))) (q (q (w 0x125c14485210d8e 0x1b1c47d449789a6 0x2d0c3f28b478bde 0x2d1426984971697) (w 0xd6433c44978512 0x12725a2c6eb0dde 0x2c644a54b4d8c72 0x125c4a384d90d8e)) (q (w 0x17d424e44978512 0x18c424e4b4f8bde 0x2d465a787e5052a 0x25f43f285f50e35) (w 0x1bd41be82fd093e 0x14543d888430df2 0xf8c081810516a2 0x13dc2aa855307d2)))) (q (q (q (w 0x14845a189cf0fc6 0x2304485856d09a6 0x23b448688591122 0x41a17ec4971212) (w 0x125e0a580a9023a 0x13dc20d83eb097d 0x15543f38acd15ae 0x1cec3e6875b092e)) (q (w 0x12640a582550e4a 0x17242e586f90dea 0x1fc441f85150a2e 0x15b446288950fb6) (w 0x247c290891d09a6 0x1c7c3ac4b439236 0x1f94083828b16a3 0x145428b8b4f029e))) (q (q (w 0x2d56559810696a7 0x172c0a6849f04aa 0x210c3f786f90dea 0x2e45a987b1147a) (w 0x154c20d83e30176 0x2b5c27b8a970aaa 0x14845a189cf0fc6 0x240c48e856d09a6)) (q (w 0x246c42e8895118a 0xbf644f82fd123e 0x227e47c863712c1 0x23dc56bc63712b1) (w 0x2d4e14487e49687 0x2d5e47a8637129d 0x259c5acc63711f5 0x23b431b891296b7))))) (q (q (q (q (w 0x5400b87a296bb 0x24925afc8d70032 0x275c3764b618c6e 0x16b42d58b638cf2) (w 0x17c43eb4b65968a 0xa244978b6512be 0x236c47c890d160e 0x173a5b3c96310e6)) (q (w 0xfb25b4c0950122 0xdf437a84a1137a 0x2d9456749bd8076 0x2db6363896896d7) (w 0xc9415480a1017d 0xa242b9856f0e6a 0x172c080817096df 0x1d443b18b6f0aaa))) (q (q (w 0x1bd4250873b0e82 0x54c5b4803b06fa 0x2dc63a7873896df 0x2b2c15380bf064a) (w 0x15cc2b782cf01ae 0x1b2c27f81a70512 0x2dd61678aca96e7 0x1b1c3e988df16d5)) (q (w 0xc6c5ba4b778bde 0x1be442087870dde 0x15ac2f78b6d034e 0x2da45b9851696eb) (w 0x1ebc3f787830f62 0x13642718b750ed2 0x4145a64b738512 0x145c2aa855309fe)))) (q (q (q (w 0x20fc2f087e30a2a 0x17cc2f784d91082 0x20fc37c4b4d8bea 0x21045a6876a96eb) (w 0x1b2c1bd8b730df2 0xa245a5828909b2 0x19cc3754b4d89b2 0x2de6082898c96e7)) (q (w 0x15540b7821b08d6 0xe2c57185530b92 0x1f8c3fa8b730ad6 0xdbc37c883f1086) (w 0x17c44888b65120a 0x216c26c85f30bea 0x230444888c310b2 0x2104147876a8717))) (q (q (w 0x2df61bd86f916f7 0x13645a689150716 0x2daa1c5c4d916ce 0x2ddc50f86c715b2) (w 0x2b64363893095b3 0x291c420876b0bde 0x1b5a56cc289160e 0x2b645a54b4d85e2)) (q (w 0x2b6628f84d90512 0x1b1c48785ef16f9 0x25a256cc4d915b2 0x245414486c71632) (w 0xe2e26c838b15b2 0x2b6605f87210ea1 0x2b2c15381bb064e 0x13741bd82cf0582)))))) (q (q (q (q (q (w 0x1e1c3c9876b09b6 0x255c2f88a471082 0x69c144892d16ca 0x235c485895b160e) (w 0x21b4452886f11ee 0x1f921c5c4e30716 0x2d94410895f0be2 0x136416e892f114e)) (q (w 0x23e44a98961160e 0x2c66144887311b6 0x1fd428a8b6f0a2d 0x1e143f18b4b947a) (w 0x229c410881f104e 0x1be44b5887905ba 0x2da431c89bc96cf 0x1afc3ed87f10a2a))) (q (q (w 0x1be41bf85f30bde 0x207c5a58826937b 0x8c43f82dd114e 0xb745504b4b8df2) (w 0x26404d88e70782 0x1e143f18b4b16ca 0xa242718b67137a 0x2c1c0d385f10d7e)) (q (w 0x25aa4dec6f906d6 0x2a8643f88e716ca 0x14a445389cd1379 0x26f62f88aa105ba) (w 0x145428b8b6f0df1 0x1f8c51e89cb0fea 0x208440f88270f0a 0xb7429488a71543)))) (q (q (q (w 0x2c1c4de893510c2 0x26f635f84e3034e 0x23c4453836f1405 0x23fc47e8b651426) (w 0x17c44de88bf10ae 0x2d94583892c937b 0x21bc47b88d712ae 0x21be58c85f1137a)) (q (w 0x1f5a453c2dd114d 0x264a3ebc28909b2 0x2d0a46bc37f06fa 0x1f5e5ae886f0fae) (w 0x229c0d38b071541 0x220448084d90a52 0x256c4b1891512de 0xbf4271838b0fae))) (q (q (w 0x20fc37a42fd85ee 0xe2e2fb86850fca 0x1d623ebc37b0585 0x42405f886f8e9e) (w 0xe7408e80a30292 0x22da08ec2a5060a 0xdec16781bd1002 0x15b427c48a7948e)) (q (w 0x14842938938937b 0x2524291893c9543 0x29bc1814aa19542 0x207a58cc79d0fce) (w 0x68c15149eb93d6 0xb7436741a3864a 0x12f625e85c89687 0x137c3f24b4b8ade))))) (q (q (q (q (w 0x264a5b3c5fd16cb 0x1c7a5b5c8dd115a 0x15fc25e44e189c2 0x135426b871696df) (w 0x68e14481a296ef 0x2dfe2c1857f1321 0x21125a0c1a71681 0xf5c5584b818f3e)) (q (w 0x14ec24783f700ca 0x16643e9850b0a1e 0x2c44444ab18482 0x1944d585671113) (w 0x1f4c5758ab1027e 0x166437786eb0482 0x2bae5c083049563 0x15944ee80fd0df2))) (q (q (w 0xbdc02a888306be 0x1bbc37582410636 0x12b439b48838b32 0xbdc4418ab09707) (w 0x19e437648838512 0x16742cf8b629563 0x29844954b45968a 0x2d8e43588d3160e)) (q (w 0x2ba63778ae90dd5 0x220e4418b6311e9 0x240436388a712d1 0xdbc18e811c914f) (w 0x1e6c42087870512 0x476422872f107e 0x220e17e8883114d 0x1b3c05b851f0a15)))) (q (q (q (w 0x229e3c38729054a 0x1be41b78a6111e1 0x2d8e2cc87d3117e 0x123c2b388890a1d) (w 0x284c1ac89d71356 0x2ba45b18841114e 0xa2417b88bf11fe 0x1bbc18d86eb0fa6)) (q (w 0x69c56548898b32 0x1bbc18d88410f0e 0x19cc39b48a78b32 0x4fc2b3850f095a) (w 0x232c1af8ae9026a 0x1bbc37582410fa6 0x239c5304b638b32 0x2d8c31b85990fa6))) (q (q (w 0x222417b86f906de 0x24d2453c889114e 0xb7416c88e714c2 0x16643e98889114e) (w 0x222631b88f48fa7 0x25ba3e9c7d316ad 0xc12453c9010c6e 0x1025abc2a5023e)) (q (w 0xf025b1c019002a 0x1f4c4534b8582b6 0x2aca3e9c2fd1106 0xe6c0518109048e) (w 0xc741828303054a 0x21043c3828906de 0x2114397883f0f36 0x2ace05d82a49107))))))))) (q (q (q (q (q (q (q (q (w 0x1daa5c3c289064e 0x1dfc1384b8989a2 0x1dfe05181090eb6 0xe6c18282a500ea) (w 0xa241b7831d1106 0x2114397883f0f36 0x1d64208787170e 0x220e18e816d0739)) (q (w 0x29825c5c4d10a2d 0x1d25c6c857117e 0x152c56588830352 0xc741b7888d117a) (w 0x211439788410f0e 0xdbc37c82cd00eb 0x2e3e5c6888391e2 0x28825c8c2090cb5))) (q (q (w 0x172a5c9c59f10c6 0x21da5cacb691692 0x18c45308b978d8e 0x4243bc82009733) (w 0x287c1af86ee8ef3 0x17025cdc05500ae 0x2b2c3c18b9d9396 0x2e7e17b86ed0636)) (q (w 0xc6c18e8b930ddd 0x17025c9c7871596 0x2e7c5c9884105ee 0xbdc5cd8b8f034e) (w 0x2e665cc8b8e9727 0xc6c42087871595 0x287c4ee86ef0df2 0x2e3c0d38b931732)))) (q (q (q (w 0x1be24eecb8f059e 0x1d6478836f00ea 0xc741cd81dd1595 0x1e1c422872f06de) (w 0x14bc3674b8f9082 0x1ca45c789351727 0x126c2e44b8f9082 0x1d843a08b7f1733)) (q (w 0x68c54281710ebe 0x209c3c287f5170e 0x218429786cf1042 0xdbc49a88c91132) (w 0x2e3c37c837f06fa 0x297203ac9dd00ea 0x1afc27686130cc6 0x1ff43c38b41054e))) (q (q (w 0x21f41448841107e 0x239445a88e710fe 0x138c4b881a70df2 0x29762f8896a89db) (w 0x2e3431b837b09d9 0xb3c03ac9dd00ea 0x2a1631a88f289db 0x1d427688bb11fd)) (q (w 0x177454b407593ba 0x1f4c03a82fc89db 0x1be45a0883e80eb 0x22e429084d106f6) (w 0xb3c480888111d2 0x66410a45dd9202 0x135426b871a93bb 0x1f4c03a85dc96ff))))) (q (q (q (q (w 0x236c4398a6080eb 0x1f4e342895e8bbb 0x17745c6cb07125d 0xbf403a896311f2) (w 0xbf62fa89b280eb 0x177631886c7121d 0x1d44768b2d1226 0x26ce3c3883280eb)) (q (w 0x2e6e5608b8f906a 0x145251aca350d15 0x2e427c4b9f8942 0x2e40844ba189ae) (w 0x2e8e1448b87054a 0x2b045d2c9ff105d 0x1e0a5d4c581174f 0x271e0d18221138e))) (q (q (w 0x2e8c5d5c7550e69 0x68c56083050b12 0x1e1c4f6879b170e 0x8025d1c841107e) (w 0x644110873d0ef6 0xc0c2c4858b0c86 0x27b43cd8ac10dbe 0x1be4420883f0ed6)) (q (w 0xa241948bad89a2 0x1e725d7c8d910e2 0xca412783031366 0x2e8c37b424f8512) (w 0x21c41448329049e 0x152c5d782cf11b2 0x1c45d6424f91f2 0x2ea443888d9049e)))) (q (q (q (w 0xa2403a832906f6 0x28c3ad8108849f 0xa240d182a50e46 0x26ce31b88b48347) (w 0x2e8e26e80a90a2d 0x8025d6c63711c9 0x2d242e746438c86 0x2ebe5cc849b0b0a)) (q (w 0x259a5d8c4bb0b9d 0xa0435e4bb38d0a 0xaa405b850a976b 0x2ebc4be4bb7834e) (w 0x161425e4baf9322 0x20dc3fa85ca897b 0x2dc65b880be9773 0x68a4e3c289138d))) (q (q (w 0x2b04182814f0b0a 0x1e4c4f6879b0586 0x1be4420883f0f0e 0x21a42a582890652) (w 0x1e645ab4bbb91a2 0x2c8441a882f0f0e 0xa241948bbb16af 0xb0a5dec2cf1777)) (q (w 0x271418281a3029e 0x20fc3c387930f36 0x16145d686f91082 0x152c14483291582) (w 0xca45ab41a3974a 0x1d3c05f4b578512 0x147c5b48b70977f 0xc1405b80a30a16)))))) (q (q (q (q (q (w 0x1e6c3fa89c5054a 0x210441f88430f0e 0x15ac2c289c70df2 0xa241948ac10dbe) (w 0x2e3e5de8b8f16ae 0x2e3a5dec0171025 0x18341544b8f859e 0x2f025e1c0a31783)) (q (w 0x1fb25e0cbc3017e 0x1d3c5e04bc3802e 0xc0c2c282210e72 0x2b0459086df060a) (w 0x20fc3c389ed0f36 0x22f442a86f91082 0x1d4194837b171e 0x1faa5c7c24f0512))) (q (q (w 0x1e722c6c58d0e46 0x4b418282a50f0e 0x11f44e3858d0246 0xa241948ac10dbe) (w 0xb3c46c8871174a 0x1d45c788f906f6 0x10a2127c24f0a96 0x4223f5c4bb0806)) (q (w 0x32054c14f0152 0x112c3e38053110a 0x2e3e2b88ba6938f 0x20ca5d3c13d01f5) (w 0x2f0603a837b140e 0x23dc5e2c37b171d 0x1d45e08bc791f2 0x160458a4bc1849e)))) (q (q (q (w 0x2f1c1678bc0962b 0x5c2127c24f00ea 0x11ec39187630296 0x1fd456f85170b96) (w 0x21044218acd0bc2 0x230442c84d10df2 0xcac4fb86dd06f6 0x14842c086e1065a)) (q (w 0x6400b88089783 0x2432404c8c3002a 0x2f061bd8ba51782 0x1b7a5e3c47f099d) (w 0x11dc4c94bc98ce2 0x1b742e48b990656 0x1be41be837f0dc2 0x2f2e1278b5c86fb))) (q (q (w 0x1f123ebc28f0fad 0x172c2e4817108ee 0x1f142898b0c8f8b 0x243c0de82c901b2) (w 0x2164363828f06f6 0x27dc195832d1182 0x144e4f686e10dba 0xb0c48280a9145d)) (q (w 0x1b5c14782cb05e2 0x230442c87350eaa 0x1f161bd85870b0a 0xcac36f82210605) (w 0x28bc29f87c4945f 0x1fd4289828f06f6 0x210c3c989ed0f36 0x2f2c5238841107e))))) (q (q (q (q (w 0x242448688ed0a96 0x1f1612780751782 0x210c3c987f50a25 0x2d745238841107e) (w 0x24343e2890b0ae2 0x1d603a824f11da 0x2da2127c3271635 0x23e2289c8270fea)) (q (w 0xa2412747c58c6e 0x144e28986ce849f 0x1d8a58dc4410cb1 0x159a0b8c1710e76) (w 0x1c244784bc182c2 0x2f3631b89009797 0x2f2a5e7c1010aa9 0x210439486370816))) (q (q (w 0x2f4638489349797 0x23fc5e882d90239 0x291c5e584e30a96 0x1e025e5c8a700ea) (w 0x91c13880bf0ea6 0xa941118101020a 0x29ec18283030736 0x23c4509836f063a)) (q (w 0x21043c382890e12 0x2114397883f0f36 0x138c03a863711ee 0x1d4e5e68a471796) (w 0x24d23c0c573179d 0x23fc03a8709160e 0x284a3a9c75312de 0x23d429786cf0e12)))) (q (q (q (w 0x284e42087290c6e 0x24044a8852f1685 0x284e42087291426 0x21f441f84d11681) (w 0x253c47f88e5116a 0x291c3a98a1312e2 0xb645e84b0780ea 0x284c47f896f160e)) (q (w 0x227c52380750ea6 0x2d5c1bd81a28ea7 0x183436f41a386f6 0x20fc3c389ed1372) (w 0x1d4c1948a471082 0x22cc5cd489f85a2 0xb3c4b088ff0346 0x68e3a9889f11fe))) (q (q (w 0x68a3a9cbc10ac1 0x2db244fc0750e02 0x1e4c16782c1037a 0xdec44f86f91082) (w 0x1be244fc1a30512 0x2d9c10048b386de 0x2fc3a687750e2e 0x2c1e2f7876a9427)) (q (w 0x14525a0c9ff0f49 0xb3408e4b4389a2 0x2d5e271854b023b 0x92c0c6821f1425) (w 0xb344298acb054a 0xc1408281010606 0xa2418e836f0f36 0x20fc3c38b5711ee))))))) (q (q (q (q (q (q (w 0x223442a86f91082 0x240438288f106de 0x138c44f80750346 0x134c5a3876a90a7) (w 0x1be4420888311ee 0x1c14478836f0512 0x227c480885311ea 0x2eda429c1a300ea)) (q (w 0x2b042b582890a7e 0x210441f878713da 0x68c4298329148e 0x2b0455b85c89107) (w 0x284e26d8514913f 0x2b02565c97b0549 0xb645dd497b92f6 0x2ea45c7892b128e))) (q (q (w 0x1d4441837b0e1e 0x47216cc8530346 0x1be438788f109c6 0x68c03a837b171e) (w 0x291a08ec2d910a6 0x2b0441788839396 0xb6408e88f50b02 0x1e1c152411d90a6)) (q (w 0x190e0c8864285b3 0x47447c870f1719 0x142a03ac0750346 0x1004509411d8b32) (w 0x214e26984f68347 0x2b025a3c56b0a15 0x1d45ae4b579772 0xf5c24083f696bb)))) (q (q (q (w 0x2a6e2b58a9a96cf 0xcb62c3832d0dc1 0x1d45ae85dd11d9 0x2d7602987cc8bbb) (w 0x14625c6c5f70fc9 0x17aa5c7c03b006e 0x142a5cdc099013a 0x174c2f64ba98b46)) (q (w 0x14422e9c099013a 0xbc019886b0b46 0x174e2e98b9a976f 0x2e6e1ec84ab0825) (w 0x142a5dcc2fd0ed1 0x2ee44be4bbb8b1e 0x2f0626888f49773 0x20e25e5c9d30f5d))) (q (q (w 0x1eb42a948398f3e 0x48c2c64bcd905e 0x2f461f68518979f 0x87e0c4821f0401) (w 0x256a5e9c5251715 0x15525eac5a30b1e 0x132c2f64bd789a6 0xbc019851097b3)) (q (w 0x5c00c803e97b7 0x2f7e024843a97bb 0x2f862fa828b0fc9 0x262a5f1c3391791) (w 0xa2c3b5498b8342 0x5440a4be58bea 0x11a5f3c8db002e 0x1b04151446d88da))))) (q (q (q (q (w 0x92c0c681fe97d3 0xc4c11983188497 0x2fb609b831697d7 0x17b25f7c7e50f21) (w 0xf5420c4bf1899a 0x2fd6266843c97e7 0x1bac1ad835d1369 0xd7403249b58dda)) (q (w 0x10244bf4bf786b6 0x17c3404bf9880e 0x33c1584bfb80c2 0x60a5ffc2eb17fb) (w 0x298c3f64c0182b6 0x3cc078854705e6 0xb40098011001e 0x12b42b34c03805e))) (q (q (w 0x301e0b585ca980b 0x1da44174c098ada 0x38c0778c029817 0xfac1f1898c81c7) (w 0x300e339865881df 0x3dc606c1570305 0x17d438b4c0f81f6 0xa0c0f84c118be6)) (q (w 0x30560b083149827 0x304a60bc4cd087d 0x219a609c02d0062 0x181c27b4c198c6a) (w 0x1fb2303c9cf0fca 0x181c36e4c1b8c6e 0xdd4160460793da 0x307e2cc850e983b)))) (q (q (q (w 0x1bda610c2110cb5 0x215a611c38104a6 0x4ac54b4c2583d6 0x49454b4c27825e) (w 0x309e613839d0252 0x11d62398475153d 0x30a61d081270735 0xc42615c37f0df1)) (q (w 0x1da440f4c2d867e 0x1c8c3d0833c985f 0x1e8606c8516867b 0x2e4a5abc16b16ad) (w 0x1c445a64c3193de 0x220c40f4c338a8a 0x306261ac6cf1107 0x17bc3ee4c198a86))) (q (q (w 0x8429c8bb6986f 0x2ede00780130022 0x1b3a61cc40112fd 0x3f41894c3b8a4a) (w 0x1be42aa836b187b 0xcc0178c1e987f 0x31061768c12983f 0x306a621c6870e81)) (q (w 0x4c008800f1882 0x215c1778c129883 0x2b2c36f4c138c62 0x21fc6098b96988b) (w 0x1c3c36b4b979882 0x1b8418d8c3e9827 0x311e1f1871e9883 0x1e1c3b586050545)))))) (q (q (q (q (q (w 0x31261998a73106a 0x3ec0abc15701b9 0xbc016800f01ee 0xa1c1668c489897) (w 0x2f6c2b58b9710c6 0x2f6c2c787a309b2 0x138c29c8bb7102e 0x2ede0098011001e)) (q (w 0x203c019802d182d 0x4c008800f0c6a 0x4c008800f1026 0x2f6e18987e88067) (w 0x29f6166836d14f9 0xe7260bc4030a29 0x3092505c6cf1416 0x6e4016803103b6))) (q (q (w 0xcc455941db84da 0xdcc06c82c29567 0xca1b9c287059a 0x4400788131832) (w 0xccc1cd40338026 0xb0458687909833 0xb3436387f7037a 0x2edc43584d1050e)) (q (w 0x151462582f30fda 0x4c008800f0066 0xce5cb886306ea 0xa8c16081d71831) (w 0x21143c387930e5e 0xdd414382cd1082 0x9a41c641d78666 0x2ede3b881c4961b)))) (q (q (q (w 0x2f6a60cc5310d9d 0x3c1ce8a7d0636 0x218c16680130022 0x16045604a7d972e) (w 0x1cbc0ed839a97b7 0x207c4c482c11052 0xcc43985290d9e 0xa1c5cb8863059a)) (q (w 0x25f40df871e83b7 0x264439c84030802 0x1e8c26c8b4b0a2a 0xccc1978817183e) (w 0x44011800f03b6 0x28f4428884b0026 0xb041b988270fea 0x207c4c482c301ae))) (q (q (w 0xcc43985290d9e 0xa1c5cb8863059a 0xcc40b78a0a83b7 0x55453e44018a52) (w 0x5ac0c181591417 0xb3420081da983f 0x3c4098b9710c6 0xcc43980130022)) (q (w 0xa8c111839a83b7 0x307c0794223865e 0xbc01682c301aa 0x2e5c43182cd00b6) (w 0x298a197c033050e 0x76c2a444018836 0x100442b82f303b7 0x218c1ba80330836))))) (q (q (q (q (w 0x7ac17a4401972e 0xa6401680310a8e 0xcc0ed4549972e 0x219c5cb886306ea) (w 0x1524200886683b7 0x3c412d82650803 0x60c06e838d01e6 0x16c017802d001e)) (q (w 0x3c22a4cb970066 0xbc0b180f30802 0x10062a48159005a 0x18841fe862b10ed) (w 0x1bf416085150d06 0x272c4c48a3d09a2 0x1b3c29e881f10d6 0xa14179881303b6))) (q (q (w 0x4c008800f0802 0xdd414382cd00ba 0x3c40428b9710c6 0xbc0b180f30a3e) (w 0x1762a48159005a 0x1e5c40988290d9d 0x6e40e782c105e6 0x3cc078851f00ba)) (q (w 0x1524042816302b2 0xb40098011001e 0xdd414382cd005e 0x207a02ecb9710c6) (w 0x100636781db948a 0x4400780e31026 0x2e5c43182cd0026 0x282c0c140e38a3e)))) (q (q (q (w 0xb0c06a80f102d6 0x207c41489890e5e 0xb3402d802f005a 0x218c1ba8033050e) (w 0x30e22a4c05d172e 0xa8c60b8515030e 0xc6c3d487870bc2 0x1fa4129831314fa)) (q (w 0x8c0078a470dfa 0x214442580130022 0x151c433851f00ba 0x21fc29f886b09a2) (w 0xdcc43985490816 0x5540b580d70582 0xb0c06a80f10306 0xa1c43182cd06ea))) (q (q (w 0x16c071802f005a 0x29f21b9cb970066 0x5541b988450e5e 0x354078816b0306) (w 0x16c017802d0586 0x38c02e8375059a 0xa1c0198b9710c6 0x25f40b58a3680b7)) (q (w 0x35406c899101e2 0x305c5b782230dfa 0x1ea44208c271716 0x273c3c287b10fea) (w 0x16c3c887950f26 0x151c435886709a2 0x1524205887f0a7e 0xb4011851f01c6)))))))) (q (q (q (q (q (q (q (w 0xb34428884b005e 0x2e5c4318375050e 0x290a011c03310e6 0xce3c9802d9082) (w 0x218a02dcb9710c6 0xcba02ecb971486 0x16c02e88450e5e 0x2e5c43183750046)) (q (w 0x134c2bb84f88047 0x1762bb86e080b7 0xbc01882eb0565 0x306a071c02310b6) (w 0x3c01882b305ce 0x216c01780130022 0x3c07188130046 0xad2007c0130022))) (q (q (w 0xd2c15a40118636 0x8e050898c8027 0xbe14984d70fc9 0xc60c781870545) (w 0x1b7c071c9ed0f4d 0x63e0a686f8830f 0xcbe2b084b50cb1 0x264a1b9c4d10a31)) (q (w 0x18344c1451986f2 0x1e5626286b28a93 0x2c5a3d3c6850ded 0x1a8c2f447a9880a) (w 0x214634e8c209097 0xa9a42bc97b1371 0x263242dc1a10516 0x18aa0cfc1a5033e)))) (q (q (q (w 0xf8c4c548638d22 0x4f4377486787d6 0x8c410a486b86aa 0x168c38386ea90e7) (w 0x21fe240846090ef 0xfda4bdc53d01e5 0x3c33c498b891e 0x19600780648cf3)) (q (w 0x29824c6c00f132d 0x3c4eb4997801e 0x27c600789f093af 0x29a2505c00f1441) (w 0x3c5364a21801e 0x29860078b24946f 0x2b824cac00f1329 0x3c5714a63801e))) (q (q (w 0xece00783b294d3 0x102021c00f0085 0x3c0414041801e 0xfe007803e8107) (w 0x156a03fc00f00fd 0x3c44b455b801e 0x2060078080912f 0x226a455c00f1155)) (q (w 0x3c5b1489b801e 0x29f60078b4494db 0x2ac2570c00f15d1 0x3c5ee4ab1801e) (w 0x2ba60078bf695c7 0xe8a007c00f1369 0xf2450949b58636 0x5bc2c185ca8793))))) (q (q (q (q (w 0xa1c16682c09427 0x2d161438c36964b 0x2ec509872b152d 0x30142b24b638a42) (w 0xbc148871e96df 0x133438985ec972f 0x1c2414186bc97bb 0x12ec093899297ef)) (q (w 0x12ee25e85c90b96 0x12f626685350bc5 0x301633c835d0ddd 0x1bbc375834f1415) (w 0x5440918b549837 0x1bb25aac5590aa6 0x16a45318a0b069a 0xa543f24c1f9836))) (q (q (w 0x1d6c38f82fd020e 0x95439d863b12fa 0x127c0a880a3023e 0x1f8c2a98bd70df2) (w 0x138626f84e085fb 0x1cee248814300c9 0x30965eb87e11085 0x192613c6090fc9)) (q (w 0xc4c18c81430466 0x145425083ec986f 0xd2403244a18dea 0x84c32f4c39868e) (w 0x31361a583109897 0x10fa627c2830d69 0x142a628c43d17e6 0x15845af4c53819e)))) (q (q (q (w 0xf741b184f70ada 0x234c2688515086e 0x10de03d807900fa 0x3e407d80af01b9) (w 0x25c03c82cb18ab 0xbb44654c578132 0xa9c0d38375117e 0x3e405b80cf1012)) (q (w 0x1ec03c807d01e6 0x35437c8099012e 0x28f428a851b0d86 0x208440f87851396) (w 0xf541fc8c570d9e 0x16421e843f07fa 0x16653c809d012e 0x202414383331889))) (q (q (w 0x3e407982e7016e 0x25c03d807900fa 0x2bc5dd4a798132 0x23ac4c08a7910f6) (w 0x22fc5ee87071196 0x179436686370b8a 0x236c46785d30e32 0x1494294852b11a6)) (q (w 0x1f431688df00b2 0x16604e809900f2 0x26404b807918a9 0x21ee58481ce8e33) (w 0x13643c6c78d0df1 0x2c2608a856694f3 0x12fa622c0e30739 0x2d7425f4c578f96)))))) (q (q (q (q (q (w 0x154c31f86f496bb 0x316e113839a98b3 0x1082512c7091449 0x1fe2210c6eb0b26) (w 0x183c2f88613144e 0x198c04e809b11c6 0x233c210867307d2 0x174c29b88d30a82)) (q (w 0x239c54c85d28843 0x117c2b044218842 0x108638384208c1f 0x1bda471c3230dbd) (w 0x237a513c3770d1a 0xde44be4c5d9302 0x317e443808d06ee 0x280651e89cb1401))) (q (q (w 0x1962630c36b1075 0x1b74631c4410cc6 0xb541634c658aa6 0x31a62928a4898cf) (w 0x34a635c8410e52 0x15407d80f9015e 0x290a02ac099012e 0x15417988bf03ae)) (q (w 0x1ec03c807d1012 0xde463586f880ab 0x174c3698718815f 0x2bc0ebc8e70a8a) (w 0x1541758718815f 0x108447584e30a8a 0x1c6602c88e680ab 0xf9427b4c6b80aa)))) (q (q (q (w 0x1cbc1d143e58b12 0x30ec5778829044e 0x1cd40b982d5066a 0x171c046884f0ebe) (w 0x239c057842111d6 0x89e635851f00aa 0xcd441089ed1791 0x15463488e68ebf)) (q (w 0x92416a83a09793 0x1d8c62f81730dee 0x1d7c39189910e82 0x221c046884f044e) (w 0x28044e580af0b8e 0x23ac02a88e7103e 0x31ac28f84d10842 0x1565e488290e5e))) (q (q (w 0xcdc046c58b0dc1 0x273c1f28054815f 0x2f2441089ed015e 0x147c2a188cf09a2) (w 0x15621088eb18d6 0x232c2e987110e31 0x2a64473405580aa 0x145a02ac0550a8a)) (q (w 0x89e37c815382a6 0x174c29b85351525 0x45a124c05511a6 0xa1c15244218036) (w 0x75a388c3330ba7 0x14d402c41d78c6a 0x15446981d7119e 0x15438688e680ab))))) (q (q (q (q (w 0x178401640558492 0x14842a3843683af 0x18bc4678a6711a6 0x1f436385c311be) (w 0x287c02a88db00f2 0x7ba03cc5e1159a 0x25c59281b905e6 0x210203ec7930136)) (q (w 0x1e61ba86f700f2 0x1ca4124c5290d9d 0x239c16a85db1082 0x1e602a88db00f2) (w 0x76c02a824911b5 0x6540db424985aa 0x7ba21bc1f103de 0x26c04b81f1032a))) (q (q (w 0x1f441a89828bb7 0x26dc521407d86ea 0x74a3afc5710e33 0xba40f785db0d8e) (w 0x198c475807d1186 0x239c35d86b70e02 0x1ec03c86830492 0x1e604e809b012e)) (q (w 0x18c446f86c71335 0x2e2a03cc079117e 0x176c0db407b8a42 0x896112827080fb) (w 0x160428a8b130db9 0x2adc36e424989a2 0x1d8e1ea83f88bb7 0x26c341870f0d75)))) (q (q (q (w 0x213e03c88cb013a 0xc6c443cabd0ded 0x2641e183c506d6 0xbbc55448c38136) (w 0x160438788c31337 0x1e4465805511b6 0xd14545484f909e 0x26c04c899b078a)) (q (w 0x232c42788eb0e0a 0x299a427ca6500f2 0x213e42788d30d8e 0x1b1c4278ac9119d) (w 0x232c3728a24909f 0x291c46346e580f2 0x2a743a58abe9187 0x232c04c88c3067e))) (q (q (w 0x230e42788e700f2 0x27b43168c5d0db9 0x236c2c088c3107e 0x23ac42788e700aa) (w 0x147c56140558dca 0x10e2461c099012e 0xac402c86290a06 0x7bc4c086df0636)) (q (w 0x22fc46f88cf05c2 0x25c31b862d0c6a 0x1e4465809d0136 0x23ac4f6884f11ce) (w 0x16602a88d30dca 0xb2c067853d01f5 0x208431a86cf119e 0x15446988c300b2))))))) (q (q (q (q (q (q (w 0x1e44658099012e 0x2a3202ac84f11ce 0x18dc45f82ed00fa 0x239c03c88cb00ae) (w 0xb1202ac055109e 0x33c57e4057850e 0xad202cc2e70a7a 0x84c32d4079819e)) (q (w 0x25e29e850a80fb 0x2d3204cc1970369 0xdd4592409b8e1e 0x140e19486de813b) (w 0x1b9606782e70565 0x1b7230dc61b0de9 0x1be2427c5811862 0x172245fc51b1386))) (q (q (w 0x5b454148c38ae2 0xdd40de8b24918f 0x233e1668aae9197 0x160456f48d38666) (w 0x237e1bd88b691b7 0x29b2473c3450ddd 0x15450d48eb802e 0x5400c88189303)) (q (w 0x1fda40cc055002e 0x15400b80150032 0x10ec252843e8fef 0x266e1ee8434894b) (w 0x2772439c19710e5 0x88432149dd84be 0x11b61e5846c8c87 0x2d3a449c4b51125)))) (q (q (q (w 0xf3424e4a1b87a2 0x1fae29387ea893b 0x5c250fc87516d5 0xec5fc41718122) (w 0x219e0148866944b 0x2e5a0cfc029033d 0x1842d94a658d82 0x4cc03245af8b5e)) (q (w 0xa6403a45b380aa 0x299e31888f680eb 0x99c475c05511d5 0x2a0e02481f094db) (w 0xfe2545c3dd0875 0x2a3621d843d090e 0x18c44804a938832 0x6400a88169533))) (q (q (w 0x2512554c055002e 0x150421a4ab78c5e 0x101c3cb8744957f 0x14843ee86c50812) (w 0x4fc1b4474589a2 0x4dc24685b88f2f 0x2b0e1b185690ac2 0x10ae215842f0925)) (q (w 0x2c544a4857712a5 0x15400a8ae2885f 0x2b8e05981169593 0x23ba589c05f0b71) (w 0x302c36e4b15834e 0x17225a7c4d1169b 0xa3c4814b6b8a42 0x95424f8a709717))))) (q (q (q (q (w 0x1eb437c86f50aa6 0x1e2c4594b979396 0x23b25fcc8e31793 0x9ec35a4c318c62) (w 0x317e11e831098bb 0x29d2635c4b11301 0x20fc37f4c6d9576 0xdec638c7e518df)) (q (w 0x31d60e481ec98e7 0x31de37d878b11c5 0x1fa63cc22f0509 0xa3c1644c7b81b6) (w 0x20fc4c24c7d86f6 0x2f1e2518bc698ff 0x1722640c2f315f9 0x1ad425c86630bb6))) (q (q (w 0x19c45ae45db8d76 0x17241f5812b0812 0x2a5c28a86dd0dc2 0x17844f687f5153e) (w 0x210441f8843159a 0x160440d852109a2 0x298c4eb86f296bb 0x1ad435982810996)) (q (w 0x18b44874c8380aa 0x321e14083c4990b 0x313a644c1810bd5 0x1a144884c8b8e26) (w 0x323e0878316991b 0x1b72648c15f0ac9 0x59c6484c938aee 0x179c35585e49923)))) (q (q (q (w 0x1aae0ae8ae28bcf 0x116e00f845b042d 0x2b8e25583d908c1 0x264264ac2ef1825) (w 0x1b744be8475045a 0x1a342e48ae70dc2 0x1bd42c08ae50d16 0x29f223ac8410fe6)) (q (w 0x1baa53ec0550e0a 0x1fa2602c055180a 0x15400b80150032 0x196413182148fd3) (w 0x165c2b34c978cbe 0x326e2938a769933 0x19264eca650e71 0x327e02a85a10b4a))) (q (q (w 0x142c287853507ed 0x328e03181b69943 0x7600e801b07f2 0x1aaa594c1671651) (w 0x645e146ab826e 0x1a844254bc380aa 0x15433c865a9097 0x329e2c08a74994b)) (q (w 0x32a606582e30561 0xd92071c0e311c5 0x15461c43658286 0x32ae0de895c9873) (w 0x2ef602a80191779 0x6da656c23f0569 0x165c0324caf847a 0x1972658c0550b36)))))) (q (q (q (q (q (w 0x10443154cb38ce6 0x30bc61d4cb58d2e 0x8b419e4c2f89a2 0x19e602a8678996f) (w 0x2632032c05500c9 0x1544cb498d80aa 0x275e02a89d6932f 0x282a4f8c05513e1)) (q (w 0x1545104a0b80aa 0x28de02a8a369443 0x2982445c0551115 0x1544ca4a6180aa) (w 0x298e02a8a62932b 0xeca534c05514d1 0x15400c43b380aa 0x5602a80148033))) (q (q (w 0x225a00bc055002d 0x154455489780aa 0x226e02a889a9157 0x2ac2570c05515c1) (w 0x1545744ab180aa 0x3e02a800e95d3 0x307a60dc0551835 0x15461b4c1f80aa)) (q (w 0x15602a873a986f 0x25a39dc62d16b1 0x1e6c57640978186 0x6ec60e4b59907e) (w 0x316a65cc2d30522 0x1c1c60f4c5b845a 0xabc55382b4983f 0x32ee2218992954f)))) (q (q (q (w 0x32f61a7834d00c9 0x32fe1a1834100c9 0x330618b815f0231 0x2ba2107c20f002d) (w 0x330e37786eb0cfa 0x862662c1af055d 0x11f40114cc78466 0x88c1528031025a)) (q (w 0xb041618a731306 0x1e1c3c989ed0e5e 0x1bdc420883f108a 0x8e19982cd050e) (w 0x1bb437585ab15d1 0xe6c50c82a29993 0x333642086f89997 0xdd430e85f90045))) (q (q (w 0x43c22c80648047 0x19230ec5650ac2 0x172a667c35306a2 0x1fd461d86f9072e) (w 0x20bc41b87291396 0x1be21cbc581106a 0xe4e1c98399143a 0x1fd41ccc3950df1)) (q (w 0x30ec40f88271396 0x16041cb86e10726 0x32c50543938a52 0xe5e1a58a290562) (w 0x310a50ec0cb0561 0x4dc1894c438d12 0x334e26887dc99a3 0x3356176818101e9))))) (q (q (q (w 0xada66bc2790d6d 0x142a66cc0cb036a 0x2c1266dc539193e 0x1db439c4cdd93da) (w 0x1acc11d82848edb 0x96c35c4cdf8d76 0x338e199839c99c3 0x41a672c27703cd)) (q (w 0x18dc5424ce78eaa 0x2de60808b78950b 0x1452674c1b3056d 0x2952675c4d90a52) (w 0x6bc63a4a55899a 0x1946678a1c98eb 0x10e423f83da99db 0x276c1524cef87de))) (q (q (w 0x143c28380b70a3e 0x2dbc39b856693b7 0xd6c33f86ec96df 0x121c24685ec99e3) (w 0x2f663898bd899e7 0xd9a644c7131911 0x37267ac06100c6 0xe32059c15d0166)) (w 0x57418c4cf784ca 0x30e4647415d82c6 0x323e32d867514c2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(6,15089733908562725355524),(7,1153060608667066549),(8,99516809379901),(9,1139513522209980564),(10,113261375897747),(11,113261375938718),(12,113262785314974),(14,954871434978828435),(16,954869784503271508),(17,2535556246027863942233911747198980),(18,17717329929),(22,3440705),(23,229254751756307),(24,11363464596172608692259),(25,2547777),(26,13423149193),(30,106663500726409),(31,106663500767378),(32,106663836401810),(33,109414427410578),(35,11953868503918762827842),(37,12080996517),(41,15089778950057228369924),(42,130306960498860),(43,1396146674367512598),(44,959377233696596128),(45,12544348970109601751060),(46,1711436583985127484),(50,13691617436),(58,123156577083445),(59,14942214005766452543494),(60,117110606307492),(61,188022998605846),(62,1071986469458370723),(63,106663500832914),(64,106664373272722),(65,113812473921682),(69,106663500726277),(70,1711436583582269469),(71,106663500726289),(75,120960574890131),(76,94569476980901),(77,16711876801),(78,170428664815654),(84,1270064574820999191),(87,1711436583582310429),(89,1269911),(94,1243022086335799314),(95,1243039678521843730),(105,954862087519248530),(110,10604437650),(113,1445724207110955067),(119,1724175665335251888982071854546948),(142,1139531116745236628),(169,1540279456575774751),(171,10805764242),(174,102815747006615),(184,23576414872910430543773702),(185,1297089471455674396),(193,1008911880453079196),(195,176480005750844),(199,25635856415),(201,128451984121095870547787811),(207,188186834760201105790816354310),(209,188022394527811),(213,10773132750418941878306),(218,94569275629730),(219,98967590576290),(226,10847144907794660253730),(231,95668787273890),(232,126455515512999),(233,126455515504802),(235,2809921),(237,3088449),(263,1058459173606678686),(271,1342130966160039973),(273,792374714829109685930913316909),(274,1369127825113989160),(275,1720563080050130975),(282,130857655943341),(292,4612172460519364141126),(293,1342104577746755623),(295,11363613216609780801565),(297,1396176911138701359),(312,1369121227842879528),(322,864788446912544936),(364,15532428756830967447572),(382,4650225343795194767512392835635963335654031364),(406,1711436584387567645),(407,8707921669664318021834),(414,1541621604640814286542195166150660),(432,1135012671898730676),(433,14228742341),(434,9298154414233064259756),(441,1540279456777158678),(446,4259959620605636202422717548157231940650450948),(452,12886466746),(453,58830784970802),(457,563016480385048641),(458,106389051208817215619457085),(459,1139531664554655925),(460,115465402717924725004705853),(468,954869236425367636),(473,1139516821147680944),(484,188022394495043),(489,126034132625999394608021571),(498,102763306749625409194270793),(502,12027736546106405347394),(507,112163609419970),(508,116561924366530),(509,116561924391109),(512,66526359593016),(517,1693419986854879285),(521,113263121064130),(522,126457260597442),(523,126457663258823),(524,126457663250626),(528,837759151493054619),(533,71334740848004541286244489),(535,1008926177526521949),(536,8781713147908308115632),(539,6789212563826609037448),(551,8633891473697612832933),(557,7637866384454172639403),(566,1459212463790161989),(570,571737521653305183507240480322022558187524),(581,140753461944496),(587,1270046982970499095),(589,25636249679),(590,30830375736082308503060484),(592,945889565199344132422002868290),(594,972891332455989384),(595,1004421478052601992),(605,32154429949899618636735865463376718999990860562436),(606,9445746397716005167305),(607,1513254010252525640),(615,1008921229322191048),(624,14647124667723489001476),(630,227807566732758231721431154708),(639,8053252101),(641,1711436585125765173),(649,544988887131815953),(652,12961514582984054673821333534338498564),(676,1711436582240034853),(685,8781708647608557986005),(710,1947341606001797778061369811271684),(727,1135030266232520916),(729,112161730027669),(735,15034212570),(736,25637159098),(745,1387141674337476628),(749,77380033898217613332021336),(750,123157383282747),(752,3449175),(755,8744770122915042230432),(771,126035128795223068785655858),(775,1058467972988494019),(781,210013633929287),(782,8670969634721742938284),(797,14610172612439680614406),(801,1342132618984276011),(822,517249969158873018266992701427225173475332),(828,139104127639708),(837,25636429903),(853,121508518387863),(866,237501088940082),(882,117110136447140),(893,210014103412795),(904,11363757335096391540756),(907,14351864145614343290884),(908,68726725247041),(909,14499438098204019703812),(910,118780098034396914232901636),(911,14647012050793696116740),(912,14794586003383372529668),(913,14794631044877875544068),(914,15089787958356128956422),(915,229256563884124),(916,3449209),(917,2892117),(918,36573400640615597048528916),(919,3547457),(920,14130620340011451170884),(922,14315015698961427202052),(923,128656686538949),(924,14610163604140780027908),(925,15436415097),(926,14942204997467551956996),(927,130869835760325128897200163),(928,14351918195407746891782),(929,972891882211819689),(930,17115798362058009310017141140109705220),(931,127243058301481241373081635),(932,126034132481866612198375459),(933,7121298999747328417952),(935,3252501),(937,120960977551519),(938,3186971),(939,3219739),(942,3350811),(943,563009333559517249),(945,116561924382917),(946,127243058445614023782727747),(947,233103042428978),(948,227055728476210),(949,231453774987314),(950,10810134324956612395012),(951,3186983),(952,3252519),(954,3186987),(956,17614096474918247351157474233877225490),(959,1825538196356770724629394328084501),(960,12765583798204147130397),(962,3416373),(963,3449141),(965,3137917),(966,53881573195826),(967,14351940706808008589316),(969,3449143),(970,1153052362330087631),(971,9298023808193998979221),(972,3383611),(973,3416379),(975,3547451),(976,188022394601503),(977,981891382267494490),(979,210013902397502),(980,1540287703517167689),(981,15975173135897138233376),(982,3383643),(983,235302065684530),(984,3514711),(985,3252549),(987,3187015),(988,3252551),(991,3449161),(992,3219787),(994,123156577591392),(1000,15385354707098933878834),(1001,1053965465556934752),(1002,13909259411126936551492),(1003,170428262187030),(1004,3449191),(1006,441401147497431090),(1008,3514715),(1009,3416411),(1010,229254751731762),(1012,927843789497942074),(1013,12101501004952929599496),(1014,873790697559441448),(1018,3514721),(1019,1035941175671111782),(1021,3416421),(1022,3449189),(1023,94905288805022433649508378),(1024,3137847),(1025,3481959),(1026,3416427),(1028,927840490963058740),(1031,900826588974825544),(1032,1053948976305422442),(1033,1116999371088609400),(1034,1008912980031717472),(1035,1135013769598091388),(1036,927847088032825408),(1037,56631023542345),(1038,1058466322244468931),(1041,121510263562434),(1042,1387144423317872681),(1045,828761848514101396),(1046,959367887847751827),(1048,1121502422638174372),(1049,11363757331797856657449),(1052,3121467),(1053,25637543998),(1054,1117015864970518580),(1060,8265015132419829735513),(1061,8818611144054810575008),(1063,4612231013362437890104),(1064,1062978720179380399),(1065,12544200351321898524740),(1067,4612100382032457539620),(1069,1387139475112747028),(1071,1071986469458288813),(1073,129208120033446),(1075,210470662604424519479910858758),(1077,9445872482560035266717),(1079,2318613),(1081,102266259726501),(1083,139104060448981),(1085,7010609527555590783143),(1087,981897982089142466),(1089,3088443),(1091,563010432735363132),(1092,116559507824724),(1093,139104127262869),(1095,126458804101314),(1097,1058468521871622306),(1099,130857655943324),(1101,1071985916481134748),(1103,37782510945687010961481781),(1105,959372835851509917),(1107,138555109474428),(1109,1071985916682657955),(1111,11806479192865622130736),(1113,25636118587),(1115,1396149973305196582),(1117,98967321780281),(1119,48383209750550),(1121,12987070831177367224400),(1123,16118471665027722502496899308154044420),(1125,1396172513696194601),(1127,1387144423384981540),(1129,1387177409069359140),(1131,1582216135013560243774555336785924),(1133,1531292599292960836),(1135,170428262187046),(1137,1711436585125814331),(1139,1153060607593291963),(1141,113261375971486),(1208,136354475966553),(1209,105565196853305),(1210,864794493554991161),(1211,123158725075033),(1212,9445602264933595480233),(1213,7859218286896368222344),(1214,14462598659850004201478),(1215,1582191371073917402547305542893572),(1216,113262516822174),(1217,1711436585125814325),(1218,25636487227),(1219,869299194237984922),(1220,3383607),(1221,130305551278274),(1222,139103053766828),(1223,1062978719374139562),(1224,14499483139698522718212),(1225,1582216129875072045039775274549252),(1226,1071985916682657962),(1227,16980336833),(1228,3137877),(1229,972891882211819589),(1230,119858042708058),(1231,1544788004676763680),(1232,11437445230550160130089),(1233,3481957),(1234,999920078253678739),(1235,8117553784117240520858),(1236,12544457057050414456914),(1237,140754468577483),(1238,1630371791967707210),(1239,1139547610761666747),(1240,1071985917487964323),(1241,16643334151),(1242,11806767423241572450336),(1243,210564866211932),(1244,11363757331797856657444),(1245,1153060608667033781),(1246,102762273745469729810300948),(1247,1531273906991308805),(1248,7121298999746992873632),(1249,3137879),(1250,1387139475112869893),(1251,17613853160288775911932482322849480708),(1252,1711436584387829820),(1253,3383679),(1254,3137913),(1255,3416405),(1256,140753327743152),(1257,3514709),(1258,210564597612600),(1259,139101912703165),(1260,228706539470904),(1261,544757999817130445397331189810),(1262,102266125508775),(1263,869295894495019144),(1264,1121502421430091912),(1265,66526359494661),(1266,27716862014),(1267,9445602263833815359648),(1268,2548021),(1269,207263848087622),(1270,3416445),(1271,3121529),(1272,16980287681),(1273,208919893876828),(1274,12544348973408136634373),(1275,1711436584052072507),(1276,186922882998277),(1277,1139515171880214682),(1278,9445602264933326987424),(1279,3383358),(1280,227055057387599),(1281,3088446),(1282,66526359568440),(1283,2531390),(1284,122608432963758),(1285,16980484252),(1286,990910679573176521),(1287,1013428677710029001),(1288,1612347497383510054),(1289,12986944725439595683869),(1290,14094897792715152023584),(1291,102766516501106982958301189),(1292,2629941),(1293,3652793136153727483908),(1294,103366442524829),(1295,569483248557709473859642834972),(1296,1067481769648562348),(1297,169882935853116),(1298,255037108223340089959562477572),(1299,210013633650735),(1300,1139540462862295221),(1301,869297544769216676),(1302,9445602263833614033056),(1303,114859537981652103437107245),(1304,851281496790900884),(1305,140754200232117),(1306,463919145634357318),(1307,140754468643004),(1308,128651249950725),(1309,48384015122494),(1310,3383639),(1311,3394597273064513781780),(1312,463919145634308158),(1313,3129409),(1314,3383361),(1315,3129403),(1316,206716306915393),(1317,140753327751343),(1318,186925097590789),(1319,1121506819476553878),(1320,140752455327920),(1321,1139516820946329748),(1322,1153045214564786336),(1323,140754200109225),(1324,13423149159),(1325,15436677288),(1326,136355146301539),(1327,1153060607593291933),(1328,15906726044),(1329,139103322218668),(1330,126045163792461872479911940),(1331,119858042560602),(1332,139103053717676),(1333,136355481845859),(1334,131405465313438),(1335,57491281263333675548262985215131041796),(1336,274854729019061305799199555590),(1337,1711436584052072501),(1338,208915598762076),(1339,1540287703315791945),(1340,53882177175602),(1341,11363739320698083385380),(1342,1139547610694770881),(1343,208915598762044),(1344,1396149973103845398),(1345,905324691983769764),(1346,13423149177),(1347,14130498728526183071776),(1348,3088494),(1349,972888033719287877),(1350,7969948313477736579208),(1351,36573252940546272940818452),(1352,1153060607929049276),(1353,69521204576157404262580360),(1354,3129583),(1355,1531274456747122708),(1356,138549740404839),(1357,139104059367485),(1358,3129535),(1359,1531274456747122756),(1360,123159531028569),(1361,129756332163183),(1362,12544222869869992517705),(1363,74961259993876903796998308),(1364,1135020367473262716),(1365,3088727),(1366,188022595977238),(1367,1387141674337476644),(1368,1153060608599883932),(1369,93090424349583742737989661),(1370,102265856663610),(1371,138551887888487),(1372,4612122918174683791392),(1373,3121262),(1374,210564866080828),(1375,9187491972986214858948),(1376,1711436584052023349),(1377,9298167941526634266821),(1378,104466155257917),(1379,130855843790957),(1380,113261375897751),(1381,14056689230934203318292),(1382,3449173),(1383,15705358435),(1384,1711489362824798267),(1385,116561655160916),(1386,7084401006900703273116),(1387,136354072313897),(1388,207993875130472236912331505668),(1389,1396151622572515366),(1390,8633941019887496151101),(1391,1531277205794627652),(1392,1153060607727730907),(1393,119860459299015),(1394,3129375),(1395,1891580569482625053),(1396,139101912670389),(1397,14130485216627722174490),(1398,172627352576026),(1399,4612231013361833705528),(1400,126458065264724),(1401,3440750),(1402,130857655967946),(1403,116561655308372),(1404,1071980419862765744),(1405,119860995194963),(1406,7969898764534040232084),(1407,77378373754335464955224224),(1408,25636462695),(1409,9445602263833815416989),(1410,1711436585126076507),(1411,231454110531634),(1412,990912328102273171),(1413,7416419872882147115156),(1414,131404525985950),(1415,140754200109240),(1416,1153060608667033787),(1417,9298167940976408625325),(1418,837761893560393765),(1419,188022595977286),(1420,4683302147832440875226235008871917653831237636),(1421,130857723322443),(1422,77378373754336014710841499),(1423,1711436584051974173),(1424,1711436584387518493),(1425,66527836176440),(1426,1396151622773940262),(1427,9445746397716005101728),(1428,122608164495519),(1429,15532428756830967447588),(1430,98967321780276),(1431,140754468823228),(1432,905324691983769766),(1433,9445746397716005126337),(1434,209465085984824),(1435,25636487215),(1436,1058467972988494031),(1437,7969898764534040232086),(1438,12544200349672429731917),(1439,12544222867670566584397),(1440,2629694),(1441,188022394626118),(1442,463919145634283573),(1443,118761551200349),(1444,188186230407953749620159545348),(1445,12986944727089064550473),(1446,4612172461069388365874),(1447,4612172461069388390450),(1448,10441154401987918348292),(1449,1878054926186668085),(1450,470965917450381615364382445435432260993030),(1451,48663876362406998965706805),(1452,210560503734298),(1453,136354878259302),(1454,115759259378043264503513092),(1455,981897980142665818),(1456,136351924568105),(1457,3579082728198977789981),(1458,1878054926790713394),(1459,13624737989),(1460,193520556769297),(1461,1585320401323073616),(1462,138555176222822),(1463,1053963273782206618),(1464,207996897813956154959459385348),(1465,140754468823260),(1466,3407934),(1467,14351949740946371952644),(1468,15121510078609214046209153087049875460),(1469,210563054059579),(1470,6577340475),(1471,14499523693536048365572),(1472,3137851),(1473,128657827389637),(1474,77379480572492335946268831),(1475,11363577187812761837597),(1476,231453775011890),(1477,102266661404723),(1478,1878059875398467634),(1479,188022394601479),(1480,1071986469458256035),(1481,1693419986855043128),(1482,58487999436075419020533479730265161732),(1483,8376897640427471396663747988815878),(1484,14094897792715420532815),(1485,13624737991),(1486,27717533882),(1487,1540292101362303055),(1488,12544200349672429494291),(1489,188022394150931),(1490,3121214),(1491,8154433759264740901000),(1492,1139534415280119956),(1493,10441199443482421362692),(1494,16643334161),(1495,285878490665677215307728821092288865527967407467970564),(1496,12986944725439193096224),(1497,1117019159479050347),(1498,1153051260939149485),(1499,14647174186978827886626),(1500,68623058633117540774133881577303752708),(1501,1013430327178862740),(1502,9150512897751291936888),(1503,1787975233433673746),(1504,116559507513384),(1505,7600842277073078861864),(1506,563003285842649141),(1507,123159329726664),(1508,25569009723),(1509,187473309876274),(1510,1715922041670615114),(1511,1947341606001797778061369744162820),(1512,6937391252185340749397266235146262),(1513,188024609218582),(1514,1013431426488434778),(1515,1558296054712672282),(1516,8302025743848334434464),(1517,14020088499304699224117),(1518,8302025743848065999008),(1519,972888033719779497),(1520,229253677752355),(1521,208915598319661),(1522,231452701007907),(1523,8265069193209423577184),(1524,11363640238757300838436),(1525,104466155413658),(1526,995398884292640925),(1527,170980635459634),(1528,9445746396616225005728),(1529,126457663250629),(1530,1013428676904665224),(1531,1139540462057037993),(1532,68726725025851),(1533,138554371817629),(1534,117110606332085),(1535,136903493386421),(1536,1008928924963709084),(1537,139104194748618),(1538,1153060608600146101),(1539,1585355586030764120),(1540,12987232960763952562261),(1541,209463542431794),(1542,1008911880453062807),(1543,67707815756651370304929928),(1544,1751954682080706564),(1545,136903694753976),(1546,8228103644170304176287),(1547,1540279456575905865),(1548,1693419986049638456),(1549,140754468700347),(1550,1396151622371262502),(1551,16980385979),(1552,1071986469458370735),(1553,1720545485716340783),(1554,1724929240925380634),(1555,1878060973500547109),(1556,11806208975238511067165),(1557,25636069407),(1558,869299194237984938),(1559,544989436686303282),(1560,98967321632820),(1561,16711950529),(1562,66526359543864),(1563,995407680587128986),(1564,112162871140533),(1565,206716306890808),(1566,104466222637083),(1567,115465181766875633651769426),(1568,945901050732883060657507491922),(1569,14352066847730554765318),(1570,14056711752231344865312),(1571,119989023854011543407607812),(1572,37782326433197631597879346),(1573,1062978718233223331),(1574,1139515171880214698),(1575,1153052362329825449),(1576,8486475165788941131912),(1577,120960776315061),(1578,972878685320495240),(1579,1765455589385273416),(1580,115465181411047282624389202),(1581,11806407135271785529389),(1582,1153052362329825455),(1583,855786745148817573),(1584,25637544127),(1585,130857655181387),(1586,940939010721994268070776627282),(1587,11437526296993122795542),(1588,206716306890817),(1589,1004412131129745566),(1590,68726859587676),(1591,27918188606),(1592,495449840583950386),(1593,495449840583925810),(1594,8523224523902394065032),(1595,563010433809129531),(1596,864788446912536744),(1597,106663500832919),(1598,170428262039574),(1599,27918188603),(1600,9187451436739130032276),(1601,9445872507302738403521),(1602,126455917781044),(1603,9445602263833815392416),(1604,1013431976446263489),(1605,1071986468787331241),(1606,1053941276301123636),(1607,8781708645407252717738),(1608,120960977461407),(1609,1711436585126027349),(1610,136903694753961),(1611,8707921659766498492578),(1612,986405430141468826),(1613,1540287703919771721),(1614,69287733473291885396264490995736952836),(1615,123709890928812),(1616,8302025742198999892116),(1617,112712022794402),(1618,1139541563380416668),(1619,1711436585058967637),(1620,106115490029725),(1621,1035951066040311847),(1622,1067456477927940244),(1623,103915929772194),(1624,121510733455532),(1625,1139541563380678826),(1626,127007486189734),(1627,2210970833029067331860461986643972),(1628,170428664717347),(1629,145655974592827369775372087065332959723524),(1630,139101912670395),(1631,112163139592379),(1632,65893504672012992762839186),(1633,140754468700341),(1634,846777897163497635),(1635,1053946229137195179),(1636,1153060608667197621),(1637,160950945671164982053787009060),(1638,3440702),(1639,112163139592373),(1640,995399983871516829),(1641,441401147698757682),(1642,8302007716803024961684),(1643,1071986467646333097),(1644,56826302738952798155849885),(1645,123709353722004),(1646,1878069771338784859),(1647,9445804936812700221608),(1648,9445804952206936891567),(1649,96718677547956825762471968),(1650,58337459986447837458366600),(1651,14351828114618972332050),(1652,6936804533563641110676),(1653,1540297599524495430),(1654,918840439205175468),(1655,923348437818695816),(1656,140754468380845),(1657,9445746394416463519904),(1658,1135019818724311220),(1659,105565935427742)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457613,get4 s2457613 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457613 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x33e60328459112d 0x25a267dc581125d 0xba41574a999532 0x33161748cc499fb) (w 0x2ff25d9cbb312d5 0x134448d4cff85c6 0x32ae65588f89a03 0x2582681c2890ffd)) (q (w 0x34164bb89430a4e 0x158a683c133022d 0x196a684c16702be 0x23d2685c26904c2) (w 0x343e4a58d0d8c62 0x994688c20d0335 0x34563cf86c49a27 0x1ae2683c0b11a0d))) (q (q (w 0x177448d4d178e12 0x25cc16689349a33 0x347617382b09a37 0x347e4b6868512d1) (w 0x1e6614487990ffd 0x240a3ffcc8d121d 0xf5c0414b15962a 0xc741824c8d8e6e)) (q (w 0xa241824d218512 0xad2691c9251226 0x149449c4d25999e 0x12b45844d278a56) (w 0x32342b04d29802a 0x34ae61c82b4991b 0x258a68bc2811a2d 0x2241c74d2d8a52)))) (q (q (q (w 0x33861348ce09a5f 0x2412698cccf0561 0x34ba699c3290646 0x50c15a4d2f810e) (w 0x82c32f4d358282 0x34e617282b09a6f 0x34ee3708a7515b9 0x208a69ec58f1045)) (q (w 0xdbc49b4d3f8b32 0x12342b04d41924e 0x3da6a1cb6707ee 0x55e07d882d02ae) (w 0x2e2a416c1611a0d 0x20b42b34b8b850e 0x82432f482d8ac2 0x351e107865a9a8b))) (q (q (w 0xc0a6a4c3290611 0xdd448b4b819702 0x353611982b49a97 0xaba6a7c4af0e6d) (w 0x18b44b44d518366 0x355631687f69aa7 0x244a6abc2d10549 0x291c4904d598a06)) (q (w 0x1964131865e9ab7 0x35762c0895c84c7 0x6aa6afc36d1255 0x2da446c41ab8eda) (w 0x252464d89388edb 0xbd40784d619296 0x2c7609a8b1c85eb 0x245a4e2c9c510b1))))) (q (q (q (q (w 0x9341004d638666 0xd9a126c309060a 0x22cc3f44d658472 0x9cc1214d679032) (w 0xcbe22e832e84e7 0x35a6490836f1261 0x249c48f85811235 0x35b6281890e9ad7)) (q (w 0x24a26b7c53918a5 0x240a6b8c91906de 0x245a6b1cd331ac6 0x1b84699890314e6) (w 0x6f60de8ada9ae7 0x2a7a56dcbc913ed 0x35744b44bc9939e 0x243a6bac94b1abb))) (q (q (w 0x35de47d8931104a 0x2dbc39b80871a0d 0x20041644d79905a 0x23bc31889209af7) (w 0x35fe295893e9afb 0x2532688cd11002d 0x3ac1574d818b02 0x19944994d83856a)) (q (w 0x361e19f8cfe9b0b 0x2cca6c4c3751261 0x81c0cd4b338e26 0x34440e680169b17) (w 0x36361ba89329a23 0x1d4c19782630031 0x363e5218932865f 0x364616a82d711e1)))) (q (q (q (w 0x364e4a1862f12cd 0x24f26cac4d114ed 0xdd449a45318a62 0x9ce10282729b2f) (w 0x14ce49c85331291 0x248a6ccc4d1129d 0x17c44b64d9b8cca 0x1bd43428d8e9b3b)) (q (w 0x32fc13980649b3f 0xc4412b83bc84e7 0x368e19f82e51b43 0x314a6c0cd8112bd) (w 0xa3c6694da58a7e 0x25144b48951080a 0xc526d3caa1124e 0x12341fd4315997e))) (q (q (w 0xa0465f824287f7 0xbd601a82f49b53 0x36ae49a83331225 0x15a253aca7512c9) (w 0xda26d6c0190226 0x280450f4369847a 0xc5c13082169b5f 0x14bc2984db18626)) (q (w 0x18c58945318a66 0x2c4e11e8cb08a67 0x1b826d9c0cf0a1d 0x1a4c32c4db58672) (w 0x1a546104db788ba 0x54295880e9843 0x2ef26dcc0170032 0xb8c6764bbd802a)))))) (q (q (q (q (q (w 0x36ee29e850699db 0x1584087845500c9 0x26dc37b44558aca 0x24e42c0893c936f) (w 0xc5a6dfc9451b7b 0xa241814dc18caa 0xb444844dc38652 0x371e16889069b8b)) (q (w 0x1bca6e4c2870fc9 0x60452a4dcb868a 0x14626e7c7131b9b 0x8c404c4519815e) (w 0x23619d808c8133 0x1b7a6e8c20b00c9 0x37426e9c671066a 0x37561898311021e))) (q (q (w 0x173c6ebc7c9097d 0x235e19688d69bb3 0x124a6edcae90de1 0x545e144938992) (w 0x24404983a09787 0x377e61c8dd49bbb 0x17326f0ccb10c39 0x378e4be84bf02da)) (q (w 0x378a28cc3770a31 0x6cc12147cb8f96 0x378e1a3827f0416 0x24c2625c4591895) (w 0xf126f2c92113ee 0x90a6f3c2ed0302 0x24326f4c1ad0412 0x351a6f5c91f1582)))) (q (q (q (w 0x351e6db80170d2a 0x37b6338832b0dbd 0x1b726f1c6771bc5 0x235a6f7c5850cde) (w 0x22cc48248d79bda 0x2442e84ded9206 0xa2448645d1812a 0x645f34df1923e)) (q (w 0x19fc1ab86f297cf 0x4d45b7850e9be7 0x2dcc3758a0b1116 0x2a5a6fac599146e) (w 0x9841894df7816e 0x2e160b38b8484c3 0x314a625c6751895 0x5ec5054df98a7a))) (q (q (w 0x37ee38486f3078a 0x1baa6fec0a7017d 0xe144bc4dff9116 0x4ec1584979868a) (w 0x12c0f34e018272 0x33960e38ce483cf 0x192701c52912b9 0x5f457e4e058366)) (q (w 0x381e2a182e70196 0x66612f819903a5 0x5ca12fc82d0a1d 0x2e4433482d8296) (w 0x24bc4fb891e90cf 0x382e0658d1c9c13 0xcba706c5c91bd5 0x34cc36f432f88be))))) (q (q (q (q (w 0x383e0bf85e89a67 0x238c4958ca7125d 0x34ec6b58d810cca 0x24646808a76994f) (w 0x36044b64e119242 0x32762038c9c9b03 0x259a709ca611b6d 0x9f41dd4e15837a)) (q (w 0x34c61708d309c2f 0x38660ac816301f1 0x243a3ccc799105d 0x5243bc4e1b8bde) (w 0x1de61cd839d048e 0x2d3a70ec2d51265 0x2ec4334b4f8b02 0x1584355856890cf))) (q (q (w 0x387e16789128d57 0x388649c863311e9 0x2502711c6851299 0xdec48d4e258d0a) (w 0x388c3328c769c4f 0x2544495891b129a 0x38ae5ae8a469c53 0x246c48c8d6b1035)) (q (w 0x24a46de8ada9c5b 0x38c60ca80409c5f 0x55a719c7b10f5d 0x55e06782eb0a7e) (w 0x38d611b82390569 0x2462132c26503a5 0x6843bc4e378c5e 0x33c44c68cc29c73)))) (q (q (q (w 0x18c447c4e3b8e02 0x38fe31888ee9c7b 0x24825e5cbcb09ed 0x4d42b24e418bba) (w 0x1b5c2a38a5a9c87 0x391e24486bc9c8b 0xf12724ca610b72 0x391a725c143027a)) (q (w 0x392c2dc4e478922 0x39141418e4b9c8e 0xa3c6054e4585e2 0x393e5ae8a429c9b) (w 0x394e4938e51922e 0x393272ac54714b1 0x247c70485ef09a2 0x24c2726c9631292))) (q (q (w 0x395e490896915b6 0x396642e88c51ca5 0x24aa72ace551cad 0x38ba72dc95115b6) (w 0x17bc6d34e2f8c5e 0x38be72b8e2f1b4f 0x38ae43088c91c55 0x247a72eca571c5d)) (q (w 0x231448d89271ca2 0x395472e8e5f90ba 0x38ba72ac6d71cae 0xbac2ee4e5d8a8e) (w 0x395c72f8e6185e6 0x39162b58e451caa 0x241a72ace5b1235 0x15ac72e4e5f9036))))))) (q (q (q (q (q (q (w 0x39762b58e551cb2 0x1a7c35b81e50509 0x55443980f90cbe 0x15a46838087010a) (w 0x124424184890d56 0xac415781410b72 0x6da0aac53306ca 0x1ac420c81f1003e)) (q (w 0x12421f843b0986 0x2b0c0aa85dd1c5e 0x391438785330ad6 0x15ac72a8e591cc2) (w 0x556722870f1cba 0x2e841b2ca250a29 0xde456685e117ca 0x1bd437c88350d1a))) (q (q (w 0x245c2908b5d1ae6 0x217446289271a02 0x26a4158468d9caa 0x15ac72b46ab8d86) (w 0x26a40aa8e4c9353 0x556722870f0ad6 0x394683815f077d 0x97434f49a98562)) (q (w 0x11fc22886b30d7a 0x26a46678459090a 0xb9436b85650ac2 0xdac4f244518e1e) (w 0x176c1e1882f0d06 0x346419482830dc2 0x36fa242c9511236 0x2d5c24249a98c5e)))) (q (q (q (w 0x2b02242c91b1212 0x397c716837b0f32 0x147c5878da7090a 0x121607e870f0dae) (w 0x12143ccc5471351 0x1b5c0aa84510aca 0x20fc54a44858e1e 0x134414186070bb6)) (q (w 0x35d44878e410512 0x121449089691296 0x1c3c36b851f08a2 0x1e646f5448582aa) (w 0x17bc268876b106a 0x258c4a4895d1be2 0x114438786d7090a 0x2baa228c2f102aa))) (q (q (w 0x357c1478a430646 0x2bb2242c5811256 0x38ac19189f71072 0x21744628e508bb7) (w 0x39542b280fd0bb6 0x12122edc45102aa 0x176c6b5856501fa 0x22ca2edc45102aa)) (q (w 0x17bc3ccc4d116f6 0x176c4938951126e 0x8f403245db88a2 0x35a45d28de49073) (w 0x176c4d4c9691aea 0x2d4c41f45db88a2 0x2bae2688ac39166 0x2bb2587c62f1279))))) (q (q (q (q (w 0x159407e828f1a2a 0x24bc191894909a2 0x258c4ae85ef08a2 0x5560aa85db123e) (w 0x23c216cc2d91999 0x26b44a644518c62 0x28bc5e783048bb7 0x1c342a286d696af)) (q (w 0x19dc34f4bcf82aa 0x34f268ac6bd0d76 0x3b421f843d07aa 0x1c342668a550bc6) (w 0x15141798a5b0bc7 0x10d20aac155179e 0x31f252ac3fd0972 0xc0c05486430386))) (q (q (w 0x1e4c1478aed0ed6 0x15042f186d6979f 0x21cc32f45e38e1a 0xbcc36b426384c6) (w 0x34f62a28a329a33 0x32022a2c5451a31 0x2e346374c818a8e 0xff44cd4b8d8d0a)) (q (w 0xb2630f82c89337 0x210230fc4dd0f1d 0x1c04570478f9712 0x1af44e884ce95c3) (w 0x35ce71e895c9abf 0x357a6d3ca570bb9 0x263450586ed0472 0x1d126dfc59d0b3e)))) (q (q (q (w 0x246c44a891706ea 0x369c42e88c51242 0x151c36b82cb1716 0x369e52b8d73159e) (w 0x38ec3808ae11b7e 0x282a570c155132e 0x164c54886eb1c86 0x2a460aa870115c2)) (q (w 0x66c2af80b50079 0x10ec07080e70cbe 0x295c2a381d10dae 0x1ad434a823d1a7e) (w 0x36fc11c89d10832 0x2634119898f0b26 0x19cc38086ed16e6 0x5560aa8a9101c3))) (q (q (w 0x93220cc4ab0879 0x18b449844ab8146 0x2a45d18b509523 0x17e42fd8d231426) (w 0x1dac3cd87f500f6 0x210441f88430bc2 0xa2418e836f1166 0x2584489893509a2)) (q (w 0x21f445a8967129e 0x5b42e54ae192e2 0xd960b683649a7f 0x36fe04880930745) (w 0x2b02541c2ed1505 0x379614485811816 0x21fa02ac24100a9 0x22422d43d787ae)))))) (q (q (q (q (q (w 0x21fe258841288b7 0x141a68dc2991a35 0x1c246f94deb8b32 0xebe1d7886a9be7) (w 0x1ea2435c4cd157d 0x34a44d247a98a4e 0x34a61448d48957f 0x365268bc67f1a2d)) (q (w 0x1c4c6414d498a46 0x2dae2b68b6a9907 0x36a26bcc5051af1 0xe146d14d9580c6) (w 0x2d8e2c18b629b47 0x28d26d0c3851b41 0x149c52044098812 0x25e613b8978946b))) (q (q (w 0x1282011c0390045 0x27d423a44a18a52 0x12ee5b484ba88eb 0xbf21b2c09106c9) (w 0x2da41be42fd804e 0x33c45318cc286fb 0xd4c6544a418e0e 0x19b6344866c9953)) (q (w 0xbf223ac52108e9 0xdec5e742fd89a6 0x5545708924979f 0x25ba570c2990a96) (w 0x13446f28cf1932e 0xf0a715c9611b53 0x160c27c4e2f82ea 0x38ac57045838176)))) (q (q (q (w 0x17bc0aa894f124a 0x253a570c15512ce 0x24d40aa892515d6 0x13343a14e2b82aa) (w 0x17bc71547438a86 0x250a715c15512ce 0x259c389862f1b9a 0x2b867158ae102aa)) (q (w 0x373626d84070fb9 0x12b408481470b85 0x3f439a85670eaa 0x1e6c26e8d03145e) (w 0x210441f876b13da 0xdbc2b5847d0b0e 0x21a456d88b317f2 0x152c49588d11292))) (q (q (w 0x22cc4974e2b8512 0x13443b58de51082 0x1a326f2c2891c56 0xa646f2891f1ad6) (w 0x295c569468d8db2 0x254438082990bba 0x1e3c2e04ad38d1a 0x2bac49b478f8512)) (q (w 0x2b843c78ad295d7 0x38dc0708da68f1f 0xa643c789270e02 0x2b62070cae10d1a) (w 0xb3446782a50342 0x8600b80208d1b 0x5400c8017101d 0x5940ad8a4e8f1f))))) (q (q (q (q (w 0x151c02484a70b86 0x5400c802082b7 0x170c0b38e2e8043 0x1774407c28314a2) (w 0x304a527c2f10e1e 0x293a178c2f10a8e 0xbc47164a4f8532 0x2b840708997149e)) (q (w 0x2484561893081c3 0x25a2527c94b09a2 0x160c4cb8d5d06fa 0x1fc441f883513a6) (w 0x293c5a9876b0f5e 0x248429084d10512 0x22b44ae894b10ea 0x29f456740e181c2))) (q (q (w 0x1c3c177880e86fb 0x236c20e85148b07 0x20d449f8acd0bc2 0x390444f8ac102b6) (w 0x1afc14c8d5d12d2 0x252c4ae85211242 0x6445a8480f8bde 0xc0c1e78ba30152)) (q (w 0x1e6c03d8515060a 0x2d8c420883f0bc2 0x24c418e8d691166 0x2484290880f06fa) (w 0x22b44ae894b10ea 0x38435f86c10bde 0x2d5a070cae10a96 0x11f441f89ed0f36)))) (q (q (q (w 0x2b6c1b78bf91166 0x23444348951063a 0x1ad21e7c2891256 0x22cc494480f84f2) (w 0x1c342668a4a913f 0x359c331889f1497 0x20bc41f8d491a66 0x1ebc3b487e50f62)) (q (w 0x1344144829915d6 0x30cc2e3854b079e 0x2b8407085bd0b76 0x136c26e868c913f) (w 0x1bfc42087870ed6 0x21a44508e2306de 0x2fc2527c2891256 0x389437d4a7d8a82))) (q (q (w 0x1ec441f8d491252 0x29f426887af0fca 0xc6c1448673149e 0x9041af813b0236) (w 0x164c37782990dd6 0x38444f89970e06 0x227e5c5876a8df7 0x292c3318983106a)) (q (w 0x293e48b89270532 0x1c6c22683df07a5 0xde4392897d0f8e 0x21041f286f91602) (w 0x1784145828d139e 0x352466984090fb6 0x293c48c84050a46 0x231442e8895124e)))))))) (q (q (q (q (q (q (q (w 0x29f21e9c917048a 0xd7c09d8e370e06 0x1c0c37586ef0482 0xa642a583d30b26) (w 0x34043f48c331236 0x3842dd85bd0df6 0x22cc49843d395c2 0x13445a9883f1866)) (q (w 0x3841e9894b1242 0x8e0118c1c87a7 0x370c39e877b0c85 0x20fc4f6879b145e) (w 0x2fe437c85890b16 0x25a41228d6915b6 0x21d446e87f71262 0x171c2a583cf0bde))) (q (q (w 0xf3e36085bb0b7a 0x164c3818b73159d 0x24821e7cc33079e 0x3841e983cf0bde) (w 0xdb43a240e195c2 0x22d4472887d1a36 0x24944b389350512 0x36a4070894f12c2)) (q (w 0x3844b08925129e 0xf3e07089670bde 0x259c2f78ac31269 0x384492894f09a2) (w 0x2be4341898487a7 0x35244a1883f04f6 0x2ef42688b530fb6 0x17bc4b385bd0b76)))) (q (q (q (w 0x259c49283cf07a6 0xf3e57080e1129e 0xc0c30f818d18f9 0x12141478bcf0152) (w 0xdbc45088691292 0x1d5449583230f26 0x11f439e87350ef6 0x374c36f8e5b065a)) (q (w 0x21a44a488d10a96 0x20fc3cd89ed1082 0x24ac4a883231166 0xcb61e789091c76) (w 0xf4e4718cfb0db9 0x21021efc4d116f9 0x27cc35543e5913e 0x11364e789ed0fca))) (q (q (w 0x394a196c3df0659 0x247c462885d1c76 0xf3c19689031236 0x24843cc8930865b) (w 0xcb62f7832d1296 0xcb44878e3b1351 0x18cc49c432d879e 0xbc452c43cf85e2)) (q (w 0x356a242c1550b06 0x1344319c92116f6 0xcb237dc4851296 0x20fc6ad4485890a) (w 0x35744b485210c0e 0xdf4242895d1296 0xcb437d86bf0d82 0x7b412c81d2865b))))) (q (q (q (q (w 0x5b451241ed83e2 0xc1c10e81f5073e 0x1cd43ac831f0152 0xa5c14a87170e3e) (w 0x239443e8b3f0fca 0x1e6c4a784d1116a 0x1cbc566854b080e 0x210c3fa8a13108a)) (q (w 0x178428a896100f6 0xdbc459883f1082 0x259c4a784d112e2 0x24944b385ef126a) (w 0x2cfc46b41f5865a 0x145214bc9cf13da 0x1be414b87db0c2e 0x239443e8b5d0dea))) (q (q (w 0x13442048961116a 0x253c4b8896719e2 0x7d6196892503ea 0x210448385e11a91) (w 0x2fe43318ded1496 0x2dcc3ff4297920a 0xcb41f286fe865b 0xa5c48a85930e06)) (q (w 0x16f42dd8809121e 0x5541b7890909a2 0x388214bce1b120a 0x1a54331880f1496) (w 0x25447148bf90e1a 0x16f42dd80211256 0x17bc1ef8e3b02aa 0x3044319432d852e)))) (q (q (q (w 0x351c1978081013e 0x1994338873512ca 0x15ac2c4858b0cc6 0x21d44568adb17f2) (w 0x16f42dd87f711ba 0x5564a5815509a2 0x1c0c6028acf16f9 0x13440aa89690b26)) (q (w 0xa5c196894b1262 0x1c342a08a3282ab 0x55448189211c6e 0x1e2c53941559866) (w 0x24ac4a882979486 0x22c0478e4e865b 0x6400b881917ce 0x2aa400a87f70042))) (q (q (w 0xb3414387448043 0x220445c88e906ea 0x258c4b48951126e 0x2da438e87ca86fb) (w 0x2cfc46d89f9171e 0x20dc56685e10fea 0x16042688a73106a 0xa1c5a643e58a42)) (q (w 0x18ce143876a890b 0x219c15146fb906a 0x289c1b285ca8e07 0x272c3fa89f51742) (w 0x20dc56685e117ca 0x13445398835105e 0x2d121b2c5210b02 0x1bd426885210c2e)))))) (q (q (q (q (q (w 0x2184464871d96ba 0xdd43c6436586ca 0x1a0c4554745850e 0x1d5637c86f506d6) (w 0x17bc1b28745125d 0xfa41bb83e486cb 0x280446d8ba10df2 0x20bc5668be51396)) (q (w 0x35d42908a73106a 0xdf21f2c95d1262 0x24521bec9690bde 0x242448689051c9e) (w 0x1e364608859121e 0x136c26e87870d19 0x290c3a285871082 0x2284434832d050e))) (q (q (w 0x17bc49583331292 0x13441b2432d9296 0xdf419684d107ca 0x282c376432d8f1a) (w 0x306c2ce859f197a 0x1b2c0fa832d0e02 0xb340118744865b 0x113441f4023850e)) (q (w 0x20c03f802086cb 0x1846ef40218102 0xdf600c838d1c26 0x123440e815b082d) (w 0x1d4c6d68b291872 0x1b2c0fa837d010e 0x323a0adc45f065a 0x821f2c6950422)))) (q (q (q (w 0xcb41f28e3b02b6 0x2d20adc6cb03ea 0x36da20bc0c101b6 0x5455f831300aa) (w 0x290a3c6c115071a 0x105c3c64799957a 0xf940ad8417822a 0x56e36581f5065a)) (q (w 0x35ca3c6c4d1147d 0x2dc687878d0a42 0xff472486d31056 0x34d461c848d103a) (w 0x36b40da82851652 0x1d4c043856b0a66 0x38ec010845f06fa 0x1b2c0fa832d07ca))) (q (q (w 0x7d41f2841702b6 0x30e20adc32d0d96 0x5c08983171896 0x84c1f28c8f0d26) (w 0x7d4196815b06fb 0xa4c38f415b8d96 0x92430b86f487cb 0x14545098c9c8493)) (q (w 0x20fc42185e10fea 0xe2c33486671082 0x23a445c896d1486 0x148426889371102) (w 0x16041b28d8e882f 0x134456784170cca 0x29943e143658a42 0x145432484070892))))) (q (q (q (q (w 0x2b342f08805167e 0x10241c58841107e 0x22e44b68a431a3e 0x148426889371102) (w 0x113441f8248880f 0x14841b284070b02 0x82124c4d1159e 0x2c24662871f078e)) (q (w 0x162418d87390882 0x2bc6e986490ad6 0x27b440286dd0dbe 0x2e3441f82930522) (w 0xdd434286650dee 0x2364497895f12c6 0x152c12488711152 0xba456786cb03ea))) (q (q (w 0xcb471d815b09a2 0x35d433287188043 0x24c44b289690493 0xcb471d815b0042) (w 0xd9623686128043 0x1ce467e87b3033a 0x1b7c6e985db0636 0x1ff44f688050c5e)) (q (w 0x210441f85850b0e 0x254437a866518da 0x25244958e23129a 0x844a5886911a2) (w 0xcb471d815b159e 0x23845ae8d8e8043 0x367a203c66510f2 0x101c36e882f1396)))) (q (q (q (w 0x101e54c8e3d0b02 0x101c498824912c9 0xcb471d815b1532 0x860108d0f0042) (w 0x13dc1498291188d 0x2a5a0adcacd0ed6 0x9262c086f91332 0x1bf2196c2f1156d)) (q (w 0x23c045868316ba 0x37546a386b506d6 0x18c33b83410226 0x2694307861d0aca) (w 0xa0c17785831c96 0x1c72045c9970e1e 0x23e48388cd10ca 0x23a1a0c6331081))) (q (q (w 0xcb42c0881b05e2 0xcb60108997011f 0x84c0d686771b29 0x269430788150c3a) (w 0xa0c17785831c96 0xcb471e89970e1e 0xcb601086cb03ea 0xcb4203c3a91a19)) (q (w 0xcb601086cb03ea 0x1be415d825314e1 0x1ec5cc86f515ca 0x1e443ed87f1107e) (w 0x134429082870c0e 0x257448789691aea 0xcb445688dd1296 0x94e01089970c7a))))))) (q (q (q (q (q (q (w 0x18bc196c2f11279 0x7d4203808f082f 0x23e01089970d96 0x25a43328287169d) (w 0x252c4ae890f12ca 0x265c1298acf011e 0x272c54e408f8042 0x2a5c04c87cf0622)) (q (w 0xbc455b85810116 0xac405b8831132e 0x22e29082e5067e 0x2ada129c44f0131) (w 0xc441b582f10492 0x265c290808b04a6 0x2dc3878da31062 0x1b2c0fa833f0562))) (q (q (w 0x105c047802105ca 0xf3c47a408b8042 0x1b2c0fa808b0752 0x301c1df408b8042) (w 0x9244e7836b0fe2 0x25a46ba8521152e 0x1c3c045894b12ba 0xcfc15880b7132e)) (q (w 0x8417286cb03ea 0x2b2c3704021811e 0x23e1668a808117 0x7d616187d71a95) (w 0x367c129cd890df1 0x101e13c81ee879f 0x1b8436f86651b01 0x11263328910882f)))) (q (q (q (w 0x1af4359825d0509 0x24dc4658900889b 0xc5a227c969122a 0x17743f4426184c2) (w 0x24dc0de890088db 0x20042e04515924e 0x23844c945158a2a 0x233a299c8791162)) (q (w 0x3840aa45838f06 0x81422a808081c3 0x1aea0aac9a5041a 0x1c342a2420d84b6) (w 0x1fda2a2c02108ab 0x8e418845db8c62 0x25a230ec285045e 0x19946c6471d956e))) (q (q (w 0x15162a28a5a8f87 0x1b7a3f4c2111329 0x30da400c6f90f16 0x3b453e85910aba) (w 0x13342f185bb18a2 0x15142a0870d0dae 0x8341c6455d8042 0x15742f185bd161a)) (q (w 0x842a2870d099a 0x1b2c07080211866 0x389449f40e18042 0x15162028b44841b) (w 0x1fda2aec2f31661 0xfe421a45e38c5e 0x82c33b865a901f 0x20ae36380e0902b))))) (q (q (q (q (w 0x1bd2418c375126d 0x1e4c0474867957a 0x2256700818290f3 0x248244fc69d0cc1) (w 0x2d9c33048b19aee 0x235e061850c9197 0x60c09c813d0a15 0x264e05b8b4692db)) (q (w 0xc5a4cac96d18a9 0x266669583470462 0x23c24d4c16f0739 0x19944b749f38c6e) (w 0x5d44e049f992d6 0xeec0f182429383 0x18d46e341e384fa 0x28be11786b6944f))) (q (q (w 0x28ce1df8d650785 0x9fc0f8823f0d6d 0x18b431a893e947f 0xade06782b6949f) (w 0x2a8a52cc03501e1 0x29244984a658972 0x6cc0f84a718c5a 0x18bc4a14a8184fe)) (q (w 0x121c12b86b6957b 0x2afe5b383f70cba 0x3732561c6c30609 0xd343784acb8bf2) (w 0x353233dc5990cf6 0x20546f0487390e6 0x2b6629e850895a7 0xf6a570c3f51b75)))) (q (q (q (w 0x11cc2e44aeb881e 0xbb459d447388f2 0x346c4b989129613 0x2cee02a8cac92e7) (w 0x45e032867b022d 0x7aa33dc04918a1 0x380a5a2c1cb0092 0x14f45ef4b478c5a)) (q (w 0x2d461688c84969b 0x2d5e35682570cb5 0x24f21d1c26d0745 0x2d8e4ae89491a92) (w 0x5c25bdc6351231 0xb544984b8d8296 0x1ca45244bcf8c5a 0x2fc6316895c97bf))) (q (q (w 0x17242e584991719 0x2b9c5a18bd3171e 0x209c3948a3d0fea 0x2e362c084d1103e) (w 0xc025c7c31f1321 0xc0618f839b043a 0x247a18fc28f0c0d 0x2fc2623c91b0a5e)) (q (w 0xfa44a14c4b8a5e 0x1c5c06b851698ab 0xec01b837298fb 0x323e1438c2e86e7) (w 0x1cd264ec231042d 0xb446474c7d98fa 0x74a656c5f1191f 0x33c65418cc5832a)))))) (q (q (q (q (q (w 0x33ee08481890611 0x273c3c2870309ed 0x21be43780bc8e07 0x6400a80171021) (w 0x33f6084824c9023 0x217e33b885f0d69 0xf7a62acc55129d 0x149449543df8be2)) (q (w 0x34360ff864c9a03 0x5360a6814b0585 0x12f2687c1b90c55 0x1e4c66644bd8e0e) (w 0xd5438286ec9a3f 0x95c12d83109a8f 0x12d42f5425b850a 0x5d458544a98952))) (q (q (w 0xed40f74d4d81b6 0x12401f8e311616 0x3204364403f85da 0xee4312848a9903) (w 0x34c415981e10562 0xee452b86c905da 0x10c21dcc2ed0562 0x23ac2608439091e)) (q (w 0x18a4677803f1a9a 0x2bf464081cb0c4a 0x34c402481e10772 0xbb415981af0562) (w 0xfe176804913be 0x7866678ce900c9 0x10f421d817b090e 0xee6176804915fa)))) (q (q (q (w 0x9dc0f789810775 0x256a312c089010a 0xfa314c42f0ada 0x18b44b740df81be) (w 0x130421c4c8192d2 0x9dc0f744c18822 0x385c0324cef8396 0x10f421d8487199e)) (q (w 0x1fc57e840f0196 0x37c06d816302ea 0x36e176804918ea 0xee46a6c0c101b9) (w 0x33bc06d8ac90822 0x36e06f82ed0092 0x1d2a1dccd4d007d 0x1240b181ed055a))) (q (q (w 0xee40ba8afd01b6 0x2a4a3a5c0df05da 0x5d402c874b003e 0x37c02483b9010e) (w 0x18a427c405981b6 0x2aac5e940db89a2 0x32c0bd8afc81bf 0x12442d843b985da)) (q (w 0x6cc13e8a828c53 0x2a4e20685c28e97 0x2aae0d78ce5002d 0x10f40ca840d0081) (w 0xa0c26181ef1506 0x3dc06082ed0092 0x65602c804905da 0x7b40d984c900c9))))) (q (q (q (q (w 0x2aac021840f18a2 0x3041dc819502ea 0x2c2402482ed01ee 0x2a0403241ed80b2) (w 0x3396628843b090e 0x33c67780191519 0x5d402482ed01ee 0x7b40ca80591612)) (q (w 0xee40ca81ed19ca 0x1020cac2ed0092 0x1324598843907de 0x19417680490506) (w 0x10617680491502 0x7b602482ed1556 0x132435b848f0871 0x78413b81ef14da))) (q (q (w 0x1240f680c1002a 0x33c40f741ed85da 0xa0c13bc2ed0092 0x2c2a536c0850773) (w 0x16417680cb02f6 0x7b404483b89557 0x35d20f6caab14da 0x1f6c4e784f90c5a)) (q (w 0xee657884d11686 0x25bc4b085810f19 0x7b41fe83b9129e 0x14f42a185470a3e) (w 0x2dc01f41ed832a 0x15b42e5403f83da 0x16c20f6c95112b6 0x282c6fd8bf70912)))) (q (q (q (w 0x150c1768283132e 0xd5455581950a7a 0x123c35b403f807e 0x65626484c10d2e) (w 0x304020840f1c61 0x654475817501e2 0x19414189df1506 0xfc6778c750e96)) (q (w 0xbb402480591556 0x2a0c0e481b6807f 0xfc14182ed13be 0x10bc70640418092) (w 0x254406d896280b3 0x2b344f687f500b2 0x1be4420883f1086 0x10e425c836b1922))) (q (q (w 0x10b451f40598b72 0x34c00e80590c4e 0x147c29e80f1016e 0x58c1c387090e26) (w 0x8f40f183c51c32 0x10402f823f0462 0x72447581751946 0xfc14189df1506)) (q (w 0x7602482ed19de 0x2a2a020c1650b85 0x154664405987fa 0x36e19982d881a7) (w 0x298a0cac5ff0fc9 0x78e37686eb069a 0x256c4b1856d12a1 0x4f460642d9885e))))))))) (q (q (q (q (q (q (q (q (w 0x14fc07d80f70a22 0x3ee29f88d681ef 0xc4a1dccd5100c9 0x21e4420442d997a) (w 0x32da217ca4306ea 0x1b7437084710242 0x2fac3cb83128873 0x14462688afa8983)) (q (w 0x255a2dcc3751259 0x352a3a5c95b0cca 0xdac188879786f6 0xc440af8b0c90f3) (w 0x270c5a148d7862e 0xdd44004a3f8df2 0x2a2e497896314db 0x2aae2b885b91001))) (q (q (w 0x2bee42087930fad 0x2eea190c321171d 0x12342da4b0b8a6e 0x2c360518bd68b6b) (w 0x1f925c7c0a50c0d 0x2e3c05e829d1822 0x11ec39a87230ea2 0x1b7427b822d0256)) (q (w 0x27b44e784d300ba 0x2e3e42086fe853b 0x1bd2071c0e3115d 0xdac57f42fd85fa) (w 0x2eee16a8b9295ff 0x30ea606c1430b6d 0x50c41c40df81be 0x3ec5ff82b3091a)))) (q (q (q (w 0x25e17580cf012e 0xacc61c81af0a29 0xfc41fa881717fe 0x1b1c4b482eb019e) (w 0x12454c4097812e 0xbac363809701ee 0x33140f84097819e 0x21462886b11662)) (q (w 0x295c1798995010e 0x113a07bc53f0092 0x25c07b89370066 0x2db430a8ab70b8e) (w 0x18b45de409792c6 0x136c2fe87e481f7 0x14563848b2e889f 0x17f602f820b1949))) (q (q (w 0x20e65828c630aa5 0xf46dc8bf51091 0x5c00c80150086 0xb5c4ef87ec9093) (w 0x5c00a803d11d6 0x21224cac2cb0032 0x1b1c40948498a3e 0x5c00c80151092)) (q (w 0x3da424c5e31027 0x1fb464a843d099a 0x2a3440987f70c62 0x6400a8043007a) (w 0x21243c7851f002e 0x3ee40987f701f6 0x1fb6066817d01e5 0x36a279c4f3054d))))) (q (q (q (q (w 0x204e1ba82cd050e 0x168c5b948099012 0x277e2a08bf49093 0x27845e186c70bb5) (w 0x6400b8015007a 0x1b1c2f145db91d6 0x278636380f68bc7 0x295c2ae86b10879)) (q (w 0x10c01e88eb0a8e 0x1e3c00b8019002a 0x2a343c7455d8bc6 0x54021803d0bc6) (w 0x1e3c2a380170032 0x306c23646b18bc6 0x205c2b581570e02 0x210c3fa88c30b92))) (q (q (w 0x12e42ae80fb1486 0x2f9c2ed8819087a 0xf4021853b13be 0x5435885e30f1e) (w 0x2aa2236c019002e 0x341c08b8ddf1012 0x15942858133016e 0x14144bd4117802a)) (q (w 0x5c00a803d1592 0x45c64641338032 0x11b43d1896d0266 0x14ec21d838d07ea) (w 0x176c40c85c30d62 0xf42f1878f13be 0x5c00c80150086 0x45e1418af8807b)))) (q (q (q (w 0x2e64099c1710b95 0x11b633c86f08877 0x35522aec62b0fed 0x5c02188eb10c6) (w 0xf45de8019002a 0x2044342855c8bb7 0x10c47586830bb6 0x2a2400b8019002a)) (q (w 0xf45de80fb0d9e 0x157601e8bbd132a 0xf45de80fb0d9d 0x2ef42ae881905aa) (w 0x20ec31540fb807a 0x6400a804311d6 0x3ec40f89cb002e 0x5401e86c8802b))) (q (q (w 0x562ae881906ea 0x13da00bc7e513b1 0x19ac36e401988e6 0xd6c376403d8b12) (w 0x3ee3958aa48087 0x176e4e587ad187d 0x178e1a58cc11899 0x1c0437684910ddd)) (q (w 0x3042f1823100ca 0xabc158882b0196 0x178e1a582eb17fa 0xe32335c4d90aa9) (w 0x3540fa46b18112 0x24b441288f683eb 0x1bbc2d48ab08e57 0x1e8e13f86bc8f1f)))))) (q (q (q (q (q (w 0x27f23fbc5290b95 0xd541df480985da 0x95437c481185c6 0xe402b48178dea) (w 0x32c412f4819806e 0xa8c0958b7084bf 0x20ee0d0800910b6 0x2ab2475ccb11bf1)) (q (w 0x2ea24b6c6f91386 0x24a24cac0cf0a72 0x205c25d49c38c6a 0x1f8c62c44bb95ca) (w 0x276640f89cb1042 0x2de24fec0d100c9 0x6441e884710442 0xc1418185530dc6))) (q (q (w 0x6463ce87e7106a 0x88634c86970029 0xf460c085431611 0x1a6633a84cb0d65) (w 0x19d435b847f0cb1 0x2ba47054a8d8d22 0x123c2874a9980c2 0xb841588d3100aa)) (q (w 0x20c04080149553 0x228c66783b88103 0x1fc040408385c2 0x2060678aa880ff) (w 0x28ea1dcc28303d1 0xe1c00a48a389b2 0x2aa61c383109477 0x2df255bc23f0369)))) (q (q (q (w 0x16942854ac989a6 0x1a7413545a581a2 0x73600a81cd041e 0x9ae20783f10869) (w 0x383a34ec5f916c9 0x291c48f4b098e26 0x15c45e68b04965f 0x2db6109831696cb)) (q (w 0x183e30789a500fd 0xc4a4d2c3450621 0x31c03f4b71997e 0x2ef62cd80e0818f) (w 0x279a5e1cd49120d 0x1c1424885b1027a 0x16bc1778345135e 0x2f8438f47059056))) (q (q (w 0x1b1c40d895c93cf 0x75c6b04bcd927a 0x14444958a570d8e 0x125a0ebc82b0e0a) (w 0x10bc4df82231756 0x125e1ba8287059a 0x11ac24b8bc3121d 0x1db450985c90b96)) (q (w 0x1fd43978bd70aa6 0x2b343c385e10fc6 0x210441f8843108a 0x206c4aa446b9486) (w 0x11ae23584979276 0x11ac494881b1261 0xbdc52b86c71542 0x16bc2f187050a22))))) (q (q (q (q (w 0x11ae0eb882b0ad6 0x75c2358a571799 0x57c1c641d78ad6 0x75a235c3170622) (w 0x75e41585af0e02 0x1c1606681430a15 0x197a3b6c1670029 0x221a40dc65b095e)) (q (w 0xdac54580971556 0x26fe4f2882e812f 0xc6c1b58c810dbe 0x249c1a4891493cb) (w 0x13643f2828f050e 0x25a437f85ef107e 0xb64443434992b6 0x25e1b580971517))) (q (q (w 0xe9436b853f1515 0xdac4f28349012e 0x154684884b0636 0x59c35086830cc6) (w 0x27b44c1409782b2 0xc5c1c44349907e 0x24843318d6c874b 0x28b41728b5a93cb)) (q (w 0xe1c1e289bf13ca 0x1a84341836b074a 0x27960ac815f0d4a 0x342442580d105b1) (w 0x59c0af856b028a 0x2fbc45b4a8b82b2 0x2a2c4db48b7851e 0x2a2e341866306d6)))) (q (q (q (w 0x18b449282ef1c7d 0x198c28188ec9557 0xbbc6ac4b5b8c62 0x26fc331862d16b6) (w 0xe1c1e28a8b1556 0x1a94350868306d6 0x194c4f283a502b2 0x1a4c00a809702be)) (q (w 0x19cc53086510d2a 0xbbc4b749bf8d22 0xf1431889011aa6 0x26fc1d2896902b2) (w 0x194400a815f012e 0x1a4c34886a10d4a 0x298433986950ca6 0xbbe04386b0812f))) (q (q (w 0xe9634986950029 0x194625881650029 0x1fa329c2eb1439 0x32c5d340c5818a) (w 0x1bbc31486ec8d43 0x1ac638586f28c53 0x150c2f649bf86aa 0x321a50ec18113cb)) (q (w 0x23f21abca6306ae 0xedc3594a8b8cca 0x1c4c1e243b78d6e 0x37d40104aab8302) (w 0x23b2010c6c70e02 0x2e2c45889a1054a 0x21043c3879313c2 0x143416580b70dfe))))))) (q (q (q (q (q (q (w 0x842d8853b0dae 0x1a0c3cb86c71abe 0x22c2010c7010d6a 0x2e3c5c58787160e) (w 0x164c28884551163 0x1ad434180210b46 0x275c65e82390f2e 0x50c18d806515d2)) (q (w 0x1b1c38086eb0dda 0x11340eb835e8043 0xbc452c48ed8286 0x2dc28f851701aa) (w 0x20fc37f8e2709f2 0x1ebc3f289d30f62 0x268628f8b8b0bde 0x13b41bd870318dd))) (q (q (w 0x22b447d8921059e 0x2684487894b11ba 0x1b5c28f8b8b0d8e 0x26bc1d88283076a) (w 0x144418d856b11da 0xec638086b30d06 0x3c615981e501e1 0x2dc54b8a571271)) (q (w 0x145c53b80d501e2 0x16ac2ce85110ad6 0x178456682e90dd6 0x1e5c34186ff1082) (w 0x3c62f187011a8e 0x2a942a98a1b16f9 0x25545a1851701ae 0x21d44a5895d1242)))) (q (q (q (w 0x2b342f087e301e2 0x15ac37f8841107e 0x167428885a70d8e 0x1a0c38086eb0b56) (w 0x3c66a385e30f2e 0x39434f82630565 0x147c0788895010e 0x178c22682e90dae)) (q (w 0x1acc12e83b11a8e 0x169c2ce85ab0912 0x8403189ab1c8e 0x1b1c38086eb0dda) (w 0x38426685b08043 0x25ea072c48d07f6 0x21040c1879303ea 0x10cc34f86ff010a))) (q (q (w 0x1b5c6af865f0596 0x14042d1850507ae 0x274434180e51bea 0x2e2c3cb86bd0d6a) (w 0x275c65e82330472 0x84007848d00ca 0x1bac37681430d8e 0xba4158400f8e02)) (q (w 0x210417885c08043 0x3965678b8b0ed6 0x1bfc6c7868504a5 0x1ffc32540f18d8e) (w 0x1dac40282871222 0x2b3c0788841107e 0x7cc00a83870d8e 0xc4c18b826106d6))))) (q (q (q (q (w 0x50e28886c701ca 0x15433184c30ca6 0x26343398a0b026e 0x60e007867f14d2) (w 0x3c20f2c6c714b5 0xf0443c81f59082 0x2e2c69782190ed6 0x22432981e503ae)) (q (w 0x19f43808183099e 0x2b3c505813d00aa 0x14443398a210d8e 0x3c33f8a69131a) (w 0x1bfc1bd8e108307 0x1dac3d788410f62 0x75c52b8b8b1542 0x8662888acf0e02))) (q (q (w 0xf1400f86d5101d 0xc4c18b82ef042e 0x50c07280890966 0x19f4331821903ca) (w 0x282c09e813700aa 0x14443398a210d8e 0x3c33f8a69131a 0x1c040c186bb0d06)) (q (w 0x3c50580550ca6 0x60e317893a8287 0xff4687421992aa 0x3742a38a588763) (w 0xe1c10b86d70036 0x98418983170756 0x1f721dacb8b04b6 0x147c23284b707fa)))) (q (q (q (w 0x85c36b8015003e 0x98418b83ab070e 0x16fc2888c3704b6 0x39452d43ab959e) (w 0x194c28883b50756 0x15433e87010d8e 0x282c0a0813d026e 0x29a40a186af0d4a)) (q (w 0x19cc33f8a21131a 0x1dac0fa40e5801e 0x1b1c0108acf1716 0xa0c0eb87970a22) (w 0x19cc510805501ca 0x50433f8a69131a 0x860a1800f1416 0x142a05ac0b500fd))) (q (q (w 0x1e5c07840e58a7e 0x1dac4208a0b06b2 0x1b1c56780e10a22 0x2e2c377888b01ca) (w 0x1c040108c1b1986 0x2472007c00f0ce6 0x1a7a010c92d06de 0x2ea2072c087010a)) (q (w 0x3c651b85a31bfe 0x50e47b84d311e9 0x1eba0ebc5a713ad 0x111465d41f58512) (w 0xed62b68aa48757 0x24121fdc10b0631 0x884315443386ea 0x128c024841888cb)))))) (q (q (q (q (q (w 0xaca20ccb670e6e 0x33c6298d1d1626 0x3252174c2e90a7e 0x1c3468c448d8a7e) (w 0x2572276c82b0a6e 0x33c60745018fa6 0x2dbc1fa85b28b4f 0x178e65885070a16)) (q (w 0x2caa1a9c3530775 0xa8a357cccd0666 0x1da42c147019446 0x4ca2c1c287034e) (w 0x1fc45738ae5102e 0x273c56689cb1402 0x69c35741338f9e 0x1c4039868e8e07))) (q (q (w 0xd761ae82b08fa7 0x1ffe37785ad1561 0x1c0e16982870e05 0x1512407cd1f1649) (w 0xd40ab487989b2 0x3342cd850a9117 0x49c09787f6912b 0x23b64e58816824f)) (q (w 0x23ee294881f171a 0xef409e823b00c9 0x239c3768491077e 0x1f5461d497b868a) (w 0x28023eac52509a2 0x30ea4c6c4d10a4a 0x2686268852513d6 0x35ac47183d31255)))) (q (q (q (w 0x4ec0988b6c87a7 0x26ae06c8bd28263 0x34fa1a9c2e106a5 0x6c06e49af8ada) (w 0x6e00d811881bb 0x1fa04fc09f00fd 0x45403f40b18162 0x306060807e822b)) (q (w 0x1fa061c0c300fd 0x43403f41118222 0x1fe064807e821b 0x225a064c5a30979) (w 0x9745ab41198d22 0x12f634a8abe84bb 0x28fa4f0c45513c1 0x1b6465349eb8a42))) (q (q (w 0xf4e36c83d29437 0x16a07bc2f101ed 0x172a14ec9cf053a 0x1c3436b4a23831e) (w 0x28fe1bc86f8946f 0x1cd428c8c430ded 0x1b7201ec0af007a 0x27b42c487d508f6)) (q (w 0x1572057cc3b1042 0x11ee5c283c104d2 0x1466584817f096a 0x19cc33f8a0b1442) (w 0xa0c26681170d7a 0x41c039844a8abb 0x134c2aa8553161a 0x1f564e58ae480e7))))) (q (q (q (q (w 0x38da52bc2e901c1 0x18bc4904a5985e2 0x2d7451b891e9563 0x249a42ec85d118a) (w 0x240c175885d001e 0x134c2f78a430e8a 0x24642a38a59122e 0x246c070891d0c5e)) (q (w 0x171c07b485d9242 0x217455889191c7e 0x11546be485d9242 0x301242ec85d123e) (w 0x1ea2069c7ff01a6 0x267e2b887ff933e 0x217251bc53f0135 0x23bc5b0885d8d8e))) (q (q (w 0x604389880894b3 0x1adc3898bc69563 0x212255fc283189e 0x11dc46348498e0e) (w 0x1aca23bc5c90b96 0xa0403248c78986 0x333c1df83bd02fe 0xb4c4994b078e26)) (q (w 0x24da586ca8b0cca 0x2c36586890105a6 0xb5c4fc82f103c9 0x2c3648081e5961a) (w 0x2532589c6651281 0x150c5ee4b258cca 0x2d5e332895e9657 0x79658681e51515)))) (q (q (q (w 0x14ce33286710a65 0x1ada586c2830d6d 0x12242674b5b8442 0x656148819496c3) (w 0x1e541108c5d0029 0xa723cac7130442 0x19944b24b8d8aee 0x1ad44e8869e971f)) (q (w 0x2ea631a8b12974f 0x2b1a5d5c48d1055 0xeb435b4ac78506 0x2f3631b8a8a9787) (w 0x2f9e11089810c55 0x14ca5f7c5291645 0x14ce3378ae5102e 0x1925fac113130d))) (q (q (w 0x8140aa86b70912 0x55600a85c304f6 0x32d42618b0d10f5 0x55404486351626) (w 0xcfc4c38311021e 0x55633187950442 0x20645b48671175d 0x1f543fa8ae7102e)) (q (w 0x209c39489cb1312 0x14a44f186cf103e 0x8161688b570cde 0xe440aa8b0d8892) (w 0x231a0aac6630f2a 0x18d458984c31786 0x8840aa8385002a 0xfc0f241558cc6)))))))) (q (q (q (q (q (q (q (w 0x18d461a84491626 0x2d5c1c88529040a 0x2f0e6cd8b698db2 0x556331879502aa) (w 0x2da6331879516d1 0x361c58980fb1649 0xb440e584491662 0x1ca436782cb03ca)) (q (w 0x1adc25c88c30fe6 0x5543a5857104f6 0x14a436c8b691b36 0x884331879516ae) (w 0x2b1c1d6887a81f7 0x130c4638cb50d6e 0x18d42248b13067e 0x366c07d8015040a))) (q (q (w 0x198c110879516d2 0x2e6429940fb8722 0x1ca44e587f515ce 0x5562b8881f104e) (w 0x1b3c0f2801d1751 0x3ec04386d902aa 0x44c18941558a52 0x2fd45864205870e)) (q (w 0x1d2c5e18391070e 0x171c07d86d902aa 0x1acc2668ba882ab 0x198c0aa8b570e26) (w 0x14ce3418a88875b 0xb441e28ccf0891 0x2c4c29586cf0596 0xa0c35e84cd0996)))) (q (q (q (w 0x1c4c0bc8533179a 0x3ee1d680fb0cc6 0x3ee07d815516ad 0x361429481db1491) (w 0x1f0c37c415581f6 0x18dc13843ad81f6 0x1d840aa81730742 0x19bc62d89910efa)) (q (w 0xeb4422872f1bba 0x3ec6c287c305aa 0x9d412d42719472 0x71465a81d5002a) (w 0xc6c63382910372 0xe6c416814d1b36 0x1adc13683a1115e 0x2d5c30a8663099a))) (q (q (w 0x1dbc420879302aa 0x316c4c887610e6a 0x21143978ddd0cde 0x36143e182d5075a) (w 0x51c1108a3901f6 0x189c598414d84e2 0x1adc54582e70e86 0x338c136826f0892)) (q (w 0x1d8433181730742 0x37743378c5b1322 0x28e407d8d8505aa 0x1c40aa8b57099a) (w 0x1cbc31a8b13029a 0x3ec3e183ad108a 0x211409487aa829b 0x4a619b86f7110e))))) (q (q (q (q (w 0x30a40b9ca450f49 0x4a434186b704da 0x53431a8b13099a 0x361416a86630f86) (w 0x3ee0aa8b5701f6 0x1b6407d86c713f1 0x536317896481f7 0x2c7a0aac0fb171d)) (q (w 0x133435e425b8afa 0x9c6389828304df 0x339a13ac62d02a9 0x52c055873505f2) (w 0x1fdc2e887e50aaa 0x14a426c8517024e 0x1fd4370822d0fc6 0x207c41389ed147a))) (q (q (w 0x532093c5711042 0x3ec1788b130cca 0x52e36c827513f2 0x304a0a6c6311515) (w 0x18bc0aa42f98a76 0xf1662286e0875b 0x2d5a299c2e70b4d 0x1b5c38686f916ba)) (q (w 0xdd43a2844905d6 0x2c94070874b09a6 0x2c4c2a38acf1472 0x27e433288e1075a) (w 0x1b640aa80fb04ea 0x532224c14b1b0a 0x5541d68b1313c2 0x1b6413a89f90892)))) (q (q (q (w 0x14dc36b414b8296 0x2b94336414d8e1a 0x36d20aac8351082 0x2425543ad8ae2) (w 0x44c4d34449817e 0x159c25680148957 0x12ae25582610aca 0x196a062c0c50169)) (q (w 0x33428445378d22 0x24b42b889368b4f 0x1f3c51e8aac8ba3 0x2d0c5e487da8edf) (w 0x292c30e86bc8f57 0x337a3e1c4cd0e1a 0x1fde5f980890966 0x1a7c352822f0cbd))) (q (q (w 0x337c25484611a2a 0x22404285c490f7 0x336c2f5887b115f 0x277c07380ed1616) (w 0x13341f883f50fee 0x1c3436385410dae 0x1434073843e8fef 0x1c3436b84cd0fee)) (q (w 0x1e5c45840e78a82 0x1f0c33a8c368fef 0x337c341869f0fee 0x1714042816702c2) (w 0x34f436380e10a22 0x17ac25885ed01ce 0x150436b843f01da 0x1a7e435870d099a)))))) (q (q (q (q (q (w 0x2ca466f86830fed 0x1f0e28885c5010a 0x22452882ef0c39 0x2fec3e1801f1126) (w 0x17ac02f844d07f2 0x38460685b702fa 0x34f4266800f0d8e 0x1a7c07385410e1a)) (q (w 0x3b43b189de8f87 0x1c3436b87c314fa 0x39e34f80e70a82 0x39c031848f0899) (w 0x39e38684cd0d3e 0x196c32f84af08c1 0x33c5188bfc81db 0x113617580e111d6))) (q (q (w 0xf742e48a551685 0x324a257cadf0a42 0x4fc03245418f16 0x7c076469f847a) (w 0x1b5e061850c81db 0x170e3a985c30ac1 0x1d8e031805f0b6d 0x2aac1e1805519c1)) (q (w 0xf0e13d87130302 0x221442685f313cd 0x34a23c5c2890fca 0x1d643bb81090c86) (w 0x19c026879b0f16 0x1f944f6850300d2 0x1824154478b8512 0x1e143f2878b0172)))) (q (q (q (w 0xca42bb89ed0a06 0x13ac6ab478b8512 0x1e1419482890f16 0x1e2c41588e48f17) (w 0x2b04271857711aa 0x18344dc478b93da 0x1fde3168a1e8f87 0x27b428182d10f85)) (q (w 0x18d446647c38f0a 0x21ae2a687e4909b 0x2394619848d00e9 0x1d63c588d10f86) (w 0xca41b78b41073d 0x1d446480930122 0xe7e31e814a80eb 0x1e14395845512a5))) (q (q (w 0x1cac29b80e08e57 0xca42718bdb00ba 0xa92395c39113da 0x14fc28580b7059a) (w 0x15ac3c283290512 0x251a3c5c9ed14e6 0x252c07085ef10d6 0x52c39586c70f16)) (q (w 0x198c6e18d0303e6 0xa244c1836f14e6 0x1f92395c79b13da 0x1e2e14485ef0a22) (w 0x1e2c4a5805d12a9 0x20ac36389ed0652 0x1f0e03881088f17 0x2bec523482b843e))))) (q (q (q (q (w 0x370c056882a90d7 0x1d6c126837b16fa 0x182439e87230ef6 0x1e6c14480290342) (w 0x11f459089c900ea 0xca43708be30c7a 0x232a415c9ed0a06 0x1d4c25a8421042a)) (q (w 0x18403185c31932 0xfdc5b384bd1a86 0x2dc287850b0a76 0xbdc197882b0552) (w 0x198c3c587850512 0x52c19486e10ad6 0xaa2197c9ed0a06 0x1e1419482890892))) (q (q (w 0x23da1fbc4e30f36 0x1d441fb81a7091a 0x24b439e87230ef6 0x1d45f1832f10da) (w 0x2c844e4878b0e56 0x18f419486e108fa 0xcbe4f685030296 0x1cac1978a37125d)) (q (w 0xfde619832f8f16 0x115447882cf1065 0xcbc39583f70f0a 0x13840c48d28865f) (w 0x21f44bf43f78a9a 0xe7c2814421916a 0x87c6e1439f93da 0xa241fb8c26843f)))) (q (q (q (w 0xca437085030f36 0x1f0c32143f793da 0x4240a88dc31a06 0xa2427580b90fca) (w 0xca437085030f36 0x9342bb89ed011a 0x1d6c3a8877b0892 0x2f8c5f087230e7a)) (q (w 0x9c03a879b0512 0x1b84096850308fa 0xca415489ed0652 0x140c0a5863d0f0a) (w 0x1c8a224c28913da 0x11f403a875117c6 0x27b419486e10a06 0x112427580a7017e))) (q (q (w 0x27b4370812d004e 0x1e1414483290552 0x294402a884a814f 0x2aac26289d10d76) (w 0xfdc39c412d8302 0x11f401480750afa 0x140c11583290dc2 0x932224c0a713da)) (q (w 0x11242a68005073e 0x1e1415284eb0b1a 0x1cf43bd85c70f36 0x11f430487e50456) (w 0x27b419486e10a06 0xa2403a80a70052 0x4240368b76873f 0x624056854d0b1a))))))) (q (q (q (q (q (w 0x20241b58dc31a06 0x18241cf87e51176 0xa642e387130302 0x1d6c39a879b0512) (w 0x11f411580750e46 0x27b428183290dc2 0x33f21cfc0a70052 0x1445489c914fe)) (q (w 0x87a036c00300da 0x2b4084807102a2 0x1e6c1448a7f049a 0x1cf43bd87230eb6) (w 0x1b8423e80750052 0x27b4281822b0652 0xdfc08440ad814e 0x240c483030612))) (q (q (w 0x1f940368449015a 0x1d6c3bd839f0c12 0x1e6c14487230e7a 0x29c115802900ea) (w 0x140c19486e108fa 0xb44127406d93da 0x27b419486e100da 0xdac519406d8f0a)) (q (w 0xc1416587130302 0x161c091824f12c2 0xa2414c82f70236 0x1e6c3c283290db2) (w 0x2b43f24109865e 0x22d4144860907ee 0xa403a8739065e 0x1b8423e80a70456)))) (q (q (q (w 0x6244f685030652 0x1b84084837b1b86 0x29c3cd89ed0652 0x14e46cc406d80da) (w 0x6242a680ac8213 0x29c3cd8dc31a06 0x48e4f683290dc2 0x1124056800919f5)) (q (w 0x48c1bf836f1132 0x1c8c304875b0fca 0xa403a879b0512 0x1b8423e80a70456) (w 0x27b403685030652 0x1d468d824e80eb 0xcbc03686e10f0a 0x2f72036c9ed0652))) (q (q (w 0x9c402a80758a6a 0x2b625183d6814f 0x2984032827f1bd1 0xba444a80c306c2) (w 0x16d2091cc95001e 0xba410fc50d0e0a 0xbcc0678bfd18a6 0x19464f8a0c8457)) (q (w 0xc2629a8a0e849f 0x1b7419b866f0e79 0x15ec39e432f8dc2 0xc5a197c32f0afa) (w 0xb8c55543618416 0xe7e1198a6286ff 0x11fc14289d70a29 0x1ad4359885f04ae))))) (q (w 0x1a44339865b0cb2 0x11263638bac87ef 0x141a0c3c1871b7d 0x18c450f447f87e2) (w 0x1ac02680510892 0x11260338069009e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(6,15089733908562725355524),(7,2072825),(8,99516809379901),(9,1139513522209980564),(10,13825851550),(11,4464553466985208807474),(12,871612549930657686858421125197),(13,981874339568910491),(14,1040444777110708393),(16,981890284366020671),(17,767560607089197337690463404036),(18,17717329929),(22,3440705),(23,229254751756307),(24,11363464596172608692259),(25,2547777),(26,13423149193),(30,4259959582888426708938070892608517469443768324),(31,110513872085161),(32,123160269275287),(33,1153060608666935469),(35,11953868503918762827842),(37,12080996517),(41,15089778950057228369924),(42,15906611389),(43,1396146674367512598),(44,972888029558005829),(45,12544348970109601751060),(46,1711436583985127484),(50,13691617436),(54,229256563482677),(57,3858478138927570456902195939769119543335813141),(58,8302025742198798557344),(59,14942214005766452543494),(60,117110606307492),(61,188022998605846),(62,1071986469458370723),(63,959373385405841557),(64,1067470222628659369),(65,959378883769442473),(69,37782326334113491792052244),(70,1711436583582212125),(71,1396151622773940246),(75,131407546245311),(76,11476992165),(77,16711876801),(78,170428664815654),(79,13020446739),(83,68009936571627932004720800),(84,1270064574820999191),(86,119860794843333),(87,563016479579676728),(88,106663500800149),(89,1269911),(90,873787398487720084),(94,1243022086335799314),(95,1243039678521843730),(96,106664775925909),(97,117111008805013),(98,7158151941202839290006),(99,959373384130732181),(100,1139534415682773193),(105,1153060608600088757),(109,37781330218940710731005972),(110,10940039319),(111,66526158192662),(112,136904634491092),(113,4612172442925231702064),(114,131407344877727),(115,1121520015763833000),(118,8707921668563799457955),(119,1724175665335251888982071854546948),(120,1153060607929024725),(123,9187514499781250064553),(125,128658363621485),(132,1117016417209614419),(134,873801142919995547),(136,873801142920011931),(138,986394983572717723),(139,1071980419862765737),(140,129208120066204),(142,1139531116745236628),(145,41376988277345391747168189125892579477),(147,7646777942160528969853535636783108),(148,4612181450124687769629),(150,9445746389467855782064),(152,1058448727709327517),(153,844312889303575034492298461190),(161,981901278274281512),(165,15704498285),(166,136904298897592),(169,1540279456575774751),(170,8518921552095162457542605750190084),(171,1121513417351692424),(173,8539877397150623018251541989605380),(174,102815747006615),(184,23576414872910430543773702),(185,2629697),(193,119860190044250),(195,4612172442925298810897),(199,25635856415),(200,38365811911278215035338545744538098112483345612804),(201,128451984121095870547787811),(202,229255355711523),(204,15436439719),(207,188186834760201105790816354310),(209,188022394527811),(213,1541591888941272553707278082113540),(218,94569275629730),(219,98967590576290),(222,1396172513696243753),(226,10847144907794660253730),(230,71032915225967506482290846),(231,95668787273890),(232,126455515512999),(233,126455515504802),(235,1139534415615500477),(237,3088449),(240,61662338072320388378099860),(241,1153060608667295931),(242,1135035760232996921),(243,55617229322867031479206024),(246,871585958027278682601588195360),(250,1927594522087743541),(258,986394433884217503),(262,1053968770064572488),(263,1058459173606678686),(268,126458468565082),(271,623989487800172861842882273428),(272,16040911006),(273,792374714829109685930913316909),(274,1369127825113989160),(275,1720563080050130975),(277,76171514123195423445655721),(282,130857655943341),(292,4612122915975459225620),(293,1342104577746755623),(294,6369414459848786694579663816376346),(295,8302007727800288903324),(297,210022157516902),(301,1711436583984865309),(302,141303016202415),(303,8080633282069242790060),(304,103366643802266),(305,1062978718233215141),(306,126456656355490),(309,8523368656685273522371),(311,1153051262080065712),(312,1062973220608024745),(313,71334150498142738969821340),(314,128651250049133),(315,8486407603546179879081),(322,864788446912544936),(331,68725651284021),(334,8458074317541219466776112250535940),(347,959370087072440484),(356,93695551495308345140985878),(364,1135030266031145053),(372,1121516718034165929),(375,13893107903),(376,16711753921),(378,614078712860889812415810814100),(380,1121513418694074552),(382,8458710618721412138716166493437958),(384,6491148519160537985221788831162394),(388,123709353992393),(394,7527140881267734954138),(399,126035128795223068785655867),(400,118779765975004035110010884),(406,1121519465470361672),(407,1002846284386117294170447151108),(414,1541621604640814286542195166150660),(416,210563054059573),(420,1724947384007925813),(425,58337681374402168229200029),(427,77380587521268989361062048),(430,1139511872942481556),(432,1058449279075852442),(433,14228742341),(434,881511234947517659560595226660),(436,9298023808193998921884),(441,188022394626055),(446,1058466321506148515),(447,1013416031648391344),(452,12886466746),(453,58830784970802),(457,563016480385048641),(458,106389051208817215619457085),(459,1139531664554655925),(460,115465402717924725004705853),(463,1139534415615467691),(465,11806713380046312505376),(466,16040943774),(468,954869236425367636),(469,17780270328602092265278209970992627716),(470,14020088499305101828141),(471,9334921801040624099485),(472,130857386434599),(473,1139516821147680944),(474,1531277205727518793),(475,1071986467646480573),(476,869295894495019172),(481,8302030243049109913775),(482,37782326356634788933599264),(484,188022394495043),(487,210022426263744),(488,1013420430030348438),(489,940902137525071708801393852509),(491,119860593516741),(495,7181344827),(498,14647012060140618694660),(502,12027736546106405347394),(507,1153060608600236200),(508,116561924366530),(509,855786744947400861),(512,66526359593016),(515,828758550046359688),(516,56630755082319),(517,1693419986854879285),(521,113263121064130),(522,126457260597442),(523,114857251076368393546211388),(524,1053961073685209257),(528,5030334710891531416292169246457872),(533,71334740848004541286244489),(534,1139522868662984858),(535,4362510358),(536,8781713147908308115632),(537,105565196378164),(539,6789212563826609037448),(540,63140865328787597370806052450516205572),(541,63477776447098394481276139002101202950),(548,335889),(550,1121522765750935733),(551,229255355588658),(552,105564391399488),(554,16711950505),(557,932356736383549611),(562,127006881923230),(565,864794495098929322),(566,1139539913106489500),(569,1585320401054572613),(570,8519552970726865284252769749958662),(571,3925079534172122850557020725945948635593228292),(573,633897541660012379354728628384),(575,990910679573143747),(578,4612172461069388365877),(581,140753461944496),(582,136903493427369),(585,8707854107422429356228),(587,8486484168582498041941),(589,25636249679),(590,30830375736082308503060484),(592,7748727318113728172134490251526210),(594,972891332455989384),(595,1004421478052601992),(596,9445809449759787311264),(597,990912327162749082),(599,871613163359243622472856862805),(605,520009945222549897103065141322885757976580),(607,1513254010252525640),(608,76169411041232688092758165),(615,1008921229322191048),(624,14647124667723489001476),(630,136904298946729),(633,762597965935537946531792830500),(639,8053252101),(640,1053968771675185248),(641,1711436585125765173),(648,14631469139),(649,544988887131815953),(650,139103993077948),(652,5192888661883800897872059373584541),(664,1008922878186299481),(665,554662427453287319176110899336),(667,129758144553130),(672,1724947384008138837),(674,463919145634308149),(676,1711436582240034853),(685,8781708647608557986005),(686,77380587521257994244817065),(705,3615931169354671366185),(710,1947341606001797778061369811271684),(722,1013428677709832349),(723,990910679573102749),(727,1135030266232520916),(729,112161730027669),(732,119859653066815),(735,15034212570),(736,25637159098),(737,1008927277508575434),(744,9298140903428007370816),(745,1387141674337476628),(749,15237857384424547246162),(750,123157383282747),(752,3449175),(753,8634062633576015929516),(755,8744770122915042230432),(766,1139541563380555949),(771,126035128795223068785655858),(775,8670969634721742938274),(781,210013633929287),(782,7084405511049885106344),(783,1751945887061426180),(786,58337607600936122517291144),(788,77380587516763741741351068),(793,231453774987317),(797,14610172612439680614406),(808,122608902586519),(809,136901815607453),(821,190221686366234),(822,63140865375838991487669998701407944708),(828,139104127639708),(829,8486475165788941131945),(837,25636429903),(838,419241834279351912785503228032953423544324),(844,1153052362262978765),(846,1878057675569782834),(847,112162870960277),(848,8154433759266351587464),(853,841856053016797495743725871155),(855,37781330218940710731005988),(856,9335115474518916210876),(866,237501088940082),(875,972894630655312034),(882,117110136447140),(893,209463542431797),(896,37782326334113491792052260),(897,562985691710398505),(904,11363757335096391540756),(907,14351864145614343290884),(908,68726725247041),(909,14499438098204019703812),(910,138553901777020),(911,14647012050793696116740),(912,14794586003383372529668),(913,14794631044877875544068),(914,15089787958356128956422),(915,229256563884124),(916,3449209),(918,36573400640615597048528916),(919,3547457),(920,14130620340011451170884),(922,14315015698961427202052),(923,128656686538949),(924,14610163604140780027908),(925,15436415097),(926,14942204997467551956996),(927,130869835760325128897200163),(928,14351918195407746891782),(929,123708548628649),(930,53881573220405),(931,127243058301481241373081635),(932,126034132481866612198375459),(933,1135035763588440154),(935,3252501),(937,120960977551519),(938,210022493020323),(939,3219739),(942,3350811),(943,563009333559517249),(945,1135028616763703469),(946,127243058445614023782727747),(947,233103042428978),(948,227055728476210),(949,231453774987314),(950,122609372487854),(951,187472840163350),(952,3252519),(954,3186987),(956,29231214808626033813761762493379106538569716686866),(959,1825538196356770724629394328084501),(960,12765583798204147130397),(962,3416373),(963,3449141),(966,414379549934534676),(967,1153060608600187068),(969,3449143),(970,1062976520753520798),(971,12886425663),(972,68725651284028),(973,3416379),(975,3547451),(976,188022394601503),(977,1153051260938985641),(979,210013902397502),(980,1540287703919845449),(981,414379549934534724),(982,3383643),(983,235302065684530),(984,3514711),(985,3252549),(987,3187015),(988,3252551),(991,3449161),(992,3219787),(994,123156577591392),(997,533621239331467583107277404936512848658438),(1000,15385354707098933878834),(1001,1648378493627318303),(1002,3383327),(1003,170428262187030),(1004,3449191),(1006,441401147497431090),(1008,3514715),(1009,3416411),(1010,229254751731762),(1012,1071985916682657967),(1013,12101501004952929599496),(1014,8302007727797335933064),(1018,3514721),(1019,569488990955352643348222689308),(1021,3416421),(1022,3449189),(1023,31133418937808200305025056),(1024,68726725001276),(1025,3481959),(1026,3416427),(1028,1153027620230996128),(1031,35738289086502),(1032,9445872482560639410336),(1033,68723839246356),(1034,130857655820461),(1035,3129391),(1036,170428060835847),(1037,129758144356522),(1038,1058466322244468931),(1041,121510263562434),(1042,1387144423317872681),(1046,1297089471455658007),(1048,138551351017535),(1049,11363757331797856657449),(1052,7708172375834577044038550976946258),(1053,51176981748309780735544665969199808516),(1054,1117015864970518580),(1060,139103993340117),(1062,13422764049),(1063,4612231013362437890104),(1064,1062978720179380399),(1065,12544200351321898524740),(1067,4612100382032457539620),(1069,1387139475112747028),(1070,16711630906),(1071,140753462190253),(1073,129208120033446),(1075,68726859464764),(1077,3959881750),(1079,1274547283727392786),(1081,6863004042621630111892),(1083,139104060448981),(1084,463920795304402997),(1087,122608969900226),(1089,3088443),(1091,563010432735363132),(1092,116559507824724),(1093,1121513418626867368),(1095,126458804101314),(1097,1058468521871622306),(1099,130857655943324),(1101,1071985916481134748),(1103,1058472919582498986),(1105,50033685217342),(1107,138555109474428),(1109,1071985916682657955),(1111,14967062703),(1113,25636118587),(1115,3615931167705336840230),(1117,98967321780281),(1119,48383209750550),(1121,12987070831177367224400),(1123,1153052362329940169),(1125,1071985917353828522),(1127,1387144423384981540),(1129,1387177409069359140),(1131,1076465876675813546),(1133,1531292599292960836),(1135,170428262187046),(1137,1711436585125814331),(1139,1153060607593291963),(1141,986405429872861356),(1142,3383343),(1149,13909408048057386967104),(1206,50033685151766),(1208,136354475966553),(1209,136352328220729),(1210,864794493554991161),(1211,123158725075033),(1212,9445872482560438034601),(1213,9445872482560639459512),(1214,14462598659850004201478),(1216,113262516822174),(1217,1711436585125814325),(1218,25636487227),(1219,869299194237984922),(1220,3383607),(1221,130305551278274),(1222,227057272004687),(1223,1062978719374139562),(1224,14499483139698522718212),(1225,118761550749717),(1226,139103322153141),(1227,16980336833),(1228,7527113854721228750996),(1229,972891882210779205),(1230,119858042708058),(1231,37782732329135543417380896),(1232,66526158307384),(1233,3481957),(1234,1139516821349032106),(1236,96717644530288698296041501),(1237,188024609218591),(1238,1630371791967707210),(1239,106389051204313617334280223),(1240,1071985917487964323),(1241,16643334151),(1242,11806767423241572450336),(1243,563010433809350718),(1245,1153060608667033781),(1246,102762273745469729810300948),(1247,9335115474518916210869),(1248,7121298999746992873631),(1249,109964048670784),(1250,1387207645035118597),(1251,17613853160288775911932482322849480708),(1253,3383679),(1254,3137913),(1255,3416405),(1257,3514709),(1258,210564597612600),(1259,139101912703165),(1260,13909335982766432149586),(1261,544757999817130445397331189810),(1262,102266125508775),(1264,1121513418694066345),(1265,66526359494661),(1266,9445746396615688134816),(1268,2548021),(1269,53332018774078),(1270,3416445),(1271,3121529),(1272,16980287681),(1273,105564391546944),(1274,12544348973408136634373),(1275,1711436584052072507),(1276,1135043461243666541),(1277,1139515171880214682),(1278,959378882964062357),(1279,3383358),(1280,227055057387599),(1281,3088446),(1282,66526359568440),(1283,2531390),(1284,122608432963758),(1285,16980484252),(1288,1612347497383510054),(1289,12986944725439595683869),(1290,14094897792715152023584),(1291,102766516501106982958301189),(1292,2629941),(1293,114856586948539145317204093),(1294,9445746396615688134849),(1295,569483248557709473859642834972),(1296,1067481769648562348),(1297,14094897792715420532767),(1298,255037108223340089959562477572),(1299,109963243364409),(1300,1139540462862295221),(1301,869297544769216676),(1302,9445602263833614033056),(1303,1071986467646316715),(1306,463924093436633150),(1307,16711852225),(1309,927847638929727662),(1310,3383639),(1311,25636118559),(1312,16980385973),(1313,3129409),(1314,3383361),(1315,3129403),(1318,186925097590789),(1319,15436677241),(1321,1139516820946329748),(1323,1121522765750771881),(1324,12483625018),(1325,15436677288),(1326,136355146301539),(1327,1153060607593291933),(1328,15906726044),(1329,139103322218668),(1330,129754184147025),(1331,119858042560602),(1332,139103053717676),(1333,136355481845859),(1334,68726725025852),(1335,57491281263333675548262985215131041796),(1336,1693479916614393944),(1337,1711436584052072501),(1338,14020579464784290562140),(1339,1540287703315791945),(1340,53882177175602),(1341,11363739320698083385380),(1343,208915598762044),(1344,828761848849703048),(1345,905329639786094756),(1346,13423149177),(1347,14130498728526183071776),(1350,129208120090800),(1351,36573252940546272940818452),(1352,126456723087424),(1353,8265145758253057597598),(1354,3129583),(1355,1531274456747122708),(1356,139100369002653),(1357,139104059367485),(1358,3129535),(1359,1531274456747122756),(1360,123159531028569),(1361,129756332163183),(1362,12544222869869992517705),(1363,74961259993876903796998308),(1364,869298094726267039),(1365,1013416031648415920),(1366,188022595977238),(1367,1387141674337476644),(1368,123708011692201),(1369,93090424349583742737989661),(1370,102265856663610),(1371,130303403532450),(1372,4612122918174683791392),(1373,3121262),(1374,136352864600167),(1375,8781713140211659579561),(1377,11584929111147557642266),(1378,104466155257917),(1380,53882177364027),(1381,56630754959410),(1382,3449173),(1383,15705358435),(1384,1711489362824798267),(1385,8781708647058667905211),(1386,7084401006900703273116),(1387,136354072313897),(1388,990909029500354708),(1389,68725651284027),(1390,8633941019887496151101),(1392,120960574922953),(1393,119860459299015),(1394,3129375),(1395,1891580569482625053),(1396,139101912670389),(1397,1040442578087477443),(1398,172627352576026),(1399,4612231013361833705528),(1400,126458065264724),(1401,3440750),(1402,130857655967946),(1403,116561655308372),(1404,1071980419862765744),(1406,7969898764534040232084),(1407,77378373740823016604172351),(1408,25636462695),(1409,9445602263833815416989),(1410,1711436585126076507),(1411,8301953673608906080437),(1412,8302034753246813757597),(1413,1121520016971964564),(1415,123158724927584),(1416,1153060608667033787),(1418,837768498012176421),(1419,188022595977286),(1420,4683302147832440875226235008871917653831237636),(1421,130857723322443),(1422,9445602264933326889115),(1424,1711436584387518493),(1425,66527836176440),(1427,9445746397716005101728),(1429,1013430875927879840),(1430,98967321780276),(1431,210021754814560),(1432,905324691983769766),(1433,1013431976714698945),(1434,209465085984824),(1435,25636487215),(1436,1058467972988494031),(1437,1067474619869798548),(1438,12544200349672429731917),(1439,12544222867670566584397),(1441,188022394626118),(1442,8523301082347682996388),(1443,126458870571097),(1444,188186230407953749620159545348),(1445,12986944727089064550473),(1446,959377234837668009),(1447,4612172461069723934770),(1448,126455917781049),(1449,1878054926186668085),(1450,470965917450381615364382445435432260993030),(1452,210560503734298),(1453,1062976519612530846),(1454,115759259378043264503513092),(1455,981897980142665818),(1456,1008927826593300680),(1457,12618608897491159548000),(1458,4612172460519565443146),(1459,13624737989),(1461,1585320401255964752),(1462,1058449279075770522),(1463,1053963273782206618),(1464,918840439607877786),(1465,140754468823260),(1466,3407934),(1468,15121510078609214046209153087049875460),(1469,109963646017594),(1470,6577340475),(1471,14499523693536048365572),(1472,14130485216627722174506),(1473,128657827389637),(1474,9445737374571684036767),(1475,11363577187812761837597),(1476,231453775011890),(1477,12483723315),(1478,1032479775053573891340244140036),(1480,1071986469458256035),(1481,1693419986855043128),(1482,58487999436075419020533479730265161732),(1483,8376897640427471396663747988815878),(1484,14094897792715420532815),(1485,13624737991),(1486,27717533882),(1487,1540292101362303055),(1488,12544200349672429494291),(1489,188022394150931),(1490,3121214),(1491,9445795943909646794926),(1493,136903896080553),(1495,285878490665677215307728821092288865527967407467970564),(1496,12986944725439193096224),(1497,1117021365884354671),(1498,1153051260939149485),(1499,14647174186978827886626),(1500,68623058633117540774133881577303752708),(1501,1693419986855043137),(1502,1121522765885300893),(1503,1787975233433673746),(1504,116559507513384),(1506,563003285842649141),(1507,123159329726664),(1509,29622077177831479294066738),(1511,126456723087417),(1512,6937391252185340749397266235146262),(1513,188024609218582),(1514,1013431426488434778),(1515,1558296054712672282),(1516,8302025743848334434464),(1518,8302025743848065999008),(1519,231455318540353),(1520,229253677752355),(1521,208915598319661),(1522,231452701007907),(1523,1040444776909365406),(1524,11363640238757300838436),(1525,104466155413658),(1526,995398884292640925),(1527,66527836250168),(1528,126458870571104),(1531,1139540462057037993),(1532,68726725025851),(1533,138554371817629),(1534,117110606332085),(1535,136903493386421),(1536,1008928924963709084),(1537,139104194748618),(1539,1585355586030764120),(1540,12987232960763952562261),(1541,209463542431794),(1543,67707815756651370304929928),(1544,1751954682080706564),(1545,136903694753976),(1546,8228103644170304176287),(1547,1540279456575905865),(1548,1693419986049638456),(1550,1396151622371262502),(1551,16980385979),(1552,129758144192687),(1553,1720545485716340783),(1554,1724929240925380634),(1557,25636069407),(1558,869299194237984938),(1559,544989436686303282),(1560,98967321632820),(1561,16711950529),(1562,66526359543864),(1563,995407680587128986),(1564,112162871140533),(1565,206716306890808),(1566,104466222637083),(1567,115465181766875633651769426),(1568,945901050732883060657507491922),(1569,14352066847730554765318),(1571,8265096210405583953978),(1572,37782326433197631597879346),(1573,1035951067718426709),(1574,1139515171880214698),(1575,1153052362329825449),(1576,8486475165788941131912),(1577,120960776315061),(1578,1117009269243183173),(1579,1765455589385273416),(1581,11806407135271785529389),(1583,855786745148817573),(1584,25637544127),(1586,940939010721994268070776627282),(1587,11437526296993122795542),(1588,206716306890817),(1589,1004412131129745566),(1590,68726859587676),(1592,495449840583950386),(1593,495449840583925810),(1594,8523224523902394065032),(1595,563010433809129531),(1596,864788446912536744),(1597,106663500832919),(1598,465520901119143226426806247667430659768324),(1599,27918188603),(1601,1139541563447976129),(1602,126455917781044),(1604,1013431976446263489),(1605,1071986468787331241),(1607,66527030845493),(1608,120960977461407),(1609,1711436585126027349),(1610,136903694753961),(1611,8707921659766498492578),(1613,1540287703919771721),(1614,1053937981793280162),(1615,123709890928812),(1616,8302025742198999892116),(1618,1139541563380416668),(1620,12953493661),(1621,1035951070872600615),(1622,66527634825269),(1623,103915929772194),(1624,121510733455532),(1625,1139541563380678826),(1626,127007486189734),(1628,170428664717347),(1630,139101912670395),(1631,112163139592379),(1633,140754468700341),(1635,1053946229137195179),(1637,160950945671164982053787009060),(1638,3440702),(1639,112163139592373),(1640,995399983871516829),(1641,441401147698757682),(1642,8302007716803024961684),(1643,1071986467646333097),(1644,56826302738952798155849885),(1645,123709353722004),(1646,1878069771338784859),(1648,1153051260939133103),(1649,96718677547956825762471968),(1652,6936804533563641110676),(1653,1540297599524495430),(1654,112163139526828),(1657,9445746394416463519904),(1658,1135019818724311220),(1659,105565935427742),(1660,1071985918628692124),(1663,117110941909173),(1664,954868682239713344),(1666,136354475868249),(1669,129758144225455),(1670,60153611234756722313895573175625154594),(1672,8523323606392395554974),(1673,860290344910356643),(1675,1139541561568665773),(1676,140754200232105),(1677,136352327213109),(1678,103366241099924),(1680,11584848046354197815322),(1681,777501304935034428973220593690),(1682,918840439003709588),(1683,116561655308377),(1685,918837140468826260),(1686,1135030259722166361),(1687,13893099706),(1689,14020390286112150356027),(1690,121508182917277),(1691,1062978718233223341),(1692,1121502422705283220),(1693,14020579443897663463516),(1696,1135012671696896063),(1698,1062978718233108643),(1700,188023401259081),(1703,131407344656581),(1705,138553901154425),(1709,210022157467750),(1710,9298194964216057405525),(1711,9445795938410344022192),(1712,103371644088247579017117778),(1713,864793395117137981),(1716,1035933479894564927),(1717,9298167936026860560442),(1719,123709823819957),(1720,900825491073204287),(1724,8634062631925674623125),(1725,1724912745499115542),(1727,1035937873578999897),(1728,9298212978621948969053),(1729,119309629563044),(1731,117110941900981),(1732,126456722931775),(1733,842268249215500451),(1735,210022425952362),(1736,105564391546937),(1737,136354878521464),(1739,136352327729215),(1742,138554169589859),(1743,210022425952359),(1744,9445602263834016809135),(1746,136903963353269),(1749,9150449850652828827709),(1751,68626060489171489230713972227800547356),(1752,8633923006041897058458),(1753,120960574849205),(1758,8265096218102433816648),(1759,1441187618913452049),(1760,8744815148463807750298),(1762,954862085169905721),(1764,229254751731765),(1765,9445872506202152771771),(1767,123709957939393),(1768,1058458075168858268),(1769,208915598417965),(1770,8670956115124821655739),(1771,1747441190875791432),(1772,960747859536645890642010505248),(1773,1139540462862434485),(1774,1441187619047669777),(1775,8670956115124821647541),(1777,1058448728917385385),(1779,9445746381770938777769),(1781,1139531116745236676),(1783,208915598680141),(1784,1008908583192756275),(1785,139102986444973),(1787,1531305793096974421),(1788,120960574890165),(1790,1243039682212888597),(1794,918833841128644764),(1795,1013420429225042077),(1796,114856217869528184902123612),(1797,103366241099933),(1801,129207314800796),(1802,93700901641088210332770345),(1804,972882535221813384),(1806,1053947874042003513),(1807,1116991671687913513),(1817,188572821504050),(1818,99517682000020),(1820,239462111712264469002336358348481760792121526676840466),(1822,123156577443936),(1827,140752321093808)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457613 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x336a1abc35717b9 0x128e06786e50366 0x112445e803f1099 0x12f416888c0897b) (w 0x12f416a88c8897b 0x144a275c6cf097b 0x2ac445e4513897a 0x16d61ba88c90892)) (q (w 0x2542da85cf11b1 0x1922dac7f50122 0x209c275410d821a 0x2cc1e845b58b6a) (w 0x32fc1898449117a 0xf461ba88c90612 0x16d41e8852911b1 0x182629288d087a3))) (q (q (w 0x14ac46646438b6a 0xf462da864307a2 0x1cbc1d0801d1191 0x24c04886cf1052) (w 0x16d622488bd097a 0x2324460817319c5 0x307c55884a311d2 0x14a429288d911a2)) (q (w 0x22f40488cb50b6a 0xf4442684bd0892 0x13ae39484ea87a3 0x1ac02680510fed) (w 0x16d60338069009e 0xbb459843d187a2 0x61c3068cca8c87 0x7447488c90666)))) (q (q (q (w 0x230465a8c1f050e 0x14a446688d90946 0x22f404985b50a56 0xf441b584bd0892) (w 0x13ac66641878c12 0x61e1e8818706d6 0x112445e8cb50039 0x1e944e588b287a3)) (q (w 0x12f41e888c91bba 0x21340c388c506f6 0x157433e89d6830f 0x61c3fb43d184e2) (w 0x13c035804d00a2 0x190a0c3c06700d2 0x14a428944eb8506 0x2441ba83a08a27))) (q (q (w 0x2f62049c4bd0126 0x147c59144bd8b42 0x157634186a30bda 0x1d0a049c1730125) (w 0x24c46481170c4e 0x23340c38449117a 0x24e31688dd0c6a 0x24e049851311b1)) (q (w 0x5ce04986c711c9 0x61e049800f11c9 0xb346df8a190e21 0x144e0c388e90666) (w 0xdd428989930789 0x23a41998091059a 0x346445e43c5830e 0x24c472853f0892))))) (q (q (q (q (w 0x8ac1e288c08a27 0x144c64a870d1192 0x14fc22488bd030e 0x267a115c09311ca) (w 0x1645a143c58a4e 0x17842a3804911b6 0x1ffc3f988cd159a 0x24404a852116d6)) (q (w 0x14450f8449117a 0x1a4027806b009a 0x61c474857700ce 0x8ac07088d511a2) (w 0x13604988e502e6 0x22f4026845511b1 0x13604988e50892 0x32ba027c5891679))) (q (q (w 0x1460f781f10392 0x1665d080d70edd 0x19e3398c4f07ed 0x17bc2f8896712d6) (w 0x1a6384800f14d6 0x19e348870900cd 0x259c3188bf711fd 0x19cc00784c900ce)) (q (w 0x3c6c9406b93ae 0x24403586ec8123 0x19e339870900ce 0x192035c08508d5) (w 0x82c088810b08ae 0xafc5dc40918426 0x272c4c686f9102e 0x13451e8bd301ae)))) (q (q (q (w 0x25614883e48127 0x226452183751af5 0x22741788039006e 0x147428d86c30a4e) (w 0x42e45480370076 0x14fc04d8a431131 0x38408585e11082 0x27a4388410b8c2a)) (q (w 0x30cc44888991032 0x53445c82cb1ade 0x2c2c05b858f001e 0x42e30a810b01c2) (w 0x42c0a6c62d1169 0x18c422a888c8217 0x19bc09089c682e7 0x155458286e10ce2))) (q (q (w 0x3c45c85710aa6 0xc42381731152 0x27b40378007000a 0x200c50887db0fc6) (w 0x136401b851d0fbe 0xec01c810b114a 0x1b1c4564003829a 0xec28d40058006)) (q (w 0x18d444e4007806e 0x1be00288b50077 0x2234085c0051365 0x22d42928372829b) (w 0xb5445a4173800a 0xb444484187800a 0x61c44c803f03df 0x228400288b51876)))))) (q (q (q (q (q (w 0x22d401d810b111a 0x28f40b9403b800a 0xee01d88a1103e 0xdc1ba803318cd) (w 0xce00288b50072 0x1b3c00285291169 0x17aa01bc005116a 0x5e40538039970a)) (q (w 0x1c4c26681170442 0x226400188ad0506 0x1bc01d85350066 0x223401b88a90007) (w 0xc0a640378216 0x22d429480068007 0xdc40f8a3d000a 0x22d2001c0031152))) (q (q (w 0x1e001800503de 0x1c16b803f1119 0xcc44c806f0006 0x1432001c005116a) (w 0x33c67f8ccf07ea 0x2f043b540058a7a 0x1e53f85f1106a 0x1a442648675076d)) (q (w 0x60459540338e76 0x15ac2c088f9006f 0x1c01988fc8077 0xd544808ccf0636) (w 0xcfc477828f007e 0x26f2003c03f000a 0xce47a88f70286 0x23e4480856b137d)))) (q (q (q (w 0x23d4019805b09f2 0x24a019c14311ee 0xcc3e78a3d1356 0x23d442a81430067) (w 0xae4124406f8006 0x23e448081e5169e 0x23f42f8837f132e 0x2adc11b806f131e)) (q (w 0xb8c1578099036a 0xfc003800511ea 0xb8c15880c1016e 0x2e3447b406f800e) (w 0x13400188f510aa 0x42e01d88f4814f 0xdf45e0831f11dd 0x29c08586dd04ea))) (q (q (w 0x29e01f88f513da 0x2f04477828f1795 0x9d4305860106fa 0x89c049410b91ea) (w 0xc47a88551782 0xfc08586dd105e 0x2ab415d86f88217 0x23d401d810a8287)) (q (w 0x50c47b403b807e 0x29c3ed883f0076 0xee037803f000a 0x2f0433e89970065) (w 0x2dc00288f510aa 0xfc654806514a6 0xc17182af0362 0x1c037803b1202))))) (q (q (q (q (w 0x1c2c1ab4007807e 0x1a019c18105c6 0x110432e40078d9a 0x59c2e2403b8cc6) (w 0x1c4c64483bf1a5e 0x1a037c5430302 0x14bc39640078c6e 0xca053c4d30ada)) (q (w 0xf0c5ee40338a86 0x42e2a18181099a 0xb8c2dd85bd002a 0xc2c09080a8829b) (w 0x5346e741738606 0x2f743b18cec829b 0x333c67f814d0302 0x12d435941878a86))) (q (q (w 0xcfc1df8387002a 0x150c2f58a1d0922 0xcc0c384c70302 0x3020f2c2e30216) (w 0x39420786270336 0x325a072c2ad198e 0x394348888f003e 0x12a432885c501ea)) (q (w 0x17ac03183b7086a 0x12442a1818119e6 0x1bc0858a1d0906 0xcc0c384c703ca) (w 0xce38982e3029a 0xc40b8ae70875 0x254c4388b8c80df 0x134001806f1292)))) (q (q (q (w 0x7b408f817081cb 0x258c5eb8a01014e 0xe0c072895b12a2 0x272c3fa86f9102e) (w 0x207c41387290fc6 0x144416c86cf1042 0x39600186cb12e2 0x247448d8c09123d)) (q (w 0x1be41b5897b1022 0x207c41389cb0fea 0x1c2417186cf186a 0x1b2c4b8839101ca) (w 0x160198007000a 0x1f5403740e5932e 0x3d64e5894912a2 0x273c2688a4d0125))) (q (q (w 0x207c4e58ae51042 0x3d4085c0030d9e 0x1ca440f856b029b 0x25c436788270fea) (w 0x35c5e841878d96 0x1b2c4b8810a83cb 0x2a4c1f7881c8217 0x3754189860f022a)) (q (w 0x35ac1b582050eaa 0x42c07a8a470df2 0x272c3948391030e 0x1b3c41387f5103e) (w 0x35aa07ac6cb12e2 0x3d419f814d186a 0x1fd4394881f0722 0x1b2c4b886cf104e))))))) (q (q (q (q (q (q (w 0x1ca41c8814c81eb 0x1b3c41387f5103e 0x145a085c6cb12e2 0x25c436186f9057e) (w 0x53651e89cb0d96 0x18ec3dd81e50e3d 0x29342ff85f70e4a 0x28f4617898d09a2)) (q (w 0x272c4c48c2315ca 0x37620c3c04d0006 0x16143438c4302e2 0x25244a88bef0b0e) (w 0x534611844f030e 0x3d40858d8115ca 0x273c4e589890fea 0x1b3c410881f104e))) (q (q (w 0x106c365897101ca 0x1401980070722 0x33fa003c04d0006 0x1400388eb06a2) (w 0x1e19f8da0800b 0x246a019ccd900c9 0x2492072c9251342 0x27f465040f5851e)) (q (w 0x18d44a2410b993e 0x61e1e986dc829b 0x1eac3ed83e305f9 0x1bd430b878d1686) (w 0x79602680030aee 0x7b622a82f101cd 0x7be2358d130621 0x2d9a102c01f1315)))) (q (q (q (w 0x8ae287850b0a76 0x298404b83fb0749 0x3722156c65f0cc2 0x85c0c281ab0c3e) (w 0x11ac0cc81e904fe 0xa411480890e6a 0x106430985c3033a 0x161418d850707ba)) (q (w 0x1b7c42e856b0b0e 0x295c1798d330dba 0x20fc3fe89ed0a7e 0x7545d583cf1082) (w 0x2b3c070814b14b6 0x1c7402680030d8e 0x25720c2c00f0d8e 0x6163638185161e))) (q (q (w 0x159c255813f0455 0x20542ad8cf9021e 0x6ae36380e115a6 0x8d432d8bc7145d) (w 0x33411541d58cee 0x33e436380e11962 0x224a114c18503aa 0x158432c825f040a)) (q (w 0x75465882290b86 0x61436380e10356 0x8ac066806483ab 0x384658875308b2) (w 0x6140ea83a50d8e 0x8e415785dc840b 0x1b5435e827f046e 0xba40e842298da2))))) (q (q (q (q (w 0x38403f81b10336 0x48c2ee422b8d8e 0x2174114850d0456 0x19dc34a86c701c2) (w 0x1a4c1028063099e 0x75432b8b6708be 0x221c38e4123830a 0x59c18d85650ad6)) (q (w 0x44c18c831706d6 0x3c36386570246 0x6140ea83a50d06 0x1af436981e88247) (w 0xd40ab85dc8453 0x98c0cc822f0452 0x48c69b865f10ba 0x8140318677099e))) (q (q (w 0x3840c281d50d26 0x1cdc2e140358d8e 0x55e1728c128247 0x25a431880f71201) (w 0xd400786c701c2 0x7564e583ce830b 0x8fc6c54205905e 0x103425981150d6e)) (q (w 0x317c6c542298986 0x10d41f88115040e 0x74430e8beb0452 0x14ec04484c305de) (w 0x1b72114c6c701c2 0x141a102c14b040a 0x8a4102856b0246 0x3dc17885dd14b2)))) (q (q (q (w 0xd40c2853b0bc6 0x7ba091c6c701c2 0x2c461c82070362 0x142c5b783f11af2) (w 0x14ec2f180630a0e 0x8120f7c6c701c2 0x48c0c281ef0ad6 0x48c0ab80350d8e)) (q (w 0x1b1c07080350a76 0x1b1c51b80e08247 0x44c64884c082af 0x177442e81ab074a) (w 0x142c0ab8123001e 0x1b1c07080350a76 0x362c06180b4830b 0x157c0e8815d06d2))) (q (q (w 0x30844c783a511ae 0x55c5308815055a 0x177442e820b177a 0x61465881230b32) (w 0xd407b86c701c2 0xd422686c701c2 0x39c52d40358d8e 0x1b1c01a8c3309da)) (q (w 0xc0268a6e806b 0x134001866c81c3 0x3de026873481cf 0x1ce2091c04d1321) (w 0x1340294157809a 0x576026873c80a7 0x1da0c2c04d0e45 0x1c9203bc003009a)))))) (q (q (q (q (q (w 0x1d020d5c003009a 0x18ea0e8c04d0006 0x25f20f7c003009a 0x1c5a102c003009a) (w 0xc38f42078006 0x1340018b188453 0x8be001871a8457 0x3211ac0030e41)) (q (w 0xc0b8400d8006 0xc0268bae82e3 0x8e6026858c846f 0x289212fc00316fd) (w 0x1340cf4263809a 0xc270419f8006 0xc0268b54855b 0xc0268474857f))) (q (q (w 0xc0268b9685af 0xbce0268b5c85d3 0xbf6001804d1885 0x2de218cc0031821) (w 0x1f2a18fc003009a 0xcf21a8c003009a 0x134011433d809a 0x56e001815a8047)) (q (w 0x187a1abc0030d19 0x13463e43698006 0x13421c43738006 0xc02680ee86fb) (w 0xc026819081df 0xdfe00184ba8323 0xc821dbc04d1075 0x13401e4321809a)))) (q (q (q (w 0x13414e403d8006 0xc099429d8006 0x13400183aa8267 0xc02681548757) (w 0xc026847682ab 0xc0268b8c879f 0xf960268b4887a7 0xcba1fdc04d0841)) (q (w 0xc049404d809a 0xe00180948127 0x24542f784d90c65 0x299a04ac96912b6) (w 0x7b452d432f992a 0x3da0f6c6c708aa 0x81c07b442183a2 0x33343c980228873))) (q (q (w 0x154c523837c8877 0x1f9c41a88410aaa 0xcc619889a886fb 0x35c164c2c90a39) (w 0x1e4c2fd85f9040e 0x29dc49d42078bc2 0xd0c44b444992aa 0x30fc22089110d06)) (q (w 0x21742a98b010dea 0x17841bd87e31082 0x241c64d8a350fb6 0x2434487857105e2) (w 0x3c0f686c7122a 0x110444b444d89b2 0x15640cb8231042e 0xcfc07e8b1d0622))))) (q (q (q (q (w 0x21744c380071456 0x1f6c1b5837b0fc6 0xb9426c8c9b146a 0x1f8c41c40078e1e) (w 0x301a227c57113da 0x361c19f83bf1542 0x291c37c885d06d6 0x15c422787f1107e)) (q (w 0x1a0c0038945041a 0x136400781ed0d8e 0xf4a003c70f05ca 0x219451b89391542) (w 0x20fc2f08c9b128a 0x7b400386f51082 0x252a003c4d9001e 0x1bd451b883f053a))) (q (q (w 0x113c53a420d90ea 0x3c4b4857113da 0x2bfa227c6830d8e 0x172c37c8d5b02d6) (w 0x83422787f1107e 0x25a449f85710a4e 0x136400786c7000e 0x222a003c70f05ca)) (q (w 0x225a106cb63091a 0x4e42d980b108ae 0xdac69c8313077e 0x1be419f88150eaa) (w 0x8342f08841165e 0x7b436386830a02 0x2d8a058c70f05ca 0x1bd442085e1146e)))) (q (q (q (w 0x7b436380070162 0x2c611481ee800f 0x1a09cc0990cb5 0xb5a003c44d05e2) (w 0x1f6c2f089cf13da 0x251c29082f10892 0x25540f689530a22 0xd4003895b0d8e)) (q (w 0xbe410c420d801e 0x1c48582e5041a 0xcba003c0350d8e 0xd436389550a76) (w 0xd436389550306 0x251c17884968307 0x7b4363818305b2 0x1ba0c1c035001e))) (q (q (w 0x1dac1c187f1107e 0x83626c8a790fca 0x1f6a10cc2870bde 0x8644388b63053a) (w 0xe040b8429d9542 0x28d44208ae7031e 0x358449c85e1133e 0x1364204829d1292)) (q (w 0x1ba0b8c3911542 0x4cc552406f8fe6 0x5c44ae894b127e 0x1b1c16c82f11542) (w 0xe4401a800f03da 0x5c6003818309b2 0x2fa4153833b017d 0x1e1c3a782290316)))))))) (q (q (q (q (q (q (q (w 0x205c03782bb03de 0x62e06b82870df2 0x2c841d68b4b1729 0x20fc42189ed0fea) (w 0x305c55687a10316 0x149c10684d90346 0xdfa0c5c2870ae2 0x1fcc42086e1075a)) (q (w 0x62c3ed85e113da 0x24fa0c5c5710a4e 0x1c1c8818b05e2 0x60c43a817109c6) (w 0xa760f686c712ba 0x19216bcc951c79 0x15c416b42e58412 0xb5e14e818303da))) (q (q (w 0x32543c88cab0589 0x136436385ef0fca 0x7b414e82870306 0x188437a42f9800e) (w 0x1f6c41f82c50a3a 0xdac10342c58f22 0x3f461f83131082 0x154c238831b01ee)) (q (w 0x1b841d689c50aaa 0x1f8c3f28b21160a 0x217416289ed0f0a 0xb5c14c82f9178a) (w 0xa74143818309b2 0x17841644207800e 0xc4c420836b0f26 0x155418d80fd187e)))) (q (q (q (w 0x13644f687e30dc2 0x20fc30d851c858b 0xb1626c82c50fb6 0x20fc3f088351881) (w 0xb143f287af0ed6 0x13641438bc510ba 0xb2424688f88593 0xb5c0b88207059e)) (q (w 0x1c0f6829d0306 0xce42388156840f 0x1b842a982290676 0x1f8c34e85fb0dba) (w 0x210441f876b13da 0x26e28f809a8593 0x1f7410684050659 0x205c0f782290bf6))) (q (q (w 0x13fc06c80d70592 0xe4436582d7040e 0x1c14381ed1596 0x60c26c809b0812) (w 0x26e0b8853f053a 0x25a426c85270a89 0xbc44a2417192c6 0x60c00386c702e2)) (q (w 0x1e0f6800f0136 0x2ffc067821f1b49 0x1ec162894a8137 0x1b1c14980d70fca) (w 0x144442085e1107e 0x7b401a800f05b2 0x2f40158a1682e3 0x1d643ad874f030a))))) (q (q (q (q (w 0xe340a38171020e 0x3f4238831304c2 0x210456685550aa6 0xc6c42e85110fc6) (w 0x20fc4f682d90dc2 0x7b40078007006a 0x14846fb82b082e3 0x5c4485894705d6)) (q (w 0x29cc18d8335066e 0xb6456d87190dc2 0x2b340f6800f006a 0x290c41f89ed1082) (w 0x7b401a809a82e3 0x204a04dc53f001e 0xd44858a731326 0x30c20c1c09b0a7e))) (q (q (w 0x243c3d4890713c2 0x26c0c1857114e6 0x20fc2f089ed02e2 0x1c3638a431082) (w 0x24a44f0845082e3 0x138c04d89050316 0x1b1c498892d10c2 0x60e01a800702e2)) (q (w 0x151c41b87f5095d 0x1ea418d89290dc2 0x2dc17585e10562 0x86402d890506fa) (w 0x60c49585210266 0x24b449885d109b2 0xd4363817110c2 0xf6a0b8c00f000e)))) (q (q (q (w 0x386403283ef0856 0xe3411881970182 0x98418b82b1055e 0x110417586530626) (w 0x198c486831b01fa 0x1b842aa85530a8e 0x2d8c38c80231c12 0x257443882d90b5e)) (q (w 0x1e4c4a984d90d8e 0x1f8c4f688410bc2 0x5c44978a43107e 0xd40f6800f000e) (w 0x26c21d890c8047 0x24bc26c83750046 0x5c4438895312ba 0x1c0f680350d8e))) (q (q (w 0x210404d80948047 0xd400389371486 0x25600780230d8e 0x25416c84af12a1) (w 0x2b342f087f50a8e 0x28d44208843128a 0x256c4188a4309b2 0x8c4b48963126e)) (q (w 0xd40f6800f000e 0x387c47f40078d8e 0x15cc0ab400f9176 0x8e2ac8557055a) (w 0x1b7201aca7f12dd 0xb4448840958296 0x2734205409b92d6 0x20c449b89630df2)))))) (q (q (q (q (q (w 0x19fc3784171922a 0x4bc11c4183997a 0x7b661c82608317 0x81e48385031231) (w 0x8120a2c0cd0289 0xfd4249420d8f82 0x142a10cc5ab0cfa 0xb9c674421f80fe)) (q (w 0x33c53486e9053b 0x836106844a858b 0x7ba164c16718d5 0x7dc1d542cf8f72) (w 0x275c35842d783f6 0x5dc63d80f285b3 0x5060a0835c81e7 0x2b5a175c62d12a9))) (q (q (w 0x10f2178c8f7000e 0x14ca17cc4110986 0x124173832d8d42 0xfc1968df8865f) (w 0x18dc47c804905ce 0x1b2c4b889770a3e 0x4f457e432d8a52 0x122421f413d819a)) (q (w 0xd764bb851f00ca 0x2fc21bfc27f03e1 0x2d340d686d7081e 0x303c282835d06fe) (w 0x25c409e80490a52 0x4f628f89770d96 0x147c5a382f90039 0x4f609e89770092)))) (q (q (q (w 0x254c69684d91891 0x15ac4b88cb114d2 0xa1c176892f0596 0xcb441e8529027a) (w 0xa5c696435d8d96 0x15ac365832d107a 0x2d3214bc529125e 0x1a4444b83d715c6)) (q (w 0x25744af804905f2 0x17c03185ef0be2 0x20f4497851f0e8a 0x254c26c8977065a) (w 0xbb41ae82970b32 0x14a43658971027a 0x37c214bcdf3027b 0x60e031876b0306))) (q (q (w 0x1bc465e88b3123d 0x210403185290cfe 0x254c26c85f10306 0x30a0c1c32d0a52) (w 0x37c44ed850b07e2 0xc6c1198cbd01da 0x17c031846d0cf2 0x3b40c1895e81db)) (q (w 0x147c4bb8971027a 0x14a414b892f05b6 0x3b6365832d107a 0x31420c1c36f14f1) (w 0x1bac70985370d4e 0x17c33c82091722 0x170c2538560852f 0xfc406182970832))))) (q (q (q (q (w 0x1240768deb023a 0x25dc3658971027a 0x10642b040ed8a3e 0x47602484a5094e) (w 0x118c39b83d91699 0x24ba08ec11d0b86 0x7240f5827d1026 0x142c05b80c3035a)) (q (w 0x2fc429480490a3e 0x20f429485c308be 0x4740768d2d065a 0x1b2c4b8813d00c6) (w 0x2ce214bc51f12ee 0x147c08e8297094e 0x1b2c4bb804912e2 0x351208ec063027a))) (q (q (w 0x142a14bc05f14c2 0x1b2c4b8835d827a 0x25c414b80c30a3e 0x25c409e847f0d96) (w 0xa5e28f89770d96 0x2b8c5a680ad0879 0x1244b8851f052e 0x47403186cb12ee)) (q (w 0xccc37d8a7e815b 0x12417c801d125e 0x2b44af8bf10be2 0x20f408e895309b2) (w 0x147c4bb86cb065a 0x14a447c80ed1a5a 0x66434a865a815b 0xd7447c40ed83a6)))) (q (q (q (w 0x19406685290a3e 0x25c4056897707ea 0x132421f411d8d96 0x47428480cd00ca) (w 0x25c447c813d0092 0x14a428f89770d96 0x282a056c637015a 0x8c4534411d8b5a)) (q (w 0x74e0cc81e8827b 0x10e214bc2e3056d 0x375a05cc0b90176 0x3da15bc49b03a2) (w 0x47c2aa432d85fa 0x2104566857909f2 0x2a7a1aec83f0fc6 0xc4a1bfc3eb0aea))) (q (q (w 0x290c49443d98222 0x28c08f810687b7 0x2b344fa83d287d7 0x29ca1f7c841107e) (w 0x284161440b9816 0x10662a086f88143 0x26d2215c375101d 0x282c35c86f304da)) (q (w 0x150c2f6816b02fa 0xefa21dc4cd0e0e 0x379a224c3bb0d5a 0x345c531444b8506) (w 0x288a226c4cd17ba 0x209c3fa881f1396 0x11461768b02889f 0x115622185750aa5))))))) (q (q (q (q (q (q (w 0x118e003863512b1 0x70e0e183710581 0x154c37181f30075 0x1e7c3f088350606) (w 0xee36287af0ed6 0xdc64f687e318c9 0x20e1418a8d0105 0x72400a80c301e5)) (q (w 0x7ae02481eb168a 0x142c1fa80c700c9 0x1a4435b446d8a0e 0x2804057842088e3) (w 0x37a23ac6cf103e 0x18b44ac40df81b2 0x12364aa8477800e 0x1dfa248c6351275))) (q (q (w 0x77409282470292 0x34841ce82230736 0x1cbc53d82a50606 0x20fc42287870f36) (w 0xc7414482db1082 0xbdc1c880211166 0xcf2092c00712b2 0xa0c555412b8256)) (q (w 0x1c1688958848f 0xcbc6fc42db9216 0xcf601f832f8a7a 0x256416a803f1259) (w 0x256431a893b000e 0x25644ce82db000e 0x1424842db800e 0xb7c25188f68927)))) (q (q (q (w 0x33fa16fc00712b2 0x60429c84bd199e 0x12963378122892f 0xef614182e10779) (w 0x432255c3851475 0x24400a845308b6 0x23da048c2110416 0x18d431b893b022e)) (q (w 0x308a086c00712b2 0x2c9c16c4453850e 0x59c1c742d98e26 0x24ec138899c88b7) (w 0x118e003895908c6 0x25640bc822105d5 0x11ea257c10d000e 0x17b425485eb00aa))) (q (q (w 0x1ca4367851f095e 0x1c4ac86dd106a 0x1a8c35286630e26 0x11ee16d810d08c6) (w 0x282c4eb85a90a31 0x1a8c35287130cfa 0x2564257855c8953 0x15ac16d8713000e)) (q (w 0x118c254895b08f6 0x13743f2410d821a 0x11ee134876c88c7 0x26b42378c690315) (w 0x3ec4ab80950dbe 0x18b46e989550d22 0x27b4402870712b6 0x1bd4420883f0e52))))) (q (q (q (q (w 0x171c003895910da 0x3ee341810d125a 0x88418d81f31829 0x1d2c53f85f10c96) (w 0x255c2468c1f12b6 0x1bf441f880513da 0x11be341810d0b72 0x2564237869105d5)) (q (w 0x290448542eb800e 0x2474086892d024a 0x9bc49d446f85d6 0x11f413682391832) (w 0x31dc1cd866318b6 0xb6c094832313ee 0x27b4397846f12b6 0x210441f88450e52))) (q (q (w 0xbac48e86f50042 0x3ec34185c710da 0x434496800712b2 0x2472010c4b508f6) (w 0x176435b40fb983e 0x4a613c86630d6a 0x8e600382d512b1 0x2562137c14b11c5)) (q (w 0x10ea175c0070d9e 0x2114485872f05be 0x2f5448e88b3024a 0x14ac4a3893b183e) (w 0x1c4ac80210a4a 0x864ad810d125a 0x207c4e588b301f5 0x256c086892d05d6)))) (q (q (q (w 0x43449682390042 0x24ec29584008043 0x24b4003895905b6 0x11fc10f40fb821a) (w 0x4340ed892c824b 0x46413a8800843f 0xccc3f683d70b72 0x242c2588651087e)) (q (w 0x23dc25187430092 0x30ec31b851f128e 0x11dc4aa821f0d9e 0x8416d80fb099a) (w 0x24b40038959115e 0x15243574021821a 0x27b4251890b050e 0x256416a8a43107e))) (q (q (w 0x16e4086892d000e 0x3244ad82f1021a 0x11b2010c9470042 0x8424840c988fe) (w 0x2562010c00712b2 0x100401080070a4a 0x24b4003895905aa 0x30d44ac4021821a)) (q (w 0x256207dc2db000e 0x4360108007015a 0x207c48e89cb0ea9 0x256416d86cf01f6) (w 0x281207dc10d000e 0x1c4ac821f815a 0x145211cc2db0042 0x124c4ac427586aa)))))) (q (q (q (q (q (w 0xbf44c242df800e 0x18a466888e685d7 0x24744f88709068a 0xb7c48582d1186a) (w 0x434010800712b2 0xf5e1f285ce85e3 0x207c4e58a9d05e1 0xb7c48582d10d9e)) (q (w 0xbc6086800712b2 0x1bd2200c0210b7d 0x207c4f689cb01ce 0x37bc4a9443b9042) (w 0x434367882113da 0x1c010895905b6 0x812236c2f112b6 0x2e64116812308a6))) (q (q (w 0x21b422786dd0dc2 0x1fd440f89891396 0x254c4f68b21104e 0xb6c08686cf1042) (w 0x256c003802112b2 0x11b416f890b05e2 0x1b3c476881e845b 0x1c4ac82db021a)) (q (w 0x3540e2805688df 0x2abc0b481a70342 0x28541b58b5f02d6 0x11bc10286f9092a) (w 0x21b40ab81230ee2 0x2c8441387f50f0a 0x1b6c4a9846d13da 0x196c572809110a2)))) (q (q (q (w 0x272c4c4822d01f6 0x1a443318659103e 0x1b3c410806d123a 0x11dc4aa8401021a) (w 0x1c010895905b6 0xb7c48582f112b6 0x1b3c41089ed17c6 0x1c4ac82db021a)) (q (w 0xbc416f890b12b6 0x3ee3e986f480af 0x202c07d846f046d 0x15c36f833902ba) (w 0x21b431e8b2108da 0x272c4f6839112a6 0x208441387f5103e 0xb6c23b810d0d9e))) (q (q (w 0x256c003802112b2 0x15e16f890b05e2 0x207c4e58ae50875 0x242c02b886d12ae) (w 0xb6c08686cf05be 0x1c178895b12b2 0x29a2010c02112a6 0x11a02bc3110416)) (q (w 0x33c68e40fb88e6 0x1ca405686ce821b 0x842dc8238838b 0x28605280a08043) (w 0x296131828d08c5 0x90a116c12318ad 0x29a4064423984fe 0x111c22184388193))))) (q (q (q (q (w 0x98e42e89248487 0xa601380290555 0xb6e0b683790739 0x1b7c4868333125d) (w 0x38cc28b42df960a 0x15b449742f189b2 0x337441f44019256 0xd5e14383568873)) (q (w 0x1bd20cbc1971939 0x19220aac84102aa 0x155a16bc64b05ae 0xc7c011c0230ade) (w 0x101426c87dc8877 0x41408082428887 0x1c43e892512d6 0x11b60d5880c88c7))) (q (q (w 0x1962237c007114d 0xb7a048c65b0122 0x21e448944778296 0x2af223dc0071286) (w 0x17d41b9447d800e 0x11042ab43738be6 0x1ebc3f0855488ff 0x2ab426c80ab1746)) (q (w 0xcdc0b78ab8891b 0x1c19e8d048923 0x7961f781e48927 0x20bc3f783950dc1) (w 0x28fc37c81e505d2 0x13442c0863d07de 0x107424c822c83cb 0x1fd446d84730b92)))) (q (q (q (w 0x27ac4208843159a 0xcd46ef836b0df2 0x160443e83911b56 0x16043cc4395800e) (w 0x28fc40b81d087df 0x4644b3840905e6 0x184234845901ee 0x841f78335072a)) (q (w 0x124456d826303ca 0x160443e897109a2 0x1c4b0896f129e 0xbce16a8c3483cb) (w 0x1b221cac00712cd 0x1c489441d800e 0x1246003894e88e7 0x250a24cc00712e1))) (q (q (w 0x1c4b744af800e 0x12ee00387148963 0x24d2260c00712d5 0x1c43e44c7800e) (w 0x13b6003896089c3 0x29aa27fc00711fd 0x1c41e4501800e 0x14160038d048a07)) (q (w 0x348a284c007154d 0x1c68d4511800e 0x145e0038daa8a27 0xbd228cc0071b2d) (w 0x1c70a42f5800e 0x14ce00389f88a3b 0x297229dc00718a9 0x1c072453f800e))))))))) (q (q (q (q (q (q (q (q (w 0x426003810881cb 0x3d21fdc00707f5 0x1c01a40f5800e 0x3e003800e806b) (w 0x26a2a0c00712e5 0x1c5d9409b800e 0x291c036883e800f 0x151e18e8b808a8b)) (q (w 0x822a4c5690041 0x2934270455b8ac6 0x158e45d84fe8abb 0x12422b4cd7f0729) (w 0x3874260456f9b8a 0x163662382628aeb 0x12c22d4cd01098d 0x278c27045af9a5a))) (q (q (w 0x124e24984988b6b 0x7822dcc5390fd9 0x1c2c1e841e185c2 0x170e34b88c687a3) (w 0x2662166c2cd0e21 0xac07745c580c6 0x3be2a184348057 0x2e2035caa900d5)) (q (w 0x134c22a40b9804e 0x93e29a824e886b 0x3c2124c5210491 0x1c4c09640f18e0e) (w 0xd76269835c825b 0x114a20bc6d9082d 0x41db42d185a2 0x1ce2bb80728003)))) (q (q (q (w 0x821dbc4590041 0x1174010445388be 0x11662c7802088ab 0x8222ec5910041) (w 0x1654010445f8b26 0x163e2dd80208a43 0x822c8c5bd0041 0x166401045938b3a)) (q (w 0x44e08980208b2b 0x82087c10f0041 0x167c010455f8abe 0x166e2cd80208b33) (w 0x822cbc5970041 0x15940104115822a 0x15862b080208acb 0x16fa010c5670041))) (q (q (w 0x152c23345678a96 0x11862a5846088cf 0x16c200dc54b0035 0x152c2db459d8a96) (w 0x167e251833c8a97 0x2048c07d0121 0x1b040c840018516 0xdce35f83728323)) (q (w 0x1792078c53901e1 0x8822d8c17d0a42 0x6b435b80c301e6 0x9ac13f81eb047e) (w 0x1d0c2088049099a 0x9e40db8b44835b 0x17940b2865101ba 0x327c032817d0b72))))) (q (q (q (q (w 0x167c21f83f5035a 0x37626687430092 0x131c28f85a9015a 0xb5416984fe82cb) (w 0x7ae63d8014836f 0x9e62bb84d306e1 0x118a169c5030d9d 0x13fa14ac263052a)) (q (w 0x137c18f43718c62 0xc0c69080e103fa 0x118e144879b0fc6 0x118c281c83f1165) (w 0x140c131446386de 0x153463845b7898e 0x1e6c1818d210c82 0x11cc14484630b6e))) (q (q (w 0x19a433385f109c2 0x118e263826306de 0x8141f083ff0ec9 0x7f4081831f055a) (w 0xc0c182864503f6 0x19a40ab81230be2 0x40456143058cce 0xffe3f1879b0f02)) (q (w 0x10822a6c1030409 0x18fc2ab81030202 0x10ea080c6870d12 0x193c2a981fd09be) (w 0x1b0c2a8830a8843 0x155414a8c7089bf 0x1564361830a852b 0x15cc09182050206)))) (q (q (q (w 0x1a24320863f0202 0x4063f1879b0d0e 0x2ba425784670431 0x8142318305092a) (w 0xf1c08182ff05f6 0x10ec01186f10246 0x7ec0fe856b0ae6 0x17c4331864f0842)) (q (w 0x1f8c3cd82f70a66 0x40437e8841100a 0x138426086670cd2 0x8e263836f09da) (w 0x153c378831b060d 0x191426f82950ad6 0x1e6c3f181010046 0x199c2f884e10cc6))) (q (q (w 0x13b429984c10cd2 0x8e263836f05ee 0xc0c18583210a99 0x131c01185028203) (w 0xb6c54d85528047 0x48c0ab8205055a 0x11ca0fec0010662 0x11cc0fe82198a26)) (q (w 0x154a0fec4c709c2 0x28a42b5829589b2 0x1e1c3f1872f03fa 0x1be4420883f108a) (w 0x199c28c84ed0cc6 0x124401182630cd2 0x18fc34486870a66 0x86454341fd8982)))))) (q (q (q (q (q (w 0x8141bc816d0dfa 0x1bc451481230636 0x131c270856b0ae6 0xd4421385cc8433) (w 0x1bf442187f5079e 0x48c102837902da 0x198c10c84c709c2 0x3fe07f866a82db)) (q (w 0x6ac3e68427097d 0x1fd41e785cd01fe 0x1bf441f88430fc6 0x131c276816f09c2) (w 0x198c10c816d0a32 0x13b426086690cce 0x1244299802304c6 0x1f8c14a40ff83fa))) (q (q (w 0x130422286f5107e 0x62405f82a882db 0x1dec0ff80090516 0x57418d84730ea2) (w 0x15cc3788a29030a 0x2014327816d0ad6 0x1bd4420883f0f0e 0x138433180ff088a)) (q (w 0x130433486670be2 0x1244011826309da 0x55a004c1fd0a66 0x1d140008331055a) (w 0x131c27084730a82 0x1e409e8c4c81ff 0xbbc07f8a290696 0x1e1c13185f10922)))) (q (q (q (w 0x1bf4422872f1082 0x4f627684c706ee 0x1e4534823100d5 0x17c407f8a290696) (w 0x21043c382630982 0x1bf424888450e5e 0x91400a84c706ee 0x8c0fe8009027a)) (q (w 0x19a433384ed0cc6 0x2629984910982 0x174a011c62f0729 0x281c07fc4730a82) (w 0x5b605b813d8a32 0x2cc17a81c908c9 0x300443f8113022a 0x2d9c1f985610042))) (q (q (w 0x12bc011816d0a1e 0x28a465e834f15c2 0x5b62ca86f10636 0x8407e8b590df1) (w 0x2b520d5c5950313 0x15946ed8431026a 0x2e0c2408b671a9e 0x98c1b781aa83fb)) (q (w 0xc6c287850b03fa 0x6ae26385950de2 0x21043c380cf01fd 0x98c1b7831b0df2) (w 0x1bc40d580b7098e 0x240b681ab8b2a 0x2629984910cc6 0x13fa0fec0f518e5))))) (q (q (q (q (w 0x27c400441ff8c72 0x313a004c5330922 0x151c2e042198e12 0xa2e1bd82f7098e) (w 0x275a14ac639095d 0xaa637686eb0b26 0xf7c00442db8e12 0x6fc3a342ef8982)) (q (w 0x6fe2f881f90342 0x2fdc379869716c1 0x7e638483450432 0x1bd217ac7091b95) (w 0x131c51f8a13065a 0x1dac3f9884105b6 0x1384331849909a2 0x19a433385f109da))) (q (q (w 0x2427184c10a66 0x1cfc12883aa85b7 0x12740a7811f0dfe 0x123427c863f0c8a) (w 0x18441f4855317ae 0x1f9c42087db0f9e 0x1f943b486c51796 0x12643ee82f10ed6)) (q (w 0x138c33485f109c2 0xb6c276856d09a6 0x47e00484c10c2a 0x2e9a0a7c4d30715) (w 0x12c03282730502 0xbd44d285990b26 0xe540a787091376 0x98c1b585190982)))) (q (q (q (w 0x198c3b588410f4e 0xbbc00484c10be2 0x12e08f83950a66 0x1c241418979174d) (w 0x24268804a823f 0x2140cb806a8097 0x2b3430584fc810b 0x53e36186f91082)) (q (w 0x65e18b8261032d 0x210c3fa84990b95 0xc0ab86f902de 0x18c2ce8115078e) (w 0x138c27684e1036a 0x192128c1370ad6 0x6c0d882738b26 0x6cc128401b826e))) (q (q (w 0x30945214251898e 0x131c12880650b26 0x6c09b80fd0ad6 0x11cc1a58085032e) (w 0x15ac0a7401b84c6 0x4c05b86631452 0x98c2398a290036 0x24177804b0a32)) (q (w 0x130433386690a66 0x2602582870cc6 0x98c00487091621 0x26331853305de) (w 0xc7a009c59904e5 0x138428281a31696 0xee200dc4af09da 0x1414221404b85da))))))) (q (q (q (q (q (q (w 0x21dc2994085895e 0x1bfa0a7c0090cc6 0x14ca128c3030c82 0x160a139c0091482) (w 0x98c263831d0a7e 0xb6e27f849109a6 0x1dac41f879d04a1 0x3d4260853f16a6)) (q (w 0x9cc239831d06da 0x12442698263098e 0x117c3754251829e 0x24331870704a2) (w 0x19044c242518a66 0x3da139c76b1082 0xc0c090810305d6 0x199c27082730616))) (q (q (w 0x2104362879f0cd2 0xaa41bd84d30ed6 0x124426086630a7e 0x1c4c07a8263029e) (w 0x48629982510012 0x220a7c36b1561 0x4840a584b1183e 0x13142c785e88243)) (q (w 0x44c2c8856484a3 0xbae0bc822084e7 0xbbe21e84b318a1 0xbd622e852100c9) (w 0xbee031805f0a95 0x1aca17fc31104c5 0x4542b24305899a 0xa6416e8562860f)))) (q (q (q (w 0x12845cf82ce85bb 0x14a437a8817044e 0x43c01042cf89b2 0x130c5ad82768617) (w 0x72188c2830112 0xa0c13382770d2e 0x104c315426789d6 0xb62044c08904d2)) (q (w 0x132c6978ce10eda 0xd641a28a0b03ae 0x15820ebc71313ae 0x163c2b04269876e) (w 0x115432c42d988aa 0x43c2b581448643 0x92413186dd0922 0xc6c150832913da))) (q (q (w 0x92637c8801107e 0xdec1dd8cbf04c5 0xd6422842a186d6 0x17c0668cda8663) (w 0x9f41208de680bf 0x1ed4023861284fb 0x2c8426d8053053e 0x1f945f186df1bde)) (q (w 0x11e5a787fb13da 0x83e00a820f113d 0x7c21acc425095d 0xdde0248437047e) (w 0x3c2a0828306b2 0x1c2419843598596 0x146a198c2831416 0xaec2f08379883e))))) (q (q (q (q (w 0xc6c36f8801106a 0x12bc19884b10cc6 0x3c141837706b2 0x7421d5c2cb0a82) (w 0x8a404d8bb1037e 0x55c07b8a6107ca 0x210412480d901ae 0x228c45f83390676)) (q (w 0x11241b588010df2 0xf9c27086630722 0xa1c1d5841f07c2 0x12bc25884ed06b2) (w 0x11cc165828306ee 0x6fe2a0800f0662 0x6fc0b584230b9d 0xddc1ac84ed095e))) (q (q (w 0xb2c2a0800f0506 0x814201851a837f 0x1be440b81230576 0x272c3ea8be31642) (w 0x1fc43f785e113da 0x12c427081bf0fe6 0x13b425783e70662 0x11cc141837706b2)) (q (w 0x6fe1658541001e 0x12f402a85a700c9 0x604555853904fa 0xf7429d81bf0e26) (w 0x3c2a0828306ee 0x17c03241bf8596 0x17e0c08539097a 0x32bc00f80890045)))) (q (q (q (w 0x13141c7898103d2 0x179c2f68cbf02ce 0x6041bb84af17b2 0x2aac02a87131562) (w 0x175c35d40898506 0x13dc566819083d3 0x7a42b285770076 0xd0c09a809704c6)) (q (w 0xdac25884e117f6 0x42428f80550636 0x9f402f856f0112 0xcc45588aab0e26) (w 0x11cc14381bf0506 0xee1658541001e 0x12ac5e5857704a1 0xec53083670a7e))) (q (q (w 0x15bc044851f0212 0x2aac13e805500be 0xa0c38981811562 0x12c423982870596) (w 0x6fc2a0800f0662 0x92421c86f88077 0x19d4530817b0542 0x81202fc6630596)) (q (w 0x1141c083830fd6 0x6840f88801045e 0x184c044c19d053e 0x1ff43df84db09ba) (w 0x26c29f81550ed6 0xa1c270866300be 0xa0c1bb84af08e6 0x3c19884b10596)))))) (q (q (q (q (q (w 0xec27681bf0a82 0x68c26e80888077 0x1efc2f0876b0c26 0xb2c28281550ffa) (w 0x13b4257828709c2 0xe041c1823680bf 0xddc513803a8113 0x3c2a082cb0506)) (q (w 0x1bd453285c88077 0x4265728204812f 0x313a0dfc9cb131a 0xedc03241e984ce) (w 0x9f632c88150493 0x21e00e80870621 0x2d4401d8541144e 0x92432c429f801e))) (q (q (w 0xc4634d83208493 0x12ac00a8cbf07b1 0x196422a8453076e 0x12aa190c85100fa) (w 0x157c18a435988aa 0xc561058d370956 0x842b08161041d 0x83e18883b7192e)) (q (w 0xc520f3c19903cd 0x11c41f43159036 0xd9e0368c7e808f 0xe3c3798b6119c1) (w 0xe0638483a71a5e 0x27021c1c1d71561 0x7043a44387870e 0x210441f876b055a)))) (q (q (q (w 0x1dec102820315ca 0x80e0ae81570246 0x11ca156c4530cb1 0x32fa1c7c29f0a8a) (w 0x91c28f8491097a 0x21423d8d490302 0xa1c3f287db095e 0x80a042c4d908e6)) (q (w 0x5545908def0d16 0x13b4122819d0436 0x9c413b81f1086e 0x138416580850092) (w 0x1504007803b0506 0x210441a838f04c6 0x11cc14384d90ed6 0x1ba042c615053e))) (q (q (w 0x13b4282857115ca 0x4b4255406f9082 0xe54043806f1562 0xe44165876b010a) (w 0x11cc14384d90506 0x98c2a0800f0076 0x14fa042c29f071e 0x2ac418684ab1036)) (q (w 0x3c2a082cb048e 0x2e52101c29f0076 0x1fd459083ad0cde 0x20fc42189ed19ba) (w 0x1bc2f087a10286 0x15c426c84e10a0a 0x3b4260406f89da 0x9dc1ca81c70bee))))) (q (q (q (q (w 0x80c037808709d6 0xe441c78263010a 0xa0c14f84730076 0x12c2037c00f0a82) (w 0x31cc131406980d2 0xa1c10c81f90d06 0x12c403484d908e6 0x1504007803b00de)) (q (w 0x11ec1ca4069853e 0x1a614f850500d2 0x1a40c08383048d 0x1bc258870903d2) (w 0x150414f803b0596 0x9442554069801e 0x1be389845d19ea 0x3182042c2bd0c45))) (q (q (w 0x32fc131806d107e 0x75c258847300de 0x91c0c080691562 0xa7c2a082cb001e) (w 0x1504007803b1916 0x80e09988da83af 0x140410dcabf0cb1 0xec00785410a7e)) (q (w 0x196c2604245853e 0x13ac1ca81990716 0x91435f808704ce 0xa1c01d800f0a82) (w 0x15020ccc29f08e6 0x91601d800f0436 0xce419d87f507ad 0x36437c88011086)))) (q (q (q (w 0x17c1f383790576 0x13840aa84af0bc2 0x1adc25884b909da 0xa0c23983910432) (w 0x21428d405f8242 0x101457985e10fb2 0x91402f809a810b 0x75c01d800f0a82)) (q (w 0x21202fc29f0332 0x17c34184af0332 0x57c2ad40d9853e 0x357c404848902ce) (w 0x5560ba82830d7a 0x1b7c131831b070d 0x55438484b106ce 0x27b440286490882))) (q (q (w 0xe5411086f5107e 0xec04d812101b2 0x3c2a0828308e6 0x66414f81d700d2) (w 0xe52034c05f0d06 0x1a0c0348691010a 0x66414f84af00be 0x173c0b5862480bf)) (q (w 0x210c13187f5197e 0x1a034c6f506ce 0x1324258806901da 0x1adc0e387090972) (w 0x99c275827703d2 0xb2c02f8049010e 0x150414184730076 0xa7c0eb84ed001e)))))))) (q (q (q (q (q (q (w 0x4840238b0080bf 0x1c2425880ed0136 0x9dc0f48395038e 0x149c282808709d6) (w 0x75c276819900be 0x138423982870506 0x1504007803b053e 0xab444d8114801f)) (q (w 0xedc32f403b821e 0x17e280865a808f 0x226c4d8806108c1 0x2fb42f44069803e) (w 0x84c0988343095a 0x216262889b1362 0xdc204dc3f115d5 0x19fc38384cd0f46))) (q (q (w 0x78a06cc47d14c6 0x4c6531867f0e0e 0x1ad4641827f05b5 0xb5a0aac67f0e0e) (w 0x5543418221028e 0x138414c800f170e 0x1dac40382630242 0x18f429f87690f06)) (q (w 0x55624884d301ea 0x1c1c0aa804308e5 0x117c2d18a630cfe 0x10e09880d9072a) (w 0x12f206cc1fd04c5 0x131a098c1810a72 0x131a0aac1b71b22 0xd2c5fe415f9386)))) (q (q (q (w 0xacc0d780b482eb 0x16ac07e850f07e6 0x2ff418d8ae915da 0x290c41f879b04c6) (w 0x167c067815f05aa 0x666165817502aa 0x167c0dbc2d51385 0xd6c14e41d782aa)) (q (w 0x7f606a819883c7 0x6644b680b30041 0x131c13181fd06da 0x29a42878b6703ae) (w 0x26540ba849303c6 0xb2c06781550b3e 0x5d61fa8ad88167 0x6340fb831f0355))) (q (q (w 0x141457683030346 0x5d418d8c1d095e 0x1bc407a826308d2 0x13840598a291bb6) (w 0x17843c980cf06ea 0x290c41f879b1082 0x360a0ccc4c1098e 0x262c00f8a99036a)) (q (w 0x7e0678c530a1e 0x19fc50586e71bf2 0x17120ccccc30332 0x155407a80cf01fa) (w 0x20fc3f184d914f2 0x15ac2ca8a691486 0x131c1ba853f0332 0x6c3bc41999482))))) (q (q (q (q (w 0xe6c0c6816f043a 0xb045768303073a 0x17843cd87f50e5e 0x210c42280d70f26) (w 0x22cc4358841107e 0x3d413181750636 0x13b45148ddb0de2 0x11fc659401b819e)) (q (w 0x82c2e288d701fa 0x3294118850881af 0x35c131851d0d22 0x210441f87930fc6) (w 0x1ba41628a4309fe 0x15ac2ca8a690b5a 0x19cc28c80cf0036 0x18f426380b31092))) (q (q (w 0x5d200dc19901a6 0x18d449e40d3819e 0x282c33f801e81af 0x18d46b8401f8de2) (w 0x5d64ea816f8df2 0x2a120c6c7971409 0x29a400d80cf03c6 0x30f42aa401f803e)) (q (w 0x68e50586f08333 0x6d62d185350a15 0x75e0108b830ac9 0x87c1b58c4d0f2d) (w 0x6d408680790132 0x7c00d80b3019e 0x4363cb8a02803f 0x14141a580b30319)))) (q (q (q (w 0x16ac069801b1482 0x143a00dc01f15d2 0x10cc37c401f83ae 0x6d65b3865e8167) (w 0x4d42878b670041 0xa240c14135827e 0x131c23982630a7e 0x75c066850e827f)) (q (w 0x7243154183821e 0x18b46c489fe83af 0x272c31a83da83c7 0x15040fec6cf103e) (w 0x866078801b0a0a 0x3c40c18a0b02d9 0x13643a2416d8432 0x11cc29f816d0307))) (q (q (w 0x5b600d8219098e 0xee01d81130749 0x1962089c3b70042 0x22ac061421d88ae) (w 0x2d425b81ea8187 0x464108830f082a 0x143c5b384871196 0x1a0c455821d0186)) (q (w 0x272c37c86f506d6 0x14142a086cf103e 0x4f2061c1130ace 0x464011413d8036) (w 0x4f405b850f16ce 0x32f41a780c3095e 0x5b433986f10636 0x24ba011c0f10036)))))) (q (q (q (q (w 0x13640cc40c39486 0xdac36788210fc6 0x150409ec9d50df2 0x15ac078801b0a0a) (w 0x8c2ca8a69069a 0x11cc29f818282db 0x165400d816d098e 0xdac02b416d8046)) (q (w 0x6c2a089d50df2 0x60a02bca69069a 0x15c263847300be 0x165407885050036) (w 0x5b4534820b023a 0x3f400f40238046 0x1e6c5058511019a 0xdbc459883f0356))) (q (q (w 0x131c2398263063a 0x1654011801b0432 0x240c2a08a8e803f 0x7c42ee8b1504c6) (w 0x141c05b80e901d6 0x8cc11e81b50a1e 0xc6c09a835f15aa 0x141400d86730de2)) (q (w 0x7c2ca802301e2 0x4fc2a08174803f 0x8c07885050036 0x1f4402f4057803e) (w 0xdbc4598a79107e 0x11cc1318289063a 0x15c3398219098e 0x7e00f80230036)))) (q (q (w 0x32f2011c5190df1 0x15e33986f10226 0x43c18940e98b2a 0x32f2075c5950346) (w 0x3ae2ca80eb15c2 0x142c65e80cd0345 0x3aa066c53d15c2 0x1b3c40f89cb153a)) (w 0x7c00d8541015a 0xeb81e2 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,93090387505635191219912739),(1,218257487716356),(2,110513872085113),(3,128658296471663),(4,128657893818477),(6,1842008533760098308),(7,1474617),(8,99516809379901),(9,139103053381722),(10,13825851550),(11,4464553466985208807474),(12,871612549930657686858421125197),(13,139102516674741),(14,1040444777110708393),(15,139102516740288),(16,120959836307546),(17,25637159032),(18,17717329929),(20,1387141674337476613),(21,3136257265096450080786),(22,3440705),(23,229254751756307),(24,11363464596172608692259),(25,61662153604879651484008610),(26,1711506404919828540),(27,123709823721665),(28,5192853996842175023676933530714271),(29,1062978717226328154),(30,63478344423896472289235456177719197700),(31,110513872085161),(32,123160269275287),(33,1139534415614902379),(35,1062978718434410586),(37,106114214838436),(38,122417759324477208761040900),(39,12544348968460132958285),(40,69822439780765996345008264),(41,1842014031989407748),(42,15906611389),(43,1139539913106481242),(44,3394610785512864522259),(45,12544348970109601751060),(46,1711436583985127484),(47,1062978716085190755),(50,13691617436),(51,139103993077880),(52,8781708638260426989659),(53,103366643761311),(54,229256563482677),(55,5111724355102468926712053778088026),(57,3858478138927955857346986421497822238285725717),(58,8302025742198798557344),(59,222656339492894),(60,117110606307492),(61,188022998605846),(62,1071986469458370723),(63,959373385405841557),(64,1067470222628659369),(65,8671010163268353695913),(66,633897239871364909556301258915),(67,1062976519142908073),(68,520009945222549895893696559319190419505156),(69,37782326334113491792052244),(70,1711436583582212125),(71,1396151622773940246),(72,1071986469458370715),(73,15237555587173748817924),(74,208922913775708),(75,115465403343971253301772376),(76,11476992165),(77,1040448625468580035),(78,170428664815654),(79,13020446739),(80,1396149973103583251),(82,8458019849992141612055585842511876),(83,4464548965035050205204),(84,1270064574820999191),(86,15033376857),(87,563016479579676728),(88,23576488659887275137712132),(89,210019607281716),(90,873787398487720084),(92,25692477869176789232009237),(94,1243022086335799314),(95,1243039678521843730),(96,106664775925909),(97,210021754863712),(98,7158151941202839290006),(99,959373384130732181),(100,9335025395928023793826),(102,1139531666299625659),(105,990909029768831157),(107,123158725075040),(108,837735508771356754),(109,37781330218940710731005972),(110,8523409190731522842793),(111,66526158192671),(112,856686849345768623773202079748),(113,4612172442925231702064),(114,954865380282023992),(115,940872212884411088938564042756),(116,1139539912636719194),(117,9335011873583329648730),(118,1062978720112107682),(119,1013424278858154180),(120,16980386005),(121,68010047220550132426768520),(122,12483231795),(123,1747438439814627332),(125,871607714227361211743317041218),(127,11364059139497638985748),(128,427409774403366899146186689352014795980804),(132,215529915269166),(133,8301994212053134778540),(134,25301614778),(135,102814874558554),(136,873801142920011931),(137,8707921669663378333786),(138,873801142919979098),(139,1071980419862765737),(140,129208120066204),(143,76473266007796855803961513),(144,15704457325),(145,1769956437951479812),(146,8117540287063193460898),(147,7646777942160528969853535636783108),(148,8781663611609196863597),(149,188186231035255650212670251012),(150,1013423728565354672),(152,123709353992385),(153,103065538245065311827673152),(156,1071986469458215077),(158,56826413149157277137829944),(160,1139532214109118621),(161,1720563080251506745),(162,8117526762517664342170),(165,15704498285),(166,138551887888505),(167,123708011520063),(169,1540279456575774751),(170,12886278201),(171,1783467236833591300),(173,1042465502581863161407658934276),(174,1823999633479925764),(175,13423345728),(178,8523301091143372709952),(183,1720485021704732793),(184,9298167925031341883513),(185,777511577262194832877031866391),(193,53882177200181),(194,1805985234970443780),(195,114856217959603480078295148),(196,8117477169039116042299),(197,237712598388891330330898038788),(198,864793391157411896),(199,25635856415),(200,69787005325048476216286045645643931652),(201,128451984121095870547787811),(202,229255355711523),(203,1053945679448416410),(207,2804202359321729925138),(214,69823768090472635128193193),(219,109964048670777),(222,1396172513696243753),(223,1860202158503927854),(225,11437445232199427571759),(226,231462231023672),(230,71032915225967506482290846),(231,95668787273890),(232,213860246470686),(233,8486331033006330159268),(234,227064856494272),(235,1071983718196125859),(237,3088449),(240,7527140876318724554900),(241,227064587747449),(242,9298217482221576454209),(243,69520023840405004087533704),(244,1153051260469387433),(246,918837140468916378),(247,217708537167902),(250,1927594522087743541),(252,626468995025164360554724679849),(254,900825486711259192),(255,11275272265),(257,309514329667067996546781446208),(258,215509513912350),(259,114855332398787750544638024),(262,32039412254177979615526942),(263,584378731457988515900660482138),(269,8781713157803845623977),(270,1071986469458518211),(271,123153422991416),(272,16040911006),(273,792374714829109685930913316909),(274,1369127825113989160),(275,1720563080050130975),(276,1787965338231652356),(277,69786640224344147372636720670341218308),(278,24483625881584896529629188),(279,1769950939722170372),(282,1805979736741134340),(283,4259921471263128747161162213866246723055353860),(284,8707709974640019710116),(289,264946674236677399775751061508),(291,1013416031648415913),(292,8781713157801966272602),(293,1342104577746755623),(294,6369414459848786694579663816376346),(295,1013427027637010588),(296,9445746396615620690010),(297,210022157516902),(301,1711436583984865309),(302,141303016202415),(303,1769961388371099652),(304,103366643802266),(305,12483231802),(306,126456656355490),(308,1058467972988379226),(309,8523368656685273522371),(311,1711496509650378811),(312,1062973220608024745),(313,1013430874988077146),(314,139103993077941),(315,8486407603546179879081),(316,15385656543386085843029),(318,8781713157802972905562),(322,864788446912544936),(325,7084090188698902478890),(330,13422755881),(331,959372836119945380),(336,61662338072317638994755647),(340,1153060608667033690),(342,1071986469458436186),(347,14093677305670188515358),(351,7017939052736485233372188291481618),(356,122608902725799),(358,1387177409069359124),(359,945889557636179067149493010498),(360,1720545490078441519),(361,13872960448710280937524),(363,60149798141751235799932432834730622980),(364,1058469622255837274),(366,92367097372725),(367,114856217869524886367338587),(370,1058458074095050908),(372,124825502044371834347601950),(373,1076487319635632289),(375,8818579613908676976776),(376,441402797167362070),(377,66526359593019),(378,123709890592858),(380,1040450275071565960),(381,1135028616360730715),(382,213862461562910),(383,855787294702895162),(384,6491148519160537985221788831162394),(386,1153052362330087625),(387,8191345267310241005658),(388,123709353992393),(389,990902981246558298),(392,1062978720179544154),(394,4787230565080937023368633322389594),(396,213861655527428),(399,225328059175747842285173432324),(400,71939794188746145781997658),(406,33551639439835496391606276),(407,8265100722256314015913),(408,139104127295657),(414,1008923428009713833),(416,210563054059573),(420,1724947384007925813),(424,7951576103738957391787728740818990),(425,58337681374402168229200029),(427,6247190151800988805078016652886020),(428,8670884051483536875610),(430,1724928690968240157),(432,1058449279075852442),(433,14228742341),(434,881511234947517659560595226660),(435,68726859194421),(436,213860581916676),(441,103366810428735940532076548),(443,8744662015630579728553),(446,1039907415326193170289894260740),(447,1531273906991308877),(448,5132034005129640782096868492714142),(449,9335065917328748519584),(452,12886466746),(457,563016480385048641),(458,15436021862),(459,1139531664554655925),(460,115465402717924725004705853),(463,1139534415615467691),(465,11806713380046312505376),(468,954869236425367636),(471,9334921801040624099485),(472,130857386434599),(473,1139516821147680944),(474,1531277205727518793),(475,129206375243866),(478,9445602264933595521193),(481,8302030243049109913775),(482,4612149942521428516896),(484,188022394495043),(488,1139534414273323177),(489,15385147557460872699908),(501,1270046982769172501),(502,12027736546106405347394),(503,563003285440045116),(507,1153060608600236200),(508,116561924366530),(509,36270652577777240387076114),(511,126034095773037046094323741),(512,8265096213702239805504),(515,828758550046359688),(516,56630755082319),(517,37782547839171858839019570),(523,14020579461491594338364),(524,563009333156814910),(526,230),(533,4362510374),(534,1139522868662984858),(535,4362510358),(538,1558304301049880653),(549,1153045212618522793),(550,76473339754233057951359136),(551,1697910392007360543),(553,129206240960602),(554,129206509461594),(556,123709890928730),(557,122608365813934),(559,139103322218586),(565,864794495098929322),(566,201765618565150),(567,16912810108),(568,1062978720179552432),(569,12080578612),(570,170161289818967998297336030377689489833988),(571,114856586948528149395120219),(574,13422755943),(578,4612172461069388365877),(581,140753461944496),(584,14228062292),(587,123709353894069),(588,15034122329),(589,25636249679),(590,30830375736082308503060484),(592,7748727318113728172134490251526210),(593,123709353795753),(594,14499703851815465615364),(595,1004421478052601992),(596,1139542113270898881),(597,113262651236539),(599,13422755912),(600,16912449656),(605,141304157438144),(607,1513254010252525640),(608,15704457322),(611,12885884992),(615,1008921229322191048),(624,983045),(629,110513871986854),(630,15033368672),(633,762597965935537946531792830500),(639,11275272232),(640,16040001635),(641,27917819963),(648,94907539839257717953232922),(650,139103993077948),(651,864790092891226173),(652,12885884991),(656,123709890469978),(664,1008922878186299481),(667,129758144553130),(669,116561655300165),(671,15704457315),(672,12886376505),(674,8389091381),(676,122059347935322),(677,9298154425229186924635),(686,22817710085),(688,122060556288090),(690,122060555894874),(692,126457259802713),(698,128655746220089),(710,1008922877246513210),(711,123710025097306),(712,123710024704090),(713,139103053652058),(714,139103053717594),(715,121510330736730),(716,139103053258842),(717,121510330343514),(718,8265136757101452034139),(719,117111478722729),(722,1013428677709832349),(724,116561118175296),(727,138553498501209),(728,8302034751047790207066),(729,112161730027669),(730,5906014213),(732,1013427024684040328),(736,25637159098),(737,1153051262482768073),(738,842272647731691668),(749,15237857384424547246162),(750,123157383282747),(752,3449175),(766,1139541563380555949),(771,126035128795223068785655858),(828,139104127639708),(829,8486475165788941131945),(837,25636429903),(844,1153052362262978765),(847,112162870960277),(853,841856053016797495743725871155),(855,37781330218940710731005988),(866,237501088940082),(896,37782326334113491792052260),(897,562985691710398505),(908,68726725247041),(915,229256563884124),(916,3449209),(918,36573400640615597048528916),(919,3547457),(920,14130620340011451170884),(925,15436415097),(929,123708548628649),(930,53881573220405),(935,3252501),(938,210022493020323),(939,3219739),(942,3350811),(943,563009333559517249),(947,233103042428978),(948,227055728476210),(949,231453774987314),(954,3186987),(960,12765583798204147130397),(962,3416373),(963,3449141),(967,1153060608600187068),(969,3449143),(970,1062976520753520798),(971,12886425663),(973,3416379),(975,3547451),(976,188022394601503),(982,3383643),(983,235302065684530),(984,3514711),(985,3252549),(987,3187015),(994,123156577591392),(1001,1648378493627318303),(1003,170428262187030),(1006,441401147497431090),(1008,3514715),(1009,3416411),(1010,229254751731762),(1012,1071985916682657967),(1018,3514721),(1021,3416421),(1022,3449189),(1024,68726725001276),(1026,3416427),(1033,68723839246356),(1034,130857655820461),(1035,3129391),(1041,121510263562434),(1042,1387144423317872681),(1046,1297089471455658007),(1048,138551351017535),(1049,11363757331797856657449),(1063,4612231013362437890104),(1064,1062978720179380399),(1065,12544200351321898524740),(1067,4612100382032457539620),(1069,1387139475112747028),(1071,140753462190253),(1073,129208120033446),(1075,68726859464764),(1079,1274547283727392786),(1081,6863004042621630111892),(1089,3088443),(1092,116559507824724),(1095,126458804101314),(1099,130857655943324),(1113,25636118587),(1115,3615931167705336840230),(1121,12987070831177367224400),(1125,1071985917353828522),(1127,1387144423384981540),(1129,1387177409069359140),(1135,170428262187046),(1137,1711436585125814331),(1149,13909408048057386967104),(1210,864794493554991161),(1217,1711436585125814325),(1220,3383607),(1221,130305551278274),(1222,227057272004687),(1229,972891882210779205),(1233,3481957),(1238,1630371791967707210),(1239,106389051204313617334280223),(1243,563010433809350718),(1249,109964048670784),(1250,1387207645035118597),(1253,3383679),(1255,3416405),(1257,3514709),(1258,210564597612600),(1260,13909335982766432149586),(1261,544757999817130445397331189810),(1262,102266125508775),(1266,9445746396615688134816),(1270,3416445),(1271,3121529),(1272,16980287681),(1273,105564391546944),(1274,12544348973408136634373),(1277,1139515171880214682),(1279,3383358),(1280,227055057387599),(1281,3088446),(1284,122608432963758),(1285,16980484252),(1289,12986944725439595683869),(1293,114856586948539145317204093),(1294,9445746396615688134849),(1296,1067481769648562348),(1300,1139540462862295221),(1302,9445602263833614033056),(1310,3383639),(1311,25636118559),(1312,16980385973),(1313,3129409),(1314,3383361),(1315,3129403),(1319,15436677241),(1327,1153060607593291933),(1328,15906726044),(1329,139103322218668),(1334,68726725025852),(1336,1693479916614393944),(1340,53882177175602),(1344,828761848849703048),(1345,905329639786094756),(1346,13423149177),(1350,129208120090800),(1352,126456723087424),(1354,3129583),(1355,1531274456747122708),(1361,129756332163183),(1368,123708011692201),(1369,93090424349583742737989661),(1370,102265856663610),(1371,130303403532450),(1373,3121262),(1378,104466155257917),(1380,53882177364027),(1382,3449173),(1384,1711489362824798267),(1389,68725651284027),(1390,8633941019887496151101),(1394,3129375),(1395,1891580569482625053),(1396,139101912670389),(1398,172627352576026),(1399,4612231013361833705528),(1400,126458065264724),(1402,130857655967946),(1403,116561655308372),(1404,1071980419862765744),(1408,25636462695),(1410,1711436585126076507),(1411,8301953673608906080437),(1412,8302034753246813757597),(1419,188022595977286),(1421,130857723322443),(1424,1711436584387518493),(1430,98967321780276),(1432,905324691983769766),(1433,1013431976714698945),(1434,209465085984824),(1435,25636487215),(1437,1067474619869798548),(1439,12544222867670566584397),(1441,188022394626118),(1458,4612172460519565443146),(1459,13624737989),(1462,1058449279075770522),(1464,918840439607877786),(1465,140754468823260),(1466,3407934),(1469,109963646017594),(1470,6577340475),(1475,11363577187812761837597),(1476,231453775011890),(1477,12483723315),(1481,1693419986855043128),(1485,13624737991),(1486,27717533882),(1488,12544200349672429494291),(1490,3121214),(1498,1153051260939149485),(1499,14647174186978827886626),(1501,1693419986855043137),(1503,1787975233433673746),(1507,123159329726664),(1509,29622077177831479294066738),(1511,126456723087417),(1515,1558296054712672282),(1518,8302025743848065999008),(1519,231455318540353),(1520,229253677752355),(1521,208915598319661),(1522,231452701007907),(1523,1040444776909365406),(1528,126458870571104),(1532,68726725025851),(1533,138554371817629),(1534,117110606332085),(1537,139104194748618),(1541,209463542431794),(1550,1396151622371262502),(1551,16980385979),(1557,25636069407),(1558,869299194237984938),(1562,66526359543864),(1563,995407680587128986),(1564,112162871140533),(1565,206716306890808),(1573,1035951067718426709),(1574,1139515171880214698),(1575,1153052362329825449),(1577,120960776315061),(1590,68726859587676),(1594,8523224523902394065032),(1596,864788446912536744),(1597,106663500832919),(1602,126455917781044),(1605,1071986468787331241),(1607,66527030845493),(1609,1711436585126027349),(1615,123709890928812),(1622,66527634825269),(1623,103915929772194),(1626,127007486189734),(1628,170428664717347),(1630,139101912670395),(1631,112163139592379),(1633,140754468700341),(1638,3440702),(1639,112163139592373),(1641,441401147698757682),(1642,8302007716803024961684),(1643,1071986467646333097),(1645,123709353722004),(1646,1878069771338784859),(1653,1540297599524495430),(1654,112163139526828),(1659,105565935427742),(1663,117110941909173),(1669,129758144225455),(1670,60153611234756722313895573175625154594),(1672,8523323606392395554974),(1678,103366241099924),(1680,11584848046354197815322),(1682,918840439003709588),(1683,116561655308377),(1685,918837140468826260),(1687,13893099706),(1690,121508182917277),(1693,14020579443897663463516),(1696,1135012671696896063),(1700,188023401259081),(1705,138553901154425),(1710,9298194964216057405525),(1713,864793395117137981),(1716,1035933479894564927),(1719,123709823819957),(1731,117110941900981),(1735,210022425952362),(1736,105564391546937),(1742,138554169589859),(1743,210022425952359),(1751,68626060489171489230713972227800547356),(1752,8633923006041897058458),(1753,120960574849205),(1758,8265096218102433816648),(1760,8744815148463807750298),(1767,123709957939393),(1768,1058458075168858268),(1769,208915598417965),(1773,1139540462862434485),(1777,1058448728917385385),(1779,9445746381770938777769),(1783,208915598680141),(1788,120960574890165),(1790,1243039682212888597),(1794,918833841128644764),(1795,1013420429225042077),(1797,103366241099933),(1818,99517682000020),(1820,239462111712264469002336358348481760792121526676840466),(1827,140752321093808)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457613 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x29208ec447057d 0x272c06140a58bde 0xb3c005811c826b 0x4766cf8d8f09b2) (w 0x47431e80a50d1d 0x2f8450080771016 0x16d426c8b1702a6 0xbdc00f841b0166)) (q (w 0x95451e88210fc6 0x207c4e586f90dea 0x6c2a080ad0d9e 0xf3415f407781e2) (w 0x1dc09a400b8016 0x150405686cf103e 0x1de075801b01e2 0x131a052c5950199))) (q (q (w 0x29426c80cd8e8a 0x7c29f801b08e6 0x1f406440a580ee 0x1d14280853d0bfa) (w 0x29407484d90ce6 0x6c23984c7003e 0x114c04d407780ee 0x1b3c03b810c8137)) (q (w 0x6c0788541015a 0x142c05b80fe814b 0x131c131831d0b2a 0x32629e801b08e6) (w 0xffc08285f306ad 0x1e6c28880c914f2 0x22cc420883f0f0e 0x13b4270801f09c6)))) (q (q (q (w 0xc741b7828901e2 0x11cc263807704c6 0x1f7200dc01b014a 0x11b4347401f850e) (w 0x29633c824880ef 0x24a064c5910029 0x280c61d409389a2 0x3ae41683a081d3)) (q (w 0x3c61d082250739 0x24ac4998cad1209 0x207c60f8b9c81ff 0x3c69386cf023b) (w 0x17b209aca410036 0x5dc21f840f1046 0x133428f80490e86 0x1acc33e83f8827f))) (q (q (w 0x1d0c110843f081e 0x1c1c28f813f0092 0x4ec4f2413f899a 0x1c1c37786eb1416) (w 0x253209dc45f099a 0x43461d8a790be2 0x307c3cb8b8b0276 0x6c520800f026a)) (q (w 0x4ee0ea881e826b 0x298c37986991979 0x1a443398707102a 0x349c09f83f682db) (w 0x1e5c50187070d9e 0x2904007801b02da 0xbbc359413f826a 0x147c69384cd0092))))) (q (q (q (q (w 0x2dca0b6c6cf0e76 0x5b20bac70708be 0x1c1c00d813f023a 0x4d4520800f0ce6) (w 0x2dcc1cf878e823b 0x19cc348865b0e0e 0x15e4081832c826b 0x7dc32380e10ab2)) (q (w 0x10d434386890202 0x3d413184e101b2 0x2edc3ac410189a2 0xc0c01880a903f6) (w 0x2745c388251a42 0x11cc007831d011e 0x1e7c3f081011482 0x1b143d787910f06))) (q (q (w 0x98c26887e50ed2 0x131c30a8c1f01ea 0x130428c801b0922 0x362018c11d0a7e) (w 0xc40038c1f09a2 0x47400d84910a7e 0x12bc34183048063 0x1ec44208d490dfe)) (q (w 0x5d426981f50ed6 0xe542f78c1f04c6 0x6c2488707026a 0x290423982870ce6) (w 0xc608e85190062 0x2102047c34b0dd9 0x14bc497409d97be 0x146437b41019256)))) (q (q (q (w 0x4d62da8858823b 0x1b3a09fc59304d1 0x290c42087290932 0x6c018816d85aa) (w 0x164c2d982b082eb 0x6661cb834b1b62 0x68e4e58ae50125 0x24ac43081ab903e)) (q (w 0x2df448b41b58036 0x2a0463a84d10332 0x23c416585410092 0x6d40af86370d9e) (w 0x24bc00d892b0a5e 0x5d449985f10062 0x4ec5dd8bf082bf 0x57c018801b15e2))) (q (q (w 0xada09dc15f1522 0x14bc1da85c9089e 0x24bc4998401086a 0x1fd440b81db1256) (w 0x209c4e787e31396 0xc400d8821103e 0xfac5eb415f8276 0xbc20ccc7e309f2)) (q (w 0x6d636782bb0572 0x245c3e482fd05ad 0xd2c22284bf0292 0x154c2e485cb0c16) (w 0x13dc1bf86ab17ae 0x1dac3f188050fea 0x20fc421835d159a 0x15040da86f91082)))))) (q (q (q (q (q (w 0x18d42f886cf0596 0x24cc20084d30a5e 0x5d4430892b125e 0xc400d813b02be) (w 0x32c2c98e048277 0xb9c68e8397055e 0x33423941498696 0x1ac67b862a819b)) (q (w 0x19240f98683189a 0x13fc31c849d0c9a 0x3d4148834b0292 0x1ec055861509c2) (w 0xc4276801b0922 0x1dac4028b4307fa 0x290c420883f0bc2 0x33400d8491098e))) (q (q (w 0x14fc26080310012 0x6c24884d10276 0x6c01884990276 0x1dac0a480f480d7) (w 0x474318884109fe 0x14fc0358395000e 0xd0408e407b8276 0x1c29f807b08e6)) (q (w 0x1242035c13b00d6 0x4ec035801b09a2 0x2f5c4d783ea80d7 0x1f8c3fa84f90eb2) (w 0x20fc4218acd02b6 0x146437c8b7d1082 0x15b426984c709c2 0x6c01884ed0922)))) (q (q (q (w 0x1ee09d806b0a7e 0x7cc1a886890c95 0x111c2228317045e 0x10d45eb855301fa) (w 0xbc0ca87f50696 0x98c23987e3100a 0x2df43a2883f1086 0x131c27085190df2)) (q (w 0x6c248856d09a6 0x1ec296803109da 0x24260853f00d6 0x6c09d84ed0922) (w 0x290c49540098062 0x24ac179891a80d7 0x1be42b6873080f7 0x273c0cc40ab89a6))) (q (q (w 0x15fc00c40cd89a6 0x8c406082b48033 0x376c2cc80a50412 0xab432d83b715d2) (w 0x2433986911806 0x16642c98dd0814b 0xec1a58a29062e 0xbcc490413b8ce6)) (q (w 0x294004813b0c5a 0xc1a0a4c0a51522 0x32f41898a090b32 0xec428807d04fa) (w 0x1a4432c83b7055a 0x1b3c08680090ce6 0x207a086c1490a82 0x5242a086cf03c6))))) (q (q (q (q (w 0xc400d8499021a 0x15942cc8064821b 0x164c089413f827e 0x2a418082008293) (w 0x8a43ac877702e6 0x1f5c0e18a130382 0x1e6c3fa872f11be 0x211426a84d70f26)) (q (w 0x2df4420883f1086 0x131c270863d0df2 0x6c248803109da 0xe542f780f50a32) (w 0x2409d8263014a 0x5ac07840a9821a 0xb9c024877d01f2 0x70406a84ff04be))) (q (q (w 0x237c3eb81bd0386 0x210442287930e5e 0x14b425786f916fa 0x131c27080a90a3e) (w 0x6c248803109da 0xe542f780f50a32 0x2409d8263014a 0x74c11c40a9821a)) (q (w 0x1664032827f0366 0x3c63398ae91bb6 0xedc378831b0311 0xb2c0aa80f10b26) (w 0x29409d82630152 0x43428c80090ce6 0x32f41b0813e814b 0x2822054c6730076)))) (q (q (q (w 0xec054842d1a16 0x19cc0a480090ce6 0xbc71c40a98012 0x233c559822315da) (w 0x1e1c3cd872f00be 0x210441f884503e6 0x98c18e86f90516 0x11cc00782870152)) (q (w 0x19cc31e8519014a 0x6c24884c70012 0x126409e405f821a 0xd2c02f80310036) (w 0x243398a290ad6 0x1aa45988a4e814b 0x120c10e811901da 0x5040d7859d0182))) (q (q (w 0xb2c0aa89750562 0x17c018801b014a 0x19cc0478a290696 0x27437c40a58012) (w 0x2943cb858d122e 0x21ba04ec0310036 0xd7427c80cd0142 0x1e4c566883f09a6)) (q (w 0xb2c15840a19082 0x126427c80a1016e 0x27ec130838d028e 0x2b343f1855501fa) (w 0x290c1a58841107e 0x1464131856d09a6 0x27426384ed0922 0x17c018801b0532))))))) (q (q (q (q (q (q (w 0x15b422782e8813b 0x1ac06184d30c5a 0x1ae367881f1396 0x3c050c63d0932) (w 0x140458d8552814b 0x20fc3a280a98fc6 0x11cc521856d09a6 0x29426384ed0922)) (q (w 0x2ac3018b7c814b 0x1ec26982d5125e 0x40203dc0a105ee 0xdec050807b05aa) (w 0x2df4054883e80f7 0x12442b688b309a6 0x27403d84c709da 0x19cc018801b014a))) (q (q (w 0x832004c05f0012 0x154c40b868b0796 0xba43fa801909ee 0x113c4e787e31396) (w 0x134c410881f104e 0x65a00dc56d0033 0x23c5058d35026e 0x3ba018ccc30696)) (q (w 0x41c2ac405f87fa 0x23e268890880f7 0x19e4032820b0629 0x15c00485990b26) (w 0x27629a843e80af 0x1c243488673189d 0x67402540a18012 0x22dc4d181b90c26)))) (q (q (q (w 0x4c52f40a58ece 0x4e154867f1416 0x47a054c9f10011 0x185434280d90662) (w 0x134400480670982 0x21c0fc40ab8922 0x134400480d90662 0x2ae05583950922)) (q (w 0x2ac3418331189d 0x112a055c0090e12 0x2ac076c1810706 0x1c24033853f0152) (w 0xf4452740ab8012 0x24384801281e3 0x3e631680aa8027 0x3f6004870903d1))) (q (q (w 0x30ec490801b00ad 0x149431e895d186a 0x28400489f11296 0x28400780f901e2) (w 0x15e055800904ea 0x56450580fd0701 0x28b41de83af0766 0xa0c384835505c2)) (q (w 0x3f406b40a18012 0x3c605580090662 0x5a07ccc351245 0x15c26c80f90be2) (w 0x2ac05680131716 0x6fa00bc0a1001e 0x207c40b80cd0eae 0x30ec22789d51042))))) (q (q (q (q (w 0xea407880578ada 0x4c00b82f713e2 0x2405680a1001e 0x1c2407640178156) (w 0x15a00bc0170012 0x1774481891b05ba 0x1f1202bc0ad002e 0x111c05840a1802e)) (q (w 0x154c22781950146 0x15b426980a717ae 0x1a1c40b88210fc6 0x1b3c40f89cb0dea) (w 0x3c09a80171112 0x28c00d894c8147 0xd1428a800f0d9e 0x284056800900ae))) (q (q (w 0x6e00489f10026 0xfb41f5875d0f75 0x1554222801f0f42 0x1ec43f084f90aa6) (w 0x2f2c3d783e313a6 0xa1c2b684d30c72 0x11cc00b84ff0c62 0x13b400982f70922)) (q (w 0x7e00d84c10a7e 0xc9c1928ba10055 0x22dc11589d30376 0x134c5e587af0ed6) (w 0x4c1bd82870ada 0x130429f801f04c6 0x5c27f84e1001e 0x6c248847309da)))) (q (q (q (w 0x126400d800900ce 0x1c24018401b8152 0x2b2200fc00904ea 0x23f447a88ef0be2) (w 0x9d400980170c6e 0xc6004801b003e 0xfec0cf81bb0325 0x155422381050206)) (q (w 0x10d43c080e10aa6 0x1d9c34486870fce 0x3d413180d90ed6 0x4c00f856d09a6) (w 0x5c27f84e10036 0x1304018849109da 0x2403380310a7e 0x4e00489f10062))) (q (q (w 0x113453184a91769 0x6043858037099a 0xefa00dc5430012 0x7e255801502f2) (w 0x18dc31a801b11e5 0x12ba00dc013002e 0x4c0218639006e 0x130400b84ff0012)) (q (w 0xfdc39d401b8036 0x6c0048067002e 0x2600480130e16 0xaa009c98d0079) (w 0x94406440178b16 0x19417a817f1612 0x2be434c885f04f6 0x6e3898691099a)))))) (q (q (q (q (q (w 0x2f8c0578373191d 0x207c4f68a3d011a 0xae09a86cf1042 0x1b448d83a91111) (w 0x240a640319042 0x24146e9803c8087 0x89c483856b006e 0x28f44c68635012a)) (q (w 0x208440f89ed1396 0x2448a891110b2 0x15e00786ce807b 0x149402b808f0079) (w 0x19e004846e807b 0x2401e8d9d191d 0x15ac01b89f2811b 0x208419989ed012a))) (q (q (w 0x2860a586cf15de 0x74577833301fd 0x52c05087430822 0x28e17682468143) (w 0x2bbc18d833301fe 0xf40508a850296 0xf6292800f011a 0x216404782270125)) (q (w 0x15c40f8a3d1396 0x2bd41fc40578a4a 0x1d0c21f840f06c6 0x1334033808d8092) (w 0x53401e86910a86 0x3c015403d8012 0xae292803d00ae 0xea401ec02d1255)))) (q (q (q (w 0x1ca4036891b1112 0x242400786cf1042 0x15e004802b12a2 0x16a4047c33314d9) (w 0x23d402482f9003a 0x147c4a8814b0c6e 0x2222050c0091a4e 0x13340508691011a)) (q (w 0x147c01589091a4e 0x17c3ee402b80ae 0x1d9c4d1861307ba 0x134427f81a7050e) (w 0x742634057899a 0x15c02482f90e8a 0x98a00ec4d10a86 0x1bc1508cbf014a))) (q (q (w 0xa0c1768ab10896 0x131c2bb87130302 0x13fc14387451796 0x12c400e853b052a) (w 0x48424884d108e6 0x3c004802b0a7e 0x334c4cd8bca803b 0x1cc54b405789a2)) (q (w 0x273c3f1806d009e 0xec458b405f89a2 0x17c3b987db03be 0x1ccc3e3875b004a) (w 0x17cc18c800d046a 0x152c08d80570bea 0x1a642b5805904da 0x1c4c01b801b15f2))))) (q (q (q (q (w 0x150c20d86910c7a 0x240d38287099a 0x146438184c6801b 0x124425884e1001a) (w 0x1a44046400d8012 0x13fa012c4cd0a86 0x11cc012800f001a 0x218a006c01d0056)) (q (w 0xb0421481b907fa 0x11403687910f7a 0x12ac02884b904c6 0x1a6409682a10d76) (w 0xa0c1768ab10896 0x1a4425887130302 0x960048473050e 0x17cc0d4804f0171))) (q (q (w 0x1d143578acd17ca 0x146426380db199a 0xa1c14a84ff004a 0x34257853b001e) (w 0x134423984b1003a 0x36004802b0922 0x69c00ec4f30c25 0x1b8c18d844b09fe)) (q (w 0x1e0c38980370ad6 0x1da426387f9105e 0x12c4090853f0e8a 0x72012c009050e) (w 0x763b487f90f06 0x20cc1bd87870321 0x12ac61b40458652 0x98c5b681cf196a)))) (q (q (q (w 0x15409b801d008a 0x15ac13d854b0cc6 0x6c57c86990d66 0x12c42708713006e) (w 0x1a4414384cd0922 0x6e00484ff034e 0x6c2d485190e05 0x12bc26884b109fe)) (q (w 0x23400484910a46 0x133400780250d22 0x3428f8523095e 0xac248847309a2) (w 0x354a00dcc85001b 0x346a9401d8012 0xb2455840258012 0xb746e7874309d6))) (q (q (w 0x1cbc1d1402b8a82 0x20a435b833302d6 0x1b3c24789310bca 0x14941fc81171046) (w 0x10fc17784a7081a 0x18b402487430cf6 0x133400680250e76 0x293c00d802b0a86)) (q (w 0x298401d401b801a 0x6c5784025821e 0x2ec045401b801a 0x11ca015c33b0b16) (w 0x81201dc01b050e 0x89c0278123102e 0x1f943b487db0f9e 0x2e2426884091082)))))))) (q (q (q (q (q (q (q (w 0xac1ca85ef09c2 0x124423980090962 0xa0c1768376808b 0x6c0068044809f) (w 0x13a437140458076 0x268c3b488350c26 0xa8c3c487830f0e 0x11433883390352)) (q (w 0x124423984b10076 0x3400d83950bde 0x5c27c40458012 0x5e3fe8acd0c26) (w 0x9c2022c00f0089 0x18c427f8051809e 0x6c006839500ab 0x13c4273840a80b3))) (q (q (w 0x1e0c272876880bf 0x145c02f82a50116 0x2423984b1098e 0x17bc248803b00b2) (w 0x34022801b072a 0x6c006839508fa 0x23ec48a400d801e 0x24345c983930012)) (q (w 0x23e200dc009122a 0xa1c00d403b909e 0x6ac367401b801a 0x1b3c4108785138a) (w 0x1a44190401b8036 0x3424c801a808b 0x242401886ce8037 0x1ca401e800912a2)))) (q (q (q (w 0x3424c801b0d9e 0x2204049401b801e 0xc600489cb15ca 0x1fc441f80890df1) (w 0x13440998607167e 0x12c4276858109c2 0x1c0419c8009050e 0x16040d382870056)) (q (w 0x241c884b109da 0xf602780868057 0xae239802b09fe 0x674657885705fd) (w 0x2a0c0f381c704ca 0x12427582ed04ee 0x11cc31884ff0506 0xe5425884ed0b02))) (q (q (w 0x124424c80090056 0x80a015c01b001a 0x12c4276858109a2 0x14b429d83910012) (w 0x13b4248802b095e 0x12c2015c00d0036 0x13e00484ed07de 0x12c428b8491098e)) (q (w 0xac004801b001a 0x49c367400d801e 0x1d417581168037 0x18d401e89068057) (w 0x111c0018c1c80b3 0xe32586490496 0xb4a02fc53501b9 0x17c05988410e52))))) (q (q (q (q (w 0x3402c8635120e 0x133404e4059965a 0x13345da8c9e80df 0x23e2039c713006e) (w 0x215403980ad0036 0x18dc54286010cde 0x34004866308de 0x18040c188f08037)) (q (w 0x6e02c801b0c6e 0x20bc57c89cb1529 0x15ac64f86dd0502 0x71441a4075806e) (w 0x23c2043c8f9160a 0x260c41789cb1486 0x21c03a808991e2 0x6c0338637150a))) (q (q (w 0xb3a00dc059001a 0xf44a2400b8016 0x2400d80758c6a 0x272c41886f8810f) (w 0x192045c81f0012 0x10bc1fa80d50b72 0x147c02481ad00de 0x1b3c31a89450b5e)) (q (w 0x3404389370116 0x1be004801b00b2 0x198c0a586911915 0x89c40b8076810f) (w 0x272c26c86f51402 0x29844a04077947a 0x1a0c17e817f1916 0x125425586f50782)))) (q (q (q (w 0x3dc1688ae5040a 0xac43282070246 0x1b7c2b5857b0636 0xa0c38980870dba) (w 0x272c31a825b001a 0x27b45f1881f1312 0x198c04b408b9042 0x20844f68b050ae2)) (q (w 0x209c3fa881f1396 0x23401e893c811b 0x22c31a8283015a 0x22e03780590036) (w 0x136404f849f00f5 0x17043aa87d30d1e 0x202c3ad86f5102e 0x52c337815d030a))) (q (q (w 0x59403b407b8c2a 0x14d4135807b1306 0x96c4e58615099a 0xb4494407b97c6) (w 0x9c1668860805b 0xcb2046c66500f6 0x136437a86f902a6 0x21840b2857b00f6)) (q (w 0x272c04689830dba 0xb45f1825b147a 0x1e144f6800d0c6a 0x30a016c06d0fc6) (w 0x196203dc0ad1186 0x12e403d408d978e 0x11dc33186910d66 0x22c01684bb05be)))))) (q (q (q (q (q (w 0x1ca44f689cb0fea 0x164410881f104e 0xb6004806f0036 0x1c4c36f831b0895) (w 0x272c0a786f88117 0x22e043808b105e 0x1b3c037801b015a 0xa345df4093805a)) (q (w 0xa415182ab02ae 0x2914417878304b6 0x138c338866f0c1a 0x1b3c0b28333001a) (w 0x16401680930036 0x1640b2808f00de 0xb4367806f0036 0x18043a2401b8126))) (q (q (w 0x24a426c833314da 0x18d403780590036 0xdc542401b8126 0xa600d800d08b2) (w 0x52c34883211569 0xf2407d402d8cc6 0x11e40c581570f66 0xda43f2406f825e)) (q (w 0x24e0d086050536 0x184c35f85f30941 0x37bc07b87b70126 0x18dc42a88f900de) (w 0x207c51e89cb0ff6 0x4bc5f188270fea 0x20844f686df0dba 0x25e31a80ad0d9e)))) (q (q (q (w 0x342718067005a 0x177400d80590c2a 0x1140a540298052 0xac0a6402d8cc6) (w 0x22c004800d08b2 0xa400480748057 0x11c401e84ce808b 0x198c0a58a8d0622)) (q (w 0xf406b40758506 0xb4411b403d8056 0xcec01e8def15ca 0x1fd45f180750dbe) (w 0x209c4f689cb1312 0x1b3c09a8821103e 0x1140158391015a 0xa6014801b00b2))) (q (q (w 0x214403e80c9060d 0xae3488311055a 0xc1435b825d18f1 0xf6348865b099a) (w 0x116331814b150a 0x19c02286370111 0x95c142404580b2 0x1a4432d885f0d6a)) (q (w 0x226331814b00eb 0x11425d8067012e 0x6c02c861509c6 0x1160048029001a) (w 0x114006805f0299 0x240b8408b8012 0x5ba045c0290116 0x52c36f882f1396))))) (q (q (q (q (w 0x15845b389da812f 0x4a400a409d88b2 0x2742c8858f1002 0x25c34887971716) (w 0x3402c8d6300be 0x17e02f800c812f 0x23c04ec52b1251 0x1fa2047c14b03fa)) (q (w 0x11545cd801517ce 0x23c0158a610616 0x25c139822100be 0xae006805908b2) (w 0x17c4309809301ed 0x24bc499806f1bde 0x2bbc4c1833b10c2 0x28f43fd814b012a))) (q (q (w 0x2f8c41387f5103e 0x2b4367882113da 0x31c02080b480bf 0x24403e859b0aca) (w 0x26c34885c304fa 0x43c18d8dc08083 0x2984577859b0616 0x170402f80410cc6)) (q (w 0x2b4367881f1396 0x1aca020c4e30836 0x2b40fe405f811a 0x22c01584bb0082) (w 0xa400d8059001a 0x33aa00dc009008a 0x2e37c84d90016 0x1aec11081790071)))) (q (q (q (w 0x1cc64f82410476 0xa629a84cd006e 0x3432015c01b0e75 0xe607b82430eea) (w 0x106004801b1aa5 0xac00d8051149d 0x112c0988cbe8057 0x183446940458e26)) (q (w 0x24c44f689830f0a 0x94a028c01b121e 0xac0208051107e 0x36ba015c62d0036) (w 0x14651e89cb044e 0x3dc028800106d1 0x2b9c6f78be3102e 0x1ca44f687851396))) (q (q (w 0x2b43678821103e 0x138c487887512ba 0x104015801b001a 0x165c33a81128003) (w 0x631680008037 0xae00d802516e1 0x9401583590041 0x14633884a48083)) (q (w 0x249a02cc9cb0212 0x24340406f8012 0x1f6004896280e7 0x24da045c00912a1) (w 0x24258408d8012 0x25e00484ba811f 0x350204dc00917f5 0x246ae40a18012))))))) (q (q (q (q (q (q (w 0x29e0048d9c814b 0xd2054c0090b5d 0x240f240358012 0x2600482fa8157) (w 0x1eb417481510aa9 0x1fbc0c785cc815f 0x205c1168059040a 0x15c433786710d16)) (q (w 0x186446f405180a2 0x166036879106ce 0x2c617e8b3703a1 0x63c01583c500a1) (w 0x3dc345881703a2 0x102028c66f0ce2 0x10636e8b050ad6 0xac2b884d90909))) (q (q (w 0x20bc4e586f906d6 0x151404740b38082 0xdac56240b588e6 0x20fc41b86f90dc2) (w 0x11042a987e30fc2 0x15c426c80910cb2 0x198c090802d0d22 0x13640574091811e)) (q (w 0x1be41b5802b0ae2 0x18f4020882f1396 0x10602c808e8057 0xcec2c382870e01) (w 0x14637c836b00a2 0xa1c3f28dfd054d 0x2c840c2875100b3 0x210441f878713da)))) (q (q (q (w 0x19c4337860d00a2 0x23c27084e30166 0x10413185ef09da 0x24c3da83648083) (w 0x2f8c4d680f700a6 0x1ff44f68805006a 0x210441f85850b0e 0x13040038b0118da)) (q (w 0x17bc31780410242 0x23c27084e3072a 0x2b94073400789da 0x24401584c109c2) (w 0x185405a826308e6 0x1bd4006808f09da 0xa8c19d8dfc8083 0x1d3411481a110b6))) (q (q (w 0x2c40f784db09ba 0x1e1c1438ae50ed6 0x1bd43438041106a 0x130427084e3102e) (w 0x98c048802b0a7e 0x11cc0038615016a 0x4006808f09da 0x1d4404980588083)) (q (w 0x37bc590818501ee 0x1e1c4f6803517c6 0x14fc0208841107e 0x98c048802b0982) (w 0x138c0038615016a 0x11cc04784e1001a 0x17a003c00109da 0xa3405f402b8d22))))) (q (q (q (q (w 0x18343a882a30556 0x37bc59086df030a 0x20fc3c389ed17c6 0x138427180231082) (w 0x23c28b84ed08e6 0x1e0038001001a 0x4c46f3869f19a9 0x6e406a804b0a72)) (q (w 0xdec3c882c10586 0xa1c141808f00da 0x42398007001a 0x1060368502806b) (w 0x2dc348881519b5 0x12ba025c08f1026 0xe54003862f00aa 0xd2437b40518002))) (q (q (w 0x10ac35786190c1a 0xa1c02884c70a32 0x41ca8473011e 0x13fc014829480a3) (w 0x1c4c01a40298e26 0x1141314035800e 0x40068029006a 0x4844004029800e)) (q (w 0x10413185190096 0xa428b808f098e 0x1c239808f001a 0x1242000c0510002) (w 0x72c2034007809e 0xa659a86e0801b 0x201ac52b1231 0xb6400a4001801e)))) (q (q (q (w 0x27d4434400f84e6 0x1b742bb89488083 0x1dd41264045960a 0x15ec2be80f7063e) (w 0x13e14c80008097 0x13c02e812b00b5 0x429a812480a3 0x30d4002856880a7)) (q (w 0x156000862d1242 0x252a02cc59f0001 0x1cec527805901d2 0x15602a862d1ad2) (w 0x11202cc55d10d1 0x2022c82113da 0x2b40c6405b800a 0x114367405d80b6))) (q (q (w 0x17e2bb8888808b 0x246c51f8dd30025 0x11d2036c9cb122e 0x24ac61584d1102e) (w 0x27b403688e30656 0x273c02c881f1396 0x2bbc09786cf1042 0x66c104810a80db)) (q (w 0x40e481af0612 0x38d459d84708123 0x244029807f193e 0x4266853504d6) (w 0x24e25180008123 0x2be1108cd70029 0x2ce00084a300b9 0x14d42d28a610079)))))) (q (q (q (q (q (w 0x11646b740b58002 0x336a05dc0010173 0x2fe00080cf1c6a 0x514063c31b1001) (w 0x34c2f2806502c2 0x40bb8535193e 0x6c40638078819b 0x26da029c00100a6)) (q (w 0x88406680530ad6 0x133405f86b70d06 0x2d40a5879700a7 0x15402e805b0166) (w 0x8fc1208078818f 0x31c04d8001049e 0x17402a80b3016a 0x304079407980b6))) (q (q (w 0x31d417c840f015e 0x150c17380490e86 0x15404dc001099a 0x381c53040af80ba) (w 0x2ce00080af00ba 0x2a0421f848f00e5 0x13342a182e70092 0x2bc05980738002)) (q (w 0xff407240af80ba 0x964136862b01c6 0x163c11080150d6e 0x149448d40158b22) (w 0x1adc13680e30167 0x542f281770442 0x1b7200ac0550b52 0x208456e89ed00da)))) (q (q (q (w 0x34ea036c6cf15de 0x1b2060c05f174a 0x2a8c4db406d8296 0x2cc2b580e304da) (w 0x52c03685a9002a 0x13342a180c10f2e 0x2bc01e80790f2e 0x5602a805d00b6)) (q (w 0x2ce2d48bf90165 0x2adc059801115dd 0x163c2f686ad039a 0x1542d885210b22) (w 0x32c0be86630712 0x1b72008c00114c2 0x1e5c008805f174a 0x2cc03640118cc6))) (q (q (w 0x542a180110cc6 0x133402d8079015e 0x165c107401180ba 0x20410d401580c6) (w 0x1fa02ec0010d22 0x26469280d105ca 0x400a865b055a 0x18e348821a802b)) (q (w 0x18c5308e0b0001 0x1b61418a8d199e 0x2a14000801100aa 0x21cc4ee40798022) (w 0x75c431807f0396 0x196432d82ad1736 0x218a03fc0010d22 0x262c46583d513ba))))) (q (q (q (q (w 0x19dc068859b0a1e 0x4348807f14c2 0x1fc693818c80ff 0x2a1403c80550022) (w 0x2b44629407f8022 0x1b3c28f809d006a 0x1e5c4ff882f103e 0x1e400080358022)) (q (w 0x1b3c03b881e80f3 0x15430a80791a4e 0x1e603f863d0022 0x52c36f831b19fd) (w 0x2b203fc00100f2 0x1fa04cc001092e 0x203fc099166a 0x18d46de409999fe))) (q (q (w 0x27b404a8247013b 0x1b3c57788210636 0x1e40a580111a4e 0x2a1400082e100fe) (w 0x2e4056407f8022 0xc8c4e140af8002 0x1fc01a40b396f6 0x2cc36f40358002)) (q (w 0x1b3a059c14b13da 0xd405988211a4e 0x4603c801100fe 0xd6008805b0085) (w 0x15b436789d90031 0x207a00cc4d30a5e 0x2a461a40318062 0x4403780bb00f3)))) (q (q (q (w 0x22c4418c3a80ff 0x1fe008806f00fe 0x29e405380910169 0x1bc02a8079051e) (w 0x1fc00880350142 0x154074808a80ab 0x10c00880350142 0x1452740118022)) (q (w 0x163c06440358002 0x1be5e7801080ab 0x1ba03cc2d50119 0x145424035806a) (w 0x1be0628000800b 0x424484871b65 0x5ec697835280ff 0x33c03f81e1099e))) (q (q (w 0x2aec36f407f8002 0x52c0008cff0636 0x17403f86b70d06 0x16c02182830102) (w 0x202ec001006a 0x291c5bd406d80da 0x25203fc82f1396 0x1b4021807f013a)) (q (w 0x17601a805b00ba 0x391c11081671665 0x91c66784cb0916 0x438982831562) (w 0x44165805d00db 0x160008005006a 0x61c50d86630a6d 0x170410a883f13da))))))))) (q (q (q (q (q (q (q (w 0x1240068c751502 0x364403c82cb067a 0xd40db80010022 0x1ca02ec011000a) (w 0x4703809b14c2 0x1746c881b700e7 0x160088005006a 0x20bc56680410345)) (q (w 0xea401686dd106a 0x293c06b809d0a62 0xfc6c382e3048e 0x460008005067e) (w 0x176c331882f1925 0x134c002833f00c6 0x176c417402d8002 0x44269802d012a))) (q (q (w 0xfc1d4809d149e 0xcfc17182471b0e 0xfc0218001000a 0x16c54240118002) (w 0x1a0c43340118022 0x19d408986b30ad6 0xc6c61c84c9000a 0x292016c001000a)) (q (w 0x19d402340358c5a 0xfe1098b6d1872 0x44197816d1255 0x1bc13e40418002) (w 0x58c32b84530caa 0xc4c504838d0a92 0x94016831704c2 0x14012803f000a)))) (q (q (q (w 0x1ca4538402d8002 0xd601a8095106a 0x20bc56680590345 0x11ac18d8417106a) (w 0xd40068c75042e 0x1424c8041005a 0x2a04008832f012e 0x3600082e70092)) (q (w 0x6c0a581b715dd 0x2ff4057831b1872 0x41738011000a 0x208433187268037) (w 0x27452786cf0056 0xb62988097036e 0x27436789ef0129 0x6c298802d036e))) (q (q (w 0x2bc2006c011001a 0x403984a30a4a 0xd8c44785608037 0x2a0421f83d505ea) (w 0x1cc2a184cd0e86 0x3425182e70092 0xedc0f6402d8002 0xbd4007c021001e)) (q (w 0x860008de3004a 0x2504572898d0161 0x162407b86351396 0x27b402c809515ee) (w 0x207c19b8335139e 0x349c3678aef1042 0x128c00889c3036e 0x400280210296))))) (q (q (q (q (w 0x2e4a006c00d005a 0xcbc04580790062 0x10c000807d0022 0x10c039801c8043) (w 0x36006801d8042 0xd416a863d00d5 0x863168c4b1262 0x9e43ed883f0285)) (q (w 0xb631e80ad00d6 0xc61e9883f1485 0xb201ac871125e 0x111c167402d8d22) (w 0x2d942ba87db107e 0xb40a5804519ba 0x18b401080ad006a 0xcbc20d804109a6))) (q (q (w 0x8600680010022 0x6dc06b85710051 0x445fe80ad0636 0x213a014c00105ce) (w 0x6dc06b8af70032 0x8400680110052 0x273c4108a708033 0x2bc400d857710a6)) (q (w 0xf7403984a30022 0x13342a18049087e 0x6e00c800d0002 0x8600084a31a4d) (w 0x1cb4410802707a5 0x134c2bb80210d9e 0x128c0088af7036e 0x3400c801b0002)))) (q (q (q (w 0x4542e2400d803a 0xfc40328d2b0362 0x37e4286859b0b2e 0x6600080cf0a7a) (w 0x22431b803b11e9 0x1400c8d910e76 0x6e0088097001a 0x95424d800b0185)) (q (w 0x28f43fa86f500f6 0x207c41387e31396 0x2b410f86cf1042 0x1417b873b0c2a) (w 0x6c0088d910836 0x2e0068a85001a 0x2222007c025001d 0xf40a5401b8a4a))) (q (q (w 0x6400d401d8cc6 0x2010c00d000a 0x37c009400f801e 0x18dc47888fd1ba6) (w 0x3c44489cb1b22 0x207c4f680050ad6 0x1b3c41089cf00b2 0xf2009c0111b22)) (q (w 0x4c36e80950cc6 0x27b400280190e76 0x446c886cf1042 0x4e005800d0042) (w 0x5a2010cd6f0001 0x14c0888c7b06d6 0x52c11085df0baa 0xf435b86bd0362)))))) (q (q (q (q (q (w 0x327c2d08b3b1a56 0x1405f826b0042 0x4400584cd0a86 0x1cec00080cf001a) (w 0x6c59a4005801a 0x1cec02f801d0dba 0x4c00280111b22 0x34542800b001a)) (q (w 0x3a002c00d00ce 0xb8c000400b85ea 0x3e1738000801b 0x2008c33f0001) (w 0x13c05e4013868e 0x9e15880008037 0x2014c0cf0001 0x33b4000402d97fa))) (q (q (w 0xee6c38000806b 0x201ecb070001 0xcbc00040338066 0x10614b8000807f) (w 0xdf2021cc2d0001 0x125c0004045809e 0x60418000808f 0x10e1c282110085)) (q (w 0x2a024c08500d1 0x2c009802506c2 0x4e51f82fc8017 0x1382012c005011d) (w 0x184019404f800a 0x12d42568049112e 0x28746e7801f0012 0x13340088713001a)))) (q (q (q (w 0x162c09140338086 0x10e012804f0b12 0x860108815193d 0xa4400831b004d) (w 0x3401d826306f6 0x9420e80010242 0x1a4400a4001800a 0x1420e86630242)) (q (w 0x200418d8098802b 0xec131837b002a 0x5600280250002 0xc6c34881390081) (w 0x337437080950cc6 0x15c4523883f13da 0x13b420e8001002a 0x9401d8263008e))) (q (q (w 0xac0904001800a 0x146418d88010cc6 0x107401f8097005a 0x94002800f0002) (w 0x224400400f8126 0xdbc1918097083a 0x3c00084c704c6 0xa5200ac025000a)) (q (w 0x5400784ff0032 0x1d40904015800a 0x542b887190cc6 0x131c20e84ed012e) (w 0x94002800f0002 0x19c43cd804a802b 0x17c42f985f5107e 0x29e45218adb17f2))))) (q (q (q (q (w 0x98c191836f01ea 0x5405d8001098e 0x660028025009e 0x5420e86910041) (w 0x1c417e40218032 0x55c07b80390006 0x29e42be857b0526 0x1304090853f012a)) (q (w 0x374c026877b0042 0x1e4c4f688051972 0x5545218841107e 0x2ec00c82f70a32) (w 0x131c00784ff002a 0x14012804f0002 0x291c303883e8003 0x13442c0826301ea))) (q (q (w 0x9a001c005004a 0x2a5c05b80030022 0x3424c84d10266 0x124427685810722) (w 0x3e00280250002 0x373c01b83c300a9 0x13fc14a800d099a 0x3c20e800d00da)) (q (w 0x12641cc4015800a 0x12442768581000e 0x20dc3fa8025000a 0x160404a882f1396) (w 0x5426380ab0922 0x9400284ed0002 0x2c5fc8262800f 0x660028025098e)))) (q (q (q (w 0x98c07a8c0b04dd 0x8600280250a7e 0x1428c89ff0ff1 0x131c009811c804f) (w 0x3ac1634013800a 0x210442287930e5e 0x10c07b87610026 0x184c0ec81a503ba)) (q (w 0x12442c4858b004e 0x940278519098e 0x131c38c8027800a 0x14012853f0982) (w 0xa427787188053 0x140128491098e 0x67c688809e8053 0x14011402b833a))) (q (q (w 0x6546e980168047 0x210441f89ed005e 0x1044207802b0046 0x9cc1ee83e301de) (w 0x16242c5802709ea 0x13442e384c70ad6 0x133420e80010922 0x14012815509fe)) (q (w 0x8e38c8024802f 0x14fc0108029002e 0x740aa80190982 0x131c20e807309fe) (w 0x134400385c7002a 0x9400280010922 0x663318bf8802f 0x2b34017801b09f5))))))) (q (q (q (q (w 0x1d3c0098841107e 0x1244268815701ee 0x6a010c005009e 0x13ec14980130e9a) (w 0x20bc566876b1396 0x162c0108dd3106a 0x48429f80230b12 0x124426884c70982)) (q (w 0x2dd2009c005004a 0xc8c07a83030f36 0x9400284c704c6 0x7cc00c865a8037) (w 0x1a4400582630036 0x14ec29185190026 0x124420e8017095e 0x1c00a84c70002))) (q (q (w 0x142003c005004a 0xc03b82f7105e 0x13b40228acd0932 0x15dc269841d0c2a) (w 0x19940008491000e 0x94027866f0ce2 0x21c0ff4003800a 0xc3898305095e)) (q (w 0x48434886630722 0xe0028025083a 0x1b8c18d80a303fd 0xf2005cacd106a) (w 0x1a44019869908b6 0x373c0368713000e 0x147c0c08bdd0786 0x124429184af099a)))) (q (q (q (w 0x420e800d001e 0x4406c4013800a 0xc140b38683077e 0x4c29f8a210f2a) (w 0x12bc5ee8dcf0012 0x147c291800d0302 0x124400384d3083a 0x1400787130002)) (q (w 0x19dc34c80348027 0x1c4c20e8691060a 0x4400f4015801e 0x15c51080f50b86) (w 0xdc2a180090786 0x42488577001a 0x107400380130e26 0x5429f800f099a))) (q (q (w 0x214a004c025000a 0x24257853b0016 0x424880070aee 0x14009800f0006) (w 0x4843af4003804a 0x400384ed0156 0x940028003098e 0x12bc039801c8013)) (q (w 0x124428c85230832 0x10740048003000e 0x2600280250002 0x1c00080310921) (w 0x13c0048003098e 0x5004a 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H4_R1_H2_R1_H3_R1_H2_R1.H2 := by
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
  have Z11 := (m.upC 0 0 [2, 32] (by decide))
  have Z15 := (m.upC 0 0 [8, 16] (by decide))
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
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
  have Z141 := (m.sepC 3 (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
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
  have Z292 := (m.upC 6 0 [2, 14] (by decide))
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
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
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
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
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z561 := (m.upC 11 1 [10, 3, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z775 := (m.upC 15 1 [14, 31, 47] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z781 := (m.upC 15 1 [13, 31, 47] (by decide))
  have Z784 := (m.upC 15 1 [11, 31, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z802 := (m.upC 16 0 [17, 0, 48] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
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
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z909 := (m.upC 18 0 [16, 22, 26] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1017 := (m.upC 20 0 [22, 16, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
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
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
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
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1281 := (m.upC 25 0 [27, 29, 9] (by decide))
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
  have Z1323 := (m.upC 26 0 [27, 24, 30] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1330 := (m.upC 26 0 [27, 18, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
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
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1434 := (m.upC 28 0 [29, 24, 12] (by decide))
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
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1529 := (m.lowC 29 1 [28, 31, 25, 21, 61] (by decide))
  have Z1530 := (m.lowC 29 1 [28, 31, 25, 13, 61] (by decide))
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1627 := (m.upC 31 1 [29, 23, 15] (by decide))
  have Z1628 := (m.upC 31 1 [29, 23, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1638 := (m.lowC 31 1 [30, 27, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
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
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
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
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1813 := (m.upC 35 0 [33, 43, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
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
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1876 := (m.lowC 36 0 [37, 38, 44, 52, 4] (by decide))
  have Z1879 := (m.upC 36 1 [37, 38, 32] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1903 := (m.lowC 36 1 [37, 32, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1909 := (m.upC 37 0 [36, 39, 5] (by decide))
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
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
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
  have Z2118 := (m.upC 41 0 [40, 43, 45] (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2122 := (m.upC 41 0 [40, 45, 33] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2132 := (m.upC 41 0 [43, 33, 9] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2174 := (m.upC 42 0 [43, 40, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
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
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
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
  have Z2276 := (m.sepC 44 (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2294 := (m.upC 44 0 [40, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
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
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
  have Z2481 := (m.upC 47 1 [39, 63, 15] (by decide))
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
  have Z2542 := (m.upC 49 0 [48, 51, 53] (by decide))
  have Z2544 := (m.upC 49 0 [48, 51, 33] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2601 := (m.upC 50 0 [51, 54, 18] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2607 := (m.upC 50 0 [48, 54, 18] (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2613 := (m.upC 50 0 [54, 34, 18] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2649 := (m.upC 51 0 [50, 49, 59] (by decide))
  have Z2650 := (m.upC 51 0 [50, 49, 35] (by decide))
  have Z2651 := (m.upC 51 0 [50, 49, 19] (by decide))
  have Z2657 := (m.upC 51 0 [50, 35, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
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
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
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
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2836 := (m.upC 54 1 [55, 52, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2887 := (m.upC 55 1 [54, 53, 63] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2894 := (m.upC 55 1 [54, 63, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
  have Z2900 := (m.upC 55 1 [53, 63, 23] (by decide))
  have Z2901 := (m.upC 55 1 [53, 39, 23] (by decide))
  have Z2905 := (m.upC 55 1 [63, 39, 23] (by decide))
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
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3072 := (m.upC 59 0 [51, 43, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3178 := (m.upC 61 0 [53, 45, 29] (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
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
  have Z3351 := (m.bitC 3 0 (by decide))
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
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3418 := (m.bitC 9 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3449 := (m.bitC 12 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3479 := (m.bitC 16 1 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3483 := (m.bitC 16 3 (by decide))
  have Z3486 := (m.bitC 16 5 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3548 := (m.bitC 23 3 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3623 := (m.bitC 32 1 (by decide))
  have Z3625 := (m.bitC 32 2 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3690 := (m.bitC 39 1 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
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
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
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
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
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
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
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
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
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
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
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
  have u120 := posOk (f:=f) (i:=120) ((cell (p:=z) (x:=55) (s:=1) (by decide) (by decide)).mpr h120)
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
  have u56 := (R u120 Z2859 120)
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
  have good : Claims4 f s2457613 := ⟨⟨⟨⟨⟨⟨(R u1 Z6 1),Z3787,(R u1 Z6 1),(R u1 Z6 1)⟩,(R Z1027 u5 5),(R u43 Z1748 43),(R u52 (R u50 Z2542 50) 52)⟩,⟨⟨(R u71 Z309 71),Z3935,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u120 Z1204 120),(R u70 Z1938 70),(R Z2804 u114 114)⟩,⟨⟨Z590,Z4046,Z590,Z590⟩,Z1449,Z2154,(R u120 Z3301 120)⟩,⟨(R u76 Z784 76),(R u63 (R u27 Z1552 27) 63),Z2341,Z3550⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3859,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1067 6),(R u52 Z1805 52),Z2613⟩,⟨⟨(R u1 Z370 1),Z3957,(R u1 Z370 1),(R u1 Z370 1)⟩,Z1281,(R u7 Z1977 7),(R u120 Z2887 120)⟩,⟨⟨(R u6 Z641 6),Z4084,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1484,(R u43 Z2224 43),Z3323⟩,⟨(R u50 Z854 50),(R Z1612 u64 64),Z2366,Z3602⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3883,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u70 Z1103 70),Z1852,Z2704⟩,⟨⟨(R u76 Z450 76),Z3983,(R u76 Z450 76),(R u76 Z450 76)⟩,(R (R u27 Z1344 27) u59 59),Z2038,(R u57 Z2927 57)⟩,⟨⟨(R u70 Z677 70),Z4108,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1509,Z2266,Z3382⟩,⟨(R u27 Z913 27),Z1637,(R (R Z2431 u107 107) u127 127),Z3663⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3913,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1150 71),(R Z1900 u69 69),(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u76 Z561 76),Z4005,(R u76 Z561 76),(R u76 Z561 76)⟩,Z1412,(R u57 Z2083 57),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z727 71),Z4144,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1529,(R (R Z2323 u105 105) u125 125),Z3470⟩,⟨Z978,(R u50 Z1696 50),Z2481,Z3722⟩⟩⟩,⟨⟨⟨⟨(R u1 Z15 1),Z3823,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1037,(R u43 Z1763 43),(R u50 Z2548 50)⟩,⟨⟨(R u71 Z313 71),Z3941,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1223 57),(R u70 Z1946 70),(R u63 Z2821 63)⟩,⟨⟨(R Z602 u5 5),Z4052,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1453 u61 61),(R Z2165 u105 105),(R u120 Z3305 120)⟩,⟨(R u1 Z798 1),(R (R Z1582 u91 91) u127 127),Z2346,Z3568⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3864,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1074 6),Z1821,(R u123 Z2640 123)⟩,⟨⟨(R u1 Z379 1),Z3963,(R u1 Z379 1),(R u1 Z379 1)⟩,(R Z1294 u58 58),(R u71 Z1994 71),(R u120 Z2894 120)⟩,⟨⟨(R u6 Z648 6),Z4090,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1488,(R u43 Z2229 43),Z3333⟩,⟨(R u50 Z863 50),Z1617,Z2371,Z3616⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3896,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u7 Z1120 7),(R Z1874 u5 5),(R Z2721 u61 61)⟩,⟨⟨Z457,Z3989,Z457,Z457⟩,(R (R u27 Z1348 27) u59 59),(R u120 Z2049 120),(R (R u123 (R (R Z3050 u91 91) u107 107) 123) u127 127)⟩,⟨⟨(R u7 Z688 7),Z4115,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1513,(R Z2270 u107 107),Z3388⟩,⟨Z928,(R u1 Z1644 1),(R (R Z2456 u47 47) u64 64),Z3689⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3917,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1156 71),Z1905,(R u50 Z2760 50)⟩,⟨⟨(R u76 Z568 76),Z4011,(R u76 Z568 76),(R u76 Z568 76)⟩,Z1416,Z2122,Z3200⟩,⟨⟨Z735,Z4156,Z735,Z735⟩,Z1533,(R (R Z2328 u105 105) u125 125),Z3483⟩,⟨(R Z999 u116 116),(R u50 Z1707 50),Z2485,Z3739⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3833,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1045,Z1778,(R u50 Z2560 50)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3947,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u57 (R u27 Z1231 27) 57),(R u70 Z1951 70),(R u120 Z2833 120)⟩,⟨⟨Z618,Z4058,Z618,Z618⟩,(R (R Z1476 u89 89) u125 125),(R Z2169 u122 122),Z3309⟩,⟨(R u1 Z811 1),Z1587,Z2357,Z3574⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3874,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1089 70),Z1836,(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨(R u65 Z399 65),Z3969,(R u65 Z399 65),(R u65 Z399 65)⟩,(R (R Z1318 u89 89) u122 122),(R u71 Z2002 71),(R u120 Z2905 120)⟩,⟨⟨(R u70 Z661 70),Z4096,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1493,Z2237,Z3341⟩,⟨Z876,Z1624,Z2377,Z3625⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3901,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1127 7),Z1880,Z2729⟩,⟨⟨Z466,Z3993,Z466,Z466⟩,(R u27 Z1379 27),(R u57 (R u43 Z2067 43) 57),(R u123 Z3084 123)⟩,⟨⟨(R u7 Z700 7),Z4121,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1518,Z2294,Z3417⟩,⟨(R Z949 u91 91),(R u1 Z1659 1),(R Z2461 u64 64),Z3708⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3923,(R u7 Z295 7),(R u7 Z295 7)⟩,(R Z1186 u56 56),(R u6 Z1915 6),(R u50 Z2771 50)⟩,⟨⟨(R u76 Z574 76),Z4035,(R u76 Z574 76),(R u76 Z574 76)⟩,(R u76 Z1420 76),Z2130,(R (R Z3209 u122 122) u125 125)⟩,⟨(R Z760 u12 12),(R u27 Z1539 27),Z2332,Z3501⟩,⟨(R Z1003 u116 116),Z1721,(R u57 (R u50 Z2493 50) 57),Z3759⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3840,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1054 u69 69),(R Z1798 u107 107),(R u52 Z2601 52)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3953,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1269,(R u7 Z1965 7),(R u120 Z2839 120)⟩,⟨⟨(R Z628 u69 69),Z4078,(R Z628 u69 69),(R Z628 u69 69)⟩,(R (R Z1480 u89 89) u125 125),(R (R u43 Z2194 43) u59 59),Z3318⟩,⟨(R u65 Z830 65),Z1599,Z2361,Z3589⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3879,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1097 70),(R Z1848 u116 116),(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨Z431,Z3975,Z431,Z431⟩,(R u27 Z1323 27),Z2011,(R u120 Z2909 120)⟩,⟨⟨(R u70 Z670 70),Z4102,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1499,(R u76 Z2262 76),Z3375⟩,⟨Z898,Z1629,Z2381,Z3645⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3907,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1142 71),Z1886,(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R u43 (R u27 Z493 27) 43),Z3999,(R u43 (R u27 Z493 27) 43),(R u43 (R u27 Z493 27) 43)⟩,Z1386,(R u57 (R u43 Z2076 43) 57),Z3158⟩,⟨⟨(R u71 Z720 71),Z4137,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1523,(R (R Z2302 u47 47) u61 61),Z3445⟩,⟨(R u52 Z955 52),(R u65 Z1679 65),Z2469,Z3716⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3929,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u120 Z1196 120),(R u6 Z1923 6),Z2787⟩,⟨⟨(R u76 Z578 76),Z4040,(R u76 Z578 76),(R u76 Z578 76)⟩,Z1434,(R Z2140 u58 58),(R (R u63 (R (R (R Z3234 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨Z775,(R u63 Z1544 63),Z2336,Z3522⟩,⟨Z1017,(R Z1744 u114 114),(R u57 Z2502 57),Z3775⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z9 1),Z3789,(R u1 Z9 1),(R u1 Z9 1)⟩,(R Z1028 u5 5),(R u43 Z1751 43),(R u52 (R u50 Z2544 50) 52)⟩,⟨⟨(R u71 Z310 71),Z3936,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u120 Z1207 120),(R u70 Z1940 70),Z2806⟩,⟨⟨Z596,Z4049,Z596,Z596⟩,(R Z1450 u61 61),Z2158,Z3302⟩,⟨Z789,(R u63 (R u27 Z1553 27) 63),Z2342,Z3563⟩⟩,⟨⟨⟨Z35,Z3860,Z35,Z35⟩,(R u6 Z1069 6),(R u52 Z1811 52),(R Z2620 u59 59)⟩,⟨⟨(R u1 Z373 1),Z3958,(R u1 Z373 1),(R u1 Z373 1)⟩,(R Z1291 u58 58),(R u71 Z1988 71),(R u120 Z2888 120)⟩,⟨⟨(R u6 Z642 6),Z4085,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1485,(R u43 Z2225 43),Z3327⟩,⟨Z856,(R Z1613 u64 64),Z2367,Z3613⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3885,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1105,Z1860,Z2707⟩,⟨⟨(R u76 Z451 76),Z3984,(R u76 Z451 76),(R u76 Z451 76)⟩,(R (R u27 Z1345 27) u59 59),(R u120 Z2043 120),(R u57 Z2928 57)⟩,⟨⟨(R u70 Z679 70),Z4110,(R u70 Z679 70),(R u70 Z679 70)⟩,Z1510,(R u76 Z2267 76),Z3384⟩,⟨(R u27 Z916 27),Z1638,(R (R Z2433 u107 107) u127 127),Z3665⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3914,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1152 71),(R Z1901 u69 69),Z2753⟩,⟨⟨(R u76 Z563 76),Z4006,(R u76 Z563 76),(R u76 Z563 76)⟩,(R u76 Z1413 76),Z2117,(R (R Z3183 u58 58) u61 61)⟩,⟨⟨(R u71 Z729 71),Z4145,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1530,(R Z2324 u105 105),Z3472⟩,⟨Z979,(R u50 Z1701 50),Z2482,Z3733⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3824,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1039,Z1769,(R u52 (R u50 Z2553 50) 52)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3942,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R u57 Z1225 57),(R u70 Z1947 70),(R u63 Z2823 63)⟩,⟨⟨Z609,Z4054,Z609,Z609⟩,(R Z1454 u61 61),(R (R Z2166 u105 105) u122 122),Z3306⟩,⟨(R u1 Z802 1),(R (R Z1583 u91 91) u127 127),Z2348,Z3569⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3866,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,(R u6 Z1076 6),Z1829,(R (R Z2643 u113 113) u116 116)⟩,⟨⟨(R u1 Z382 1),Z3964,(R u1 Z382 1),(R u1 Z382 1)⟩,(R Z1295 u58 58),(R u71 Z1997 71),(R u120 Z2899 120)⟩,⟨⟨(R u6 Z650 6),Z4091,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1490,(R u43 Z2231 43),Z3335⟩,⟨Z866,Z1618,Z2372,Z3619⟩⟩,⟨⟨⟨Z190,Z3897,Z190,Z190⟩,(R u7 Z1122 7),(R Z1875 u5 5),(R Z2722 u61 61)⟩,⟨⟨(R u76 Z459 76),Z3990,(R u76 Z459 76),(R u76 Z459 76)⟩,Z1375,(R u120 Z2051 120),Z3052⟩,⟨⟨(R u7 Z691 7),Z4117,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1514,Z2276,Z3390⟩,⟨Z931,(R u1 Z1647 1),(R (R Z2458 u47 47) u64 64),Z3690⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3918,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1158,(R u6 Z1909 6),Z2761⟩,⟨⟨(R u76 Z569 76),Z4012,(R u76 Z569 76),(R u76 Z569 76)⟩,(R u76 Z1417 76),Z2124,(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z739,Z4159,Z739,Z739⟩,Z1534,Z2329,Z3486⟩,⟨(R Z1000 u116 116),(R u50 Z1710 50),Z2486,Z3746⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3835,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1048,(R Z1794 u107 107),(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3948,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u57 (R u27 Z1232 27) 57),Z1952,(R u120 Z2835 120)⟩,⟨⟨Z622,Z4060,Z622,Z622⟩,(R (R Z1477 u89 89) u125 125),(R u43 Z2174 43),(R u120 Z3310 120)⟩,⟨Z814,Z1588,Z2358,Z3575⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3875,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1091 70),Z1838,(R u52 Z2657 52)⟩,⟨⟨(R u65 Z405 65),Z3970,(R u65 Z405 65),(R u65 Z405 65)⟩,(R (R Z1319 u89 89) u122 122),(R u71 Z2003 71),(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R u70 Z664 70),Z4097,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1494,Z2240,Z3351⟩,⟨Z882,Z1626,Z2378,Z3635⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3902,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1129 7),Z1881,Z2730⟩,⟨⟨Z472,Z3994,Z472,Z472⟩,(R u27 Z1380 27),(R u57 Z2070 57),(R u123 Z3085 123)⟩,⟨⟨(R u7 Z703 7),Z4132,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1519,(R (R Z2297 u47 47) u61 61),Z3418⟩,⟨(R Z950 u91 91),Z1661,Z2462,Z3710⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3924,(R u7 Z296 7),(R u7 Z296 7)⟩,Z1191,(R u6 Z1918 6),(R u120 Z2781 120)⟩,⟨⟨(R u76 Z575 76),Z4036,(R u76 Z575 76),(R u76 Z575 76)⟩,(R u76 Z1421 76),Z2132,(R Z3210 u122 122)⟩,⟨(R Z761 u12 12),(R u27 Z1540 27),Z2333,Z3509⟩,⟨Z1004,Z1724,(R u57 (R u50 Z2496 50) 57),Z3760⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3841,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,Z1799,Z2606⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3954,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1274,(R u7 Z1968 7),Z2844⟩,⟨⟨Z633,Z4079,Z633,Z633⟩,Z1481,(R (R (R u43 Z2195 43) u47 47) u59 59),Z3319⟩,⟨(R (R Z840 u89 89) u113 113),(R Z1609 u64 64),Z2362,Z3591⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3880,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1099 70),(R Z1849 u116 116),(R u52 Z2667 52)⟩,⟨⟨Z440,Z3976,Z440,Z440⟩,(R u27 Z1328 27),Z2016,(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u70 Z673 70),Z4104,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1500,Z2263,Z3376⟩,⟨(R u27 Z900 27),Z1634,Z2410,Z3651⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3908,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1144 71),Z1890,(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R u76 Z501 76),Z4000,(R u76 Z501 76),(R u76 Z501 76)⟩,Z1388,(R u57 (R u43 Z2078 43) 57),Z3178⟩,⟨⟨(R u71 Z721 71),Z4138,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1525,Z2304,Z3446⟩,⟨(R u52 Z958 52),(R (R Z1687 u105 105) u113 113),Z2471,Z3718⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3930,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u120 Z1198 120),(R u6 Z1924 6),Z2788⟩,⟨⟨(R u76 Z579 76),Z4042,(R u76 Z579 76),(R u76 Z579 76)⟩,Z1436,(R Z2141 u58 58),(R (R u63 (R (R Z3235 u47 47) u61 61) 63) u64 64)⟩,⟨(R u76 Z777 76),(R u63 (R u27 Z1547 27) 63),Z2337,Z3524⟩,⟨Z1019,(R Z1745 u114 114),(R u57 Z2503 57),Z3776⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3803,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1032,(R u43 Z1754 43),(R u52 (R u50 Z2545 50) 52)⟩,⟨⟨(R u71 Z311 71),Z3939,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1210,(R u70 Z1941 70),(R u63 Z2817 63)⟩,⟨⟨Z599,Z4050,Z599,Z599⟩,(R Z1451 u61 61),Z2161,Z3303⟩,⟨Z792,Z1562,Z2343,Z3564⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3861,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,(R u6 Z1071 6),(R u52 Z1813 52),(R u123 Z2638 123)⟩,⟨⟨(R u1 Z376 1),Z3961,(R u1 Z376 1),(R u1 Z376 1)⟩,(R Z1292 u58 58),(R u71 Z1991 71),(R u120 Z2889 120)⟩,⟨⟨(R u6 Z644 6),Z4087,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1486,(R u43 Z2226 43),Z3328⟩,⟨(R u50 Z858 50),Z1614,Z2368,Z3614⟩⟩,⟨⟨⟨Z141,Z3886,Z141,Z141⟩,Z1110,Z1866,Z2710⟩,⟨⟨Z453,Z3987,Z453,Z453⟩,(R (R u27 Z1346 27) u59 59),(R u120 Z2045 120),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨Z682,Z4111,Z682,Z682⟩,Z1511,(R u76 Z2268 76),Z3385⟩,⟨Z921,Z1639,(R (R Z2434 u107 107) u127 127),Z3666⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3915,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1153 71),(R Z1903 u69 69),(R u50 Z2758 50)⟩,⟨⟨(R u76 Z566 76),Z4009,(R u76 Z566 76),(R u76 Z566 76)⟩,Z1414,Z2118,Z3198⟩,⟨⟨(R u71 Z730 71),Z4153,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1531,(R (R Z2325 u105 105) u125 125),Z3479⟩,⟨Z989,Z1704,Z2483,Z3735⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3825,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1041,Z1773,(R u52 (R u50 Z2554 50) 52)⟩,⟨⟨Z315,Z3945,Z315,Z315⟩,(R u57 Z1226 57),(R u70 Z1949 70),(R u63 Z2824 63)⟩,⟨⟨Z612,Z4055,Z612,Z612⟩,Z1456,(R (R Z2167 u105 105) u122 122),(R u120 Z3307 120)⟩,⟨(R u1 Z804 1),(R (R Z1585 u91 91) u127 127),Z2351,Z3570⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3868,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u6 Z1077 6),Z1830,(R u52 (R u50 Z2649 50) 52)⟩,⟨⟨(R u1 Z386 1),Z3967,(R u1 Z386 1),(R u1 Z386 1)⟩,Z1312,(R u71 Z1999 71),(R u120 Z2900 120)⟩,⟨⟨(R u6 Z651 6),Z4093,(R u6 Z651 6),(R u6 Z651 6)⟩,Z1491,Z2234,Z3337⟩,⟨Z872,Z1622,Z2374,Z3620⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3899,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1124 7),(R Z1876 u5 5),(R Z2725 u61 61)⟩,⟨⟨(R u76 Z460 76),Z3991,(R u76 Z460 76),(R u76 Z460 76)⟩,(R u27 Z1376 27),(R u120 Z2054 120),(R u52 Z3072 52)⟩,⟨⟨(R u7 Z694 7),Z4118,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1516,Z2283,Z3412⟩,⟨Z937,(R u1 Z1653 1),(R (R Z2459 u47 47) u64 64),Z3696⟩⟩,⟨⟨⟨(R u7 Z292 7),Z3921,(R u7 Z292 7),(R u7 Z292 7)⟩,Z1163,(R u6 Z1912 6),Z2762⟩,⟨⟨(R u76 Z570 76),Z4032,(R u76 Z570 76),(R u76 Z570 76)⟩,(R u76 Z1418 76),Z2126,(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z749,Z4160,Z749,Z749⟩,(R u27 Z1535 27),Z2330,Z3491⟩,⟨(R Z1001 u116 116),Z1715,Z2487,Z3756⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3837,(R u65 Z25 65),(R u65 Z25 65)⟩,(R Z1051 u69 69),(R Z1796 u107 107),Z2594⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3951,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u57 Z1234 57),Z1958,(R u120 Z2836 120)⟩,⟨⟨Z625,Z4061,Z625,Z625⟩,(R Z1478 u125 125),(R (R (R u43 Z2191 43) u47 47) u59 59),(R Z3313 u127 127)⟩,⟨(R u65 Z821 65),Z1590,Z2359,Z3578⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3876,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u70 Z1093 70),(R Z1846 u116 116),(R u52 (R u50 Z2661 50) 52)⟩,⟨⟨(R (R Z417 u89 89) u105 105),Z3973,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R (R Z1320 u89 89) u122 122),(R u71 Z2004 71),(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R u70 Z667 70),Z4099,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1496,Z2260,Z3372⟩,⟨(R Z894 u114 114),Z1627,Z2379,Z3641⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3905,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1130 7),Z1883,Z2736⟩,⟨⟨Z474,Z3997,Z474,Z474⟩,(R u27 Z1382 27),(R u57 Z2072 57),(R u123 Z3088 123)⟩,⟨⟨(R u71 Z714 71),Z4134,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1520,(R (R Z2299 u47 47) u61 61),Z3441⟩,⟨Z951,(R u65 Z1670 65),Z2464,Z3713⟩⟩,⟨⟨⟨(R u7 Z297 7),Z3927,(R u7 Z297 7),(R u7 Z297 7)⟩,(R u120 Z1193 120),(R u6 Z1920 6),(R u120 Z2782 120)⟩,⟨⟨(R u76 Z576 76),Z4037,(R u76 Z576 76),(R u76 Z576 76)⟩,(R Z1423 u91 91),Z2135,(R (R u63 (R (R (R Z3232 u47 47) u59 59) u61 61) 63) u64 64)⟩,⟨(R u76 Z771 76),(R u63 (R u27 Z1541 27) 63),Z2334,Z3517⟩,⟨Z1006,Z1730,(R u57 (R u50 Z2497 50) 57),Z3762⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3854,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1060 6),Z1800,Z2607⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3955,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1275,(R u7 Z1971 7),Z2845⟩,⟨⟨(R u6 Z635 6),Z4081,(R u6 Z635 6),(R u6 Z635 6)⟩,Z1482,(R (R (R u43 Z2196 43) u47 47) u59 59),Z3320⟩,⟨Z845,(R Z1610 u64 64),Z2363,Z3593⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3881,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1100 70),(R Z1850 u116 116),Z2700⟩,⟨⟨(R Z442 u12 12),Z3981,(R Z442 u12 12),(R Z442 u12 12)⟩,(R u27 Z1330 27),Z2022,(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u70 Z674 70),Z4105,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1502,(R u76 Z2264 76),Z3378⟩,⟨(R u27 Z907 27),Z1635,Z2412,Z3653⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3911,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1146 71),Z1892,(R Z2750 u125 125)⟩,⟨⟨(R (R Z526 u91 91) u107 107),Z4003,(R (R Z526 u91 91) u107 107),(R (R Z526 u91 91) u107 107)⟩,Z1390,(R u57 (R u43 Z2080 43) 57),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z723 71),Z4141,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1526,Z2306,Z3449⟩,⟨(R u52 Z964 52),Z1693,Z2473,Z3719⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3933,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1200,(R u6 Z1925 6),(R u120 Z2793 120)⟩,⟨⟨Z580,Z4043,Z580,Z580⟩,Z1440,(R Z2142 u58 58),(R (R u63 (R (R Z3236 u47 47) u59 59) 63) u64 64)⟩,⟨(R u76 Z778 76),(R u63 Z1549 63),Z2339,Z3546⟩,⟨Z1022,Z1746,(R u57 Z2505 57),Z3778⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3805,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1035,(R u43 Z1760 43),(R u50 Z2547 50)⟩,⟨⟨(R u71 Z312 71),Z3940,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 (R u27 Z1220 27) 57),(R u70 Z1944 70),(R u63 Z2820 63)⟩,⟨⟨(R Z601 u5 5),Z4051,(R Z601 u5 5),(R Z601 u5 5)⟩,(R Z1452 u61 61),(R (R Z2164 u105 105) u122 122),(R u120 Z3304 120)⟩,⟨(R u1 Z795 1),Z1563,Z2345,Z3566⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3863,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1073 6),(R u52 Z1816 52),Z2639⟩,⟨⟨(R u1 Z377 1),Z3962,(R u1 Z377 1),(R u1 Z377 1)⟩,(R Z1293 u58 58),(R u71 Z1993 71),(R u120 Z2893 120)⟩,⟨⟨(R u6 Z647 6),Z4088,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1487,(R u43 Z2228 43),Z3331⟩,⟨(R u50 Z860 50),Z1616,Z2369,Z3615⟩⟩,⟨⟨⟨(R Z163 u12 12),Z3895,(R Z163 u12 12),(R Z163 u12 12)⟩,(R u7 Z1113 7),Z1869,Z2716⟩,⟨⟨Z454,Z3988,Z454,Z454⟩,(R (R u27 Z1347 27) u59 59),Z2048,(R u123 (R u121 Z3027 121) 123)⟩,⟨⟨Z686,Z4114,Z686,Z686⟩,Z1512,(R u76 Z2269 76),Z3386⟩,⟨Z925,Z1640,Z2435,Z3670⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3916,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1155 71),(R Z1904 u69 69),(R u50 Z2759 50)⟩,⟨⟨(R u76 Z567 76),Z4010,(R u76 Z567 76),(R u76 Z567 76)⟩,(R u76 Z1415 76),Z2121,Z3199⟩,⟨⟨(R u71 Z732 71),Z4155,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1532,(R (R Z2327 u105 105) u125 125),Z3481⟩,⟨Z998,(R u50 Z1705 50),Z2484,Z3737⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3830,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1043,Z1775,(R u52 (R u50 Z2557 50) 52)⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3946,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,(R u57 (R u27 Z1229 27) 57),(R u70 Z1950 70),(R Z2829 u56 56)⟩,⟨⟨Z616,Z4057,Z616,Z616⟩,Z1462,(R (R Z2168 u105 105) u122 122),(R u120 Z3308 120)⟩,⟨(R u1 Z806 1),(R (R Z1586 u91 91) u127 127),Z2356,Z3572⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3873,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1086 70),Z1832,(R u52 (R u50 Z2650 50) 52)⟩,⟨⟨(R u65 Z396 65),Z3968,(R u65 Z396 65),(R u65 Z396 65)⟩,(R (R Z1317 u89 89) u122 122),(R u71 Z2000 71),(R u120 Z2901 120)⟩,⟨⟨(R u6 Z653 6),Z4094,(R u6 Z653 6),(R u6 Z653 6)⟩,Z1492,Z2235,Z3339⟩,⟨Z873,Z1623,Z2376,Z3623⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3900,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1126 7),Z1879,(R Z2726 u61 61)⟩,⟨⟨(R u76 Z463 76),Z3992,(R u76 Z463 76),(R u76 Z463 76)⟩,(R u27 Z1377 27),Z2059,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4120,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1517,Z2285,Z3415⟩,⟨(R Z945 u91 91),(R u1 Z1656 1),(R (R Z2460 u47 47) u64 64),Z3707⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3922,(R u7 Z294 7),(R u7 Z294 7)⟩,Z1168,(R u6 Z1914 6),(R u50 Z2770 50)⟩,⟨⟨(R u76 Z572 76),Z4034,(R u76 Z572 76),(R u76 Z572 76)⟩,Z1419,Z2128,(R (R Z3207 u122 122) u125 125)⟩,⟨⟨Z755,Z4165,Z755,Z755⟩,(R u63 Z1538 63),Z2331,Z3498⟩,⟨(R Z1002 u116 116),Z1720,(R u57 (R u50 Z2490 50) 57),Z3758⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3839,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1053 u69 69),(R Z1797 u107 107),(R u52 Z2600 52)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3952,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u57 Z1235 57),(R u7 Z1962 7),(R u120 Z2838 120)⟩,⟨⟨(R Z627 u69 69),Z4077,(R Z627 u69 69),(R Z627 u69 69)⟩,(R (R Z1479 u89 89) u125 125),(R (R (R u43 Z2193 43) u47 47) u59 59),Z3317⟩,⟨(R u65 Z824 65),Z1593,Z2360,Z3579⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3878,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1095 70),Z1847,(R u52 (R u50 Z2662 50) 52)⟩,⟨⟨Z421,Z3974,Z421,Z421⟩,(R Z1321 u122 122),Z2005,(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u70 Z668 70),Z4100,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1497,Z2261,Z3373⟩,⟨(R Z896 u114 114),Z1628,Z2380,Z3642⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3906,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1139 71),Z1884,Z2742⟩,⟨⟨(R u43 (R u27 Z490 27) 43),Z3998,(R u43 (R u27 Z490 27) 43),(R u43 (R u27 Z490 27) 43)⟩,(R u27 Z1384 27),(R u57 Z2074 57),(R (R Z3104 u116 116) u122 122)⟩,⟨⟨(R u71 Z717 71),Z4135,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1522,(R (R Z2300 u47 47) u61 61),Z3443⟩,⟨Z952,(R u65 Z1673 65),Z2466,Z3715⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3928,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1194,(R u6 Z1921 6),(R u120 Z2783 120)⟩,⟨⟨(R u76 Z577 76),Z4039,(R u76 Z577 76),(R u76 Z577 76)⟩,Z1428,(R Z2138 u58 58),(R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64)⟩,⟨(R u76 Z772 76),(R u63 Z1543 63),Z2335,Z3521⟩,⟨Z1013,(R Z1742 u114 114),(R u57 Z2499 57),Z3763⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3858,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1063 6),(R u52 Z1802 52),Z2610⟩,⟨⟨Z368,Z3956,Z368,Z368⟩,Z1280,(R u7 Z1974 7),(R Z2858 u127 127)⟩,⟨⟨(R u6 Z638 6),Z4082,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1483,Z2223,Z3321⟩,⟨(R u50 Z849 50),(R Z1611 u64 64),Z2365,Z3596⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3882,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1102 70),(R Z1851 u116 116),Z2703⟩,⟨⟨(R Z443 u12 12),Z3982,(R Z443 u12 12),(R Z443 u12 12)⟩,(R u27 Z1334 27),(R Z2034 u56 56),(R u57 Z2926 57)⟩,⟨⟨(R u70 Z676 70),Z4107,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1508,(R u76 Z2265 76),Z3380⟩,⟨(R u27 Z909 27),Z1636,(R (R Z2429 u107 107) u127 127),Z3654⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3912,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1148 71),Z1895,(R (R Z2751 u113 113) u125 125)⟩,⟨⟨(R u76 Z557 76),Z4004,(R u76 Z557 76),(R u76 Z557 76)⟩,Z1393,(R u57 Z2081 57),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z726 71),Z4142,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1528,Z2311,Z3469⟩,⟨Z972,Z1695,Z2477,Z3721⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3934,(R u71 Z308 71),(R u71 Z308 71)⟩,(R u120 Z1202 120),(R u70 Z1935 70),(R u120 Z2794 120)⟩,⟨⟨Z584,Z4045,Z584,Z584⟩,Z1445,(R Z2143 u58 58),(R u63 (R (R (R Z3237 u47 47) u59 59) u61 61) 63)⟩,⟨Z781,(R u63 Z1550 63),Z2340,Z3548⟩,⟨(R Z1025 u5 5),Z1747,(R u57 Z2506 57),Z3780⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  exact refute (finish_target 6 217 checked2 prog3 ready3)
