import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1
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
private def s2441063 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 139652607492186) (lf 286739) (lf 286739)) (lf 11879686313) (lf 14698569923) (lf 811059)) (node (lf 10805764233) (lf 136901614297269) (lf 990912328639266970) (lf 17249050873)) (node (lf 8191210140627843104918) (lf 105015911309487) (lf 53332690018337) (lf 3547567)) (node (lf 828755251310133384) (lf 120410416455883) (lf 130307900334283) (lf 119858042454056))) (node (node (lf 385055) (lf 12550856883) (lf 119311307415701) (lf 1135043461982617780)) (node (lf 102815008792731) (lf 105016045559963) (lf 68725718556749) (lf 3383707)) (node (lf 11476983971) (lf 1441185969646010400) (lf 1859683) (lf 3277149)) (node (lf 129205167022243) (lf 6241755205) (lf 8389500973) (lf 138550545711156))) (node (node (lf 10134659219) (lf 6936804533563976614036) (lf 1549291054346960968) (lf 1711436585126035516)) (node (lf 6241394717) (lf 33539064504349) (lf 139103322218653) (lf 3326229)) (node (lf 94569275629730) (lf 5704851525) (lf 892997) (lf 3359091)) (node (lf 15906218155) (lf 7449747535) (lf 16040943847) (lf 123157785346106))) (node (node (lf 117108525670547) (lf 828762948696850582) (lf 52232909905947) (lf 210015244501054)) (node (lf 4228128799) (lf 851282596235411612) (lf 12913153249393756454942) (lf 3391797)) (node (lf 127005875298467) (lf 114912455614661) (lf 843817) (lf 3441021)) (node (lf 11879702699) (lf 114912858317001) (lf 9372022478413690945710) (lf 123159530176596)))) (node (node (node (node (lf 1597603) (lf 138553498501216) (lf 1597603) (lf 1597603)) (lf 3959857203) (lf 48933972369429) (lf 2007251)) (node (lf 14563844233) (lf 12416622761) (lf 53332555817037) (lf 1157564759124410592)) (node (lf 1297089471455674396) (lf 140200551866527) (lf 12986944728738332016672) (lf 3342667)) (node (lf 58827831877675) (lf 129207314784459) (lf 131407411765419) (lf 136350717116456))) (node (node (lf 1695903) (lf 12550824083) (lf 134704470204565) (lf 141303956054201)) (node (lf 120409073885339) (lf 105015911276699) (lf 123709890977997) (lf 3260685)) (node (lf 15235113123) (lf 5033730115) (lf 811043) (lf 3408225)) (node (lf 1417261) (lf 13758980293) (lf 139104127639757) (lf 116560447045686))) (node (node (lf 12013723795) (lf 9002857884217955877012) (lf 136903762026697) (lf 139104664527037)) (node (lf 10537361557) (lf 4094074909) (lf 8265136760400524181660) (lf 3195163)) (node (lf 1368103) (lf 117111747322053) (lf 131407143526599) (lf 3252619)) (node (lf 12684992677) (lf 14027448519) (lf 17114718439) (lf 138550948364346))) (node (node (lf 14295670933) (lf 3825655861) (lf 12765561280206010400794) (lf 140203773386943)) (node (lf 6375596059) (lf 1135011022027194524) (lf 140202833862863) (lf 3359031)) (node (lf 1035927981531652258) (lf 114912455614601) (lf 991305) (lf 3359103)) (node (lf 11745452199) (lf 15101206733) (lf 17248936145) (lf 138552693194836)))) (node (node (node (node (lf 368669) (lf 138553901154406) (lf 368669) (lf 368669)) (lf 3691405347) (lf 12544200349672429731860) (lf 1728691)) (node (lf 972865490509791368) (lf 1116994424628740264) (lf 51133398294557) (lf 3219847)) (node (lf 123156108132508) (lf 1144019321196298414) (lf 123709890961617) (lf 3375445)) (node (lf 102816082665643) (lf 129207314768067) (lf 1071986469458493610) (lf 102266661453876))) (node (node (lf 1543675923) (lf 29140480991253) (lf 9002984002601856041108) (lf 136905573990584)) (node (lf 120409073868947) (lf 855787295844221082) (lf 139103053766869) (lf 3244303)) (node (lf 3557072931) (lf 15235326147) (lf 15504007363) (lf 3391845)) (node (lf 7315234859) (lf 14832771277) (lf 1135037413930401964) (lf 126456051843126))) (node (node (lf 1220629) (lf 11437233557518980268054) (lf 15101272265) (lf 1153060609204256956)) (node (lf 12684894365) (lf 68723570810909) (lf 9298167940976408625308) (lf 3424547)) (node (lf 96218610196643) (lf 127007083520195) (lf 130857387704518) (lf 3449251)) (node (lf 1433647) (lf 14966972619) (lf 17114718383) (lf 123158724870216))) (node (node (lf 152834129715218) (lf 8120639543) (lf 121510733439179) (lf 1153061708313116862)) (node (lf 12819112095) (lf 8523341883) (lf 1144037465621479630) (lf 3391803)) (node (lf 92919941079177) (lf 972888033719779464) (lf 61030211084363) (lf 3506559)) (node (lf 16040452263) (lf 6107603027) (lf 15906513073) (lf 1884262)))) (node (node (node (node (lf 1417373) (lf 139653681234026) (lf 1417373) (lf 1417373)) (lf 12282405043) (lf 121510330785941) (lf 16712114357)) (node (lf 972878685320413320) (lf 11584834534455804051482) (lf 68725987057749) (lf 3416479)) (node (lf 11208532131) (lf 4228358177) (lf 9445746397716005191840) (lf 3178841)) (node (lf 129205167038635) (lf 1679437) (lf 8389501035) (lf 123157382692916))) (node (node (lf 1812127763) (lf 11363464594523139899412) (lf 53332287332425) (lf 208915598770268)) (node (lf 2214830107) (lf 1548349) (lf 123709890928845) (lf 3178773)) (node (lf 95119098552483) (lf 14161633475) (lf 1053968771877191842) (lf 3457387)) (node (lf 7315365933) (lf 15906611405) (lf 69826438324271) (lf 139650191573046))) (node (node (lf 1243039678521843730) (lf 105015642841239) (lf 1794139) (lf 2089087)) (node (lf 14832607389) (lf 139100906021037) (lf 69825498701903) (lf 3244337)) (node (lf 127005338443943) (lf 126457260597442) (lf 130857387475110) (lf 3219847)) (node (lf 4228243499) (lf 16040845519) (lf 140203773485263) (lf 138551887888456))) (node (node (lf 100615985488019) (lf 66524279119913) (lf 122610245001371) (lf 141304359002337)) (node (lf 14966579355) (lf 69823216705591) (lf 1144036915530023070) (lf 3375425)) (node (lf 101716705222793) (lf 58829979623499) (lf 13355938164705535475754) (lf 102265856147496)) (node (lf 1369121227842879528) (lf 6107586579) (lf 130857723101360) (lf 2080894))))) (node (node (node (node (node (lf 141841429446674) (lf 126458870415456) (lf 141841429446674) (lf 141841429446674)) (lf 97318457409704) (lf 14698569875) (lf 679987)) (node (lf 12416458903) (lf 12416639145) (lf 999919527894007962) (lf 141304224751841)) (node (lf 1318945) (lf 105015911309471) (lf 12986944728738600517712) (lf 3162443)) (node (lf 828759099802173576) (lf 129206509478091) (lf 130307900334251) (lf 123156577386536))) (node (node (lf 647215) (lf 12282388643) (lf 134705007206597) (lf 2039929)) (node (lf 120407194837147) (lf 103916399648939) (lf 68725718556701) (lf 3178765)) (node (lf 12013854883) (lf 1441185969645944864) (lf 843875) (lf 3318163)) (node (lf 837765199746654370) (lf 7315497029) (lf 16980484331) (lf 139650057355316))) (node (node (lf 10403094675) (lf 9002857885867424759972) (lf 123709622493385) (lf 141304224653533)) (node (lf 4093878293) (lf 68723570860085) (lf 139103053717709) (lf 3227927)) (node (lf 98967322140834) (lf 5704884293) (lf 892965) (lf 3391859)) (node (lf 11879686309) (lf 7449731147) (lf 17114718443) (lf 126456320278586))) (node (node (lf 117110136283283) (lf 855785096552431766) (lf 12765570287955625001034) (lf 1720444884026638398)) (node (lf 6375612447) (lf 1135011022429913260) (lf 123710025195727) (lf 3424565)) (node (lf 127005875364007) (lf 119310502125765) (lf 8121016393) (lf 3473789)) (node (lf 11879702695) (lf 14027448521) (lf 17248936173) (lf 126458065109076)))) (node (node (node (node (lf 13020446866) (lf 139653010145376) (lf 13020446866) (lf 13020446866)) (lf 3557187619) (lf 51132995624981) (lf 2007219)) (node (lf 14564139157) (lf 136901614280873) (lf 68725987057755) (lf 3162371)) (node (lf 10805829789) (lf 140200551833775) (lf 12986944727638820388896) (lf 3178833)) (node (lf 10994736874783114616866) (lf 120410416439491) (lf 129207851638955) (lf 138549740404776))) (node (node (lf 1695919) (lf 6863008549520194945170) (lf 9003002018649834406084) (lf 140754200461528)) (node (lf 102815008776339) (lf 105015911211163) (lf 139103322218715) (lf 3293453)) (node (lf 8338730055520019054755) (lf 13356277955) (lf 7181492323) (lf 3440993)) (node (lf 3288703019) (lf 14832738507) (lf 139104127639725) (lf 1490998))) (node (node (lf 12013756563) (lf 9002857885867424645268) (lf 14564368585) (lf 139104664395965)) (node (lf 12684861595) (lf 8389107765) (lf 9298167940976811344028) (lf 3244315)) (node (lf 56628540153895) (lf 112163609419970) (lf 131407143526567) (lf 3375481)) (node (lf 15906218149) (lf 14966989007) (lf 16040911055) (lf 139650460008506))) (node (node (lf 117110136348821) (lf 31339772813353) (lf 12765570287405265141786) (lf 140754603065566)) (node (lf 6375596055) (lf 1564735) (lf 140202833862815) (lf 3408183)) (node (lf 1384489) (lf 119311039013061) (lf 991273) (lf 3383707)) (node (lf 12819226795) (lf 15101206729) (lf 17248936113) (lf 139652204838996)))) (node (node (node (node (lf 630813) (lf 139653412798566) (lf 630813) (lf 630813)) (lf 3691405331) (lf 12544182333624451366932) (lf 134155586912434)) (node (lf 972878685320429716) (lf 1531963) (lf 68725718605901) (lf 3227907)) (node (lf 2885984291) (lf 1144019321196298398) (lf 141302345474209) (lf 3391829)) (node (lf 129204361732267) (lf 981897982156300482) (lf 1062978719843958954) (lf 109963242962996))) (node (node (lf 1812111379) (lf 11363464596172608782372) (lf 9003002017000365523092) (lf 140754200232120)) (node (lf 837756402579759250) (lf 855787295844155546) (lf 121510733455517) (lf 3260687)) (node (lf 29140078370853) (lf 13624729795) (lf 15504007331) (lf 3424613)) (node (lf 4094042157) (lf 15906513101) (lf 1957999) (lf 128655075131446))) (node (node (lf 46732801122323) (lf 11437260579116744491030) (lf 16711950553) (lf 1153060609204125884)) (node (lf 14832378013) (lf 103916399665325) (lf 1826911) (lf 3162411)) (node (lf 100616656707747) (lf 127007486189767) (lf 130857387704486) (lf 3506553)) (node (lf 3288719403) (lf 16040714443) (lf 140203773485287) (lf 126457259802696))) (node (node (lf 10671546515) (lf 66524279136297) (lf 121510733439131) (lf 140203706269886)) (node (lf 14966595743) (lf 8523341879) (lf 1008928926708908190) (lf 3440955)) (node (lf 101716705222823) (lf 972891882211819656) (lf 59930565173291) (lf 3539327)) (node (lf 16040583343) (lf 5704933443) (lf 17248690353) (lf 1917034)))) (node (node (node (node (lf 1679517) (lf 138555109113976) (lf 1679517) (lf 1679517)) (lf 12550840499) (lf 121510599237829) (lf 16980549845)) (node (lf 1269787) (lf 11584825526706189451290) (lf 53332555767837) (lf 3449251)) (node (lf 11476967587) (lf 4228325409) (lf 9445746397716005126304) (lf 3359067)) (node (lf 102816082649251) (lf 5167996997) (lf 7315742797) (lf 126455917625396))) (node (node (lf 5570224147) (lf 11363464596172608667668) (lf 66526963769429) (lf 208915598770236)) (node (lf 1946378261) (lf 4094124085) (lf 139103322218709) (lf 3195157)) (node (lf 99517145063587) (lf 15235375299) (lf 811045) (lf 3285391)) (node (lf 11879686315) (lf 8707854109071898132676) (lf 69826438291535) (lf 109963645616186))) (node (node (lf 10537312403) (lf 105015642742935) (lf 52233044189259) (lf 69826438225983)) (node (lf 8117414157133615939732) (lf 139100906021021) (lf 69825498701855) (lf 3260721)) (node (lf 127005875314855) (lf 126457663250626) (lf 1071983720075411622) (lf 3375485)) (node (lf 7449468971) (lf 8781650092566125297862) (lf 140203773485231) (lf 139651399532616))) (node (node (lf 100066162565266) (lf 8120639529) (lf 999920078253867210) (lf 17249067257)) (node (lf 12819095703) (lf 69823216705567) (lf 1843297) (lf 3408193)) (node (lf 6789194545579406164104) (lf 58829979639883) (lf 13355929156955920744490) (lf 109962437656616)) (node (lf 97318524526761) (lf 14698586323) (lf 1153052362329948336) (lf 123159932829786))))) (node (node (node (node (node (lf 1335443) (lf 128657893703776) (lf 1335443) (lf 1335443)) (lf 1466419) (lf 981901281160872082) (lf 203416228479026)) (node (lf 14564139159) (lf 136901614297257) (lf 1810525) (lf 17249050849)) (node (lf 6509830175) (lf 140200551866551) (lf 12986944728738600517664) (lf 3195211)) (node (lf 828759099802157192) (lf 120410282221763) (lf 130307900137643) (lf 126455112319016))) (node (node (lf 148439304618014) (lf 12282388627) (lf 121510330671253) (lf 206716306915384)) (node (lf 102814874558611) (lf 103916399583387) (lf 105180088500219139439820828) (lf 3195149)) (node (lf 15235080355) (lf 1441185969377509408) (lf 876643) (lf 3342687)) (node (lf 1053937981860438178) (lf 7315628109) (lf 15906726093) (lf 102266795671606))) (node (node (lf 12013707411) (lf 9002857885867424759956) (lf 136904298930389) (lf 141304224653501)) (node (lf 6241361941) (lf 68723570860077) (lf 139103053717661) (lf 3277079)) (node (lf 98967590576290) (lf 117111478853827) (lf 1603340847549022244) (lf 3424627)) (node (lf 12685025453) (lf 7449862223) (lf 16040943823) (lf 128655343566906))) (node (node (lf 12147990677) (lf 855784546461073558) (lf 12765570287955625000986) (lf 141304358887647)) (node (lf 2080595991) (lf 1135011022429913244) (lf 140202833862875) (lf 3506485)) (node (lf 819750800968704162) (lf 110514274869385) (lf 8121016361) (lf 3506557)) (node (lf 12819243183) (lf 15101206735) (lf 16040960209) (lf 128657088397396)))) (node (node (node (node (lf 13490266249) (lf 128658296356966) (lf 13490266249) (lf 13490266249)) (lf 3557187603) (lf 51133264076821) (lf 1859795)) (node (lf 12416458889) (lf 16711622837) (lf 51133398294605) (lf 3187075)) (node (lf 15100813471) (lf 140200551833759) (lf 123710025179345) (lf 3244369)) (node (lf 10994736881380318609451) (lf 129206509461699) (lf 1071986469458690250) (lf 139649252048936))) (node (node (lf 13825851550) (lf 1482805) (lf 8117540287063797563540) (lf 140754200461496)) (node (lf 120407194820755) (lf 102816351084699) (lf 123709890977949) (lf 3162383)) (node (lf 1351717) (lf 13624713411) (lf 7181459491) (lf 3490145)) (node (lf 3020251173) (lf 15906480331) (lf 16980484301) (lf 119858981978166))) (node (node (lf 14161240211) (lf 11437260579666835947558) (lf 16711885013) (lf 139104127525053)) (node (lf 14832345243) (lf 8389107741) (lf 9298167940976811278492) (lf 3277083)) (node (lf 56628540137507) (lf 116561924366530) (lf 127008828350631) (lf 3408249)) (node (lf 15906349229) (lf 16040730831) (lf 16040911023) (lf 116561655005256))) (node (node (lf 954862087519248530) (lf 66524279136309) (lf 122610379350219) (lf 140754603065534)) (node (lf 10805829787) (lf 4228341815) (lf 140202699612367) (lf 3424567)) (node (lf 26940786663461) (lf 114912455598217) (lf 598057) (lf 3408255)) (node (lf 16040452267) (lf 1008921229322191048) (lf 17248919761) (lf 1785946)))) (node (node (node (node (lf 630829) (lf 136355146301546) (lf 630829) (lf 630829)) (lf 3959840803) (lf 12544200348022960848916) (lf 16980582645)) (node (lf 972878684649324680) (lf 32439015923739) (lf 68725718605853) (lf 3260675)) (node (lf 6644129827) (lf 1144019321196232862) (lf 9445746397716005191888) (lf 3424597)) (node (lf 102815948431523) (lf 1053955576194228418) (lf 1071985919098699946) (lf 116560312827956))) (node (node (lf 3422724115) (lf 11363464596172608782356) (lf 9003002018649834291348) (lf 1153058410180837560)) (node (lf 981871590655615122) (lf 846779546229620890) (lf 139103053766861) (lf 3293455)) (node (lf 3557105701) (lf 14161600707) (lf 15772442819) (lf 3359083)) (node (lf 7315267629) (lf 14832738501) (lf 69826438324327) (lf 136351656640566))) (node (node (lf 46732801187861) (lf 105015777091751) (lf 16711885001) (lf 1153060608667254972)) (node (lf 12684861589) (lf 103916399665309) (lf 69825498701915) (lf 3309867)) (node (lf 127004935774371) (lf 127007486173379) (lf 1071983720075411622) (lf 3539321)) (node (lf 4228259887) (lf 14966972615) (lf 131407411994831) (lf 128656283091016))) (node (node (lf 12282159251) (lf 3825639465) (lf 121510733373595) (lf 141304359002361)) (node (lf 10671579287) (lf 8523341871) (lf 1144037465621479582) (lf 3522875)) (node (lf 101716168335497) (lf 972891882211803272) (lf 61030076801067) (lf 98967321215016)) (node (lf 8781505959783715651750) (lf 5704933395) (lf 140753462198480) (lf 2031736)))) (node (node (node (node (lf 1679533) (lf 139654620758136) (lf 1679533) (lf 1679533)) (lf 12148170915) (lf 134705007239381) (lf 16980549813)) (node (lf 10404224882845128286226) (lf 11584834533905444192282) (lf 68725987057741) (lf 3514795)) (node (lf 12013838499) (lf 4228259873) (lf 9445746397715736690848) (lf 3391835)) (node (lf 129204361715875) (lf 5436448837) (lf 7315742765) (lf 128654940913716))) (node (node (lf 3422773267) (lf 103916265447589) (lf 66526426865737) (lf 208915598639164)) (node (lf 6241361947) (lf 8389107771) (lf 123709890928797) (lf 3227925)) (node (lf 99517413499043) (lf 8338874188302428700867) (lf 7315677253) (lf 3309935)) (node (lf 11611234469) (lf 5436465227) (lf 69826438291503) (lf 116560715481146))) (node (node (lf 12147925139) (lf 855785096552530086) (lf 52233044189211) (lf 210015244632158)) (node (lf 1302559) (lf 139100905971885) (lf 69825364451407) (lf 3309873)) (node (lf 100617059360931) (lf 1646665) (lf 991335) (lf 3391869)) (node (lf 7449468967) (lf 53331750395977) (lf 140203773452495) (lf 1736788))) (node (node (lf 12416376981) (lf 101717107974313) (lf 999920078253867162) (lf 141304358969569)) (node (lf 14966579351) (lf 69823216672815) (lf 53332690051161) (lf 3440961)) (node (lf 828759099802173604) (lf 58829979607107) (lf 131407546245323) (lf 116559507521576)) (node (lf 11879702701) (lf 14295916739) (lf 140753461969072) (lf 136354072559706))))) (node (node (node (node (node (lf 1597587) (lf 136354475212896) (lf 1597587) (lf 1597587)) (lf 3691421747) (lf 1744981) (lf 2007267)) (node (lf 12416360585) (lf 16711622839) (lf 53332555817045) (lf 17249018081)) (node (lf 6509830173) (lf 140200551866543) (lf 12986944728738600452128) (lf 3260747)) (node (lf 1400875) (lf 129206375243971) (lf 131407411962027) (lf 128654135607336))) (node (node (lf 1433759) (lf 12550824099) (lf 134705007206549) (lf 141303956283577)) (node (lf 120407060603027) (lf 105015911276715) (lf 123709890978005) (lf 3244301)) (node (lf 12013887651) (lf 1441184869865881632) (lf 811075) (lf 3375457)) (node (lf 1053944579064430763) (lf 14027432139) (lf 15906726061) (lf 109963377180726))) (node (node (lf 10403111059) (lf 9002839869819446395028) (lf 15101272277) (lf 141304224522429)) (node (lf 10805813403) (lf 4094074925) (lf 9298167940976811344076) (lf 3162395)) (node (lf 98967590600869) (lf 117111747289283) (lf 1892455) (lf 3506547)) (node (lf 15906250925) (lf 14027448523) (lf 16040943791) (lf 136351925076026))) (node (node (lf 14295474325) (lf 1515577) (lf 12765570287955624935450) (lf 141304358756543)) (node (lf 4228112411) (lf 1135011022429847708) (lf 123710025195679) (lf 3522869)) (node (lf 1035923583082487970) (lf 119311039013063) (lf 6912811049) (lf 3539325)) (node (lf 16040468655) (lf 14027432137) (lf 16040960177) (lf 136353669906516)))) (node (node (node (node (lf 13423149193) (lf 136354877866086) (lf 13423149193) (lf 13423149193)) (lf 3959873587) (lf 12544200349672429731908) (lf 1859763)) (node (lf 828750302433935496) (lf 16711622825) (lf 68725718605909) (lf 3195139)) (node (lf 15100813469) (lf 860289795624386718) (lf 141302345490641) (lf 3342673)) (node (lf 96218878664867) (lf 129207314800843) (lf 1071986469458690218) (lf 100067638165556))) (node (node (lf 1204243) (lf 33538661834773) (lf 9003002018649834406036) (lf 1153058410180837560)) (node (lf 120409073901723) (lf 855787295844221098) (lf 121510733455565) (lf 3211535)) (node (lf 29139809902627) (lf 14161584323) (lf 15772475619) (lf 3514795)) (node (lf 4094009387) (lf 14027432133) (lf 16980484269) (lf 123157516910646))) (node (node (lf 7748434236364146507923) (lf 11437260579666835947542) (lf 136904298930377) (lf 1153060609204256988)) (node (lf 10805813397) (lf 68723570810925) (lf 9298154428528259072156) (lf 3178785)) (node (lf 56628540203047) (lf 113812943986883) (lf 131407143297191) (lf 3424633)) (node (lf 8707709976289488486564) (lf 13893198023) (lf 17114718415) (lf 1638472))) (node (node (lf 1237015) (lf 3825655849) (lf 122610379350171) (lf 140754602934462)) (node (lf 10805829783) (lf 4228341791) (lf 140202699612319) (lf 3359035)) (node (lf 97318121824421) (lf 972891882211819716) (lf 1925227) (lf 3441023)) (node (lf 12819226791) (lf 1728595) (lf 17248919729) (lf 1835104)))) (node (node (node (node (lf 147339658756124) (lf 138554169589866) (lf 147339658756124) (lf 147339658756124)) (lf 3959840787) (lf 12544200349672429617172) (lf 16712114389)) (node (lf 972878685320429704) (lf 11584834534455804051498) (lf 53332555767885) (lf 3350935)) (node (lf 87650737709102135901454371) (lf 1144019320927797406) (lf 8302034753247350751392) (lf 3490133)) (node (lf 129204227498147) (lf 1053962173398212802) (lf 1941613) (lf 1474612))) (node (node (lf 5570207763) (lf 11363446580124630417428) (lf 1777753) (lf 2072701)) (node (lf 1286173) (lf 855786745484361882) (lf 139103053766813) (lf 3326223)) (node (lf 3557138469) (lf 15235342531) (lf 15772442787) (lf 3391851)) (node (lf 7315234853) (lf 15906480325) (lf 69826438324303) (lf 138550679928886))) (node (node (lf 1243022086335799314) (lf 105015777091735) (lf 1117015867454554312) (lf 1139544861982818492)) (node (lf 14832345237) (lf 139100906021045) (lf 53332690034719) (lf 3178801)) (node (lf 100617059377319) (lf 113263121064130) (lf 127008761233574) (lf 3187075)) (node (lf 7449485359) (lf 16040714439) (lf 131407411994799) (lf 136352864600136))) (node (node (lf 12282224791) (lf 8120639541) (lf 122610245066955) (lf 17249067261)) (node (lf 12819095707) (lf 8523341855) (lf 1144037465621381278) (lf 3350935)) (node (lf 101716168319113) (lf 1663051) (lf 13355938164705535475786) (lf 100066832859176)) (node (lf 1450033) (lf 6107586627) (lf 140753462198448) (lf 2064508)))) (node (node (node (node (lf 13691617436) (lf 139654889193596) (lf 13691617436) (lf 13691617436)) (lf 12148170899) (lf 134704738771141) (lf 16443416757)) (node (lf 10404368998033204142098) (lf 105016045559979) (lf 68725987057693) (lf 3547567)) (node (lf 15235063971) (lf 1441185969646010416) (lf 9445746396616225063072) (lf 3490139)) (node (lf 129205167055019) (lf 6241787981) (lf 8389501005) (lf 136351522422836))) (node (node (lf 5570256915) (lf 103916265447573) (lf 66526963769417) (lf 1711436585126035516)) (node (lf 2214830101) (lf 33539064504365) (lf 139103322218701) (lf 3277077)) (node (lf 99517413531813) (lf 5704818755) (lf 7315677221) (lf 3482023)) (node (lf 12684992683) (lf 6376005711) (lf 13503516619794991923246) (lf 1523770))) (node (node (lf 14295408787) (lf 855785096552530070) (lf 51133398278171) (lf 210015244632126)) (node (lf 2214846491) (lf 139100905971869) (lf 69825364451359) (lf 3375413)) (node (lf 127005338427555) (lf 5436416069) (lf 843849) (lf 3416479)) (node (lf 7449600047) (lf 1513254010252525640) (lf 140203773452463) (lf 119860995244116))) (node (node (lf 14563860629) (lf 12416639157) (lf 999920078253801626) (lf 17249067233)) (node (lf 14966841503) (lf 69823216672799) (lf 53332690051105) (lf 3522881)) (node (lf 792726454291169416) (lf 12175328513094859710530) (lf 131407546245291) (lf 1376296)) (node (lf 11879702697) (lf 14295916691) (lf 140753327751344) (lf 138553095848026))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x1fd43ee843b0fdd 0x9c413b878e9043 0x1f3a411c2670486 0x1dda412c7ef087e) (w 0x1a4218482784f6 0x20ae0ad85569053 0x25a416c1550aad 0xcb42c6482f8506)) (q (w 0x1a6c3b048318662 0x20d635780249067 0x9434787590d5d 0x53e0a6814f0006) (w 0x181c1a7838b0679 0xb2c31d434f8c12 0x20e617c865e906f 0x195a415c60f1055))) (q (q (w 0x13b423d483b8c36 0x16a400f483d871e 0x1d5c385483f8b56 0x1dac37447038e06) (w 0x1a2c3ab86a29083 0x21160018843802e 0x211e29a83910b25 0x1a92345c68b0005)) (q (w 0x7a348c0170d22 0x163c2ca81cd075a 0x212616d883e8d4b 0x210a425c4b5003d) (w 0x184a421c003026e 0xee42c6484d8a5e 0x2146058847c909f 0x214e15880ff08f9)))) (q (q (q (w 0x104242ac3ff0c25 0x19dc335485780a2 0x193a42dc5cf10b3 0x182c157485d875a) (w 0x218633d866a90bf 0x1cd2431c1f30059 0x21963ad87358ed6 0x14942cc88370aee)) (q (w 0x14942cc857690cf 0x21ae30c861290d3 0x1652436c5c10b29 0xf5c431486f8342) (w 0x21761d5885c90e3 0x21ce10482c30465 0x98243ac6870c55 0x1bba43bc2190502))) (q (q (w 0x21e614b86ef8d42 0x18f243dc4450c55 0x1dac3b4487d8916 0x18c2440c74b10ff) (w 0x1c4a441c6190516 0x1a7438b48858ebe 0x86413e82608d3b 0x220644086248e2f)) (q (w 0x1a64443c74d0c49 0x1b9a389c7131113 0xe4424146e78d3e 0x223615d82969117) (w 0x197a444c8890dc1 0x154a447c6a10ed2 0x135433048918b66 0x186414086309127))))) (q (q (q (q (w 0x225e43f86de912b 0x1d3444cc75f0eb9 0x22762e4866c9137 0x17da44fc3470855) (w 0x1dac3a048a18b92 0x18f2451c6050dbe 0xa0412f48a5857a 0x186431648a78432)) (q (w 0xb5c15848a98502 0x1a843b486609157 0x1d6436446a18dbe 0x9404f86af0d93) (w 0x1da610d82b08d5f 0x22b633083c50cbd 0x18aa457c0ff062d 0x1d4437e48b18c32))) (q (q (w 0x1d5c36348b38e9e 0xc5c0f582b48d8f 0x1a6e34d874e916b 0x1ba6374876b0df1) (w 0x1cc237cc5af003d 0x1d7c37047318ebe 0xf061e0865c8dc3 0x1c5a3a7c1ef0059)) (q (w 0x1774335471782b6 0x22e61eb85fc916f 0x22ee11083050561 0x1b8a45ec15b0aa5) (w 0x16b437c48339066 0x22fe419863c8df3 0xada2ddc5bb0cb9 0x183c2c748c18162)))) (q (q (q (w 0x231616182989187 0x1c9401286970d6d 0xf061df83c08d2f 0x198235bc4370c61) (w 0x170c430472585e6 0x232643f875a918f 0x14bc2a848cb8c72 0x1864146862c919b)) (q (w 0x23462e48552919f 0x1d34469c2710c49 0x235e0ff85fc91ab 0x154246cc3eb06e5) (w 0x114428e48db86a6 0x212e25b884a91bb 0x237e2af85610ef5 0x237c3e9856d0f09))) (q (q (w 0x23862e685fc91bf 0x16c2471c3b50699 0x23961dc801f0982 0x154a473c85d0725) (w 0x23ae2e688e982be 0x149440785c11029 0x131437c48ed8a46 0x23be30d86530ca2)) (q (w 0xb8a478c3fb08f9 0xd32171c2e50032 0x1cf2172c32d0752 0x942df86b50e46) (w 0x1cf6165863c8b7f 0x1a2a479c5990c71 0x1a8c00b468b8d1a 0x82415d82328d1b)))))) (q (q (q (q (q (w 0xc8247ac2770d47 0x81c12748f78576 0x1a3e3ac868e91f3 0x18b247dc5990c75) (w 0x83c12748fd8d02 0x1a7e34f86fe91ff 0x193a37fc5390c25 0x19dc32849018cee)) (q (w 0x241617888929207 0x194a483c3950905 0x5842ab49098956 0x24360b0855a9217) (w 0x982487c28b0c59 0xd042074911850a 0x245615c863c9227 0x245e00280070a71))) (q (q (w 0x24660458085009d 0x104248dc52f0b19 0x1a7420747138e26 0x1d44376491d8ee2) (w 0xada48fc76f0ddb 0xc6428249218b0e 0x249610382329247 0x18f2493c1350465)) (q (w 0x1d7439e49299192 0x18f234cc74d0d32 0x1134315492b8586 0x18c2497c617125b) (w 0xab42414931850e 0x24ce3088391108e 0x241a432c8650af1 0x1cb249ac0070162)))) (q (q (q (w 0x1ac4012472d8e5e 0x1400484048d63 0x24de178865e880b 0x154a49cc6850a39) (w 0x8ac309493b82aa 0x24fe2e4866a927b 0x12c05949418cee 0x1c02389069287)) (q (w 0x1d84376824e920f 0x81c39e8269128b 0x1cca4a4c2f3128f 0x1a0431547338ea2) (w 0x884309494b8c2a 0x253e2e9866a929b 0x154238ac7510e29 0x121445249518b82))) (q (q (w 0x18fe3b0863e92a7 0x1be24aac2090465 0xcb41ca495781aa 0x1ab63ab86ac92b3) (w 0x20324adc0cb0901 0xe524aec5230a4a 0xce623e847f0672 0x257e00380091279)) (q (w 0x1e924b0c55f0f9d 0xb824b1c209040e 0xa3c3164965838a 0x19ba4b4c61512cf) (w 0xfc4489496b861a 0x19ec31549138872 0x7fc2e885fc92db 0x25c6183866c92df))))) (q (q (q (q (w 0x1d0c30249738ba2 0x83c176824c8e87 0xfb24bbc26f12eb 0xaf43e249798766) (w 0x25f607f831492f7 0x25fe00d801d05c1 0x260625f84c1003d 0x260e26284c3003d)) (q (w 0x17e24c2c30310e1 0x261e1ab83c907ae 0xc42485c5331215 0x7a188c313004e) (w 0x11ec0e680cb10ba 0x12c432988f10627 0x584132498987f6 0x83c17c82989317))) (q (q (w 0x263e0ad825c931b 0xadc15780cb0d49 0x264e2ae87e29323 0xaba4cac5a50b19) (w 0x16d432e49978342 0x1d7c3ae863a9333 0x266e1a885508ebb 0x18e24cec00d06e9)) (q (w 0x115404b499f8916 0x48415749a1801a 0x3404749a38246 0x269e08d8144934b) (w 0x1b602180c900d9 0x18d24d4c4550c65 0x14411a463588aa 0x26b615c82ae9357)))) (q (q (q (w 0xaba4d7c19f055d 0x1a3c00148c39186 0x26c624587de8d1f 0x1aae00b87230d55) (w 0x19824d9c0c50469 0x26de17f89b589b6 0x7760ef81dd0499 0x127c4dcc2d10c79)) (q (w 0x26f60e081a49377 0x1942356c6ad0049 0x66415749bf8c3a 0x16942d3801e9383) (w 0x271607c82b09387 0x60a3aec75d0e99 0x15a43e649c7801a 0x1cde3af87369393))) (q (q (w 0x8cc371c7510dc5 0x273600680989397 0x18924e7c4550c61 0x18924e8c7610d36) (w 0x1cfc39c475d8eba 0x1cfe00683728e73 0x17fa4e9c52f0ab5 0x16324eac5f7079a)) (q (w 0x114c31949d7871e 0x276e00e82e893b3 0x263a4eec0d909a2 0xea44ac49df8442) (w 0x269e0de89a692b3 0x23aa436c52f10d9 0x186448748eb8a66 0x22ae10d88aa921f))))))) (q (q (q (q (q (q (w 0x262a4d0c28f1341 0xa3c4d4498b8446 0x18d614786349353 0x241a49ac4031269) (w 0x14dc43749078806 0x1a4e349800290df 0x5a001c6950005 0x1a9c00b46958d52)) (q (w 0x1a9e3598024802f 0x45a012c6b50049 0x1d0430241178da2 0x1ace3a286048d53) (w 0x1c7a302c7470c09 0x1c0437a46b58e5e 0x1bd63b5871a8da3 0x1bc2354c76b0d51))) (q (q (w 0x1d7c38e46f18ebe 0x1c6e3af87428e03 0x1aca08bc751022d 0x1d5c36946b38ea2) (w 0x1aee3ac86ba8da7 0x1af2382c7590e09 0x1d2436146bd8e92 0x1a4e3a486928d87)) (q (w 0x1c1a36dc73b0db5 0x1cec00147078e76 0x1a5639d86948007 0x92353c73b0d4d) (w 0x1bdc36040258e46 0x934374831e8d83 0x83c176826f0296 0x16340e085948def)))) (q (q (q (w 0x1c7e1c8833c8e3b 0x1c8e1048275124d 0x91c12281c90281 0x12cc38e801e8e5f) (w 0x4d4439473b88da 0x1d0e03480928e83 0x1cea3a2c1bb0b1d 0x87c42a473b895e)) (q (w 0x10c406b842a8e8f 0x1d24266842a8e93 0x1d5e3a0878e8ea3 0x1ea3acc5310aa1) (w 0x14d4309475f81fa 0xa4278476b87fa 0x87430944f189ea 0x9c27b44f58a6e))) (q (q (w 0x249e17c866090ab 0x23ea4f0c7250f49 0x279640c89e3857a 0x19824f3c0f90165) (w 0x27864f089e985e2 0x16324f5c3d506b5 0x270c2c749ed9386 0x57c2ad49ef8342)) (q (w 0x7b40f8812a93e3 0x27d62b5878c93e7 0x27de405848b1001 0x1fc24fcc36b0bf1) (w 0x15ac3bf49fb8aba 0x27fe0d0899093fb 0xdca500c2bd063d 0x1ff2501c3cb07aa))))) (q (q (q (q (w 0x1642502c8070916 0x83c1264a078326 0x1fbc26a87ec9413 0xaec3914a0b8ff2) (w 0x1dd413687768e47 0x9cc13c878e941b 0x9dc3ba4273941a 0x1aec02b4a0d84f6)) (q (w 0x1b2441a46bb906a 0xbc43508722941f 0x27d64fa881c8d43 0x1dd2508c5230fe1) (w 0x15844074a138ad6 0x125c1a1840e942b 0x282c35087f8942f 0x286638d876c8d43))) (q (q (w 0x1a843bf4a1b924e 0x287636186b08d43 0x18b2350c6a10f2d 0x283c04e4a1f850e) (w 0x1e0c2b588069443 0x2896104871a9447 0x1f9a513c9fd0fe9 0x18aa514c77d0ad6)) (q (w 0x28b63c98a2b88aa 0x28be34586b900ad 0x1f3a518c6df0e45 0x28ce20783411456) (w 0x18ba51ac56b0f09 0x1af400b4a37889a 0x28ee2d1864e9473 0x113451ec2870c5d)))) (q (q (q (w 0x29061eb8356947f 0x1b2a521c2f9049d 0x27c02c86cb8d7a 0x2e401980df148b) (w 0x291e11a82990642 0x8ca524c72d0a05 0x140a15fc2bf0266 0x1a4a1eec48907ba)) (q (w 0x1c54207448987f2 0x82415f4a4b8682 0x293638583de857f 0xd2c00f832d12b5) (w 0x10bc2198449076e 0x7341fd86150962 0x120402189e692b7 0x256c06a801f10ba))) (q (q (w 0x193c0e683fb1312 0x256e30a84b10ca6 0x256a527c3d112b1 0x20fc328495b8526) (w 0x294e0198a4494a3 0x11f252ac6e30e45 0xc4e329864f0626 0x1f7252bc1db0d5d)) (q (w 0xaec523495b92b6 0x1dbc371820905e2 0x1dcc34f876d0de2 0x1a844ad87f6948f) (w 0x14421b842e92b7 0x1b8c34d82350c4a 0xc4c26989e894b3 0x296e30d84b107f6)))))) (q (q (q (q (q (w 0x296c3b78a0d14b1 0xae41fd82090f12 0x296630d84b10ca6 0x1dbc371813512a9) (w 0x186c25886530572 0x27a4269898894b7 0x186c258864f14b6 0x262652c827514b2)) (q (w 0x15e252cc56b0ef9 0x2624514459b8b36 0x15ac40d498993ea 0x2ec14c4a298f16) (w 0x26245144a5b846a 0x283a4adc6a112b6 0xc7c019809f03a6 0xaec14c8297046a))) (q (q (w 0x1dbc371820905e2 0x1dcc34f876d0de2 0x262602a823483a7 0x7e2507c2090582) (w 0xcc04f86cd0db6 0xc7c14c82350046 0x82417882bb03a6 0x1dcc34f876d0de2)) (q (w 0x8e3b786e3141e 0x74e15d81050641 0x25540e981370045 0x1b8c15d82f108b2) (w 0x8e3b9869f0ede 0x74e29b81970b1d 0x1a8a36dc1350efd 0x29763b786a38dc6)))) (q (q (q (w 0x24da52fc5250fe5 0x27a236dc6db14ba 0x297609a86a30ede 0x7142fb4a618efe) (w 0x194432784b705c2 0x298e14985b30c2a 0x28ca532c4b70df1 0xfbc190850109fe)) (q (w 0x1b9404d869d08fa 0x194c15c89550532 0x1a8c37986fd14ca 0x2984269865b14c6) (w 0x1b6c09a86150412 0x185431646a38efe 0x295a351c6a304ce 0x8d414c829700a6))) (q (q (w 0x136437086f1141e 0x197c330874d09b6 0xbc415d80230c4a 0x82422c87890876) (w 0x1b6e21d86248047 0x1c2372c3c10a05 0x287612781dd143a 0x28ce35181350045)) (q (w 0xc8428086250fe9 0x1b9c37087550df6 0x8c52e8a3312aa 0x8e17882bb0d46) (w 0x8a4aac09b08f9 0x15a43bd4a3384ea 0x28cc506878894bb 0x2a011c6a30046))))) (q (q (q (q (w 0x1ee2351c223044a 0x185450f4a3385da 0x1a8401187f894c3 0x4840d1402392b6) (w 0xfcc1fa868e8d43 0x8e01187f692b7 0x2e435686cf0211 0x3a40ed83c50213)) (q (w 0xa5c32f86610642 0x1bbc43f86fb0532 0xbc410486df0dc2 0x2012367c2750576) (w 0x1b3c3914a638b6a 0x8c40586cf8f06 0x18542b68a2c8047 0x2996292879c945b))) (q (q (w 0x1dd45098a2d0f3d 0x1b92011c0230f42 0x1b8c3a046e589b2 0x28b649587611427) (w 0x14c2084a678932 0x4bc4ad4a6987ea 0x27c02a82390822 0xb0c41a86c914d2)) (q (w 0x1d8437187150412 0x27a535c4991256 0x824507823500a6 0x11644108a6a94db) (w 0x136426d877f080e 0x29be02a823894d7 0x8e4208811312b5 0x20d4366809f00aa)))) (q (q (q (w 0x1c5422c8a690d4e 0x76c14c87610dc6 0xb0c10486ef052e 0x198426c84db0cbe) (w 0x1264495875b10fe 0x29ce2ba818a94e3 0x1b3453682670c65 0x29ac53884370d4e)) (q (w 0x19840ed84db09b2 0x21fc14c82970cbe 0x1d843ad86e30dde 0x82416184991256) (w 0x29b414c4a6b88b2 0x1d843ad86e30dde 0x21e436f4a718412 0x1a3443cc2bf0362))) (q (q (w 0x24ac31d84a10946 0x1a9c35686cd14e2 0x1a32538c2090586 0xa642508a6d0d8e) (w 0x1bc450782bf1256 0x1dbc3b686e31132 0xb0c53888ad14db 0x14c11c4a718412)) (q (w 0x62c0088133013e 0xa6414b81150aea 0x1d6c37186b30dde 0x29c2008c2090ec2) (w 0x4ce3c1845904ea 0xa5c2baca130de5 0x29c610482c303b6 0xb0c5388a6d0cbd)))))))) (q (q (q (q (q (q (q (w 0x116409982750412 0x15d414c41338f06 0x15d610482c301d2 0x284e3308a130edd) (w 0x1e0c09982750aea 0x4ce01182f114d6 0x1e342bac27514cd 0x4ce01181331016)) (q (w 0x1a5401986cd013d 0xafe10482bf046a 0x28fa2b9c5730315 0x28e402c4a3f8c2e) (w 0x21e610488789473 0x1b8c37882bf0531 0x29c432f876f0eda 0x127443c8691106a))) (q (q (w 0x824161892b0c76 0x296a15fc4d909b6 0x1d843ad86e30dde 0xafc50949bb9376) (w 0x1af402c4a1388b2 0xcc26d8a4494b7 0x21fc11a82990cc2 0x1d843ad86e30dde)) (q (w 0x116410482c31426 0x82416189ba9427 0x28e2522c2bf1377 0x1bc411a82990066) (w 0x19843b7876d0dc6 0x18ec24e8879148a 0x26ec10482c31256 0x284e4dd8a12948b)))) (q (q (q (w 0x9e43fa8617146d 0x1dfc3ee8a1304ce 0x284e099802305e2 0x129625286950e41) (w 0xa6411a86e30de5 0x21e425280bd018a 0xb0c495863b074a 0x3a435747218412)) (q (w 0x22b405d803314e2 0x8d414c865f0cc2 0x1d6c37186ef10fe 0x82416187210ec2) (w 0x284c3c182f104ea 0x1abe09984590046 0x28ca390c44d085d 0x1fac30b844d147a))) (q (q (w 0x1abc3c6856b103a 0xe404f48798266 0x28fc3dc40e581ca 0x1a5436680e5049e) (w 0x24ac31d81b1093a 0x1bbc3b38299052e 0x1d0436f86e71082 0x21e44dd856b103a)) (q (w 0x116410480230586 0x1abc3f5878d1016 0x28fc40e40e58266 0x9e613582790f72) (w 0x1abc3c687eb01ca 0x232433040e58266 0x4ce24584d51256 0x198224ec0d30131))))) (q (q (q (q (w 0x1b9c43f8767057e 0x26ec09987410dbe 0x24aa15fc02305e2 0x1d9c14c866108ba) (w 0x1b7c37386ef10fe 0xafc3fd82f10e82 0x39410480230586 0x1e041788132857f)) (q (w 0x8c15f845d8f06 0x12644d842bf81ca 0x117413a82be8d5f 0x202a15fc0e50046) (w 0x27dc516445d8aea 0x11743f582790f1a 0x8c07282bf0f1a 0x3961d383ec8047))) (q (q (w 0x36a13cc5a10c75 0x83c52142bf80c2 0x8e011879688bb 0xb1431d81b1052d) (w 0x15d60c3858e858b 0x1a4243cc2bb0531 0xb044d949b1874a 0x14c0748a568583)) (q (w 0x82411a8299052e 0x284e2d7883a9367 0x2042160c2090581 0x3242194a2d8aca) (w 0x1fcc46687f0946f 0x28f61bb858c919b 0x1412521c1630ab5 0x12021cfc509073e)))) (q (q (q (w 0x15ac3c5450981f2 0x299e380846a94af 0x291a535c5370c25 0x8943094a4784ea) (w 0x142423d42258806 0x29b61e783948a13 0x1aca538c3ff0015 0x185c4984a758a46)) (q (w 0x1bd43934931889a 0x8c34087f68e4f 0x11343184a77944e 0x291c3304a798c2e) (w 0x291e20382f10266 0xa6253dc3fb1415 0x1b8c377823514a6 0x26ec52287610eb6))) (q (q (w 0x135426d82f104ea 0xb0c1048407148e 0x20cc11a49bb94ee 0x20ce419892a948b) (w 0x256c04f812f14dd 0x1b54366801107ea 0x1b8c01286a7106a 0xa5c0ed82990ec2)) (q (w 0x3a4104875b0dde 0xa6433088ad0cbe 0x24ac3ad86ef10fe 0xbc409987dd0932) (w 0x29dc16182091376 0x3a644c86ea8023 0x8d2008c0110efd 0x4542b9412f8dc6)))))) (q (q (q (q (q (w 0x24ac52a8760822b 0x4600886ce8267 0x186c1fd84b1085d 0x1a0400889f48ae7) (w 0x8e0088023103e 0x12144fb83fb085d 0x163c093800a8d9f 0x170429786131062)) (q (w 0x10ac02f85611026 0x185c242844d0d9e 0x202c24c87eb07f6 0x18ec4f2859713ee) (w 0x1d0437387671256 0x1e342b5881d0586 0x443c6802304ea 0xcb41d4834a8047))) (q (q (w 0x8e01187968d9f 0x1c6a373c48d081d 0x1494354452b8a56 0x256e227862a8e83) (w 0x26ee19983cf06ad 0x13824f2ca190cbd 0x1a0c31544e18d2e 0x27d622986978c2a)) (q (w 0x1d9a302c69d0c09 0x2f4252469d8da2 0x223e447875a8da3 0x6b608981ad0315) (w 0x1972523c3f108c9 0x17042a94a5389ba 0x137626e85ba94ab 0x2a2ddc00d06e1)))) (q (q (q (w 0x972537c5310a66 0x82c38d4a778502 0xb3c13c4a7d8a52 0xb3e297895084f3) (w 0x7a421c1311085 0x11f424180d90756 0x180411949518c12 0x81c4a2883694ff)) (q (w 0x6fc15b494585e6 0x6fc1744a818562 0x33415a4a83856e 0x2a1e1f5851e950b) (w 0x1202544c32b06b5 0xedc3274a8b8152 0xb6416d8983003e 0xb7416f801e951b))) (q (q (w 0x6c00c85b0951f 0x2a4e07981109523 0x1d6a54ac3d10901 0x226431c4a978d52) (w 0x2a6e0f785529533 0x44254ec5a30b19 0x3be04c809501de 0x18ba54fc4530c55)) (q (w 0x14a4345462f851e 0x17340b245278a4e 0x216a345c5510aae 0x3e41594aa189d2) (w 0x14f42074aa381fe 0x226431c88850e36 0x2a96179824c8a7b 0x163a34cc6990c49))))) (q (q (q (q (w 0x77432f4aa7833e 0xb1c11942fd85fa 0xb0c3ae4137826e 0x2aa6272866e858f) (w 0x1b6a17dc2fb1369 0x16643ae4aab9136 0x18fe359863e955b 0x1194175809b0561)) (q (w 0x10ca557c4d50cc2 0x3ac3304ab187f6 0x1ab217fc2ff049e 0x291431d4ab38b6e) (w 0x2ade44d88d2956b 0x138633088ad09c1 0x23da55cc33f0d25 0xc8247bc26905da))) (q (q (w 0x2622459c6251166 0x69415a49898592 0x2af6165831e9577 0x8cc126816d82da) (w 0x1dcc37186ed0d3e 0xbcc10382690ede 0xc1c15b4abf8596 0x7cc18b4ac1833e)) (q (w 0x2b1621e86249587 0xada563c6770cdd 0x12644954ac9833e 0x2b360ac85589597) (w 0x2b3e1f8848f0821 0x18f2568c28d048d 0xb5c1244ad3891e 0x2b5e33e88b095ab)))) (q (q (q (w 0xf7a56cc4e90cd5 0x1c6a1dfc50b077e 0x1bea285c21307ea 0x7bc0b34adb9132) (w 0x384071866095bb 0x1764276867281c3 0x11ec1ec858c81c7 0xe3c2e2858c95bf)) (q (w 0x2b8e182866c95c3 0x146a572c5b50cbd 0x3d405a4ae78bca 0x2bae33b866c95d3) (w 0x2a9e29785d7154d 0x8da419c83310e5 0x155211bc1310416 0x210a2aac52f0b82))) (q (q (w 0x1902421c343067e 0x19e432746418596 0x924145814090e7 0x33405a4aed848a) (w 0x2bc60de81a295df 0x193a579c2dd1305 0x32c0594af58d0a 0x2be61d4839295ef)) (q (w 0x10aa57dc44b0121 0x2bfe1a48afd8896 0xaca580c3b70695 0x1412581c0d9019a) (w 0x932582c1070936 0x1b32583c20704d2 0x23c2383c37f0e0e 0x29fa54ac3fb152a))))))) (q (q (q (q (q (q (w 0x8443494a7f8a7e 0x187c1224b098a16 0x182c1204b0b80d2 0x75c41a42418496) (w 0x92e32f88ad01c2 0x1894280c5010641 0x1d843b3869b0d3e 0x13fc27e88b2961b)) (q (w 0x154a27ecb0d0c7a 0x110c28a48b382b2 0xb7c3294b0d87d6 0xb6c37c4b0f907e) (w 0x2882588c6530c9e 0x11ac23180e7017a 0x1be416c865088d7 0x130658884c11302))) (q (q (w 0x2c2a510c0c70169 0xfdc2444b138436 0xee406c801e8913 0x1ad635a8770962b) (w 0x2a58bc53f0e35 0x2c6e1138b198452 0x2c7616982d5003d 0x97a58fc1a10b25)) (q (w 0xaba56ec26115ba 0x18b2590c2d70436 0x2a241ba4b23850a 0x1a42174a8986e6) (w 0x10403d4b258c3e 0x184a593c099012e 0xcc458040498092 0xcc6198834a9653)))) (q (q (q (w 0xc82595c0b10901 0x15c432e4adb95b6 0x1504207457188c6 0x2cb605882b48a83) (w 0x193a597c6790ca5 0xe4423d4b318c2a 0x2cd615e863a9667 0x184a428c40310a1)) (q (w 0x48415b4b378802 0x2cee52587609673 0x2cf61bb85970b19 0xb3459fc4a30c79) (w 0x2d0e10382349683 0x1c925a2c28f0c61 0x4640a24b4789aa 0x20da5a4c1850306))) (q (q (w 0x86453b4b4b8ec2 0x2d3614089ce94ef 0xd320d9c1b303f1 0x126431c4b4f8656) (w 0x2d4e36f823296a3 0x9425aac00906ad 0x9425abc7610dda 0x7540fc4251840e)) (q (w 0x27320eac321064e 0x2d66144844b00d2 0x97247fc2ed11fd 0x187c1244b5b82a6) (w 0x6842c74b5d80d2 0x2d86225842e96bf 0x2d8e30e82d70cad 0x18c20a0c11b0281))))) (q (q (q (q (w 0x48c0b24b65851a 0x2da61798b0696cf 0x20b25b5c2c30c75 0xa24123482d86ae) (w 0xb0c55a4b6d80d2 0x1264555863896df 0x884182825c9557 0x2496134892496e3)) (q (w 0xbe45044b738596 0x2dd602f804e9413 0xdd25bbc8db0059 0x2bc25bcc3710792) (w 0x7a43504af18236 0x4560d881148d43 0x2c7a0d8c5d313a5 0x187c3a349d38a6e))) (q (q (w 0x27c629989f08e8f 0x251258fc5cd1165 0x1864576494584d2 0x4632c801095db) (w 0x132a584c6011611 0x7a263c4c70036 0x8b400844cb8192 0x16642e187f28023)) (q (w 0x2df60f8802c96f7 0x21c25bfc5610efd 0xebc1a64b8181f6 0xb25c1c37106e6) (w 0x2e1627484eb0ba2 0x1f625c3c6150fed 0x113c1b74b898abe 0x2e362e7802c9717)))) (q (q (q (w 0x19aa5c7c5db0cd9 0xc2c5c74b918bb2 0xadc0908166971f 0x3541744b93850a) (w 0x181c0cf8990972b 0x55c12e49918c16 0x3341da84d0972f 0x2e66172848308f6)) (q (w 0x2e6e1b283690775 0x1abc3f0848f0ff5 0x19bc5c0866a8d5f 0x2e7e02380b2973b) (w 0xd6a5d0c01909a1 0x2ca5d1c36f0666 0x2e96241847b019a 0x1dda5d3c0fb061d))) (q (q (w 0x2a5c31c47578eae 0x2ea61d58394952f 0x1e3a5d5c6190f2d 0x16fa5d6c791041e) (w 0x197423181df0786 0x2ebe43f86f50cc2 0x27a25d8c8991669 0x2ed659a8bb39192)) (q (w 0x154c2a883d50e9d 0x21a25dbc0ff0c0e 0x1db43314bb986ee 0x21fc49b4bbb8e36) (w 0x2efe0aa8180977b 0x1c925e0c8c91669 0x97a5e1c75b10fe 0x2f1630580fd01fe)))))) (q (q (q (q (q (w 0x2a5e1cbc30c71 0xf1c072407380e6 0x2f1e07d804e81cb 0x19aa5e4c5690f25) (w 0xc2c0164bcb8b9e 0x9c43c74bcd861a 0x3dc23e4bcf8f3e 0x2a415a4bd181fe)) (q (w 0x18e25eac60b17a7 0xf3c2a84bd7891e 0x14642f6851697b3 0x2e7e07a8b9e97b7) (w 0x2a5eec5df0ce5 0xe340d24bdf844e 0xccc1c9438d8012 0x2c3c3274be1879e))) (q (q (w 0x14dc0f581a2961f 0x12025f1c58d0b22 0x12f400f4be5895e 0x3fc4e244b98972) (w 0x2f9e0668b9e938b 0x9842ab8b810aa5 0x2b9e2f18ae69703 0x23ca5f4c83f0b1d)) (q (w 0x72c1204beb8932 0x3641734bed839a 0x2fbe58582470392 0x181c1db83b90865) (w 0x13bc0164bf18c1a 0x9225fac4ed17e7 0x7240a24bf78396 0x2fbe0348bee97f3)))) (q (q (q (w 0x18442174bfb84fe 0x187c06880d31616 0x4ec0054bfd80d2 0x18441fe83ff048e) (w 0x12bc00f4bff8c3e 0x168c2c84c018966 0x30161a985589807 0xfd40a74c078b96)) (q (w 0x3dc577414f87e6 0x28d2577c2b5055e 0x17c5b04a358aba 0x17142e3802c9813) (w 0x197c45685be9817 0x303e13d877e981b 0x3046133806917fe 0x3044609c2770f2d))) (q (q (w 0x305613887aa9823 0x177433983d50ab5 0x1dc0164c178c1a 0x184430689f31833) (w 0xadc0658ae89837 0x262c60d811b055e 0x154c1eb83fb0c22 0x1fc4485860d02c2)) (q (w 0xffc1fe800b0aba 0x5844858553130a 0xffc1fe800b0c1a 0x27f2485c55d0fe2) (w 0x24943cb89858276 0x4b408d82b50572 0x1fdc4c18b6295d3 0x81c2cb85990f2e))))) (q (q (q (q (w 0xfbc29286b30af2 0x61c0d081950fe6 0x1b8c39b8ae90256 0x1fe432f876f0eda) (w 0x16cc438830901ee 0x184430685530aae 0x1fc41ff83fd0016 0xbac48587ab0aba)) (q (w 0x2c0aa89fc95d3 0x15743f883ff07fa 0x81c3548b529837 0x4ec15787970572) (w 0x21925a9c12d0236 0x219629288fb0b32 0x2e6c2f4834906e9 0x1be44c1864f003e))) (q (q (w 0xae443287f705b6 0xf5c1ab85b30c12 0xf9c4ce4b9b87fa 0xac4050801f0692) (w 0x4ac0c381951736 0x1fcc1cb852516a6 0x1dfc58f85c1005a 0x2ba41eb83570ad6)) (q (w 0x10dc60d85530aae 0x1fc448587ab0c4a 0x18441f7860d0aba 0xffc1fe800b07f6) (w 0x1a1426043979822 0x166453d87f70983 0x61c30485790cba 0x2c0d087f30a4a)))) (q (q (q (w 0x242e32c83ff07fa 0x16cc2da85530fe1 0x1d3439b860d1216 0x4841cb874b10fe) (w 0xff400581a10fe6 0x19dc588490b87fe 0x654304898315d3 0x1fe41ff83fd0016)) (q (w 0x13a40164b539216 0x19fc336866b0612 0x267c2bc87ef0b66 0x1fe45a987f70b32) (w 0x6843f985251216 0xfec3f681870336 0x22641ff83fd0016 0x242e1cb874d0e6e))) (q (q (w 0xc1c33f8ad90059 0xad415787ef01ee 0x23ec2cc82b9133e 0x19ac33f87ee95b3) (w 0x165c1c983d1133e 0x1fcc2c785a510de 0x1fb4308860d15b2 0x18ec18489ac95b3)) (q (w 0x173c2e88b7b005a 0x2c1fd861115b2 0x1d3444c83ff07fa 0x260a4d6c90b072e) (w 0x2ba44778ad985b2 0x18244d687f70cee 0x3d44c587f0935b 0xb6c3f980b50b6a))))))))) (q (q (q (q (q (q (q (q (w 0x16cc15782b713fe 0x224c32e87ab05d6 0x13043f78a0b0e4a 0x2c30886090c1a) (w 0xfec3f683ff07fa 0x17044fd4b538ff2 0x18ec3f985970b1e 0x15a43e74b7b91f6)) (q (w 0x163c5ed84431737 0x6bc3464bdb8c1a 0x124c22d86ad0af6 0x14942cc88f30b72) (w 0x29ec26f8bdb0fe6 0x198405b85b309a6 0x2d4510865f115a 0xad415780f705d6))) (q (q (w 0x1fdc5bd82b915de 0xffc308860d16a6 0x21fc3a687371132 0x1fb448583970e96) (w 0xe5e4d687f907f6 0xb6c22dc2d9003d 0x182403582488927 0x3dc05a490b8c22)) (q (w 0x177c33649ad856a 0x4ec47a87969443 0x14ec3594aef825a 0x1b8c10488f50a77) (w 0x20940818b5896a7 0x2dee17886250642 0x2dec1338069048d 0x1dfc5778b530f2e)))) (q (q (q (w 0x1b8c34d869f0ad6 0x1fbc449876f0ee6 0x1fe415c868505e2 0x182448086570c9e) (w 0xff4005861107de 0x1fb41cb87bf07fe 0xb74124477387f6 0x2dee3088609027a)) (q (w 0xbc44498b530edd 0x72460d812a97b7 0x2f6c3fc8903037e 0x10643f78b7b0f2e) (w 0x18343b989830976 0x2c30883ef0c12 0xe5c3df83ff07fa 0xa5a20cc3fb0fda))) (q (q (w 0x1fe41788b530de6 0x69c4f981eb15d6 0xfbc306812b030e 0x1efc15d82090c22) (w 0x1dfc4518aee834f 0x82460d856b034e 0xffc1fe800b07de 0x14942d783970f7e)) (q (w 0x69e20c85a30fe6 0x1e5c54789851215 0x10642d686f9034e 0x69e1ff83fd0016) (w 0x1fc20cec19d0059 0x18342ae8c1b11a2 0xe5c4f187be8833 0x306c2a985c10fe6))))) (q (q (q (q (w 0x1fdc2ae87f10c1a 0x2ef43ad41a7834e 0x154c2d981a70ee7 0x18342ae8c1b0fe2) (w 0x10643fc83970f7e 0x154c5208556834f 0x1c8c29188a2872f 0x228e2d68a8e8833)) (q (w 0x1fc2485c6530c9e 0x193a4c2c77f0ac2 0x186c451865115e6 0x186c59749f391de) (w 0xb644e04a418976 0x92c06089b09383 0xc8441b873d036a 0x1bf43b0876f157a))) (q (q (w 0xe2400f40c18596 0x23c40dac47b0152 0x6d423e424b87f6 0x1bf60ad8260836b) (w 0x193412280650df1 0x2e34336464d8c3a 0x16e455949b192e6 0x163409481a29567)) (q (w 0x4740bf41a38b22 0x7fc2fc411d8246 0x19ca55ec5c70247 0x115c04a4aef860a) (w 0xc2c12e4af3801e 0x12e42174b2f82c6 0xf241ab4b53888e 0x2dee44c899e8793)))) (q (q (q (w 0x2e3610c827d172d 0x229414c848512a9 0x86413e898e92ab 0x17d40e38202977b) (w 0x3fc4314bdb8bfa 0xb2c190486387b2 0x306e03b82629823 0x20aa602c5dd1809)) (q (w 0xc340164c1d86a2 0x2bae2e88aea983f 0x2dac34ec69d0531 0x15ac52e4c218586) (w 0x27140df81a494bb 0x308e07c8221056e 0x9024f9c67713e5 0x183c1234241827e))) (q (q (w 0x174c3394c258c0e 0x23761f588dc984f 0x1fb25dfc13b177d 0x30ae2078c2987e2) (w 0x14421b88890469 0x1202444c4330856 0x30b61fd8a9512b2 0x2b5630e821b15a9)) (q (w 0x30be16e85af137d 0x1ea599c4011665 0xada618c0f5008e 0x2f4a619c0fb01ea) (w 0x163c2d289c3163a 0xe244f64bd38436 0x14cc3094c35803e 0x30e61458242986f)))))) (q (q (q (q (q (w 0x1e2a61dc4ed08fd 0x2312516c81b145a 0x20943fa48c58412 0x30fe06480b2987b) (w 0x310607f80f708fd 0x310e0f981eb0b1d 0x31163f185610ef9 0xc1c623c3090059)) (q (w 0x312e0cd812a9893 0xb9a626c2cb0eb9 0x1e2a173c01b003a 0x313e3e487a10e46) (w 0x31463ed855f1025 0x314e20084030015 0x11ea61fc043187d 0x1ed262ac4ed18a6))) (q (q (w 0x1fba62bc27704d2 0xa241224c598872 0x3176195835698b7 0x2a123c219048d) (w 0xac1874c5f865a 0x24412b809898c3 0x21e610488788133 0x204a610c2091841)) (q (w 0x2caa2b1c7db0ac6 0xb41e88b2b8806 0x214462f847a98c7 0x319658e824898bf) (w 0x319e06680f70165 0xa407b89590905 0x31ae633848298d3 0x91a636c04f0015)))) (q (q (q (w 0x3641244c6f84fe 0x12b400f4c7181ae 0x1c1c88c6a98e7 0x86c6324c6b8802) (w 0x302c1c7859098cb 0x14dc6364c75805a 0x3fc6344c778c1e 0x31e60cc859298d3)) (q (w 0x2aee18082211575 0x25ee31e88f312f5 0x238a63dc4a711c5 0xbc43e24c7d8962) (w 0xd2c1da847a98ff 0x15b43c44c818d9e 0x3e461f4c838fae 0x2eb64b18bac990b))) (q (q (w 0x2a643cc3f0491 0x32142404c8983a6 0x1d40054c8b88f6 0x7a647c265191b) (w 0x322605180ad1912 0x324629b819d0b1d 0x1e92649c2c30535 0x6fc1244c9585e6)) (q (w 0x32661e98958992f 0x97264dc42311c5 0xb464ec1570506 0x32862ae8810993f) (w 0x328e2ed81930b1d 0x4aa652c11115f5 0x182c0274ca78272 0x7b42c94ca9885e))))) (q (q (q (q (w 0x12644014cab8b1a 0x106020800a995b 0x32be3f784990fb9 0x7a658c291011d) (w 0xb40538cb39946 0x1efc657892a996b 0xa640ec818a996f 0x9dc3d1418b8536)) (q (w 0x2b7e1c78ade83b3 0x207265cc9370f7d 0xbc43e145638ac6 0x1f0424c87bc9977) (w 0x28cc3e54cbd8f92 0x32fe023800a9467 0x198463f85b51975 0x33062238b2498ff))) (q (q (w 0x992661c2f10f75 0x1e4203ec25d00fa 0x1e42662c2bd0596 0x331e31e82bd0e7a) (w 0x22920a5c14b12ed 0x2ecc45247738ee6 0x2aa633e8aa892ef 0x20425d9c28d0485)) (q (w 0x32bc3fb4cad995a 0x1f3c62c87dc9993 0x184c08f872e98b3 0x47e10c8281048e) (w 0x1e6a665c0e91149 0x30fa3c2c7850e46 0x30b44ac8ccd8052 0x2152667c3fb1916)))) (q (q (q (w 0x15843e148558056 0x170c61a4cd18ef2 0x312e625802c99a7 0x335640a856b0f0d) (w 0xada66bc4990fc9 0xbcc3d84cd98342 0x312c0af802c99b7 0x156a66ec2270a66)) (q (w 0x2a322adc3d507b2 0x2bc15b4a8d8c36 0x33860a881f499bf 0x265a66cc22719b1) (w 0x19ec4b94997844e 0x2b7c655802c99c7 0x1eca56fc4010a12 0xf642fd4cab8e4a))) (q (q (w 0x9c44134ce58796 0x1f5c2af880e99cf 0x33ae21e87d099d3 0x73a676c2f30f69) (w 0xd1c22d4cef83c6 0x4d43be445b9076 0x31fc32e4cf18f2a 0x1f3421f87e098ff)) (q (w 0x2bde57b8c86887f 0x32aa643c525102d 0x1e1a679c65d0b6a 0x20123c3c7d50ada) (w 0x12643d44cd799ae 0x15b43c54cf58f5e 0x86c3094cf78fb2 0x33ee10c861299f3))))))) (q (q (q (q (q (q (w 0x1e72677c1e919dd 0x3c658479d8e7a 0x33f61788a329963 0x1e7a677ccef02cd) (w 0x2bc2414cff8596 0x340e2008d01805a 0x10fe21f843b19d5 0xb25d0c01d1741)) (q (w 0xe2c0054ceb8716 0x34165408c008717 0x2642683c0690865 0x31ca4c8cc430b8e) (w 0x310c4d74c738952 0x182c4a882b0935f 0x1342684c60b1502 0x300463980d90756))) (q (q (w 0x214454082b10906 0xe1400f4d0b8162 0x100423e847b0152 0x232e465865e9a1b) (w 0xb2596c2291659 0xadc0fa8d0f815e 0x2b943f94d11844e 0xb2689c87f0fe2)) (q (w 0x212a68ac3030602 0x13b45e54d1785b2 0xe2e1c58c549a33 0x346e3e684990fa1) (w 0x1f6268ec0a905d1 0x30044784d1f9a36 0x33b6676881c9a43 0xa5a691c5850569)))) (q (q (q (w 0x120a692c2c30412 0xfec4144d27819a 0x139c19c4d298896 0x18c5584d2b8052) (w 0x12145dc847a9a5b 0x2ee639b889911e6 0x1952697c4a71619 0x187c6944d318d0a)) (q (w 0x5060de81409a53 0x7a168c2d1167d 0xb3431e4b3f8332 0x136c41a8691093e) (w 0x14d438f449f89b2 0x187454786568e3f 0xd2425783ba9a67 0x34d62d2838907ce))) (q (q (w 0x342a125cc010495 0x89c4ff4d378452 0x2a0469049ff8a6e 0x4fc0e74d39815e) (w 0x34ee16982010332 0xb269ec0a90905 0x2f1e1148d0b178e 0x1f0a685c38913a5)) (q (w 0xe4438e4d3f914a 0x171c6484d418a6a 0x350e29b8ae1005a 0x104a69dc5a71a75) (w 0x187c68342318462 0x2d6e1118b5a9a0f 0x1e5a6a2c61b0855 0xc7a6a3c7bf0412))))) (q (q (q (q (w 0x21e26a4c2bb04ee 0x183c15a4d4b8136 0x353616c819918f2 0x281a6a2c3fb1a89) (w 0x2ac2503c9c30b8e 0x1be44ab80cb185a 0x186c4778a3b0c9e 0x8243544d4f8962)) (q (w 0x354e0f582b09aa3 0x2f563058bd50152 0x350a6aac2270569 0xbbc04f4d579386) (w 0x1694685429b8536 0x342e2258b2485df 0x1624c8c6071321 0x255c3274d59806e))) (q (q (w 0x357638e824a9ab7 0xa24032810f1399 0x9dc3cd4d5f88a2 0x358e1c484929ac3) (w 0x5ee0e481c502f5 0x2a5b0c3fb16c1 0x4840b44d658162 0x180c4c44d6783d2)) (q (w 0x210e02988429313 0x1efa6b4c06716c1 0x1fdc66488a5914a 0x104c1a08d1e9ad7) (w 0x1c7e200871e8827 0x2b7e29a839115bd 0x347e18389ff0015 0x25ec65e89e319ad)))) (q (q (q (w 0x35b6185866c93c7 0xe5240bccd7102d 0x11bc6824cd7800e 0x26c618289b09a0b) (w 0x1f743f78beb0fed 0x34b630f8d2c9adf 0x2cd414b85970ae9 0x35c615e88990de2)) (q (w 0x1ed26b9cd190059 0x170c3354d758296 0x2b864e18ae09aef 0x28ea6bcc6771aed) (w 0x300c621846d0c0e 0x3572621c1eb0b46 0x349c41e4d5d871e 0x3412693c38f15c2))) (q (q (w 0x11bc5404d7b8452 0x23c461f8ab09afb 0x2ac407b8c3e9aff 0x8645fd4d8191e2) (w 0x360e1d5848297f7 0x34fa6c2c0ed0059 0x34da69fc7e3195a 0xc240058d378806)) (q (w 0x35d66ba880e9b0f 0x25a427c389109d 0x1c726c4c0f101f6 0x32d40054d8b871e) (w 0xeac23e4c919922 0x241e02389070906 0x31824ebc5d913ad 0x9c43d94c618052)))))) (q (q (q (q (q (w 0x36361e98394996b 0xaf459a82ed0d39 0x154421469d841e 0x11ec5f384829087) (w 0x363e42d802c97cf 0x36463fc85b50fe5 0x364e3f985b51971 0x184c56e85350081)) (q (w 0x186427a8219023e 0x4640054add8502 0x70c0e282489b2b 0x3666020872e9b2f) (w 0x2cc4451c8a30ca5 0x18543408c2f1096 0x1de62b087789b37 0x1e32302c605081d))) (q (q (w 0x120a6cec7db0ada 0x367e00384031b1a 0x1fc26d0c45511bd 0x8a6d1c45512c2) (w 0x1efc6d2c28f051a 0x8a6d4c62d1b4f 0x25823bcc7790c32 0x36a43f887791352)) (q (w 0x61400481448ef3 0xdc41f185f306b6 0x18c26d4c00d06ea 0x36966d187bf1b4a) (w 0x1efc0118da912c1 0x182430c86271732 0x1de45d08da31b4a 0x180c42b82448c4f)))) (q (q (q (w 0x189c3f84779840a 0x215e22a89608c4f 0x1fc430c8da38c62 0xdbc2f6858e9b4b) (w 0x824649835b030e 0x16cc599809b071e 0x11f45cc847b0f7e 0x18245d58cb91b26)) (q (w 0x18c443f86ef0c0e 0x126466389610eb6 0x1fe442b86330fba 0x1fc43fb8da50c4e) (w 0x215e2af87d08c4f 0x302313c6270fdd 0x8c3df412f825e 0x364e35980c0998f))) (q (q (w 0x1f92313cda70c4d 0x21a43f94da590d2 0x278c39cc7630e72 0xb407b848306ee) (w 0x34643378609170e 0x17442d988c70cf6 0x120a3b1c62710c2 0x1acc07b837707de)) (q (w 0x1d845d6830f0e72 0x231c4ae89e3050e 0x17443b1862d0b66 0x189c33d866f10c2) (w 0x19ec3b1862d051a 0x1f4a313c7f70c4e 0x1b4414c473988aa 0x1a1c4ec46d1858a))))) (q (q (q (q (w 0xcac63d47638c4e 0x1454046837506e6 0x21a634383eb11ba 0x1d8c229828f11be) (w 0x21a431946278c4e 0x19ca3b1c687089e 0xa3c319486998c2 0x22c622988b093b3)) (q (w 0x27a63dc45313b1 0xa3c6d046c78d8e 0x185433a862b0c5a 0x27541f64da18c4e) (w 0x18d401149d58bfe 0x19440e289d48c6b 0x12d425b884b0df2 0xac1e38bda9b4f))) (q (q (w 0x11fc19c828f1b1a 0x16b420080cb0c5a 0x2cc418986530df2 0x1efa189c6150d02) (w 0x36841898da70c6a 0x189c30a8d9b0d02 0x146c1f283388627 0x25fc37c80d10196)) (q (w 0xc4c25589091662 0x189c30a8d9b0d02 0x12ac5158da68627 0xc4c30a86811476) (w 0xa344e743138c4e 0x18d6019818a8c4f 0xc8a6c6c55d1019 0x157440941f983f2)))) (q (q (q (w 0x368608285048647 0x2be258ac1cd1629 0xac1c64af9865a 0x369e1ea8356871b) (w 0x33f26a2c4b11a89 0x14dc4f74cfd8526 0x2e2e1f58b8a93df 0x2f92587c61d161d)) (q (w 0xffc5ba4be587f6 0x30e630c8c3896eb 0x3022486c5331219 0x31ac5994c0987fe) (w 0x318e631885098d7 0x347a649c2091925 0x645034d1f8bb6 0x35a62598d68940f))) (q (q (w 0x312a5b7c20916dd 0x183463b4c4b844e 0xffe1ff8ca898ef 0x349a654c425199d) (w 0x9c6114ccf89da 0x2ece30c8bb29847 0x1a5a5fdc61f17f5 0x186408f4697888a)) (q (w 0x2f1e0588bc6823f 0x242a4d9c3c51365 0x18743428c2f1302 0x31de29a8c769a4f) (w 0x308a2d5c5ab1a99 0x187c5f74c2381fe 0x32960068ca497df 0x10426a6c3130fe9)))))))) (q (q (q (q (q (q (q (w 0x1cfa02ac0550936 0x1dfa24dc45107d6 0x1b8c3e787231352 0x19ec65b87610abe) (w 0x33244bb87f88e7f 0x134c39f89a98c6e 0x24115473f8f7e 0x11544b6422b800e)) (q (w 0x36a63408968996f 0x237a2fdc1c50bf5 0x2e1c65b8b891b52 0x1fda5c4cd4d0e7e) (w 0x8b45c480231b52 0x33425c4cd4d0e7e 0x1cfc5c487c91b52 0x3cc4d0473f9a9a))) (q (q (w 0x3450184f701fa 0x17443364a0388aa 0x1cfc3f84b898cf6 0x17f44bc85f68e7f) (w 0x226437886d092f3 0x2ed44f483a50eda 0x1fa415d897705e2 0x1a4a368c2090fd6)) (q (w 0xa5c11c80170226 0xfd41f9840b058a 0x1b8c35988990de2 0x128c4f4876f0eda) (w 0x25dc17882bb0942 0x116436887f90fee 0x1394269820909f6 0x2a1a668cd4d0e7e)))) (q (q (q (w 0x3444b08dab889e 0x8b459881cd05c2 0x1a0c30a84ab0ca6 0x1fc43df873f19a2) (w 0x1aac36a81149663 0x226437882c51a4a 0x198425084a30eda 0x74465d8977176a)) (q (w 0x148c01688131022 0x13ec26984590da2 0x180427284e309ce 0x185451d895c83a3) (w 0x7460e884ab0d06 0x2cc40e885230f85 0x2baa0e8cd4d0e7e 0x7443fa42c59886))) (q (q (w 0x128e5c68adc8943 0x2e22368ccb712c1 0x2eac368473f8616 0x2cc66cd87968da3) (w 0x2cc426989a90fed 0x1de2368c3130da2 0x221444c871b122a 0x1efc25086d08ef3)) (q (w 0x41c02b44a18fe2 0x128625087f48da3 0x212c451c8a31201 0x5a2480c677185e) (w 0x24560c2818103c6 0x22c24d4c20f1435 0x311c3374a1b8d0e 0x2fcc33d8ce31663))))) (q (q (q (q (w 0x2ed6671867b1a32 0x2a5f9c6230942 0x692621c3910342 0x310e62183950012) (w 0x134415a80d7178e 0x120c1d589dd1742 0x334601380af08fa 0x2f526a6cbf30ff1)) (q (w 0x169c4e181b513ba 0x223a4c8c6091322 0x1eac39e8d9105e6 0x223e3fb8cc90fe2) (w 0x2eac6a6802d1322 0x182c30a8cd117e6 0x264631184a10c12 0x26125dccbb90ed9))) (q (q (w 0x26440168301193e 0x182431184a119a2 0x310a4c2c6150c16 0xba400d80d5009e) (w 0x277415b8a810902 0x271407c80fd01fe 0x12844c284f710aa 0x185430586090c46)) (q (w 0x223c3fc498597e6 0xc5c68480a915c2 0x2eac30386230942 0xac014861517e6) (w 0x26743c6488f930a 0x31441f1856108aa 0x34f457049919026 0xa3c5ad499d871e)))) (q (q (q (w 0x1dfc17580b10016 0x15845728483069e 0x157c43f83770f9e 0x1cf46c8875b10ce) (w 0x33243f887f70fe6 0x2e64447899d1322 0x182430386230942 0x261430a8bf31756)) (q (w 0x223e46488fa869f 0x27fc0b38a0312c1 0xbac3f9828704ba 0x1c9433089990f56) (w 0x1fdc39e875b10fe 0xf643fc8cc90fe2 0x2614015834f09a6 0x182c30a8bab17e6))) (q (q (w 0x2cda1a7c6230942 0x9a46c949618a6a 0x27fa4c2c20705e6 0x198432e82eb0b66) (w 0x22b401d8a1c9323 0x26144db824f0cbe 0x266610382f304d2 0x26643d582871b45)) (q (w 0x1d843ad86ed10fe 0x1fc43f7873d0a46 0x2fcc1a787f91992 0x9924ccc7970fee) (w 0x2cde110825f1726 0x27145408b95009d 0x1be43284b938452 0x2c4425a84b70926)))))) (q (q (q (q (q (w 0xd3c4cc8b998d02 0x24921a7c6230942 0xe442ca48439086 0x67c68f8535124b) (w 0xe4468149998bb6 0x2fce22a8b4497ab 0x9c2778bd51b0d 0x2b02621c0af19b2)) (q (w 0x26664cc82290162 0x1942560c3091885 0x892621c64f1a2e 0x8844884c51922e) (w 0x13bc184866e9223 0x345e54081a4993f 0x2a68fc4ef1b0d 0x89630c822512c2))) (q (q (w 0x2b064cc8ac10059 0x34f62e3819f17a5 0x1e61818079114d 0x17e414f816f14ed) (w 0x318c6058b1518ea 0x2c41c784830796 0x21da53bc079005a 0x160c02085f902de)) (q (w 0x186453b8b2d048a 0x302c14585350436 0x18341c784830796 0x5be03c802d0162) (w 0x1042c8829f114d 0x5bc61c8c25162a 0x86c0168c63071e 0x1e4605828b0a6a)))) (q (q (q (w 0x1e418084a280f3 0x183431184a10016 0x80c2fc40798a6a 0xad41778b1c82df) (w 0x2f4c2e2802d015e 0x86c29b81a11a7a 0x128e33d890e85df 0x894306807915b9)) (q (w 0x188c25082ef0436 0x41c16681f880f3 0x1d9c34886dd0d3e 0x16f424f8835004a) (w 0x197c45689b70e4a 0x8403841f985e6 0x5341298117031a 0xbcc30183f30d26))) (q (q (w 0x2c2208bc6c30dda 0x45c20a86b3067e 0x90c3698051025a 0xae400b868d15da) (w 0x2264285863d1682 0x7e43b7876d0e2a 0x148c30c859f0b42 0x84c1088ab8822f)) (q (w 0x1c4129414d881e 0xbcc30183f5029e 0x24540968544829f 0x844349800d067e) (w 0x1b0c0a786b30426 0x21fc32f85bd0d62 0x136c26c87330dda 0x2f0c3e787610eb6))))) (q (q (q (q (w 0x34ec08b855f16a2 0x86c149816b0516 0x148c3ee856f0fde 0x2dfc3d582f30fe2) (w 0x33243fb82ef00f2 0xd3c31184a11b36 0xd3a03cc7f90fe2 0x2d343d541179b36)) (q (w 0x21fc3e7865f05e6 0x1fdc5f5875b0abe 0x1e43f98d91022e 0x1f741a786190ff2) (w 0xb203cc7ef0fe2 0x2ed403c4117993e 0x18f203cc6230942 0x734174414f948a))) (q (q (w 0x51e0e58146831b 0x1dd20fcc26911f1 0x2e5a109c26904de 0x992112c2210602) (w 0x2ea423e4253824a 0x69415942cd8906 0xfce1438632869f 0x127e3db873d0f1d)) (q (w 0x16f66798cdb0cc1 0x1e72361c22714d5 0x7fc0c146d397d6 0x18ec2cc88168dbb) (w 0x21fc2de47338c7a 0x79c10147758eb6 0xad23cec5ff0bea 0x126436948179aa6)))) (q (q (q (w 0x21de69f88108da7 0x23e60ff81570305 0xecc4dbc4530a29 0x12ac4848c430926) (w 0xa45ea46838d06 0x33640054909804e 0x29ae48480af1a6e 0x29de1038269029d)) (q (w 0x17f20dacc730369 0x63415a4ab983ca 0x219c3fb4b098382 0x34325a0c7f30f2e) (w 0x72c0a24b4d98e6 0x2e5e3438c7a96a3 0x7141574ba980f2 0x237a5dac2030376))) (q (q (w 0x232431d4ba99752 0xeb423f48c98cc2 0xa8658e82a1162a 0x286223fc2291181) (w 0x2cb45ef48c1840e 0x7045964a19902e 0x2b0c55c831697a7 0x2f5622788749573)) (q (w 0x34725efc0791752 0x344415782b7038a 0xf3c1b74c25844e 0x89614282249873) (w 0x1d8e03c87631751 0x139c46f82250059 0x89603c876309c6 0x1a1c112844f07e5))))))) (q (q (q (q (q (q (w 0x35f4639422580f2 0x2a2455c808d1b56 0x2ea422783eb0c66 0x1d8c27184e7044a) (w 0x2f7c30580790d0e 0x2bc07d8d08844b 0x2eac11281d08ec7 0x2a7a0e8c62317be)) (q (w 0xc246b942258cfa 0x13945548313060e 0x74603c81d10cfa 0xc4e2a983d70aad) (w 0x154255cc3d317b1 0xb25d4c55716fa 0x154c0af812119be 0x29ac553802c97b3))) (q (q (w 0x7a40f6855294d7 0x310e10d886a97bf 0xaca5ccc6151731 0x6940578c4313ba) (w 0x2c2e68b7d0802 0x2e840e885570aa2 0x314c4454b7d9732 0x29ac4e1800b0152)) (q (w 0xccc0054a6b9a6e 0x11f40578ba918eb 0xec42fc4cdf88f6 0x154c26881e30772) (w 0x340c24185cd0152 0x100466f8b7d0666 0x34dc0e88a6b0016 0x189c1744a6b9732)))) (q (q (q (w 0x6c06c833899e7 0x4842ab835719e6 0x342454082b1056e 0x2f6401685c1015e) (w 0x29ac004822711d6 0x1042535cb9903a2 0x2b42209cc590826 0x1c543ee841300a2)) (q (w 0x18643fb87330ec2 0x261c0c6886b07de 0xadc05482b9176a 0x27fc0aa81211346) (w 0xd540058d95044e 0x172c1898b770aa2 0x29bc53580290056 0x104e5cc8d3703a2))) (q (q (w 0x35c1148817178d 0xeac1c884d10016 0x310c23e848313ba 0x1d3c438855290d7) (w 0x100c43548719752 0x21ae05789090016 0x127a4c3cc4319a1 0x2a9a24fc7b719ea)) (q (w 0x261c0168cdd028e 0x51e11381d11886 0x243249acd831269 0x21ba535c3d3079e) (w 0x2cb2568c38f0baa 0x134626881a501b2 0x21ae0e8886b10e1 0x2e644358c531339))))) (q (q (q (q (w 0x15442d98b4090d7 0x8a41bb800b0666 0x21ac62189870906 0x104c0e88871015e) (w 0xd546b2486b9732 0x172c55c85510906 0x21ae0e88c5310d6 0x20243cc8abf0cbd)) (q (w 0x1e624cec7af0f06 0x1e5a55fc7af160e 0x104420787ab1086 0x18e43b087150dc6) (w 0x140455f48438fee 0x1d843b386ed0d3e 0x99c3fb86391192 0x1f7442184370c62))) (q (q (w 0x25441f787f91992 0x165c15a81470572 0x2a468a814902aa 0x2b442a9858f0032) (w 0xbbc2e081a113de 0x2e640e8841305d6 0x276a0a3c86b044e 0x277419c85018036)) (q (w 0x1fdc36987dc8673 0x267432f876d1132 0xd5c2d989a10ff2 0xad409085570aa6) (w 0x51c00482eb0672 0x21c407880fb015e 0x34545cc822703a2 0x1fda421c86b0826)))) (q (q (q (w 0x1cce3b688990e66 0xad415c87f90cbe 0x15442ab85b30242 0xa2c4e74951844e) (w 0xad408d8bb2933b 0x8f44e749a1844e 0x153c2fc423d8256 0xa841f38203047a)) (q (w 0x268414f8b1d05a6 0x210c4a88357133a 0x21c405789870c12 0x245cc841305d6) (w 0x74443588eb044e 0x58418b4147828e 0x23ac0a380290626 0x51e0e8841310d6))) (q (q (w 0x8f6058893510a1 0x2e84015838109a1 0x2c4428823d0906 0x1834299852f14de) (w 0x51e0e88b99028e 0xd5a150c6150d05 0x163a1c0c62b089e 0xe02209c1990b4e)) (q (w 0x104c0da8b4d0c12 0x6d634385c1059e 0xe061818b9702c9 0x2bc1998d090aae) (w 0x14440168d030c56 0x2c542fb85ff0b9a 0x2c5a68687038a 0x51c0da823d19be)))))) (q (q (q (q (q (w 0xac2268c1d118a6 0x2e5c5b343818702 0x173405783810442 0x51c2a88ba90aae) (w 0x18aa1c0c4d103a2 0x21c428882af0c16 0x9c0fe88e10322 0xccc1c046838d0e)) (q (w 0x337c26886831a06 0x314c11e800b169a 0xe060a381d1036a 0x2bc1668609153d) (w 0xe0400488eb005a 0x51c0e88687036a 0x71c63989b6836b 0x172c1f285fd0bea))) (q (q (w 0x51c0e881b50d0e 0x95412b8910836b 0xf9469b8bdb062e 0xa4015800b0b96) (w 0x29ba12ac6870542 0x14c43068255047a 0x181c316852f0a66 0x7440a381b50d0e)) (q (w 0xf541ec8550828f 0x1434287862a836b 0x79c0f1855284ab 0x11fc1c8800a83c7) (w 0x79e2eb819f0b2a 0x2e4a150cd17056d 0x217a1c0c0fd01fe 0x17f45488255031a)))) (q (q (q (w 0x2f7c0f186870bee 0x21c401684f70b9a 0x314c6218b99036a 0x13465b487a084ab) (w 0x1b4c3cc88671009 0x1cdc24f84d11b4a 0x1dbc3b686ed1132 0x12041bb87f90cba)) (q (w 0x155c5be85b30292 0x139c0da84d30aa2 0x2e646298c430702 0x95405780ff1846) (w 0x2a8a24fc1d1028e 0x14245d089dd034a 0xe04005849f0666 0x95401384e7015e))) (q (q (w 0x314c6218b99028e 0x79c016425583a2 0x1c943d541e790e2 0x1eac31c84d0893f) (w 0x1dbc3b686ed1132 0x271411087f9093e 0x163424289dd0b2e 0xe0400583910a12)) (q (w 0x52405481e709ce 0x17042098553186a 0x134c6298c4304aa 0x7440a381b51732) (w 0x956399865c83cf 0x95440c8865103d 0x2f6415c81870b66 0x3fc4e282b719b2))))) (q (q (q (q (w 0x23ac01684e7015e 0x2e640da81e7044e 0x79e0a384d303a2 0x197212ac1410569) (w 0x23ac01643819252 0x2c11482a089a3 0xc5c150450d804e 0x1b4e3438a9e8d07)) (q (w 0x18c2399c1e70c0e 0x2154341423f847e 0x183c0a38a6f0162 0x7440f3852f0a66) (w 0x2c542fc48198e66 0x56c1018abb1087 0x318c2ac82a11742 0xf541e583d90162))) (q (q (w 0x51c27b88550016 0x14bc29985310c1e 0x20645cc81d103ce 0x3fc28647338e66) (w 0x14cc2978733015e 0x7440a381e70a62 0x17741aa8550828f 0x1cce1838bdc83cf)) (q (w 0x177c00583510eb1 0x31242ef8bd89033 0x217e2998227005a 0xb41ab85df13e1) (w 0x338c6b948678012 0xd3a435c1470cf6 0x86c23e83391742 0xa468f82a10802)))) (q (q (q (w 0x2bc18484ef004e 0x189c1ab8556869f 0xac415b83390242 0xd3c0048533044e) (w 0x309c5548d090cea 0x13bc18480af193e 0x7440a3886b0052 0x24462eb859490d7)) (q (w 0x56c1428b81131d 0x175e2eb88b2850b 0x22ce0da8ab90905 0x24f23c2c7850f85) (w 0xb3400380090676 0xc3c33480f70906 0x93c3748c109253 0x185c226896c926b))) (q (q (w 0x18be226862e927b 0x25463678b290b29 0x1c7e38f8d2d0015 0x254636789510b21) (w 0x24d2317c6170c5d 0x322c217493585da 0x113430b8b64930f 0x268602f8430933b)) (q (w 0x19024c3c3fb130d 0x34c2174641948a 0x35924dbc111019e 0xe3c6ae84830a6a) (w 0x276e1fd84ed0bb2 0x19ca4eec2cb14ed 0x29ac00549f18616 0x1902522cba519d6)))))))))) (q (q (q (q (q (w 0x30da320c2070596 0x17244304a6b844e 0x2a7e33d862c94ef 0x21a2554c53106ad) (w 0xd5c2a84abb8bba 0x120c1998758957f 0x2b4633980f7059a 0x319416981bd0569)) (q (w 0x25c40164b418436 0x14c40f38d0292e3 0xb3400d8b9e969b 0xaca5becbe7072a) (w 0x6440fe83ed1086 0x64660084af08de 0x1e7c1098cff1569 0x2974109c7b51036))) (q (q (w 0x20542cc881a9087 0x8144218a5d1727 0x2c2988613163e 0x341c558805100be) (w 0xfb42fc484387f6 0xabc054818d0a02 0x182c5ef81e3056e 0x58c03e4b998c0e)) (q (w 0x2e6455888430442 0x19dc33381911a0e 0x217c2e48971005a 0xfec27684ef09ca) (w 0x14cc1c54191927a 0x34e4016438b9572 0x2bbc18282210bba 0x14c40f348438e66)))) (q (q (q (w 0x17e40e68bd283cf 0xf3c2ac81650402 0x2c0588483078e 0x25c652e8c8290bf) (w 0x217c299855302aa 0x217e01683fb1802 0x217c23d88510715 0x19cc184802d03ce)) (q (w 0x64439988430b92 0x2d320c8c93d07f6 0x210e3998c810d9e 0xcc400580b117c9) (w 0x31742e48ba90eb2 0x210c27684ef09a2 0x6461fd81910d9e 0x2a268c61b15d1))) (q (q (w 0x309a421c3071af6 0x26645fa8d5d188e 0x6460c8852f0ba6 0x5642a98aa90ab1) (w 0x353a554c5df10bf 0x25ec6274ab18cee 0x25c2574c6e11132 0x13b401689719552)) (q (w 0x21c25a6c93d09de 0x11f46c080f70c0e 0x20b40054b9987f6 0x181c55c482d94de) (w 0xfec23d8d811732 0x2e642e486729733 0x6441fd847b0d9e 0x2aec5544ba9969a))))) (q (q (q (w 0xa0c37e4bb3861e 0x319c07b804b1766 0x6441fd8be70906 0x1562025cb4d0ce6) (w 0xc2c0ad802d079e 0x2b425d9c6731766 0x2ecc0254ad18052 0xfec5a68ad10322)) (q (w 0x7bc1ab85588097 0x2f1e339830f1576 0x320c5748a0d110d 0x1c5fd8bc6910f) (w 0x2f1c298887097a7 0xb255dc6731576 0x2f4c55d830b148a 0x19cc568804b110e))) (q (w 0x30f45a6819107f6 0x2ea42588485127a 0x19fc337404b8b92 0x129c23d86cf1732) (w 0x2d340c883fb0096 0x31ac6678abe8097 0x6441fd8b4d184e 0x12e02585d30a5e)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(1,220456510832658),(8,1008898684031033397),(11,217708402933788),(17,1144037462735388731),(18,222656339492894),(32,106663500767381),(36,1099002567986438291),(37,1148544913271070920),(42,102762273731957281459183645),(54,116560313409685),(57,106663500832919),(60,1121522766086627540),(62,855784546461073557),(76,7969853727987406635144),(96,15495837047792337354805),(112,210015244001311),(113,1148547112294277310),(114,123159329726664),(116,3121463),(119,8265114223706931101832),(132,3542126168214151086107),(138,1342132618984276011),(139,9445881504054619103406),(142,806241101665296520),(143,9187424405246566531220),(145,1071986467646333097),(151,314474551198016058893596508180),(153,563000534916046889),(155,1387139475112869933),(160,11476992165),(163,1144051209248342203),(165,1396172513293557801),(166,983027153281856454814268317747),(167,37782326334113491792052244),(182,792319406362154828956076138533),(183,8781713142958693646504),(189,6973698017312745242760),(197,6369414459848786694579663816376346),(198,1135037410910306460),(206,1058459173606678686),(209,71939794188730202393526444),(211,14295916665),(214,1342130966160039973),(216,1148547113099509926),(217,1369127825113989160),(218,127008761438415),(232,136904634491092),(233,1071986469458256035),(234,96725281459813916304801824),(236,1144013269855313977),(238,11437481256048577101871),(241,127008761061551),(243,140203236384963),(252,1396149973036736534),(265,5111781293392472872453935521480724),(274,140204444647649),(277,878304194133917875),(280,841825826218405933860268695589),(283,1387139475112747028),(286,70730351788228314702241939),(287,9187577545776375963797),(288,6936804533563641110676),(291,9002839870919159349396),(293,8670969634171584471212),(296,11437233557519181594646),(297,8375677594010597482646),(298,6936818042712920203418),(313,819754099503210553),(316,208915598319661),(322,9187519004478375608489),(333,52177918696914427649436388845980712978),(336,70729171052474814881349786),(351,66498779238544706291056787),(352,11363613216609780801565),(354,633902378470239620574169751727),(355,37783396461460141648576565),(358,70730351788228314702299290),(359,15772475590),(360,1711436583582212125),(369,138551150198964),(370,14228742341),(371,138552223965370),(375,1058466321506148515),(381,1720444883153936415),(382,115463853326510728799469615),(383,115463853326510728799469599),(392,139650796044470),(393,127008761307302),(401,139653412798585),(408,124808261599429),(412,41875428505736345550816881797804490906),(423,5172638441441401364970806013345951),(448,4686036005155095937084),(453,77077544387106992138313874),(454,932356736383549611),(459,1040455772159885478),(463,12986944728738331992096),(479,7140240105511744186182476296159264),(480,210015244394575),(484,114912388505794),(494,106389051217826065685258313),(505,140754200232119),(511,66498890031595840227934355),(514,119860996235427),(521,1071985919098577069),(524,3800398606792762212393),(543,1008922878186299481),(557,626468994619286449688080244892),(558,11437553315291949621270),(565,57491017589530227767376192838092308498),(575,986392784549527699),(580,218259165700130),(585,139101912670395),(589,123708548628649),(590,8154433759264740901000),(591,210018935758942),(592,8486511200633676578936),(593,140204444131497),(594,29017651170518961221894172),(604,123709890928812),(608,139104597319867),(611,1135030266232520916),(613,112161730027669),(616,1148557007966085307),(622,1720444883556851791),(624,115457101678586854822494238),(632,139653010940122),(634,1099007515789009059),(638,37783396411924394239557688),(640,138552223965364),(644,990912328639266975),(645,1878054926387961875),(646,70729318639943150436868250),(659,26106159122),(661,1878059875398467634),(669,231452700983333),(670,126035128795223068785655858),(672,12544276913065319637074),(682,129208120033446),(685,1040455773703495846),(689,1144050660230627454),(696,7748737161489540230007468514304082),(697,1139531116745236628),(698,1071986469458690091),(717,13355938164155175510058),(725,9335110958272690364570),(733,972888033719779497),(734,14094366441082954178654),(735,4095654622004349616158),(747,1058472921193111721),(765,9445804952206936875181),(770,29622077177831479294066738),(787,136905573867701),(791,140754200207529),(794,52178243255081260601996605983754985491),(799,37782916801080429493321778),(800,37782916774039038707802132),(806,9335119975917104308402),(833,5152311451789907329214400867582106),(837,8523413684433464918178),(838,213310356422684),(839,216058464321554),(840,216059135492124),(841,218257487577106),(842,220457182003228),(843,139104932864213),(844,4612231004565740650549),(845,3449209),(846,563009331009085466),(847,3547457),(848,102266125508775),(849,13020618931),(850,8781708649255677542556),(851,220457316237342),(852,227055728476210),(853,222656205258780),(854,213860246470686),(855,1008926177526521949),(856,217708537167902),(857,231453774987314),(858,3137883),(859,136905573728345),(861,23575972151051012112818194),(862,3252501),(864,3350805),(865,1099007515789058211),(867,14351972229807048187922),(868,3219739),(869,2318613),(871,13624737989),(872,10183039606441044516882),(873,16712106209),(877,1693419986855043128),(878,828758550046359688),(880,3416373),(881,3449141),(882,115465402853035462873514063),(883,102762052371028396944760900),(884,2629943),(886,3449143),(887,3383611),(888,3416379),(890,3383643),(891,3800299527601094262825),(892,16980484252),(894,8523224525002509721750),(895,73753109108662251763941538),(896,3416411),(897,2761035),(898,3219787),(899,10441334570166161858626),(905,36573400640615597048528916),(906,3449173),(907,1040432131384615062),(909,229254751731762),(910,1071985919098699949),(911,581898317464840813677416718498),(912,9187577547977010069652),(913,169328750534697),(914,210015244501047),(915,2892123),(918,3514721),(919,73751264213560905136619668),(920,3416421),(921,1148544913472184495),(922,3383659),(923,3416427),(924,1121522765615906888),(925,71939757254721205549359317),(926,208915598639157),(927,140204444147887),(928,227056332455986),(929,7969952807730373984406),(930,8781713157805590323373),(931,124259109609619),(932,9002984002601856041117),(935,113262516822174),(936,5111771402567281864138860839665860),(939,762626076966171254961583095862),(940,130857387475139),(942,4612231013361833705528),(943,122607761547410),(945,9039904515644030443671),(948,855787295844245658),(949,1099007515990450354),(953,572025879535517755),(954,14057472952935535075422),(956,69290958643848673845179311053771284562),(962,11364230279586041364582),(963,128656283598954),(974,1153051260938977448),(1035,846779546229661850),(1036,9408879919618457878674),(1040,136354475966553),(1041,73751411792017094171631673),(1042,123158725075033),(1043,819747499278802998),(1044,9002984002601856041141),(1045,1040440377856123049),(1046,8523323613541234450578),(1047,7969817691493806293128),(1048,1071986469458452675),(1049,4612100382032457539620),(1050,215509513912350),(1051,208915598770229),(1052,1720444884026351671),(1053,1139540462862508220),(1054,9408897944465281007823),(1055,139104127639708),(1056,3383607),(1057,5172566636989929404695086582063266),(1058,2804202360970796040210),(1059,1062978719374139562),(1060,1139541013624758459),(1061,139103053766828),(1062,1099007517198532786),(1063,8781708649257825427661),(1064,999920078253678739),(1065,544759813722670512407171031194),(1066,139653010940079),(1067,123158724927584),(1068,140204713033950),(1069,140204712902863),(1070,1153060609204003019),(1071,8781690623862790021289),(1072,140204444598494),(1073,16040845503),(1074,563010433741979690),(1075,9408879922368914677918),(1076,9408911456362869244086),(1077,136903896236219),(1078,129208120066218),(1079,1071985917487964323),(1080,1040455772562514078),(1081,9408979022453854183644),(1082,136905574064344),(1083,114857251058353995037229158),(1084,1414164371814653978),(1085,1153058410180911317),(1086,1711436584387829820),(1087,3383679),(1088,210564597612600),(1089,136903694655657),(1090,3416405),(1091,5111781309109246478304845843103832),(1092,40545916528978670063829794310695854130),(1093,8670969634171383210138),(1094,11584834533905645584426),(1095,210564866203708),(1096,127008760971375),(1097,1720444883154198590),(1098,136903694672053),(1099,3137845),(1100,3416445),(1101,3121529),(1102,140754603008190),(1103,73752592536779443454714051),(1104,1153061708178972848),(1105,9445881522748867182773),(1106,208919692550236),(1107,1121500773102297238),(1108,140754199961781),(1109,1139515171880214682),(1110,210015244378174),(1111,1144036913717887150),(1112,140754200305845),(1113,8523413695980216377498),(1114,628931273101677823104461815962),(1115,1153061707843354831),(1116,1153035867709300912),(1117,1148521271623344282),(1118,1071983720075288745),(1119,169882935853116),(1120,1724932538856038453),(1121,71939794188723605458084010),(1122,11585118262331840045082),(1123,140204444573918),(1124,4686036004055584063548),(1125,4686036005156035461182),(1126,130855172128870),(1127,17181909173),(1128,140203236540582),(1129,206716306915383),(1130,228706539470903),(1131,1153052360450629801),(1132,1013428676904665224),(1133,1071983720075485385),(1134,1153045214564786336),(1135,15436677288),(1136,1153048512159940783),(1137,121510263562434),(1138,1067481769648562348),(1139,77380587606835733886230722),(1140,1071983720075223203),(1141,15503581347),(1142,136355481845859),(1143,140754468643004),(1144,999920078253891738),(1145,208915598762076),(1146,1387175209643450404),(1147,1441184320042999840),(1148,828762948495548552),(1149,208915598762044),(1150,139104933019832),(1151,1396148323836420118),(1152,1148557009576747189),(1153,1148557009576886460),(1154,1720444883154198587),(1155,70730351788228314701947027),(1156,8670969634170376511647),(1157,1153060609204125877),(1158,1071983718196240547),(1159,140754199945385),(1160,8671010170415783207082),(1161,12544222869869992517705),(1162,69520023849408354581758088),(1163,128658297348243),(1164,8006832785628465414291),(1165,1071986469458731210),(1166,14130620340011451170884),(1167,3137847),(1168,72241988714110318246510746),(1169,106389051217826615440957501),(1170,8781708649257691013290),(1171,1720444882952609847),(1172,2843677168118202286688973940705135681911292078),(1173,1711436584052023349),(1174,140754200461525),(1175,17181909205),(1176,16711852215),(1177,71335294326897291684176051),(1178,309502843543467447880496971798),(1179,210015244632123),(1180,9335065933273479381152),(1181,1071983720075174051),(1182,17114800341),(1183,140754603008222),(1184,140204712976606),(1185,837767947586076827),(1186,4686036004052966744086),(1187,4612100383681657872406),(1188,4686035995256873721878),(1189,16980582616),(1190,1099002567986733239),(1191,1153061708111864030),(1192,1071985917353828522),(1193,208922041360443),(1194,63144699026110624466972192803066961970),(1195,139104127262869),(1196,128656686538949),(1197,1153058410180911305),(1198,15705358435),(1199,73752813870676832989659316),(1200,1099007516393103538),(1201,102266795630643),(1202,851282596235452572),(1203,140754200461481),(1204,140754468937897),(1205,1153061707239055519),(1206,140204444647640),(1207,1153061706299465897),(1208,9408956497306878279855),(1209,140754602647727),(1210,1396148323836420134),(1211,572025878461775931),(1212,9445804945609732980912),(1213,1711496513744511068),(1214,1144036913717919918),(1215,112712626946228),(1216,139103322218668),(1217,139103053717676),(1218,4686035998557220560949),(1219,73752592550291891805569210),(1220,11363577201006901370909),(1221,1040435979809480854),(1222,11585127268431583174682),(1223,8523251547150365376681),(1224,14094370921041806483550),(1225,126458065264724),(1226,1071985919098724554),(1227,1058450378654703779),(1228,1148547112294113455),(1229,1071983720075436227),(1230,16711852213),(1231,1711436585126076507),(1232,9002984002601856041107),(1233,855787295844130979),(1234,7416419872882147115156),(1235,12080996517),(1236,4685914399168258334775),(1237,11363865418738669363250),(1238,539799590273130441112164728978),(1239,71335294344894647226482863),(1240,1153061704890245278),(1241,3501636242490319922691048324254520553920438300),(1242,1720444883153960991),(1243,73752740110732033130766494),(1244,1711436584051974173),(1245,13624737991),(1246,1067481766225600674),(1247,1153060608666992821),(1248,9335110951675620638893),(1249,15906726044),(1250,1004406083547447455),(1251,905324691983769766),(1252,116561655308372),(1253,15532428756830967447588),(1254,7969898764534040232084),(1255,136905573867704),(1256,209465085984824),(1257,1062978718233223331),(1258,9445795938410344022192),(1259,9408902456311715422415),(1260,140754200232105),(1261,77077691956552683652341922),(1262,563000534647611412),(1263,8523251548799699968169),(1264,1720477324451766366),(1265,114857251076368393546711165),(1266,4685968444562810060850),(1267,1004404981955256466),(1268,210015244501051),(1269,126458804101314),(1270,1071985919098699932),(1271,1071985916481134748),(1272,1148548761762848943),(1273,140204712829109),(1274,16980582625),(1275,9371954915616207380573),(1276,8781713147908308115632),(1277,1884281),(1278,1376377),(1279,1071985916682657955),(1280,11806479191216354689072),(1281,9372067508911936708777),(1282,9150593986731625611357),(1283,129206173687981),(1284,11437553315291949621286),(1285,139653010899039),(1286,98967321780281),(1287,11363577187812761837597),(1288,1884259),(1289,1139531666299519149),(1290,136354877866025),(1291,12544222867670566584397),(1292,66195846807381092649484442),(1293,16711950517),(1294,6287821823397080316826903453614098),(1295,140754200461495),(1296,1153061707843092655),(1297,136354475606112),(1298,1878054926186668085),(1299,2031784),(1300,138555109474428),(1301,140754200461513),(1302,1135043460975624316),(1303,2435204423603860971538),(1304,226503355179049),(1305,1144016572148334655),(1306,15436415097),(1307,73752592523266994365243547),(1308,3099395302146019860498),(1309,1153060609204248796),(1310,1071986469458690123),(1311,140754200207543),(1312,1148557008301629628),(1313,8781690634857772146863),(1314,38385961615502669951247690256306389138),(1315,12765570287955625025562),(1316,15827743316089871466576),(1317,15532572889613377093705),(1318,1747441190875791432),(1319,128657827389637),(1320,9445872510601205874844),(1321,1720444884026613839),(1322,129208120262822),(1323,138549740404857),(1324,116559507824724),(1325,1787975233433673746),(1326,13423149177),(1327,1917027),(1328,140754468937911),(1329,8634085102639039438944),(1330,128654940856372),(1331,15385007945872021471258),(1332,12544200349672429494291),(1333,1099005316765802659),(1334,1053954476615459010),(1335,15504007314),(1336,117112149917858),(1337,90069069184355891866329122),(1338,231454110531634),(1339,140204444541150),(1340,16711852216),(1341,1144037464950333535),(1342,229253677752355),(1343,11363685296194319745077),(1344,855786745484386458),(1345,623979210749974885395479101594),(1346,8154307660125851435165),(1347,9445746396616225005728),(1348,8486475165788941131912),(1349,8117553796212875288733),(1350,9445872493556225515707),(1351,139101912670389),(1352,138554371817629),(1353,123160268906652),(1354,990912328840634522),(1355,4612172461069388365874),(1356,229256563884124),(1357,1071983720075354287),(1358,1139541563380875466),(1359,140204444647608),(1360,140204712927439),(1361,1004406083547381919),(1362,11437553313642615029798),(1363,1062978720179380399),(1364,9408879922368914776233),(1365,4612231013362437890104),(1366,4612231012812077891640),(1367,63477654977974575030106340879084773458),(1368,140204712878293),(1369,1751970081485447198),(1370,37782916629923850497703956),(1371,209465085984823),(1372,127008761307339),(1374,1062978718635778217),(1376,9408974513905283481787),(1377,1144045709810909342),(1378,1693419986049638456),(1379,140204712902846),(1380,8670825501388973662362),(1381,14020088499304699224117),(1382,1071983718196175017),(1383,12544348970109601751060),(1384,631421359755927690704930357407),(1385,1711436583985127484),(1386,1139513522209980564),(1387,1148554809278398645),(1388,1139532216055341243),(1389,1715905546915610656),(1390,75264303276668684913254568),(1391,1062978719441445059),(1392,1058470171944542364),(1393,1153061708312830135),(1394,1720444883825385534),(1395,8818611144054810575008),(1396,126039814907782820544184412),(1397,140204712640687),(1398,75262569062031781549850772),(1399,1148548761762881719),(1400,102266259726501),(1401,614085967153767343928418418836),(1402,1139544861982859484),(1403,604170960900400739994484039826),(1404,119860593516741),(1405,7859218286896368222344),(1406,9003002017000365564100),(1407,9003002017000365596873),(1408,130305551278274),(1409,995399983804268701),(1410,12986944728738332057629),(1411,1396149973036736550),(1412,623993415554536854696204927130),(1413,959370087072440498),(1414,9445746397716005167305),(1415,1153060608600146101),(1416,1153060609204125883),(1417,959370087273791669),(1418,15906611389),(1419,1878060973500547109),(1420,106665178718370),(1421,13020651699),(1422,112162871140533),(1423,127008761045161),(1424,1139515171880214698),(1425,1153058410180567209),(1426,990910679573217461),(1427,7969822202240259309704),(1428,130307363242181),(1429,990912328102273171),(1430,986391685037899923),(1431,9408879910273146044591),(1432,9445881505703886545070),(1433,1058467972988494019),(1434,208915598770235),(1435,616563659809352239834249511062),(1436,7010605019007691284634),(1437,14056833363716612964425),(1438,1071985919097937995),(1439,1058458075168858268),(1440,73752002110347100885827732),(1441,11363464596172743024660),(1442,136905573990569),(1443,1720444883154198583),(1444,6789212563826609037448),(1445,230905831325749),(1447,116561924382917),(1448,130304208838818),(1449,9003024534998502178964),(1450,113263121064099),(1451,14056671215985736597526),(1452,959377233696596128),(1453,855785096552456355),(1454,959370086871089316),(1455,8781713157805590405283),(1456,9003002020299101773972),(1457,1139540462862295221),(1458,136905573990581),(1459,819753550150434983),(1460,1396185707164639270),(1461,1711436585125765173),(1462,9002970474208640180388),(1463,4612172439626495467540),(1464,1148520721666203814),(1465,1387177408398270500),(1466,959364587500781715),(1467,8781690634857973399710),(1468,972891332455989384),(1469,1878069771338784859),(1470,579423041849166354041236045975),(1471,1376359),(1472,69823804871354847736512678),(1473,7969948313477736579208),(1474,140203773403359),(1475,16712114300),(1476,140204444205231),(1477,1121520015763882180),(1478,855784546662473897),(1479,1153061708111470767),(1480,1153061708111790287),(1481,1135043461243666541),(1482,1135011022027194517),(1483,16711950505),(1485,1638521),(1486,1153061707239186583),(1487,102265051635863),(1488,1135030266232471725),(1489,69521204558143005887373508),(1490,67103463608383188885553298),(1491,860289795624386711),(1493,16712114228),(1494,102266796671027),(1495,8376949635118416150647697652203550),(1496,229256563884091),(1497,5172603778213533150571650943885470),(1498,7010605019008362463400),(1499,1103512766093451455),(1500,115762838568873246023598187),(1501,38387453497865138430525490),(1502,1040435979809628329),(1503,8523224523902394065032),(1504,210564866211899),(1505,4686036004055584309303),(1506,1103504516601798815),(1508,109963243364404),(1509,140754602934479),(1510,140201558532279),(1511,1116992775226073140),(1512,990912328639176863),(1514,136905574064329),(1515,1711436585126027349),(1517,1153052360450621608),(1520,119860459299015),(1521,71939794188730202729169068),(1523,8191340772507713486999),(1524,9335124487216131555484),(1525,1711436585058967637),(1526,1067454278904684692),(1527,76170481055971205189116082),(1528,1067477920552427668),(1529,136905573867689),(1530,140202699612334),(1531,73753219599959565679304852),(1532,103915929772194),(1534,7969952807730373992605),(1535,7859263336088862007444),(1536,121510733455532),(1537,1139541563380678826),(1538,1148544912465666214),(1539,127007486189734),(1540,1098999269653291155),(1541,16040943774),(1542,115457101723629448165965854),(1543,11275280441),(1544,11806479191216153337888),(1545,12080586809),(1546,12214804537),(1547,9408879925118163730598),(1548,113261980008599),(1549,855785096552431775),(1550,8523301092793580413097),(1551,1148531167496429742),(1552,4612172441275964235802),(1553,8634080632029593223327),(1554,41875509622990522991342555760354967715),(1555,1148547113099706558),(1556,14630428755),(1557,12544767805424703021124),(1558,8634067138824910708890),(1559,140754468380845),(1560,12215083159),(1561,842270998262964375),(1564,7969930302378097582276),(1565,9408830389920309264538),(1566,136354475868249),(1567,102265185853589),(1568,990912328102305951),(1570,126458065649748),(1571,1148531167496462510),(1572,140201558532283),(1573,68311909709049317496742046),(1574,4612231013361833672757),(1576,9003065076741601419411),(1577,14698569890),(1578,9408830389920309264546),(1579,136351656124469),(1580,123159531028569),(1581,9002857884217955917972),(1582,113263121064133),(1583,67103500542408131735937186),(1584,113812272791734),(1586,9002929945110730014868),(1588,8634062630276407222431),(1589,8670969634170376544442),(1590,63475763668198435427893396),(1591,1098978926540390548),(1592,9003006503005659103389),(1594,111613786210450),(1595,1058470717337813140),(1596,8707921672961711890605),(1597,140754200305833),(1598,1139532216458059970),(1599,14094366441083222614110),(1601,136352864993400),(1602,122608030015637),(1603,138554169589859),(1604,589330793994154389098380648603),(1605,8117553796212875280533),(1606,106664910143639),(1607,7158192485145767100578),(1608,347127563579462400572508746605720407097499),(1609,11585118260682169860122),(1610,837769594772381754),(1611,73751153519582915419472020),(1612,131407344656581),(1613,134705007075522),(1614,855784546461147305),(1615,1153061707037761695),(1616,138553901154425),(1617,9408902456311715061933),(1618,554661520316097154998514925716),(1619,68310876628332994337489059),(1620,8634062631925674623125),(1621,14094366414690983952478),(1622,9298194964216057405525),(1623,123159530414173),(1624,614078712491954930941619781780),(1625,77077728922105571733528732),(1626,1053942376483864633),(1627,140204444647625),(1628,210019204194414),(1629,1035930177400258623),(1630,9298167936026860560442),(1631,106663500800151),(1632,1013430876733325493),(1633,900822188578897983),(1634,102266662002749),(1635,1144037463138140328),(1636,138553499222109),(1637,170982447480891),(1638,113811936993429),(1639,9408897947763815891151),(1641,9408897947763815579804),(1642,136355146694762),(1643,1053955576194228371),(1644,1058450378587398298),(1645,1035927978377003071),(1648,71938096822548198619160739),(1649,140204444180655),(1650,1153051261945897136),(1651,100066833408057),(1652,136354878521464),(1654,1144050657008746559),(1655,584377218714082317750443999394),(1656,954862088324022309),(1659,138551888248956),(1660,1099002567986733237),(1661,1099002567986700469),(1662,139650191056955),(1663,1116991672023973949),(1664,67103463608385388982788270),(1666,67405768890801585246396594),(1667,990909030104334517),(1669,990909030104375477),(1671,986401580642582683),(1673,1860115304400543806),(1674,113262516986039),(1676,140754602909903),(1677,8265096218102433816648),(1680,999919528095088794),(1681,71637525696215513090637978),(1682,11585118262331840045098),(1683,16980385973),(1684,986405429872984245),(1685,70730462473201304254800026),(1686,8117553797861740028051),(1687,9445746397715938058441),(1688,1139540463198109884),(1689,1139540462862434485),(1690,1058466323251175625),(1696,1071985918628880557),(1697,1062978719373877406),(1698,1139531116745236676),(1699,12483723315),(1700,11806461176817845182512),(1701,1414215499306721333),(1704,1860040527677186101),(1706,846779545692692634),(1707,1058466319895347356),(1708,1243039682212888597),(1709,9445872510600199250069),(1711,1013420429225042077),(1712,1035926878462722105),(1713,9335110967619613073595),(1714,986394983572717723),(1715,126456052408487),(1716,1098998719897477277),(1717,1711506411900010682),(1718,1153061708312797359),(1719,1711506411900010603),(1720,1032513932521261816584677580850),(1722,93700901641122298884218921),(1723,140754603040990),(1724,140204713009374),(1727,604181842671807983931708883102),(1730,113261375922331),(1732,972882535221813384),(1733,8781708649257691111597),(1734,128658296479850),(1735,1148557008099983518),(1736,139653681111143),(1739,9002826357371229806740),(1740,604173378862733952191225413783),(1741,139104932815029),(1742,139651399876734),(1743,72241951798120116749811859),(1744,12986944728738600517663),(1747,122608969900226),(1748,16980582569),(1749,9445854485756329402528)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2441063,get4 s2441063 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2441063 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x17e2056c0ad0599 0x1d7452b41918376 0x66c62482ae9577 0x1f4a113c227005a) (w 0x2afe2ae87d38ad2 0x12c49e8ce90096 0x17442e78d0e8097 0x2d361108aef1502)) (q (w 0x17e40dd81c51659 0x8f46cf8483078e 0x12144bd43c78162 0x157446987b092f7) (w 0x80409f8184965b 0x2d361828b4c9733 0x1e225d4c55f0fad 0x97a5e3cd750512))) (q (q (w 0x6442c84bd384fe 0x1f0c34e87b08323 0x276a5ecc55d1022 0x276e2ec838f10de) (w 0xe2405189c31911 0x2f76599847b08fa 0x2bf25efcaf1192d 0x112c2164afd87f6)) (q (w 0x12a5fdc05f17cb 0x30240254afd95fa 0x30de30388e8986b 0x2a621c3510679) (w 0xfec5fd48e991d2 0xe742814bfb8096 0xccc4f543a18742 0x226431c8a56989f)))) (q (q (q (w 0x9ce13986250e9a 0x89a52bc21b1a09 0x34a40254c63963a 0x31ce1fd8d0a98cf) (w 0x32061e783330599 0x20443cd82c70f85 0x2f3e62b8bce858f 0x325e014838f1749)) (q (w 0x2fda4d0c44b1341 0x23a45fa4bf7962a 0x1542474c52f0ba6 0x1cec022842f06c6) (w 0x12c1fd852f109a 0x13b4277802d0bb6 0xd8e0068a88808b 0x2a39dc61f16d9))) (q (q (w 0x2db662188d102be 0x1ed462b82071569 0x203c2b08789193a 0x1e7c40d8b9319fe) (w 0xc1c02889fb0c16 0x28d264ec93d1562 0x3272668c371001a 0x12c1fd847916da)) (q (w 0x205a64ecafd0c0e 0x2ac40338c9d1506 0x2f941838afd0c16 0x2062541c04b07f6) (w 0x57e30388d102be 0x10b46458c4f19a1 0x327602583fb0896 0xe142f68cef003d))))) (q (q (q (q (w 0x2c0ab836f0286 0x19c03e8c4f02ba 0xfec225842d1916 0x1744025830b0cda) (w 0x2f92668cab105c6 0x2e4c62b8b6f00a2 0x32743cf87c71036 0x2ac41fd8a8319a2)) (q (w 0x12c57e815f0c16 0x29bc5b6415f927a 0x329414880929507 0xa0c00688f895fb) (w 0x1fd454189fa96db 0x12c0af846d127a 0x13bc276802d07f6 0xa441b68b2682bf))) (q (q (w 0x7f40ae81510bf2 0x6341748a93184a 0xc1c11380a90336 0x13bc2768ab1127a) (w 0x546025844b0ba2 0x24c57d800d0521 0x89e225875f0337 0x28d450aca150f11)) (q (w 0x31c1138b6d1507 0x32a44f38987186e 0x293c49e844b02a2 0x12c1a2800b0ba2) (w 0x9920a8c15f185a 0x88e185815d0446 0x576185815d03e9 0x63c0ae8a93044d)))) (q (q (q (w 0x12cc600842503fa 0x24f42e8800b02a2 0x2fd4025815f068a 0x57e1838a5682a3) (w 0x1562113cc6702a1 0x31cc02549878b92 0x1d7c1b68afa93cf 0x2fdc0ae85f91526)) (q (w 0x12cc60081fd031e 0x8746318ca913ce 0x13bc27685d10016 0xd241a281510c3e) (w 0x5465fa804b044e 0xc1c15885010729 0x2ac40588b2b0452 0x2fec0a8415d800e))) (q (q (w 0x12c1fd89a0831f 0x35d43c4422782a2 0x2ba451a86eb0f8e 0xdc64f58371001a) (w 0x9443da856b0eed 0x2ba43cb86eb18ae 0xdc44688b1f0292 0x121449e804b00ea)) (q (w 0xb400388431562 0x181c00284ed09de 0x109c027806f083a 0xfec0a8818f08de) (w 0x12c69482270c16 0x89e61a8150831f 0xd941488a431505 0x94657d8093194a)))))) (q (q (q (q (q (w 0x2a4c1138607083e 0xfec645893d0ba2 0x29c0ae8047149e 0xb4025818f185a) (w 0x57627684ef02a2 0x564113c00d02fd 0x72c1b085f886e3 0x7f40ac83710ab2)) (q (w 0x1f1c099881a8eef 0x1ddc4fe87890f3e 0x14e402482508267 0x174449e83fb0266) (w 0x109420d84850096 0x210c600818f0846 0x13b4277802d000e 0x2a4c5588151000a))) (q (q (w 0x17e2024c15d0966 0x15640fa83610382 0x17441858c5102c6 0x30040fe84230096) (w 0x23cc1078b568267 0x20543e3881b0f6a 0x245c4c3814913fa 0x1bc13383610e8e)) (q (w 0x2fdc0278bef0bf2 0x57c0998b5903fa 0x26dc2428c0108de 0x17441fd844b1a16) (w 0x63c27684ef005a 0x187c49e8ab10096 0x5440248063043e 0xc1c61f8be48093)))) (q (q (q (w 0x12c1fd847d0ce6 0x4ce02485d1004e 0x2e4c3da8c570c81 0x19ca0a8c79f1036) (w 0x57602485d1060e 0x2a0c0afc44b0b75 0x12cc0598c810eb2 0xfec0ae8ba5072a)) (q (w 0x4cc25780270092 0x24f402585d10056 0x4442258afc8167 0x241c1668c3f031f) (w 0x5744f880b3000e 0x9c2e881330966 0x12402583fb0056 0xf8c61c40b3927a))) (q (q (w 0x11f4057802d0267 0x5420aec3fb08f6 0x1ec0494151946a 0xd4c0a8829100a2) (w 0xf8c1ba836f001a 0x5462258111005a 0x5420e0c3090ce5 0x2d3425984851562)) (q (w 0x2cc225815d1802 0x546024804b127a 0x8f405881330905 0x32042f4836e82bb) (w 0xc240e084830cde 0x112c0ae8151015e 0x546024804b07f6 0x2e8a0aec3531505))))) (q (q (q (q (w 0x19bc33985e90b92 0x10b40998c3f01ee 0xfec23d847d0896 0x4ce0a880490096) (w 0x19ca11ec30f0ce5 0x320424142518092 0x944237c0f70847 0x8f45688a8302be)) (q (w 0x2cc024893d07f6 0x2bea11ec04b02a2 0x2e7449480f1084e 0x341ba85e90cde) (w 0x173c541802d02be 0x24f41fd823d0b92 0x4cc0a880b30092 0x572099c04b0896))) (q (q (w 0xf8c1ba836f001a 0x17a41b18a8282a3 0xc34339866f0b92 0x24f40998151005a) (w 0x12c22580b30092 0x4ce0ad8c048167 0x84a0a8c55d1ac1 0x1e7c5c987b5040e)) (q (w 0xdcc028800d146a 0xf8c618844b031e 0xf3c1c580af0152 0x11ec23e885112b2) (w 0x2cc49e8ab107f6 0x5760248aef0096 0x1ec1148b09078d 0x2bbc55883fb1862)))) (q (q (q (w 0x300421281c1031e 0x124577815d0966 0x12c0598349127a 0x17442e78d0082bb) (w 0x1241fd815d1932 0x2ddc541415d8166 0x2d841b98607001a 0x574654893d0896)) (q (w 0xf8c0158029079e 0xfec059847b12b2 0x63a0e0c04b0092 0x63e1fd8c6116fa) (w 0x3014522825b16e9 0x1a8c1ed8a8308ea 0xb41b2836d001a 0x4440c7830b0132))) (q (q (w 0x24f41fd867318d2 0x32a402583450092 0x70420d84b302ba 0x3457d40998166) (w 0x2f9c6c28a83031f 0x32642e885cf0906 0x57465480990b92 0x2cc024893d07f6)) (q (w 0x342c02540998096 0x262059c3fb0132 0x35920aec04b1a52 0x187c6328b41027a) (w 0x7f41b685f8827b 0x250c0168afb17ee 0x3004259861f0222 0xd145be82cd084a))))))) (q (q (q (q (q (q (w 0x31a433941c187f6 0x109409e83fb0382 0x12bc025815d068a 0x12404c80b31802) (w 0xd14212813d10d2 0x3004257804b02ba 0x70602480990166 0x1bb451a8bc70f8d)) (q (w 0x2d64516897b0ec2 0x120c5f38d850e86 0x172464c85d10b9e 0x2ac420d83fb0382) (w 0xd14212813d127a 0x3004257804b02ba 0x70602480990166 0x17e463483e30059))) (q (q (w 0x12c1fd89f10ce6 0x2f9c5e682528427 0x172464c85cf0a72 0x33ec5fb8d970426) (w 0x109409e81c10432 0x3004257815d068a 0x12402583fb0166 0x2fd2024c0990c3e)) (q (w 0x334a04cc0491332 0x181c03389c31946 0xfec225842b085a 0x29c15f40b38096) (w 0x2ce0598048827b 0x281c5fa415d97ea 0x1240ae8c0108da 0x35a46ab800a82bb)))) (q (q (q (w 0x13bc02481c19812 0x84e025815d068a 0x8f62f781e10b1d 0x28d2128c9c31965) (w 0x23a4005819d19c2 0xd1427784ed0b86 0x6144fe419d8096 0xffc0a280810106)) (q (w 0x67400280a7027a 0x199c558809905c6 0x8f40ae8429083e 0x181c12880190b86) (w 0x1240258d350426 0x1e242eb83628103 0x2cd43b086e30e46 0x1ed2041c5970bda))) (q (q (w 0x1bc03a8c57126a 0x2c06d8b750206 0x8240418d431922 0x2043cf87c71036) (w 0x24f427784ed0b86 0x2ac404c82e3068a 0x574214841f0c16 0x34d4109860704a2)) (q (w 0x17da040c0490096 0x20e4e1801f03fa 0x206c6b886fb1821 0x36c08189fb0f8e) (w 0x2edc2ca8c5708f2 0x19b417581eb0f2e 0x20c0338d690c0e 0x170c0408b8f175a))))) (q (q (q (q (w 0x12c49e80491a6a 0x206558809905c6 0x20e600846d140d 0x2060248bf50102) (w 0x1c7c6458819189d 0x266402584331a5a 0x26630f83fb09ea 0x270c00f81fd13f1)) (q (w 0x160455e8a82827b 0xdac09e80a70902 0x18c3a38045085e 0x13d404c83450016) (w 0x12430f8d350b86 0xfec040804b127a 0x1165fa80490106 0xac613852f10e1))) (q (q (w 0x165c5ec4081804e 0x29c0058d430107 0x34d41fd842f027a 0x2660138c3f0136) (w 0x26430380831921 0x2664013802b1a6a 0x2ccc2e189f10102 0x11423e809b0092)) (q (w 0x12c0598ab107f6 0x7043038c908107 0x1ed41768c210b2e 0x24f43cf87c71036) (w 0xac0258d351562 0x170c4f88999004e 0x11f404d80491666 0x20e04183fb008a)))) (q (q (q (w 0x4f405384f50015 0x20c30f8d7f085e 0xfec599847d187e 0x2664013804b1a6a) (w 0x20e02280490b86 0x1e7c3e388331035 0x17c4e6826713f6 0x73c09681430896)) (q (w 0x332c5e3409985c6 0x2fbc5168a350f8e 0x183c005809916b2 0x35040c981fd1a86) (w 0x30044e1811104a2 0x20404184850966 0x2ac4013899913e2 0x12c0248d350b86))) (q (q (w 0xb2040c045127a 0x170c5ee8081107a 0x20e1fd8049008a 0x170c4ed8c490ce5) (w 0x2ce2978b768133 0xb41f1838f0321 0x170c60084b31386 0x12402580810106)) (q (w 0x112c02f819a827b 0x19cc078830d174e 0x12c04c813d0016 0x35040408045127a) (w 0x170c25989c303a6 0x2060418c010092 0x18c02780fb0ce5 0x4f40058c89043e)))))) (q (q (q (q (q (w 0x12c69a83fb0102 0x270c0e98d41008a 0x300402485c30966 0x19fc69740458106) (w 0x116025804509ca 0x2d140ac86070aa5 0x9dc2cc8c4c8093 0x1f9c3f287950fd2)) (q (w 0x12641398c828097 0x1e1c67b85991446 0x323a025c8210096 0x8840b1894d0a62) (w 0xc1c57586210096 0x13e2b487ba8097 0x2bcc2408cd70ebd 0x31c067801b01a6))) (q (q (w 0x13bc2768b270222 0xa44007804508ae 0x2bac66488868103 0x2aa402580810616) (w 0x13bc276886718a6 0x17da025c0451042 0x5140fa81cb0cce 0x5641b885d1134e)) (q (w 0x12c51388eb03fe 0x20630e89008097 0x25c2041c2bd1559 0xeb4595409989da) (w 0x2c741f385f9162a 0x2c423f876903c2 0x20a067c5d1060e 0x1efc3d587f704e2)))) (q (q (q (w 0x22646b540838fe6 0x99c312813d8e9a 0x20843fa8083165e 0x23ac40c821f019e) (w 0x11402580810132 0x20613b86988097 0x12e3fa804b13f5 0x15644bc836711c1)) (q (w 0x7bc0f28bb70c56 0x12c0e88b890cf6 0x12e27680450ba2 0x20e2ed86770589) (w 0x9c42a98163104d 0x2664022813d0c4a 0x20c2978b1f0bb6 0x11441087f50096))) (q (q (w 0x20e041804a8133 0x157443b8ab70f61 0x35ac55b87aa819f 0x15945c6877e827b) (w 0x33243fb80810f2e 0x1284067830b0fe2 0x264041804b1332 0x200a041c0451042)) (q (w 0x13b443840998aba 0x1140e8852f09de 0x2fd402580831712 0x2162041c9410097) (w 0x1fda067c04b0ba2 0x1fc20a1c89913c6 0x5162ae804b0e66 0x20842e889f10279))))) (q (q (q (q (w 0x64615e895482bb 0x33c0a2804b02b9 0x208409e40cf808a 0x22643788190827b) (w 0x33e06787f4828b 0x7442ef804b10c1 0xc4a067c045019e 0x2f4a0aec53302aa)) (q (w 0x27ea0c9c21900ee 0x327c6c7419b8106 0x1140cd84a10cee 0x20e04180cf0096) (w 0x2faa0cdc1bd0349 0x1fcc469874d1132 0x1f743f787f70f56 0x67602280831042))) (q (q (w 0x70605783090561 0x4845b8827d1469 0x2bc0e082b70672 0x17242e7802d069e) (w 0x12c57783050442 0x6740228083019e 0x1d603a8a6e8383 0x2f9a0e7c717117a)) (q (w 0x4cc37e860d1766 0x1a8c339830d117a 0x14cc39741d383ce 0x74c3bf41f58c0e) (w 0xc34133827b005a 0x172434d86730c4a 0x33c0258d6b0ec2 0x67402280831042)))) (q (q (q (w 0x20e3fa89fb0382 0x19ca0cec04b1af2 0x14d442741c18b86 0x2a4058801f0016) (w 0x314c62a84831742 0x2b042ec838f10de 0x20c0258045033a 0x74e35085528163)) (q (w 0x4f20fecaf71875 0x4f6022819d0162 0x20c09e8c1f0381 0x74a0e0c04b019e) (w 0xe3c297886d1b16 0x100c63881fc83a7 0x333c5708af10c12 0xe3c2ec80290b2a))) (q (q (w 0x29c4e18be283fb 0x325c41e84831742 0x29e1c785d9008a 0x165c2ae8d61058d) (w 0x29c30689d703fa 0x31ac09e86a303a6 0x6740e085d901c6 0x11441080cf0096)) (q (w 0x20e3fa80b10106 0x2342053c28902f9 0x2bc16640b182aa 0x38e3658056819f) (w 0xd5a09ec67b0105 0x24fc0e8419d8666 0x114041804b027a 0x20e2e88d6c8097)))))))) (q (q (q (q (q (q (q (w 0x12a09ec4ef12d5 0x177c33541c18cfe 0x7f62e8866a83a7 0x84e02584e50382) (w 0x3104304885d1a55 0x19bc2558bd101ee 0xb211ec04b09ca 0x8f4109804b1542)) (q (w 0x12c272893e847b 0x70411e8ca104a3 0x94e182866e847b 0x34640e08213022d) (w 0x70412841178382 0x9ce2ae87b084a3 0xafe3b0869b1659 0xb1602584e50289))) (q (q (w 0x40c21e88dd0f9d 0x1bec3a6832111a6 0xfbc16242c784e2 0x83c17682c70a56) (w 0x1efc3f887ab057a 0x11402584e50fba 0xb1409e802c858b 0x45c0e0821304a2)) (q (w 0x70468c87f3047a 0x43446e8ba8822f 0x944407804b09ca 0x45c109802d0382) (w 0x37e06f8108822f 0x4260e08d19022d 0x17da08bc5db13e1 0x42209ec5a70e8a)))) (q (q (q (w 0x70402584e51aee 0x139453b81d08213 0x1160258109008a 0x2a92025c6851619) (w 0x1bb434f823302da 0x1cf406087670dc6 0x20ea084c2cb05e6 0x23f20b6c8ef0bc6)) (q (w 0x79415741c18c2a 0x29c2109c20303c2 0xf6428e423d87fa 0x1c03d4251879a) (w 0xb1e2ae881a858b 0xee426443399022 0x13cc02284f6869f 0xd9e1f3801e86cb))) (q (q (w 0xcf630786110679 0xe521b5c0fd06c9 0x1efa1b6c3331572 0xa121c5c7ab0d3a) (w 0x4ba1e3c60b0c0e 0x14b438d412f8596 0x202424387e8879b 0x197a1e7c6af0ffe)) (q (w 0x4421ffc937192a 0xac220dc0d101da 0x238220fca81172a 0x172c5ed442583c6) (w 0x11b617987ac88af 0x11d65198cfd1929 0x1f7223cc5b307fd 0xac22b447f9852))))) (q (q (q (q (w 0x11d222bc3570792 0x2b0a250c2eb055e 0x139615a82af01ee 0x23ea276c5970c75) (w 0x11423f40e981d2 0x2cec6b544ef8ff2 0x1fdc65787dd0f9e 0xa340e084f398b2)) (q (w 0x1bb450e44f79436 0x9bc3b084d909b6 0x12646b5877312ee 0x1efc277860307ea) (w 0x1fbc3d587dd0fee 0x11d43bf847f1b36 0x14ac31384f68a57 0x95227bca1b0c32))) (q (q (w 0x194437c8c71019a 0x18643408b1105ae 0x292c3b742558436 0x189c3928c590f9e) (w 0x18643ee87f90f56 0x286c1e7847f1416 0x95627b886b04aa 0x11433d88a3079d)) (q (w 0x286c12a84850c32 0x14ae195868a89ef 0x202c40482f31191 0x11b4464452d8f5e) (w 0x13da236c48b1002 0x14c429544f7889a 0x1fcc2cc838a8a57 0x14e643f8b468717)))) (q (q (q (w 0x13de30c84f716c9 0x220c2268a1b1991 0x13de27b828b0382 0x100c0058155072d) (w 0xdaa2b2c60d0802 0x1bf423e848107a2 0x58c4be847c8b03 0xa042428261114e)) (q (w 0x16ee1e7886b0432 0x16ec0b180f70629 0x47c03f8261114e 0x21ac10c8281112a) (w 0x5841cb407f879e 0x47e306840118a6 0x1bf42c0804714dd 0x189c08f807f050a))) (q (q (w 0x8642428a1b079e 0xa040e08619153e 0x13dc1408a7909ee 0x1fdc24587ec808f) (w 0x27dc40f407f8fde 0x13de603802c823f 0x17044f78c7513d9 0x25dc3df4581859e)) (q (w 0xd0431387ce8b77 0x10dc2dd886b1856 0x18c40e08a790fee 0x16022ddc0470c32) (w 0x19402e87f314de 0x91438a87611ade 0x1d8431e82b90436 0x70453c87f70e2a)))))) (q (q (q (q (q (w 0x35ac50d80470c32 0x29e42dd87150ec2 0x2a7c3fc8a1b0382 0x160653c87dd0c32) (w 0x2a7c50d886b1415 0x16ee2c08a790c32 0x105c05d81db0d75 0x1bbc49b8299052e)) (q (w 0x180c1fa871510fe 0x1d843ad82f1057a 0x35ac3df84f30682 0x1fe426d84d90f9e) (w 0x1fbc21b822d0c4e 0x1fdc023863114f2 0x16ec0e08a1b0b02 0x29e43ee8619153e))) (q (q (w 0x13320e0c28d008f 0x7410141db8032 0x29243b843ed87da 0x13ce01a853c882f) (w 0x15c11785270e35 0x1a3434a86bf09e6 0x103c0dc80c30746 0x22141f88ad30c72)) (q (w 0x69c21741b99132 0xe8e3b78662845f 0x956023828104a9 0xfb64bc83ed17b5) (w 0x133a279c2710db5 0x185c5a2452781b2 0xa2c023453d889a 0x186c25d842e8517)))) (q (q (q (w 0x12ec0e688728b03 0x43c04845bb9482 0x81c09745d780ce 0x23622efc2f304d2) (w 0x1a1c43d45ef889e 0x106610484188c4f 0x5fa320c83f0cad 0x9dc06041bb8376)) (q (w 0x4c4244871a8cc7 0xe861d0840e8d33 0x2aba2ddc61b0b75 0x2c8234ec87f0dea) (w 0x1aee10d82d7135a 0x1a044df83b90ca5 0x17435d81bd003e 0x90c122886b00ca))) (q (q (w 0xb5c30a828d1626 0xedc26546bb8436 0xc5a265c42b085e 0xf6433746cb8056) (w 0x1e02377cc610cda 0x225c119471f8e46 0x2e42391c96307fe 0x19823a1c02d09d2)) (q (w 0xb23a2c65d03be 0x4ce185830d0266 0x8dc11980c31471 0x2a5a061c1310002) (w 0x111c2c0423787e2 0x1c042b8430b80d2 0x15c63a5887f0e9a 0x1d7e3df820f0f55))))) (q (q (q (q (w 0x27b23b9c881124d 0x14bc52a47778a5e 0x10b430484348f03 0x17342e5802c885b) (w 0x1f9c24787fc886b 0x1eb60ad87808f0f 0x17d23e3c5690fb5 0x12021f4c5a507d2)) (q (w 0xe9c3bb40a38146 0x170400d85a50bf2 0xb3e5f082ce8fb7 0x1fda404c57d0aa1) (w 0x209e3fc88198702 0x14bc1d68be11011 0x1ac25e842e9013 0xd141b744bd8c3e))) (q (q (w 0x6ec653483386a2 0x6846aa41bb8272 0x1006200888a907b 0x2a036c06d083d) (w 0x2a421cb3310a2 0x25a4263406180c2 0xef4383484f90d6 0xabc07b83168e0f)) (q (w 0x1a044274851856a 0x1bf2427c86b098e 0x364217482b9056 0xc04564485d80ce) (w 0x21a61da843090cf 0x19b44b980ff0059 0x2304392486f8cd6 0x16541d6839290ef)))) (q (q (q (w 0x11b441343ad8b1e 0x11b6505852d0fee 0x21fc32f83231039 0xc8e19c863b0eb6) (w 0xc8a236c2b908d9 0x11b418182e31152 0xae458a8c4115ce 0x178c2d9859705d6)) (q (w 0x2792171c0f101fe 0x120c3f487ff07e2 0x1e2c59186090c2e 0x22a43d085610412) (w 0x1f24291881f058e 0x1ac35743239022 0x121406d8c4115ce 0x16cc2cb82eb1196))) (q (q (w 0x11b607880ff01ee 0x165c1758bc10cbd 0x123c31f452d8b66 0x120c3f5880107e2) (w 0x1e8659186090c2e 0x1e843f4c55d1039 0x1e8c2b082090f1a 0x1fa23d0c2bd0a46)) (q (w 0xc8c29687a11152 0x16cc2f180f701fe 0x1e8618182eb0b2e 0x1fa63b68899106d) (w 0x1f2c236865f0f22 0xc0c2d9859705d6 0x14b43d0881288db 0x3fc181832308da))))))) (q (q (q (q (q (q (w 0xbac2d985e301ee 0x197c3f4879a8647 0xbac18882b50436 0x11b607b85b30b2e) (w 0x5fc242808701b5 0x36a043c2911196 0x114c226808b098e 0x21e30580870c56)) (q (w 0x1214573855d1409 0x2d44043862d1196 0x182c308821b0906 0xc4441e82b502d2) (w 0x16cc2cb82eb08da 0x3dc2f385e30afe 0xb8c19180f101fe 0x15f42e385c5005a))) (q (q (w 0x170c2e085a31386 0x21c2e187f8810f 0x11b610d82b4810f 0xa3c16344c78622) (w 0x2d442b0878b02fa 0x131c188883d02d2 0xb8c19180871022 0x15f42e1802d01ee)) (q (w 0x15fc2e285c10bce 0x21e4e185a30b8e 0x13020bec0290d95 0x185c31342c78c36) (w 0x24299839685c7 0xc8e1418c1a8623 0x2ef403ac0751701 0x1d437e44c78e2e)))) (q (q (q (w 0xb203ac15b131e 0x22e2296c3d501fa 0x2c621abc3570792 0x49e50c8817024e) (w 0xd92275c4eb0059 0x13a4275457d87b2 0x13ae13f824489d3 0x87c00545c580ca)) (q (w 0x3fc1b2421d843a 0x196032849c843f 0x194220bc41713d1 0x34c21a7c653069e) (w 0x15f4336449d8976 0xae404d82b28bcf 0x2264380863d08ca 0x213c48782e08d97))) (q (q (w 0x12fc26183b10f3a 0x12fe34080d9003a 0x17fc288845513a9 0x18ac25f801f038a) (w 0x1854327865101b2 0x29d43c244bf8d02 0x233a288cbad0dc6 0x7c45b345ff8d02)) (q (w 0x8ac1ab83970aa2 0x1014345422b8c1e 0x246400543978c26 0xe5c30684058a66) (w 0xcd4345439786ae 0xe5c00485310c26 0x367452f8bba866b 0x282c278810105d6))))) (q (q (q (q (w 0x25e42d985c9086a 0x8a4345800b06aa 0x1844102822b14d6 0x21423f83350c1e) (w 0x2394315862d1456 0x16bc4c1884b0b46 0x12fc37c80d3019a 0x287c2ff86150d02)) (q (w 0x2982042c6810c2a 0x185451541018d02 0x21604288df0d02 0xb41b285d110c1) (w 0x19b407f866a8453 0x2166d480848457 0x183430785310809 0x18b44a5820303c6))) (q (q (w 0x1be406686810c2a 0xcd625f85af010a 0x84e10282131759 0x1ce21aac4550ef5) (w 0x18141a083550ac2 0x257423f8c45086e 0x17fc24282130c56 0x1a0430a83350202)) (q (w 0x212c4c18085162a 0x36a425f85a30b5e 0x2bac2748ac6810b 0x10d446b802c8203) (w 0xe54298895e8427 0x1e4240847d07a2 0xd062e488de866b 0xd5634086151259)))) (q (q (q (w 0x1f121cbc56d0efd 0x101653285250022 0xcd61f7833508fd 0x1e4c3dd8a310ef5) (w 0x101419a83970d52 0x16b42298287175a 0x18ac37c80cb1622 0x36a425f85a306aa)) (q (w 0x18b404286531216 0x307a19ac6150d02 0x20e55081010106 0x1bbc11483410455) (w 0x114c1438d9d0d02 0x36a40428b11066a 0x1a0430a862b0c5a 0xa401385e0810b))) (q (q (w 0x18ac22a80848203 0x1602042c6810c2a 0xcd647784bb1ab6 0x1e5c3bf84190fe1) (w 0x106440943418f7e 0xd563d187cb0f1a 0xb21cbc4871225 0xa12202c5d90bb6)) (q (w 0x422142c6110c1a 0x311a084c20704ea 0x74e33788b703a6 0x100c00380290159) (w 0x20ac4be846e815b 0x56c14280770646 0x1db2142c28f008a 0x1fe41ff81438286)))))) (q (q (q (q (q (w 0x173421a82850807 0x51c04285b3172e 0x20b220cc1d1008a 0xa40568a6f12be) (w 0xe2c3fb446f8aca 0x1bb458387968717 0x1fdc4f187610f56 0x154c25fc14908ea)) (q (w 0x181c2374561808a 0x50c4f0446f8ac2 0x1fe423784d30287 0x10640a380850516) (w 0x11be5cb804503a2 0x2f9c61f85130125 0x181c55c88b308f6 0x114c63d84e30c62))) (q (q (w 0x144e0ae8c53051e 0x26c21184bf0ab1 0x314c20c80850716 0xb4289828b02ba) (w 0x1140a381d108de 0x134c0a187f882bb 0x214016851302ba 0x11bc0e88045028e)) (q (w 0x576015885e8287 0x22f418a860f131d 0x10640ae8143050a 0xa3c0e88045028e) (w 0x2b42738a028287 0x15440aa83510016 0x181c0228b770aa6 0x100a056c28f139e)))) (q (q (q (w 0xf1c0a38085172e 0xa3c0a189cf008a 0x124056414783a2 0x50c22a81470b66) (w 0x2b629e804983a2 0x202a0a1c2f30f45 0x3ba0a3c80314c6 0x3fc438415d80d2)) (q (w 0x30416589ca850b 0xc5645f82328183 0x1cf21c5c1350181 0x131452844038ec2) (w 0x81c1c544198ca6 0x2eac5f9438b84de 0x12fe0348c6e88df 0x144e301843b0821))) (q (q (w 0x1eaa2b0cb351979 0x1dac005456585e6 0xc343a1456d8e8e 0x11340484581971e) (w 0x50c3c745cd80ce 0x176e006882e8287 0xac0138365022d 0x17862438da0822f)) (q (w 0x2d203dc00500f5 0x1c05a4005800a 0xbe017800a800f 0x2a021c0430015) (w 0x174005404d809a 0x17e02f800a80bb 0x2a02dc05b0015 0x29400540ab8156))))) (q (q (q (q (w 0x2e031800a814b 0x1d8a031cc1d0d45 0x174c48d40b581fa 0x181611088668bff) (w 0x952340c9331635 0x12ec02542558516 0x1a2e2e087768097 0x317a2e2c2190b89)) (q (w 0x2ac286473998a6 0x2ce2e980b28a1b 0x36623a1c0450ff1 0x242954747843a) (w 0x1d8e31b89e28a57 0x26ca2b0c6370ac1 0x8f43094777941e 0x14c429980408ef7))) (q (q (w 0x15641f583c88083 0xa143a7896f0a62 0x2274377822b09d2 0x19ba115c9410b92) (w 0x15743e143c989d2 0x22140dc8ace8f0b 0x136c07085048373 0x1e2e17a865e81c3)) (q (w 0x9923c6c05118d9 0x35a23c8c15b00c6 0x1acc20147938c36 0x11342154403840e) (w 0x2a3d1c32d0f43 0xf4410f44f589ea 0x6e624781b88fd3 0x137e26f82f70cc1)))) (q (q (q (w 0xbfa331c2f30cc5 0x9723ffc26d040e 0xed41a548119702 0x32fc07a80068697) (w 0x204c07a80049027 0x209e1f185f49027 0x1fca338c4e90ce1 0x8441e6482b8b32)) (q (w 0x21ac0248cc68423 0xf3602281d104aa 0x17e2023c281008d 0x79447c8acd06d2) (w 0x1bf407d802d086a 0x56c6038063131e 0x21ac1fd82cc86d3 0x20b60ad8558859b))) (q (q (w 0x20be4b984e90cd5 0xf2c437484b8cfe 0x26e20e9c67b03a6 0x17c04a484f892a) (w 0x128e25188de90bf 0x2c2a433cadb0c79 0xbdc4da487184fe 0x576144815c85ef)) (q (w 0xf2243dc9310f55 0x13437f43c99442 0x220e33e866c8dff 0x894443cbb70cd5) (w 0x19b2441c8830cfa 0x35b42744887910e 0x27641a0488b8cd6 0x196427784530cfa))))))))) (q (q (q (q (q (q (q (q (w 0x20bc44182250c2e 0x114c56b43418cfa 0xabc3df43418682 0x18fa441c2b90586) (w 0x14645d68cc5090a 0x20ac078830d0612 0x173c463802d12ba 0xd040f984530cfa)) (q (w 0x13bc5c3867d0cde 0x2e1432c82250c2e 0x2b5c1a085c90682 0x5540dd41f388a6) (w 0x21ac3df4225823a 0x13a4598430d8046 0xfec30b86128683 0x17a42ac451990d6))) (q (q (w 0x16400086348bd3 0x1ab45598a528c6b 0x1844215463f89be 0x2bc429467d8c16) (w 0x12041e8802c90a7 0x214e429881708fa 0x10c244ac5c10b1d 0xd94399434b8696)) (q (w 0x256a399c02b004e 0xe8a44bc6870c2e 0x1e721d1c4750a22 0xe8a288c01d0772) (w 0x27145ed83550b66 0x134c23f84f9004e 0x7cc0e8852706ab 0x225c14388b1010a)))) (q (q (q (w 0x182c5c5851d07aa 0x23428f851117aa 0xfac227863306ea 0x2a443ce43a38d0e) (w 0x170427384cf0032 0xe8c2128bdb005a 0xf545ea86070a22 0xdd4046851f0a3a)) (q (w 0x18cc1f580851716 0xe8e44b844f0d0e 0xd54015825117b5 0x17bc293808d0a3a) (w 0x326c295832b03a2 0xfac04281f30c16 0x1a1c31982871162 0x256c1d18897089e))) (q (q (w 0x2d3c2f742518d0e 0x18cc1288dab011a 0xe8c44b844f0d0e 0x741db879c811b) (w 0x1a1c1f583a3011a 0x94668a82ae811b 0xabc2728a9b10a1 0x164c1e9839286ab)) (q (w 0x1a9441e43a38b1e 0xf4e10d856d0342 0x116a227c05f085d 0x10bc2158067107e) (w 0x2c6c30943fd87fa 0x14463748974899f 0x214a28ec5650cbd 0x314c6b284811ac6))))) (q (q (q (q (w 0x2429b83a28a4f 0x15b602f84308747 0x129c05784e711e1 0x28c1c88c6c8bdf) (w 0x28e62980d901aa 0x47e08f863d103d 0x1a9632788490ca5 0x10663528ad90831)) (q (w 0x14a629482150d51 0x120226bc4d70bc1 0x17866298739149e 0xad2352c32b0eb1) (w 0x117c38d46e99aca 0x2dac2a188f48e73 0x1c7c5cb87fa8f3b 0x14bc44a471f8dc2))) (q (q (w 0x2b4c38f81d10ff7 0x226416184071596 0x1cf431b807e8e3f 0x189e30b86271132) (w 0x18c421782671355 0x1b84161844d0c2e 0x8241fd873d090a 0x1f7a313c8990c4e)) (q (w 0x1f8c0e885230e72 0x20ac38f87fb0c4e 0x165c69288c5030e 0x82441b82f10e7a) (w 0x24aa313c6f11132 0x8404f43cf879e 0xa160da82848e3f 0xf3a39cc6270e85)))) (q (q (q (w 0x1ce444c863703e6 0x200456987ea879f 0x189c44c82c3079e 0xb8c08f43cf8e72) (w 0x189c44c82c30c6e 0x8a208fc3cf0e72 0x34940c3859107a2 0x170c33682eb01fe)) (q (w 0x165c0f9867b118e 0x22645b5882b0de2 0x29fc34c411f823e 0xb0c104827711ea) (w 0x281424a80170dc2 0x2dac31e8279074a 0x11408f88990586 0x8a43ce87fc8453))) (q (q (w 0x11408f86e11132 0x12240898c928453 0x15d4692462788be 0x1ed438d82ed0a42) (w 0x15d608f86f10412 0xfac0f18b5502c9 0x17dc2a9855107ca 0x189c00b41e38bea)) (q (w 0xb040db8699894a 0x1bc4370827711ea 0xb0c31e8b6b074a 0x13ec08f87f51132) (w 0x1a6239cc4070452 0x8d416081b70816 0x1ce43c3827711ea 0x47c37886e10412)))))) (q (q (q (q (q (w 0xe9411484fb008a 0x2264161863d16d6 0x9dc53f871a8d33 0xb0c5b586e10412) (w 0x15d239cc6991132 0x8a433f85c31116 0x1a6444c8b6b0b2e 0x22645b5882b0e72)) (q (w 0x6b60d68d248453 0x1bc41048627162d 0x2264161863d16d6 0x231438f81148aeb) (w 0x1c6c04f80e71a4a 0x1bc4104840b00a6 0xb44161863d16d6 0x18d40c5848f1132))) (q (q (w 0x1aac36686bf0daa 0x82413c8a7d0d2a 0x3145b583a50de2 0x8e444c82c30c7a) (w 0x20ac2b786e10586 0x14e104889916d6 0xe9435f82790d29 0x2264161863d16d6)) (q (w 0x14c205803700b2 0x8e444c863d018a 0xde37082090586 0xe9424a8575002d) (w 0x2dac0db82c30c7a 0x102c25280371132 0x6dc27d86e1046a 0x2dac1d2853f0e36)))) (q (q (q (w 0xdc44c82c30c7a 0x39c0d640538412 0x62c01f809f0042 0x1b34378820911f6) (w 0xe9435586d50d2a 0x2dac0db82c30c7a 0x117c010c0371132 0x2f429f871b007f)) (q (w 0xbc469288c50226 0x18f401b86f10412 0x16644c8b6b0586 0x34944628113007d) (w 0xb0c31e80370de2 0x764160403f9132 0x2264161822d0c7a 0x16408f881d0dc2))) (q (q (w 0x44c14d409f8452 0x1c6c01f80210002 0xe9434a853f0d9a 0x21f45b5863d036e) (w 0x226416182091016 0x8a402c80370de2 0x7640294021813e 0x2074116809f0042)) (q (w 0x86114811f00b2 0x1faa01bc3911635 0x141201fc80b0876 0xd142184053877e) (w 0x4f40f0820280b3 0x168c04fc58f0bee 0x10aa05ec52f0b82 0x187c25f4113868a))))) (q (q (q (q (w 0x1a8c1a2867c822b 0x1cec09f8b528317 0x8f20d6c0690c3e 0x6b40dbc73b0276) (w 0x766052801e835b 0x212c4b985cf0681 0x14cc2b641e18cfe 0x172444342038c0e)) (q (w 0x8e630b877a8453 0x19ec13cc887153d 0xb062e9828f0537 0x1cf43df85190d5d) (w 0x2eac3058899023e 0x2da43d542c38c2e 0x1fdc5d582c30dd6 0x5245cb86150ff2))) (q (q (w 0xb0429785c10aa6 0x94442842c1878e 0x7a161c0270052 0x66405580a1070e) (w 0x10f43ee40a18342 0x10412242d18f9e 0x2ef413e87171702 0x22721a0c21902b6)) (q (w 0x2521d2c8e103ca 0x43410e8219058a 0x2d640d6800d0512 0x301c60c42c580d2) (w 0xefe0ad871716da 0x10ac42e8a8d05c1 0x12ec520830b0c36 0x102e22386790b76)))) (q (q (q (w 0x182c225806900b1 0xbfa02cc21d0c22 0x6bc539443d8ebe 0x1b5438d898d053a) (w 0x2874012803b0072 0x117417e82ff078a 0x83c41c892705f2 0xf441d640258de2)) (q (w 0x2a141a7403b8b2a 0x19c20d7c61d05ae 0xa762e18b8f0b02 0xf164e983ab0745) (w 0x18e222ec5690fb1 0x4243d5445f8ac2 0x4263cb877f0fee 0x200a046cb970119))) (q (q (w 0x26bc428449590ae 0x1fdc2ef8796894b 0x146600186cc897f 0x41c08286c70d19) (w 0x14fe1fd8852820b 0x2c740cc8d6508d9 0x359424042ef85de 0x124c5ca456198a6)) (q (w 0x14242198aa3070a 0x9c1fd8c01034a 0x28c00f45758012 0xac4540838919b2) (w 0x4a43094581815e 0x3fc05782b70a1a 0xfec58d8029019e 0x187c30d85008b77))))))) (q (q (q (q (q (q (w 0x14241ca89c50b76 0xa406780ff1a0a 0x1422067c3fb1636 0x3fc07e8d050b02) (w 0xe560678b1b07f6 0xfec361805f18d9 0x2c6c54080cf01f6 0x160605783951a42)) (q (w 0x24c04881750521 0x1074636812b02eb 0x16043038617084e 0xc0c16182d30392) (w 0x2a040cc80f101f6 0x33c1ca88f11a42 0x2bc1fd80451636 0x109c20e8174819f))) (q (q (w 0x2bc07f80f111e2 0x4ae30b80b50c3e 0xac415080a305d1 0x28e05780271502) (w 0x2d405183030255 0x24305861f0c36 0x344c2b1412b819e 0xa440bc8177044e)) (q (w 0x24e3ad80930122 0x25e20bac82b0c71 0x5d45168201031e 0x4ac2ab81010126) (w 0x108c2428427083a 0xc0c4788d210802 0x28c17580ff01e2 0x2bc01483fb0d12)))) (q (q (q (w 0x182c30380cf0012 0x17bc30b80b50c3e 0x44a049c0450c36 0x5d421b8c3d090a) (w 0x1db434d88990c4a 0x183c4cd40a38ede 0x2d461e8c4c816b 0x16f433085b30286)) (q (w 0x28c3fc8bcf0cba 0x1fdc41587f5179e 0xbcc028812e8147 0x10dc3fc87970862) (w 0x5d43b0869b0c4a 0x23c4241848512b2 0x28c26987f70f56 0x2bc01483fb040a))) (q (q (w 0x1fd45e78093019e 0x1dfa051c0450bde 0x18942b58c3d02be 0x1fdc0ba87610d36) (w 0x31a44788423090a 0x1fd405182a101fe 0x2bc01383fb179e 0x28e2f780cf0012)) (q (w 0x28c11083030541 0x33c00480af004e 0x31e40e68aa28147 0x14d42848c010332) (w 0x33c1fd89090722 0x1eaa051c0a3016b 0xfec2188051097e 0x253422680450ff2))))) (q (q (q (q (w 0xfec24189590676 0x28c04980cf0052 0x2242080c0af016a 0x1134051412b82ca) (w 0x1974056812a8287 0x4ae02287f90b7a 0x5de24281750fed 0x22640bb85e10855)) (q (w 0x183c0a1812b0eda 0x134c07f8c230542 0x9c1fd80a30202 0x24c0678009015e) (w 0x124c50940a3816a 0x23c42f083850aea 0xfec05184b10a12 0x24c0678009015e))) (q (q (w 0xcec30940a3816a 0x86c15080ff0906 0x2404980b50146 0xfec01380af019e) (w 0x28e225842c8127 0x5ea05ac06701b5 0x55418840cf82a6 0x2d1c48f8aa481b7)) (q (w 0x4ae06d823c8203 0x6da0a1c7051069 0x14c462141778c22 0xa245ff8d0a82f3) (w 0x7f4016417b80d2 0x2d9c18941b786ca 0x10ba0fec02b0c26 0xa2412042918016)))) (q (q (q (w 0xb4e10c88708483 0x5ba0edc01d03b5 0xdfa0b7c02b0b9e 0x68411c41438286) (w 0xf2c5ed42398436 0xc4633d886107da 0x242189c5ad0ca9 0x91219dc10d00e6)) (q (w 0x35e30e80d705be 0xe56015802706c9 0xfb633687e90b19 0x26c407e80f9166d) (w 0x172200c3050e7e 0xb0c0648005000e 0x914121814108da 0xe945ed40c98436))) (q (q (w 0xa0c4e642438b92 0xa0c4c789fa8587 0x1eac3df822113fa 0x13f417582f305e2) (w 0x20ea20ec2770596 0x1be400f805f019e 0x35143c98349068a 0x3414184b10ae6)) (q (w 0x11f454a8364819f 0x19c16180c70216 0x9dc09740c78966 0x1443cb8d470fee) (w 0x2540ae80cf05e2 0x31c04980770f7e 0x1143fc8821034e 0x20943118283001a)))))) (q (q (q (q (q (w 0x69c0638111086e 0x188c41284371042 0x30040c5825c819f 0x55c0c181fb03ca) (w 0xd241f083748223 0x6040e18182825f 0x54c646885e8303 0x7c5bc83450302)) (q (w 0x4be0068283025e 0x33c01680770bb5 0x10dc0638111025e 0x341418821034e) (w 0x27ea063c623104a 0x10dc6c480770f22 0x33e412800d0506 0xdd41d8818b00f9))) (q (q (w 0x79400f80ef0692 0xb40ab81830302 0x1f60068283025e 0x2d6c16582eb10cd) (w 0x186c64687f700fe 0x10b41178277068a 0x40c5fe80d30f2e 0x10dc03382c3012a)) (q (w 0x209400682831042 0x1f2063c0c70c46 0x20844128437019e 0x1f64fe80c70c46) (w 0x31e07680f5012d 0x1fc41a882250ad9 0xec400f82010aba 0x10ac3a4815f06ea)))) (q (q (q (w 0x33e0d389fd001a 0x57c3f883370405 0x27f406781a70aba 0x1fdc165814e819f) (w 0x19c1178485098a 0x44625f87f881df 0x4be11681db008a 0x53e1a983e306e5)) (q (w 0x4b43df82bb0e45 0x184c3fc82271636 0x16cc2e485490a9e 0x1eac13685f906e6) (w 0x19440a485e882af 0xae448187f90202 0x19dc4504101840e 0x1b7c43f8b470ff2))) (q (q (w 0x55c1b08101046a 0x4bc2d78c7d0fda 0x1fbc0068345034e 0x7c100855d0fe2) (w 0x1eac103826d01de 0x14cc0dd41018692 0x10bc02f811d02aa 0x3bc00f82010202)) (q (w 0x341a28349034e 0x15743f8820704da 0x144447b40ef8f56 0x3b46368b1b0f7e) (w 0xb403980910206 0x5540a4800d029e 0x9b40d3810182b2 0xd842ac4103868a))))) (q (q (q (q (w 0x23d43df411d8bf2 0x3b43b782b30dc6 0xbcc048865f01e2 0x172421a87f900e6) (w 0x4e45fc811d0b66 0x5fc09681cb037a 0x1eac11681030402 0x19ca048c00d068a)) (q (w 0x53c17585c906d6 0x1bc4a489470ff2 0x260c06987f7031e 0xd243d58091003e) (w 0x2322048c485001a 0x1fe441582f3083a 0x23443c087f70596 0x40421786070c36))) (q (q (w 0x1eac13681a70122 0x2464fd83450fde 0x244028842901dd 0x16cc20e83808123) (w 0x23442a982cb0ff2 0x1fbc0af83510202 0x10b4242826d034e 0xd9a077c7f713f6)) (q (w 0xd4402f81550376 0x19c4fd815f06ea 0x181c305861b01de 0x1eac0068091019e) (w 0x1940ae409193fa 0x27f4006828900cb 0x1f40488797164a 0x20844128437034e)))) (q (q (q (w 0x1940bd407d8c46 0x163a032c00d0512 0x2460b48d670b8e 0x33e1418c8d04c1) (w 0x273404a810b00f5 0x1834217407b801a 0x186c32740958c0e 0x406033883e81df)) (q (w 0x2a454580370a7d 0x186c1fd84b10c82 0x1ba407285fa806f 0x6646a086810b22) (w 0x92c3618c0b0b4e 0x6da081c09307f6 0x19bc33583090b9e 0x2f2c5e6866e823b))) (q (q (w 0x20ac4ae8a96825b 0x185c53b847f0d5e 0x2eb44b3812f8ade 0x282c096890f0526) (w 0x4743df412d89a6 0x4b62698a0b025a 0x4b42b7862f0799 0x55e022830c825b)) (q (w 0x287c5d58209025d 0x55c50582530f7e 0x28fc454812d09a6 0x8b44978156825f) (w 0x159c3e74157825a 0x7043f881d10892 0x55c5d587970c56 0x52a0abc12d0efe)))))))) (q (q (q (q (q (q (w 0x1dfc53b87f101d2 0x4bc3d582bd025a 0x55c505811d0f7e 0x165c5d840e989a6) (w 0x28243fd86eb023b 0x1e0409e81490d42 0x17da096c2930a5e 0x52c0fb86eb023a)) (q (w 0x9bc09687f10dee 0x231c3d582bd0ff2 0x47626980e90fe6 0x9a4096862f03a1) (w 0x4743bf890f0f2e 0x231c3fc8a0b0f56 0x47626980e90fe6 0x1eb4591861703a1))) (q (q (w 0x231c50588a90046 0xfec0a2412d89a6 0x170465c81d10eda 0x1eac08e820f0b66) (w 0x1fe414982f1025a 0x1fcc26988c71416 0x1124081411d81d2 0x1efc43586170c56)) (q (w 0x1fcc4638a0b023a 0x1e32074c4d301d2 0x1eac0fc89dd00de 0xbac3b086050dda) (w 0x1e5c540873d005a 0xbbc6b28485071e 0x350442186810b22 0x1b0c00e85a70332)))) (q (q (q (w 0x24c269824b1816 0x2ee4572406f87f6 0x1fcc1fd84d30b6a 0xbcc435861700de) (w 0x40e02287f90f56 0x1fe43bf82f30715 0x1fc40e080ad0f2e 0x185c03787ab0206)) (q (w 0x21ac498804510d6 0x1fc44478ae480df 0x1e43d680ac8207 0x443cb40798a7a) (w 0x1bc3df8011808e 0x40c03c80450ff2 0x1bc3df82f1057a 0x2b72023c0450ff2))) (q (q (w 0x11401181d107f6 0x1e402387f30022 0x1143fc806f0f7e 0xbc426981908023) (w 0x1bac44c86f107f6 0x7040e887f10296 0x1143fc877f0046 0x1efc00887ab041e)) (q (w 0x14f40e8404780de 0x1e040564079808e 0x47c3758b690292 0x11c03c81c10f2e) (w 0x1bc3df80110f56 0x282a008c0450ff2 0x4607480110cf6 0xa82023c0cb1025))))) (q (q (q (q (w 0x2272037c0270612 0xe5418840798cf6 0x2b60f985c914ee 0x19ec2e4888712cd) (w 0x40e18289fe81d3 0x4761e086ad1499 0x1260e887ad0091 0x47e26f87451069)) (q (w 0x124420880bb08c9 0x1db4380876f0e2a 0x4be05582b0825b 0xdf41bc81891089) (w 0x1aa42bb8579042a 0x27d43fb413d8e6a 0x1724443896c828b 0x249c3d5414b8cf6))) (q (q (w 0x101c1e7876d0022 0x55e3df846f0ff2 0x2fe45a889a70949 0x5f4365415d922a) (w 0x6845c1876d06b6 0x101c0ae80091322 0x1dd40ba415d87e2 0x34303860b02ba)) (q (w 0x126422a8bf3051e 0x1fb426a846f045a 0x1fe4203815710d6 0x1ec174415d8fde) (w 0x2abc54082a100da 0x21fc37a80c71b12 0x5d40a7875b005a 0x181c30582c1163e)))) (q (q (q (w 0x11545f9828f001a 0x21ac3f683f102ba 0x1264237822d02ae 0x1fbc3fc8637080e) (w 0x126412a810880db 0x1fbc3fc8637080e 0xa34064407b80da 0x2b4c15c81090c32)) (q (w 0x7443f686370932 0x1b403d87f9080e 0x474283406d8fde 0xf404e80130172) (w 0x148c41a86b30d92 0x119466d83c301ce 0x1974330874508c6 0x1d9443f86f50e5a))) (q (q (w 0x1efc03687610eb6 0x13541f8835d0932 0x1fe420381d10fda 0x13544bb87ef00f6) (w 0x101c03d81d10fda 0x4e3f787f90932 0x1dbc38a89130f9d 0x954662403d8932)) (q (w 0x101c31e81d110d6 0x1b401e87ec80db 0xf624c876d1132 0x1982036cb470f4d) (w 0x1d84282863d0632 0x244c44287150e52 0x126426a806d0872 0x198203dc03d0ff2)))))) (q (q (q (q (q (w 0x11d401e80b98022 0x4c03d87ed10d6 0x4e3f787f9080e 0xf601980bb0139) (w 0xfc401180490fd9 0x2eba03dc619080e 0x1fb42b784d50a46 0x1aa41e3804912ba)) (q (w 0x18643fc802305f6 0x1d6c03d8bab0412 0x101c1e78acb0eda 0x2eac00987ef0932) (w 0x8343a0837e80f7 0x105404e83290736 0x1c1400f803d016e 0x140441a8a810d92))) (q (q (w 0x2abc17583c30136 0x1d1426f846308ca 0x1c5443f86f50cc2 0xb2c3b0875b0702) (w 0xfc424c86370e7a 0x21ac3f6809d89aa 0x18645d5807b0f7e 0x1fbc3fc84070c16)) (q (w 0x1efc024802280f7 0x101c0e8886b04aa 0x2743cb40498026 0x13544bb87bf0442) (w 0x12643fc80490fda 0x15a04ec0130fde 0x10442328b050066 0x1d9438a86f50e5a)))) (q (q (q (w 0x2de1f887610eb6 0x2cf2063c1b90ed9 0x18e40ba84630a42 0x126444c87010ef2) (w 0x2da064c4d507e2 0xc643588ad30d7a 0x32439485050dca 0x19743a284df0b66)) (q (w 0x135424c80c70cc2 0x27414086b7045a 0x1fe43f780490fda 0x94a009c07b0026) (w 0xfca024c67b0802 0x179a03dc0130cf6 0x229204ec66f178a 0x244c38a87610092))) (q (q (w 0x1143f687ef0932 0x1ec22a87cf0026 0x1ee04e862c8093 0x4a04ec6730025) (w 0x2745e688b70cf6 0x4c2e480490026 0x19a403d409d8092 0x1ea05bc2870cca)) (q (w 0x4c33d8013050e 0x1ec333827880f7 0x124143809d016e 0x2b400940498026) (w 0x4c33d89671456 0x181c1428a7680f7 0x4a03dc07b0026 0x100a03cc07b00f2))))) (q (w 0x12643d587971422 0x1143f683f10fde 0x12602480790026 0x32dc03c80130946) (w 0x4e02486190026 0x49811a 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(1,220456510832658),(2,981874339568910491),(3,981891931754954907),(5,959373385405841557),(8,136904231067743),(9,136904231067733),(11,217708402933788),(16,229256563482677),(17,1144037462735388731),(18,1032557456617333661644003663906),(23,13020446739),(27,9335110967620284154043),(29,71939757254721205347827882),(30,1270046982769172501),(31,9371954912317672464473),(32,127008827957397),(33,106663500800149),(34,2089179),(35,119859452272791),(36,136902687563861),(37,1139534415682773193),(38,116011497177243),(39,109963646017594),(41,871611341004838072228642357280),(42,102762273731957281459183645),(44,117111478722739),(45,106663500816533),(46,106664775925909),(47,117111008805013),(48,959373384130732181),(49,1040442027123564713),(50,8265114239652869873833),(54,115459795290551527685185608),(55,77077654918930103683768474),(57,106663500832919),(58,1040432681274720425),(62,15033376857),(63,138553499271261),(64,563016480049528885),(65,1153061709319774391),(66,2072825),(67,131407546245311),(72,71335294362929936121258146),(73,120410818961567),(74,1022438076189417620),(76,126458870571104),(79,9445804952208749117608),(80,8670884048183659585691),(81,990909029500354708),(82,873801142919995547),(83,815248300920062116),(85,873801142920011931),(88,1148544913740472483),(89,9408897950511386706078),(90,8117526762517664342170),(92,14094433991775138848830),(94,1153060608600236200),(96,38388006738036870464552996),(97,762596454446163486473927884835),(103,7158160957198992457890),(107,9335047897981899915421),(109,127007016165539),(111,432388448268328987),(112,115465402853035462873514015),(113,1274547283727392786),(114,123159329726664),(116,140204444541097),(119,1153060608667254997),(128,1139541013624955029),(129,9408911463508352622755),(130,29319771881885788356698130),(132,9297978767249117274204),(136,1144052855897251860),(137,73752592536779443454681283),(138,117110270763172),(139,1148547112629625007),(142,115457101611025164501631006),(143,14463967798671241338958),(145,1071986467646333097),(147,8080547705979137286298),(149,1040448626072551593),(150,115758115625862551181082653),(151,58639912860837070832418975),(153,9408879919619531792553),(155,1387139475112869933),(158,68623626614880074489694215490347696146),(160,11476992165),(161,32039412254177979615526942),(162,16711950460),(163,9371999958216127406176),(165,140204444541144),(166,983027153281856454814268317747),(167,1040450275071565960),(168,126455917781049),(182,1139542112129949884),(183,9408902441467032993960),(186,208922913775708),(187,117112149811369),(188,8523341629039725543619),(190,139651869827254),(198,1135037410910306460),(201,104465887043743),(205,1053937981793280162),(206,113263322398919),(209,71939794188730202393526444),(211,14295916665),(214,1013427026294882473),(215,42540427869410970600658438075108966570),(216,1148547113099509926),(217,1369127825113989160),(218,127008761438415),(220,1878069770197860437),(224,16711999669),(231,1071983717189591209),(233,9408961004756474142907),(234,96725281459813916304801824),(236,7527145383217088184475),(237,1135030266232520877),(238,11437481256048577101871),(240,17114603707),(241,633897239908285429748992491688),(243,140203236384963),(249,17114800353),(250,69823841733316148160954516),(252,1396149973036736534),(254,73752998410183411869597864),(264,1878059873988960291),(265,9445773411616248111262),(270,13020602547),(271,123160269275327),(273,1148518522038804630),(276,140754603122919),(277,633902378470208089876736688297),(280,841825826218405933860268695589),(283,37782916801080430097506354),(284,75264303258655935939649707),(286,14295916706),(287,9187577545776375963797),(288,846776247359185044),(289,1153061707843240104),(291,9002839870919159349396),(293,8670969634171584471212),(296,7600905337914900496554),(297,1153061707239088311),(313,126456051998774),(322,127008761438399),(325,136904701288617),(328,604181238061297200780279193762),(333,1148554810150936760),(334,1153061708111814839),(336,70729171052474814881349786),(351,1715997914080157784),(354,8302007727800288977065),(355,139103322153147),(358,616564869915907603014637543578),(359,1058472920656478411),(360,116561655308377),(361,117110606323893),(369,16711950549),(370,14228742341),(371,138552223965370),(379,210015244525599),(382,115463853326510728799469615),(383,115463853326510728799469599),(389,1139534415078768821),(393,1153060607593390268),(394,37782326334113491792052260),(401,855784545857093791),(408,124808261599429),(410,77380587606839582848098514),(412,138555109982332),(413,68010047220550132426768520),(414,909835989534924979),(416,9003051542850559189161),(421,604181540292752104437975629972),(423,633901773675225360191439995036),(426,628943363761831025346809839786),(427,1153031469125877936),(433,8486475165788941131945),(434,123160269275294),(436,8707903644818099069097),(437,123160269275287),(438,8634116682268498550983),(440,8523301082347682996388),(448,4686036005155095937084),(453,4686035978764199305257),(454,932356736383549611),(458,15034212527),(459,1531277205727518793),(463,12986944728738331992096),(464,7140250009032021575736528674111565),(465,8707921668563799457955),(466,1153061707843240111),(470,71939757254718455763452074),(479,1040442027123581097),(482,71335294322393141763981475),(484,1153061707843379390),(487,15385706070337602936885),(489,4949497273782438214504299143331994),(494,106389051217826065685258313),(500,1153052362262978765),(502,633902377916828291163829829855),(510,626471413024359536801676288187),(511,1720477324451766382),(514,140203773485214),(517,1148557008301629650),(521,1071985919098577069),(523,38386973864503724363874363),(524,9445872510601206079675),(525,123157987205275),(527,76169337240741745947525269),(530,1153048513368162479),(534,990910679573102740),(538,16040911006),(542,945879888628059184158852177951),(543,1008922878186299481),(551,73752592536779443454623906),(555,9445773407217732042920),(557,626468994619286449688080244892),(558,138551887888505),(559,14020534418896506036332),(565,57491017589530227767376192838092308498),(566,846779546430947482),(570,139650460467263),(572,1720506461778788479),(575,14631469139),(580,218259165700130),(585,139101912670395),(586,126458871218272),(589,123708548628649),(590,1139540463198052540),(591,210018935758942),(592,9371792766241902772287),(604,123709890928812),(606,8302007727800892956829),(607,1135006070667141140),(608,139104597319867),(611,69822255308822209512153254),(613,604186376143618027993171329179),(615,1099002567986790587),(616,1148557007966085307),(619,12986944727089064615967),(622,1720444883556851791),(623,210015244476447),(624,115457101678586854822494238),(626,76775607935975732257636522),(628,140202833862830),(629,9002857885317668946068),(630,208923115102268),(631,14228111443),(632,139653010940122),(633,1693419986855043127),(634,73753145925589205517770901),(635,1040442026519478430),(640,138552223965364),(645,1878054926387961875),(646,8633950029289935356063),(649,102763159216209064656003092),(652,155585324793874),(654,210018935758958),(659,626468692387858565978746405026),(660,227054654545955),(661,1040439828905640104),(662,122608902586519),(668,1860056471602683959),(669,231452700983333),(670,16711852201),(672,12544276913065319637074),(682,129208120033446),(685,1040455773703495846),(688,8117553791814291906722),(690,12214853695),(696,933445177037821636662268747858),(702,131406673731742),(717,13355938164155175510058),(725,9335110958272690364570),(734,14094366441082954178654),(735,4095654622004349616158),(738,1098981675453816989),(742,9187437903399454163080),(747,8302007727797335933064),(767,1148547663124029642),(770,1058448729051619482),(799,14353287334229856444462),(800,9335151508813493272732),(806,9335119975917104308402),(817,15495837047796296769589),(824,9445881514501254660270),(833,5152311451789907329214400867582106),(837,129208120066204),(838,213310356422684),(839,216058464321554),(840,216059135492124),(841,218257487577106),(843,139104932864213),(845,3449209),(846,8377100688286760867958216534483026),(847,3547457),(848,102266125508775),(849,13020618931),(850,130857387466947),(851,220457316237342),(854,213860246470686),(856,217708537167902),(857,231453774987314),(858,3137883),(861,139104932552885),(864,3350805),(865,1099007515789058211),(868,3219739),(871,13624737989),(872,10183039606441044516882),(873,16712106209),(877,1693419986855043128),(878,828758550046359688),(880,3416373),(881,3449141),(882,115465402853035462873514063),(883,102762052371028396944760900),(886,3449143),(887,1153061706232447158),(888,3416379),(892,16980484252),(894,8523224525002509721750),(895,73753109108653454597046427),(896,3416411),(897,2761035),(899,10441334571815429300290),(905,36573400640615597048528916),(906,3449173),(907,1040432131384615062),(909,229254751731762),(910,1071985919098699949),(912,9187577547977010069652),(914,210015244501047),(915,2892123),(918,3514721),(919,73751264213560905136619668),(920,3416421),(921,1148544913606402223),(923,3416427),(926,208915598639157),(930,210015244501039),(931,73751633161954827477205143),(932,9002984002601856041117),(935,113262516822174),(936,5111771402567281864138860839665860),(939,762626076966171254961583095862),(940,130857387475139),(942,4612231013361833705528),(945,14020579461491594838141),(948,855787295844245658),(949,1099007515990450354),(953,38387859308217061452742711),(955,427445830382119131187872109894350653554741),(960,15772475558),(962,126456320434234),(965,210015244632111),(976,9187577547977010069700),(977,75264635273027666491039939),(982,129208119910569),(995,139651399532665),(1001,126457259958374),(1005,129208120090800),(1023,115463853326546462927396895),(1028,1067482319807004875),(1032,8523413676736950714534),(1033,119857237680279),(1035,846779546229661850),(1036,9297731030781738582076),(1040,136354475966553),(1041,73751411792017094171631673),(1043,1153052362329940169),(1044,9002984002601856041141),(1045,15704498285),(1046,1071983718196240553),(1047,1153061708313141435),(1048,1071986469458452675),(1049,8523368656685273522371),(1050,215509513912350),(1051,208915598770229),(1053,1139540462862508220),(1054,1058449279075770522),(1055,139104127639708),(1056,3383607),(1059,1062978719374139562),(1060,1139541013624758459),(1062,1099007517198532786),(1063,1711436583984865309),(1064,76773726363573865208463530),(1066,139653010940079),(1068,140204713033950),(1069,140204712902863),(1072,140204444598494),(1073,16040845503),(1074,563010433741979690),(1076,73752629430267590873817236),(1077,136903896236219),(1078,129208120066218),(1079,1153061708312985787),(1081,9408979022453854183644),(1082,136905574064344),(1083,4685914399168258302005),(1084,1414164371814653978),(1085,16711852086),(1087,3383679),(1088,210564597612600),(1089,7010564482210179031093),(1090,3416405),(1092,40545916528978670063829794310695854130),(1094,11584834533905645584426),(1097,1720444883154198590),(1100,3416445),(1101,3121529),(1102,140754603008190),(1103,73752592536779443454714051),(1106,208919692550236),(1109,1139515171880214682),(1110,210015244378174),(1111,1144036913717887150),(1114,628931273101677823104461815962),(1117,1148521271623344282),(1118,1071983720075288745),(1121,71939794188723605458084010),(1123,140204444573918),(1124,4686036004055584063548),(1126,130855172128870),(1128,140203236540582),(1129,206716306915383),(1130,228706539470903),(1133,1071983720075485385),(1135,15436677288),(1137,121510263562434),(1138,1067481769648562348),(1139,77380587606835733886230722),(1142,136355481845859),(1143,140754468643004),(1146,1387175209643450404),(1148,828762948495548552),(1151,1396148323836420118),(1153,1148557009576886460),(1154,1720444883154198587),(1157,1153060609204125877),(1158,1071983718196240547),(1160,8671010170415783207082),(1166,14130620340011451170884),(1168,72241988714110318246510746),(1169,106389051217826615440957501),(1170,8781708649257691013290),(1174,140754200461525),(1175,17181909205),(1176,16711852215),(1179,210015244632123),(1180,9335065933273479381152),(1181,1071983720075174051),(1182,17114800341),(1184,140204712976606),(1186,4686036004052966744086),(1190,1099002567986733239),(1191,1153061708111864030),(1192,1071985917353828522),(1193,208922041360443),(1195,139104127262869),(1196,128656686538949),(1198,15705358435),(1200,1099007516393103538),(1202,851282596235452572),(1207,1153061706299465897),(1214,1144036913717919918),(1215,112712626946228),(1216,139103322218668),(1217,139103053717676),(1218,4686035998557220560949),(1220,11363577201006901370909),(1221,1040435979809480854),(1225,126458065264724),(1226,1071985919098724554),(1227,1058450378654703779),(1229,1071983720075436227),(1230,16711852213),(1231,1711436585126076507),(1233,855787295844130979),(1234,7416419872882147115156),(1236,4685914399168258334775),(1245,13624737991),(1246,1067481766225600674),(1247,1153060608666992821),(1248,9335110951675620638893),(1249,15906726044),(1250,1004406083547447455),(1251,905324691983769766),(1252,116561655308372),(1256,209465085984824),(1257,1062978718233223331),(1262,563000534647611412),(1263,8523251548799699968169),(1264,1720477324451766366),(1268,210015244501051),(1271,1071985916481134748),(1273,140204712829109),(1276,8781713147908308115632),(1277,1884281),(1278,1376377),(1279,1071985916682657955),(1280,11806479191216354689072),(1285,139653010899039),(1286,98967321780281),(1290,136354878259320),(1291,12544222867670566584397),(1293,16711950517),(1294,6287821823397080316826903453614098),(1298,1878054926186668085),(1300,138555109474428),(1303,2435204423603860971538),(1306,15436415097),(1307,73752592523266994365243547),(1309,1153060609204248796),(1310,1071986469458690123),(1312,1148557008301629628),(1315,12765570287955625025562),(1319,128657827389637),(1324,116559507824724),(1325,1787975233433673746),(1326,13423149177),(1327,1917027),(1331,15385007945872021471258),(1332,12544200349672429494291),(1333,1099005316765802659),(1334,1053954476615459010),(1339,140204444541150),(1340,16711852216),(1341,1144037464950333535),(1342,229253677752355),(1345,16644882600),(1347,9445746396616225005728),(1348,8486475165788941131912),(1351,139101912670389),(1352,138554371817629),(1354,990912328840634522),(1356,229256563884124),(1358,1139541563380875466),(1363,1062978720179380399),(1365,4612231013362437890104),(1369,1751970081485447198),(1370,37782916629923850497703956),(1372,127008761307339),(1373,76168525286725338861633592),(1375,15436677241),(1377,1144045709810909342),(1378,1693419986049638456),(1379,140204712902846),(1386,1139513522209980564),(1388,1139532216055341243),(1391,1062978719441445059),(1393,1153061708312830135),(1398,75262569062031781549850772),(1399,1148548761762881719),(1402,1139544861982859484),(1404,119860593516741),(1407,9003002017000365596873),(1408,130305551278274),(1409,995399983804268701),(1413,959370087072440498),(1415,1153060608600146101),(1416,1153060609204125883),(1418,15906611389),(1421,13020651699),(1422,112162871140533),(1423,127008761045161),(1424,1139515171880214698),(1426,990910679573217461),(1428,130307363242181),(1430,1693479915943305304),(1434,208915598770235),(1436,7010605019007691284634),(1439,1058458075168858268),(1441,11363464596172743024660),(1443,1720444883154198583),(1444,6789212563826609037448),(1445,230905831325749),(1449,9003024534998502178964),(1453,855785096552456355),(1454,959370086871089316),(1455,8781713157805590405283),(1457,1139540462862295221),(1463,4612172439626495467540),(1464,1148520721666203814),(1465,1387177408398270500),(1469,1878069771338784859),(1471,1376359),(1472,69823804871354847736512678),(1483,16711950505),(1484,828761848849703048),(1485,1638521),(1487,102265051635863),(1493,16712114228),(1494,102266796671027),(1495,8376949635118416150647697652203550),(1498,7010605019008362463400),(1502,1040435979809628329),(1503,8523224523902394065032),(1505,4686036004055584309303),(1508,109963243364404),(1510,140201558532279),(1511,136351657132089),(1515,1711436585126027349),(1517,1153052360450621608),(1519,604170960900400745493048942740),(1520,119860459299015),(1521,71939794188730202729169068),(1524,9335124487216131555484),(1526,1067454278904684692),(1528,1067477920552427668),(1536,121510733455532),(1537,1139541563380678826),(1539,127007486189734),(1541,16040943774),(1542,115457101723629448165965854),(1543,11275280441),(1544,11806479191216153337888),(1545,12080586809),(1546,12214804537),(1547,9408879925118163730598),(1552,4612172441275964235802),(1553,8634080632029593223327),(1559,140754468380845),(1560,12215083159),(1561,842270998262964375),(1566,136354475868249),(1572,140201558532283),(1573,68311909709049317496742046),(1574,4612231013361833672757),(1577,14698569890),(1581,9002857884217955917972),(1582,113263121064133),(1584,113812272791734),(1590,63475763668198435427893396),(1592,9003006503005659103389),(1595,1058470717337813140),(1596,8707921672961711890605),(1599,14094366441083222614110),(1602,122608030015637),(1603,138554169589859),(1606,106664910143639),(1612,131407344656581),(1616,138553901154425),(1621,14094366414690983952478),(1622,9298194964216057405525),(1624,614078712491954930941619781780),(1626,1053942376483864633),(1629,1035930177400258623),(1632,1013430876733325493),(1633,900822188578897983),(1634,102266662002749),(1635,1144037463138140328),(1636,138553499222109),(1638,113811936993429),(1642,136355146694762),(1644,1058450378587398298),(1645,1035927978377003071),(1649,140204444180655),(1650,1153051261945897136),(1651,100066833408057),(1654,1144050657008746559),(1656,954862088324022309),(1660,1099002567986733237),(1667,990909030104334517),(1673,1860115304400543806),(1677,8265096218102433816648),(1681,71637525696215513090637978),(1683,16980385973),(1689,1139540462862434485),(1696,1071985918628880557),(1699,12483723315),(1700,11806461176817845182512),(1701,1414215499306721333),(1704,1860040527677186101),(1708,1243039682212888597),(1711,1013420429225042077),(1714,986394983572717723),(1734,128658296479850),(1736,139653681111143),(1747,122608969900226)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2441063 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x4a03cc6d30025 0x12446f807b972e 0x43403b8096811b 0x5940048456812f) (w 0x1fb204ec5530aa2 0xf3c5eb87bf10d6 0x1474415876d1132 0x2eac3fc85b30b82)) (q (w 0x18cc143840700f2 0x7cc3438453011a 0x9343ab40ad8026 0xabc25087bf175a) (w 0x2a4437186ed031a 0xccc31d85950ec2 0x7bc0f484571106 0x154404e85970292))) (q (q (w 0xa1c05681e30aa6 0x1a1c046863304ce 0x182c5d5845300f6 0x4c0f980790c0e) (w 0x93a024c0490c6e 0x1740fa40798062 0x12203dc5330a62 0x672009c0131436)) (q (w 0x14041d140499572 0x382046c1a1132e 0x1d4c396874b10fe 0xde42468462813b) (w 0x31c41448140815b 0x240c1a7864d035e 0x242c02282d70436 0xf545e640b78c3a)))) (q (q (q (w 0x25042e4889d105a 0x170c1f6866a818f 0x2ce413240c98b46 0xa7c32840e19846) (w 0x3241e886070b22 0xb42e785a310b6 0x1342064c309060e 0x339442d40e795b2)) (q (w 0x57610c884c82af 0x1ea400980850f6d 0x191456f415f90f6 0x1ed201bc4b1006e) (w 0x5963d3815f0ad2 0x23ba0b4c5690f4d 0x85c09e40e781ce 0x2c6c293413d8e36))) (q (q (w 0x186c20c84b1006e 0xb402f833a806f 0x340bf837102aa 0x8f430f829082f7) (w 0x60630d864082ff 0x3820c1c25b1701 0x173c2be836b01f2 0x2f32070c3050442)) (q (w 0xaba0c4cac710b6 0x112c032418b808e 0x8f444f817e80cb 0xe340ec418f8c3e) (w 0x664050802d0706 0x81c17e40a1833e 0x11e02382b68323 0x17e20cec22104a2))))) (q (q (q (q (w 0x7fc2cb85f70a1e 0x187c089817e835f 0x19fc1214113847a 0xb5c1a041b787d6) (w 0x70e2e48aee8377 0x1ba0e8c6771139 0xbf4606406f81f2 0x1d2c43f884103b3)) (q (w 0x32c00241e389b6 0x265c66c80f903cb 0x7d6106869283df 0x170c33b80c90cd9) (w 0x230c0cc89828193 0x7ee30d84190c86 0x19b2073c67701cd 0xc1433b8ac701c2))) (q (q (w 0x20ec15c888881c3 0x2c629980b083ff 0x80e30f806918b5 0x171445d881304bd) (w 0x89610d827f060a 0x41205bc677016d 0xc8418f81ab0072 0x1a7c47f82970532)) (q (w 0x1d2c3aa86f11082 0xe610782ed0e9a 0x83c01280011439 0xfd450e4001915a) (w 0x9621d87130a26 0x2d7a03cc03500f1 0x41c34641058a6e 0xae424983270732)))) (q (q (q (w 0x31416482348357 0x3161cf85050d1a 0x4da0ffc61b03fd 0x1f4312413784ee) (w 0x8be04287f6844f 0x4c3ee424f8026 0x47a12ac7f704a3 0x21412a425b89ba)) (q (w 0x18ec165879884ab 0x24c412a4269933e 0xa061ed802c84f3 0x8f430b844d089d) (w 0x48402389a2850f 0xa363b58286808f 0xba2046c18d0119 0x21fc05c429181b2))) (q (q (w 0x49c15c863d0eb6 0x12142538c011a82 0xfec36180370fee 0xde02287f90c2e) (w 0xdc2408391050d 0xbac13c83171586 0xfec3618093008a 0xea421940378c2e)) (q (w 0x162c2368b1d0756 0x49e2028ac28173 0x11b42c88bf11639 0x66414f8aec852f) (w 0x3ec05c8127052e 0x1b0c67c84f518da 0x185c10d876b04f2 0xa5e27687f68173)))))) (q (q (q (q (q (w 0xdba160c4450a2d 0x7041ad84950892 0xb0400884630916 0x274c1bb83a9074e) (w 0x22643808297078a 0xc243fc865f0eda 0x218c093802901e2 0x2c7416a83d30b66)) (q (w 0x8f411c883d0572 0x9e405c860d07de 0x185c10d876b05d6 0xdc3f686bb0fee) (w 0x113443482868173 0x31da078c23d0c2e 0x9e409380fb00be 0x8e630b823d099e))) (q (q (w 0x76c07d82911169 0x9e402f828718da 0xdc1718b1b047a 0x21242c841db8172) (w 0x1642148c1eb102e 0x18441f8181053e 0xa4401680fb18ee 0x5f40ed85ab1306)) (q (w 0x8f42678b1b04f2 0x10620c0c2390c2e 0x60211cc6170cea 0x191c1434181927a) (w 0x231a148c6170832 0x76c280839307a2 0x6042c582b50522 0xdc30b8b1b099e)))) (q (q (q (w 0x1d420c0c23d0172 0xe1c196844d05c6 0x185c0c0823d006e 0x1654043859283b7) (w 0x1dac153853503b6 0x60604286170302 0x76e0d08b150789 0x7cc0be80870759)) (q (w 0x68429b800904f2 0x1fe2043c181006e 0xa463fb80111192 0x31242ec803b118d) (w 0xdc17580870522 0xae40d085370012 0x60441e88490b2e 0xe8c04285008013))) (q (q (w 0x6040d0883d0012 0x5f2004c0370172 0x49c1d6803b118e 0x1dac29b80f704f2) (w 0x185c36183fb0552 0x218201bc0090556 0x10ca01dc17d07a2 0xec1c98af90756)) (q (w 0x49c30b89c30b22 0x359402180a501ee 0xaa43b58037047a 0x9e400482ab0c2e) (w 0x10cc22489508013 0xee30b8095006f 0x270401d82e30999 0x7c4ff823d0c1e))))) (q (q (q (q (w 0xee00f84130012 0x8f430b8037085d 0xea01bc00913fe 0xee00480371606) (w 0x21e1dc83ab0b21 0x107a01bc0370076 0x124c30785350086 0x27fc461858f163a)) (q (w 0x2458180871386 0x1e8c2ca403b806e 0x8f430b860f1636 0xee01d800913fe) (w 0xec3b58043056d 0x244ff8617006e 0x1dac6b282b6806f 0x183c4928b1a8077))) (q (q (w 0x27fc30b80370076 0xab44b040378012 0xb41e88a950ac2 0x664049824b1802) (w 0x185c146403b833e 0x10c205cc00913fe 0x2e41da80f7889a 0x6640528043003e)) (q (w 0x27fc30b823d0ed6 0x3c2021c0370012 0x36400f876b00be 0xdc0cc80430562) (w 0xa1c30b800913fe 0x185c00489ff0ed6 0xee41d5858c8087 0xf6a05cc42b0ea2)))) (q (q (q (w 0x21d433d85ed09e2 0x185c19e84210c56 0xf54339811081e3 0x9e4028815f01e2) (w 0x185c00489ff0076 0x16140218b1b0436 0x24b2078c101006e 0x185c27883db0bda)) (q (w 0x40433d866c8203 0x244ff803b05c6 0x40601b85850c2e 0x1fe43fb80111785) (w 0x19cc24289830972 0x40419583d50866 0x8f430b827902be 0xdc0cc800913fe))) (q (q (w 0x3c42cb80431636 0x185c22683fc81e3 0xa8c004810183f6 0x4460218b1b006e) (w 0x1fe205ac10b0169 0x173407e86731786 0x440af853d001e 0x2d424284b901a6)) (q (w 0xd1c00f81110fee 0x66413c833d068a 0xab41518b1b0012 0xb42c285970086) (w 0x2d601b819f01e2 0x8f425c844d0171 0x244ff803b0332 0xcac01b860f0c2e))))))) (q (q (q (q (q (q (w 0x1e840218b1b016a 0x185c00489ff047a 0x10c58d80b50656 0xa8c58d80090202) (w 0x1d2205ac0370086 0x20c41c3801f089a 0x66411e80b50b1a 0x183c30b800913fe)) (q (w 0xde01b80431636 0x10e00c8b030995 0x183c58d832d18f1 0x2c6c49084ce816b) (w 0x1fe414781088173 0xdc13c85c30c62 0x260c30b876b0436 0x2e400c842f090a))) (q (q (w 0x113430b8009006e 0x66415940d380ce 0x10641fe86471306 0x57c03f89dc81e3) (w 0x113407887f704f2 0x1dac10d87970012 0xec42340f18c2e 0x14417180f08077)) (q (w 0x2401b80b90076 0x7a078c6170d86 0x3c407b8347016a 0xdc05c876b01a6) (w 0x1e8205ac6170012 0x35439040d38c2e 0x2c540698347003e 0x2d42bf82b3039a)))) (q (q (q (w 0x185c01b80090172 0x185c2268042816b 0x270c05a82ad0012 0x1972021c6170ed6) (w 0x1fe450584670d6a 0x16cc24284cd0472 0xb8c3d087ed006e 0xddc361803b0136)) (q (w 0x10c2c9832d070e 0x185c3b582ad0a6a 0x2c0c51b403b816a 0x10c2c9832d0076) (w 0x185c3b58535055a 0xa1c01dc0b50012 0x1332021c6170d86 0x130c40c40b98926))) (q (q (w 0xae43fc8a0b0172 0xabc02182e3090a 0x35940558587080a 0xec58d84cf014a) (w 0x2430b86c3016a 0x23201dc0370b66 0x10e66c89970196 0x2c741d983a713a5)) (q (w 0x111434b85170086 0x1407681db03de 0x33641fd89970196 0x236004803b047a) (w 0x76c30b823f0859 0x32c002802915f2 0x33641fd89d3132e 0x1134004803b047a))))) (q (q (q (q (w 0x265c66c80cb1386 0x10c004803b047a 0x2401d823d07f6 0xddc533876c800b) (w 0x1fe453d89d30a3a 0x2340028239107e 0x265c66c80cb0136 0xfbc1fd87ed047a)) (q (w 0x2401b85b30076 0x1fdc00987dd04f2 0x1b8c5a54005810a 0x8b42cc8cf116e6) (w 0x143f2827902be 0x7043ca400982d6 0xa2c3be40098012 0x3a43be40378012))) (q (q (w 0x11fc4c240098012 0x1e5429280090ff2 0x21ac13c815f006e 0x1562004c0050fca) (w 0xa6c2fe83d502e6 0x338c43781d317b6 0xde2e48a770cf6 0x261278009045d)) (q (w 0x2674004403b8a7a 0x23617180088087 0x52c3fc82f30181 0x81c09a826b089a) (w 0x57c24587990f06 0x10c01d800904f2 0x2ae04287f7011a 0x2d1c3cc838b0f05)))) (q (q (q (w 0x11340a587f905e6 0xec004827902be 0x18e43ad887f011a 0x10c04287f70156) (w 0x14c46b286828087 0x2ae01581fd0c1e 0xb46b288550599 0xdc1fd8a6b0156)) (q (w 0x2404980050c2e 0x2f0a049c2790076 0x14ac008842b090a 0x1fdc30b86290126) (w 0x57c01b87f9010a 0xec046892f07f6 0x1fb453c82790012 0x8ba004c0090086))) (q (q (w 0x1fc400280091056 0x1429e8b7e800b 0x66a002c24f0fba 0x33c406040098236) (w 0x286c3ca820904ea 0x4c17182f10efa 0x1efc0f987f9028a 0x331a008cb97000a)) (q (w 0x183c03d4005800a 0xde02287ec8027 0x2143fb899d04a1 0x10e49e82548077) (w 0x44021803b0009 0x28a4002c2550a7a 0xee02d8c6c8023 0x10e2c780a10b19)))))) (q (q (q (q (q (w 0xada02dcb1b025d 0x20203dc2af03ca 0x11403e879700fe 0x236619807a810b) (w 0xa840d280191025 0x1c03781c28127 0x884022801900df 0x1ba00cc3051316)) (q (w 0x640d282af0196 0x1144c582a1009a 0x145418221060a 0x1365da85f88033) (w 0x1434577802d0796 0x4940b385310a96 0xc1413280190c26 0x9fc0c640198442))) (q (q (w 0xc1412f89bd055e 0x1be00c8a910442 0x3e457785e304a5 0x1bc090807b056e) (w 0xc1413280450032 0xa0c12f40198442 0x64037c221060a 0xa84049818a8033)) (q (w 0xc141418b5a80f7 0x206c43288148127 0xf2c0b740a1800a 0x312c54885cf15de) (w 0x46c0ca80f51026 0x11c04681290126 0x114182801900f6 0x305c51a40ab8442)))) (q (q (q (w 0x24c08d80771896 0x11c04681290c26 0x114182801900f6 0x156c50a40b58442) (w 0x16cc57784e906d6 0x61c02380b50142 0x1ec04681290126 0xac415c8019008a)) (q (w 0x1411083050156 0x2bbc0f083948033 0xc140ce81ed011b 0xae00c80450056) (w 0x1a049c27f16e1 0xabc15b86ff0196 0x99411181e902c6 0x11400c80270056))) (q (q (w 0x232003c3050442 0x884182826503e2 0x99403781668033 0x6600c8221060a) (w 0x99400c81531505 0x660028221060a 0xb2013c82b04d1 0x17245778c23036a)) (q (w 0x99400c898b02c6 0x1c30383050442 0x1ec023855a8033 0x2bbc07e839506ca) (w 0xc1411080450b92 0x6419c802b83c2 0x1be00280070c0e 0x2362e8839515dd))))) (q (q (q (q (w 0xa0c50a40a183c2 0x2dc401581e1010a 0x1bc050807b008e 0xc1400c80070c0e) (w 0x1e0028221008a 0x11403d80470125 0x1c04683050442 0xa72003c01903c2)) (q (w 0x143fa40198cfe 0x142ae87f48057 0x244419983ac808f 0x13a43a781eb0362) (w 0x114297894f01fe 0x19fc00c8c610fe2 0x660f080470b86 0x19fc00c889d13f5))) (q (q (w 0xeac5f140198056 0x26fc5878a8f0cda 0x6406485c3185e 0x2162023c5a30cee) (w 0x642e1860707da 0x300a037c5a30cee 0x55c5f4853511ce 0x36417081c5037e)) (q (w 0x6406485c3008a 0x1bc51d80470b46 0x168c03789030cee 0x1a6c4698164808f) (w 0x1fc03e86390ec2 0xf5446d8aef08ba 0x15440158597008e 0x1be2e180450032)))) (q (q (q (w 0x1fbc3d58b7b11a9 0x1fe03e87f700f7 0x97c15c82671575 0x1fc11088bb0f5a) (w 0xb433980f901fa 0x1fb4399806f1892 0x165c02385c3008a 0x1be015801900fa)) (q (w 0x99412f828302cd 0x1fe18282210a5a 0x45c03f855d1199 0x170c2b78aef0206) (w 0x1fe037802b0032 0x1d3444c899f0131 0x1fc042cca1165a 0x11c02287ed00de))) (q (q (w 0xac00c807d0b2e 0xadc182808480df 0x14d42978583014a 0x1f4037860f0a6e) (w 0x11c00c80450fda 0x6601589c30b2e 0x1be59a899f0f81 0x1403fc9fb0fe9)) (q (w 0x1e04350886c810b 0x169c00c80851012 0x741674019808a 0x163c02287810d42) (w 0x642ff85c30a5e 0x1260248550810b 0x3cc0b9805d1349 0x14041d3804d0a5a)))))))) (q (q (q (q (q (q (q (w 0x2c6c02d86730fb6 0x2cc1a88c4917c2 0x11446d88d10aa2 0x4142ff852f008e) (w 0x640428aa70b86 0x170c29785ff0092 0xd2c0bf40198032 0x11e11e800b0c3e)) (q (w 0x66002801900fd 0x13617b87450d59 0x203a02dc2710ee5 0x143cf407f800a) (w 0x23600287e6810b 0x1f5a049c0051041 0x1431040a1800a 0x2ae0028688814b))) (q (q (w 0x2052059c0050f69 0x1440340b5800a 0x30600287888173 0x30f2064c00511d9) (w 0x1466a40d3800a 0x3a60028cec81b3 0x2f3a076c0051961 0x183c03a4005800a)) (q (w 0x120c3f64075917a 0x1bf40318bc881e3 0x9dc03b8a0d04ce 0x13da031c151000a) (w 0x1de0ad800d11f2 0x25e0068451012e 0x1fe205accb50169 0x19dc04140f38032)))) (q (q (q (w 0x3d622385d68107 0x236a07bc61d1215 0x172c41340fd8b96 0x4064fe802a81ff) (w 0x33a081c4510589 0x9640c140cf8d46 0x2b61f880ac8213 0x232022c0450449)) (q (w 0x1a1419a410b9326 0x45e1f8812c8223 0x64208dc67f0455 0xfec3f6412184da) (w 0x49e62987ec824b 0x1fb2094c3890fd9 0xe3c3f6412d8722 0x4d625387ec825f))) (q (q (w 0x1fb20a2c4a90fd9 0x12b43f6414b8956 0x54e27187ec82a3 0x1fb20abc4e70fd9) (w 0xe143f6415f896a 0x59e25887ec82cb 0x1fb20b5c4710fd9 0x11dc3f6416f88e6)) (q (w 0x2be05787ec82e7 0x1fb2054c0a90fd9 0x12cc3f6417d896e 0x60625787ec82ff) (w 0x1fb20c1cd650fd9 0x11ec3f6418b88fa 0x64624087ec831b 0x13220cac45909e1))))) (q (q (q (q (w 0x116427c419b88b2 0x40e0818064833b 0x31a084c2570211 0x41402140c78cee) (w 0x44630d81108087 0x30a08dc0830235 0x49408840c38416 0x54428b4111888e)) (q (w 0xcec21a41b1821e 0x72c09c85f900be 0xfac419820102f6 0x4e624d8353001a) (w 0x7c2d882df0681 0xda40848bed0c0e 0x5ee13e8bbd0f5a 0x6d629981611021))) (q (q (w 0xda40bd85ad05cd 0xb43a382450602 0x3ec30385310082 0x98412e8c070212) (w 0x302020c219036a 0x30667380b304de 0x1d2a039c0730059 0x11a209ec74d027a)) (q (w 0x180c300857b052a 0x4a0bdc7370e02 0x86413f8c8d0dfa 0xf22009c5330a62) (w 0x19fc33841c18cf2 0x64e5e681928387 0x2d0a0e2c55f00fd 0x72e04280b3000a)))) (q (q (q (w 0x736299853100bd 0x34cc4fc80cb12c9 0xea43678c990316 0x33340c541d3949e) (w 0x6420edca4f12b2 0x184a0f2c18d190a 0x205c00441e98026 0xf7c281400988da)) (q (w 0x61c24982ae83d7 0x7be0c1819083db 0x7b61cc81ed0b35 0x7c623187270a09) (w 0x146a0f9c33314d9 0x2a220fec3e502a6 0x7a111c37307ae 0x18fa0a2c14502a2))) (q (q (w 0x182457a41518e8a 0x8ae1f585f4844b 0x642117c1830315 0x4a40c642398152) (w 0x49c0a2818c847f 0x36e02480db0e3a 0x1fa0a2c12f0b19 0x4a400f407f8a46)) (q (w 0x93e2c684130497 0x632125c24b0b19 0x17540a2425189a6 0x55c0c641458a5e) (w 0x14d40c182b484a7 0x14cc49d42558c1e 0x4b429a858c84af 0x9644f7818284b3)))))) (q (q (q (q (q (w 0x123c11b425d8152 0x97e0948592846f 0x1efa0bcc34502f1 0x5a2130cd470532) (w 0x3054015416984e2 0x304081816884d3 0x90616e82408207 0xb4a081c1030055)) (q (w 0x28a135c103151e 0x297401540a38692 0x9ac26180690146 0x23c0b880ce84db) (w 0xd1c6468c6d0836 0x9b40bb813b0866 0x186c08a806905a6 0x349c081821904ce))) (q (q (w 0x2c02067c26b0986 0x1a430d84330d4a 0x9ae09481e48207 0x7a136c32f1601) (w 0x1a4051418f831e 0x135444085bc8147 0x51c1ff426f8472 0x1f420a3c4751126)) (q (w 0x94463f42758ad2 0x9bc3a5887f028e 0x40c36780990c4a 0x34c01580cf1a0e) (w 0x20ec32986f90bc6 0x5dc52e41038c36 0xac3e3802b0206 0x51e44987ee8207)))) (q (q (q (w 0xc2c128c26d0859 0x40a137c069088e 0x15a466141039a4e 0x1f4a13cc881028e) (w 0x186c52e855d0682 0x40e4f981030056 0x40e08185a31075 0x1d2c43f81470f8d)) (q (w 0x1fe2143c62504fb 0x1984405428b89aa 0x1a41208a5c851b 0x40e08189830056) (w 0x4940f281db0855 0x1be45b141db8c36 0x90637c883a83cb 0xa3e0c88a4f0315))) (q (q (w 0x1fba148c5531469 0xa5e32e829589aa 0x44c08c816d0521 0x80c225802b012a) (w 0x40c02c8b5d00d2 0xbac59084748227 0x1fe444081468233 0x59c08c807d02db)) (q (w 0x80c5ae81410226 0x33c16980591a4e 0x1664f981030056 0x186c09281db085d) (w 0x40c135842e8207 0x44e261861b024a 0x28c185826f0449 0x46602c8a8f0986))))) (q (q (q (q (w 0x27843dc80390f95 0x11d43a5887f051a 0x74c0c684d30c4a 0x49408984330b5a) (w 0xb5c15c80cf0c36 0x46406980690732 0x2a3c26180a30056 0x34c067828700b2)) (q (w 0x130c051802b0232 0x16416b8475151e 0x3e460581a28073 0x4a40c68191072a) (w 0x68e2d484c3024a 0x68a0edc1470ff1 0x33c23a803902da 0x46406982dd05ae))) (q (q (w 0x2a3c26180a30056 0x5c4007403980b2 0xe544be808f04c6 0xa3c0c6841b173e) (w 0x44c21985ad03a6 0xb7c16b861b024a 0x2a3c26180a300d2 0x9fc08a811900b2)) (q (w 0xbc43e0400f8072 0x27a43df40399016 0xe414587f9011f 0xb5c007827d0227) (w 0x34c312874b10fe 0x2a3c26180a30232 0x3e067802b00b2 0x3c0d1811303b5)))) (q (q (q (w 0x34c312874b10fe 0xb7416b80cf0232 0x2a3c261802b0146 0x164a007c9f300b2) (w 0x11e202cc6cf0662 0x8d436f85f710fe 0x1be424e82b912ca 0x1a14002805100ce)) (q (w 0x28e163800f175a 0x10bc216826d0449 0x12ec30d87970146 0xac3e3800f088e) (w 0x43c37c80ee8147 0x28c34283eb0a3e 0x102a051c4bb088e 0x12ec439844704a2))) (q (q (w 0x21cc52089570c36 0x33e30d84bb0146 0x3440678443150d 0x290443986790df2) (w 0x28e25d861b0146 0x32c21986cf0321 0x7344a640cb81aa 0x35442308260819f)) (q (w 0x1efc52f82bb05e2 0x3be5cd802a81ab 0x1be40ce83d90455 0xfac28f810f021a) (w 0x111c34284bb0096 0x28c04180ef0222 0xa3c03384328097 0x5542ac40a38152))))))) (q (q (q (q (q (q (w 0x157466d8d1281df 0x59402f810f81de 0x17cc2f583bb1376 0x18943a58a5d1692) (w 0x22c04480d31826 0x33c55f41118856 0x2972088c111019f 0x304c312874b021e)) (q (w 0x15f41ea80cf01a6 0x2bc02f8395005a 0x1b3c147845b031a 0x1be4588800f0222) (w 0x28c120849305b2 0x16f2087c04b0c36 0x21fc61880ed01de 0x3b44868abe81db))) (q (q (w 0x60c6d384d30afa 0x116c0c6841b015e 0x43c21986cf051e 0x186c05186f90482) (w 0x34c60986250e96 0x1e9a051c00f0096 0x1e5c11a8569040e 0x3b6312874d0dc2)) (q (w 0x19c12082b9019e 0x34c609861b00a2 0x1f42067c04b001e 0x21fc2b4806d80da) (w 0x34c60986250e96 0x2532087c04b001e 0x153414041119652 0x1434646826502c6)))) (q (q (q (w 0x2afc110894d0a66 0x195c2498347075e 0x10cc367810f0222 0x51c2d982eb019e) (w 0x186c0518195052e 0x304c312874b10fe 0x1f1c007804b01a6 0x2bc60540a38056)) (q (w 0x4a40c880cf84ba 0x14d41c3858c821f 0x17e4ff805e8223 0xd6463683db00e5) (w 0x2544345819f054a 0x17c21986cf075e 0x16cc4ff81111636 0x43c0a3829705d6))) (q (q (w 0x304c312874b10fe 0x43c0ca87f901a6 0x2cc29c86de80bf 0x21340e240738396) (w 0x28430d80730442 0x1ce02580b9001e 0x10cc367868b0389 0x2843fc807300a2)) (q (w 0x124c16d810f00be 0x28c2d186570572 0x17e025800f0c36 0x248c039c7250f5d) (w 0x18943a9872d01da 0x22040a382970cb6 0x1a42050c0d31826 0xf742828835017e))))) (q (q (q (q (w 0x1cc05085b7013a 0x1d4c3968cab00da 0xa5c32d81df0c4a 0x34c6098881028e) (w 0xf74061868e80db 0x1e5c3f787cf023e 0x119c1fc83f70786 0x884158809b08ca)) (q (w 0x1cb432d82eb00da 0xa5c0a386e10e02 0x1894440874d0ea6 0x34c00784071826) (w 0xb640d484850096 0xac02f81671306 0xbac0fd406d8ff2 0x220414b81470b66))) (q (q (w 0xb64025800f1826 0xac050c1671306 0x1b43fc804b01a6 0x8240ff405f80be) (w 0x1be40b387970f7e 0x59c081842100ce 0x2972036c00f1826 0x31fc4f083d5105a)) (q (w 0x3e426983650afa 0x10cc367828f031a 0x18943a5887f00da 0x34c007861b1826) (w 0xac025805f02ce 0x22c0c28cc680db 0x164219842b0112 0xb844b281bf0392)))) (q (q (q (w 0x168c41d897f0196 0x17c025800f0c36 0x1b43fc405982ce 0xa0c03a405980b2) (w 0xac609827880db 0x17c02580d3001e 0x9ca02cc7f900b2 0xdf4347405f840e)) (q (w 0xac0d3805880eb 0x2260d3802a80b3 0x10bc24980670481 0x22e30d844b15fe) (w 0x127a051c05902ce 0x21fc0a382970cb6 0x304c03e86250e96 0x11aa05fc04b001e))) (q (q (w 0x1d63808a7d00ea 0x4c406283190465 0x1d43018489026e 0x25342988533005e) (w 0x16dc3f888350d62 0x1fcc6c884df02a2 0x1d3437082930f2e 0x1d4c396874b10fe)) (q (w 0xbe0ef865b0c4a 0x2fc01780a10115 0x21fc0a382970fde 0x186c03e86250e96) (w 0x3c0258c1300b2 0x2243fc802b0146 0x62c1788d4a805f 0x1d626987970f7e)))))) (q (q (q (q (q (w 0x22e0b3844b0205 0x1a8c050c12d02f1 0x32ea051c61b109a 0x19844f080a30aba) (w 0x59c03a80590116 0xbc3a5887f0de2 0x304c03e86250e9a 0x23a02cc00f0096)) (q (w 0x1640a382970cb6 0x1f4312874b10fe 0x3c0258c13005e 0xbe3fc80890056) (w 0x1bbc10f405981ce 0x1d633b889d1282 0x226017804b00b2 0x22745e683cb0485))) (q (q (w 0xbc33b8189018e 0x41c6ac40898112 0x1d5434f81d48117 0x22c11386d90576) (w 0x4c424480030d7e 0x23d411a83f907ee 0x101c370871b026e 0xaec2b58209006e)) (q (w 0x89c3a687850f2e 0xbc00c895d0132 0x3c0258c1300b2 0x7d2007c02b0112) (w 0x1774417402f8416 0xf8c121404b9892 0x74403a8133179a 0x226093822e80b3)))) (q (q (q (w 0x10f2045c83f0495 0x1b9a047c7ab04e2 0xb2051c3f10686 0x1ddc49b40bf82ae) (w 0x22c00e8d328187 0x6cc190401d907e 0x3543cb40c5864a 0x34e2ae8cda8197)) (q (w 0x2be05781570315 0x95c32489bd06a9 0x181c212860b0bea 0x147a06ac4c10d0a) (w 0x4341ba835111c6 0xfac21b800d0936 0x1d2c43f851c81cf 0x16cc07380ed8c4a))) (q (q (w 0x3c693800501aa 0x181c21280fd005a 0x13045cd83eb0d0a 0x147c32589c481ab) (w 0x1a1421b810d1272 0x16cc07684c10c16 0x109401680d517b6 0x1a14260860701fa)) (q (w 0x2e6c693800507d6 0x146c0ab821281ab 0x193c37c80d103fa 0x346342814b0ca6) (w 0x1bc443f80cb13c1 0xd32065c74d0e96 0xdd41a885f50b5a 0x39c006849b086a))))) (q (q (q (q (w 0x39e1f58685086e 0x17d40c685ad06d9 0x18242d984d30aa2 0x3441ff89e10c0e) (w 0x1d2c065887f0296 0x1a1400780e70c4a 0x2e6c693800507d6 0x1fe44fd810101aa)) (q (w 0x19541f484928197 0x168c34284131302 0x1e9206ac52f0b82 0xbf418f878f0576) (w 0x1404785bf03ae 0x1a7c1ff88ad175a 0x1d2c3aa887f1082 0xb4407380bc811f))) (q (q (w 0x3ca073c6850c4a 0x35423a80e7011e 0x142b7800f0a8e 0x23e4fd80cb1a4e) (w 0x762065c97f0625 0x35643f884109be 0x1f72047c08f0055 0xc0c19140e7801e)) (q (w 0x40445e815b086a 0xd5a076c4c10c0e 0x17c445e85590a62 0x193c06883eb0bca) (w 0x3460ad814b0d0a 0x155c21a81f304a5 0x3443038609117a 0x32c4fe814b02b6)))) (q (q (q (w 0x349c34280ed0296 0x21e40eb80de8197 0x35241908937115a 0x1acc37d876d0de6) (w 0x351c3df82bb144a 0x3461f8879714be 0x99c13b80971791 0x34417887be81f3)) (q (w 0x39c4fe84fb01f2 0x23c69380cb01da 0x2962065c7f913f6 0x1eb405e40d18f5a) (w 0x27ec04780cb0d0a 0x1c6c1188544811f 0xaa05ec731110a 0xb5c4df408f811e))) (q (q (w 0x1564c480548197 0x1fba076c15f047d 0x15c01240f9811e 0x1eaa012c8850a16) (w 0x41c27f80250376 0x1a7c2b5877f018a 0x1d343a587551082 0x8b400787dd0db6)) (q (w 0x1b5c35c865b0c3a 0x136426d85b91566 0x9a40dd8c0e804b 0x5bc4a640fd8c3a) (w 0x1eac05481e50026 0x197c17582f31156 0x1b6c012874b10fe 0x187400787dd01fa))))))))) (q (q (q (q (q (q (q (q (w 0x3f60ad8040804b 0x1dfc00082890f56 0x21042b4856b0f9e 0x1b6c3a6874b10fe) (w 0x303a000c4db05e2 0x16cc0008269039e 0x1eac13380fc8003 0x13cc36d81010f9e)) (q (w 0x24dc3b7869b0ad2 0x1f7401287bf0002 0x1b43d54001801e 0x13fc534807103f2) (w 0x1b142b5877f018a 0x196c55986a70dae 0x136c26c85b30b72 0x1d34442879700fa))) (q (q (w 0x1d5434f874b1082 0x2f2012cc130db6 0x1674301802f067e 0x8840f6868d026e) (w 0xbcc35886ad0f56 0x197c3df82eb05ea 0x21fc02a8025126e 0x1d2c44286e10e6e)) (q (w 0x304c3cb86db0e9a 0x1f426d84d90002 0x27ec00787dd011e 0x607c87f314be) (w 0x962ae84f30f61 0x4017c4d501f1 0x1a6c04986248003 0x15613887250ede)))) (q (q (q (w 0x1c63a5887f093d 0x1c603884f30f55 0x16cc2b5806d0efd 0x43a5887f0cba) (w 0x407c80e700e2 0x6d409381e880db 0x99c609861d0432 0x4038806d0db6)) (q (w 0x1b64fd80e701f2 0x121c21d839703d5 0x1d4c396874d110a 0x39c05680f900e3) (w 0x1c0431f85b70e16 0x21fc3a2865d0e9a 0x15745d740ad8e96 0x1f9440283f1090e))) (q (q (w 0x137c000800f015a 0x1d2c43f806d011e 0x18940208062815b 0xa0c049815b00ee) (w 0x15a402a87cd0f52 0x1062b589930efa 0x1c04208803d148d 0x1cac394871500ab)) (q (w 0xc6c08f85050d92 0x198426f89e90b6e 0x18e24383f10cba 0xf7c02b86c10e1d) (w 0x118c281803506f6 0x1c0439684110146 0x1dc408b87150d66 0x9dc031876f0eda))))) (q (q (q (q (w 0x121c21d86db0ad2 0x1041f8852501f2 0x23c007800100da 0x3f43ea4035815a) (w 0x20341338c13016a 0x3642ae86db0ad2 0x3c0208035100a 0x1fe40568001011e)) (q (w 0x2d1c3d440018056 0x135402d40358fc2 0x1063f087a90f7a 0xfc444984871239) (w 0xfc4442805480b7 0x141418d862480ab 0x1b2402a87290e9a 0x1354449825b09be))) (q (q (w 0x125c1d04063890e 0x1de39684d680db 0x65c0de805d0491 0x2a3c699817d0116) (w 0x9642c78129043a 0x168c2e0852f153a 0x2cfa045c61d0002 0x2d8c236817d02be)) (q (w 0x2b62d180cf05ae 0x9c410781e30ee5 0x963d887c3004a 0x9205ac6030299) (w 0x2642b780258aba 0x4056810b08ea 0x22e047800f0116 0xac4457817d0111)))) (q (q (q (w 0x4141278b1b0926 0x4a412c80cf154e 0x168c2e0852f0b1a 0x22343cc40ad8002) (w 0x35243c740bd8f82 0x30340ee81d70f4a 0x304c1ff80bd05ee 0x61c0568475175a)) (q (w 0x151c2e0852f0b1e 0x1bc400085a30ade 0x1d2c420887f0e9a 0x304c31287550d3e) (w 0x952056c08f0116 0x7c12784930332 0x414044817d02be 0x19842d984d304b2))) (q (q (w 0x21fc06985a30cbe 0x22c60986250e96 0x262045c001015a 0x22c23a810b004a) (w 0x15bc047800f015a 0x3c04987f90002 0x10ec3d74025811e 0x5f411c408b8f52)) (q (w 0x664016801f025e 0xac415a81270606 0x18141108493107a 0x43c4e98126815b) (w 0x33c056815f0252 0x5ac69940ad8b46 0x8c094861d02ba 0x170429787ad0b1a)))))) (q (q (q (q (q (w 0x1ef44c980bd8b46 0x94056808f001e 0x183400e40c58002 0x6e699801b01da) (w 0x2b43e080bd0131 0x76012808f0002 0x16340b9816b0035 0x168c2e0852f02ba)) (q (w 0x401287f10c3a 0x2b405e87be8037 0xaec06189e8817b 0x21fc05e879b0f86) (w 0x1d343a586e10de2 0x23c00d8c130c4a 0x10ec0008025015a 0x6e2ae80c5003a))) (q (q (w 0x6c17880bd0f09 0x401280ad011e 0xbc00dc02b0ff2 0x220424f401d8ff2) (w 0x13cc04c40258126 0x23c0078024805f 0x271c55f401d803a 0x44434580910bd6)) (q (w 0x66c02e83ab0a6a 0x208c12280d70276 0x3c00e82670182 0xb5c30e801b011e) (w 0x42d180cb16c6 0x21c0cd401d8436 0x50415a84e5019a 0x1c4c0288ad518b6)))) (q (q (q (w 0x1ee401f83f104e2 0x86c242801d0fd6 0x23c00782d716c6 0x187400d80010b46) (w 0x1e4071401d8f7e 0xfc408b841100aa 0x1dbc37687150eda 0x1441338244804b)) (q (w 0x3740498411004a 0x26c4558817062e 0x1db438a870108ca 0x2d1c16b821b0ede) (w 0x1efc26a848707e2 0x1fe404680e90166 0x8b430e801d0172 0x7600d808f001e))) (q (q (w 0x1d2c38d852301a9 0x2eba012c2f30e9a 0xfc42ae8487013a 0x1d2c43f803500e6) (w 0xbc08540358c4a 0xa540498034805f 0x163fc80050ade 0x32401fca3d08c5)) (q (w 0x21dc039c7010a42 0x135424383f10eda 0x2340598085168e 0x1600280b90ff2) (w 0xfc43d7820f0049 0x189401a804109aa 0x962b780930526 0x17042978701007d))))) (q (q (q (q (w 0x121c48287b10eda 0x9c43d7855d09aa 0x94149804107e2 0xfc138808a807f) (w 0x1db2012c7f9004a 0x24141f889a900e6 0x23405984d5090e 0x7401280b90ff2)) (q (w 0x168c047800f000a 0x2eba002c01b0002 0x2414031401d80c6 0x9626a8487175e) (w 0x1c4c01fc05109d5 0x168c16b8b63090a 0x1410c861d0002 0x51a020c01b07e2))) (q (q (w 0x1d2c43f80410072 0x6c04786250fba 0x1f741f88025001e 0x18943a5887f09be) (w 0x6c000856f001e 0x96047800f0126 0xe63be87ad1325 0x9ec3c187ad0131)) (q (w 0x23c0008005004a 0x27443f801c8083 0x121c26a83f10e96 0x16fc1e181f0803b) (w 0x1d1432e80630636 0x13541f884df1126 0x1c1c01e4063890e 0x291c26b85030652)))) (q (q (q (w 0x1b4208840f08c6 0x1dc438a87010e5a 0xfc4031876f0eda 0xf7a01ec48709aa) (w 0xca41de837f0e06 0xe741af870108c6 0x241420b805b0eda 0x1354243803d05e2)) (q (w 0xe4020803d87e2 0x6c000856f001e 0x24c012827b000a 0x50a012c08f001e) (w 0x118c3a284dd0652 0x2ebc396806d081e 0x274442870110fe 0xfc43a6874b0ea6))) (q (q (w 0x943fc403989aa 0x1c4401f8410804b 0x86430e82d70d3a 0x2e424387f9000a) (w 0x9404683f1011e 0x1c2201fc01b001e 0xef41bf80570d82 0x291c231833f0066)) (q (w 0x1c04208840f142e 0x1dbc3b681170e2a 0xfc3df8905082e 0x135411680010ade) (w 0x1fe404780b9090e 0x3c012808d07e2 0x23c00780930036 0x740688992804b))))))) (q (q (q (q (q (q (w 0x1d2c43f89050ade 0x460987ef0c4a 0x9404780050036 0x146402a401d801e) (w 0xfc4207833f14fa 0x743fc4033910a 0x76047800f0126 0x21fc26f855f175d)) (q (w 0xfc426a83970e22 0x29a4019403f890e 0xc6c0d54033910a 0x5405187110d3a) (w 0x140c026831d023a 0x1bec39486e50a0a 0x137c3a286610066 0xa4c24383f109aa))) (q (q (w 0x1dc403b8032802b 0xa4c11080150eda 0x1c6a00ac48709aa 0x8243d6876d00fe) (w 0x543df8023120a 0x21405c856f007e 0x24c04683f10ff2 0x6c0028025003a)) (q (w 0x6007808f0002 0xc02986bf0da1 0x103c05a833f0e1a 0x142c38d872d0146) (w 0x2001c8850422 0x1c6a002c00f016e 0x143de820f09de 0x1ea413886250e9a)))) (q (q (q (w 0x42928659001e 0x31c40668008800b 0xb5c10d80cb0df2 0x1c4a004c0f70c3a) (w 0x9c43a687530006 0x14943e087a509e6 0x4f2001c3f10ad2 0x14c33581070b66)) (q (w 0x1d4c038872d09a6 0x83c3d780a30ad2 0x1a4c386817b06f6 0x85c207833f042a) (w 0xfc444285250e36 0x1d43d84015806e 0x4312855d04e2 0x22142a080148037))) (q (q (w 0x19dc001801b0e9a 0x14000803707e2 0x19dc07b8485045a 0x2572001cd270002) (w 0x83c3a6871b00ea 0x1ecc3e2801b07e2 0xdc00780030fca 0x433b80091a4e)) (q (w 0x416b80448007 0x31c3f140058c3a 0x42b5855d0efa 0x1643c24009801e) (w 0x433b85690f76 0xcfc05d8a2e802b 0x103c2088465042e 0x2214380871b0a52))))) (q (q (q (q (w 0x6e292874d0e96 0x17d42e781930af9 0x35c37c819b0762 0x5400d862504ce) (w 0x134c10c822d006e 0x3c32c84ef0312 0x433b80f7090a 0x349c00180050012)) (q (w 0x1f5402c8d8c8013 0x433b80090ad2 0xe6938003000a 0xe00180190001) (w 0xc0078d270125 0x12c0e040038056 0x6dc52e40058cf2 0x4002811b0013))) (q (q (w 0x70c014830e800b 0xfac4b7822306c6 0x28d455f800d08a2 0x14000867903c2) (w 0x1601580010106 0x1d3438d82070f55 0xc60987970c4a 0x3c000865909de)) (q (w 0x7441428940802b 0x24c00080150a42 0x1c6a00ac005001e 0x18943a6895d00be) (w 0x1e5c00a84ef1826 0x400786590006 0x1c6c3a6802e8037 0x22c103801512ba)))) (q (q (q (w 0x1e5c00780050036 0xfc4085401b8006 0xdc00780150036 0x5600080190002) (w 0x31c571805914b9 0x5400286770b92 0x3c4c9801b8002 0x3846a3871a803b)) (q (w 0xdc1f8801912ba 0x1d3400a80010006 0xc609801b0c4a 0x3c049801d000a) (w 0x2c6a000c02b000a 0x49405040039336 0x3e3d68a5c800b 0x25a008c0010021))) (q (q (w 0x43fb40158506 0x764158c4c8037 0x1d32011c01b0f2e 0x9dc01140258372) (w 0x8dc27040238f2e 0x81c3ff812105e6 0x1bb443f80150f56 0x1dfc41b87610eb6)) (q (w 0x1fe452f85990ad6 0x13ec16887f30fee 0x563cb80230002 0x58435181271099) (w 0x14bc2a8878106a2 0x26541a640238b82 0x126c1ba835105ca 0x11441f58011001a)))))) (q (q (q (q (q (w 0x117400a85c10a5e 0x123c04040118002 0x1eaa011c0230053 0x1a6c3fc802f8cc6) (w 0x8c019c2770c4a 0x443cb8015014a 0x3c00a40238002 0xcc3cb400f8046)) (q (w 0xc52007c00f0022 0x198c20684090a76 0x1eac25f82070596 0x1fe42b5877f0f5a) (w 0x1e5c13b80150fee 0x3e3ee8001001e 0x13a40e388e50a29 0xfac1d285fd0bea))) (q (q (w 0x19fc2e4801908a2 0x1e5c01480368023 0x35443a58ac4802b 0x464387c90fb2) (w 0x8c16880148047 0x78400c803707e2 0x3c008879704ee 0xac00780111392)) (q (w 0x270c067400f93f6 0x3c01540158152 0x6c664873c801f 0x18943a688990f2e) (w 0x3c0498001001e 0x2c7a007c02b1826 0x3d4033852d012a 0xdd41a4801f0362)))) (q (q (q (w 0x4d400681390936 0x89a00fc44307d6 0x1e2a011c7610d36 0xa626f863f1566) (w 0xba019c7190881 0xbe41b882b0f5a 0xba01fc6630f4d 0x3942c6402f9132)) (q (w 0x1d3434d802e8083 0xbe00d89fd0f2e 0x159460681210f55 0x151c43f884109be) (w 0x5c1068a5a808b 0x1b7c42782330476 0x150c3d680450eb6 0x20ac2cc85a10b3e))) (q (q (w 0x27f4165800f080e 0xca00bc01b0f2e 0x20dc3ad887f0052 0x1fcc3d680448053) (w 0x5c41b875b0052 0x27f43cb800f080e 0xbc31285690036 0xbc312807d09f6)) (q (w 0x2fc04440178ff2 0x51412c8aa7020a 0x170404f40298b82 0xbe2cb882b0a5e) (w 0x95c29889bb03dd 0x37a019c8bd105a 0x24dc60888ad0b72 0x1eec66187d51842))))) (q (q (q (q (w 0x1d9c43f869f0ad2 0x116415863b0eb6 0xb2025c52f01b5 0x55c0a988c9035e) (w 0x170423a804b09a6 0x331400f80450f5a 0x11627d800f0f2e 0xca00fc01f001d)) (q (w 0x49409a80af086a 0x1a6c2b4803e8067 0x3ac50e403f8c4a 0xbcc392865f115a) (w 0x1d6c01886ed10fe 0x20dc4a28ab50ec2 0x20ac3d582070596 0x270c02482388063))) (q (q (w 0xcc018852f0052 0x1140578435003e 0x3c0928797026a 0x7603e801c803f) (w 0x62c030836b18d9 0x93c021810502fe 0x1704297812501fe 0xae46914005800a)) (q (w 0x1d740bf82390152 0xc00285971386 0x1efc00e852f0b82 0x1f4312874d0042) (w 0x1042fa4003824a 0x1eb403e803e800b 0x7c0558003003a 0x5c3cb800f0036)))) (q (q (q (w 0xe3fc800113fa 0x6401340098012 0x2400bc023006e 0x18ea004c01b0006) (w 0xfac3e7401d998a 0x10bc25c82010bfa 0x1eea00fcb6f00a2 0x189421b801f0022)) (q (w 0x8f400e87610d36 0x19fc058882b0452 0x1e5c2e4801903c2 0xc00d85690012) (w 0x5c0014009801e 0x15743f8801b0012 0x6042d2810e8007 0x3e00085b08013))) (q (q (w 0x32b2008c0010155 0x400340178002 0x170429780048003 0x1e3d6809e800b) (w 0x1b72001c0030055 0x274431e401d82b2 0xac6098002803f 0x8609a8cc08007)) (q (w 0x4fc09d84b9031d 0x6d439740278006 0x864032806904fe 0xa64fd80030c3e) (w 0x1d8c29785c1000d 0x1d3444c845f0b2e 0x27ec014807d0c4a 0xbc59a40078022)))))))) (q (q (q (q (q (q (w 0x18943a6889913f6 0x1943df801100fa 0x7dc50040298006 0x27ec3b185c10bee) (w 0x1d5434f84750022 0x226422f85970f7e 0xbe03e86250e9a 0x1ba003c0070052)) (q (w 0x6401b882b0046 0xefc0014007800e 0xa624787dc8047 0xb621a81230059) (w 0xcea014c0291149 0x53c1a8802d00ba 0xa24006849b177e 0xb600183eb08a2))) (q (q (w 0x270a018c00713f6 0xc01880071abe 0xdd41db800e8067 0x1144144800d1732) (w 0xcc007c00307d6 0x1e08080070062 0xbe417e82ff1819 0x2f7c3504031841e)) (q (w 0x3bc2aa800b02b2 0x163c12c89bb043a 0x187c2e0852f0b1a 0x1a842aa400b8006) (w 0x10cc58089510656 0x270c2d3806b02fe 0x170430f81250016 0x134c06d400b8006)))) (q (q (q (w 0x18943a5887f13c2 0x3cc00582d1005e 0xdc29780070f5a 0x1c52e89fb0b82) (w 0x1efc01887aa8017 0x27ec2a3887f1082 0x1efc4a98b24805f 0x1d6c3a58625086e)) (q (w 0x1eb4079812b005e 0xc2b7800713f6 0xa2017c00714ba 0xb44312874d1132) (w 0x2e0058007005e 0x1f2014c5691a35 0x8600181250042 0x29a017c2bd009d))) (q (q (w 0x11d43d5824d0292 0x2d4c12382050402 0x1a414481ad004e 0x10dc03e86ed097a) (w 0x4ac59a875d0ec2 0x187c52e804f005e 0x2c415800713f6 0xbc31d40278006)) (q (w 0x1892018c82b1132 0x9c018874d05a2 0x20a2013c00b000e 0x11c0f3875918ba) (w 0x4ac017875d086e 0x2c41580070c3e 0x27ec01380b10b92 0xb443ae40278006))))) (q (q (q (q (w 0x20ac0038027005e 0x1e0038a5d0016 0x121c31285710071 0x2e1f8843b09aa) (w 0x2e02003c0070035 0x56c26340278026 0x27ec60780030432 0x1a017c00704ce)) (q (w 0x3a003c02f04d2 0xc6af802d1386 0x16cc2698380801f 0x43c2fa80f1090a) (w 0x1c00a85a50252 0x1c15c8b1d07ce 0x157400b402d8006 0x8e01189fa802f))) (q (q (w 0x14dc58e85a504bd 0x1f72017c1a1107a 0x93a018c00300ca 0x162c09685850076) (w 0xc5c07880fb0b12 0x11b440b8769115e 0x5410d8127005a 0x540178003000e)) (q (w 0x5d200ac003000e 0x1d7200bc017057e 0x69442882b904d2 0x20ac00b801d177e) (w 0x86c0498031002a 0x2e640328011000e 0xc0118289001a 0x56c013400d8ff2)))) (q (q (q (w 0x1c10d8abf13be 0x3400ac0030512 0x20ac0b4875c802f 0x8415c8b1d0012) (w 0x1c10d81771616 0x2a62004c0030512 0x1894002874d0b2e 0x440b48029157e)) (q (w 0x226c0ba4005887e 0x140b480290c4a 0x3400b8009087e 0x1c5c0098108800b) (w 0x26001828913be 0x14006c00f13f5 0x27ea002c01b1736 0xd2004c0070012))) (q (q (w 0x15bc03e84d5007a 0x2dec3b6849e801f 0x1fbc26a800f1056 0x1fe400180650062) (w 0x54004c0050012 0x9d4245801e801f 0x2c2c03e82b902d2 0xc14480070436)) (q (w 0x27240058aaa8023 0x14008816904ea 0x243e3800f0012 0xb42005c00d0013) (w 0xc003821b035a 0x340128624801b 0x6b400a89c902d2 0x2c00180070436)))))) (q (w 0x27f400d80050012 0x20ac03e807a8007 0xc00c8001006e 0x1c0f0801b000e) (w 0x2b0006 0x0 0x0 0x0)))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H1 := by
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
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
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
  have Z297 := (m.upC 6 0 [22, 38] (by decide))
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
  have Z383 := (m.upC 8 0 [10, 0, 40] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z386 := (m.upC 8 0 [12, 0, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z556 := (m.upC 11 1 [10, 9, 27] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z558 := (m.upC 11 1 [10, 15, 3] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
  have Z568 := (m.upC 11 1 [9, 3, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z570 := (m.upC 11 1 [15, 3, 27] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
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
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z651 := (m.upC 13 0 [9, 5, 45] (by decide))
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
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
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
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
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
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z991 := (m.upC 19 1 [17, 27, 3] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1028 := (m.lowC 20 0 [21, 22, 28, 4, 52] (by decide))
  have Z1031 := (m.upC 20 1 [21, 22, 16] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1065 := (m.upC 21 0 [20, 29, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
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
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1124 := (m.upC 22 0 [20, 30, 6] (by decide))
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
  have Z1158 := (m.lowC 22 1 [23, 20, 18, 30, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1190 := (m.upC 23 1 [22, 21, 19] (by decide))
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
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1445 := (m.upC 28 0 [24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1459 := (m.upC 28 1 [29, 24, 20] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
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
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1487 := (m.upC 29 0 [28, 25, 13] (by decide))
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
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
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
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
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1675 := (m.upC 32 1 [33, 40, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
  have Z1829 := (m.upC 35 1 [34, 33, 3] (by decide))
  have Z1830 := (m.upC 35 1 [34, 39, 43] (by decide))
  have Z1832 := (m.upC 35 1 [34, 39, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1846 := (m.lowC 35 1 [34, 33, 39, 43, 51] (by decide))
  have Z1849 := (m.lowC 35 1 [34, 33, 43, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1866 := (m.upC 36 0 [38, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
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
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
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
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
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
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2121 := (m.upC 41 0 [40, 43, 9] (by decide))
  have Z2124 := (m.upC 41 0 [40, 45, 9] (by decide))
  have Z2130 := (m.upC 41 0 [43, 45, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2150 := (m.upC 41 1 [40, 45, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2157 := (m.upC 41 1 [43, 33, 57] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2163 := (m.upC 41 1 [33, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2235 := (m.upC 43 0 [41, 47, 59] (by decide))
  have Z2237 := (m.upC 43 0 [41, 35, 59] (by decide))
  have Z2240 := (m.upC 43 0 [47, 35, 59] (by decide))
  have Z2245 := (m.lowC 43 0 [42, 41, 47, 35, 11] (by decide))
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
  have Z2278 := (m.upC 44 0 [45, 46, 36] (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2283 := (m.upC 44 0 [45, 40, 12] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2313 := (m.upC 44 1 [46, 40, 36] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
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
  have Z2382 := (m.sepC 46 (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2404 := (m.lowC 46 0 [47, 44, 42, 38, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2429 := (m.lowC 46 1 [47, 44, 42, 38, 62] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2431 := (m.lowC 46 1 [47, 44, 42, 62, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2436 := (m.upC 47 0 [46, 45, 43] (by decide))
  have Z2439 := (m.upC 47 0 [46, 45, 15] (by decide))
  have Z2442 := (m.upC 47 0 [46, 43, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2477 := (m.upC 47 1 [45, 63, 15] (by decide))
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
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2537 := (m.lowC 48 1 [49, 50, 52, 32, 16] (by decide))
  have Z2545 := (m.upC 49 0 [48, 51, 17] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2554 := (m.upC 49 0 [51, 53, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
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
  have Z2707 := (m.upC 52 0 [53, 48, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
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
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2932 := (m.upC 56 1 [57, 48] (by decide))
  have Z2933 := (m.upC 56 1 [57, 40] (by decide))
  have Z2934 := (m.upC 56 1 [57, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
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
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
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
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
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
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3481 := (m.bitC 16 2 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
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
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3614 := (m.bitC 31 0 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3666 := (m.bitC 36 3 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3725 := (m.bitC 43 0 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3746 := (m.bitC 45 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3757 := (m.bitC 46 5 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3835 := (m.bitC 56 1 (by decide))
  have Z3837 := (m.bitC 56 2 (by decide))
  have Z3840 := (m.bitC 56 4 (by decide))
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
  have Z3885 := (m.bitC 62 4 (by decide))
  have Z3886 := (m.bitC 62 5 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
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
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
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
  intro h32 h43 h50 h52 h58 h59 h61 h64 h76 h107 h114 h120 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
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
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have good : Claims4 f s2441063 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z4139,(R u1 Z15 1),(R u1 Z15 1)⟩,(R u120 Z1202 120),(R u121 Z2107 121),(R u57 Z2927 57)⟩,⟨(R u76 Z558 76),Z1405,(R Z2327 u125 125),(R u120 Z3301 120)⟩,⟨Z735,Z1571,Z2442,Z3620⟩,⟨(R Z1001 u116 116),Z1880,Z2732,Z4039⟩⟩,⟨⟨(R u7 Z295 7),(R u121 Z1255 121),Z2158,(R Z2998 u114 114)⟩,⟨Z609,Z1457,Z2346,Z3341⟩,⟨(R u65 Z830 65),(R (R u32 Z1610 32) u64 64),Z2488,Z3746⟩,⟨Z1048,(R u6 Z1923 6),(R u50 Z2771 50),Z4061⟩⟩,⟨⟨(R u65 Z396 65),Z1316,(R (R Z2245 u12 12) u43 43),(R (R Z3184 u58 58) u64 64)⟩,⟨(R u6 Z648 6),Z1487,Z2371,Z3420⟩,⟨(R (R Z894 u66 66) u114 114),(R u50 Z1707 50),(R u52 (R u50 Z2553 50) 52),Z3833⟩,⟨(R u70 Z1093 70),(R u7 Z1968 7),(R u120 Z2833 120),Z4082⟩⟩,⟨⟨Z454,(R Z1372 u123 123),Z2289,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z694 7),(R Z1528 u96 96),(R Z2404 u43 43),Z3564⟩,⟨Z939,Z1826,(R u52 (R u50 Z2651 50) 52),Z3876⟩,⟨(R u71 Z1139 71),Z2038,Z2858,Z4115⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z4145,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u57 Z1223 57),Z2121,(R u121 Z2933 121)⟩,⟨(R u76 Z568 76),(R u76 Z1415 76),Z2331,(R Z3313 u96 96)⟩,⟨(R (R Z761 u8 8) u12 12),Z1576,(R Z2460 u64 64),Z3670⟩,⟨Z1013,Z1886,Z2742,Z4045⟩⟩,⟨⟨(R u71 Z312 71),(R u121 Z1261 121),Z2163,Z3097⟩,⟨Z616,Z1466,Z2357,Z3376⟩,⟨(R u65 Z837 65),(R u1 Z1647 1),(R u57 (R u50 Z2497 50) 57),Z3759⟩,⟨Z1057,(R u70 Z1938 70),Z2787,Z4066⟩⟩,⟨⟨(R u65 Z408 65),Z1320,Z2263,Z3202⟩,⟨(R u70 Z664 70),(R u32 Z1493 32),Z2377,Z3443⟩,⟨Z898,Z1730,Z2632,Z3854⟩,⟨(R u70 Z1100 70),(R u71 Z1991 71),(R u120 Z2837 120),Z4088⟩⟩,⟨⟨(R u76 Z463 76),(R u32 Z1376 32),(R Z2301 u61 61),Z3257⟩,⟨(R u7 Z701 7),(R Z1533 u96 96),Z2416,Z3572⟩,⟨(R Z950 u67 67),Z1832,(R u52 (R u50 Z2661 50) 52),Z3880⟩,⟨(R u71 Z1148 71),(R u120 Z2051 120),(R u120 Z2893 120),Z4121⟩⟩⟩,⟨⟨⟨⟨(R u6 Z261 6),Z4156,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u57 Z1231 57),(R Z2140 u58 58),(R u121 Z2944 121)⟩,⟨(R u76 Z575 76),(R Z1423 u96 96),Z2336,Z3320⟩,⟨(R (R Z789 u72 72) u96 96),(R Z1582 u96 96),Z2472,Z3707⟩,⟨Z1032,Z1895,(R Z2750 u125 125),Z4049⟩⟩,⟨⟨(R u1 Z370 1),Z1277,Z2167,(R (R Z3102 u116 116) u123 123)⟩,⟨Z625,(R Z1477 u125 125),Z2361,Z3385⟩,⟨(R u50 Z854 50),(R u65 Z1676 65),(R u121 Z2528 121),Z3776⟩,⟨(R u6 Z1067 6),(R u70 Z1946 70),(R Z2804 u114 114),Z4071⟩⟩,⟨⟨Z421,(R Z1346 u59 59),(R u76 Z2267 76),(R Z3206 u125 125)⟩,⟨(R u70 Z673 70),Z1500,Z2381,Z3481⟩,⟨Z925,Z1775,(R (R Z2641 u116 116) u123 123),Z3861⟩,⟨Z1110,(R u71 Z1999 71),(R u120 Z2841 120),Z4105⟩⟩,⟨⟨(R (R (R Z496 u3 3) u12 12) u43 43),(R u32 Z1382 32),Z2307,(R Z3262 u123 123)⟩,⟨(R u71 Z720 71),(R u32 Z1538 32),(R Z2429 u107 107),Z3591⟩,⟨Z980,(R Z1849 u116 116),Z2703,Z3885⟩,⟨(R u71 Z1155 71),(R u57 Z2070 57),(R u120 Z2901 120),(R (R Z4126 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z277 70),Z4161,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u121 Z1246 121),Z2150,(R u121 Z2976 121)⟩,⟨(R u76 Z579 76),(R Z1451 u61 61),Z2341,Z3331⟩,⟨(R u65 Z821 65),(R u32 Z1590 32),Z2484,Z3725⟩,⟨Z1039,Z1905,(R u50 Z2758 50),Z4055⟩⟩,⟨⟨(R u1 Z379 1),(R Z1294 u58 58),Z2234,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨(R u6 Z635 6),Z1481,Z2366,Z3412⟩,⟨Z872,(R u65 Z1684 65),(R Z2537 u114 114),Z3806⟩,⟨(R u6 Z1077 6),(R u70 Z1951 70),Z2821,Z4076⟩⟩,⟨⟨(R (R Z443 u2 2) u12 12),Z1360,Z2276,Z3211⟩,⟨(R u70 Z679 70),Z1516,Z2390,Z3547⟩,⟨Z931,(R (R Z1796 u67 67) u107 107),(R (R Z2645 u116 116) u123 123),Z3868⟩,⟨(R u7 Z1124 7),(R u71 Z2004 71),Z2846,Z4111⟩⟩,⟨⟨Z512,Z1390,Z2317,Z3293⟩,⟨(R u71 Z727 71),Z1547,(R Z2434 u107 107),Z3614⟩,⟨Z994,Z1860,(R Z2722 u61 61),Z4034⟩,⟨(R (R Z1186 u8 8) u56 56),(R u57 Z2083 57),(R u120 (R Z2908 u116 116) 120),(R (R Z4131 u43 43) u107 107)⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z4141,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,(R (R Z1210 u72 72) u96 96),(R u121 Z2109 121),(R u57 Z2928 57)⟩,⟨(R u76 Z559 76),(R u76 Z1409 76),(R Z2328 u125 125),Z3302⟩,⟨Z739,Z1572,(R Z2456 u64 64),Z3661⟩,⟨(R Z1002 u116 116),Z1881,Z2733,Z4040⟩⟩,⟨⟨(R u7 Z297 7),(R u121 Z1257 121),Z2160,Z3052⟩,⟨Z610,Z1459,Z2348,Z3372⟩,⟨(R u65 Z832 65),(R (R u32 Z1611 32) u64 64),(R u57 (R u50 Z2490 50) 57),Z3756⟩,⟨(R Z1051 u69 69),(R u6 Z1924 6),(R u120 Z2781 120),Z4062⟩⟩,⟨⟨(R u65 Z399 65),Z1317,Z2260,Z3198⟩,⟨(R u6 Z650 6),Z1488,Z2372,Z3425⟩,⟨(R (R Z895 u66 66) u114 114),(R u50 Z1710 50),(R u52 (R u50 Z2554 50) 52),Z3835⟩,⟨(R u70 Z1095 70),(R u7 Z1974 7),(R u120 Z2834 120),Z4084⟩⟩,⟨⟨Z457,(R Z1373 u123 123),(R Z2297 u61 61),(R (R Z3237 u59 59) u61 61)⟩,⟨(R u7 Z695 7),(R Z1529 u96 96),Z2410,Z3566⟩,⟨Z942,Z1827,(R u52 Z2655 52),Z3877⟩,⟨(R u71 Z1142 71),(R u120 Z2043 120),(R u120 Z2887 120),Z4117⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z4146,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R u57 Z1225 57),Z2124,(R u121 Z2934 121)⟩,⟨(R u76 Z569 76),Z1416,Z2332,Z3317⟩,⟨(R u76 Z766 76),Z1578,(R Z2461 u64 64),Z3689⟩,⟨(R Z1027 u5 5),Z1889,Z2745,Z4046⟩⟩,⟨⟨(R u71 Z313 71),Z1263,Z2164,(R (R Z3099 u116 116) u123 123)⟩,⟨Z618,Z1468,Z2358,Z3378⟩,⟨Z840,(R u65 Z1670 65),(R u57 Z2499 57),Z3760⟩,⟨(R u6 Z1060 6),(R u70 Z1940 70),Z2788,(R (R Z4067 u43 43) u107 107)⟩⟩,⟨⟨(R u65 Z411 65),Z1321,(R u76 Z2264 76),Z3203⟩,⟨(R u70 Z667 70),(R u32 Z1494 32),Z2378,Z3445⟩,⟨Z907,(R (R Z1742 u66 66) u114 114),Z2633,Z3858⟩,⟨(R u70 Z1102 70),(R u71 Z1993 71),(R u120 Z2838 120),Z4089⟩⟩,⟨⟨Z466,Z1377,(R Z2302 u61 61),(R (R Z3258 u123 123) u125 125)⟩,⟨(R u7 Z704 7),Z1534,Z2418,Z3574⟩,⟨Z951,Z1836,(R u52 (R u50 Z2662 50) 52),Z3881⟩,⟨(R u71 Z1150 71),(R u120 Z2054 120),(R u120 Z2894 120),Z4122⟩⟩⟩,⟨⟨⟨⟨(R u6 Z262 6),Z4157,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u57 Z1232 57),(R Z2141 u58 58),(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨(R u76 Z576 76),Z1428,Z2337,Z3321⟩,⟨(R u1 Z798 1),(R Z1583 u96 96),Z2477,Z3708⟩,⟨Z1034,(R Z1900 u69 69),(R Z2751 u125 125),Z4051⟩⟩,⟨⟨(R u1 Z373 1),(R Z1291 u58 58),Z2168,(R (R Z3103 u116 116) u123 123)⟩,⟨(R Z627 u69 69),(R Z1478 u125 125),Z2362,Z3386⟩,⟨Z856,(R u65 Z1679 65),(R u121 Z2529 121),Z3778⟩,⟨(R u6 Z1071 6),(R u70 Z1947 70),Z2806,Z4072⟩⟩,⟨⟨Z431,(R Z1348 u59 59),(R u76 Z2268 76),(R Z3207 u125 125)⟩,⟨(R u70 Z674 70),Z1512,Z2382,Z3517⟩,⟨Z926,Z1778,(R (R Z2642 u116 116) u123 123),Z3863⟩,⟨(R u7 Z1113 7),(R u71 Z2000 71),Z2843,Z4107⟩⟩,⟨⟨(R u76 Z501 76),Z1384,Z2309,(R (R Z3263 u123 123) u125 125)⟩,⟨(R u71 Z721 71),(R u32 Z1541 32),(R Z2430 u107 107),Z3593⟩,⟨Z982,(R Z1850 u116 116),Z2707,Z3886⟩,⟨(R u71 Z1156 71),(R u57 Z2072 57),(R u120 Z2905 120),(R (R Z4127 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z278 70),Z4165,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u121 Z1249 121),Z2154,(R u121 Z2978 121)⟩,⟨Z580,(R Z1453 u61 61),Z2342,Z3333⟩,⟨(R u65 Z824 65),(R u32 Z1593 32),Z2485,Z3733⟩,⟨Z1041,(R u6 Z1912 6),(R u50 Z2759 50),Z4057⟩⟩,⟨⟨(R u1 Z383 1),(R Z1295 u58 58),Z2235,(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨(R u6 Z638 6),(R u32 Z1482 32),Z2367,Z3413⟩,⟨Z873,(R u65 Z1685 65),(R u52 (R u50 Z2545 50) 52),Z3823⟩,⟨(R u70 Z1086 70),Z1952,Z2823,Z4078⟩⟩,⟨⟨(R u76 Z448 76),Z1365,Z2278,Z3231⟩,⟨Z682,Z1517,Z2392,Z3548⟩,⟨Z933,(R (R Z1798 u67 67) u107 107),(R Z2646 u123 123),Z3873⟩,⟨(R u7 Z1126 7),Z2005,Z2847,Z4112⟩⟩,⟨⟨(R (R Z526 u67 67) u107 107),(R u32 Z1393 32),(R Z2323 u125 125),(R u120 Z3295 120)⟩,⟨(R u71 Z729 71),Z1550,Z2435,Z3615⟩,⟨Z998,Z1866,(R Z2725 u61 61),Z4036⟩,⟨Z1190,(R u121 Z2096 121),(R u120 Z2909 120),Z4132⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z31 65),Z4142,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1216,(R Z2112 u107 107),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨(R u76 Z563 76),Z1410,Z2329,(R u120 Z3304 120)⟩,⟨(R u32 Z749 32),Z1573,(R Z2458 u64 64),Z3663⟩,⟨(R Z1003 u116 116),Z1883,Z2736,Z4042⟩⟩,⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R u121 Z1258 121),Z2161,(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨Z612,Z1462,Z2351,Z3373⟩,⟨(R u65 Z834 65),(R (R u32 Z1612 32) u64 64),(R u57 (R u50 Z2493 50) 57),Z3757⟩,⟨(R Z1053 u69 69),(R u6 Z1925 6),(R u120 Z2782 120),Z4063⟩⟩,⟨⟨(R u65 Z402 65),Z1318,Z2261,Z3199⟩,⟨(R u6 Z651 6),Z1490,Z2374,Z3427⟩,⟨(R (R Z896 u66 66) u114 114),Z1721,(R (R u50 Z2566 50) u58 58),Z3837⟩,⟨(R u70 Z1097 70),(R u7 Z1978 7),(R u120 Z2835 120),Z4085⟩⟩,⟨⟨(R u76 Z459 76),(R Z1374 u123 123),(R Z2299 u61 61),Z3245⟩,⟨(R u7 Z697 7),(R Z1530 u96 96),Z2411,Z3569⟩,⟨(R Z945 u67 67),Z1829,(R u52 Z2656 52),Z3878⟩,⟨(R u71 Z1144 71),(R u120 Z2045 120),(R u120 Z2888 120),Z4118⟩⟩⟩,⟨⟨⟨⟨(R u76 Z187 76),Z4153,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u57 Z1226 57),Z2130,(R u121 Z2942 121)⟩,⟨(R u76 Z570 76),(R u76 Z1417 76),Z2334,Z3318⟩,⟨(R u76 Z772 76),Z1579,Z2466,Z3691⟩,⟨(R Z1028 u5 5),Z1890,(R Z2747 u125 125),Z4047⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z1269,Z2165,(R (R Z3100 u116 116) u123 123)⟩,⟨Z619,Z1471,Z2359,Z3382⟩,⟨Z845,(R u65 Z1673 65),(R u57 Z2506 57),Z3762⟩,⟨(R u6 Z1063 6),(R u70 Z1941 70),(R u120 Z2793 120),Z4068⟩⟩,⟨⟨(R u65 Z412 65),(R Z1344 u59 59),(R u76 Z2265 76),Z3204⟩,⟨(R u70 Z668 70),(R u32 Z1497 32),Z2379,Z3446⟩,⟨Z913,(R (R Z1744 u66 66) u114 114),Z2636,Z3859⟩,⟨(R u70 Z1103 70),(R u71 Z1994 71),(R u120 Z2839 120),Z4102⟩⟩,⟨⟨(R Z472 u66 66),Z1379,Z2304,(R (R Z3259 u123 123) u125 125)⟩,⟨(R u71 Z714 71),(R u32 Z1535 32),Z2422,Z3575⟩,⟨Z952,Z1838,(R u52 (R u50 Z2663 50) 52),Z3882⟩,⟨(R u71 Z1152 71),(R Z2059 u72 72),(R u120 Z2899 120),(R (R Z4123 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u6 Z263 6),Z4159,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u57 Z1234 57),(R Z2142 u58 58),(R u121 Z2973 121)⟩,⟨(R u76 Z577 76),Z1445,Z2339,Z3323⟩,⟨(R u1 Z811 1),(R Z1584 u96 96),Z2482,Z3710⟩,⟨Z1035,(R Z1901 u69 69),(R Z2752 u125 125),Z4052⟩⟩,⟨⟨(R u1 Z376 1),(R Z1292 u58 58),Z2169,(R Z3104 u116 116)⟩,⟨(R Z628 u69 69),(R Z1479 u125 125),Z2363,Z3388⟩,⟨(R u50 Z860 50),(R u65 Z1681 65),(R u121 Z2531 121),Z3801⟩,⟨(R u6 Z1073 6),(R u70 Z1949 70),Z2817,Z4074⟩⟩,⟨⟨Z440,Z1353,(R u76 Z2269 76),(R Z3208 u125 125)⟩,⟨(R u70 Z676 70),Z1513,Z2385,Z3524⟩,⟨Z928,Z1784,(R Z2643 u116 116),Z3864⟩,⟨(R u7 Z1118 7),(R u71 Z2002 71),Z2844,Z4108⟩⟩,⟨⟨(R u76 Z503 76),(R u32 Z1386 32),Z2311,Z3291⟩,⟨(R u71 Z723 71),(R u32 Z1543 32),(R Z2431 u107 107),Z3596⟩,⟨Z985,(R Z1851 u116 116),Z2713,Z4032⟩,⟨Z1158,(R u57 Z2074 57),(R u120 (R Z2906 u116 116) 120),(R (R Z4129 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R u70 Z279 70),Z4166,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u121 Z1251 121),Z2155,(R u121 Z2979 121)⟩,⟨(R Z601 u5 5),(R Z1454 u61 61),Z2343,Z3337⟩,⟨(R u65 Z826 65),(R u32 Z1595 32),Z2486,Z3735⟩,⟨Z1043,(R u6 Z1918 6),(R u50 Z2760 50),Z4058⟩⟩,⟨⟨(R u1 Z385 1),Z1306,Z2237,(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨(R u6 Z642 6),(R u32 Z1485 32),Z2368,Z3415⟩,⟨Z876,Z1687,(R u50 Z2547 50),Z3824⟩,⟨(R u70 Z1089 70),(R u7 Z1962 7),Z2824,Z4079⟩⟩,⟨⟨(R u76 Z450 76),(R Z1370 u123 123),Z2280,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨Z686,Z1525,Z2396,Z3550⟩,⟨Z935,Z1799,(R u52 (R u50 Z2649 50) 52),Z3874⟩,⟨(R u7 Z1129 7),Z2022,Z2849,(R (R Z4113 u43 43) u107 107)⟩⟩,⟨⟨(R u76 Z556 76),Z1403,(R Z2325 u125 125),Z3296⟩,⟨(R u71 Z730 71),Z1552,Z2436,Z3616⟩,⟨(R Z999 u116 116),Z1869,Z2729,Z4037⟩,⟨(R u120 Z1193 120),(R u121 Z2098 121),(R u120 (R Z2910 u116 116) 120),Z4137⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z32 65),Z4144,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u57 Z1220 57),Z2117,(R u121 Z2932 121)⟩,⟨(R u76 Z567 76),(R u76 Z1411 76),Z2330,(R u120 Z3307 120)⟩,⟨(R u32 Z755 32),Z1575,(R Z2459 u64 64),Z3666⟩,⟨Z1004,Z1884,Z2739,Z4043⟩⟩,⟨⟨(R u71 Z311 71),(R u121 Z1260 121),Z2162,Z3091⟩,⟨Z613,Z1465,Z2356,Z3375⟩,⟨(R u65 Z835 65),(R (R u32 Z1613 32) u64 64),(R u57 (R u50 Z2496 50) 57),Z3758⟩,⟨(R Z1054 u69 69),(R u70 Z1935 70),(R u120 Z2783 120),Z4065⟩⟩,⟨⟨(R u65 Z405 65),Z1319,(R u76 Z2262 76),Z3200⟩,⟨(R u70 Z661 70),(R u32 Z1492 32),Z2376,Z3441⟩,⟨(R (R Z897 u66 66) u114 114),Z1724,Z2594,Z3840⟩,⟨(R u70 Z1099 70),(R u71 Z1988 71),(R u120 Z2836 120),Z4087⟩⟩,⟨⟨(R u76 Z460 76),Z1375,(R Z2300 u61 61),Z3247⟩,⟨(R u7 Z700 7),(R Z1531 u96 96),Z2412,Z3570⟩,⟨(R Z947 u67 67),Z1830,(R u52 Z2657 52),Z3879⟩,⟨(R u71 Z1146 71),(R u120 Z2049 120),(R u120 Z2889 120),Z4120⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z4155,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u57 Z1229 57),(R Z2138 u58 58),(R u121 Z2943 121)⟩,⟨(R u76 Z574 76),(R u76 Z1421 76),Z2335,Z3319⟩,⟨(R u76 Z778 76),(R Z1581 u96 96),Z2469,Z3696⟩,⟨Z1031,Z1892,(R Z2748 u125 125),Z4048⟩⟩,⟨⟨Z368,Z1275,Z2166,(R Z3101 u123 123)⟩,⟨Z622,(R Z1476 u125 125),Z2360,Z3384⟩,⟨Z847,(R u65 Z1675 65),(R u121 Z2525 121),Z3763⟩,⟨(R u6 Z1065 6),(R u70 Z1944 70),(R u120 Z2794 120),Z4069⟩⟩,⟨⟨Z417,(R Z1345 u59 59),Z2266,(R Z3205 u125 125)⟩,⟨(R u70 Z670 70),Z1499,Z2380,Z3469⟩,⟨Z916,Z1773,Z2639,Z3860⟩,⟨Z1105,(R u71 Z1997 71),(R u120 Z2840 120),(R (R Z4103 u43 43) u107 107)⟩⟩,⟨⟨Z474,(R u32 Z1380 32),Z2306,(R (R Z3260 u123 123) u125 125)⟩,⟨(R u71 Z717 71),(R u32 Z1537 32),Z2424,Z3589⟩,⟨Z978,(R Z1846 u116 116),Z2700,Z3883⟩,⟨(R u71 Z1153 71),Z2064,(R u120 Z2900 120),(R (R Z4124 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z4160,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u57 Z1235 57),(R Z2143 u58 58),(R u121 Z2975 121)⟩,⟨(R u76 Z578 76),(R Z1450 u61 61),Z2340,Z3328⟩,⟨Z814,(R Z1585 u96 96),Z2483,Z3713⟩,⟨Z1037,(R Z1904 u69 69),Z2753,(R (R Z4053 u43 43) u107 107)⟩⟩,⟨⟨(R u1 Z377 1),(R Z1293 u58 58),Z2223,Z3158⟩,⟨Z633,(R Z1480 u125 125),Z2365,Z3390⟩,⟨(R u50 Z863 50),(R u65 Z1682 65),(R u121 Z2532 121),Z3803⟩,⟨(R u6 Z1076 6),(R u70 Z1950 70),Z2820,Z4075⟩⟩,⟨⟨(R (R Z442 u2 2) u12 12),Z1354,(R Z2270 u107 107),(R Z3209 u125 125)⟩,⟨(R u70 Z677 70),Z1514,Z2386,Z3545⟩,⟨Z929,(R (R Z1794 u67 67) u107 107),(R (R Z2644 u116 116) u123 123),Z3866⟩,⟨(R u7 Z1120 7),(R u71 Z2003 71),Z2845,Z4110⟩⟩,⟨⟨(R u76 Z506 76),(R u32 Z1388 32),Z2313,(R u120 Z3292 120)⟩,⟨(R u71 Z726 71),(R u32 Z1544 32),(R Z2433 u107 107),Z3613⟩,⟨Z991,Z1852,(R Z2721 u61 61),Z4033⟩,⟨Z1163,(R u57 Z2081 57),(R u120 (R Z2907 u116 116) 120),(R (R Z4130 u43 43) u107 107)⟩⟩⟩,⟨⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z4167,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u121 Z1252 121),Z2157,(R u121 Z2982 121)⟩,⟨(R Z602 u5 5),Z1456,Z2345,Z3339⟩,⟨(R u65 Z828 65),(R (R u32 Z1609 32) u64 64),Z2487,Z3739⟩,⟨Z1045,(R u6 Z1920 6),(R u50 Z2770 50),Z4060⟩⟩,⟨⟨(R u1 Z386 1),Z1307,Z2240,(R (R Z3183 u58 58) u61 61)⟩,⟨(R u6 Z644 6),Z1486,Z2369,Z3417⟩,⟨Z882,(R u50 Z1701 50),(R u50 Z2548 50),Z3830⟩,⟨(R u70 Z1091 70),(R u7 Z1967 7),(R Z2829 u56 56),(R (R Z4080 u43 43) u107 107)⟩⟩,⟨⟨(R u76 Z451 76),(R Z1371 u123 123),Z2283,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨(R u7 Z688 7),Z1526,Z2398,Z3563⟩,⟨Z937,(R u52 Z1811 52),(R u52 (R u50 Z2650 50) 52),Z3875⟩,⟨(R u7 Z1130 7),(R (R Z2034 u8 8) u56 56),Z2850,Z4114⟩⟩,⟨⟨(R u76 Z557 76),(R u76 Z1404 76),(R Z2326 u125 125),(R u120 Z3298 120)⟩,⟨(R u71 Z732 71),Z1553,Z2439,Z3619⟩,⟨(R Z1000 u116 116),(R Z1875 u5 5),Z2730,(R (R Z4038 u43 43) u107 107)⟩,⟨(R u120 Z1196 120),(R u121 Z2100 121),(R u120 (R Z2911 u116 116) 120),Z4138⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  exact refute (finish_target 6 217 checked1 prog2 ready2)
