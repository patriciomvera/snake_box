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
private def s2457643 : Store4 := (node (node (node (node (node (node (lf 155655) (lf 3547567) (lf 155655) (lf 155655)) (lf 96218878664867) (lf 936859236700815496) (lf 876643)) (node (node (lf 1695919) (lf 3506553) (lf 1695919) (lf 1695919)) (lf 3959840787) (lf 8781650092566125297862) (lf 1941613)) (node (node (lf 10404368998033204142098) (lf 14630838362) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 11584834534455804051498) (lf 8120901705) (lf 1728691)) (node (node (lf 1008894837821505680) (lf 136351925076026) (lf 1008894837821505680) (lf 1008894837821505680)) (lf 1441185969377509408) (lf 123709890928845) (lf 3195139))) (node (node (node (lf 1089541) (lf 3391829) (lf 1089541) (lf 1089541)) (lf 7315267629) (lf 129206509461699) (lf 892997)) (node (node (lf 3422773267) (lf 3506559) (lf 3422773267) (lf 3422773267)) (lf 12684927125) (lf 6107603027) (lf 1957999)) (node (node (lf 4093878299) (lf 12215001142) (lf 4093878299) (lf 4093878299)) (lf 855786745484361882) (lf 1794139) (lf 140754200232120)) (node (node (lf 10773096719422698307588) (lf 138552693194836) (lf 10773096719422698307588) (lf 10773096719422698307588)) (lf 14161633475) (lf 8523620447) (lf 3293453))) (node (node (node (lf 13490266249) (lf 3375457) (lf 13490266249) (lf 13490266249)) (lf 3288719403) (lf 7315628109) (lf 991335)) (node (node (lf 14295408787) (lf 13422862408) (lf 14295408787) (lf 14295408787)) (lf 11437260579116744491030) (lf 51133264076869) (lf 17114718415)) (node (node (lf 14832345237) (lf 16644186232) (lf 14832345237) (lf 14832345237)) (lf 1564735) (lf 999920078253867162) (lf 1153060609204125884)) (node (node (lf 127005338443943) (lf 139653412798566) (lf 127005338443943) (lf 127005338443943)) (lf 954875284410613892) (lf 140202699612367) (lf 3195163))) (node (node (node (lf 918828892453732484) (lf 3285391) (lf 918828892453732484) (lf 918828892453732484)) (lf 16040452263) (lf 7449747535) (lf 13355938164705535475786)) (node (node (lf 14564139159) (lf 17046741118) (lf 14564139159) (lf 14564139159)) (lf 1405189058262908968) (lf 9002984002601856041108) (lf 17248690353)) (node (node (lf 14966595743) (lf 102266795671606) (lf 14966595743) (lf 14966595743)) (lf 140200551866527) (lf 53332555767837) (lf 140754602934462)) (node (lf 97318121824393) (lf 1646665) (lf 141302345490653) (lf 3277107)))) (node (node (node (node (lf 548883) (lf 3227975) (lf 548883) (lf 548883)) (lf 129204227498147) (lf 1663051) (lf 6913024067)) (node (node (lf 401425) (lf 3375485) (lf 401425) (lf 401425)) (lf 1466531) (lf 12396576851988690042896) (lf 68726792478797)) (node (node (lf 102814874558611) (lf 15436144742) (lf 102814874558611) (lf 102814874558611)) (lf 11584834533905444192282) (lf 66526963769417) (lf 2040053)) (node (node (lf 11208532131) (lf 119860189937736) (lf 11208532131) (lf 11208532131)) (lf 5033730115) (lf 139103322218653) (lf 3326211))) (node (node (node (lf 1122437) (lf 3359063) (lf 1122437) (lf 1122437)) (lf 11879686315) (lf 1053955576194228418) (lf 7449927751)) (node (node (lf 14161191059) (lf 1089543) (lf 14161191059) (lf 14161191059)) (lf 1098979476094877844) (lf 680003) (lf 69826438324303)) (node (node (lf 6241394717) (lf 13422960712) (lf 6241394717) (lf 6241394717)) (lf 68723570860077) (lf 12765570287955625001034) (lf 208915598770236)) (node (node (lf 774711505958748292) (lf 128657491050586) (lf 774711505958748292) (lf 774711505958748292)) (lf 4899512387) (lf 6376087631) (lf 3244303))) (node (node (node (lf 630801) (lf 3514795) (lf 630801) (lf 630801)) (lf 7449468971) (lf 15906480331) (lf 8121016361)) (node (node (lf 14295474325) (lf 14630821978) (lf 14295474325) (lf 14295474325)) (lf 101717107859607) (lf 12544182333624451366932) (lf 131407411994799)) (node (node (lf 2214846491) (lf 17046839422) (lf 2214846491) (lf 2214846491)) (lf 4228309039) (lf 1810525) (lf 69826438225983)) (node (node (lf 127005875298467) (lf 138555109113976) (lf 127005875298467) (lf 127005875298467)) (lf 5302198343) (lf 1144036915530023070) (lf 3211553))) (node (node (node (lf 647175) (lf 3359091) (lf 647175) (lf 647175)) (lf 3288719401) (lf 6375989319) (lf 131407546245323)) (node (node (lf 828750302433935496) (lf 1187975) (lf 828750302433935496) (lf 828750302433935496)) (lf 12416639145) (lf 1540282755513466950) (lf 1153052362329948336)) (node (node (lf 12819095703) (lf 123157516910646) (lf 12819095703) (lf 12819095703)) (lf 1144019321196298414) (lf 68725718556701) (lf 17249067261)) (node (lf 792726454291169416) (lf 48933703852103) (lf 123709890961617) (lf 3522871)))) (node (node (node (node (lf 1597573) (lf 3244363) (lf 1597573) (lf 1597573)) (lf 129205167055019) (lf 12175256455500821782594) (lf 15772475619)) (node (node (lf 1450129) (lf 3473789) (lf 1450129) (lf 1450129)) (lf 12282388627) (lf 14027448521) (lf 16980484331)) (node (node (lf 120407194820755) (lf 16644104312) (lf 120407194820755) (lf 120407194820755)) (lf 103916399583387) (lf 136903762026697) (lf 2039929)) (node (node (lf 12013854883) (lf 136352864600136) (lf 12013854883) (lf 12013854883)) (lf 97322144410151951708749891) (lf 9298167940976811278492) (lf 3482023))) (node (node (node (lf 1105927) (lf 3490135) (lf 1105927) (lf 1105927)) (lf 11879686309) (lf 5167996997) (lf 131407143526567)) (node (node (lf 14161240211) (lf 1187973) (lf 14161240211) (lf 14161240211)) (lf 31339772796951) (lf 14698586323) (lf 13503516619794991923246)) (node (node (lf 10805813403) (lf 14630920282) (lf 10805813403) (lf 10805813403)) (lf 12685107373) (lf 12765570287405265141786) (lf 141304224719069)) (node (node (lf 56628540153895) (lf 126458870415456) (lf 56628540153895) (lf 56628540153895)) (lf 5704851525) (lf 69825364451359) (lf 3178773))) (node (node (node (lf 1417361) (lf 3457381) (lf 1417361) (lf 1417361)) (lf 11879702699) (lf 14832738501) (lf 598057)) (node (node (lf 10256632915856606773254) (lf 15436128358) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 855785096552530070) (lf 134705007239381) (lf 140203773452463)) (node (node (lf 2080595991) (lf 116559507521576) (lf 2080595991) (lf 2080595991)) (lf 8523341855) (lf 53332555816989) (lf 1720444884026638398)) (node (lf 8486322024707295297670) (lf 6912860231) (lf 53332690018337) (lf 3162411))) (node (node (node (lf 1302673) (lf 3506547) (lf 1302673) (lf 1302673)) (lf 11879702697) (lf 14027448519) (lf 131407411962027)) (node (node (lf 972878685320429704) (lf 12214919222) (lf 972878685320429704) (lf 972878685320429704)) (lf 16711622825) (lf 1540282755513368598) (lf 811059)) (node (node (lf 1318945) (lf 138550679928886) (lf 1318945) (lf 1318945)) (lf 4228358201) (lf 123709890977997) (lf 17249067233)) (node (lf 1400875) (lf 114912455614661) (lf 9445746397716005191888) (lf 3440955)))) (node (node (node (node (lf 1335443) (lf 3211601) (lf 1335443) (lf 1335443)) (lf 1417261) (lf 120410282221763) (lf 15772442787)) (node (node (lf 1812111379) (lf 3383707) (lf 1812111379) (lf 1812111379)) (lf 12685041829) (lf 15101206729) (lf 139104127639725)) (node (node (lf 981871590655615122) (lf 17046757502) (lf 981871590655615122) (lf 981871590655615122)) (lf 855787295844221098) (lf 15101272265) (lf 140754200461528)) (node (node (lf 8338730055520019054755) (lf 123159530176596) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 15235326147) (lf 6510338139) (lf 3178765))) (node (node (node (lf 1122439) (lf 3490139) (lf 1122439) (lf 1122439)) (lf 15906218149) (lf 6241787981) (lf 1071983720075411622)) (node (node (lf 10537312403) (lf 12214902838) (lf 10537312403) (lf 10537312403)) (lf 11437260579666835947558) (lf 14698569875) (lf 16040943791)) (node (node (lf 10805813397) (lf 15436226662) (lf 10805813397) (lf 10805813397)) (lf 139100906021021) (lf 121510733439179) (lf 139104664527069)) (node (node (lf 96218610196643) (lf 139653010145376) (lf 96218610196643) (lf 96218610196643)) (lf 117111478853827) (lf 140202833862875) (lf 3162391))) (node (node (node (lf 1679493) (lf 3359083) (lf 1679493) (lf 1679493)) (lf 11745452199) (lf 1695823) (lf 61030211084331)) (node (node (lf 100615985488019) (lf 16644087928) (lf 100615985488019) (lf 100615985488019)) (lf 1515577) (lf 134705007206549) (lf 17248936113)) (node (node (lf 6375596055) (lf 128654135607336) (lf 6375596055) (lf 6375596055)) (lf 105015911309487) (lf 68725718605901) (lf 141304358756543)) (node (lf 3288670245) (lf 127007486189767) (lf 12986944728738600452128) (lf 3457325))) (node (node (node (lf 1433735) (lf 3408249) (lf 1433735) (lf 1433735)) (lf 3959873587) (lf 16040714443) (lf 1071986469458690218)) (node (node (lf 50031738724379) (lf 13422878792) (lf 50031738724379) (lf 50031738724379)) (lf 33539064422427) (lf 5973385289) (lf 2007251)) (node (node (lf 10805829789) (lf 119859250413626) (lf 10805829789) (lf 10805829789)) (lf 11806195463340117327904) (lf 139103053766869) (lf 17249018081)) (node (lf 58827831894059) (lf 119311039013061) (lf 9445746397715736690848) (lf 3375425))))) (node (node (node (node (node (lf 286727) (lf 3391811) (lf 286727) (lf 286727)) (lf 102816082665643) (lf 972888033719779464) (lf 811075)) (node (node (lf 927837191354318982) (lf 3539321) (lf 927837191354318982) (lf 927837191354318982)) (lf 11289668611578869858322) (lf 1712209) (lf 8389501035)) (node (node (lf 87421711769747) (lf 15033171975) (lf 87421711769747) (lf 87421711769747)) (lf 11584834534455804051482) (lf 53332287332425) (lf 134155586912434)) (node (node (lf 1335331) (lf 138550948364346) (lf 1335331) (lf 1335331)) (lf 1441184869865881632) (lf 139103322218709) (lf 3219847))) (node (node (node (lf 172037) (lf 3424597) (lf 172037) (lf 172037)) (lf 4094009381) (lf 129207314800843) (lf 565285)) (node (node (lf 10134659219) (lf 3539327) (lf 10134659219) (lf 10134659219)) (lf 846777896962130068) (lf 5704933443) (lf 69826438324327)) (node (node (lf 6241361947) (lf 12482723857) (lf 6241361947) (lf 6241361947)) (lf 1548349) (lf 51133398278171) (lf 2072701)) (node (node (lf 11342749859) (lf 139652204838996) (lf 11342749859) (lf 11342749859)) (lf 15235375299) (lf 6510338079) (lf 3326221))) (node (node (node (lf 7379454313395251101828) (lf 3408225) (lf 7379454313395251101828) (lf 7379454313395251101828)) (lf 7449485359) (lf 14027432139) (lf 843849)) (node (node (lf 1286293) (lf 14227767301) (lf 1286293) (lf 1286293)) (lf 105015777091763) (lf 51132995510293) (lf 17114718383)) (node (node (lf 14832607389) (lf 16912449553) (lf 14832607389) (lf 14832607389)) (lf 4228341815) (lf 999920078253801626) (lf 1153060608667254972)) (node (node (lf 127005875314855) (lf 136355146301546) (lf 127005875314855) (lf 127005875314855)) (lf 1630279) (lf 140202699612319) (lf 3244315))) (node (node (node (lf 253969) (lf 3309935) (lf 253969) (lf 253969)) (lf 16040583343) (lf 5302214727) (lf 13355938164705535475754)) (node (node (lf 14564139157) (lf 139271) (lf 14564139157) (lf 14564139157)) (lf 12416639145) (lf 9003002017000365523092) (lf 140753462198480)) (node (node (lf 10671579287) (lf 109963377180726) (lf 10671579287) (lf 10671579287)) (lf 140200551833775) (lf 68725987057741) (lf 1153061708313116862)) (node (lf 97318121808009) (lf 44535120453701) (lf 141302345490649) (lf 3359031)))) (node (node (node (node (lf 9518817198302440767492) (lf 3342663) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 129205167038635) (lf 58829979623499) (lf 6913024035)) (node (node (lf 663569) (lf 3391869) (lf 663569) (lf 663569)) (lf 1466515) (lf 114912858317001) (lf 68726792478765)) (node (node (lf 120407060603027) (lf 15704342535) (lf 120407060603027) (lf 120407060603027)) (lf 105016045559979) (lf 123709622493385) (lf 16980549845)) (node (node (lf 11476967587) (lf 123158724870216) (lf 11476967587) (lf 11476967587)) (lf 6644342851) (lf 139103053717709) (lf 3350935))) (node (node (node (lf 1220741) (lf 3408215) (lf 1220741) (lf 1220741)) (lf 11611234469) (lf 1053962173398212802) (lf 61029808365639)) (node (node (lf 10403111059) (lf 1106053) (lf 10403111059) (lf 10403111059)) (lf 1098981675118133396) (lf 679955) (lf 69826438324271)) (node (node (lf 4093878293) (lf 14227767313) (lf 4093878293) (lf 4093878293)) (lf 8389107757) (lf 12765570287955625000986) (lf 208915598639164)) (node (node (lf 1368103) (lf 136354072559706) (lf 1368103) (lf 1368103)) (lf 46734412128323) (lf 8523604059) (lf 3260687))) (node (node (node (lf 368669) (lf 3375461) (lf 368669) (lf 368669)) (lf 4228243495) (lf 14027432133) (lf 6912811049)) (node (node (lf 1237015) (lf 15033171973) (lf 1237015) (lf 1237015)) (lf 105015642841239) (lf 12544200348022960848916) (lf 140203773485263)) (node (node (lf 2214846487) (lf 100066832859176) (lf 2214846487) (lf 2214846487)) (lf 4228309023) (lf 53332555817045) (lf 210015244632158)) (node (node (lf 127005875364007) (lf 139654620758136) (lf 127005875364007) (lf 127005875364007)) (lf 6912811079) (lf 1843297) (lf 3277089))) (node (node (node (lf 385055) (lf 3391859) (lf 385055) (lf 385055)) (lf 3288703017) (lf 7449731143) (lf 130307900334283)) (node (node (lf 972865490509791368) (lf 11274616839) (lf 972865490509791368) (lf 972865490509791368)) (lf 136901614297257) (lf 12617996333166321254422) (lf 140753461969072)) (node (node (lf 14966579351) (lf 126456051843126) (lf 14966579351) (lf 14966579351)) (lf 1144019321196298398) (lf 105180088500219139439820828) (lf 141304359002337)) (node (lf 828755251310133384) (lf 5436416071) (lf 141302345474265) (lf 3178809)))) (node (node (node (node (lf 1204359) (lf 3260747) (lf 1204359) (lf 1204359)) (lf 129205167022243) (lf 12175328513094859710530) (lf 15504007363)) (node (node (lf 1712273) (lf 3506557) (lf 1712273) (lf 1712273)) (lf 12550824099) (lf 15101206735) (lf 15906726093)) (node (node (lf 120409073901723) (lf 16912449543) (lf 120409073901723) (lf 120409073901723)) (lf 105015911276699) (lf 14564368585) (lf 206716306915384)) (node (node (lf 15235080355) (lf 138551887888456) (lf 15235080355) (lf 15235080355)) (lf 13356277955) (lf 9298154428528259072156) (lf 3514795))) (node (node (node (lf 188423) (lf 3359067) (lf 188423) (lf 188423)) (lf 12685025453) (lf 6241755211) (lf 131407143297191)) (node (node (lf 7748434236364146507923) (lf 11274616837) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 34638441930775) (lf 14295916739) (lf 16040943847)) (node (node (lf 10537361557) (lf 15033171985) (lf 10537361557) (lf 10537361557)) (lf 12685107357) (lf 122610379350227) (lf 141304224653533)) (node (node (lf 56628540137507) (lf 128657893703776) (lf 56628540137507) (lf 56628540137507)) (lf 5704884293) (lf 8523604047) (lf 3227925))) (node (node (node (lf 1679505) (lf 3506533) (lf 1679505) (lf 1679505)) (lf 11879702695) (lf 15906480325) (lf 8120770601)) (node (node (lf 10671546515) (lf 15704342533) (lf 10671546515) (lf 10671546515)) (lf 828762948696850582) (lf 121510599237781) (lf 9372022478413690945710)) (node (node (lf 4228112411) (lf 119858042454056) (lf 4228112411) (lf 4228112411)) (lf 69823216705591) (lf 51133398294605) (lf 1720444884026638398)) (node (lf 1384489) (lf 98531217785703672605851654) (lf 53332555800609) (lf 3244331))) (node (node (node (lf 1433745) (lf 3539315) (lf 1433745) (lf 1433745)) (lf 11879686313) (lf 14966989007) (lf 131407411765419)) (node (node (lf 972878685320413320) (lf 12482723847) (lf 972878685320413320) (lf 972878685320413320)) (lf 2039993) (lf 1540282755110715414) (lf 679987)) (node (node (lf 6509830175) (lf 139650191573046) (lf 6509830175) (lf 6509830175)) (lf 4228358177) (lf 139103322218715) (lf 17249050873)) (node (lf 32438747504683) (lf 119310502125765) (lf 8302034753247350751392) (lf 3522875)))) (node (node (node (node (lf 1597587) (lf 3244369) (lf 1597587) (lf 1597587)) (lf 3288703019) (lf 129206375243971) (lf 1053968771877191842)) (node (node (lf 3422724115) (lf 3408255) (lf 3422724115) (lf 3422724115)) (lf 12685090981) (lf 8265082710607389065360) (lf 16980484301)) (node (node (lf 981886983952629915) (lf 11274616849) (lf 981886983952629915) (lf 981886983952629915)) (lf 855787295844221082) (lf 16711950553) (lf 140754200461496)) (node (node (lf 1351717) (lf 126458065109076) (lf 1351717) (lf 1351717)) (lf 13624729795) (lf 69825498701915) (lf 3195149))) (node (node (node (lf 1237127) (lf 3178845) (lf 1237127) (lf 1237127)) (lf 15906349229) (lf 7315529805) (lf 127008761233574)) (node (node (lf 1220755) (lf 12482723845) (lf 1220755) (lf 1220755)) (lf 11437260579666835947542) (lf 981901281160872082) (lf 17114718439)) (node (node (lf 12684894365) (lf 15704342545) (lf 12684894365) (lf 12684894365)) (lf 16980091053) (lf 121510733373595) (lf 139104127525053)) (node (node (lf 100616656707747) (lf 128658296356966) (lf 100616656707747) (lf 100616656707747)) (lf 117111747289283) (lf 123710025195679) (lf 3277079))) (node (node (node (lf 1417373) (lf 3391851) (lf 1417373) (lf 1417373)) (lf 12819226795) (lf 5436465227) (lf 59930565173323)) (node (node (lf 819742003734659206) (lf 16912449541) (lf 819742003734659206) (lf 819742003734659206)) (lf 3825655849) (lf 9003002018649834406084) (lf 17248919761)) (node (node (lf 10805829787) (lf 136350717116456) (lf 10805829787) (lf 10805829787)) (lf 105015911309471) (lf 68725718605853) (lf 140203773386943)) (node (lf 97318121824421) (lf 127007486173379) (lf 12986944728738332016672) (lf 3178801))) (node (node (node (lf 1695879) (lf 3424633) (lf 1695879) (lf 1695879)) (lf 3691405347) (lf 14966972615) (lf 1071986469458493610)) (node (node (lf 50031738740763) (lf 14227767303) (lf 50031738740763) (lf 50031738740763)) (lf 34638576115739) (lf 8120901717) (lf 2007219)) (node (node (lf 123705863954589) (lf 123157785346106) (lf 123705863954589) (lf 123705863954589)) (lf 1441185969646010416) (lf 121510733455517) (lf 1157564759124410592)) (node (lf 58827831861283) (lf 114912455598217) (lf 9445746396616225063072) (lf 3408193))))) (node (node (node (node (node (lf 548871) (lf 3424579) (lf 548871) (lf 548871)) (lf 129204361732267) (lf 972891882211819656) (lf 811043)) (node (node (lf 1187857) (lf 3187075) (lf 1187857) (lf 1187857)) (lf 1499315) (lf 53331750412361) (lf 7315742797)) (node (node (lf 102815008792731) (lf 15033491552) (lf 102815008792731) (lf 102815008792731)) (lf 11584834534455803985946) (lf 66526963769429) (lf 16980582645)) (node (node (lf 2886000675) (lf 139650460008506) (lf 2886000675) (lf 2886000675)) (lf 1597507) (lf 123709890928797) (lf 3227907))) (node (node (node (lf 303109) (lf 3473749) (lf 303109) (lf 303109)) (lf 7315365933) (lf 129207314768067) (lf 1603340847549022244)) (node (node (lf 10403094675) (lf 57349) (lf 10403094675) (lf 10403094675)) (lf 1098981675520901284) (lf 5704933395) (lf 61030076833871)) (node (node (lf 2214830101) (lf 12483436602) (lf 2214830101) (lf 2214830101)) (lf 4094124077) (lf 51133398212635) (lf 68726792364093)) (node (node (lf 11611185315) (lf 123159932829786) (lf 11611185315) (lf 11611185315)) (lf 8338874188302428700867) (lf 69825498701903) (lf 3162383))) (node (node (node (lf 237585) (lf 3440993) (lf 237585) (lf 237585)) (lf 3154468903) (lf 13758980293) (lf 843817)) (node (node (lf 14295474325) (lf 14228168788) (lf 14295474325) (lf 14295474325)) (lf 105015777091751) (lf 12544200349672429731908) (lf 140203773485287)) (node (node (lf 8117414157133615939732) (lf 16912621692) (lf 8117414157133615939732) (lf 8117414157133615939732)) (lf 4228341791) (lf 990912328639266970) (lf 1139544861982818492)) (node (node (lf 100617059360931) (lf 138554169589866) (lf 100617059360931) (lf 100617059360931)) (lf 43435608825923) (lf 1008928926708908190) (lf 3277083))) (node (node (node (lf 385041) (lf 3342703) (lf 385041) (lf 385041)) (lf 8781505959783715651750) (lf 6375989323) (lf 13355929156955920744490)) (node (node (lf 12416458889) (lf 1187847) (lf 12416458889) (lf 12416458889)) (lf 1515703) (lf 9003002018649834291348) (lf 140753462198448)) (node (node (lf 12819095707) (lf 116560447045686) (lf 12819095707) (lf 12819095707)) (lf 140200551833759) (lf 68725987057693) (lf 140203706269886)) (node (lf 6789194545579406164104) (lf 48933166964805) (lf 123710025179297) (lf 3408183)))) (node (node (node (node (lf 1204357) (lf 3162443) (lf 1204357) (lf 1204357)) (lf 102816082649251) (lf 58829979639883) (lf 7181459523)) (node (node (lf 1187977) (lf 3416479) (lf 1187977) (lf 1187977)) (lf 12550856883) (lf 14027448525) (lf 8389501005)) (node (node (lf 120409073885339) (lf 15704580202) (lf 120409073885339) (lf 120409073885339)) (lf 105016045559963) (lf 136904298930389) (lf 2072821)) (node (node (lf 15235063971) (lf 126457259802696) (lf 15235063971) (lf 15235063971)) (lf 5033746499) (lf 139103053717661) (lf 3416479))) (node (node (node (lf 1351813) (lf 3424599) (lf 1351813) (lf 1351813)) (lf 12684992683) (lf 1679437) (lf 13208364209366475784230)) (node (node (lf 14161207443) (lf 1187845) (lf 14161207443) (lf 14161207443)) (lf 1098981675520786580) (lf 6107586627) (lf 69826438291535)) (node (node (lf 6241361941) (lf 14228267092) (lf 6241361941) (lf 6241361941)) (lf 8389107741) (lf 12765570287955624935450) (lf 1711436585126035516)) (node (node (lf 30239321546787) (lf 138553095848026) (lf 30239321546787) (lf 30239321546787)) (lf 5704818755) (lf 6376087583) (lf 3293455))) (node (node (node (lf 9887797121271134814212) (lf 3391845) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 7449468967) (lf 14832771277) (lf 991305)) (node (node (lf 3691175955) (lf 15033475168) (lf 3691175955) (lf 3691175955)) (lf 105015642742935) (lf 12544200349672429617172) (lf 140203773485231)) (node (node (lf 4228128799) (lf 102265856147496) (lf 4228128799) (lf 4228128799)) (lf 8523341879) (lf 53332555817037) (lf 210015244632126)) (node (node (lf 6715398561535624495238) (lf 139654889193596) (lf 6715398561535624495238) (lf 6715398561535624495238)) (lf 5302181955) (lf 53332690051161) (lf 3227941))) (node (node (node (lf 647199) (lf 3424627) (lf 647199) (lf 647199)) (lf 11215841098488869093392) (lf 7449862223) (lf 130307900334251)) (node (node (lf 972878685320429716) (lf 11275395112) (lf 972878685320429716) (lf 972878685320429716)) (lf 16711622839) (lf 1540282755513466902) (lf 140753327751344)) (node (node (lf 14966841503) (lf 128655075131446) (lf 14966841503) (lf 14966841503)) (lf 1144019321196232862) (lf 105181121531399715726917660) (lf 17249067257)) (node (lf 828759099802173576) (lf 5436416069) (lf 141302345474257) (lf 3359035)))) (node (node (node (node (lf 1335431) (lf 3342667) (lf 1335431) (lf 1335431)) (lf 837765199746654370) (lf 120410416455883) (lf 15504007331)) (node (node (lf 1204243) (lf 3539325) (lf 1204243) (lf 1204243)) (lf 12550824083) (lf 14027432137) (lf 15906726061)) (node (node (lf 120409073868947) (lf 16912539772) (lf 120409073868947) (lf 120409073868947)) (lf 105015911211163) (lf 16711885013) (lf 141303956283609)) (node (node (lf 12013887651) (lf 139651399532616) (lf 12013887651) (lf 12013887651)) (lf 13624713411) (lf 9298167940976408625308) (lf 3547567))) (node (node (node (lf 319495) (lf 3391835) (lf 319495) (lf 319495)) (lf 15906250925) (lf 7315497035) (lf 130857387704518)) (node (node (lf 1220629) (lf 11275378728) (lf 1220629) (lf 1220629)) (lf 34638307680279) (lf 14295916691) (lf 17114718443)) (node (node (lf 12684861595) (lf 15033573472) (lf 12684861595) (lf 12684861595)) (lf 16980091067) (lf 122610379350219) (lf 141304224653501)) (node (node (lf 56628540203047) (lf 136354475212896) (lf 56628540203047) (lf 56628540203047)) (lf 97926090784102505085681668) (lf 8523603999) (lf 3277077))) (node (node (node (lf 1286277) (lf 3539301) (lf 1286277) (lf 1286277)) (lf 12819243183) (lf 15906611405) (lf 1925227)) (node (node (lf 12282159251) (lf 15704563818) (lf 12282159251) (lf 12282159251)) (lf 855785096552431766) (lf 134705007206597) (lf 17248936173)) (node (node (lf 6375596059) (lf 123156577386536) (lf 6375596059) (lf 6375596059)) (lf 69823216672815) (lf 68725718605909) (lf 141304358887647)) (node (lf 2751782949) (lf 113812943986883) (lf 12986944728738600517712) (lf 3260715))) (node (node (node (lf 1695889) (lf 3252619) (lf 1695889) (lf 1695889)) (lf 797232803100295312) (lf 13893198023) (lf 129207851638955)) (node (node (lf 1269787) (lf 12483354682) (lf 1269787) (lf 1269787)) (lf 16711622825) (lf 1777753) (lf 203416228479026)) (node (node (lf 6509830173) (lf 109963645616186) (lf 6509830173) (lf 6509830173)) (lf 4228325409) (lf 123709890977949) (lf 141304224751841)) (node (lf 58827026571307) (lf 119311039013063) (lf 9445746397716005191840) (lf 3277117)))) (node (node (node (node (lf 1597603) (lf 3342673) (lf 1597603) (lf 1597603)) (lf 7315234859) (lf 129207314784459) (lf 893027)) (node (node (lf 1812127763) (lf 3441023) (lf 1812127763) (lf 1812127763)) (lf 12685090965) (lf 1728595) (lf 16980484269)) (node (node (lf 2214830107) (lf 11275477032) (lf 2214830107) (lf 2214830107)) (lf 855787295844155546) (lf 16711885001) (lf 1153058410180837560)) (node (node (lf 2751766563) (lf 128657088397396) (lf 2751766563) (lf 2751766563)) (lf 14161600707) (lf 53332690034719) (lf 3244301))) (node (node (node (lf 1368199) (lf 3277149) (lf 1368199) (lf 1368199)) (lf 8707709976289488486564) (lf 6241755205) (lf 130857387475110)) (node (node (lf 14295408787) (lf 12483338298) (lf 14295408787) (lf 14295408787)) (lf 11437233557518980268054) (lf 1744981) (lf 16040911055)) (node (node (lf 14832378013) (lf 15704662122) (lf 14832378013) (lf 14832378013)) (lf 16980091037) (lf 122610245066907) (lf 1153060609204256988)) (node (node (lf 127004935774371) (lf 136354877866086) (lf 127004935774371) (lf 127004935774371)) (lf 117111747322053) (lf 140202833862863) (lf 3326231))) (node (node (node (lf 1679517) (lf 3457387) (lf 1679517) (lf 1679517)) (lf 16040452267) (lf 5436465223) (lf 59930564976683)) (node (node (lf 14563860629) (lf 16912523388) (lf 14563860629) (lf 14563860629)) (lf 8120639543) (lf 8117540287063797563540) (lf 17248919729)) (node (node (lf 10805829783) (lf 138549740404776) (lf 10805829783) (lf 10805829783)) (lf 140200551866551) (lf 53332555767885) (lf 140754603065566)) (node (lf 92919941079177) (lf 927851487757353094) (lf 12986944727638820388896) (lf 3211569))) (node (node (node (lf 1433759) (lf 3449251) (lf 1433759) (lf 1433759)) (lf 3691405331) (lf 16040714439) (lf 1062978719843958954)) (node (node (lf 50031738707987) (lf 14228185172) (lf 50031738707987) (lf 50031738707987)) (lf 32439015923739) (lf 6510288969) (lf 1859795)) (node (node (lf 15100813471) (lf 126456320278586) (lf 15100813471) (lf 15100813471)) (lf 1441185969646010400) (lf 139103053766861) (lf 3162371)) (node (lf 10994520702001000833058) (lf 972891882211819716) (lf 1859683) (lf 3440961))))) (node (node (node (node (node (lf 286739) (lf 3227973) (lf 286739) (lf 286739)) (lf 102815948431523) (lf 972891882211803272) (lf 7181492323)) (node (node (lf 270353) (lf 3219847) (lf 270353) (lf 270353)) (lf 1532083) (lf 53331750395977) (lf 7315742765)) (node (node (lf 120407194837147) (lf 15435874311) (lf 120407194837147) (lf 120407194837147)) (lf 11584825526706189451290) (lf 66526426865737) (lf 16712114389)) (node (node (lf 3422904355) (lf 116561655005256) (lf 3422904355) (lf 3422904355)) (lf 4765294659) (lf 139103322218701) (lf 3260675))) (node (node (node (lf 565253) (lf 3490133) (lf 565253) (lf 565253)) (lf 90673421238059478307651620) (lf 981897982156300482) (lf 1892455)) (node (node (lf 12013707411) (lf 1105925) (lf 12013707411) (lf 12013707411)) (lf 1098981675520901268) (lf 745555) (lf 61030076833839)) (node (node (lf 4093911069) (lf 13422362641) (lf 4093911069) (lf 4093911069)) (lf 8389107771) (lf 50033349713947) (lf 208915598770268)) (node (node (lf 11611218085) (lf 126458467762266) (lf 11611218085) (lf 11611218085)) (lf 1613893) (lf 69825498701855) (lf 3211535))) (node (node (node (lf 368657) (lf 3490145) (lf 368657) (lf 368657)) (lf 4228243499) (lf 14832738507) (lf 8121016393)) (node (node (lf 1745045) (lf 14630469637) (lf 1745045) (lf 1745045)) (lf 105015777091735) (lf 12544200349672429731860) (lf 131407411994831)) (node (node (lf 1302559) (lf 17046683665) (lf 1302559) (lf 1302559)) (lf 8523341883) (lf 999919527894007962) (lf 2089087)) (node (node (lf 127005338427555) (lf 139653681234026) (lf 127005338427555) (lf 127005338427555)) (lf 4899528771) (lf 1144037465621381278) (lf 3178785))) (node (node (node (lf 647185) (lf 3482023) (lf 647185) (lf 647185)) (lf 1450033) (lf 7449731147) (lf 13355938164155175485482)) (node (node (lf 14564139169) (lf 1105937) (lf 14564139169) (lf 14564139169)) (lf 16711622839) (lf 6376071191) (lf 130857723101360)) (node (node (lf 14966579355) (lf 119858981978166) (lf 14966579355) (lf 14966579355)) (lf 860289795624386718) (lf 68725718556749) (lf 141304359002361)) (node (lf 828759099802173604) (lf 4899528773) (lf 141302345490641) (lf 3424567)))) (node (node (node (node (lf 1335429) (lf 3195211) (lf 1335429) (lf 1335429)) (lf 129204361715875) (lf 58829979607107) (lf 7181459491)) (node (node (lf 1319057) (lf 3441021) (lf 1319057) (lf 1319057)) (lf 12282388643) (lf 123709085573321) (lf 8389500973)) (node (node (lf 102815008776339) (lf 16643981319) (lf 102815008776339) (lf 102815008776339)) (lf 103916399648923) (lf 15101272277) (lf 2007253)) (node (node (lf 11476983971) (lf 128656283091016) (lf 11476983971) (lf 11476983971)) (lf 6644392003) (lf 8265136760400524181660) (lf 3449251))) (node (node (node (lf 1613957) (lf 3473751) (lf 1613957) (lf 1613957)) (lf 15906218155) (lf 5436448843) (lf 131407143526599)) (node (node (lf 12013756563) (lf 1089553) (lf 12013756563) (lf 12013756563)) (lf 1499191) (lf 6107586579) (lf 69826438291503)) (node (node (lf 6241624093) (lf 14630469649) (lf 6241624093) (lf 6241624093)) (lf 11658900734477227884572) (lf 12765561280206010400794) (lf 1711436585126035516)) (node (node (lf 30239724216359) (lf 139652607492186) (lf 30239724216359) (lf 30239724216359)) (lf 46734412161093) (lf 69825364451407) (lf 3326223))) (node (node (node (lf 1286289) (lf 3424613) (lf 1286289) (lf 1286289)) (lf 7449600047) (lf 15906513101) (lf 991273)) (node (node (lf 3691241495) (lf 15435874309) (lf 3691241495) (lf 3691241495)) (lf 855785096552530086) (lf 121510599237829) (lf 140203773452495)) (node (node (lf 6375612447) (lf 109962437656616) (lf 6375612447) (lf 6375612447)) (lf 8523341871) (lf 68725987057755) (lf 210015244501054)) (node (lf 8486285992611741450374) (lf 6912794691) (lf 53332690051105) (lf 3162407))) (node (node (node (lf 9961593105864873607174) (lf 3473779) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 11879702701) (lf 14027448523) (lf 130307900137643)) (node (node (lf 972878684649324680) (lf 12214255623) (lf 972878684649324680) (lf 972878684649324680)) (lf 1515689) (lf 1540279456575832086) (lf 811091)) (node (node (lf 8191210140627843104918) (lf 136351656640566) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 1144019320927797406) (lf 123709890978005) (lf 141304358969569)) (node (lf 828759099802157192) (lf 5973352521) (lf 141302345474209) (lf 3391803)))) (node (node (node (node (lf 1597575) (lf 3178833) (lf 1597575) (lf 1597575)) (lf 1053937981860438178) (lf 129206509478091) (lf 15772442819)) (node (node (lf 1543675923) (lf 3359103) (lf 1543675923) (lf 1543675923)) (lf 12685090995) (lf 15101206733) (lf 139104127639757)) (node (node (lf 837756402579759250) (lf 17046683655) (lf 837756402579759250) (lf 837756402579759250)) (lf 102816351084699) (lf 136904298930377) (lf 141303956054201)) (node (node (lf 15235113123) (lf 119860995244116) (lf 15235113123) (lf 15235113123)) (lf 14161584323) (lf 1826911) (lf 3383707))) (node (node (node (lf 581639) (lf 3440987) (lf 581639) (lf 581639)) (lf 12684992677) (lf 5436448837) (lf 130857387704486)) (node (node (lf 1243008891726479364) (lf 12214255621) (lf 1243008891726479364) (lf 1243008891726479364)) (lf 30239992635415) (lf 14698569923) (lf 16040943823)) (node (node (lf 14832345243) (lf 15435874321) (lf 14832345243) (lf 14832345243)) (lf 139100906021037) (lf 122610379350171) (lf 141304224522429)) (node (node (lf 88859811084653856798556166) (lf 138553498501216) (lf 88859811084653856798556166) (lf 88859811084653856798556166)) (lf 112713432342723) (lf 123710025195727) (lf 3326229))) (node (node (node (lf 1417349) (lf 3457383) (lf 1417349) (lf 1417349)) (lf 16040468655) (lf 8707854109071898132676) (lf 61030211084363)) (node (node (lf 12282224791) (lf 16643981317) (lf 12282224791) (lf 12282224791)) (lf 855784546461073558) (lf 121510330671253) (lf 17248936145)) (node (node (lf 4228112407) (lf 126455112319016) (lf 4228112407) (lf 4228112407)) (lf 69823216672799) (lf 51133398294557) (lf 141304358887615)) (node (lf 3288670247) (lf 127007083520195) (lf 12986944728738600517664) (lf 3309867))) (node (node (node (lf 1302663) (lf 3375481) (lf 1302663) (lf 1302663)) (lf 1466419) (lf 14966972619) (lf 1071986469458690250)) (node (node (lf 50029859676187) (lf 13422362631) (lf 50029859676187) (lf 50029859676187)) (lf 1531963) (lf 6510288981) (lf 2007267)) (node (node (lf 10625756950164884652048) (lf 116560715481146) (lf 10625756950164884652048) (lf 10625756950164884652048)) (lf 4094107681) (lf 121510733455565) (lf 17249050849)) (node (lf 58827831877675) (lf 114912455614601) (lf 9445746397716005126304) (lf 3350935)))) (node (node (node (node (lf 873787397950718084) (lf 3375445) (lf 873787397950718084) (lf 873787397950718084)) (lf 4094042157) (lf 120410416439491) (lf 7315677253)) (node (node (lf 3422740499) (lf 3473791) (lf 3422740499) (lf 3422740499)) (lf 12416491669) (lf 696403) (lf 1135037413930401964)) (node (node (lf 1946378261) (lf 12214255633) (lf 1946378261) (lf 1946378261)) (lf 846779546229620890) (lf 1117015867454554312) (lf 136905573990584)) (node (node (lf 3020234789) (lf 136353669906516) (lf 3020234789) (lf 3020234789)) (lf 15235342531) (lf 6510338127) (lf 3260685))) (node (node (node (lf 1630343) (lf 3318163) (lf 1630343) (lf 1630343)) (lf 1433647) (lf 7315497029) (lf 1071983720075411622)) (node (node (lf 117108525670547) (lf 13422362629) (lf 117108525670547) (lf 117108525670547)) (lf 11437260579666835849238) (lf 46734814781461) (lf 16040911023)) (node (node (lf 12684861589) (lf 16643981329) (lf 12684861589) (lf 12684861589)) (lf 1135011022429847708) (lf 999920078253867210) (lf 1153060609204256956)) (node (node (lf 100617059377319) (lf 138553901154406) (lf 100617059377319) (lf 100617059377319)) (lf 918844288368394372) (lf 140202833862815) (lf 3162395))) (node (node (node (lf 1679533) (lf 3539307) (lf 1679533) (lf 1679533)) (lf 12819226791) (lf 6376005711) (lf 61030076801099)) (node (node (lf 14563860617) (lf 17046683653) (lf 14563860617) (lf 14563860617)) (lf 8120639529) (lf 9003002018649834406036) (lf 15906513073)) (node (node (lf 12819112095) (lf 139649252048936) (lf 12819112095) (lf 12819112095)) (lf 140200551866543) (lf 68725987057749) (lf 140754603065534)) (node (lf 101716705222823) (lf 1035941177349128326) (lf 123710025212121) (lf 3227955))) (node (node (node (lf 1695903) (lf 3473785) (lf 1695903) (lf 1695903)) (lf 3959840803) (lf 16040845519) (lf 1071985919098699946)) (node (node (lf 10404224882845128286226) (lf 14630469639) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 94902964506261946789871642) (lf 8120967257) (lf 1859763)) (node (node (lf 15100813469) (lf 128655343566906) (lf 15100813469) (lf 15100813469)) (lf 1441185969645944864) (lf 139103053766813) (lf 3187075)) (node (lf 10994736874783114616866) (lf 7969930299079227113608) (lf 843875) (lf 3522881))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x273e4cf84f71369 0x273c27d84ff1331 0x274616c82a4939f 0x262a4e9c50112c5) (w 0x252a4eac4ff0a02 0x31c27049d785be 0x276e4e7871293b3 0x18ea4eec1c30c75)) (q (w 0x1e3c44749df837a 0x1ba4f1c72713c3 0x221c3d349e58f4e 0x279e005806f0f02) (w 0x262a4f4c1b3036a 0x1bfc4ee49eb8762 0x27b6385874493bb 0x27be21185c10a7d))) (q (q (w 0x27c634c869700c1 0x20344f9c885102d 0x27ce4f987a493eb 0x1e624fbc8990fc5) (w 0x2c026877d110a 0x185c30c801e93f3 0x185c212867c93f7 0x1df63be800a93fb)) (q (w 0x1e6e02687830f35 0x112403049ff8f4e 0x280633c867f0476 0x280e1498295003d) (w 0x182502c33913e1 0x12dc00f4a078afa 0x1e5c40f4a098972 0x1da435a875e9417)))) (q (q (q (w 0x283e3088702941b 0x19da4f5c9eb1331 0x282c4144a1188aa 0x285627684c71427) (w 0x150250bc1150a81 0x1c0a50cc31b02da 0x2d42634a1b896a 0x215e4338856943b)) (q (w 0x287e06780cd13d1 0x1b04510c7690eb9 0xf0c1d383a49447 0xc3c2a04a25898a) (w 0x112439e430f8e02 0x28a630a801e944f 0x20a515c76d0eb9 0x226442c4a2d84c6))) (q (q (w 0x1982517c88910b3 0x1c0a518c6010d06 0x1acc33f4a338e12 0x28de109867e946b) (w 0x7f2516c47d1459 0x180c0054a398482 0x289a3c1c7830f02 0x21843ea4a27888e)) (q (w 0x1de438c47d58f8a 0xa1417382d29477 0x28fe35d86ea947b 0x13a2520c4a10991) (w 0x129c2d48a4387a2 0x202643a8808948b 0x291e416887d1139 0x7a3f6c7970fd9))))) (q (q (q (q (w 0x1c62524c291051e 0x153c3954a4b8a1a 0x293e44c8896949b 0xbc438f4a5190ee) (w 0x208252ac70914a7 0x219c4124a57911a 0x209a52cc4c910a2 0xb8c1694a5b8f26)) (q (w 0x29443894a5d850a 0x298643c871294bf 0x233a531c8210f1a 0x166c3a74a658c82) (w 0x9c0118a4094cf 0x29a6173871e9483 0x22344454a6b8e12 0x1d7a537c87914db))) (q (q (w 0x157c2664a718d76 0x29d61dd84da94e7 0xb4253bc3270e55 0x132253cc28505ce) (w 0x29ee0138023093e 0x29f617387090e35 0x1d2a53fc3350635 0x1d3a540c4e908d6)) (q (w 0x2a0e2d0871314a2 0xc6a542c8870f81 0x11b43a64a87850e 0x5b41b74a898e9e) (w 0x2a3638487189517 0x2a3e43d887d0ff9 0x21ea3dfc8850f7d 0x22643fc4a918f1e)))) (q (q (q (w 0x1a8c3164a938fc6 0x2a5e34e8060952b 0x1d2a426c88d1099 0x1c2438e4a9988c2) (w 0x282c44b471d85ce 0x2a6e12f80829417 0x1d2c54eca4f1081 0x2a860e18a5c953f)) (q (w 0x2a8e52e81c314c9 0xc6a552c5a10e9d 0x18da553c28d06ba 0x27844114aa98386) (w 0x2a5e34d8a9693c3 0x1d2a555c7090e3d 0x1a8437546ad8d5a 0x2ab63cb88970e96))) (q (q (w 0x210a557c1150641 0x19e2558c821111a 0x16642954ab38dfe 0xd045524ab5894e) (w 0x1bc3c587ae956f 0x9c0118a728f17 0x29ce22f8a988f5f 0xd041a68a79116d)) (q (w 0x2aae1798aaa9533 0x13d438f4ab989ea 0x29ec5058aa49577 0x145428d88c31196) (w 0x1c240658a990e3e 0x1db446f4a9985e6 0x1c2438d8ab91532 0x22644144a9985e6)))))) (q (q (q (q (q (w 0x2af650984e89573 0x13a255fc87d1059 0x2b0e5528ac1948e 0x1d3a562c3cb0b42) (w 0x2b262d08ac7869a 0x2b2e3cb88971549 0x28aa54cca9911ad 0x293c4444acd8d6a)) (q (w 0x13a2568c727159f 0x1c6a569c7971052 0x214a56ac70905e6 0x1e4e41386250f26) (w 0x209e459864f1531 0x214e2fe81ab0c6d 0x21e2459c34d0e99 0x1a0c4694ad794ae))) (q (q (w 0x2b6e1a98aa495b3 0x283a56ec6bb0c6d 0x193454c4adf850e 0x32c5514ae1917e) (w 0xb743894aa39532 0x20843c6887915c7 0x2a8c45b84fb14f6 0x31c54cc8c31532)) (q (w 0x32c02082ef01de 0x2a8c2898a989547 0x2a8e24c84049533 0x2b82572c4fb14f5) (w 0x18d2413c8271532 0x14642fc4a9987b2 0x281e2bf8a0695c3 0x2b9e3218645129d)))) (q (q (q (w 0x2b9c4c6865112ad 0x2ba632888c095cf 0x2652575c6511251 0x1a7c3764aed8ca2) (w 0x2bbe02880530126 0x1baa578c6bb1271 0x11441e04af38d7e 0x1842c4869e95eb)) (q (w 0x71c31b4af788aa 0x70c0f64af98d7e 0x26f435989c295f7 0x2a5a57ec5ff0c02) (w 0x1d0439f8aff8b1a 0x12c42a04b018e16 0x62416482a89607 0xe5422283c0960b))) (q (q (w 0x2036442880c960f 0x3f4207840b13f1 0x7ec295852901f2 0x20fc4314b0983ee) (w 0x1eb603786b10f5a 0x2bba431c4011251 0x1a0c3934b0b8122 0x2c3e1e584e8961b)) (q (w 0x10023bec77f0ef9 0x24c23bfc3c3074e 0x14644944b118a7e 0x1c544a08b138c9a) (w 0x19344944b159616 0x1b9c35d877a962f 0x1c4458586411272 0x1a7c58a80930122))))) (q (q (q (q (w 0x1bb258ac05300a2 0x1a7c58a89410e2a 0x24c048805300a2 0x278e4f1887a8e2b) (w 0x250432685131251 0x165c2cd8b10962b 0x24434086ec9623 0x2443764b198126)) (q (w 0x1e640264b1b8126 0x2443b48a3e8f33 0x16843a54b1d8126 0x2c863208938963f) (w 0x24a238ac70d0e29 0x190432189410a3a 0x198c21a84109647 0x1a7c3734b258cce))) (q (q (w 0x14435d8b1d164f 0x2ca6049809100a6 0x5d44ffc9ff00dd 0x1e0644387809657) (w 0x1bac34f87350631 0x9e435089250dce 0xd3415c874d04ee 0x1e5c3f1889706de)) (q (w 0x14c028871310ee 0x24c048807300e2 0x252416c892109ea 0x70c10b81ef1652) (w 0x1440f481ab037a 0x66c048808d00e6 0x7ba3f1cb231272 0x2343f1894105ea)))) (q (q (q (w 0x1bd23f1c19b0122 0x9e437a4b2384ee 0x2cbe3b986ec965b 0x2514598c6830e51) (w 0xc8c5968925066a 0x132459180b50556 0x24f4300871509ea 0x24a4288892d093e)) (q (w 0x2cb617389210ca2 0x2c8c26480b50551 0x1c6a591c601093e 0x14445754b338ee6) (w 0x13d449e8b23125a 0x66c3118b2d0e2a 0x2474445886b1042 0xa2c00f46238fc6))) (q (q (w 0x193c4a04b238512 0x1f8c48e8623165b 0x1f8e341872c8c47 0x1c4a59ac4a90ef9) (w 0x24740f78b3785b2 0x66c048808d0c9e 0x13d4311878d10f2 0x24404681ee8c47)) (q (w 0x2cee13c82ba9673 0x250259ec2f51239 0x1c6a59fc62305e6 0x14745754b418ece) (w 0x2cfc0cd8b39123a 0x1892311c6231282 0x24b424f83b114b2 0x13d428b850d1252))))))) (q (q (q (q (q (q (w 0x1e563ca87fe94b3 0x186c38147ff86fa 0x1a0c597894495d7 0x2cbe04980910d02) (w 0x23432781ef1239 0x1da439e4b398122 0x2d0e3b4873e967f 0x151a5a2c34714cd)) (q (w 0xf0c2004b478852 0x15cc3a04b4989d2 0x2d3658b89409697 0x24c046865110c5) (w 0x2d3e0e4863a90c7 0x1d2a5a8c1c90c7d 0x127c2634b538d42 0x2d5e178871a96ab))) (q (q (w 0x157c1d8879316a9 0x296428e89351252 0x208c5aa479389ea 0x157c393888f0f1e) (w 0x2c4c49a478f89ea 0x1e4c4a0878f14b3 0x1e4e28a8b148f1f 0x1804341878f125a)) (q (w 0x2a9415987128f1f 0x20a444b887909da 0x207c41087970f1a 0xf5c20083a70992) (w 0x24842d080bb003e 0x2ca40c481c31292 0x2ce448e893903da 0x23a4458864f0c82)))) (q (q (q (w 0x13d40498091011a 0x24b424f80b501c6 0x25043c9851f0f26 0x38e4a08a590b96) (w 0x214431287731631 0xec426488250f22 0x38c28e8929093e 0x1e3c4a28793125a)) (q (w 0x24f430084f5016a 0xbac16940e38c46 0x1e3e2bc853e8567 0x24404682eb15f5) (w 0x1e4e2cc85d48f23 0x1b9a412c49f0989 0xec426248518d42 0x6429984ba94b3))) (q (q (w 0x101458b4afb803a 0x2c665318b54962b 0x2ce6047808d01e1 0x24741ff86531251) (w 0xbbc1ce83971282 0x3ac054801f151a 0x23c04688e91162 0x21da054cb390126)) (q (w 0x2d450a4b399572 0x24a427c82e501e6 0x7c1ce839707fe 0x2a406580ad01b6) (w 0x163c57d876b0bbe 0x22c429985930b92 0x1c44748053009e 0x24c047808d00ea))))) (q (q (q (q (w 0x24b424f85970a92 0x13ec24f8a148153 0x28c06d871d1282 0x32c03888e9016a) (w 0x14ce2038928815b 0x1c76049808d080d 0x1c743b5c3b11251 0x1e5c40f84c5074e)) (q (w 0x127c27d84ed1052 0xbcc079471d8196 0x234056871d1282 0x165c2f080ad811e) (w 0x2b250ac92d0a92 0x165438e89410ece 0x14c0278a150b8e 0x165c2a4807500e2))) (q (q (w 0x21042eb40ad925a 0x2d5238ec8290f2e 0xc8c3954a15957a 0x23c17980f095f7) (w 0x2c625acc08d015a 0x3c407582d9016a 0x2b42a4808f011a 0x24b45ac894109f6)) (q (w 0x2d6e35d8b209633 0xb640784b5d8dd6 0x1daa5afc08f011a 0x13141e183a707fe) (w 0x1e34414882109d2 0x1c4c43b88790f2e 0x2d644a084fb16be 0x24c04685df015a)))) (q (q (q (w 0x24b424f85970a92 0x22c43098a288ed7 0x1dfc2624a2991d2 0x2cf438d477f89d2) (w 0x10025b0c7670c8a 0x14c45883df0782 0x24c046807511d2 0xe7c1cc840096c7)) (q (w 0x2d96049808d16c6 0xec42748a130989 0x24a2509c49f0796 0x21aa5b2ca1316ca) (w 0x2ca25b3c82b111a 0x6c30d4b69941e 0x15245b24b6b8032 0x1dac49a84f70b2e))) (q (q (w 0x1c0c5b48939125a 0x284c49c4b658152 0x740c883dd0c76 0x1bfc496807511d2) (w 0xf0c5694b699252 0x131431d881f16db 0x127c50983b11272 0xbd44948b69039a)) (q (w 0x1cc474851d05da 0x1bfc496893509ee 0x2dbe2a48b4116d3 0x20a44108a2509d1) (w 0x21dc43c87970f1a 0xb744904a25893e 0x7c5128713050a 0x2dbc4a082890516)))))) (q (q (q (q (q (w 0x23a44588b650dfe 0x2c6405485970a92 0x14d4496893509ee 0x1c403a876b0b8a) (w 0x1cc439c8b1a8153 0x16e42c940a98152 0x14c02780a90b2a 0x2494142831a8153)) (q (w 0x24841a083470646 0x222c563874f0e56 0x21e43cb878d112e 0x13ec5af871310ee) (w 0x2b45ac89451282 0x17242ef85730a6e 0x1c405489490b8e 0x24b42cb854900ea))) (q (q (w 0xd1c53f89248153 0x19da056c2850e9e 0x298c26345df8c22 0x228452d84c48e63) (w 0x1dae43e87e68e73 0x1dcc37547e7913a 0x1b9a512c0930122 0x24c04886eb0e66)) (q (w 0x2c663a586a114c7 0x1dcc5acc6411281 0x298c35986ed1272 0x2d7e34880930122) (w 0x2c825b2c6710641 0xdcc2eb4b6f963a 0x2dce536884296e3 0x14ca5bac5d70e56)))) (q (q (q (w 0x14ce049808d0c9a 0x1d2a5bbc4d109aa 0x1a843938b79959e 0x1bb4375868116f7) (w 0x2dfe567872a96fb 0x3ca5c0c9fb0d3d 0x193c48e4b83818e 0xc9c5438924970b)) (q (w 0x22245c3c72b0646 0xdbc56388970f2e 0x24844a4807300e2 0x24c0488b7c8f2f) (w 0x171c2b785c896fb 0x2e26054807500e2 0x1c42bc85830b89 0x2c2a5c5c0a900ea))) (q (q (w 0x24c04886eb0d6a 0x2e3e5c48b8b171b 0xb4438180d51701 0x14445886e7050a) (w 0x24c04888e900a6 0x134426c80f29703 0x23c04682e51702 0x2a425887550eb2)) (q (w 0x178403880750b8a 0x2a65c58b89171e 0x21e43c6888b170d 0x2a449082dd0e26) (w 0x17144a084ff0a6e 0x17843ac876d126a 0x152403a8071171e 0x2a65c589451712))))) (q (q (q (q (w 0x23417985151705 0x2d6c3b244d1811e 0x13663b689410152 0x10944fe83170a8d) (w 0x28bc3314b5b8e02 0x6c08a8b46945f 0x19d457d831e9703 0x22c44fd81150a8e)) (q (w 0x2514054854911d2 0x1e3444586ff0962 0x2c3449e49fb90f2 0x21e43c6888b13f6) (w 0x13c02985950a92 0x13fc389478d928a 0x250416e878d13f7 0x24843ab80a91456))) (q (q (w 0x136649a84d906ba 0x13643c6c2870e05 0x14c02785950962 0x1dc42c844d98ee2) (w 0x1366029804f09b2 0x24e2423c849108d 0x2c7449c4b878c8e 0x2a742eb4b898c8e)) (q (w 0x2e2e5c48928953b 0x2d76049809116b9 0x17525c7c6431271 0x210427483eb87d6) (w 0x225c43e8899105a 0x129c2cc8b19113a 0x144c494854909ea 0x2c645c489489633)))) (q (q (q (w 0x144c28a89291282 0x14c49a858f0b22 0x2bc258cc931009e 0x164a578c6eb0c8e) (w 0x13c0298b898a1e 0x14645c54b919632 0x2c6402780531712 0x13141f384e89713)) (q (w 0x24821f3c823105a 0x3d41a082dd015a 0x20dc44e852b0e9e 0x24a425383e710fa) (w 0x2e442c1892d0a32 0x2c6427a89310a92 0x1bd2056cb891292 0x3fc20982fb0cbe))) (q (q (w 0x2d54262811f0862 0x160c5be894485f7 0x1f0440782fb125a 0x27403787a7110e) (w 0x93c2358157071a 0x1d2c3a784e909da 0x227441485290a56 0x2264410883510d6)) (q (w 0x21ec43b888d10fa 0x2524056871310f2 0x239404285491712 0x24c425385eb09ea) (w 0x1ea403740ad9632 0xaec50f82b885f7 0x16ac5ae894887cf 0x24c458c85eb015a)))))))) (q (q (q (q (q (q (q (w 0x6400e84ba815b 0x1aec5b089388977 0x289232fc7050eba 0x197c4a485ab16a6) (w 0x131440f8899112e 0x24b42c989290762 0x2b44a0850d0a2e 0x13c0298549094e)) (q (w 0x17ac27a89310152 0xd1c3a640ad9632 0x1e9e3bb85f88cbf 0x1d323d4cad70989) (w 0x6f431b47c18d42 0x1b9c359893c9043 0x24c04886810d06 0x13cc06580ea9053))) (q (q (w 0x1c9c447887d105a 0x25242d584a71052 0x24e420287710786 0x193432084d71252) (w 0x251404685490a66 0x14c2c885f91262 0x24c056808f009e 0x17e43bc89410152)) (q (w 0x23c02780530b22 0x21ee0548093015a 0x1b4c53148978ee6 0x1bb403980750d22) (w 0x1c6250fc0930122 0x2b443d870b112e 0x101c1dc83de912f 0x2344748075080a)))) (q (q (q (w 0x2c844a04ad78126 0x2c525a9c8971633 0x21f441684e90786 0x1a844a4874b113a) (w 0x24c0468a63163a 0x16642538b53015a 0x160c49a84ff1262 0x21ee44b894110f6)) (q (w 0x1da444bc6bb0eb9 0x163c3d38592962b 0x13c02980ad10f6 0x2b60548093011e) (w 0x1e9e45888e91491 0x13c057c0af022d 0xd34490487b80e2 0x6c0558b469493))) (q (q (w 0x2d4e3178a62963b 0x24723f4c8010fd1 0x19d42a34b5d8c8a 0xdf454982ba9713) (w 0x1b4e36986e69717 0x14c51486111639 0x190c4944b1d80ea 0x1d2c1e18ac09723)) (q (w 0x298c350849f09ea 0x24d42d08579125a 0x24725c9c0ad0ae6 0xf045c9886313be) (w 0x2da438184b71412 0x2ca438d89490b42 0x15cc2bc89350ee6 0x22c447480530a92))))) (q (q (q (q (w 0x213a504c715015a 0x2824585484f90fa 0x17ac28a859496d3 0x2824027805316d2) (w 0x18c40f6891c9413 0x2bbc37387170ca2 0x24404685111252 0x14c028869f0126)) (q (w 0x16542f58b0a95df 0x14c504804f15de 0x23438b80e895df 0x218c59e4b69811e) (w 0xf045b4871b16a6 0x184c0718aef0af2 0x1c5450486fd163a 0x2b405488b100a6))) (q (q (w 0x28263b987188e2b 0x1c1c2ca4aef8e0a 0x14c2fc8719163b 0x2a4049808f009e) (w 0x2d4e1468702967b 0x2cf43bc84d10b29 0x1c54027805315de 0x2bbe362875c8e2b)) (q (w 0x208a59ec7790dd5 0x1acc59e4b6990fa 0x2cf638a80930122 0x1d9426c82c306cd) (w 0x1cc03886c50eba 0x165425887030152 0x18440278053167a 0x28d25c9c0ad0e2a)))) (q (q (q (w 0x10942a3887b062e 0x1acc31a4b958c22 0x23a403a83dd172f 0x16843cb4b998c22) (w 0x144438f8b931292 0x280c3d3887b1732 0x16542588703172a 0x23a40298549128a)) (q (w 0x2b4054804f1162 0x2cf449a87150c22 0x22c44748b228f2f 0x1c545af87968f4f) (w 0x1c543828b1c8e2b 0x1c560278053167a 0x1e5e2fc85171721 0x16543bc8093011e))) (q (q (w 0x13c02987050e0e 0x21ee38a89390152 0x14c2ca87790f2d 0x2a4049808f009e) (w 0x24a23cbc7151272 0x152453b4a0395ae 0x24e43218a0295af 0x1b4e34f86d29407)) (q (w 0x14543cb87151405 0x1c5450f47978f2e 0x24e45b087970ee6 0x1c563cb887b0e2a) (w 0x1eea3cbc35d05ad 0x1bc06887ab10c2 0x280e38a8b5890f7 0x1dfa50fcb151291)))))) (q (q (q (q (q (w 0x227443e8823105a 0x252435085a10e96 0x19344948b1514c6 0x24b424f8a031272) (w 0x15cc2bc8935139e 0x2a4049808d0a92 0x1dfe38a8941015a 0x25143a3877b16f9)) (q (w 0x1c542a485cb0b42 0x1464299482d8efe 0x21f441184c5074e 0x24a44148727111e) (w 0x24b424f84fb0c9a 0x152441689350ade 0x251438a8941015a 0x1362411c9390efe))) (q (q (w 0x16540e1836716ee 0x1d9430887710c6e 0x247435d8b290dd6 0x1c402780530c9e) (w 0x2a4049809100e6 0x25243bf87151282 0x138a26cc9391046 0x13a2411c02b005e)) (q (w 0x2a5a416c6f516ce 0x10a2501c02b027e 0x22143d24a63872a 0x17fc30089ba8f4b) (w 0x150c1d08428963b 0x24440414b238a82 0x2d7e3828b56967b 0x29625b0c3650ec1)))) (q (q (q (w 0x138252cc5030942 0x1c625b3c02b005e 0x1b0c3754b778eda 0xd7c3af4b7d84e2) (w 0x2a6a5c9c6c31723 0xf8c2ea4a9b807a 0x21ac37a43e587ca 0x2e561a182b890d7)) (q (w 0x2e6e16d8b9984f2 0x25fa5cec44f0935 0x13dc4124b9f864e 0x2e8e0b6836c9743) (w 0x2e962c3858900c1 0x2e9e2c6858b00c1 0x1d3a5a7c615169d 0x2eae1ab8ba98b6a))) (q (q (w 0x159439581270bad 0xda25d6c88f108a 0xb5a1b4c36b00fa 0xd4c181436b8392) (w 0x70c1674baf84f2 0x2ece34086789763 0xc8418c81351401 0x2ede320899a976b)) (q (w 0x261a5dcc4a7132d 0x84c18c4bbb8c8e 0x12244f9806e977b 0x2efe351874a93e7) (w 0x222e446888b0e51 0x1c9a5e0c041080d 0x14740784bc38a9e 0x85c18c4bc58082))))) (q (q (q (q (w 0x6440c78318978f 0x2f2e02080e89793 0x201a5e6c51d0e41 0x2acc18c480790ea) (w 0x1e063c0800a9567 0x1cac5e7ca6d1055 0x2f4e2a7899697a3 0x16ac5eac4a709d1)) (q (w 0x13441f87a097af 0x20fe2d3874e8f43 0x93415c4bd986ae 0x8bc10b424d849e) (w 0x2f7620b867697b7 0x1cfa3d2c7a500dd 0x82c18c4bdf8e1a 0x1a4c34a806097c3))) (q (q (w 0x2f960b3831a97c7 0x7b2445c88b10f1 0x19344c34be78082 0x216e446885a97d3) (w 0x2c7a5f5c5ab132d 0x1040794bed94be 0x2fc628e871e97df 0x223c5f9ca910e25)) (q (w 0x222e445871297eb 0x101242ec86710b9 0x184431f4bf78082 0x1844363867697f3) (w 0x146c3904bfb8846 0x2ffe1468bb097fb 0x298a583c02f160d 0xb40d44a63888a)))) (q (q (q (w 0xefe01783be8353 0x73a1e0c02f0781 0xf40e841cf807a 0x606047818083a3) (w 0x73206dc03b01b5 0xfc51641cd807a 0x28e610d8a38945b 0x126a13ac09104e9)) (q (w 0xe4021449b8126 0xf7601f83dc8087 0x2bd21efc03f07bd 0x24c5ce4af5805e) (w 0x2de01180b6973b 0x277a244c08b0911 0x9c1da49df8c2a 0xf4e01b83d2876b))) (q (q (w 0x3420dbc035036d 0x940d040d18066 0x5de04381768343 0x28d2136c08904d9) (w 0x185457c4a358c22 0x30063848b5695f3 0x2f1253fc28714fd 0xa3c1b54bc585ea)) (q (w 0x300e17a8bcc86d7 0x2c1254ac6071529 0x12e45c04b05851e 0x276e4ed89b49703) (w 0x28da4f4c03513d1 0x1e140054a378c32 0x1e1e3c3800a8f0b 0x132005c7890015))))))) (q (q (q (q (q (q (w 0x1e7402647898f3e 0x1363d1804c8f3b 0x89a037c7ab00dd 0x1f7c14142278fb2) (w 0xa0e3f082828f3f 0xe423d1c8050721 0x21bc37a43919006 0x1f6643486f48f57)) (q (w 0x1bd23efc86d0de9 0x21cc37a47e190e2 0x89e43382268deb 0x20e2401c8491061) (w 0x20043f948059092 0x200644c88328fe7 0x1fba3ecc8990fb1 0x223441a47ef911a))) (q (q (w 0xe4644683909063 0x1e8a419c88d10d5 0x21f43ef47a390fa 0x1ee644287b88fbf) (w 0x1f423e7c8850f9d 0x221c40747d1910a 0x1ece43a87b2901f 0x1e123e6c8750f99)) (q (w 0x21d43cf478590ea 0x204e43088128f3f 0x1e223c3c8610f0d 0x2184037478990c2) (w 0x1ede3fb87b680df 0x2a3dec7f70f79 0x1fdc026400b8fee 0xee01d801e809b)))) (q (q (q (w 0x7a03dc07b003d 0xc400f47f7914e 0xe601c801e8063 0x7a01ec03d003d) (w 0x1dc00f403f807e 0x1e603c801e80ef 0x7a41ac8e7003d 0x240400f483991d2)) (q (w 0x218647a801e9093 0x7a433c8ed003d 0x23e400f48699212 0x21b6486801e90d7) (w 0x7a437c919003d 0x241400f48719222 0x21d648a801e90e7 0x7a43ec8f1003d))) (q (q (w 0x4c041401f91fa 0x5600a80828027 0x20a00bc0170105 0xa402140839156) (w 0x1fde01087f68087 0xe2018c8a90061 0x22bc41a40398052 0x20e64588838906b)) (q (w 0x2122041c8b10105 0x22f443048499192 0x219e45a886690c3 0x21aa434c8d110d1) (w 0x2354436486b9182 0x21be470886e90db 0x21ca438c8d910e1 0x237443a4873919a))))) (q (q (q (q (w 0x21f645c887c90eb 0x284a00fc8c5003d 0x2a4c1bd488589f2 0xd0c16d81b10572) (w 0x8bc33f488784f2 0x10941d2488d8cee 0xd0c16d837a874b 0xa9c11b81a89133)) (q (w 0x22ae06088a78552 0x14d42bd888d00c1 0xfc01e863e9163 0xb401582ac9193) (w 0x6414588aa91bb 0x153c43948ab8e1e 0x13fc43948e79092 0x23b606380ec91d3))) (q (q (w 0x22c2478c2290cf1 0x286a458c0a90aee 0x23402148f58516 0x23e630986348087) (w 0x1c0a47ec16b01b5 0x171a480c4b30c2e 0x1c0a482c07b00ee 0xaa2484c6190512)) (q (w 0x171a486c02d0056 0xd4c3a7491180fa 0x24665638960922b 0x45a509c3271661) (w 0x1a0c4e34a1b82ce 0x301e1a3874e980b 0x11ec1ef49199232 0x1542c888229813)))) (q (q (q (w 0x223410a4c0b80b2 0x20423b8c0d8cfe 0x30465f18676981f 0x304e1098be30cf1) (w 0x257a60ac1c70c7d 0x59c08c4c178c9e 0x306e341896c9833 0x21b45718a6f1661)) (q (w 0x1b9a60ec87110fa 0x13fc4aa4c1f87f2 0x84c5da4c218c9e 0x308e193837a976b) (w 0x11ec2024c258686 0x153c4d54c2788e6 0x81433d4c29936a 0x30b613c82b89857))) (q (q (w 0x30be4dc8599135d 0x30bc2d085ab1349 0x30c625384ec985f 0x2532619ca8513c9) (w 0x305c4e54c358c9e 0x30e63278952986f 0x131261dc6451379 0x202a61ec55d0766)) (q (w 0xdc23183d30016 0x3106419889a987f 0x226c6034c43922a 0x17fc3028c3e988b) (w 0x89e3438226988f 0x52c04e811d01fd 0x30ce61980fe9893 0x1c62625c64f1355)))))) (q (q (q (q (q (w 0x1ec405b4c4d8a3a 0x255a628c77d189f 0x544244c538c9e 0x24c649880170026) (w 0x315604580870bb5 0x1cf262bc7b30f39 0x20cc6224c598d22 0x316e07e89f8988b)) (q (w 0x89a62ec0cb05a1 0x67c192826b03ee 0x317e37f82d0844f 0x1d2a630c47d07b9) (w 0x181c35188331136 0x31961a982ba98c7 0x27fa633c7b30f85 0xb6c15c4c6984d2))) (q (q (w 0x1e544514c6b84f2 0x13dc27e898698db 0x266427c898a98df 0x2c241804c6f98de) (w 0x21da584c7f1106e 0x211c2ea4b6d96da 0x2b4e569887698e3 0x13125b6cb6d0e25)) (q (w 0x121c2ea4ab19562 0x27fa639c54d090f 0x1e1263ac937120e 0x19444c444af895e) (w 0x128c252877c98ef 0x31ee22d841298f3 0x122263ec7f31145 0x11dc5314c7f902e)))) (q (q (q (w 0x320e4f8873e9903 0x2722642c64f12a1 0xf2643c95d0c9e 0x1f7a644c0170026) (w 0x5cc1be4c8b893e 0x323e24f84ec991b 0x324630c82090cf1 0x1836251860d0fbd)) (q (w 0x1f5608087d503fd 0x1c4a649c4f716a9 0x29cc2ea4c958a0a 0x128c1d584c4992f) (w 0x326607a85408757 0x253a64dc6011385 0xa444374c9d8c9a 0xd0c4b94c9f851e))) (q (q (w 0x328e0c782149943 0x4743d287c702ed 0x329e35189b2994b 0x1e0a654c5a1191d) (w 0xeac3c047838c0a 0xeae3d289e50f32 0x1ab22d2c5a5192d 0x13a2560c5b31582)) (q (w 0x16cc5404c9788d6 0x2b2e56588889503 0x1e62655c7bf0f31 0x5342eb4cad8d1e) (w 0x32c6327890e995f 0x32ce255809d09d9 0x26f265ac64f127d 0x12ac2764cb78d46))))) (q (q (q (q (w 0x158c2434cb9812e 0x32ee00a8870890f 0x20f265ec01510cd 0x4022b5c56b0f12) (w 0x2a41ec151013a 0x104c40a804d11c6 0x32fe09e80f291c7 0x126a5e9c55f17a5)) (q (w 0x1a3c3944cc18886 0x319613c8c649987 0xca4394821d0601 0xca60f88678843b) (w 0x331644187950701 0x331e440884718a9 0x26fa664c64f12a9 0x1fbc3fd4ccb8c92))) (q (q (w 0x333e09984e2999b 0x19da663ccc70e25 0x72c31b4cd18812 0x33560b3854499a7) (w 0x1c0a66bc64f12b9 0xa443814cd98c32 0x20f41814cdb8972 0x335666a853e99bb)) (q (w 0x337e28a870714d1 0x2fc2670c8011081 0x127c2744ce385da 0x1c1c28a871e99cb) (w 0x12a625484e899cf 0x175a674ca6d0fc9 0x12a2096c175025a 0x128426243c7878e)))) (q (q (q (w 0xe5422283be99d7 0x2eb4243879899db 0x13440e4cef908a 0x33ce303883299e3) (w 0x33d601b803309dd 0x33de04780930bf1 0x17ea67cc6010fb1 0x33dc04780930152)) (q (w 0x33de27c84ec8153 0x33ee1cd847507b9 0x137a67ec7830fb1 0x279267fc4b10ade) (w 0x127c4a84cfd99fa 0x1c143ba87189a03 0x296c3f04d038a36 0x34163f9889494b7))) (q (q (w 0x341e44488010a51 0x34260aa824913c9 0x323a685cb390e25 0x15bc4d64d0d89f6) (w 0x12842954d0f8b06 0x344e2d7874a9a23 0x3456015802f09c9 0x1ab268bc6b30c6d)) (q (w 0x5c01d45af8b5e 0x1bfc6064d19802a 0xaec12582bc981b 0x184c30a886c8497) (w 0x347617382ce9a37 0x1825cbc611172d 0x15042a38143088e 0x4c4394d1f8df2))))))))) (q (q (q (q (q (q (q (q (w 0xed2690c935002a 0x6140fe43b58862 0x8b41904245848a 0x4dc18f4d238636) (w 0x349e322895e9a4b 0x1512694c39307bd 0x1fa437a4d2b821a 0x182697c2bb1a5b)) (q (w 0x279a698c33b067a 0x1a7a699c3cf07a2 0x1cba69ac05d00b6 0x246269bc68f0656) (w 0x57c0744d398b42 0x5840c04d3b82d2 0x2d0269fc0e91a7b 0xa1c4304b418df6))) (q (q (w 0x2d0614b8b409a83 0x147417a8ae910cd 0x3c00680eb01d2 0x350e01580290022) (w 0x1bec3b38b410e81 0x351623b85449683 0x15026a3c1710bad 0x1c040c0815b1a7a)) (q (w 0x175c2a588489a93 0x32c07481711a92 0x228455f8847191e 0xa1c1798919113a) (w 0xa4008800f001a 0x13dc2d080550056 0x1bec3808823118a 0xa145a088e1119a)))) (q (q (q (w 0x35263ec88889683 0x350a6a5ca771a81 0x38638c80e101ce 0x39e1d983ad13f1) (w 0xa1c179833f11b9 0x2d0437d805700aa 0x350e53687269683 0x1c042ca851516cd)) (q (w 0x15402c87230df6 0x97c31b4b419682 0x38637d80e09a9b 0x3826a7c28510f9) (w 0x445a088750ee6 0x19da070c00d001e 0x1bec5994d518d22 0x3c0088b4110ea))) (q (q (w 0x602070c0e1001a 0x2d0607980ef02ba 0x2b1a6a9c51b0e31 0x1de40704d558b56) (w 0x38437d851b0e32 0x18ec35f81cc81c3 0x3a26abc6ff0c6a 0x1b04041816102d6)) (q (w 0x23843af87610d86 0xac014834106a6 0xa1445c8287117a 0x3a42f28d3c9ab3) (w 0xa400688fd01de 0x179614280550056 0x1b0c3608d3b0105 0xa42f287610eba))))) (q (q (q (q (w 0x190443445e58056 0x219a6adc6bb1a77 0x6ac13381e503ae 0x1dac3ca8c2d06f6) (w 0xb7448c889d1146 0x22e445e8029005a 0x3c00680e110e2 0x166c46641e58022)) (q (w 0x138c2bc85831092 0xac008800f001a 0x357638086fb005e 0xeac54285531079) (w 0x47410d89e50f36 0x5541248185013a 0x30b415d837d06f6 0x2ebc180874d1512))) (q (q (w 0x1fbc52789f70f2a 0x21e443b888314ae 0x22bc45480210e26 0x38443882dd04ee) (w 0x476008800f001a 0x3bc0b880cb1715 0x231408e84f501e6 0xcfc0f282dd1aba)) (q (w 0xc8c6ac85e511c2 0xa1446e88bd1172 0x1540158029050e 0x21c413b86fb00ae) (w 0x44007800d01c2 0x7962de8a22823b 0x5b41d5c1670639 0x237627d87128bcb)))) (q (q (q (w 0x23025c5c499080d 0x1c4c4384d598c9a 0x44007800d01c2 0x20cc30f84c49abf) (w 0x193c433461f94ae 0x29b430f87269ac3 0x230628388c09ac7 0x13d42708407118a)) (q (w 0x1bec017802b0052 0x3407088710e02 0x21c26b2c011001e 0x3c00680e11ab6) (w 0x22cc45c4d5b8022 0x293c32f8861051a 0x356c47086a110ee 0x356e008800f001a))) (q (q (w 0x141443584991199 0x359427088c50c9a 0x356c6b3cd5f09ea 0x1c0437d802f0056) (w 0x3c00680e110e2 0x356e08e82d90022 0x359a6b4c4fb1189 0x1c0437d802f0056)) (q (w 0x3c00680e110e2 0x359e08e82d90022 0x22e46b5c34d0571 0x22d431b8aa90356) (w 0x1bfc320864f11a2 0x34070887104ee 0x21dc4fb8011001e 0x47416c8d5b1ace)))))) (q (q (q (q (q (w 0x19fc67c88d49adb 0x2124213825b094e 0x340f285b90106 0x1bfc008800f00b2) (w 0x1d7c3ae816d04ee 0x35be6ad8d6d11c2 0x212400f857909c5 0x3c00684a7093e)) (q (w 0x1bec017802b0022 0x6cc6994d718e02 0xf0c31f8869036a 0x35bc4748d7109d2) (w 0x22a401080cd019e 0x38443886ff115e 0x165c008800f001a 0x6ac15d8ab90eba))) (q (q (w 0xd0413b89f70572 0x1d7c16188b905b2 0x4746ad8d6d11c2 0x129c6b188c49adf) (w 0x1bec4248c0b11ce 0x4443a82770e02 0x3072605c00d001e 0x22f4193888b1766)) (q (w 0x17040418b9304b6 0x21c437f88e91816 0x1d740b682d901c2 0x4746ad875f0586) (w 0x4443b8d6f10ea 0x238443c800d001e 0x180446a411d9ada 0x129c12d867f1066)))) (q (q (q (w 0x16f44248083084e 0x3443c811d0b72 0x1bfc008800f00b2 0x1d7c3ae816d04ee) (w 0x359c6ad8d6d11c2 0x1da46a58874823b 0x474006800f0022 0x157c411801e8587)) (q (w 0x44007800d0a92 0x22f638086fb1047 0xb0a46ac2110cf1 0x443b48875117a) (w 0x1dc4466800d001e 0x138400f42c3823a 0x357c64a84f5117b 0x1c0437d802f0056))) (q (q (w 0x22e416e8771119a 0x384438811d050a 0x2ece008800f001a 0x2ecc43c8a6d0585) (w 0x13d428288bc8587 0x1c0437d802f0056 0x3c00680e110e2 0x9343a648bd8022)) (q (w 0x172c3bd4bb386aa 0x1c8c161811d01c2 0x21c416e8d4e9817 0x44007800d01c2) (w 0x231424c88c09a97 0x1c4c27a84e11aca 0x1c0437d802f0056 0x3c00680e110e2))))) (q (q (q (q (w 0x302c4668d4b0022 0xd1c14688609183 0x34563874f10fa 0xb0c4708011001e) (w 0x353e4608877149e 0x4a42b3879b1a11 0x2a24181830106fa 0xc9c32f8a77043a)) (q (w 0x22bc4548021068e 0x3c00682771a82 0x352c16188e10022 0x293c43c87ef14da) (w 0x2304441879510ee 0x17ac27148c19a9e 0x2334460801f16ce 0x44007800d1816))) (q (q (w 0x1c0437d802f0056 0xa1448c45eb823a 0xb0c4708d5d050e 0x352c3898877149e) (w 0x21d43bb88cd117a 0x384438811d0bd6 0x2306008800f001a 0x1d34544824d13c9)) (q (w 0x22a4010878117b2 0x27dc5278277115e 0x22f46a5871310ee 0x3844388777119a) (w 0x21d414288b9069a 0x3400780110bd6 0x93616188e1023a 0x9dc25186030fb1)))) (q (q (q (w 0x22f46a5871310ee 0x17ac43a8777119a 0x340708871023a 0x23044628011001e) (w 0x7a436c86369183 0x6b40d988b511a2 0x6ac37f8029005a 0x21dc4fb82770572)) (q (w 0x1ddc46688bd0e26 0xd346a580e110e2 0x17ac43a82851172 0x474006800f0022) (w 0x9325b3c2c311c2 0xaec4608b67019a 0x27dc14288b9069a 0x22f46a5871310ee))) (q (q (w 0x17ac43a8777119a 0x9dc08e82c311c2 0x3c00680e110e2 0x7a445a40e18022) (w 0x4bc0958b54823b 0x4a40928b5483d3 0x2092092c1e906fa 0xdea0f4c4370872)) (q (w 0x2d52126c381024e 0x1f6443b42c389f6 0x151c33983208873 0x33c27645eb8226) (w 0x23062d18cae917b 0x32525b3cafb0635 0xe242084c0b94de 0x3426341888a995f))))))) (q (q (q (q (q (q (w 0x157c41184b1003d 0x208e008800f001a 0x350668a86f909b9 0xbc0148b8b15d1) (w 0x1fd63c487f495d3 0x14ac1a080f50635 0x138a6a5c59b0e9e 0x2ce42774d4f8962)) (q (w 0x26407f4d5b8e26 0xaec0ac874e9abb 0x1aa43d2435786ae 0x345425885909abf) (w 0xbc015805909c2 0x974190405980aa 0x239a68acc190106 0x44007800d1046))) (q (q (w 0x29bc5714823919a 0x35961d6878491cf 0x3506017802b1a81 0x2e2a0aec15d01b5) (w 0x2e2e435802f0052 0x97404186cb042d 0x35b60b880ea9acf 0xf262d983c909d1)) (q (w 0x2a3e3898a8f06f9 0xa401681d70239 0xc7a08ec2670356 0x16e460c41d7842e) (w 0xd0c43087610636 0x44007800d0682 0x306645c80e100aa 0x35be108835f0641)))) (q (q (q (w 0x16f42df85b91a29 0xd0c3b0875f10c2 0x44007800d0682 0x15645c80e100aa) (w 0x21c268ac26306dd 0x141c3894d718c82 0x47608e83809ae7 0x218418c8d670ec9)) (q (w 0x3c00683410686 0x22e407080570022 0x35d63b487609acf 0x34ba6bbc2110641) (w 0x1ad410b4d2f8686 0x35ee0e0863c9af3 0x21dc6beca4f1591 0x360644187129aff))) (q (q (w 0x1dac6c1c89d1591 0x361e3848a3a9b0b 0x36262508555098d 0x32c01580291ad9) (w 0x22e415d82b9023a 0xecc62b80b6823b 0x35b617982a898af 0x363646c8d8b8e12)) (q (w 0x362a6c7c5550e55 0x362e070802b005a 0xb415482ef1ac1 0xac008800f001a) (w 0x35a43894d9181c2 0x362c4388d910e1e 0x3408e87fd1522 0x233208ec011001e))))) (q (q (q (q (w 0x231428285071716 0x3c006870f0e26 0xbbc45a4b8b8022 0xb45c582a90c9e) (w 0x36346b4c0e10056 0x4743f488831b1b 0x476070802b005a 0xb74486870911b1)) (q (w 0x243645c80e105b2 0x154470411d823a 0x1dc408e88b9069a 0x22e408e834d11c2) (w 0x364e24f8d629b23 0x141438688750abe 0x3644466870f118a 0x21c44868d6910f2))) (q (q (w 0x44007800d0e12 0x35a417988d89b2b 0x24346cbc88f1522 0x384015802d0552) (w 0x21d44118afb1b2a 0x36446ca82ab066a 0xb408e834310c2 0xac008800f001a)) (q (w 0x131208ec8b901c2 0x295c3c28d91875a 0x141434688790f3a 0xaac38488711716) (w 0x1c9c191832d0656 0x84006802d0e56 0x22a40158011001e 0x1bcc48680e1115e)))) (q (q (q (w 0x22e408e827b04fa 0x223c5488d8c9b2b 0x384015802d1b2a 0x361c46c4d8d921a) (w 0x361e4478a911ad2 0x20a6ccc8cd121a 0x1d7c3ae83610b7a 0x21b43b88b930d6a)) (q (w 0x23346cc87270d06 0x47413c88611b1a 0x34008800f1172 0xc8c6c3872a8107) (w 0x7c38780590556 0x3401687230106 0x3840158011001e 0xcd41554059921a))) (q (q (w 0xac016870d0107 0x1dc42fa4d8781c2 0x17d6486837d02e2 0xeb4312864f0341) (w 0x1c943ce87cd0f0a 0x21343ca85f50656 0x2e2c6b388791106 0x1c242a088710226)) (q (w 0x8401682ab0df2 0x38445788a90056 0x9ec13e86f1121a 0x21242dc85670ad2) (w 0x23142af88cd0aaa 0x21d402c85491a82 0x47413c88611b0e 0x3400780111172)))))) (q (q (q (q (q (w 0x17d62dc85f49717 0x1523b7c76f1519 0x220c3ca85f50ee2 0xc8c3b788711ad2) (w 0x155446688491716 0x15246a088c50abe 0x361c43a890d00b2 0x22e408e827910c2)) (q (w 0x156006800f0022 0x90c0a7822113fd 0x2a243a7837d06f6 0x293c3ca87290e9a) (w 0x21e443b888314da 0x22bc45480211ad2 0x154470834d121a 0x350446285670ad2))) (q (q (w 0x21846c388750a92 0x4445c811d04f2 0x219a02cc00d001e 0x16446c82f115d2) (w 0xaa4006800f0022 0xac01682ab0646 0x28ec46c45f581c2 0x1cac4478a911ad2)) (q (w 0x361c43a890d0bea 0x4408e827910c2 0xc8c45c800d001e 0x384015802d0556) (w 0x10241d683908beb 0xffc29f87850786 0x21ac424879d0932 0x19342a485550ace)))) (q (q (q (w 0x3c010800d0e4e 0x22a401780290022 0x132a017ca6d115e 0x1ecc3c283ad016e) (w 0xbc392868d0f3a 0x22a4010832d0656 0x9f437986f1115e 0x21846c3887504f6)) (q (w 0x3c00888b904f2 0x1caa017ca57001a 0x1d3c2cb802f00b2 0x21e443b8a6d149e) (w 0x1c3c43888c51ad2 0x24342fa86f90e12 0x9e44308d8710ea 0x340078011023a))) (q (q (w 0x22e402a88e1069a 0x157c5378d94805f 0x1c3c43888c51ad2 0x361c43a890d0e12) (w 0x22e408e827910c2 0x2334006800f0022 0x365c3954055805e 0xaa415588230646)) (q (w 0xac016802f00aa 0x361c43a890d01c2 0x22e408e827910c2 0xbe006800f0022) (w 0x1caa02ac5bd0eb9 0x2b8c43c8a6d0abe 0xd0c4308d8710ea 0x362c438802f09ea))))) (q (q (q (q (w 0x22e4008800f001a 0x208c57d4059919a 0x16400f870f0556 0x29b4070802b005a) (w 0x13d443a8ae310f2 0x361c6c58871005e 0x3c45c834310c2 0x1d7c3b8800d0022)) (q (w 0xd3447083410d6a 0x361c43a8c1d1172 0xbc27a834310c2 0x3c0068d8b1172) (w 0x1dc460c40598022 0xc8c45c834d11c2 0x1b0c6bc411d80b2 0x157c2eb85970eca))) (q (q (w 0x211c02b811d119a 0x361c43a8ae31102 0x362c438802f09ea 0x23841a0831906e6) (w 0x22e41a18861069a 0x23140068011001e 0x16419182ab0e1e 0x15e070802b005a)) (q (w 0x23346ac8519005d 0x23146c588710abe 0xaac38688750e1e 0x384015802d0646) (w 0x1c9c006800f0022 0x2434389887914da 0x362c438802f09ea 0xc8c155870d10ea)))) (q (q (q (w 0x44070802b005a 0x122202cc00d001e 0x2da08ec5dd08be 0x127c5aa861f04fa) (w 0x2434389887914ae 0x362c438802f09ea 0x1c9438788c51172 0x164346879d0f66)) (q (w 0x21d419680210656 0xb419182ab0e1a 0x3c00880e10056 0x20ca010c8af001a) (w 0x21c202cc27d094a 0x346c583919ac2 0x7ba1ffc011001e 0xdec13383ff05de))) (q (q (w 0x1c4c44187950042 0x13d44868029005a 0x362c4388057005e 0x86008800f001a) (w 0x1fea017c5490e4d 0x97c0e7405794da 0x5340a7874e87ff 0x1b2c2e08764829f)) (q (w 0x14fc23f867688bf 0x187e24f84ee8beb 0x193c45a81c303d5 0xa4016864111a2) (w 0x1c2415440298042 0xae070802b005a 0xb621186b70ced 0x386253859909d9)))))))) (q (q (q (q (q (q (q (w 0x1d3a014c02910e1 0xd444ff48238b56 0x22be0b88bca9153 0xa245ac5ab09d9) (w 0x3c00680110056 0xae24184008053 0x22d245cc6a30e99 0x16cc35648b5894e)) (q (w 0x129c2cc84e88d5b 0x19da466c3cb118b 0x1da43af48d18d66 0x2386362875e91b3) (w 0x235630886c911a9 0xa417682e90721 0x84008800f001a 0x3e3bc8720801b))) (q (q (w 0x460cf819d13f1 0x13b2010c1710bed 0x1002014c4ef08d2 0x1acc31c419d8932) (w 0x190443483918c22 0x11a6006803d007e 0x6a231cc5a10ba9 0x243615382ab05e2)) (q (w 0x2e9a574c22b0429 0x345a18b3f0676 0x30663bb873c9717 0x2fca60ec6fb0b06) (w 0x21c444e84ff05ba 0x2c042cd87731232 0x2e2c19d887d10de 0x21cc37d8287050a)))) (q (q (q (w 0x212441c8ba7183a 0x34ea5c5c00d0af2 0xa6414b81eb1aae 0xf401f8039050a) (w 0x4d408b4297801a 0x1dcc14b88708533 0x1bec5c5873d0e8a 0x2e2e2228426852f)) (q (w 0x2bfa5f9c51301d5 0x2bfe00682971072 0xa5a60ec5ab0e95 0x4fc3a084050db6) (w 0xefc26f803f0072 0x1bec57f84db08a6 0x2a5c00682970e02 0xa5e00682971072))) (q (q (w 0x21aa57fc453077d 0x1bfc31d88690c86 0x34ee006803d007e 0x21a469d85111ae1) (w 0xf401f82970c76 0xc7214bc00d0dfe 0x281269dc143026e 0x344f84a05801a)) (q (w 0x28060068a0093e3 0x281a030c00d00c1 0x3454b4a07801a 0x2bde0068af6952f) (w 0x2f8a580c00d1601 0x345d24be3801a 0x2e9e0068ba6974b 0xfa464c00d1191))))) (q (q (q (q (w 0x3401e403f801a 0x1ee006807a807b 0x1da01dc00d0075 0x344584077801a) (w 0x30460068c109163 0x1e2482c00d1209 0x345da4079801a 0x304e0068c12976b)) (q (w 0x320a644c00d1911 0x3468c4c83801a 0x34c60068d309a33 0xe0a006c00d1a3d) (w 0xe1c2544d1f8646 0x5d42b085d6870f 0x104c40987c48953 0x12c46a28b028ac3))) (q (q (w 0x16413d87849027 0xf5c0e4803e9a83 0xa9a6a2c6370c6a 0xa8a6abc0c70e1e) (w 0x18d2151c2ad0df6 0x23241438c0d0736 0xab614586110512 0x2a240a7824313c9)) (q (w 0x17441be4c0d8e9a 0x225454887950e26 0x173454745d1911e 0x17362e8872b0b9e) (w 0x199418287f310bd 0x1746300868703ee 0x54009801710f9 0x49c4ff485f9242)))) (q (q (q (w 0x121c2ea85d7090a 0x12160e08636824f 0x121e24c850b0be1 0x1d0439e8339152d) (w 0x54c0918c329ab3 0x1cfa091c5310a52 0x16245d28a97066e 0x9fc4194c339ab2)) (q (w 0x1f143c2878301fe 0x93c03782fb13ca 0x119c0a98099023e 0x20c42948d110e9e) (w 0x54e1438d5680df 0x182257c4ad095d 0x21f23c1c4550286 0x22826b0c4b9096e))) (q (q (w 0x35a66888d67900a 0x35c6149829510f9 0x1d2c274846b07a5 0xccc030446b8b42) (w 0x84c33e4d798662 0x226466683009b0f 0xb4244cc34304f2 0xc621ffc2d307fe)) (q (w 0x362e19a8ccd850e 0x25826c6c2eb0e35 0x34a42034d95864e 0x31c26f4d29880a) (w 0xb645c14d978e1e 0x24d25c1c08f011a 0x23c2cb85a10be6 0x35145244d998126)))))) (q (q (q (q (q (w 0x23407580bd1452 0x1d2c3a786a1011e 0x293c55c84f10196 0xf045c1871310ee) (w 0x101420383c30726 0x24e4049808d00a6 0x2c5c32084d91b32 0x3c405180da9493)) (q (w 0x1e1c1414b1781e6 0x23417780f08507 0xba40f64b83811e 0x3516048808d0386) (w 0x23f4051870f19fd 0x172448e8b831a8a 0x24d426c85f30c9e 0x292427d84ff125a))) (q (q (w 0x1d43a386411272 0x2926049808f00e2 0x23c0468071162d 0x13625c1c2af05de) (w 0x2e0c5c244d98c4e 0x129c62088229707 0x310635d8a24970b 0xefa67fc39915fd)) (q (w 0x1bdc38c4d9b8732 0x367e08a85449b3b 0xf02588c6fd1621 0x2dec3734da18732) (w 0x184449e869f165e 0x24c048805100a6 0x157c6cc8b8f128a 0x25144a489351252)))) (q (q (q (w 0x1dcc3b68779080e 0x23402984bd1b42 0x2cbe6ce87150126 0x1b4a5bdc05706f9) (w 0x1d405e88390c32 0x24c048807300a2 0x36743b6877309be 0x2cbc49684db0732)) (q (w 0x1bdc02986fd0e2a 0xe6405e8a288733 0x1c54597892d09be 0x10021ccc6fd0dee) (w 0x2c9a1cfcb63073e 0x2440288053144a 0x1c5c0f646d38126 0x18bc431891d1802))) (q (q (w 0x23430886d30c62 0x24a2318c3990122 0x18c449c8643073e 0x24c04680531b42) (w 0x190c3188938873f 0xe7c28889291b36 0x12221ccc39900a6 0x33c4244439f9032)) (q (w 0x1b4e3088b288c63 0x14402986110d3d 0x25043088b208e2f 0x195c3a548638732) (w 0x18bc49c4a258a52 0x23432086e7080a 0xe644a080930122 0x2c661cc8b18964f))))) (q (q (q (q (w 0x10046d0850b0ef5 0x1c5c58586e70c5e 0x24a449c86110da6 0x234029864d0c82) (w 0xe644a080930122 0x1ecc05b46d38e46 0x2cbe31084c49617 0x25040298da10a65)) (q (w 0x2d8e36984bd0732 0x190449c8717164d 0x2d8c49684db1b36 0x1c8c37e86f700a6) (w 0x1b4e36983991282 0x2d6238bc115063d 0x136458c4b278732 0x218c07144d98da6))) (q (q (w 0x1dfc37e84e309b6 0x1b4e37b84d9128a 0x366a431cb6f1291 0x1b4e02986d30a26) (w 0x13644a28a4910c5 0x1b4e36983991282 0x2482431c22106f5 0xb6416e80e901aa)) (q (w 0xe644a0808f011a 0x28a659389391452 0x23428f849f1691 0x1b4c6d0892d0126) (w 0x1c4c43b8ab900a6 0x18440718a2909ea 0xe644a08b271272 0x18bc3bb86ea9453)))) (q (q (q (w 0x23432689290802 0x13644a280930122 0x1b4c6d083991282 0x18be593893900a6) (w 0x28a42cb8b11143d 0x25143bf862f126a 0x1844309842909b2 0x14c03a8b271272)) (q (w 0x25040298da10a66 0x2b21ccc6d30732 0x1c1439e40ad8ae6 0x1894556884a89b3) (w 0x24449e86230c02 0xec44a486810126 0x2b42fb85970d22 0x24a458d8093011e))) (q (q (w 0x2a4286892d0a2e 0x2b46208b8e815b 0x2b605485171252 0x2b44a08b130151) (w 0x14ce212853e815b 0xdea056c7770159 0xc9c39446238656 0xd3c357874c8c5f)) (q (w 0x239404286ad13ca 0xd3c1a889e48d5b 0x285a369c8e5010a 0x293c540477f8972) (w 0x11b464b4a179572 0x28a625b8702943f 0x28fa540c0cb14f1 0x2bc251fc0930122))))))) (q (q (q (q (q (q (w 0x146449480930122 0x2ab6054851b1282 0x2bc620486810ced 0xafa588cd451239) (w 0x1dc45564b1385ba 0x2ab42da8948955b 0x2c4658889209633 0x13ec3898ae305be)) (q (w 0x22745488b211637 0x2c9e07a8a869643 0x3c449480cb19ed 0x234179870917e2) (w 0x227455f849f011e 0x24c2f985970e9e 0x146c55689490e2a 0x2c843a74b49811e))) (q (q (w 0xd445a489411632 0x20e258ccaad1292 0x14f425b8321031e 0xa1416785c90e06) (w 0xd341a38921124a 0x3cc05d8b490682 0x146c2f982f30e12 0x23403880750e2a)) (q (w 0x25241cc8093011e 0x29244a0453d955a 0x2c8655689490a7a 0xebe2b383af0989) (w 0x220c11087950705 0x2d2619588dd1116 0x191c5accd451271 0xb7c16e891d1242)))) (q (q (q (w 0x1f1c3cc81771692 0x25142e58085115a 0x14f44a08b19015a 0x2c8428c892909ea) (w 0x21e45368cc29693 0x2c6c5c34b638656 0x1464494853d1282 0xb745884b1b9642)) (q (w 0x24e4121838105be 0x1b4c35681770e9a 0x1e243cd87a50f96 0x2144568b4916c6) (w 0x293c58c85cb11ca 0x14f44a08877142e 0x2ab44a480ad128a 0x1e5459084f5093e))) (q (q (w 0x1caa29ecb1b1106 0x14f2356c32d0ad2 0x29b43568a57075e 0x24a424f8b1b10f2) (w 0x251459084f50a32 0x55c27640ad815a 0x142c5a641578e9e 0x2b449680a90a1a)) (q (w 0x1de432689408153 0x1de44a043af8152 0x1b4e094837c8a7b 0x142c5568a491291) (w 0x2b449683af1252 0x294a054c0a90a7a 0x360a056c7070a22 0x38c07443af957e))))) (q (q (q (q (w 0x32c52a82f1172e 0x13dc27484ed0786 0x24d4047808d093e 0x24d2047cabf0152) (w 0x24b2071c0a90b42 0x68c0e884d1011e 0x38c17881ef03da 0x2440468073113a)) (q (w 0x23e490834d0e9a 0x27ea071c8b31241 0xb74071889d1522 0x2a449a808f1282) (w 0x27ec49a408f9242 0x166c56340e38152 0xb746bf80e289a3 0x14f649080a9126a))) (q (q (w 0x2340f7818903d9 0x2b4426848b38122 0x12dc41c49fb8a9e 0x24c451988398972) (w 0x22cc0e882ad13f6 0x1a7c4a282f103da 0x1bac37387730d02 0x23c350853d1282)) (q (w 0x1c4028807500a6 0x24c048808d00e6 0x248405489350732 0xe643d38702811b) (w 0xc5c381408f8e12 0x14fc33f85451436 0xe64027801b084a 0x1c2436a808f0e2a)))) (q (q (q (w 0x191449c404f9072 0x2ef4492408f8d66 0x222229ec323064e 0xa2429e87291afa) (w 0x1a044fd8931009e 0x1cc03a80a9126a 0x24c04886eb00e2 0x1c4039874706de)) (q (w 0x2484046891d011e 0xcac6348380809f 0x2a2409785630b9e 0x1c9c3948bd9158e) (w 0x220c5368a4f0f2a 0x2504071887910ee 0x14c340869f009e 0x23940428051115a))) (q (q (w 0xb6c1a680a9126a 0x2514490808d123a 0x14604786e6809f 0x247402780930122) (w 0x2444284053811a 0x333449240758126 0x198c191832703e2 0x226c536885b0e52)) (q (w 0x24f430080750e9a 0x1d1c038836f00a6 0x2514490834d00e6 0x14449e4053809e) (w 0x251402780530d06 0x23448e80930122 0x227455f8c8e809f 0x24a428e8a0880a3)))))) (q (q (q (q (w 0x23448e87050ca2 0x23448e8b2d009e 0x14e0c481a8809f 0x13dc6544071859e) (w 0x1d61428d1c80e7 0x24a4046c51d14a9 0x24e43228643123a 0xbb43848bf0811f)) (q (w 0x247432889290123 0x23e027808f0f22 0x193c3208b591239 0x13e027808f1282) (w 0xe0a047c21f04d9 0x1c9a049c221044a 0x127c2af84e9179e 0x2dfc3a6421f8b42))) (q (q (w 0x14f63b68a3e8443 0x173e447876b0579 0x1c560278b8d1291 0xbbc28980c717dd) (w 0x1e9e1a18b3a8f23 0xaaa41cc1bb059d 0x315a459c0c70e1e 0x34dc5aa8ba1065a)) (q (w 0x29b4496855f0e5e 0x25443c851314ae 0x11a40718b8309fe 0x24841eb81bd05ba) (w 0x35145948b9715ba 0x24a44a2891d1052 0x19345b7864f1272 0xe6404288ad0c82)))) (w 0x13c4a480a9126a 0x859282 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(5,15089733908562725355524),(6,74054897792156997778620560),(7,136904298922168),(8,1541626550355567458638367574507524),(9,927837191354343568),(10,927837191689978000),(11,927848737300267152),(15,954869784503271508),(16,9445746397716005126177),(20,1540279456575905814),(21,905332389907071057),(22,1062978719844098255),(23,208922041360492),(24,106663500726279),(28,106663500726409),(29,106663500767378),(30,106663836401810),(31,109414427410578),(33,13423149193),(38,15089778950057228369924),(39,1187967),(40,1724930340235681814),(41,94569275646117),(42,1153061708313141455),(43,3121473),(44,1878054926387961875),(48,112161730035856),(55,312071340344536793053234263152011549192619384494931972),(56,57430765657770610801311909),(57,1540300898059329558),(58,136901949841574),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,9335151482422395437204),(66,2031761),(70,16711753897),(71,1369127825113989160),(72,16711753911),(73,1441211807900737568),(86,136903493492905),(87,837767947586076827),(91,151734483853330),(104,1252030385236402194),(109,100066162565266),(112,1540284404982284310),(115,1724175665335251888982071854546948),(142,7140240105511744186182476296159264),(145,3858156880637391879129872562009310750438457350),(146,102770500979814154577051677),(147,263409090149580398795993841135296989075763166640652292),(150,12986944728738331598869),(167,210015244001311),(169,117110606356664),(171,115465033918152339146555423),(174,100066363891858),(187,1297089471455674396),(192,123156108132508),(206,1013420430366113928),(208,1315075283132653602),(212,94569275629730),(219,10847144907794660253730),(230,819750800968704162),(231,1035923583082487970),(232,1035927981531652258),(235,579412764798963876194101248154),(242,140204712927439),(244,1531272257522507853),(270,114859537981652103437107245),(271,38388006945224995661062214),(272,4686036005154961473596),(275,1914088669464338473),(290,1342104577746755623),(293,11437233557518980341782),(294,1441185969377509405),(310,1369121227842879528),(314,97318457409704),(321,163425616602532670644250787844),(331,9335011874682304741522),(332,851282594758877330),(337,103366442385556),(342,1071985919434055854),(345,9187302805307043135638),(353,1531290399934160916),(381,14610172612439680614406),(391,8191345281054270775475),(404,1071986469458690091),(427,115463853326510728799469599),(436,139650796044470),(437,1040435979809480854),(451,1540282755513360451),(456,129208120033446),(463,1765455589385273416),(466,71032730817084561135534275),(469,8228103644170304176287),(471,188574767783991),(474,11953868503369007013954),(479,112163609419970),(480,116561924366530),(483,1540282755513393219),(484,12618144951954024554569),(489,12027736546106405347394),(494,113263121064130),(495,126457663250626),(498,106389051217826614434390085),(499,421967250374600801396880600083942023938052),(501,106389051217826615441039431),(511,69520023853916902279889046),(540,207264519176242),(559,1148547112294277310),(564,1058452575932792953),(565,63477574189989474574855169383470792770),(578,1071983720075223209),(579,9445746397716005167305),(580,1513254010252525640),(589,1008921229322191048),(596,12986944728738332057629),(599,14647124667723489001476),(605,119860996235427),(616,1720444883154198583),(620,1153060609539801308),(665,8670969634721743126723),(670,140204444541073),(688,10441334570166161858626),(693,1947341606001797778061369811271684),(722,115465402853035462873514063),(727,1720444883556851791),(742,37783396411924394239557688),(743,14056671215985736597526),(744,32341496072070405642625050),(751,1071986469458731210),(754,1004406083547381919),(757,4848077794194676968429187528802463),(762,584378731273521082861757259978),(774,1896074272699867186),(783,1540279456777158678),(785,11806479191216153296941),(791,208915598770235),(792,200569863221943472370722406404),(796,12987079838376689074256),(815,210015244632123),(854,208915598581789),(873,11806335076028345942045),(890,237501088940082),(906,17181933713),(907,8080520683831013228691),(910,12654903335411828588576),(920,36573400640615597048528916),(924,14130620340011451170884),(949,3449143),(951,140204444491992),(958,14351864145614343290884),(959,999920078253678739),(960,14499438098204019703812),(961,1067474620406661264),(962,14647012050793696116740),(963,14794586003383372529668),(964,14794631044877875544068),(965,15089787958356128956422),(966,134155586912443),(967,9335052420825128517834),(968,117111478624416),(969,12986944727639021781072),(970,3547457),(971,9408681751339450286230),(972,14315015698961427202052),(973,14499483139698522718212),(974,14610163604140780027908),(975,14646976032994008252434),(976,14942204997467551956996),(977,127243058445614023782727747),(978,14351918195407746891782),(979,1396148323836420118),(980,13909259411126936551492),(981,233103042428978),(982,274854729019061305799199555590),(983,12544348973408136634373),(985,3252501),(987,3350805),(988,3186967),(990,3350807),(991,3186971),(992,210022760964158),(998,3252517),(999,3186983),(1000,3186987),(1002,17614096474918247351157474233877225490),(1004,227055728476210),(1007,231453774987314),(1008,235302065684530),(1009,1711436585058926652),(1011,3137847),(1012,3547447),(1014,3383611),(1015,3416379),(1017,3547451),(1018,11695578040494670872580),(1019,106663500726277),(1023,1950092727538876448),(1024,3383643),(1025,3514711),(1026,3514715),(1027,3252549),(1028,3252551),(1030,3187019),(1031,3219787),(1033,990912328840634522),(1040,1071983720075174051),(1041,210015244476478),(1042,1531274456747122756),(1043,188421),(1046,3615985225196060065842),(1048,3416411),(1049,229254751731762),(1050,106663500726289),(1052,7010591510958326489251),(1054,1270064574820999191),(1055,1720444883153960991),(1059,3514721),(1060,981891382267494490),(1062,3416421),(1063,3449189),(1064,129756332163183),(1065,130857386663975),(1067,3481959),(1068,3383659),(1069,3416427),(1070,3481963),(1071,927841590474686518),(1072,873800593164091450),(1073,11806407133622383869997),(1075,873790697559441448),(1076,1035934577795940454),(1077,900826588974825544),(1078,1053948976305422442),(1079,1144020968852832382),(1080,1116999371088609400),(1081,1008912980031717472),(1082,1135013769598091388),(1085,193134968324319695793813585926),(1086,873798394140835894),(1090,463922444840378441),(1091,3800299527601094262825),(1093,4612231013361833705528),(1094,1071985919098699949),(1099,140754603008222),(1100,2213875031462952386601),(1107,9002839868169507848340),(1108,21103076649220552562976365720838914052),(1109,117110337765523),(1111,7416419872881476010017),(1112,71939757254721205549359317),(1113,117110606282916),(1114,1540300897656700950),(1116,1720444883825385534),(1118,12617996333166321131551),(1120,12986944727638820249631),(1122,1540284404982284358),(1124,8781690634857503539346),(1126,12618036870511374041161),(1128,1062978720179699914),(1130,1062978720179380399),(1132,140204713033918),(1134,206716306890808),(1136,1153061708111863998),(1137,17613853160288775911932482322849480708),(1139,209465085984823),(1140,8265015132419829735513),(1142,972894629849727126),(1144,8781713157805590323373),(1146,134155586936979),(1148,130857387475139),(1150,122607761547410),(1152,1099007515990450354),(1154,9371954918369550155922),(1156,134156190892195),(1158,75264635128893234411225236),(1160,1144037465621381295),(1162,1720444882952609847),(1164,1720477324451766366),(1176,981897980142665818),(1255,136354475966553),(1256,1098981675118133305),(1257,900819989153128502),(1258,123158725075033),(1259,819747499278802998),(1260,1098997070630109380),(1261,13873068559296700874808),(1262,1040440377856123049),(1263,127006881947811),(1264,3121493),(1265,207266331328604),(1266,14462598659850004201478),(1267,1582191371073917402547305542893572),(1268,2089281327771555914135819929124868),(1269,1008922878186094661),(1270,1139540462862508220),(1271,9408897944465281007823),(1272,1139541013624488080),(1273,200569863221943473470368251910),(1274,2761035),(1275,3383607),(1276,1541626551262151142884897198227460),(1277,4686036004055785627703),(1278,1062978719374139562),(1279,1582216129875072045039775274549252),(1280,71939757254702510428618896),(1281,1139541010537422992),(1282,9335119983614021296272),(1283,1139532216457855120),(1285,3137877),(1286,140204713009342),(1287,1099007517198532786),(1288,8781708649257825312970),(1289,208915598762043),(1290,28413151358216850119376916),(1291,1860056470998630479),(1292,544759813722670512407171031194),(1294,12544457057050414456914),(1295,1540292101362303055),(1296,140204713033950),(1297,140204712902863),(1298,7748737161489540230007468514304082),(1299,1153060609204003019),(1300,1099002568590778546),(1301,140204444598494),(1302,1076469725167599760),(1303,14056914439506498437162),(1304,1630371791967707210),(1305,136904365981874),(1306,129208120066218),(1307,1071985917487964323),(1308,1342104578082299938),(1309,136905574064344),(1310,136901479940246),(1312,1531273906991308805),(1313,12618036868861905223759),(1314,1540287703517167695),(1315,3137879),(1317,1153058410180911317),(1318,1711436584387829820),(1319,3383679),(1320,3137913),(1321,136905573990569),(1322,16711876777),(1323,3416405),(1324,12544222869869992517705),(1325,187473309876274),(1326,100616656699542),(1327,210564597612600),(1328,228706539470904),(1329,128656686538949),(1330,15436029957),(1331,1720444883154198590),(1332,136905573990583),(1333,16711876791),(1334,3416445),(1335,3121529),(1336,140754603008190),(1337,210015244394575),(1338,73752592536779443454714051),(1339,208915598639163),(1340,136901949841558),(1341,186922882998277),(1342,17181909175),(1343,139100973129882),(1344,136901949841431),(1345,4686017983609357975608),(1346,3219739),(1347,104466222637210),(1348,210015244378174),(1349,1144036913717887150),(1350,17181909208),(1351,4464508416693807546400),(1352,3449209),(1353,2629943),(1354,13208440772759499882534),(1355,139104126992528),(1356,1071983720075485385),(1357,927846537807249552),(1358,14130642861308592717856),(1359,194072326029406),(1360,127005875314838),(1361,1013428676904665224),(1362,210015244525630),(1363,1148521271623344282),(1364,1071983720075288745),(1365,2040024),(1367,8080529691030267969683),(1368,13023815695588878073924),(1369,71939794188723605458084010),(1370,1558298803558899738),(1371,210019539738721),(1372,3383639),(1373,136905573728345),(1374,1535779155886096454),(1375,3449175),(1376,4685936913867860467782),(1377,38386973864501524937883710),(1378,38387195238941208334639166),(1379,210015244501047),(1380,210015244525623),(1381,209465488711742),(1382,140204444573918),(1383,3137917),(1384,210564866211932),(1385,1697908742471434310),(1386,2097401),(1387,208922041360443),(1388,128651249950725),(1389,1720444883153936439),(1390,140203236540582),(1391,1099007517198532795),(1392,9445746397715199762592),(1393,206716306915383),(1394,186925097590789),(1395,15436677288),(1396,837765199679496354),(1397,73753109108662251763941538),(1398,139651399532585),(1399,1153061708111864030),(1400,1071985919097937995),(1401,1153048512159940783),(1402,121510263562434),(1403,8744810656961022754960),(1404,15503581347),(1405,208919893876828),(1406,136355481845859),(1407,130305551278274),(1408,1153060607123488912),(1409,999920078253891738),(1410,9002835358522230890644),(1411,14228742341),(1412,38365611197765780921311502653806152128594427559940),(1413,218254937333778),(1414,208915598762076),(1415,12618036868861905223753),(1417,11437526295343385591830),(1418,140204712976606),(1419,7969822202240259309704),(1422,15705358435),(1423,210015244632161),(1425,70730351792736862132076698),(1426,7343049350197241128486661276581930),(1427,104466222637083),(1429,16118471665021980031017212279567466500),(1431,12544276913065319637074),(1432,208915598762044),(1433,139104933019832),(1434,14351940706808008589316),(1435,206720602153048),(1436,3088727),(1438,9150512897751291920504),(1439,1148557009576886492),(1440,8265114223706931101832),(1441,1148557009576886460),(1442,1720444883154198587),(1443,579423041849166354041907200154),(1445,9445872510600535040188),(1447,127006882062499),(1448,8781690634857772146851),(1449,1099002567986733239),(1450,1531274456747122708),(1451,140754200461481),(1453,71335294326897291684176051),(1454,11275477095),(1455,140754468937897),(1456,1153061707239055519),(1458,72241988714110318246510746),(1459,114854963468408778415644764),(1460,3449173),(1461,128658297348243),(1462,7342349128574266130488),(1464,106389051217826615440957501),(1465,3121505),(1466,37782510954696409776357408),(1467,140204444647640),(1468,209465488818270),(1469,1715905546915610656),(1470,1153061706299465897),(1471,210564866080828),(1472,70730351788226115544768659),(1474,572011034853228594),(1476,71032767724088456044175514),(1477,981897982089142466),(1480,1153061708312830127),(1481,140754602647727),(1482,11437247068867953836070),(1483,15772475590),(1484,1396148323836420134),(1485,1396148323769196582),(1486,1067476271016558792),(1487,1053944575775555645),(1488,1531277205794627652),(1489,1144036913717919918),(1490,1139534415615328400),(1491,1139532216055201936),(1492,210015244238879),(1493,210015244181535),(1494,15495828025202067570717),(1495,11585127268431583174682),(1496,8523251547150365376681),(1497,115463853326510728799469615),(1498,589330491430527478378198753424),(1499,126458065264724),(1500,119860995194963),(1501,954873080286339156),(1502,8670825501939333480611),(1503,1720444883825385566),(1504,972891882211803305),(1505,1711436585126076507),(1506,1121506819476553878),(1507,579413369298807706251911594146),(1508,855787295844130979),(1509,7416419872882147115156),(1510,140754200109240),(1512,188574633525308),(1513,981901275388715101),(1514,1540282755714842694),(1515,1540300897656700998),(1516,1720444883153903647),(1517,1067481766225600674),(1518,8781713157805590569165),(1519,140754468831420),(1520,8670825501939333480621),(1521,130307899752592),(1522,8228103644170304241823),(1523,905324691983769766),(1524,116561655308372),(1525,981901275522916436),(1526,4686017990756787748920),(1527,7969898764534040232084),(1528,136905573867704),(1529,7859218286896368222344),(1530,209465085984824),(1531,972891882211819689),(1532,1071985919434211494),(1533,1062978720179642575),(1534,140754200305848),(1535,8523251548799699968169),(1536,17181909161),(1537,140754200109225),(1538,1144042956669296749),(1539,210015244501051),(1540,126458804101314),(1541,1715937984991895608),(1542,970660447901263577446470516742),(1543,71939757254721204609564834),(1544,8781708649256549843088),(1545,71939757254701410447229072),(1546,8781690634857772081315),(1547,139649252049017),(1548,1139544861982859484),(1549,1053942376752324662),(1550,210015244632155),(1551,8781713147908308115632),(1552,123156577591385),(1553,11806479191216354689072),(1554,11806479189566885912624),(1555,1004421478052601992),(1556,9150593986731625611357),(1557,8781713157803979694253),(1558,11437260581316170539046),(1559,139653010899039),(1560,1540282755714842646),(1561,9445872510600534778000),(1562,102265856663610),(1563,139654621102206),(1564,119858042708058),(1565,136354877866025),(1566,12544222867670566584397),(1567,252562438029986288850331385860),(1569,38387010757986372278476850),(1570,4685914399168258334770),(1571,29923681371371338769514500),(1572,1270046982970499095),(1573,136354072313897),(1574,140754200461513),(1575,213307135008786),(1576,19948530528350729278636036),(1577,126455112474726),(1578,1585320401457315857),(1580,1153060609204248796),(1581,123875410563966681466545386598760192196612),(1582,855785096552529943),(1583,1022421581367271574),(1584,131405062922434),(1585,4685954936513512489010),(1586,11437553315291949621270),(1587,2318613),(1589,11437260581316103315494),(1590,3137857),(1591,123159531028569),(1592,15827743316089871466576),(1593,106389051217826065685258313),(1594,4665206772184756009858194104090628),(1595,119860189937705),(1596,14351949740946371952644),(1597,12175328514744127152194),(1598,3137851),(1599,1747441190875791432),(1600,128657827389637),(1601,77380587606845078526722192),(1602,116559507824724),(1603,138555109474428),(1604,7600842276523591581840),(1605,231453775011890),(1606,11806353090426855424031),(1607,1540282755513491478),(1608,1071986469458256035),(1609,1531277205794627604),(1610,1693419986855043128),(1612,999920078253867035),(1613,136355146301539),(1614,109962438058024),(1615,1144020970262388862),(1616,1144014369366466619),(1617,837765199746654375),(1618,237708063293524588113007083526),(1619,8634085102639039438944),(1621,10441199443482421362692),(1622,117270416679571600038821892),(1623,12175256455500821782597),(1624,16643334151),(1625,1540282755513016339),(1626,16643334161),(1627,9150620958301275152491),(1628,1540282755512967187),(1629,614080526323379183558149144696),(1630,510089935508051612032952303656),(1631,8154433759264740901000),(1632,1008921229322182856),(1634,1697891148137627680),(1635,4464548966684518973457),(1636,123156577591392),(1637,1135033558257049641),(1639,73752592523266994365243547),(1640,1071986469458690123),(1641,1071983720075288751),(1642,990912328639266975),(1643,138549740404857),(1644,1099007515788984483),(1645,1099002568590680211),(1646,6369374840931900075437193016082455),(1647,16711852215),(1648,2892123),(1649,136905573867703),(1650,1540282755513491526),(1651,16711852216),(1652,3121463),(1653,12544200351321898524740),(1654,13624737989),(1655,69792339663148629916429328440216387588),(1657,1878059875398467634),(1658,188022394601479),(1660,227056332455986),(1661,13624737991),(1662,68623058633117540774133881577303752708),(1663,130307363242181),(1664,116559507513384),(1665,16980582625),(1666,3121467),(1667,14056842373115293614154),(1668,4612231012812077891640),(1669,188574365057080),(1670,1540297599323119638),(1671,1013431426488434778),(1672,12765570287955625025562),(1673,1720444884026613839),(1674,1144045709810909342),(1675,129208120262822),(1676,7600842271575050961040),(1677,1053969321632612458),(1679,1441255788365873184),(1680,8265069193209423577184),(1681,855786745484386458),(1682,8154307660125851435165),(1683,139649252048999),(1684,8486475165788941131912),(1685,8117553796212875288733),(1686,170980635459634),(1687,29621708112329671178600470),(1688,139101912670352),(1689,2089263990565602016948735816286212),(1690,138554371817629),(1691,208915598639149),(1692,1720477324451766369),(1693,995399983804268701),(1694,123160268906652),(1695,67708073975024211654246536),(1696,8458747758735757983043034493796356),(1697,229256563884124),(1699,12987232960764153921624),(1700,209463542431794),(1701,63477654977974575030106340879084773458),(1702,1071983720075354287),(1703,9003002020299101733012),(1704,1139541563380875466),(1705,140754200461537),(1706,210015244476471),(1707,117110606332082),(1708,9445872510600199233680),(1709,4464508427689594912790),(1710,10404224882845128286229),(1711,963155738054457713162245505030),(1712,986404329086009398),(1713,126035128795223068785655858),(1714,119989023854011543407607812),(1715,3137883),(1716,14130629349410131845146),(1717,11437553313642615029798),(1718,1121530459580563604),(1719,9408897926320587399322),(1720,873801144262352950),(1721,1693419986049638456),(1722,140204712902846),(1723,8670825501388973662362),(1724,112162871140496),(1725,1071983718196175017),(1727,207266465456183),(1728,237502632493112),(1730,170982581739575),(1731,8707921672961711890595),(1732,12544348970109601751060),(1733,139100973129898),(1734,1153058410180567209),(1735,1711436583985127484),(1736,12544200349672429731907),(1737,15385147558010628513842),(1738,837769594638147638),(1739,120960776315090),(1741,124808261599429),(1743,8117553796212875288723)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2457643,get4 s2457643 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2457643 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xcba054c2130cf1 0xcd43a240e38fea 0x62c0d4432f8e1a 0x1cbe27f80e08733) (w 0x24e45ae8b5f0109 0x21402789490a7a 0xbcc38f453d8e2a 0x2143b6853c8e2b)) (q (w 0x732027c04f1292 0xbbc15440858322 0x302c3934191818e 0x6c08b453d8abe) (w 0xa341ae82ce8feb 0x166c2a785d49053 0x23960b98b2a915b 0x30b248ec55f1741))) (q (q (w 0x167c274492186a6 0x268403989cc924b 0x24b600a8c889253 0xb5a49ac04f1535) (w 0x54464493982d6 0x24f60278013002e 0x5c43449419532 0x21a602780150026)) (q (w 0x25162018471080d 0x2ba24a4c6111a35 0x9646514a098316 0xed61c483b49437) (w 0x361a51fc6c517f1 0x1c3c47a4a498c32 0x2a6e30a8c1491eb 0x303a556c6bf0909)))) (q (q (q (w 0xe3c6234ae988fe 0x2c461c68c3e871f 0x243258cc8cf18e9 0xdc699490d8e12) (w 0x4601280109637 0x182012c6f11a81 0x254a590c04f0266 0x13c4964b298c8a)) (q (w 0x100a595c261125b 0x5a45164b2d874e 0x101422583c09677 0x19144ae43c18806) (w 0x5c00988749693 0x1d7a5a6c04f002a 0x1b2c3ae4b598d9a 0x2d661b18b5896bb))) (q (q (w 0xf441e787e907cd 0x127c27b882d0dea 0xc840c781ce96c7 0x6fc1674b6f85d6) (w 0x4dc22885949707 0x2e1e58385470a7e 0x2f4c4cc85551349 0x2ca659489a6971b)) (q (w 0x2e3e02780131a31 0x16525e7c0ab022d 0x4dc08b4bd380b6 0xd9a5fcc5470a7e) (w 0x35243934c0b82d2 0x1e4a60ac49f181f 0x111c214479389ee 0x310613c8c0e987f))))) (q (q (q (q (w 0x14a412784670f59 0x293c400874f0e96 0x315e536862e988f 0x18bc634cacf180d) (w 0x18d423d893498eb 0x32260b686f70c6e 0x2c3264bc4091461 0x226c3a94b7996f2)) (q (w 0x1a845bc47539066 0x32a63518b1e9947 0x18ba661c1bd03d5 0x2b1a666c65f159e) (w 0x33de4448cf1949e 0x1c9a68cc22904e9 0x34c03b4cf799ee 0x1bec37c85ea9a37))) (q (q (w 0x34762378cc08bd7 0x4ac1e8868f0c61 0x1c9c39586390766 0x211c4128b5509d2) (w 0x22845b48abf14da 0x13dc24f889d1136 0x34ce2af85a1110a 0x20926a0c9e10e4d)) (q (w 0x1b043ae4d4596d2 0x35726c1c5bd1afb 0x3576297852902aa 0x2b0a6c3c0410801) (w 0x5942a04ac3893e 0x43418f4d9982da 0x36862aa87269b3b 0x2f3a6d1c4750c69)))) (q (q (q (w 0x1b443b24bcf82c6 0x15d408385409b4b 0x369e027841d00c2 0x36a600e8421042d) (w 0x36ae23a839b084d 0x19ec30c825b0429 0x5c4304dad8cee 0x36be02780150026)) (q (w 0x19f433b825d0429 0x36ce2bb85449b63 0x1e726dac4fd161d 0x16140304db7804a) (w 0x7326dcc04f0b02 0x1bfc31d88f904c2 0x2f960b68be49b77 0x18da6dec137179d))) (q (q (w 0x13c169863b1676 0x13c00b8cbc9677 0x13c4f88678997b 0x37062af8b0c9b7f) (w 0x4b62ea812d0c61 0xa8a02bc0570c5d 0xcfa318c23b0472 0xaa46e1c2370286)) (q (w 0x13c6bc4dc59aae 0x114c22a84e29af3 0xb5a6e3c6fd0dee 0x2cf26e4c75f1656) (w 0x2cf602785c10b86 0x32ee02780171975 0x37126e5c2390555 0x37361728dc5818e)))))) (q (q (q (q (q (w 0x12d415481a30075 0x373e38787010966 0x13c2bd857700c1 0x374e348867a9ba3) (w 0x2b7431a83d91269 0xfc31e4dd58d76 0x24b40098017002a 0xf6431e4dd7809e)) (q (w 0x23726edc6bd1bb3 0x281221cc49f0872 0x13c4f84a05809e 0x28060278a0093e3) (w 0x28b2030c04f00c1 0x13c5034a2d809e 0x2a5e0278a96940f 0x2c0257bc04f15ed))) (q (q (w 0x13c5014b01809e 0x2f8e0278be29407 0x2e9a5d2c04f1749 0x13c00b4ba7809e) (w 0x4e0278012802f 0x304200ac04f0029 0x13c5da4c11809e 0x304e0278c12976b)) (q (w 0x34c2641c04f1905 0x13c0064d31809e 0x35660278d58801b 0x1e0a619c04f1865) (w 0x1904629404f809e 0x1adc35c80128f07 0x37763f78bae98a7 0x6b46b54ddf9136)))) (q (q (q (w 0x218a6f0c2db04f6 0x2a243d64863844a 0x11ec31f47ad8e9a 0x378e37e86cf0eca) (w 0x28ba6f2c0d7171d 0x28be3008b310d06 0x20a2619c7771865 0x1da46ac4de785d2)) (q (w 0x37ae19b8ba69bd3 0x37b619c833700c1 0x1c0437c80c90555 0xc7c0b281189bdf) (w 0x83e10780149be3 0x318631b8c610c75 0x1cf46f9c69b1a61 0x68c1524df58e82))) (q (q (w 0xec455887929bef 0x162c6984ab18a96 0x37cc6fcc73f0e7a 0x2f826fdcb010e16) (w 0x223450d4be1866e 0x1826fec6fd0cfe 0x37fe29f810d083a 0x1502700c4b11606)) (q (w 0xdd42eb4dff9bfe 0x293c42388dd154a 0x223c44488931522 0x2a92701c55f0b42) (w 0x16841b88377153a 0x2a765b88aa486e3 0x21dc4408a4f108e 0x380c395837111ba))))) (q (q (q (q (w 0xdc627f85a10abe 0x2a5a701c1c305a5 0xcbc702c2a70186 0xa9a703c70d066a) (w 0x1cec7024e098186 0x1b045c7473b8e1a 0x357a702cb930ebe 0x65c10a4d5f8d56)) (q (w 0x1762705c67b0cee 0x9c43734e0d953e 0x369a708c6b91c1f 0xd743b24da78b76) (w 0x10c28f80ee9c27 0x72c1b182ce8a3f 0x143c6dc84de9c2b 0x11c623883dc9c2f))) (q (q (w 0x386631b81cb1281 0xea70dca6d1785 0x2e0a70ec6150c26 0x326270fc28505c6) (w 0x326653b83030a92 0xa14710c2e31761 0x1b8c11a82749c47 0x98c00a4e258dd6)) (q (w 0x21ba713c47f02da 0x1ba2714c013002e 0x2cac31d4e2b84aa 0x38be06b82d49c5b) (w 0x27726ecc6cf1bb1 0x1b0c46c4e3187ae 0x3416682830291b3 0x85a64ec64f1939)))) (q (q (q (w 0xa341908be5045a 0x16fc3b24e3382ce 0xa3c14b4e3586ca 0x1da46fd42978522) (w 0x1854309887c9c6f 0x316e07c8c5a9c73 0xa8a71dc80110ed 0x1bfc1544e3d834e)) (q (w 0x1b143b24e3f8dee 0x390e14087d89c83 0x129c2cc84ff09d1 0x2b8624c8ae09c8b) (w 0x2e3a661c1a31985 0x1512723c6b70d72 0x3926258881314c6 0x20e38682870105))) (q (q (w 0x392e19d869d17bd 0x14ca714c0151c51 0x2ac06d4533896e 0x97c1b74e4d82c6) (w 0x5a40b183209c9f 0x36766bc8d9c9ca3 0xa1c33c869317c6 0x18420e8c109ca7)) (q (w 0xce619c80609cab 0x395e4dc84ff1395 0x268a72cc5a11369 0x268a72dc9b9123a) (w 0x26c272ec9b909ee 0x16844db4e5f8b42 0x2d244df4e61939a 0x399617882a49cc7))))))) (q (q (q (q (q (q (w 0x270a6fbc2f11bed 0x17042a14cb7996e 0x39a624f89769ccf 0x332e4e48ccb12b9) (w 0x39ae4ce86071335 0x27544c884fd1369 0x4ce09981169cdb 0x39be1b283630029)) (q (w 0x39c60b681650a85 0x39ce131825b0cf1 0x266c73ac64512a1 0xd7c1b080149cef) (w 0x39ee10681989cf3 0x39f602e805f067d 0x39fe4ca86431381 0x1ea099c0a50265))) (q (q (w 0x14fc740c4b70972 0x226c3a74e838b82 0x3a1e17782a69d0b 0x3a264e286a3137d) (w 0xaa2745c39307b9 0x2041b34e8d850a 0x140427d89869d1f 0x367e25c8d9e9d23)) (q (w 0xaaa749c01308ee 0x29443a64e959af2 0x4dc0b281169d2f 0x3a6e13c84389d33) (w 0x1fc0b28a630a8d 0x3a6674c85469d3b 0x1ea74fc4ff136d 0x38aa750c28f0522)))) (q (q (q (w 0xa440594e2b84c6 0x3a8e0b4816500ee 0xa92752c2e51d19 0x50c1554ea785ca) (w 0x127c4d04ea98282 0x3ab62ba80609d57 0x3a6600d84251d31 0x1c0c484828b00ed)) (q (w 0x3a6625b8e989d5f 0x19ea74ac2871d29 0x391e5c78e470846 0x19f274ec16d1d39) (w 0xa340eb4eb18416 0x2c345cf41d786b2 0x15bc57a4eb38e56 0x3ade00981169d6b))) (q (q (w 0x260a75cc34712fd 0x114429f4ebb868e 0x256a75ecced077e 0x3ba75fc9910ca2) (w 0x3ce07988ab02ba 0xaaa0aec1670265 0x324403b48ab8266 0x14fc0ae85449d83)) (q (w 0x3b1606a803a9d87 0x41c0888ec100c1 0x31f663e83008223 0xaaa760c34d12c1) (w 0x11e45314ec7845a 0x1b440e0863e9d93 0x3b3632089be9d97 0x3b3e36682050cf1))))) (q (q (q (q (w 0x19f2768c64110d1 0x26c2769c67704ba 0x28c01d4ed58abe 0x24f454d88c88147) (w 0x2a6e13c896e9193 0x24ca76bc34312c9 0x36d44c34ed998aa 0x20b276dc99b1332)) (q (w 0x3b3c030482d84f2 0xc0c12381fe9d9f 0x16dc29f4247860e 0xb8c1524edd8846) (w 0x301c7144edf850a 0x16844bd4ee19b5e 0x17d621185f49dc7 0x25ea772c0c509bd))) (q (q (w 0x268a773c65f163e 0x39644e54ee9893e 0x3bae1a3897c9cb3 0x260c4bd855f12ed) (w 0x328665089849ddb 0x3baa777c0ab0075 0x2e3c16a4ef18d46 0x3bc475c4ef3925a)) (q (w 0x143c6cb4eb98e9e 0xa5e14b87029de3 0x29da0d8c1b11735 0x295c4124b9b98d2) (w 0x3bd617982a498d3 0x266c76aced5137d 0x3be61a1896a9def 0x3a34381818d114d)))) (q (q (q (w 0x29da77dc28505ce 0x1fc0994efd99d2 0x3b0c7248a631dff 0x1f9c1604f018962) (w 0x3c0e0e582ce8583 0x2632488c0811221 0x39ec00a4f058a02 0x44c2dd85429cf7)) (q (w 0x270c32789589e0f 0x3c2e2af899c9e13 0x25aa786c2130641 0x71c00a4f0f869a) (w 0x3c4614986151cf6 0x3c4e23d847f0c7d 0x25b278ac1130641 0x127c6314f17869a))) (q (q (w 0x3c361498f0c9e33 0x2ef2188c3110cf9 0x1db45c94bbd8526 0x17d476980169e37) (w 0x25b22fac4b719aa 0xb744eb4f1d958e 0x264432189bc9e3f 0x2c3e24f8b0e9e43)) (q (w 0x25ba283c5071315 0x35e418c4f23869a 0x3ae675c874a9e4b 0x3c9e4c385091331) (w 0x22aa794c68312fd 0x18044e242998532 0x1d2c3518f1c9157 0x3c2e78589b29e57)))))) (q (q (q (q (q (w 0x3cb64b4855f12c9 0x258a797c2850e05 0x25d44a7898d0362 0x3cc6116867c929f) (w 0x3c92799c3271309 0x3c9674a82870456 0x26ea79ac3471941 0x44c2a34f37961a)) (q (w 0x85a79cc4b7002e 0x3cee543831f04b6 0x3cf62a384471af2 0x141e79385050a0d) (w 0x5a5e9c05f17a5 0x107c03d4f27883e 0x3cfe6918dd0883f 0x27e27a0c0c709c5))) (q (q (w 0x15c47564f438d16 0x35c61468d709d5b 0x21aa7a2c2d710f9 0x5400b80130a02) (w 0x32ee0098cba9e8f 0x348c37d800d0635 0x111c2ca400d8df6 0x151c6e88ead0286)) (q (w 0x4543bf8d230636 0x43420c80609e93 0x3d2e25b85410a7e 0xa1c08a8f3d0efd) (w 0x2b46568874c9e7b 0x5238bc2950e2d 0x281a7a6c35b06b2 0x17046be4337866e)))) (q (q (q (w 0x107e20f8e829afb 0x3d3e4c3855f1315 0x37445814f519326 0x3c8e79189ca9ea7) (w 0x3d56258856f1de1 0x27627abc1370a8d 0x227a7acc5130962 0x16ec591489f90ba)) (q (w 0x3046a74b2380fe 0x3d7606582d29eb7 0x2c342a48c970a7d 0x121a64bc85b14da) (w 0x1c3c7ac4f5f8ade 0x3d862328cae9eb3 0xe62454c6ad1151 0x32344f243998456))) (q (q (w 0x188a646c79b01c6 0x281c6ff462384d6 0xcb4369872a9ec7 0x220c3ca887914da) (w 0x3d9610580608da7 0x1ca21d2c6170749 0x3d927b3c68f0656 0x3da618d8319021a)) (q (w 0x3b6449585051265 0x1c3469887449ed7 0x3da45f083389edb 0x3dbe24a84568673) (w 0xe027b8c0131979 0x115a7b9c0870112 0x107424a83bd0aee 0x35e47b444578d26))))) (q (q (q (q (w 0x37447004f69850e 0x12240b985d89c03 0xd3c4544f7593ca 0x3d2614a8f489153) (w 0x2ed630c82931769 0x3dde0898d231ea5 0x11747bac8191ee9 0x3de625485d50f36)) (q (w 0x356408686f90a81 0x82c0d3823c9ef7 0x1827bec33104e6 0xa8a6cec2871b3a) (w 0x3dfe0308d790282 0x3e0600f855f10e5 0x25d27c1c41d1491 0x29dc4be4f8594ee))) (q (q (w 0x185c212888c9f0f 0x3e2e03d84289f13 0x1c9a7bec6951ef9 0x3d027c6c5630d1a) (w 0xa3c41c4f418e1e 0x22c04385dc9073 0x3e462d0898a9f1f 0x30ae5f186b91855)) (q (w 0x2592690c0171a41 0x39246a74f93893e 0x1cf454b8a03026a 0x15e43858b0118b2) (w 0x392612d831a9407 0x4027cac293063d 0xc1e1808307068a 0x1df21a2c6931f05)))) (q (q (q (w 0x365a721cc791c86 0x129405b4f838a26 0x1ba4660867a9f2f 0x3e664468e009983) (w 0x2fba7cdc1a700c1 0x146417780c302fe 0x3e7e20e8dec9f3b 0x7427d0c11500f5)) (q (w 0xf9a7d1c259031e 0x5da1f3c2dd0696 0x29dc4bd4fa58296 0x5c009801e9f4f) (w 0x21827d4c3611cf2 0xec47a84fab94ee 0x12dc1d24fad8992 0x264c7a88f84874b))) (q (q (w 0x4545c487169f0b 0x10942fa4b898dfa 0x193c65e45f58c2e 0x2ed403c4cbd8026) (w 0x284c7854faf86be 0x1d7a509ceb31dda 0x5c5a34fb186c6 0x3c2c4e24b479d6e)) (q (w 0x3cfe29b8f3e9e17 0x37261ae8e051b91 0x37226dbc3cf1b6d 0x9e44194dc9851a) (w 0x3d6e3878f5a9c0b 0x18bc18086810651 0xca61938a6d0fde 0x1d727d9c1b112dd)))))))) (q (q (q (q (q (q (q (w 0x2f8c0164fb58d6a 0x3ede3b48fb4805b 0x39cc29a86f718b1 0x3ee612d86911ba6) (w 0x27ba7ccc4231f31 0x3d5e211802d1eae 0x3eee58181331a9d 0x2c0c6a781650265)) (q (w 0x353e1428dcc9607 0x3ada6e6c4470a8d 0x3e1a098c15b0262 0x3d2275bc99b1daa) (w 0xd8403b8f498972 0x3ece7d989bc9f7b 0x25c424f82790fb1 0x28427dfc9831342))) (q (q (w 0x108c4464a11883a 0x3b7e0d38ede9f83 0x22327e1c34310bd 0x3f1637e8a070a72) (w 0x3f1e7b6841d0ced 0xdf412081490fa9 0x32ac41e424186f6 0x3a3e03f8e8e8fab)) (q (w 0x1da7e4c2dd12d9 0xd0c6824fcb8176 0x341613c83270c5e 0x151a60ac55f1829) (w 0x25426dec53f1b7a 0x25727e6c9870c96 0x268a7e7c9930c96 0x25627e8c99d0d46)))) (q (q (q (w 0x16844424fd38c96 0xffc30b80a29fab 0x24241428efb0e06 0x25527ebc2e70e12) (w 0x3bb47ea4fd98c96 0x3f564bb897512f6 0x3f6e7a78f911735 0x3ca7eec1890079)) (q (w 0x3ce06382f30a2a 0x3f7e41289e11f0d 0x190c60a827912c5 0x8c411982aa9fc3) (w 0x268c1d889949fc7 0x3f9e05188a69fcb 0x26527f4c03b1479 0x190c4ba4feb8c86))) (q (q (w 0x377607a8ddc9fdb 0x1d02540c3411501 0x281c26c8df39be6 0x136638287731c96) (w 0x25327f7c64512a9 0x296c2624ff18c8a 0x2654328895e94b7 0x3f667ec898a9fe7)) (q (w 0x29dc2ff82791a91 0x3fde6998ac89feb 0x26fc4e08e5f1735 0x16845cd4ff992fa) (w 0x3f6a7fdc9a11346 0x34cc69c4fdb8c86 0x3fd27fec8b7123e 0x3fd64e689731dd2))))) (q (q (q (q (w 0x25da7ffc8851325 0x28741534ffb9ff6 0x3f5250ec2770de6 0x3f5628e8feb1fb6) (w 0x1c7a7edc81b0911 0x13c27eac7091faa 0x3b6c1e586f319ba 0xd1c27a851d1ea2)) (q (w 0x226c3f7889d157e 0x1efc4d185a1180e 0xf2e461892b0f32 0x51c18281f305f5) (w 0x1e741b6883d064a 0x1e1c3c2825f0f8a 0xf444b88a79147a 0xa0425480cb079e))) (q (q (w 0x24a4274827904fe 0x1f7c3f78847187a 0x226c4508b69157e 0x13dc24f8c07113a) (w 0x27347308ebb0bfe 0x236c48989431342 0x33762908fd51306 0x3bdc7758acb1f0d)) (q (w 0x2b2e66e89bf1382 0x158c63a868f0795 0x3fec19385a10aca 0x3bdc7fc43cb92ee) (w 0x3d46321898a99bb 0x1c7c56589b10a3a 0x2672565c2f30e12 0x34b40d84f879462)))) (q (q (q (w 0x1db456a4fd584f2 0x25f2565cacb1fd7 0x1de45fe4fed9fda 0xe4c75a4bfd9596) (w 0x17c40728407080a 0x3963bc849915c2 0x2b9a4a7c643129d 0x2ff428d82f501ca)) (q (w 0x120c1fe40e59596 0x3a3c3b24acb8786 0x3b4c504867c97fb 0x3b4e17a87209d6b) (w 0x3b4a546c51b1519 0x226c3a64ff98a36 0x2cd27fdc6a319e6 0x1efc0804b358956))) (q (q (w 0x39626c80e48203 0x2fc2800cb1d1065 0x19044dd500385e6 0x401e3208980a00b) (w 0x10e2804c6411381 0x1d42315c74b0c56 0x175a805c34f0d5e 0x403e2d1900d82e6)) (q (w 0xe0e04380890705 0x2e2a027c23b009d 0x10c46574b8b872a 0x36a60408da8995f) (w 0x3cd2218c4311ec1 0x18646094f3585ee 0x3d863868c589827 0x23326d9c4b11b65)))))) (q (q (q (q (q (w 0x1c346fc48cd89fa 0x39963848e649bf3 0x37da5a8c61516a1 0x3a642994df78512) (w 0x3a4e749877e9d33 0x3eba808c35f11b1 0x13e45874faf8d9a 0x30ae02d8c2a961f)) (q (w 0x1e4a69cc2f71a71 0x746dd47938a96 0x39ee1498e7a9b77 0x3c92780c4d71e01) (w 0x15fc7bd4f2580be 0x3d5e2e08f569ef7 0x38ca703c2871c0d 0x1c2477a4e3380fa))) (q (q (w 0xa5e38582969deb 0x353a809c2871e75 0xf445604d4f8e1e 0x3bee3848efa9583) (w 0x3032562c4fd1589 0x127c5584c0d8112 0x11ae27f846a9563 0x4b2093cc55024d)) (q (w 0x8c037412d98aa 0x315662a8f7880df 0x37d2646cf731919 0x1c343bb8e4b174a) (w 0x37de3848df69ef3 0x3712719c16d1c65 0x13dc5584dc58e1e 0x4b6011812c9563)))) (q (q (q (w 0x3152037c4a100dd 0x12645fb4c55806e 0x14745bb4bf78a32 0x2d7e3b98b5ea02b) (w 0x7a80bc2330dd1 0x544355019802a 0x2f1280dc013002e 0x309c2e3816b02c2)) (q (w 0x1d7a5e2c51d0082 0x406280ec76d0d86 0x1b9280cc013002e 0x26525cec6eb173a) (w 0x200c44d8b0f180e 0x407e24f87e11066 0x3f327dccfb911b1 0x3f363b68c01202a))) (q (q (w 0x1c52810ce1f1fad 0x268c4cc85210796 0x1c247e684d91342 0x223c3b5894e8797) (w 0x1a047f0494f9426 0xd9c12a825b1982 0x3f644a786b50ebe 0x253e3b690151f9e)) (q (w 0x28f2660c3632039 0x33047e6cb8f125a 0x1c24600894f1f9f 0x1db407285c30b82) (w 0x3cb45cd494f89b2 0x3f6680f827912e6 0x27344c9849f1589 0x3f6679a8fd9136e))))) (q (q (q (q (w 0x3f864dc855f1fe9 0x1f7c13c8ffd12d1 0x127c7f08c07113a 0x301c3f381b09fc3) (w 0x3f844e6897112ba 0x2f162cb8fd9178a 0x20ac53686431f09 0x127c5f88c6f09da)) (q (w 0x2f1453c80cb05ce 0x24445d185970e12 0x253e072894f09b2 0xa0413f84a918a1) (w 0x24745aa8cf5070e 0x2afc3ef884714f6 0x29dc447889316d2 0x2f1627b855f093e))) (q (q (w 0x29b44198afb1439 0x3f664158afb94ae 0xf2a7f0c3631c3d 0x22144ba43cb929e) (w 0x24624a7c597202a 0x3bb44a789851a66 0x3942cb84d91306 0x25dc4bd89231176)) (q (w 0x170c6608dae929f 0x3f640394ff58b82 0x26145d18a790196 0x260c7768ff51222) (w 0x25ec27b8e6909b2 0xf2c4a782e712ee 0x2b521e5c0e50e12 0x165c5e289bf0ece)))) (q (q (q (w 0x266c4d8897d01ca 0x29e4702896a929f 0x226c55f80730196 0x27045d18c07113a) (w 0x25f424f894f1222 0x165c1e589b11336 0x253e2ff83cb81ca 0xf940f4845d0259)) (q (w 0x13a42ea82db0c46 0x1e544ab834316aa 0x25ac5b48abf108e 0x223c44988951802) (w 0x170c3b68fcf1fbe 0x26fc66e8a770b82 0x3942cb84d91daa 0x266c4d884f712fa))) (q (q (w 0x3961e586ef129e 0x1774096c175016d 0x1e1c40c87b50912 0x9fc1d883ad0f02) (w 0x247461e8b550502 0x224c5b48c8b108e 0x157c53b859f111e 0x1c344e481e9978a)) (q (w 0x127c4da890f11ae 0x243c46b81e88797 0x26044e7849f136a 0x2cfa0f4c0e5133e) (w 0x392c50385dd9be6 0x7a44e488198ed2 0x267c4c089cf0796 0x94c0e841e981ca))))))) (q (q (q (q (q (q (w 0x7a21e5c1ef03d6 0x7a607289bd0bfe 0x7cc1bf81731635 0xc9441e83050436) (w 0x1df43c287990f86 0x30f4419828104fe 0x127c487893f11ae 0x14841e787ef133e)) (q (w 0x12a4451879516d2 0x26d403988a1108e 0x226c44e8abf09d2 0x127c4e78347180e) (w 0x272c72c89bd133e 0x26044de81e90bfe 0x19144ad40e581ca 0x7ce13c8c4283d3))) (q (q (w 0x7ca4a7c7791519 0x84c03b4a8d8bfe 0x20d47fb4b3f884a 0x54690885f0fee) (w 0x4c4349019002e 0x34cc55b4c43969a 0x348416b87f7106a 0x24b45c78017002a)) (q (w 0x2d3400988692032 0x337664b889a956f 0x28a26f9cacf1661 0x2dbc16b4a298c2e) (w 0x1ea5b7c28d05a2 0x108c35b8a29146e 0x37b454b873e9c0b 0x1dcc6ac857d0afe)))) (q (q (q (w 0x3ea61af8fa89f9f 0x185c7ecc4250cfd 0x3ebe36682111f5e 0x294a7efc4251e71) (w 0x3f7c7de4ff58a3a 0x44c786807d0b86 0xa5408a8d6e9f7b 0xd847de4d6f9f5e)) (q (w 0x1cf419b873e9f5f 0x3ef65b58cda866f 0x176a159c28d0565 0x170c3b04ff782e6) (w 0x1db46be8fa92032 0xd843b04ffd9e36 0x3f4c4c7501f8b86 0x408e42386389fa7))) (q (q (w 0x1e5a812cd23042d 0x5c5c7885f1ae2 0x14ec18e4797925a 0x409e57d889a8a77) (w 0x35e4030810d2025 0x28a401e8fe8a053 0x2ca66dc70919b6 0x35e206fc0bb01be)) (q (w 0x1dc6214fe9883a 0x381443780791887 0x1ec621502b9452 0x394a621c86f00f2) (w 0x40aa816c6b90422 0xa1c66d84d90e12 0x2ca66dc71101ca 0x2b22069c0bb01a6))))) (q (q (q (q (w 0x268c4b289a116fe 0x127c50a502f9332 0x336c25c8702942b 0x1c4407282870e12) (w 0x1e403b8ab699b7 0x29e255bce0510de 0x1d2818c35b01b2 0x391c373830b03b6)) (q (w 0xa1c150804f0166 0x151c2398e9318a6 0x40c400981150846 0x1b9c0ed8a3c9c8f) (w 0x1c5c153866d0146 0x185c14387091c8e 0x151c2398c5305e2 0x4c08a86fd0846))) (q (q (w 0xc2c53c4a3da062 0x38fc02780a30cf6 0x3a4c2118a3d1cca 0xbc430b82870026) (w 0x408251ed03118a6 0x1c2455b8a3d06b2 0x136438880e5050e 0x34a51ec6170dfa)) (q (w 0x28f481581150dfa 0x1c2414384d919b6 0x26fa55bc71101ca 0x323c4158afb1ffe) (w 0x2cc20080cb093e 0x1bf42fe82a103c6 0x78c06f83ca83c7 0x302419186e7205e)))) (q (q (q (w 0x2bd4027848d0b2e 0x3da47a4831b0a92 0x314c1b780131d26 0x13d430b86fd156e) (w 0x40ac08a82f10e3e 0xa1c26c8cdb147a 0x37e38880e50e12 0x8442a3841d1b39)) (q (w 0x40ac08a80df1222 0xa1c3848f7d147a 0x1bf426c871101ca 0x3fa42a340df99b6) (w 0x78e08a86fd1712 0x45437e828701a5 0xf2e13a86e681a7 0x348c18d8473009e))) (q (q (w 0x4541b780131d26 0x40ac0698c5303c6 0x336c37e80df1fae 0x394384828709b2) (w 0x40ac0f189110e22 0x336c37e80df1fae 0x1c4407282870e12 0xd146bc40d389b2)) (q (w 0x1adc00a8113063e 0x1864109902d1ca6 0x405443540df850e 0x2d344348f81110a) (w 0x35f42cb85c30026 0x3ff43b68acd1452 0x136406f80d31ade 0x1c4407282870e12)))))) (q (q (q (q (q (w 0x78e13e878481a7 0x1e7c40681871649 0x27c1e7879d0f32 0x211c03984e90952) (w 0x226c4508abf10b6 0x318c3438685113a 0x27147448ac10e96 0x236c4e68e611286)) (q (w 0x31542744345893e 0x34cc41588432016 0x234c49d8afb110a 0x1a34347855f0b42) (w 0x2c741a28c050d06 0x1a0c4db4345893e 0xa0a1a2c3451366 0x198c04f83cf030e))) (q (q (w 0x2afc42d807309d2 0x318c654889d1136 0x398448989c51d12 0x123624f88db139a) (w 0x87e10f8629163d 0x226c10f8bf11cfd 0x2c74246855f15f6 0x295427a8345093e)) (q (w 0xbc41578d8d0eda 0xbdc38480d309b2 0x1e7e290871101ca 0x1e7c3218bf11315) (w 0x2a923cfc70905e2 0x20ac44d80731502 0x26fc77b886b95f6 0x13d43cf89b11382)))) (q (q (q (w 0x1c246c68a550eda 0xbc426c80d3163a 0x12a46db479f893e 0x228455f884709d2) (w 0x1a1c342889d1136 0x244c4e28ac918c6 0x236c4e68e611286 0x3c7251ec4f7093e)) (q (w 0x1a0c2af85a1204e 0x2c741a28a3d180a 0x204251ec4f7093e 0x19841e78411004a) (w 0x2afc42d8c3d09d2 0x318c44e889b16d2 0x25c45648e891582 0x27347308913138a))) (q (q (w 0x2a0627b849f11b6 0x10c620884311485 0x28c435286a705f5 0x9ec3c288110862) (w 0x251c4e38973201e 0x2d541d6809b043e 0x217453d8c3d123a 0x223c4488cf516d2)) (q (w 0x1c9c41588431136 0x2a042af8c1515f6 0x127c58e84f7147a 0x1e141c28c42843f) (w 0x1e742048d9f1bee 0x19842a485670646 0x1c9c39486ad1ece 0x9f413d8a6d10b6))))) (q (q (q (q (w 0x1a0c3a68ffb1136 0x25a44db834d0d46 0x240c49989b91366 0xbdc290821f1196) (w 0x2c7438880e50e12 0x34c3cf849f05e2 0x1a0c67b421f89b2 0x28f677b8e5f0863)) (q (w 0x27044dd896b137e 0x1e7c26c80d3043e 0x1e7e3b68c00843f 0x201c0cd83b50c49) (w 0x3e1c191879d1cca 0x216c32187291ece 0x158c2b2884f14da 0x1a0c5bc889d1136))) (q (q (w 0x26744d085a1163e 0x24ac4cc89a31fa2 0x1e7c10f899b1186 0x2c7438880e5050e) (w 0xa0a10fc4d901a6 0x2d404d88a70306 0x29ec48e8b55075a 0x223c4158b6919ea)) (q (w 0x157c60a872715f6 0x2c7427b8345091a 0xabc2908fef093e 0x21aa141c70905ce) (w 0x27044df8ef709ee 0xbdc17382831362 0x1c4407282870e12 0x34c24f821f163a)))) (q (q (q (w 0x34cc78e428389b2 0x3014469893b0b42 0x32a478e43458d06 0x22245278d270b42) (w 0x3fbc2af83450e4e 0x28f44b543459cc6 0x398c1a289c11376 0x87c26c80d30506)) (q (w 0x21a43228f7081a7 0x3c6c3b68d7d203e 0x87c38880e501a6 0x3592069c21f1cee) (w 0x1f7c262827d04f6 0x1445df421f96d2 0x1d3c5058b5480a3 0x3ac2141c55f0b42))) (q (q (w 0x10746cf43458a76 0x2e0a1dac7371bda 0xb5a246c28d06b2 0x30fc2a0453b8326) (w 0xd3415d48078a8e 0x3cac787874e90d7 0x1c143b98d8c9417 0x290e1498cd8947b)) (q (w 0x3c2a540c27103d9 0x2ade39587290d06 0x264a592ca4f1415 0x392418f4b838ca2) (w 0x30fe32189be9713 0x7b2621ceb7137d 0x3bca629c271037e 0x24ec4ff4c5586da))))))))) (q (q (q (q (q (q (q (q (w 0x266a4ffc8d31216 0x19447b84cd99fa2 0x349e28d85f099b7 0x2d2c19b8ded089e) (w 0x3f7a19bc7750ae6 0x1da3bac07d00fe 0x1dd40898f491e1a 0x35967568dfe9697)) (q (w 0x3d2a6c6c2550dd5 0x1de47fc4d9d9d5a 0xc626fbc0d31b6f 0x37fe13a82290466) (w 0x2b9a71fc6831e2d 0x2b3c3944df79bee 0x11242a14e478e9e 0xc366bc830d009e))) (q (q (w 0x2aba724c1f104c9 0xa4c03c4aaf852a 0x198a731cb890e2e 0x8bc38b4e658c0e) (w 0x34546c6836e9cff 0x37dc28b8a3a9b1b 0xbd45f340d381a6 0x34e38480d29477)) (q (w 0x18ea6fbc64310d1 0x368a744c63708fa 0x2cac31a4da388f2 0x1a643a24b2b8c76) (w 0xc3e3818f63061e 0x10743a283110a85 0xc3c38083390d2e 0x27c41058344861f)))) (q (q (q (w 0x15f46f68a070afe 0x63c78a8dd68623 0x36ea19cc637038e 0x38b4464434587ae) (w 0xf401f863a8d33 0x281e1438a329193 0x281a6ddc7051f9d 0x34c31d803d096e)) (q (w 0x3ade1cd803e9c5b 0x14fc2a081131656 0x115422686e69de7 0x43431b859504a6) (w 0xe6c79c85470d7e 0x232425b8ef31c5a 0x38b66dd8f4901a6 0x63c31d900307b9))) (q (q (w 0x44c0068f0f8642 0x741498af9002a 0x18f2716c0d31c5a 0x21d42af85a11946) (w 0x21cc00f803d007e 0x184c30a894910de 0x25c41d784e89947 0x131a1d7ce61136e)) (q (w 0x259278acc6f1f5a 0x35b278bc9991592 0x293c78b8f15016a 0x2adc447888916d2) (w 0x3fcc3848c6f075e 0xc8c1e18a33093a 0x2ed40de81c91792 0xf6c03d8fdd0526))))) (q (q (q (q (w 0x1af474489410c6a 0x328c716807f0102 0x35b66dd8f4901a6 0x227e330889f0e99) (w 0x2cac49a8a2d0c6d 0x12dc25c88c8945b 0x2e066e68b809c5b 0x373623c847516a1)) (q (w 0x165410b81430e2d 0x34c7168a068b2b 0x3c5627b89b68e2f 0x2682795c0df0e2d) (w 0xf343be4f4b9e2a 0x9a41358c8d0f32 0x13a416d837b019a 0x25744948f4b0952))) (q (q (w 0x250c48989a112e2 0x2adc73089b711b6 0x2afc53688470f2a 0x227444d88a11146) (w 0x28e41bd426b8e9a 0x225410f87950fa6 0x1ca43008a2f111e 0x2734602855f05b6)) (q (w 0x39744b989c712be 0x268c4dc88df122e 0xc8c6bc842d04d6 0x18ec350818f063e) (w 0x60c17b863513be 0x62c77a426b8526 0x2fc21e6c293063e 0x1b9a0ccc1990536)))) (q (q (q (w 0x125413a81990c66 0xc2c6bc8331061a 0x9ac1ee8ff5079a 0x44c50386f9093a) (w 0x35b41a08a2d1e9a 0x2be4149801d1b76 0x66679580d30e2e 0x1fc74481c906dd)) (q (w 0x35b438b8af90332 0x2e043bf419981a6 0x10542ca426b822a 0x9ac2a38bd30102) (w 0x184465181150efe 0x36ec0cc86fd0c2a 0x1c1419b419981a6 0x1c6428b83dc8537))) (q (q (w 0x82c34a8678861b 0x367437c830c866f 0x1acc5cb83371aca 0x36dc0e6430d8ef2) (w 0x3431d83cd86b6 0x3ce438c81130736 0x1bb435f85e9002e 0x1de4119804f0dca)) (q (w 0x9ac77988c91b3a 0x34c7168199061a 0xf361e6831a8b2b 0xf341468db70109) (w 0x2cac31d86bf0226 0x165406981990c6a 0xc6437d8718810b 0x2bcc1018a2d0bd2)))))) (q (q (q (q (q (w 0xf363bc807d04de 0xf3479c839b0109 0x23246ce8ef30b2a 0x34c1868e2d04d6) (w 0x1be46a940858332 0x2be400a8113100e 0x1de41868085003a 0x349a042c19901a6)) (q (w 0x1bac37182351d5a 0x2143bc86bd0926 0xaca042c19901a6 0x38941b782c5058e) (w 0x1ec35e84931e92 0x1de414d807f0102 0xd041a68f448567 0x1a8464b889b0e9a))) (q (q (w 0xf443a886f0c7a 0x9ac1ee8e1d1292 0x184c37f86fd0566 0x1c6c14d86110c2a) (w 0x1de437b87190a2e 0xf60698199010a 0x21623d847f0c69 0x25c20ccd0250641)) (q (w 0x3d2c1d7426b869a 0x226c5368ab70537 0x28bc4e642b38e96 0x281c24e82b3138e) (w 0x63c350863b0786 0xce41b5832303e2 0x5ac5f283211e1a 0x542dd811302da)))) (q (q (q (w 0x21438b829315f2 0xf42cb80d31b76 0xc361cc831e8567 0x5219ccb7f0e95) (w 0xa540cc43af95f2 0x6621e6c07d00ee 0x1de46a9451786de 0x10c22cac2b30dee)) (q (w 0x21bc00f88750abe 0x184c4a48e3910e6 0xa7438f44318c2a 0x4544888516853b) (w 0x1bfc01e85970862 0x34c15986110c2a 0x1b9a218c5951b76 0x9d40eb8517809e))) (q (q (w 0x18f40cc8bd30386 0x11cc23f81151d26 0x171c488890508f6 0x185430986ff007a) (w 0x36ec06982b30c22 0xf320ebc5950862 0x18440eb811302da 0xf415986130c2a)) (q (w 0xf6c31a403d81a6 0xd7c6d241d78d9e 0x1e41eb88f88567 0x1aec6eb44318da2) (w 0x1db478d8d7d0b2b 0x6622f4c03d01a6 0x44c1b0807d050e 0x18541498f0e8e2f))))) (q (q (q (q (w 0x39040068717003a 0x1fc2e183610226 0x36069803d0bd2 0x2ec201ec6c90cfd) (w 0x17a60e182eb1676 0x28ca242c6c90909 0x14545bb48738516 0x33fc33f49058e0e)) (q (w 0x3d6c03c491199da 0x244433d43a5874a 0x1c1c38a491199da 0x3f0c6d749498a2a) (w 0x4e409e84de93bf 0x5c01c41398302 0x185c7d04a078026 0x1b2c2118f990a8e))) (q (q (w 0x1d92519c4b10b82 0x37347c54a3986c6 0x28aa5bbcbf91e4e 0x1db438d4b7f8d76) (w 0x2e0630983dc8e37 0x18d2646c6cf17f9 0xe6c47c4c9787ba 0x1d940b288070a8e)) (q (w 0xcc4115831e99ff 0x375a693c2871d2a 0x75c79c4b919722 0x1745e74d538c26) (w 0x35b66de8429100e 0x9bc24d85170639 0x37442bb85370406 0x270c34189c88407)))) (q (q (q (w 0x1d641018f40863b 0x16e435d8b911bae 0x80e25885c10b86 0x145e6d18615083d) (w 0xa343678f770f2d 0xacc1578e1306ba 0x75e30981d69723 0x9cc373823b1cfd)) (q (w 0x11bc23a863d039a 0x367603d81150a8e 0x6f46ddcc9d1d7d 0x37446ce86150c6e) (w 0x145a6e6cdd70962 0x75c6e6853f0efe 0x1aec3b283611bae 0x12c410182b31722))) (q (q (w 0x33b46a94203920a 0x36ca28bc2b31d7a 0x23e46cd8079022a 0x3a2c35d8b2b1bae) (w 0x145c2e085c3075e 0x80e258820319da 0x25a228bc70b1bd1 0x2e0431e4b919732)) (q (w 0x2e0636881c10c6e 0x36ea501c7691405 0x17046eb8d539702 0x366e35d89050b86) (w 0x28b26d9cb3112fd 0x150458181650dee 0x1bdc6d14dbb8962 0x12c429f8b031b76))))))) (q (q (q (q (q (q (w 0x36ee35d87649607 0x12c429f8ced1606 0x2e02581cd9b0406 0x380a5c0c367191a) (w 0x11d431e4dcd85d2 0x2e041b181c31bae 0x1fc67f4b818eca 0x97c1ee863c9bd3)) (q (w 0x39763b28367191a 0x28b26a7c01b1a9e 0x1d946468e5d0c26 0xd8c5bb8dd69cbb) (w 0x1d946f48d4f1cba 0x15dc6cd82030962 0x2c0e35d8b030af2 0x390474c8f57192d))) (q (q (w 0x184410184b11b36 0x1b9a101cb030d8a 0x222c66b42298452 0x83473c83189607) (w 0x26ea106c293002a 0x19344c64b779fa6 0x80c6a7c641192f 0x80e10189051e42)) (q (w 0x3aca6cdc04301d1 0x2b8c4b54de98a92 0x69c0f74e7f8c82 0x190c4c84e9384e6) (w 0x3ecc177895a9d5b 0x3afe17282d09d7b 0x28ca114c2290cf5 0x28ce3658423146e)))) (q (q (q (w 0x10740838be30221 0x3bce299853f0a82 0x32ea763ca091d8d 0x17544db4ef59f5e) (w 0x10f421b85d49e1f 0x3c6e1cd8c08887b 0x832790c2871e7d 0x3d64101420d9af2)) (q (w 0x3cae2588f829e4f 0x3ce61b081131a45 0x17420c8077022d 0x1fc2118bf8822f) (w 0x28cc7d780128833 0x372e0278dca9467 0x29c26f83f30c69 0x12c43088a0f1162))) (q (q (w 0x170c00986cd0406 0x1c3c0c840a78b82 0xba40208c528323 0x22c661d895a87e7) (w 0xa3c16b4c3b8f06 0x9927a2c363038a 0x3c820e2c363038a 0x3acc7874f2186be)) (q (w 0x21e44408a6d108e 0x17545b98eb29e1f 0x3c3c38989b51392 0x3c3e35d863c96e7) (w 0x2fca795cf2b0405 0x1b9c69e88fd07f6 0x9bc1008dcb038a 0x3c04795857b1ba2))))) (q (q (q (q (w 0x1b0c03c8289041a 0xee438785c30b82 0x7161018f27077a 0xfc3208f0f10d1) (w 0x71459e892d002a 0x80c4828f270772 0x1b9a0e2c5c30b82 0x18f413283f1045e)) (q (w 0x1b0c1b18fbd0396 0x374413784d50406 0x2c3413c85ce8403 0x270c4c089c912de) (w 0x3c3c0d58b731842 0x120c1f888f516d6 0x371437380cb05b2 0x1e441378dcb0166))) (q (q (w 0x374429b8f210402 0x144c7c181390a92 0x4c36185970962 0x80c79385c10b86) (w 0xa2c38789051406 0x1d9209cc1c50182 0x70c6ec41c586c2 0x8360208bf28403)) (q (w 0x8be6eb8ed11975 0x60401c803b17e5 0x349c79c81a5022a 0x1c3c10182871d2a) (w 0x9bc1fd86e687e3 0x2bc5a38bf31b96 0x37442bd870f0302 0x35b440384d70aee)))) (q (q (q (w 0x1d92057c4b10772 0xfc425880af1d3a 0x80c79383b909ae 0x3cac2bd8dd10aee) (w 0x135c1f88bfd0272 0x15dc1018f270772 0x4e4795857b1ba2 0x1e0c75e8980815f)) (q (w 0x332c6f4888f0ed6 0x36f409888ed0f22 0x3b2436186c10a8e 0x133c25880af0d76) (w 0x135c1f889051406 0x15dc1018f270772 0x4e4795857b1ba2 0x3a742488b46815f))) (q (q (w 0x12c451c87650dce 0x39bc29d41318406 0x3b24360861b1b7a 0x372c7f181310d76) (w 0xfc405782851e5e 0x15dc79383b909ae 0x12c4795857b1ba2 0x2be38781390406)) (q (w 0x19e2098cdd71da1 0x3b3a09cc6dd04a2 0x5423443fb97c6 0x14d461544698026) (w 0x10c478d44cf9ba2 0x138c7ad83a51d86 0x12c44848d6f0406 0x9bc60f43a58e1e)))))) (q (q (q (q (q (w 0x30ea26acbe300c2 0x42c2a2866b1c22 0x29c26f83f909aa 0xee403c80c111ea) (w 0x115c35a8909074a 0x80c48280af0e1e 0x29e05784cf0962 0x1ad405381311679)) (q (w 0x170c2e08905015e 0x39043088a2c814f 0x1e2098c07d0102 0x137c26a810b1212) (w 0x1504099870f1f76 0x80c22b84b10a66 0x2bc35a8d6f00fa 0x3bf475e4133814e))) (q (q (w 0x371466587831302 0x6041fd86ff0f22 0x4c409985490af6 0x280c03e8d6f1472) (w 0x80c05784570d6a 0x8ba099c0a7120a 0x3bcc09989ef120a 0x12c405780a70d6a)) (q (w 0xe963248f70845f 0x8a21fcc6111281 0x100a114c4910846 0x281c01f84d709a6) (w 0x280c7d78a3307e2 0x32447c4813308ae 0x37442bd8be30452 0x80c05786b5045e)))) (q (q (q (w 0xb7c7498f7087e3 0x23a4548871305b2 0x281c6d78a77111e 0x280c65d8013169a) (w 0x32447c485490266 0x37442bd8be30452 0x2bc35a8905045e 0x1d92099c3f10406)) (q (w 0xa2c06080b302d2 0x12c409980770222 0x3e24053820308ae 0x1ad42bd8be31922) (w 0x29e1178dd1015e 0x29c2dc87711ebd 0x99c72440a78406 0x3065c8897a815f))) (q (q (w 0x25d2088c7092005 0x34244d041338c9a 0x2062101c99f133a 0xc9c68442298e1a) (w 0x25444d0822f85be 0xfc64cf899d12ee 0x367a1fdc5c11aa5 0x1254373804f0892)) (q (w 0x2abc54382511af2 0x100e361835f022a 0xb6416e8e1512c9 0x25dc4d083270406) (w 0xb744b84457933e 0x220450988dd099f 0x3394415880314da 0x35ec1e18fe109a7))))) (q (q (q (q (w 0x25545e2894c89ab 0x18d42fe8cd70c9e 0x3392269c4d30786 0x1c4c26bc8771572) (w 0x385478782d90786 0x1b0c26a84d30396 0x26043008bc489a7 0x134c4e189b51392)) (q (w 0xa2c20189cf08ae 0x8a41fd8af90862 0x266a1fdc0a70b2e 0x379a218c99f1776) (w 0xfec21841bf837e 0xfec6a74431814e 0x403c195812688af 0x2afc53688450e56))) (q (q (w 0x27242af8b0f1056 0x243c4da89bd1322 0x165c218845711ae 0x8a41fd89cf047e) (w 0xf3c3be4127814e 0x115e76a8f368863 0x21e45368ecd0c82 0xa8469f44d3976e)) (q (w 0x6e4814831900ba 0x2f9c74981ef04b2 0x9c40df80db0082 0x134c46e82d90f06) (w 0x170c1438403176e 0x40441af812707f6 0xf444f941b9814e 0x30f467285d5201e)))) (q (q (q (w 0x224c5b48abf108e 0x157c24f8dc1111e 0x26d44de899f1392 0x6e4487893f1386) (w 0x273c11f85972022 0x49c1f083fb014e 0x2cd40fd83068373 0x6fe3df86f30956)) (q (w 0x13a4140827f0861 0x1a243cc81bf1066 0x2ae45d6862f0d16 0x21dc5488a6d0fde) (w 0x25420dfc32710f2 0x2b8c16f896507e6 0x25dc4d081bf0e26 0x26644ce8e6b1336))) (q (q (w 0x6fe461892b11f6 0x9fc35685671e85 0x25ec4db8fa70c5e 0x3efc1b18ebe83df) (w 0x1e62150c2770196 0x12a480787a50656 0x24743f1843d0abe 0x27c0f782a10abe)) (q (w 0x127c11f86071066 0x295c53d803714da 0x2f120f7c3cf07a2 0x26cc4bf89c50bfe) (w 0x310c6868f6b03de 0x135c5368ab9108e 0x7be43c88771102 0xb7c4b583f312ad)))))))) (q (q (q (q (q (q (q (w 0x29b450942a185ba 0x237432082a0860f 0x148411481bf03de 0x39409389cf0b2e) (w 0x49e1fd80a70372 0x18f45ce83f515e5 0x97c12a8c890e32 0x49c069901d0eda)) (q (w 0x49e2e080a70d86 0x256a0dcc2dd1859 0x28fc76581ab18d6 0x25bc27483430786) (w 0x6fe55c89f70c22 0x7be36687691f71 0x1a0433c825915b9 0x254419382df1116))) (q (q (w 0x35bc05389a112ee 0x7bc3088aad0d9a 0x18dc0e589d687eb 0xfd426b871305ba) (w 0x184455686cd0b2e 0xfd60938b970786 0x29dc4448cd3037d 0x26044e4849f0abe)) (q (w 0x7bc1fa89b5133e 0x1b346b785970c22 0x6fe05389cf024e 0x29da0f7c1ef024d) (w 0x25aa1fac9711e5a 0x190462183fb91ce 0x35bc5db80e48807 0x147a218c0a7024e)))) (q (q (q (w 0xb9470f80b50196 0x2d5468687130542 0x223c5b48abf1522 0x19044e78c431dee) (w 0x7bc201843106c6 0x35bc4e781bf01ca 0x6fe0538597024e 0x28b20f7c6411361)) (q (w 0x34c30885c30b82 0x184424242a1814e 0x134e19487fa8863 0x407226ac03310f5) (w 0x49e09381bf0542 0x49c2e185c10b29 0xa8652e8f70837f 0x170c59e81bf1da1))) (q (q (w 0x34a0dfc1270b82 0x170c09381bf0b2a 0xbfa093c0a70b82 0x6fe192837b0436) (w 0x288217fcbcb12b5 0x400226bc1270d86 0x1844194451f84f2 0x2b8c13c820310f2)) (q (w 0x25dc4b2832705ba 0x22ac7df42039342 0x21e443b8a6d1426 0x39745f38f1e8a6b) (w 0x310229bc71305b2 0xc7424f86010abe 0x26044e189c912de 0x14d429b89b5133e))))) (q (q (q (q (w 0xd8c12f82550262 0x49c6d282b30da2 0x29c26b89cf00fa 0x97e2d188bc8263) (w 0x4c429bc0a7176d 0xfec22b89be8a77 0x28e46b783fb8c82 0x273c29d81270d86)) (q (w 0x115e09880a709ae 0x273c3618a390805 0x49c22b80a709ae 0x2c6c49244578262) (w 0x2afc10f825f05f6 0x3054447827d04f6 0x243c46b831d1b82 0x181c24f855f127e))) (q (q (w 0x25bc12fc9c91386 0x267c6b786c31472 0x115c4da89bd01ca 0x29c4e784d70262) (w 0xaea098c23f024e 0x1a2434583030faa 0x1b4c44587ef13ee 0x9e416e887910ee)) (q (w 0x26744b2832715c6 0x230c49589a112ee 0x135e1938c9888af 0x25ea29dca6d0fde) (w 0x28aa2cac9770a0a 0x4c406986d1024e 0xec44c84131814e 0x18540de8e888b47)))) (q (q (q (w 0x167e2cf8ce48b83 0x1e943be80cd0051 0xdc019861e8053 0xa1406b8ebe8b9f) (w 0xf461e8859e8c37 0x18b415c83cf0049 0x187e11582168b3f 0x1dfc20f81bd1bb1)) (q (w 0x19342a48951130e 0x21e45368b0d0c9e 0x26744b28fa915c6 0x1aec3b280a71342) (w 0x33405b462d824e 0x1e743da80250576 0x30f469b83ad0f12 0x19ae5368a57093e))) (q (q (w 0x2e1c20046d1824a 0x3a0402083d90922 0x335c32685c11326 0x107a3eac127014e) (w 0x15244aa877f0b82 0x37040938b0d0c9e 0x375c571887914da 0x4c4093876506c2)) (q (w 0x1ec6ce8f3c883f 0x193c4a585c11ac2 0xd846eb81d7083e 0x4c435d81270eca) (w 0x10041d3891c883f 0x295c02083d90922 0x193443c8959131e 0x26cc4b68ae30c9e)))))) (q (q (q (q (q (w 0xd846eb87d5083e 0x4c435d81270eca 0x29c11489cf0c5a 0x18dc0de8f1e883f) (w 0x1c4c67f86fd1c5a 0x1aec3b283670a6a 0x4c4093841f191a 0x107e0538229139e)) (q (w 0x273c11483fb0a6d 0xc6a1fdc41f014e 0x115a20fc11306c2 0x1e0a22bc9771dae) (w 0xc840c7882905c6 0x1b043cb87170226 0x384c1ae828d0d76 0xfec1578131024e))) (q (q (w 0x35606a8e1c8a6b 0xfc429bcaa11552 0x273c5db80a70d76 0x8a429a83fb014e) (w 0x1e64113895c87e3 0xeb47c28e430402 0x30f441281250762 0x9fc52b8a6d0f2a)) (q (w 0x21e443f88771106 0x250c24f87130872 0x260c4db891311b6 0x2a842e08ec48c5b) (w 0x3a0a38bc2df12ba 0xd9410085c11702 0x152466b85c18eca 0xd044e288ab0c5a)))) (q (q (q (w 0xd945a681d70e2e 0x4c409386bb0eca 0xfec05389cf014e 0x18b61f882290a6a) (w 0x380c37e8b811b79 0x1d941b28aa90402 0x229a38bc1d71d42 0x32723bfc6f70c2a)) (q (w 0xb6438b877f1baa 0x2a441618713016a 0x29c509888f16d2 0xd946eb81d71d42) (w 0x4c435d81270eca 0x170411789548587 0x1524785855f1dda 0x1d941b28dd70586))) (q (q (w 0x4c4093862d0d76 0x14d41fd80a7139e 0x3b34117c3f10452 0x29c18342c38452) (w 0x21a41b2861a860f 0x34427745c18c82 0x1e1c40587bb07a6 0xeb4140827f0016)) (q (w 0x209458e87d90c9a 0x20ac4218b69201e 0x25f4183888f1112 0x241c4d88ef71886) (w 0x127c15780a7119e 0x4c42e0864108b2 0xfec0538229139e 0xb0c29a822f07e2))))) (q (q (q (q (w 0x29b418e8726845f 0x2724053899f0abe 0x1e740fa86648587 0x20940928c3d195e) (w 0x2da442e881105f6 0x18044478891043e 0x243c46b831d1b82 0x270c24f855f127e)) (q (w 0x12446c343079392 0x13bc1d385a30786 0x256c5b482b1104a 0xb6c44788890fb2) (w 0x11641838dc10c02 0xd741b0896f1976 0x1fec4e1849f0a42 0xb0c421900f1056))) (q (q (w 0x267c4e4855f0262 0x29c4e7822f136a 0x49c1148dbb0682 0x2640fd8c50860f) (w 0xc0c180860d023e 0x243c46b896f04f2 0x8043bf8dd487e3 0xfee14283650b46)) (q (w 0x168c1fd82c51bb5 0x2d41f883651976 0x2da43f68b55104a 0xc9c53b888f1112) (w 0x36ec1a083071302 0x27244e1899f0abe 0x273c114822f136a 0xb160938131014e)))) (q (q (q (w 0x2174350831d1cc9 0x7c43f188910eca 0xd8420f83210646 0x4c40938cbb0226) (w 0x29c4cf89b50abe 0xc1e14389c91386 0x20944088caf1461 0x22445b4821f10ba)) (q (w 0x97c6e086a7111e 0x127c2af890f11ae 0x14844e186071392 0xb0c41589bd07a2) (w 0x8bc4cf8229136a 0x97e05389cf058a 0x25bc70986c1060d 0xb144de80e504be))) (q (q (w 0x8a409380a7045e 0xa4066824a8453 0xa63ce87990f0a 0x3d8c399820b0cf5) (w 0x108c51b8e811d06 0x49c7db8228845f 0x97e188830e8497 0x97c03b8671155d)) (q (w 0x97e08985eb1e1a 0x8be365822f0eb9 0x8a4161c6b50ec9 0x1fdc33542c5824e) (w 0x5400b88350062 0x27dc24f87310026 0x220c3ca812510ee 0x295c48e82dd0682))))))) (q (q (q (q (q (w 0x29c7d48ae310f2 0x34847c08361169a 0x217c0098017002a 0x92c09889cf169a) (w 0xb161628361014e 0x1bdc37f81151c09 0x28dc7408f570a8e 0x49c16286cb0846)) (q (w 0x2d2c3cb42c58452 0xc1e157835d08be 0xb12187c6171421 0x4c4093824b060e) (w 0x97c0e242c58452 0x8bc65d877506c2 0x1841878870838b 0x151c5e9810d022a))) (q (q (w 0x108c51b8e811d06 0xb140e28ef50d96 0x8a40988127014e 0x39c47e28546838b) (w 0x18441b2893c845f 0x18da12fce410d8a 0xa6473342c59436 0x7360c781cc8533)) (q (w 0x27dc3ca86d11239 0x21dc441873114ae 0x258457182dd10f2 0x23cc49189831dda) (w 0xc1e24f897b1176 0x29b44fb81b907e9 0x2f2a0dcc87910ee 0xb6478f81bd1f96)))) (q (q (q (w 0x6ac18381b90e26 0x80c5cb863707ba 0xd0474c8c0b02be 0x39043628611127a) (w 0x8a44e78131024e 0x6e6053824b038a 0x7140dc89cf0805 0x3b420dcc0a70496)) (q (w 0x6e412f82c306ca 0x6e609381310452 0x7140dc8e8f08bd 0x3f0416242038452) (w 0xb0e2118611146a 0x1be425c8ea90531 0x19fc7ab802d1412 0xb621186cb00fe))) (q (q (w 0x2f4c0858be31b59 0x29c20c89ef0a8e 0xb2085c4230d96 0x80c750810b0dfa) (w 0x92c0dc845f1d32 0x7141148131024e 0x27c40618144805b 0x3abc6988fc51f8e)) (q (w 0x1b14117841d0e1a 0x32ec0b2815f1d32 0xbfa085c6111c82 0x2d5416c82db016a) (w 0x6ac1ee8b69172a 0x29dc31b8635111e 0x2724194855f0fca 0x57c4b782790216))))) (q (q (q (q (w 0x4c465d825f02d2 0x26044cf89b5139e 0x3a641a086c50c22 0x29c01680e51c82) (w 0xb0c11481c5024e 0x71401680e50d8a 0x79a016c0a70452 0x6f456e40e585de)) (q (w 0x4c608988068217 0x10a20dccc67016d 0x201c5fc8013022e 0x1db401641178026) (w 0x80e1cd83dc838b 0x49c0e2889701a5 0x3ec2016c0a7005a 0x170c5b041278d86))) (q (q (w 0x8a63008d48838b 0x182c014806d07cd 0x127c27d84390c12 0x8be3b8802c80db) (w 0x8bc125c6c30eb9 0xae214cc02d0b72 0x2c52161c83310a6 0x2c8a162c02d0b72)) (q (w 0x59473886f9144e 0x16e43b085731b32 0x79476842ff805a 0xbfc14c802d058a) (w 0xb42dc8896858b 0x8bc1628ecd05ff 0xc1e0bb8380858b 0x5c009801510d9)))) (q (q (q (w 0xc461ae8760861f 0x167c1e782b71ab5 0xade27d849f004a 0xca6344868b0f39) (w 0x1c9c19585670f39 0xca635683291116 0xa6480f82ff1da1 0xf461178d7d045e)) (q (w 0x261a17fc22f05fd 0x115c280817d15c2 0x19044b543e7a032 0x223c5488e7e87e3) (w 0xb42dc875c87eb 0x100e28f897c87f7 0x100c30382b719e5 0x2b9467a8f730652))) (q (w 0x215c4fb8ab90f2a 0x21dc4418a5714da 0xb74571887910fe 0xd041f884fb093e) (w 0x14841f383fb0d42 0x29c01685b90e46 0xade01685b90ec2 0x0))))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(5,15089733908562725355524),(6,136903896236219),(7,136904298922168),(8,188186834760201105790816354310),(9,113261375897747),(10,113261375938718),(11,113262785314974),(15,954869784503271508),(16,9445746397716005126177),(18,1032561981787847661557481783300),(20,17176050708345541087029728366993293368103194941133590364209156),(21,905332389907071057),(22,17114595547),(23,208922041360492),(24,106663500726279),(28,106663500726409),(29,106663500767378),(30,8671010170415783207082),(31,109414427410578),(33,13423149193),(38,15089778950057228369924),(39,15906611389),(40,38387342839918694712909846),(41,94569275646117),(42,1153061708313141455),(43,176480005750843),(44,1878054926387961875),(48,13691617436),(54,255943100646749005804041409061961417100869100539789316),(55,4650225346454036132294450151205226163478855686),(56,57430765657770610801311909),(57,1540300898059329558),(58,136901949841574),(59,106663500832914),(60,106664373272722),(61,113812473921682),(65,139100771614868),(66,127008761438415),(70,16711753897),(71,1369127825113989160),(72,16711753911),(73,1441211807900737568),(81,106663500767381),(83,17114554581),(84,8781713157805590405283),(86,136903493492905),(87,8781505959233354866731),(91,151734483853330),(96,93700015999248375610802214),(104,1252030385236402194),(105,136904634491092),(106,127008828219543),(109,100066162565266),(111,129207314636963),(112,1540284404982284310),(113,307032101584110996091390001156),(114,96768366002340),(115,1724175665335251888982071854546948),(121,1121513417418801288),(128,14351972229807048187922),(133,1148544913740472483),(136,2040009),(139,38884422113922013366729160202778853534),(142,7140240105511744186182476296159264),(145,3858156880637391879129872562009310750438457350),(146,102770500979814154577051677),(147,140754602614959),(150,1243046825682968594),(152,579423041849166354041236054175),(153,109963646017594),(156,9482698439805808025775),(167,210015244001311),(169,117110606356664),(171,115465033918152339146555423),(174,122608030015637),(187,1297089471455674396),(192,123156108132508),(200,117109935120548),(204,70729171052474814881349786),(206,1013420430366113928),(208,1315075283132653602),(212,94569275629730),(216,1396172513293557801),(219,10847144907794660253730),(220,155582774550546),(223,792376528107145132633334587418),(226,1153061707037728927),(230,819750801170038951),(231,1035923583082487970),(232,1035927981531652258),(235,140203236384963),(241,119988322814695694584037380),(242,140204712927439),(244,136350717116519),(247,126458870571104),(249,4685914399168258334775),(256,9408879922918737764521),(257,113263322398919),(262,7859218291844841652372),(263,1058459173606678686),(270,114859537981652103437107245),(271,69958675637457903765516631982135623684),(272,4686036005154961473596),(275,1914088669464338473),(276,209464146411570),(279,17249067227),(288,3568263526443546791099684667418792828747341842),(290,1342104577746755623),(291,6369414459848786694579663816376346),(293,140754602934447),(294,1441185969377509405),(303,77077692010600826915971246),(309,1135007170179334207),(310,1369121227842879528),(314,97318457409704),(321,38388006895680451756146708),(331,9335070431924901658807),(332,17114554543),(333,5152356028814992256972597110652998),(334,1121530462130905237),(336,62266432002201985425260584),(337,103366442385556),(342,1071985919434055854),(345,1148544913472184495),(347,2854842512310763492546937497347695083686666347),(352,14130485213878339026966),(353,8458532399486712534718189014540338),(354,1148546562537783417),(381,14610172612439680614406),(383,17114652891),(387,792368671343709745354696278044),(390,6936818042712920203418),(391,1053955574180593770),(392,1153061707239088311),(398,1135043461243666541),(407,139104060407995),(411,1071985919098577069),(412,4686036005155095937084),(418,8523301092793513304232),(427,115463853326510728799469599),(436,139650796044470),(437,1040435979809480854),(440,572025880273756245),(449,175925887434769),(451,1540282755513360451),(455,3652793136153727483908),(456,129208120033446),(460,11476992165),(463,1765455589385273416),(466,7600842277073078657127),(469,8228103644170304176287),(471,127007418769566),(474,77682819021207543148404883),(479,112163609419970),(480,7969948313477736579208),(483,1540282755513393219),(484,12618144951954024554569),(485,8781713142958693646504),(486,70729318639943150436868250),(488,140202430914681),(489,12027736546106405347394),(494,113263121064130),(495,126457663250626),(498,106389051217826614434390085),(501,106389051217826615441039431),(504,126456051998774),(505,110513200947369),(506,1715997914080157784),(508,8781708652005261951134),(511,69520023853916902279889046),(536,129208119845033),(540,544989436686303282),(542,12986944728738331992133),(564,8670897562831033712761),(565,63477574189989475275853967130372931650),(568,114912388505794),(578,1058472921193111721),(579,9445746397716005167305),(580,1513254010252525640),(582,842274297670394025),(589,1008921229322191048),(596,12986944728738332057629),(599,14647124667723489001476),(605,119860996235427),(615,1135007169977983033),(616,1720444883154198583),(617,794829444978468803804045729842),(618,23576045938027306615455760),(619,7708093142835769588253441504272434),(620,16980582619),(643,1008922878186299481),(651,1148557007966085307),(665,1058467972988494019),(667,130857387352233),(669,1032509096227615490115235176498),(670,4612231013362437890104),(688,10441334570166161858626),(693,1947341606001797778061369811271684),(714,8265096210405583953978),(721,1117002666804420677),(722,115465402853035462873514063),(727,1720444883556851791),(742,37783396411924394239557688),(743,188022394626055),(744,32341496072070405642625050),(750,1153061709319930076),(751,1071986469458731210),(754,1004406083547381919),(756,9187519004478375608489),(762,1062978719441445059),(781,12752183455),(783,1053937981793280162),(785,11806479191216153272361),(789,7748194941938723084544490053500978),(791,208915598770235),(792,130304477339796),(796,12987079838376689074256),(815,210015244632123),(844,69823804938916539466498194),(854,208915598581789),(873,1697925783156621341),(890,237501088940082),(906,16712106200),(909,140204444647608),(910,12654903335411828588576),(919,1540297599524495382),(920,36573400640615597048528916),(924,14130620340011451170884),(925,1139541012685193394),(937,38387453497865138430525490),(949,3449143),(951,140204444491992),(954,8670969634170376511647),(958,14351864145614343290884),(959,8523418180336242458772),(960,14499438098204019703812),(961,15436415097),(962,14647012050793696116740),(963,14794586003383372529668),(964,14794631044877875544068),(965,15089787958356128956422),(966,134155586912443),(967,9335052420825128517834),(968,117111478624416),(969,1585320401255964752),(970,3547457),(971,9408767321931125080118),(972,14315015698961427202052),(973,14499483139698522718212),(974,14610163604140780027908),(975,17114800297),(976,14942204997467551956996),(977,127243058445614023782727747),(978,14351918195407746891782),(979,1396148323836420118),(980,13909259411126936551492),(981,233103042428978),(982,7748194937405214223364851924860934),(983,12544348973408136634373),(985,3252501),(987,3350805),(988,3186967),(990,3350807),(991,3186971),(992,210022760964158),(998,3252517),(999,3186983),(1000,3186987),(1004,227055728476210),(1007,231453774987314),(1008,235302065684530),(1011,3137847),(1012,3547447),(1014,3383611),(1015,3416379),(1017,3547451),(1018,878304192523108507),(1019,106663500726277),(1023,1950092727538876448),(1024,3383643),(1025,3514711),(1026,3514715),(1028,3252551),(1030,3187019),(1031,3219787),(1033,990912328840634522),(1040,1071983720075174051),(1041,210015244476478),(1042,1531274456747122756),(1043,188421),(1044,1148520721666203814),(1046,29622150964806124059451447),(1048,3416411),(1049,229254751731762),(1050,106663500726289),(1052,855785096552456355),(1054,1270064574820999191),(1055,1720444883153960991),(1059,3514721),(1060,981891382267494490),(1062,3416421),(1063,3449189),(1064,129756332163183),(1067,3481959),(1068,3383659),(1069,3416427),(1070,3481963),(1071,927841590474686518),(1072,873800593164091450),(1073,1441211808303480877),(1075,873790697559441448),(1076,1035941175671111782),(1077,11437553313642615029782),(1079,1144020968852832382),(1080,1116999371088609400),(1081,136904365981843),(1082,1135013769598091388),(1085,193134968324319695793813585926),(1086,873798394140835894),(1090,463922444840378441),(1091,3800299527601094262825),(1093,4612231013361833705528),(1094,1071985919098699949),(1099,140754603008222),(1100,2213875031462952386601),(1103,38387453542908282603651134),(1107,9002839868169507848340),(1108,517250301749771223843806740208948506312708),(1109,138554169589859),(1110,106390158162085375443140688),(1111,7416419872881476010017),(1112,136354878259320),(1113,117110606282916),(1114,1540300897656700950),(1116,1720444883825385534),(1120,12986944727638820249631),(1122,1540284404982284358),(1124,1040455771756970130),(1126,1540287703919845449),(1128,1062978720179699914),(1130,1062978720179380399),(1132,140204712640687),(1134,206716306890808),(1136,1153061708111863998),(1137,17613853160288775911932482322849480708),(1138,1967586873171628421755029856239620),(1140,8265015132419829735513),(1144,8781713157805590323373),(1146,15168348307),(1148,130857387475139),(1152,1099007515990450354),(1154,17114800341),(1156,134156190892195),(1158,9187325323305381281940),(1160,1071985917353828522),(1162,1720444882952609847),(1164,1720477324451766366),(1166,1531292599292960836),(1168,11437553315291949621286),(1172,103372529658063901541802006),(1174,113261375971486),(1176,981897980142665818),(1178,113262516822174),(1180,8228103641420921094303),(1182,8781690634858308944030),(1184,8781690634857973399710),(1186,972891332455989384),(1188,2040021),(1191,2040033),(1255,136354475966553),(1256,1098981675118133305),(1257,900819989153128502),(1258,123158725075033),(1260,1098997070630109380),(1261,13873068559296700874808),(1262,1040440377856123049),(1263,7600896327966262542399),(1264,3121493),(1265,207266331328604),(1266,14462598659850004201478),(1267,1582191371073917402547305542893572),(1268,2089281327771555914135819929124868),(1269,1008922878186094661),(1270,1139540462862508220),(1272,139104127639708),(1274,2761035),(1275,3383607),(1276,1541626551262151142884897198227460),(1277,4686036004055785627703),(1278,1062978719374139562),(1279,579387977797812130688010534940),(1280,8781708649255677542556),(1282,1139541013624758459),(1284,102266259726501),(1285,14094366441082954178654),(1286,140204713009342),(1287,1099007517198532786),(1289,114857251076368393546711165),(1290,3468402265407330238484),(1291,1860056470998630479),(1292,544759813722670512407171031194),(1293,102266125508775),(1294,841872978125859563940730282035),(1295,1540292101362303055),(1296,140204713033950),(1297,140204712902863),(1298,7748737161489540230007468514304082),(1300,1099007516393103538),(1301,140204444598494),(1302,1040455772562514078),(1303,563010433741979690),(1304,1630371791967707210),(1306,129208120066218),(1307,1071985917487964323),(1309,1121506819946389670),(1310,139104932520105),(1311,1148547113099509926),(1312,1531273906991308805),(1313,1099007515789058211),(1314,1540287703517167695),(1315,3137879),(1316,1062978718233223331),(1317,1153058410180911317),(1318,1711436584387829820),(1319,3383679),(1320,3137913),(1321,136905573990569),(1322,16711876777),(1323,3416405),(1324,12544222869869992517705),(1325,29622077177831479294066738),(1327,210564597612600),(1328,228706539470904),(1329,128656686538949),(1330,15436029957),(1331,1720444883154198590),(1332,136905573990583),(1333,16711876791),(1334,3416445),(1335,3121529),(1336,140754603008190),(1337,210015244394575),(1338,73752592536779443454714051),(1339,208915598639163),(1340,136901949841558),(1342,17181909175),(1343,139100973129882),(1344,828758550046359688),(1345,4686017983609357975608),(1346,3219739),(1347,104466222637210),(1348,210015244378174),(1349,1144036913717887150),(1350,4685936917166395187255),(1351,4464508416693807546400),(1352,3449209),(1353,2629943),(1354,13208440772759499882534),(1355,16980484252),(1356,1071983720075485385),(1357,1116992771199557683),(1358,945892580172066512959607341117),(1359,194072326029406),(1360,127005875314838),(1361,1013428676904665224),(1362,210015244525630),(1363,1148521271623344282),(1365,2040024),(1366,127008761045161),(1368,436899197338910793),(1369,71939794188723605458084010),(1370,1558298803558899738),(1371,114857251076368393546211388),(1372,3383639),(1373,136905573728345),(1374,1535779155886096454),(1375,3449175),(1376,572013783431135311),(1377,38386973864501525139210302),(1378,4685936918815662743614),(1379,210015244501047),(1380,210015244525623),(1381,972888033584619591),(1382,140204444573918),(1383,3137917),(1384,4686036005156035461182),(1385,1697908742471434310),(1386,2097401),(1387,208922041360443),(1388,128651249950725),(1389,1720444883153936439),(1390,140203236540582),(1391,1099007517198532795),(1392,1153045214564786336),(1393,206716306915383),(1394,186925097590789),(1395,15436677288),(1396,8670987650768714547362),(1397,73753109108662251763941538),(1398,139651399532585),(1399,1153061708111864030),(1400,1071985919097937995),(1401,1153048512159940783),(1402,121510263562434),(1403,1067481769648562348),(1404,15503581347),(1405,8458368975077117662054870906740818),(1406,136355481845859),(1407,130305551278274),(1408,140754468643004),(1409,76168525286725338861633592),(1410,9002835358522230890644),(1411,14228742341),(1412,38365611197765780921311502653806152128594427559940),(1413,218254937333778),(1414,208915598762076),(1416,30830375736082308503060484),(1417,11437526295343385591830),(1418,140204712976606),(1419,7969822202240259309704),(1420,569483248557709473859642834972),(1422,15705358435),(1423,210015244632161),(1424,112161730027669),(1426,15238064573652946378846),(1427,104466222637083),(1428,126458468302938),(1429,1040455772562571422),(1430,972888033719287877),(1431,12544276913065319637074),(1432,208915598762044),(1433,139104933019832),(1435,206720602153048),(1436,3088727),(1437,69823804871354847736512678),(1439,71032472490597288967921810),(1440,8265114223706931101832),(1441,1148557009576886460),(1442,1720444883154198587),(1444,138549740404839),(1446,1135020367473262716),(1447,127006882062499),(1448,1071983718196240547),(1449,1099002567986733239),(1450,1531274456747122708),(1451,140754200461481),(1452,1153061708111470767),(1453,71335294326897291684176051),(1454,1153061708111790287),(1455,16980582569),(1457,1148621784530956305530162444867750727115653124),(1458,72241988714110318246510746),(1459,114854963468408778415644764),(1460,3449173),(1462,7342349128574266130488),(1463,616563659809352239834249511062),(1464,106389051217826615440957501),(1466,37782510954696409776357408),(1467,1053968770065039466),(1468,4686036005155968368732),(1469,1715905546915610656),(1470,1153061706299465897),(1471,140204444541150),(1473,138551887888425),(1474,572011034853228594),(1476,846779546229661850),(1477,119860593516741),(1478,1008926177526521949),(1479,113261375897751),(1481,140754602647727),(1482,11437247068867953836070),(1483,15772475590),(1484,1396148323836420134),(1485,572025878461775931),(1486,9445804945609732980912),(1487,1053944575775555645),(1488,1531277205794627652),(1489,1144036913717919918),(1490,139103322218668),(1491,139103053717676),(1492,210015244238879),(1493,210015244181535),(1495,11585127268431583174682),(1496,8523251547150365376681),(1497,115463853326510728799469615),(1498,1071985916682657955),(1499,126458065264724),(1500,119860995194963),(1502,1058450378654703779),(1503,1720444883825385566),(1504,972891882211803305),(1505,1711436585126076507),(1506,4612127424523493089339),(1507,579413369298807706251911594146),(1508,855787295844130979),(1509,7416419872882147115156),(1510,140754200109240),(1511,102265051635863),(1512,188574633525308),(1514,1540282755714842694),(1515,1540300897656700998),(1516,1720444883153903647),(1517,1067481766225600674),(1518,8781713157805590569165),(1519,140754468831420),(1520,9335110951675620638893),(1521,15906726044),(1522,1004406083547447455),(1523,905324691983769766),(1524,116561655308372),(1525,981901275522916436),(1526,4686017990756787748920),(1527,7969898764534040232084),(1528,136905573867704),(1530,209465085984824),(1531,123708548628649),(1533,1062978720179642575),(1535,8523251548799699968169),(1536,17181909161),(1537,140754200109225),(1538,1144042956669296749),(1539,210015244501051),(1540,126458804101314),(1542,118488824206697214043758598),(1543,4612172461069388365874),(1544,1071985919098699932),(1545,1071985916481134748),(1547,139649252049017),(1548,1139544861982859484),(1549,1053942376752324662),(1550,210015244632155),(1553,11806479191216354689072),(1554,11806479189566885912624),(1555,1004421478052601992),(1556,9150593986731625611357),(1558,11437260581316170539046),(1559,139653010899039),(1560,1540282755714842646),(1561,139104597319867),(1562,102265856663610),(1563,139654621102206),(1564,119858042708058),(1565,16644882600),(1566,12544222867670566584397),(1567,138553901154377),(1570,4685914399168258334770),(1571,562167573798011413349219853654847337398278),(1572,1270046982970499095),(1573,136354072313897),(1574,140754200461513),(1575,213307135008786),(1576,19948530528350729278636036),(1577,828762948495548552),(1578,76774390441858018972123294),(1579,229256563884091),(1580,1153060609204248796),(1581,15121510078609214046209153087049875460),(1582,855785096552529943),(1583,1022421581367271574),(1584,1040455772159885478),(1585,4685954936513512489010),(1586,11437553315291949621270),(1588,1878051628054650948),(1590,3137857),(1591,123159531028569),(1592,15827743316089871466576),(1593,106389051217826065685258313),(1594,572025879401316411),(1595,119860189937705),(1596,14351949740946371952644),(1597,12175328514744127152194),(1598,14130485216627722174506),(1599,1747441190875791432),(1600,128657827389637),(1601,9445872510601205874844),(1602,116559507824724),(1603,138555109474428),(1604,1103512766093451455),(1605,231453775011890),(1607,1540282755513491478),(1609,1531277205794627604),(1610,1693419986855043128),(1611,126457259958374),(1613,136355146301539),(1614,13423149177),(1615,1144020970262388862),(1616,1144016572148334655),(1617,76776087744998425734316178),(1618,237708063293524588113007083526),(1619,8634085102639039438944),(1620,1720444883825385569),(1621,10441199443482421362692),(1622,117270416679571600038821892),(1624,16643334151),(1625,1540282755513016339),(1626,16643334161),(1627,9150639029325103300719),(1628,1540282755512967187),(1629,1117005968963780728),(1630,927837192025522297),(1631,8154433759264740901000),(1632,140204444147887),(1633,1040432680335073416),(1634,1697891148137627680),(1635,4464548966684518973457),(1636,123156577591392),(1638,572025879535648827),(1639,73752592523266994365243547),(1640,1071986469458690123),(1642,990912328639266975),(1644,9371999958215322099796),(1645,927837192025522249),(1646,115762838568873246023598187),(1647,16711852215),(1648,2892123),(1649,136905573867703),(1650,1540282755513491526),(1651,16711852216),(1652,3121463),(1653,12544200351321898524740),(1654,13624737989),(1655,69792339663148629916429328440216387588),(1656,227057674731575),(1659,4686036004055584309303),(1660,227056332455986),(1661,13624737991),(1662,68623058633117540774133881577303752708),(1664,116559507513384),(1665,16980582625),(1666,563009331009085466),(1667,14056842373115293614154),(1669,188574365057080),(1670,1540297599323119638),(1671,1013431426488434778),(1672,12765570287955625025562),(1673,1720444884026613839),(1674,1144045709810909342),(1675,129208120262822),(1676,97318457401512),(1677,106663500832919),(1678,123159329726664),(1679,1441255788365873184),(1680,1008919577906888800),(1681,855786745484386458),(1682,8154307660125851435165),(1683,9002929945110193062036),(1684,8486475165788941131912),(1685,8117553796212875288733),(1686,170980635459634),(1687,29621708112329671178600470),(1688,16980213949),(1689,948300458099523997570051473412),(1690,138554371817629),(1691,208915598639149),(1692,1720475121737277499),(1693,995399983804268701),(1696,187475122028636),(1697,229256563884124),(1698,1896066026564132932),(1699,12987232960764153921624),(1700,209463542431794),(1701,63477654977974575030106340879084773458),(1702,1071983720075354287),(1703,15436677241),(1704,1139541563380875466),(1706,210015244476471),(1707,117110606332082),(1708,1153060609204125883),(1709,4464508427689594912790),(1710,7018411948854286449054533474811925),(1711,117572721930475793989894150),(1713,126035128795223068785655858),(1714,71032693937112161206100140),(1715,3137883),(1716,14130629349410131845146),(1717,11437553313642615029798),(1720,106665178718262),(1721,1693419986049638456),(1722,140204712902846),(1723,8670825501388973662362),(1724,13691756731),(1725,1071983718196175017),(1726,140754602909903),(1727,207266465456183),(1728,237502632493112),(1729,140754602959055),(1730,170982581739575),(1732,12544348970109601751060),(1733,139100973129898),(1734,9445876994406671106206),(1735,1711436583985127484),(1736,12544200349672429731907),(1737,15385147558010628513842),(1738,837769594638147638),(1739,120960776315090),(1741,7379526384184972198036),(1744,1711436585126027349),(1745,127008761307339),(1747,71032693923596414051778719),(1748,932356736383549611),(1749,119860459299015),(1750,71939794188730202729169068),(1752,71335294344902343740719266),(1753,14020579440595034406970),(1754,12618036870511575318601),(1755,16711950505),(1756,123709890928812),(1759,9335124487216131555484),(1761,1135028614817333413),(1763,1067477920552427668),(1764,9445881496906518421662),(1765,9003078582589929660564),(1766,1040432131183288470),(1767,7859263336088056553620),(1768,121510733455532),(1769,1139541563380678826),(1770,9408879933364098293918),(1771,1071983718733037726),(1772,1148544912465666214),(1773,127007486189734),(1774,15385282685239023853623),(1775,14130777950603501297690),(1776,1396185707164540963),(1777,9408879925118163730598),(1778,113261980008599),(1781,1139532216055341243),(1782,139101912670395),(1783,959382731724456093),(1784,539799590273130441112164728978),(1785,210564866203708),(1786,140754468896988),(1787,1035941175671111753),(1788,140754468831445),(1789,17181941973),(1790,8781708641010212880551),(1791,7010605019008362463400),(1792,8670969634171584471212),(1793,8523224525002509721750),(1795,139102986395832),(1796,1098981675520901277),(1797,71939794188730202393526444),(1798,38387453493361539474391072),(1799,1071986467646333097),(1800,1062978718635778217),(1801,1148548761762881719),(1803,9003024534998502178964),(1804,8781690634857973473438),(1805,1878069771338784859),(1806,127008827957394),(1807,104465886994601),(1808,1040435979809603753),(1809,127006345191593),(1810,1153052360450621608),(1811,131406606360739),(1812,1144027566728003710),(1813,1153051260939133103),(1814,1040455773435093154),(1815,855785096552431775),(1816,8523301092793580413097),(1817,8634080632029593223327),(1818,1148548761964175519),(1819,17114833109),(1820,1040456320707346486),(1821,3088731),(1822,846777896626626708),(1823,8633895951455629451327),(1824,1148547113099706558),(1825,8377598313280522735265044985069572),(1826,1540297599524495430),(1827,4686036004055584063548),(1829,17181941933),(1830,12215083159),(1831,1144019320927740062),(1832,842270998262964375),(1833,8781708649257690947754),(1834,8781708649257690824860),(1835,1144050659827368025),(1836,1144050659827318879),(1837,102768066622155797522522180),(1839,1035951068121186399),(1840,1144052858850607199),(1841,66195846807381092649484442),(1842,13355938164705535516714),(1844,116560715472954),(1846,136354475868249),(1849,1062978719843868847),(1850,116559507677268),(1851,126458065649748),(1852,1148531167496462499),(1853,68311909709049317496742046),(1854,138552223965370),(1855,1693479915943305304),(1858,228706942173246),(1859,1098981675118174356),(1861,113263121064133),(1862,1098979476430422164),(1863,113812272791734),(1864,116561655308377),(1865,101166680973448),(1866,1098990471815135380),(1867,207266465562686),(1869,4464553465334397861943),(1871,1135030259722166361),(1873,63475763726756775992746132),(1874,134152700854420),(1875,1098981675453792420),(1876,1098999817059991709),(1877,138552693194835),(1878,136352864600167),(1879,9003069578141601644703),(1880,8707921672961711890605),(1881,1711496513744511068),(1882,8707921672961711882405),(1883,111613786210450),(1884,14094366441083222614110),(1885,1135009369202589759),(1887,104465887019158),(1888,837769594772381754),(1890,106664910143639),(1891,73751337987024202405077140),(1894,138553901154425),(1896,1035941175671111801),(1897,140754200232105),(1898,9298194964216057405525),(1900,1585390220445679633),(1901,846820508370924167308899942482),(1902,8670983145520625238223),(1903,1098981675453751465),(1904,115461787647030320134602846),(1905,1008908579635978298),(1906,9003002018649834406045),(1907,1720498215441129582),(1908,139652204838995),(1909,1035930177400258623),(1910,9298167936026860560442),(1911,106663500800151),(1912,123709823819986),(1913,71939757236705157638144159),(1916,1035927976698961979),(1917,1121511768218468500),(1918,170982447480891),(1919,113811936993429),(1921,8523251547150365376687),(1922,1035937873578999897),(1923,8302025745497400500383),(1924,136355146694762),(1925,9298212978621948969053),(1926,1058450378587398298),(1928,8523323606392395554974),(1929,1040455773703495846),(1930,1135030259721904213),(1931,14094321395191075823700),(1932,4685954936513512513586),(1934,14094366414690983952478),(1935,100066833408057),(1937,1144050657008746559),(1938,1098982775233814676),(1940,1053944575775580218),(1942,8265096208206829166646),(1943,134155586912439),(1944,8707921672961711906989),(1945,1144016568390230077),(1946,139650191056955),(1949,70729097265498519908925594),(1951,67405768890801585246396594),(1952,120960574963908),(1954,1148518522038804630),(1955,7600959373961925173337),(1959,8265096218102433816648),(1960,123158724927584),(1961,999919528095088794),(1962,15101288661),(1966,828762948696850455),(1968,140754468823260),(1970,1058458075168858268),(1971,25502392365),(1972,1058466322647072955),(1974,139104060408012),(1975,8707854107422429356228),(1977,175926021652497),(1978,533621239331472539098748720103356195012614),(1980,2072801),(1981,9445872498505504219293),(1982,129205167038633),(1983,8154379717720292032676),(1984,67707668191693884584075357),(1985,120960574963913),(1988,1071985918628880557),(1990,208915598680141),(1991,1585320401323098129),(1992,1008916276217372744),(1993,116560447037494),(1994,846779545692692634),(1995,1243040231968702485),(1997,112161528783004),(1998,123708548391069),(1999,9335110967619613073595),(2001,126456052408487),(2002,1297089471455658007),(2003,14020534404598760996956),(2005,114855111037848971834794076),(2009,93700901641122298884218921),(2010,140754603040990),(2020,1053942376483864633),(2022,1121509569195262110),(2026,3800470677031586553897),(2027,9187537021077720326312),(2028,8781708649257691013290),(2029,1783469987894755400),(2033,1098976177492959380),(2034,1144030867007455301),(2035,73751633161953178209763479),(2037,2089209),(2038,126457260490810),(2040,102265856516154),(2041,139651399876734),(2042,136905573867689),(2043,12986944728738332016671),(2049,16712106185),(2050,128658296479850),(2051,136351924936762),(2052,139653412798585),(2053,1720444883556876335),(2054,12986944728738600517663),(2055,1585320401323098143),(2057,8633923006041897058458),(2058,140204444647625),(2059,9445804952206936875181),(2061,927851486079336520),(2065,15827878425727960023120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2457643 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1c0416982e30749 0x2e3c00a8869022e 0xadc0e28017125a 0xa6401685b905fe) (w 0x45e16283d1045e 0x159c03686bb1375 0x2ae453b821d0eba 0x21dc53687ef13ee)) (q (w 0xd0c57186d310f2 0x234c01685b91f92 0x267427d893b1216 0x7144b68279014e) (w 0xa6408b830f12fe 0x35f416283d1045e 0x2b84756406d845e 0x26f401685b902fa))) (q (q (w 0xa6465d822f05fe 0x524652406d80da 0x8bc6be806c822f 0x39041b1825e80db) (w 0x2e3c49682a08293 0x97e2478bc0838b 0xa6634a88f10dc9 0xb42dc8fb500d9)) (q (w 0x2dfc069406d845e 0xb403680a70b72 0x1b62d1899e805b 0x1992053ca9111b9) (w 0x2f9449e41fd83fa 0x2c42117c6f70df6 0x52c15d42a184f6 0x31f4603414b829a)))) (q (q (q (w 0x2c0436a89ec829b 0xb163828b32856f 0x9d412882550631 0x12cc25a886e85ff) (w 0x26c09589f88653 0x36e00d80da874b 0xf460d181bb03d5 0xf9e5c6854b1359)) (q (w 0x10021fdc4530dcd 0x10661ec84038916 0xf9e24f83e7098d 0x163a20fcb391a19) (w 0xb42e3442988aa 0xf5420144578b8a 0xfea1dbc3b7002e 0xf5624a84190d7a))) (q (q (w 0x13a443d800907a5 0x1e2c405849f191e 0x100e0b5845687f7 0x37403a8b05114d) (w 0x1bec37b85e880eb 0x117e1e18b2c8833 0x20ca247c04f1bf1 0x152c4d044ef8c1e)) (q (w 0x147e5c689ad136e 0x14d61f08db71fe5 0x15ce4d185031372 0x13142af8b5f1399) (w 0x26e4576895f1dd2 0xf847f285730a6a 0x272a29acb691346 0x14d629a85738c9a))))) (q (q (q (q (w 0x167e32f8ec10e99 0x4ee09d815b0301 0x1dac31281d5057d 0x30c074415b909e) (w 0x30b20bcc0d702f2 0x127c5dc45a39e6a 0x17061a689668b73 0x170e4a5865112c5)) (q (w 0x264a2e2cc7712a5 0x362426485c78762 0x26b434189a88bd7 0x182e60289cc8c13) (w 0x260a306cc1b12e1 0x3cd4760460f9b66 0x59468a462d9942 0x25c2335c31f0632))) (q (q (w 0x1a04394468b9b2a 0x1b466748b308d4f 0x1c5e774802d0b71 0x261472d89e114ed) (w 0x168456147339fca 0x22ac0f989828fab 0xf0c5cb85c31426 0x226c55f8a6d09d2)) (q (w 0x18b42d08aa5113a 0x1e1406782fa8b87 0xf243018097035e 0x13240608de118ca) (w 0x2da43b58abf0fbe 0xb6c49989031196 0x3064b4897b04f2 0x3b9c5448249022d)))) (q (q (q (w 0x2274180830306fa 0x9e406087f10ffa 0x27ac4bd832705b6 0x262c4b489b71332) (w 0x170c481893312aa 0x1cca060cc6f0c5a 0x26e44e689a30abe 0x253c17982c50182)) (q (w 0x378412083028183 0x1e54341868f0aca 0x2e6c0a6876b0fde 0x227444d88a318ea) (w 0xc9c16d84ab0b42 0x1c5c379849f1e2e 0x16e42908e691f26 0x127c4cc414d9d56))) (q (q (w 0x16e426c814d0793 0x3020a6c62d1a02 0x253c384814d2006 0x3aa409b830c8183) (w 0x356419a873f152e 0x53614387090ee6 0x2684186cb0d1339 0x3a405a85c50bd6)) (q (w 0x32c1e18171172e 0x10c27684e90bae 0x1c24179900318de 0x2da44a7851f0b72) (w 0x226c536889d157e 0x2b24255c8a1108e 0x257c8018aec89b3 0x223c7b345c38e12)))))) (q (q (q (q (q (w 0x24743d28b6919de 0x2ac4127835108c2 0x258c5528b1f0762 0x259c27b90030956) (w 0x22dc48f896512e2 0x1c242e184d911de 0x344a78c2f029a 0x351444e44618182)) (q (w 0x400c56384f513d6 0x26e44b489991556 0x30bc0a6851f08c2 0x253c38480c1001a) (w 0x2e5c45581f28183 0x2424439803e829b 0x11863848b970c22 0x147a255c61111a1))) (q (q (w 0x1c24016876d0bba 0x14544a780c10a92 0x1c6a26cc7090e2a 0x17d423045c585e6) (w 0x17ae79689708bbb 0x29b434085dd1425 0xc9c2d0889b1c8e 0x15242af89a31e2e)) (q (w 0x147c0068eed0c5a 0xb1452a8515129e 0x177626c879f05e2 0x1a0434185f51365) (w 0x1f7c3008f0a8e2b 0x1ca42cb888f0a66 0x147c2a4871518ea 0x284a299ceed064e)))) (q (q (q (w 0x14cc2308f0b0452 0x1e7c2ee89b90792 0x3477685eb04f2 0x253c17882c50a3e) (w 0x8a626c8a550a2a 0x12e446481bd18c1 0x532230c6fd096e 0x3aac14d8e610786)) (q (w 0x17ac2308229139a 0x145428f800d1dda 0x1e7c4a787092006 0x136417882c514aa) (w 0x151423b8402829b 0x1502114ce030a82 0xb4c53c81cb1746 0x3414282e70a92))) (q (q (w 0x5941b6429b8a3e 0xb4c53c829b0396 0xb9c5358efb01ba 0xa6e28f800d050a) (w 0x12dc71681c918c1 0x2ac70e436d8dfa 0xa6c2f48e030452 0x253c28f900306da)) (q (w 0x1c2438d82850a92 0x339c0a682e7058a 0x18d2055c14d05ce 0x1d2c56486a11c72) (w 0x8a66ed8b8e829b 0x1c9c69b84351151 0x223c4d2874f0a52 0x345278801142e))))) (q (q (q (q (w 0x20944bd881f16d2 0x26641e489eb1736 0x232c48189331372 0x293c53c814c8537) (w 0xa0c40f83c30682 0x30420a6cb55142a 0x2e5c3598c131d6e 0xa0c0a6830c8507)) (q (w 0x30c05d80dd1946 0xa6c14382a7016a 0x1c6c38f84f52006 0x339c3958323129e) (w 0x37638480ab058a 0x39a41d88abd1741 0xf0c5cd897512ee 0xa6c06e8eb3172e))) (q (q (w 0x1c7c27a8ce72006 0x253c05587090e36 0xf941a683fa81bb 0x2304672891d0b9e) (w 0x29e45d88074829b 0xd040a68f17050a 0x2c7c5528ed9049e 0x2afc52788470b4a)) (q (w 0x223c444889316d2 0x400c14d862701ba 0x1c6c38f84f519ce 0x1d64a780ab0e12) (w 0x102434084ab0c15 0x200444785290e4e 0x3440f8b69135e 0x3f9438b87331742)))) (q (q (q (w 0x253c14d80751346 0x1c7c27a871b0156 0x1c2480182c519ce 0x210c1f58ce480eb) (w 0x2e8440f8a571572 0x26dc4d089930b8e 0x2ac4a7900300ea 0x339c384871f09ea)) (q (w 0x36ac33b4075858a 0x26b206ecb970d66 0x30ba0a6c9cd0b36 0x1c2438d894f001a) (w 0x27aa141c07519ce 0x223c5b488252006 0x13d44db89991f4e 0x1684399429b8e12))) (q (q (w 0x1c7c673829b2006 0x253c03a8e610156 0x1c2438d8283058a 0x2ae19285d080eb) (w 0x1822141c2f300e9 0x9d214dc60b005a 0x2282162c49b00be 0xb44b3430d98e2)) (q (w 0xdb62d0859912e6 0x1ed405b809b1ac5 0x894095843f0f12 0x12846c78727098a) (w 0x251a1f5ca6d14ae 0x182230c92f005a 0x185c22883951e62 0x198224dc04f0286))))))) (q (q (q (q (q (q (w 0x3092255c40d0d4a 0xb9c060405780ae 0x1bc3a544d980ea 0x2e741628e2480df) (w 0x268c2af89cc858b 0x174616e8c948a67 0x294a20fc41f11b9 0x1d22eec5150e0e)) (q (w 0x190465d42f185e2 0x16c1058dbe8bd3 0x11a600b84688bd7 0xb7c352c1c510f9) (w 0x54009871315c6 0x2a8c4744715802e 0x4c01f80391e8e 0x1cce27a8015002e))) (q (q (w 0x348420284fd2035 0x1bdc38c87790dae 0x18f439988710d32 0x4c01f8039125a) (w 0x1a6627a8015002e 0x177443346d79bee 0xf0434c88690c8a 0x5c009803f0072)) (q (w 0x1b5c80d84f5002a 0x1a6634c88690bd2 0x1b5e385858309bd 0x292a2c1c58318b1) (w 0x1bdc5ab47338ef2 0x4c01f892d0c76 0x336c6fb8015002e 0x128439c84d08fc7)))) (q (q (q (w 0x212414180d2900f 0x34847148f81100e 0x1dcc3bc876d169a 0x3f3442f86990fc6) (w 0x5c009801f0762 0xe407947e3802a 0x5400b87e31f9a 0x1c1c28a8a530026)) (q (w 0x1b8420247e38fc6 0x24b428e8c031476 0x5c009803f0072 0x20663f1901b002a) (w 0xe43f183c12035 0x5400b8013007e 0xf063f1901b0a3a 0xe440c8fcd01e5))) (q (q (w 0x5c00a80130782 0x28fc300830e81e7 0x5c009803f125a 0x27c43a243c1802a) (w 0x1a6474b87148fc7 0x17a240cc0f31976 0x35c416b45e981e6 0x1a6459b485390fa)) (q (w 0x3b42433c0f31976 0x219c62a8d711c06 0x5c00a801310fa 0x3cc65d8747171e) (w 0xb5a436cae310cf 0x1d3c6b8887d0682 0x2e3c4968ee1158e 0x168400b80150026))))) (q (q (q (q (w 0x21b443b8a4f0e8e 0x21b60798cbb0d32 0x3cc65d86990e25 0x3cc65d886705ba) (w 0x24b43e0863c90cf 0x5400b8013007e 0x1f064338877149e 0x21b4437cf791a41)) (q (w 0xd34429886090e3 0x24b4429c341068e 0x5c00a8013171e 0x22e43e0886890e7) (w 0x219c43b8a4f10e6 0x24b417182d490e7 0x17472a487b971e 0x21246b28f690dfa))) (q (q (w 0x21b46908f7d1046 0x165c3508873061e 0x206443b8a4f0e9e 0x219c00b80150026) (w 0xdf408b83029093 0x21244308279064e 0xc443d885f05ba 0x5c00a8013106a)) (q (w 0x1e5443c87ef10da 0x21dc5278a891106 0x1f0443486af10ce 0x32ec4388b4d1032) (w 0x7141b7411781e6 0x214c3a381d3022e 0x540098b8f125a 0x15646564117802e)))) (q (q (q (w 0x1fdc395888b0ab6 0x1c5443c8a6d106a 0x38a401689310d32 0x5c0798cbb022e) (w 0x1c9a3e0c013002a 0x3d42ac852f086a 0xcac1968a870f32 0x29143d287c10646)) (q (w 0xc44968a3f10d2 0x4c01f88350fee 0x24c42538015002e 0x21e44188a6d005a) (w 0x1a6438a88771572 0x45c714879705ba 0x2f1a3e0c0f31976 0x66408c805b0666))) (q (q (w 0x206600a8013050e 0x1e5c1a4834b0f82 0x45c714802d0682 0xf042ff88688f83) (w 0x7160e289de9093 0x29823e0c1d30f82 0x214e43483c11066 0x1a4408c8137065d)) (q (w 0x714009881914fe 0x5400987c110ea 0x38a401681d3002e 0x20ca0e2c341022e) (w 0x119401284130cb6 0x1efc4068d5d0712 0x89421f87990f3a 0x29dc393872b0f2e)))))) (q (q (q (q (q (w 0x362426286ad1f56 0x21e452b8a6d1062 0x20d43fb80310e2a 0x1a6400b80150026) (w 0x24c425080f31976 0x9608b8e29005a 0xa1c38683351d0d 0x5c009802510ea)) (q (w 0x128439880b5002a 0x45c714802d1262 0x3cc65d869905ba 0x21a42d489e8804b) (w 0x25c41983c10716 0x1e9c13c8c2d02b2 0x27dc262802510c2 0x1c4c43c887714ae))) (q (q (w 0x20d43fb82dd0e62 0x3cc65d81c50d32 0x38a401689310942 0x5400b8013022e) (w 0x5c00a80130d4a 0x17a4429402583a6 0xb449884a10d32 0x32ec16e81171c52)) (q (w 0xe24628415981e6 0x13142958529023e 0x1c4c43c8a571062 0x56413e827b0e62) (w 0x5400987f70062 0x24c42508699002e 0x9408b8e29005a 0x1a940798cbb05ba)))) (q (q (q (w 0x74c00b80150026 0x21d42a5886e804b 0xb449880250aaa 0x38a400a80170026) (w 0x38dc7144025822e 0x4c012801f022e 0xc3a00fc015002e 0x7c5a6868308d2)) (q (w 0x672012c0f31976 0x1934312901b074e 0xe4419827b0342 0x1e5c42681d3007e) (w 0x1e743e6862f10c2 0x1b4c41a87270ab2 0x1fdc445832b038a 0x945e18d21094e))) (q (q (w 0x1a6438a887914da 0x7c5a680f31976 0x24c400a80170026 0x7e08b8e29005a) (w 0x9608b88491c51 0x9400f82dd0d49 0x32ec00b80150026 0x1312009c1d301e6)) (q (w 0x4c65e4015887a 0x1c9a009c0f31976 0x18ea00bc5670d12 0x352a00fcc61073a) (w 0x362a012ca4f1002 0x324c4cb40319be2 0xa1c19a80308073 0x2f7c22a87408063))))) (q (q (q (q (w 0xc411580610ee6 0xa9c00680c30176 0x1c141798153054a 0x2c82018c287066a) (w 0x45e26d84df08a6 0x1d820acc08106dd 0x676747875f08fe 0x1ba41d18493084d)) (q (w 0x320a0d0c67b1402 0x4a0e2c7410b12 0x300c493430f86ca 0x272a1c5c91b127e) (w 0x16f45ae43c18ebe 0x13fc2eb44658026 0x1d2c127874e88d3 0x196e40088888bd3))) (q (q (w 0xd8c1b282010025 0x1a260be85f28403 0x1a664118a471169 0x1a96063850f0dad) (w 0x293c43c88311449 0x297c48a46d790ee 0x1c5624c8b7c8e0b 0x345a3cbc6111821)) (q (w 0x1be427247c18c22 0x1af400944dd89ba 0x70c3e044e58d7e 0x1f366d38daa8d7f) (w 0x1fde3088dab1c5a 0x126440cc64d1329 0x20d635989cb0dd6 0x21266128a930b45)))) (q (q (q (w 0x110c3fbc7f7172d 0x1acc30886770dc6 0x3dfc5f285f690a7 0x1b7c0bd8333055a) (w 0x2614429869317c6 0x6ac35989cd1092 0x272c133897305ba 0x286c2218dec855b)) (q (w 0x19e433b86e30e86 0x76c1568691174a 0x1acc30881bd03be 0x1afc41a827104e6) (w 0x1a4c24b86e2855b 0x268c6dc85fa90a7 0x217e38988dd09ea 0x1acc30882ad0c6d))) (q (q (w 0xbc537885e855b 0x17da42fc9cd027a 0x1a4442f817f010a 0x4c24986e30d02) (w 0xb744298061055a 0x272c41a827304e2 0x1afc4b986b30c22 0x37630880dc855b)) (q (w 0x9c40098bfb00ba 0x21240d587c08bef 0x99c35f8973130a 0x19dc10987f6906b) (w 0x1742fb88350cf2 0xb744e686b30c22 0x17de13986bf12e6 0x1fc1ee8519080d)))))))) (q (q (q (q (q (q (q (w 0x19dc222841b0c6a 0x18442fb806103c2 0x184431b82730d66 0x105c3cb47f78d66) (w 0x17dc03087f70026 0x1b7413882730d66 0x3b922fbc7770dc2 0x13d427d89a31b72)) (q (w 0x51406489a28dc3 0x222c39383230aaa 0x21e453689cd135e 0x38b477947f78e26) (w 0x179c249801301ba 0x1acc30886e70bda 0x41e08385448bdb 0x8bc4d1813f0419))) (q (q (w 0x140437084fb132a 0x1fdc27a85f302d6 0x184433f8215020a 0x41c0bd807f037a) (w 0x168c674862e82f7 0x5ee3e6817a841b 0x1404084817f0fed 0x3b741ed8995007e)) (q (w 0x18d40bd80131282 0x1a545f186db0d66 0x17b4340820d130a 0x17dc3088aad037a) (w 0x273416e87c10356 0x5ee35f89730eee 0x268c2aa89e311b9 0x27347168329135e)))) (q (q (q (w 0x268c053888e841b 0x8340bd8db9005e 0x6f42f686810d2a 0x27343088aad0f82) (w 0x17dc35f897305ba 0xbe4e582ad0eee 0xbc34984970dcd 0x1acc4e582ad0bee)) (q (w 0x1b9c2218796805f 0x29e359805d0d26 0x2db20bdc02f0ef5 0x26bc6178401094e) (w 0x18472a84450886 0x395c34886771396 0x150414a8be4841b 0x286c716857f076a))) (q (q (w 0x17402d81031b56 0x40e1cd803f0c22 0x2e543f48e571b01 0x1842f5898504f2) (w 0x25cc4e582dd005e 0x4c08181ab0d7e 0x18d40de8aad1b46 0x1acc33c86770f82)) (q (w 0x8be0bd86910c22 0x29c0f0820d07b9 0x4c081822f00be 0x18d46d181bd0736) (w 0x19dc16e8aad0f82 0x272c0bd86910cf2 0x1afc4b986b30c22 0x2f947bd4103805e))))) (q (q (q (q (w 0xfc6d58ded052a 0x18d40de8a1b0736 0x11bc03080130f82 0x184433c86770886) (w 0x1b9413882730dc6 0x2f2a01fc6b30206 0x5a40af82ef0186 0xa5459f80dc82f7)) (q (w 0x184435986770cf2 0x374199831a81bb 0x3474009810502f6 0xbc308867708de) (w 0x9cc03082710dc6 0x37635981030dca 0x18b413c84d31849 0x19da0f0c973130a))) (q (q (w 0x78406e820d8886 0x99c16e803f139a 0x18444e586e30dca 0x40c35f89730d66) (w 0x3766d58b96807f 0x7864e58e570e25 0x1a4c3378e5301b9 0x151a117c6110d66)) (q (w 0x3da46c6816d1c5a 0x40c36f822f146e 0x2f0c4d7810d0d26 0xb740f0887914da) (w 0x1acc35f89731396 0x1a0401789b90c22 0xfc5f18691139a 0x5ec03f8b9c855b)))) (q (q (q (w 0x19fc1088f6906de 0x27344dc8bc3135e 0x1a4c08182ad045e 0xb740f0887914da) (w 0x1acc35f89731396 0x1a44340802f0c22 0x2732081c03f17c6 0xb744b9417b8e4e)) (q (w 0x78462b8878845f 0x27340818985045e 0xbc01f86810d22 0x18d2017c9cb0d7e) (w 0x1e4009403f8cd2 0x12dc03bc07700f6 0x166c4cc40798972 0x11246d5803e80f7))) (q (q (w 0x8e40d4403f8c22 0x3242c284de8207 0x1b2413241e18e1e 0x71e00981c7041e) (w 0x83e1eb83b907f9 0x2f0a132c7711b05 0x3e52156c54f1a0e 0x2fc03b43298426)) (q (w 0xd841af8012817f 0xf6e6558c48876b 0xdba1eec45b0ac1 0x11be18f831902ca) (w 0x35da24bc9dd1c05 0x114427044b786b2 0x134e0b680128973 0x15863ae875f1726)))))) (q (q (q (q (q (w 0x19e433f8449084d 0x9e46968c2c8b0b 0x17de143831e8bdb 0x1c9a0acc07f02b1) (w 0x1c2c61946699a0e 0x1adc35c80128d93 0x1b7e38387328db7 0x1b8600e861518c1)) (q (w 0x18dc27282e91c5d 0x14d2399c1c30c26 0x182c317888f0a2a 0x28f4175871f139a) (w 0x26144ca86bf0832 0x18ec1eb873306b6 0x70c309863709ca 0x18ec1eb89950ae6))) (q (q (w 0x2cea20cc1c30c26 0x70c5508e2301aa 0x327c29ac2e901ab 0x5ac00944198832) (w 0xa5403b457388f6 0x398c5c48195052b 0x16fe2df8012832b 0x115a399c2f31c11)) (q (w 0x16f42df47cd88fe 0x16fe17282a68b7b 0xa2c03b47e98186 0x5b422b42898512) (w 0x1fde6b3852a8517 0x301a41ac0c3197d 0x10a439f430d861a 0x1a0c4ac44298e82)))) (q (q (q (w 0x217e62e80e09093 0xea3b9c77315a9 0x190c4c4403b81b2 0x1d72430c9a701b3) (w 0x35d2433c75f02da 0x1da434c8d90b7a 0xd1c4bc40b38166 0x21a4093830e90db)) (q (w 0x152c40341e583ca 0x8cc0d048078a06 0x1ec4cb41a1845a 0x8b61a185ec80f7) (w 0x674574847b16a1 0x1b14577816d08ae 0x2962119c61111c2 0x166c5df45ed8a96))) (q (q (w 0x1b2c366801290df 0x21c61b080128d9b 0x21ce2ee82f101a5 0x26e21b6c36d12d1) (w 0x2d0243ac9b1194e 0x5b4516487b818e 0x1d042c68c8290fb 0x47c1c489f890ff)) (q (w 0x3a9245ec52b0a52 0x64c1ff48c1818e 0x131a0c9c6ff05a6 0x2502464c6f30a0a) (w 0xa52363c0130d8e 0x1ea446e42938526 0x285a14ac4fb093e 0x23723d4c49f09f6))))) (q (q (q (q (w 0x234624f84fb15a6 0x26e2242c4850d8d 0x18bc77645338a66 0x23d448080768d8f) (w 0x2d641b2846491a7 0x9ae13589cc88cb 0x46246cc54b2019 0x6c08c40198032)) (q (w 0x25604a80768037 0x1da08cc29100ed 0x12d403b40a5814a 0x2c605880768523) (w 0x1da08ac11500ed 0x2f403b40bb8176 0x2e605c8076817b 0x1da087c10f00ed))) (q (q (w 0xa3c08c40778212 0x46625982908213 0x177a147ce310211 0xa3425b42918d8a) (w 0x12de5ad8292896b 0x1e5a26cc2f109b1 0xa143f445df8d66 0xf3608783cc8f2f)) (q (w 0xfe209cc2570271 0x181c25542578d8a 0x12ae1448fe687f3 0x168a060c2f10181) (w 0x8c1d245a3855e 0x1f5627b87d4874b 0xf9a3f4c7231425 0x1c8c36343e7897a)))) (q (q (q (w 0x18ae31588d08d8f 0x1c0a45ec0231179 0xfa426248e18232 0x185405143e987c6) (w 0x126423840a38c26 0x24d45be86130c7a 0x67443385bd10fa 0x11c658a86bb14e2)) (q (w 0x25f2473c5bd0ec1 0xfac6c448e98c82 0x53c2eb43eb94ae 0xd445d4414f8b4e) (w 0x22a46af874c91db 0x5e35680170f32 0x159c14a843f0e4d 0x10fe46e887914da))) (q (q (w 0xd3419588631115 0x11b412187a491e3 0x39cc433836688db 0x1a4462c8a0d0dee) (w 0x8141b348f58d6a 0x1bdc33c886910ce 0x23d45d286b50d22 0x6840e2420583ca)) (q (w 0x16245d28587040a 0x1a440f286b511ea 0x40547f641a1805a 0x3c4bd41c58e12) (w 0x261445d89231a66 0x3c3b98982801f 0x14742d58ac705e6 0x7144c2864312ea))))))) (q (q (q (q (q (q (w 0x25f44bb80d312f2 0x3c5348960801f 0x190c4ba851d0e12 0x17747f8400f92fa) (w 0x3d82007c97d001e 0x23320e2c87f091e 0x3fda102c5990e3a 0xc8c1bf448f8b4e)) (q (w 0x162628a84da8b0f 0x242405e471d872a 0x3e141800e90d3 0x30d247ac4770515) (w 0x3c4c086fb0a6a 0x15541f5453592c2 0x22ec491897907d7 0xb7427d871310f2))) (q (q (w 0xc1a47ec00f1302 0x1e243cc87cb08da 0x2eac2cf8919087e 0x2614316837111e2) (w 0x1e5435688fd005a 0x21dc4418a6d149e 0x248c479871310f2 0x13ec16e82af1176)) (q (w 0x260a478c00f1302 0x1c3c4bb88f10e1a 0x3c80345358a6a 0x1d3a29ac53512fa) (w 0x208a2d8c5b106a2 0x2cec16748f194a2 0x160e3bb858291fb 0x239248ac451077d)))) (q (q (q (w 0x10ee2ea85d70876 0x6a472c4fb15c5 0x62492ceef02c6 0x1d8a492c92502c6) (w 0x2fc45bb47638b7a 0xb7c18e870900ea 0x24b642482d90d06 0x2b9a49ec51f1109)) (q (w 0x1c2403a894d97e2 0x24b44ae82df063a 0x1a0c4c7492d85b2 0x275e341899c938b) (w 0x26ca0abc5b502ad 0x1a3c4ff49dd8d06 0x9ec27749df8d06 0x278e26c80d289df))) (q (q (w 0x1d23f3c7e715b5 0x1a0c4dd407585ce 0x35ec1fb86e693d3 0x4c272825518a6) (w 0xa3c5d88e0302d2 0xba41fbc1c31bb6 0x23e476249eb8d02 0x27be06b8b4f09ca)) (q (w 0x27ce06b83af1d89 0x27ca4fccaf50be1 0x27be4f783d907ae 0x182c55283411d7d) (w 0x2ae47228609005a 0x13fc3898877149e 0x1d44ee8723063a 0x27bc39189eb125a))))) (q (q (q (q (w 0x1de41768bcc93e7 0x280e327884893ff 0x27cc4ff831d13d6 0x271439181090786) (w 0x139449a863c93e7 0x27fc37c8ea293ff 0x2ec17282d1114e 0x2d3c08489ef13d6)) (q (w 0xdec13489de93df 0x301c1a385b30da6 0x21dc52787230c1e 0x110439288830f2a) (w 0x183e43c8a6d1d66 0x18245268e3513b9 0x183c305802d0d76 0x24b44248eb30e4a))) (q (q (w 0x29b40a3872313d6 0x27cc4f7460f90f2 0x183c46e4725938a 0x126428c820f13ae) (w 0x183e39189eb125a 0x18224f7c4ff17d9 0xa542a485551e0e 0x83c1d38a6313ae)) (q (w 0x126428c860f07fa 0x24b418e89ef13ba 0x1a843098b2b13d6 0xf5c47c86bb0c16) (w 0x271439280750e46 0x2a6437b8ce28c1f 0x183e30786bd138a 0x27ac3078a030639)))) (q (q (q (w 0xc72307c723138a 0x1d4391860f0c9a 0x1c960e1863c8c1f 0x114341890b0f59) (w 0x1d3c34685a713be 0x21dc4fb8bb31512 0xd4c4ee86270e26 0x183c3068f2904f2)) (q (w 0x153c14d490b8e46 0x172c16e8eb31216 0x21dc527887914da 0x183c30684ff15c6) (w 0x209c1ed429b8e46 0x129c07085d70a56 0x3e3c112832d0b32 0xb4304854f0e56))) (q (q (w 0x21e44188a6d0d1a 0x220442388771572 0x183c30684ff15c6 0xa6e14d82f70e46) (w 0x293c14d8ac90c15 0x183427f8ae310ee 0x277a14dc7230c1e 0x38fc544868d11da)) (q (w 0x90c18343db8c1e 0x220c3ca83db00d6 0x38fc3a682dd15c6 0x1f24391860f0c1a) (w 0x1a3414d8ad90f36 0xf6e7aa86088487 0x277427d882313ae 0x183c71f87230536)))))) (q (q (q (q (q (w 0x220c3ca8862904f 0xb744138ae30486 0x183c71f87230c1a 0x18c03289de8487) (w 0x38fc3468a890486 0x193c13642438c1e 0x1f2414d81770702 0x1a34431879b0fba)) (q (w 0x90c45187951ee6 0x38fc391860d05ba 0xbfa3eecad90c1e 0x376c0e9801304de) (w 0x9dc13d81ab036e 0x52c79483231626 0xe04612837b1f4a 0x1a0424c86e704ce))) (q (q (w 0x1dac14d89dd0c4e 0x1f243cc87cf113a 0x3dcc34688630f36 0xb7412188a30f2a) (w 0x183c71f87230c1a 0x1f740a384e515b2 0x2fdc3198be68297 0x9a4373884905de)) (q (w 0x1a040bb838104ce 0x1a34431879b0f92 0x183c30682dd1ee6 0x277424c8ad90e46) (w 0x27140a5806b0536 0x90c45187950c9a 0x1ffa0a5c60f1c7e 0x1d3411088a30252)))) (q (q (q (w 0x208c1ed4129865a 0x99c12687f9149e 0x275c09486a10dce 0x19344e2849909f6) (w 0x38fc0a586d315c6 0x183c30682dd0d02 0x52e14d89dd0e46 0x124c61285611e51)) (q (w 0x1a0437286e304ce 0x16f43ae41b78ee2 0x9be3b88b930487 0x6de4ee82dd036d) (w 0x3acc18185230585 0x1fec3b58a6d0fde 0x182416e81b70ffa 0x183c3068279005a))) (q (q (w 0x1aec1378f29064e 0x2774391814b0c16 0x9bc79483430536 0x27740a5860b0d76) (w 0x1c8c307860d0536 0x52c7f5831c8297 0x52c18e84d90e46 0x52c18e89490e46)) (q (w 0x6de4f4814b8e46 0x121a14dc4990dd9 0x19040db42c39b72 0xf6e05e80ee85ff) (w 0x2122243c79f15cd 0x190c0db44938c8a 0x15865bd872a8a47 0x385a307c2e51aad))))) (q (q (q (q (w 0x31c38782ef1d26 0x2ec76280ee8c67 0x14645fb84070726 0x1f3e02083d10932) (w 0x21ea3eec351107d 0x1c2480a47ff85de 0xbfc18e8523138a 0x29ac30648278e46)) (q (w 0xc7429189c50a3a 0x2772306c72305fe 0x1c843bc88231a66 0x1824306834d05e6) (w 0x147456c89d701a6 0x1a0c49d8523138a 0x6dc0a582ff063a 0x182e39188270c16))) (q (q (w 0x148c4e280ad0925 0xbfc18e860b036e 0x21c43b040ad8e46 0x2c60588aea836f) (w 0xbfe3af8c890eb9 0x1dba249c6c30b79 0x16f40db45238a36 0x16a42d682fa836f)) (q (w 0x1e946af8d128b53 0x44c50c45ad8b62 0x151423b80128c17 0x182e3058b890a82) (w 0x305c320802f1381 0x1acc33c460d8e22 0x32c1a086988d07 0x1dbe1e18bd68e43)))) (q (q (q (w 0x1382413c0f50165 0x31a4415483f922a 0x804711484999ca 0x1f422b82b290e3) (w 0x1f42e442b38102 0xd64009487b8102 0x11ba485c31906b6 0x245618c866b1a9a)) (q (w 0x24ee2aa85ab0671 0x19e433e8479084d 0x84c500832888f3 0x137a4e2c28711a6) (w 0x1a8447c49d7817a 0x23341f5882a93bb 0x237c4e080d3135e 0x27344d184fd128e))) (q (q (w 0xd1414449df8ee6 0xa4c3814345850a 0x17545658ce493d3 0x27ae5d084f7074e) (w 0x36824f7ca931731 0x14744f549f3959e 0x22845b48abf108e 0x3e7c30549eb913a)) (q (w 0x27fe03c81150a8a 0x11e600e861908f1 0x28067818de505a1 0x4fc08384250165) (w 0x1d02083c0790286 0x21fa09fc73d140a 0x1f6209fc13f1bd6 0x236243fc60504fe))))))))) (q (q (q (q (q (q (q (q (w 0x1c340e2459d8b3a 0x23661c988f8838b 0x3392501c115063d 0x23fa1c7c529071e) (w 0x190458c4a05805a 0x28363268926940f 0x21f2341c6110d05 0x235c4f3487d810a)) (q (w 0x17f441949e7921e 0x284e25389aa9423 0x277a50cc4250525 0x14744ca89b909b2) (w 0x29542e149df8a2a 0x170e2e18db713be 0x1c9c196868d0f41 0x15643d049df8e56))) (q (q (w 0x272a3d0c9df0ab6 0xc7a306c5c30c1a 0x14144d149df8416 0x4742eb4a259372) (w 0x289e2e18c36823b 0xde2516c3b909c1 0xde604480870686 0x1b9414c825104e9)) (q (w 0xa0c65a42518cf2 0x28e61de84dc9467 0x2c6251dc3b909b5 0x1140248a330c8a) (w 0x18c032804700ce 0x28f638788c09467 0x1c3c0c881a71c2d 0x1f3c5064a47818e)))) (q (q (q (w 0x462525ca331236 0x292a528c1910346 0xb7448f4a5385b2 0xd043a74a5394a6) (w 0x281c519891b1c46 0x16842ed8841149e 0x21c022808b008e 0x19c03280630092)) (q (w 0xb7448f8a531266 0x1b843098ec4940f 0x388c550820115ba 0x190449b8a558386) (w 0x28cc48d8a07128e 0x24cc27f82dd123e 0x29445234a0794a6 0x24cc529c92b148f))) (q (q (w 0x28cc48d84ff09f6 0x16842304a5d850a 0x1c4a530c59908c3 0x1182534ca5d140e) (w 0xc8c307892b0f26 0x211c3ca85db0706 0x21c04588811106 0x24cc5038a69050a)) (q (w 0x246c1718a5d1496 0x281c66343839466 0x1554412446194c2 0x292e03b80608bb7) (w 0x2240438cc50e25 0x2e4c4734a5d940e 0xd3449189470ee2 0x21c1c08c250682))))) (q (q (q (q (w 0xe0c48f8a070112 0x2e4c36081b694c3 0x90a0dbc77104de 0x12643b886bb16fa) (w 0x13d40be85fa8487 0x8d41a68af714ba 0xe0c48f86eb0dc6 0x90c4a384990f82)) (q (w 0x28cc48d8641126e 0x3dcc636874c84df 0xe0c48f8a07069a 0x251c13786a114d3) (w 0x246c32089370486 0x2394529426f9466 0x1ff431b8a910dfe 0x250c5348a610d42))) (q (q (w 0xe0c48f826f0eee 0x190449b8243128e 0x24aa137ca331236 0x297427d80410c66) (w 0x139431b86fd069a 0x247c121894704de 0x246c32089370706 0x29a44a342439466)) (q (w 0x24cc27f846084df 0x90e506824308c3 0xe0200fc6fd003d 0x281c0448087069a) (w 0xde2319c383123e 0x9ba1bcc92313de 0x190449b86a10d76 0xc8c6f6837884df)))) (q (q (q (w 0x6ac1c1891f140e 0x1ff431943798486 0x11c45cc89470ed6 0xe0c48f8a071246) (w 0x190449b82430356 0x11c63bb8a331236 0x1bdc37d82ff1229 0x2f6c1bc84711866)) (q (w 0x9bc37186910d36 0x6f40e083830eee 0x28cc48d8641126e 0x193449384990486) (w 0x1c4c2738ac686f3 0x1dac5488a4f057e 0x18cc1a687fd0ff2 0x6ac1c1891f140e))) (q (q (w 0x1a0402b42438486 0x1dc40db86e31246 0x2241378243128e 0x12641c1891f140e) (w 0xde44a1864d124e 0x177448d408988c2 0x90e044893f1466 0x9be0448773127d)) (q (w 0x246c04482f1127d 0x1db41c543799466 0x148c49984f7040a 0x1140248b19010e) (w 0x18c032804700ce 0x34c49785551466 0x250c044893f06f2 0xe0e121892b04de)))))) (q (q (q (q (q (w 0x10448e845f19c9 0x249c5b48abf0a3a 0x13dc3c98205108a 0x28cc48d80870116) (w 0x19c02280491632 0x15540318065008e 0x16ac495826f1286 0x34c4978383128e)) (q (w 0x22449f83790486 0x1146db8932808b 0x22449f8a331236 0x11e38388e0808b) (w 0xbd43b682ff0e35 0x205420940498d8a 0x1fc485846e80c7 0x106c030406580fa))) (q (q (w 0x84c105810f020a 0x21e35a867680cf 0x43c30b810513e2 0xc6c18c8067177a) (w 0x28c153408986c2 0x388c1718aa11676 0x33f2045c2850386 0x1ea43a785e9056a)) (q (w 0x2ae468680cd149e 0x13ec4b24105808a 0x2bcc12a8a70840b 0x78e13d81e28487) (w 0xa2414280db01dd 0x291c02082ef02fa 0xb0206dc0c70f22 0xd40198ac7069a)))) (q (q (q (w 0x1bcc66f88ef122e 0x34c019803709e6 0x245c48185a10c4e 0x2b244774255805a) (w 0x9be55f889d19be 0xb448b890304aa 0x34a12ac62701a6 0x95631382550dbe)) (q (w 0x95415ac641121d 0x170c291890284ab 0x23aa160c5ab0b32 0xde632282f59b6e) (w 0x1a3c346812111c5 0x14a42958bc30e56 0x240c3b989130a9e 0xc00088a506f2))) (q (q (w 0x20c45368069000a 0x20bc42b8a951056 0x129c01985ab09e6 0xdc01a825511fe) (w 0x300c4754001856a 0xad4321864511ee 0x448b82b50eda 0xb0450289168003)) (q (w 0x207c55c84eb00e6 0xdc3b98913123a 0xec427c849f0066 0x194417a400391f6) (w 0x13c2001c0031206 0xcc01b85a104de 0xc36f890309fa 0x144828916800b))))) (q (q (q (q (w 0x44447b40038006 0x193447b40038006 0x1a60018cb0800b 0x139470c425591d6) (w 0x243c27d85ce84df 0x376c6f242b58006 0xb060e18aa107e6 0xc48782dd11de)) (q (w 0x243c46e8001120e 0x1a447588fb0006 0xbd6001890f000a 0x23ec43b8ab90569) (w 0xec27242b585ea 0x125a01dc001120e 0x18f4309803b05d2 0x241c0e1863b169e))) (q (q (w 0xa3c6e6403b8002 0x2cea17ac001120e 0xba45008ec50c2a 0xec1ec83d705ea) (w 0x448381c3051e 0x954001890f000a 0x163808a508003 0x29dc479403b856a)) (q (w 0x3bc414389130a92 0xad401d8a470d4a 0xd3458987e514da 0x447780350066) (w 0x2c4a12ac003121e 0xd4019834d1b0a 0xc487800111de 0x391212ac2551206)))) (q (q (q (w 0x1a9448184ff1a16 0x23bc16e82b5006e 0xec001890f0002 0x95448b802d11fe) (w 0xde62538d5a85eb 0x243c019803709fe 0x3bf447940378006 0x9dc1438549057a)) (q (w 0xdc4818a471de2 0xb447f82f51226 0xcc01d8255122e 0x23bc16e82b5006a) (w 0x23ac001890f0002 0x102433d400180d2 0x31c51640038d02 0xa2438086fb0067))) (q (q (w 0x1bec2898032806b 0x20f2019c2890e02 0xde18083090242 0x25da01dc6110909) (w 0x1612034c98111a2 0x25ba090c67f08ee 0x272c4c089bd151a 0xad654d898084ab)) (q (w 0x1c3419a8d250851 0x256c7ea896e857b 0x11943b142f59302 0x26f21c1c6b516b2) (w 0x111c23c42f585ea 0x19344c9438b9492 0x1186363872688bf 0x212441583ad00dd))))))) (q (q (q (q (q (q (w 0x30743148a1519ca 0x11400085ab0aaa 0x11e67a889b088e3 0x1e6a242c0450f31) (w 0x1143ce4497808a 0x136022804c89d7 0x1e2a278c0450f11 0x1e9228ec001008a)) (q (w 0xbea2e7c0450002 0x279217dc001008a 0x1df2314c001008a 0x43c246338002) (w 0x1140008b088c77 0x1bee00087808d8f 0x2a380c0010f0d 0x1142b5400b8002))) (q (q (w 0x1c6e0008c788ad7 0x4600080450021 0x12ba3bec0011819 0x11409144af8002) (w 0x11407141238002 0x40228c4681c7 0x1e160228d328f03 0x1e1e022800116c5)) (q (w 0x1e2600080451abd 0x1e2e000804518b5 0x1e4602280010f59 0x1e6600080451151) (w 0x1e6e00080451ee9 0x87a3cec0011c85 0x11426a421f8002 0x4022802889ab)))) (q (q (q (w 0x402280e68053 0x402283fa81cf 0x4022806e87f7 0x402283a480df) (w 0x40228016874b 0x402288bc802f 0x114000846c8f4b 0x402285ac88db)) (q (w 0x4022843a8b5b 0xfae02283ea8877 0x16a600080450b51 0x1e823d6c04513cd) (w 0x40824045808a 0x600081e2820b 0x12120f1c5cf0909 0x13403146338c66))) (q (q (w 0x5cc0808484809b 0x12c4305406382ea 0x12bc2a884ea8203 0x26aa305c5310a5a) (w 0x26d472c8599005a 0x1fe615a87d88f43 0x35e410581150bed 0x3b141ff40df81be)) (q (w 0x4240d281a705ca 0x1e408a854487ff 0x3c340838060902b 0x44c18d8d23083a) (w 0xf340cb8702820f 0x4c40b681130642 0x1c3c258829300fe 0x3cfc0838cd48263))))) (q (q (q (q (w 0xa4c258816d02d6 0xcc403241078262 0x4c40838f530416 0x41e089802d0526) (w 0x1792098c0ad0e4d 0x37441058eb10476 0x1dd4212861719aa 0x1c0a1e6c1070962)) (q (w 0x6640b685470746 0x7438783cd050e 0x12c403e8113020e 0x4be097856a820f) (w 0x25e21d1cd791711 0x144c26e43cd9b16 0x31606281448bcb 0x2ca187c363061d))) (q (q (w 0x1b82164c1090592 0x1b8608c8363837a 0x26aa3bac80f0c51 0x26d42cb859b0f1e) (w 0x1a6c1de8f6e8f1f 0x373c077480f8b16 0xbbc28980411f06 0x92c009482f818e)) (q (w 0xbbc71e424b88ae 0x215e142860e9093 0xf2e04086c10795 0x31c5d387371091) (w 0x1dd63ba8412914b 0xc3c3ab87590901 0xa1c10980468eaf 0x6341cc867e808f)))) (q (q (q (w 0xb142398e249153 0xbea162c76d1456 0x346c07548099012 0xcf415340eb82fa) (w 0x24220a0c70d0282 0x1f422b48bd8976 0x19044d348e18102 0x1d7c47a867691c7)) (q (w 0x5ac0b38b6e91d7 0x1d7c23f8cc11b92 0x23406c48ef86ba 0x23417889a6811b) (w 0x36632289a6811b 0x2344a9809118ed 0xbc60468b288123 0x2344a980c101b1))) (q (q (w 0xbc2046c4bd0122 0x254c62580918506 0x1aec1218e248183 0xcac049888a81b3) (w 0x1d3423683808127 0x1ab40498799090a 0x152469b84968127 0x5c40bb85f30f92)) (q (w 0x10fc2e585970126 0x1e5424f84fb142e 0x21e453686ad1106 0x237443b8a4f11da) (w 0x135404f862a8127 0x24c68685e907f6 0x293c55c8a1711da 0x127c27d88dd10ee)))))) (q (q (q (q (q (w 0x115c0b080f08127 0x101a178cc270806 0x7b2245c3bd0916 0xf6a0f5c1eb0462) (w 0xee40f581bb1d8a 0xba42458061128a 0x124420241eb8082 0x20d43ff41ed87b2)) (q (w 0x8c602082ef105e 0x275427a864f12aa 0xf6e27f8711139e 0x7447d186b90cf1) (w 0xba476282d283a3 0x1bdc37e84de880b 0x18ae1158ba68917 0x4020f3cfa303cd))) (q (q (w 0x1f8c0868d2b1432 0x40638584b10af2 0x19ec5018d1d202d 0x1a541058f89096e) (w 0x12c47008a430db6 0x1b0412544b7820e 0x92e3b0875d06c2 0x16642e1802d0121)) (q (w 0x1c464d986b98b42 0x26c23f1c6b912a9 0x192c7c846b98d72 0xa0c72f80d30a22) (w 0xb42e187090e32 0x6c23ffcc010fc6 0x1f8c5bf86b90da2 0x29f41b683271802)))) (q (q (q (w 0x1ffc617824b001e 0x1a0462b424b8b2e 0x248434187e50d73 0x1f0414c81ab1436) (w 0x1b9214cc2f70c22 0x6c413387e50d72 0xb6c14c8e5f110e 0x2b341b683270b86)) (q (w 0xa662cb824b0e22 0xa6614c8c010fc5 0x34c44d84b10a75 0x9e435086b31dce) (w 0xd1c53e836d0532 0x2b3461785c305ee 0xa6612587110b2e 0x1c1c38c8511096d))) (q (q (w 0x30bc14c800f001a 0x165c1258711159a 0x17c7c480de8497 0x41c2cb8e010db6) (w 0x1a8c66e88b881bf 0x37c38884b10b2e 0x170c1b6834d001a 0xa0c72f40df805a)) (q (w 0x337c01685c301be 0x37cc45c40df801a 0xd1c19380751cbe 0xb42e180df001e) (w 0x34c2588fd68533 0x21cc14c871100ea 0xd1c2cb84d68533 0x1f9453687ef0962))))) (q (q (q (q (w 0xa0c0698e5f0362 0x9e401685c30fc6 0x37c007829906da 0x37c2ee80d281bf) (w 0x1db461740df8506 0x249206fc24b01be 0xd840cc41b1826a 0x1db4538424b80fa)) (q (w 0x2dfc47082c48533 0x26fa162c5230d76 0x25744c982c50c96 0x1aec17f8b56896f) (w 0x264c61f84b70eda 0x12de1ae8bb485ff 0x73226bc40305a1 0x405417f41cd84b2))) (q (q (w 0x1f9c63242ff8e12 0x29cc2e78c7e8a47 0x17763c484848a77 0x2443bc8807136d) (w 0x2e0c4ae8ed310e6 0x25244d085c71326 0x171e17f89cd12e2 0x192e4a482ff09b1)) (q (w 0x192c4df80d31279 0x268417f851b1cc2 0x146e2e389931292 0x146c4c98075187d) (w 0x16c42f4862880eb 0x131c08f852a8a37 0x20c444e8b690aae 0x154c41245c79136)))) (q (q (q (w 0xeb4037464b8766 0x295c44e8825098e 0x2682037c82b157e 0x1d603a894913d6) (w 0xbac168828d1d75 0x9ac1a082ff139a 0x1d44948aa50196 0x24425089cd00de)) (q (w 0xbfc4db814d0a3e 0x25244d08f1501a6 0x13644a789bf1692 0x18ca037c2ff1292) (w 0x9fc207840b03ee 0x21643ec86610cc6 0x536681806e80eb 0x1c242e284bd09b1))) (q (q (w 0x2632135c11108f2 0x2da452c88bf0f0a 0x13642af85c3113a 0x12f44f142ff897a) (w 0x136417f809089b3 0x1716268896285ff 0x175c39583730e9d 0x295c5b48843111e)) (q (w 0x166c2e2850314b2 0x140e17f85c30abe 0xbfc2e2c0df0e9d 0x140c046800d0c5a) (w 0x9ac2e184bd0222 0x26408f80fe811b 0x12a404c80b68223 0x200442384c70a56)))))))) (q (q (q (q (q (q (w 0x223c444889316d2 0x1ebc1f540998942 0xbfe44e889b16d2 0x4c429485fd15e1) (w 0x29b44188afb0e4e 0x140e2cd84a10abe 0xbec6c787b30131 0x210c2eb85a506e6)) (q (w 0x17a42d886a10a06 0x157c17f874f0e96 0x2441738abb0b36 0x2342e1826b09b2) (w 0x23bc188408d8e12 0xb14046426b8eda 0x2343b68b57189a 0x1bdc43e8b7e858b))) (q (q (w 0x232162c2c5011a 0x23214cc2c50532 0x23480a8299090e 0x8c265408d8e12) (w 0x1c043da4299804e 0x35c07842c5816e 0x25c15d40f182fa 0xb9e4f988228577)) (q (w 0x185430980bb0efd 0x2364a7808c8623 0x2042101cda30405 0x99c68f43738c76) (w 0x5fc54b86e90e86 0x1ddc28c85fb02e2 0x293c0a744878932 0x53e440884710ee)))) (q (q (q (w 0x136620585530a51 0x7ae0f583f30025 0xdf2234c59908d1 0x2a443ca87130ba6) (w 0xc1a281c89d1146 0x125c3a6846d0f92 0x21e45368799090a 0x220c3ca8877149e)) (q (w 0x24432689aa860f 0x265c2b3849688db 0x230c24b4553918e 0x154e2a985590aaa) (w 0x6d60da83490571 0xaf475482ef0731 0xa1c5a184290e76 0x1c346fa802d066a))) (q (q (w 0x13d406580e0857b 0x10a61778bef1796 0x29c4392847b061d 0x1d722d2cb150d76) (w 0x174e34886b511d6 0x1bdc33d830b0e7d 0x1a4451185d308ee 0xd841af80130d82)) (q (w 0x145e6f585168ba7 0xa351c02d1425 0xc04294872d03e2 0x1f7c3f98805111e) (w 0x1b1a001c6f50fc2 0xa1450746b98fbe 0x2344a489648d8f 0x17d2368c77312e2))))) (q (q (q (q (w 0x4062bc81010e6a 0x25ba2fac70f15bd 0x1ba64b186d10c9a 0x2c02388c64d12c5) (w 0xa0403a45178a2e 0xa4c4ff40759066 0x1c2c09f85790202 0x46438789d68203)) (q (w 0xef405f80608e33 0x1cb608c84db09be 0x2cea39fc6b30dcd 0x10fc0f142cd859a) (w 0x1d0e3898877142e 0x1db64e0802d134d 0x1dfe04886411355 0x1afc4d34799934e))) (q (q (w 0x26ac327864112a6 0x288c18747af8122 0x1cec37147e39aea 0x1c341428df505ca) (w 0x1f8c187875b08e6 0x186c3e6473b8ed2 0x1f8c0f2873b0ebe 0x10e44cb41e58ed2)) (q (w 0x1d6e32689888e77 0x90c4a98649134d 0x2441ed89aa8c93 0x1f9e0d883188fcb) (w 0x18a23ffc70f11a5 0x144c0f5434b8696 0x8c6289823083d7 0x201e04882dd1355)))) (q (q (q (w 0xa9c318848d067d 0x376c37b80a30026 0x70c69a8169059a 0x1ebc1fb8e231542) (w 0x269c4038967050a 0x26ac32686411312 0x30e416c87230122 0x291a246c0911356)) (q (w 0xb744a98967050a 0x201e04889ab05be 0x1c3c08c8a750e31 0x1f2e27887ca9023) (w 0x83241ac68d092d 0x36a4525420d889e 0x82c0338013082e 0x124c4d740678422))) (q (q (w 0x98e13184d2882f 0x10cc09788e50125 0x26a409887291462 0x19344d386b30296) (w 0x26b424686411ece 0x2a44536885b0eee 0x231c3a5889d1136 0x165c2e580911356)) (q (w 0x26bc2f185e70d42 0x24e427240938eaa 0x26ac14688e30386 0x1c34619412f8122) (w 0xc8c0f883aa8297 0x2cc4300866309ca 0x1e640a589ad0c12 0x226c42d8a6d1352)))))) (q (q (q (q (q (w 0x165c35085c10ea2 0x1acc471412f825e 0x4be04889ab025e 0x15ac6b9829b1311) (w 0x1a04431844104ce 0xc9c53b8ccd06f6 0x3de44d6848d0252 0x228c5488a6d0f2a)) (q (w 0x1d2c436889d1136 0x172c463812f12f2 0x26ac04986a10b2e 0x98c20b80c10122) (w 0x1c944d3409388fe 0x26ac327864112a6 0xdbc23d81298122 0x5b404985bd1262))) (q (q (w 0x2040b685c8825f 0x2df4324414b825e 0x11b4131c9890932 0x2444d5814b0eb2) (w 0x387c060412f825e 0x6c60d883208297 0x2ba14dc28d1216 0x2e6461283010356)) (q (w 0x1b9a057c279064e 0x254a1d5c6e50bce 0xb7416f89671c46 0x1c220bc0911356) (w 0x3a94172860f046e 0x10ce056862e80e3 0x52e2de812f0295 0x21e43f78343015d)))) (q (q (q (w 0x220c3ca887713ee 0x11060db8978815f 0x2bc389850104c5 0x24c7bc89ad0882) (w 0xb743b885bd025e 0x2444d5814b12ce 0x24438989aa8297 0x98c678887684c7)) (q (w 0x2444d582dd0b2e 0x121a227c14b135e 0x1b24687891918da 0x13ec28089971312) (w 0x165c15782dd089e 0x26ac0a589af0126 0x121a227c9ad0122 0x301c4518795100e))) (q (q (w 0x26243648d0f12f2 0x165c27d8501132e 0x26ac0a589af0126 0x4a2236c9ad0122) (w 0x1b244cb88d10786 0x21dc5278c0712f2 0x26bc049859704c6 0x26b404889ab0296)) (q (w 0x98e236844f12ce 0x4bc131841711c5 0x254a131c0911356 0x4bc4308e230ca6) (w 0x21dc5278ac712ce 0x12344c485010e26 0x165c04889ab04c6 0x1c6220bc14b135e))))) (q (q (q (q (w 0x113e08c870f1476 0x127c27d86ad0e85 0x123404889ab118e 0x2f408c82c888db) (w 0xdac16b82d102ce 0x4a423d85730026 0x11b44cb850b041e 0x17a44bc8967051a)) (q (w 0x3d9c6038ac711da 0x21e443b8a6d149e 0x269c24c887b025e 0x26bc13184170efe) (w 0x24e2cb80930296 0x13d44cb80db12a5 0x24c38988dd0c9e 0x26ac131848d082e))) (q (q (w 0x142c06d40938122 0x12643b880d881b7 0x265c06d80c08253 0x46451d872c825f) (w 0x26ac097875a8297 0x13ec4d5412f8122 0x82131c12f0122 0x29dc1a1837d0a92)) (q (w 0x24c24c8441064e 0x220c3ca887914da 0x26ac16e82630e26 0x3de44d687710122) (w 0x225c4d34021935e 0x2444d580930c8e 0x26bc01089890ee2 0x218c2a9877c8043)))) (q (q (w 0xdf4394837b0e56 0x2eac21f83068593 0x2b1c54482c90656 0x12f42e588c70d5a) (w 0x21dc527887914da 0x98c38988830f2a 0x2444d582dd025e 0x26b2010c021069a)) (q (w 0x8601082c99ef2 0x25e2183c4650ec1 0x1dc40db83070866 0x1c4c43c8a6d0126) (w 0x259c164848d04c6 0x24e04889ab0042 0x0 0x0))))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,1787965339641208836),(1,2654108564821225179039410461579051854360698930),(2,14295916713),(5,1842008533760098308),(6,136903896236219),(7,16711630906),(8,2804202359321729925138),(9,13825851550),(10,7140250009032021575736528674111565),(11,63478344428853673424253514696039317508),(12,981874339568910491),(13,981891931754954907),(15,127007754616998),(16,123709688594487),(18,8377100688286760867958216534483026),(20,255943100278758124813880449041624268414127751307689988),(21,905332389907071057),(22,2089179),(23,9372063011360159899774),(24,16980582587),(25,14295834803),(26,118761551634611),(27,777511577262194832877031866391),(28,102766738402476070705774612),(29,1058472919515340958),(30,8671010170415783207082),(31,1067482319807004875),(33,13423149193),(34,14943574136288721600516),(35,9187537018878898430123),(36,1148554809949610153),(38,262466865186226009010262474756),(39,15906611389),(40,38387342839918694712909846),(41,94569275646117),(42,1153061708313141455),(43,4612172439626495483952),(44,1878054926387961875),(48,13691617436),(49,240187571256408378218071080964),(50,9371792768990681841823),(51,8670884048183659610267),(52,74961223073315474117181496),(54,1117009269243183173),(55,16913473660),(56,73752334165252326387155092),(57,1540300898059329558),(58,567659611650740237131398539411679724404740),(59,873801142919995547),(60,14698569890),(61,8265123246297402040404),(65,139100771614868),(66,127008761438415),(67,1148547663123988682),(68,77078356111383185996529823),(69,1099005315289374889),(70,16711131221),(71,1369127825113989160),(72,16711893082),(73,140202833821786),(74,13020446739),(76,943393729396104918134455730261),(81,127008827957397),(82,106663500800149),(83,129208120090800),(84,8781713157805590405283),(85,3947936532235089715226),(86,15704498285),(87,933478727717994744377690751031),(88,73753109108653454597046427),(89,63475763668198435427893396),(91,151734483853330),(92,106663500816533),(93,13020446869),(94,117111008805013),(95,959373384130732181),(96,14631108698),(98,8117526762517664342170),(104,1252030385236402194),(105,136904634491092),(106,1040432681274720425),(108,1153061707843240104),(109,123709353959593),(110,1058472920656478411),(111,136904231067743),(112,1540284404982284310),(113,37479504587904174327562244),(114,96768366002340),(115,25692219515670119061798916),(117,68010047220550132426768520),(120,8302007711856162234504),(121,136903023509662),(128,9335110967620284145826),(129,130303403532450),(130,8376949639651592785759481083707396),(131,120410818961567),(132,13020618931),(133,1148544913740472483),(135,873801142920011931),(136,1270046982769172501),(138,986394983572717723),(139,604186376143618027993171329179),(140,14295916706),(142,871611341004838072228642357280),(144,71939757254721205347827882),(145,57491017589530227767376192838092308498),(146,102770500979814154577051677),(147,140754602614959),(148,1148544913673625768),(150,1243046825682968594),(151,123709688594516),(152,208922913775708),(153,109963646017594),(156,1157554312018534575),(157,123157987205275),(159,9445872510601206079675),(160,1139532214109094045),(164,9408897950512796254391),(165,73752592536779442850463906),(166,16711950460),(167,13909417042062166655007),(169,117110606356664),(171,14094852773211552759839),(172,139651869827254),(173,8539161867807030507627577195438102),(174,122608030015637),(187,1297089471455674396),(188,828762947421708424),(189,14020669548871533035612),(192,123156108132508),(200,117109935120548),(201,8486524692189158899862),(202,8080547705979137286298),(204,70729171052474814881349786),(206,1153061706232447158),(208,9445881522748263243962),(212,94569275629730),(216,65893467783028445508092055),(218,11437445227251558137903),(219,17114603707),(220,155582774550546),(223,792376528107145132633334587418),(226,140754468823253),(227,71032915225967506482290846),(230,100067035119783),(231,1035923583082487970),(232,71335294362929936121258146),(235,140203236384963),(240,1013428677710069917),(241,23576857594774246886965252),(242,17114833079),(243,69520023849412203342274724),(244,136350717116519),(245,7859218299542027092124),(246,1040450275071565960),(247,126458870571104),(249,4685914399168258334775),(254,60153611234756722313895573175625154594),(256,9408879919619531792553),(257,1040455772361261255),(258,954863184681574454),(262,1071985919098757325),(263,8523368656685273522371),(270,114859537981652103437107245),(271,8539877397150623018251541990006788),(272,4686036005154961473596),(275,1914088669464338473),(276,8523301081247567298711),(278,3615931166055868063782),(279,1144014369366941753),(280,123159598145705),(281,9445881512852390150330),(288,3568263526443546791099684667418792828747341842),(289,1153061707843240111),(290,1342104577746755623),(291,6369414459848786694579663816376346),(293,77077654918930103683768474),(294,1441185969377509405),(296,9445804952208749117608),(298,628948501844129330158283505746),(299,9408897950511386706078),(303,8302007724501754216617),(305,123709688594521),(306,17114603727),(309,1148554809613705399),(310,1369121227842879528),(311,1040455772226904222),(314,97318457409704),(321,2040039),(324,1589427),(325,123160269275327),(327,1040442027123564713),(328,1148547663124029642),(329,13020651699),(330,544986138151518264),(331,9335070431924901658807),(332,1531274456545771525),(333,65894058083342404176658583),(334,1121530462130905237),(336,252562438029986282804158283780),(337,103366442385556),(342,37782916796577929981739082),(345,1148544913606402223),(346,1116994974384062515),(347,1139542112129949884),(349,93694038668630720082255891),(350,9445881522747524939963),(352,127007083389097),(353,9445746397715535306924),(354,2435123355511563632644),(356,123709688873050),(358,69823804871354847736512663),(371,4686036004055382925374),(376,8265145766499528933512),(378,614087779583185000446676451410),(381,217708537167902),(383,14130768963747359424597),(390,38386973864503724363874363),(391,140201558532279),(392,1040456320841826472),(398,1135043461243666541),(404,1058449279075770522),(407,139104060407995),(411,1071985919098577069),(412,4686036005155095937084),(418,127007083356328),(421,1765453939111026734),(427,115463853326510728799469599),(433,127007016165539),(436,139650796044470),(437,1040435979809480854),(438,123157516902454),(440,572025880273756245),(441,1490727762825199620),(444,4464521941787011907606),(449,1153061708111814839),(451,1540282755513360451),(453,71335294322393141763981475),(455,3858494442074848869453247879751608033217757188),(456,129208120033446),(460,11476992165),(463,1765455589385273416),(465,918837140267589786),(466,22972025817643301749407765),(469,1071986468787577008),(471,127007418769566),(474,140201558532283),(475,7564070400960079577224),(479,112163609419970),(480,9445849989301513732216),(483,1540282755513393219),(484,123159530176595),(485,9408902441467032993960),(486,9335034390480813768762),(488,828762948092846216),(489,12027736546106405347394),(490,8523328119890110709896),(493,15033376857),(494,10441334571815429300290),(495,126457663250626),(498,106389051217826614434390085),(499,841875397305817491642277077012),(500,102762089251004096147169351),(501,15385147557460872699908),(504,126456051998774),(505,110513200947369),(506,1715997914080157784),(507,8707903644818099069097),(508,13355929156956256428111),(509,56826565858344052927001820857096323102),(511,1035934579205447845),(513,123160269275287),(514,7158160957198992457890),(524,1144041311227420798),(527,544987237663047702),(532,103370573929364733565870171),(536,129208119845033),(537,208922913775675),(540,544989436686303282),(541,58488242837371877212565707232567984132),(542,12986944728738331992133),(551,990910679573143714),(555,123160269275294),(559,138551887888505),(560,14020534418896506036332),(564,12987052816778924875808),(565,63477574189989475275853967130372931650),(567,76773726363573865208463530),(568,115457101809198392788320341),(572,126458871218272),(578,1747438439814627332),(580,1513254010252525640),(581,1022438076189417620),(582,119855156772921),(583,12987079838376420573215),(587,1769956437951479812),(589,1058467421688979645),(596,12986944728738332057629),(597,9002884907464316436631),(599,1787979085415464964),(602,1058448729051619482),(603,9408911463508352622755),(604,73752629430267590873817236),(605,119860996235427),(615,1135007169977983033),(616,1720444883154198583),(618,2877935295169348952082),(619,67708074074122097436057778),(620,104576031423285595912945741),(622,990910679573102740),(626,16040911006),(629,1783467236833591300),(631,1878059873988960291),(632,1805985234970443780),(641,115759111777066876496478264),(643,1008922878186299481),(651,1153061709319676091),(653,14463967798671241338958),(654,224855362748446),(655,1135030266031145053),(657,4685909876325432614934),(665,9372081019710080008285),(666,16443195450),(667,130857387352233),(669,115457101611025164501631006),(670,4612231013362437890104),(688,4612100383681993441312),(697,122608902586519),(705,1139544861915750613),(706,71939757254718455763452074),(707,1441255788768526368),(708,9187577547977010069700),(714,8265096210405583953978),(718,12986944727089064615967),(719,1720477324451766382),(721,11438125272444625674278),(722,9445881522747994464425),(724,217709678387246),(726,14353287334229856444462),(727,1720444883556851791),(728,210015244476447),(732,14631469139),(734,140202833862830),(735,1098981675453792404),(736,981884782848458815),(737,17047691390),(738,14094433991775138848830),(739,115758115625862551181082653),(742,37783396411924394239557688),(743,213860246470686),(744,1693419986855043127),(745,77380661434353772427468987),(749,12544348970109601751108),(750,314470321617926425320769159172),(751,129208120066204),(754,990909029500354708),(756,210015244501039),(757,9335124487216131694765),(758,1531277205727518793),(762,1058472920320983227),(763,103366643761306),(772,1135035763588440154),(773,57491078444189398967406892503074553860),(774,17047576702),(775,117110606323890),(781,12752183455),(783,1053937981793280162),(785,11806479191216153272361),(788,215509513912350),(789,1139532216055193765),(790,139650460467263),(791,208915598770235),(792,130304477339796),(793,22972025741072761161400324),(796,12987079838376689074256),(797,1787965338231652356),(805,1531273906991308877),(813,3121499),(815,210015244632123),(820,37782916783066031587999818),(821,76775607935975732257636522),(833,129758144553130),(836,8302034753247350751391),(837,1135009372893061174),(844,572007186361204758),(849,140204376522835),(850,139103322153170),(851,208923115102268),(854,208915598581789),(860,145657137991884338798340874955976585134084),(863,129208119910569),(867,1099007517198532791),(870,140203773485214),(872,16711598134),(873,1697925783156621341),(875,933445177037821636662268747858),(877,16040943774),(879,16711950549),(880,1040448626072551593),(884,13423263798),(890,237501088940082),(893,1769950939722170372),(896,1805979736741134340),(898,38387859308217061452742711),(904,109963377582134),(906,9445881507352818344105),(907,14228111443),(908,990910679573086370),(909,1751946989861617668),(910,75264635273027666491039939),(912,860270550479233112),(919,1540297599524495382),(920,36573400640615597048528916),(921,1121530460251766941),(924,14130620340011451170884),(925,65894279133473979893219378),(927,1062978720179552432),(937,38387453497865138430525490),(939,77682892686577302802784439),(945,9445881514501254660270),(949,3449143),(950,126452293746778),(951,1540340482491244632),(953,2072825),(954,32039412254177979615526942),(958,14463967798669093511201),(960,8376949635118416150647697652203550),(961,15436415097),(962,115759333264102050484625412),(963,17115798362060730241688526345308880900),(964,1751970081485447198),(965,225328059175747842285173432324),(966,134155586912443),(967,5132063715691063323136619539529823),(968,115457101723629448165965854),(969,1585320401255964752),(970,3547457),(971,134153036554397),(973,7951576103739031241815518142332974),(974,1022656044101626310457158811652),(975,17114800297),(976,136354475212895),(977,127243058445614023782727747),(978,470966416113736319603704212603372017197074),(979,1396148323836420118),(980,1860056473213247567),(981,233103042428978),(982,614054530138126393590352691218),(983,129207247495258),(985,3252501),(987,3350805),(988,3186967),(990,3350807),(991,3186971),(992,15772475558),(997,1301582076704948228),(998,131406673731742),(999,1013420429426483369),(1000,3186987),(1002,572010484694827070),(1004,227055728476210),(1006,210015244525599),(1007,231453774987314),(1008,235302065684530),(1009,140204712902839),(1010,123159932780633),(1011,65893467774016297914032279),(1012,14020579461491594838141),(1014,3383611),(1015,3416379),(1017,3547451),(1018,878304192523108507),(1019,14130629349410131820570),(1020,124830741298040616528920658),(1023,1058470171541651618),(1024,3383643),(1025,3514711),(1026,3514715),(1028,179775386009630),(1030,3187019),(1031,1139527817472065737),(1032,990910679573176482),(1033,990912328840634522),(1034,8117553791814291906722),(1036,139651399532665),(1040,1071983720075174051),(1041,210015244476478),(1042,1531274456747122756),(1043,63475763668198435159441435),(1044,1148520721666203814),(1046,29622150964806124059451447),(1047,120960574890153),(1048,3416411),(1049,229254751731762),(1050,14499703851815465615364),(1052,855785096552456355),(1054,1270064574820999191),(1055,604181540292752104437975629972),(1059,3514721),(1060,103365704229012),(1062,3416421),(1063,3449189),(1064,129756332163183),(1065,1153052362262978765),(1067,14295728311),(1069,3416427),(1070,3481963),(1071,846808417636857878636768485464),(1072,126458468565082),(1075,140754603065503),(1076,9003069570994776064149),(1077,11437553313642615029782),(1079,14093884488297558581339),(1080,1148544912062865577),(1082,9371999958216127406176),(1087,227054654545955),(1090,463922444840378441),(1093,4612231013361833705528),(1094,1071985919098699949),(1100,2213875031462952386601),(1103,38387453542908282603651134),(1106,1157564207287935145),(1107,9002839868169507848340),(1108,8781708636060128682147),(1109,138554169589859),(1110,106390158162085375443140688),(1111,7416419872881476010017),(1112,136354878259320),(1113,117110606282916),(1114,1540300897656700950),(1118,1099007516326133923),(1120,134154714276004),(1122,1540284404982284358),(1124,102763159216209064656003092),(1126,1540287703919845449),(1130,1062978720179380399),(1132,130857387466947),(1134,206716306890808),(1136,15034212527),(1137,126458467917914),(1139,1153061707440439470),(1140,126456320434234),(1142,25636626463),(1144,207266465407038),(1148,130857387475139),(1150,8523413676736950714534),(1152,1099007515990450354),(1158,9187325323305381281940),(1160,1071985917353828522),(1162,628943363761831025346809839786),(1164,1720477324451766366),(1166,1531292599292960836),(1170,119857237680279),(1174,1135035760232996921),(1178,113262516822174),(1181,4686036005154894553148),(1184,8781690634857973399710),(1188,2040021),(1190,1121530463070388392),(1191,2040033),(1250,604186678928520289856481624218),(1255,136354475966553),(1256,1098981675118133305),(1257,900819989153128502),(1259,73752592536779443454623906),(1260,1098997070630109380),(1261,13873068559296700874808),(1262,127006882160751),(1263,8670816494189718904986),(1264,3121493),(1268,1099002567986790587),(1270,1139540462862508220),(1272,139104127639708),(1273,1724947384008138837),(1274,2761035),(1275,3383607),(1276,633893310382795286448174571714),(1277,4686036004055785627703),(1278,1062978719374139562),(1280,8523323608043005337778),(1284,102266259726501),(1285,14094366441082954178654),(1287,1099007517198532786),(1288,229263408775218),(1291,1860056470998630479),(1293,102266125508775),(1294,841872978125859563940730282035),(1295,1540292101362303055),(1296,140204713033950),(1298,9371954912317672464473),(1299,17047027838),(1300,1099007516393103538),(1301,140204444598494),(1303,563010433741979690),(1306,129208120066218),(1307,1071985917487964323),(1308,8117540287063462060180),(1310,14295687332),(1311,1148547113099509926),(1312,1531273906991308805),(1313,1099007515789058211),(1314,1540287703517167695),(1315,123709353771177),(1316,1062978718233223331),(1318,1711436584387829820),(1319,3383679),(1322,140203236188329),(1323,3416405),(1324,12544222869869992517705),(1325,29622077177831479294066738),(1327,210564597612600),(1329,128656686538949),(1330,15436029957),(1331,1720444883154198590),(1334,3416445),(1335,3121529),(1336,140754603008190),(1337,210015244394575),(1339,208915598639163),(1343,139100973129882),(1344,828758550046359688),(1345,4686017983609357975608),(1346,3219739),(1347,104466222637210),(1348,210015244378174),(1349,1144036913717887150),(1351,4464508416693807546400),(1352,3449209),(1355,16980484252),(1356,1071983720075485385),(1358,945892580172066512959607341117),(1359,194072326029406),(1360,127005875314838),(1362,210015244525630),(1363,1148521271623344282),(1369,71939794188723605458084010),(1370,1558298803558899738),(1371,114857251076368393546211388),(1372,3383639),(1375,3449175),(1376,572013783431135311),(1378,4685936918815662743614),(1379,210015244501047),(1380,210015244525623),(1382,140204444573918),(1384,4686036005156035461182),(1387,208922041360443),(1390,140203236540582),(1392,1153045214564786336),(1393,206716306915383),(1394,186925097590789),(1399,1153061708111864030),(1402,121510263562434),(1403,1067481769648562348),(1404,15503581347),(1406,136355481845859),(1407,130305551278274),(1409,76168525286725338861633592),(1411,14228742341),(1413,218254937333778),(1416,30830375736082308503060484),(1418,140204712976606),(1419,7969822202240259309704),(1422,15705358435),(1424,112161730027669),(1426,15238064573652946378846),(1427,104466222637083),(1431,12544276913065319637074),(1432,208915598762044),(1437,69823804871354847736512678),(1442,1720444883154198587),(1447,127006882062499),(1449,1099002567986733239),(1450,1531274456747122708),(1451,140754200461481),(1458,72241988714110318246510746),(1459,114854963468408778415644764),(1460,3449173),(1464,106389051217826615440957501),(1466,37782510954696409776357408),(1468,4686036005155968368732),(1470,1153061706299465897),(1474,572011034853228594),(1476,846779546229661850),(1477,119860593516741),(1478,1008926177526521949),(1483,15772475590),(1485,572025878461775931),(1487,1053944575775555645),(1489,1144036913717919918),(1491,139103053717676),(1493,210015244181535),(1495,11585127268431583174682),(1496,8523251547150365376681),(1497,115463853326510728799469615),(1498,1071985916682657955),(1499,126458065264724),(1502,1058450378654703779),(1503,1720444883825385566),(1505,1711436585126076507),(1506,4612127424523493089339),(1508,855787295844130979),(1509,7416419872882147115156),(1511,102265051635863),(1512,188574633525308),(1514,1540282755714842694),(1516,1720444883153903647),(1518,8781713157805590569165),(1519,140754468831420),(1520,9335110951675620638893),(1521,15906726044),(1523,905324691983769766),(1524,116561655308372),(1525,981901275522916436),(1528,136905573867704),(1530,209465085984824),(1531,123708548628649),(1535,8523251548799699968169),(1539,210015244501051),(1540,126458804101314),(1543,4612172461069388365874),(1545,1071985916481134748),(1548,1139544861982859484),(1550,210015244632155),(1553,11806479191216354689072),(1556,9150593986731625611357),(1559,139653010899039),(1560,1540282755714842646),(1562,102265856663610),(1564,119858042708058),(1565,16644882600),(1566,12544222867670566584397),(1570,4685914399168258334770),(1575,213307135008786),(1577,828762948495548552),(1583,1022421581367271574),(1585,4685954936513512489010),(1586,11437553315291949621270),(1593,106389051217826065685258313),(1594,572025879401316411),(1597,12175328514744127152194),(1600,128657827389637),(1602,116559507824724),(1603,138555109474428),(1605,231453775011890),(1607,1540282755513491478),(1610,1693419986855043128),(1611,126457259958374),(1613,136355146301539),(1614,13423149177),(1620,1720444883825385569),(1625,1540282755513016339),(1627,9150639029325103300719),(1628,1540282755512967187),(1633,1040432680335073416),(1636,123156577591392),(1638,572025879535648827),(1639,73752592523266994365243547),(1640,1071986469458690123),(1644,9371999958215322099796),(1647,16711852215),(1648,2892123),(1650,1540282755513491526),(1653,12544200351321898524740),(1654,13624737989),(1659,4686036004055584309303),(1660,227056332455986),(1661,13624737991),(1666,563009331009085466),(1672,12765570287955625025562),(1674,1144045709810909342),(1676,97318457401512),(1677,106663500832919),(1678,123159329726664),(1683,9002929945110193062036),(1684,8486475165788941131912),(1687,29621708112329671178600470),(1688,16980213949),(1690,138554371817629),(1691,208915598639149),(1692,1720475121737277499),(1693,995399983804268701),(1696,187475122028636),(1697,229256563884124),(1699,12987232960764153921624),(1700,209463542431794),(1703,15436677241),(1704,1139541563380875466),(1706,210015244476471),(1707,117110606332082),(1713,126035128795223068785655858),(1715,3137883),(1716,14130629349410131845146),(1717,11437553313642615029798),(1724,13691756731),(1727,207266465456183),(1732,12544348970109601751060),(1733,139100973129898),(1736,12544200349672429731907),(1737,15385147558010628513842),(1739,120960776315090),(1741,7379526384184972198036),(1749,119860459299015),(1750,71939794188730202729169068),(1752,71335294344902343740719266),(1754,12618036870511575318601),(1755,16711950505),(1756,123709890928812),(1759,9335124487216131555484),(1761,1135028614817333413),(1763,1067477920552427668),(1765,9003078582589929660564),(1768,121510733455532),(1769,1139541563380678826),(1770,9408879933364098293918),(1771,1071983718733037726),(1772,1148544912465666214),(1773,127007486189734),(1774,15385282685239023853623),(1775,14130777950603501297690),(1776,1396185707164540963),(1777,9408879925118163730598),(1778,113261980008599),(1782,139101912670395),(1783,959382731724456093),(1786,140754468896988),(1789,17181941973),(1790,8781708641010212880551),(1791,7010605019008362463400),(1792,8670969634171584471212),(1793,8523224525002509721750),(1795,139102986395832),(1797,71939794188730202393526444),(1798,38387453493361539474391072),(1799,1071986467646333097),(1800,1062978718635778217),(1801,1148548761762881719),(1803,9003024534998502178964),(1805,1878069771338784859),(1808,1040435979809603753),(1809,127006345191593),(1811,131406606360739),(1813,1153051260939133103),(1817,8634080632029593223327),(1819,17114833109),(1821,3088731),(1826,1540297599524495430),(1827,4686036004055584063548),(1829,17181941933),(1830,12215083159),(1831,1144019320927740062),(1832,842270998262964375),(1839,1035951068121186399),(1840,1144052858850607199),(1842,13355938164705535516714),(1846,136354475868249),(1849,1062978719843868847),(1850,116559507677268),(1851,126458065649748),(1852,1148531167496462499),(1853,68311909709049317496742046),(1854,138552223965370),(1855,1693479915943305304),(1858,228706942173246),(1859,1098981675118174356),(1861,113263121064133),(1862,1098979476430422164),(1863,113812272791734),(1864,116561655308377),(1865,101166680973448),(1866,1098990471815135380),(1869,4464553465334397861943),(1871,1135030259722166361),(1875,1098981675453792420),(1876,1098999817059991709),(1877,138552693194835),(1878,136352864600167),(1879,9003069578141601644703),(1881,1711496513744511068),(1882,8707921672961711882405),(1884,14094366441083222614110),(1885,1135009369202589759),(1887,104465887019158),(1890,106664910143639),(1891,73751337987024202405077140),(1894,138553901154425),(1898,9298194964216057405525),(1901,846820508370924167308899942482),(1903,1098981675453751465),(1905,1008908579635978298),(1909,1035930177400258623),(1912,123709823819986),(1916,1035927976698961979),(1919,113811936993429),(1922,1035937873578999897),(1924,136355146694762),(1926,1058450378587398298),(1928,8523323606392395554974),(1929,1040455773703495846),(1932,4685954936513512513586),(1934,14094366414690983952478),(1935,100066833408057),(1937,1144050657008746559),(1938,1098982775233814676),(1943,134155586912439),(1945,1144016568390230077),(1949,70729097265498519908925594),(1952,120960574963908),(1954,1148518522038804630),(1959,8265096218102433816648),(1966,828762948696850455),(1968,140754468823260),(1970,1058458075168858268),(1971,25502392365),(1972,1058466322647072955),(1974,139104060408012),(1980,2072801),(1982,129205167038633),(1985,120960574963913),(1988,1071985918628880557),(1990,208915598680141),(1993,116560447037494),(1995,1243040231968702485),(1997,112161528783004),(1998,123708548391069),(2002,1297089471455658007),(2009,93700901641122298884218921),(2020,1053942376483864633),(2028,8781708649257691013290),(2029,1783469987894755400),(2033,1098976177492959380),(2034,1144030867007455301),(2042,136905573867689),(2050,128658296479850),(2052,139653412798585),(2053,1720444883556876335),(2055,1585320401323098143),(2057,8633923006041897058458),(2065,15827878425727960023120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2457643 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x23b400b87af1351 0x24c4d78f670f52 0x21e443b8a6d149e 0x4bc46382630e26) (w 0x24401089671356 0x3e92010c2c9091a 0x1aec70940938f96 0x26ac3f28712825f)) (q (w 0xa42131c0210122 0x1a040a48a3f08ea 0x29b4598862f1352 0x1234193826310f2) (w 0x4bc4bc8b15135a 0x4645078608825f 0x29dc317851f0e1e 0x3020a4c021135a))) (q (q (w 0x29c2097c12f0386 0x3c4c20142638ed2 0x52430a836b0392 0x1c4c43c828514da) (w 0x26ac09783db091a 0x840f289ad0122 0x1d6411986088293 0x29b417b862f0292)) (q (w 0x26b4246871310f2 0x8409783db03ca 0x302097c0911356 0x4bc4bc835d1c46) (w 0x5265d98790825f 0x169c43b8a4f13ee 0x8ce09a801883cb 0x2444d583db1505)))) (q (q (q (w 0xb262468021134a 0x1d7a0a5c5130295 0xc1e35a87690ba6 0x26ac39d87690a2d) (w 0xdcc20844178122 0x105c30089a886e7 0x42a208c021060e 0x8c44c4410b8c2a)) (q (w 0x2444d5864d0042 0x1c3c0638e86882f 0x26ac20b8c38887f 0xe9439844178122) (w 0x1c9c346871b1ac6 0x2dc1f343a594da 0x14141d683a5000e 0x1ecc2428a570e46))) (q (q (w 0x231c196868d09d6 0x21e453687270656 0x26ac01089a5192a 0x1332003c48d0122) (w 0x1ecc00384c51f2e 0x29b4393868d09d6 0xcac196887914ae 0x231c2468b8d192a)) (q (w 0x844d289970a0a 0x1892003c0911356 0x1ed42788223044a 0x133437784a5016e) (w 0x88e52b884d098a 0x269c36783d90c7d 0xf34322818d1cf2 0xe6402989530352))))) (q (q (q (q (w 0x86438680831d0e 0x10420c6c979050e 0x25e40c680b51192 0x26b419189af064a) (w 0x325443c8a57000e 0x105c4cb80911356 0xe20c6c021134a 0x26ac64a887914ae)) (q (w 0x844d289970122 0x259c09789a6844b 0x25c3ce87a70bfe 0x89425f80b710fe) (w 0x38c27584850f66 0xec41d68989031a 0x14144d788c70446 0x21dc4fb8879000e))) (q (q (w 0x265c04889ab192a 0x25e01089a5082e 0x844d2812b0071 0x30f201cc87914ae) (w 0x141401c80970b72 0x26ac64a887914ae 0x269420b89970122 0x1da43a040398042)) (q (w 0xc8c4d780390a92 0x105c00389ad0e1a 0x259c09788e28073 0x26ac4d7803905ba) (w 0xcbc4bc40398122 0xa5413c85490a3e 0x4bc4b382dd0872 0x1904310861d134e)))) (q (q (q (w 0x2444d580210d02 0x25e20b8997135e 0xaf443388e106cd 0x26b43b48b1514e2) (w 0x4bc4b382dd1116 0x26bc32089a70d76 0x269420b89970a0a 0xe404889ab0042)) (q (w 0x24941684039812e 0xb941ae8797154e 0x1da415e4097850e 0x86c04e806281c7) (w 0xc04181837d06f6 0x1fbc4fb87950f4e 0xd0c43c88771106 0x140c5cd406384f2))) (q (q (w 0x123419385cd0e9e 0x2444d58021134a 0x301a04ec039068e 0x1c4c43b8a4f185e) (w 0x1d1c01080911356 0x8c461c412b8072 0x141428489971312 0x26ac01089a50256)) (q (w 0x3e6c152412b8122 0xa143868d310f2e 0x190404589a6825f 0x262454b83f6831b) (w 0x174320864d134e 0x254c04889ab025e 0xb6416e82df12ce 0x26ac04e89ad0256)))))) (q (q (q (q (q (w 0x1c395409d8122 0x6344d540078a3e 0x25e438683350122 0x84003412b813a) (w 0x2ec44304007935a 0x8c42d0874f0682 0x21dc5368a4f000e 0x26b4246871310f2)) (q (w 0x844d287e50256 0xa1c01c80911356 0x304172809d12f2 0x170416489ac800f) (w 0xaea060c039000e 0x35fc2e8412b8136 0xe401089a5132e 0x30e2010c0911356))) (q (q (w 0x30419a8021087e 0x2444d5800712ce 0x1e04e8979050e 0xe7a010c6190151) (w 0x9cc11e4039892e 0x2761ed87128123 0x2a6207840b0c65 0x2602060c5c31395)) (q (w 0x1dcc037418d801e 0x32c45a4223811a 0x293c3a7834105a2 0x8964478889157e) (w 0x3b6a11ec5af0a35 0x227455f8bf10b72 0x34dc1968497047a 0x13d41128f8d0e56)))) (q (q (q (w 0x170c03d87090e3e 0xbac146826b1336 0x3428f88c3000e 0x1bc046894f1332) (w 0x1dcc175828d01aa 0x19b403b831e844b 0x1cc4cd426b8c2e 0x2f7403042bb9362)) (q (w 0xbb4112894c8593 0x89666f87090506 0x464383851513ad 0x63c0d88bc885d7) (w 0x6c648082ea831f 0x1cac4448a4f0b89 0x37447c481950646 0x40403785490ade))) (q (q (w 0x170c38384b11486 0x10941754101805a 0xdbc68a81010a8a 0x41c0168341044a) (w 0x40638384b11486 0x35e4223844509c5 0x34520cac6750bee 0x371c6bc42ed8d9a)) (q (w 0x2432192c5f70cf6 0xbb4192820b0616 0x21a40598169032a 0x24041128a430f1a) (w 0x1ba0cac707050e 0x14342f9430b8d4e 0x11e428883fc864b 0x14a42a7828307be))))) (q (q (q (q (w 0x1114221832501be 0xc2c1c58a490812 0x1d3444d8a6d1062 0x1fc0af83610b86) (w 0x27143508e2705da 0xca41918d790666 0x1bf424e8119008e 0x24041a08225032a)) (q (w 0xc40378707050e 0xbaa018c101000e 0x46438385150972 0x1c1c3b3813e808f) (w 0xd841af80f28203 0x84c027838a81e7 0x4845668158809f 0x59411282ed0b0a))) (q (q (w 0x12c418989010c32 0xc418a87071486 0x56423b8a2a8243 0x2e2c22384e2827f) (w 0x2f8c33d813f084e 0x1dc0b282ed0e0e 0x48408c8115014a 0xc5438383131202)) (q (w 0x2442018c2250062 0x122c090c4e30a22 0x1b7c2c8413f8e0e 0x46437f8be1027e) (w 0xcdc0188061176a 0x48426f413f80c2 0xc45da81190e0e 0x48469d813e8243)))) (q (q (q (w 0x111c33d413f8062 0x48409f819588aa 0x2f8c6bc8ab28243 0x4fe0188d3b032a) (w 0x1bfc149871d0cfd 0xc45da81190e0e 0x294190413f827e 0x1c1c090813f1202)) (q (w 0xc82090c031176a 0xa4a09fc901022a 0x48409f86ff1fb2 0x4860188bb50e0e) (w 0x204c40a83171451 0x38046e8801308ee 0x41e108820b020e 0xc45da87070361))) (q (q (w 0x114428a84e0827f 0x1dc0528061027e 0x1c1c08c89010416 0x4fe0908031176a) (w 0x18448080bd008d 0x82c09f831b0286 0x1c1c0188bb50242 0xc45da890105d6)) (q (w 0x45a023c2870e0e 0x27a208bc05b1a76 0x2402090c29316ca 0x11c0908707050e) (w 0x27f2090c7070062 0x145408b4107820e 0x48418b80310e0e 0x45e383890117c6))))))) (q (q (q (q (q (q (w 0x30bc2968d670e95 0x15242c881010b86 0x162400380470d42 0x290c08380f50dbe) (w 0x19f41ca841b0812 0x240418b8617022e 0x333a080c1210e0e 0x19f41ca81011a76)) (q (w 0x240430b8317022e 0x40609080310e0e 0x41e3838a4305d6 0x1ba08bcded0b21) (w 0x30bc08b858b0672 0x1b7c2a483230b86 0x19c43668319020e 0x27a403b8115021e))) (q (q (w 0x290c09081010526 0x11c35080310e0e 0x1c1c14e84dc808f 0x6403f8b8b009e) (w 0x12c45248bbd026a 0xc402381191e1a 0x3c3409a8be30a2a 0xc40238119177a)) (q (w 0x11e37f826a8063 0x13ca027c6cb01e5 0xe14066841308c6 0xa9c0a380bb01fe) (w 0xbcc1b787bf101a 0x10d418d8b89090a 0x22f4295852901ea 0xcb438482870b72)))) (q (q (q (w 0x20c439583230656 0x227444d8abf14da 0x170c03d89fb158e 0x195411286d105ee) (w 0x230c00680070a3e 0x1bc04680311332 0x1a04043407b8ee6 0x266400680071786)) (q (w 0x1dcc037808d0062 0x1d645ab410180f6 0x83433b84810206 0x82c079804f00c2) (w 0x14ac07a831f0636 0xe8408088891002 0x2ec30b878d073a 0x1c39982a7054a))) (q (q (w 0x1c2445e828700f6 0x16e428f80df05e6 0xc43b9806f001a 0x185c5f18086809f) (w 0x14a4204833300f6 0xc8c39588891002 0x147c03780df009e 0x342dc80070ee6)) (q (w 0x12476d40878062 0x21c05d88a71fea 0xc8c395888f157e 0x1c2445e82f3009e) (w 0x147c06f807b050e 0x1bc046800d0b72 0x19a2024c0310ee6 0x19fa027c6810812))))) (q (q (q (q (w 0x39d203dc1cd1b56 0x1240a6808d0062 0x18d403d8636810f 0x1844359877910a6) (w 0x89400680871336 0x1240a6808d0062 0xc46db80488063 0xa0c1118e768063)) (q (w 0x253c28f40499292 0x170c66c8beb16f2 0x2674024800d0f3e 0xc403789490506) (w 0x187a006c2230ee6 0x25244cc40318316 0x1dcc4a7806f011a 0x1ee37f83108093))) (q (q (w 0x21e305854d0a59 0x233206fc02d000d 0x29dc003888f157e 0x34c28f899b130e) (w 0x2fc40378949011a 0x1c2414182f30ee6 0x1244a7800d001e 0x3e3c58086801b)) (q (w 0x302024c2791a5d 0x3e4054406f813a 0x235c4c089c301fa 0x7ac2c9408d801a) (w 0x17c4203813d08a2 0x14642de80f10bf2 0x104174802d0932 0x3ce28e886481a7)))) (q (q (q (w 0x2ca07ec00d190d 0x19c33b40b98172 0x8cc19040678cf2 0x147c68841018632) (w 0x41e01680071342 0x1c4c43b8ab91861 0x45e016800707b6 0x2492080ce510201)) (q (w 0x16e0cc821700b6 0x3afa090cdff0dcd 0xb4209ec28d06ba 0x4fe146835d05d2) (w 0x16e0cc805b0fcd 0x50e1ae82e91071 0x344e48a2f1385 0x384c23983ca829b))) (q (q (w 0x249473d8d350d82 0x50c0c5820702c6 0x16c0c78101032e 0xa34016835d027a) (w 0x39ec6f1878282c7 0x1c0c0a1818b01ae 0x16c0c78101032e 0xa34016835d027a)) (q (w 0x100c78988b08333 0x5343508e130b7a 0x50c0f8818f0332 0xb402d8101032e) (w 0x58c18d8323027a 0x406006828d06ba 0x4f670981b711c1 0x2041ae829b04ba)))))) (q (q (q (q (q (w 0x6a0a1c101005a 0xc6419080b1026a 0xb5c7a282590396 0xb4080807d0286) (w 0x4f2058c35d051a 0xa341ae82d704c2 0xb5c09f81ce8203 0x406080828d06ba)) (q (w 0xb5c08081bb1875 0x406006828d06ba 0x384c71980850025 0x4041b581cb0d76) (w 0x1bdc1ae828d05ae 0x63c78940858162 0x5ac470845700b6 0xa3401686bb1c26))) (q (q (w 0x384a080c1b706ba 0x4f60db86c311c2 0x165c08b82e91161 0x4040db80cb1c26) (w 0x16c0c7882905b2 0x21405886f7027a 0x34146802d06ba 0x16c3608de480b7)) (q (w 0xe0a02dc085027a 0x10417840858ee2 0x1c3c03840b185d2 0x229a038c759006a) (w 0x1c3c17288c11152 0xf041878477006a 0x2c435a874700e2 0xd6063800d010a)))) (q (q (q (w 0x26f4322823112b5 0x14a4204875707b2 0x293424888891002 0x27241878c29064e) (w 0xd451087650eba 0x26d43d089cf094e 0xb400386b5010a 0x214736800d09ea)) (q (w 0x30a42944035801a 0x1c25387a11392 0x3ab2038c00d005a 0x40632080b1801a) (w 0x15635a877100a9 0xc9c1be821d0125 0x10428c8d288127 0x16f45f18e2a822f))) (q (q (w 0x14642fd85f102fe 0xbd209ec4990ee2 0x190425385ff022e 0x1541da81010932) (w 0x21401680070c4e 0xe6c2c24055801a 0x24d412d8a3f007a 0x1844577816d0b7a)) (q (w 0x152409e403d805a 0x102444586691e0a 0x26fc739867f0d02 0x15435a84a7137a) (w 0x3412d802d000e 0x156c2ac8092827b 0x1243fd87f31112 0x284437a87d90006))))) (q (q (q (q (w 0xd042e5813d0bfa 0x1c2538279119e 0x25f44df8327005a 0xf44de896b05ba) (w 0x1ad43b880851d1e 0x1d72001c00d00aa 0x1ad43b880030b2e 0x26f45708f048007)) (q (w 0x18140144093801a 0x27dc55c88330c06 0x21dc369868f0d1a 0x24c571888b10f2) (w 0x16f4009814702be 0xd0419382dd0006 0x9e44de89bf119e 0xf4253897d12d6))) (q (q (w 0x1ad43b880851d1e 0x34016800700aa 0x6dc0d04003836e 0x1c5478240298ee2) (w 0xb74057878315c6 0x26f44df896b12fa 0xf600687710ec6 0xc0db8a710c82)) (q (w 0x1ad404287710052 0x40438a82f480ab 0xb400384a70bfe 0x6dc538803d0ec6) (w 0x2143b880290006 0xe02a800d0d6a 0xa651b804f0041 0x36b201ec4090a59)))) (q (q (q (w 0x3d84698875f088e 0xc1c35a8e4b17be 0x13e34887690006 0x10fc21489cf1a8d) (w 0x36d44c8864512b6 0x15600689b50f42 0x1ffc4c88a59133d 0xd8402a89bd1baa)) (q (w 0x30c6bc831b008e 0x2afc5b48be30d26 0x9dc4498847111e 0x14ac07a86b50052) (w 0x2f0c44488010f42 0x30a46078007136a 0x27243408003005a 0x1a8a02ac00d009e))) (q (q (w 0x273c2744085801a 0x18d41e182870ffe 0xc61487a10052 0x1c35a804f1392) (w 0x17fc4de800d005a 0x2afc04280550bfa 0x26d44e48bc3111e 0x13c001802d000e)) (q (w 0x1ba2014c00d0d02 0x1c9c4478a9115c6 0x32c1bc405587b6 0x2fc4b480b305ba) (w 0x15428f854f0232 0x384c149807708be 0x1c23d8a9903ae 0xf6c5f18681009e)))))))) (q (q (q (q (q (q (q (w 0x28dc31a83c30052 0x1ad40168003007e 0x147c08c85f480ab 0x1c9c267871280ef) (w 0x20ac4018a6d1102 0x1de1ed807717aa 0xb4419182d91605 0x1dc1468aa70d7e)) (q (w 0x1d940b3816b0b2e 0x28dc02a83b51bae 0xacc31a803f0786 0x13c35a802d000e) (w 0xa400183db0d02 0x1c9c3ff851e80ab 0x13c766802880ef 0xb440658c30810b))) (q (q (w 0x2afc548871305b2 0x165c0428077111e 0xa34709835d096e 0x13c35a802d000e) (w 0xa400183db0d02 0x2f0c0f7407780aa 0x3b3473f887914da 0xb4003805500ee)) (q (w 0xc1ed8681009e 0x35e402340298052 0x1a4c5f180290c32 0x18bc5e1897a8053) (w 0x15676683f5008f 0x17fc03bc4a7181d 0x27244de8c29056a 0xf6c02a4085801a)))) (q (q (q (w 0x32c4574055810a 0x3840618469131a 0xb644d8854f0c9a 0x1c4c3c183db0c82) (w 0x224c55f8a91108e 0xf6c7668047111e 0xf3c38087ba810b 0x2f54618809381a2)) (q (w 0x21fc41581730502 0x2dd444788890fbe 0xc9c2ff84a71c36 0x30a43d08047006a) (w 0x26d44e48981137a 0xabc5f1808511ae 0x13c340802900aa 0x3401680070006))) (q (q (w 0x1f0450d8a34806b 0x1a540148035007e 0x196c53b4029805a 0x27244c08c2900e2) (w 0x37201ac00d005a 0xb43e08a1b00be 0xa4435a86110cf2 0x80c31a403f8052)) (q (w 0x77c05d8bca80ab 0x110c090857302c2 0x36ac1498765014e 0x18d412b83d7076a) (w 0x18440168a9915ba 0x235435a80210522 0xa4402a8029007e 0x8601486b50c22))))) (q (q (q (q (w 0x266a01fc54f03dd 0x20fc38c40858462 0x8c464b40a78e1e 0x26f43c1800d137a) (w 0x2f405340af801a 0x201429540a78232 0x129c04f8cb30fc2 0x10bc2ea40bf9862)) (q (w 0x1a3470d82ad1086 0xcb40ba8b7481bb 0x2bc3c181e88203 0x8c47364121801a) (w 0x2f44466413d801a 0x8c421f89910646 0x2724614800d136a 0x484320800d0512))) (q (q (w 0xc0278021015e 0x2d9a057c02d000e 0xed43ef889304ee 0x129c41b880500ce) (w 0x1c401a8c290bfe 0xb400389c9137a 0x19dc2108409003a 0x39fa01ac00d0c2e)) (q (w 0x1c3c79785291c76 0x19044d88599094e 0x19e1ed802d000e 0xd4033803f1d99) (w 0x185c25986770812 0x1ad40168007015e 0x84014804f0006 0xd60068c3a8053)))) (q (q (q (w 0x29142ea8d370071 0x2da455c8843111e 0x231201fc81f14ae 0x10441584010786) (w 0x235c2ea848307d6 0x1340384067801a 0x29b44188a451a6e 0x19c4228843157e)) (q (w 0x264401f8825075a 0x267c06e8101110a 0x26d44e489bd0f42 0xb428f800711ae) (w 0x344e787470e2e 0x10f41c48c7a809b 0x1ec44128529101a 0x222404c8b691002))) (q (q (w 0x1c4c1bb872b111e 0x210c43c85d70baa 0x2edc0f7859907d6 0x2994766800d139e) (w 0x1c5c016851f000e 0xfc41240678e8e 0x221408080dd074e 0x26f43d0899f009a)) (q (w 0x19c46b89b51392 0x147c38b89cf006a 0xc02780210052 0x19543a3802d000e) (w 0xbfc2384003801a 0x1caa010c0030182 0x1e04444884116e2 0xbfc3ee874f0042)))))) (q (q (q (q (q (w 0x157c00180c10caa 0x117401c4021893e 0x247421e85d507c6 0x22744508b69108e) (w 0x3da41a0874f0faa 0x342af88d70656 0x2b1c2f484d48053 0x285c26384ed1972)) (q (w 0x5cc5b48abf149e 0x1cac5ba888f1112 0x173a01fc49f0abe 0x1e14026c7dd0bd2) (w 0x12142ef89bd1582 0xa402e842d083a 0x84003803f0656 0x127c0808b9b031a))) (q (q (w 0x30446b89cf0f42 0x27244cf855f0006 0x1c12010c00d136a 0x344de402985ba) (w 0x19e006899e809f 0x273a04cc00d13b5 0x344c840af801a 0x4fe00689c88243)) (q (w 0x25ba0a1c00d0ef5 0x344e1414d801a 0x58600688d682bf 0x256a0b1c00d1369) (w 0x3457e416b801a 0x65e0068e6c831f 0x3c8a0ccc00d1e11 0x347d941a1801a)))) (q (q (q (w 0x6ee006831c8363 0xba036c00d00d9 0x3464d402f801a 0x1a600680688397) (w 0x1eb20e6c00d04a9 0x3415a41cf801a 0x7a600687f883bf 0x1e820f5c00d0f1d)) (q (w 0x3465b4203801a 0xfcc3b880d2801b 0x81e2a3800681a7 0xa3c7018c530451) (w 0x8462a18006841b 0x3c40e180410419 0x582078c0410a32 0x274c0a6420d95ca))) (q (q (w 0x88e7e4815e843b 0x4fa112c5950319 0xc01742299d3e 0x8ce3858582805f) (w 0x2ba102c2050299 0x1c346fa413d827a 0x95e35e8a9884ab 0x4ba12cc2e307a1)) (q (w 0x17c693412f85ca 0x97628c825e84b7 0x1f3a013c02701cd 0x14641fe40e785ca) (w 0x426084840484bf 0x1362130c2cb0599 0xb404b426b8942 0x25e5328160805b))))) (q (q (q (q (w 0x171a141cbb700cd 0x1c8c55b428f8942 0x3762b180dc8523 0x1a149c4b1000d) (w 0x1074003407980f2 0xa7621280068537 0x1a15ac415000d 0x15bc00342cb8846)) (q (w 0xb5e2b88006859b 0x1a175c575000d 0x16ec00342ed8b6e 0xbce2be800685e3) (w 0x1a17ac579000d 0x44c00342ff8a72 0x43608680068227 0x1a183c57f000d))) (q (q (w 0x15dc003430b8af6 0x45608a80068623 0x1a189c541000d 0x151400343158a7e) (w 0x46e290811a800f 0x109a18bc5210855 0x148425d43198a42 0x6e290801a863b)) (q (w 0x163a00cc5210031 0x14842e443218a42 0x5e61728178864b 0x98206dc0db0461) (w 0x1da42d24261858e 0x4062b28100858f 0xd760bf82eb0be5 0x18434f833d0115)))) (q (q (q (w 0xfdc13086310dee 0xd7e1718e230d7e 0xd8630a81c911f9 0xfdc1af869b1cf9) (w 0x4c25582a706b2 0x5a437b86130146 0xb4c1678ddb04c2 0x5aa051c28506c2)) (q (w 0xb6e78f814d05b6 0x1d643c807510ed 0x1bc433282fd0a5d 0xd6642d88310de6) (w 0x1ef40688cb30a55 0x117425383d31016 0x3b14701807a86bf 0x1854309828505ca))) (q (q (w 0x152439b8a1c86cf 0x9fc3c5436b8e1a 0xde641888331a22 0x14a21c1c30f0c35) (w 0xde64188379081e 0x2360c6827f0119 0x92c0c184a90151 0x14a468880f5011a)) (q (w 0x296c40f82771002 0x210c05f8621104a 0x180410181611056 0x13dc253815f0d0e) (w 0x4c0b180df0a96 0x92a1c5c6c30d82 0x26c3d280f50306 0x13146888277031a))))))) (q (q (q (q (q (q (w 0x20c4419837916aa 0x129c0af816114ae 0x19140b5418381be 0x4c0c1838a872b) (w 0x180410186c30d82 0x13dc0af86870d0a 0x60e0b180df0a96 0x238400984730dc5)) (q (w 0x1da4340875d10ce 0x19a0c1c1bb0306 0x6ec3b481831bf6 0xe2e44d8b448307) (w 0x18a41d483c50f45 0x7ec07d878b095e 0xc04181865d03f2 0x1a1c27584970c02))) (q (q (w 0x3e40f143038d0a 0x1aac32b852d01f6 0x12b400740f98d52 0x78e333852903f6) (w 0xe6e37985270611 0x236295808d0ea5 0x3ec29886f30611 0x3e42a884970c52)) (q (w 0x1aa435586590cae 0x3e641887ef0b36 0x34c40908317101d 0xbe4314830308b2) (w 0x125c1c280fb05fa 0x154400780870e8a 0x78c0fc81fb0a92 0x1c2c30086810cce)))) (q (q (q (w 0x216c41887ef0376 0x1a1c07c8751113a 0x166c0b0815f0d0a 0x60c060834702c6) (w 0x1d141918304801f 0xe6c04685490a4a 0x20c407c800f0cba 0x18040b086810fde)) (q (w 0x1c2c0af86870d0a 0xbdc0b1859b0376 0xe2c0c180c1068e 0x3e0b181830182) (w 0xcbc5d380c704b5 0x3d4033870b0d02 0x6ec033800f031a 0x14ec1f08196810f))) (q (q (w 0x210c44d843b0bb2 0x15440ba852d1062 0x5841a88789090a 0x1aac35481630b36) (w 0x3a12046c6570182 0x3e60b1859b1062 0x14b407dc549065d 0x195c043808d01f2)) (q (w 0x57c34386850d02 0x58c0c180c10b36 0x6ec033800f031a 0x1e6c1f785d8810f) (w 0x1d4445088470876 0x125c314835102e6 0x1a0407d859b02c2 0x3dc253852a811b))))) (q (q (q (q (w 0x3de0b180c10b36 0x147440e83ef0911 0x211c21d85d901ee 0x1d4444d88a11062) (w 0x5d4060859b02c2 0x122470640f782c6 0x3e60b180c109fa 0x207407c8a9f0875)) (q (w 0x5d407b83510a3a 0x58434080fb011a 0x166c0af86870d0a 0x6340b181830182) (w 0x21c03381bb001e 0x20c42538528811b 0x10342cd874b1136 0x1a0404680fb02be))) (q (q (w 0x6340b181830182 0x21c0dd8067001e 0x22cc3158d8a810f 0x5641978335050e) (w 0xcd4307408d80ce 0x19c04680f7851a 0x8ac032408d831a 0xcd414388b3174e)) (q (w 0x4c033818d065e 0x3c043808d047e 0x6ec03381830d02 0x21e321804e801f) (w 0x1d3a046c2f5065d 0x1c0f580f51bbe 0x3db207cc2f50526 0xd9c14b40fb888a)))) (q (q (q (w 0x6341a380f9029a 0x59c09a87f50526 0x138c07d8315000e 0xbd43a283230526) (w 0xc4a07cc0c10e16 0x4d66408a631dfe 0x57618a815d000d 0x4820b9c0c701f1)) (q (w 0x4d426d80870a26 0x48209ac29302ba 0x34c41de81e3810e 0x2340b9813509c6) (w 0x3c14982f50e8a 0x19c38581830d02 0x19440b5400f8376 0x152c1bc889a811b))) (q (q (w 0x4d6379859b180e 0x301a0f5c3670e05 0x3d7464741f98406 0x1c0c03c80af0392) (w 0x2afc10182e506ce 0x58409a81f9113a 0x12f4060860102c6 0x1c3417b81df04ee)) (q (w 0x7ee0658072826b 0x1f5425483cf0c65 0x12f40b18161015e 0x80c0608347009e) (w 0xa0432f88a1108e 0x4d4060800d04fe 0x1944090413582be 0x30424f8c44852f)))))) (q (q (q (q (q (w 0x60c00781350c02 0x57c34286870376 0x17743a541358406 0x211444e88ed0952) (w 0x80c057849f0fbe 0x1a14300816302c2 0x57c0c180c10d0e 0x13a17cc00f097a)) (q (w 0x6c17942fd8c8a 0x62c097807d014a 0xa9415383990062 0xb946c58a7f026e) (w 0x684386832f066a 0x6e13b818d0682 0x29603e803100c9 0x207c52782030e9d))) (q (q (w 0x152425e80af143a 0x18a20c5c70d066a 0x132a181c7dd1512 0xc2182cb690c42) (w 0x30218bc5f71712 0x3c17c801b0316 0x6ec340832f0306 0x4720c5c135031a)) (q (w 0x22844238651015e 0x206c275830302ea 0x4541c280010df6 0x5840d4805f0642) (w 0x4dc2a484bd02c6 0x53413e827b02d6 0xd4617980608607 0x6609b8019034a)))) (q (q (q (w 0x69c1b7823f0605 0x1342181c0c11e4a 0x184179859b1ad2 0x3040b1814d0606) (w 0x4dc07a85490e1a 0x29418b82e50032 0x63419a8277053e 0xc1444e8aa48033)) (q (w 0xcbc2a486f302c6 0x6404180b50d02 0x634060832f0316 0x3c09a82f90036) (w 0x1a1434381bb0306 0x1d2a007c68102be 0x66379859b0fee 0x13200dc4890ba9))) (q (q (w 0xd42026ca4f142e 0x31cc3c540a5860e 0x58c0b08197078e 0x80c78c41358242) (w 0x14a467085d68307 0x3c7bc81ba8317 0xb5c17580608377 0x49c18788e6853f)) (q (w 0x3062093c77104ca 0x126437142658df2 0xc0e08a831285f3 0x55c2358a1f1011) (w 0x129c27f8c1d0bd2 0xd460868006860b 0xc521bcc29b0629 0xc521c2c2cb05da))))) (q (q (q (q (w 0xd8c4468079053e 0x3340e7405580aa 0xa6c0304363819e 0xe6e33b83370717) (w 0xc521c5c38b0ced 0x3774003439d8b2e 0xe8630a8820873f 0xe9614e86170ced)) (q (w 0x4341d28c130229 0xec614d867c8753 0x304c51b805d0631 0xd241a543c1803a) (w 0xd2e16e87108693 0x2ca1e2c33502a5 0xeec14482a90346 0x2ebc2c580f509c6))) (q (q (w 0xf2e38583231a62 0x1b541c98635010d 0x2e9c3a084e313da 0x355c42486ff0512) (w 0x226c3f7818d0796 0x5341018121158e 0x36c063870b0696 0xf1416d80050d4a)) (q (w 0xb741b643cb85b2 0x36c1a5436d8406 0xcec42443cd85b6 0xf4e71b80c087a3) (w 0x1a1efc0cb0796 0x3041e586991c9a 0x6341ef83431c6e 0x138c67683cd029a)))) (q (q (q (w 0xf1409e83d1174e 0xb6c06d80050d4a 0xf1616c870b018e 0x1cf42f180f9010d) (w 0x34c46768453062a 0xa9c26f84e3066a 0xf1414282d90e16 0x31c14982f50242)) (q (w 0xd1c07b818c8797 0x3de40cb43cd8d32 0x3041e283cb079a 0x2e9c51c43cd9c6e) (w 0x215c28982371a62 0xf141e68a3d018e 0x46c06f83ca879b 0x25405980d1028e))) (q (q (w 0x138c3f583bb0f72 0x20bc00281a305c2 0x32c14282af03a6 0xcf469880f7079a) (w 0x215c51e8237174e 0x346063870b078a 0x34408dc05305a5 0x32c51e8857046e)) (q (w 0xf1414282d9079a 0xf14698885681a3 0xb861de85e483a7 0x32c1a086991031) (w 0xef614982d3059e 0x3421e5c2df12bd 0x162c06382e1193a 0x77408440d183a6))))))))) (q (q (q (q (q (q (q (q (w 0x3b14059813b01d2 0x140d184e30776 0x28f4063885701a2 0xf1414282d90e16) (w 0x2ce0e9858b1ef2 0x5ca068c3470d31 0xf1c0c281f70f16 0x65c5d78301010e)) (q (w 0xb841918d6b0242 0x27b40ef818d085a 0x584059832f1eda 0x31c101834d0e8e) (w 0x1fbc44e8abf0ed6 0x5340b18ac91136 0x236457f410982be 0x5ce063870b09c6))) (q (q (w 0x46400f81891bdd 0x7e090808702e6 0x5ac0c4863705f9 0x20bc0a588b30dfa) (w 0x1b5400f80331f06 0x42434e8a970e6a 0x96a00fc70b04aa 0x14ac0ef80c701ea)) (q (w 0x226c41884a7170a 0xbd45d384d10b36 0x1c2c0b1801f0a92 0x3de40a6834d0396) (w 0x4d4120401f87a6 0xdec0c281750436 0xae45d7830106fa 0x2afc3f788470f2a)))) (q (q (q (w 0x228445180cd0ed6 0x34e4291889d1136 0x63417083230406 0xcbc7b689ed03be) (w 0x4260638163029a 0x19ac07a803d1ba5 0xf6143820b04b6 0xc2445983450269)) (q (w 0x1acc6df81f10456 0x77c0c681b10c22 0x20c44238de1007a 0x22843b58abf0fde) (w 0x8640b5889d1136 0x1cdc45284d10b36 0x152417a8ba70b1a 0x3040d080c70212))) (q (q (w 0x8cc71b869102c6 0x19540a680b30e16 0x2bfa00fc01f038a 0x2a8408d403d872e) (w 0x21c07c80d10196 0xa1471b869b0182 0x4840cb818d003e 0x215c11b8d3105c2)) (q (w 0x28f406380f705ca 0x182043cf79003e 0xcec42b40d19022 0x7e043801f174e) (w 0x282a043c0c705c1 0x3de1a8859b14be 0x18b453388750b3d 0x426326898a81f3))))) (q (q (q (q (w 0x293c07c839d1d71 0x7bc38980f710ee 0x2cc7a0817319da 0x2a5c36a8197003e) (w 0x3de38589ed0e82 0x7c07b80051939 0x137207bc01f1032 0x31c28786a5007a)) (q (w 0x3de7bc80f6807b 0x3274320808b192d 0x38dc07b801f0e16 0x3dc34889ec81ef) (w 0x293c411881881ef 0x46e38980f990ee 0x327209ac74f1371 0x2e9c00f80c707a2))) (q (q (w 0x2a5c19740f781ee 0xd04593852a8297 0x5ce25388230b56 0x6160038c810625) (w 0x62415b86370f05 0x144c00f848b089e 0xcc45980c7087e 0x362c31641b181ee)) (q (w 0x297c41141c58682 0x7141ed8a2703a7 0x22cc1cc81b105ea 0x215c0198f79087e) (w 0x38dc07b801f0166 0x22436685ea8067 0x19043b640f7850e 0x1a9401e82648363)))) (q (q (q (w 0xcc698858b010e 0x25cc0318984807b 0x293c09a891911be 0x165c389862d10ee) (w 0x138c34d80fb062a 0xc8c059870b0526 0x65c063842d066a 0x162c043801f007a)) (q (w 0x2cc08d80331a62 0x21c00f803d032e 0xcd43168d310b16 0x1b6c70540638066) (w 0xc5400388e102ce 0x1a5c2c582930536 0xb540ee80428237 0x2f3c4708ba301d2))) (q (q (w 0x3ec0c283150276 0x1c2c14984e30d36 0x21c063833d066a 0xf40198d310b16) (w 0x10e03182e5147a 0x3ee4dc834712f5 0x10c07c834110be 0x2ae41728285066a)) (q (w 0x65c031871310ee 0x34c42c58087007a 0x10e059801f0066 0x270406586bf1b35) (w 0x26e40b888cd01c2 0x65c411837d132a 0xb44065872e81c3 0x46c070834101f6)))))) (q (q (q (q (q (w 0x293c55c87950086 0xb9438988771106 0xf40cb8063050a 0xcec19a83230166) (w 0x162c00f8087018e 0x3a200fc0331a62 0xd94029818103ba 0x7a019c2d105a6)) (q (w 0x6f431e401f9c6e 0xea408986da807b 0x14e14d80070087 0x18e30b841b0ced) (w 0x48a059cac712d1 0x289a004c009071a 0x67414540e18832 0x3a63b48a71162a))) (q (q (w 0x804187849101b1 0xc0a06cc26301d2 0x417d40f980f2 0x3ce07986b08237) (w 0x107a091c9f10715 0x4a067c5b5019e 0x127c082413585e2 0x388c1cc8ea6820b)) (q (w 0x23c446e41819b16 0x48c02f8f6c832f 0x3e941c0419d93e2 0x18143018362837b) (w 0x77c0a687df10d6 0x23c1be41c58ed6 0xbc4189408f8702 0x18044ce41138226)))) (q (q (q (w 0x7de74d898483bb 0x293c4fb85b10291 0x155c2d48d108293 0xeb4013863b0f16) (w 0x86619a8bde8403 0xde210dc1a10e99 0x5dc047423385e6 0x193c4aa808b06da)) (q (w 0x932047c7db0f8e 0x2554136808b06da 0x3de4047804b0c9e 0x12e19a870d0fb6) (w 0x1c4c4aa808b06d9 0x1ff4548808b8c9e 0xf6c38683350096 0x1aac3c487491ef2))) (q (q (w 0xf6c045404b8b6a 0x52c172836a8117 0xd345438969021a 0x20cc527874d0682) (w 0x22c43c887714ae 0xf6c4cc870d066a 0x12c7bc801f0792 0x392c052404b8c02)) (q (w 0x12e02580a584aa 0x34c414a842d0ad9 0x1e5431d808f075a 0x10e4441828104fe) (w 0x266446587230132 0x1c347bc8601003e 0x14dc4aa408f9076 0x4920a5c2df06da))))) (q (q (q (q (w 0x21e44418a570f2a 0xbec0a58099011e 0x266435086ab0f12 0x16d42d983db003e) (w 0x1cd41fb408f9ef2 0x255408482d906da 0x2a4432787130116 0x294047874d113a)) (q (w 0x3ec4bd83db0e1a 0x26cc0f78f790096 0x70c051404b9ef2 0x12e2d0804a8117) (w 0x23e32085d112d5 0x262025c5ab0095 0x2cc16e889d1522 0x27c26a412592d2))) (q (q (w 0x2ae44768c8f0297 0x21e443b8833149e 0xabc7bc801f1332 0xb64045810882ef) (w 0x906327809912aa 0x7c1ed83c902ee 0x1aa435581779ef2 0x12c09289b30c02)) (q (w 0x902126c01f1ef2 0x9343a5889d1522 0x12c7bc801f024a 0x2a440578712824b) (w 0x90616e8ac7113a 0xa3438683350301 0x193c71089508303 0x2a944bb8341051a)))) (q (q (q (w 0x259443b8a4f180e 0x93600f8f790482 0x261c4a882d90115 0x934326864f0e26) (w 0x3de4120896507b6 0x936092804b003e 0x1cc0a5c14b1065 0x2b1c3ee86a91f26)) (q (w 0x293c300874b0bd2 0x3c7443c88771572 0xa9a131c877149e 0xa1c80982f31642) (w 0x9963868e07066a 0x123c0a880ab0071 0x1cc35486ab07f6 0x13ac58584c88157))) (q (q (w 0x2ac44f86870c42 0xa0413f84a91622 0x2afc3ef8847187a 0x1f5444e88a116d2) (w 0x99431689611232 0x1043008e931986 0xb6411188b71f26 0x32542e889631296)) (q (w 0x7c131864d0c9e 0x30d2055c5050c4e 0x1d3c1a08e230302 0x12c43b8a4f180e) (w 0x12c092824d0156 0x7ae03c81ea84c7 0xb64386828506c2 0x12c0558263192a))))))) (q (q (q (q (q (q (w 0x21da055c24d024a 0x23c0f74125964a 0x26c2092cbb7024a 0x52a126c9b3177e) (w 0x17a455c82bb093e 0x1d2c3548bbf0fba 0x21dc43c82af149e 0x9340928b1d200a)) (q (w 0x2ac5db8877149e 0x52e00f8f790096 0x32c0ae813b1795 0x100415d8b07030a) (w 0x1f5444e83c3157e 0x1d1403c8eeb1d72 0xbcc24a8259065e 0x7c09780410d36))) (q (q (w 0x353c320870d1ef2 0x7bc64a82d90f06 0x7c5db81250296 0x2ae055804b1ef2) (w 0x266c4bb818112c9 0x301c3a78341003e 0x21dc5278bbf158e 0x2b1c0bb8968824b)) (q (w 0x1d2c35485e90c02 0x4ee7bc8877149e 0x152c28285ed0035 0x2204423887914ae) (w 0x6c09d89b08037 0x1aa440b812504d6 0x21e44188bbf0b5a 0x21dc52785e90e96)))) (q (q (q (w 0x19043c041259ef2 0x26744d984a10a96 0x16c4025801f024a 0x21dc52780ab1ef2) (w 0x261c1608964824b 0x2edc4a8864d0482 0x1aa40bb413b8c9e 0x3de43a585e90166)) (q (w 0xb7404c414b8c02 0xb4c39082ce8133 0x25a405781c305d2 0x22743ef82770132) (w 0x193c0f789550296 0x12c055813b0942 0x18040928f79003e 0x131c0888d108133))) (q (q (w 0x210c5b4814b9062 0x146c2eb8a85108a 0x16c460386a906ea 0x152c250874b0e9e) (w 0x2dc3db881c82bb 0x26c0bbc40d0912 0x192c0c2c5290baa 0x1f7c4188847098e)) (q (w 0x226c450828f16d2 0x3254326815d113a 0x180404c854b0a0a 0x12c055813b0942) (w 0x2660928f79003e 0xb64111808b131d 0x190464a864d1376 0x4ec04c89b30332))))) (q (q (q (q (w 0x4940258f79003e 0xbbc1b58e068097 0x289c43c8a571346 0x1c5c41981f7014a) (w 0xb747bc89b90a0a 0x271c300887912e6 0x38400f804b1346 0xbcc7cd408b8096)) (q (w 0x3a1c70382a50186 0xa1c19a870d05de 0x12c04590088133 0x25cc20c90088117) (w 0x2ae2cc89b8814b 0x12a429481770ba9 0x14142a584a10156 0x20cc263809b1372))) (q (q (w 0x12842a585ed0c96 0x295c41888470116 0x271c30088791102 0x268c7bc89b90a0a) (w 0x292045c01f0096 0x26e40458a270ba2 0x3de400f804b1346 0x6341a081808097)) (q (w 0x2b1c0a68c070e9e 0x26e7bc82028117 0x393c31e40a58096 0x7c43508d8b00ca) (w 0x194458886650cc2 0x9ec19a809902d6 0x189c0b0814d03be 0x19c039809f04ee)))) (q (q (q (w 0x3047bc8163003e 0x2d3c0f540658786 0x339413b83c300ca 0x226c55f87df10b6) (w 0x19c386808b113a 0x3de400780c1003e 0x29402581cb02be 0xa2405d82a880cb)) (q (w 0x19c24f806480e7 0x3de4057804b003e 0x61c1b94065803e 0x33947328661079e) (w 0x2da455f885b187a 0x2b0404f889d1136 0x80c0c180511952 0x19c028c16302c2))) (q (q (w 0x57c7bc801f001e 0x194006804f0396 0x60a04cc04b0182 0x7c03380990de6) (w 0x194027815f1ef2 0x7c057804b0182 0x61426340659ef2 0x20c44238c3d0bda)) (q (w 0x22841478b690fbe 0x166c045889d1136 0x19c2a584a10182 0x22e7bc8163003e) (w 0xe40c381f5039d 0x39942ce85d5075a 0x211c61e84c507f2 0xa3c0508b6910b6)))))) (q (q (q (q (q (w 0x6444e889b1142 0x344378c630c86 0x166c0af8161009e 0x3c045854b0942) (w 0x194060815f0396 0x12c0b1801f00ce 0x3de400f80af1ef2 0x26642688964801f)) (q (w 0x25dc2cd80288033 0x1ce2014c99912ca 0x12e2508a670a96 0x1962508a570295) (w 0x21e42eb83750e25 0x16c454280651086 0x152c2cd8a67047a 0x562ae80148117))) (q (q (w 0x82411580bb0555 0x34c47b683070246 0xe9433c829b0512 0x1a4435986111aa2) (w 0x3d9204cc70d001e 0xcbc2fb830705e6 0x27e3488043066a 0xb7413c81e50e09)) (q (w 0x23e4b5897d011e 0x2963798d910001 0x7bc32a8641011d 0x3c04f82830c5a) (w 0x18347bc801f0132 0x3de400f80af001e 0x25942828968811f 0xb2c18383508157)))) (q (q (q (w 0xd6c105801300c2 0xca418d831f00f2 0x38625a828d1bda 0xa6c0298a4900f1) (w 0x1a4402180e105e6 0x1b1c17f8f6c81c3 0x184433b829b0e1a 0x2edc091c6910d66)) (q (w 0x496007808f003e 0x17411986fd0339 0x48c0f7405d9eda 0x4ee0478f79001e) (w 0x21dc5278e5f180d 0x59430d414b8e26 0x1a4402e82110db6 0x36c202ec29b05e6))) (q (q (w 0x2e8c12c80cb18be 0xfcc0208abf0576 0x165c3a78d4f113a 0x4bc02f829b00ba) (w 0x52c16c82df12ae 0x3de400f812312fa 0x3c04780e10d22 0x1904092813b0a0a)) (q (w 0xd1c09188e880bb 0x3c047805d01c2 0x26c02ec00f0c1a 0x20f40df81fe80bf) (w 0x18ec3e187d3006e 0x31940da84a90366 0x1fbc42387950b46 0x228c25184a50ed6))))) (q (q (q (q (w 0x7cc44e889b1142 0x58432a805f0e9e 0x7c0338f7902c6 0x17fc0ef814d0342) (w 0x27c0c68099009e 0x2bc02e80c1001e 0x24201bcf79003e 0x18413981a703ce)) (q (w 0x1a446988f6d060e 0x226c24e839e80bf 0xc8c101874f03e6 0x17c179829b0e8a) (w 0x17fc01b82d905b6 0x26404f804f031a 0x3c3488f790e1a 0x1740a681a10182))) (q (q (w 0xffc14e8eb4806f 0x7ec1728193054a 0x3db418380611dbe 0x19c0b186911a62) (w 0x2afc142870d003e 0x3de41a3874f113a 0xdc09180e1031a 0x17e02e80c1001e)) (q (w 0x13b4140827f0125 0x2bc645849f0faa 0x13c033816302c2 0x123c3a7889d157e) (w 0xf3c005881d0912 0x2b14560828104fe 0x2bc645849f0faa 0x13c033816302c2)))) (q (q (q (w 0x1d3c4508847113a 0x80c02f842d068e 0x7c091804f0bfe 0x63415780c11ef2) (w 0x174007803701c2 0x21e441881728017 0xde057871314be 0xda02ec5d103dd)) (q (w 0xcd40058f79003e 0x3c348832f0a92 0x1b645f38d4e806f 0x185c03185df03a2) (w 0x68c19080bb088e 0xb6c4e882a70282 0x3de400f803705b2 0xcbc19a870d0016))) (q (q (w 0xa1c00786910432 0x4dc0ca8320806f 0x3a1c1cc831f0cd6 0xb7439880b50106) (w 0x268c4b98a250942 0xcbc1438549006e 0x1a447bc801f066a 0xde386800b001e)) (q (w 0x25ec53382dd14bd 0x18b44c28961044a 0x2c7bc801f006e 0x19409581b8806f) (w 0x226c250828f098e 0x17e44e876b16d2 0x17c05a82d9054d 0xdbc0a380af098e)))))))) (q (q (q (q (q (w 0x14ac07a8a7f1712 0x227444d8b691062 0x12842688335050e 0x5340c6859b0a96) (w 0x58c06080670342 0x3de400f870d006e 0x17fc0a440378016 0xd3443c88771066)) (q (w 0x152c0a7878080bf 0x6405984a10c82 0x663898877149e 0x63c031ccd10a51) (w 0x17a032c8310bfa 0x166c250896904f2 0xbdc38980190052 0x18a02fc655015e))) (q (q (w 0x226c35986111062 0x166c2a58b4512d6 0x128416e89690c82 0xa602f82f70052) (w 0xa4031c2dd0155 0x226a014c60d00be 0x2d1425081f300ca 0x19c0a6859b0a96)) (q (w 0xdc01481630182 0x3c3488f79003e 0x2d1404540298016 0xde2cd854b0f02) (w 0x29fc2a480f51569 0x2d141a08977065e 0x21e4418899914ce 0x16fa02fc877149e)))) (q (q (q (w 0x15243988065816a 0x3c3488335065e 0x128401482850e1a 0x3ec41140838016) (w 0x17c43b8a4f0106 0x3de4389800f0d22 0x128401b801f0016 0x21dc52785b100be)) (q (w 0x19547bc801f0e26 0x2bc005800f0d22 0x2eda01bcf79003e 0x7ba02fc9510d7e) (w 0xdc16f89550d7e 0x20e7bc800f0052 0xdd407984670315 0x299c2f4874b0116))) (q (q (w 0x152c2cd84a10b62 0xe241ee81108117 0x14a4688859d0baa 0x211c00a84c7098a) (w 0x226c4508b691062 0x166c250808b113a 0x27d4244408b8a96 0x14a41c4845b0826)) (q (w 0x226c21b83ed1062 0xd1c5a2830d0096 0x166c2a5808b0097 0x17c041808b8942) (w 0x2c0078655003e 0x2bc01b82df0052 0x1dd201bcf79003e 0x14a42f485af0712))))) (q (q (w 0x1e044238015098a 0x53c52b8831149e 0x128443c88771102 0x183400740158b36) (w 0x1942634037806e 0x1c3419a8025103e 0x152c0608029050a 0x19c2508f7902c6)) (q (w 0x96005801f006e 0x1954012804b0319 0x58c2a5859b001e 0x19c25080c11ef2) (w 0x2bc005801f006e 0x5cf79003e 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,1787965339641208836),(1,2089195),(2,14295916713),(3,990907380299677786),(4,57491017589530227767362684238569095214),(5,2081021),(6,1053968765165699183),(8,2804202359321729925138),(9,13825851550),(10,933445176927096135124158971989),(11,63478344428853673424253514696039317508),(12,37222684203462180754677158126067318840),(13,7647300352856664660454076590964812),(15,2072789),(16,1135036313747751032),(19,3136257265096450080786),(21,905332389907071057),(22,1148552058016063671),(23,129208119795838),(24,128654538793125),(25,42373686081012660804066724775032176788),(26,1884328),(28,24483625881584896529629188),(29,1058472919515340958),(30,1071983718196125859),(31,38388006895683750492545084),(33,1062978717226328154),(34,14943574136288721600516),(35,14020534404598761095259),(36,3615931166055868063766),(38,124835943014110293618524242),(39,15436021862),(40,2497856345618476897848970669928444068981547090),(41,71335294317885145298198618),(42,4827795387311366714126775323271258),(43,4612172439626495483952),(44,1878054926387961875),(45,1148556459149582519),(46,13872987494497301209143),(48,13691617436),(49,8265096208206560698425),(51,14228062292),(52,7822257208465285398584),(54,116561655300165),(55,1693493112901451832),(56,12766295455465487663178),(57,1098984974055669922),(58,62642100633847953061627083719086145540),(59,4612172461069388439602),(60,14161297498),(61,127008828227752),(66,8486511190735185559636),(67,120960574922953),(68,77078356111383185996529823),(69,314473343895676575180877635641),(70,11275272265),(74,13020446739),(75,1884165),(78,206723219398712),(81,1040442027190706342),(82,983027153281856454812456345604),(83,972894630923747490),(84,264946674236677399775751061508),(85,8265096208206560698422),(86,15704498285),(87,15034122329),(88,13422755943),(89,14094321378694710165598),(91,151734483853330),(92,63475763668198435629252758),(93,13020446869),(94,117111008805013),(95,103366773562278190124826643),(96,17046683768),(98,8117526762517664342170),(103,4686017977010140667935),(104,8117540287061247148188),(105,9408974508406517194921),(106,1040432681274720425),(108,77380661434351573404295354),(109,14295834793),(110,37782510954695860020723789),(111,2089050),(113,1148557008234512571),(114,96768366002340),(115,123708548505769),(116,9408979015306222977206),(117,68010047220550132426768520),(120,8523409182483239329961),(121,4095654622004349616158),(123,77078356111404076784640173),(124,8191345267310241005658),(126,16912810108),(128,563003286044213277),(129,130303403532450),(130,1022576860309032322478593261572),(131,856731585504651518862781300762),(132,123158725075040),(133,140203236073635),(134,102814874558554),(135,873801142920011931),(137,8302025740548591312986),(138,873801142919979098),(139,8486515698185587466409),(140,14295916706),(141,23576488700429018706722820),(142,871611341004838072228642357280),(144,13422755912),(147,17114603703),(148,1148544913673625768),(150,1243046825682968594),(152,208922913775708),(153,109963646017594),(154,1013432525530710106),(156,1157554312018534575),(158,15033770073),(159,16912449656),(160,1139532214109094045),(161,141304291885280),(166,12214796342),(169,117110606356664),(171,14094852773211552759839),(172,139651869827254),(173,8539161867807030507627577195438102),(175,15704457322),(176,983045),(177,15033368672),(181,11275272232),(188,100615985537160),(189,14020669548871533035612),(198,12483231802),(200,117109935120548),(203,4686017980310621765688),(208,139650191523903),(212,94569275629730),(216,126452293902426),(219,17114603707),(221,15704457325),(222,792368671343709745354696261655),(226,8539355011842778215881445437014062),(227,71032915225967506482290846),(229,15704457315),(230,76775275885572453290459218),(233,4686017980310823092280),(235,140203236384963),(238,128657088340052),(239,102266796179507),(240,1013428677710069917),(241,15436677240),(244,15237848374478392541266),(246,1040450275071565960),(247,126458870571104),(252,1720498211481649211),(254,60153611234756722313895573175625154594),(256,470965917511223890903875412671004307243012),(257,15033368671),(258,116560447086646),(259,999914579554418778),(262,22817710085),(263,8523368656685273522371),(264,999920077112557658),(268,140754468831419),(269,14094456486683531477102),(270,109963377319990),(271,8539877397150623018251541990006788),(272,4686036005154961473596),(273,128655075131449),(275,1914088669464338473),(276,138553498501209),(278,3615931166055868063782),(279,1144014369366941753),(280,123159598145705),(288,8265096177969990975543),(289,1153061707843240111),(290,1342104577746755623),(291,6369414459848786694579663816376346),(293,77077654918930103683768474),(296,9445804952208749117608),(298,17181941980),(299,127008761307337),(300,100616656674952),(301,1098981125026693268),(302,1013423729102323881),(303,1013424278858154180),(304,1040455771555815575),(311,1040455772226904222),(314,97318457409704),(321,15436775508),(324,1589427),(328,14020579461491594338364),(329,14295916634),(331,13422755881),(332,1531274456545771525),(333,129206375243866),(334,129206240960602),(335,123709890592858),(336,252562438029986282804158283780),(337,103366442385556),(342,37782916796577929981739082),(345,1148544913606402223),(346,113813212455002),(350,9445881522747524939963),(352,127007083389097),(353,9445746397715535306924),(354,2435123355511563632644),(355,1148557008704037033),(356,71939794188743397942329500),(358,123709890928730),(363,123709890863194),(365,12215189561),(371,4686036004055382925374),(373,123709890469978),(374,123710025097306),(376,123710024704090),(380,1153052362330087625),(381,217708537167902),(386,63477573697287525550544401328996155458),(389,121510330343514),(391,140201558532279),(392,121510330736730),(394,999920077649821786),(395,8633923006042299736218),(396,927853687049044059),(398,116562393849947),(400,8265136757101452034139),(402,1144036914724323419),(404,1058449279075770522),(411,1071985919098577069),(412,4686036005155095937084),(418,127007083356328),(420,215509514051639),(421,109963377582137),(427,115463853326510728799469599),(428,1032474637709154357225894404147),(430,8302034751047790207066),(431,258939178791408028398487701031633299932517180415131671),(432,1040432681274720419),(435,15504007351),(436,139650796044470),(438,123157516902457),(440,572025880273756245),(449,140201558466719),(450,8670983145520021233754),(451,1540282755513360451),(455,3858494442074848869453247879751608033217757188),(456,129208120033446),(458,11275272295),(460,11476992165),(461,71939794188743396600021082),(464,130857387237539),(465,918837140267589786),(466,1071986469458436186),(469,1071986468787577008),(471,127007418769566),(472,8707921672961913077850),(474,140201558532283),(475,7564070400960079577224),(478,42207309541887806429133458119190323288),(479,112163609419970),(480,8781708638260426989659),(485,1144006672785547321),(490,8523328119890110709896),(493,15033376857),(498,106389051217826614434390085),(500,102762089251004096147169351),(501,15385147557460872699908),(504,126456051998774),(505,110513200947369),(506,1715997914080157784),(508,13355929156956256428111),(509,56826565858344052927001820857096323102),(536,129208119845033),(537,208922913775675),(541,58488242837371877212565707232567984132),(543,117110606282921),(551,990910679573143714),(559,138551887888505),(560,14020534418896506036332),(567,76773726363573865208463530),(578,1747438439814627332),(581,1022438076189417620),(587,1769956437951479812),(589,1058467421688979645),(619,67708074074122097436057778),(622,990910679573102740),(626,16040911006),(629,1783467236833591300),(631,1878059873988960291),(632,1805985234970443780),(643,1008922878186299481),(665,9372081019710080008285),(666,16443195450),(669,115457101611025164501631006),(670,4612231013362437890104),(688,4612100383681993441312),(707,1441255788768526368),(719,1720477324451766382),(734,140202833862830),(743,213860246470686),(744,1693419986855043127),(749,12544348970109601751108),(756,210015244501039),(758,1531277205727518793),(763,103366643761306),(781,12752183455),(785,11806479191216153272361),(788,215509513912350),(790,139650460467263),(791,208915598770235),(796,12987079838376689074256),(797,1787965338231652356),(805,1531273906991308877),(833,129758144553130),(836,8302034753247350751391),(837,1135009372893061174),(854,208915598581789),(860,145657137991884338798340874955976585134084),(863,129208119910569),(873,1697925783156621341),(875,933445177037821636662268747858),(880,1040448626072551593),(893,1769950939722170372),(896,1805979736741134340),(898,38387859308217061452742711),(907,14228111443),(919,1540297599524495382),(920,36573400640615597048528916),(927,1062978720179552432),(949,3449143),(951,1540340482491244632),(958,14463967798669093511201),(961,15436415097),(963,17115798362060730241688526345308880900),(964,1751970081485447198),(965,225328059175747842285173432324),(968,115457101723629448165965854),(969,1585320401255964752),(970,3547457),(979,1396148323836420118),(980,1860056473213247567),(981,233103042428978),(985,3252501),(992,15772475558),(998,131406673731742),(1000,3186987),(1004,227055728476210),(1007,231453774987314),(1008,235302065684530),(1009,140204712902839),(1012,14020579461491594838141),(1014,3383611),(1015,3416379),(1024,3383643),(1026,3514715),(1036,139651399532665),(1041,210015244476478),(1042,1531274456747122756),(1043,63475763668198435159441435),(1046,29622150964806124059451447),(1048,3416411),(1049,229254751731762),(1050,14499703851815465615364),(1059,3514721),(1060,103365704229012),(1063,3449189),(1064,129756332163183),(1067,14295728311),(1069,3416427),(1070,3481963),(1080,1148544912062865577),(1087,227054654545955),(1090,463922444840378441),(1093,4612231013361833705528),(1100,2213875031462952386601),(1107,9002839868169507848340),(1109,138554169589859),(1110,106390158162085375443140688),(1113,117110606282916),(1126,1540287703919845449),(1132,130857387466947),(1134,206716306890808),(1140,126456320434234),(1142,25636626463),(1148,130857387475139),(1160,1071985917353828522),(1162,628943363761831025346809839786),(1164,1720477324451766366),(1174,1135035760232996921),(1181,4686036005154894553148),(1184,8781690634857973399710),(1260,1098997070630109380),(1262,127006882160751),(1263,8670816494189718904986),(1264,3121493),(1273,1724947384008138837),(1275,3383607),(1276,633893310382795286448174571714),(1277,4686036004055785627703),(1280,8523323608043005337778),(1284,102266259726501),(1287,1099007517198532786),(1291,1860056470998630479),(1293,102266125508775),(1295,1540292101362303055),(1298,9371954912317672464473),(1299,17047027838),(1310,14295687332),(1312,1531273906991308805),(1315,123709353771177),(1318,1711436584387829820),(1319,3383679),(1322,140203236188329),(1323,3416405),(1325,29622077177831479294066738),(1331,1720444883154198590),(1334,3416445),(1335,3121529),(1337,210015244394575),(1344,828758550046359688),(1347,104466222637210),(1348,210015244378174),(1349,1144036913717887150),(1351,4464508416693807546400),(1352,3449209),(1355,16980484252),(1358,945892580172066512959607341117),(1360,127005875314838),(1372,3383639),(1375,3449175),(1376,572013783431135311),(1378,4685936918815662743614),(1379,210015244501047),(1384,4686036005156035461182),(1387,208922041360443),(1402,121510263562434),(1403,1067481769648562348),(1404,15503581347),(1407,130305551278274),(1411,14228742341),(1419,7969822202240259309704),(1422,15705358435),(1431,12544276913065319637074),(1437,69823804871354847736512678),(1449,1099002567986733239),(1460,3449173),(1468,4686036005155968368732),(1470,1153061706299465897),(1474,572011034853228594),(1476,846779546229661850),(1483,15772475590),(1485,572025878461775931),(1487,1053944575775555645),(1489,1144036913717919918),(1493,210015244181535),(1497,115463853326510728799469615),(1498,1071985916682657955),(1499,126458065264724),(1505,1711436585126076507),(1506,4612127424523493089339),(1514,1540282755714842694),(1516,1720444883153903647),(1521,15906726044),(1524,116561655308372),(1530,209465085984824),(1531,123708548628649),(1535,8523251548799699968169),(1540,126458804101314),(1543,4612172461069388365874),(1545,1071985916481134748),(1550,210015244632155),(1553,11806479191216354689072),(1560,1540282755714842646),(1575,213307135008786),(1594,572025879401316411),(1602,116559507824724),(1605,231453775011890),(1610,1693419986855043128),(1614,13423149177),(1625,1540282755513016339),(1633,1040432680335073416),(1636,123156577591392),(1638,572025879535648827),(1650,1540282755513491526),(1653,12544200351321898524740),(1659,4686036004055584309303),(1660,227056332455986),(1661,13624737991),(1666,563009331009085466),(1672,12765570287955625025562),(1676,97318457401512),(1677,106663500832919),(1678,123159329726664),(1690,138554371817629),(1691,208915598639149),(1696,187475122028636),(1697,229256563884124),(1700,209463542431794),(1703,15436677241),(1706,210015244476471),(1707,117110606332082),(1717,11437553313642615029798),(1724,13691756731),(1732,12544348970109601751060),(1733,139100973129898),(1737,15385147558010628513842),(1739,120960776315090),(1756,123709890928812),(1761,1135028614817333413),(1763,1067477920552427668),(1765,9003078582589929660564),(1772,1148544912465666214),(1776,1396185707164540963),(1790,8781708641010212880551),(1799,1071986467646333097),(1800,1062978718635778217),(1803,9003024534998502178964),(1805,1878069771338784859),(1826,1540297599524495430),(1827,4686036004055584063548),(1830,12215083159),(1840,1144052858850607199),(1854,138552223965370),(1855,1693479915943305304),(1859,1098981675118174356),(1861,113263121064133),(1862,1098979476430422164),(1864,116561655308377),(1865,101166680973448),(1866,1098990471815135380),(1876,1098999817059991709),(1877,138552693194835),(1879,9003069578141601644703),(1881,1711496513744511068),(1885,1135009369202589759),(1890,106664910143639),(1891,73751337987024202405077140),(1894,138553901154425),(1898,9298194964216057405525),(1905,1008908579635978298),(1909,1035930177400258623),(1912,123709823819986),(1916,1035927976698961979),(1928,8523323606392395554974),(1935,100066833408057),(1938,1098982775233814676),(1945,1144016568390230077),(1949,70729097265498519908925594),(1952,120960574963908),(1959,8265096218102433816648),(1971,25502392365),(1980,2072801),(1982,129205167038633),(1985,120960574963913),(1998,123708548391069),(2029,1783469987894755400),(2033,1098976177492959380),(2034,1144030867007455301),(2050,128658296479850),(2052,139653412798585),(2053,1720444883556876335),(2055,1585320401323098143),(2065,15827878425727960023120)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2457643 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x1c0408e87b50259 0x131405283ad1036 0x16441988470c96 0x2a007ca5709de) (w 0x20ca012c01f01c6 0x944bb82790e2e 0x259416e871310f2 0x2c3008747003e)) (q (w 0x3aa409b83168053 0xcd41438219152e 0x1cc201bc2550e1a 0xb7443c8881001e) (w 0x22ec4bd89610ba2 0x3e250864d0c02 0x1d740ba86a100e9 0x6c4238597023a))) (q (q (w 0x25a4325864d1102 0x206c1ac840d04f2 0x13141d6827f0c76 0xa6430088330502) (w 0x6e06f84a114ae 0x190416e80e912d5 0x6a025c00b0e26 0x12c43c8a57165e)) (q (w 0x37c2508769001e 0x9542a480290016 0x3e7bc800b0ed2 0x21e441980e91639) (w 0x25fc02584a104f2 0x7c007899d12da 0x1da401b8f7901be 0xcd4016400f8016)))) (q (q (q (w 0x266a00dc70d0016 0x193c3208951058e 0x23a2014c01f0016 0x1da4326897501b2) (w 0x47c162402d8016 0x131c2958281075a 0x20cc43f8a41098a 0x21e443b8a571062)) (q (w 0xe0c3e640378c02 0xc8422686e30d82 0x1c4c16c8141152e 0xa1406f802d006e) (w 0x1d1c38b87e30b2e 0x1da412a8549003e 0x3c00d80290016 0x36480240299ef2))) (q (q (w 0x1da4014864d131e 0x3de4007801b0016 0x3dc18e81a8801f 0x7c3088a0f0076) (w 0xa1c044870d01be 0x2a014c3350016 0xd7a007c00f0006 0x1cbc3c9838707d2)) (q (w 0x152c26285991c8a 0x7c7bc80ae805b 0x92007c00f006f 0xaf4074404b9ef2) (w 0x80c442804f0ed2 0x37c00f80670a96 0x17e00781630016 0xc40eb83b51b15))))) (q (q (q (q (w 0xacc74382a50176 0xbbc3868335050e 0xe9c01587928063 0x20cc52d83c31086) (w 0xc40c681df105a 0x1041778cc30396 0x534101805f0242 0x7c033854b0942)) (q (w 0x3de40b1800b01be 0x112418c402b801e 0xa45048dfd0cf2 0x1fc1eb80731d5e) (w 0xec21886370c6a 0x330c01586c50c22 0x48402082ef0e1a 0x3de400580df00be))) (q (q (w 0xddc2eb4029801e 0xd0c35c88410f0e 0x940c681df03d2 0x12840a6816102be) (w 0x37c00f80670a96 0x17fc7bc81630016 0xa4001800f009e 0x3c7bc800b0406)) (q (w 0x89c1d98200804b 0x6b40d780cd100a 0x1243f087ab14b6 0x12c0c681df045a) (w 0x12840b0815f0396 0x3de40b1854b029a 0x2c06f801f00ce 0x3c012816b05b6)))) (q (q (q (w 0x362012c00b0006 0xb1c0b582970ed2 0x9400d800b1ef2 0xc3c26b401b801e) (w 0x2a5c24a86e30d82 0x1f8c12a81410642 0x2c06f801f0ed2 0x48401282e3050a)) (q (w 0x80c00d804f110a 0x37c7bc81630a96 0x3c00f80670016 0x3c00d804f072a) (w 0x15a4013400b806e 0x6e005845e801f 0x3c200fc00b01f9 0xfac43c402585d2))) (q (q (w 0x8d457b85f0804f 0x90c37586e30b7a 0x1aec00185190932 0x2c76640298ee2) (w 0x4345f180428057 0x189400784c68063 0x2552007c84f16d2 0x398408240378a7a)) (q (w 0x27345278bd911b6 0xfa01dc00b136e 0x3040b1813f0406 0xfe03380af0016) (w 0x91420780011ad5 0x272021c6630cc2 0xc12024c88f1522 0x17a407940098012)))))) (q (q (q (q (q (w 0x16ac60e8a1702ae 0x12e55c8a4f094e 0x208c3a488ad0165 0x19da02fcc1d07b6) (w 0x4e468c40659a3a 0x19e424c82f90dce 0x94203ac6110d66 0x2b4041c6110d66)) (q (w 0x184402a40898d02 0x24613883aa811f 0x3912032c0650dc5 0x299c2cd84a70012) (w 0x2a43e881fc8013 0x1a4c0294093890a 0x1a3c41a40998622 0x27600589828137))) (q (q (w 0x1a7a04fc00b12b9 0x2c19f40cd8016 0x38600589cc81b3 0x26fa071c00b136d) (w 0x2c4d040e98016 0x3de005813e81e3 0x50a07dc00b12e1 0x2c69a40fd8016)) (q (w 0x4360058e7c820b 0x3b52088c00b1d75 0x2c730411d8016 0x48e00588aa823f) (w 0x1a2a092c00b0451 0x2c755412b8016 0x4be005817a825b 0x370a09bc00b0a65)))) (q (q (q (w 0x2c49641398016 0x41e00581068277 0x1c202dc00b00b5 0x2c01040718016) (w 0x2e00580d28043 0x1e242e783550e99 0x1acc308806481a7 0x4fe35f825080cb)) (q (w 0xb220a0c6170631 0x126408b4143866e 0x5261788688822f 0x52e12b83af00f1) (w 0x1d2a0a7c1c11501 0x2fd4395415d93e6 0x5ce280897482cb 0x4a0bbc54f1331))) (q (q (w 0x26620bdc113070a 0x6065e187270aaa 0x12143c587d1048d 0x353a0c1c5590ab6) (w 0x61e3c181858462 0x291a0c5c2cd1de1 0x36e4068418f8512 0x113a068c1a70346)) (q (w 0xd1c36941938a16 0x1e543be837a832b 0x220c0ca809b149e 0x2374547888b10ee) (w 0x353c06d899b09f6 0x25f477583270f06 0xac8048641119e 0x65610688c281b7))))) (q (q (q (q (w 0x66643c8a6d0301 0xc9c44585050109 0x353c320897d1362 0x3be2042c0ad0f06) (w 0x17e40b8837d024e 0x2254445879509ea 0x19044be862f064e 0x353c24c8b7d0b7a)) (q (w 0x2b404287710f06 0x21601580db0006 0x3a4c2de82c313f1 0x1045be84070726) (w 0x1dc424c851917ee 0xe5c1df40db85de 0x215c77884dd021a 0x229a093c50f018e))) (q (q (w 0x31c0cec2e506c2 0x1c3c1428231034f 0x1acc09f41a9810a 0x118434087e90c22) (w 0xf6c389887914da 0x4fe07e80850352 0x6a64c28ee31231 0x29b404280890c5d)) (q (w 0x3f41ed871310f2 0x1c4c43b8a4f0352 0x6b609f823107b6 0x1acc37282671845) (w 0x18b407e80850fd2 0x293c0d488830f2a 0x29b4230868110ee 0x6a61ed871310f2)))) (q (q (q (w 0x1c4a09fc13f035a 0x12402341998332 0x4fc00180df015a 0xa1401281a68093) (w 0x2b4451340258e1e 0x23e405686a1027f 0x2ec2a483d7172e 0xd045d180ed0be6)) (q (w 0x1f40be861b01ae 0x1464172826f06c2 0xa14024849906ce 0x32120d3c0850582) (w 0x1ea400b41ad8aaa 0x25dc4768f67002f 0x21dc536862f149e 0x1c4c43c8a57032a))) (q (q (w 0x3f8c6e5873e835f 0xe840c980bd1b72 0x83c144870f0d66 0x63a0d9c4990a16) (w 0x63e24c850b041e 0x6d62728e0f0025 0x63e042818f0091 0xa4c0f08be300e9)) (q (w 0xc646fe41b98a16 0x2f8c0f087c104ae 0x1264285820f0d26 0x6e403a86b30c22) (w 0x6fe149818a8373 0x36e413a8af90325 0x83c144870f1fc6 0x73e06384990a16))))))) (q (q (q (q (q (q (w 0x7461918e47144d 0x1842cb8167018a 0x142c6dc80870be6 0x74445940c582fa) (w 0x64c2f981a50b2e 0x152409f41678a16 0x13940be80c502ce 0xa240e786e70d42)) (q (w 0x31624c850b041e 0x63c0dc80ad0c5a 0x4fe0428049034e 0x59e6dc808700c1) (w 0x59c11c823b1165 0x63c0dc813f020a 0x214285820f0512 0x3aa082c0490932))) (q (q (w 0x7b41eb81b50176 0xbbc0208bf71986 0x214075c4990a32 0x3e745f1413f8092) (w 0x3320c7c13f0092 0x104749840708a6 0x33624c851905de 0x4fe024813f031e)) (q (w 0x18f402b83c300d1 0x4c373825304ce 0x165c17882ed09ca 0x63e27d897680d3) (w 0x1394373826700ae 0x81403485f302fa 0x6bc7994069810a 0x208a0c9c88b173e)))) (q (q (q (w 0x222451381af949e 0x7460d68eb3036b 0x1f6040807d0649 0x2b42040c0ad0325) (w 0x15c513826710a2 0x814034818f0a92 0x74431680ad0102 0x69c31684990a32)) (q (w 0x12409f8075020a 0x31d45134057810a 0x341429a4069831e 0x4ac0a282ab01ea) (w 0x40c034888b0646 0xbb42fd86dd038e 0xd74175859705e2 0x5fc3408369010a))) (q (q (w 0x1c9a061cbe30186 0x18b406181ad036a 0x139c3d340c38d02 0x1a4317888f0ed6) (w 0x1a040408205031e 0xd1402b85190186 0x69c082813f010a 0x12401480490932)) (q (w 0xd5c3c84049810a 0x15e13c83531766 0x2f40e08ec71435 0x33ec144803d0722) (w 0x184433b8679074a 0xe4201ec70f0d66 0x2bfc48883931436 0x1a54064830b09c6))))) (q (q (q (q (w 0x1c3c149803d17c6 0x1acc047403d8d66 0x24642cb805480d3 0x6a43898877149e) (w 0x1afc017803d1d22 0x1acc06f86110092 0x1560248c9d010a 0x176a040c55502ed)) (q (w 0x74a047c9a31fca 0x2b5c6cb40bd87b6 0x21dc38984f502e6 0x1b8431681af1112) (w 0x12404286bf005e 0x1540248c9d0006 0x295c025808e805f 0x3a44389887910ee))) (q (q (w 0x2143138003005e 0xbe02a86550092 0x662025c64d1e9d 0x62c1ed40558a0e) (w 0xc9c099408f8526 0xae40d580e48187 0x9dc139862d043a 0x291c0688e171d1a)) (q (w 0x1dac0f080c705de 0x222c44784f507b6 0x4cc06186e10c5e 0x124042870f193a) (w 0x1ca2064c02f015a 0x3460568a6d0186 0x34443c8e910e25 0x32601780490192)))) (q (q (q (w 0x75c47c8e8b13b1 0x30c44584f5014e 0x2b4024870f0dc2 0x32408586bb005e) (w 0x3a4444540c9810a 0x2b402480c90186 0xbe0248c9d005e 0x152c38986d70029)) (q (w 0x5625085050b36 0x1c12024c2c1003d 0x12407d8125023e 0x27404281bf01c2) (w 0x33e402b40c3805e 0x27dc02480fb04f2 0x4b446e8877149e 0x21431380c301e2))) (q (q (w 0x15e01780e1013a 0x166c07d81250e09 0x12607080e30092 0x2e1409181b30371) (w 0x12401280fb04f2 0x384088809d010a 0x3c2012c057005e 0x44402b8025032e)) (q (w 0xbc00d802f01c2 0x6c438801e804b 0x15e25380de8093 0x21e438980290249) (w 0xc09180571066 0x12407d82790036 0xbc04e8085004a 0x124435b86e6804b)))))) (q (q (q (q (q (w 0x1261768134805f 0x19044d883711335 0x15e01581852012 0x2164aa837112a1) (w 0x27a02bc0570f05 0x39c6a7409d85be 0x1f45d1405780ae 0x5fc24c82cf0be6)) (q (w 0x385c03081270526 0x43411b81390312 0x215c51e850f114e 0x1f6142870f018e) (w 0x1e0a04fc59706b9 0xb741f8405780ae 0xb7407d40c3804a 0x15e02b80c28193))) (q (q (w 0x352061c3671675 0x193c04240d1850a 0xef41df8f40810b 0x4e400e81c90146) (w 0x215c51e88a7021a 0xa14042870f018e 0x15c068809d0796 0x761ed802505b2)) (q (w 0x2e5c350813b15a1 0x2ec2a483d70c6a 0x5b41a080ed0be6 0xd84500817d01ae) (w 0x126428c825704de 0x32741b3828505b2 0x34400e809d0796 0x7601282d900ae)))) (q (q (q (w 0x216226844b1e81 0x27605d8d1b01d9 0x11843f486810d05 0x246410a889b14da) (w 0xdb40a78cc31d26 0x32416c82310082 0x15c1a580251e3e 0x28e012801d045e)) (q (w 0x3e740758be30199 0x28c78f834b01ab 0x76012801d00ae 0xb5c17682b50421) (w 0x10041e18e4480af 0xfcc0bc80130922 0x13141d38abf0082 0x223c5b48871176e))) (q (q (w 0x129c04080030fd2 0x741ed80df0462 0x35c1db8ec48147 0x36403082a30066) (w 0x28c0f74033850a 0x2edc6c480b50066 0x37c3f4888f16d2 0xc1f983db0462)) (q (w 0x3a4c12c801d10e2 0xac020802505b2 0x353a019c01d10e2 0xcc051c01d14aa) (w 0xcc005801c8067 0x18c73f400b8146 0x2b4023888f1522 0x7406f80250192))))) (q (q (q (q (w 0x25a401689648067 0x18c61882b102a2 0x324040836d0a56 0x7406f84a7004a) (w 0x774659838e805b 0x654295802d0fb2 0xcc313836d094e 0x2da455f8801108e)) (q (w 0x20444788891126 0x2b4118804700c6 0x7406f800301b6 0xf84012800b0192) (w 0xb41a58024805b 0xd94500400b8016 0x1ec016c26f04ae 0x3c7c14282d90f06))) (q (q (w 0x3274012800b003a 0xa14016400b8016 0x1a842cb8338803b 0x14c37182070a92) (w 0x2c01886930536 0x2c1918d79092a 0xb61b881ee804b 0x6c2019c6410239)) (q (w 0x8c41608bb7005a 0x35e434983b0805b 0x11e10983290c32 0x26644b285a10481) (w 0x2e41cd40538462 0x19cc33a829d0cde 0x2a2c1b7820702d2 0x942fb8b89150e)))) (q (q (q (w 0x2c018828700f2 0x960058031008e 0xce01983f50261 0xdb452783710165) (w 0xc8c148888b1112 0x53c661821708de 0x14c01280ad0066 0x3f40058287015e)) (q (w 0xbbc0208e930462 0x2946c94025805a 0x1ab469b868d09d6 0x21e452b8a6d025e) (w 0x268c512822f00de 0x9446f813712e6 0x30a012c231005a 0xa1c6a78bff0386))) (q (q (w 0x94016c2ef0016 0x28e1a5888a80c7 0xc8c6bc8099015a 0xa1c0028d57011e) (w 0x11a047c2ef0016 0x1a046a140478062 0x353c389806510f2 0x141c07e834b0096)) (q (w 0x1c4c53781308133 0x141c04c834b0096 0x960128063011e 0x2ffc550836704c1) (w 0x39c016404b85de 0x15c08b4063804a 0x3e7403080d50062 0x23e17780411d26)))))))) (q (q (q (q (q (q (q (w 0xa1c52384fb176d 0x1ca204cc0d50016 0x26424f84c913c2 0x2c1438a47176e) (w 0x126420383a701aa 0xc8c05680410a32 0x1be407782a5016a 0x3e418a8e4d0346)) (q (w 0x23c08b8c0900ae 0x1841c9829f160e 0x3e745fb8e93080e 0x10406a85190932) (w 0xa1c0128a4705de 0xe8a02bc0630016 0x1e4003817b0536 0xc4023829f000f))) (q (q (w 0x34a03cc2871efa 0x258c4c78bab0f52 0x159c242864d149e 0x29b40ca813117d2) (w 0x21dc196832b14ae 0x3a44389888b10f2 0x2b41438a470696 0x15c40c800b00f2)) (q (w 0xaa012c02500c6 0x21da02bc00b0096 0x32407d8c950076 0x38c11880f100ae) (w 0x354015403b8036 0x9400dc03b0036 0x93c32083fa804b 0x30742d58157143e)))) (q (q (q (w 0x226c80484a71046 0x2edc04b83eb1056 0x2c15780af0096 0xae012823107c2) (w 0xf6c2cd808b0031 0x226c56340198caa 0x25a401dc3eb0b56 0x103c182404b9196)) (q (w 0xab4111882b1136 0x6405681991c36 0x19041ed804b0b36 0x8c41f080530942) (w 0x8bc013806e8033 0x6446f89a3144a 0x6601282310056 0x153c0b24027805a))) (q (q (w 0xf6c191834b0212 0xbbc00582871aae 0x2fa400a853c8057 0x94015834b0212) (w 0x6440c80270032 0x295c43c8e7e802b 0x2edc04c855519d6 0x39c0058287148e)) (q (w 0x10420383a701aa 0x5401284990a32 0xa1c5238e908033 0x8c1f540278016) (w 0x9c389873110f2 0x2fa41a584a10aaa 0x2c1438a47005a 0x6c01280150032))))) (q (q (q (q (w 0x69408a825a802b 0xc441dc80611d2a 0x144c7c184e10616 0x6638780c70526) (w 0x6e137835b0c35 0x8e172878300f6 0xdc4a840258016 0x3c7c3c180890c9e)) (q (w 0x540058019004a 0xd9c00d402781fa 0x29cc00480b28037 0x307402f8749049e) (w 0x20c45278ab9108e 0x1c4c43c88771102 0x1e0c31383db017a 0x3c7c1f0800b05ee))) (q (q (w 0x289c00a8027004a 0x2600a8c9d002a 0x8e00580150045 0x1e0188047000d) (w 0x2b2012c4fb1909 0x92013c68100ea 0xae00a800b0032 0x5a003c287000d)) (q (w 0x252c4ac8f67019e 0x32145278f1f0c9e 0x29b40058549000e 0x21e452b819510ee) (w 0x1d200bcf1f0e26 0x5c39381310d02 0x29b400580190f06 0x289c78f871310f2)))) (q (q (q (w 0x2400a802b0046 0x8dc1998166802f 0x2452015ca3d10ae 0x122c6bc8e950732) (w 0x1c3c28c8287010e 0xd040b7402d818e 0x1784062810f1a36 0x69405684e50bde)) (q (w 0x3a5403a86e70dda 0xb46dc85811b96 0x2c14381cf041e 0x8c00484990a32) (w 0x1e0c063870f002a 0x945fa402d802a 0x1e0c0d680270e4e 0x5c011802d1e3e))) (q (q (w 0x5464e8009002a 0x1a004c015003e 0x1740554007853e 0x223c54882830066) (w 0x37c0c380ad0302 0x24001800b00b6 0x5e1a58054802b 0x8c421f83230145)) (q (w 0x3322011c00b050e 0x1c4c43c8a6d1786 0x16c06f80231e3e 0x2400180ad0016) (w 0x76c039402387b6 0xedc37b8dd907aa 0x92c6bc89410026 0x14ac74980f51e76)))))) (q (q (q (q (q (w 0xdb4400810b0082 0x66444482d91e3e 0x20438b8181002e 0x1aec1ed82b30046) (w 0x1d1c14380ad002a 0x24001805b01be 0x76c37340158016 0x35e431e8dc7010a)) (q (w 0x140c8843f0e06 0x31c38786bb050e 0x2ec37e8826802f 0x5c47c8635020e) (w 0x3a435d801f0216 0x391406583c30c82 0x21dc4188ab90e5e 0x494389859910f2))) (q (q (w 0xa1c00a80c901c6 0x24001805b01be 0x2400581b70016 0xd9c0028b528013) (w 0x277c003400b8e1e 0x1c19882870062 0x564768788800f 0x58200bc00901ed)) (q (w 0x345bc401f8012 0x2400b80c102be 0x2411880b08047 0x6ec0068ccc804b) (w 0xb600480170182 0x13c01080250729 0x96004818d005a 0xa24270849b1091)))) (q (q (q (w 0x291c2878ef11c2e 0xc638780c7000a 0x24012818d005a 0x2c1c57a8314805b) (w 0x2fdc02084070726 0x39c05840338932 0x92431440378012 0x1ab4180859f0136)) (q (w 0x16cc3f8889d0c5e 0x73464588890b6a 0x127c01b81df03d2 0xd1c193804f0bfe) (w 0x19c01280c1031a 0x2400b801f005a 0x96004804f072a 0xb633d81590281))) (q (q (w 0x94004801903c5 0x240038020806f 0x17fc0578050808f 0x12e0048067093e) (w 0x68c1bf83230549 0x99c3ca81710df2 0x228c58b803301f2 0x11f41c98af50dce)) (q (w 0x68410d807f05da 0x10428c825d019a 0xbbc073811717ee 0x57c0258499050e) (w 0x30400686430242 0x9401b80470376 0x125a006c009009e 0x5c00f85670ad2))))) (q (q (q (q (w 0x13c00683948067 0x134420400d8012 0x7c347843b090a 0x14ec31c4037802e) (w 0x210c44d88cd201e 0x37401b8e1b1056 0x129c560854f0b56 0xe48114037802e)) (q (w 0x88456288a10656 0xdc1a786af2016 0x3742a78ac10202 0x16ac2538163027a) (w 0x291c0048017003e 0xde00482870182 0xf04488802b02b1 0x137408c8213176a))) (q (q (w 0xe628780c71de2 0x82c79288570059 0x16041988dcb066e 0xa1c06380391b72) (w 0xdc1ca402d8e1e 0x34012804f0012 0x1e542c340378012 0x228c0b882671d0e)) (q (w 0x2c5c01780bb0dee 0x2f8c6098143158e 0x68403f825d0726 0x1047ce8519029a) (w 0xbbc073811717ee 0x8c0108025050e 0x19c2aa88850242 0x342d5804f006e)))) (q (q (q (w 0x1a8400b80090182 0x51c073836e805f 0x3d40508a8701fe 0x20c470887c51a22) (w 0x1a0434684f11916 0xcac196889d1136 0x24ec60e815d0646 0x9417b85ff005e)) (q (w 0x13c44281210932 0x19c2aa80230042 0xdc060800d0b56 0xe5400b801f0012) (w 0xe52006c009009e 0x2afc46681210462 0x58c2a78727111e 0xc0dd80df009e))) (q (q (w 0x8e00b8009001a 0x16c0c682031789 0x8c033815f0c0e 0x34001804f02c6) (w 0x3f6a012c009002e 0x2bc3258793043e 0x12843218025029a 0x211c1fc802300ce)) (q (w 0x22444498b6910ba 0x181c0dd8727111e 0x153c027800302be 0x7c00680df02c6) (w 0xd2011c0170012 0x8c02780b101b6 0x632006c009001a 0x8e00480c103f2))))))) (q (q (q (q (q (q (w 0x29b42198a4d0079 0x63419380231136 0x5c1188163001a 0x1940dd40238012) (w 0xc8c1018e470d02 0x8c00581530342 0x304006823101fa 0x2e00b800905de)) (q (w 0x72c13b854900ed 0xc45238ef10376 0x5c002800b037e 0x22463a400b8012) (w 0x2c060800d0b42 0x5c0c680fd02c6 0x6414b40238012 0x24011800b02d6))) (q (q (w 0x3400d82968033 0x24011800b02d6 0x1a0404181ba8047 0x166c011814d19ee) (w 0x58c07e80190a9e 0x2400580c1001a 0xb9403e4019802e 0x60a011c0190016)) (q (w 0x181444d868f0fde 0x2e6c63a86010c06 0x77c2d58b851aaa 0xc9c1a38023029a) (w 0x640df80c1031a 0x8e0048017003e 0x96004802b052d 0x6fc00686b30059)))) (q (q (q (w 0x1e22015c0230032 0x1214049804300d6 0x156c2ac827d09d6 0x6ec0e58131170a) (w 0x1143eb802b02be 0x29b442d8de11ece 0x355444e889b0ed6 0x940a681a105b6)) (q (w 0x640df802305ee 0x7c060800b02d6 0x1da005c009002e 0x3452a801983be) (w 0x153c00181cb0376 0x5c00580df02c6 0xa140ce40238012 0x8c00c80c70e1e))) (q (q (w 0x37c00681630a9e 0x2c00181cb0376 0x138200cc0170012 0x42c00280a711b2) (w 0xa435d80c70e1e 0x234287800d0016 0x3400c80290242 0x2f52002c0090016)) (q (w 0x80c09e862507ca 0x8c40c881210336 0x223c55f884f0a9e 0x58c5e18893108e) (w 0x158200cc0170012 0x188c054832d02ea 0x103420786fb0692 0x1dc038827d04f6))))) (q (q (q (q (w 0x1e5400c816b05b6 0x2f0c44488951002 0x16c0b1814d0a9e 0x72c0028287036e) (w 0x37c001815f0376 0x2400f80170016 0x3417180d0800b 0xfc0578a9c8017)) (q (w 0x58c2af80c10406 0x6600b800900ce 0x22244498a4f108e 0x58c010855f0262) (w 0x2406f800500ce 0xf5c4ee4023802e 0x6340be809d199a 0xd9c00d836104de))) (q (q (w 0x3541a2851905ca 0x6e0048017001a 0x6345f1809f18e9 0x37c060800700ea) (w 0x3406a85190932 0x10ca012c009002e 0x72c0c681df1a92 0xb600480170057)) (q (w 0x188c35580330c51 0x1e5410d8a8911da 0x3044258855149e 0xbe00480170342) (w 0x2406080150435 0x1e540de82be802b 0x5444e88a30ed6 0x76401984850f92)))) (q (q (q (w 0xbc31281d5033e 0x53403385670ad2 0x2400b801f0342 0x223c273815a805f) (w 0x304017813119ee 0x72c0af81a1029a 0x46a018c009002e 0x303c35586a90b6a)) (q (w 0xeb42608ad119ee 0x19c24f80c10062 0x72c0af81a1029a 0xc60048017003e) (w 0x66c0088f110129 0x46a48f668023 0x23b400a82fb090a 0x6840a680c11512))) (q (q (w 0x6004801f002e 0x1642778f67001d 0x444e889b14da 0xf5c009823f0022) (w 0xe9c1d6825f07b2 0x15a401784c30226 0x37c2e585490ace 0x340028067093e)) (q (w 0xb6c0a6816b0932 0xbea000c009002e 0x1aac35485b5043e 0x4c45688cf7111e) (w 0x72c0af8067093e 0x3e0048017003e 0x437e81490295 0xb4018800f0a92)))))) (q (q (q (q (q (w 0xb6c012815f0396 0x9c00d814d0342 0x126428c80d502d6 0x8c2e580c1001a) (w 0x14033849f01be 0x232000c0170012 0x2400081210016 0x1a404880488017)) (q (w 0xc02008c00d0d66 0x16cc07987ed0492 0x31d466681551112 0x443408d050c5e) (w 0x1c0c681df064e 0x30400686270caa 0x2400b814d01be 0x16405b84c88023))) (q (q (w 0x5444e889b16d2 0x127c27584850f66 0x2400f814d00ce 0x9f400a8c4e8027) (w 0x2da43ef8a4f0992 0x4c7b3888f1112 0x72c00785670ad2 0x127c060815f0376)) (q (w 0x5c0d0814d00ce 0x226c544400f8012 0x9a43f887ef038a 0x77c0a688990602) (w 0x5c004818d064e 0x16cc12480f28027 0x341463a8ccd02aa 0x4c0f886790d02)))) (q (q (q (w 0x440c6816b05b6 0x195430886b3000e 0x2c0a681a1001e 0x4090806d09f2) (w 0x19c0068627093e 0x8c06f80c1000a 0xa5a000c009002e 0x1afc010816b004e)) (q (w 0x24002800d0376 0x6c0604007802e 0x1400680af0052 0x72005c009000e) (w 0x3400c82e506ce 0x1dbc060400f800a 0x3c24c812904be 0x293c4238825074e))) (q (q (w 0x22244498b69157e 0x19c2aa8727111e 0x2400682c1000a 0x1c000800b002e) (w 0x6044f085ec8017 0x2400b806702c6 0x13e46a08cea801f 0x1c005812100da)) (q (w 0x1403380010aaa 0x2ba003c0170012 0xa84672400b800a 0x80c03b8071017e) (w 0x30455f88010016 0x3c4fd888f1112 0x840dd81cb0e4e 0x1554006862702c6))))) (q (q (w 0x53400280670002 0x5c004801f000e 0x48406a80268017 0x3040d084f905ce) (w 0x2c003800100ce 0x2400b8005001a 0xa427c8120801f 0x14033800d001e)) (q (w 0x302006c0090016 0x400280670076 0x7c0068007029a 0xaa006c009002e) (w 0x2c0068003036e 0x19c00084a1000e 0xb8009000a 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H3_R1_H2_R1_H2_R1_H3_R1.H3 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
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
  have Z261 := (m.upC 5 0 [13, 21] (by decide))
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
  have Z294 := (m.upC 6 0 [2, 38] (by decide))
  have Z295 := (m.upC 6 0 [14, 22] (by decide))
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z379 := (m.upC 8 0 [10, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z448 := (m.upC 9 1 [8, 11, 13] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z454 := (m.upC 9 1 [8, 13, 41] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z490 := (m.upC 10 0 [8, 26, 42] (by decide))
  have Z493 := (m.upC 10 0 [14, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z562 := (m.upC 11 1 [10, 3, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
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
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z701 := (m.upC 14 0 [12, 6, 46] (by decide))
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
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z766 := (m.upC 15 1 [14, 13, 11] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z772 := (m.upC 15 1 [14, 11, 47] (by decide))
  have Z778 := (m.upC 15 1 [13, 11, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z809 := (m.upC 16 0 [20, 24, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z834 := (m.upC 16 1 [18, 0, 48] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z903 := (m.upC 18 0 [19, 22, 26] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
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
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z955 := (m.upC 19 0 [18, 17, 51] (by decide))
  have Z958 := (m.upC 19 0 [18, 23, 51] (by decide))
  have Z964 := (m.upC 19 0 [17, 23, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z983 := (m.upC 19 1 [18, 23, 3] (by decide))
  have Z989 := (m.upC 19 1 [17, 23, 3] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1008 := (m.upC 20 0 [21, 22, 52] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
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
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1067 := (m.upC 21 0 [20, 5, 53] (by decide))
  have Z1071 := (m.upC 21 0 [23, 29, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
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
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1193 := (m.upC 23 1 [22, 21, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1202 := (m.upC 23 1 [21, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1216 := (m.sepC 24 (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1300 := (m.upC 25 1 [24, 29, 17] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1325 := (m.upC 26 0 [27, 24, 10] (by decide))
  have Z1328 := (m.upC 26 0 [27, 30, 10] (by decide))
  have Z1334 := (m.upC 26 0 [24, 30, 10] (by decide))
  have Z1336 := (m.upC 26 0 [24, 18, 10] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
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
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1393 := (m.upC 27 0 [31, 19, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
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
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
  have Z1462 := (m.upC 28 1 [29, 20, 12] (by decide))
  have Z1466 := (m.upC 28 1 [30, 24, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
  have Z1471 := (m.upC 28 1 [24, 20, 12] (by decide))
  have Z1476 := (m.lowC 28 1 [29, 30, 24, 20, 60] (by decide))
  have Z1477 := (m.lowC 28 1 [29, 30, 24, 12, 60] (by decide))
  have Z1478 := (m.lowC 28 1 [29, 30, 20, 12, 60] (by decide))
  have Z1479 := (m.lowC 28 1 [29, 24, 20, 12, 60] (by decide))
  have Z1480 := (m.lowC 28 1 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1485 := (m.upC 29 0 [28, 31, 61] (by decide))
  have Z1490 := (m.upC 29 0 [28, 21, 61] (by decide))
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
  have Z1531 := (m.lowC 29 1 [28, 31, 21, 13, 61] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1588 := (m.upC 31 0 [30, 29, 27] (by decide))
  have Z1590 := (m.upC 31 0 [30, 29, 15] (by decide))
  have Z1593 := (m.upC 31 0 [30, 27, 15] (by decide))
  have Z1599 := (m.upC 31 0 [29, 27, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1640 := (m.sepC 32 (by decide))
  have Z1644 := (m.upC 32 0 [33, 34, 0] (by decide))
  have Z1647 := (m.upC 32 0 [33, 36, 0] (by decide))
  have Z1650 := (m.upC 32 0 [33, 48, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1659 := (m.upC 32 0 [36, 48, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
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
  have Z1693 := (m.sepC 33 (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1715 := (m.lowC 33 0 [32, 35, 37, 41, 1] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1747 := (m.upC 34 0 [35, 32, 38] (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1751 := (m.upC 34 0 [35, 38, 42] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1757 := (m.upC 34 0 [32, 38, 42] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1801 := (m.upC 35 0 [34, 33, 43] (by decide))
  have Z1802 := (m.upC 35 0 [34, 33, 51] (by decide))
  have Z1804 := (m.upC 35 0 [34, 39, 43] (by decide))
  have Z1805 := (m.upC 35 0 [34, 39, 51] (by decide))
  have Z1811 := (m.upC 35 0 [33, 39, 51] (by decide))
  have Z1816 := (m.upC 35 0 [39, 43, 51] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1827 := (m.upC 35 1 [34, 33, 43] (by decide))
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
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2042 := (m.upC 39 1 [38, 35, 47] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2064 := (m.sepC 40 (by decide))
  have Z2067 := (m.upC 40 0 [41, 42, 56] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2076 := (m.upC 40 0 [42, 44, 56] (by decide))
  have Z2078 := (m.upC 40 0 [42, 32, 56] (by decide))
  have Z2080 := (m.upC 40 0 [42, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2096 := (m.upC 40 1 [41, 44, 56] (by decide))
  have Z2098 := (m.upC 40 1 [41, 32, 56] (by decide))
  have Z2100 := (m.upC 40 1 [41, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2112 := (m.lowC 40 1 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2128 := (m.upC 41 0 [43, 45, 33] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2155 := (m.upC 41 1 [43, 45, 57] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2160 := (m.upC 41 1 [45, 33, 57] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2162 := (m.upC 41 1 [45, 57, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2165 := (m.lowC 41 1 [40, 43, 45, 33, 9] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2169 := (m.lowC 41 1 [43, 45, 33, 57, 9] (by decide))
  have Z2177 := (m.upC 42 0 [43, 46, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2192 := (m.lowC 42 0 [43, 40, 46, 34, 10] (by decide))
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
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2303 := (m.upC 44 1 [45, 46, 40] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2307 := (m.upC 44 1 [45, 40, 36] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2315 := (m.upC 44 1 [46, 40, 12] (by decide))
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
  have Z2353 := (m.lowC 45 0 [44, 47, 37, 61, 13] (by decide))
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
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2379 := (m.lowC 45 1 [44, 47, 37, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2387 := (m.upC 46 0 [47, 42, 38] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2389 := (m.upC 46 0 [47, 42, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2393 := (m.upC 46 0 [44, 42, 38] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2410 := (m.upC 46 1 [47, 44, 38] (by decide))
  have Z2411 := (m.upC 46 1 [47, 44, 62] (by decide))
  have Z2412 := (m.upC 46 1 [47, 44, 14] (by decide))
  have Z2416 := (m.upC 46 1 [47, 38, 62] (by decide))
  have Z2418 := (m.upC 46 1 [47, 62, 14] (by decide))
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2430 := (m.lowC 46 1 [47, 44, 42, 38, 14] (by decide))
  have Z2433 := (m.lowC 46 1 [47, 42, 38, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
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
  have Z2462 := (m.upC 47 1 [46, 45, 43] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2467 := (m.upC 47 1 [46, 43, 63] (by decide))
  have Z2468 := (m.upC 47 1 [46, 43, 15] (by decide))
  have Z2469 := (m.upC 47 1 [46, 39, 63] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2473 := (m.upC 47 1 [45, 43, 63] (by decide))
  have Z2475 := (m.upC 47 1 [45, 39, 63] (by decide))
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
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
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
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2557 := (m.upC 49 0 [51, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2600 := (m.upC 50 0 [51, 54, 34] (by decide))
  have Z2606 := (m.upC 50 0 [48, 54, 34] (by decide))
  have Z2620 := (m.lowC 50 0 [48, 54, 58, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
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
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2706 := (m.upC 52 0 [53, 48, 36] (by decide))
  have Z2710 := (m.upC 52 0 [53, 36, 20] (by decide))
  have Z2712 := (m.upC 52 0 [54, 48, 36] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2725 := (m.lowC 52 0 [53, 48, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3090 := (m.upC 59 1 [57, 63, 43] (by decide))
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
  have Z3196 := (m.upC 61 1 [63, 57, 45] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3199 := (m.upC 61 1 [63, 53, 29] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3201 := (m.upC 61 1 [57, 53, 45] (by decide))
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
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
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
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3420 := (m.bitC 9 5 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3557 := (m.bitC 24 2 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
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
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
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
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3719 := (m.bitC 42 2 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3739 := (m.bitC 44 4 (by decide))
  have Z3742 := (m.bitC 45 0 (by decide))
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
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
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
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3896 := (m.pairC 1 0 2 1 (by decide))
  have Z3897 := (m.pairC 1 1 2 0 (by decide))
  have Z3898 := (m.pairC 1 1 2 1 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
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
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3939 := (m.pairC 2 0 7 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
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
  intro h32 h43 h50 h52 h58 h59 h61 h64 h76 h90 h107 h114 h120 h123 h125
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := posOk (f:=f) (i:=52) ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mpr h52)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u76 := posOk (f:=f) (i:=76) ((cell (p:=z) (x:=11) (s:=1) (by decide) (by decide)).mpr h76)
  have u90 := posOk (f:=f) (i:=90) ((cell (p:=z) (x:=25) (s:=1) (by decide) (by decide)).mpr h90)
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
  have u26 := (R u90 Z1269 90)
  have u96 := (R u32 Z1587 32)
  have u116 := (R u52 Z2647 52)
  have u56 := (R u120 Z2859 120)
  have u57 := Z2912
  have u121 := Z2913
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2457643 := ⟨⟨⟨⟨⟨⟨(R u1 Z9 1),Z3620,(R u1 Z9 1),(R u1 Z9 1)⟩,Z1031,(R Z1848 u116 116),(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨(R u71 Z313 71),Z3863,(R u71 Z313 71),(R u71 Z313 71)⟩,(R u57 Z1235 57),Z2005,Z2753⟩,⟨⟨(R Z602 u5 5),Z3962,(R Z602 u5 5),(R Z602 u5 5)⟩,(R Z1450 u61 61),(R u43 Z2231 43),(R u121 Z2944 121)⟩,⟨⟨(R Z789 u96 96),Z4087,(R Z789 u96 96),(R Z789 u96 96)⟩,(R (R u32 Z1612 32) u64 64),Z2366,Z3319⟩⟩,⟨⟨⟨Z35,Z3708,Z35,Z35⟩,(R u6 Z1073 6),Z1890,(R u52 (R u50 Z2553 50) 52)⟩,⟨⟨(R u1 Z385 1),Z3885,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u90 Z1312 90),(R u57 Z2070 57),Z2806⟩,⟨⟨(R u6 Z641 6),Z3986,(R u6 Z641 6),(R u6 Z641 6)⟩,(R Z1480 u125 125),Z2276,(R (R Z3103 u116 116) u123 123)⟩,⟨⟨(R Z866 u26 26),Z4121,(R Z866 u26 26),(R Z866 u26 26)⟩,(R u65 Z1684 65),(R u43 Z2388 43),Z3378⟩⟩,⟨⟨⟨(R u76 Z187 76),Z3758,(R u76 Z187 76),(R u76 Z187 76)⟩,(R u7 Z1113 7),(R u6 Z1925 6),(R u52 (R u50 Z2649 50) 52)⟩,⟨⟨(R u90 Z457 90),Z3916,(R u90 Z457 90),(R u90 Z457 90)⟩,(R Z1348 u59 59),Z2128,(R u120 Z2840 120)⟩,⟨⟨(R u70 Z677 70),Z4010,(R u70 Z677 70),(R u70 Z677 70)⟩,Z1534,(R Z2325 u125 125),(R Z3207 u125 125)⟩,⟨⟨Z931,Z4157,Z931,Z931⟩,(R Z1744 u114 114),Z2422,Z3443⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3823,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1155 71),(R u7 Z1968 7),(R Z2721 u61 61)⟩,⟨⟨(R u76 Z563 76),Z3938,(R u76 Z563 76),(R u76 Z563 76)⟩,(R (R Z1399 u12 12) u26 26),Z2167,(R u120 Z2905 120)⟩,⟨⟨(R u71 Z721 71),Z4063,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1576,Z2342,(R (R Z3260 u123 123) u125 125)⟩,⟨Z983,Z1799,Z2464,Z3559⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),Z3645,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1037,Z1852,(R u57 Z2502 57)⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3873,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,(R u121 (R u90 Z1251 90) 121),(R Z2034 u56 56),Z2761⟩,⟨⟨Z612,Z3968,Z612,Z612⟩,(R Z1454 u61 61),Z2240,(R u121 (R u90 Z2976 90) 121)⟩,⟨⟨(R u65 Z821 65),Z4104,(R u65 Z821 65),(R u65 Z821 65)⟩,(R u1 Z1647 1),Z2371,Z3327⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3716,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,(R u70 Z1086 70),(R Z1901 u69 69),(R u52 Z2600 52)⟩,⟨⟨(R u65 Z403 65),Z3897,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u90 Z1319 90),(R u57 (R u43 Z2078 43) 57),Z2820⟩,⟨⟨(R u6 Z648 6),Z3992,(R u6 Z648 6),(R u6 Z648 6)⟩,Z1490,(R Z2297 u61 61),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨(R Z894 u114 114),Z4135,(R Z894 u114 114),(R Z894 u114 114)⟩,(R u50 Z1696 50),(R u43 Z2393 43),Z3385⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3763,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u7 Z1126 7),(R u70 Z1941 70),(R u52 Z2656 52)⟩,⟨⟨(R u90 Z466 90),Z3922,(R u90 Z466 90),(R u90 Z466 90)⟩,Z1356,(R Z2141 u58 58),Z2845⟩,⟨⟨(R u7 Z688 7),Z4014,(R u7 Z688 7),(R u7 Z688 7)⟩,(R u32 Z1539 32),Z2329,Z3231⟩,⟨⟨Z939,Z4165,Z939,Z939⟩,(R u43 Z1751 43),(R Z2434 u107 107),Z3470⟩⟩,⟨⟨⟨(R u7 Z294 7),Z3833,(R u7 Z294 7),(R u7 Z294 7)⟩,(R u32 Z1168 32),(R u7 Z1976 7),Z2729⟩,⟨⟨(R u76 Z574 76),Z3942,(R u76 Z574 76),(R u76 Z574 76)⟩,(R u76 Z1409 76),(R (R u43 Z2191 43) u59 59),(R u120 Z2909 120)⟩,⟨⟨(R u71 Z729 71),Z4069,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1582 u96 96),Z2348,(R u120 Z3292 120)⟩,⟨(R Z1000 u116 116),Z1804,Z2472,Z3579⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3665,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1045,(R Z1874 u5 5),(R u121 Z2525 121)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3877,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,(R u121 Z1258 121),(R u120 Z2043 120),(R u120 Z2781 120)⟩,⟨⟨Z619,Z3974,Z619,Z619⟩,Z1462,Z2263,Z3052⟩,⟨⟨(R u65 Z832 65),Z4110,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1661,Z2379,Z3335⟩⟩,⟨⟨⟨Z88,Z3722,Z88,Z88⟩,(R u70 Z1095 70),(R u6 Z1912 6),Z2633⟩,⟨⟨(R u65 Z412 65),Z3902,(R u65 Z412 65),(R u65 Z412 65)⟩,Z1325,(R u121 Z2096 121),(R Z2829 u56 56)⟩,⟨⟨(R u70 Z661 70),Z3998,(R u70 Z661 70),(R u70 Z661 70)⟩,(R u90 Z1512 90),(R Z2302 u61 61),Z3196⟩,⟨⟨Z907,Z4141,Z907,Z907⟩,(R u50 Z1707 50),Z2398,Z3412⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3780,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u71 Z1139 71),(R u70 Z1949 70),(R u52 (R u50 Z2663 50) 52)⟩,⟨⟨(R Z495 u12 12),Z3928,(R Z495 u12 12),(R Z495 u12 12)⟩,(R Z1371 u123 123),Z2155,Z2850⟩,⟨⟨(R u7 Z697 7),Z4037,(R u7 Z697 7),(R u7 Z697 7)⟩,(R u32 Z1544 32),Z2333,(R (R Z3236 u59 59) u64 64)⟩,⟨Z950,(R u43 Z1763 43),Z2442,Z3517⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3840,(R u71 Z301 71),(R u71 Z301 71)⟩,(R u120 Z1196 120),(R u71 Z1991 71),Z2739⟩,⟨⟨(R u76 Z578 76),Z3950,(R u76 Z578 76),(R u76 Z578 76)⟩,(R u90 Z1416 90),(R (R u43 Z2195 43) u59 59),(R u57 Z2927 57)⟩,⟨⟨Z739,Z4075,Z739,Z739⟩,(R u32 Z1588 32),Z2357,(R u120 Z3298 120)⟩,⟨Z1004,Z1826,Z2482,Z3593⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3690,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1057,Z1883,(R u121 Z2532 121)⟩,⟨⟨(R u1 Z373 1),Z3881,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u90 Z1300 90),(R u120 Z2054 120),Z2788⟩,⟨⟨(R Z628 u69 69),Z3978,(R Z628 u69 69),(R Z628 u69 69)⟩,(R Z1476 u125 125),(R u76 Z2267 76),(R (R Z3099 u116 116) u123 123)⟩,⟨⟨Z840,Z4115,Z840,Z840⟩,(R u65 Z1676 65),(R u43 Z2383 43),Z3372⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3739,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u70 Z1102 70),(R u6 Z1920 6),(R Z2643 u116 116)⟩,⟨⟨(R u76 Z448 76),Z3910,(R u76 Z448 76),(R u76 Z448 76)⟩,(R Z1344 u59 59),(R u121 Z2109 121),(R u120 Z2836 120)⟩,⟨⟨(R u70 Z670 70),Z4004,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1517,Z2307,Z3201⟩,⟨⟨Z925,Z4146,Z925,Z925⟩,Z1721,Z2411,Z3422⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3801,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1148 71),Z1958,Z2704⟩,⟨⟨Z512,Z3934,Z512,Z512⟩,Z1375,Z2162,(R u120 Z2894 120)⟩,⟨⟨(R u7 Z704 7),Z4043,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1571,Z2337,Z3247⟩,⟨(R u52 Z964 52),Z1778,(R Z2459 u64 64),Z3531⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3859,(R u71 Z309 71),(R u71 Z309 71)⟩,(R u57 Z1229 57),(R u71 Z2000 71),(R Z2748 u125 125)⟩,⟨⟨Z590,Z3956,Z590,Z590⟩,Z1436,(R u43 Z2225 43),(R u121 Z2933 121)⟩,⟨⟨(R u76 Z766 76),Z4081,(R u76 Z766 76),(R u76 Z766 76)⟩,(R u32 Z1608 32),Z2361,(R u120 Z3307 120)⟩,⟨Z1019,Z1836,Z2486,Z3614⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z10 1),Z3623,(R u1 Z10 1),(R u1 Z10 1)⟩,Z1032,(R Z1849 u116 116),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3864,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,(R Z1237 u26 26),Z2011,(R u50 Z2758 50)⟩,⟨⟨Z607,Z3963,Z607,Z607⟩,(R Z1451 u61 61),Z2234,(R (R (R u121 Z2945 121) u123 123) u125 125)⟩,⟨⟨Z792,Z4088,Z792,Z792⟩,(R (R u32 Z1613 32) u64 64),Z2367,Z3320⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3710,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,(R u6 Z1074 6),Z1892,(R u52 (R u50 Z2557 50) 52)⟩,⟨⟨(R u65 Z396 65),Z3886,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u90 Z1316 90),(R u57 Z2072 57),Z2817⟩,⟨⟨(R u6 Z642 6),Z3987,(R u6 Z642 6),(R u6 Z642 6)⟩,Z1481,Z2283,Z3158⟩,⟨⟨(R u90 Z873 90),Z4122,(R u90 Z873 90),(R u90 Z873 90)⟩,(R u65 Z1685 65),(R u43 Z2389 43),Z3380⟩⟩,⟨⟨⟨Z190,Z3759,Z190,Z190⟩,(R u7 Z1120 7),(R u70 Z1935 70),(R u52 (R u50 Z2650 50) 52)⟩,⟨⟨(R u90 (R u76 Z459 76) 90),Z3917,(R u90 (R u76 Z459 76) 90),(R u90 (R u76 Z459 76) 90)⟩,Z1349,Z2135,(R u120 Z2841 120)⟩,⟨⟨(R u70 Z679 70),Z4011,(R u70 Z679 70),(R u70 Z679 70)⟩,(R u32 Z1535 32),(R Z2326 u125 125),(R Z3208 u125 125)⟩,⟨⟨Z933,Z4159,Z933,Z933⟩,Z1746,Z2424,Z3445⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3824,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1156 71),(R u7 Z1971 7),(R Z2722 u61 61)⟩,⟨⟨(R u76 Z569 76),Z3939,(R u76 Z569 76),(R u76 Z569 76)⟩,(R u90 Z1403 90),Z2168,(R u120 (R Z2906 u116 116) 120)⟩,⟨⟨(R u71 Z723 71),Z4065,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1578,Z2343,(R Z3262 u123 123)⟩,⟨Z989,Z1800,Z2467,Z3572⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3651,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z1039,Z1860,(R u57 Z2503 57)⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3874,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,(R u121 (R u90 Z1252 90) 121),Z2038,Z2762⟩,⟨⟨Z613,Z3969,Z613,Z613⟩,Z1456,Z2260,(R u121 Z2978 121)⟩,⟨⟨(R u65 Z824 65),Z4105,(R u65 Z824 65),(R u65 Z824 65)⟩,(R u1 Z1650 1),Z2372,Z3328⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3718,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R u70 Z1089 70),(R Z1904 u69 69),Z2606⟩,⟨⟨(R u65 Z405 65),Z3898,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u90 Z1320 90),(R u57 (R u43 Z2080 43) 57),Z2821⟩,⟨⟨(R u6 Z650 6),Z3993,(R u6 Z650 6),(R u6 Z650 6)⟩,(R u32 Z1496 32),(R Z2299 u61 61),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨Z898,Z4137,Z898,Z898⟩,Z1698,(R u43 Z2394 43),Z3386⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3775,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u7 Z1127 7),(R u70 Z1944 70),(R u52 Z2657 52)⟩,⟨⟨Z474,Z3923,Z474,Z474⟩,Z1360,(R Z2142 u58 58),Z2846⟩,⟨⟨(R u7 Z691 7),Z4033,(R u7 Z691 7),(R u7 Z691 7)⟩,(R u32 Z1540 32),Z2330,(R (R (R Z3232 u59 59) u61 61) u64 64)⟩,⟨⟨Z942,Z4166,Z942,Z942⟩,(R u43 Z1754 43),Z2435,Z3472⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3835,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u32 Z1174 32),(R u7 Z1977 7),Z2732⟩,⟨⟨(R u76 Z575 76),Z3945,(R u76 Z575 76),(R u76 Z575 76)⟩,Z1410,(R u43 Z2192 43),(R u120 (R Z2910 u116 116) 120)⟩,⟨⟨(R u71 Z730 71),Z4071,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1583 u96 96),Z2351,Z3293⟩,⟨(R Z1001 u116 116),(R u52 Z1805 52),Z2473,Z3581⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3666,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1048,(R Z1875 u5 5),(R u121 Z2528 121)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3878,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,(R u121 Z1260 121),(R u120 Z2045 120),(R u120 Z2782 120)⟩,⟨⟨Z622,Z3975,Z622,Z622⟩,Z1466,(R u76 Z2264 76),(R (R (R Z3075 u58 58) u59 59) u64 64)⟩,⟨⟨(R u65 Z834 65),Z4111,(R u65 Z834 65),(R u65 Z834 65)⟩,(R u65 Z1670 65),Z2380,Z3337⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3733,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u70 Z1097 70),(R u6 Z1914 6),Z2639⟩,⟨⟨Z417,Z3905,Z417,Z417⟩,Z1328,(R u121 Z2098 121),(R u120 Z2833 120)⟩,⟨⟨(R u70 Z664 70),Z3999,(R u70 Z664 70),(R u70 Z664 70)⟩,(R u90 Z1513 90),Z2303,Z3198⟩,⟨⟨Z913,Z4142,Z913,Z913⟩,(R u50 Z1710 50),(R u43 Z2399 43),Z3415⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3782,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u71 Z1142 71),(R u70 Z1950 70),(R u52 Z2667 52)⟩,⟨⟨(R u76 Z501 76),Z3929,(R u76 Z501 76),(R u76 Z501 76)⟩,(R Z1372 u123 123),Z2156,Z2858⟩,⟨⟨(R u7 Z700 7),Z4039,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1547,Z2334,(R (R Z3237 u59 59) u61 61)⟩,⟨Z951,Z1769,Z2448,Z3521⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3841,(R u71 Z302 71),(R u71 Z302 71)⟩,(R u120 Z1202 120),(R u71 Z1993 71),Z2742⟩,⟨⟨(R u76 Z579 76),Z3951,(R u76 Z579 76),(R u76 Z579 76)⟩,(R u90 (R u76 Z1417 76) 90),(R (R u43 Z2196 43) u59 59),(R u57 Z2928 57)⟩,⟨⟨(R u32 Z749 32),Z4076,(R u32 Z749 32),(R u32 Z749 32)⟩,(R u32 Z1590 32),Z2358,(R u120 Z3301 120)⟩,⟨Z1006,Z1827,Z2483,Z3596⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3691,(R u65 Z32 65),(R u65 Z32 65)⟩,(R u6 Z1060 6),Z1884,(R Z2537 u114 114)⟩,⟨⟨(R u1 Z376 1),Z3882,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u90 Z1306 90),Z2059,(R u120 Z2793 120)⟩,⟨⟨(R Z630 u69 69),Z3981,(R Z630 u69 69),(R Z630 u69 69)⟩,(R Z1477 u125 125),(R u76 Z2268 76),(R (R Z3100 u116 116) u123 123)⟩,⟨⟨Z845,Z4117,Z845,Z845⟩,(R u65 Z1679 65),Z2385,Z3373⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3742,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u70 Z1103 70),(R u6 Z1921 6),(R (R Z2644 u116 116) u123 123)⟩,⟨⟨(R u90 (R u76 Z450 76) 90),Z3911,(R u90 (R u76 Z450 76) 90),(R u90 (R u76 Z450 76) 90)⟩,(R Z1345 u59 59),(R Z2112 u107 107),(R u120 Z2837 120)⟩,⟨⟨(R u70 Z673 70),Z4005,(R u70 Z673 70),(R u70 Z673 70)⟩,(R u90 Z1525 90),Z2311,Z3204⟩,⟨⟨Z926,Z4153,Z926,Z926⟩,Z1724,Z2412,Z3427⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3803,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1150 71),(R u7 Z1962 7),Z2706⟩,⟨⟨(R Z526 u107 107),Z3935,(R Z526 u107 107),(R Z526 u107 107)⟩,(R u32 Z1380 32),Z2164,(R u120 Z2899 120)⟩,⟨⟨(R u71 Z714 71),Z4045,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1572,Z2339,Z3257⟩,⟨Z978,Z1784,(R Z2460 u64 64),Z3545⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3860,(R u71 Z310 71),(R u71 Z310 71)⟩,(R u57 Z1231 57),(R u71 Z2002 71),(R Z2750 u125 125)⟩,⟨⟨Z596,Z3957,Z596,Z596⟩,Z1440,(R u43 Z2226 43),(R u121 Z2934 121)⟩,⟨⟨Z769,Z4082,Z769,Z769⟩,(R (R u32 Z1609 32) u64 64),Z2362,(R Z3313 u96 96)⟩,⟨Z1022,Z1838,Z2487,Z3615⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z11 1),Z3625,(R u1 Z11 1),(R u1 Z11 1)⟩,Z1034,(R Z1850 u116 116),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z315,Z3866,Z315,Z315⟩,(R u121 (R u90 Z1246 90) 121),Z2016,(R u50 Z2759 50)⟩,⟨⟨Z609,Z3964,Z609,Z609⟩,(R Z1452 u61 61),Z2235,(R u121 Z2973 121)⟩,⟨⟨(R u1 Z804 1),Z4089,(R u1 Z804 1),(R u1 Z804 1)⟩,Z1640,Z2368,Z3321⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3712,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,(R u6 Z1077 6),Z1895,(R (R u50 Z2566 50) u58 58)⟩,⟨⟨(R u65 Z399 65),Z3895,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u90 Z1317 90),(R u57 Z2074 57),Z2818⟩,⟨⟨(R u6 Z644 6),Z3988,(R u6 Z644 6),(R u6 Z644 6)⟩,(R u32 Z1483 32),Z2285,Z3178⟩,⟨⟨(R u90 Z876 90),Z4132,(R u90 Z876 90),(R u90 Z876 90)⟩,Z1687,Z2390,Z3382⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3760,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u7 Z1122 7),(R u70 Z1938 70),(R u52 (R u50 Z2651 50) 52)⟩,⟨⟨(R u76 Z460 76),Z3918,(R u76 Z460 76),(R u76 Z460 76)⟩,Z1353,(R Z2138 u58 58),Z2843⟩,⟨⟨Z682,Z4012,Z682,Z682⟩,(R u32 Z1537 32),(R Z2327 u125 125),(R Z3209 u125 125)⟩,⟨⟨Z935,Z4160,Z935,Z935⟩,Z1747,(R Z2430 u107 107),Z3446⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3825,(R u7 Z286 7),(R u7 Z286 7)⟩,Z1158,(R u7 Z1973 7),(R Z2725 u61 61)⟩,⟨⟨(R u76 Z570 76),Z3940,(R u76 Z570 76),(R u76 Z570 76)⟩,(R u90 (R u76 Z1404 76) 90),Z2169,(R u120 (R Z2907 u116 116) 120)⟩,⟨⟨(R u71 Z726 71),Z4066,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1579,Z2345,(R (R Z3263 u123 123) u125 125)⟩,⟨Z998,Z1801,Z2468,Z3574⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z3661,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1041,Z1866,(R u57 Z2505 57)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3875,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,(R u121 Z1255 121),(R u120 Z2040 120),(R u50 Z2770 50)⟩,⟨⟨Z616,Z3970,Z616,Z616⟩,Z1457,Z2261,(R u121 (R u90 Z2979 90) 121)⟩,⟨⟨(R u65 Z828 65),Z4107,(R u65 Z828 65),(R u65 Z828 65)⟩,(R u1 Z1653 1),Z2374,Z3331⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3719,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R u70 Z1091 70),Z1905,(R Z2620 u59 59)⟩,⟨⟨(R u65 Z409 65),Z3900,(R u65 Z409 65),(R u65 Z409 65)⟩,(R u90 Z1321 90),(R u57 Z2081 57),Z2823⟩,⟨⟨(R u6 Z651 6),Z3994,(R u6 Z651 6),(R u6 Z651 6)⟩,(R u32 Z1497 32),(R Z2300 u61 61),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z900,Z4138,Z900,Z900⟩,(R u50 Z1701 50),(R u43 Z2395 43),Z3388⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3776,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,(R u7 Z1129 7),(R u70 Z1946 70),(R u52 (R u50 Z2661 50) 52)⟩,⟨⟨(R u43 Z490 43),Z3924,(R u43 Z490 43),(R u43 Z490 43)⟩,Z1365,(R Z2143 u58 58),Z2847⟩,⟨⟨(R u7 Z694 7),Z4034,(R u7 Z694 7),(R u7 Z694 7)⟩,(R u32 Z1541 32),Z2331,(R (R (R Z3233 u59 59) u61 61) u64 64)⟩,⟨⟨Z945,Z4167,Z945,Z945⟩,(R u43 Z1757 43),Z2436,Z3491⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3837,(R u7 Z296 7),(R u7 Z296 7)⟩,(R Z1186 u56 56),(R u7 Z1978 7),Z2733⟩,⟨⟨(R u76 Z576 76),Z3946,(R u76 Z576 76),(R u76 Z576 76)⟩,(R u76 Z1411 76),(R (R u43 Z2193 43) u59 59),(R u120 (R Z2911 u116 116) 120)⟩,⟨⟨(R u71 Z732 71),Z4072,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1584 u96 96),Z2353,(R u120 Z3295 120)⟩,⟨(R Z1002 u116 116),(R u52 Z1811 52),Z2475,Z3589⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3670,(R u65 Z26 65),(R u65 Z26 65)⟩,(R Z1051 u69 69),Z1880,(R u121 Z2529 121)⟩,⟨⟨Z368,Z3879,Z368,Z368⟩,(R u121 Z1261 121),(R u120 Z2049 120),(R u120 Z2783 120)⟩,⟨⟨Z625,Z3976,Z625,Z625⟩,Z1468,(R u76 Z2265 76),Z3090⟩,⟨⟨(R u65 Z835 65),Z4112,(R u65 Z835 65),(R u65 Z835 65)⟩,(R u65 Z1673 65),Z2381,Z3339⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3735,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u70 Z1099 70),(R u6 Z1915 6),(R (R Z2641 u116 116) u123 123)⟩,⟨⟨Z421,Z3906,Z421,Z421⟩,Z1334,(R u121 Z2100 121),(R u120 Z2834 120)⟩,⟨⟨(R u70 Z667 70),Z4000,(R u70 Z667 70),(R u70 Z667 70)⟩,(R u90 Z1514 90),Z2304,Z3199⟩,⟨⟨Z916,Z4144,Z916,Z916⟩,Z1715,(R u43 Z2401 43),Z3417⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3783,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u71 Z1144 71),(R u70 Z1951 70),Z2700⟩,⟨⟨(R u76 Z503 76),Z3930,(R u76 Z503 76),(R u76 Z503 76)⟩,(R Z1373 u123 123),Z2160,(R u120 Z2887 120)⟩,⟨⟨(R u7 Z701 7),Z4040,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1552,Z2335,Z3245⟩,⟨(R u52 Z955 52),Z1773,(R Z2456 u64 64),Z3522⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3854,(R u71 Z303 71),(R u71 Z303 71)⟩,(R Z1210 u96 96),(R u71 Z1997 71),Z2745⟩,⟨⟨Z580,Z3952,Z580,Z580⟩,(R u76 Z1421 76),Z2223,(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61)⟩,⟨⟨(R u32 Z755 32),Z4078,(R u32 Z755 32),(R u32 Z755 32)⟩,(R u32 Z1593 32),Z2359,Z3302⟩,⟨Z1008,Z1830,Z2484,Z3602⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3696,(R u65 Z33 65),(R u65 Z33 65)⟩,(R u6 Z1067 6),Z1886,(R u52 (R u50 Z2542 50) 52)⟩,⟨⟨(R u1 Z379 1),Z3883,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u90 Z1307 90),Z2064,(R u120 Z2794 120)⟩,⟨⟨(R u6 Z635 6),Z3982,(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1478 u125 125),(R u76 Z2269 76),(R Z3101 u123 123)⟩,⟨⟨(R u50 Z849 50),Z4118,(R u50 Z849 50),(R u50 Z849 50)⟩,(R u65 Z1681 65),Z2386,Z3375⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3746,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,Z1105,(R u6 Z1923 6),(R (R Z2645 u116 116) u123 123)⟩,⟨⟨(R u76 Z451 76),Z3912,(R u76 Z451 76),(R u76 Z451 76)⟩,(R Z1346 u59 59),Z2117,(R u120 Z2838 120)⟩,⟨⟨(R u70 Z674 70),Z4006,(R u70 Z674 70),(R u70 Z674 70)⟩,(R u90 Z1526 90),Z2315,(R Z3205 u125 125)⟩,⟨⟨Z928,Z4155,Z928,Z928⟩,Z1730,Z2416,Z3430⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3806,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1152 71),(R u7 Z1965 7),Z2710⟩,⟨⟨(R u76 Z557 76),Z3936,(R u76 Z557 76),(R u76 Z557 76)⟩,(R u32 Z1382 32),Z2165,(R u120 Z2900 120)⟩,⟨⟨(R u71 Z717 71),Z4046,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1573,Z2340,(R (R Z3258 u123 123) u125 125)⟩,⟨Z980,(R Z1794 u107 107),(R Z2461 u64 64),Z3546⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3861,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u57 Z1232 57),(R u71 Z2003 71),(R Z2751 u125 125)⟩,⟨⟨Z599,Z3958,Z599,Z599⟩,Z1445,(R u43 Z2228 43),(R u121 Z2942 121)⟩,⟨⟨(R u76 Z772 76),Z4084,(R u76 Z772 76),(R u76 Z772 76)⟩,(R (R u32 Z1610 32) u64 64),Z2363,Z3317⟩,⟨(R Z1025 u5 5),(R Z1846 u116 116),Z2488,Z3616⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z15 1),Z3635,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1035,(R Z1851 u116 116),(R u57 Z2499 57)⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3868,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,(R u121 (R u90 Z1249 90) 121),Z2022,(R u50 Z2760 50)⟩,⟨⟨Z610,Z3967,Z610,Z610⟩,(R Z1453 u61 61),Z2237,(R u121 Z2975 121)⟩,⟨⟨(R u1 Z809 1),Z4102,(R u1 Z809 1),(R u1 Z809 1)⟩,(R u1 Z1644 1),Z2369,Z3323⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3713,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1079,(R Z1900 u69 69),Z2594⟩,⟨⟨(R u65 Z402 65),Z3896,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u90 Z1318 90),(R u57 (R u43 Z2076 43) 57),Z2819⟩,⟨⟨(R u6 Z647 6),Z3991,(R u6 Z647 6),(R u6 Z647 6)⟩,(R u32 Z1485 32),Z2294,(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u90 Z882 90),Z4134,(R u90 Z882 90),(R u90 Z882 90)⟩,Z1693,Z2392,Z3384⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3762,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u7 Z1124 7),(R u70 Z1940 70),(R u52 Z2655 52)⟩,⟨⟨(R u90 (R u76 Z463 76) 90),Z3921,(R u90 (R u76 Z463 76) 90),(R u90 (R u76 Z463 76) 90)⟩,Z1354,(R Z2140 u58 58),Z2844⟩,⟨⟨Z686,Z4013,Z686,Z686⟩,(R u32 Z1538 32),(R Z2328 u125 125),Z3211⟩,⟨⟨Z937,Z4161,Z937,Z937⟩,(R u43 Z1748 43),(R Z2433 u107 107),Z3469⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3830,(R u7 Z287 7),(R u7 Z287 7)⟩,Z1163,(R u7 Z1974 7),(R Z2726 u61 61)⟩,⟨⟨(R u76 Z572 76),Z3941,(R u76 Z572 76),(R u76 Z572 76)⟩,(R u90 Z1405 90),(R u43 Z2177 43),(R u120 (R Z2908 u116 116) 120)⟩,⟨⟨(R u71 Z727 71),Z4068,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1581 u96 96),Z2346,Z3291⟩,⟨(R Z999 u116 116),(R u52 Z1802 52),Z2469,Z3575⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3663,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1043,Z1869,(R u57 Z2506 57)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3876,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,(R u121 Z1257 121),Z2042,(R u50 Z2771 50)⟩,⟨⟨Z618,Z3973,Z618,Z618⟩,Z1460,(R u76 Z2262 76),(R u121 (R u90 Z2982 90) 121)⟩,⟨⟨(R u65 Z830 65),Z4108,(R u65 Z830 65),(R u65 Z830 65)⟩,(R u1 Z1659 1),Z2377,Z3333⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3721,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R u70 Z1093 70),(R u6 Z1909 6),Z2632⟩,⟨⟨(R u65 Z411 65),Z3901,(R u65 Z411 65),(R u65 Z411 65)⟩,Z1322,(R u57 Z2083 57),Z2824⟩,⟨⟨(R u6 Z653 6),Z3997,(R u6 Z653 6),(R u6 Z653 6)⟩,(R Z1506 u26 26),(R Z2301 u61 61),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨Z903,Z4139,Z903,Z903⟩,Z1704,Z2396,Z3390⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3778,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1130 7),(R u70 Z1947 70),(R u52 (R u50 Z2662 50) 52)⟩,⟨⟨(R u43 Z493 43),Z3927,(R u43 Z493 43),(R u43 Z493 43)⟩,(R Z1370 u123 123),Z2154,Z2849⟩,⟨⟨(R u7 Z695 7),Z4036,(R u7 Z695 7),(R u7 Z695 7)⟩,(R u32 Z1543 32),Z2332,(R (R (R Z3234 u59 59) u61 61) u64 64)⟩,⟨Z947,(R u43 Z1760 43),Z2439,Z3498⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3839,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,(R u120 Z1193 120),(R u71 Z1988 71),Z2736⟩,⟨⟨(R u76 Z577 76),Z3949,(R u76 Z577 76),(R u76 Z577 76)⟩,(R u90 (R u76 Z1415 76) 90),(R (R u43 Z2194 43) u59 59),(R u57 Z2926 57)⟩,⟨⟨Z735,Z4074,Z735,Z735⟩,(R Z1585 u96 96),Z2356,Z3296⟩,⟨(R Z1003 u116 116),(R u52 Z1816 52),Z2477,Z3591⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3689,(R u65 Z27 65),(R u65 Z27 65)⟩,(R Z1053 u69 69),Z1881,(R u121 Z2531 121)⟩,⟨⟨(R u1 Z370 1),Z3880,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u90 Z1296 90),(R u120 Z2051 120),Z2787⟩,⟨⟨(R Z627 u69 69),Z3977,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1471,Z2266,Z3097⟩,⟨⟨(R u65 Z837 65),Z4114,(R u65 Z837 65),(R u65 Z837 65)⟩,(R u65 Z1675 65),Z2382,Z3341⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3737,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u70 Z1100 70),(R u6 Z1918 6),(R (R Z2642 u116 116) u123 123)⟩,⟨⟨(R (R Z442 u12 12) u26 26),Z3909,(R (R Z442 u12 12) u26 26),(R (R Z442 u12 12) u26 26)⟩,Z1336,(R u121 Z2107 121),(R u120 Z2835 120)⟩,⟨⟨(R u70 Z668 70),Z4003,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1516,Z2306,Z3200⟩,⟨⟨Z921,Z4145,Z921,Z921⟩,Z1720,Z2410,Z3420⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3789,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u71 Z1146 71),Z1952,Z2703⟩,⟨⟨(R u76 Z506 76),Z3933,(R u76 Z506 76),(R u76 Z506 76)⟩,(R Z1374 u123 123),Z2161,(R u120 Z2893 120)⟩,⟨⟨(R u7 Z703 7),Z4042,(R u7 Z703 7),(R u7 Z703 7)⟩,Z1553,Z2336,Z3246⟩,⟨(R u52 Z958 52),Z1775,(R Z2458 u64 64),Z3524⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3858,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1216,(R u71 Z1999 71),(R Z2747 u125 125)⟩,⟨⟨Z584,Z3955,Z584,Z584⟩,Z1428,(R u43 Z2224 43),(R u121 Z2932 121)⟩,⟨⟨(R Z761 u12 12),Z4079,(R Z761 u12 12),(R Z761 u12 12)⟩,(R u32 Z1599 32),Z2360,(R u120 Z3304 120)⟩,⟨Z1013,Z1832,Z2485,Z3613⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3707,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,(R u6 Z1071 6),Z1889,(R u50 Z2547 50)⟩,⟨⟨(R u1 Z382 1),Z3884,(R u1 Z382 1),(R u1 Z382 1)⟩,(R u90 Z1309 90),(R u57 (R u43 Z2067 43) 57),(R Z2804 u114 114)⟩,⟨⟨(R u6 Z638 6),Z3985,(R u6 Z638 6),(R u6 Z638 6)⟩,(R Z1479 u125 125),(R Z2270 u107 107),(R (R Z3102 u116 116) u123 123)⟩,⟨⟨(R u50 Z858 50),Z4120,(R u50 Z858 50),(R u50 Z858 50)⟩,(R u65 Z1682 65),(R u43 Z2387 43),Z3376⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3756,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,Z1110,(R u6 Z1924 6),(R Z2646 u123 123)⟩,⟨⟨Z454,Z3915,Z454,Z454⟩,(R Z1347 u59 59),Z2126,(R u120 Z2839 120)⟩,⟨⟨(R u70 Z676 70),Z4009,(R u70 Z676 70),(R u70 Z676 70)⟩,(R Z1531 u96 96),(R Z2323 u125 125),(R Z3206 u125 125)⟩,⟨⟨Z929,Z4156,Z929,Z929⟩,(R Z1742 u114 114),Z2418,Z3441⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3809,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1153 71),(R u7 Z1967 7),Z2712⟩,⟨⟨(R u76 Z562 76),Z3937,(R u76 Z562 76),(R u76 Z562 76)⟩,(R u32 Z1393 32),Z2166,(R u120 Z2901 120)⟩,⟨⟨(R u71 Z720 71),Z4047,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1575,Z2341,(R (R Z3259 u123 123) u125 125)⟩,⟨Z982,(R Z1798 u107 107),Z2462,Z3557⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3862,(R u71 Z312 71),(R u71 Z312 71)⟩,(R u57 Z1234 57),(R u71 Z2004 71),(R Z2752 u125 125)⟩,⟨⟨(R Z601 u5 5),Z3961,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1449,(R u43 Z2229 43),(R u121 Z2943 121)⟩,⟨⟨(R u76 Z778 76),Z4085,(R u76 Z778 76),(R u76 Z778 76)⟩,(R (R u32 Z1611 32) u64 64),Z2365,Z3318⟩,⟨(R Z1027 u5 5),Z1847,(R u57 (R u50 Z2490 50) 57),Z3619⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
