import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1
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
private def s1859804 : Store4 := (node (node (node (node (node (lf 548883) (lf 106115691405495) (lf 1720444884026638398) (lf 548883)) (node (lf 10537361557) (lf 15906513101) (lf 3514795) (lf 10537361557)) (node (lf 102816082649251) (lf 138553297944780) (lf 119859250413626) (lf 102816082649251)) (node (lf 35737953558569) (lf 139104127639757) (lf 35737953558569) (lf 35737953558569))) (node (node (lf 1695919) (lf 1581121) (lf 1157564759124410608) (lf 1695919)) (node (lf 14966841503) (lf 7583965263) (lf 3375485) (lf 14966841503)) (node (lf 15906349229) (lf 6376071249) (lf 2064508) (lf 15906349229)) (node (lf 136901614280857) (lf 16175194319) (lf 136901614280857) (lf 136901614280857))) (node (node (lf 99516071190675) (lf 14161600707) (lf 3162395) (lf 99516071190675)) (node (lf 1351717) (lf 14967005383) (lf 1245208) (lf 1351717)) (node (lf 132504104607919) (lf 16040648871) (lf 132504104607919) (lf 132504104607919)) (node (lf 1548349) (lf 13577312604388730732592) (lf 1548349) (lf 1548349))) (node (node (lf 1269787) (lf 12175328513094859710530) (lf 3522881) (lf 1269787)) (node (lf 11745419427) (lf 999920078253867210) (lf 128654940913716) (lf 11745419427)) (node (lf 103916265447573) (lf 131407546245291) (lf 103916265447573) (lf 103916265447573)) (node (lf 106115557138589) (lf 140754200363224) (lf 106115557138589) (lf 106115557138589)))) (node (node (node (lf 1597603) (lf 106115691372719) (lf 140754603065566) (lf 1597603)) (node (lf 12684894365) (lf 8707854109071898132676) (lf 3457381) (lf 12684894365)) (node (lf 1053937981860438178) (lf 1826911) (lf 138550948364346) (lf 1053937981860438178)) (node (lf 35737953542169) (lf 1135039063399416012) (lf 35737953542169) (lf 35737953542169))) (node (node (lf 10403094675) (lf 11806208975238511067168) (lf 3195139) (lf 10403094675)) (node (lf 2214830105) (lf 16107839692) (lf 3473789) (lf 2214830105)) (node (lf 12819243183) (lf 1585318752055590944) (lf 139652607492186) (lf 12819243183)) (node (lf 7084382990303170461848) (lf 16040943823) (lf 7084382990303170461848) (lf 7084382990303170461848))) (node (node (lf 98966516703378) (lf 8338874188302428700867) (lf 3195179) (lf 98966516703378)) (node (lf 95119098552483) (lf 118761350283414) (lf 138548666662936) (lf 95119098552483)) (node (lf 12282405043) (lf 130857454583974) (lf 12282405043) (lf 12282405043)) (node (lf 68723570860061) (lf 9445818464107209818288) (lf 68723570860061) (lf 68723570860061))) (node (node (lf 10404368998033204142098) (lf 129206509461699) (lf 3375445) (lf 10404368998033204142098)) (node (lf 89464347826477860678582308) (lf 999919527894007962) (lf 139650057355316) (lf 89464347826477860678582308)) (node (lf 846776247694688404) (lf 1062978719843958954) (lf 846776247694688404) (lf 846776247694688404)) (node (lf 139100905971885) (lf 2072701) (lf 139100905971885) (lf 139100905971885)))) (node (node (node (lf 147339658756124) (lf 105015911309487) (lf 141304359002361) (lf 147339658756124)) (node (lf 14832607389) (lf 13893198023) (lf 3342703) (lf 14832607389)) (node (lf 11879686315) (lf 8523604047) (lf 131954281152576) (lf 11879686315)) (node (lf 101717107974313) (lf 1957999) (lf 101717107974313) (lf 101717107974313))) (node (node (lf 14161207443) (lf 9445602264933595545776) (lf 3482023) (lf 14161207443)) (node (lf 105563922088092) (lf 14698569923) (lf 3383707) (lf 105563922088092)) (node (lf 16040452267) (lf 1859747) (lf 139653681234026) (lf 16040452267)) (node (lf 105015911276699) (lf 9372026984762365821102) (lf 105015911276699) (lf 105015911276699))) (node (node (lf 12282175639) (lf 1614018) (lf 3506485) (lf 12282175639)) (node (lf 94569275629730) (lf 729113) (lf 105564391079976) (lf 94569275629730)) (node (lf 12550856883) (lf 16712081641) (lf 12550856883) (lf 12550856883)) (node (lf 106115557187741) (lf 1728691) (lf 106115557187741) (lf 106115557187741))) (node (node (lf 120409073868947) (lf 1053955576194228418) (lf 3490133) (lf 120409073868947)) (node (lf 8560118005452542083208) (lf 6241869853) (lf 119858981978166) (lf 8560118005452542083208)) (node (lf 105015642742935) (lf 68727060930667) (lf 105015642742935) (lf 105015642742935)) (node (lf 9298023808193998979228) (lf 1711436585126035516) (lf 9298023808193998979228) (lf 9298023808193998979228)))) (node (node (node (lf 13691617436) (lf 140200551833759) (lf 141304358969537) (lf 13691617436)) (node (lf 12819095707) (lf 16040714439) (lf 3482023) (lf 12819095707)) (node (lf 11879686309) (lf 14967070879) (lf 1785946) (lf 11879686309)) (node (lf 136901614297257) (lf 13503584176538449985582) (lf 136901614297257) (lf 136901614297257))) (node (node (lf 1677893651) (lf 13356277955) (lf 3195149) (lf 1677893651)) (node (lf 11476983971) (lf 14564352199) (lf 98966247473176) (lf 11476983971)) (node (lf 1450033) (lf 195720318353444) (lf 139654620758136) (lf 1450033)) (node (lf 855787295844221082) (lf 62129856716849) (lf 855787295844221082) (lf 855787295844221082))) (node (node (lf 819742003801809042) (lf 1630403) (lf 3522875) (lf 819742003801809042)) (node (lf 100616656707747) (lf 122610379350171) (lf 100067638165556) (lf 100616656707747)) (node (lf 12550824083) (lf 136355549880488) (lf 12550824083) (lf 12550824083)) (node (lf 139100906021045) (lf 1040439) (lf 139100906021045) (lf 139100906021045))) (node (node (lf 4093878299) (lf 14832738507) (lf 3375457) (lf 4093878299)) (node (lf 10994520702001000833058) (lf 8389369885) (lf 138550679928886) (lf 10994520702001000833058)) (node (lf 855784546461073558) (lf 68727060930637) (lf 855784546461073558) (lf 855784546461073558)) (node (lf 35738356211759) (lf 140754468700348) (lf 35738356211759) (lf 35738356211759))))) (node (node (node (node (lf 141841429446674) (lf 106115691405487) (lf 141304358887647) (lf 141841429446674)) (node (lf 12684861595) (lf 14832738501) (lf 3539297) (lf 12684861595)) (node (lf 129205167055019) (lf 121510666272924) (lf 128655343566906) (lf 129205167055019)) (node (lf 35737953558553) (lf 139104127639725) (lf 35737953558553) (lf 35737953558553))) (node (node (lf 13825851550) (lf 11806208975238779568176) (lf 1157564759124410560) (lf 13825851550)) (node (lf 2214846489) (lf 7583965261) (lf 3391869) (lf 2214846489)) (node (lf 3288719403) (lf 6376005665) (lf 2080894) (lf 3288719403)) (node (lf 136902151184553) (lf 16175194287) (lf 136902151184553) (lf 136902151184553))) (node (node (lf 99516339626131) (lf 15235342531) (lf 3277083) (lf 99516339626131)) (node (lf 2751766563) (lf 14966907031) (lf 119856968712216) (lf 2751766563)) (node (lf 864788446912544936) (lf 130857454813382) (lf 864788446912544936) (lf 864788446912544936)) (node (lf 35738222026805) (lf 141303419314353) (lf 35738222026805) (lf 35738222026805))) (node (node (lf 50031738724379) (lf 120410416455883) (lf 3547567) (lf 50031738724379)) (node (lf 12282290339) (lf 999920078253867162) (lf 131953475846196) (lf 12282290339)) (node (lf 846777897163571364) (lf 130307900334251) (lf 846777897163571364) (lf 846777897163571364)) (node (lf 139101174472885) (lf 140754200363192) (lf 139101174472885) (lf 139101174472885)))) (node (node (node (lf 13020446866) (lf 106115691372703) (lf 140754603065534) (lf 13020446866)) (node (lf 14832378013) (lf 1695823) (lf 3391851) (lf 14832378013)) (node (lf 3288703019) (lf 6376087631) (lf 139650460008506) (lf 3288703019)) (node (lf 31339638497305) (lf 1135039063399415980) (lf 31339638497305) (lf 31339638497305))) (node (node (lf 12013707411) (lf 11806208974138999439392) (lf 3219847) (lf 12013707411)) (node (lf 4362346525) (lf 1794259) (lf 3506557) (lf 4362346525)) (node (lf 16040468655) (lf 1585317652275527712) (lf 131957099724906) (lf 16040468655)) (node (lf 1414164371881812010) (lf 16040943791) (lf 1414164371881812010) (lf 1414164371881812010))) (node (node (lf 98966516727957) (lf 1613893) (lf 3391797) (lf 98966516727957)) (node (lf 99517145063587) (lf 122060287819926) (lf 139648178307096) (lf 99517145063587)) (node (lf 12550840499) (lf 130857051930790) (lf 12550840499) (lf 12550840499)) (node (lf 68723839311925) (lf 9445818464106941382832) (lf 68723839311925) (lf 68723839311925))) (node (node (lf 102815008792731) (lf 129207314800843) (lf 3391829) (lf 102815008792731)) (node (lf 128104447402121) (lf 1810525) (lf 102266795671606) (lf 128104447402121)) (node (lf 846777897163456660) (lf 1071985919098699946) (lf 846777897163456660) (lf 846777897163456660)) (node (lf 139100905971869) (lf 208915598770268) (lf 139100905971869) (lf 139100905971869)))) (node (node (node (lf 1417373) (lf 140200551866543) (lf 141304359002353) (lf 1417373)) (node (lf 10805829787) (lf 14966972619) (lf 3375473) (lf 10805829787)) (node (lf 11611234469) (lf 8523603999) (lf 136352327729216) (lf 11611234469)) (node (lf 101717107974297) (lf 69826572574827) (lf 101717107974297) (lf 101717107974297))) (node (node (lf 12013756563) (lf 9445602264933595545760) (lf 3547567) (lf 12013756563)) (node (lf 2885984291) (lf 14698569875) (lf 3408255) (lf 2885984291)) (node (lf 12819226791) (lf 15772442819) (lf 138554572243056) (lf 12819226791)) (node (lf 105015911211163) (lf 1974385) (lf 105015911211163) (lf 105015911211163))) (node (node (lf 10671546515) (lf 13691822274) (lf 3522869) (lf 10671546515)) (node (lf 98967590576290) (lf 16711884953) (lf 1376296) (lf 98967590576290)) (node (lf 12282388643) (lf 16175145129) (lf 12282388643) (lf 12282388643)) (node (lf 139101174472891) (lf 15168323762) (lf 139101174472891) (lf 139101174472891))) (node (node (lf 837756402579759250) (lf 1053962173398212802) (lf 3539285) (lf 837756402579759250)) (node (lf 8560118009301034123400) (lf 8389369947) (lf 128655075131446) (lf 8560118009301034123400)) (node (lf 855785096552530086) (lf 8389501035) (lf 855785096552530086) (lf 855785096552530086)) (node (lf 1564735) (lf 139104127525053) (lf 1564735) (lf 1564735)))) (node (node (node (lf 148439304618014) (lf 7084410014100092207262) (lf 141304224751857) (lf 148439304618014)) (node (lf 14966579355) (lf 16040845519) (lf 3449251) (lf 14966579355)) (node (lf 15906250925) (lf 140202699612319) (lf 1917034) (lf 15906250925)) (node (lf 136901614297241) (lf 16175194347) (lf 136901614297241) (lf 136901614297241))) (node (node (lf 1946329107) (lf 13624713411) (lf 3211535) (lf 1946329107)) (node (lf 12013854883) (lf 14967054535) (lf 100065759117336) (lf 12013854883)) (node (lf 62126769446959) (lf 15638225095) (lf 139654889193596) (lf 62126769446959)) (node (lf 855787295844155546) (lf 13577312605488510992464) (lf 855787295844155546) (lf 855787295844155546))) (node (node (lf 119309428007061) (lf 1695943) (lf 3408193) (lf 119309428007061)) (node (lf 11342766243) (lf 121510733439131) (lf 102266661453876) (lf 11342766243)) (node (lf 1387141674337476644) (lf 1925227) (lf 1387141674337476644) (lf 1387141674337476644)) (node (lf 139100906021037) (lf 141303956185305) (lf 139100906021037) (lf 139100906021037))) (node (node (lf 4093911069) (lf 15906480331) (lf 3408225) (lf 4093911069)) (node (lf 102816082665643) (lf 8389369933) (lf 139650191573046) (lf 102816082665643)) (node (lf 1515577) (lf 139104396091627) (lf 1515577) (lf 1515577)) (node (lf 35738356211743) (lf 139104060407996) (lf 35738356211743) (lf 35738356211743))))) (node (node (node (node (lf 1335443) (lf 106115691405471) (lf 141304358887615) (lf 1335443)) (node (lf 14832345243) (lf 15906480325) (lf 3391845) (lf 14832345243)) (node (lf 129205167022243) (lf 138553297944732) (lf 131953878499386) (lf 129205167022243)) (node (lf 31339772715033) (lf 139104396091597) (lf 31339772715033) (lf 31339772715033))) (node (node (lf 1812111379) (lf 11806208975238779568160) (lf 1157564759124345024) (lf 1812111379)) (node (lf 4362346527) (lf 14027440332) (lf 3416479) (lf 4362346527)) (node (lf 11879702699) (lf 1585318752055656528) (lf 131956025983066) (lf 11879702699)) (node (lf 136902151184537) (lf 140203907735759) (lf 136902151184537) (lf 136902151184537))) (node (node (lf 99516339658901) (lf 14161633475) (lf 3490077) (lf 99516339658901)) (node (lf 3020234789) (lf 122060287918278) (lf 128653061865496) (lf 3020234789)) (node (lf 1080961229026328744) (lf 130857454813350) (lf 1080961229026328744) (lf 1080961229026328744)) (node (lf 68723839311931) (lf 9445818464107210014896) (lf 68723839311931) (lf 68723839311931))) (node (node (lf 50031738707987) (lf 120410282221763) (lf 3162443) (lf 50031738707987)) (node (lf 12282355879) (lf 999920078253801626) (lf 136351522422836) (lf 12282355879)) (node (lf 846777897163571348) (lf 1071986469458690250) (lf 846777897163571348) (lf 846777897163571348)) (node (lf 139101174472877) (lf 140754200232120) (lf 139101174472877) (lf 139101174472877)))) (node (node (node (lf 1245321) (lf 140200686117039) (lf 140754602934462) (lf 1245321)) (node (lf 12684861589) (lf 5436465227) (lf 3457387) (lf 12684861589)) (node (lf 3020251173) (lf 8523604059) (lf 1572928) (lf 3020251173)) (node (lf 35737953443865) (lf 1080994218401956012) (lf 35737953443865) (lf 35737953443865))) (node (node (lf 14161191059) (lf 141300197744829) (lf 3350935) (lf 14161191059)) (node (lf 4362346521) (lf 1728707) (lf 3539325) (lf 4362346521)) (node (lf 11745452199) (lf 1925347) (lf 136355146301546) (lf 11745452199)) (node (lf 1414164371881811994) (lf 17114718415) (lf 1414164371881811994) (lf 1414164371881811994))) (node (node (lf 1237015) (lf 565315) (lf 3424565) (lf 1237015)) (node (lf 99517413499043) (lf 122059885166742) (lf 98967321215016) (lf 99517413499043)) (node (lf 12148170915) (lf 1908841) (lf 12148170915) (lf 12148170915)) (node (lf 68723839311901) (lf 1859795) (lf 68723839311901) (lf 68723839311901))) (node (node (lf 120409073885339) (lf 129207314768067) (lf 3424597) (lf 120409073885339)) (node (lf 128105521225897) (lf 761947) (lf 105565330604086) (lf 128105521225897)) (node (lf 1499191) (lf 1941613) (lf 1499191) (lf 1499191)) (node (lf 7084401006900703232156) (lf 208915598770236) (lf 7084401006900703232156) (lf 7084401006900703232156)))) (node (node (node (lf 1679517) (lf 140200551866527) (lf 141304359002305) (lf 1679517)) (node (lf 12819112095) (lf 16040714443) (lf 3408241) (lf 12819112095)) (node (lf 12684992683) (lf 14967070927) (lf 138551351017536) (lf 12684992683)) (node (lf 136901614297269) (lf 62129856929839) (lf 136901614297269) (lf 136901614297269))) (node (node (lf 7748434236364146507923) (lf 9445602264933595480224) (lf 3383707) (lf 7748434236364146507923)) (node (lf 11476967587) (lf 186923151458372) (lf 3441023) (lf 11476967587)) (node (lf 16040452263) (lf 15772442787) (lf 139654083887216) (lf 16040452263)) (node (lf 102816351084699) (lf 62129856946257) (lf 102816351084699) (lf 102816351084699))) (node (node (lf 12282159251) (lf 1671365) (lf 3408183) (lf 12282159251)) (node (lf 98967590600869) (lf 1558297154291458122) (lf 136350717116456) (lf 98967590600869)) (node (lf 12282388627) (lf 16712016041) (lf 12282388627) (lf 12282388627)) (node (lf 103916399665325) (lf 1040505) (lf 103916399665325) (lf 103916399665325))) (node (node (lf 981871590655615122) (lf 1679437) (lf 3359067) (lf 981871590655615122)) (node (lf 1400875) (lf 761933) (lf 131953610063926) (lf 1400875)) (node (lf 855785096552530070) (lf 7315742797) (lf 855785096552530070) (lf 855785096552530070)) (node (lf 35738356244535) (lf 140754468831452) (lf 35738356244535) (lf 35738356244535)))) (node (node (node (lf 1433759) (lf 9371810785588751483038) (lf 141304224751809) (lf 1433759)) (node (lf 12819095703) (lf 8781650092566125297862) (lf 3187075) (lf 12819095703)) (node (lf 12684992677) (lf 17114587343) (lf 1966192) (lf 12684992677)) (node (lf 136902151184565) (lf 132507192090831) (lf 136902151184565) (lf 136902151184565))) (node (node (lf 1946361877) (lf 15235326147) (lf 3260687) (lf 1946361877)) (node (lf 15235113123) (lf 14967054487) (lf 102264782405656) (lf 15235113123)) (node (lf 62126769446957) (lf 15638225063) (lf 62126769446957) (lf 62126769446957)) (node (lf 846779546229620890) (lf 13577312605488510992432) (lf 846779546229620890) (lf 846779546229620890))) (node (node (lf 7969822186296669536392) (lf 1663051) (lf 3473729) (lf 7969822186296669536392)) (node (lf 11745435815) (lf 121510733373595) (lf 105565196386356) (lf 11745435815)) (node (lf 1387141674337476628) (lf 1630363545496281162) (lf 1387141674337476628) (lf 1387141674337476628)) (node (lf 139100906021021) (lf 141303956185273) (lf 139100906021021) (lf 139100906021021))) (node (node (lf 85837127663781805736280084) (lf 14027432133) (lf 3440993) (lf 85837127663781805736280084)) (node (lf 102815948431523) (lf 139103053766861) (lf 105565599039546) (lf 102815948431523)) (node (lf 35737953558581) (lf 132507057873101) (lf 35737953558581) (lf 35737953558581)) (node (lf 69823216705583) (lf 2089087) (lf 69823216705583) (lf 69823216705583))))) (node (node (node (node (lf 1597587) (lf 140200686117051) (lf 141304358756543) (lf 1597587)) (node (lf 10805813397) (lf 15906611405) (lf 3424613) (lf 10805813397)) (node (lf 837765199746654370) (lf 138553297830044) (lf 136351925076026) (lf 837765199746654370)) (node (lf 35737953542185) (lf 139104396091565) (lf 35737953542185) (lf 35737953542185))) (node (node (lf 10134659219) (lf 11806208975238779502624) (lf 3162371) (lf 10134659219)) (node (lf 35736342732825) (lf 16107839694) (lf 3441021) (lf 35736342732825)) (node (lf 11879702695) (lf 1585318752055656480) (lf 138553095848026) (lf 11879702695)) (node (lf 136901614182553) (lf 17114718443) (lf 136901614182553) (lf 136901614182553))) (node (node (lf 85772108734610) (lf 15235375299) (lf 3424553) (lf 85772108734610)) (node (lf 3557105701) (lf 122060287918230) (lf 131951596797976) (lf 3557105701)) (node (lf 1080969475564880044) (lf 127558517047462) (lf 1080969475564880044) (lf 1080969475564880044)) (node (lf 68723570860085) (lf 8892402629997261095088) (lf 68723570860085) (lf 68723570860085))) (node (node (lf 10404224882845128286226) (lf 120410416439491) (lf 3195211) (lf 10404224882845128286226)) (node (lf 819750800968704162) (lf 990912328639266970) (lf 138550545711156) (lf 819750800968704162)) (node (lf 828761849185206420) (lf 1071986469458690218) (lf 828761849185206420) (lf 828761849185206420)) (node (lf 139101174472861) (lf 136904768684216) (lf 139101174472861) (lf 139101174472861)))) (node (node (node (lf 1376393) (lf 140200686117023) (lf 140203706269886) (lf 1376393)) (node (lf 14832345237) (lf 14966989007) (lf 3285391) (lf 14832345237)) (node (lf 7315365933) (lf 6376087583) (lf 128655746220096) (lf 7315365933)) (node (lf 106115288719541) (lf 1135039063399170220) (lf 106115288719541) (lf 106115288719541))) (node (node (lf 10403111059) (lf 7121298999747529801888) (lf 3449251) (lf 10403111059)) (node (lf 88521290514584) (lf 1728659) (lf 3359103) (lf 88521290514584)) (node (lf 12819226795) (lf 1859779) (lf 138554169589866) (lf 12819226795)) (node (lf 103916399648923) (lf 17114718383) (lf 103916399648923) (lf 103916399648923))) (node (node (lf 10671562903) (lf 630853) (lf 3473717) (lf 10671562903)) (node (lf 99517413531813) (lf 1777753) (lf 100066832859176) (lf 99517413531813)) (node (lf 12148170899) (lf 7584161833) (lf 12148170899) (lf 12148170899)) (node (lf 106115557187757) (lf 1859763) (lf 106115557187757) (lf 106115557187757))) (node (node (lf 120409073901723) (lf 981897982156300482) (lf 3473749) (lf 120409073901723)) (node (lf 8560081976655523119240) (lf 8389369947) (lf 1490998) (lf 8560081976655523119240)) (node (lf 11437260579666835849238) (lf 7584194667) (lf 11437260579666835849238) (lf 11437260579666835849238)) (node (lf 9298023808194401632412) (lf 208915598639164) (lf 9298023808194401632412) (lf 9298023808194401632412)))) (node (node (node (lf 1679533) (lf 140200551833775) (lf 141304358969585) (lf 1679533)) (node (lf 10671579287) (lf 14966972615) (lf 3457393) (lf 10671579287)) (node (lf 15906218155) (lf 17114587355) (lf 139650862661696) (lf 15906218155)) (node (lf 136902151184567) (lf 69826572574767) (lf 136902151184567) (lf 136902151184567))) (node (node (lf 1220629) (lf 9445602263833815416992) (lf 3178765) (lf 1220629)) (node (lf 15235063971) (lf 186923151458324) (lf 92369177608216) (lf 15235063971)) (node (lf 16040583343) (lf 195720318353476) (lf 138555109113976) (lf 16040583343)) (node (lf 855787295844221098) (lf 62129856913457) (lf 855787295844221098) (lf 855787295844221098))) (node (node (lf 12282224791) (lf 13893165251) (lf 3359035) (lf 12282224791)) (node (lf 1368103) (lf 1558297154291458074) (lf 139649252048936) (lf 1368103)) (node (lf 12550824099) (lf 136905372803241) (lf 12550824099) (lf 12550824099)) (node (lf 103916399665309) (lf 991287) (lf 103916399665309) (lf 103916399665309))) (node (node (lf 1946378261) (lf 13758980293) (lf 3391835) (lf 1946378261)) (node (lf 58827831894059) (lf 1024093) (lf 136351656640566) (lf 58827831894059)) (node (lf 828762948696850582) (lf 8389533805) (lf 828762948696850582) (lf 828762948696850582)) (node (lf 69823350956091) (lf 140754468831420) (lf 69823350956091) (lf 69823350956091)))) (node (node (node (lf 1695903) (lf 9371810785588483047582) (lf 141303956250817) (lf 1695903)) (node (lf 14966579351) (lf 1712209) (lf 3219847) (lf 14966579351)) (node (lf 15906218149) (lf 17114587295) (lf 2031736) (lf 15906218149)) (node (lf 136901614280873) (lf 17114734831) (lf 136901614280873) (lf 136901614280873))) (node (node (lf 3556974613) (lf 13624729795) (lf 3326223) (lf 3556974613)) (node (lf 8338730055520019054755) (lf 14564253847) (lf 105563317338136) (lf 8338730055520019054755)) (node (lf 62126769446953) (lf 16040927431) (lf 62126769446953) (lf 62126769446953)) (node (lf 855786745484361882) (lf 13577312605488510795824) (lf 855786745484361882) (lf 855786745484361882))) (node (node (lf 7969822190145161576584) (lf 12175256455500821782594) (lf 3506497) (lf 7969822190145161576584)) (node (lf 12282306727) (lf 122610245001371) (lf 1474612) (lf 12282306727)) (node (lf 1387139475112755220) (lf 1630363545496281130) (lf 1387139475112755220) (lf 1387139475112755220)) (node (lf 106115557138605) (lf 141303956054201) (lf 106115557138605) (lf 106115557138605))) (node (node (lf 10805813403) (lf 14832771277) (lf 3490145) (lf 10805813403)) (node (lf 129205167038635) (lf 139103053766813) (lf 1523770) (lf 129205167038635)) (node (lf 31339772813337) (lf 132507057873069) (lf 31339772813337) (lf 31339772813337)) (node (lf 69823216705567) (lf 8523604031) (lf 69823216705567) (lf 69823216705567))))))
set_option maxRecDepth 65536 in
private def p1859804 : Prog := (q (q (q (q (q (q (q (q (q (w 0xd1a29ec0510591 0x10bc253453f81b6 0x6a2a0c3eb085f 0x99c12445438876) (w 0xddc0e583ec8a8b 0xe0c1c080188a8f 0x109c24e84368703 0xda21c1c0030022)) (q (w 0x10e2213c33304da 0x10ae21d80110856 0xdac090827b0031 0xbf400c443986ce) (w 0x152619683d28877 0xb8a218c4310911 0xc7c207454b80e2 0x104c204454d842a))) (q (q (w 0x3ec0dd454f874a 0x154613d83f481f7 0x10222a9c27b05cd 0x4dc0114555882e) (w 0x15661b9835c8aaf 0x156e06d8355068d 0xdaa2aec36f06bd 0xa64011455f820a)) (q (w 0xa642ab4561875e 0x3e609180f88aaf 0x56a2a8c2790aa1 0x6540bb4563838e) (w 0x107c1f145658292 0x10d422b4567833a 0x115e0cb83e2886b 0xb322b4c2ef07dd)))) (q (q (q (w 0x12c4257456b862e 0x113e218844e8adb 0x11aa2b7c19f07cd 0x12042284571894a) (w 0x15ce0af847108a3 0x11be244849908dd 0x12260a4819102ed 0x114a2bac1e50031)) (q (w 0x9b417444538866 0x15e618c82cc8aef 0x15ee0a4818f02e9 0x128a2bec19d07c5) (w 0xe7c20544a3894a 0xd540d183e28aff 0xc5413582e88b03 0x16160e283ee8b07))) (q (q (w 0x161e0a4819502e9 0x5d22c4c3ad0811 0x52c0dc458b82a2 0x110624e84408b1b) (w 0x12122c7c3870031 0x12942254485894a 0x6541f2444b88b6 0x164e1a883e08b23)) (q (w 0x12222cac1330045 0xc742c4448981be 0x162e100858a8b2f 0x11322ccc42f08d9) (w 0xe142c7459b885e 0x1676099821c8b1f 0x6fa223c49b088d 0x6541f3459f80e2))))) (q (q (q (q (w 0x11ac252847a8b43 0x168e0e381ac88d7 0x10b600d842d087d 0xf9221fc39f0811) (w 0xb4c1f345a58342 0x16a606f81768b4f 0xd0a2d5c32d0685 0x3640bb45ad8742)) (q (w 0x16be0f1816481b3 0x79421dc2ff0875 0xfe20f2c3f507ee 0xd3c26945b183ce) (w 0x96c2d645b38a3a 0xe8c07083448b5b 0x79e0f385748b6b 0x94a2bac0df01e5))) (q (q (w 0x1192129c23b04ee 0x62c0af4277893a 0x10020afc03f018e 0xaac2c1446583ee) (w 0xcdc2a08486893b 0x160e0e583ee8a83 0xada2dbc37307d5 0x10dc00845b9807e)) (q (w 0x10de0e182248023 0x16ee05281fb0451 0x10a2215c42b0035 0x106c1f14429893e) (w 0x93c19b45bd86a2 0xbdc1f5437586ea 0x6540a481628b7f 0x10be21784868b83)))) (q (q (q (w 0xfd2219c43308c1 0x9c417444618826 0x171613882e08b87 0xf8a2e3c0e30695) (w 0xacc03945c9833e 0x173609f83bc8b97 0xd922e7c1c107dd 0xb4c2d245d1865a)) (q (w 0x174e0cd805e8b4b 0x124e25784b10925 0xba2257c1c707dd 0xf441368427036a) (w 0x17561b78338836b 0x170e00380710b85 0x11fa2ebc37107d5 0x104c21f447f8902))) (q (q (w 0x11c4228815c8827 0x114624c8496887f 0xbc0dc445d88ba 0xce019807288e3) (w 0xf4a243c49b090d 0x126c236449782a2 0xfac2cc82b488db 0xf0609f83c08bb3)) (q (w 0x9c22edc4110811 0x91617182e5048a 0x153a2eec09d0599 0x16541a4454f863a) (w 0xc7c2f0c2bb0bbf 0x104c2c983510816 0x104e2a78417073e 0xa921abc3570b91)))))) (q (q (q (q (q (w 0x71428742818502 0x23402345038a06 0xf822a7c16702c6 0x5c0f645e3882e) (w 0x1ec19345e5802a 0x129c23e82f907de 0x54009838c80f7 0x179e071817885f3)) (q (w 0x5ca2f4c34f0b99 0x5c1c545eb81be 0x20c21c43898712 0x12521c5c1bf036e) (w 0xef41f685ed8946 0x24c03f80ae8bdf 0x17c615583d28127 0xfaa238c15908e1))) (q (q (w 0x2d406945f385de 0x17de0e983f68beb 0x422001c4290005 0xdfc00c4429822e) (w 0x26c0dc437d86fa 0x17e603f823286ff 0x1132245c4a50915 0x1264246444d8936)) (q (w 0xcb41d48364891b 0x96c1a5449984d6 0x17ee00b81f08937 0x8922fec091060e) (w 0x3e22ffc0ad0312 0x10742fb40f98216 0x17d608985f48217 0x16d22adc3310ab5)))) (q (q (q (w 0x54c2f345b58662 0x170e15985c28bcf 0x6a2afc3350abd 0x111403e401b887a) (w 0x118c22c407d8902 0x11162588474887b 0x112222cc4a508ed 0x127c2334449893e)) (q (w 0x6e247801a88c7 0x119e056818d0455 0x11d61b2811706d5 0x2a23bc26d0491) (w 0x88a240c15302aa 0x56a247c1f50302 0x34224fc187018e 0x12960b38165023a))) (q (q (w 0xe3a258c0c70ac5 0x1ca2b1c36508ea 0x166c1f645f7802a 0x18061bb83ea8b37) (w 0x12ea301c05502e9 0x12da302c18d0302 0x181630284cf0306 0xf4a303c32f0685)) (q (w 0x14aa304c335029a 0x13aa295c37706e6 0x26c039460b87b2 0xcdc1b985308c1b) (w 0x183e1ec84ba8a63 0x13ea308c0e10695 0xdcc279461387ae 0xa8c150842a8c2b))))) (q (q (q (q (w 0xe2e082838a8547 0x88e0fa81c50445 0xb2600582430591 0xc7430bc31f0045) (w 0x127e0e1849e8c33 0x93e17a824f0569 0xf8a17ac19b07c9 0x7f4215461b86a2)) (q (w 0x24418141fd83fe 0x14340cb84ee83ff 0x5d602881748c3b 0x16e230fc051058d) (w 0xfc2b9862185a2 0x188e16983e48ae7 0xfda312c39b0685 0x112c0ae46278702))) (q (q (w 0x17fe01f85ff0897 0x16c2311c1a50c45 0x96c01145b185fe 0x18ae18a80228c53) (w 0x18b61558629059a 0xada17ac2d305e9 0x70c2ff443f887e 0x16c41c081e48bff)) (q (w 0x41e05c81068b63 0x18be255847f064d 0x18c60e280ad0449 0x9741b2463383ee) (w 0x26e04d82e68c6b 0xf4a031c06305ad 0x18a31bc153066a 0x5541e9406385e2)))) (q (q (q (w 0x26c17046398566 0x14416985d28137 0x17fe0c485fe8ba7 0x18ee0c680ad0451) (w 0xf9a31ec18d0c65 0x121c19c463f86a2 0xd3c06385d48c83 0x7b609081ec8bab)) (q (w 0x3c221ec43d0959 0x2a321c0df0332 0x191e19786458662 0x188a324c09700b1) (w 0xeb4207464b8832 0xbcc21f464d863a 0x6540b9464f838e 0x189619686248ca3))) (q (q (w 0x29e0e680a70455 0x7362f484850929 0x10a2242c0c70c81 0x17a62c681bd025e) (w 0x194e0dc8115037d 0x6232ac2ed0c41 0x86a32bc1e903d6 0x106420646598132)) (q (w 0x11ac193465b840e 0x123a235c0ad0b72 0x129c1f6448f827e 0x5762cd815c8b73) (w 0xf9616981a707c9 0xe961d2831d0811 0x5122cdc10306cd 0xfc327412b8256))))))) (q (q (q (q (q (q (w 0xbee17d83ea8c9f 0xf9a32ec0e70695 0x7d421b465f86aa 0x4240de443782fa) (w 0x198e09b821e8cc3 0xada332c2f7095d 0xbdc1f742f385e6 0x19a6251845a8ccf)) (q (w 0x19ae170829b06c9 0x1032321c3550c85 0x128c2e7466d8612 0x8bc1e184208b9f) (w 0x15c0bc422f8466 0x19be1d3840a8787 0x166e19683ab0b35 0x30e06280c30705))) (q (q (w 0x5940b4819f01a1 0x19c604280748707 0x1ca057c08b015d 0x2140dd46738106) (w 0x4f421546758122 0x10ae20c8580827b 0x19de1d7820d0815 0x83c2064415882a)) (q (w 0x19e6011831f041f 0xfe233dc0dd0689 0x163a33ec38103d6 0x19fe1fc83f503ba) (w 0x2a340c3550add 0x1242341c15702b2 0x75c00c442d885a 0xdbc1ae41d583aa)))) (q (q (q (w 0x7640a581b683af 0x1a1603882e68923 0x15022ecc3710bb1 0x16c025454186ee) (w 0x1a1e1b9833880b7 0xc9a344c0710379 0x9b4170468b8146 0x1a3e0e283ec8d1b)) (q (w 0x4f22a5c2b30a95 0xbb4193413d8276 0x19460a486508d23 0x1a4e01b81c102c9) (w 0xf8a1ccc42d0731 0x81c205442d86aa 0x72c24285b8840f 0x15ae155856a890b))) (q (q (w 0x3422dcc1d907f5 0x2ec0734695816a 0x1a5e0e383ec8177 0x57234cc1c5091d) (w 0x64c0bb469b838e 0xfe234ec14900a2 0xbc324469f83a6 0x41e09681068c93)) (q (w 0xb22308c3310c21 0x5418242c9879a 0x20400c43018602 0x180e0aa8602860b) (w 0x155a350c1350045 0x4a407946a3813a 0xdb41b2852a81e7 0x7c604681f08d4b))))) (q (q (q (q (w 0xc1a235c2d108d5 0xba417080850506 0x7d431846a784a6 0x12e426d86a98306) (w 0x1ca355c4dd09b2 0xddc28246ad805e 0x1ac600983068d5f 0xba4170808500e5)) (q (w 0x1ad604e821a8d67 0x1f235bc27904e1 0xec03181c90646 0xc07c825f00ca) (w 0xa8c2a1844908c6 0x2cc08682a10246 0xce41dd83bd049a 0x12ac1b9854106ea))) (q (q (w 0x111422884a7090e 0x12342ae85590942 0xe17b85b70952 0x155201dc0db01e1) (w 0x27401a4063873e 0x14e029800a80cb 0x86403ec2170045 0x3c6071800a8167)) (q (w 0x103a07cc0970d59 0x1540bc410d875e 0x7261aa83448247 0x97e148823f04dd) (w 0x1292191c67d07e9 0x142b28195004e 0x4d4073437582aa 0xdfe050837e8777)))) (q (q (q (w 0xd12224c08501f1 0x118e0bb83470d46 0x10242cb80a100f9 0x19a4347407d8816) (w 0x48408f816a8a83 0x157608f81688a87 0x19c233ec65707ee 0x19c60de81b70132)) (q (w 0x7760ee81db0031 0x73e0e881cf0031 0x7460de809900e9 0x195a351c3af0815) (w 0xfe41fa8385870a 0x18ee09f863a8d5b 0x12c235cc4a30ad1 0x77c00c44b1889e))) (q (q (w 0xdec08441df83c2 0x6e40928157028a 0x46c00c80850cea 0x24c0dd4125850e) (w 0x22c0d28019022e 0x107409282350462 0x49c0a24093850e 0x7861ea8522824b)) (q (w 0xdee30c82ad0599 0xdea35dc32f07a5 0xebc01146bd84ae 0x85c0b946bf875a) (w 0x4c06846c181ca 0x11a2a7c54f008e 0x1ae422d46c3811e 0x8a22dc1c50c62)))))) (q (q (q (q (q (w 0x126a318c409075a 0x38c1988023075a 0x17be09f85ee8937 0x6460a481910bd5) (w 0xdec16682af0015 0x86400e85e70682 0x8a35cc31f00ae 0x2a362c3a10746)) (q (w 0x3c2363c2af055a 0x3c60bb82af055a 0x1b2602a82af0599 0x2a365c0550c8d) (w 0x8040dc405580aa 0x39410481228d9b 0x9641a546cf82aa 0x82c10486288da3))) (q (q (w 0x82e0e582248413 0x2a112c2190785 0x1afc32383c38da2 0x1afa112c2250246) (w 0x96400546bf80ae 0x1af635e80228da3 0xf4a05ec0bd0851 0x86401146d38662)) (q (w 0x10f621e81ac8dab 0x103234bc1c70d2e 0xd2a36bc5970166 0x2c19786bd02e2) (w 0x864202849b0c52 0xdec005449b842e 0x43435f85e70da2 0x48a1bdc49b081e)))) (q (q (q (w 0x1b240aa840f0682 0x85c10c86288683 0x1b5a1a0c6c90682 0x185a1a0c34106f6) (w 0x1f41a0831d075e 0x8c072812280fb 0xb0c308437b82aa 0x5e60728179044a)) (q (w 0x5e41e781530785 0xc7c18e837b01ca 0x1f420384030c2e 0x7841a0807d863a) (w 0x17541b781cc82f3 0x5e41eb84ee839b 0x78617b84f882f3 0x8a112c13301cd))) (q (q (w 0xb14163825b009e 0xf5e1d3840e863b 0xfda01dc0cb0075 0x1a32065c1e9070e) (w 0x25c0df43878562 0xf5429b449b813a 0xc5417043d58a76 0x1af60cf81628d1b)) (q (w 0x12236bc1790a71 0x12602e805f010e 0xb92039c08100e5 0x94236cc0a10132) (w 0x4bc1b346db8012 0xdbc29946dd826e 0x85401146df8a5e 0x2fa371c2130dc3))))) (q (q (q (q (w 0xf6427b41018202 0x1b9636b817909ef 0x13ba29cc6130a71 0x14ac36f461387b2) (w 0x14c421785468dbf 0x10be27485350a2e 0x942298c1570da5 0x5c0f746e78472)) (q (w 0x1c2fb46e9802a 0xfb22fbc25104aa 0xacc00543ed8a56 0x17dc17346eb8562) (w 0x1bac00e82530bef 0x1ce01480728ddb 0xb9a376c6db0dd9 0x1bac34646ef8556))) (q (q (w 0x1a3612986d90046 0x1a322d7c1490b5d 0xd2a346c6db0dda 0x1c4005823d0dce) (w 0x4dc09986eb05ce 0x1a3634682530db6 0x94c17082b104a1 0x19761aa865c8db7)) (q (w 0x94c36c862b0db5 0x9f415242538d1a 0x1394295869684fb 0x14ae0a48166854b) (w 0x86a346c23b0015 0xa9428346978042 0xb141698648854b 0xacc3424649859a)))) (q (q (q (w 0x2c15982e28d0b 0x7540b446d98132 0xa0e14182548db7 0x4dc1a5425384a6) (w 0x28431586e78266 0x1bb620e86228c57 0x71e0e381c509b9 0x5a20c9c1930a55)) (q (w 0x2a378c08f0122 0xf4c30486f3829e 0x1b6e0a586da8c13 0xf4a37ac1570015) (w 0x3fc1b446f78d06 0x1bee24b86e48df3 0x198610881510cc1 0x140a37ec1330695))) (q (q (w 0x13e237fc3ef0b6e 0x394316470187b2 0x141425784e28c5b 0x2fe06480be895f) (w 0xda61b2813106d1 0x100c01186110015 0x14440fa84f48c23 0x17e604185f88e07)) (q (w 0x19aa382c1cb09f9 0x3b411a466b84d6 0xaac2bc40ed845e 0x1c1e017800a8af3) (w 0x1c2627f81f70a19 0xdc428285850a21 0xdc61f783eb0a06 0x71c26d858309f9)))))))) (q (q (q (q (q (q (q (w 0x26c01941c787de 0x11a019c3d105ce 0x13f60b481630342 0x14ac1e980b70949) (w 0x5ca385c149032a 0x404011417381ca 0x1c361c984f48203 0x8a387c105037d)) (q (w 0x55c198810101c2 0xa5c14d834a81c3 0x1c460ac83d28203 0x8a387c1570e1d) (w 0xac404d866b06d2 0x19ae1ec84f286d3 0xa3e147829b0791 0xf261e481270695))) (q (q (w 0x50e0118143051d 0x94411e82b10df5 0x10be0c8842e851f 0xd2a147c317051d) (w 0x42437dc12d0262 0xa960fb82a48e27 0x63c19b84b109c9 0x14b426a84f706e6)) (q (w 0x1b5c0bc85070a6e 0x8bc0bd834d06a6 0xe8c13e83c8845f 0xd4c21181430042) (w 0x1fc11780130472 0xb9c00386730c1a 0x8ec04d823d06d2 0x94c128828f0562)))) (q (q (q (w 0x108407641438496 0x4ac092834a81db 0x8e40768421046a 0x1fc0098673047a) (w 0x14e203fc0070c1a 0x64415240ed885e 0x5e437285070a26 0xf541a6835901da)) (q (w 0x94c0a1807f0496 0x8f41b480610136 0x8ec15882e7051e 0xfea03fc31704a2) (w 0x1fc173809b0ce6 0x8ec1588007051e 0x8ec15882e104a2 0x16fa03fc35104a2))) (q (q (w 0xf6421884f90952 0x148c36f8497066e 0x8f4158824b069a 0x8ec03f823d06d2) (w 0xec203fc31704a2 0xc6401140ed8536 0x17da095c315024b 0x8ec158812b003a)) (q (w 0x19ca03fc07f04a2 0xb9c04d83d3035e 0x1fc170412b87f6 0xac411d823d0256) (w 0x6fa03fc251000e 0x1fa0a1c15701fa 0x76c07d407f8506 0x64620e81e481f7))))) (q (q (q (q (w 0x1a320d7c1cf0375 0xba40a1865302b2 0xf4416d86528287 0x8c03782e883cb) (w 0x4bc084422f8562 0x1ac211ac58d037a 0x99c0114239802e 0x8f610880228477)) (q (w 0x94e135839d06c9 0xba40488279060d 0x9f6038854b0372 0x10ea141c1590d11) (w 0x99c17441db83b6 0x9c434242678362 0xa9617b8520851f 0x17ba16dc1510d99))) (q (q (w 0x44c34a4337838a 0xd66199847686a7 0x9f21b4c65707f5 0x55c1c5439d82b2) (w 0x40c011438b866a 0x9f424e81bf0632 0xf26155807102b2 0x56413e80650045)) (q (w 0x13fc2c2850c80cb 0xb842e582e484fb 0x6e609781b885cb 0x5921eac1570379) (w 0x2a043c0870112 0xac41ac408980e2 0x108618b840886b3 0x9f629082a504f9)))) (q (q (q (w 0x94a152c2f70dfd 0x9e4174425386fa 0xe76159839c8847 0xb92217c2150016) (w 0x1442172c015050e 0xfbc3578377038a 0x27402f447787d6 0x4540f744b1812a)) (q (w 0x9ac2b141158872 0xa54124800a83df 0x188425d42998532 0x20c00c44d589b2) (w 0x7c34b411d823a 0x131605684c489cb 0x10f227bc29504e1 0x10f60e2868f03ea))) (q (q (w 0xba2283c1f50bfd 0xe3a224c2e10892 0xac0234513850e 0xe161c283f88057) (w 0x106c065843b0d59 0x142e305850a8197 0x47c2a1802b02c5 0x14b620e85b08057)) (q (w 0x2060148081008d 0x5940b386e90239 0x10cc354411d8102 0x5fc25f4537895a) (w 0x1394207417d82fa 0x5f40c184b882ff 0x150e20c83e28a73 0x158e2c286690c65)))))) (q (q (q (q (q (w 0x143426f85ff0981 0x294193458d8e12 0x63e0c785ae814b 0x171a110c2210a71) (w 0x28436c45398662 0x16c6197862a8b5f 0x19f22e3c14b0bd1 0xfcc04945cb802e)) (q (w 0x8d60a582348127 0x97a032c07100c9 0x4bc1b586dd04f6 0xc7c2ca834b0046) (w 0xcb433785970812 0x48a12fc3a70842 0x9642d8412382aa 0x24e049810a87e7))) (q (q (w 0xa061e582810789 0x18ba1e2c0d70ca1 0xe1423043cb815a 0x9b4082800a870b) (w 0x9c400481088843 0x6f404780650842 0x9e42fe8239060e 0x7403782e305d2)) (q (w 0x194c0f880348843 0x144a0f8c15906fe 0x9b4117437f8472 0xfd40ed83f688c3) (w 0x2a6054832683b7 0xef61de845d0455 0x117618d82150819 0x4ee0fc813b0451)))) (q (q (q (w 0x6ea0fcc6530211 0xc6c217422985ba 0xe3c2898552885f 0x16c6380853a8aa7) (w 0xd5a237c46f056d 0x8a437c4357882e 0x17a62ca81768453 0x154a06cc05101b1)) (q (w 0x47c06a45538242 0xfec13281dc8bdf 0x734267412b8256 0x136427984ed09ea) (w 0xa7417e82a8899f 0x1adc171429d85c2 0x4240dd42a985d2 0x13d62c684fe89e7))) (q (q (w 0x169a2c6c1a10b4d 0xb4426045f7834e 0xaac32482e88c17 0x19fc17f858e8c1b) (w 0x18320edc41b03b6 0x6f2121c2470486 0x17a40ba41b98372 0x1a7a123c0510336)) (q (w 0x6ba049c41d0126 0x2c117810904f2 0x163e00f801d00de 0xd40dc808d00b5) (w 0x16e0ac80710046 0x17a600a8013071d 0x1082257c601095d 0x7c2304601803e))))) (q (q (q (q (w 0x1c3c0054461803a 0x1836230806f073a 0x1bd22cfc1590b3d 0xd0a310c1b90506) (w 0xd0a315c2950522 0x6d2317c3470d42 0x3fc11441b58702 0x77421d82ff0702)) (q (w 0xec432e40ff85fa 0x92416e80fb0453 0xb7621d81e501fe 0xec2319c54b0c8d) (w 0x4d61a38343026a 0x1836306859b0045 0xa6412b823b0539 0xf4c0ab81590d06))) (q (q (w 0xbf421d825503ca 0x19220f2c021003e 0xf4c24b81570da2 0x152c17186470533) (w 0xb7409a429d8556 0x1a0c14c86d10286 0x125c2f885c302ae 0x10ec17e82ab01fe)) (q (w 0x50e2e1864681ff 0x3fe17e80ff065a 0xb34238864703c9 0xbf40ee80ff04b6) (w 0x19d207fc29d0556 0x92413c83070e26 0x79611c800b0da2 0x7960f2815707a5)))) (q (q (q (w 0x1a9c14e837f0c1a 0xaac07f839d0c8e 0xa6424c81e48533 0xe741bf86a70c8e) (w 0x3fe155829d01fe 0x16020f2c41d0d3d 0x24e0498299883a 0x151214ec14b07a5)) (q (w 0x17f40dd42dd84ae 0xac4084806f053a 0xd0c00583a30d42 0x76c11c8351068e) (w 0x1b4375857688e3 0xe74306837d0016 0x18bc11f800a86fb 0x151617082e300de))) (q (q (w 0x49c143827f078d 0xe8c0368345060e 0x11c411f822f05d2 0xdf400582b10a8a) (w 0x1b60ed839d06a2 0x8c0a083a30501 0xac42a282390b1e 0xe741a8837d0016)) (q (w 0x14c4036841f03b6 0xe7415586470b5a 0x1b607f835103b6 0xba40da823f0269) (w 0xf4c2a281b105fe 0x1c4207fc00b0562 0x6d400541278566 0x8fc37382288283))))))) (q (q (q (q (q (q (w 0xba417f81410016 0xf4c24b81b105c6 0x2a07fc12701fe 0x3fe09380ff0562) (w 0xec20a0c70d099d 0x55c2f84137826e 0x3fe03680ff0363 0xcb431982fd0285)) (q (w 0x6e403240ff81fe 0xc1c005808f02b2 0xba42fe827904da 0xd120a1c29d05c6) (w 0x6d631785950aae 0x118400582b30285 0x8fc341414380de 0x1bc14e860105d2))) (q (q (w 0x6d40a181350dd6 0x2a0a1c0ff00da 0xc1c36e808f00ca 0xb8c13c826d06fe) (w 0x19607f806d05d2 0x2c1c3837f084d 0x1b403280710366 0x8a2032c2ab01fe)) (q (w 0x9c4330823f0dfa 0xb8c13c82390bfa 0x19409b80ff05d2 0x50e14e806d0286) (w 0x1bc03885950785 0x19403681370286 0x80c01140658dd6 0x1b40328143840a)))) (q (q (q (w 0x6ce14e842080cb 0x8a60da82050556 0x1b4032815701fe 0x3842f7859a845f) (w 0x55c14e81b30046 0xd5403280ff0556 0x8e42e2427f845e 0x6cc07080d5002e)) (q (w 0xaac0ab8009053a 0x8bc1aa806504fe 0x196036814301fe 0x1c406ac4230b85) (w 0xf3419686470c66 0x99c005406580ca 0x194375812707a6 0x3f40de40e180da))) (q (q (w 0x55c17e843b03ba 0xa54148853881fb 0x3860d880e081ff 0x50e13583a90abd) (w 0x10a408586c9043d 0x7c03681dd0506 0x152c13c832d0042 0x2c03882e90522)) (q (w 0x3841e68331065e 0x244141410b80ca 0x8e4048c3070212 0xba413c810b0213) (w 0xcb400580710a96 0x3841e6832f0662 0x15e2032c0650042 0xba40ac800b047e))))) (q (q (q (q (w 0x81404e806f0366 0x76c0368351036a 0x95c04440e180ca 0xe84315834305d2) (w 0x1941a886eb01c2 0x38600a85fa8113 0x8a2085c5fd048a 0x1940ed815706a2)) (q (w 0xd442d6808900da 0x3542a5406d80ca 0x98c048408980e2 0x22417482390042) (w 0xcb432380710a96 0x76c03683cd0662 0xaac298406580ca 0x14741c9851a80db))) (q (q (w 0x24624b80e68113 0xd1206ac31500c9 0x6fa0d9c12d0262 0x49403241f983f2) (w 0x167c368420581aa 0x81400e81b3036a 0x7c209ac0d5026a 0x19204fc09f0142)) (q (w 0xf2436841f18632 0x4d40f8862f036a 0x1b44317413581aa 0x81609b86fc83e3) (w 0xb7c13685530c41 0x166c1d5810306d6 0xf640a0866a8207 0xb7c0df81510283)))) (q (q (q (w 0x8142cf800b0492 0xa7406a80650df6 0x54412c86f682a3 0xc641aa80d50046) (w 0x1941c4852300fe 0xcfc1ac4151826a 0x26c1bf836500fe 0x1bc04f800b04da)) (q (w 0x4d40a881030046 0x14c414e80d500ca 0x994173409b8556 0x4d61428254813f) (w 0xb6416f812b0492 0x27c0ee412b824e 0x4ac07d81bb0876 0x8c36883f30df6))) (q (q (w 0xc6403281270016 0xaac04d80d500ca 0xa6c1a1409b8362 0x1c0f8409f852e) (w 0x167a06ac351013e 0x35400580230366 0xc641a8809f036a 0x49206ac0650136)) (q (w 0xd4404f80d50b6a 0x7c204dc0650136 0x6d401181b30b3e 0xa2206ac065013e) (w 0x73c1c48251054e 0x6fc0db82d905be 0x26c06a800902ae 0x27c0da80230366)))))) (q (q (q (q (q (w 0x9940d740fb80ca 0x80c37d824905be 0x1c16e80230da2 0xf64386835e824b) (w 0x199c254848d0a36 0x1b3c2cf81c101ea 0xc5401182030372 0x494341800b00e2)) (q (w 0x26c03285230a42 0x3ec1c4807f0dbe 0x27a07ac2ab0a62 0x3b407e82970cba) (w 0x80410182d90046 0x19407a809303ca 0x40c01140938136 0x24408040f5813e))) (q (q (w 0x8c296810306aa 0x24c29680f50206 0x8a048c0650136 0x19408180910286) (w 0xaac04d80930a5a 0x352048c0650632 0x8a049c09106a2 0xd4404f80930b6a)) (q (w 0x7e2048c0650122 0x24e00e800b02b2 0x24603283190121 0x3b4098859f0015) (w 0x27e096859e8137 0x26c01183490016 0x165409b83488137 0xcbc03283150136)))) (q (q (q (w 0x26e048832d0662 0x91c0d381410a45 0xf9c0b0808d0096 0xb0c15d81b9006a) (w 0xa5c005802300e2 0xf3c1e680650136 0x2441968331065e 0x23610f81f88097)) (q (w 0x48a04dc6130a45 0x191c04d8315047a 0x244032804b067a 0x2c03881f88097) (w 0x26c100819702e6 0xcc419783cf0096 0xa3a025c091065a 0xf9a06ac0e10bfa))) (q (q (w 0xb0c15d803502c2 0xd242ca809e81c3 0xe8c0dc80d501c2 0x191c038808d0042) (w 0xcbc1e783cd00ca 0xd44048832d0662 0x16a046c04b03b6 0xf843238315057a)) (q (w 0x23420f856707c6 0xd4404883cd00ca 0x8441bd404b8096 0x19418a86470046) (w 0x24a025c04b0122 0xcb4025806f0142 0x194048832f0662 0x16e109810c8097))))) (q (q (q (q (w 0x9ac13185db0211 0x152c01182e9075a 0x16c00282b300e2 0x176c35340658096) (w 0xeb4375800b05ba 0x12c02d80230096 0x196032864700ca 0x192038c0870161)) (q (w 0x196025831700da 0xb8c085823909e5 0x10bc0fc82b10296 0x85418d801d003e) (w 0xaac369406f80de 0x1044036806e810f 0x85422e865b07ae 0x19602580650636))) (q (q (w 0x1fa036c54f0949 0x8fc317406f826a 0x118c2f5407f8c56 0x7ba046c0df0332) (w 0xeac33d40918752 0x106418d820e8127 0x4fc05683bc813f 0x1aac0e5815a81ab)) (q (w 0x129c256844d0866 0x86c2ca80f281bf 0x61c25b40e189ca 0x8ec07f800a81db) (w 0x3d619e817681e7 0x1b4a079c0f30d65 0x105c30d40fb82a6 0x3fe1d6817e81fb)))) (q (q (q (w 0x24197823f0cb9 0x103c04c82a905d2 0x8fc3034101803a 0x26415482e90207) (w 0x5407c4109881e 0x42e22482710552 0x49624f844f0ba9 0x1434277848f09a5)) (q (w 0x14cc0eb852e824f 0xfb42ac85028257 0x4ae251848b0256 0x3ca096c1790a3d) (w 0x8412d80ff0d92 0xbe40f640f3862e 0xda432b855c81ff 0xa4411f82a88263))) (q (q (w 0x4de1bb84e2826b 0x6d209ac13505d1 0x7401083d7065a 0xfe407f83f48283) (w 0x6540a486c081ff 0xcb41aa80928287 0xac411f86b28127 0x546003832f0696)) (q (w 0x10cc27f85a30d55 0xa9425084ad086a 0xcc407084a50a42 0xf7c0da800d079e) (w 0x18403983db05a6 0x8408582a9058e 0x176c10b820d03e6 0x43409981510812))))))))) (q (q (q (q (q (q (q (q (w 0xaac00e83af00ca 0x3e2039c12d062e 0xe3c16382e30026 0xdac1ed837f04f6) (w 0x1cc19681410dba 0x15542ed84090556 0x19408683af025e 0x1302039c317025a)) (q (w 0xcc425240e1815a 0x4be36a83d68217 0x15ac2f381230da1 0x15aa091c6bf0d72) (w 0xaac04e8099026a 0x7c15580f28267 0x54629b858481e7 0x10442c480730045))) (q (q (w 0xe9c099812d062e 0xc5c20885db081a 0xc5c3184157825a 0x3cc011415980e6) (w 0x19403981590832 0x40408440f3825a 0x4062078219003e 0x1b7c277843d0a41)) (q (w 0x1bc427e41098a1a 0x56e1aa85c882b3 0x35c0b781830981 0xf6c095834708aa) (w 0xb1412e804d009e 0x4d417482430ad6 0x4240fa80610552 0x7c03284ff0a1a)))) (q (q (q (w 0x13bc099840d013e 0x4041cf81570722 0x4b418b80f30556 0xaac09981010246) (w 0x136096831701e6 0x71434c866907e1 0x1264172809080c3 0xf5c097821904d6)) (q (w 0x41c1b34091865a 0xd1204fc23906fe 0xb8c163809f07b6 0x24432c86b50556) (w 0x18c0ab806500e6 0x102420c832d07ae 0x4b418b804d074e 0x18e1d78408809b))) (q (q (w 0x134a039c37905f5 0xa1c1814091866e 0xf3c1e88248813f 0x3ce315827081af) (w 0x149a080c3550119 0x2a2083c2f705da 0xddc32040a985e2 0x122084c0c7069e)) (q (w 0x112c21b412380a2 0xf64276412b8386 0x4ce18684f0825f 0x4d634d870502b9) (w 0x13e425d856309d5 0x14820abc4ed09f6 0x185427c415d85e6 0x6dc04c866282c3))))) (q (q (q (q (w 0xe6c31a416f837a 0xf6429d4173865a 0x5fe17b85b082f3 0x4bc30283d902ad) (w 0x13ec0a884ca82af 0x16c428581570a2e 0x159c2c6806502fe 0x5cc0b0415186a2)) (q (w 0x11641f582d506da 0xb44193847b0946 0x2b41ec813309e2 0xd442c6860f020e) (w 0x148c1a88567025e 0x13c2097c1510b62 0x41a099c52907b2 0xbac0268417070a))) (q (q (w 0x32c176813282a3 0x5e2065c151025e 0x67c2de81e106ae 0xb8a065c2f70196) (w 0x1b2097c5a9057a 0xb8a013c4a5004e 0x1942b3811d0556 0x6540a485bd020e)) (q (w 0x4ce1a882eb0196 0xaf418c862d02ed 0x5241a885a10266 0x32c0ca85bd020e) (w 0x32c1a885a105a6 0x13041e5827c8197 0x173c0b241338a1a 0xbcc193803708f6)))) (q (q (q (w 0x14342608519015a 0x1634099814b00ca 0x18fc2de8521059e 0x4ce1a885670196) (w 0xa720a8c4c50a1d 0xd44312832d0572 0x55c2db815082af 0x148423684a70b1a)) (q (w 0x159c065863f0b7a 0xae4304415186a2 0x1bfc312832d04b2 0x11ec253832702a2) (w 0xb3c099857108da 0x32c31f85bd0a42 0x148a099c3510ace 0x19428c8151861a))) (q (q (w 0x134a099c13301fa 0x89c09c84ef0aea 0x34056863d0d52 0x10cc0e281f70b1a) (w 0xd440658585095a 0x13fc1a8858d0982 0xd442b3850d0266 0x3f429185bd0a42)) (q (w 0x2ac03c822a8197 0x6e41b180bc80f3 0x75436d8305037a 0xeec1a340bd879e) (w 0x4ce2a0822281fb 0x52424486cb0119 0x254038413986aa 0x6840a485d302ea)))))) (q (q (q (q (q (w 0x32c0ca809a80e3 0x13bc0f983c482af 0x6341ec863b01d2 0x7042b440e9827e) (w 0x5240c781650a42 0x14340ce861302c3 0xf401c80c301d2 0xadc127824d006e)) (q (w 0x111c2518433056a 0x11f423d848308da 0x38c013403985da 0x5240ce86510af6) (w 0xdc2378338807b 0x14e415184a5018a 0x10041c88397076a 0xdc0b040c38292))) (q (q (w 0x12cc23684a3056e 0x7cc10480c3096a 0x6741ec84ef007a 0x2a405180ad0a1a) (w 0xc3401c8327064a 0x182c260852309a6 0xecc2d982ed0b4a 0xbe404f403982b6)) (q (w 0x13fc03186e08147 0x11ac09583090cda 0x1304277803f015a 0x17dc2cb817b0332) (w 0x13428c82ed085a 0x137c269806386aa 0x84c2cb80228153 0xe44061c40b0a9a)))) (q (q (q (w 0x146c0e6812509fe 0x143426f80a904be 0xbb4186846a8153 0x130427a804b0a32) (w 0x3a629184df0a1a 0x148c07482f50c25 0x164c28e40a98152 0x7cc31d40a98152)) (q (w 0x18c28e866d09a6 0x129c2c185210826 0x11ac239846d0866 0x13428c82ed0caa) (w 0x2a416984c101d2 0x115a031c4df0a1a 0x1952054c41f06a2 0xbb42b9412b88da))) (q (q (w 0x44608880ee82c3 0xfda0b9c36f0a35 0x3ac007417583d2 0x1c62c680710d3a) (w 0x58a075c3770be5 0x744248417786a6 0x8d20bcc14b03b2 0xb24199804f00ea)) (q (w 0x2c0a582ad07a6 0x104022806505a6 0x13e0a581a102ca 0x13a0bfc65f06a5) (w 0x1140bc80b50226 0x594020816300ca 0x1060a581d90342 0x56404780b50705))))) (q (q (q (q (w 0x52c33881170032 0x7641fb83f9050e 0x4c0478382808b 0x171c01485ca809f) (w 0x1402786270032 0xfdc1fc82870296 0x194022402983b2 0x11c1c140298052)) (q (w 0x56405a8113009e 0x52c0ec804b0ce2 0x11601484110082 0x87c1b5802104dd) (w 0x2dc04c801505f2 0x6f40b781790012 0x47c1a980d10922 0xd12004c14b03b2))) (q (q (w 0x2f41b0810501ce 0x4c17c81bd0372 0x5a427e8081002a 0x67c0ca83dd0012) (w 0x1074020814b03b2 0x1142dc841b0822 0x181a004c02900ca 0x5fc1ed83d30482)) (q (w 0xd8c1b081050016 0x11c04082f9037a 0x16e4004816302ca 0x1040a581d9008a) (w 0x12a004c0290836 0x59200ac0290822 0xc0c0984029832a 0x7641c180170026)))) (q (q (q (w 0x5400480050296 0x45c18185b88027 0xcb411a4017802e 0x20402181bd002e) (w 0x1402081d90026 0x2415783d3002a 0xe0428940098296 0xcb424c847504a6)) (q (w 0xaac17080850752 0x4e24e826b062a 0x1bca00ac41d0af9 0x2842ee4017829a) (w 0x1b441a585950083 0x1161aa85f68087 0x13e0648111017d 0xbca042c10507a9))) (q (q (w 0x185a047c5f30b32 0x2662cb840d0d46 0x143205ac5970dc6 0x1a4c2b440b788d6) (w 0x11ec23684a302ba 0x8410e40bd88fa 0x9ec137401f803e 0xaac010c36706d6)) (q (w 0x51205fc3cd055a 0x32611982370252 0x3461fa81ff07ed 0x1b1a073c0e10a19) (w 0x27c1fb41118716 0x3f41a1409f87f2 0x19dc2cb867881fb 0x45e20c82068227))))))) (q (q (q (q (q (q (w 0x55a08fc19f02c9 0xf6429141298826 0x516209809a8263 0x115c094841b00c5) (w 0x1022094c41b028a 0x2a0a2c40b0142 0x31c0b04035806a 0x55e0cb809a818f)) (q (w 0x342094c3510251 0x137a068c3f70bca 0x58626085190caa 0x12dc25f849f0971) (w 0x53c36880fc82c7 0x195426d41698292 0x2d20b7c501097a 0x5f426e41798822))) (q (q (w 0x1954260417d8442 0x44e20c8112830f 0x28e07f80a301a1 0xd0a031c11300c5) (w 0x3461e683db0572 0x182c0b7864f02c5 0x113426a84df02fa 0x14640e384a708da)) (q (w 0x96c02c82ca81ff 0x148407f86e3042a 0x41c2038113055e 0x101406882ab0822) (w 0x96c29c405980c6 0x36c0e440d18166 0x18c20280d100b2 0xdc202cc6c7079a)))) (q (q (q (w 0x18e286852101be 0x64031806b037d 0x3bc14480c10bea 0x5ec0a382730712) (w 0x197c08683d70ac2 0x94415c82c10392 0x156c06d808d009e 0x1b1c1e883cd06aa)) (q (w 0xa9c089800d055a 0xc0408384170c9a 0x16404c82ab0822 0x11442e6851c8033) (w 0x1b7c1f5850d0952 0x103c1eb839109a6 0x13e29085b3020e 0xab4160831f0c21))) (q (q (w 0xaac0274063855e 0x6420b84110226 0x16404c864d00c6 0x139c28385088033) (w 0x13e28a84c909f2 0xadc02cc03f0981 0x71c29040638c16 0x634266406b894e)) (q (w 0x624268408d89ba 0x12e2046c08d0316 0x23604684bf01da 0x2661e883cd0201) (w 0x197a00cc01901d1 0x37e363855b0572 0x57c26940e98346 0x18c23984530982))))) (q (q (q (q (w 0x137c00c82ed01d2 0x6415585188033 0x151c08484a68033 0xabc0cd812281d3) (w 0x36400740ed85a6 0x1b1c1e8819b01da 0x191c03f40198032 0xa541d884f7003a)) (q (w 0x1fe12c8606803b 0x74081864501e5 0x12c27a8522803b 0xac20e80d9809a) (w 0xbe409083f907ba 0x13413d801d071a 0x42c2f8402b8252 0x7ac1328047002e))) (q (q (w 0xfec0c880d906d2 0xac1fa83dd06aa 0x179400b85f0808f 0xac1fd804b0322) (w 0x74132800b0662 0x76094804d008e 0x1340258033010d 0xac435d402b803a)) (q (w 0x12c019802b0016 0x1bba015c01d009a 0xac17c83fb0106 0x115a00ec129003a) (w 0xf4c04d819701ea 0x1544173803301f2 0x107417c83f903ce 0x4a4026804b0322)))) (q (q (q (w 0x364015c01d0566 0x15942d7859c8067 0x15ba023c04d0b0e 0x9c0178355025e) (w 0x1340258195008e 0x26c1598007000a 0xcc0268007002e 0x26a00ec01d0056)) (q (w 0xcec31c4027809a 0x1c42d3800f0092 0xb4c02280510a7a 0xae0cd82ab0dda) (w 0x9a00ec027003a 0x334005402b8056 0xf4415882b302b2 0x8c404a80ae805f))) (q (q (w 0x79c08d8157046e 0x10ec0268191083a 0xce015801d05fa 0x11e019802b01b1) (w 0x1b2024c04d0a45 0x3941ba814901f6 0xc54011809b032a 0xbc015804d0632)) (q (w 0x7421d804703d2 0x1c00f82a880e3 0x3ec03686030102 0x12c0ca81490e16) (w 0xbc019802b009a 0x7421d804703d2 0x5a200fc02700e2 0x53c3614027829a)))))) (q (q (q (q (q (w 0x33c0cf86bd02d6 0xac02381e9003e 0x34a00ec01d0876 0x3432185750232) (w 0x7e1aa819901f6 0x12ec26c818909d9 0xb0c2f3402b82fa 0x38c036402f8da2)) (q (w 0x52409c86510c06 0x5540214033832a 0x284123855702a6 0xb4c29e825b0c3e) (w 0xbe301802e8087 0x28402183cf048d 0x187c29e825b005e 0x3c2017c19b05a6))) (q (q (w 0x66c028802f07a2 0x10e20883e0805f 0x11e31c86370015 0x1492025c12709fd) (w 0x131c288870308b6 0x13b2028c5330a0a 0x181425f84d1030a 0x1c62e6850c80db)) (q (w 0x1d2040c2ed0149 0x1c03a4005800a 0xc6018800a800f 0x72005c02d0015) (w 0xe9c2e8402d8a5a 0x20e208840a80eb 0xf4a043c3130d15 0xcb40234095802e)))) (q (q (q (w 0x7e09c801e808f 0x1e3838097000d 0x1600380970009 0x1b1a003c3730a35) (w 0x32a04bc3cd0a7e 0x1b142ef40a1832a 0x5c4197834a814b 0x17202ac53900aa)) (q (w 0x137a005c0310016 0xc6269850d090a 0x130202ec03f0985 0x2be28c84df0c9e) (w 0x145c29a80e909ad 0xa2065c4e90a76 0x3360e080298292 0x9b412c806f01ad))) (q (q (w 0xcb42f88017004e 0x11c12c8358819f 0x4033406f80de 0x110413b81fd04c2) (w 0xed408780110802 0xfbc1f58073051a 0xb5c16a8325010e 0x111423d84a700f6)) (q (w 0x11a42b8846d0ada 0x54429184c1056a 0x129c07540018a3a 0x121c1a783388023) (w 0x974144836d0022 0x15a4250844505aa 0x59c0e081df0182 0x137c01b81490052))))) (q (q (q (q (w 0x44236865505e6 0x1434192829f0496 0x2008c327015a 0x1872000c51d0bb2) (w 0x5b41938011015a 0x137c01b80cc8023 0x128c32a82f307de 0x4423e847b08da)) (q (w 0x54426984c10002 0xb3c1f483010a3a 0x628c82f705a6 0x6042dd80790545) (w 0xc8401782d709de 0x13fa008c13f0782 0x13bc0a581810266 0x57401b819302ce))) (q (q (w 0x1a1c06080c50022 0x114422284330a32 0x1284256848708da 0x6842df84a70952) (w 0x7ec2774011827e 0x3140e082a30b82 0x18ec23380a70182 0x114421986870782)) (q (w 0x129c25484ad090e 0x13040c6851901d6 0xbdc286813f0022 0x4626986df0a42) (w 0x19e1aa834d072a 0x147403380310a41 0x146c36f8355069a 0x148c1c9851c80cf)))) (q (q (q (w 0x1e620c840880e7 0x106403c86770c31 0x146c03380730722 0x19c044804880cf) (w 0x11fc305869080cf 0x1304056863b08be 0x143409284df0b4a 0x147428c851b09a6)) (q (w 0x30c30c84ff082a 0xc24208801d06aa 0x148c04181f30bb6 0x19e04480670722) (w 0xca2039c19d0a85 0x7cc1dc840f0612 0x72c056820b0456 0x12b423f84330722))) (q (q (w 0x143c2c181890956 0x4ac253407989c2 0x147417780790bae 0x16cc018407989be) (w 0x1e436f84c1008a 0x148402681a10a32 0x6840d380890196 0x1140218522808b)) (q (w 0x116033808905a6 0x178203cc0890a45 0x176c04181450b2e 0x148c021c0430822) (w 0x1ee04480670722 0x146c1ca85b30021 0x1e4026807b0a3a 0xfac2904011833e)))))))) (q (q (q (q (q (q (q (w 0x29e23684a70107 0x1b7c26f80c380c6 0x1ec0268107008a 0xf9a008c01100f2) (w 0x1161e683430572 0x19c1c8807f012a 0x61c02e407b8022 0xac02784df026a)) (q (w 0x41c2408683014e 0x1e420883d30dbe 0x1fc1f1807b01b2 0xe441698011008a) (w 0x2740da402b80ce 0xd0c12d82c7081e 0x4401583e6808b 0x41c061402b80ce))) (q (q (w 0xedc115404f8dbe 0x13040c180ad0d0e 0x70409c80c109de 0x59425281670866) (w 0xadc1f58037095a 0xcc41e7850d0a42 0xb3c28d8107014e 0x1b7c28e804f09be)) (q (w 0xf9c03c804d0822 0x4401585a707c6 0x12a4041402b80ce 0x41c36f802b0862) (w 0xf8c03c804d0822 0x148a008c0670022 0x19c00880890a86 0x148405784fe8057)))) (q (q (q (w 0x182c2918043022e 0x5ec04483910092 0xac0d28067033a 0xc3c04040118022) (w 0xa8418583248057 0x13e25186648093 0x1202ec6c707a5 0x186418e40678bf2)) (q (w 0x1ac236806280f3 0xb4c304810709be 0x186431480450a9a 0x134021807f0d8e) (w 0x36c19683a70686 0xe9c049842b068a 0x18a021c355065a 0x41408a4045820e))) (q (q (w 0x46c064406b8872 0x78c0648175046e 0xcbc198805280f7 0x206088829c80a7) (w 0x20e1b582930041 0xd9a044c00707d5 0xe24144409382ee 0x10440984095854e)) (q (w 0xc8c045809e813b 0x10740ce81e300f6 0x19c16d407b8252 0x19e0cb858b0402) (w 0x27a035c33500d5 0x134a045c3f705f2 0x13c24a807180e2 0x133419b84dc809f))))) (q (q (q (q (w 0x105c2bf404f809e 0xc7c15d80a4813f 0x164c04f8555074a 0x29620b8351073e) (w 0x2b61c885ab0021 0x19e03281d300cd 0x17fc26f809d02b5 0x60c0fa845b0a42)) (q (w 0x30605c8020815f 0x12cc25180eb0a39 0xcb424b84ae8187 0x26c17b80190112) (w 0x16602c84de818b 0x26c01782f700c5 0x314253846d09be 0x6c07b851a80c7))) (q (q (w 0x1dc01280690886 0x10d41ff81ab035a 0xa40e083ed0942 0xc3417b82b7006e) (w 0x19427f83130622 0x129c2368139019e 0xc3428c80cf0112 0x18c09c852305ee)) (q (w 0x6e04d802f0c16 0x130428d80870005 0x16cc255851d08fe 0xbdc06780110112) (w 0xbc30581390a46 0xdc04740038136 0x1004014851d076a 0xc9401e81f3045a)))) (q (q (q (w 0x164406180bd084a 0x6c00185190002 0xbdc09c802f0c16 0x6540a4852307d2) (w 0x31a000c09b00c6 0x28400040038316 0xbc00f401b8136 0xcb424b40258132)) (q (w 0xada014c1c70112 0xa4253846d00b2 0x405480190c16 0x26c017801b05ee) (w 0x17cc2c181368003 0x1b1c02a82cc8037 0xeb405980d104b6 0x50c30c80330166))) (q (q (w 0x1f41a080008053 0x1c03840338002 0x442d9804e807b 0x13fc12f85a5000e) (w 0xf9400080b50a3a 0x178a027c0010c96 0x4027835105a6 0x17b41a6803c809f)) (q (w 0xf61aa80110112 0x24a02ac37700e1 0x6c0e0836d0296 0xbdc2b483eb08ee) (w 0x41400586f68037 0xcb403a836704d2 0x1403580848017 0x2c402f80790d8e)))))) (q (q (q (q (q (w 0x16c011800b0bd2 0x7140254005809a 0x12b4219800509fe 0x12c401e832d0036) (w 0xf741ed850d001e 0x146417b83e906aa 0x101420c8033009a 0x13c20b851d080e)) (q (w 0x96c05f40058002 0x89405d86d30172 0xcb40a08343068a 0x16cc00380308017) (w 0x17b402a400f8b1a 0x2c00885b30112 0x101420c803305ee 0x13c20b851d080e))) (q (q (w 0x142fb80050002 0x10641d9800e800b 0x3e2fb8001009e 0x1fc30c81b30105) (w 0x3c1d3832d07ae 0x3e0008005009a 0x184018808109fd 0xb5412e84d30d4a)) (q (w 0xc24250844509de 0xe9c19683d70036 0xd541ee803d0a1a 0x13c20c800f069a) (w 0x4026851905ee 0x3e1d980050066 0x4007809f0a39 0x2440284005800a)))) (q (q (q (w 0x1c2d9850d09fe 0x1a8405c82cb0936 0xe441d383ad0806 0xd0c1a380fd004e) (w 0x4052806d009a 0x141f381a907d2 0x1144038400f8066 0x16cc04484a90a3a)) (q (w 0xcb40088031800e 0x3c1f0403d85ee 0x3e00080a5007a 0xc600882f70061) (w 0x1b1a025c001014a 0x842a483450172 0x6a4013804b074e 0x29401e804d07ce))) (q (q (w 0x96c0008033000a 0xc2007c00f04b2 0x8600080a504be 0xd0c15d800b07ad) (w 0xcc052803d001e 0x4ea005c001074e 0x124015839901c2 0x114423f843300aa)) (q (w 0x6c25484ab095a 0xbdc2d9850d09de 0x14741ad806d0c16 0xff41d3800b07ba) (w 0x29401e804d0a32 0x840008033000a 0x44c00080a50062 0x2ac09e400b8002))))) (q (q (q (q (w 0xa2414f832b077e 0x7541ae827504ba 0x47c145851b0056 0x1ad4228848d08fe) (w 0xdc26f80410b2a 0x103c16684a90956 0x22428e82b7008a 0xe2405386190a1a)) (q (w 0x9441e780dd0022 0x1fc1a18349014a 0xfa418082f70856 0x1c019804d0a32) (w 0x14000860b0086 0x3e0058355012e 0xa7427f80af0981 0x1464039850d09de))) (q (q (w 0x14c0028033009a 0xd5404b8619059a 0xebc1d680230016 0x582007c001001e) (w 0x6e17b83e9014e 0x1c002804d001e 0x3e000800b0086 0x47c01a81d50239)) (q (w 0x5c01b80df057e 0xadc0cf86810076 0x294053801b012a 0x96412882730856) (w 0x182c006800f04b6 0x2c1aa8043000e 0x1341f4830105ee 0x19a000c0050002)))) (q (q (q (w 0xbb405b4005883a 0x137c260830d0a32 0x140048519005e 0x5e429180010a42) (w 0x4290400580ca 0x148c3098005000f 0x2604e84ee800b 0x429081790009)) (q (w 0x2e0738326800b 0x362d9817300e1 0x33c28c825f0071 0x15b4232850c801f) (w 0xc34176800b08f2 0x146400784110a46 0x182c00284ff019e 0x10c04d401b800e))) (q (q (w 0x6c0cf80df003e 0x37c00f80088037 0x7e003819f02b6 0xc3420084930019) (w 0x1044286852303ee 0x1464094800509fe 0xff401c400d803a 0x134c0b980d48043)) (q (w 0x1b40e0850d0982 0x8429180290116 0x146400f85b3001a 0x1c094801b003a) (w 0x16940178008801b 0x36003800d0013 0x147200dc0cf0039 0x3400fc0070252))))))) (q (q (q (q (w 0x17c4060805c801b 0x1fc1a2825b002e 0x4a4008832d015a 0x5fc1b540178722) (w 0xdc12e84ef0a56 0x116415b82d507b2 0x2c23e847b08da 0x182c291830d05da)) (q (w 0xf6c1ee801b0a32 0xcb41aa801f001e 0x5c1c881290022 0x3c2088007001a) (w 0xd540948011003e 0x24003800d002e 0x4a40034009800e 0x70c02c843e8017))) (q (q (w 0x1427f850d0c16 0x941768009011a 0x15c2bc400d805e 0x11c00982590c5e) (w 0x3428c801d065a 0x2400c80010a42 0x3e037801c801b 0xbb421f81c30a19)) (q (w 0xfc006800f0a32 0x23430580010a42 0x2400c802f004a 0xbc260800509fe) (w 0x3604d800909be 0x2400284110145 0x16003804d0016 0x1412f8411000d)))) (q (w 0x1ec0454005801a 0x107400a81e306aa 0x4290802d0252 0xc2604007800a) (w 0x107414c84d30c46 0x1484002802d0a32 0x4b400384df0002 0x0))))))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ok1859804 : (runProg 5 (evenMask 217) (s1859804,get4 s1859804 0) p1859804).2 = 0 := by rfl
theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H1 := by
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
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z656 := (m.lowC 13 0 [12, 15, 9, 29, 45] (by decide))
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
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z723 := (m.upC 14 1 [12, 10, 6] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z727 := (m.upC 14 1 [12, 6, 46] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1004 := (m.sepC 20 (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1025 := (m.lowC 20 0 [21, 22, 16, 28, 4] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1063 := (m.upC 21 0 [20, 17, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1086 := (m.upC 21 1 [20, 23, 5] (by decide))
  have Z1089 := (m.upC 21 1 [20, 17, 5] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1093 := (m.upC 21 1 [20, 5, 53] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1103 := (m.upC 21 1 [29, 5, 53] (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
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
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1212 := (m.lowC 23 1 [22, 21, 19, 7, 55] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1246 := (m.upC 24 1 [25, 26, 56] (by decide))
  have Z1249 := (m.upC 24 1 [25, 28, 56] (by decide))
  have Z1251 := (m.upC 24 1 [25, 16, 56] (by decide))
  have Z1252 := (m.upC 24 1 [25, 8, 56] (by decide))
  have Z1255 := (m.upC 24 1 [26, 28, 56] (by decide))
  have Z1257 := (m.upC 24 1 [26, 16, 56] (by decide))
  have Z1258 := (m.upC 24 1 [26, 8, 56] (by decide))
  have Z1260 := (m.upC 24 1 [28, 16, 56] (by decide))
  have Z1261 := (m.upC 24 1 [28, 8, 56] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
  have Z1386 := (m.upC 27 0 [25, 31, 19] (by decide))
  have Z1387 := (m.upC 27 0 [25, 31, 11] (by decide))
  have Z1389 := (m.upC 27 0 [25, 19, 11] (by decide))
  have Z1392 := (m.upC 27 0 [31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1488 := (m.upC 29 0 [28, 25, 61] (by decide))
  have Z1491 := (m.upC 29 0 [28, 13, 61] (by decide))
  have Z1494 := (m.upC 29 0 [31, 25, 61] (by decide))
  have Z1497 := (m.upC 29 0 [31, 13, 61] (by decide))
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
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1550 := (m.upC 30 0 [28, 14, 62] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
  have Z1569 := (m.upC 30 1 [31, 22, 62] (by decide))
  have Z1570 := (m.upC 30 1 [31, 14, 62] (by decide))
  have Z1571 := (m.upC 30 1 [28, 26, 22] (by decide))
  have Z1575 := (m.upC 30 1 [28, 22, 62] (by decide))
  have Z1576 := (m.upC 30 1 [28, 14, 62] (by decide))
  have Z1578 := (m.upC 30 1 [26, 22, 62] (by decide))
  have Z1579 := (m.upC 30 1 [26, 14, 62] (by decide))
  have Z1581 := (m.lowC 30 1 [31, 28, 26, 22, 14] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1634 := (m.lowC 31 1 [30, 29, 27, 23, 15] (by decide))
  have Z1635 := (m.lowC 31 1 [30, 29, 27, 23, 63] (by decide))
  have Z1636 := (m.lowC 31 1 [30, 29, 27, 15, 63] (by decide))
  have Z1637 := (m.lowC 31 1 [30, 29, 23, 15, 63] (by decide))
  have Z1639 := (m.lowC 31 1 [29, 27, 23, 15, 63] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1676 := (m.upC 32 1 [33, 48, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
  have Z1681 := (m.upC 32 1 [34, 40, 0] (by decide))
  have Z1682 := (m.upC 32 1 [34, 48, 0] (by decide))
  have Z1684 := (m.upC 32 1 [36, 40, 0] (by decide))
  have Z1685 := (m.upC 32 1 [36, 48, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1874 := (m.lowC 36 0 [37, 38, 32, 44, 4] (by decide))
  have Z1875 := (m.lowC 36 0 [37, 38, 32, 52, 4] (by decide))
  have Z1880 := (m.upC 36 1 [37, 38, 44] (by decide))
  have Z1883 := (m.upC 36 1 [37, 32, 44] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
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
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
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
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2223 := (m.sepC 43 (by decide))
  have Z2236 := (m.upC 43 0 [41, 47, 11] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2309 := (m.upC 44 1 [45, 40, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2317 := (m.upC 44 1 [46, 36, 12] (by decide))
  have Z2323 := (m.lowC 44 1 [45, 46, 40, 36, 60] (by decide))
  have Z2325 := (m.lowC 44 1 [45, 46, 40, 60, 12] (by decide))
  have Z2326 := (m.lowC 44 1 [45, 46, 36, 60, 12] (by decide))
  have Z2327 := (m.lowC 44 1 [45, 40, 36, 60, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2332 := (m.upC 45 0 [44, 47, 61] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2335 := (m.upC 45 0 [44, 41, 61] (by decide))
  have Z2340 := (m.upC 45 0 [47, 41, 37] (by decide))
  have Z2341 := (m.upC 45 0 [47, 41, 61] (by decide))
  have Z2345 := (m.upC 45 0 [47, 61, 13] (by decide))
  have Z2346 := (m.upC 45 0 [41, 37, 61] (by decide))
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2386 := (m.upC 46 0 [47, 44, 14] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2392 := (m.upC 46 0 [47, 62, 14] (by decide))
  have Z2419 := (m.upC 46 1 [44, 42, 38] (by decide))
  have Z2420 := (m.upC 46 1 [44, 42, 62] (by decide))
  have Z2421 := (m.upC 46 1 [44, 42, 14] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2440 := (m.upC 47 0 [46, 43, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2800 := (m.lowC 53 1 [52, 55, 49, 61, 37] (by decide))
  have Z2801 := (m.lowC 53 1 [52, 55, 49, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2832 := (m.lowC 54 0 [52, 50, 62, 38, 22] (by decide))
  have Z2833 := (m.upC 54 1 [55, 52, 50] (by decide))
  have Z2835 := (m.upC 54 1 [55, 52, 38] (by decide))
  have Z2837 := (m.upC 54 1 [55, 50, 62] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2840 := (m.upC 54 1 [55, 62, 38] (by decide))
  have Z2843 := (m.upC 54 1 [52, 50, 62] (by decide))
  have Z2844 := (m.upC 54 1 [52, 50, 38] (by decide))
  have Z2845 := (m.upC 54 1 [52, 50, 22] (by decide))
  have Z2849 := (m.upC 54 1 [50, 62, 38] (by decide))
  have Z2850 := (m.upC 54 1 [50, 62, 22] (by decide))
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2866 := (m.upC 55 0 [54, 51, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2912 := (m.pinC 56 0 (by decide))
  have Z2913 := (m.pinC 56 1 (by decide))
  have Z2919 := (m.upC 56 0 [58, 60] (by decide))
  have Z2920 := (m.upC 56 0 [58, 48] (by decide))
  have Z2921 := (m.upC 56 0 [58, 40] (by decide))
  have Z2922 := (m.upC 56 0 [58, 24] (by decide))
  have Z2942 := (m.upC 56 1 [48, 40] (by decide))
  have Z2943 := (m.upC 56 1 [48, 24] (by decide))
  have Z2944 := (m.upC 56 1 [40, 24] (by decide))
  have Z2945 := (m.lowC 56 1 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2999 := (m.sepC 58 (by decide))
  have Z3000 := (m.upC 58 0 [59, 56, 62] (by decide))
  have Z3003 := (m.upC 58 0 [59, 56, 26] (by decide))
  have Z3012 := (m.upC 58 0 [56, 62, 26] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3456 := (m.bitC 13 4 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3861 := (m.conC 8 (by decide))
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
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3915 := (m.pairC 1 0 35 0 (by decide))
  have Z3916 := (m.pairC 1 1 35 0 (by decide))
  have Z3955 := (m.pairC 2 0 35 0 (by decide))
  have Z3956 := (m.pairC 2 1 35 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3992 := (m.pairC 7 1 35 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4106 := (m.pairC 35 0 49 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h42 h48 h58 h59 h64 h100 h106 h107 h112 h114 h115 h122 h125
  have u36 := negOk (f:=f) (i:=36) (fun eq => h36 ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mp eq))
  have u42 := posOk (f:=f) (i:=42) ((cell (p:=z) (x:=41) (s:=0) (by decide) (by decide)).mpr h42)
  have u48 := posOk (f:=f) (i:=48) ((cell (p:=z) (x:=47) (s:=0) (by decide) (by decide)).mpr h48)
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := posOk (f:=f) (i:=59) ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mpr h59)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u100 := negOk (f:=f) (i:=100) (fun eq => h100 ((cell (p:=z) (x:=35) (s:=1) (by decide) (by decide)).mp eq))
  have u106 := negOk (f:=f) (i:=106) (fun eq => h106 ((cell (p:=z) (x:=41) (s:=1) (by decide) (by decide)).mp eq))
  have u107 := posOk (f:=f) (i:=107) ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mpr h107)
  have u112 := negOk (f:=f) (i:=112) (fun eq => h112 ((cell (p:=z) (x:=47) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u115 := posOk (f:=f) (i:=115) ((cell (p:=z) (x:=50) (s:=1) (by decide) (by decide)).mpr h115)
  have u122 := negOk (f:=f) (i:=122) (fun eq => h122 ((cell (p:=z) (x:=57) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u51 := (R u115 Z2594 115)
  have u57 := Z2912
  have u121 := Z2913
  have u61 := (R u59 (R u57 Z2919 57) 59)
  have u49 := (R u59 (R u57 Z2920 57) 59)
  have u41 := (R u59 (R u57 Z2921 57) 59)
  have u25 := (R u59 (R u57 Z2922 57) 59)
  have u123 := (R u59 Z2999 59)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3915 u36 36) u100 100)
  have u66 := (R (R Z3916 u36 36) u100 100)
  have u3 := (R (R Z3955 u36 36) u100 100)
  have u67 := (R (R Z3956 u36 36) u100 100)
  have u8 := (R (R Z3991 u36 36) u100 100)
  have u72 := (R (R Z3992 u36 36) u100 100)
  have u50 := (R (R (R Z4106 u36 36) u100 100) u114 114)
  have good : Claims4 f s1859804 := ⟨⟨⟨⟨⟨(R u1 Z16 1),Z1561,(R (R Z3235 u61 61) u64 64),(R u1 Z16 1)⟩,⟨(R u70 Z664 70),(R u70 Z1947 70),Z3763,(R u70 Z664 70)⟩,⟨Z1041,(R (R Z2376 u106 106) u112 112),Z4081,Z1041⟩,⟨Z1380,Z2787,Z1380,Z1380⟩⟩,⟨⟨(R u71 Z313 71),Z1587,(R Z3311 u112 112),(R u71 Z313 71)⟩,⟨(R u71 Z732 71),(R u48 Z2019 48),Z3873,(R u71 Z732 71)⟩,⟨(R u70 Z1103 70),(R u48 Z2440 48),(R (R Z4111 u36 36) u100 100),(R u70 Z1103 70)⟩,⟨Z1417,(R u115 Z2838 115),Z1417,Z1417⟩⟩,⟨⟨Z450,(R u65 Z1681 65),Z3441,Z450⟩,⟨Z845,(R u107 Z2207 107),(R (R Z4020 u36 36) u100 100),Z845⟩,⟨Z1198,(R u115 Z2639 115),Z1198,Z1198⟩,⟨Z1481,(R Z2885 u64 64),Z1481,Z1481⟩⟩,⟨⟨Z580,(R Z1875 u5 5),Z3619,Z580⟩,⟨(R u115 Z937 115),(R Z2323 u125 125),Z4058,(R u115 Z937 115)⟩,⟨Z1307,Z2730,Z1307,Z1307⟩,⟨Z1519,(R (R Z3099 u122 122) u123 123),Z1519,Z1519⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),Z1565,(R (R Z3258 u123 123) u125 125),(R u65 Z33 65)⟩,⟨(R u70 Z673 70),Z1952,Z3780,(R u70 Z673 70)⟩,⟨(R Z1053 u69 69),Z2382,Z4088,(R Z1053 u69 69)⟩,⟨Z1387,(R Z2800 u114 114),Z1387,Z1387⟩⟩,⟨⟨(R u65 Z399 65),(R Z1612 u64 64),Z3319,(R u65 Z399 65)⟩,⟨(R u48 Z752 48),(R (R (R Z2063 u72 72) u100 100) u112 112),Z3877,(R u48 Z752 48)⟩,⟨(R u71 Z1144 71),(R (R u48 Z2459 48) u64 64),Z4139,(R u71 Z1144 71)⟩,⟨Z1422,(R u115 Z2844 115),Z1422,Z1422⟩⟩,⟨⟨(R (R Z472 u66 66) u106 106),Z1687,Z3519,(R (R Z472 u66 66) u106 106)⟩,⟨Z872,(R (R u107 Z2220 107) u123 123),Z4030,Z872⟩,⟨(R u121 Z1246 121),(R (R u115 Z2645 115) u123 123),(R u121 Z1246 121),(R u121 Z1246 121)⟩,⟨Z1491,Z2909,Z1491,Z1491⟩⟩,⟨⟨(R Z602 u5 5),Z1890,Z3707,(R Z602 u5 5)⟩,⟨Z973,(R Z2328 u125 125),Z4062,Z973⟩,⟨(R Z1320 u122 122),(R Z2751 u125 125),(R Z1320 u122 122),(R Z1320 u122 122)⟩,⟨Z1525,Z3158,Z1525,Z1525⟩⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z1571,Z3291,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,⟨(R u70 Z679 70),(R u71 Z1997 71),Z3825,(R u70 Z679 70)⟩,⟨(R u70 Z1086 70),(R u48 Z2390 48),Z4098,(R u70 Z1086 70)⟩,⟨Z1403,Z2806,Z1403,Z1403⟩⟩,⟨⟨(R u65 Z409 65),Z1635,Z3335,(R u65 Z409 65)⟩,⟨(R (R Z789 u72 72) u112 112),(R u121 Z2107 121),Z3881,(R (R Z789 u72 72) u112 112)⟩,⟨(R u71 Z1152 71),(R u121 (R u115 Z2529 115) 121),Z4161,(R u71 Z1152 71)⟩,⟨Z1466,Z2856,Z1466,Z1466⟩⟩,⟨⟨(R u107 Z510 107),(R (R (R (R Z1743 u66 66) u100 100) u106 106) u114 114),Z3569,(R u107 Z510 107)⟩,⟨(R (R Z894 u66 66) u114 114),(R u48 (R u42 Z2236 42) 48),Z4035,(R (R Z894 u66 66) u114 114)⟩,⟨(R u121 Z1255 121),(R u115 Z2678 115),(R u121 Z1255 121),(R u121 Z1255 121)⟩,⟨Z1510,(R u121 Z2944 121),Z1510,Z1510⟩⟩,⟨⟨Z625,(R Z1901 u69 69),Z3713,Z625⟩,⟨Z1001,(R u48 Z2333 48),Z4068,Z1001⟩,⟨Z1365,Z2755,Z1365,Z1365⟩,⟨Z1533,(R (R Z3182 u61 61) u64 64),Z1533,Z1533⟩⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z1579,Z3297,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,⟨(R u71 Z726 71),(R u71 Z2003 71),Z3830,(R u71 Z726 71)⟩,⟨(R u70 Z1095 70),(R u107 Z2421 107),(R (R Z4104 u36 36) u100 100),(R u70 Z1095 70)⟩,⟨Z1410,(R Z2832 u51 51),Z1410,Z1410⟩⟩,⟨⟨(R u42 Z425 42),(R u65 Z1670 65),Z3373,(R u42 Z425 42)⟩,⟨(R u65 Z830 65),(R u107 Z2198 107),Z4016,(R u65 Z830 65)⟩,⟨Z1163,(R (R u50 (R Z2563 u49 49) 50) u58 58),Z4166,Z1163⟩,⟨(R Z1477 u125 125),Z2869,(R Z1477 u125 125),(R Z1477 u125 125)⟩⟩,⟨⟨(R Z521 u67 67),(R u115 (R u107 Z1786 107) 115),Z3596,(R Z521 u67 67)⟩,⟨Z926,Z2306,Z4048,Z926⟩,⟨(R u121 Z1261 121),(R (R Z2699 u100 100) u114 114),(R u121 Z1261 121),(R u121 Z1261 121)⟩,⟨Z1514,(R u59 (R u57 Z3012 57) 59),Z1514,Z1514⟩⟩,⟨⟨(R u6 Z641 6),(R u70 Z1940 70),Z3758,(R u6 Z641 6)⟩,⟨(R Z1025 u5 5),(R u48 Z2345 48),Z4075,(R Z1025 u5 5)⟩,⟨(R Z1374 u123 123),Z2767,(R Z1374 u123 123),(R Z1374 u123 123)⟩,⟨Z1539,(R (R Z3207 u122 122) u125 125),Z1539,Z1539⟩⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z1562,Z3245,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,⟨(R u70 Z667 70),(R u70 Z1949 70),Z3764,(R u70 Z667 70)⟩,⟨Z1045,(R (R Z2377 u106 106) u112 112),Z4085,Z1045⟩,⟨Z1381,Z2788,Z1381,Z1381⟩⟩,⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R Z1609 u64 64),(R Z3313 u112 112),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,⟨(R u48 Z746 48),(R u48 Z2025 48),Z3874,(R u48 Z746 48)⟩,⟨(R u7 Z1113 7),(R u48 Z2444 48),(R (R Z4112 u36 36) u100 100),(R u7 Z1113 7)⟩,⟨Z1419,(R u115 Z2839 115),Z1419,Z1419⟩⟩,⟨⟨Z453,(R u65 Z1682 65),Z3446,Z453⟩,⟨(R u50 Z849 50),(R u107 Z2214 107),Z4023,(R u50 Z849 50)⟩,⟨(R Z1210 u72 72),(R (R u115 Z2641 115) u123 123),(R Z1210 u72 72),(R Z1210 u72 72)⟩,⟨Z1482,Z2903,Z1482,Z1482⟩⟩,⟨⟨Z590,Z1880,Z3620,Z590⟩,⟨(R u115 Z939 115),(R Z2325 u125 125),Z4059,(R u115 Z939 115)⟩,⟨(R Z1317 u122 122),Z2733,(R Z1317 u122 122),(R Z1317 u122 122)⟩,⟨Z1520,(R (R Z3100 u122 122) u123 123),Z1520,Z1520⟩⟩⟩,⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z1566,(R (R Z3259 u123 123) u125 125),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,⟨(R u70 Z674 70),Z1958,Z3803,(R u70 Z674 70)⟩,⟨(R u6 Z1060 6),(R u48 Z2384 48),Z4089,(R u6 Z1060 6)⟩,⟨Z1389,(R Z2801 u114 114),Z1389,Z1389⟩⟩,⟨⟨(R u65 Z402 65),(R Z1613 u64 64),Z3320,(R u65 Z402 65)⟩,⟨(R u48 Z755 48),(R u121 (R u107 Z2102 107) 121),Z3878,(R u48 Z755 48)⟩,⟨(R u71 Z1146 71),(R (R u48 Z2461 48) u64 64),Z4158,(R u71 Z1146 71)⟩,⟨(R (R Z1450 u25 25) u61 61),(R u115 Z2845 115),(R (R Z1450 u25 25) u61 61),(R (R Z1450 u25 25) u61 61)⟩⟩,⟨⟨(R (R Z473 u66 66) u106 106),Z1693,Z3564,(R (R Z473 u66 66) u106 106)⟩,⟨Z873,(R (R u107 Z2221 107) u123 123),Z4031,Z873⟩,⟨(R u121 Z1249 121),(R (R u115 Z2646 115) u123 123),(R u121 Z1249 121),(R u121 Z1249 121)⟩,⟨Z1494,Z2910,Z1494,Z1494⟩⟩,⟨⟨Z609,Z1892,Z3708,Z609⟩,⟨Z987,Z2329,Z4063,Z987⟩,⟨(R Z1321 u122 122),(R Z2752 u125 125),(R Z1321 u122 122),(R Z1321 u122 122)⟩,⟨Z1526,(R (R (R Z3179 u58 58) u61 61) u64 64),Z1526,Z1526⟩⟩⟩,⟨⟨⟨(R u70 Z277 70),Z1575,Z3292,(R u70 Z277 70)⟩,⟨(R u71 Z714 71),(R u71 Z1999 71),Z3826,(R u71 Z714 71)⟩,⟨(R u70 Z1089 70),(R u48 Z2392 48),Z4099,(R u70 Z1089 70)⟩,⟨Z1404,Z2808,Z1404,Z1404⟩⟩,⟨⟨(R u65 Z411 65),Z1636,Z3339,(R u65 Z411 65)⟩,⟨(R u1 Z798 1),(R u121 Z2109 121),Z3882,(R u1 Z798 1)⟩,⟨(R u71 Z1153 71),(R u121 Z2531 121),Z4163,(R u71 Z1153 71)⟩,⟨Z1468,Z2859,Z1468,Z1468⟩⟩,⟨⟨(R u107 Z513 107),(R (R (R Z1744 u66 66) u106 106) u114 114),Z3570,(R u107 Z513 107)⟩,⟨(R (R Z896 u66 66) u114 114),(R u107 Z2259 107),(R (R Z4036 u36 36) u100 100),(R (R Z896 u66 66) u114 114)⟩,⟨(R u121 Z1257 121),(R u115 Z2680 115),(R u121 Z1257 121),(R u121 Z1257 121)⟩,⟨Z1511,(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125),Z1511,Z1511⟩⟩,⟨⟨(R Z627 u69 69),(R Z1904 u69 69),Z3715,(R Z627 u69 69)⟩,⟨Z1002,(R u42 Z2335 42),Z4072,Z1002⟩,⟨(R Z1370 u123 123),(R u50 Z2758 50),(R Z1370 u123 123),(R Z1370 u123 123)⟩,⟨Z1534,Z3204,Z1534,Z1534⟩⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z1581,Z3301,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,⟨(R u71 Z727 71),(R u71 Z2004 71),Z3861,(R u71 Z727 71)⟩,⟨(R u70 Z1099 70),Z2424,(R (R Z4108 u36 36) u100 100),(R u70 Z1099 70)⟩,⟨Z1411,(R u115 Z2833 115),Z1411,Z1411⟩⟩,⟨⟨(R u42 Z428 42),(R u65 Z1673 65),Z3384,(R u42 Z428 42)⟩,⟨(R u65 Z832 65),(R u107 Z2201 107),Z4017,(R u65 Z832 65)⟩,⟨Z1172,(R u115 Z2623 115),Z4167,Z1172⟩,⟨(R Z1478 u125 125),(R Z2880 u64 64),(R Z1478 u125 125),(R Z1478 u125 125)⟩⟩,⟨⟨Z569,(R u115 (R u107 Z1789 107) 115),Z3615,Z569⟩,⟨(R u115 Z928 115),Z2309,Z4049,(R u115 Z928 115)⟩,⟨(R (R Z1291 u25 25) u58 58),Z2700,(R (R Z1291 u25 25) u58 58),(R (R Z1291 u25 25) u58 58)⟩,⟨Z1516,Z3095,Z1516,Z1516⟩⟩,⟨⟨(R u6 Z647 6),(R u70 Z1941 70),Z3759,(R u6 Z647 6)⟩,⟨Z1032,(R u42 Z2346 42),Z4076,Z1032⟩,⟨Z1375,Z2781,Z1375,Z1375⟩,⟨Z1540,(R (R Z3209 u122 122) u125 125),Z1540,Z1540⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z1563,Z3246,(R u65 Z31 65)⟩,⟨(R u70 Z668 70),(R u70 Z1950 70),Z3776,(R u70 Z668 70)⟩,⟨Z1048,(R (R Z2378 u106 106) u112 112),Z4086,Z1048⟩,⟨Z1383,Z2793,Z1383,Z1383⟩⟩,⟨⟨(R u1 Z373 1),(R Z1610 u64 64),(R Z3314 u112 112),(R u1 Z373 1)⟩,⟨(R u48 Z749 48),(R (R (R Z2059 u72 72) u100 100) u112 112),Z3875,(R u48 Z749 48)⟩,⟨(R u71 Z1139 71),(R (R u48 Z2456 48) u64 64),Z4136,(R u71 Z1139 71)⟩,⟨Z1420,Z2840,Z1420,Z1420⟩⟩,⟨⟨Z459,(R u65 Z1684 65),Z3456,Z459⟩,⟨(R u50 Z858 50),(R (R u107 Z2217 107) u123 123),Z4027,(R u50 Z858 50)⟩,⟨(R Z1212 u72 72),(R (R u115 Z2642 115) u123 123),(R Z1212 u72 72),(R Z1212 u72 72)⟩,⟨Z1485,Z2907,Z1485,Z1485⟩⟩,⟨⟨Z599,Z1883,Z3661,Z599⟩,⟨(R u115 Z942 115),(R Z2326 u125 125),Z4060,(R u115 Z942 115)⟩,⟨(R Z1318 u122 122),(R Z2747 u125 125),(R Z1318 u122 122),(R Z1318 u122 122)⟩,⟨Z1522,(R (R Z3101 u122 122) u123 123),Z1522,Z1522⟩⟩⟩,⟨⟨⟨(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100),Z1569,(R (R Z3260 u123 123) u125 125),(R (R (R (R Z189 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u70 Z676 70),(R u7 Z1962 7),Z3806,(R u70 Z676 70)⟩,⟨(R u6 Z1063 6),(R u48 Z2385 48),(R (R Z4090 u36 36) u100 100),(R u6 Z1063 6)⟩,⟨Z1392,(R Z2802 u114 114),Z1392,Z1392⟩⟩,⟨⟨(R u65 Z403 65),Z1617,Z3328,(R u65 Z403 65)⟩,⟨(R u48 Z758 48),(R u121 (R u107 Z2104 107) 121),Z3879,(R u48 Z758 48)⟩,⟨(R u71 Z1148 71),(R u121 (R u115 Z2525 115) 121),Z4159,(R u71 Z1148 71)⟩,⟨(R (R Z1451 u25 25) u61 61),(R u115 Z2849 115),(R (R Z1451 u25 25) u61 61),(R (R Z1451 u25 25) u61 61)⟩⟩,⟨⟨Z474,(R u50 (R u42 Z1701 42) 50),Z3566,Z474⟩,⟨Z876,(R (R u107 Z2222 107) u123 123),Z4032,Z876⟩,⟨(R u121 Z1251 121),Z2647,(R u121 Z1251 121),(R u121 Z1251 121)⟩,⟨Z1497,(R u121 Z2942 121),Z1497,Z1497⟩⟩,⟨⟨Z616,Z1895,Z3710,Z616⟩,⟨Z995,(R u48 (R u42 Z2330 42) 48),Z4064,Z995⟩,⟨Z1322,Z2753,Z1322,Z1322⟩,⟨Z1528,(R (R (R Z3180 u58 58) u61 61) u64 64),Z1528,Z1528⟩⟩⟩,⟨⟨⟨(R u70 Z278 70),Z1576,Z3294,(R u70 Z278 70)⟩,⟨(R u71 Z720 71),(R u71 Z2000 71),Z3827,(R u71 Z720 71)⟩,⟨(R u70 Z1091 70),(R u107 Z2419 107),Z4100,(R u70 Z1091 70)⟩,⟨Z1405,Z2810,Z1405,Z1405⟩⟩,⟨⟨Z417,Z1637,Z3341,Z417⟩,⟨(R u65 Z824 65),(R (R u42 (R Z2138 u41 41) 42) u58 58),Z3883,(R u65 Z824 65)⟩,⟨(R u71 Z1155 71),(R u121 Z2532 121),Z4164,(R u71 Z1155 71)⟩,⟨Z1471,Z2862,Z1471,Z1471⟩⟩,⟨⟨(R u107 Z516 107),(R (R (R (R Z1745 u66 66) u100 100) u106 106) u114 114),Z3574,(R u107 Z516 107)⟩,⟨(R (R Z897 u66 66) u114 114),(R (R Z2297 u41 41) u61 61),Z4045,(R (R Z897 u66 66) u114 114)⟩,⟨(R u121 Z1258 121),(R u115 Z2682 115),(R u121 Z1258 121),(R u121 Z1258 121)⟩,⟨Z1512,(R u59 (R u57 Z3000 57) 59),Z1512,Z1512⟩⟩,⟨⟨(R Z628 u69 69),Z1905,Z3733,(R Z628 u69 69)⟩,⟨Z1004,(R u48 (R u42 Z2340 42) 48),Z4073,Z1004⟩,⟨(R Z1371 u123 123),(R u50 Z2759 50),(R Z1371 u123 123),(R Z1371 u123 123)⟩,⟨Z1535,(R (R Z3205 u122 122) u125 125),Z1535,Z1535⟩⟩⟩,⟨⟨⟨(R u71 Z311 71),Z1584,Z3303,(R u71 Z311 71)⟩,⟨(R u71 Z729 71),Z2005,Z3866,(R u71 Z729 71)⟩,⟨(R u70 Z1100 70),(R u107 Z2425 107),(R (R Z4109 u36 36) u100 100),(R u70 Z1100 70)⟩,⟨Z1414,Z2835,Z1414,Z1414⟩⟩,⟨⟨(R u42 Z434 42),(R u65 Z1676 65),Z3386,(R u42 Z434 42)⟩,⟨(R u65 Z837 65),(R u107 Z2203 107),Z4018,(R u65 Z837 65)⟩,⟨Z1178,(R u115 Z2624 115),Z1178,Z1178⟩,⟨(R Z1479 u125 125),(R Z2881 u64 64),(R Z1479 u125 125),(R Z1479 u125 125)⟩⟩,⟨⟨Z577,Z1852,Z3617,Z577⟩,⟨(R u115 Z931 115),Z2311,Z4050,(R u115 Z931 115)⟩,⟨(R (R Z1292 u25 25) u58 58),(R (R Z2721 u49 49) u61 61),(R (R Z1292 u25 25) u58 58),(R (R Z1292 u25 25) u58 58)⟩,⟨Z1517,Z3096,Z1517,Z1517⟩⟩,⟨⟨Z656,(R u70 Z1944 70),Z3760,Z656⟩,⟨Z1035,Z2363,Z4077,Z1035⟩,⟨Z1376,Z2782,Z1376,Z1376⟩,⟨Z1549,Z3211,Z1549,Z1549⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z1564,Z3247,(R u65 Z32 65)⟩,⟨(R u70 Z670 70),(R u70 Z1951 70),Z3778,(R u70 Z670 70)⟩,⟨(R Z1051 u69 69),(R (R Z2381 u106 106) u112 112),Z4087,(R Z1051 u69 69)⟩,⟨Z1386,Z2794,Z1386,Z1386⟩⟩,⟨⟨(R u65 Z396 65),(R Z1611 u64 64),Z3317,(R u65 Z396 65)⟩,⟨Z751,(R (R (R Z2062 u72 72) u100 100) u112 112),Z3876,Z751⟩,⟨(R u71 Z1142 71),(R (R u48 Z2458 48) u64 64),Z4138,(R u71 Z1142 71)⟩,⟨Z1421,(R u115 Z2843 115),Z1421,Z1421⟩⟩,⟨⟨(R (R Z469 u66 66) u106 106),(R u65 Z1685 65),Z3510,(R (R Z469 u66 66) u106 106)⟩,⟨(R u50 Z860 50),(R (R u107 Z2219 107) u123 123),Z4028,(R u50 Z860 50)⟩,⟨(R Z1213 u72 72),(R (R u115 Z2644 115) u123 123),(R Z1213 u72 72),(R Z1213 u72 72)⟩,⟨Z1488,Z2908,Z1488,Z1488⟩⟩,⟨⟨(R Z601 u5 5),Z1889,Z3663,(R Z601 u5 5)⟩,⟨(R Z945 u67 67),(R Z2327 u125 125),Z4061,(R Z945 u67 67)⟩,⟨(R Z1319 u122 122),(R Z2748 u125 125),(R Z1319 u122 122),(R Z1319 u122 122)⟩,⟨Z1523,(R (R Z3102 u122 122) u123 123),Z1523,Z1523⟩⟩⟩,⟨⟨⟨(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100),Z1570,(R (R Z3263 u123 123) u125 125),(R (R (R (R Z190 u66 66) u67 67) u72 72) u100 100)⟩,⟨(R u70 Z677 70),(R u71 Z1993 71),Z3823,(R u70 Z677 70)⟩,⟨(R u6 Z1077 6),(R u48 Z2386 48),Z4097,(R u6 Z1077 6)⟩,⟨Z1402,(R Z2805 u114 114),Z1402,Z1402⟩⟩,⟨⟨(R u65 Z405 65),Z1634,Z3333,(R u65 Z405 65)⟩,⟨(R (R Z787 u72 72) u112 112),(R u121 (R u107 Z2106 107) 121),Z3880,(R (R Z787 u72 72) u112 112)⟩,⟨(R u71 Z1150 71),(R u121 (R u115 Z2528 115) 121),Z4160,(R u71 Z1150 71)⟩,⟨Z1460,(R u115 Z2850 115),Z1460,Z1460⟩⟩,⟨⟨(R u107 Z507 107),(R u50 (R u42 Z1710 42) 50),Z3568,(R u107 Z507 107)⟩,⟨Z882,Z2223,Z4033,Z882⟩,⟨(R u121 Z1252 121),(R u50 Z2660 50),(R u121 Z1252 121),(R u121 Z1252 121)⟩,⟨Z1509,(R u121 Z2943 121),Z1509,Z1509⟩⟩,⟨⟨Z622,(R Z1900 u69 69),Z3712,Z622⟩,⟨Z1000,(R u48 Z2332 48),(R (R Z4065 u36 36) u100 100),Z1000⟩,⟨(R Z1343 u25 25),(R u50 Z2754 50),(R Z1343 u25 25),(R Z1343 u25 25)⟩,⟨Z1531,(R (R (R Z3181 u58 58) u61 61) u64 64),Z1531,Z1531⟩⟩⟩,⟨⟨⟨(R u70 Z279 70),Z1578,Z3295,(R u70 Z279 70)⟩,⟨(R u71 Z723 71),(R u71 Z2002 71),Z3829,(R u71 Z723 71)⟩,⟨(R u70 Z1093 70),(R u107 Z2420 107),Z4101,(R u70 Z1093 70)⟩,⟨Z1408,Z2815,Z1408,Z1408⟩⟩,⟨⟨Z421,Z1639,Z3372,Z421⟩,⟨(R u65 Z828 65),(R (R u42 (R Z2140 u41 41) 42) u58 58),Z4015,(R u65 Z828 65)⟩,⟨(R u71 Z1156 71),(R (R u50 (R Z2562 u49 49) 50) u58 58),Z4165,(R u71 Z1156 71)⟩,⟨(R Z1476 u125 125),Z2866,(R Z1476 u125 125),(R Z1476 u125 125)⟩⟩,⟨⟨(R u107 Z519 107),(R u115 Z1784 115),Z3589,(R u107 Z519 107)⟩,⟨Z898,(R (R Z2299 u41 41) u61 61),Z4047,Z898⟩,⟨(R u121 Z1260 121),Z2691,(R u121 Z1260 121),(R u121 Z1260 121)⟩,⟨Z1513,(R u59 (R u57 Z3003 57) 59),Z1513,Z1513⟩⟩,⟨⟨(R u6 Z638 6),(R u70 Z1938 70),Z3735,(R u6 Z638 6)⟩,⟨Z1019,(R u48 (R u42 Z2341 42) 48),Z4074,Z1019⟩,⟨(R Z1372 u123 123),(R u50 Z2764 50),(R Z1372 u123 123),(R Z1372 u123 123)⟩,⟨Z1538,(R (R Z3206 u122 122) u125 125),Z1538,Z1538⟩⟩⟩,⟨⟨⟨(R u71 Z312 71),Z1585,Z3308,(R u71 Z312 71)⟩,⟨(R u71 Z730 71),Z2011,Z3868,(R u71 Z730 71)⟩,⟨(R u70 Z1102 70),(R u107 Z2427 107),(R (R Z4110 u36 36) u100 100),(R u70 Z1102 70)⟩,⟨Z1416,(R u115 Z2837 115),Z1416,Z1416⟩⟩,⟨⟨(R u42 Z437 42),(R u65 Z1679 65),Z3390,(R u42 Z437 42)⟩,⟨Z840,(R u107 Z2205 107),Z4019,Z840⟩,⟨Z1181,(R u115 Z2626 115),Z1181,Z1181⟩,⟨(R Z1480 u125 125),(R Z2883 u64 64),(R Z1480 u125 125),(R Z1480 u125 125)⟩⟩,⟨⟨Z578,(R Z1874 u5 5),Z3618,Z578⟩,⟨(R u115 Z933 115),Z2317,(R (R Z4051 u36 36) u100 100),(R u115 Z933 115)⟩,⟨(R (R Z1293 u25 25) u58 58),(R (R Z2722 u49 49) u61 61),(R (R Z1293 u25 25) u58 58),(R (R Z1293 u25 25) u58 58)⟩,⟨Z1518,Z3097,Z1518,Z1518⟩⟩,⟨⟨(R u70 Z661 70),(R u70 Z1946 70),Z3762,(R u70 Z661 70)⟩,⟨Z1039,Z2365,(R (R Z4078 u36 36) u100 100),Z1039⟩,⟨Z1378,Z2783,Z1378,Z1378⟩,⟨Z1550,(R u59 Z3230 59),Z1550,Z1550⟩⟩⟩⟩⟩
  exact refute (finish_target 5 217 (init4 good) p1859804 ok1859804)
