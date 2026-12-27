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
private def s2467496 : Store4 := (node (node (node (node (node (node (lf 155653) (lf 3342667) (lf 155653) (lf 155653)) (lf 128105521225897) (lf 140200551833759) (lf 16175145129)) (node (node (lf 1695903) (lf 3539327) (lf 1695903) (lf 1695903)) (lf 62126769446953) (lf 1477237857751449668) (lf 16175194347)) (node (node (lf 119309428007061) (lf 10200743953) (lf 119309428007061) (lf 119309428007061)) (lf 31339772715033) (lf 1794259) (lf 141304224653533)) (node (node (lf 4362346525) (lf 131953610063926) (lf 4362346525) (lf 4362346525)) (lf 33539064504365) (lf 138553297944732) (lf 3391763))) (node (node (node (lf 303109) (lf 3440993) (lf 303109) (lf 303109)) (lf 129204361715875) (lf 106115691389105) (lf 130307900334251)) (node (node (lf 10134659219) (lf 12214902838) (lf 10134659219) (lf 10134659219)) (lf 12148170899) (lf 129206509461699) (lf 9372026984762365821102)) (node (node (lf 102815008792731) (lf 15704342545) (lf 102815008792731) (lf 102815008792731)) (lf 106115288719541) (lf 14967005383) (lf 141304358756543)) (node (node (lf 15235113123) (lf 136352327729216) (lf 15235113123) (lf 15235113123)) (lf 103916399665325) (lf 1144036915530023070) (lf 3227941))) (node (node (node (lf 2751668233) (lf 3211631) (lf 2751668233) (lf 2751668233)) (lf 12684992683) (lf 5033730115) (lf 68726792478797)) (node (node (lf 3556974613) (lf 16912523388) (lf 3556974613) (lf 3556974613)) (lf 103916265447573) (lf 14027432133) (lf 9445818464107210014928)) (node (node (lf 6241624093) (lf 10201366552) (lf 6241624093) (lf 6241624093)) (lf 136902151184553) (lf 12765570287955624935450) (lf 1157564759124410608)) (node (node (lf 810740302977712260) (lf 138554169589866) (lf 810740302977712260) (lf 810740302977712260)) (lf 1564735) (lf 1603340847951945796) (lf 3473717))) (node (node (node (lf 1679517) (lf 3539321) (lf 1679517) (lf 1679517)) (lf 12819243183) (lf 6778560579) (lf 1135039063399416012)) (node (node (lf 10671562903) (lf 12885426183) (lf 10671562903) (lf 10671562903)) (lf 105015642841239) (lf 14966972619) (lf 141303956185273)) (node (node (lf 6375858207) (lf 139649252048936) (lf 6375858207) (lf 6375858207)) (lf 103916399648923) (lf 8389369947) (lf 3514795)) (node (lf 1384489) (lf 96114251522628260181950494) (lf 130857454813350) (lf 3440961)))) (node (node (node (node (lf 1335429) (lf 3375445) (lf 1335429) (lf 1335429)) (lf 8560118005452542083208) (lf 9371806279240076607646) (lf 1925227)) (node (node (lf 139273) (lf 1106053) (lf 139273) (lf 139273)) (lf 106114751783081) (lf 1477237857751433224) (lf 17114734831)) (node (node (lf 7969822186296669536392) (lf 12080021521) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 35737953542169) (lf 14698569875) (lf 140754468831420)) (node (node (lf 106113677893785) (lf 105565599039546) (lf 106113677893785) (lf 106113677893785)) (lf 68723570860061) (lf 6376087631) (lf 3277079))) (node (node (node (lf 1351813) (lf 3539297) (lf 1351813) (lf 1351813)) (lf 1053937981860438178) (lf 106115557171377) (lf 1071986469458690218)) (node (node (lf 10403111059) (lf 12885991488) (lf 10403111059) (lf 10403111059)) (lf 12550824099) (lf 1053955576194228418) (lf 62129722499121)) (node (node (lf 102815008776339) (lf 16643981329) (lf 102815008776339) (lf 102815008776339)) (lf 106115288719529) (lf 122060287918278) (lf 140754602934462)) (node (node (lf 55528088969251) (lf 128657491050586) (lf 55528088969251) (lf 55528088969251)) (lf 139100906021021) (lf 193520355475536) (lf 3260711))) (node (node (node (lf 237585) (lf 3375473) (lf 237585) (lf 237585)) (lf 15906250925) (lf 15235326147) (lf 62129722662957)) (node (node (lf 99516339658901) (lf 1105937) (lf 99516339658901) (lf 99516339658901)) (lf 828761849185206420) (lf 15906480325) (lf 9445818464106941382832)) (node (node (lf 14832345243) (lf 138548666662936) (lf 14832345243) (lf 14832345243)) (lf 9150449853405433495704) (lf 121510733439179) (lf 1157563659344281792)) (node (node (lf 88858040197222780681601030) (lf 139654083887216) (lf 88858040197222780681601030) (lf 88858040197222780681601030)) (lf 69823350956091) (lf 13134568226422339960868) (lf 3408183))) (node (node (node (lf 385041) (lf 3391869) (lf 385041) (lf 385041)) (lf 16040452267) (lf 6778626117) (lf 1135039063399170220)) (node (node (lf 12282224791) (lf 819207) (lf 12282224791) (lf 12282224791)) (lf 855785096552530070) (lf 16040845519) (lf 140754200363192)) (node (node (lf 14966595743) (lf 119858847760436) (lf 14966595743) (lf 14966595743)) (lf 105015911211163) (lf 6241869853) (lf 3227913)) (node (lf 89464347826477860678582308) (lf 140200686117051) (lf 1908841) (lf 3547567)))) (node (node (node (node (lf 1597575) (lf 3490133) (lf 1597575) (lf 1597575)) (lf 32438747504683) (lf 96716463925156082222497824) (lf 1630363545496281162)) (node (node (lf 1187977) (lf 1187973) (lf 1187977) (lf 1187977)) (lf 132504104607917) (lf 58829979607107) (lf 140203907735727)) (node (node (lf 50029859676187) (lf 12482723857) (lf 50029859676187) (lf 50029859676187)) (lf 66524279119897) (lf 22817570836) (lf 2089087)) (node (node (lf 2617548835) (lf 131953878499386) (lf 2617548835) (lf 2617548835)) (lf 68723839311917) (lf 8523603999) (lf 3424537))) (node (node (node (lf 188423) (lf 3457381) (lf 188423) (lf 188423)) (lf 3288703013) (lf 7121298999747529801888) (lf 1941613)) (node (node (lf 14161240211) (lf 1089636) (lf 14161240211) (lf 14161240211)) (lf 1387141674337476644) (lf 7315529805) (lf 13577312605488510795824)) (node (node (lf 837756402579759250) (lf 17046683665) (lf 837756402579759250) (lf 837756402579759250)) (lf 136901614297257) (lf 122059885166742) (lf 141304359002305)) (node (node (lf 55528894308389) (lf 139652607492186) (lf 55528894308389) (lf 55528894308389)) (lf 139101174472877) (lf 193520221159456) (lf 3457321))) (node (node (node (lf 9887797121271134814212) (lf 3482023) (lf 9887797121271134814212) (lf 9887797121271134814212)) (lf 1433647) (lf 14161633475) (lf 68726792429613)) (node (node (lf 810733705035423876) (lf 11274616839) (lf 810733705035423876) (lf 810733705035423876)) (lf 3825655831) (lf 6376005711) (lf 1728691)) (node (node (lf 12684861589) (lf 102265856147496) (lf 12684861589) (lf 12684861589)) (lf 34638710399003) (lf 122610245001371) (lf 3219847)) (node (lf 100616656707747) (lf 69823350956079) (lf 16040927431) (lf 3359035))) (node (node (node (lf 9961593105864873607174) (lf 3506557) (lf 9961593105864873607174) (lf 9961593105864873607174)) (lf 8781505959783715651750) (lf 13691822212) (lf 62129856929839)) (node (node (lf 31338296188937) (lf 16107044871) (lf 31338296188937) (lf 31338296188937)) (lf 1515577) (lf 7583965263) (lf 2072701)) (node (node (lf 12819095703) (lf 136351522422836) (lf 12819095703) (lf 12819095703)) (lf 855787295844155546) (lf 8389369933) (lf 3260685)) (node (lf 89464347826477860678565896) (lf 140200686117039) (lf 8121032805) (lf 3375433)))) (node (node (node (node (lf 873787397950718084) (lf 3440987) (lf 873787397950718084) (lf 873787397950718084)) (lf 102816082665643) (lf 11806208975238511067168) (lf 131407546245347)) (node (node (lf 1204243) (lf 11275378728) (lf 1204243) (lf 1204243)) (lf 8855301943827497320592) (lf 120410282221763) (lf 140203773485263)) (node (node (lf 50031738740763) (lf 14630469649) (lf 50031738740763) (lf 50031738740763)) (lf 66524279021593) (lf 14564352199) (lf 69826438225983)) (node (node (lf 15235063971) (lf 119859653066816) (lf 15235063971) (lf 15235063971)) (lf 106115557187765) (lf 140202699612367) (lf 3162395))) (node (node (node (lf 1237127) (lf 3391851) (lf 1237127) (lf 1237127)) (lf 7315234853) (lf 9445602264933327044768) (lf 62129722712109)) (node (node (lf 1677893651) (lf 16107217008) (lf 1677893651) (lf 1677893651)) (lf 11363464596172608667668) (lf 14027432139) (lf 141303419363561)) (node (node (lf 1946378261) (lf 100065759117336) (lf 1946378261) (lf 1946378261)) (lf 136902151184565) (lf 52233044189211) (lf 141304224751857)) (node (node (lf 99517145063587) (lf 16912449636) (lf 99517145063587) (lf 99517145063587)) (lf 7084401006900703232156) (lf 15772442819) (lf 3211569))) (node (node (node (lf 1286277) (lf 3424633) (lf 1286277) (lf 1286277)) (lf 4228243495) (lf 5167947843) (lf 139104127639757)) (node (node (lf 10256632915856606773254) (lf 12214255623) (lf 10256632915856606773254) (lf 10256632915856606773254)) (lf 105015777091763) (lf 14027448523) (lf 1040439)) (node (node (lf 2214846487) (lf 128654135607336) (lf 2214846487) (lf 2214846487)) (lf 1414164371814563866) (lf 990912328639266970) (lf 3350935)) (node (lf 11745419427) (lf 69823216705591) (lf 16040878247) (lf 3244351))) (node (node (node (lf 1302663) (lf 3408255) (lf 1302663) (lf 1302663)) (lf 62126769446959) (lf 1630403) (lf 69826438324271)) (node (node (lf 10330428900450345598984) (lf 16912449543) (lf 10330428900450345598984) (lf 10330428900450345598984)) (lf 66524279136309) (lf 925777) (lf 208915598639164)) (node (node (lf 2214846489) (lf 105565330604086) (lf 2214846489) (lf 2214846489)) (lf 35738222026805) (lf 139103053766861) (lf 3244303)) (node (lf 128105521160359) (lf 140200551866551) (lf 66528037642281) (lf 3490121))))) (node (node (node (node (node (lf 286725) (lf 3391821) (lf 286725) (lf 286725)) (lf 6789194545579406164104) (lf 7084410014100092207262) (lf 16712016041)) (node (node (lf 1695919) (lf 57349) (lf 1695919) (lf 1695919)) (lf 91880723694654925561987088) (lf 1477224662940811272) (lf 140203907735787)) (node (node (lf 6789122479188201341064) (lf 10201735192) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 66524279136297) (lf 1728707) (lf 141304224522429)) (node (node (lf 4362346521) (lf 136351656640566) (lf 4362346521) (lf 4362346521)) (lf 33539064504349) (lf 1135028616763637916) (lf 3162391))) (node (node (node (lf 565253) (lf 3473761) (lf 565253) (lf 565253)) (lf 129205167055019) (lf 141300197744825) (lf 131407411962027)) (node (node (lf 10403094675) (lf 12482723845) (lf 10403094675) (lf 10403094675)) (lf 12550856883) (lf 129207314800843) (lf 1974385)) (node (node (lf 102814874558611) (lf 15704662122) (lf 102814874558611) (lf 102814874558611)) (lf 101717107974313) (lf 14967005335) (lf 140203773386943)) (node (node (lf 8338730055520019054755) (lf 138551351017536) (lf 8338730055520019054755) (lf 8338730055520019054755)) (lf 103916399665309) (lf 6376104017) (lf 3162407))) (node (node (node (lf 79790579942186610048679940) (lf 3285391) (lf 79790579942186610048679940) (lf 79790579942186610048679940)) (lf 15906218155) (lf 5033746499) (lf 68726792478765)) (node (node (lf 3557007381) (lf 17046683653) (lf 3557007381) (lf 3557007381)) (lf 6936804533563976614036) (lf 14832771277) (lf 9445818464107210014896)) (node (node (lf 10805813403) (lf 128653061865496) (lf 10805813403) (lf 10805813403)) (lf 136902151184537) (lf 1558297154224209946) (lf 1157564759124410560)) (node (node (lf 810742502000967812) (lf 139653681234026) (lf 810742502000967812) (lf 810742502000967812)) (lf 35738356244535) (lf 1603340847951945764) (lf 3506485))) (node (node (node (lf 1679533) (lf 3187075) (lf 1679533) (lf 1679533)) (lf 16040468655) (lf 630853) (lf 1135039063399415980)) (node (node (lf 12282175639) (lf 12886007872) (lf 12282175639) (lf 12282175639)) (lf 100617327796375) (lf 16040714443) (lf 141303956054201)) (node (node (lf 10805829787) (lf 100067638165556) (lf 10805829787) (lf 10805829787)) (lf 103916399583387) (lf 6241869853) (lf 3547567)) (node (lf 26940786663461) (lf 106115691405495) (lf 127558517047462) (lf 3473729)))) (node (node (node (node (lf 1597573) (lf 3391829) (lf 1597573) (lf 1597573)) (lf 8560118009301034123400) (lf 1581121) (lf 61030211084363)) (node (node (lf 270353) (lf 139269) (lf 270353) (lf 270353)) (lf 132503030849705) (lf 1663051) (lf 16175194319)) (node (node (lf 7969822190145161576584) (lf 12080783412) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 66524816023605) (lf 6241689621) (lf 140754468700348)) (node (node (lf 725166411895472272) (lf 119859250413626) (lf 725166411895472272) (lf 725166411895472272)) (lf 35738221977645) (lf 8523604059) (lf 3326231))) (node (node (node (lf 1613957) (lf 3375461) (lf 1613957) (lf 1613957)) (lf 1053944579064430763) (lf 141300197728441) (lf 1071986469458493610)) (node (node (lf 12013723795) (lf 14630469637) (lf 12013723795) (lf 12013723795)) (lf 12550824083) (lf 1053962173398212802) (lf 13577312605488510992464)) (node (node (lf 120407194820755) (lf 16644186232) (lf 120407194820755) (lf 120407194820755)) (lf 106115288719513) (lf 122060287918230) (lf 140203706269886)) (node (node (lf 55528894275619) (lf 131956025983066) (lf 55528894275619) (lf 55528894275619)) (lf 106115557138605) (lf 193520355475488) (lf 3309863))) (node (node (node (lf 368657) (lf 3408241) (lf 368657) (lf 368657)) (lf 12684992677) (lf 13624729795) (lf 68727060930637)) (node (node (lf 702645114753925252) (lf 1187975) (lf 702645114753925252) (lf 702645114753925252)) (lf 846776247694688404) (lf 15906611405) (lf 9445818463007429755056)) (node (node (lf 10805813397) (lf 139648178307096) (lf 10805813397) (lf 10805813397)) (lf 9150449853405299277976) (lf 121510733439131) (lf 3162371)) (node (node (lf 10846928731713944436742) (lf 138555109113976) (lf 10846928731713944436742) (lf 10846928731713944436742)) (lf 35738356211759) (lf 16040927459) (lf 3424567))) (node (node (node (lf 647185) (lf 3416479) (lf 647185) (lf 647185)) (lf 12819226791) (lf 112163408068740) (lf 1957999)) (node (node (lf 6715326495144419672198) (lf 1106020) (lf 6715326495144419672198) (lf 6715326495144419672198)) (lf 828762948696850582) (lf 8781650092566125297862) (lf 140754200232120)) (node (node (lf 10671579287) (lf 12080414772) (lf 10671579287) (lf 10671579287)) (lf 102816351084699) (lf 761933) (lf 3178765)) (node (lf 89464347790445215167578120) (lf 106115691372719) (lf 66528037642341) (lf 3211591)))) (node (node (node (node (lf 1335443) (lf 3539285) (lf 1335443) (lf 1335443)) (lf 58827831877675) (lf 11806208975238779568176) (lf 1630363545496281130)) (node (node (lf 1319057) (lf 10200743941) (lf 1319057) (lf 1319057)) (lf 132504104607913) (lf 12175328513094859710530) (lf 17114718443)) (node (node (lf 32437539397651) (lf 12483436602) (lf 32437539397651) (lf 32437539397651)) (lf 35737953443865) (lf 186923151294484) (lf 8523735135)) (node (node (lf 11208532131) (lf 136351925076026) (lf 11208532131) (lf 11208532131)) (lf 68723839311901) (lf 14967070927) (lf 3473689))) (node (node (node (lf 319495) (lf 3506533) (lf 319495) (lf 319495)) (lf 4094042157) (lf 9445602264933595545776) (lf 62129722712165)) (node (node (lf 7748434236364146507923) (lf 15704342533) (lf 7748434236364146507923) (lf 7748434236364146507923)) (lf 1387141674337476628) (lf 7315497029) (lf 13577312605488242360368)) (node (node (lf 981871590655615122) (lf 17046839422) (lf 981871590655615122) (lf 981871590655615122)) (lf 136901614297241) (lf 16711884953) (lf 141304358969585)) (node (node (lf 55528894341157) (lf 15704342628) (lf 55528894341157) (lf 55528894341157)) (lf 139101174472861) (lf 1925347) (lf 3506473))) (node (node (node (lf 1286289) (lf 3539313) (lf 1286289) (lf 1286289)) (lf 3288719403) (lf 15235375299) (lf 139104396091627)) (node (node (lf 1237015) (lf 11275395112) (lf 1237015) (lf 1237015)) (lf 34638307581975) (lf 5302214727) (lf 15168323762)) (node (node (lf 14832345237) (lf 105564391079976) (lf 14832345237) (lf 14832345237)) (lf 11584834534455803985946) (lf 999920078253867210) (lf 3227907)) (node (lf 11342766243) (lf 69823350956063) (lf 16040927399) (lf 3391803))) (node (node (node (lf 1302673) (lf 3539325) (lf 1302673) (lf 1302673)) (lf 1450033) (lf 1630279) (lf 69826572574799)) (node (node (lf 10330320810210796666888) (lf 16107233392) (lf 10330320810210796666888) (lf 10330320810210796666888)) (lf 35737953558581) (lf 663629) (lf 68726792364093)) (node (node (lf 14966579351) (lf 138550545711156) (lf 14966579351) (lf 14966579351)) (lf 846779546229620890) (lf 8389369885) (lf 3326221)) (node (lf 128104447402149) (lf 140200686117023) (lf 66527500738601) (lf 3408201)))) (node (node (node (node (lf 1089541) (lf 3318163) (lf 1089541) (lf 1089541)) (lf 102815948431523) (lf 11806208974138999439392) (lf 131407546245323)) (node (node (lf 1543675923) (lf 12080021509) (lf 1543675923) (lf 1543675923)) (lf 12282405043) (lf 129206375243971) (lf 140203773485231)) (node (node (lf 50031738707987) (lf 14630920282) (lf 50031738707987) (lf 50031738707987)) (lf 94300641436780481776877592) (lf 14967054535) (lf 1720444884026638398)) (node (node (lf 11476983971) (lf 12885721152) (lf 11476983971) (lf 11476983971)) (lf 106115557187757) (lf 140202699612319) (lf 3195163))) (node (node (node (lf 1368199) (lf 3441003) (lf 1368199) (lf 1368199)) (lf 7315365933) (lf 9445602263833815416992) (lf 68726792478821)) (node (node (lf 3556941843) (lf 16643981317) (lf 3556941843) (lf 3556941843)) (lf 103916265447603) (lf 13758980293) (lf 141303419347177)) (node (node (lf 4093878299) (lf 102264782405656) (lf 4093878299) (lf 4093878299)) (lf 101716973658265) (lf 51133398212635) (lf 141304224751809)) (node (node (lf 99517413499043) (lf 17046683748) (lf 99517413499043) (lf 99517413499043)) (lf 9298023808194401632412) (lf 15772442787) (lf 3375413))) (node (node (node (lf 1417349) (lf 3449251) (lf 1417349) (lf 1417349)) (lf 7449600047) (lf 565315) (lf 139104127639725)) (node (node (lf 100615582834835) (lf 12214919222) (lf 100615582834835) (lf 100615582834835)) (lf 105015777091751) (lf 14966989007) (lf 2039929)) (node (node (lf 6375612447) (lf 131952670539816) (lf 6375612447) (lf 6375612447)) (lf 105016045559987) (lf 999919527894007962) (lf 3416479)) (node (lf 12282290339) (lf 69823216705583) (lf 15235342503) (lf 3309887))) (node (node (node (lf 1433735) (lf 3441023) (lf 1433735) (lf 1433735)) (lf 35737416605737) (lf 1695943) (lf 13503521126143666798638)) (node (node (lf 10330428900450345582600) (lf 16912539772) (lf 10330428900450345582600) (lf 10330428900450345582600)) (lf 35737953558569) (lf 114912791199888) (lf 1711436585126035516)) (node (node (lf 4362346527) (lf 119858981978166) (lf 4362346527) (lf 4362346527)) (lf 35738222026797) (lf 139103053766813) (lf 3260687)) (node (lf 128104447402121) (lf 140200551866543) (lf 7584161833) (lf 3539273))))) (node (node (node (node (node (lf 9518817198302440767492) (lf 3440973) (lf 9518817198302440767492) (lf 9518817198302440767492)) (lf 8560118009301034123428) (lf 9371810785588751483038) (lf 136905372803241)) (node (node (lf 927837191354318982) (lf 1105925) (lf 927837191354318982) (lf 927837191354318982)) (lf 91882494582086001678942224) (lf 1477237857080344584) (lf 132507192090831)) (node (node (lf 7969714099905612644488) (lf 11274616849) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 66524279136281) (lf 1728659) (lf 139104127525053)) (node (node (lf 87045020344130017658339344) (lf 138550679928886) (lf 87045020344130017658339344) (lf 87045020344130017658339344)) (lf 68723570860085) (lf 138553297830044) (lf 3211543))) (node (node (node (lf 1122437) (lf 3490145) (lf 1122437) (lf 1122437)) (lf 129205167022243) (lf 141300197744817) (lf 131407411765419)) (node (node (lf 12013707411) (lf 12483338298) (lf 12013707411) (lf 12013707411)) (lf 12282388643) (lf 129207314768067) (lf 62129856946257)) (node (node (lf 120407060603027) (lf 16107044881) (lf 120407060603027) (lf 120407060603027)) (lf 101717107974297) (lf 14161600663) (lf 140754603065566)) (node (node (lf 1351717) (lf 139650862661696) (lf 1351717) (lf 1351717)) (lf 139100906021045) (lf 6376005665) (lf 3211559))) (node (node (node (lf 684626317392527492) (lf 3309935) (lf 684626317392527492) (lf 684626317392527492)) (lf 11879686309) (lf 13356277955) (lf 68727060930661)) (node (node (lf 99516071190675) (lf 17046741118) (lf 99516071190675) (lf 99516071190675)) (lf 846777897163571364) (lf 15906513101) (lf 8892402629997261095088)) (node (node (lf 10537361557) (lf 131951596797976) (lf 10537361557) (lf 10537361557)) (lf 136901614182553) (lf 122610379350219) (lf 1157564759124345024)) (node (node (lf 810742502202318980) (lf 136355548954736) (lf 810742502202318980) (lf 810742502202318980)) (lf 35738356244527) (lf 1603338648727093284) (lf 3522869))) (node (node (node (lf 918828892453732484) (lf 3219847) (lf 918828892453732484) (lf 918828892453732484)) (lf 11745452199) (lf 6778626117) (lf 1080994218401956012)) (node (node (lf 10671546515) (lf 14630469639) (lf 10671546515) (lf 10671546515)) (lf 105015642742935) (lf 14966972615) (lf 136904835801273)) (node (node (lf 10805829783) (lf 102266661453876) (lf 10805829783) (lf 10805829783)) (lf 105015911276715) (lf 6241869901) (lf 3383707)) (node (lf 57728185999399) (lf 106115691405487) (lf 130857454583974) (lf 3506497)))) (node (node (node (node (lf 1204359) (lf 3424597) (lf 1204359) (lf 1204359)) (lf 8560118009301034107016) (lf 35738356260913) (lf 61030211084331)) (node (node (lf 401425) (lf 1187845) (lf 401425) (lf 401425)) (lf 132504104607919) (lf 58829979623499) (lf 16175194287)) (node (node (lf 7969822190145161560200) (lf 12214255633) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 31339638497305) (lf 22817767492) (lf 1153060608667254972)) (node (node (lf 864779649745649808) (lf 12483067962) (lf 864779649745649808) (lf 864779649745649808)) (lf 35738221977629) (lf 6376087583) (lf 3375385))) (node (node (node (lf 1105927) (lf 3391845) (lf 1105927) (lf 1105927)) (lf 3288703019) (lf 141300197728417) (lf 1062978719843958954)) (node (node (lf 14161207443) (lf 14630821978) (lf 14161207443) (lf 14161207443)) (lf 6863008549520194945170) (lf 1679437) (lf 13577312605488510992432)) (node (node (lf 120409073901723) (lf 16912449553) (lf 120409073901723) (lf 120409073901723)) (lf 136902151184567) (lf 118761350283414) (lf 141304359002361)) (node (node (lf 29140078370853) (lf 136354072559706) (lf 29140078370853) (lf 29140078370853)) (lf 106115557138589) (lf 1585318752055590944) (lf 3408169))) (node (node (node (lf 630801) (lf 3441009) (lf 630801) (lf 630801)) (lf 15906218149) (lf 14161600707) (lf 68727060930605)) (node (node (lf 810731505810817156) (lf 10200743943) (lf 810731505810817156) (lf 810731505810817156)) (lf 846777897163456660) (lf 8707854109071898132676) (lf 1859795)) (node (node (lf 12684894365) (lf 98967321215016) (lf 12684894365) (lf 12684894365)) (lf 1531963) (lf 121510733373595) (lf 3187075)) (node (node (lf 10846928735012546469894) (lf 139654620758136) (lf 10846928735012546469894) (lf 10846928735012546469894)) (lf 35738356211743) (lf 15638225095) (lf 3178809))) (node (node (node (lf 385055) (lf 3441021) (lf 385055) (lf 385055)) (lf 16040452263) (lf 13222035588) (lf 69826572574827)) (node (node (lf 1253401) (lf 15704342535) (lf 1253401) (lf 1253401)) (lf 855785096552431766) (lf 1712209) (lf 136904768684216)) (node (node (lf 12819095707) (lf 128654940913716) (lf 12819095707) (lf 12819095707)) (lf 855787295844221098) (lf 1024093) (lf 3195149)) (node (lf 89464347826474012186542088) (lf 106115691372703) (lf 7584161893) (lf 3227975)))) (node (node (node (node (lf 1597587) (lf 3359067) (lf 1597587) (lf 1597587)) (lf 58827831894059) (lf 11806208975238779568160) (lf 13355938164705535279146)) (node (node (lf 1450129) (lf 10201636888) (lf 1450129) (lf 1450129)) (lf 7084346957107568115856) (lf 120410416455883) (lf 16040943823)) (node (node (lf 50029725442067) (lf 12885426193) (lf 50029725442067) (lf 50029725442067)) (lf 66524816023593) (lf 186923151294484) (lf 8523735103)) (node (node (lf 11476967587) (lf 138550948364346) (lf 11476967587) (lf 11476967587)) (lf 68723570810925) (lf 17114587355) (lf 3490073))) (node (node (node (lf 581639) (lf 3539301) (lf 581639) (lf 581639)) (lf 7315267629) (lf 9445602264933595545760) (lf 68727060930667)) (node (node (lf 1220629) (lf 15704563818) (lf 1220629) (lf 1220629)) (lf 1387139475112755220) (lf 7315628109) (lf 13577312604388730732592)) (node (node (lf 981886983952629915) (lf 92369177608216) (lf 981886983952629915) (lf 981886983952629915)) (lf 106115288703145) (lf 16644776088) (lf 141304358969537)) (node (node (lf 88255274378863047984037892) (lf 16107044964) (lf 88255274378863047984037892) (lf 88255274378863047984037892)) (lf 139100905971885) (lf 1859779) (lf 3522857))) (node (node (node (lf 1417361) (lf 3252619) (lf 1417361) (lf 1417361)) (lf 3288719399) (lf 8338874188302428700867) (lf 132507057873101)) (node (node (lf 30238247673875) (lf 12080021511) (lf 30238247673875) (lf 30238247673875)) (lf 3691307031) (lf 6375989319) (lf 1040505)) (node (node (lf 14832607389) (lf 119858042454056) (lf 14832607389) (lf 14832607389)) (lf 1414164371881812010) (lf 999920078253867162) (lf 3252619)) (node (lf 11745435815) (lf 34638576148527) (lf 15637995687) (lf 3440955))) (node (node (node (lf 1433745) (lf 3359103) (lf 1433745) (lf 1433745)) (lf 35737416622121) (lf 1468216364241534982) (lf 69826572574767)) (node (node (lf 10330428900450345598996) (lf 16643981319) (lf 10330428900450345598996) (lf 10330428900450345598996)) (lf 31339772813353) (lf 7583965261) (lf 208915598770268)) (node (node (lf 14966841503) (lf 139650057355316) (lf 14966841503) (lf 14966841503)) (lf 855786745484361882) (lf 8389369933) (lf 3162383)) (node (lf 101716705222823) (lf 105015911309487) (lf 7047258153) (lf 3424585)))) (node (node (node (node (lf 73733) (lf 3375457) (lf 73733) (lf 73733)) (lf 129205167038635) (lf 106115691421881) (lf 131407546245291)) (node (node (lf 1812111379) (lf 12080685108) (lf 1812111379) (lf 1812111379)) (lf 12550840499) (lf 129207314784459) (lf 17114718415)) (node (node (lf 10404224882845128286226) (lf 819217) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 94300641405253634983526424) (lf 14967054487) (lf 141304358887647)) (node (node (lf 12013854883) (lf 128655746220096) (lf 12013854883) (lf 12013854883)) (lf 106115557187741) (lf 17114587343) (lf 3277083))) (node (node (node (lf 1630343) (lf 3457387) (lf 1630343) (lf 1630343)) (lf 11879686315) (lf 1597507) (lf 59930565189709)) (node (node (lf 29139004497941) (lf 16644087928) (lf 29139004497941) (lf 29139004497941)) (lf 103915996995733) (lf 14832738507) (lf 132507057856689)) (node (node (lf 4093911069) (lf 105563317338136) (lf 4093911069) (lf 4093911069)) (lf 136901614280873) (lf 1558297154291458122) (lf 141304224686273)) (node (node (lf 99517413531813) (lf 131957099724906) (lf 99517413531813) (lf 99517413531813)) (lf 9298010295745849426076) (lf 59930430971973) (lf 3391797))) (node (node (node (lf 1679493) (lf 3473785) (lf 1679493) (lf 1679493)) (lf 11879702699) (lf 6778560579) (lf 139104396091597)) (node (node (lf 10268893331) (lf 12482723847) (lf 10268893331) (lf 10268893331)) (lf 105015777091735) (lf 16040730831) (lf 206716307046456)) (node (node (lf 2080595991) (lf 136350717116456) (lf 2080595991) (lf 2080595991)) (lf 105016045559979) (lf 1810525) (lf 3449251)) (node (lf 12282355879) (lf 69823216705567) (lf 16040648871) (lf 3350935))) (node (node (node (lf 1695879) (lf 3473791) (lf 1695879) (lf 1695879)) (lf 62125695672361) (lf 5436383241) (lf 13503584177088541343790)) (node (node (lf 119307280507029) (lf 17046683655) (lf 119307280507029) (lf 119307280507029)) (lf 35737953558553) (lf 131955422773392) (lf 1711436585126035516)) (node (node (lf 35736342732825) (lf 12214632502) (lf 35736342732825) (lf 35736342732825)) (lf 35738222026781) (lf 138553297944780) (lf 3293455)) (node (lf 128104984289445) (lf 140200551866527) (lf 8121032745) (lf 3162443))))) (node (node (node (node (node (lf 1204357) (lf 3457357) (lf 1204357) (lf 1204357)) (lf 8560081976655523119240) (lf 9371810785588483047582) (lf 136355549880488)) (node (node (lf 1187857) (lf 1089543) (lf 1187857) (lf 1187857)) (lf 91882494649641645491191824) (lf 1477237857751449608) (lf 132507192090799)) (node (node (lf 7969822190145161576596) (lf 11275477032) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 35737953542185) (lf 14698569923) (lf 140754468831452)) (node (node (lf 106113677910169) (lf 139650191573046) (lf 106113677910169) (lf 106113677910169)) (lf 68723570860077) (lf 1826911) (lf 3227927))) (node (node (node (lf 1220741) (lf 3514795) (lf 1220741) (lf 1220741)) (lf 837765199746654370) (lf 141300197744801) (lf 1071986469458690250)) (node (node (lf 14161191059) (lf 12885426181) (lf 14161191059) (lf 14161191059)) (lf 12282388627) (lf 981897982156300482) (lf 62129856716849)) (node (node (lf 120409073885339) (lf 16107315312) (lf 120409073885339) (lf 120409073885339)) (lf 136901614297269) (lf 14966907031) (lf 140754603065534)) (node (node (lf 29139809902627) (lf 14630551642) (lf 29139809902627) (lf 29139809902627)) (lf 139100906021037) (lf 6241787937) (lf 3227943))) (node (node (node (lf 756683911430455428) (lf 3342703) (lf 756683911430455428) (lf 756683911430455428)) (lf 12685025453) (lf 13624713411) (lf 62129722662989)) (node (node (lf 99516339626131) (lf 1187847) (lf 99516339626131) (lf 99516339626131)) (lf 846777897163571348) (lf 14832738501) (lf 9445818464107209818288)) (node (node (lf 12684861595) (lf 136349643374616) (lf 12684861595) (lf 12684861595)) (lf 7084382990303170461848) (lf 122610379350171) (lf 1157564758855909568)) (node (node (lf 1368103) (lf 138554572243056) (lf 1368103) (lf 1368103)) (lf 35738356244511) (lf 1603340847750348836) (lf 3359031))) (node (node (node (lf 253969) (lf 3375485) (lf 253969) (lf 253969)) (lf 12819226795) (lf 827461) (lf 1135037413930401964)) (node (node (lf 12282159251) (lf 14630838362) (lf 12282159251) (lf 12282159251)) (lf 855785096552530086) (lf 16040714439) (lf 140754200363224)) (node (node (lf 12819112095) (lf 105565196386356) (lf 12819112095) (lf 12819112095)) (lf 105015911276699) (lf 8389369947) (lf 3211529)) (node (lf 26940786647049) (lf 106115691405471) (lf 130857051930790) (lf 3522881)))) (node (node (node (node (lf 1335431) (lf 3473749) (lf 1335431) (lf 1335431)) (lf 1400875) (lf 35737953509409) (lf 61030076604459)) (node (node (lf 663569) (lf 1089553) (lf 663569) (lf 663569)) (lf 106114751766697) (lf 58829979639883) (lf 140203907735759)) (node (node (lf 1269787) (lf 12215001142) (lf 1269787) (lf 1269787)) (lf 66524279119913) (lf 22817767444) (lf 139104060407996)) (node (node (lf 1335331) (lf 128655343566906) (lf 1335331) (lf 1335331)) (lf 68723839311925) (lf 8523604047) (lf 3408153))) (node (node (node (lf 73735) (lf 3424613) (lf 73735) (lf 73735)) (lf 7315234859) (lf 141300197630113) (lf 1071985919098699946)) (node (node (lf 12013756563) (lf 819205) (lf 12013756563) (lf 12013756563)) (lf 1482805) (lf 6241787981) (lf 111225344864161882050265136)) (node (node (lf 120409073868947) (lf 16912621692) (lf 120409073868947) (lf 120409073868947)) (lf 101717107875993) (lf 122060287819926) (lf 141304359002353)) (node (node (lf 55528357437477) (lf 138553095848026) (lf 55528357437477) (lf 55528357437477)) (lf 139101174472885) (lf 193520355377184) (lf 3424553))) (node (node (node (lf 237573) (lf 3457393) (lf 237573) (lf 237573)) (lf 15906349229) (lf 15235342531) (lf 68726792429645)) (node (node (lf 810733704834072708) (lf 10201653272) (lf 810733704834072708) (lf 810733704834072708)) (lf 1499191) (lf 1695823) (lf 1859763)) (node (node (lf 14832378013) (lf 100066832859176) (lf 14832378013) (lf 14832378013)) (lf 34638710399019) (lf 122610245066955) (lf 3195139)) (node (node (lf 10846928735012479320070) (lf 139654889193596) (lf 10846928735012479320070) (lf 10846928735012479320070)) (lf 69823350956087) (lf 15638225063) (lf 3277113))) (node (node (node (lf 647199) (lf 3473789) (lf 647199) (lf 647199)) (lf 16040583343) (lf 112163408068740) (lf 62129856929871)) (node (node (lf 31338296188951) (lf 15704580202) (lf 31338296188951) (lf 31338296188951)) (lf 855784546461073558) (lf 663631) (lf 1153058409375531192)) (node (node (lf 14966579355) (lf 131953475846196) (lf 14966579355) (lf 14966579355)) (lf 855787295844221082) (lf 761885) (lf 3244301)) (node (lf 89464347826477860678582280) (lf 140200686117047) (lf 62129454227497) (lf 3342663)))) (node (node (node (node (lf 1597603) (lf 3391835) (lf 1597603) (lf 1597603)) (lf 58827831861283) (lf 11806208975238779502624) (lf 1630363545428901930)) (node (node (lf 1712273) (lf 11274616837) (lf 1712273) (lf 1712273)) (lf 8855234388183685070992) (lf 129206509478091) (lf 16040943791)) (node (node (lf 50031738724379) (lf 12886089792) (lf 50031738724379) (lf 50031738724379)) (lf 66524816023577) (lf 14967054547) (lf 8523604031)) (node (node (lf 12013838499) (lf 139650460008506) (lf 12013838499) (lf 12013838499)) (lf 68723570810909) (lf 14967070879) (lf 3522841))) (node (node (node (lf 1122439) (lf 3359083) (lf 1122439) (lf 1122439)) (lf 4094009381) (lf 9445602264933595480224) (lf 62129722712141)) (node (node (lf 29138736029715) (lf 16107044869) (lf 29138736029715) (lf 29138736029715)) (lf 1387141674136010772) (lf 100344827939109294114947140) (lf 132507192107185)) (node (node (lf 1286173) (lf 98966247473176) (lf 1286173) (lf 1286173)) (lf 106115288703129) (lf 1794139) (lf 141304358904001)) (node (node (lf 95119098552483) (lf 16643981412) (lf 95119098552483) (lf 95119098552483)) (lf 139100905971869) (lf 1859747) (lf 3178801))) (node (node (node (lf 1679505) (lf 3408249) (lf 1679505) (lf 1679505)) (lf 7449485359) (lf 1613893) (lf 132507057873069)) (node (node (lf 10256632912558071889926) (lf 12080701492) (lf 10256632912558071889926) (lf 10256632912558071889926)) (lf 11437260579666835849238) (lf 7449862223) (lf 991287)) (node (node (lf 2214846491) (lf 11275108392) (lf 2214846491) (lf 2214846491)) (lf 1414164371881811994) (lf 999920078253801626) (lf 3285391)) (node (lf 12282306727) (lf 34638576148511) (lf 16040878279) (lf 3522875))) (node (node (node (lf 1695889) (lf 3383707) (lf 1695889) (lf 1695889)) (lf 62125695688745) (lf 13893165251) (lf 69826438324303)) (node (node (lf 10330428896601853558792) (lf 16644104312) (lf 10330428896601853558792) (lf 10330428896601853558792)) (lf 31339772813337) (lf 7583965261) (lf 208915598770236)) (node (node (lf 1318945) (lf 102266795671606) (lf 1318945) (lf 1318945)) (lf 1548349) (lf 8389369885) (lf 3211535)) (node (lf 128104984289447) (lf 105015911309471) (lf 8121098345) (lf 3457353)))) (node (node (node (node (lf 172037) (lf 3408225) (lf 172037) (lf 172037)) (lf 102816082649251) (lf 141300197744829) (lf 130307900334283)) (node (node (lf 1234000593027235859) (lf 12214255621) (lf 1234000593027235859) (lf 1234000593027235859)) (lf 12148170915) (lf 120410416439491) (lf 17114718383)) (node (node (lf 10404368998033204142098) (lf 1187940) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 94300641436780481776779288) (lf 14564253847) (lf 141304358887615)) (node (node (lf 12013887651) (lf 131954281152576) (lf 12013887651) (lf 12013887651)) (lf 139101174472891) (lf 17114587295) (lf 3211553))) (node (node (node (lf 1122313) (lf 3162479) (lf 1122313) (lf 1122313)) (lf 11611234469) (lf 4765294659) (lf 59930565189677)) (node (node (lf 1946361877) (lf 16912449541) (lf 1946361877) (lf 1946361877)) (lf 99517816152213) (lf 15906480331) (lf 141303419314353)) (node (node (lf 4093878293) (lf 119856968712216) (lf 4093878293) (lf 4093878293)) (lf 136901614280857) (lf 1558297154291458074) (lf 141303956250817)) (node (node (lf 774711505958748292) (lf 136355146301546) (lf 774711505958748292) (lf 774711505958748292)) (lf 9298023808193998979228) (lf 59930162274341) (lf 3424565))) (node (node (node (lf 1417373) (lf 3506553) (lf 1417373) (lf 1417373)) (lf 11879702695) (lf 5167947843) (lf 139104396091565)) (node (node (lf 100615985504407) (lf 12483354682) (lf 100615985504407) (lf 100615985504407)) (lf 101717107859607) (lf 13893198023) (lf 141303956185305)) (node (node (lf 6375596055) (lf 138549740404776) (lf 6375596055) (lf 6375596055)) (lf 105016045559963) (lf 761947) (lf 3482023)) (node (lf 6715398561535624495238) (lf 96114251527134608588390430) (lf 130857454813382) (lf 3408193))) (node (node (node (lf 1433759) (lf 3506559) (lf 1433759) (lf 1433759)) (lf 62126769446957) (lf 7047094281) (lf 13503584176538449985582)) (node (node (lf 119309428007063) (lf 17046757502) (lf 119309428007063) (lf 119309428007063)) (lf 66524816023607) (lf 131955422757008) (lf 1711436585126035516)) (node (node (lf 2214830105) (lf 128655075131446) (lf 2214830105) (lf 2214830105)) (lf 68723839311931) (lf 121510666272924) (lf 3326223)) (node (lf 128105521160357) (lf 140200551833775) (lf 16712081641) (lf 3195211))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x274617c82ff12cd 0xb224e9c30b12f1 0x75c2f149d58372 0x2766071852c93af) (w 0x21b24edc1d30bc5 0x277e37a89dd8eba 0x278608780b50165 0x1dda4f1c77700e1)) (q (w 0x14038874f10ca 0x279e24f845493cb 0x19144f4c38f0ded 0x275e36789d693d7) (w 0x27b625185990aa5 0x27be32d865900c9 0x1daa3e3c8770f8d 0x27c6028874b10c6))) (q (q (w 0x129431649f3800a 0x1d2c00249f58b72 0x1db63a8876c93ef 0x1dde3bb89f980a2) (w 0x27ee34d86990109 0x1924fec1a50345 0x18a4317824f097e 0xaa4155801893ff)) (q (w 0x280e1d489ee9403 0x27c2502c57900c9 0x1b4a4f8c0050366 0x1d7c4184a078b66) (w 0x282e09785549413 0x28361fe859f0e55 0x20b4507c86b10ad 0x284e39787249423)))) (q (q (q (w 0x8641b84a158d1e 0x1b441b08554942f 0x286e25f87069433 0x6250ec4bf0ab1) (w 0x1ccc3924a1f8b6e 0x288e13780849443 0x1842512c877106d 0x1a043174a278c76)) (q (w 0x74c30185e29453 0x28b631986129457 0x212517c2250c5d 0x288a518c69f09ce) (w 0x12f450d4a2389ce 0x28ce23385c49437 0xbaa51ac3850561 0x10ea51bc29b064e))) (q (q (w 0x283c3de4a39875e 0x28ee34486c8941f 0x8451ec5c5115d 0x21543f64a3f8046) (w 0x22ba520c7790fdb 0x1cfc3744a438be6 0x22ba523c339148b 0x60c4534a498bea)) (q (w 0x293642e86dc9497 0x12143fcc7610ff1 0xad444d4a4f90be 0x20b451e4a518672) (w 0x1d6c4058510947b 0x9540f887ad14a7 0x740018883039e 0x29560118021003e))))) (q (q (q (q (w 0xad252bc32d0dd5 0x295252cc021003e 0x3643c487570f52 0x574000888305aa) (w 0x1d943e84a5581de 0x294652886e88fa3 0x295252dc32d0dd1 0x21543d34a499492)) (q (w 0x295615280188f4f 0x221400d8a5d854e 0x28f63ad8a3c94bf 0x14c2530c5610df1) (w 0x216c4264a638b2a 0x19144574a6590b2 0x29a643b887494cf 0x1bb2535ca090f81))) (q (q (w 0x21ac4054a6d867a 0x1f0a538c7f314df 0x29d64088a73904e 0x21444074a77856a) (w 0x29ee2888a799062 0xbaa53ec7611021 0xad253fc29b0646 0x1ea40e54a818f7a)) (q (w 0xb5406c87890eae 0x57400180011106 0xec403240039492 0xb562ca87288397) (w 0x1d5e1a082930415 0x156a3c4c7630f89 0x19ac2f047a9894a 0x2926149843a8f8b)))) (q (q (q (w 0x1442541c5970a61 0x2a163e187611022 0x2a2644d8a87856a 0x2a2e14d832105d1) (w 0xad4011801f1509 0xfbc5458a859136 0x1b544618183114e 0x14aa546c021003e)) (q (w 0x2a3444f4a8f8b0e 0x2a3607780d30dae 0xcf437487351495 0x2a4619c86e89497) (w 0x740f68a3d0f59 0x2a2251ec0230042 0x8400f86031496 0x17a43744a4b8046))) (q (q (w 0x2a24549c339147a 0x225c0c188a70e6a 0x7c36c88c31496 0x1442525c0230042) (w 0x275a544c023003e 0x180c1758a5f08f2 0x22da52fc33103ae 0x2a4c51e873f0bf6)) (q (w 0x225c0c188a7150a 0x7c525889f14be 0xc07780d30042 0x21a2001ca8d1176) (w 0x11e42984a3d90d6 0x2a1634487269497 0xbb2546c6d71175 0x15b428a4a938652)))))) (q (q (q (q (q (w 0x180c1a086e8952b 0x164c251855a952f 0x1ec63af87b09533 0x1be254dc7c103da) (w 0xc9c1744a9d86fe 0x1a743924a9f8536 0x2a8e15182e89543 0x10d2552c3a506dd)) (q (w 0xdba553c3af0642 0x1842554c2a3073e 0x16bc2d586a90a76 0x22cc34888b70832) (w 0x16544fd80851156 0x19ac2c3859f0b3a 0x223444287270e52 0xa042ff88b68d53))) (q (q (w 0x17a4010801d03e2 0x2aae14e836e93f7 0x1e3c3ad880b1511 0x216442d87e0955b) (w 0x1e664318798955f 0x1e52558c75d10b1 0x2ad642f8ab3904e 0x20b255bc65f00c9)) (q (w 0x2aee3f98ab990d6 0xb4407d8a530f1d 0x2af6011801f003a 0x17fc24484f9116d) (w 0x8c00e85e9157f 0x8400f8a509583 0x2af60018abc94a3 0x1baa561c86b0f79)))) (q (q (q (w 0x2af444f4ac58672 0x2b1e56187de957b 0x1b9a564c3270dd5 0x157c28a4acb8bfe) (w 0x3ec3c7875b1016 0x2b36011801f003a 0xc4c567ca5f112d 0x19d40384ad1914e)) (q (w 0x1d9443a871b0ce6 0x162c2b085ab103a 0x1cfc45f88c3116e 0x220c568873b0e6a) (w 0x2082445cacd1116 0x2b4e2d88ad18eba 0x145427c8ad5901a 0x181445b855f15af))) (q (q (w 0x7c18988970dd2 0x21256cc2f10046 0x162c2d54adb84d6 0xddc0fb843295bb) (w 0xc3415b86e9112e 0xfbc54f82ed1136 0x207c3e18add1186 0x202c408875b0ec2)) (q (w 0x2b64453855f0a2a 0x7c56682f11116 0xc06980230042 0x47c3c387550ef2) (w 0x3643c287510f36 0x44418abd059e 0x7de45d804f02ba 0x3ec15c8ac30f1d))))) (q (q (q (q (w 0x1d56010801f003a 0x226c3aa830d159d 0x7dc1e08351153e 0x47400180d31176) (w 0x3643c287510f36 0x44418abd059e 0x230a0fbc04f02ba 0x75c53f488b8daa)) (q (w 0x22dc2fc8897159b 0x226c36a88c30e5e 0x10541bf8379117e 0xe145304ad98dba) (w 0x1cc454588bf1136 0x229c36a88c307de 0x21a43f0885f15b2 0x1e543ad875d0ec2))) (q (q (w 0x7407d878f0f22 0x2b3444d4ad9803e 0x2b7618c8311112e 0x290c44b4ad995b2) (w 0x217c17486dd0646 0x1e5444d87610536 0x7c00e80fb0eaa 0xd441e0800301a6)) (q (w 0x1e143a8879b023a 0x57444182cf01b2 0x226a1a8c001009e 0xbc418882e90536) (w 0x2b641a8c3c106a2 0x47c08e800301a6 0x3643c287510f36 0x44418abd059e)))) (q (q (q (w 0x13e0fb804f02ba 0x2140aec59d1541 0x221435483ff0802 0x1aa636a88c3111a) (w 0x1d4654583ef1115 0x296444d86a9114e 0x20dc3de87e11042 0x1e443b2875b0eba)) (q (w 0x7407d878d0f1e 0x13c1a88add003e 0xc0698abd03ee 0x13e55c87ac8007) (w 0xfe41b741f78b8a 0x75c2f043518546 0x1d561f18aa28d53 0x225a3b2c9dd1019))) (q (q (w 0x27743df47858c06 0x1e6e1f78a8a8f1b 0x171241bc65d156d 0x28ca445c0230042) (w 0x1e3437c4a4394f6 0x2ade13584049547 0x1eba55eca691055 0x1d8c3da47af90b6)) (q (w 0x2b6643081ed0f6b 0xdd256ec3af0e15 0xc9c3764adf825e 0x161c239853095c3) (w 0x22dc27c85af0906 0x22fc45587390a02 0x1fdc28a856d0abe 0x1d743af880b1042))))))) (q (q (q (q (q (q (w 0x1e3c3c887930eb6 0x7c00e818301f6 0x1bd2241c0d30046 0x20343ae886d14ce) (w 0x8c00f856d0a2a 0x2b8e14d8a0694cf 0x299e45f8a67116d 0x120c453873b0e7e)) (q (w 0xddc38588be8907 0x145420a855d0ada 0x1d6c3ae880b0fc2 0x60c07d878f0f22) (w 0x2b96011801f003a 0x14542af82d51155 0xb563c7875b1016 0x8c010801f150d))) (q (q (w 0xd5c3ae87d4950f 0x226c45182b90f7e 0x1c2c1bb83af073e 0x7c2ae856d117e) (w 0x1fcc56042b98042 0x1d6c3b087c314a2 0x1454528c80b1022 0x229c011801f0572)) (q (w 0x2a0444d42b995ca 0x227c3c78a9f0eb6 0x740c183cf01f6 0x2a061e08021003e) (w 0x230a528ca511511 0x60c54080fb05aa 0xae41e08a51114e 0x8c00f801d0906)))) (q (q (q (w 0x207a001c00301a6 0x145215cc80b10d6 0x15b456b42d595aa 0x227a241c8bf116e) (w 0x294617e8313159e 0x7c39d873f0905 0x294445344838046 0x2aec24444838906)) (q (w 0x22dc45784f91116 0x1ba42f4888b8c0a 0x8c00e8313112e 0x2b7445f4a5185e2) (w 0x2afa540c55d0ada 0x1454405875b0fe6 0x8c00f801d1502 0x1ba42f48a51114e))) (q (q (w 0x222c44b4a5185e2 0x17a4528889b061a 0xbc4011801d0dd2 0x34c00180ef0906) (w 0x3be1c283568007 0x120e03887590efd 0x1d66011801f1529 0x29223bfc0031519)) (q (w 0x60c07d488b866a 0xc5c00f801d155a 0x1c92524c0031176 0x1d4444d4a518d12) (w 0x227c52488a701a6 0x1d4600188bb0efe 0x22ec3a88311150d 0x17a451f40038006))))) (q (q (q (q (w 0x1eb43ad882d0ea3 0x7452f889703da 0x71c2f480d30042 0x34c36c889f146e) (w 0x224c19f85330dda 0xa040f8477f8006 0x1cb43998a66947f 0x14cc375877f1186)) (q (w 0x1dfe0018893067e 0x2982524c33f0dd5 0x165445f88ab071e 0x297e36c88c30e5a) (w 0x1404289855f1155 0x8c00f8a5f0a56 0x1d743b0886d1022 0x229c15a87bf0f86))) (q (q (w 0x7c1998343113e 0x1dfc44d80d30042 0x297e00188930a66 0x1d463af88310ea1) (w 0x1bb452c8a678f82 0x14cc52f877f1136 0x297e45d80031126 0x20c43af87c10569)) (q (w 0x1eb44fd86e69503 0x225c15a87bd0eb6 0x7c1a18345114e 0x14cc3bf889b0042) (w 0xad23dec0031126 0x14cc3de86ef14ce 0xc4498021003e 0x28823bfc77f1136)))) (q (q (q (w 0x1d4440747bd8d06 0x297c3bf47519512 0x14cc376477f9176 0x297e001889313f7) (w 0x4240a581670319 0x221400d80470216 0xc44980d3111a 0x1f3418e81e10dbe)) (q (w 0x35c54f87830e9a 0x220c20582d1113e 0x297c00180d30002 0x22ec3bf82f11136) (w 0x1e0c43187cc863b 0xc7416880d70636 0x1dfc00180011106 0xe0eb82ea8003))) (q (q (w 0x1e1206bc2f114bd 0x299c15b431b860e 0x227c3aa88a3070a 0x229c39d88bf05a2) (w 0x8400f80d70636 0x22ec00082f101a6 0xbc437440018efe 0x22ec3bf80010ea2)) (q (w 0x35e2d985de8003 0x215a168c33f0dd1 0x176c369431b94de 0xbaa3a8c531063b) (w 0x1a2c2ef477f83b6 0x1f3642887f68f0b 0x10ca3fbc1d105d5 0xebc16348838526)))))) (q (q (q (q (q (w 0x297e1f78728914f 0x4c2502c57b1409 0x154c29880a90af6 0x256a533c5010ab6) (w 0x10407d4a878bea 0xec45024a8d861a 0x1c2a556c7070e12 0x17d44584abf8766)) (q (w 0x2a1e54389b49583 0x1b2a567c5f51375 0x15402b80970cce 0x17ec2f6895695ab) (w 0x77a543ca8715af 0x11e42ef85e30d1a 0x11ec3c24ae5802e 0x1ca41f98a228f0b))) (q (q (w 0x286c2534ae78e4a 0x2bae19482e695d3 0x2bb634681d90bc1 0x72a577c5010b05) (w 0x75c10541cb8766 0x3aa579c32915e3 0x12ec23740ab8156 0x218c3fe446f888e)) (q (w 0x6c418682b48ffb 0xf2438d4af58182 0x2be653585c295ef 0x27ca57dc1b115ea) (w 0x45c08d8491091a 0x84c10b853f0a7a 0x2ba42a4870695fb 0x2a6257fc6d308a2)))) (q (q (q (w 0x29e42864a998a02 0x20ba581c5c11603 0xaca582c5c113be 0xe3c37c4b078182) (w 0x2c2e1f784389613 0x2c364388a7d0a1d 0x249a587c5eb124d 0x2c2c4874b118d96)) (q (w 0x2c5631d86f49627 0x17024fbc74d13ed 0x2c660608b1794f6 0x17c458dc4670b81) (w 0x2c7e36a8932963b 0x2baa590c0c10a1d 0x75c4874b2383ae 0xfa421b4b258416))) (q (q (w 0x277e4ef8858964f 0xfbc594c6d7121d 0x2cb60d88a329657 0x142597cb2b0e4d) (w 0x1cbc51d4b318ed6 0xac2599c097012a 0x105259ac30b06f2 0x3042884b3786f2)) (q (w 0xbe458989169673 0x2c4e04a80930616 0x2cee0bd83cd0831 0x2cf611b82310835) (w 0x2ccc59fc6670d89 0x25402b80550d12 0x75c5944b41812e 0x1ddc0384b43840e))))) (q (q (q (q (w 0x1d3a5a2c1810eef 0x143d2874f90ca 0x5f405e80f4968f 0x20b42df8b1c9693) (w 0x170431989269697 0x17025a6c5e90c02 0x2d0a5a7c6330bd6 0x2540488b4b169a)) (q (w 0x2d0e41681a51246 0x2d045a5c6d91265 0x119c4058b38969b 0xcf41a2890b1206) (w 0x2d0c4958603041a 0x2d0e0d280950122 0x1c1a5a8c72d0e0d 0x2fc4f94b538e72))) (q (q (w 0x231c44680870172 0x2d5e31d86f696ab 0x2c425accb41124d 0x25c04a86310c66) (w 0x17fc39c86e89623 0x2d762ae850c96b7 0x18cc497892716a6 0x17d42e086310c76)) (q (w 0x20b4405892308ce 0x32a5a9cb43120e 0x224416282cd0542 0x79c07d4b5f80a6) (w 0x1d843f087950836 0x1b7442c885f0eba 0x17cc5b0c3190306 0x18f423485c096c7)))) (q (q (q (w 0xa7c150801896cb 0x2d45aa82c9087a 0x2d8c5aac8cb1122 0xddc1d7891716ca) (w 0x6a40d781a516be 0x3b42f981b11216 0xebc5b0891696c7 0xa6c5944b6186ee)) (q (w 0x20b45b1892296cf 0x2d0c4838b531256 0x40c0718b2896c7 0x14425b4c0930122) (w 0x240c2338b69016a 0x2d4c495880b16c6 0x24bc31d8b1c96c7 0x24ac416892316c6))) (q (q (w 0x1ca44994b6396a6 0x16ac1e083c90b0e 0x245c4898183082a 0xddc1d783a50e06) (w 0x1f844108b670596 0xbc449588590eba 0x1b725b3c55d1206 0x6945b34b6985e2)) (q (w 0x24ac2f98b6316d2 0x241c0d8890b16a6 0x1cf43324b679686 0xa6c385870f0692) (w 0x2dae02b80550596 0x1d3407c878301b1 0x106c3b583c703ce 0x60c1678051082a)))))))) (q (q (q (q (q (q (q (w 0xd2405c80bf1226 0xebc5b083a5122e 0x1e545b38b6b06ee 0x217c3ae87610fc2) (w 0x22340438b6910b2 0x240c178890b118e 0x6c40d78b6316ca 0x2d0c48385f3034a)) (q (w 0x248c4168b531256 0x18c42ae870e83cf 0x143a1a4c5c10a1a 0x1d343b580510ade) (w 0xd2423080050e96 0x2d94463888d010e 0x2d416080cb0132 0x248c029889103ce))) (q (q (w 0x24ac2f9890b1016 0x6bc0d48b5316c6 0x20b45a189070362 0xd262b686f483cf) (w 0x79c497874b8c76 0x2ca20f3c8691246 0x2d8c0f3874d864a 0x2d4c49581b11216)) (q (w 0x104a0f3cb43120e 0xca4101476183c6 0x24436b890f03ae 0xc6436e476b812a) (w 0x243c3cd80e31206 0x242c36a86d71266 0x1dac48381b10be6 0x75c101476b834a)))) (q (q (q (w 0xc5448380950122 0x1e0e36b890f05e2 0x1b742f485eb16b1 0x69436a89330f06) (w 0x1d6c42b876b122e 0x1b64487476b83ce 0xcc4416c9330f2b 0x17d4483820d1682)) (q (w 0x2442f485ed124e 0x1dac49581a5012a 0x244198820c9687 0x13cc5aa4b53812a) (w 0x122407d832716ab 0x6a402083131216 0x2d4c48381b1035e 0x1e3c0d28b4d121e))) (q (q (w 0x2d0c0f3875b0fe6 0x14cc481818308ce 0x3ea5a6c76b1256 0xc4c485848916aa) (w 0x6c40d781a90082 0x2d3430286e5120e 0x14cc23389030306 0x1d6c3f9878f034a)) (q (w 0x2d0c3b5892b03ce 0x2d4e27c86b4969b 0x13e43554b558502 0x2d86301890696b3) (w 0x2c625b1c63316aa 0x242c4818b1988ce 0x244106833d068a 0xa6c1624b65812a))))) (q (q (q (q (w 0x2d544834b67864e 0x249c3198b6316ca 0x212c0d28923169a 0x1dac49581e70eb6) (w 0x277441741e79686 0x15b42e086fd13bb 0xddc1d7892f0c76 0xce4299846716be)) (q (w 0x2d36301820c8dfb 0x242c0d889070682 0x2d0c0f389170dfa 0x69449180950122) (w 0x1f9a0f3c76b1256 0x1cbc38346fd8ec6 0x1f9e39787088ec7 0x24aa5a1c4a90ab5))) (q (q (w 0x12a42a94b5f8daa 0x2d960ed85e296c7 0x170a5b4c1db0bcd 0xc145924a119422) (w 0x2c9604a809105e2 0x143a5b5c33d0dd1 0x1bd23aec75d101a 0x2c3631d856d161a)) (q (w 0x290a5b6c3770e1d 0x79c05a85f108ce 0x1ce45884b6f9256 0x28cc31985e9124e) (w 0x203c3af88310b8e 0x24bc5b784670a22 0x79c49180b5161a 0x2c4439c892e8ebf)))) (q (q (q (w 0xcc417548318c76 0x2af655e85c2961b 0x2bc2588c5090261 0x2dbe04a80910662) (w 0x14325b8c707125d 0xa043564b7388ce 0x18cc418892696eb 0x151422984a69063)) (q (w 0x1dc02b862b0c52 0x68457f862696ef 0x2ddc1ae8227033e 0x1c9c39287090e0e) (w 0x2bfe03b807500aa 0x1cc02980b10265 0x2dde163890a8163 0x7ba5bcc1830b55))) (q (q (w 0x2dcc48f4b7b8502 0x2dfe1bb86f896fb 0x240a42ccad110b1 0x24417883170216) (w 0x16d450f4ad18126 0x2ca50fc8cb1122 0x161207fc10101fe 0x245a5c0c05700a6)) (q (w 0x24c17882ff1472 0x16cc3134b83812a 0xac45358a32970b 0x216c3e54b878362) (w 0x2e2627c85a88f97 0x1c25c5c0c10569 0x18c42e04a419482 0x1d6c4058b7c971b)))))) (q (q (q (q (q (w 0x15742c38b89103e 0x2e3e2ff86c896fb 0x2e4604b80950e72 0x25436487010d89) (w 0x17d457d4b93812e 0x241c481890b123e 0x2dbc29983270c62 0x17fc37386e90d96)) (q (w 0x1b64495890f0e72 0x2bee04b80950daa 0x14cc5244b959266 0x2df45ca8926972f) (w 0x16542bf4b7d9702 0x2df602b805316fa 0x1b1a5cac1b10b85 0x2e6604b80950d12))) (q (q (w 0xf04356866b0e4d 0x2e76087853e9737 0x25404987311615 0x11e452a86d29617) (w 0xccc0854a55943e 0x24c04880e3173f 0x2e8e322891e9743 0x28f440f4ba58dea)) (q (w 0xe3c2d586f9174f 0x21d443b88489753 0x21cc3c482b09093 0x2eae31886c690eb) (w 0x2eb63ad88690de9 0x2ebe49186830d8d 0x1be256ac09515a9 0xcb421c4bb1870a)))) (q (q (q (w 0x1cd404a809307de 0x1bfe5d186fe9767 0x1d225d1c6230451 0x1b5c4954bb58d12) (w 0xdd431284a8976f 0x287c00a812f0ab6 0x14c57746258da6 0x1cac2c1862500ae)) (q (w 0x2df403b805700a6 0x1d6c43486fe8b07 0x160e38185828c4b 0x243c1df8735176d) (w 0x1c0c2c182a3053a 0x156a2c1c05500a6 0x1b4425289f506d6 0x24ac1518b2886d7))) (q (q (w 0x1d6e50f86d28dff 0x1b4a577c54b025e 0x4cc05880131746 0x1bfc1b6836f15de) (w 0x1cc02a80530e56 0x2c62c18b7d00ea 0xaca2c1c6330b85 0x1cb42c246ff8f7e)) (q (w 0x2c602b80530162 0x2bbe00a812f1685 0x20925d1c6350de9 0x2c43944825904e) (w 0x209e3988a5e8163 0x2c9618c8b25120d 0x60c2d588590db9 0x2b4e0c18ad290b3))))) (q (q (q (q (w 0x287c5dcc0e71651 0x29463978a509777 0x25c04a85e91475 0x14c02b857e9477) (w 0x1de63bc8070977b 0xbc45898b831215 0x18cc3b585c29707 0xce451c476b9246)) (q (w 0x160a5dfc0950126 0x249c49181e70bda 0xaca5e0c6890d26 0x1b72408c81114e6) (w 0xc6c2864a7390ae 0x2f0e50082268637 0x213a5e2c4f90901 0x2ac436e4bc790a2))) (q (q (w 0x1b1434089229793 0x25c04a86310c76 0x2f3656589269797 0x100a5e7cbc70fc5) (w 0x2d7c4994bd1874a 0x2f56054836e97a7 0x29525ebc4670a29 0x39c29488911196)) (q (w 0x2df45de85010a56 0x1a4c3924a559652 0x11e4075853097b3 0x1ca43504bdb802a) (w 0x1b4c17182e10bce 0x625eec07500ee 0xa8c1528a67094a 0x2f7e280853101ce)))) (q (q (q (w 0x29545f0c6db0a69 0xa8c153813094ab 0x2e1a5f1c07300a6 0x245c485890706f2) (w 0xcac192832f1226 0xbac097891f05e2 0x2f8c3698751143e 0x29723a8c0e30a02)) (q (w 0x12a252ec8911196 0x1d44369855b0b66 0x14c42fb847914ba 0x1dc02b8a5501c6) (w 0x1d465de850116fa 0x14c52ac0af0261 0x2df40584be580e6 0x2f9e2d989228163))) (q (q (w 0x1d445944be98cda 0x540548b428ea3 0x2df45288b809687 0x2e4a3a8c751124e) (w 0x89a5c9c5cd0bae 0x194c3408629033e 0x28045f2855b0952 0x15c23c8b930da6)) (q (w 0x15444888cb00ee 0x2ef42808b7d00ea 0x12940cf8bc29727 0x67e36986270c52) (w 0x245c485873d1471 0x24c17882ff05f2 0x1d4458f4a39812a 0x2f0e42d87f48ea3))))))) (q (q (q (q (q (q (w 0x1bfe436885b0dfd 0x2b2a5a1c5b31685 0x1cd43754beb8e7e 0x2974225855a97db) (w 0x216c3c84be397c6 0x39c5f1875a8f23 0x2df4294852b105a 0x1b9a3adcbbd0a02)) (q (w 0x140439285290ba2 0x1d6c3968bbd16fa 0x1d6e5c087511256 0x15c25486931695) (w 0x1fd25f7c0770896 0x10dc240891715a6 0x247c20484670bda 0x67c382870117b2))) (q (q (w 0x2e4c49384f917de 0x157422584a91402 0x2244465807700ae 0x24c03a807300aa) (w 0x1d6c2998903012a 0x1b4c5f1890f08e6 0x14045c087511256 0x2d2a0cfcb7d177a)) (q (w 0x156c5f283670162 0x1b4c5f1890f033e 0x2c65de850116fa 0x12040cfcabb0b81) (w 0x13e423385ed0c66 0x16cc4938923123e 0x2e0423980b11726 0x15c5a18a1e8163)))) (q (q (q (w 0x1404058853100ee 0x2f723facb7d177a 0x2f7c2f186df0bfe 0x1fd436980ab05c6) (w 0x1d6c29980b10a62 0x14043a8892b1702 0x2df403988911196 0x216c41740b1977a)) (q (w 0x1bd44ee85c28ea3 0xa8c369475b8bda 0x1aac5d6884a8feb 0x203642d880c905f) (w 0x232e37a87650a19 0x2b4e3228a0188ce 0x1c925a1c2810d69 0x29c42864b4b8e5a))) (q (q (w 0x2e061fc82ee96fb 0x2e4e2868a790b89 0x2e0c585cb0b121d 0x20fa5c1c73105e2) (w 0x1a24493483f90c6 0x2ef622384a8975b 0x6c42e08a6b0561 0x1dd6431877497b3)) (q (w 0x12a25eec04f03d9 0x11462aa855708a2 0x2125efc1710a61 0x1a245c84be391ee) (w 0x2fbe408850c97cb 0x2fc60d884671725 0x1c9a5f9c59d1429 0x2b6a5fac69107f6))))) (q (q (q (q (w 0x146c2f28adb8076 0x2b2c2ff87270b3e 0x2f94399868914a2 0x202c2864bf397e6) (w 0x18145b5480b90d6 0x2f461d78bd097ef 0x2672262c4c509f5 0xba25fcc98f06fe)) (q (w 0x32a5fdc3ed01be 0x2ff616482c502a2 0x10125ffc7330dcd 0x18c1dc4c0182ea) (w 0x107c1734c0380c2 0xfdc5114c058856 0x30260c180f4980f 0x16aa5b2c5b716c9))) (q (q (w 0x20842b986f9027a 0x286c032413d90da 0x302e2a9824f028e 0x3036030805f0cc9) (w 0xd5a607c1db05dd 0x17bc5ba4c1187b2 0x30560eb82e69827 0x198a0f1c1e30b85)) (q (w 0x27fa330c66100c6 0x198e1ba836d028e 0x1bdc60bca3d1095 0x1bda60dc6ad1833) (w 0x50c0c54c1d8c8a 0x14043694c1f82c6 0x308e2ca872a9843 0xdb25eac2ab17a9)))) (q (q (q (w 0x21a437b4c25844a 0x158437a486990d6 0x6740cd836c984f 0x30ae0ca81c29853) (w 0xdb2616c39f0e11 0x1db43dc4c2f8446 0xa0e141876d80a2 0x1aaa3a7c74f0009)) (q (w 0x21444114c199832 0x18d437b484f909e 0x30ce12182289863 0xdb23bac77500e1) (w 0x195c0324c35843a 0x5bc1b746558caa 0x21a64348856986f 0x20e261cc1430869))) (q (q (w 0x216c3df483990d6 0x20f6428883c8f7f 0x189a42dc5b30bcd 0x30ee25185b30d2a) (w 0x137636184dd0d95 0xefa61ec47b0bcd 0x5542c28c3f80c6 0x60c18484149883)) (q (w 0x11be015846e9887 0x307a25dc4bb1779 0xa40e04bbd8126 0x6fe01481be8383) (w 0x11c20e1c0290385 0xac23544718056 0x636049818c88d7 0xa620e2c0290389)))))) (q (q (q (q (q (w 0x9c0684299812a 0x77e01d81de81a3 0x288a075c03901d5 0x24c0c54a23807a) (w 0x11601b80448317 0xa5a14ac0950529 0x9c0674297812a 0x32e01380ca819f)) (q (w 0x13ea066c0270199 0x25c27f44fb812e 0x11e01b804689ff 0x13f2015c02b08d9) (w 0xe4055446d812e 0x13f63018b6e8157 0x13125b7c5331741 0x1cec5df44c5812e))) (q (q (w 0x2efe39d8c2c9743 0x10a60fc23f1855 0x16dc5154043803a 0x11d601a84749457) (w 0x7320e7c033039d 0xcc0e441cd8066 0x36601880d88393 0x6120dac0210369)) (q (w 0x23414241858116 0x28a62d98a28850b 0x28c2143c08d050d 0xbc45894a31807a) (w 0x2bb62db8aec9627 0x2a9251dc72f1475 0xcac5fd4aa5853a 0x303e1528c0e97f7)))) (q (q (q (w 0x2bfa603c03d180d 0xc245a44aff8e5a 0x2b9e01e8ae69693 0x2f6a577c50915dd) (w 0x445724bdb8022 0x1d6e322875a95cb 0x28ba5c3c5f5170d 0x1d4c0024a2f8b76)) (q (w 0x1d4e3b88050800b 0x1423b7c76f00a1 0x1dec03840518ee6 0x1c63be80708ee3) (w 0x12da04fc781013d 0x200c25b4773900a 0x214440384b68ef7 0x1df63f48796896f))) (q (q (w 0x20523c0c7e90fad 0x21ac3e9479790ee 0x1f5e43588168fa7 0x1dea04fc86b013d) (w 0x218c3d1477b90d6 0x1fa643287fe8f47 0x1e1a3b4c8550ed1 0x21543d0478790aa)) (q (w 0x1642a80048f43 0x1dc23a9c8430ea5 0x206c03847719086 0x1e2e3ee878a80e3) (w 0x62028c7dd00a1 0x1f400c40398072 0x1f76442801880fb 0x62016c02d0031))))) (q (q (q (q (w 0xec00c4037806e 0xf601e80188077 0x6203cc0790031 0x232400c407b80f6) (w 0x200e47380188fff 0x62402c8df0031 0x23ac00c480791a6 0x205e4678018902b)) (q (w 0x6240dc8d70031 0x23fc00c484391de 0x215647b801890a3 0x62431c8fb0031) (w 0x238c00c486591b6 0x66479801890d7 0x212006c00d0109 0x44042400f801e))) (q (q (w 0x21644480848023 0x10e044802f0085 0x11a022c0250089 0xa460f4047804a) (w 0x1f7600d87dc90ef 0xda016c8870059 0x223c3ff4037804a 0x21644880848fff)) (q (w 0x200a442c3e31551 0x22944024803915a 0x201e44c8806900b 0x205a40ac8b11029) (w 0x227440d4817912a 0x210e45a88429037 0x2152428c8c510a1 0x23044314855917a)))) (q (q (q (w 0x2196450886490c7 0x62435c8a910d5 0x140c5ed40199172 0x1dae2f5876a9113) (w 0x106a456c5b515c9 0x18ba460c1830626 0x1152464c6270486 0xbec20948cf894a)) (q (w 0x6c415848d38786 0x6fa46dc30711af 0x237e16482c70496 0x19a2471c1b11469) (w 0x179a473c6271192 0xb32475c03d0076 0x4c2477c029004e 0xec17648f380c2))) (q (q (w 0x1bda47bc2ad0072 0x191447188fb8f1a 0x19144b548ff870a 0x200a554cbb10dea) (w 0x39c1744ae58ac2 0x1c00482ac97b7 0x18d432289b2983f 0xc4c17d89389857)) (q (w 0x253c17e8934985b 0x2440234c2d985a 0xb3414f81be808f 0x16d42ef4c45858e) (w 0x1ae435d8626988f 0x312e14f86d29893 0x9c1644c4d8b76 0x18ec4da4c4f8052))))))))) (q (q (q (q (q (q (q (q (w 0x2052615cc2b137a 0x1b644bb4c518b82 0x31563af891e98a7 0x4c262bc5c11375) (w 0x18ec4dd4c5982de 0x315e62b8c5b9386 0x31761e483d912f1 0x24e262fc5611351)) (q (w 0xe42964c618db2 0x138422a4c63807a 0x23241134c6589ca 0x19543144c678c5e) (w 0x7642f34c69844a 0x9a413681a298d7 0x26ec2f9896098db 0x31c60b7813298df))) (q (q (w 0x25f2639c6d7130d 0x1dda63ac97f0c76 0x198a63bc4f709e2 0xdfc2094c79844a) (w 0x113c2964c7b8786 0x167c0084c7d98c6 0x15844d64c7f8b3a 0x236e1bc88da9903)) (q (w 0x320e4a9830f12cd 0x320c18a830b1299 0x321640688189907 0x1ba2643c6310e0d) (w 0x3c4014c898666 0x246e48d8011001a 0x322e047808b0b5d 0x27ca646c4f9090d)))) (q (q (q (w 0x17fc3744c8f8236 0x324e36782e89923 0x32561ee83db0eed 0x104a64bc2770d65) (w 0x1dda64cc281060e 0x5542bf4c9b89de 0x206457e8354993b 0xae42864afd8faa)) (q (w 0x328627c89bc993f 0x7c40f78191039d 0x32960d682b09947 0x38c17443818702) (w 0x104a654c32b194f 0x13cc2d44cab8502 0x32be0d28b34995b 0x32c605a83790565))) (q (q (w 0x1aaa659c0e30a55 0x18cc65ac4f90cda 0x32e65c48944996f 0x32b265dc5f51465) (w 0x29dc5904cbd8ad6 0x20342864cbf8182 0x119c4db4cc188ce 0x33163e687929987)) (q (w 0x27e2663c30f0701 0x1baa664c56f0ad6 0x1a042ef4ccb8a66 0x333e4f78708999b) (w 0x1c2c3838c0b0aa9 0x191c27b86aa9817 0x334e020848899a3 0x3356008800d0075))))) (q (q (q (q (w 0xe0c66bc0c30565 0xde40bd841499b3 0x337656382b299b7 0x332a66fc0c11886) (w 0x338e44a8ce18686 0x266a672c57b157d 0x14cc44a4ce78792 0x33ae0608bd699d3)) (q (w 0x33b61a1832d1271 0x33be4ce866d133d 0x33c64da866d1365 0x240a679c4670b91) (w 0x2e225b7c90f16de 0x117c2864cf5903e 0x22404681f088bf 0x76c23d8cd499ef))) (q (q (w 0x14c42c98cd499f3 0x33ee2808cf903b6 0x33f615282a710a1 0x26ea408c8110a1d) (w 0xf0c4c34cff8362 0x236c4dd4d01934a 0x34161bc8cde9a07 0x339667289ef1559)) (q (w 0x2a3a683cb871375 0x66c1134a8f81a6 0x2cc4664845e9a13 0x1dd44f18779000a) (w 0x2a342d3848888bf 0x304020846716e6 0x2acc53e87c10f9a 0xddc38545a78f86)))) (q (q (q (w 0x2fc07d4d0b8aba 0x25b4336896e9a1b 0x344605d850e9a1f 0x3da689c0c3056d) (w 0x42268ac7c31566 0x13bc2d74d1781c6 0x32b62b88cac9a33 0x21c468dc8250b55)) (q (w 0x347e3e983569a3b 0x201a690c00f10a9 0x440068d23801e 0x44007881a9a4b) (w 0x1052693c90b001a 0x34ae1bf8d298306 0x34aa25cc4b909f5 0x8bc1aa4d2d8792))) (q (q (w 0xad2117c3870dee 0x6c448e4d2f834e 0xd40178c8c9a63 0x34ce3e987de991b) (w 0x23a269ac48b0c4d 0xbc01981ed0362 0x34e60ee85e69a6f 0x34ee2d784af0b55)) (q (w 0x121269ec16f0ab1 0x17ec6694d3f8082 0x350e08b853e9a83 0x351615285bb0da5) (w 0x351e27a86370d55 0xf246a4c3791885 0x350e2b18d429a97 0x1b4a6a6c4f91a81)))))) (q (q (q (q (q (w 0x154a6a7c509054e 0x5e43bb4d3d9a7a 0x32661bc8c989aa3 0x21aa6a9c7010aa5) (w 0x11d26aac2a7054a 0x355e669848708b6 0x2e7e0718533173d 0x34126abc0411aad)) (q (w 0x6c44da4d598612 0x35760478c769ab7 0x357e5d88ba70b51 0x1aaa3c6c78d1761) (w 0x1dda6b0c4f70966 0x13c427b817b078a 0x359637e88289ac7 0x16c23b4c7690edd))) (q (q (w 0xf246944d67974e 0xc4c0c184189ad3 0x35b62ae8b6c9ad7 0xe1e1c3864d0ded) (w 0x208409e8cad1661 0x9f613e86b4827b 0x32b42d785731aa1 0x1be2326c4f91712)) (q (w 0x34b22b9c5730712 0x17fc3764cad8626 0x35be318870e9aa3 0x2682655c3791955) (w 0x344a6b8c30f060e 0x15944f94d138706 0x150c29e811b022e 0x35ce3a885c28acb)))) (q (q (q (w 0x1aca698cd3119ed 0x160a6bac08f011a 0xddc1584d778362 0x35ee2f78d769af3) (w 0x2c1a6bec24f0771 0x1e044394d7f8612 0x360632286b48f03 0x452c8d151125)) (q (w 0x1222000c01f003a 0x26e2449c08f0112 0x1a042f04a5988ce 0x3c00880389a2b) (w 0x319e3678c669b07 0xaca6c2c45d13e5 0xcc41044d87816e 0x5844f14d8983ae))) (q (q (w 0x16dc4214d8b89aa 0x5ac0754d8d8b6a 0x364639a8ce09b1f 0x16746c9c69d0e55) (w 0xe142b388109b2b 0xd44fc8d8a9b2f 0x366619382e69b17 0x27c2666c5b31999)) (q (w 0xfe41b641ab8356 0x366e55c884a93e3 0x6c46b94c139826 0xdcc1338c329b3b) (w 0x9041ba4d9f9556 0x49c2ac4da186de 0x36962af8b209b47 0x1926d3c3c106dd))))) (q (q (q (q (w 0x170a6d4c3b5076e 0x6340814dab8366 0x36be0b4818c9b5b 0x1cb46654db18206) (w 0x5c42e885309b67 0x2d2c394826f0806 0xebc39686e90da2 0x10526dacc1f11de)) (q (w 0x157c5c48db79aca 0x16545f988030032 0x161c0058009000e 0xf0c17e8db50306) (w 0x23bc1bb83af1152 0x36d660f88a51142 0x205a6dcc16d0805 0x307c15d8db31b6a))) (q (q (w 0x36ce0058009000e 0x22c2633c69518cd 0x19144584db588ce 0x11a46c24dbb8032) (w 0x18145c388069b7b 0x36fe0058009000e 0x1ca26e0c6450031 0x22726e1c3e90e6a)) (q (w 0x16aa6e2c8650536 0x60c59082b98572 0x4240b2818c9b8f 0xaec44e4dc9821a) (w 0x2e4c31881b10e12 0x14344078a090b82 0x373636c88c49b97 0xa046b987e10825)))) (q (q (q (w 0x2c5a6e7c1b10bde 0x180c44c4dd188ce 0x234e14088d29ba7 0xaca6eac86d0ded) (w 0x2f1c5a94dd791f6 0x145432285ed101e 0x9cc149856d0032 0x21ac44c8341041a)) (q (w 0xacc15a838f0362 0x2c00480070052 0x37664588467004a 0x22a4403838f11ad) (w 0x14cc3768343068a 0x1c6ec80c1112a 0x235e458800b0012 0x22a4403838f170d))) (q (q (w 0x14cc3768343068a 0x2400380c1112a 0x17126ecc8b10016 0x376e23381b11582) (w 0x376454a4ddd9162 0x119c46b87c314fa 0x21b455448d79162 0x1cfc40688a50032)) (q (w 0x219443585150546 0xbdc18480c10ada 0x1ba4299881708ce 0x22c446b82f10dda) (w 0xabc0058009000e 0x2a561868dd291af 0x240038533102e 0x345a6ecc8d70016))))))) (q (q (q (q (q (q (w 0x374a68bc027004a 0x225468b88a105ea 0x376417888d7152a 0xad40d88dd2952b) (w 0x119c28a88130f12 0x3042b688b11ba7 0x240038533102e 0x376654a88d70016)) (q (w 0x19143018bd9100d 0x240038dbf0032 0x2a5446b85e90016 0x17226dfc8b108ce) (w 0x374c0d886f31502 0x338c1a080c1100e 0x1bac6df838f10d6 0x17a40058009000e))) (q (q (w 0x119c6ec8a9511ae 0x359c37a45c99162 0x1cfc00c864509f2 0x4240bb8165031a) (w 0x374c0608895021a 0x22c42e486e10ada 0x940058009000e 0x2a5446b8059004e)) (q (w 0x2d7438545c99bb2 0x29f43c482b106ee 0x6c45968833106a 0x2c2e48863100e) (w 0x119c2f480070012 0x235e1a286ea8de7 0x342c28a4a818a66 0x20d453e87890566)))) (q (q (q (w 0xddc5f74a959066 0x18c438387090aba 0x205c0608a950b82 0x172443186f31502) (w 0x17a400380090016 0x33a437546f388ce 0x22a437982f10612 0x122407885b096bb)) (q (w 0x203c53787cd103e 0x2c5a078c4f90a2a 0x3c42ae87070c62 0xc3444c86050032) (w 0x2d7467180c10de6 0x2c2e4886308ce 0x22c42f480070012 0xacc3c4885281e3))) (q (q (w 0x1c2c31883770d56 0x13e416a855d0e0e 0x1c243188c508de7 0x23141e78cdf06ee) (w 0x22841a088a917e6 0x2a546ed88990662 0x3042e4886308ce 0x1c0048533102e)) (q (w 0x22c437382f10016 0x23125aec0f10dd2 0xd6c66f8727079e 0x19ac2ae870b06ee) (w 0x6427c86f305aa 0xcc415688a116ba 0xd044548183055e 0x119c54a8ddb1132))))) (q (q (q (q (w 0xbc406085c910c6 0x14cc40b86e91162 0x1b9c00580070012 0x1df407d42ad81e2) (w 0x145416a881308fe 0x337c1bb870b0aba 0x22e45f988c5079e 0x22840c182ad0bda)) (q (w 0x22641a083311152 0x119c0608a951bb6 0x22c429982f1102e 0x218c07886e70dd2) (w 0x1c004800b0b92 0x642f688b081e3 0x172443180f10e72 0xab60058009000e))) (q (q (w 0x209407a8a8f0b5d 0x1c3a379c6d11566 0x1f0c1598377171a 0x157415686f31066) (w 0x6418484f905aa 0x1cec45481830e72 0x172443180f10182 0x1bce00380090016)) (q (w 0x824106825f0531 0x2a3e02d80250052 0x169e0d885a70569 0x1b8c36f8a8f100e) (w 0xc2406082ad0de6 0x3c439c873b1152 0x2400585c910c6 0xab66da88b1000e)))) (q (q (q (w 0xccc379c6d91141 0x14cc39688c50dda 0x218c07882ad112a 0x1c004800b0b92) (w 0x9c0128dc8952b 0x1b8454a4b5d80b2 0xab444a853316ba 0x172443180f10e76)) (q (w 0x3c60058009000e 0x119c3f08bc30911 0x17bc6b584f90082 0x2400380190502) (w 0x1ccc6e642ad8016 0x201c19f8817055a 0x2c0048007067a 0x229419c88a90786))) (q (q (w 0x227414d88a1053a 0xab645886e701e2 0x1f7c51e8c1d1161 0x17261bf828118f6) (w 0x218c385855d1b95 0x6445884670b92 0x201c15d82f10bfe 0x2c0048007067a)) (q (w 0xa7445283391152 0x3c444e829b1142 0xab615686e10bd2 0xa5215dc6891b99) (w 0xaec36485e104be 0x16c02e878509f6 0x1b8c14d88a10672 0x1b94078889d067a)))))) (q (q (q (q (q (w 0x1f92156c2ad0d9e 0x35ac66982bb8ff2 0xab400c828109f2 0xf0c56088b108ce) (w 0xce440b88071152 0x24003833f067a 0x228414e88a50016 0xab6078889d0536)) (q (w 0x102c1dd8db31b99 0x23bc14e805900b6 0x227414d88a1055a 0xa6c37945c981e2) (w 0x2aa54ac0f1113a 0x2b9c394853107e6 0x364439a8b890b0e 0x21c44128a95118a))) (q (q (w 0xebc431856d0df2 0x1c00c85c910d6 0x1b44448800b0012 0xab447783770536) (w 0x3242055c0f1113a 0xeea2e4c0ab055a 0x16c02c87390e7e 0xab447780ab0b92)) (q (w 0x2ae078889d053a 0xa6c078c6d71141 0x2400380ab10aa 0x100460f42ad8016) (w 0xffc60f45c987fa 0x307a477c08517ea 0x1c9254ac3e907de 0x23bc573c68f0b3a)))) (q (q (q (w 0xab61568a850b92 0xab42e4c6d51189 0x2400380ab10aa 0x11ec04242ad8016) (w 0xffc20082e10a62 0x1b5446286d10e42 0x2ac42a86d710ca 0x23be003800b0012)) (q (w 0x178443685e91791 0x21457281dd1612 0x1cac6ca859f0b2a 0x22a440d830b11de) (w 0x1cdc14d868910c6 0x1b5c46288650e5e 0x2ac42a86cf0daa 0xab40058009000e))) (q (q (w 0x23be1118628855b 0x215418582ff1b89 0x2c00480070156 0x1c1568dba95cb) (w 0x21525e4c00b0012 0x1c0558bef8dae 0x22c260fc00b0012 0x6405588550bd6)) (q (w 0x2c0048007055a 0x75c07182ec98a3 0xbc436a88c5152a 0xc4444a8ae510d6) (w 0x2ac42a830f1132 0x1c005829b1036 0x1a7c0424ce38012 0x2a542cf859d0e4e))))) (q (q (q (q (w 0x1b544628731104e 0x2400380ab10aa 0x2192413c29b0016 0x2ac436e86d719c6) (w 0x31442b686f510da 0x2400380ab10aa 0x1c4318bc90016 0x31da5e4c00b0012)) (q (w 0x6c13f840d19ae 0xab400c888f110e 0x10360058009000e 0x21946288ce30db9) (w 0x1c0558855183e 0x21aa674c00b0012 0x3041598379104e 0xa8c4528bc90622))) (q (q (w 0x307c432829b1036 0x2400380ab10aa 0x33a442b8ac30016 0x10041708dac9acf) (w 0x219402c8027004a 0x1c0058009183e 0x40c6d7872a9b5b 0x16401380251b5a)) (q (w 0xf141e38d5c9b5b 0xa046558cc70d6a 0x22a46d6832f100e 0x2ac42a88870036) (w 0x206c62882ad0032 0x219415188a50536 0x1c0058009183e 0x21745e388571586)))) (q (q (q (w 0x331e67488610dfa 0x2f243988a950e4d 0xee46b78cc6952b 0x2f2402d8059152a) (w 0x206c66c8d67112a 0x219415188a50536 0x1c0058009183e 0x2a5667488571586)) (q (w 0x3574663c3c719b5 0x1aac356827904fe 0x22a41dc870f0c62 0x221c02d80590036) (w 0x2f2462882ad0032 0x218437e885d178e 0x229414d881b19b2 0x2460f88650546))) (q (q (w 0x215c56180070016 0x19ac54a4cdb99d2 0x209c4628cdb01c6 0x359c44a86d519c6) (w 0x21945e480ab10aa 0x1c0058009183e 0x336e2c3872a952b 0x38c6d682d91712)) (q (w 0x217c41282ad0032 0x209c54a855d19d2 0x231460f88651792 0x2405588550daa) (w 0x336a16cc0070016 0x205c62188590782 0x2314454837905b2 0x2ac42a86d5104e)))))))) (q (q (q (q (q (q (q (w 0xa6c40d8bc918a2 0x307c43282a3114a 0x1bf4003800b0012 0x2a542ae8ce910c2) (w 0x307c4328ce30cd6 0xb66003800b0012 0xa5a66dc4df0109 0x209c5e44ce384c6)) (q (w 0x240038c1f10ca 0x6046b148278016 0x6c20d86b30826 0xab400c888f110e) (w 0x1bf442e8bc718a2 0x2b9416c8ce910c2 0x229441388a906f2 0x219414d881b0546))) (q (q (w 0x24003800b183e 0x29bc2df850c9793 0x22a459a8a950aba 0x2b0c15188a5104e) (w 0x2ac42a8ce910ae 0x307c432829b1036 0x2a5600480070016 0x6c0c0817b18ed)) (q (w 0x103263bc88f110e 0x1aac63b8415078e 0x6cc5e48279152a 0x2f1c62882ad0032) (w 0xb6443086fd10ba 0x22a459a837915ca 0x229414d881b104e 0x2b0c60f88650546)))) (q (q (q (w 0x2ac42a8ce910ae 0x22c40058009000e 0xab634e80848157 0xab216cc39f06d9) (w 0x3046cb42ad8d3e 0x1cd42cf8728878f 0x1c1568bef07e6 0x1036450800b0012)) (q (w 0x2c392873517dd 0x10344508009000e 0x2a5639a8726904f 0x2fba572c2230109) (w 0x2c20688a1152a 0x212206c0070012 0x10341f883f30b3a 0x15d437a440d904e))) (q (q (w 0x220e39e8882904f 0x12be23284af0901 0x179a5e4c6770ee9 0x6c465d4c1f83be) (w 0x31de0d8875a98a3 0x37322d3c0c10b4d 0xdd2206c8a1081a 0x167c638808504d2)) (q (w 0x1c9c39485950b3a 0xf3c40288c50e5a 0x2400383c10786 0x228405580590016) (w 0x14c2674c40d1152 0x1ca41fe8a2301d6 0x15fc28085950e4a 0x35641bb88050e16))))) (q (q (q (q (w 0x1bcc462872d19be 0x2402e800719d2 0xbcc44880590016 0x3b4450840d1152) (w 0x3042b6881080bb 0x218c674c38f1123 0x2c004800700ba 0x228420688a905e6)) (q (w 0x2c004800717de 0x180c376405d9142 0x21434c82289ac7 0xf0c59b4d6784d2) (w 0xe3466b4b3785e6 0x35be114837299af 0x101a078c0f110a9 0x28f45844d9784de))) (q (q (w 0x359c3954dad8fbe 0xf041e1880506da 0x16c0058009000e 0x103445488a10156) (w 0xac43b082d69acf 0x21cc3df87cb0dfa 0x15b458482f310da 0x240038345100e)) (q (w 0x17444a88a10016 0x2fbc20688a9071e 0x1c5ae810501a6 0x9c012800b0012) (w 0x103402e88951142 0x36ce2998bee8f97 0x218c1df8d670f96 0x16c0058009000e)))) (q (q (q (w 0x17444a88a1055e 0x1f2e2068059031a 0x1b5c45e82ad1695 0x36ee3b480429acf) (w 0x1f2e3e58d671141 0x9428b85230209 0x88c1ba4523804e 0xdbc39683be9acf)) (q (w 0x16c02c83fb0e4e 0x1efc46d4dbf8156 0x22941e1837915fa 0x201c45a88b11b7e) (w 0x22f41a282ad140e 0x6c5ae855f0dae 0xabc454888f110e 0x200c63885871142))) (q (q (w 0x1c00580090b2a 0x1f2c291859d010a 0x22542068059031a 0x22846d980ab00ba) (w 0x2254003800b0012 0x18042f0401b80ba 0x228400d8dcc810b 0xdd434982288037)) (q (w 0x148e055805b0012 0x2ec4431872d17dd 0x1f7c51e8523114a 0x157c0b1807f1142) (w 0x2429585011006 0x1ca439580070016 0x10346d786f3118a 0x9c082816700b2)))))) (q (q (q (q (q (w 0x17444a80e1004a 0x148c40247cb8036 0x231439587cb166e 0x36bc0b381630de6) (w 0x24003810502ee 0x16401380250016 0x38403f88a91142 0x103402e88950036)) (q (w 0x2c00480071b66 0x6e02e88951142 0x104a02ec56d1761 0xe2c65242318462) (w 0xa0427c86b28a47 0x1f2e2b3850e8de7 0x28f4443c56d0df1 0x2b2a5aec7df111f))) (q (q (w 0x142c2d84bef8e72 0x6427c8cd3194b 0x3ec5ae886317de 0x2c00480070306) (w 0x20943f08bc30f22 0x313a5f7c0410fca 0x6c44e80ab05e2 0x36fe1d282ca9b67)) (q (w 0x371605580270052 0x36cc37385e917dd 0x103445482811182 0xcf4403833f102e) (w 0x2c00480070592 0x1b5c45e82cb06ee 0x2ac01380291142 0x218a5f7c01b113a)))) (q (q (q (w 0x28f45f7872d110e 0x22a414088c10fbe 0x205c1658377081a 0xb2419e8807067e) (w 0x227405580270052 0x2436c88c50036 0x1b5c45e80070016 0x1ccc5654bef9142)) (q (w 0x22f44628bef1172 0x2fbe45086d70db2 0x2d7454283c10829 0x22a45f988630306) (w 0x2fbc3718db3081a 0xcfc40b82cb06ee 0x2ac01380290592 0x1c004801b113a))) (q (q (w 0x2d764508dcd0016 0x209407d8ca50911 0x1f843f287911786 0x60c02084f9082a) (w 0x36cc20688a91582 0xcf440382cb06ee 0xa4164833f102e 0x6c44e80ab004e)) (q (w 0x240038b5d0032 0x346c3f24ac18016 0x106c2b68587194b 0x37140c188630e52) (w 0xf0c1e78805118a 0x641408ac10782 0xddc403881716ba 0xb2c19e833f0dc6))))) (q (q (q (q (w 0x2400380290592 0x228405580270016 0x6c44e840d1152 0x1c0788bef1b66) (w 0x27ca00dc00b0012 0x95420940f188b6 0x6460c882b084ab 0x2cd212ac25904a9)) (q (w 0xfe445283790ec2 0xbbc071834a881b 0x1d8600d80ab05ce 0x71c3b083c10819) (w 0x1c40386db0036 0x2b0c454800b0012 0xabc43086fd10ae 0x22a41e08d28881b))) (q (q (w 0x28f43ef476186ee 0x306a560c6f71143 0x1d525aec281071e 0x346e1958bef81c6) (w 0x14c2694c2610531 0x17742984db385ca 0x1a642cc872a9b93 0x154c27486269b97)) (q (w 0x305469482029b9b 0xfbc2e44d2983ae 0x221a6ecc01b1ba7 0xfbc60a4ddb86ee) (w 0x6c05586d5118a 0x2b926f0c8991bbf 0x38c44a4ae59b96 0x305417488070632)))) (q (q (q (w 0x2ac0058009000e 0x21aa6f1c01b05e2 0x2400383151ba6 0x374e6f1801b0016) (w 0x9843008ddf0531 0x22640eb82030412 0x940148de31ba6 0x374e178801b00b6)) (q (w 0xa46c4c6031b11 0x313a6efc01b004a 0xab43934c4f8156 0x378e39d86e8855b) (w 0x3796233856d0a19 0x345a6f3cddf1131 0xbc46f4c01b0a66 0x379a6f5cdd3117a))) (q (q (w 0x206c6f58817061a 0x1c6e988bd189e 0x374e178800b0012 0x1dda6f5c72f0e51) (w 0x33a440b43d387a6 0x206c4548dd31bd2 0x24003800b189e 0x37be27c85b09bdb)) (q (w 0x37c637685cd0a51 0x119c2f68cd3100d 0x1f346f886df151e 0x37a440b80191162) (w 0x2a3e00580070012 0x14c409683f519b5 0x352c069880505d2 0x2a3c3c987e301ea))))))) (q (q (q (q (q (q (w 0x161c2d185550aa6 0x206c06087391ba6 0x37a440b8183189e 0x1404369855d1152) (w 0x37b4431855f1006 0x6c00380090016 0x13e42d745a38156 0x1ce400c8def0b46)) (q (w 0x205c0c18ded10c6 0x2c00380091bd2 0xa046f345a39152 0x34c17483c10832) (w 0x20a43c886fd01ea 0x3040c185a31042 0x374c0558de9102e 0x313c40d801b1152))) (q (q (w 0x37b443187390032 0x168e0058009000e 0x2f5c2ae8c870b81 0x1e3c55c8a6f08ce) (w 0x22c46e980d301ea 0x310a401c1830182 0x29bc3f08bd71a16 0x2a3e060878f0f22)) (q (w 0x3045478a8d1bcd 0xba41e088b10306 0x17a46f488171006 0x37b443185a30dd2) (w 0x206c00d88a90156 0x24003800b189e 0xfe46ac88a48b47 0x1ca2401c01b0782)))) (q (q (q (w 0x218c39686eb0a3a 0x2ac40182e919d2 0x206c00d88a91ba6 0x24003800b189e) (w 0x22522d1c5a3118a 0x34a22d1c5a31bd2 0x2ac02d80250052 0x1722401c6a30036)) (q (w 0x20140e382e707f2 0x6c414088db03d2 0x6c0558803100e 0x215c56188b11152) (w 0x17a436e885d0f62 0x2400385a310aa 0x22c2401cdd30016 0x2cb62f48a8f965a))) (q (q (w 0x22e459686011131 0x1b7442b8ab91006 0x1c2d188550bd2 0x200e6e9800b0012) (w 0x200c596c2c91139 0x200e01480ab004e 0x22d25bfca3d16fd 0x75c10448b58c76)) (q (w 0x215c55c8a8f1132 0x9401485f10dba 0x21546e988b10036 0x2c00480070b46) (w 0x9c0148b2d1006 0x11742e240258156 0x215c55c8a8e8b47 0x374c45885f10dba))))) (q (q (q (q (w 0x200c627889c9007 0x1d6a401c0251bc2 0x201c00c81b10ada 0x313c40d88b11bbe) (w 0x2c0128de310c6 0x2b4a3adc0070012 0x29143ad4a8f8ada 0x1d6e0128803117a)) (q (w 0x218c39d8d790e15 0x1e24286855d0ada 0x3774419883514fa 0x119c6ef88070362) (w 0x1c0058c4f1036 0x946e988b10012 0x10c435f87409007 0x376401246bf886a))) (q (q (w 0x2c004800710aa 0xba40718534917b 0x200c00d80ab117a 0xb0c060881a917b) (w 0xa42b68ddb17ae 0x9c0058009000e 0x28f453788b10156 0x218c39882ac8587)) (q (w 0xfbc17480e90586 0x2440b801b0156 0x345c2e4800b000e 0x215c012801b117a) (w 0x1c40188550dba 0x1d6c2f4800b0012 0x3a417740259ba6 0xb0e1bb82ca855b)))) (q (q (q (w 0x227405580270052 0x2ae4519475b86f2 0x22f64368b089007 0x294a522c5970a55) (w 0x3044588a5388ce 0x22c42f886dc965b 0x9419888551ba6 0x2c00480070036)) (q (w 0x313c5968856989f 0x36d428848999132 0x22640d88a770182 0x226606088b11ba6) (w 0x1b7442b8ac315e9 0x2cb639e870894ef 0x1c1a627c5eb0db9 0x223c42b4c878aba))) (q (q (w 0xc8c40385f30dba 0x226444e832710aa 0x2400380250036 0x218c4588dd30016) (w 0x223e0058009000e 0x336e42b8ab91639 0x223a4efc9df0db9 0x2ac01380290586)) (q (w 0x1c9a161c899113a 0x1a243b0888f8e5e 0x1b7443086fd0642 0x22c419188070be6) (w 0x9400d832710aa 0x374c0058009000e 0x2ac01380290596 0x22e41618899113a)))))) (q (w 0x106c1e48281118a 0x1b7443086fd082a 0x22c419188070be6 0x24003832710aa) (w 0x22943ad8dd30016 0xc8445482c31b8a 0x9400d8899113a 0x4f))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,684613117816512517),(1,828762948696875158),(2,14647012050793696116740),(6,927837191354343568),(7,927837191689978000),(8,927848737300267152),(12,1080970574069645424),(13,1491077),(18,1507461),(19,8925741081),(21,1614018),(22,106663500726279),(27,106663500726409),(28,873787398286360708),(29,873790147803627652),(30,896322989347455108),(33,145138219417609),(34,10201727113),(35,1376393),(39,2924841),(40,15089778950057228369924),(46,208915598368821),(56,14942214005766452543494),(60,873787398823231620),(61,873794545850138756),(62,932351786366419076),(66,1085498367247982758),(79,1878015339741216787),(85,1466501),(88,1810577),(101,85772108734610),(102,98966248267922),(103,98966516703378),(104,98966516727957),(107,130857656189126),(108,1252030385236402194),(117,819742003801809042),(119,11585118262331840045082),(120,1541633978902386855166546592972804),(127,65591974179868388673921171),(158,126951526295938895376941060),(174,17181958351),(194,10625612834976808796184),(197,88521290514584),(198,105563922088092),(200,11363464596172608692259),(207,1481743658012942404),(213,16783045073338545240328046391137976324),(218,10773348923201055662114),(223,94569275629730),(224,98967322140834),(225,98967590576290),(226,98967590600869),(228,10846928735012546469922),(229,9334971341736573534340),(230,1324087980348211239),(231,1324087980348203042),(239,819750800968704162),(241,107598382910851807684403239),(243,1053961619547922469),(251,1337626270712234020),(279,14020939695025891532845),(280,96716463925156082222473253),(298,11806208974138999431207),(318,111225344855152482161369129),(321,1541621601013594069809542570573828),(322,11216124826914795126824),(323,11216124835161333678124),(330,864788446912544936),(331,1080961229026328744),(332,1080969475564880044),(342,855784546461073567),(348,187473041522720),(349,2695489),(360,1153058409375244441),(362,414375150746861588),(364,9334921800491271078058),(397,25300795460),(398,115462077038759),(420,25502392428),(424,1148521271623344282),(437,71335294326897291684176051),(448,11363460092572981370921),(451,1711436585461309485),(483,4612095878432830169113),(489,172876403910419723494068121908872589918212),(518,7647099828031353340324553735708711),(552,70730351792736862132076698),(559,462796979918535004008360628671263985942532),(565,13691822274),(566,16107839694),(567,1663173),(568,1671365),(570,179225630400578),(577,15089787958356128956422),(599,12101532542246291349574),(603,128452353245149422426865732),(604,14027440331),(605,128656686538949),(610,15906513102),(622,9445818463007429746864),(637,14027440332),(638,136901479964817),(639,16107839692),(657,11363487114170745593897),(690,470966416093411815202386258897565921624068),(697,208915598368797),(705,13134590746069945851940),(721,1603338648727085092),(723,3837377661683833839641),(740,17046741113),(786,15385237648146795561020),(806,479138344104260537382720759759145711747076),(810,8892398125842777112708),(816,138554573168874),(817,4827795385798881102874204657811588),(852,1071984269831102633),(863,5152356036069321987485702773211296),(889,13577312605488242237481),(894,3547457),(895,1715904447135522836),(933,208915598762085),(934,833265447134699641),(935,14499438098204019703812),(936,3449189),(937,14794631044877875544068),(938,869297544769233046),(939,75264524646595421894131848),(940,22818037765),(942,28253585428),(943,1053961619816718437),(945,1148557009375559900),(946,3121493),(948,9777116656828877504516),(949,13135135702516719558757),(950,11252856182725641633796),(951,14610163604140780027908),(952,14794640053176776130566),(953,126941195970631135958483012),(954,14351918195407746891782),(955,1582216129875072045039775274549252),(956,14610172612439680614406),(957,126034501605920164077453380),(958,3547417),(959,828762948696826006),(960,3121467),(961,738670061602480185),(962,132506722255055),(963,3252503),(964,3547445),(965,3350807),(966,1391681010508718133),(968,3449113),(970,12215001215),(971,3383643),(972,3186971),(973,1148524020133961878),(976,3252517),(977,3186983),(979,3252519),(980,8670969634171383210138),(983,3449129),(984,3481897),(986,3547433),(990,1148554810352296158),(991,3449141),(994,127558516785263),(995,3383607),(997,186925366075412),(998,3481929),(1000,3383611),(1001,3416379),(1003,3416411),(1006,106663500726277),(1011,1148557009375559868),(1012,3219787),(1014,3252551),(1018,124258908332215),(1019,6789226075724801400982),(1020,3514697),(1022,3187019),(1023,106663500726289),(1025,229255154540580),(1026,873800593164091450),(1027,873790697559441448),(1029,27985150020),(1030,3449173),(1032,414364154825449492),(1034,106663500726372),(1035,873787398353469464),(1037,873797294629208116),(1042,3514721),(1043,208915598770253),(1046,17047142545),(1047,37783101322573159686963280),(1048,9187523463542815416421),(1051,9335137999109827461252),(1052,3416427),(1054,3481963),(1055,3187055),(1057,1053948976305422442),(1060,3137905),(1063,3023201),(1064,1144020968852832382),(1066,1116999371088609400),(1068,36573843389498810991837209),(1069,130857655910566),(1073,1135013769598091388),(1074,873798394140835894),(1076,207266331328572),(1077,873803891698974784),(1082,1715904447135522852),(1083,12080996517),(1089,76473450290568017609162921),(1090,1139516821147672730),(1091,25502392380),(1092,999906331875066008),(1093,77380144655277889508679840),(1095,1148557009375576254),(1096,562982942528675865),(1097,180326886834193),(1100,8925913113),(1104,3121473),(1107,9334921797192333541524),(1110,1085495066632831144),(1114,1053915438717444197),(1118,1891580569146892341),(1120,11806208974138462511129),(1124,1071985919098699949),(1125,68726725247044),(1127,71032730817084561135534275),(1129,96718234826097957422948393),(1131,1153058408301404313),(1133,11363649248705535975465),(1135,6789217068525479542932),(1137,93091900251240875556249641),(1139,76171182144862937689981130),(1141,8781668099265033027716),(1143,8781713157805590405295),(1145,923340188796805266),(1147,3935257936545192331395960245731460),(1149,169882935984188),(1151,37783101282013821784203305),(1165,981897980142665818),(1256,864790092622274615),(1257,7084369445960928378933),(1258,6789217068525546659988),(1259,1044943977483493545),(1260,972892981521997977),(1261,1044959371652833443),(1262,3121509),(1263,4612231013362907709496),(1264,7748434234164920934421),(1265,14462598659850004201478),(1266,1582191371073917402547305542893572),(1267,68312389428000567644946627),(1268,1711436585125814325),(1269,14020088508101866037301),(1270,9408897944465281007823),(1271,9335119983611806351492),(1272,9408686257138436554922),(1273,1541626551262151142884897198227460),(1274,1062978719374139562),(1275,14351864145614343290884),(1276,14499483139698522718212),(1277,136904768422041),(1278,8338730055520019046437),(1279,589330491430522965431245996164),(1280,68726725320796),(1281,76473302905766062459060356),(1282,9335047917222749143172),(1283,15772303538),(1284,3481957),(1285,8191345281055680061587),(1286,140203705983135),(1287,3088693),(1288,1697916440126726180),(1289,1148557009375576286),(1290,1148557009375445199),(1291,7010609527555657932954),(1292,8191345281054270775475),(1293,140754468577483),(1294,8744747603266966757530),(1295,15234908305),(1296,1148554810352320734),(1297,1076469725167599760),(1298,3383659),(1299,13356005719799457685578),(1300,132506923385002),(1301,136902486597795),(1302,13355951676603929239594),(1303,1071985917487964323),(1304,1148549309974954128),(1305,195720049893412),(1306,11363757331797856657444),(1307,1121496924677259414),(1308,9335137948529943060535),(1309,1148557009374814313),(1310,3416445),(1311,732894659248564768110910144520),(1312,12064521930267762491398),(1313,468429891147431956),(1314,986407079744102550),(1315,1121528813937238197),(1316,1153058408301502617),(1317,122059885142166),(1318,233104586113080),(1319,1697914238821498888),(1320,140204713058526),(1321,27985223700),(1322,837767947586076827),(1323,1153058408301600951),(1324,16912449605),(1325,1153058409375342775),(1326,106664910282897),(1327,1153061707239137463),(1328,208915598630972),(1329,1148538315597201558),(1330,3088753),(1331,76472749431393404698706078),(1332,3383679),(1333,2924853),(1334,1121523865061073065),(1335,3416405),(1336,2793801),(1337,228706539601976),(1338,2793781),(1339,36573843421004216368701465),(1340,2924885),(1341,23958421524),(1342,3514709),(1343,824258248953872534),(1344,140754199847065),(1345,986403780403912854),(1346,140754603090110),(1347,16107503721),(1348,2785285),(1349,869299193969549462),(1350,10330415394599735599124),(1351,8389533797),(1352,1153058409375342773),(1353,7121298996997744017558),(1354,1148554810150625470),(1355,140754200043689),(1356,129207314800794),(1357,93393356740221557004337160),(1358,1711436584052072507),(1359,1121500773102297238),(1360,140754602934479),(1361,169882935853116),(1362,1139515171880214682),(1363,77380587377136758183862432),(1364,14020336212679246708795),(1365,855787295844245658),(1366,77380587570807485750182020),(1367,3088705),(1368,3449209),(1369,3514649),(1370,3088665),(1371,9371810785588751425694),(1372,3416421),(1373,2924873),(1374,1724938037890949156),(1375,1153060607593291933),(1376,176480005750844),(1377,3416373),(1378,1153058408301600949),(1379,2629941),(1380,1153058408301519029),(1381,140754200436952),(1382,100617462030486),(1383,139646433304617),(1384,7969669059509345591353),(1385,68727060865116),(1386,9445868005352244314257),(1387,11275214953),(1388,113945095673670252974342152),(1389,927846537807249552),(1390,1153060607593291957),(1391,8080529691030267969683),(1392,1121523865061089461),(1393,129206710624437),(1394,631420452507975990692365451397),(1395,140754603090127),(1396,9445872496305608679618),(1397,7121298996998348021926),(1398,132506721837219),(1399,70730351788226115544768659),(1400,8560118013149794607240),(1401,8560158545546440941704),(1402,1387164214124421145),(1403,14093884489946221781051),(1404,1391671665465532452),(1405,139104395337855),(1406,571692156758394553084105021472792922603524),(1407,77078356174461071859212433),(1408,23958618180),(1409,486445941139406916),(1410,4612172464368527310916),(1411,1387141674337476633),(1412,1711436584052072501),(1413,9408978994412817358902),(1414,9187302805307043135638),(1415,1080943633282965605),(1416,8080624266071344644251),(1417,9445881463366983557173),(1418,1711436585059000412),(1419,486445941139210260),(1420,486445941139087385),(1421,195720318353509),(1422,195721190801509),(1423,17046839417),(1424,186923151171609),(1425,869299193969524905),(1426,1044914836263608345),(1427,77380661164111953778835616),(1428,12215001209),(1429,1148524020670537849),(1430,1139543212715155644),(1431,9445881514499106807929),(1432,14315015698961427202052),(1433,1148557009375527057),(1434,11363739320698083385380),(1435,11806208973589176557600),(1436,186921540558873),(1437,11806208971939909074975),(1438,11806208971939237896224),(1439,5111763979158876888373617118019756),(1440,1148550411835998353),(1441,111225344855152482161532969),(1442,12961514582978916665251456569118343172),(1443,10883876259756947587076),(1444,10330469444392132485142),(1445,1148557009912447198),(1446,9187307307807158861960),(1447,13134626778165701025860),(1448,1148557009912430812),(1449,1657386792527921200),(1450,13577312604388730609705),(1451,1711436585059000380),(1452,1657386792662171752),(1453,139104932995256),(1454,309519166034519324153791029289),(1455,16644186239),(1456,136904835211304),(1457,579423041886100376785130193090),(1458,127556637876387),(1459,1121499673590669476),(1460,1071980969417171107),(1461,1153058409375244457),(1462,139104060407869),(1463,136898928885784),(1464,1153051261744062588),(1465,22817841244),(1466,111225344864161882050142249),(1467,6936804531912695750708),(1468,1585318752055468057),(1469,732894659248564768110910160904),(1470,22079569988),(1471,229260858990684),(1472,9408681751339450286230),(1473,9408978994410199916601),(1474,130857723322570),(1475,454896551471783977),(1476,193521630560348),(1477,1387139475112755225),(1478,1603411766451937348),(1479,9445854494553630441648),(1480,1139547611097579665),(1481,468429892758306852),(1482,13134568226422339837993),(1483,140754199945369),(1484,1153061708514558097),(1485,911201249574843662323308552240),(1486,1558330689530331227),(1487,1121496923267866760),(1488,1139547607875887249),(1489,1711436585461702748),(1490,1711447581383336028),(1491,3121505),(1492,4612109407374258118688),(1493,9445818464105330507885),(1494,140203772747888),(1495,633902378027508740759324074090),(1496,1711436584052023349),(1497,1148554807130644625),(1498,9482775010346799063232),(1499,16644186167),(1500,83022994088057),(1501,124804704379001),(1502,10805797016),(1503,1139547610761666747),(1504,13135230329792383557733),(1505,3449161),(1506,1477242807164387396),(1507,3481969),(1508,963155738054457713162245505030),(1509,8892375558364536348773),(1510,1153058408301207664),(1511,3023169),(1512,76471605598141849628164254),(1513,17047683217),(1514,855787295843999891),(1515,186923755470868),(1516,267426484283500700389851177001),(1517,855785096552530067),(1518,107900466575597107100811272),(1519,999914579286286495),(1520,14563868793),(1521,9150512897751291920504),(1522,1148557009912471697),(1523,15234900074),(1524,1022396838529867887),(1525,136905372664001),(1526,1148554808674230456),(1527,869297544769233049),(1528,468429892758183977),(1529,140204713124081),(1530,1153061708514156719),(1531,1153058409979224233),(1532,8633941019887496151101),(1533,869295345343127705),(1534,55617266225358528721338500),(1535,1148554810352271576),(1536,9371950397727291424942),(1537,923343489412317364),(1538,9482495752530923241638),(1539,8818439988574923710608),(1540,10330469446041131466772),(1541,633901772863550607099331477636),(1542,131957302050973),(1543,104465886896278),(1544,11585127268431583174682),(1545,107900798860221651618373673),(1546,855785096552530089),(1547,3121521),(1548,37783101322573159686864956),(1549,37783101322573159686701104),(1550,1711436585461653564),(1551,71939425087204546068152482),(1552,15168397490),(1553,140203706245310),(1554,8670825501939333480611),(1555,208915598770267),(1556,855787295844130979),(1557,131957099831405),(1558,819747501359243321),(1559,8670825501939333480623),(1560,1711436585461702716),(1561,1067481766225600674),(1562,8670825501939333480621),(1563,8228103644170304241823),(1564,77378373754336014710841499),(1565,129758144454863),(1566,130857052004518),(1567,9298082356639026282652),(1568,1135028615018684596),(1569,11806208975238779543577),(1570,6936804533563573993620),(1571,130857454584003),(1572,9482711950605160300746),(1573,124258908283043),(1574,129206710608035),(1575,1693419987928916024),(1576,195719848173609),(1577,102266796236858),(1578,128657424294033),(1579,107603769945603031427776580),(1580,1004404981955256466),(1581,1144042956669296749),(1582,864791192536604731),(1583,1053962167961600093),(1584,100065759715352),(1585,7969939302427774828676),(1586,8338932739496235008195),(1587,71032029764235371092492450),(1588,4888650044971483086125671260487812),(1589,1071980969417105571),(1590,8818561578617231671459),(1591,1144006672785547369),(1592,1004422574141300882),(1593,139650191573113),(1594,1053942376752324662),(1595,4612194980716792422441),(1596,4827795385798881102874204188049540),(1597,96718677547955176495046704),(1598,68614510202415040448053380),(1599,1148540513613627536),(1600,1117012562744901725),(1601,864790095776915513),(1602,2842965),(1603,140754468831325),(1604,1153058409375260825),(1605,23623090193),(1606,180327491108871),(1607,123875410563966681466545386598760192196612),(1608,140754200436920),(1609,1022421581367271574),(1610,21103076649220553042591711637287256068),(1611,111225344864159681416126505),(1612,96718234826099056934559785),(1613,1643063358686027056311617028407300),(1614,121510666272957),(1615,23690182724),(1616,131957099675729),(1617,6004321182858131837627412322263048),(1618,176477925244960),(1619,855785096552530073),(1620,869299193969524889),(1621,792315779695403474408115183657),(1622,96718751605150747711578137),(1623,11363937509868415967285),(1624,11363865421487649783861),(1625,999917878626410649),(1626,13577375657532561645672),(1627,13577375657532494512229),(1628,12987588775371285954584),(1629,195719848075300),(1630,23623090253),(1631,414361955600728089),(1632,28253659228),(1633,16643981381),(1634,2695449),(1635,11806208973589243666463),(1636,1769965783800217604),(1637,140754199969945),(1638,132506923630790),(1639,77380587566286841209553028),(1640,13577312605488242532429),(1641,12101532530699741241369),(1642,62266099929281262238433412),(1643,1387144423116546077),(1644,1387141124581662749),(1645,207266062893157),(1646,1445688469493293076),(1647,2398355985748246044697),(1648,140754200043673),(1649,1080995314088116392),(1650,77380587566303886122811524),(1651,864760954154901563),(1652,562985691307745305),(1653,1531279404817621017),(1654,1121502422502916120),(1655,8855491103255029473344),(1656,1080992561953103972),(1657,1603340847951945764),(1658,228706002649180),(1659,10920940896786378424337),(1660,60150811817876934125289604),(1661,542273051983463055350740156548),(1662,1144020970262388862),(1663,1143983578141761573),(1664,9371810780636921716795),(1665,93096659623805182041038889),(1666,2398355985198490230809),(1667,9371513475986608267305),(1668,837765199746654375),(1670,10330428900450614059016),(1671,8855491096657959706676),(1672,186923151171603),(1673,1387141124380196893),(1674,1085496718383661222),(1676,193520355368992),(1677,106115422937241),(1678,209463274078240),(1679,1878035133500973082),(1680,614080526323379183558149144696),(1681,510089935508051612032952303656),(1682,7600842277073078845480),(1683,927840490963058740),(1685,96718677547956825963823129),(1686,96718751605150747711701017),(1687,11363446580124026429460),(1688,10920940896787183771665),(1689,2629947),(1690,1071986469458690123),(1691,10920940896787183771655),(1692,1071980969417171119),(1693,193520355352608),(1694,990912328639266975),(1695,12101532525202183102489),(1696,12101573063096387575833),(1697,1558297154224087069),(1698,129206710624419),(1699,13577312605488443883597),(1700,11806208975238712434713),(1701,11806488200064876847129),(1702,1477242804748230681),(1703,124259512279187),(1704,136905372663992),(1705,77682819030216393684041930),(1706,873803893108531264),(1707,99143944953953997900029977),(1708,292768064599400473),(1709,1080925486777180197),(1710,279798931323641768027426439172),(1711,4612109407375264800821),(1712,13577312605488242335813),(1713,136903694680233),(1714,2892097),(1715,8670825501388973662362),(1716,96718751334932021290401817),(1717,11806208975237974138905),(1718,139104059367485),(1719,579412764798963876194101248154),(1720,1116998264529788969),(1721,1896074823731028004),(1722,1657386792662138897),(1723,107598567391804996419231785),(1725,13134590746069744132137),(1726,8744621485983115149468),(1727,1387144423384981529),(1728,111225787599528250737033264),(1729,62266099888742817472839812),(1730,16783045080763465282265730682632323076),(1731,11363464596172608577555),(1732,1121496923871936648),(1733,1927017100693637863179502787624964),(1734,128658095358058),(1735,819740354534367378),(1736,140204444229785),(1737,140202632405182),(1738,17114456254),(1739,9372022455321329320094),(1740,9187334333254019203238),(1741,3023205),(1742,15532644956004581548073),(1743,586854307718535750471763902618),(1744,855786745484386458),(1745,8117553796212875288733),(1746,186923084062745),(1747,846779546229489727),(1748,9334971339537013407876),(1749,13134568226422339837997),(1750,1445724206037213237),(1751,122608432717980),(1752,552179292749725569595087159432),(1753,8191300233513259163815),(1755,13023694084103609974816),(1756,7084410014100092207259),(1757,188180185631259202587132502020),(1758,2048694218993678615765227875123204),(1759,9334894773945100435604),(1760,72542707243241762160746597),(1761,1148554809076883643),(1763,423388946870214681),(1764,1076482370826461334),(1765,1148547112294277310),(1766,584378731273521082861757259978),(1767,2292179710788899701300552513527849),(1768,59380608049172),(1769,1089593),(1770,230905831325756),(1771,4612172440176251281428),(1777,1139547610493231288),(1778,22818037861),(1781,1148557009375445182)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2467496,get4 s2467496 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2467496 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0x9a014c6930e4d 0x227419088a90306 0x9e00d80251132 0x1ec4140840d03d1) (w 0x374c2f986dd10ba 0xcac454833310aa 0x206c19788070362 0x940138895064a)) (q (w 0x2c00488b10036 0xfe457242c3800e 0x22d437b440d8036 0xd44638816f081a) (w 0x218c1df838f13e2 0x1a24542872b0e5e 0x1641fc82c31172 0x201451e80ab00b6))) (q (q (w 0x1b7442b8ac3166a 0xccc42a8dd30be6 0x201c0d8832b1152 0x2254192881b065e) (w 0x22c400d8025004e 0x166003800b0012 0x16e2d9869711dd 0xccc42a80590b91)) (q (w 0x1c0128027112a 0x1e00d800b0012 0x1bba004c78d1469 0x6a44f9400b8c0a) (w 0x11840d5401b835e 0x1b64428402588d2 0xb2c19e81be804f 0x1a4c2f34059858e)))) (q (q (q (w 0x52409940ab8b66 0xb0e0a7818a8357 0x10361d7814f0e15 0x4c22e4c23f044d) (w 0x17a42f1475b828e 0x1c367803b007a 0x5540a483708ec3 0x22560038a028f1b)) (q (w 0x27fa44cc00713dd 0x1c032489d800e 0x22960038a0480cb 0x20da0e5c0070395) (w 0x1c5fe4837800e 0x195600386549153 0x31f2331c0070cc5 0x1c47548b1800e))) (q (q (w 0xf6003803c916b 0xea45cc00718c5 0x1c03e403b800e 0x231600388f680fb) (w 0x1e201cc0070071 0x1c03d4079800e 0x23ae0038c7880f7 0x33ea477c00718d1)) (q (w 0x1c66a48f7800e 0x27ce0038cf893df 0x33924ffc0071559 0x1c6054a03800e) (w 0x2ab60038cce940b 0x36a2572c0071b05 0x9fc3bb4007800e 0x28ee51d8b0e97fb))))) (q (q (q (q (w 0x1bf4587cb6d0829 0xc5c0c18c4f10c2 0x1b941014c0b8162 0x318e04a8091040e) (w 0x14c1f783f90771 0x15bc2d54c6980aa 0x3440b4c718302 0x31e6481800f0022)) (q (w 0x3c006801110c9 0x1cd454b4c7d921e 0x15c41c38282999f 0xfc439343878ae6) (w 0x1cc4672c69f19ab 0x33ee1f9872899f3 0x33e463e8d0b8b3e 0x178268bc73102ba))) (q (q (w 0x35e63008d2983aa 0x360e44c83b70e15 0x1c2c38383a9106d 0x36d60a181329b53) (w 0x3716265815500c9 0x14242cb812b0aa9 0x37663198b1a9ba7 0x21926edc60314d9)) (q (w 0x211a6eec2a90556 0xe8c03248478906 0x8943164ddf8742 0x379e31986109bc3) (w 0x37a61d2829d06d9 0x37b630283310dd1 0x17d40d88af911b5 0x37be14986c295f3)))) (q (q (q (w 0x2440eb832f0415 0xf8c4164df1812a 0x245c489836d07d2 0x1b3c1bb838f070a) (w 0x1ce43978bd2905b 0x24bc385870f0cca 0x2c41bb8057105a 0x16dc2d980750452)) (q (w 0xfa41de482d80aa 0x70c6314bd38872 0x240a631c05517ee 0x373c483834519be) (w 0x1d403980771a4e 0x247c318837705e2 0x1c9c20e89170782 0x1a8c02b86650c32))) (q (q (w 0x1c2c375870700aa 0xc9c5e84cdf8162 0x199430c872719be 0x15402b870b0e0e) (w 0x1bac058807500e6 0x18943ef46198d46 0x240c1408d6b0ada 0xefc19e833f120e)) (q (w 0x14c1e0841d122e 0xddc49786eb00aa 0x10742e58726883b 0x2c9a20ec6190dce) (w 0x245a2e5c0950126 0x282443785cb13d2 0x23fc0d889130b86 0x33a448145cb8c8a)))))) (q (q (q (q (q (w 0x241c1a08345122e 0xbc437385e90b96 0x107430c892f0dd6 0x2d407d45cb923e) (w 0x16dc42680590f22 0x1b3c02a804116a6 0x241c48f86450bd2 0x241c48182810306)) (q (w 0xce419e833f122e 0xbc437385cb1216 0x107430c892f0dd6 0x18c431d8bae883b) (w 0x2f322e5c097012a 0x366c6ec441d883a 0x248c27c86198d56 0x1b9c2f486450b66))) (q (q (w 0x2b2c4938be9123e 0x170220ec41d1266 0x13e423386ab1b36 0x15c2d986648c4b) (w 0x1074497870700aa 0x2e8a20ecacb0162 0x4bc2ac4b27947a 0x247c3198be6975f)) (q (w 0x2f462f68dd8979b 0x24bc5f3c56d1745 0x18945f489330e5a 0x282443785b31246) (w 0x2f342f684670b82 0x232a5e6c91f083a 0x16cc2ff89231062 0x15b4233892f123e)))) (q (q (q (w 0x2f344938739125e 0x105220ec41d123e 0x29f459c48319142 0x240a59cc4671066) (w 0x2ce620e8b390a66 0x2f3649181e70b05 0x2ce620e8b390b66 0x2d5c4998b51125d)) (q (w 0x18941bb886f17d2 0x2f3431980591412 0x16dc491866518aa 0x1b3c02a80570b66) (w 0x242c351841d0162 0x2cfa59cc5ed1672 0x25402a80571722 0x1b8c1054b3f812e))) (q (q (w 0x17642fa890718c6 0x2442d985b7167e 0x2ce4493841d012a 0x15b44974b3f8bd2) (w 0x24cc2338afb1726 0x16cc2ff81e71682 0x2cfc59c8927083a 0x2bee31a88ca883b)) (q (w 0x1b2a20ec41d123d 0x25c04a86c50e3a 0x2c163228b049673 0x2cfe43888251711) (w 0x246a5a0c587174a 0x1cc03b85950ac2 0x15b45a04b5180ea 0x18ec18a89de9683))))) (q (q (q (q (w 0x1804491891f120e 0x2e6439b89170b66 0x249c59c85e916a2 0x277e20e892b1682) (w 0x15402b85b30ccd 0x24ac58f86f113be 0x17c44954667883a 0x2ce648f841d13bf)) (q (w 0xbc41bb882d16ed 0x217443786dd16ae 0x79c31d85c31412 0x24ac367892318aa) (w 0x2ce659c891f083a 0x2ce25a0c645124d 0x4040684b398b66 0x1b345dd852a96a3))) (q (q (w 0x107449586671672 0x2ce631d85c28ccf 0x16aa5bbc12f06e5 0x2844544b9182f2) (w 0x3b429a4b998592 0x38c0814ba5883a 0x1b5c627890f05e2 0x2443b58a0910ba)) (q (w 0x315420e892b0126 0x243a3b5c5b3123e 0xbc451c810301b6 0x107449580930122) (w 0x2eee50f8667125e 0x2e1a5e6c0dd143d 0xc944838d27105a 0x40c36b890f065e)))) (q (q (q (w 0x1dac4938bbb179a 0x1cc03b8ba51206 0x24ac049809100ea 0x16cc62a891f083a) (w 0x161c5dc852a8ed7 0x287c20e892b0d9a 0x103c5a9482d8ed6 0x245c5858932881f)) (q (w 0x103c36a86d705e2 0x217442585af0dba 0x20cc5048ab9104a 0x24bc3198b1d09f2) (w 0x17c42d989230cce 0x1074495891f105a 0x24bc5c18b1e881f 0x20b620e892b0cce))) (q (q (w 0x2b4418b80db1205 0x28e4487882d122e 0x199c497841d1256 0x103c493876b143e) (w 0x18c43b18b1e8ed7 0x1b7442b8ab90b82 0x2c420789270ed6 0x24ac2f88667125e)) (q (w 0x103e48f8467083a 0x179c2ef81f90c0d 0x2e6c20941f98206 0x154a333c281083b) (w 0x135c355476b894a 0xdfc37b482d89a2 0x1041898a3e943f 0x14245054a398bf6))))))) (q (q (q (q (q (q (w 0x2543448b8e9417 0x9e45fe4a3f812e 0x2c2e19986ec95a3 0x15d62ba84630a19) (w 0xe4e1c985770df1 0x1c1a2bbc76d0509 0x1924598476d8ca6 0x2e3e0c981be963f)) (q (w 0x191449385ff1795 0x2e9628087f49737 0x246c2c5855f0b55 0x1d403980770a02) (w 0x2eee14d8d989773 0x33a25e6c40f0fe9 0x60c5dc4be98612 0x169c6934bb996de))) (q (q (w 0x31561e48d5897fb 0xa8c14d89131a4e 0x318e03a807300ee 0x2dca66fc40f0da5) (w 0x36664068ce98abe 0x2ee428088211236 0x24ac5b78c6319be 0x1d403980770daa)) (q (w 0x27e23cac795059e 0x163c68c4bb98282 0x12d425885b098c7 0x8d411d841a896b) (w 0x334c2df8b52846b 0x1ebc5e18bc703e2 0x13e42d788211046 0x10418981830502)))) (q (q (q (w 0x169c4814cdf8bea 0x2dba68cc2f10686 0x10241678b87061a 0x10e421d8377073e) (w 0x24c49385ef1a32 0x2e846938711012a 0x241c03b807500e6 0x1e5448b873b152e)) (q (w 0x1ba42fa8d188813 0x349c48384090bfe 0x1dc39d8ba1152e 0x1e5448b807500e6) (w 0x1e56660886c8813 0x24bc5cd856d1401 0x24aa204cb5f0812 0xc1448b8907199e))) (q (q (w 0x3052500c2fd0602 0x245c48583ef0536 0xc6418b8311120e 0xddc1634b5f85e2) (w 0x3d420a8b6f816a 0x217c4308ab30dfa 0x249c48b8c4f0306 0xb9c30083c107de)) (q (w 0x29fc19180d30416 0x2d7c0e380950122 0x244a07ac4091266 0x34661e083f91a92) (w 0x2f5409985011799 0x1054489837706de 0x60c03980531a92 0x2f3620489331a32))))) (q (q (q (q (w 0x11f43b781b30b89 0x21c44685af1a76 0x35844fc4d3b8be2 0x106c59e8481050a) (w 0x2cd426b84d509a2 0x5841f0807106f2 0x1e9c3db87d91a76 0x7343d287ab0f46)) (q (w 0x3e45a48bcd04b2 0x1bf468c82ef01a6 0x2f1c3e68ab3104a 0x217c4308ab91586) (w 0x60c36e885710ba 0x71c4638087111a 0x24cc5af85f1059e 0x241c07a8d270812))) (q (q (w 0x3d603b807500e6 0x3d448b83ef15d5 0x241c0e384091266 0x9545a381c881eb) (w 0x2b0c37e8d870322 0xde4627885710c2 0xca43008917124e 0x244c0e18203040e)) (q (w 0xa8c1528d27087a 0x241c07a829b14ba 0x1cc02a888d00ee 0x231c04a809100ea) (w 0x24cc5af82cf038e 0x236c48940f58812 0x1dc14d82a31a4e 0x1c2a0c8c07500e6)))) (q (q (q (w 0xa0449789270e5e 0x1064489837706fe 0xbbc1e083f9082a 0x1bf407c80d30322) (w 0x217c4308ac31566 0x2c40c186dd10ae 0x24cc5af85f1038e 0x72607a80410812)) (q (w 0x24bc1bb87310e15 0x102449988e30562 0x2e9409941cd8362 0x1cc029836f17aa) (w 0x24cc1f782ef081e 0x2d042e142558812 0x10ac1cf8a85125e 0x2b0c0e6891304aa))) (q (q (w 0x2d7c2f880b11572 0xb9c1908d270362 0x71c204893307de 0x1d403981c9122e) (w 0x17c453980f500ee 0x726204893316be 0x3d40e4829b17f9 0x1cc03b85f116be)) (q (w 0x3d6204893300ea 0x213449786451685 0x121c2c38bc31696 0x17fc49384f919be) (w 0x103c2f385e108e6 0x24cc5d98917038e 0x241c02085f50812 0x72607a892b09fa)))))) (q (q (q (q (q (w 0x213412ac75117a1 0x13e414082858d66 0x1a2434989271246 0x241c2fa81c90cd6) (w 0x24ac5d984fd122e 0x3d6204893301ea 0x248c27c86330c31 0x19ac3448693124e)) (q (w 0x24aa0e4c4091266 0x121c627804116c2 0x243c5008bc31562 0x179c23985e101ea) (w 0x103c20489330392 0x1ad21f0c4f9038e 0x248c31981e383c6 0x10424387f31572))) (q (q (w 0x78a215c92709f2 0x1784301890709f2 0x24ba0f1c1c7081e 0x24cc3188b9b15fe) (w 0x2ae421581e30812 0x241c02084870fe6 0x179c23985e10c06 0x13e40e3840f0392)) (q (w 0x78e49383e1109a 0x10521f0cb2b0051 0x19fc1e088411772 0x16c42c3882d0e56) (w 0x22340c1827f0b5e 0x1ad44998609010e 0x1346423867e8857 0x3d448781e3176d)))) (q (q (q (w 0x78c2ff8bb683c7 0x71c20781c90bc2 0x178207ac0f5121e 0x3d42f485ed175a) (w 0x1024499840f038e 0x7263998a3e81eb 0x17c42f6892b124e 0x29320f1c4091266)) (q (w 0x2c7449544d59412 0x1a2436386310392 0x25404b84091266 0x1804483831909aa) (w 0x78c04b80950d92 0x24cc0e4892b0d12 0x379449744fd8812 0x1b7442b8a6f0e5e))) (q (q (w 0x24ac39b8917062e 0x13f420489330392 0x1aa459444fd83c6 0x11cc2438041120e) (w 0x1f34355866b0bbe 0x2c9436e885d178e 0x191427c81e3081e 0x186627e8927125e)) (q (w 0x80c14d82a50385 0x75c1f783291646 0x24402a86d7121e 0x181c2048933012a) (w 0x186636d84fd0c32 0x19ac33fc5870e49 0x2f1c41286ab0b5e 0xc5c36e885d10be))))) (q (q (q (q (w 0x186448b87490306 0x1024499892f0c8a 0x249c36d84f903c6 0x10ac332461989fa) (w 0x179c2398c0b095e 0x103c02a805703ae 0x16c443086fd0f9a 0x1ad413c8b43120e)) (q (w 0x1aac335872b0782 0x24cc30c885d178e 0x20942d785870812 0x78c18b86dd10be) (w 0x13f449384f90306 0xf04587442b9652 0x18cc49186930e56 0x16bc2c3842b0c62))) (q (q (w 0x217c43088250dfa 0x2c40c183170dba 0x13f449384f903c6 0x10ae20489330c32) (w 0x1cc431983e11245 0x2cba1f0c4091266 0x2f1c1f086ab0cd6 0x2e0c39886dd10ba)) (q (w 0x24cc30c842b122e 0x249c27c81e30812 0x2a6c0e643e189fa 0x349c48380410362) (w 0x1cc03b8ba1199e 0x78c07a80b100ea 0x24ac5d9890f1402 0x10ae204893307c2)))) (q (q (q (w 0x170c2e0845d0035 0x95c06a8571070e 0x1aac16b86f50ae6 0x2f1c3e3886d16a6) (w 0x1f043dd87bf1412 0x13e44638087111a 0x79c684862881ab 0x242c2398ac50bce)) (q (w 0x1040e681ed090e 0x3d4058840f00ea 0x1cd449384f903c6 0x24ac5d9890f1402) (w 0x19a4204893307c2 0x10ac02a84fd00ae 0x333c49941e79226 0x2f040f343878812))) (q (q (w 0x21b43a887af1786 0x2b1421d83770dee 0x3540e6890b0672 0xfa4489842b125e) (w 0x2c404a80930782 0x13f449381e301ea 0x243c50087350816 0x241c20489331766)) (q (w 0x3561f0892b070e 0x349c0d88bdd1aed 0xa421c89230672 0x24c03a807300ee) (w 0x10244998735012a 0x24ba0e6c387120e 0x3544898b9b0856 0x241c02081cd07d2)))))))) (q (q (q (q (q (q (q (w 0x2ecc4878a01070e 0x78c07a84091266 0xf8449584fd124e 0x8ec12d8d8a81ab) (w 0x1ad4359813f08ca 0x334c24388c11ad6 0x1fe43f1884d01f6 0x1ecc3d887af1566)) (q (w 0x1041408cdf03de 0x13e4043888d0626 0x146c2ef41cd8306 0x1c1c33286930e4a) (w 0x15402b872d0dce 0x2c42048933081e 0x245c0e689070c06 0x78c27e892701aa))) (q (q (w 0x3561f0892b01ea 0x24bc233856d1609 0x78c27e892701aa 0x3d632286f481ab) (w 0x1cc456e41cd8ada 0x79e30186e883c7 0x254364868315a9 0xe1e2048933012e)) (q (w 0x249a1f0c3e90e4d 0x102449986450b96 0xe1e1c389268857 0x1b7222ecc691651) (w 0x11740f18917062a 0x1c9c058870b19b6 0x1b1c3188601120e 0x2ccc04a80970d12)))) (q (q (q (w 0x313a04bc4091266 0x10244998b1319b6 0x1c1c3188b1c88bb 0x7cc2ef44af8162) (w 0x11cc3c1866b10b6 0x212c24086dd0d56 0x282455c87f910ba 0x78c48b84af1066)) (q (w 0x103c233845d1216 0x1994318892709f2 0x102449980b10e0e 0x24ac02a809700ae) (w 0x6c45088c4e83e7 0x117620489331626 0x2d0c257ca65189d 0x242c0f18917062a))) (q (q (w 0x18c40f9890708ba 0x24cc05884f90e0e 0x24ac04b89270812 0x14c5e9843a812f) (w 0x7ce04a809300aa 0x7cc22ec32b1651 0x102449980d51206 0xe3c6ce8dd489fb)) (q (w 0xe3c43486dc8ae3 0x349c58984fd122e 0x24cc03a807300ee 0x13f6497842b0812) (w 0x15ce42b8a3d0691 0xbaa2e5c6dd0856 0x35448181d701c6 0xbfc30cc90f0536))))) (q (q (q (q (w 0x354481833b0b96 0x1e0e2808a628b97 0x241c18a85730db9 0x10ac48b85cb0ae7) (w 0xcdc59584388b97 0x25c49784fd0b96 0x102449980950126 0x25e49580d51206)) (q (w 0x17a42f58a3b070d 0x24ac2048933012e 0x243c6f88572812f 0x3544818bcb0dae) (w 0x1cdc48b89df1256 0xe1e2048933012e 0x277c49586010ae5 0x24cc04b8737122e))) (q (q (w 0x18a221cc3870812 0x2b0c15844fd844a 0x277c49586dd10ae 0x6c430089068ae7) (w 0x349c185838f0ae6 0x24ac03a807300ee 0x10244998737122e 0x25c493892f070e)) (q (w 0x145405a82cc8ae7 0xddc5198467034a 0x277c19d856d0df2 0x3544818573125e) (w 0xcee51e8a6f1572 0x29bc05a856d0a1d 0x6fc3a682cc8b97 0x2a741bb8913044a)))) (q (q (q (w 0x1aec31480550df2 0x215c2e58a3d0d72 0x240c49589df0dba 0x248c207838701aa) (w 0x1cdc48b84390c76 0x15b404b84091266 0x277c36e88570676 0x24ac2b98927125e)) (q (w 0xbfc30c89068677 0x15cc19d82f1062a 0x24cc4938737122e 0xcee04b892b0812) (w 0x1b5c48780e30f35 0x35448184091266 0xcec35187491256 0x2cac2184387812e))) (q (q (w 0x24c02a8053077a 0x24ac2048933012a 0x25c19d86a30e92 0x2fbc4874387870e) (w 0x35448183870dae 0xcec35187491256 0x1a8c3a4845d012e 0x24ac06a89030676)) (q (w 0xe94387433b812e 0xef60ca81be870f 0x181c2ef8519140d 0xbac3af871f03ae) (w 0x244085810305d2 0xcec397840f0126 0x38c04b84091266 0x240c49586d7121e)))))) (q (q (q (q (q (w 0x71c5c0443981aa 0x1ec459a81e91226 0x21740d882811586 0x1b74693890710ae) (w 0x10e41788325065e 0x277c03a807300ee 0x1cc448b872f124e 0x102449980970676)) (q (w 0x24ac36b890f01c6 0x7e221cc0d51206 0x11e429880cf0e3a 0x1b4452e829b054e) (w 0x1b5c48780e30872 0x24ac04b833b0e5e 0x103c049809100a6 0x35448184091266))) (q (q (w 0x14c0678102812f 0x35448180930122 0x24bc4f5892683f3 0x1024499872d0e66) (w 0x174497433b812e 0x1efc436833b0e16 0xb8c10189070322 0x244c1dc81c303f2)) (q (w 0xa9415389171a4e 0x2ecc199829b0546 0x1cc02a805300ee 0x24cc04a809100ea) (w 0x2c406a89030812 0xd145a64191812e 0xac448381a503f3 0x287c43687bf11b6)))) (q (q (q (w 0x35448180950122 0x64448782f3012e 0x2440fc42e3871e 0x25c06a8903012a) (w 0x6c447d82b0812b 0xaa40e18095120e 0xbcc1c782e31226 0x349c0c8890f00aa)) (q (w 0x7e603b807500e6 0x7e448b834303e5 0x240c20489330856 0x7ce497809701aa) (w 0x249c48b864503f1 0x24bc0f987330e6a 0x7ce04b84091266 0xd6c0e480290cc9))) (q (q (w 0x14c02b840b0772 0x1cb4385870700aa 0x25c05884091266 0xbd45ec405383e6) (w 0x1540f3890680ab 0xd0c37485e908ce 0x18c41bb8053122e 0x7cc39687070e16)) (q (w 0x1d403980771a4e 0x25c05880d51206 0x64448784091266 0x244299810c80a7) (w 0x25c029833f0126 0x374202ac0d51206 0x25448380b50bea 0x15e0298055057e))))) (q (q (q (q (w 0x19142158733124d 0x15c318870f125e 0x24cc0298055057a 0x14e04b80b10812) (w 0x1cb43998b41125d 0x15604b84091266 0x18c402a842b16e1 0x2f1c5a140558162)) (q (w 0x14440f3880f120e 0x17a419f8055016a 0x2c40f1891705a2 0x102449984f908ce) (w 0x15e04b80d51206 0x15bc021827f0ed1 0x12245a18b530ad6 0x29f43fc884b0a1a))) (q (q (w 0x69467988331572 0x119c27c80570592 0xb440f185e9122e 0x240c043888d067e) (w 0x25c02a80b101aa 0x14e02984091266 0x25c06a8a811205 0x354665890280af)) (q (w 0x21343334087812e 0xd0c6b989170fc2 0x6c42f7808705e2 0x3544818057120e) (w 0x2c4385837700aa 0x349c04b84091266 0x1d4039892700a6 0x10244998be500ee)))) (q (q (q (w 0x2a3c4934053812e 0x724029892f00ab 0x14e04b84091266 0x1cb4497873300a9) (w 0x1024499809700a6 0x1561a28d6280a7 0x15e05a8ab301f5 0x77a039c1c70f89)) (q (w 0xe1437b4075833a 0x21e1c7887480ef 0xaca048c37f11a5 0x375a049c0c105ee) (w 0x17ec65a4095870a 0x38c19282ea812f 0xfe417340b18536 0x146437340d58546))) (q (q (w 0x64653286dc821b 0x7262c585610b51 0x1c2a0f1c17b1689 0x1df440941f3873e) (w 0x14e029891e83f3 0x27ba15ec31b0db9 0x14c56d42bf801e 0x4400788b485c7)) (q (w 0x21aa18dc053001a 0x14c007800d0022 0xd6e1838b868677 0x363a204c5b31b19) (w 0x6542e4440f8152 0x10e61328d088857 0x378222ec2a313e1 0x16dc63545738b76))))))) (q (q (q (q (q (q (w 0x172e3468d788b93 0x148a30cc6cd1161 0xc5c42c4523860e 0x9601080248ccf) (w 0x169a00dc0210035 0x17b431245a78bea 0x15f403085808c4b 0x14c0a280648afb)) (q (w 0x1ae61538bda8b03 0x169a3a6c63f1b55 0xe417745a7861a 0x3c0068c7d0076) (w 0x1d7e029859f18fe 0x9b415fc053057d 0x1e9e0b88a228ed3 0x218a3d5c2610415))) (q (q (w 0x14c0078011001a 0x1f1634d87268f6f 0x1f1e2ce86990e49 0x30221dfc151077d) (w 0x16123ecc0c10612 0x156c2a98149098e 0x34572484188de 0x119c5e2484780a6)) (q (w 0xf0c69548598bda 0x24dc4b2886985fa 0x4c243ac96712c6 0x19144c6488d8152) (w 0x17c2c248b19322 0x154c0a48130918f 0x5c420148d38ab6 0xbcc183894e91f7)))) (q (q (q (w 0x241e25e84a89207 0x2ca485c1dd0bc1 0x822487c0e50256 0x1a24510491383a6) (w 0x119c64f8b88922f 0x248e36c8962923f 0x2ca25cc4d90971 0x39403c492782e2)) (q (w 0x24ae23980aa81cb 0x82a497c68f0e49 0x1194240493384e6 0xffc693446589ea) (w 0x76c03e44f58802 0x5d40b6855493bf 0x27c62c889e293df 0x2232500c63512d9))) (q (q (w 0x1a7c395488d82d6 0x28ee07382ee9423 0x8a251fc6030bc1 0x129a526c0170942) (w 0x2a52ec4df0896 0x1c1a005c3410e7e 0x89a531c0531b06 0x189c31585bb04ce)) (q (w 0x34008880494cb 0x89a54dc053001e 0x89e316862704d2 0x28dc19380a111bd) (w 0x77a56ac2a70026 0x5d461b4adb84da 0xdb4134872a95ff 0x2840754b0f87f6))))) (q (q (q (q (w 0x2c760a4888c9627 0x14042ad87830aa6 0x1782594c4e3164b 0x14c17585e30f4e) (w 0x14c0088d228f4f 0x14c44c86289657 0x5d41ff8d24965f 0x14c393872502ba)) (q (w 0x143423389569667 0x32419b8c449683 0x2d164508a1e866f 0x2d1e127824d0599) (w 0xbba5a6c0531bbd 0x2f8a5afc7270ed2 0x2d8602985990b36 0x2dc602980111a41))) (q (q (w 0x1c245c1c24d0595 0x80a5cdc053000e 0x32a101c053008a 0xe422a847100c2) (w 0x194c3154ba18142 0x3c01e85e4975b 0x14c15f800d0022 0x4fc259876e9767)) (q (w 0x4fe15882b50b8a 0xdcc1b6816d0355 0x225602988948967 0x227244cc0531131) (w 0x14c032489d80a6 0x288e0298a2280cb 0x28c2022c0530089 0x14c4524a3180a6)))) (q (q (q (w 0x72e02981ca914b 0x195241bc053106d 0x14c331465580a6 0x2ede0298c068cc7) (w 0x425dcc05318fd 0x14c006401180a6 0x3e029800e801b 0x23ba475c05311d5)) (q (w 0x14c47b48ef80a6 0x27ce02989f291ef 0x280a4ffc05313fd 0x14c5024a0380a6) (w 0x2ab60298aac940b 0x1a572c05315c9 0x14c6d4400780a6 0x2f160298d829783))) (q (q (w 0x8c2029c0531b89 0x12343bb4231846e 0xea41d38064846f 0xe741cd80649797) (w 0xdcc0b681328737 0x2f4e34f8726979b 0x1c1c5ecc65d000d 0xa046b54bdb8e16)) (q (w 0x2f8e51e8a6097bb 0x238a5f2c3ff1421 0xc144bc4bef94d6 0xbfc49c4305862e) (w 0x30d217fc305127a 0x2b1c1584305874e 0x12740324ac78826 0x2ff62aa8553024e)))))) (q (q (q (q (q (w 0xeae1d683ab00c9 0x1d52603c3f30e4d 0x19e45e44c098656 0xa5c32982289793) (w 0x1e341b7825d0552 0x132c12480650292 0x90c5de83709817 0x10cc0a7834300ca)) (q (w 0x132c39d8c0b086e 0x302e12f8296977b 0x30d6150829f10a1 0x65e0ce8197040d) (w 0x26920cec3f90e55 0x2584653831507c6 0x6fc1664c3785e2 0xd44099805f0192))) (q (q (w 0x31241144351864a 0xe94099874906ea 0xd441d083990746 0x1c9c623859909c2) (w 0x11dc34e85b5033a 0x30540ed82bf0072 0xba406f80db03ba 0xc9414d83f901aa)) (q (w 0x11c0918db086a3 0x141406285310166 0x27cc1f181d701c6 0xa6c65383f703ba) (w 0xaf21d1c0b1064a 0x31942fe84570abe 0x21442da85030a62 0x30dc4b089b10746)))) (q (q (q (w 0xfdc17188f713e6 0x38c0ee81d703b6 0x1b6c1a88ca70162 0xaf6192829b0daa) (w 0x11c42e284ad0035 0x14fc6a1811b1376 0x202440787971412 0x26c422b855f0a1a)) (q (w 0x17f417188f718ca 0x140c298858702ea 0x24c421e85b508f2 0x25840ee80e311fa) (w 0x4d200dc6d503ae 0x23dc20281898312 0x2cc023816d0206 0x6c01d8505018a))) (q (q (w 0x38c0ee81d703b6 0x1b544cb8ca70162 0xaf615e83250536 0x75c009829b11bd) (w 0x36c14d832505d6 0x2abc36e4351818a 0x2ee428185308747 0x30de2da86d2955f)) (q (w 0xb8c624c477155d 0x76c01d82e90802 0xa6c17581dd06a2 0x211a15ec2bd064a) (w 0xb9a1a8c69d0d3e 0xb22634c1dd07fe 0x38c15e4c6b834a 0x2f965f28846857b))))) (q (q (q (q (w 0x1b7263fc245052d 0x2b6618c804115b2 0x3da65ac77d10e5 0xc6402086dd156a) (w 0x32c02f81be956b 0x365457248a99152 0x336e07382e503ba 0x34262db85b50071)) (q (w 0x179c23d852717c9 0x39c1a88cdb1a12 0x824122829897cb 0x54c06542098416) (w 0x34ac5f187de99b7 0xe8c5ee4be386fe 0x26c06c4d198bf2 0x7744f985309a43))) (q (q (w 0x7746c982be9a47 0x349614d8be505de 0x774695c59d057d 0xa6c5f282ef1a4a) (w 0x34ee0ae82e29a4b 0x246c2f4855f0ccd 0x16545d9833b18f2 0xaf42c387230b3a)) (q (w 0x2f94692879b07fe 0x31e468c80189ac3 0x3419d8b2b001e 0x288c34e8689155e) (w 0x29fc1788d610e4a 0xaf414d8d3b05d6 0x1e6c69283ff0782 0x1b34298479b97ca)))) (q (q (q (w 0x34665d9831b0b9a 0x1b3428289df0bcd 0x346423d8aaf0a62 0x2f943cd871f0e42) (w 0x30f23cdcd2507fe 0x76c2db800f0d3a 0x11ec006803c93bf 0xa0460d4be588f2)) (q (w 0xa6c1918c149837 0x89e25282269a4b 0x1e2447c689111d 0x177455785310a0a) (w 0x3a4200807f181e 0x167c3958d3b8b3e 0x1e6c20080e905de 0x92414a479b8536))) (q (q (w 0x26ea6b0c6c90d82 0x1a344234d7788ce 0x18cc4dd4d798d16 0x1a5c34a88469b07) (w 0x119c52786dc9b1b 0x293e2fe80411376 0x34944b0831908e6 0x141428188509b1f)) (q (w 0x36a660785311b27 0x21745e38d830d59 0x27244e182810dba 0x19ac6bc8d8d134a) (w 0xb9c2f385e90642 0x140c42881db16ca 0x34944b083190536 0x1b4c0738d0901d2))))))))) (q (q (q (q (q (q (q (q (w 0x363c6d480e71a12 0x1e6c15e894b0536 0x34242f34d838daa 0x39c1728d791b1f) (w 0x36ae0ed88509b53 0x14c417585050a06 0x3c5f24db19b52 0xfac42382ea9b8b)) (q (w 0xfb4171829b0642 0x8541c482829b9f 0x8bc37b8d470d5a 0x1f44437884b145a) (w 0x20ac5048ab9144a 0x115c4538b4f139e 0x5c28184551742 0x18cc20589311186))) (q (q (w 0x8aa117c6d51376 0x6e410181a3051e 0x138c4e1822f00fa 0x179c2f4866b1b1a) (w 0x2b340738d090f4e 0xf0415e896103ae 0xf8c4cb8dcf07d6 0xc841f68db11392)) (q (w 0x1e6c36a829b1b06 0x170c10789fc8457 0x36344e18633145a 0x16dc17585e70cd6) (w 0x8be41c8ab903b6 0xa0e07385050a61 0x8ac0f086db0c0d 0x360c19083ed1b62)))) (q (q (q (w 0x8ae3cd86d50536 0x16d42818db30f4d 0x8ac1418b6500fa 0x360c14d83211b9e) (w 0x26ec1178a728457 0x5c416e8da91392 0x269418b8d830536 0x17a415e894b0456)) (q (w 0x8be36a879b16ca 0xaf41178be10a5d 0x2ae422b8b4e845f 0x26ec271885708aa) (w 0x17a442389c30dba 0x178c4e4826f1b1a 0x5c41728da90bce 0x21442da85030a62))) (q (q (w 0x8ac4d28317045e 0x1e6c15e894b0506 0x3432115cd830daa 0x293c4b0422f82fa) (w 0x11cc42880e7159a 0x373c4d2831708f2 0x252c6c1822b08f6 0xa3e36a82bd0f36)) (q (w 0x7c6118827b03e1 0x5c442382610405 0x76c1918acd0372 0x121436a8d768407) (w 0x11cc36e885d0f9a 0x1046e789a5062e 0x11ec147820312c2 0x8ac15e894b1b06))))) (q (q (q (q (w 0x25842fe879b0daa 0x8ac23d828f0406 0x1b543cd82bd1b06 0x5d4137800e8407) (w 0x35e4303422b89d2 0x179c1158c0f02e6 0x8c62db81db16ca 0x20cc3fc84670909)) (q (w 0x68c0d289bb1466 0xbbc0ba800f04ce 0x8c4239847b0a4e 0x1b6c4b085fd0082) (w 0x80c15e894b0536 0x1b543cd85b703b6 0x149c11585e68463 0x16dc1188acd1a4a))) (q (q (w 0x2142118c20303b6 0x9bc13dc00d0022 0x14b2147c17509d2 0x2144073831797c2) (w 0xaf42f386cd0b6a 0x1e6c1018231051e 0xb9418b43238daa 0x199a191c2bd0646)) (q (w 0xe264d8855f18de 0x8c46c982bd062d 0x115218bc6d50f36 0x2cc24fec4570916) (w 0x3e431c87a302fa 0x2acc6a386ad1946 0x217442f8bc70f62 0x27244e182810dba)))) (q (q (q (w 0x19ac6bc8d8d134a 0x77417385e70642 0x24c4461829b04a2 0x1042fe80d30632) (w 0x2ad2356cd2512c2 0x237c2fe894b016a 0x211c27485e705be 0xc5c06981730d5a)) (q (w 0x252c14d86d70b6a 0x34944b08203057a 0x1b541188d930646 0x164c1c443178f36) (w 0xae428743898b0e 0x2cc4d880b50abe 0xe24006816f0b2e 0x2a2c0ee89a50306))) (q (q (w 0xc5c42880e71476 0x252c14d83231a4a 0x364c1018587057a 0xc5e36a879b0462) (w 0x1b74059805710bd 0x26944f9818302de 0xa6c1778a8b03ba 0x11e46c9851b1172)) (q (w 0x258418c80410bfa 0x3ea02bc527159a 0x1f3455984850a16 0x199c36e885d10be) (w 0x15c6e789a50306 0x25842fe80410632 0x11cc23d8527159a 0x80c2c38231062e)))))) (q (q (q (q (q (w 0x1b5415e879b1296 0x80e13086c680af 0x7b200dc01b1b55 0x115c4dd81b103ee) (w 0x30453d8bd083ef 0x3a46c6894b1386 0x2c8a118c46701c6 0x39c68442bd8f4e)) (q (w 0xbac0738850862f 0x1b3c2db85b50647 0xc8e67e83228713 0x75c19486010579) (w 0x36a423d8846857b 0xbac17380e907d6 0x199e1f1836e8a17 0x28ea356c3290005))) (q (q (w 0x1e6e15381dd07d6 0xa3c3d1c4790bcd 0x2a4c1c482a519fa 0xcac07181d70006) (w 0x5640ab809e8713 0x2cc43cf89f7030a 0x32f42d78cc908b6 0x143c2888d2f0702)) (q (w 0x217c5378ac3104a 0x258418786dd10ae 0x25d446185870712 0x102c47e893100ae) (w 0x38c604899701da 0x1dfc428409f8daa 0x27c298847919fa 0xcac09b85f709f2)))) (q (q (q (w 0x15c06680cf01c6 0x26ea04fc0b50daa 0xad41598141004a 0x2b0c012c50f0a22) (w 0x17e436e885714de 0xa9c3568961061e 0x2d404f809901ce 0x23f4498805712ea)) (q (w 0x9204fc6d51392 0x622012c8fd1262 0x11c191810311ee 0x4c1958c0917f6) (w 0x1ab43cd80b3002a 0x26ea066c0e7054e 0x215c0a0cac315ea 0x3344a581598dba))) (q (q (w 0x1ab44b0830f0bf2 0x15c4ba80e7054e 0xc3c0ac40cd8daa 0x62602b86d512ea) (w 0xbac653801b132d 0x6244a5832b1812 0x1b5435689610bf2 0x6262fc81888037)) (q (w 0xad64dd82310bcd 0x2c8c1f58ae508f6 0x252c0c4896103ae 0x6c07180e91a12) (w 0x6e02b86d512ea 0x1b744dd8a5310ad 0x11e44eb85e90313 0x25d4060831119fa))))) (q (q (q (q (w 0x562191c0570daa 0xc4419189610bf2 0x56636a805712ea 0x5dc42f88250b5d) (w 0x13e418781030dba 0xe242fb8961008e 0x38c19585310b0e 0x33f423c81591296)) (q (w 0x25d404f80cd0036 0x6e36a89c900ae 0x179a04fc7ed0edd 0x33642885b5051e) (w 0x2fec4a58cff15b1 0x33f40e381dd13e6 0x17f402b897508f2 0xfac6e241598daa))) (q (q (w 0x4fa191c47b07da 0x168c3a685c3000a 0x2ae456189c30362 0x215c11089bb016e) (w 0x63c36e8271156a 0x21444a58d79051a 0xcac06980e915ca 0x56428582ef1476)) (q (w 0x2c8c4b0830f0bfa 0x11ec23c8cfd0646 0x24c402b89751186 0xbba05bc6d511fa) (w 0x3a09fc0e907da 0x16dc2f3868b0d1a 0x136c5d585c282b3 0xa0c55c84210846)))) (q (q (q (w 0x1f442b81b11476 0x17a42da86dd1376 0x25d434585e50bce 0xca44b082f100ae) (w 0x2dc09f81590a16 0x363c17743818daa 0x9ec1f5868d0f36 0x1b5409f81590702)) (q (w 0xcac29a413f816e 0x3a41f6852d05da 0x179c345868d04f6 0x1b6c09f86cf054a) (w 0x2de00d80b70daa 0x18c44e783771659 0x6c42e188e30562 0x215c55c8ac31376))) (q (q (w 0x25d44b0830f0dba 0x265c36a8c6f0daa 0x75c00d80570546 0x1b0a09fc6d5016e) (w 0x18c44e782730e7a 0x1ec42e18b3903d2 0x1b7442b885d1572 0x270c4dd8c6f0362)) (q (w 0x6c2d985d90b9e 0x75c4b0830f038e 0x15c36a8975016e 0x1b7440188568703) (w 0x1b544ba81b1061e 0x17a44dd838980ae 0x1b5405b81d712c2 0x26ec6378a768843))))))) (q (q (q (q (q (q (w 0x1b544ba8961061e 0xafc5fd894b00ae 0x4fc1c084210f0a 0x6c05b81dd03ae) (w 0x1da42f1401b8daa 0x4fe2f88388816f 0x17944eb828f05dd 0xa3a1c0c1d716ca)) (q (w 0x2f444e1422b8456 0x2ae4177822b10b6 0xc2c2f886dd10ae 0x15c4ba801b134a) (w 0xe0430089c903ae 0x26ec09f89610a62 0x3044a5428f8daa 0xbb41bc832f0566))) (q (q (w 0xa9415180cd132e 0x25840eb828f054e 0x1b7442b8ac3027e 0x6c4d2830b0be2) (w 0x26ec298805712ea 0x283c36e40cd8daa 0x1f640a0878e827f 0x8c44e441418daa)) (q (w 0x178c2f389bb0c02 0x34240a0896103ae 0x34c07180e71296 0x25d400d89a5019a) (w 0x3462066c0570daa 0x11ec5db83f507ee 0x1b742f889ba8283 0x1b543f08ab10463)))) (q (q (q (w 0x17dc2bb428f8616 0x1b74116825308c6 0x29f442b83550a22 0x1eec3e18ac30fa2) (w 0x10540be80c10566 0x265c1bc828f0826 0xcbc1e0894b0282 0x7840eb800305de)) (q (w 0x269418589311186 0x147c02b89750036 0x33423c8cfd0a36 0x340c4cb417d8daa) (w 0x147c177814104a7 0x2b0c23c8cfd0a36 0x25842fe86dd10ae 0xa3e4ba89a50616))) (q (q (w 0x5b44cb8cb10165 0xe0623c8cfd0282 0xd2c07f812904a5 0x27cc428838105d2) (w 0x2b0c14781dd03b6 0x25842fe86dd10ae 0x147c28d8cfd02fa 0xc2c36d80cd08f2)) (q (w 0x1b544ba801b134a 0x2b0c01240cd80ae 0x1b7405a885714de 0x5bc2fe80990166) (w 0x76c4f9896110a2 0x269418581dd03ae 0x14ac02b89750036 0x334296847919fa))))) (q (q (q (q (w 0x27841ab40258daa 0xfd44cb83790566 0x68a04cc3c1001a 0xfd41338997195e) (w 0x41207fc5b7001e 0x81a0bec32f008e 0x1141a586dd0bd2 0x105405a817702fa)) (q (w 0x2ac43ef82b3034a 0x1f543e98379166a 0xfd41308099132e 0x1b6c07f8be510a2) (w 0x25d400d89a50616 0xf04175847b00ae 0x33f401282ef02ea 0x334295852d08f2))) (q (q (w 0xe3c20a40258daa 0x2b0c42b82308133 0x6c4d2830b004a 0x9602b86d512ea) (w 0x11ec23c80ff10a1 0x14a411585e681ff 0x1b7442b8ac301fe 0xb8416e87a70bd2)) (q (w 0x39c68480e90616 0x379c4fe885081ff 0x7fc4dd8c6d169e 0x15c36d82e70696) (w 0x19ac2f180e30036 0x13a44238d8d1386 0x35e44e480cd0a52 0x3a40738d090bce)))) (q (q (q (w 0x2c1a0bec6d5004a 0x5f4151899706f2 0x215c55c8ac31072 0xc2c2f185e90dba) (w 0x39c68480e31296 0x2694066802501fe 0x1b5402b89750036 0x2d3c6c38d8482fb)) (q (w 0x265c4e183790e9a 0x26ec10f822108ca 0x230c2e8820104e2 0x11cc18588fd1262) (w 0x26ea0ffc5f7031e 0x31b44e181a50b06 0x2d240ff85e11b1a 0x2ae456187cd1566))) (q (q (w 0x1b7442b885d10be 0xd2c2e589c90bee 0x211c67e885105ce 0x3fc0be847b08f2) (w 0x6c4d2830b0db6 0x34c066805712ea 0x3424071894b01d2 0x3fe01286d501ce)) (q (w 0x31942f4804103ed 0x214429484e9188e 0x76c4f982bf12c2 0x3fc0e381dd03ae) (w 0x3a4073894b1a12 0xc2c066802501c6 0x1b544ba801b134a 0xad44ba401b80ae)))))) (q (q (q (q (q (w 0x5644e486cd00ae 0x6c6c981db0a4a 0x622012c6d501d2 0xbc402b89750182) (w 0x1b342f185e905d6 0x6c6c981db0da2 0x3c2066c6d5004a 0x34442918cd708c6)) (q (w 0x215c5378ac30a1a 0x26944b0855f0dba 0x3344a5832b065e 0x25d446185e30bd2) (w 0x1b3447e893100ae 0xbc40c785011362 0x76c368802505d6 0x33636a801b1b26))) (q (q (w 0xde417582f11a0d 0x26942908141132e 0x9417780cd0646 0x6c6c981db0da2) (w 0x3fe02b86d512ea 0x14e429d845b0ac9 0x143c2888413045a 0x29f43ef835506ae)) (q (w 0x1f0c56187d10f2e 0x252c06082b30f76 0xde407f8961065e 0xc8c0a089a5132e) (w 0xbc41e080cd0a42 0x76c01282eb05de 0x14046c989b1031e 0x24c447e801b0da2)))) (q (q (q (w 0x15c36a88c312ea 0x9620082ac8037 0xd4468487a30071 0x33601282ef1476) (w 0x22e4175832f0a69 0x16d436681d71a12 0xa0c2ce800c81ff 0x6426a8dd882b3)) (q (w 0x1a7400888151086 0x178c2f385e90c02 0x2f94055815901fe 0x1b6c01280cd07fe) (w 0xd420bec1d70036 0x18cc312418981d2 0x7fe421801903ef 0x1a7c0c48aaf102a))) (q (q (w 0x275c2f386010cd6 0xa9c36781d70156 0x8ae23c803c8443 0x6c0be82a70442) (w 0xbbc2938a1082fb 0xffc34f85b70bce 0x75c152802513be 0x212116c01b02fa)) (q (w 0x37c17640858d12 0x3fa129c4010463 0x277c5f281590d9e 0x371a07fc40107fe) (w 0x312400841598abe 0xab60d08c32851f 0xa9411084791189 0x3541f78aeb0d72))))) (q (q (q (q (w 0x11e46aa40d583ae 0x38c17582a50442 0xc440eb80d5127a 0x15c11682f10616) (w 0x11e411040d58036 0x6c15382a51036 0x179a110c05701aa 0x62407f89df17ca)) (q (w 0x940018c1518d2 0x37644b6422d83ae 0x179c292896b140e 0xffc34f8ab9181e) (w 0x5f436e89df10ae 0x94042896f0bee 0x88411682f103ae 0x1b6c00d805701aa))) (q (q (w 0x16dc07f80cc810b 0x1b6c0eb8221010a 0x16dc36940858036 0xffc200801081ab) (w 0x2cc43cc811c81ff 0x5f63c08356823b 0xe8a110c38500ee 0x201c00c8cab0bf2)) (q (w 0x2a6c4ef800d0676 0xfe41ff840109ea 0x1ca407f8c830782 0x3462116c15d14be) (w 0xb942f342b595ca 0xad403e85b5051e 0x100438f89df17ca 0xec177428f87fe)))) (q (q (q (w 0x8ac2988aaf0da2 0x1cac5088189181e 0x177451d428f851e 0xad614182a70e56) (w 0xad41ff840117c9 0x8b215ac0130506 0xad414787250d12 0x2ae46bd8814845b)) (q (w 0x210c18786dd10ae 0x349c59580190ec2 0x1c8c5dc875f13be 0x167c34f86890d26) (w 0x236a147c22d0b3a 0xcec2f48815027e 0xc3c54d89df1766 0xffc1f784f501fe))) (q (q (w 0xa3c3938b3307f2 0x3fe116859d0b3e 0xa9c00683ff16bd 0x16742cf80ff01ce) (w 0x77451d40ff845a 0x172209fc2a7001a 0x77417780cd0a4e 0xa3e11585e6819b)) (q (w 0x77406686cf054a 0x3362cf859d027e 0x3343af86cf0635 0x167407f87210e3a) (w 0x15c36b822d0b3e 0x326200dc0850036 0x18cc60940579142 0x1e5444340859af6)))))))) (q (q (q (q (q (w 0x25dc4c2837f0ada 0x2f942cf8a0d14a2 0x1b544c386890bbe 0x74c0ea860112fa) (w 0x6c36b8315129e 0x14c40b78d2a81ff 0x219406280dd0166 0x1b3436785b50bb6)) (q (w 0x261c0ea81d301fe 0x258c20582ff0daa 0x1b5c18a894f0616 0x63408340ff8036) (w 0xeea083c59f0a36 0x41c528872b06be 0xb2416381bd028e 0x8ac06280dd0166))) (q (q (w 0x179436686cf0b6e 0x253c30080ff0bc2 0xc2c18a82ff12c6 0x6c4c3868905e2) (w 0x3fe20586d50dae 0x41e2f38d090f05 0x2944116c56d1309 0xad62af897b0b2a)) (q (w 0x312a16eca6f16e5 0xb7442b42e18b6e 0x1b5c4be85f10dba 0x16d443243118036) (w 0x3fc188435f8b6e 0x1b5c00d8987056a 0x167c69540ff8daa 0xc4613581de856b)))) (q (q (q (w 0x1c9c60383f118f9 0x3fc4bc873702ba 0x1b5c00d89870d12 0x12bc5a940ff8daa) (w 0xe062f583150502 0x313c42b8ab917a1 0x1b5c00d80ff1302 0x2cc0a381348713)) (q (w 0x258c06e80c5058e 0x25e4178830b05fe 0x25fc4be85950712 0x1b3c2d9835f0e4a) (w 0xfc434f807f0d9a 0x6c36a898707f6 0x18c431443898dae 0x2ae45a785c112fe))) (q (q (w 0x25f423384810fe6 0x17a407f898109f2 0x179c36b801b08e6 0x9ac34f83890bc2) (w 0x6c36a898704ce 0x45c64743898dae 0x25fc2d986288747 0x17ac2e08b4f0c62)) (q (w 0x1b5c00d80ff1302 0x108e06e85308843 0xbfc2f386cd06be 0x217424086dd08e6) (w 0x10844198a090ff2 0x6c07f89810bd6 0x99c27c84670dae 0xfc44be80ff1302))))) (q (q (q (q (w 0x1a7c1c4872104d6 0x6c36b86d5130e 0x25fc31983808713 0x25f430385e10b66) (w 0xe064a789810db6 0xe020c8c19116a5 0x25fc2d9862904ca 0x1a7c4c086310c66)) (q (w 0xc54140819112fa 0x3fc4c0894f0bf2 0x1b5436b801b130e 0x25dc1d183568323) (w 0xbc416683770732 0x11843ae86dd016a 0x2364486889f08d2 0x1f445588561160a))) (q (q (w 0x1d442e181a510ce 0x26143228c2710da 0x260436a89871a2e 0x6c36b897d01fe) (w 0x2e540d781a912c6 0x309c43687510b86 0x253c2fc897d0c8a 0x345c4c280ff1302)) (q (w 0x1b5c00d86d5130e 0x1a7c1c48c2312f6 0x1b544c3819112f2 0xf7a1c0c6d70036) (w 0x58441680710fb6 0x21c45e388251712 0x23644868c2710de 0xe044a785f904a2)))) (q (q (w 0x26142b080ff1302 0x25ec0c889791a2e 0x261c34f83891846 0x58600d86d70daa) (w 0x26140b0864512f9 0x26040c889791a2e 0x1b5c00d898701fe 0x24ac4bf41618daa)) (w 0x1d445e18b4f0902 0x1918bd6 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(0,684613117816512517),(1,828762948696875158),(2,14647012050793696116740),(3,139101912670389),(4,4612100382032457539620),(5,1121528812863496361),(6,113261375897747),(7,113261375938718),(8,113262785314974),(12,1080970574069645424),(13,1499257),(18,1148518522240155807),(19,1144020968852832311),(20,140754603040958),(21,1614018),(22,106663500726279),(27,106663500726409),(28,106663500767378),(29,106663836401810),(30,109414427410578),(33,145138219417609),(34,1245321),(35,1376393),(39,2924841),(40,15089778950057228369924),(41,130306960498860),(42,136903694557337),(43,115154353575222151848828969),(44,75262569062031781549850772),(45,129758144192687),(46,208915598368821),(50,13691617436),(56,14942214005766452543494),(57,127558516334631),(58,819753550150434983),(59,1711436585125765173),(60,106663500832914),(61,106664373272722),(62,113812473921682),(66,34156213169750180115161129),(67,14056981969857986076708),(72,96718677764131257345040425),(73,1387141674270367769),(74,4612172439626495467540),(75,13577375657532561645609),(76,96718677547956825762471968),(79,12064512921968861904900),(85,140203504746662),(88,100617462005913),(91,8818588626605355614366),(101,85772108734610),(102,9408911456911484182703),(103,98966516703378),(104,98966516727957),(106,14094319779),(107,130857656189126),(108,1252030385236402194),(114,106663500832919),(117,819742003801809042),(119,11585118262331840045082),(120,1541633978902386855166546592972804),(122,1711436585461653596),(127,1974393),(131,9408911454712997658770),(134,1153058409375490247),(142,1541606744221375002852857072451588),(158,126951526295938895376941060),(159,927845989125177491),(160,8191250690068798955670),(172,423388397114400793),(174,17181958351),(176,11745427577),(190,1715905546915635226),(194,10625612834976808796184),(196,140203773059223),(197,88521290514584),(198,105563922088092),(200,69955795743290478173534408396673417270),(203,8560095491302897246344),(206,1148548761762881719),(207,1481743658012942404),(213,995415375020777618),(218,10773348923201055662114),(223,94569275629730),(224,98967322140834),(225,98967590576290),(226,98967590600869),(228,1585336896212131920),(229,139101912703165),(230,208915598811237),(231,1324087980348203042),(239,819750800968704162),(241,1582216135617543538238702254866436),(243,140754199969961),(248,6491103965106261146749767719919624),(249,1153060607593291963),(251,62129789821029),(252,2793753),(255,72544183126891644503048293),(257,77380144857966262831538351),(260,594281343638898662748470952072),(272,4612172441275964235802),(275,584378731273516566066379456674),(277,13355991186),(278,138550679674934),(279,10330469446041399926792),(280,7010591510957521100953),(282,11806407135271382786080),(283,145655974592827369775372087065332959723524),(297,9408668240539762811033),(298,231454781825125),(317,9371873826636075090046),(318,111225344855152482161369129),(321,122059079737491),(322,34156213169751831798743088),(323,11216124835161333678124),(327,1071980967269515410),(330,864788446912544936),(331,1080961229026328744),(332,1080969475564880044),(342,1067481769782395051),(346,140202699243687),(348,187473041522720),(349,2695489),(350,8892348563158944071849),(351,113261375971486),(353,121506840690840),(360,1153058409375244441),(362,414375150746861588),(364,9334921800491271078058),(366,27985223772),(368,14094344355),(369,113262516822174),(383,864791194214801465),(386,9335110951675620638893),(392,860287595661549730),(395,15235211415),(397,1071980969953968286),(398,115462077038759),(401,109414360539319),(411,58337607587423674300604569),(413,927847088032825408),(420,25502392428),(424,140203772854423),(429,454899300519288873),(431,124806784761910),(437,71335294326897291684176051),(451,1139540462862295221),(452,12819226745),(457,208915598417949),(461,112163139592379),(469,112163139592373),(478,94569476980901),(479,9298023808193998979221),(483,4612095878432830169113),(489,172876403910419723494068121908872589918212),(496,1153061708312879291),(516,15234908266),(518,9445872482560035266717),(519,100065961246871),(526,500948818420381056964006116135963753644080),(529,999914579285975187),(533,102266259726501),(540,102266125508775),(552,70730351792736862132076698),(558,1148521271623344298),(559,462796979918535004008360628671263985942532),(565,13691822274),(566,16107839694),(567,1663173),(568,1671365),(570,179225630400578),(577,15089787958356128956422),(601,66801195160903945496641682),(602,193521361985568),(603,128452353245149422426865732),(604,1712331),(605,128656686538949),(610,15906513102),(616,311994441502471184922318077958),(622,9445818463007429746864),(637,14027440332),(638,8781713157805590405283),(639,16107839692),(657,1387144422915153961),(696,37782916828106973918961705),(697,1062978718233223331),(698,22818037837),(702,16913244378),(704,112161730027669),(723,55528894308377),(740,130855172694179),(741,132506319184041),(780,1022435873541767314),(786,62129789829221),(806,479138344104260537382720759759145711747076),(810,132507057873052),(816,138554573168874),(817,71939757254703061325463722),(819,7121289991998452154522),(831,140754603065439),(852,1071984269831102633),(860,104465954168979),(863,5152356036069321987485702773211296),(889,13577312605488242237481),(894,3547457),(895,1715904447135522836),(933,208915598762085),(935,14499438098204019703812),(936,3449189),(937,14794631044877875544068),(938,869297544769233046),(939,75264524646595421894131848),(940,22818037765),(941,851282594758877330),(942,28253585428),(943,77077249176135473137303606),(945,1148557009375559900),(946,3121493),(948,131405465313438),(949,8670969634721743126723),(950,1153060609002922204),(951,14610163604140780027908),(952,14794640053176776130566),(953,126941195970631135958483012),(954,14351918195407746891782),(955,1582216129875072045039775274549252),(956,14610172612439680614406),(957,126034501605920164077453380),(958,3547417),(959,828762948696826006),(960,3121467),(961,140202431004822),(962,132506722255055),(963,3252503),(964,3547445),(965,3350807),(966,995399983804268701),(968,3449113),(970,25569304668),(971,3383643),(972,3186971),(973,106115154436243),(976,3252517),(977,130857051906214),(979,70126036326258505030189222),(980,8670969634171383210138),(981,70124745022643199228035208),(983,3449129),(984,3481897),(986,3547433),(987,1135020367473262716),(990,1148554810352296158),(991,3449141),(994,1153061708111528111),(995,140754603040975),(997,186925366075412),(998,3481929),(1000,3383611),(1001,3416379),(1003,3416411),(1004,1261043633348616214),(1006,106663500726277),(1011,1148557009375559868),(1012,3219787),(1018,124258908332215),(1019,6789226075724801400982),(1020,3514697),(1022,3187019),(1023,106663500726289),(1025,229255154540580),(1026,873800593164091450),(1027,873790697559441448),(1029,27985150020),(1030,3449173),(1032,414364154825449492),(1034,106663500726372),(1035,873787398353469464),(1037,873797294629208116),(1042,3514721),(1043,208915598770253),(1047,37783101322573159686963280),(1048,14056711752231344865312),(1051,139104396091548),(1052,3416427),(1054,3481963),(1055,3187055),(1056,1135029166586609861),(1057,1053948976305422442),(1059,113261375897751),(1060,3137905),(1063,3023201),(1064,1144020968852832382),(1066,1116999371088609400),(1068,180327491084358),(1073,1135013769598091388),(1074,873798394140835894),(1076,11806479192865622122521),(1077,873803891698974784),(1082,792339660444993427654208102452),(1083,12080996517),(1089,76473450290568017609162921),(1090,1139516821147672730),(1091,25502392380),(1092,999906331875066008),(1093,77380144655277889508679840),(1094,102265051635863),(1095,140204713058494),(1096,562982942528675865),(1097,180326886834193),(1098,1139541013624758459),(1100,139104127639708),(1102,8781708649255677542556),(1104,3121473),(1106,139103053766828),(1107,9334921797192333541524),(1108,455616644918155087181675405458),(1110,1085495066632831144),(1112,1080966173539803194),(1114,1071980969148563602),(1116,972892981253390482),(1118,1891580569146892341),(1120,11806208974138462511129),(1123,138553297830061),(1124,1071985919098699949),(1125,68726725247044),(1127,71032730817084561135534275),(1129,67103463608383188885553298),(1131,1153058408301404313),(1133,11363649248705535975465),(1135,6789217068525479542932),(1139,76171182144862937689981130),(1141,71939757254703061325463715),(1143,72846562340430663319314588),(1145,923340188796805266),(1147,8080498158685312499862),(1149,7084410014100092207255),(1151,37783101282013821784203305),(1153,819747495520706613),(1155,1053963822665654466),(1157,1071984269831102639),(1159,8080619758073737805971),(1161,8560118005452407857288),(1163,140204444623070),(1165,981897980142665818),(1167,62129185734748),(1169,100067638763572),(1171,63475652987732343903125651),(1175,1153061708514443471),(1177,8560118005452541853745),(1256,864790092622274615),(1257,7084369445960928378933),(1258,6789217068525546659988),(1260,972892981521997977),(1261,1044959371652833443),(1262,3121509),(1265,14462598659850004201478),(1266,1582191371073917402547305542893572),(1267,68312389428000567644946627),(1268,1711436585125814325),(1269,14020088508101866037301),(1270,9408897944465281007823),(1271,990912328639176863),(1272,118479416223113229988134918),(1273,896316942838980766),(1274,1062978719374139562),(1275,14351864145614343290884),(1276,14499483139698522718212),(1277,136904768422041),(1279,1153060608667246785),(1280,8633886943156057776180),(1281,1153060608600137921),(1282,9445872498505571590354),(1283,15772303538),(1284,3481957),(1285,999920078253678739),(1286,140203705983135),(1288,140202632265903),(1289,1148557009375576286),(1290,1148557009375445199),(1291,7010609527555657932954),(1292,8191345281054270775475),(1293,140754468577483),(1294,8744747603266966757530),(1295,1711436585125814331),(1296,1148554810352320734),(1297,131404995747998),(1298,3383659),(1299,13356005719799457685578),(1300,132506923385002),(1301,136902486597795),(1303,1071985917487964323),(1304,140203773190302),(1305,195720049893412),(1306,11363757331797856657444),(1307,1121496924677259414),(1308,10920981434130827083801),(1309,855784546461073555),(1310,3416445),(1311,1121527164266946726),(1312,12064521930267762491398),(1313,468429891147431956),(1314,986407079744102550),(1315,1121528813937238197),(1316,1153058408301502617),(1317,122059885142166),(1318,7637866384454172639403),(1320,140204713058526),(1321,27985223700),(1322,837767947586076827),(1323,1153058408301600951),(1324,16912449605),(1325,1153058409375342775),(1326,119860459299015),(1328,208915598630972),(1329,1153060608600146101),(1330,71939794188730202729169068),(1331,76472749431393404698706078),(1332,3383679),(1333,2924853),(1334,1121523865061073065),(1335,3416405),(1336,2793801),(1338,2793781),(1340,2924885),(1342,3514709),(1343,824258248953872534),(1344,140754199847065),(1345,986403780403912854),(1346,140754603090110),(1347,16107503721),(1348,2785285),(1349,869299193969549462),(1350,10330415394599735599124),(1351,8389533797),(1352,1153058409375342773),(1353,7121298996997744017558),(1354,1148554810150625470),(1355,140754200043689),(1356,129207314800794),(1357,927843789497942074),(1358,1711436584052072507),(1359,1121500773102297238),(1360,140754602934479),(1361,169882935853116),(1362,1139515171880214682),(1363,77380587377136758183862432),(1364,14020336212679246708795),(1365,855787295844245658),(1366,1153060608599883932),(1371,9371810785588751425694),(1372,3416421),(1373,2924873),(1374,1724938037890949156),(1375,1153060607593291933),(1376,176480005750844),(1377,3416373),(1378,1153058408301600949),(1379,19647332235249631598346276),(1380,1153058408301519029),(1381,140754200436952),(1382,100617462030486),(1383,139646433304617),(1384,18776927656597554358921924727409786884),(1385,68727060865116),(1386,9187302806956243468435),(1387,11275214953),(1389,1076460377775333538),(1390,1153060607593291957),(1391,8080529691030267969683),(1392,1121523865061089461),(1393,129206710624437),(1395,140754603090127),(1396,9445872496305608679618),(1398,132506721837219),(1399,70730351788226115544768659),(1400,8560118013149794607240),(1401,8560158545546440941704),(1402,1387164214124421145),(1403,14093884489946221781051),(1404,3984951619221715329065),(1405,563012083009683524),(1406,571692156758394553084105021472792922603524),(1407,1004406083547447455),(1408,23958618180),(1409,486445941139406916),(1412,1711436584052072501),(1413,1121523865061089433),(1414,9187302805307043135638),(1415,9408839380075791401135),(1416,8080624266071344644251),(1417,819742003801809045),(1418,1711436585059000412),(1419,486445941139210260),(1420,486445941139087385),(1421,195720318353509),(1422,121508518387863),(1423,960675626661704320010273554436),(1424,186923151171609),(1425,869299193969524905),(1426,9408839397119228428474),(1427,1878069771674411100),(1428,77077839544019370745839802),(1429,7600842277073078861864),(1431,9335124487216131555484),(1432,14315015698961427202052),(1435,11806208973589176557600),(1436,13134644789265474297892),(1437,11806208971939909074975),(1438,11806208971939237896224),(1439,209464549163100),(1440,186928251764776),(1441,111225344855152482161532969),(1442,1445724207110955067),(1443,1067454278904684692),(1445,1148557009912447198),(1446,112162871140533),(1447,13134626778165701025860),(1448,977382836045840533),(1449,1657386792527921200),(1450,13577312604388730609705),(1451,1711436585059000380),(1452,1657386792662171752),(1453,139104932995256),(1454,309519166034519324153791029289),(1456,9408956492909703970936),(1457,579423041886100376785130193090),(1459,1121499673590669476),(1460,1071980969417171107),(1461,1153058409375244457),(1462,139104060407869),(1463,828761849184362517),(1464,9150512897751291936888),(1465,22817841244),(1466,111225344864161882050142249),(1467,8080520683831013228691),(1468,1585318752055468057),(1469,732894659248564768110910160904),(1470,22079569988),(1471,229260858990684),(1472,9408681751339450286230),(1473,8744603467186022228116),(1474,130857723322570),(1475,454896551471783977),(1476,193521630560348),(1477,1387139475112755225),(1478,1603411766451937348),(1479,94569275646117),(1480,1585318752055189529),(1481,468429892758306852),(1483,140754199945369),(1484,6789217068525211025559),(1485,77380587426671405947003028),(1486,1558330689530331227),(1487,1121496923267866760),(1489,1711436585461702748),(1490,124259512311991),(1491,3121505),(1492,4612109407374258118688),(1494,9335137999664885350570),(1495,8117553796212875288723),(1496,1711436584052023349),(1497,1071984268488851614),(1498,9482775010346799063232),(1501,1121500773102297254),(1502,5132066195500445878982106867523752),(1503,1139547610761666747),(1504,1153060609002799291),(1505,3449161),(1506,9445872506752915439797),(1507,3481969),(1508,117572721930475793989894150),(1509,139101912670395),(1510,539799590273130441112164728978),(1511,3023169),(1512,195720653922405),(1513,140754602672303),(1514,855787295843999891),(1515,186923755470868),(1516,1139543212782231733),(1517,1153060609002799285),(1518,11806425149670294888473),(1519,999914579286286495),(1521,37782289463146641447387161),(1522,109413085233310),(1523,208915598811243),(1524,68723839246361),(1525,136905372664001),(1526,1148554808674230456),(1527,107901241541520082946400297),(1528,468429892758183977),(1529,140204713124081),(1530,1153061708514156719),(1531,1153058409979224233),(1532,8633941019887496151101),(1533,869295345343127705),(1534,71032583247640519694049452),(1535,1148554810352271576),(1536,9371950397727291424942),(1537,923343489412317364),(1538,9482495752530923241638),(1541,1080961228892078247),(1542,131957302050973),(1543,104465886896278),(1544,11585127268431583174682),(1546,855785096552530089),(1547,3121521),(1548,37783101322573159686864956),(1549,309519166034519324153791086633),(1550,1711436585461653564),(1551,71939425087204546068152482),(1552,15168397490),(1553,140203706245310),(1554,8670825501939333480611),(1555,208915598770267),(1556,855787295844130979),(1557,131957099831405),(1558,819747501359243321),(1559,8670825501939333480623),(1560,1711436585461702716),(1561,1067481766225600674),(1562,1144020970128171134),(1563,14094459058),(1564,77378373754336014710841499),(1565,129758144454863),(1566,130857052004518),(1567,9298082356639026282652),(1568,1135028615018684596),(1569,11806208975238779543577),(1570,6936804533563573993620),(1571,130857454584003),(1573,124258908283043),(1574,129206710608035),(1576,195719848173609),(1577,102266796236858),(1578,571992890763812889),(1579,107603769945603031427776580),(1580,1004404981955256466),(1581,1144042956669296749),(1582,864791192536604731),(1583,1053962167961600093),(1584,100065759715352),(1585,193522569961504),(1587,71032029764235371092492450),(1588,1148519072331612335),(1589,828761849185075237),(1592,193520355254301),(1593,139650191573113),(1594,1053942376752324662),(1595,4612194980716792422441),(1596,927837191354384408),(1597,96718677547955176495046704),(1598,927841590474686518),(1599,1080961229026295973),(1600,1117012562744901725),(1602,2842965),(1603,140754468831325),(1604,1153058409375260825),(1605,23623090193),(1606,180327491108871),(1608,140754200436920),(1609,1022421581367271574),(1610,21103076649220553042591711637287256068),(1611,111225344864159681416126505),(1613,1643063358686027056311617028407300),(1614,121510666272957),(1615,23690182724),(1616,131957099675729),(1618,176477925244960),(1619,855785096552530073),(1620,869299193969524889),(1622,96718751605150747711578137),(1625,999917878626410649),(1626,3121433),(1627,13577375657532494512229),(1628,12987588775371285954584),(1629,195719848075300),(1630,23623090253),(1631,414361955600728089),(1632,28253659228),(1633,16643981381),(1634,2695449),(1635,11806208973589243666463),(1636,1769965783800217604),(1637,140754199969945),(1638,132506923630790),(1639,140204444229801),(1640,13577312605488242532429),(1641,12101532530699741241369),(1642,1153061708312879279),(1643,1387144423116546077),(1644,1387141124581662749),(1645,121506236637330),(1646,1445688469493293076),(1647,4169419075902132002841),(1648,140754200043673),(1649,1080995314088116392),(1650,140754602696879),(1651,864760954154901563),(1652,22817841243),(1653,1531279404817621017),(1654,1121502422502916120),(1655,8855491103255029473344),(1656,1080992561953103972),(1657,1603340847951945764),(1658,228706002649180),(1659,10920940896786378424337),(1660,140204712665263),(1661,1153061707239137439),(1664,9371810780636921716795),(1666,2398355985198490230809),(1667,9371513475986608267305),(1668,15234949266),(1669,140754602696863),(1671,8855491096657959706676),(1673,1387141124380196893),(1674,1085496718383661222),(1675,1148557006153891894),(1676,8781650091464398717078),(1677,106115422937241),(1678,209463274078240),(1679,1878035133500973082),(1680,1252030385236402197),(1681,8191300225265311137942),(1682,104465887043753),(1683,927840490963058740),(1684,1071984269831037097),(1686,96718751605150747711701017),(1688,10920940896787183771665),(1689,2629947),(1690,1071986469458690123),(1691,10920940896787183771655),(1692,1071980969417171119),(1693,1148549308901286047),(1694,990912328639266975),(1695,12101532525202183102489),(1696,12101573063096387575833),(1697,1558297154224087069),(1698,129206710624419),(1700,11806208975238712434713),(1701,11806488200064876847129),(1702,1477242804748230681),(1703,124259512279187),(1704,136905372663992),(1705,77682819030216393684041930),(1707,99143944953953997900029977),(1708,292768064599400473),(1709,1080925486777180197),(1710,279798931323641768027426439172),(1711,4612109407375264800821),(1712,633898146676441610717519790248),(1713,136903694680233),(1714,2892097),(1715,8670825501388973662362),(1716,96718751334932021290401817),(1717,11806208975237974138905),(1718,139104059367485),(1719,579412764798963876194101248154),(1720,1116998264529788969),(1721,1896074823731028004),(1722,1657386792662138897),(1723,17046683717),(1725,13134590746069744132137),(1726,8744621485983115149468),(1727,1387144423384981529),(1728,111225787599528250737033264),(1732,1121496923871936648),(1733,1927017100693637863179502787624964),(1734,131407411396759),(1736,140204444229785),(1737,139652138025086),(1738,17114456254),(1739,9372022455321329320094),(1740,28253659227),(1741,3023205),(1742,15532644956004581548073),(1743,586854307718535750471763902618),(1744,855786745484386458),(1745,8117553796212875288733),(1746,186923084062745),(1747,846779546229489727),(1750,1445724206037213237),(1751,122608432717980),(1754,981873240057274514),(1755,13023694084103609974816),(1756,7084410014100092207259),(1757,188180185631259202587132502020),(1758,2048694218993678615765227875123204),(1759,9334894773945100435604),(1760,72542707243241762160746597),(1761,1148554809076883643),(1763,423388946870214681),(1764,1076482370826461334),(1765,1148547112294277310),(1766,584378731273521082861757259978),(1767,927847638929694901),(1768,59380608049172),(1769,120960977199251),(1771,4612172440176251281428),(1773,136903694655657),(1774,873801144262352950),(1777,1139547610493231288),(1779,13355951676603929239626),(1780,1139515171880214698),(1781,1148557009375445182),(1782,1153058409979240617),(1783,77380144857966264442167465)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2467496 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x644410855f0b51 0x1cac2c384f908ce 0x25ec0b081d512fa 0x261c34f83891846) (w 0x6c07f89810daa 0x60c6dd41618dae 0x35b42d841918302 0x7841e08191082a)) (q (w 0x177c15a86070e56 0x26142d986930156 0x191c324897f08e6 0x120424486310c8a) (w 0x261c36d85c1169e 0x584486889f0daa 0x1f3442b8ab909f2 0x1bf442f882510ba))) (q (q (w 0x17dc4bc86dd10c2 0x1b5c00d80ff1302 0x11ec070884684a3 0x9421c0c5290a56) (w 0x6f4166425188ce 0x191c32481908713 0x207c2e084890b62 0x203c5378a090f9a)) (q (w 0x13e42fb890d113e 0x1b5c00d80ff1302 0x312c43243a396e6 0x11e463e8dd306be) (w 0x21921efc50108f6 0xd4424f810703a6 0x14c407088470152 0x16542aa855307be)))) (q (q (q (w 0x15742af897b0a02 0x119c4b1894f0746 0x944185831505fe 0x25e40b086d5130e) (w 0x6c4be801b0dae 0x159c57d41618dae 0xc2e36782c884a3 0x26141d1ca8f12f9)) (q (w 0x1b544c381611a2e 0x1caa07fc0ff1302 0x6e448941618d26 0x6c36b80fe8373) (w 0x3fe14e8dbe8037 0x10861da865f0e11 0x3e213dc00f04f5 0x5e60bc85ab02be))) (q (q (w 0xf561ea83d713c5 0x7b21ebc5070ed5 0xdd20f6c1b1060e 0x192230c17102d6) (w 0x6c4b843a98752 0x11a600d89ca88cb 0x12be4e786d51395 0x250226ac5930aa5)) (q (w 0xcf416244f597d2 0x14e600d89cc8a17 0xb1229dc5990aad 0x35644a245658642) (w 0x15de4c8899f12de 0x424085814b019d 0x168e0a281308b07 0x176620083ff001d))))) (q (q (q (q (w 0x17760ba816d0aad 0x18a22f5c0170055 0x271a2f8c26f04ce 0x3a2fcc9c10c66) (w 0x68a2fec3fb07fa 0x1b644c1421f843e 0x14e436bc01b0d5b 0x1c8e63989cc8dbb)) (q (w 0x25fc4c08097129d 0x1d3655c884b0db2 0x26e23b0c6d912f9 0x266a2fccc2b0bf2) (w 0x27744f5476b8502 0x25d44e489a518ae 0xe3c4b547db9376 0xaa406a47ed9336))) (q (q (w 0x215e222802a905b 0x216e03080630775 0xac238801511e5 0x1bde61586f690bb) (w 0x217e283850900f5 0x11bc42ec85d0ab1 0x168a430c85f00fe 0x17ac43045a38146)) (q (w 0x227e39e86c690c3 0x273c462ca8f1391 0x23cc23548e39376 0x1562235c011001a) (w 0x142403e48f38a02 0x16642a989138a0e 0x275e23788f29257 0x275c235891309a9)))) (q (q (q (w 0x229a235c46f0bba 0x218423544d58536 0x215c2f3446b8bd6 0x27444e948578892) (w 0x260c17989a090c3 0x215c03d486190c2 0x9ac42f8559025e 0x11ac23785eb04de)) (q (w 0x3400d8b7088d7 0x154c283802a8bd7 0x180c60f485788de 0x27462c98010914f) (w 0x11bc2ee88570056 0x130427d446b88d6 0x25c4615822088df 0x177655d8cd28983))) (q (q (w 0x1f242bc29b0591 0x31f225dc4bb088e 0x100a4e9c27b0db2 0x2e6417549d78106) (w 0xd5c4c949df8536 0x1306260899293c3 0xc6a4fecd0f12e9 0x14cc2074a0f8d42)) (q (w 0x2eba516c5310a52 0x14242aa4a4f8a12 0xb2a52fc16d00f2 0x5b40984a73969a) (w 0x131c23841318292 0x179a235c46b098f 0x274453bc26b04de 0xa4444f49d182ea)))))) (q (q (q (q (q (w 0x227e39d8ce08523 0x1f2098c1310ab5 0x2b2253dc2a5054e 0x9bc1014aaf8e8a) (w 0x263454e899a8407 0xe141bf89669563 0x2ec43c083549567 0x2ad65d1898e8f03)) (q (w 0x2aee0a981550595 0x2ec44b78ba312d9 0x26946e3894a95b3 0x12940984ae592ea) (w 0xa8403c4131802a 0x4c2575c6d3189a 0x2acc3c041318a0e 0x2bee0b888468f03))) (q (q (w 0x22e2539c29d14e5 0x2c1636982ab0552 0x1b72583c21d0c59 0xbe44b54b2d8fea) (w 0xa8c6b742f992fa 0x9ac2f34b3387ea 0x1be458a8bf8966b 0x6c44b94b499562)) (q (w 0x263c1e4899c969f 0x26541e489a296bf 0x2e56673898c96cb 0x23da5ccc6d91309) (w 0x5bc2d148f783ba 0x2e862d182ca82df 0x5be2a9816f0ab1 0x2eae4c483cf12ed)))) (q (q (q (w 0x1e25d7c86108c9 0x2ec44b74bb78256 0x6dc0d14bb19322 0x189c134862c8347) (w 0x2f8605080389773 0x301e18d85c91169 0x1dac4ab4c098e3a 0x267c1e189808ed7)) (q (w 0x307e0a38c389827 0x1fc261cc38f1311 0x37321a9c3530fa2 0x80421b47f18946) (w 0x50c52a42018d7e 0x312e2b689949893 0x265a541c5011505 0x28044b74c4f9a02))) (q (q (w 0x315e05480389403 0x319615f884705d9 0x18d44c88a9d133d 0x31b637c86f517f2) (w 0x259206fc0df108d 0x2622637cab31872 0x1be455989651612 0x156469e8a5498e7)) (q (w 0xcfc0654a558da2 0x271a641c2cb058a 0x66446f4c8f8ada 0xa6c19388570da6) (w 0x27764ee85c09933 0x3a651c1dd05cd 0x19b44c0421f843e 0x32be0cd85e69957))))) (q (q (q (q (w 0x32c64cd863b1339 0x30c2673c22506e9 0x1e45074c31871e 0x257a67ec07b00fa) (w 0xaa467e4b4f969e 0x87c0ec800e99ff 0x179a0ecc2a90b6e 0x1b4a10fc4e509d2)) (q (w 0xaa46734d018556 0xd8e1b1862c99cf 0x2fd2612c2a91849 0x2ee40084d038e66) (w 0x1fc62838d3d0fe2 0x1b1a5dcc6d912fd 0x179a686c4db09d2 0x3432363c6c704be))) (q (q (w 0x2cb2687c011052a 0x2682596c4490a0e 0xaa688c983079e 0x34943ed4b2d965a) (w 0x345e5a6836c8fb7 0x179a596c5951659 0x8a4695c26504d2 0x351e33686249a5f)) (q (w 0xf242604d558c66 0x17045f789708983 0x2574356863b0642 0x264c4e589bf136e) (w 0x17a430085390036 0x1b1a356c6bf05e2 0x343c041868d08de 0x17c22286010e86)))) (q (q (q (w 0x1d6c62c81430d5a 0x11243f88559002a 0x2cb428384471a7a 0x11be22b846b0056) (w 0x179a100c7410401 0x1d0421b8ce31816 0x1d6c22484450402 0x5462c814300be)) (q (w 0x8063ed87228287 0x264c4d08d250981 0x181c100801b0dba 0x50c22b84af0bd2) (w 0x43c69e846b08de 0x156459684490fe2 0x165401584470a0e 0x34f43ad870e8287))) (q (q (w 0x5459681430ab2 0x50e01584470a0e 0x154a100c75b1741 0xac22385070286) (w 0x351c4dc41438bfe 0x21bc1a444379382 0x170436c8a09130a 0x238c2fc87f50ec2)) (q (w 0x112428384570bd2 0x111c0a184490fe2 0x169c4a441438056 0x50a222c95f1372) (w 0x13a435041438b2a 0x164c2cb801088af 0x11be19c82c488d7 0x271a257c07f10b9))))))) (q (q (q (q (q (q (w 0x11aa21bc5f9086e 0xac2238507095e 0xd843ad41438286 0x1c3c2ac8d3d0da6) (w 0x1116222897286c3 0x11241b081430aa5 0xac00a8507088e 0xaa410d83748287)) (q (w 0x50e2638142888f 0x27fa224c3a7142d 0xe6c1b8446b8e76 0x368415584ba895f) (w 0x14ba223c55b088e 0x345a25dc03d0072 0x1306539829d047e 0x1ab64b68b091339))) (q (q (w 0x152e368854b1b41 0x25c235fcc5d189d 0x156a363c9a1071e 0x1c8e2838011025a) (w 0x2aac1b982670451 0x156c25e8b4d0e83 0x1f6e03188c68eb7 0x3242ec49f0021)) (q (w 0x1a1431348c787ea 0xa8c6ee49ff8946 0x2aae0068b70942f 0x156c0aa84bd0b09) (w 0x2cb60978a0b06de 0xa74097875b1415 0x2dc61558b768eb7 0x156a5bbc3a71149)))) (q (q (q (w 0x24ba5d0c367093e 0x12a4527492f8b32 0x2fbe68889cc949f 0x3e2333c2a30ccd) (w 0xe20adc15f02b6 0xdfc60d40db81b6 0x302e36c898082bf 0x2ce260dcdcf05d1)) (q (w 0xe4c1e94c598362 0xef611f83bc87a7 0x2ff262ec49d0999 0x8740324bfd914a) (w 0x233e2dc88ce99c7 0xdbc1b6812719c5 0x343e003870e99c7 0xc1667183050751))) (q (q (w 0x10621d4c00d1655 0x2aaa595c08b011a 0xf4a671c3f707ea 0xaac59643d387a2) (w 0x16ec15488ea9a23 0x165c111800c91d7 0xaac5968a9906ea 0x35a268bc501025e)) (q (w 0x249c0064d478626 0x89a493c2ab165a 0x312a113c0170b72 0x12a2596c6f500ee) (w 0xca44414d6d80fa 0x22c2d848838396 0x220c4c14d6f811e 0xf041e483d91342))))) (q (q (q (q (w 0x2c1c367837287b3 0x15142a383a7043a 0x119c44943a7914a 0x220e00980ca8a8b) (w 0x2c462a98b110aad 0xdca6bcc26706dd 0x5341634d838552 0x4bc03e4d858296)) (q (w 0x225644a870a9b0f 0x2c826c7c8990af6 0x141c4674da994de 0x36ae2ca8724919f) (w 0x1fc62dc84a50fe1 0x26326d8c56d1691 0x1c9a6d9c99b143e 0x15b44e04dbb87fe))) (q (q (w 0x3c00888149b7f 0x27fe32a89fe9b8b 0x373639786830e49 0x34426e7c4bd0ab5) (w 0xff403c8d118a12 0x1842658b109ba7 0xfc41f987b69623 0x3c6e088149bab)) (q (w 0xdfc4cf4dc1801a 0x1bd437c88b10c8a 0x42a6eecab11bb3 0xeea6efc16702e2) (w 0x239a1ddc89d0482 0x128c46448e78946 0x2b6455a8bb09bc3 0x2b662738b28956b)))) (q (q (q (w 0x139c271845500f9 0x267c1bc896e9653 0xcec1e18c7c9bcb 0x22942a488c89be3) (w 0x12743134df38d9a 0x1cc43924df59a1e 0x258c59089389bef 0x92c0a380649bf3)) (q (w 0x275e04089d68497 0x12a26fdc1831285 0xf0c0be4dfd89c6 0x2aaa0bec37f143e) (w 0x35626ffc3f107e6 0x2edc2aa4e018786 0x154c58e855a976f 0x380e50a8aaa963b))) (q (q (w 0x2e1a702c8030fe5 0x27743a54e0786f2 0x38260c9803a93bb 0xb1405a81a51485) (w 0x3712521c467058e 0x2f8446f4dc5801a 0x38363b089ba9c17 0x3562707c4cb0cd1)) (q (w 0x25244d1897316ca 0x32a708c995139e 0x2f6438540a5814a 0x10844528bda97b3) (w 0x314c4cb4e138e72 0x385e6cd85c29c2b 0xb1270ccc0b1391 0x2961268b47014a)))))) (q (q (q (q (q (w 0x280a5a3cc5d1a1d 0x60c16a4a038e76 0x250262ec4f90182 0x26344b589bb18aa) (w 0x169c4a54e1b9336 0x387e4ba8e1d92c2 0x38864b5863312d9 0x388e26584c30d95)) (q (w 0x252a70ece1d1375 0x5140654e2597d2 0x216c1254e278146 0x92e71382c70592) (w 0x216e4d28e2512e9 0x21a227ac4f512d5 0x24f2714c8730dfa 0x1ba2715c2f305ee))) (q (q (w 0x275c3954e2d864e 0x38c66ae85b09c5f 0x24da719c3450dd1 0x1bba71ace2b05fa) (w 0x1cd43744e37868a 0x38ee3b4820a9c73 0x25d4712ce25139d 0x22846964e3d934a)) (q (w 0x341449c48a1953a 0x2e1c4ac4d0592c6 0x137427d4d2d9366 0x387c4dd44dd8d96) (w 0x25142d3895a9c3f 0x39064da896f1c7f 0x252c4ba8d591349 0x39161e485769c87)))) (q (q (q (w 0x1992723c1f71339 0x33244f84e49897e 0x392e0bd85aa93e3 0x3936045808d0835) (w 0x36d2029c24f00a5 0x58c6244db582c6 0x29360418a4c82c7 0x218226ac32109a9)) (q (w 0x102c71a4861855e 0x1afe1a686be9893 0x27ca477c5bb11dd 0x109c20649f383ba) (w 0x2da62db8b68881b 0xa42098c13107ad 0x165459242918cbe 0x297e0ba8a5e964b))) (q (q (w 0x13024e8c5b513a1 0x446e044c180c6 0x367e14e8d9e9b83 0x1d7a19bc05f066d) (w 0x18c5cd475f8b3a 0x1c163828bbc9737 0x3325dec8471a31 0x740c840cd8d3e)) (q (w 0x64614e8740803b 0x249a3a0c6cf19fd 0x12fc52e4927825e 0xc6c133862f0be2) (w 0x1c942cf82e30bce 0x36ac2d9802902ba 0xa9c51d4cff8d26 0x274623c89d09477))))) (q (q (q (q (w 0x2efa19bc3ad066d 0xffc06647058e0a 0x76045801c819b 0x1e023a0c2ab0e81) (w 0xc1c0da4781855e 0x1e8405d82b3056e 0x6d6598876f13ee 0xace39c86051c65)) (q (w 0xde46bf88db1269 0x1acc2918d5c8f43 0x346634887268a47 0x1f126aec3f10e66) (w 0x131436147c587e2 0x35fc4a044c58d92 0x35fc4a54dab9336 0x181471b4d7f934a))) (q (q (w 0x38d60c18d1c9c67 0x37fa3b1cbd90ec5 0x2f6639b8729125e 0x24bc5b08dff1a31) (w 0x1e25b0c73717b2 0x8a25ecc4a5044a 0x249c5ec84a9002e 0x1f6c2c2837302a6)) (q (w 0x15542ad84bd1882 0x2ca5ecc07f025a 0xaac57f8da1077e 0x34663ed8e0e877f) (w 0x1f6c70783690c55 0x28bc489892b0ab6 0x16646e584a30d32 0x38de25287228b33)))) (q (q (q (w 0x339c03f859b1ba6 0x1c22727c3fd025a 0x2c325bbc70716ee 0x5ec2d74e518546) (w 0x166c1fe872882f7 0x13e456886b29ca7 0xf2c13c84189cab 0x36866d0822884f3)) (q (w 0x211c63e8a171701 0xdc250bc2bf0022 0x166c6e94b818a9a 0x19a47078a1c9ba7) (w 0x395e5cc89ce943b 0x1be272cc73317ed 0x2e0458346ff8dfe 0x1fc41d3836a960f))) (q (q (w 0x22643808da2874f 0xaac45c84a5074e 0xbaa1d3c5010552 0xbaa5c0c0390076) (w 0x363c5bb4da385c6 0x1fde07187f69b1f 0x82a50ec24f1439 0x38944d24e5b84c6)) (q (w 0x397612681c49c4b 0xd8438784991795 0x25fc319898086c3 0x38844b74e5f92fa) (w 0x267c723899a9c43 0x2604042894e9c8f 0x39864b1897f12f2 0x26f44a18cdf12b1)))))))) (q (q (q (q (q (q (q (w 0x13ac2bc84fe9cc7 0x32842d744eb8aa6 0x241c2aa44ff9bf6 0x8a41b849078ab6) (w 0x82615f82089ccb 0x2542733c2e3153d 0x399c51b4e698de6 0x32f46388ad09ccf)) (q (w 0x1f844108cc70826 0x13fc4ce4c7186f2 0x32f66b4893689ff 0x331e4cb8c4f1c85) (w 0x27ea735c33f13f5 0x1ce46f64e6d868a 0x1ab431d896a9cdf 0x1d2c4cd86f51612))) (q (q (w 0x28b42ad46ad8d5a 0x3a44234e718a02 0x39d631d896c9ce7 0x266c73bc5a712cd) (w 0x20da73cc93d12a6 0x1ce45bb8bc10af6 0x114c2278e7096ef 0x1b041318294889f)) (q (w 0x35e41b944538d96 0x1ab62b686ac9af3 0x329a73dc40518c9 0x368e07183331b46) (w 0x1c1639d870503e5 0x1c8c11484bd095d 0x20403f812d00f2 0x1cfc30286e89cfb)))) (q (q (q (w 0xbdc5c54e7f8682 0x205c2d3881a9d03 0x22e42998807102a 0xf401c8530900f) (w 0x23a448e87769037 0x24843bb4e83915e 0x2d42459c8b311da 0x340598d7902a2)) (q (w 0x19a2490c2ab025e 0x37125a8c06100be 0xea463c8d270b4e 0x3a1e06082b69d0b) (w 0x14cc26280451c75 0xd0400582930c0a 0x2aa45d84e3b8e7e 0x2ec60408bd89553))) (q (q (w 0x38da1f4c3e90e51 0x1e271bc07f0102 0x38dc0968d1119ce 0x3a2e17986fe9d13) (w 0x70a0a5c14b0875 0x91c1b64e8d849a 0x2b7a747c295047a 0xaa403d4adf8556)) (q (w 0x178a748cd7916e2 0x177a749c5e109ce 0x177a74ac4e309be 0xdaa74bc5e30ed2) (w 0x18944be436b9132 0x646aa88149d33 0x16dc2da840910a2 0x286432d870e90a3))))) (q (q (q (q (w 0x155a32dc6d317fa 0x196424e870f06c6 0xc1632d86d1060a 0x15ec44c821d160d) (w 0xd8e2bc8bcb114a 0x112432cc6a1114d 0x152c1b184550a9a 0x282c428454d914a)) (q (w 0x2de05b8c068cb7 0x286630181d50bc5 0x178c2ef826d0d41 0x3c01e80b6960f) (w 0x3444744805b0022 0x141c42e8552980f 0x346274dc0830102 0x13aa74ecc3b06c6))) (q (q (w 0x1d04594847710ba 0x152c36982a90556 0x2042bc88a508e2 0x28b2275ce9d0106) (w 0x1b4c3fa82a90456 0x16d42db881a8a97 0x282c2aa854b1d3b 0x15345834e9f8a02)) (q (w 0x1d042a5822b088e 0x1fd46108aef0552 0x22942bc850106c6 0x16cc5778e9c888f) (w 0x111e2bc8501088e 0x14c45ea8e9d09d5 0x15e45e5844708f6 0x206a223ce9f0a02)))) (q (q (q (w 0x3a2402d8011001e 0x1e32275cd110a02 0x115425e85851a5e 0x152e3ed8cfd0456) (w 0x152e2a582a90da5 0x210474f8d1909d6 0x14042238d111d3a 0x13ac61d854a89d7)) (q (w 0x344468c88411d3a 0x111e2808e9f088e 0x2a5a0f9c73b03e5 0x152e38284eb8e76) (w 0x279a2a6c29d0da5 0x21644d9470588ee 0x31041b8478d937a 0x141c114812d0a9a))) (q (q (w 0x177c01d868d0ed2 0x2ddc3ed85ff0bc6 0x49c42f87a893cf 0x1a0432a831b116a) (w 0x1ea66888e89180e 0x4b474b844b0079 0x178a45ac5530aaa 0x1b125eac03b007a)) (q (w 0x161412f84cb0986 0x156c34681270bc2 0x22d44f3844b0e46 0x17fc3d48bd50a0e) (w 0x1312391cb771a22 0x39f4008828d0d1a 0x2f5428388b50fb6 0x2ddc68885ff0f52)))))) (q (q (q (q (q (w 0x1e1441687230e7e 0x2ddc68885011d3a 0x2c1a146c4470bfe 0x15ec2ad836b0896) (w 0x141c36988b506ce 0x1424680444797aa 0x2cbc03c8d968e47 0xd961b28a0306d6)) (q (w 0x33f42258a770cb1 0x15542ad857b06ca 0x111c36987f506ce 0x1b8417543658e46) (w 0x1e45018d8f080e 0x217c01c8cfd0076 0x111c1b286d10a0e 0x32ac73040398e46))) (q (q (w 0xd9e13786a086cb 0xe41b5c2a91841 0x2bbc4284039851a 0xe42d9865b0af2) (w 0xaac6bc89268073 0x12942c28bd502a6 0x15542ad8c41097a 0x288c2f044478a9a)) (q (w 0x111a3d4ce9705c6 0x4b471b80790a12 0x156c2258740888f 0x217e096854d1762) (w 0x22d6283850917a9 0x1ea42238b0710be 0x206a223c039051a 0x16142f88153124e)))) (q (q (q (w 0x155425e84a51a32 0x217e01c828d0ab6 0x206c1eb8d1913e9 0xa3442f812f06d2) (w 0x196242fc5010072 0x12a4599844b166a 0x155425e87db1882 0x217c1b380390ab6)) (q (w 0x111e2a6828d088e 0x4b409782e3051d 0x217c1468367088e 0x141c2848cfc851f) (w 0x283a147c85f051e 0xa3c1f383e510be 0x15345ec428f851a 0x1ea41f38501088f))) (q (q (w 0xa3c15480390cb3 0x397402d485f851a 0x1534223800f03b2 0xa3c01c85010552) (w 0x2d8a493c85f0c06 0x7640e280630fb6 0xaa400b854d088e 0x180c14789270a02)) (q (w 0x3a01cc03910be 0xa3c01c83e707ca 0x373c5774039851a 0x214432d812f038b) (w 0xe601c86cd0b66 0x1c8c3698ba100f9 0x76614680391226 0x22945e5821b06e5))))) (q (q (q (q (w 0x2da210dc2a90af2 0x762147c4e309be 0x1a5451741d986d6 0xa0c203465b8946) (w 0x2f2c5b88c33177e 0x16cc0418081051a 0x156c26f8a0b097a 0x16dc2da807d025e)) (q (w 0x217e01c81d90d9a 0x1614114815516e1 0x217c4f3c7db124f 0x4bc505855b097a) (w 0x16d42db85b300fa 0xe404181d90d9a 0x1e42258a828073 0x4b4223855b0556))) (q (q (w 0x17fc3d483e702e2 0x76601c8b77051a 0x177c2ad84771b0d 0x22d40ec868b1d2a) (w 0x30fa0ecc0390bfe 0x3104228844780c2 0xaa42ff865888a3 0x764146803916ee)) (q (w 0x76601c85ff0f0a 0x71609781c51415 0x249a146c6cd1d39 0x156c3ed8083092a) (w 0xa340978a0b038a 0x76436685b70b66 0x20b201cc03916ee 0x33c44dd41d98a02)))) (q (q (q (w 0x19663fa81de88ef 0xe242fce3f1369 0x9a42f048b58b26 0x2f444dd492784ca) (w 0x98c12f85e094ef 0x2d8e6d0837495df 0x22d401c8597141d 0x1ea456f822a9743)) (q (w 0x2c1c5d0807f124e 0x2f9474b4ba1916a 0x5cc0ba83be9763 0x2efe2cb8038877f) (w 0x3a5c3d48d170455 0x2e8645a8ba1177e 0x2cd25dfc22b1d2d 0x37045ae4b3586ce))) (q (q (w 0x1edc1d480190cd6 0x2d7619d8d270636 0x15442528a1d1d21 0x16c34b82230c5e) (w 0x2ee41b28760943b 0xdd415183658db2 0x2b7c03d84550aa2 0x22d401c8d2b166a)) (q (w 0x11e45824bd98a9a 0xe45078bd90a36 0x50c2cb8603116a 0x2e8401c866111c6) (w 0x340088b5c97b3 0x50c2e888ce96bb 0x129469e8d190c4e 0x2d7409683bf00f2))))))) (q (q (q (q (q (q (w 0x17a43018bd9143a 0x153445a80391742 0x15621dfc501105a 0x13242384b5d8932) (w 0x15441b0845508e3 0x2f2a1b0c7230a8e 0x11241b888a516ba 0x8ac4e88d2b06c2)) (q (w 0xe43918cfd141e 0x363c36f83a686c3 0x1b4c3918bbf06c2 0x27242f689ba86c3) (w 0xe42cb8360874f 0xdac28083bf116a 0x139427485de86c3 0xdac00a8bbe86d7))) (q (q (w 0x249c56f43bf8bfe 0xefc5ea800d0893 0x165c2ff836b0f52 0x3a1dfc03906c2) (w 0xdac1df8aed0b2e 0xd8601c83610bfe 0x283c4938adf177d 0xefe01c836b0f52)) (q (w 0x1984015846d0999 0xdb42a385510736 0xefc00b82a906ea 0x1ea4507892706c2) (w 0x12ba1cdc03906d6 0x34ac22a85510932 0x34ac56f43bf87ca 0x4411583be895f)))) (q (q (q (w 0x12ba1dfc0150e0a 0x32ac30944af966a 0x2f0c41e878d0db2 0x83c443886d10de) (w 0x1e6c2398adf06ee 0x283c25783e51af2 0x1d0467e812f0b26 0xe44718437077e)) (q (w 0x19840a185f906c2 0xe6e280882d0736 0x86c27288a706d5 0xf942a38a0f08ae) (w 0xe6c2a581f307c6 0x3a0f9c3610072 0x146c68b88b9143a 0xdac3d48e9708f2))) (q (q (w 0x180c32c821e8437 0x20ba1cdca03143a 0x370400c83bf89f2 0x44006866b0ada) (w 0x17a41cd831b0f6e 0x7cc501821b143a 0x3a10dc03906c2 0xe450e821b0cb6)) (q (w 0x7ce1b081f31406 0x7ca10dc3bd06e5 0x7ce01c85970a02 0x291c5d88449100d) (w 0x3a5c71d84790f52 0x7cc2ff803906d6 0x2bb4007436186c2 0xe6c28083608737))))) (q (q (q (q (w 0xe40f985ff06d6 0x1e41558b6283e7 0x165c0f9436180fe 0x2b7c03d41f38072) (w 0x2b7a134c45704d2 0x179403d844984ca 0x1792134c2691766 0x164c13482e306ce)) (q (w 0x16cc2db85b50072 0x341c4b0426983e6 0xd141b3c36512ea 0x54417880d11b46) (w 0x2cc37683770582 0x4bc293851b1af2 0x175c272803d1766 0x1b3c366803904d2))) (q (q (w 0x7cc2d985b70b6a 0x12be2038b6284d3 0x25d2264c8a51881 0xd941b389a51206) (w 0x1b641d1898086cb 0xe8e471843706cf 0x35e41bb8365074a 0x16cc2db86cf095e)) (q (w 0x7cc428812f0c06 0x35544a1436584d2 0x164c4638a3a8a8f 0x9a42e7885106ca) (w 0xe8a134c1f30072 0x214400683e50a96 0x7cc2d980390b26 0x4bc5b1436584d2)))) (q (q (q (w 0xf8c1968ca31702 0x16d4367826906ca 0x9a60f985b30b6e 0x16dc2da802706bd) (w 0x111c6208a4e804f 0x2cc16086ec86bf 0x11221b2c5270a36 0xd7c1b285e505c6)) (q (w 0x12bc041868d1af2 0x1b3401c8027025e 0x16cc2db85b50d9e 0x9a45bb85ff03e6) (w 0x16d43668806804f 0x1474490435f8b6e 0x1ba4373835f0b26 0x9c39f8e7f148e))) (q (q (w 0x17fc0f986cd0072 0x2fa4693402784d2 0x21ac4318817146e 0x16d4684803b00f6) (w 0xfd409f435f8b6e 0x164c6d1835f001a 0x2ddc0f986cf0072 0x296a1afc02704d2)) (q (w 0x9c1af83658e7e 0xd82013c2690bfe 0x16cc013812d02ea 0xe40f985b50b6e) (w 0xe61fd8a10804f 0x128c24a8b4b13cd 0x282c006855b0d3a 0xe40098509025e)))))) (q (q (q (q (q (w 0x2d2c42041f3804e 0x1a74489807d0e0a 0x7dc4214269804e 0x371400c866b0d26) (w 0xe413480110636 0x7cc14681f3004e 0x9a66c2818c83e7 0x10220f9c1d903e5)) (q (w 0x645ea866b03ee 0x2d0a146cbb31b8a 0xd7e3198bd11b36 0x7ca204ce631339) (w 0x2eca0f9c0270b2a 0x340c49784478d12 0x9c0f985ff0e66 0x11443ed8e6483e7))) (q (q (w 0x2d8c283829d0aaa 0x166c03f80811ba6 0x352224c12d07fa 0x76422444518a02) (w 0x394c6e181610e5a 0x9c0f9859b07fa 0x17942d986a083b3 0xf401d807b17aa)) (q (w 0x7ce34b862e8077 0x50a257c8a911bd 0x112c74b414388e2 0x1e9c60a44719d2a) (w 0x239a2a5c1d70662 0x1a5c69445518d2a 0x196615086d28baf 0x166e39a859b19f5)))) (q (q (q (w 0x1aaa223c5ff088d 0x196e27c8d7b1b36 0x1bf443a838f0561 0x1c8e43688730f7e) (w 0x275c20182e30f55 0x8243b48e5a8e83 0x1e366f88a9a8413 0x26044b7838f1d15)) (q (w 0x1eae18389348f37 0x201e0d88379158d 0x205e42e828f1ad9 0x234a416c5cf05d5) (w 0xa9406a4817902e 0x21761ff8bd290a3 0x38ba435c7331921 0x112c45348a98d3a))) (q (q (w 0x241c2ad80170b6a 0x229e03f872b02da 0x156c45ac44b188d 0x231e395816d120e) (w 0x29cc1d0823f06e5 0x7542f248e7853a 0x241c030888c9243 0x2712497cb1d0952)) (q (w 0x18ec4e549d18036 0xefa4f3c9bf136e 0x27144db89cb0bda 0x2d4c4b743bf8bf2) (w 0x16d43828010941f 0x28762798c9a8e0b 0x271c4e08de71371 0x2fe45138db2949f))))) (q (q (q (q (w 0x28f441c8a4f0dee 0xfc43a44a278bf2 0x1e2527ca110e4a 0x26da54dc5b50b6e) (w 0x6c4e28ac78bda 0x4ae095890695db 0x11ec4548283102d 0x35f240bc5950106)) (q (w 0x58c08148a9981a 0x58e7278aaa8207 0x2c762da85b700f5 0x2cd668780071705) (w 0x2d7626f844b120d 0x2dde04084a311a5 0x24125c1c64512dd 0x1caa5d0c9091a62))) (q (q (w 0x2d742ad4bb187fa 0x2efe39b872496bb 0x20c0b085b30f51 0x22a43834bd580fe) (w 0xa6c63448a98e16 0x13e41af4bd9864e 0x2fe66cd8b5286bf 0x26fa603c01b1325)) (q (w 0x272c4f3846713ba 0x16cc30185d69867 0x141c22588d2987f 0x234e00a85b50bce) (w 0x284a620c37b13f1 0x2f444c64a138d22 0x326e5e8899a98d3 0x354a655c8591319)))) (q (q (q (w 0x1aec2f8461f8c3e 0xe267dc5b317aa 0x11cc42c4d018b2a 0x24bc41987830ff2) (w 0x1a7c13588d317a2 0x140403f80831422 0x284c4e289b7137e 0x340600d8d010b2a)) (q (w 0x18c4233819f10b1 0x2ac2f885e908e6 0x308c13585b317aa 0x271468089b70d36) (w 0x67e2ca8a130036 0x1ca439586910e91 0x20c46989069427 0xfec135826f00fe))) (q (q (w 0xd5c0878cfb0a02 0x9bc52787250782 0x2a7443387d106fe 0x165450983fb1326) (w 0x26840cf89cb0ada 0xfc4508419f8036 0x26020cfc595033e 0x21d2509c9c702fa)) (q (w 0x1f4437e8cab01de 0x21b443388731786 0x237c22285771b62 0x11436785b70e82) (w 0x1b7c29986e30f52 0x14ac08785a308e6 0x20c49789070f06 0x28841ff83f10782))))))))) (q (q (q (q (q (q (q (q (w 0x9ac46987251696 0x1fc34f81d91422 0x3be0cf85950a02 0x14ac2aa805f1119) (w 0x1b7c68c84bf0cd2 0x16cc5ea85f10c5e 0x2d2c392850101de 0x284434f82671442)) (q (w 0x3be2ca819f03b2 0x4400781ff1b89 0x7fe72f8e98833f 0x1c12133c5f7158d) (w 0x1f2263ce9b098e 0x1dda2f8c4c701aa 0x74c74945f788c6 0x131c03e46698b6e))) (q (q (w 0x1222263c6d10552 0x340cf4741803a 0x1dde64d899c833f 0x25fa43acc69131d) (w 0x325a469c98f0786 0x2fc2874a4f8ce2 0x1cbc7298e02958f 0x325e39883e898d3)) (q (w 0x1ca264dc5b711bd 0x2efa5dac72b176a 0x7dc4dc4bbf8d12 0x1c0410e862a99f7) (w 0x28bc489892b17fa 0xd8c18249138946 0x1e43118ade860b 0xc160968ce7060a)))) (q (q (q (w 0xd8e34c89130e49 0xfe46e58e89142d 0xc145d84623859e 0xd8c5558e3707fa) (w 0x16cc200831a860b 0x14ea18dc1610d26 0x353c452842b0402 0x1a640408de10c5e)) (q (w 0x10ac16542018946 0x156c31587030b46 0x804366861f13da 0x1c940988a7b0102) (w 0x37dc251872b13ae 0x66c0ef41318d32 0x211c51887828403 0x17f4008881a86c7))) (q (q (w 0x1f6c73e442b87fa 0x4b44838555002e 0x10ac6118bb506c6 0x16540778501038a) (w 0x112400b8906838b 0x7dc4c64363825a 0x8aa215c98f1322 0x34ec3c18c0f1476)) (q (w 0x2d743c144498312 0x14ee280817102da 0x89a2d1ccab1321 0x17c2113c7db1c1e) (w 0x1e0c04080dd098e 0x299a263c50108f6 0x140423d8817092a 0x13245b845f18102))))) (q (q (q (q (w 0x282c3ed82290eb6 0x8a6077859500fa 0x181a264c65513e9 0x41c6b685df03a6) (w 0x1e0c29a80dd1d3a 0x2c92083c5010a52 0x140423d8817092a 0x4b4483461f8102)) (q (w 0x140423d84791556 0x20e430a475b860a 0xdc43ec820f0f1e 0x251c245870312e2) (w 0x19ac2ad8555154a 0x28340968e5301c2 0x325c4d0850107fa 0x36a43c7461581a6))) (q (q (w 0x239c40dc9710fb2 0x155424a855d114a 0x251c2078b130ab6 0x325c4d08501098e) (w 0x1e0c30a8aab01a6 0x26dc4e286330eb6 0x16546348305137e 0x2712182c01b01de)) (q (w 0x6c18289cb151e 0x16541b18aaa898f 0xd8e00d850101de 0x16dc3c285e91865) (w 0x140442087050452 0x131c5b083630102 0x3bc00d8305136e 0x132442a42298b2a)))) (q (q (q (w 0x28bc093812f06d2 0x128c54c8dcb0b32 0x3bc11481630d32 0x920b1c3050036) (w 0x67455582299a76 0x130440d43058546 0x34c07189471c4e 0x156c3c1855d114a)) (q (w 0xc1427184e70aa6 0x6742808c971342 0x188c0e2430587f2 0x3bc0b1801b060a) (w 0x2c844b841c58b2a 0x184c107845d0732 0x21bc4a3880d107a 0x2f9c31a80e310da))) (q (q (w 0x139c4e287490f06 0x15b44df81c50d1e 0x19ac18289cb0c46 0x58c1fc819d0e52) (w 0x58e00d80ef0b2a 0x19ac4df81f7136d 0x14ec6118deb138a 0x6c2ca80ef1556)) (q (w 0x1c9439885f0838b 0x58c2ca81c515b2 0x330c5be8858838b 0x26dc3c1855d08e6) (w 0x14040b0817113de 0x16545558dcd138a 0xc160e2801b01de 0x26dc107835310b1)))))) (q (q (q (q (q (w 0x2684239862b06f2 0x2c94087870112e2 0x27b409883c11bee 0x1a6425187c71532) (w 0x37344e283051b96 0x14040778595038a 0x4c600d81631326 0x15b45da8bbf077d)) (q (w 0x308c33581311396 0x3bc00d8aab0a76 0x38a454e41c58b2a 0xc1623d81c4841f) (w 0x2efc56c849f020d 0x2c9424a8081102e 0x14040e28163060a 0x2dcc4db41078b2a))) (q (q (w 0x2a740e2c86d101a 0x58423d8dff1342 0x15b40b189930b2a 0x41c00d81311396) (w 0x16145888a64860b 0x27b45bb81250fb6 0x372c34c84a31532 0x582092c5010102)) (q (w 0x2aac182878302e2 0x3bc00d8163024a 0x41e2ca8131020e 0x2a8452880ef033d) (w 0x2d2c349866b0e5a 0x1a4c29d81070b2a 0x16543968b4b0e52 0x1a740cf4125820e)))) (q (q (q (w 0x1ca439587330cd6 0x4c608380ef0b2a 0x1c94223866b033d 0x41c07785951542) (w 0x1c7c30f8bbc82c7 0x165409881630e6a 0x4c608381d901de 0x100404088a7118d)) (q (w 0x33ec4e041638e56 0x17e40ff817d033f 0x26020bec5f91426 0x5f472341ff9d32) (w 0x312c2aa810f02fb 0x2aec64143058aba 0xd8e3018b6a86a7 0x25244a08ad31289))) (q (q (w 0x1f240e382d705fa 0x38436f8a270bc6 0x1e0c294848b01a6 0x241c5ae855b089e) (w 0x391c0be83c3021e 0x166c04081d90856 0x19ac0ff853b0e52 0x58c34481250bf2)) (q (w 0x41c2ca81310a02 0x19ac2cd81d9060a 0x4c428081630d12 0x112409281070b2a) (w 0x4c4280853b02c6 0x1542098c1070b2a 0x10042518c3b1622 0x58e2d981610636))))) (q (q (q (q (w 0x1f6c68c84390c51 0x5f436f85e082fb 0x23ec28085550a56 0x76407781631b72) (w 0x16cc0b08917024a 0x4c434987250e6a 0x2592077c1070b2a 0x33640da41079566)) (q (w 0x192c413412586f2 0x3400788428263 0xbf44a341638022 0x256412a895682fb) (w 0x6d650f815f10da 0x3bc2c9851b160d 0x25dc03b896283ff 0xa046d6841280ef))) (q (q (w 0x2cf47184255871e 0x207c4e48cd704f2 0x1ce42c687890dfa 0x2b9465f881314de) (w 0x2fa42af8da5139e 0x252c47e88c30306 0x26c43738975134a 0x261c1a2834105e2)) (q (w 0x331a16bc33d0662 0xcc419e82d7004e 0xb5e6b183450682 0x18a2182c1b11725) (w 0x14a43668d93195e 0x11cc4a585870a66 0x21646698b890cd6 0x2f1c3e6881f0de6)))) (q (q (q (w 0x6c4078a6f139a 0x27242af84f90a1a 0xc6e4b083a71376 0x12941b4caeb057d) (w 0x189c2f38df31a56 0x19ac2398df50c52 0x2f1c3e686f310b2 0x14321dfcc3b0b66)) (q (w 0xac5a3442b901e 0xefc215855d0fe2 0xe9c6bb8c3b08da 0xefe4e489611376) (w 0x35dc1df831b1361 0xebc39d87088637 0x974130836c877f 0xf146b5425d852a))) (q (q (w 0xe24032427584ea 0xa2410543898756 0x132c2bf43c583aa 0x113e68e8c268893) (w 0x115636786d108a9 0x152a22ece950951 0x127e2d984958c06 0x13064b58159134d)) (q (w 0x131e2b6855f135d 0x1b442818e090589 0x17bc3228d728993 0x38c2c144e78362) (w 0xddc04980428a77 0x1574664870f0ece 0x18c432289cf0a1a 0x1efc40689311186))))))) (q (q (q (q (q (q (w 0x25846c489870b82 0x1d440d281b10366 0x13e42448a33007e 0x27241d387511786) (w 0x273a01fcd771376 0x3042b6894b0566 0x2584021c5110a1a 0x1d445198acf0367)) (q (w 0x20344dd8d77007e 0x15440d881b28aa3 0x35dc4dd880d007e 0x6ce3238b1e807f) (w 0x25da01fc03f0a71 0x258c49c89791a96 0xde466e8b368aa3 0x25dc3368af68b0b))) (q (q (w 0x2ee436c898112f2 0x1bf436c85508b2b 0x166636c89788aa3 0x25ea2a8c55110e5) (w 0x17c636c859b8b16 0x185604a8c391bad 0x25da30fc1f901f5 0x261c4c289391142)) (q (w 0xdfc37d462392f2 0x268c6a389948df7 0x1442380c94912be 0x26a2382c7cb14b2) (w 0x1d264d389af0c76 0x26123adcc5b139d 0x1afc5d5476798ea 0x5b46cb46bf989e)))) (q (q (q (w 0x252a3c1c37306da 0x86a3e4c9390db2 0x1c2441b8abb0292 0xa7439c8bc1074a) (w 0x25e436c89a48437 0x16cc3408d34902f 0x209e36c89ce9037 0x188a421c56d1cad)) (q (w 0x188e2cc8c2d0db2 0x26944c3820f1295 0x196401e420f8c46 0x17fc66685b3189a) (w 0x215636c89968c47 0x210c72b820f1c29 0x17fc5238e6b03b2 0x18c440d8766841f))) (q (q (w 0x28f43eb86f50a7a 0x166c4bd85ab103e 0x318426381830db2 0x291c2cc85ff1cd6) (w 0x35dc28645998bfe 0x210e436880d1037 0x153431482251b25 0x18c43ad85b30d02)) (q (w 0x210c54e86f5132e 0x131c72b8599134a 0x83e2ff8a47041e 0x9d40f881791439) (w 0x1bf440f8cd3045e 0x29bc3d887cd0efa 0x104286880f1026 0x25844cb8acf1aee))))) (q (q (q (q (w 0x7c646188fd1262 0x203428684670ec1 0x162c2d588210b33 0x7c60c186bf03e2) (w 0x26c4450c6d912f5 0x205c3e481f1114f 0x384c2ff8e6b148e 0x83c5ad82f10436)) (q (w 0x1ccc3b184c683e3 0x229a10dc55d01de 0x86c1078e130abe 0x8b472c88268437) (w 0x86e10d833d16b6 0x8b666684790c45 0x155210dc56d0435 0x12ba311c0030a3a))) (q (q (w 0x15523b1c8df0142 0x764523824b0a02 0xc9c14d8b5b098e 0x1f262ff855d0436) (w 0x14742cb88f705d5 0xa6c2ff8ae10f92 0x86c1938b5b098e 0x86c2ff8ae10a66)) (q (w 0x2c7403e8bb28437 0x20823e4c5b71536 0x60c2d588a79982 0x268c4dc8e6b1292) (w 0x250471a8ab0918f 0xb1a489c4671336 0x16ac05a881f16fe 0x25044d381830f96)))) (q (q (q (w 0xa740ec84671336 0x231c735850d1226 0x17fc523821b16b6 0x24ae6fd899c9227) (w 0x33342d985190a99 0xf4c38d49ed8bfe 0x182c47488af1336 0x24ac29e848f162a)) (q (w 0x76473589ed0e92 0x322c404879714d2 0x1be411d8a6f103e 0x2d6c463880d10da) (w 0x17fc523821b1aa2 0x1784577836887a7 0x11e423d85190d8a 0x2d2466685b30d02))) (q (q (w 0x13b431884b107a6 0x21b42d585a90dea 0x244c537880d103e 0x86c6a88b5b118e) (w 0x16aa1b4c5ff148e 0x35dc1e9c183193e 0xda44d28e6b1296 0x17fc523821b10d6)) (q (w 0x1d6c2c5874886d3 0x273c2c589ae8d8b 0x2d463585c6918f 0x244e4d38bd708ce) (w 0x2034489858b1035 0x231c37a886d0ea2 0xa740ec89ed0d8a 0x2d6c4358d510436)))))) (q (q (q (q (q (w 0x75c49946c586d2 0x24ae5788b409227 0x24ac499cb7312f9 0x32b4434841704e6) (w 0xf2473580450306 0x1bf4436880d06fe 0x17fc10d8a9d10e6 0x24ac5b989409257)) (q (w 0x39ac54e886d101a 0x8b24f6c5ff0436 0x2632116c5010bfe 0x21b440689ed16e6) (w 0x86c362822d1692 0x266a4f6c5ff148e 0x20344f689ef96e6 0x291c10d8b4910da))) (q (q (w 0x27b6362822d0bfe 0x16c24fac37d1881 0x27e42798a0b914e 0x25240c188bf125a) (w 0x26544d1837b06fa 0x2d6c14d8b98917f 0x185c245855a9427 0x2d428a8809144a)) (q (w 0x22fc4f18215058e 0x265447c892d06ee 0x244c4c248bf8496 0x204c37e86d9082e) (w 0x287610a83549227 0x204c48986fd0e01 0x1c4c50988bf16e6 0x29644e08b650306)))) (q (q (q (w 0x27b44d189b91292 0x14042c385910b1e 0x1b141b48e6b008a 0x17fc523821b16b6) (w 0x215c4c34701845a 0x2f5c43481a5016a 0x1d4440686fd0b8e 0x265c37d886d10e6)) (q (w 0x26ec4e7894b1aee 0x8b4380875b134a 0x21ac5ad86c51cd6 0x8b62ff8a470436) (w 0x26944cb88431539 0x2664495898a8df7 0x39ac37d858b127e 0xda4362822d118e))) (q (q (w 0x17fc523886b16b6 0x16cc2a6422d8436 0x1bc4388820e86d3 0x1b16116833d064e) (w 0x250c3de851b1999 0x2ffc4a0821b162a 0xcfc362894b0bfe 0x86c4a08795045a)) (q (w 0x27ba362c22d067e 0x203441285ab0306 0x97237dc86d10e2 0x2d2414e8373047a) (w 0x14fc245810f170a 0x1f5c37c83770a7a 0x1b0427685a9103e 0xcf461386310d86))))) (q (q (q (q (w 0x1b1437d86890e66 0x17fc523821b045a 0x33fc58a89a884bb 0x1ccc37d825d134e) (w 0x86c2ff8a4701de 0xcf4193820f0d8a 0x83a12ec6f1045a 0x1bc4116833d064e)) (q (w 0x13ec03182948d8b 0x161c48b86c489f7 0x2f444be425d84ba 0x246407789308d8b) (w 0x35e431082ac8df7 0x2d34539858106e6 0x2b6c2f142ad8d9e 0x1c065a28c7a8b03))) (q (q (w 0x152a421c4f91415 0x180c14d8acd062e 0x22fe54789ae90d3 0x21345ee87190de5) (w 0x334c3fd8bc30dfa 0x1c6627c85ef19be 0x2e7c653816704d1 0x2f42489c33f0536)) (q (w 0x119c2fa84f90bba 0x86c19381f08bbb 0x162c5c4421b845a 0x1f3440f8cd312c2) (w 0x13e4286880f14de 0x24ae2af8ad708ce 0x2a2c4f6c1db0ec5 0x27be14d83391776)))) (q (q (q (w 0x252c537858b19e9 0x2e5c233892b0a1a 0x2b1c4fc492b8abe 0x1fa424980970c72) (w 0x116c26984750fd6 0x334c243853d08c6 0x20345e187d7178e 0x2e24410881f1046)) (q (w 0x255c27c858b0082 0x22bc48e89bb1282 0xd8c3518a871256 0x9f23f4c55f172e) (w 0xc0406c427d8c72 0x2fc08880fb01e6 0x9f44fc817f022a 0x355c3f587ef0f16))) (q (q (w 0x123c3c88bc3178e 0x14fc4108823091a 0x13e42af8b890a7a 0x157c56340d98082) (w 0x27a079cb971282 0x334c6ab827d08c6 0x20844118bc3178e 0x84c3388612813f)) (q (w 0x1fbc4fc84830c72 0x334c6ab84630fd6 0x118c31b877a8223 0x9f45278e83091a) (w 0x26340888bc3109a 0x16c40c1899b07d2 0x16342c480f3013e 0x1f5c41c80d90b0e)))))))) (q (q (q (q (q (q (q (w 0x157c3518a8714de 0x2504474891d115e 0x26cc1b18957172e 0x27e27c87e919fe) (w 0x16342c4817f1d05 0x16c413e8a4f08c6 0x207c4258cd31712 0x1a8c543809f0fe6)) (q (w 0x255c5cb89410abe 0x1fa467f89b306c6 0x3034224409f89f2 0x3ce2338b0081b3) (w 0x177c36684231d39 0x131427d8d608223 0x5fe52c850c822b 0x16c2109c56d139d))) (q (q (w 0x9e427c85af13e2 0xf3c20a84190466 0xcf4116423398c6 0x2cba107c20f04fb) (w 0x37121f4c05f043a 0x1b6413d44238362 0x2e041518e7a84f7 0x120e008800f001a)) (q (w 0x28dc7428333088e 0x120c1988847057e 0x17fc52d4483888e 0x120c27dc73f091b) (w 0x18143ab448393a6 0x111e22384828c6f 0xf442385a10a5d 0x3400788b90a02)))) (q (q (q (w 0x108c1d444838022 0x349c1788341197e 0x33845628bed18f2 0x246c241855f0e6a) (w 0x3400788b90a02 0x19ac29144238022 0x1c9c3df8bc70186 0xf2c436886f0dfe)) (q (w 0x2c241c783c1079a 0x472291c28104aa 0x14fc59d80b9046a 0x309c0988393153a) (w 0x28f43eb86fd0f96 0x208440f8829101a 0x2e5c63c81830b56 0x1f7401685231a4e))) (q (q (w 0x246c2af85870ffe 0x211c29784830a02 0x22e437385e9007a 0x4422380190502) (w 0x108c19d800f001a 0x2a940d5870a805b 0x106c1e0878d06ee 0x16ac41486fd17ba)) (q (w 0x161c5cb8c790306 0x22e4280891b0abe 0xa0401e88470a5e 0x3400884470032) (w 0x476211833b001e 0x10640a68da71009 0x5dc0c68db5166e 0x54c0a8870a8263))))) (q (q (q (q (w 0x329409840cf819e 0xd1c067810502ee 0xb4431811d1a4e 0x1b4401b83a90502) (w 0x140448d855f0b0e 0x64211833b1172 0xf4423852f088e 0xb3c0078011001a)) (q (w 0x371c693402d85e2 0xb446b833d18f2 0x140448d855f0b0e 0x14bc211833b1172) (w 0x44006803d108e 0x2b4c6e2402d801e 0x157c016872d0f6e 0x6445c85011236))) (q (q (w 0x440068483088e 0xb1c693402d801e 0x298458480b506ee 0x207c4068a3d0f96) (w 0x31e2067c55f1042 0x16ac0bb81830216 0x1bac39687b7019e 0x157c2c386d1006e)) (q (w 0xcec45c85011236 0x211c29784830846 0x3c008800d007a 0x349c6ac8c78806f) (w 0x28dc6d183c1100a 0xb4432875f142e 0x120c211833b006e 0xafc45c852f0da2)))) (q (q (q (w 0x44006803d108e 0xe346c5402d801e 0x16bc25a823b04b6 0x1bcc24388c117ba) (w 0x1f343f0882116a6 0x2a343c98791178e 0x60c14080410bf6 0xcb4198833b0752)) (q (w 0x6427c87ff0fba 0x28dc69380c1088e 0x440068847057e 0xb42998c79001e) (w 0xec3018e84806f 0x20146ac833b07de 0x2e0417682a30782 0x440068447006e))) (q (q (w 0xb42998c79001e 0x211c15f8a371a4e 0x44223828c806f 0x369201dc00d001e) (w 0x41641080cf901a 0x17740b180ab04f5 0xec30188150752 0x14cc63c803718fa)) (q (w 0x6401e82bf005a 0x3c0068011088e 0x32fa007c5eb001b 0x8f410340118abe) (w 0xb61da87088033 0x244c05881fb008d 0x60c2d840379cd6 0xf63228c268077)))))) (q (q (q (q (q (w 0x1f1c08ecd0b0019 0x25fa098c7350f8a 0x157c48f414d8d8a 0x5de1de82c482c7) (w 0xa741d28bcd1bd1 0x38409981908357 0x140c36986190b72 0x168425d41fb853a)) (q (w 0x14cc0fd807d00f2 0xb1c06280c903b2 0x320fdc29d067e 0x8d603e807b00f2) (w 0x7ea11ecd630779 0x6ac0ca823f0e5a 0x31416281d90192 0xa741d2833f058e))) (q (q (w 0x1c24265870a83f7 0x6ac11f806503f6 0xb1c0ec80c9018a 0xa741d2833f058a) (w 0x54c0ca805883f7 0x12cc121806506a6 0x1c2438584cb053a 0x54c02c425b874a)) (q (w 0x28c5cd427b80be 0x9ec55680651b3e 0x1c2c265829d0026 0x96a146c3a50e12) (w 0x16212dc28d03b2 0x65411f827b0196 0xe9401384b306a6 0x96c39681fb053a)))) (q (q (q (w 0x18bc04184a6832b 0x5b40308c0d080e 0x1e0c0d580170332 0xef40df8de906e6) (w 0x5b614e83a5049a 0x187411281df0bc1 0x30341b98d79055a 0x320c713806100be)) (q (w 0xc9c370816d0596 0x7ec14e83a5067a 0xe1c39c872d0e76 0x5b612d81d9032a) (w 0x1b7c369844d188d 0x18741128235047a 0x389c60683730c42 0x5b416282c70196))) (q (q (w 0xa741d28195070e 0x5b612d873903f6 0x65612d872d004d 0x2cd20ccc327058d) (w 0x164031805f0afe 0x5b4009829d074a 0x15fc1c341ab832a 0x64211ac0630486)) (q (w 0x31c1b982350b66 0x7ec1d281ab1c4e 0x141436981950026 0x210a063c29d02da) (w 0x20c203416d8306 0xde43d08daa8323 0x6ae200800e832b 0x7ee4ac833112fd))))) (q (q (q (q (w 0x8d627c8561105d 0x8fe2cf859d001d 0x18ba121c79710cd 0xc94653425b8872) (w 0x17e422789c684f7 0x1ba44cf872d0306 0xa3607789ab1c72 0x77a156c5611751)) (q (w 0x16cc68a42bf8c02 0x27fc44c8e0e8677 0x1a542d98c3b1192 0x164c28085530292) (w 0x3a1c9ca990946 0x1bba1d4c68d0d16 0x3142200c3430a66 0x6c417a8b8b14d6))) (q (q (w 0x75c300833a880f 0x111e30d85de8847 0x1e403e807b001d 0x1804149820480f3) (w 0x1f633689c480f7 0x180c102c73b1521 0xa7c1508cfc889b 0x11c4633444f8d9e)) (q (w 0x2f7a241c5b3001e 0x14d429544b382ea 0x12ee2af897a896b 0x132e284850700f1) (w 0x8ac2f384b305c5 0x177c5948b068a47 0x20340bf459d8456 0x18661f3800e8bd7)))) (q (q (q (w 0x269a30dc6031cd9 0x111a30ec9bb0b16 0x111e2d984bf14ba 0x16cc349825b0155) (w 0x18861b58e9684b7 0x250a126c24d037d 0x68a31cc94b0cda 0x360a00cc1b70032)) (q (w 0x2e407841a3844a 0x1f2c2868575017e 0x3c66c2818a817f 0x6de61387650f95) (w 0x1a2e0ec84eb0af9 0x7642f8833103cd 0x1b3c0598e9c8d1b 0x1adc2f046c58d9a))) (q (q (w 0x364c6e446b7840e 0x1adc0fa81d3098a 0x181437486c50f0a 0xee27c803a83eb) (w 0x7d235bc9a51392 0x1c2441b81530292 0x3a0404981a506ee 0x34c35b8e6f130e)) (q (w 0x15744a580450fb2 0x204c3c4877d134a 0x3694049ca6f103e 0x26c44ba8a811296) (w 0x7642be80c70d1a 0x259a0fac5870d16 0x1a364b789370076 0x9bc1fe869d001d))))))) (q (q (q (q (q (w 0x7d4362c7250e52 0x213c2d441f58b0e 0x2f4c2cf800e8eaf 0x3a3afc15d0e52) (w 0x1d7c3bdc3fd07f6 0x371c49f478b82ba 0x2b923c6c9691332 0x303438447938db2)) (q (w 0x2c845378cf48f6f 0x60c15c85148f8f 0x247c4a242b98182 0x26640b1899e8a2b) (w 0xae623385150572 0xae44b7816312d1 0x2504260899a8573 0x157415cc2b90983))) (q (q (w 0x2a040fa868b018e 0x24e228ac1d90afa 0x205c3c989631b8e 0x1e4e5f98a811cde) (w 0x31c2ae81f50a2a 0x7d634581d90afa 0x26d228ac4bd14b9 0x203459047dd96e6)) (q (w 0x162c4cc803b1042 0x1fae2c589ab127e 0x3694537881f0075 0x26944d889c91296) (w 0x1fbc3f582b88fdf 0x7d439c861b0e5a 0x15742be80c70d16 0x127c4fe468b83b2)))) (q (q (q (w 0xa8c1b783c10e36 0x14fc36c810f12c6 0x207c40e87d714d2 0x25a44ba858b1712) (w 0x1cb4381868b12de 0x15f406381f50e72 0x25aa0fac1d90aba 0x22fc4d3468b96e6)) (q (w 0x2dbc53047039356 0x207c4068a3d0e0a 0x29401647059042 0x1fbe2af89b08fd7) (w 0xec40f8d771015 0xc6a3ffc9a51296 0x2f445a189c30c62 0x35dc2158a09178e))) (q (q (w 0x17a430189611376 0x269427c87ff1cd6 0x101218dc9750d46 0x3a215c0810106) (w 0x165c28d82091242 0x381424042098b26 0x6944dd8d77074e 0x11cc23c8c350592)) (q (w 0x8242aa8a2d1c4e 0x29b4434804509f2 0x14043518603067a 0x157c4d889750aba) (w 0x201637989a48fff 0x3a40ac3f51acd 0x1c943938bf502ea 0x14142818078905f))))) (q (q (q (w 0x18bc25f84a69087 0x140c28084a78c52 0x1a5461e48478d9a 0x18a4271862c909f) (w 0xdca431c6cd0c5b 0x2040c84865853a 0x1a14343800e8323 0x8c619782308d0b)) (q (w 0x1e9a343c4790bc5 0x180460a8003062e 0xaac03c431783ae 0x22be6db803a8557) (w 0x10d421d8261052d 0x184e3188612852f 0x1e2379c5fb0de5 0x1c2245cc29f0542))) (w 0x3112460c707193a 0x20dc32f86bd0296 0x14b875e 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(0,684613117816512517),(1,828762948696875158),(2,14647012050793696116740),(3,139101912670389),(4,4612100382032457539620),(5,1121528812863496361),(6,136903023509662),(7,13825851550),(8,409858355973357593),(12,574472489105044779997573963912),(13,121),(14,2804197857371571363849),(18,1148518522240155807),(19,139654688628923),(20,140754603040958),(21,1614018),(22,1153060608666935469),(27,1121501872613925017),(28,140202632241327),(29,1585329197415931929),(30,1711436585461653595),(31,231464244330549),(33,841876002691168125018740129845),(34,1245321),(35,1376393),(39,2924841),(40,15089778950057228369924),(41,15906611389),(42,136903694557337),(43,115154353575222151848828969),(44,75262569062031781549850772),(45,129758144192687),(46,208915598368821),(50,13691617436),(56,14942214005766452543494),(57,127558516334631),(58,819753550150434983),(59,114854815871939288167710774),(60,13020446866),(61,8892199939422498898084),(62,9150665994297548857451),(66,34156213169750180115161129),(67,14056981969857986076708),(72,96718677764131257345040425),(73,3802625547701319218980472399831342031865626677),(74,4612172439626495467540),(75,13577375657532561645609),(76,96718677547956825762471968),(79,9445854461559892115547),(82,71635791616700342242345112),(85,140203504746662),(88,100617462005913),(91,70126036393820196760174738),(95,56494725349867852971587611482229096452),(99,139104932552885),(101,85772108734610),(102,140202699317423),(103,231453304987673),(104,98966516727957),(106,14094319779),(107,130857656189126),(108,1080994218402095322),(109,873798943896707223),(111,927842140230459543),(114,106663500832919),(117,819742003801809042),(119,2089179),(120,6789217068525009748120),(121,23958691932),(122,1711436585461653596),(127,1139513522209980564),(129,460569311806496255657479667848),(130,194069909643289),(131,7084387492799594340404),(134,1153058409375490247),(136,1071984269562790041),(138,633898146676441609618008162472),(142,9445881520547293569198),(146,28135021659336614700011246353430697696664313970692),(149,579423041849166354041235824787),(152,140204444573889),(158,126951526295938895376941060),(159,927845989125177491),(160,8191250690068798955670),(161,15638159557),(165,5192923329041231468866769788510376),(166,1603410122419085366),(172,423388397114400793),(173,10330604554030355259400),(174,17181958351),(175,309519166034519324153791078441),(176,140203504943294),(177,62129185734747),(182,508962289404616729),(183,8117553796212875280533),(187,6936804533563976671400),(188,106395802717130598847291400),(189,1585318751250161695),(190,9150269673678358126647),(191,186933889171548),(194,10625612834976808796184),(196,140203773059223),(197,88521290514584),(198,105563922088092),(200,1144028117692047542),(202,93094372416739055564709941),(203,8560095491302897246344),(204,9187325326054764462228),(206,1148548761762881719),(207,1135035757280239726),(209,1058449279075770522),(213,1148531167496429742),(217,117269973957727574904930308),(218,4746499832890792089549182593409083),(219,68726725238804),(220,8560118012049813168264),(223,94569275629730),(224,98967322140834),(225,98967590576290),(226,209473609072732),(228,1585336896212131920),(229,139101912703165),(230,208915598811237),(231,1324087980348203042),(236,16711901371),(239,819750800968704162),(241,1582216135617543538238702254866436),(243,140754199969961),(246,732891939054790169103742320648),(248,76775977109545237853044828),(249,1058470170803429546),(250,136904030249129),(251,62129789821029),(252,2793753),(253,9187532492732100952104),(255,72544183298063619883491545),(256,819750801170038951),(257,9445818463005819003055),(258,1139547610493231285),(260,4868352776460324413001439380840584),(263,9372081033455921971381),(265,139654889193565),(269,1144051210724483240),(271,124259780911270),(272,4612172441275964235802),(275,76171182131344441756639418),(276,1148549308901376159),(277,13355991186),(278,136905372401845),(279,10330469446041399926792),(280,7010586999661312336025),(281,479170744320658566951099091119321294880772),(282,4612194985665668907099),(283,145655974592827369775372087065332959723524),(286,1121515066820485285),(287,17114587310),(289,3121499),(293,623979815102190718018682839192),(294,130303403532450),(296,563012083009675332),(297,9408668240539762811033),(298,309519165370242859625922076713),(301,9408897934568266875052),(302,136905372377213),(307,16643924073),(308,7084378486153653002398),(314,11806208973588639588377),(316,96718234826095758131191840),(317,855784546662498457),(318,136905372377257),(321,122059079737491),(322,34156213169751831798743088),(323,11216124835161333678124),(326,42374193279917452292292374781934403609),(327,113813078073507),(328,9335137999663073337517),(330,864788446912544936),(331,633897842784581568847280406688),(332,1080969475564880044),(341,106665178718370),(342,4612109406824502304800),(345,1139547611097014425),(346,140202699243687),(348,72543592822083982549827676),(349,2695489),(350,8892348563158944071849),(351,8892380082308417642658),(353,121506840690840),(360,1153058409375244441),(362,414375150746861588),(363,9372067513309513195646),(364,9334921800491271078058),(366,27985223772),(368,14094344355),(369,113262516822174),(380,819754096348921913),(383,864791194214801465),(386,3837377681476049870889),(389,1022418282630906004),(392,860287595661549730),(395,1085468677548425385),(397,628950013702407114056683716660),(398,115462077038759),(401,109414360539319),(411,869294245160394905),(413,132506923630758),(420,25502392428),(424,140203772854423),(425,75263786578667493441962130),(429,454899300519288873),(431,4169446102999870480425),(432,70729318639943150436868250),(433,140754199945385),(434,1121528813937238199),(435,131953610186877),(436,129206710657205),(437,127558517252303),(448,999917878626336921),(451,1139540462862295221),(452,61662338072320388378099860),(457,15772377295),(461,1085495067370872990),(465,1144052859925250230),(467,139654083887209),(468,16175194270),(469,112163139592373),(477,623993719557086362710129983644),(478,11476992165),(479,1139547610761666741),(482,8560158546096129646728),(483,4612095878432830169113),(489,423388947071639577),(490,118477608298068373619736582),(491,1058467972988494019),(492,5132063720828665830416649881641019),(495,66499000649025282945433654),(496,1153061708312879291),(500,9335124487216131694765),(512,1153058409375342745),(515,454893802491289625),(516,594281948101736400370164080734),(518,9334921801040624099485),(519,100065961246871),(526,500948818420381056964006116135963753644080),(528,1153060609002479789),(529,132506923229353),(533,1144028117692047546),(539,1135039063197212796),(540,102266125508775),(546,1135006073419399292),(547,1067482319874113739),(548,130306960736412),(550,1139547607875887273),(551,9372026982010902192307),(552,14698299555),(553,633898146602654634422681567400),(554,909835989534924979),(555,9372026984762365960366),(558,8634121185868125921474),(559,462796979918535004008360628671263985942532),(560,842270998262964375),(562,16644472884),(564,16913465468),(565,1139547610761879745),(566,16107839694),(567,9187347846801680384164),(568,1044959371988590750),(570,179225630400578),(571,1144046262451822692),(577,581901943356734334390106341534),(582,1153058409979322551),(586,1121520564311572649),(591,1121525512113897641),(595,71939757254718455763452074),(599,55617266225360728415731858),(601,115462010036383),(602,1117014767472672918),(603,128452353245149422426865732),(604,1712331),(605,119858982002742),(608,8043645206232067506270),(610,9445818464106941366448),(611,16913219677),(612,7785372777002594263186),(613,14698569890),(616,311994441502471184922318077958),(618,1139516820879220884),(622,9445818463007429722288),(627,15532721522146049171497),(629,139104932602025),(634,810731504199827521),(637,136905372475575),(638,8781713157805590405283),(639,106394327617190624081297502),(645,9187325324955051434148),(650,121510666264775),(657,71939425141260936876933266),(668,17047683198),(669,65288783485266798673281160),(674,180326887104529),(675,8633760843466002964504),(677,9187523508078002978985),(678,124258908332213),(680,115157268705787331688464511),(690,7121289989799294681252),(696,37782916828106973918961705),(697,1062978718233223331),(698,22818037837),(699,72542633564370551889068094),(702,16913244378),(704,72241878029146674072715426),(705,65288783471741156182868104),(706,19647221536770241075609620),(714,945858734197148427664734806110),(716,231459412500572),(717,981884782848499766),(718,5152326321277102024849539019849874),(721,1477312631655678010),(723,55528894308377),(740,130855172694179),(741,132506319184041),(747,1058473470948925609),(748,1148531167496429731),(750,508965588543283225),(757,231464110096476),(760,119858982281311),(763,1582198798714522049715926686810116),(764,138554573144173),(766,1148531167496462499),(777,1630433364618862634),(778,58035302093306951146840084),(780,927847638929727662),(781,16711491737),(782,139652607279199),(783,12580931677442910879752),(784,1044959373330792606),(785,4462672396132548665196340535697562),(786,62129789829221),(790,1062978719843999914),(795,9187564022331767832712),(796,9371999915327724838936),(806,479138344104260537382720759759145711747076),(810,132507057873052),(812,124258908283027),(813,279807698323514006692281360425),(816,138554573168874),(817,71939757254703061325463722),(819,869298094726373530),(820,127557241741475),(831,140754603065439),(834,132507192090782),(835,127558517022886),(837,186929057071156),(838,106394327428032842661855284),(852,1071984269831102633),(854,1711496514147614845),(859,106394844153046283968020505),(860,104465954168979),(863,1144019870952112191),(866,140754602934459),(867,9150449850652828827709),(875,16644489343),(878,17047683254),(889,1657386792661819433),(891,1711499815500619836),(893,8456454161),(894,3547457),(895,4612100382582213353492),(896,37782916652443498103365680),(897,138554573013082),(898,106697001568766023466721371),(908,38387564191826084777762841),(913,63308377982469226948231619410659835940),(928,6652887865707239861824176527835169),(932,1135035763588440154),(933,208915598762085),(934,107905484891703414065455212),(935,14499438098204019703812),(936,3449189),(937,14794631044877875544068),(938,869297544769233046),(939,202866204311632),(940,22818037765),(941,1144052859521712237),(942,28253585428),(943,17181958334),(944,12214853732),(945,55617266225360728415731863),(946,3121493),(947,1135035761172521014),(948,131405465313438),(949,864783495015989297),(950,1153060609002922204),(951,14610163604140780027908),(952,14794640053176776130566),(953,126941195970631135958483012),(954,14351918195407746891782),(955,1603410123090174016),(956,14610172612439680614406),(957,140201558532283),(958,3547417),(959,828762948696826006),(960,58033051441885882312204330),(961,628945780359091657592909742250),(962,132506722255055),(963,3252503),(964,3547445),(965,17181958331),(966,65893541529453096608694362),(968,3449113),(969,5192923331459230497393885259219036),(970,25569304668),(971,3383643),(972,3186971),(973,594266231623165875646714355732),(976,93093486900937885921796149),(977,130857051906214),(979,70126036326258505030189222),(980,1044959372189884574),(981,6198790591647723200536),(983,3449129),(984,3481897),(986,3547433),(987,9445872508402115510429),(990,1148554810352296158),(991,3449141),(994,1153061708111552687),(995,508958441113821209),(996,1071984269898301586),(997,186925366075412),(998,3481929),(1000,3383611),(1001,3416379),(1003,3416411),(1004,1261043633348616214),(1005,16913244333),(1006,186933083766876),(1011,1148557009375559868),(1012,9445877016945987821659),(1013,633901771609009859607292772504),(1014,864790092891062333),(1015,139652607492189),(1016,1062978719441445059),(1018,124258908332215),(1019,6789226075724801400985),(1020,3514697),(1022,3187019),(1023,5152348591501763432675035981783092),(1025,229255154540580),(1026,911200642787702651265655570473),(1027,250083535267877561561594069033),(1029,27985150020),(1030,3449173),(1032,414364154825449492),(1034,8670811988391068295322),(1035,139650863120448),(1037,186934023405660),(1042,3514721),(1043,139654889177143),(1046,8597205156631416291478),(1047,9445881516151394648251),(1048,14056711752231344865312),(1051,139104396091548),(1052,3416427),(1054,3481963),(1055,3187055),(1056,1135029166586609861),(1057,1728674),(1059,1071985918092099754),(1060,3137905),(1063,129207784562854),(1064,14094360739),(1066,139650459451447),(1067,828762948898160788),(1068,180327491084358),(1069,9371810779539155435645),(1070,140754602614959),(1071,1080956279747117109),(1072,1116998272918429749),(1073,1062978718837366954),(1074,846779546430947482),(1076,136901480063145),(1077,140204444623032),(1082,1603410122687520826),(1083,12080996517),(1089,89620667891861),(1090,1139516821147672730),(1091,25502392380),(1092,999906331875066008),(1093,77380144655277889508679840),(1094,102265051635863),(1095,140204713058494),(1096,562982942528675865),(1097,180326886834193),(1098,9445872506752915439803),(1100,139104127639708),(1102,8781708649255677542556),(1103,139104932602009),(1104,119858982281306),(1106,139103053766828),(1107,23690256476),(1108,633901773527696444696206721204),(1110,1085495066632831144),(1111,279802256570703064346466189337),(1112,1080966173539803194),(1113,579387977797812130688010534940),(1114,130857454624963),(1116,13020602547),(1118,1891580569146892341),(1119,1135026960448921690),(1120,1153060608667238604),(1122,1144046255204180069),(1123,1144052858447954015),(1124,1071985919098699949),(1125,68726725247044),(1127,1058466322244468931),(1129,8633913996089433268287),(1131,1153058408301404313),(1133,11363649248705535975465),(1135,6789217068525479542932),(1137,139654890127486),(1139,7527113854721228750996),(1141,1071985916682657955),(1143,8892402629444485013660),(1145,120960977551514),(1147,986388934916554902),(1149,7084410014100092207255),(1151,37783101282013821784203305),(1153,819747495520706613),(1155,70730351788228314702299290),(1157,1071984269831102639),(1159,8080619758073737805971),(1163,140204444623070),(1169,100067638763572),(1171,127558516859051),(1175,579423041849166354041236045975),(1177,186929191288886),(1256,16644964464),(1258,6789217068525546659988),(1259,932350688801276086),(1260,972892981521997977),(1261,1044959371652833443),(1262,4612172466017996152900),(1263,6789226077373867524248),(1264,94909827262544455701856282),(1265,14462598659850004201478),(1266,1582191371073917402547305542893572),(1267,1135043461243666541),(1268,1711436585125814325),(1269,14020088508101866037301),(1270,455617249491790398234335314071),(1271,75262753570007664674799768),(1273,109413689254046),(1274,118779765975004035110010884),(1275,14351864145614343290884),(1276,14499483139698522718212),(1277,136904768422041),(1278,9372026982009962094644),(1280,8855491096657825472564),(1281,1139547610694770881),(1282,9445872498505571590354),(1283,15772303538),(1284,3481957),(1286,140203705983135),(1287,111230030652408578192080944),(1288,140202632265903),(1290,1148557009375445199),(1292,1121520565318181033),(1293,140754468577483),(1294,11585037197538614534191),(1296,1148554810352320734),(1297,131404995747998),(1300,132506923385002),(1301,136902486597795),(1302,9187478463286642917531),(1304,140203773190302),(1305,195720049893412),(1306,11363757331797856657444),(1307,1121496924677259414),(1308,10920981434130827083801),(1310,3416445),(1311,1121527164266946726),(1312,12064521930267762491398),(1313,6936804533563976122469),(1314,986407079744102550),(1315,1121528813937238197),(1316,1153058408301502617),(1317,122059885142166),(1318,932356736383549611),(1320,140204713058526),(1321,27985223700),(1322,8117553791813754970268),(1323,1153058408301600951),(1324,16912449605),(1325,1153058409375342775),(1327,8117553787416043864223),(1328,208915598630972),(1329,1153060608600146101),(1330,71939794188730202729169068),(1332,3383679),(1334,1121523865061073065),(1335,3416405),(1336,2793801),(1338,2793781),(1339,1603421113777266795),(1340,2924885),(1342,3514709),(1343,824258248953872534),(1344,140754199847065),(1345,120409812099222),(1346,140754603090110),(1347,16107503721),(1348,2785285),(1349,869299193969549462),(1351,8389533797),(1352,1153058409375342773),(1353,7121298996997744017558),(1354,1148554810150625470),(1355,140754200043689),(1358,1711436584052072507),(1359,1121500773102297238),(1360,140754602934479),(1361,169882935853116),(1363,77380587377136758183862432),(1364,114856808138313647308636219),(1366,1153060608599883932),(1367,628949711471168432664829419701),(1370,114856808354489731648561244),(1371,9371810785588751425694),(1372,3416421),(1374,1724938037890949156),(1375,1153060607593291933),(1376,176480005750844),(1377,3416373),(1380,1153058408301519029),(1381,140754200436952),(1382,100617462030486),(1383,139646433304617),(1384,18776927656597554358921924727409786884),(1385,68727060865116),(1386,9187302806956243468435),(1390,1153060607593291957),(1392,1121523865061089461),(1393,129206710624437),(1395,140754603090127),(1396,9445872496305608679618),(1397,8670987643621016510623),(1398,16644964457),(1400,8560118013149794607240),(1401,8560158545546440941704),(1402,1387164214124421145),(1403,14093884489946221781051),(1404,3984951619221715329065),(1405,113262516879511),(1406,571692156758394553084105021472792922603524),(1407,1004406083547447455),(1409,486445941139406916),(1410,1017932277135982779),(1412,1711436584052072501),(1413,1121523865061089433),(1414,9187302805307043135638),(1415,9408839380075791401135),(1418,1711436585059000412),(1419,486445941139210260),(1420,486445941139087385),(1421,195720318353509),(1422,15235145874),(1424,186923151171609),(1425,869299193969524905),(1427,1878069771674411100),(1429,1441187619047669777),(1430,14020660505388327469109),(1431,9335124487216131555484),(1432,14315015698961427202052),(1433,579413671530262612657850040474),(1436,13134644789265474297892),(1438,11806208971939237896224),(1439,209464549163100),(1440,186928251764776),(1441,111225344855152482161532969),(1445,1148557009912447198),(1446,112162871140533),(1447,9297969753449839763493),(1448,138554573168797),(1449,1657386792527921200),(1450,13577312604388730609705),(1451,1711436585059000380),(1452,1657386792662171752),(1454,8634076146023964139674),(1455,8633941019887630368831),(1457,70729171052474814881349786),(1459,1121499673590669476),(1460,130855172759715),(1461,1153058409375244457),(1462,139104060407869),(1465,22817841244),(1466,111225344864161882050142249),(1468,1585318752055468057),(1469,732894659248564768110910160904),(1473,8855247872040303894580),(1474,130857723322570),(1475,454896551471783977),(1476,193521630560348),(1477,1387139475112755225),(1478,1603411766451937348),(1479,94569275646117),(1480,1585318752055189529),(1481,468429892758306852),(1482,864793391560163391),(1483,140754199945369),(1485,9445872475962764271764),(1486,1558330689530331227),(1488,10921283231934937759761),(1489,1711436585461702748),(1490,124259512311991),(1491,3121505),(1494,9335137999664885350570),(1495,1116998272919437369),(1497,1071984268488851614),(1499,67103500542408131534405791),(1500,128655075303530),(1501,1121500773102297254),(1503,140203907596481),(1504,1153060609002799291),(1505,3449161),(1506,9445872506752915439797),(1507,3481969),(1508,117572721930475793989894150),(1509,139101912670395),(1511,3023169),(1512,195720653922405),(1514,1148547113166815407),(1515,186923755470868),(1516,1148554806459539631),(1517,1153060609002799285),(1518,11806425149670294888473),(1520,106663500767381),(1521,37782289463146641447387161),(1522,109413085233310),(1524,68723839246361),(1525,136905372664001),(1527,9372062987717371166783),(1528,468429892758183977),(1529,140204713124081),(1530,1153061708514156719),(1531,1153058409979224233),(1532,1607847196626845744),(1533,869295345343127705),(1535,1148554810352271576),(1536,9371950397727291424942),(1537,923343489412317364),(1538,9482495752530923241638),(1539,16644522042),(1540,5213210685871051826828452874666130),(1541,131953610186864),(1542,131957302050973),(1543,104465886896278),(1544,11585127268431583174682),(1545,8855301946572114747451),(1546,855785096552530089),(1547,3121521),(1548,37783101322573159686864956),(1549,62266800982128803282567318),(1550,1711436585461653564),(1551,9445602264933326889115),(1552,15168397490),(1554,1058450378654703779),(1555,208915598770267),(1556,855787295844130979),(1557,131957099831405),(1558,819747501359243321),(1559,8670825501939333480623),(1560,14020088508102268690485),(1563,14094459058),(1567,136904969674921),(1569,11806208975238779543577),(1571,130857454584003),(1572,810731500172943415),(1573,138550948110394),(1576,195719848173609),(1577,102266796236858),(1578,571992890763812889),(1579,106663500800151),(1580,107599010113662765448470569),(1582,4169378529211834605593),(1583,1053962167961600093),(1585,193522569961504),(1586,7600914343464887763102),(1590,114856808354493030586097756),(1591,864793395117137981),(1592,4683310314941290263280778253763009823467683844),(1593,14020390289414376366172),(1595,4612194980716792422441),(1599,1080961229026295973),(1600,1117012562744901725),(1601,75262569062031781012930706),(1602,2842965),(1603,140754468831325),(1604,1153058409375260825),(1605,23623090193),(1606,180327491108871),(1607,138554572144733),(1608,140754200436920),(1609,1022421581367271574),(1610,21103076649220553042591711637287256068),(1612,9187424405246566531220),(1613,8375650571313321672852),(1615,23690182724),(1616,131957099675729),(1617,855785096552530095),(1619,855785096552530073),(1620,869299193969524889),(1624,1053947874310463552),(1625,999917878626410649),(1626,3121433),(1627,13577375657532494512229),(1628,12987588775371285954584),(1629,195719848075300),(1630,6490816777526544183679680048988212),(1633,16643981381),(1634,2695449),(1636,1769965783800217604),(1637,140754199969945),(1638,132506923630790),(1639,140204444229801),(1640,13577312605488242532429),(1641,12101532530699741241369),(1642,1153061708312879279),(1645,121506236637330),(1647,4169419075902132002841),(1648,140754200043673),(1649,9150512907099087233144),(1650,140754602696879),(1652,22817841243),(1653,1531279404817621017),(1654,1121502422502916120),(1655,8855491103255029473344),(1656,1080992561953103972),(1657,1603340847951945764),(1659,10920940896786378424337),(1660,140204712665263),(1663,17181958379),(1666,450664581569864044848446111798),(1667,9371513475986608267305),(1670,9445818463006825767088),(1671,1139540462862434485),(1673,1387141124380196893),(1677,106115422937241),(1679,1878035133500973082),(1680,1252030385236402197),(1681,8191300225265311137942),(1682,104465887043753),(1686,8633832889511611662389),(1688,10920940896787183771665),(1689,2629947),(1691,10920940896787183771655),(1692,1071980969417171119),(1693,1148549308901286047),(1694,990912328639266975),(1695,12101532525202183102489),(1696,12101573063096387575833),(1697,1558297154224087069),(1698,129206710624419),(1700,11806208975238712434713),(1701,11806488200064876847129),(1702,1477242804748230681),(1703,124259512279187),(1706,69826572542053),(1708,292768064599400473),(1709,1080925486777180197),(1710,1148554810351952047),(1711,4612109407375264800821),(1712,633898146676441610717519790248),(1713,136903694680233),(1714,2892097),(1716,96718751334932021290401817),(1717,11806208975237974138905),(1719,23623073809),(1720,1116998264529788969),(1721,1896074823731028004),(1722,1657386792662138897),(1723,17046683717),(1725,13134590746069744132137),(1727,93096659921090590699651125),(1728,111225787599528250737033264),(1732,1121496923871936648),(1734,131407411396759),(1736,140204444229785),(1738,17114456254),(1740,28253659227),(1742,15532644956004581548073),(1745,9187406390847855640729),(1746,186923084062745),(1750,1445724206037213237),(1751,122608432717980),(1752,1711496514147663997),(1757,1153061708312797359),(1758,2048694218993678615765227875123204),(1759,138554169442397),(1763,423388946870214681),(1768,59380608049172),(1770,9408974497960619925628),(1772,114856808165338543607816284),(1773,136903694655657),(1774,14020606465495427686492),(1775,7969853728537095381128),(1777,1139547610493231288),(1778,8855301945472603103291),(1782,1153058409979240617),(1783,77380144857966264442167465),(1788,12544605724220924330038),(1789,1053925882802479137),(1790,1076488967493869762),(1792,292766415063523353),(1795,3726535069304460058665),(1797,58639691468378040452792471),(1798,17047142500),(1800,76776087569335497325215868),(1803,1661887643107762212),(1804,139654084345968),(1805,9371810782839569580132),(1806,1144006674530418741),(1807,1144013272674140286),(1808,1080992565509857332),(1809,9445818460807668277424),(1810,9372081002113867431989),(1811,10403119253),(1813,864774695164502069),(1814,1153058409375260853),(1817,9445854494552153727129),(1820,1148554809747972280),(1822,9372081002115746693246),(1824,1080962877890953328),(1825,76773873905984761328287803),(1826,4868253730073178612336663500169275),(1827,1080992566315171904),(1828,1080994218401947820),(1829,1585318752055468063),(1830,1441187618913452049),(1832,9187320822454331687062),(1834,4103490942438477428011048750945149073202659332),(1843,9187406390848056967318),(1844,911180090163266938586800857146),(1845,136904768397465),(1846,136904768299161),(1848,9187478468234713809078),(1849,113261980008599),(1850,8633886943155789275188),(1851,7084360427767027015705),(1852,864790095777169472),(1855,136905372475561),(1857,30226023524740091458338844),(1859,1387141674136010777),(1862,130304208838818),(1863,58035449946521208748359848),(1865,127558517121190),(1866,127558517121227),(1867,1044959372189941918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2467496 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x3bc4d3872d013d 0x1ede1db87b68d7b 0x112638584490e11 0x22ba489c8430fe9) (w 0x177a457c18305fa 0x18ec4ab45818b02 0x594078491b92b2 0x247e14d82e9154e)) (q (w 0x1ca4490c3f3001d 0x574490875e9257 0x119c128492199ca 0x255c4aa895f12b2) (w 0x1cd41f0425192b6 0x1a8c2fd8a0e87c3 0x2de44b349d38502 0x9b412f86c293e3))) (q (q (w 0x7d45fb83b884bf 0x388c261842908a6 0x1ce4374815500c6 0x19412384dc83eb) (w 0x1c1c384815503ea 0xcf416341f58e72 0x2fdc5f9821a84db 0x14cc37342c78e72)) (q (w 0x253c2d38cec8853 0x387a229c96312fa 0x114e22984c38db2 0x1ba4214834717e6) (w 0x170a214c2c70e72 0x3ce2fa81b101e6 0x162c2338c9f13e1 0x3ce0798969126e)))) (q (q (q (w 0x25344a88c551269 0x387c07989ff92a6 0x6842f040f39c36 0xdcc59982db0752) (w 0x686151836f07ee 0x15743188bf301e5 0x296c163865f114a 0x1ba421481a11912)) (q (w 0x14c41b81490e72 0x14e0fa86530cbe 0x1c92079c61d0981 0x10a0a4c72702ea) (w 0x17c44ba8d770126 0x39fc5f987930b0e 0xb1c02982b30662 0x22942ae87390dd2))) (q (q (w 0x10a029c1f50cbe 0x25d46bb8d7f14ea 0x25e468289768087 0x2f6c1bb80430db2) (w 0x1afc37482f10566 0xecc5e08ded17e6 0x20dc39c80530e16 0x2cc03c404383ea)) (q (w 0x259465e89668127 0x6862fa89508167 0xace4cc83c91315 0xf244b281591275) (w 0x39dc49e41598b16 0x11c20acc159058f 0x138425485970b6a 0xacc28085590aaa))))) (q (q (q (q (w 0x32245ca89ff02b2 0x2f0432e86530d7e 0x1c2c0a383b317b6 0x10c0fa883700a6) (w 0x24ea0acc7110e72 0x1bf40598c430f42 0x119c2e088350f12 0x27fc16389ff0bea)) (q (w 0x1c440ac85331c36 0xddc5ed8bc10c62 0x20dc029870b0766 0xbc4373804303ea) (w 0x387a059c7390dd2 0x2f6c059853317e6 0x1ce4373804300a6 0x14e0d880108087))) (q (q (w 0x6c440f89f1126d 0x119c2868b9314de 0x27fc2c5855f0bea 0x25a42d3893e8167) (w 0x2ce07980b312aa 0x25544b48407127d 0xcb42294159934e 0x5644bd40b38166)) (q (w 0x253c2d3893882b3 0x17fc02141f592c6 0x1c2460188c08087 0xece642853c8567) (w 0x24d449e88db126d 0x123c11b44299282 0x114e2d98776846f 0xa6c150822b0b01)))) (q (q (q (w 0x115e15a84568983 0x25922f8ce43132d 0x19764c5893b1b4a 0x115c35080811111) (w 0x1ce6396878a88af 0x250c4d48da512d9 0x312471589668eef 0x1e865e889408f27)) (q (w 0x22262af8da50fba 0x23064b78bd112d5 0x28aa490c7351241 0x4364218603021a) (w 0x282e22285f90469 0x36645480d90565 0x5642f48e411416 0x140408683470dd2))) (q (q (w 0x1e2c39289170cd6 0x1bac28b892119fe 0x5742ec810d068e 0x177a28bc9211086) (w 0x282e36686df0a32 0x1e4c32e83c70851 0x1efc4128df90d1a 0x31cc4368871101a)) (q (w 0x3ac297442982b2 0x10a42fe83fd08f6 0x24842828843088a 0x1cb426387210e66) (w 0x145c38f8a0b0a02 0x176423d8b6881d7 0x3ac0e98a3e8853 0x1b3428b871f0852)))))) (q (q (q (q (q (w 0x1c8c63640eb9086 0x145c0cf89c68a2f 0x4841ba419f9c8e 0x69443b8065033e) (w 0x12ac3308207099a 0x19ac51882f10532 0x28fc6b18a1102c2 0x6401585190a42)) (q (w 0x180c51581d30a96 0x140c42186d10d9a 0x36542368921008a 0x1cb42be84c70e66) (w 0x66075875f0a02 0x20345e38b750fb9 0x1bd473c886d10de 0x58433582510bf2))) (q (q (w 0x111454384c70e56 0x14842cf8c0884a3 0xa6628285030d9a 0x1cb4490850104a1) (w 0x365414c80190e66 0x3a00cc0eb0ebe 0x2652075c6990d36 0x25244c289731c02)) (q (w 0xec4a442519346 0x24f214cc9c71346 0x2e9c53045179642 0x25a43468973020e) (w 0x119c4a04107898e 0x143c28680c10bb3 0x21b463982988bfb 0xc4c4a6469b9042)))) (q (q (q (w 0xc244a9472392ce 0x24da391c723061a 0x1c8e391893d0f56 0x125636886cd0929) (w 0x162c44382430a7d 0x30a41ba8377021e 0x2dc2f183e70336 0x1b4436685ff0f0a)) (q (w 0x131c28285031086 0x6470f8beb0a32 0x39fc0ac8043088a 0x2cc64840b78a02) (w 0x6439f80b71c3e 0x1cfc24685011cfe 0x2fc1c886f88167 0x208440f880d147a))) (q (q (w 0x25d44b9858b13e2 0x226c4b3893712d2 0x2de263890911aa 0x122c31885730d59) (w 0x21b429e8c730692 0x131c404880d0f2e 0x131c3c685fd0086 0x2fe021818f016e)) (q (w 0x162c4cc8be9127d 0x63c02180b7017e 0x25244638dc6817f 0x131c71280bf1346) (w 0x2cc0c78043016e 0x2ce00c88430a02 0x2de2af858b0571 0x2dc49f85a712a9))))) (q (q (q (q (w 0x1ada05fce1f01e6 0x26c44a587ef020a 0x166c0e88e50820b 0x8cc2d780d31316) (w 0x1bf440f87d91a96 0x14444098a6f0efa 0x13e418481830182 0x239448c8999127e)) (q (w 0x2dc23389ab1156 0x210c08280f3017e 0x2fe05980190a02 0x2fc4b480b712e9) (w 0x2de05980190a02 0x25d42c5816312d5 0x358a05fc96f12d2 0x3ce4218a2b0a32))) (q (q (w 0x2e2442f41058682 0x4142fe8a6f103e 0x2fc05b855f0b16 0x63e28080190166) (w 0x25520e8c5a7134d 0x24fc28081d1020a 0x2cc05f80b7031e 0x387a0c7c5010032)) (q (w 0x2dc00c873b152e 0x74656989ba816f 0x13e42d480b7118e 0x29bc40f87ef1392) (w 0x2fc4d8894b1b4a 0x640c785010166 0x9dc2fb8cd28033 0x27ac273886c8167)))) (q (q (q (w 0x2fe0c88846816f 0x14ea0c7c72d19fd 0x64629985050666 0x11a119c6d91391) (w 0x1b4419981910fee 0x273a0c8c0191086 0x35ea0e8c9c903a2 0x17ec140863317f2)) (q (w 0x9de1fe800e8487 0x11c215ccbb91385 0x1a846fe807f163a 0x11e4623439189c6) (w 0x22d43e4845c87cf 0x25c27f43918722 0x14a42c389ff1c82 0x2ae411588251096))) (q (q (w 0x14042e088511066 0x130c70f81f508ce 0x10c07780271c36 0x1b7c052873b012f) (w 0x3034127870b0dc2 0xe442f486030cca 0x10c0778631097e 0x113c64d8c20814b)) (q (w 0x343c1db84990196 0x3bc2358097076f 0x10c30185e90e1e 0x29438386df0dc2) (w 0x1c3c07783b6812f 0x1c1c37080430c06 0x18cc42f43b7814a 0x386c3918e211a5a))))))) (q (q (q (q (q (q (w 0x9c3018097076e 0xddc077804308d6 0x308204bc0a50e1e 0x9c2358c03089e) (w 0x1e42db80a50e1e 0x3bc04b83910932 0xcf44ea40978086 0x9c52a8450814b)) (q (w 0x30da1dbc09701de 0x29541db80790a0e 0xede04b80ef004e 0x11462da85b700f1) (w 0x3034387814711e5 0x25e0218097076e 0x296a0a3c1f512f9 0x51a0fac32d105a))) (q (q (w 0x17744a841478db2 0x263c49d8991131a 0x7d40a38e1e876f 0x156452a888d0da6) (w 0x1c2c56e81cb1436 0x11ac39d8a97181a 0x142402180ef004e 0x35a449c41f5812e)) (q (w 0x114c3e986fd1822 0x16543a688791102 0x17744b04471876e 0x270c246c94b1376) (w 0x1d3458d447188e2 0x2a1c23889c9136a 0x28142c3863106ee 0xbc42ac810f1932)))) (q (q (q (w 0x39240b786591936 0x1424383870b049e 0x9c454844f06c6 0x3bc04b801503ea) (w 0x300c387416f8086 0x2a4298424f897e 0x12a427084df0aaa 0x25c2848015049e)) (q (w 0x93e0fa80ef004e 0x209427f85ed196d 0x165443e887f178e 0x17c435f85771c36) (w 0x10c07780270d7e 0xcc46b144718b0e 0x27fc38c82c6897f 0x15dc70f854708ce))) (q (q (w 0x23dc09f8b0d0782 0x2bc05484710b26 0x93c2ac8d3d0aa6 0x10c07780271c36) (w 0x2be0fa80970a12 0x2a7c51b8a5f156d 0x188c536413f81de 0x4fc3b180a90c06)) (q (w 0x4c0778027064e 0x272209fc509002a 0x2602127c9c3091a 0x21ec3a886d9029a) (w 0x376c0a6c24f0b2a 0x2a42aa85870a3a 0x113c09f8509004e 0x7d405780ef002a))))) (q (q (q (q (w 0x337a054c043012e 0x25e44a789390b0e 0x93c36c852b12fa 0x10c163c24f1816) (w 0x161c0a6447181de 0x1b8c46f8e270aaa 0x1424009802708e2 0x3bc00a844f027e)) (q (w 0x25c0fa816f015e 0x21620a6c0a90086 0x60c20b416f9786 0x38342a3816f0fc2) (w 0x11c63ff831a82df 0x105a0b7c6bf02de 0x26040c18c111a66 0x5bc4e48991128a))) (q (q (w 0x9b4105837704e6 0x43c05184730bb6 0x205c10485550a62 0x142432c82af008a) (w 0x54227813f0d7e 0x7d40778027012e 0x376c19e86030152 0x25e02180af029a)) (q (w 0x2a64be8d551301 0x2a2057c0ef0571 0x53653b813f8db2 0x4fc4d28b5512c1) (w 0x2ae44258e0d0c66 0x386409fc14d150e 0x227c021861b015e 0x353a057c0ef012e)))) (q (q (q (w 0x27ec02385830b9a 0x186c07189d9006e 0xccc280889f0a66 0x25e0578097029b) (w 0x2be4e1813f1391 0x1b64054c0a912fd 0x10c077861b015e 0x6ec03c40af829a)) (q (w 0x1b44283850906a6 0x2be44f80ae829b 0x10ec21981670585 0xce40a3824e82df) (w 0x92454b816f065a 0x3bc235873b0396 0x25c2bc88a50086 0x39144c84147815e))) (q (q (w 0x391a0ddc99f1392 0x7d65af83c90cda 0x10c0a38cef1c8d 0x250c6ac896c8413) (w 0x386c0dd81f51aaa 0x2bc0778043004e 0x263a0fac209028e 0x386c0dd81f51aaa)) (q (w 0x2bc0778043004e 0x35dc62e41f5828e 0x6ec4d2894b12ea 0x7d402180ef004e) (w 0x51c05780970aba 0x267c0c1894483eb 0x209427f85ab027e 0x4fe127859510fe)))))) (q (q (q (q (q (w 0x2b5414d8851095d 0x3c09f832703ba 0x9c2c385970b26 0x2bc2ae804301de) (w 0x7d41da814d028e 0x241a09fc097114a 0x1ae471380150856 0xa6c64c8851095e)) (q (w 0x2bc0778027064e 0x7d41da814d028e 0x82609f8097114a 0x28c5cd86e31935) (w 0x9c4978907058e 0x5340778147015e 0x25c45281f5076a 0x11442da8209027e))) (q (q (w 0x1792051c0431842 0x11ec0ef8e7109c6 0x53406a80a30106 0x25c45281f5076a) (w 0x1302051c209027e 0x8263678147853e 0x2b52051c1f50146 0x214425786d30b9e)) (q (w 0x1faa139c3270536 0xa7e1da86e50dbe 0x14ac294840f16b9 0x28c139813f053e) (w 0xed40a680af0af6 0x28e04b88a503ea 0x142c16682a119b5 0xed405181bd067a)))) (q (q (q (w 0x25c45280af03ea 0x32c1c48744812f 0x28e02f806301de 0xa8428583ab0e89) (w 0x25c03181bd0146 0x180c5b5827d01de 0x34941d140a3867a 0x180c5b58745083e)) (q (w 0x2be04b80ef04fa 0x2b3436c827d0151 0xa8405780590142 0x3bc47180a30026) (w 0xe42050c09704fa 0x1e2051c0ef0932 0x29613e844f014a 0x180c04b88410b39))) (q (q (w 0x141c00b845104fa 0x3bc0508e27014a 0x18406580a48153 0x180c07783910146) (w 0x141c2ad40a384fa 0x2a42ab8cdb014a 0x7fc05080a301de 0x9f46ed80a108a2)) (q (w 0x15b40cf40a18c06 0x152c1788341034a 0x10dc0cb820b040e 0x28401388e3008a) (w 0x178435082630cd6 0x3bc301866903a6 0x28e2288079012e 0x28642f181d708ad))))) (q (q (q (q (w 0x1144301822b07ce 0x28e07780a3002e 0x142400a80810255 0x2a674a8e70814b) (w 0x2be30182a70a95 0x2a2052c5970149 0x2940078be506d6 0x25c1d140a58026)) (q (w 0x2bc05240a981de 0xe8a052c0a30c06 0x109405286cf182a 0x3bc04b8289152e) (w 0xa0c05440a58682 0x2a6051859308f6 0x1141e2890f001d 0x1f6c25480d114aa))) (q (q (w 0x25c0e1806300be 0x28430180ef004e 0xd0428480150026 0x17c022820c80bf) (w 0x180c1a080a50152 0x2fa4677405f8146 0x17b435589fd0c72 0x36c44378bc709f2)) (q (w 0x6ec71e8e1b1c22 0x25c2fc80ef004e 0x17e02f80a10147 0x362457882450385) (w 0xcc44288045014b 0x15446d840a98c06 0x2a404b8e3d1c22 0x3bc01380a10a02)))) (q (q (q (w 0x2865168554804f 0x9e02f8e7f004d 0x384522405f8c36 0x25e2057c5010a66) (w 0x1e4c49c89630612 0x180c19880a48197 0x70c03184dc814b 0x109469240d19d1a)) (q (w 0x30fc007412b95e2 0x2be057805f0726 0x157c23385f51605 0x5360ba87a8827f) (w 0x65e1158527181d 0x1b644c080a910bd 0x27144e4801912de 0x76c257419f8036))) (q (q (w 0xa6c4348bbb0d72 0x27140cf81bb864e 0x272436c89810036 0x162c38285aa837b) (w 0x31c4d589c7191e 0x6c4e2832703b2 0x272436c89810536 0x26d45438a328387)) (q (w 0x210c18e84b283eb 0x10140748a3703b6 0xa6c0de81830386 0x6c4e28945133e) (w 0x70e4e486d91302 0xa6c5308c211355 0x7fe4e486d91302 0x3e43c78ab903e9)))))))) (q (q (q (q (q (q (q (w 0x399c4ef80d3034a 0x60c041807f03ba 0xc9c4cf83130386 0x2714434895b0082) (w 0x272436c89810036 0x1e540ff4083928a 0xddc1d789c7191e 0xc9c4da8a871486)) (q (w 0x1b644c088690536 0x70e00d89c51392 0x20a0fac2e51a45 0x107c52141c38386) (w 0x9cc4da8a871c5a 0x21a404181c30d9a 0x6c4e283270536 0x6f44e486d91302))) (q (q (w 0x178c31081f48107 0x7d20dec32307da 0x70e3d48e9306d6 0x148a041c083033d) (w 0x368c51182a5054e 0x276423d8cb302ea 0x1ae40cb419f8a66 0x67c3678da2832f)) (q (w 0x276423d819702ea 0x65e19985331966 0x65c368877f1085 0x20c0cbc33301c6) (w 0x27144e486d91302 0x10b46d740838036 0x14142ea84c90a5e 0x87c6c885a0833f)))) (q (q (q (w 0x140436681691b5e 0x3c1de827082d3 0x109c0c3842f1906 0x1b441344187885a) (w 0x377c395823283eb 0x11ec2e8818703ea 0x3240cf81690a5e 0x26042c181090216)) (q (w 0x1bb428286d1032e 0x14cc30d80470dd6 0x61e1a8808282d3 0x26ac4b7855f0609) (w 0x67e233895b0a02 0x1cb44e385f913b9 0x227404189bd136a 0x67c26482c902a2))) (q (q (w 0x61c2f381930336 0x119c0b480e10a4a 0x14cc37589b5150e 0x210c28286d10d9a) (w 0x157c5c940e18c36 0x26d40d88a8708ce 0x25bc4ad85011356 0x21e0438b0882a3)) (q (w 0x186c070833f02a1 0x173406e852c81c3 0x2a8c15840dd88a2 0x5446ad895a82a3) (w 0x267c1798561071e 0x20c07789ab0e6a 0x25bc0cb8981138e 0x14cc3738e6d1cd6))))) (q (q (q (q (w 0x61e39686e682d3 0x5a6041853302d2 0x25bc6f282f1170d 0x29244c886eb1b22) (w 0x14cc041872d0e72 0x5a4301895b136a 0x28d43c58990833f 0x6c462c88350f12)) (q (w 0x33fc4b789bd05ea 0x65c4c085331492 0x256c4da85e90106 0x67c4e381690c06) (w 0x21e0d8808683eb 0x1f720ffc54d12de 0x7fc6ec886d101a 0x1cd44cf82fb0ac2))) (q (q (w 0x256c0cf89c703ea 0x5a430180dd136a 0x38404180ef1356 0x37629981971302) (w 0x174c34e825318c9 0x19ea070c3ef0e4e 0x21a036c06d00de 0x119c4da406f85f6)) (q (w 0x5a61308c7e810f 0x67e2d988c904b5 0x1e20fac2a90555 0x10d20ffcd4f1a8a) (w 0x24fa0b4c43b02d2 0x2f8c4d542078b16 0x26444a2899f1826 0xc044bc420b938e)))) (q (q (q (w 0x87e616893d12a6 0x2d4a115c3c317c5 0xfcc0064233982e 0x1f1439287290d32) (w 0x81c65c400d8e6a 0x91606e8944840f 0x392a103c2071295 0x41405442538abe)) (q (w 0x4ca082c19710d2 0x5409940138026 0x2b60568078802b 0x1e2099c2a700f1) (w 0x4bc03c40a7814e 0x3160628078825f 0x1e2073c0e700f1 0x48c03c41298252))) (q (q (w 0x48e152813280f3 0x2e12099ca03012d 0xa6c13d425b8d26 0x98e151881484c3) (w 0xd8210dc27d0435 0xa943fb42698252 0x9ce07782d684e3 0x382a0cfc693033d)) (q (w 0x10c1ec427b9172 0x7c613e81f08507 0x952144c2f30b09 0x5c2414255860e) (w 0x6562058194853f 0x143a150c4f9138d 0x1cb439342a78c3e 0xaae0b98d8c8553)))))) (q (q (q (q (q (w 0x1d3c3bc83d51439 0x16dc5f042b9800a 0x66c31442c38b6a 0xc762c88b90858f) (w 0x33ca191c8b10de9 0xcce2f68649035e 0x265c28081ff18a5 0x21d43f885b301de)) (q (w 0x26342f68467171a 0x2d4a1a8c98b0aba 0x192413f880b1096 0x301a13fc5ed08ce) (w 0x6842b8896504ba 0x16cc4c7863b12a2 0x15845b941a1931a 0x16cc02f898b06a7))) (q (q (w 0x6c4c9880d132a 0x20341a9436190da 0x108c629435390da 0xe26077805f132e) (w 0x264c1c483531315 0x11cc2d143538036 0x17b460c866b0bbe 0xd841a9899109f2)) (q (w 0x264c5e1838f0c06 0x26544f4886d0036 0xf45d3803a86a7 0x14440fc80f686c3) (w 0xe2645c86d281ef 0x1ad433a87750365 0x17b427c8ad11caa 0x5ee2c8817a8367)))) (q (q (q (w 0x60c73480af1275 0x5ec0d98c630ce6 0x2ae4412884b0bda 0x13e44c683511066) (w 0x4cc4c889971312 0x312c4c5804301de 0x23742af856b0ade 0x2d0a0bdc8a31222)) (q (w 0x1cb442a41b38bf6 0x7fe2d981fe86a3 0x265412e8be912c9 0x2f5c4c643918086) (w 0x3040bd880d0747 0xeae2ff8a4712ca 0x25421d1c17b0745 0x263c3408def18a2))) (q (q (w 0x203c504898d0e96 0x265459686310746 0x2594060873f0086 0xeac43685ff148e) (w 0x24ec1c8c3911312 0x101c4bb43a38a66 0xd0c196898d1276 0x2c4b286ef12a2)) (q (w 0xe8c2ff8a470e7e 0x17fc58589768017 0x1544a843ab8746 0x10c4ca817b00de) (w 0xeac4c689890746 0x2e00583911276 0x2654005825d12c9 0xd0c4fd400b8086))))) (q (q (q (q (w 0x26241a9898c80ab 0x1544c480b712a2 0x2644378898d1162 0xd4437340558016) (w 0x15602a89950a66 0x15602a8e6b12c9 0x2592037c3510dd1 0x254419e898d19d6)) (q (w 0x203416786bf17ba 0xec41486fd1042 0x2c4c8893b02f6 0x33fc1db43519312) (w 0x3bc396865d06c6 0xec410880d06a2 0x2624005899102f6 0x1be02a893b00de))) (q (q (w 0x26440bd8ad31319 0x1be03789950016 0x26441028a8f1329 0xc8c4ca43518016) (w 0x20341a0886d1bc6 0x3042038bd712a2 0x2c0bd835112ca 0x263403780551276)) (q (w 0x26540c7898e80ab 0x262c09f88b10c66 0x263436c899701de 0x2c4c8860312a2) (w 0x65c49d405580aa 0x143440787cd19a6 0x25dc0bd846709f2 0x2c4c885ef00aa)))) (q (q (q (w 0x2a2037c98d12a2 0x1bc24a80a990d2 0x15602a8977032e 0x78a037c7a705cd) (w 0x5ee2d485ab0962 0x5662b816b0029 0x4e00a816b0025 0x17fc00ac01b13cd)) (q (w 0x250c31d894082d7 0x25cc11689e683c7 0x252418683190647 0xd4617885f912be) (w 0x32421a9ce7512d5 0xbc42fc83918e7e 0x78c48d831913ce 0x78c1898cb106a2))) (q (q (w 0xd4a1a8c3511236 0xc5418389e7045a 0x17e431d899d0747 0x266a1d5c91b05e2) (w 0x17e448d83ab0746 0xc1c19143a385e2 0xe8c4af89a3062a 0x306a191c2f10bf2)) (q (w 0xfb400743a38536 0x8b400a43ab87d6 0x279a1dac2f10bf2 0xbd41878767032e) (w 0xd444af83b512e6 0xc3c1c889e686a3 0xc8c17885f906a6 0x17e2191c3511236))))))) (q (q (q (q (q (q (w 0x5419182f1045a 0x190c31d8e828647 0xed623c812286a3 0xede36689db1085) (w 0x11ec074839b01cd 0x1b543ad43c588f2 0xf6636c875a87ab 0x30415343eb8e66)) (q (w 0x1016193822c87e7 0x65c71983eb0ecd 0xfae61586f10a66 0x101e1f583c703c5) (w 0xfac203830903c5 0x1bc4077874907d7 0x32c43448dee880f 0x1ccc3028631080e))) (q (q (w 0x162c6af44079856 0x13b4013856d0e92 0xa4c39f84010d96 0x1d6c61586050c62) (w 0x1d22013c6f1080e 0x9c65883eb00be 0x65c0f140278de2 0x1d6c36c876717d2)) (q (w 0x18721f5c6f101de 0x124429e8587122e 0x23a448e8641024a 0x69c3df87971366) (w 0x219c01082390362 0x1584530815110da 0xe1461583eb0e92 0x1bc401383231236)))) (q (q (q (w 0x30ac39f84008043 0xc8c1c28890824b 0x32c409281e30de2 0x30ac2ff80270042) (w 0x165c2c9800e8043 0x4963788014804f 0xea40d3c2e30bc9 0xcb45f48cb08473)) (q (w 0x15415183f705d2 0x10140f183530042 0x30ac1d480e9032e 0x177a191c6f1002a) (w 0x521f5c6cf02d6 0x1bc41f582e9065a 0x1b0200acc2b0646 0x1b544f385ff0e7e))) (q (q (w 0xeac1f784db0eb6 0x18c43788531002a 0xc8c5b488431856 0x39c0b583e6802b) (w 0x2da461586f1002a 0x75c2f240158646 0x1b8c36143eb8c02 0x6840ee852d1d1e)) (q (w 0x8409180e71926 0xd4c1f385df0bca 0x6c4f384050bfe 0x2da442186310de2) (w 0xc8c1f580151962 0x16d42f341a19856 0xb965b480e705ca 0x17fc15a83d513cd))))) (q (q (q (q (w 0x1bc40e185e71a72 0x68417285310966 0x30ac1918b691086 0x78c5f483528387) (w 0x1b043a18197080a 0x173c17182b509b6 0x5465886f103ba 0x68417285310966)) (q (w 0x30ac1918b691086 0x179200ac1c30c62 0x30ac378801502d6 0x841a940158646) (w 0x6c4f384050016 0xfd40d0cc2b0de2 0x3c1fb81a08387 0x68600a847b0386))) (q (q (w 0x27cc177816b0789 0x11e40918c2b0de2 0xab20b5c1a1002a 0x2e9429587490b0e) (w 0x840c186e300aa 0x78c1a98cb1022a 0x4940cb8405065a 0x11ec1918c2b0de2)) (q (w 0x303c42182e900fe 0xbbc0eb85d50bb6 0x48c0d0816b01d2 0x32c200ac01508f2) (w 0x841a98a470456 0x279c2ff80150ece 0xbc461586f10036 0x1b1426d882e822b)))) (q (q (q (w 0x4540f141258e66 0x841a9886b05a2 0x1d2436081250016 0x17fc31880ef0e66) (w 0x30ac378801b13ce 0x1bc400a876707b2 0x2c34483d88017 0x1bc400a87671856)) (q (w 0x3574573811c8017 0x8641886f8802b 0x29e05680a70211 0x20a056c2770e51) (w 0x7344b541098e22 0x19cc389864c822b 0x170c5ac81af0cea 0x191448488d51136))) (q (q (w 0x25ac4b7894d0bde 0x21bc5e3886d0ea2 0x65c49b8871104a 0x25bc08a84651246) (w 0x476060893e822b 0x25b44ac830d078d 0x24d2092c9a91286 0x5ae4a68955078e)) (q (w 0x100c171869f0bcd 0x15c61841a193ae 0x6be1378afa80af 0x23aa0e1c0b712c1) (w 0x15344218225017e 0x26ec0e189c8817f 0x70e4ba89cf134a 0x8fa0e6c1d900a9)))))) (q (q (q (q (q (w 0x78e392872707f6 0x20a0ccc29b0331 0x5a4162422b81de 0x50c22a4169875e) (w 0x22e40a384a508f2 0x27ca13bc5b31842 0x177c0ed851b176e 0x16cc28085e107ce)) (q (w 0x7fc23c88ce855b 0xad628081438286 0x1a5c01383d703fd 0xab628082b5055a) (w 0xab6156822703fd 0xad62c58b890105 0xad44b08d4d1391 0x29bc3e6881f040e))) (q (q (w 0x124a103c50d101e 0x17ec400848709a6 0x24244a680510082 0x36943e580b50332) (w 0x14f409d844109f2 0x192c1bb80230a7e 0x1be437a8ba30476 0x20345e18a3d0fae)) (q (w 0x162c0e48821103e 0x15b41038d7709f2 0x15b410380870a66 0x14cc10385d90a66) (w 0x1bc438140518ada 0xab2028c051010f 0x1bd42fc81d90a02 0x35044a1413b8de2)))) (q (q (q (w 0x238a103c9591942 0x2a5211dc0ef012e 0xd844ce42ad87de 0xad64d98c5f1352) (w 0xa04168c2330691 0x13e460b81b28647 0xd262c68a408367 0xc8c4cd813f1331)) (q (w 0x26bc09f89b88647 0x255a191c5f90646 0xc8e191895f151e 0x26aa1a9c6030bd2) (w 0xd864ad89b5027e 0x25ca119c2331745 0x8cc1e2c9b90486 0x31dc4b343d58502))) (q (q (w 0xf561ea899b1346 0xf664cc85611345 0x15844d3824312d1 0xf541ec83c5080f) (w 0x180c1a98360878b 0x21bc61343538bf2 0x19b44d58b1b1412 0x17e42f4847711c6)) (q (w 0x103e3cb853e87b3 0x35bc21f834908e9 0x121c6698c8d1712 0x21b44388bc3104a) (w 0x10427c85611746 0x105e39a87248693 0x1cd420b8ce5047d 0xd4e1a983d90cd6))))) (q (q (q (q (w 0x26bc4dc813f12bd 0xd4e2fc860306a6 0x27044d98c5f15a5 0x26f21a9c353137a) (w 0x3bc23b89c1151e 0x8ac1a943d986a6 0xd4c11d83d90cda 0x25c09f89b08457)) (q (w 0x18cc30189610456 0xd4e4e189c908ee 0x247c0b483ed01e1 0xd7c4cc41698536) (w 0xd7e4d48955134e 0x1cb45a58dbb047d 0xf6633583530456 0x105e396809701b1))) (q (q (w 0x105a212c2370a79 0x8fc67c872d03c6 0x8ac33583531696 0x14842e68388884f) (w 0x157c153442d88f2 0x9144ad80410306 0x10243198dd0854f 0xa9c3968b970d7a)) (q (w 0x2e5c10f85870bd2 0x1cb41ec84270c06 0xd4c5a5823f19f2 0x24fa153c22b0cd6) (w 0x26ac4aa89a719be 0x27e0b1809e885f 0x157c07c879115f9 0x26f44ad80410306)))) (q (q (q (w 0x27c4788925048a 0x24c02c80d306ee 0xa9c00f80b51736 0x1541e08587085e) (w 0x4d43018b97043e 0x172442180970f6e 0x10b40d085b50d9e 0x78c1ec8149084e)) (q (w 0x2d2c11f8cf90e5a 0x8ac33583530552 0x26742ee893c80b3 0x1644cd899f12a6) (w 0x1cb43018427172e 0xd4c5a5823f19f2 0x1f7202cc22b0cd6 0x58c4d4409f8abe))) (q (q (w 0x25c04187130cda 0x16438884770456 0x26ac33689a880b3 0x18e40298cf0826b) (w 0xbc41a189fd12b2 0x1cec6f18205152e 0x4d4336871100b2 0x1b640fd41a1812e)) (q (w 0x21a45ee895883f7 0x1bf40638bb916be 0x16ac6e3882913fa 0x18e46fd858b0abe) (w 0x684677866d0e22 0x2ee209ac097026a 0x4d433681a1832e 0x7840fd86e8826b))))))))) (q (q (q (q (q (q (q (q (w 0x102c3a2866d00b2 0x33c20fdc711026a 0x256409a89c1016e 0x2ee205bc66d03f6) (w 0x1d1405b89fd1c5a 0x4d438880590816 0x119c23b40b78cda 0x7ee3368711040e)) (q (w 0x36fc547813b1c19 0x19b409a89c10e22 0x28f441181c91352 0x32840fd87f30f9a) (w 0x1bb433681351382 0x16405b8cef0672 0x4ac5dc413b83c2 0x2a4419c813b12b2))) (q (q (w 0x2dc6778059008a 0x7344d4412b8cda 0x2c04ac1b7012a 0x27f40608959061a) (w 0x270438886390256 0x22ca09dc66d026a 0x2541cb83950c96 0x4144bf82f70dfe)) (q (w 0x36fc060831d0276 0x2dc67786730cea 0x1c4409589fd0c72 0x25633681351382) (w 0x36fc3bb81d91569 0x207c4068a3d1382 0x4d409580951042 0x42433681a10cda)))) (q (q (q (w 0x8fc1f88576812b 0x2d2c39680dd03c6 0x179205bc2a90782 0x1792082c4e505b6) (w 0x38b4201826b0a36 0x1b9c05b8205018e 0x1cb45a582a90292 0x4ae19c8e38816f)) (q (w 0x26d209ac10f0125 0x1f7c09dca3d162a 0x271c07789ab0ac2 0x27243358059016e) (w 0xd820d0c9bd012a 0x15842fc828d067a 0x19ac02c80b7138e 0x2544e480ef1356))) (q (q (w 0x211433e41c9848a 0x7242c4858d00e2 0x3bc4d5892511e2 0xbf40d0841904ae) (w 0x267c12281831302 0x16404a89c90256 0x6865bc899e80e3 0x207a0e4c2450256)) (q (w 0x1cac2c381c90276 0x26ac2b080710782 0x26f405b89c701de 0x16404a89c90cd6) (w 0xfe428e8a9e80e3 0x203404f413b833a 0x4ec63681c990da 0x271c07789ab0ac2))))) (q (q (q (q (w 0x2724095866b016e 0x1640388ae1012a 0xf841e3805480e3 0x4ee07789ab048a) (w 0x1cac59e85870849 0xf2c1e687970dfa 0x8443388730782 0x60c58480bd02a2)) (q (w 0x4ec4cf879b071e 0x22dc478898105ee 0x26ac2b08245124a 0x2dc4e3896f01de) (w 0x2544e480710cd6 0x267a05ec059137a 0x25bc05e82ad17d2 0x272405b89c700e2))) (q (q (w 0x25402c866b048a 0x1cac2c385ac80e3 0x26420d83c10d4e 0x1bf4335838f0306) (w 0xc244388873104a 0x2664b6899d1612 0x2645d180cf10d9 0x207a05bc0710ac2)) (q (w 0x26405b868d164e 0x2de2b0807101da 0x186c4a685fb07a9 0x1c449b896d1402) (w 0x2c1205ec0b70ac2 0x161c5c440cf87ce 0x1c423d800f0072 0x15845848871104a)))) (q (q (q (w 0x3b63358a0d017a 0x9942c38b9d06e9 0x219c3cb803907f6 0x22244a1413b83ea) (w 0x179409d823f0222 0x19ac02c83e701da 0x21b44068751016e 0x2de05e85611612)) (q (w 0x19ac5a5858709fd 0x26ca05ec0951386 0x209405e89c1007a 0x1c43ef87e5147a) (w 0x2544e180ef1352 0xaa415a89c0817b 0xa0405e8d6b0782 0x2674335833d12b2))) (q (q (w 0x1c404a89c301de 0x317c04c40ed9286 0x15204cc94301de 0x1ce405e83c11a92) (w 0x25b404c89c10552 0x2674335894301da 0x26603880951386 0x317c05b88d304a9)) (q (w 0x25644b681871382 0x65c1a2833f0a66 0x267407789a90132 0x1c404a80591386) (w 0x253c0d980768133 0xf5203bc0550786 0x2dc4aa85fb080e 0x18d4077833f068a)))))) (q (q (q (q (q (w 0x274a05bc09900e2 0xa0402b8413179e 0x116425b40578c6a 0x45c56887d10572) (w 0x183c10b81570236 0x84380886f10ce 0x13e461887810442 0x25544a7894d0ac2)) (q (w 0x15c44b890511a2 0x2dc02a8c6f00ee 0xd140cb866f05e2 0x1c431a80ef067e) (w 0x90c4dc40578132 0x1c402b897312be 0x15e1a2833f0132 0x254c31a85fb0789))) (q (q (w 0x1c407780571346 0x70c1a2833f0132 0x15e19f8345012a 0x26944b082431375) (w 0x14cc02b818712ea 0x1c404a8345067e 0x2c6202bc09900b2 0x11dc03bc633074e)) (q (w 0x26403889751296 0x105a05bc09500ae 0x69a05bc0b70e72 0xaa40a4815d0a36) (w 0x2f60c3872d1696 0x19ac05b833d049e 0x2de02b809500b2 0x84c5d18ba70d6d)))) (q (q (q (w 0x2dc02b894b139e 0x3b604a80710132 0x2dc0388a870645 0x44619e80ed01de) (w 0x26bc4b98da51291 0x282453e886f0dea 0xa6208dc4c71066 0x207c436813b8dea)) (q (w 0x17f40a4ca6f101a 0x2642fc811b1182 0x2dc07784c700ae 0x1bb202bc11101da) (w 0x26636685df0a32 0x2544718471049d 0xe2205bc53300e2 0x16433583e70132))) (q (q (w 0x222408e40ed80ae 0x2da088c7770c2a 0x270c4a5847700ee 0x1de2998071012a) (w 0x32c1288111020d 0x48c0fa811b0292 0x1cb436985f9098e 0x1ba407680a300ee)) (q (w 0x14cc02b809907ce 0x1ea204cc0590cd6 0x11ec295872b02e2 0x26437640a38bbe) (w 0x1bb204cc05900ae 0x1de02b805900ee 0x2094547803b1281 0x114c0bf86f510e2))))) (q (q (q (q (w 0x17e403884c70292 0x1ba403b80ef0e5a 0x16402b809913f6 0x2094437813a8133) (w 0x17e404c88331412 0x1dc077872d098e 0x16402b89fb0dd2 0x267401d894280af)) (q (w 0x25471c88e280ef 0x26602c80571bc6 0xd244a088ff126d 0x5ac09286710cde) (w 0x2f41f0844500aa 0x19ac11d824f02b2 0xce41788071012a 0x1641968341150e))) (q (q (w 0x15e02b80990686 0x5d43748105001d 0x2d2c154872d07fe 0x1c631a823280b3) (w 0x272402b81f71375 0x10340c540959386 0xebc219843b02ce 0x3a04cc73b0672)) (q (w 0x2de1b683f707ea 0x3b60c1831301f1 0x9640d484d708bd 0x28e45ee88050136) (w 0x3b407d815b16f6 0x1bf44268333045e 0x2ae4537877d0f6a 0x334c3f987fb1786)))) (q (q (q (w 0x13e44dd8d7719be 0x230c47e89c90bf6 0xc4c0c180411262 0x216a04dc94b134a) (w 0x26c02189cf0436 0xe1437f409b92c2 0x238c19c8390820b 0x152088c09b12ea)) (q (w 0x38740884105820a 0x2dcc5388cd28223 0x17ec27c89bb1aee 0x10c09989c90fde) (w 0x25844a5809b0222 0x17ec182831a8137 0x227c4dd8d7712c2 0x44602189c90136))) (q (q (w 0x1544ba83791a0d 0x4443f781d904ee 0x26940cb898705f6 0x2584021889f012a) (w 0xc144ba41118136 0x26c0cb81d1041e 0x4441098d771376 0x1b4a04dc961159e)) (q (w 0x1edc224411183ea 0x47609186d28237 0x37e65180df05d1 0x94a092c8950e0d) (w 0x16242d4413b8b1a 0x1a1c08e415189e2 0x26c2d981d7092a 0x3bc04d805f01de))))))) (q (q (q (q (q (q (w 0x476077809b0c06 0x252c06082f70209 0x25d402189cf03b2 0x7c4139853301de) (w 0x261c04d855d0c0a 0x26a082c0ef023a 0x1d120abc0ef015e 0x390c6ac83630636)) (q (w 0x26944a589c90136 0x41408e855d0d7e 0x55c07781d9132e 0x4cc54789ce823b) (w 0x4144e489bb023a 0x28f402e410581de 0x4763008dee80bb 0x5320abc6451239))) (q (q (w 0x6c4d6414d86d6 0x23d445d89e482b3 0xca40eb807a82b7 0x1fbc35b407b8dba) (w 0x273c4cb804303b2 0x26940c1885b0512 0x5ae4a580c1055e 0x640b580a9130d)) (q (w 0x1ada00cc09b055e 0x252c10d89c90ffe 0xa7a0b5c9750136 0x1b4c45c84a51a7a) (w 0x25428085b30bae 0x4140ec821b0c06 0x14cc0b540958136 0x6401f8820820b)))) (q (q (q (w 0x1fbc40d40198a66 0x20844068975012a 0x34200cc019020a 0x18dc5fb820d0326) (w 0xd0439f82930c0a 0x273c04d89bb118a 0x26c27580450032 0xd8a00cc5330032)) (q (w 0x26a01fc21b0e8a 0x26c301801905ae 0x1b4a04ac5390033 0x1284313409b9086) (w 0x76c0ee80c5001e 0xbaa068c5b30ba6 0x4162d985e71b1a 0x14b20b5c5bf0a21))) (q (q (w 0x11e42f385290556 0x1b6449841878b66 0x3f46028a568317 0x3e42088901122a) (w 0x121c3fd877d0dfa 0xb24069810508e6 0x28dc1bb83c102e2 0xa6c5b38bbb064e)) (q (w 0x234044808b011e 0x2d452987f281fb 0xb4c20841718a8a 0x1fec3be86fd01f2) (w 0xcfc48a89010a8a 0x22c0b882c90672 0x3f4486808d0112 0x10420d3c5e9034a))))) (q (q (q (q (w 0x6a6046808b0786 0x24541d78c1d1259 0x1fec51e86fd0352 0x24442a283770fe6) (w 0x24941bb81a7053a 0x69407e890d0bfe 0x23c6c040fd8bd2 0x157416e41a7811a)) (q (w 0x1b7c0c341a98e16 0x21340d3892d0352 0x22e42a287f31786 0x17fc49285e90da2) (w 0x6940b882ca830f 0x7bc67b80fd030e 0x3a0c2f4808d0112 0x19c034806b0092))) (q (q (w 0x6c494804b009a 0x179c3358d7481fb 0x1fe4426848708e6 0x23c07e87b30f5e) (w 0x24942f485b30112 0x3f600d89290bfe 0x5c63d987f90a89 0x22407e81c703de)) (q (w 0x12474185e9011a 0x134033806900d6 0x5c45d040fd8096 0x3a0c2f481e101fa) (w 0x19c034806b0092 0x243207ec04b009a 0x6c494417196ce 0x249432282d0830f)))) (q (q (q (w 0x24b400d89290bfe 0x12474185e9011a 0x134033806900d6 0x65c48041a78096) (w 0xbd4186890d0353 0xefa0e1c0fd0367 0x240448a83371132 0x7360f0830105f6)) (q (w 0x135422481531789 0x7461d783bf0e76 0x74448a83130351 0x243414d86d30a02) (w 0x70c48481cd0353 0x70e0d380fd0b66 0x34408285d1165d 0xb1444c8bfb077a))) (q (q (w 0xebc26a83370536 0x2454480890d1212 0xc5418c8303061e 0x3f417885b303c2) (w 0x70c49440d1834e 0x71c19d40d181a2 0x416021818681fb 0x1ce6ba807303dd)) (q (w 0x246448480531201 0x4cc10282f10686 0x229428a40539bc6 0xfa438785df0c4e) (w 0x24441bb86310cd6 0x236c72686b51aea 0x1ebc56187e3109a 0x24245d087ad0f62)))))) (q (q (q (q (q (w 0x16cc0f0808d011e 0x245408289250bde 0x34400d892900a6 0x16b46b28b2a834f) (w 0x1cb400c858b0792 0x23c38787090aba 0x70e06389110116 0x6940b8c3c302e1)) (q (w 0x1ebc37e8cf70832 0x18c435a884d10a6 0x234045808f0386 0x1ca0e1c0c71222) (w 0x1f843f187af178e 0x3442d9808d0112 0xddc0e186fa80e7 0x1cc20c8e4d0792))) (q (q (w 0x22c0d380c71222 0x41449285ef011a 0x6c4948053122a 0x6a4484407381a2) (w 0x2454039830705f6 0x16cc00d892900a6 0x2132029c91d01a2 0x34419d40739b3a)) (q (w 0x2242fa81ea820b 0x111a0d3c1b1011a 0x28a43148655024e 0x1eb402e891106e6) (w 0x16cc08281c7034e 0x1a044848053125a 0x1ac02480d11d06 0x12c026806700d2)))) (q (q (q (w 0x244402e87ac820b 0x112c0e381f5034e 0x24b4666833b1452 0x1240688e8300a6) (w 0x134033806900d6 0xc1c20841a98096 0x22741e0839d122a 0x1743f189110cc6)) (q (w 0x23404587ad0f62 0x3f40d341c386ee 0x3a0c0d481050386 0x19c02680490096) (w 0x3442d9806b00d2 0x1a044848053125a 0x764530891881fb 0x1eb451e801b1252))) (q (q (w 0xddc19d81c7034e 0x10e40688053125a 0x3a0c12080d10676 0x19c02680490096) (w 0x3f4484806b00d2 0x1f8c1838e4c820b 0x307c00941a98f62 0xcb439f87550387)) (q (w 0x199c00d892903b2 0x1eb402e891107c6 0x34419d81c7034e 0x6a20e6c053125a) (w 0x69c0e68915071e 0x249c0e3819b03be 0x3442d981e10676 0x3f44848053125a))))) (q (q (q (q (w 0x1ca068c91d020a 0x12474185ef0c8a 0x134033806900d6 0x242406889250096) (w 0x17bc35a8053125a 0x3444928e830c8a 0x134024808f0096 0x234035806900ce)) (q (w 0x2472039c053125a 0x97449280d18bde 0x3f6029892d00e6 0x24a2082c5f31239) (w 0x35ba07ec10501fa 0x55c35a41058ada 0x24940828823178e 0x61c046808f04ba))) (q (q (w 0x14c496807301fa 0xebc726891480a7 0x2f4448e407386ee 0x17ec359884d0ea2) (w 0xcfc116892500ae 0x19c459808d011e 0x1ac02680690092 0x14c00d89290096)) (q (w 0x55e319891c81fb 0x6a6046808f0d62 0xebc4968b571d05 0xc4c162891506ee) (w 0x1e4451e80fb05e2 0x224045884d1096 0x12403380531166 0x12c035804d00d2)))) (q (q (q (w 0x3f607e8901016a 0x22cc35180570351 0x134034804900ce 0x24b20d4c04b00d6) (w 0x736492804304ba 0x24a402980fd0352 0xebc23740fd8036 0x2cac039817083a3)) (q (w 0x6a418988530dfa 0x7444928911122a 0x24a40298043018e 0x6a449240738036) (w 0x1f8c4968bc704ba 0x24544808e4d00e6 0xbc419c833f06ee 0x24a407e82c90596))) (q (q (w 0xd42039c0530036 0x1a4033804d0092 0x2b0472640fd80d6 0x24720b8c38f060e) (w 0x74642687511af6 0x23c49280570d62 0x12403388b3011a 0x12c035804d00d2)) (q (w 0x32d437a41ef80a6 0x2404060856d01f6 0x7bc2ff873f0802 0x3f40b889150366) (w 0x19c45980890116 0x1ac02680690092 0x14c03989090096 0x22cc0e881a883df)))))))) (q (q (q (q (q (w 0x134034804900ce 0x1cc484804b00d6 0x24b4021892500a6 0x13c6bd407383de) (w 0x1240258e831a62 0x1ac0348067009a 0x1cc0c3404f924a 0x24b4021892480e7)) (q (w 0x2ae44268b390d66 0x23404787f31786 0x1784239866b090e 0x22cc044808f0bc6) (w 0x3a0c03981a500a6 0x19c034806b0092 0x24320d4c04b009a 0x31451b89010602))) (q (q (w 0x16d40e088df04f6 0x7ac0e381a90b6e 0x6940f0808d0112 0x24220d4c2f100e6) (w 0x79449281a7045a 0x12474181a90bde 0x134033806900d6 0x24c20d3c2f10096)) (q (w 0x25c39689190b16 0x322c2fa8b39125a 0x1eb43d98ab9104a 0x14c45986e9034e) (w 0x1247418073034a 0x134033806900d6 0x1aba0d3c2f10096 0x249402b86331c2e)))) (q (q (q (w 0x23c0d385e90bfe 0x3a0c03981a5011a 0x12403380531166 0x12c035804d00d2) (w 0x15c31986ae834f 0x2ce44968043124a 0x1eb43d78ab9109a 0x22cc046808f19ee)) (q (w 0x134034804900ce 0x69c2fa804b00d6 0x1247418073034a 0x134033806900d6) (w 0x1ce0c380530096 0xc0c484829b1219 0x6cc49441a7861e 0x1c20d4c073034e))) (q (q (w 0x23439d892d0ada 0x22cc2fd807199c2 0x134034804900ce 0x2494029804b00d6) (w 0x69c49482f1045a 0xa6c48682fb122a 0x69e03981a91212 0x24340d383011201)) (q (w 0x1cc0d489090536 0x17a41428e82834f 0x22cc046808f1522 0x134034804900ce) (w 0x1a8c02b804b00d6 0x1bf45ee41a980a6 0x24341e1890110a6 0x1cc14e89110536))))) (q (q (q (q (w 0x6cc06886ae8367 0x15c0d4891502ae 0x22cc046808f0d46 0x1a4024806700a6) (w 0x734025806b009a 0x1cd449840d1830e 0x1ac40d989150db2 0x97449280570c6a)) (q (w 0x22cc046808f030e 0x1a4024806700a6 0x2434025806b009a 0x23e06880730536) (w 0x24b40c3872d0315 0xa6c48680d1011e 0x2f3c20c408f80e6 0x23404583c31aea))) (q (q (w 0x344038891481a3 0x8b449280570bf6 0x23c00d8929067e 0xa7414d8911121a) (w 0x12403380531166 0x12c035804d00d2 0x2472038c1a700e6 0x17440f408f8bea)) (q (w 0x22b40fa81051222 0x10c49685ff06ca 0x1c4484807303c2 0x14c459808f009e) (w 0x134034804900ce 0x24240d3804b00d6 0x2472027c18700e2 0x12403388b3010a)))) (w 0x12c035804d00d2 0x13c48a80711212 0x24a40298057124a 0x738036)))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,684613117816512517),(1,828762948696875158),(2,14647012050793696116740),(3,139101912670389),(4,4612100382032457539620),(5,15704498285),(6,1148554809949536449),(7,13825851550),(8,409858355973357593),(9,119857237680279),(10,1153061709051470017),(12,17047691390),(13,121),(14,2804197857371571363849),(16,37782326356634788933599264),(18,1148518522240155807),(19,14967070894),(20,140754603040958),(21,1614018),(22,1153060608666935469),(27,1121501872613925017),(28,140202632241327),(29,1585329197415931929),(30,1711436585461653595),(31,9372081033452633628841),(33,16980582641),(34,1245321),(35,1376393),(39,12952346641),(40,628948804444663249723526021245),(41,15770918929),(42,16711630906),(43,136905305702511),(44,9408979025202767528119),(45,129758144192687),(46,229256563482677),(47,136904902926505),(50,13691617436),(54,1648379043718709279),(55,8560307164884369817766),(56,12147040273),(57,16106463249),(58,819753550150434983),(59,106394106067088562367316060),(60,873801142919995547),(61,9372063014656144646308),(62,9150665994297548857451),(65,17047617648),(67,131956026089562),(72,96718677764131257345040425),(73,63475763668198435427893396),(74,2080894),(75,139104932937947),(76,9335174003719268597912),(77,15168061602),(79,186933083766875),(80,75263823616291721805611190),(81,77077802695571068897919186),(82,9187302806406554730632),(83,65289779658988574517436552),(84,1121511768218476696),(85,140203504746662),(86,9445881505703886545070),(87,136903895883929),(88,100617462005913),(89,245449061981863815615287839183963140348023322018103300),(91,7600905337914900496554),(94,1148557009912447208),(95,628945479714227883809592230069),(98,873797844385079445),(99,139104932552885),(101,864791196094103609),(102,140202699317423),(103,8781695138458607698107),(106,14094319779),(107,130857656189126),(108,633901773527696443596695093428),(109,873798943896707223),(110,136905305038960),(111,7600914343464887795865),(112,633902377732167167602324783257),(114,106663500832919),(115,106664910143639),(117,140203773485214),(118,10330469437794794258440),(119,2089179),(120,6789217068525009748120),(121,136903359135913),(122,1711436585461653596),(123,2509009409349003673608),(126,68726792478737),(127,1139513522209980564),(129,460569311806496255657479667848),(131,623994323392653745832122843188),(132,16107167856),(134,140754200191145),(136,124258908389563),(138,8855247895681012047924),(141,77380587588830132274954421),(142,9445818464107209695401),(145,13020618931),(146,1153060608600146107),(148,873801142920011931),(149,1148554809747972277),(151,986394983572717723),(152,140204444573889),(153,139104932815041),(154,63475763668198435159441435),(157,193520153927711),(158,126951526295938895376941060),(159,59380406640681),(160,8191250690068798955670),(161,1058474020235264183),(163,1044959370512064680),(164,103070224362129760644333660),(165,5192923329041231468866769788510376),(166,127558517252287),(168,1585329197416144975),(172,16644784218),(173,5030334710891531416292169246457872),(174,17181958351),(175,309519166034519324153791078441),(176,140203504943294),(177,62129185734747),(180,5192923328737376479802746553565336),(181,1531283803467980820),(182,508962289404616729),(183,77379406785514941327999128),(184,4612172442924828925969),(187,6936804533563976671400),(188,106395802717130598847291400),(189,479135685262898233322137057861373358292996),(190,9150269673678358126647),(191,186933889171548),(194,10625612834976808796184),(196,140203773059223),(198,105563922088092),(199,140204713124075),(200,136903359127732),(202,11363951037709728309301),(203,16711606425),(204,1121499673590669460),(206,1148548761762881719),(207,1148547111153352890),(208,106394327427995455374196761),(209,1058449279075770522),(213,1148531167496429742),(215,131405465510039),(218,4746499832890792089549182593409083),(219,68726725238804),(220,8560118012049813168264),(221,1121500773102297240),(222,8560307179178692174007),(223,94569275629730),(225,77379296105051598582145175),(226,209473609072732),(228,209473072136283),(229,139101912703165),(231,1324087980348203042),(236,16711901371),(239,819750800968704162),(241,140754603065531),(243,140754199969961),(246,732891939054790169103742320648),(249,1058470170803429546),(250,13020651699),(251,62129789821029),(252,2793753),(255,1058466323049758903),(256,819750801170038951),(257,9445818463005819003055),(258,1139547610493231285),(260,127555496992936),(261,5111761497232619485857849843515448),(269,139654688809141),(271,864791195288797241),(275,76171182131344441756639418),(276,1148549308901376159),(278,136905372401845),(280,7010586999661312336025),(282,4612194985665668907099),(283,17780270328602092265278209970992627716),(284,8892375591904540614814),(286,1121515066820485285),(287,17114587310),(290,136905304703000),(293,623979815102190718018682839192),(294,130303403532450),(301,140203572158666),(302,136905372377213),(303,9445818463007429484711),(304,104465887043737),(305,1058448729051619482),(307,16643924073),(308,8633950029289935356063),(310,9187325324955051434132),(312,828762948092846233),(314,11806208973588639588377),(315,129207314587816),(316,96718234826095758131191840),(318,136905372377257),(319,508962289404616749),(321,626470505186066960744297521211),(323,11216124835161333678124),(327,113813078073507),(328,9335137999663073337517),(330,864788446912544936),(331,633897842784581568847280406688),(335,71032952069913859178479774),(336,138554572243025),(345,77380587570806935927603380),(349,2695489),(350,8892348563158944071849),(351,8892380082308417642658),(353,15234949269),(355,8781713157805590241443),(362,414375150746861588),(364,9334921800491271078058),(368,14094344355),(369,113262516822174),(370,1071965575784620183),(380,819754096348921913),(383,864791194214801465),(389,1022418282630906004),(392,860287595661549730),(395,1085468677548425385),(413,132506923630758),(429,454899300519288873),(431,70730204092655439100837978),(433,140754199945385),(435,131953610186877),(436,129206710657205),(448,999917878626336921),(451,1139540462862295221),(456,136905372475576),(457,15772377295),(461,1085495067370872990),(465,7600927854263769931926),(468,16175194270),(469,113262651236535),(473,1535779156154605642),(474,13356163251),(475,127557510414505),(477,623993719557086362710129983644),(478,11476992165),(489,423388947071639577),(491,1058467972988494019),(495,66499000649025282945433654),(496,1148554810150625467),(499,15973810371),(501,1085498365369049257),(505,3394453140280896069640),(514,136905372393653),(516,594281948101736400370164080734),(519,1860038329325281306),(526,500948818420381056964006116135963753644080),(528,1153060609002479789),(529,132506923229353),(532,1148548759682474147),(533,1144028117692047546),(539,1135039063197212796),(540,102266125508775),(546,1135006073419399292),(547,1067482319874113739),(548,1153060607459033244),(550,1139547607875887273),(558,8634121185868125921474),(560,842270998262964375),(562,16644472884),(564,16913465468),(566,16107839694),(586,136903359127721),(591,1121525512113897641),(595,71939757254718455763452074),(601,115462010036383),(602,1117014767472672918),(604,1712331),(605,119858982002742),(607,136903694672041),(610,9445818464106941366448),(611,16913219677),(613,14698569890),(616,311994441502471184922318077958),(618,1139516820879220884),(629,139104932602025),(634,810731504199827521),(637,136905372475575),(638,8781713157805590405283),(651,12544650744820008484917),(675,8633760843466002964504),(678,124258908332213),(690,7121289989799294681252),(696,37782916828106973918961705),(697,1062978718233223331),(698,22818037837),(702,16913244378),(704,8560307172580884021410),(716,231459412500572),(717,981884782848499766),(723,55528894308377),(741,132506319184041),(748,10201112600),(750,508965588543283225),(757,231464110096476),(764,138554573144173),(766,186927178022965),(777,1630433364618862634),(780,927847638929727662),(781,16711491737),(786,62129789829221),(790,1062978719843999914),(810,132507057873052),(813,279807698323514006692281360425),(816,138554573168874),(819,869298094726373530),(831,140754603065439),(834,132507192090782),(837,186929057071156),(845,1039945804181657101328972972124),(852,1071984269831102633),(863,1144019870952112191),(867,9150449850652828827709),(875,16644489343),(878,17047683254),(889,1657386792661819433),(891,1711499815500619836),(893,8456454161),(894,3547457),(897,138554573013082),(898,106697001568766023466721371),(908,38387564191826084777762841),(913,864790095777169465),(924,140204713124027),(928,6652887865707239861824176527835169),(932,1135035763588440154),(936,3449189),(937,14794631044877875544068),(938,869297544769233046),(939,202866204311632),(940,22818037765),(942,28253585428),(943,17181958334),(944,12214853732),(946,3121493),(948,131405465313438),(949,864783495015989297),(950,1153060609002922204),(951,14610163604140780027908),(952,14794640053176776130566),(953,126941195970631135958483012),(954,14351918195407746891782),(956,14610172612439680614406),(957,140201558532283),(958,3547417),(961,628945780359091657592909742250),(962,132506722255055),(963,3252503),(964,3547445),(965,17181958331),(968,3449113),(970,25569304668),(971,3383643),(972,3186971),(976,1603365037811785752),(977,130857051906214),(983,3449129),(984,3481897),(990,1148554810352296158),(991,3449141),(995,508958441113821209),(998,3481929),(1000,3383611),(1001,3416379),(1003,3416411),(1004,1261043633348616214),(1011,1148557009375559868),(1012,9445877016945987821659),(1014,864790092891062333),(1018,124258908332215),(1020,3514697),(1022,3187019),(1025,229255154540580),(1027,250083535267877561561594069033),(1030,3449173),(1032,414364154825449492),(1042,3514721),(1043,139654889177143),(1047,9445881516151394648251),(1051,139104396091548),(1052,3416427),(1054,3481963),(1055,3187055),(1057,1728674),(1059,1071985918092099754),(1060,3137905),(1063,129207784562854),(1064,14094360739),(1067,828762948898160788),(1068,180327491084358),(1070,140754602614959),(1071,1080956279747117109),(1072,1116998272918429749),(1073,1062978718837366954),(1074,846779546430947482),(1076,136901480063145),(1077,140204444623032),(1089,89620667891861),(1090,1139516821147672730),(1093,77380144655277889508679840),(1095,140204713058494),(1097,180326886834193),(1100,139104127639708),(1102,8781708649255677542556),(1103,139104932602009),(1104,119858982281306),(1107,23690256476),(1111,34155548897790901409472537),(1113,579387977797812130688010534940),(1116,13020602547),(1118,1891580569146892341),(1119,1135026960448921690),(1123,1144052858447954015),(1125,68726725247044),(1131,1153058408301404313),(1133,11363649248705535975465),(1135,6789217068525479542932),(1139,7527113854721228750996),(1143,8892402629444485013660),(1149,7084410014100092207255),(1153,819747495520706613),(1157,1071984269831102639),(1161,124257364795554),(1163,140204444623070),(1168,17114800321),(1171,127558516859051),(1173,9445881505703886594222),(1177,186929191288886),(1256,16644964464),(1262,4612172466017996152900),(1264,94909827262544455701856282),(1265,14462598659850004201478),(1267,1135043461243666541),(1270,455617249491790398234335314071),(1271,75262753570007664674799768),(1273,109413689254046),(1274,118779765975004035110010884),(1275,14351864145614343290884),(1276,14499483139698522718212),(1283,15772303538),(1284,3481957),(1286,140203705983135),(1288,140202632265903),(1290,1148557009375445199),(1296,1148554810352320734),(1300,132506923385002),(1317,122059885142166),(1318,932356736383549611),(1320,140204713058526),(1324,16912449605),(1328,208915598630972),(1329,1153060608600146101),(1330,71939794188730202729169068),(1332,3383679),(1334,1121523865061073065),(1335,3416405),(1340,2924885),(1342,3514709),(1343,824258248953872534),(1344,140754199847065),(1345,120409812099222),(1346,140754603090110),(1347,16107503721),(1348,2785285),(1349,869299193969549462),(1351,8389533797),(1353,7121298996997744017558),(1355,140754200043689),(1358,1711436584052072507),(1360,140754602934479),(1364,114856808138313647308636219),(1366,1153060608599883932),(1367,628949711471168432664829419701),(1372,3416421),(1374,1724938037890949156),(1375,1153060607593291933),(1380,1153058408301519029),(1381,140754200436952),(1382,100617462030486),(1384,18776927656597554358921924727409786884),(1385,68727060865116),(1393,129206710624437),(1395,140754603090127),(1396,9445872496305608679618),(1397,8670987643621016510623),(1398,16644964457),(1400,8560118013149794607240),(1401,8560158545546440941704),(1402,1387164214124421145),(1403,14093884489946221781051),(1404,3984951619221715329065),(1407,1004406083547447455),(1412,1711436584052072501),(1415,9408839380075791401135),(1419,486445941139210260),(1424,186923151171609),(1425,869299193969524905),(1431,9335124487216131555484),(1432,14315015698961427202052),(1439,209464549163100),(1440,186928251764776),(1441,111225344855152482161532969),(1446,112162871140533),(1447,9297969753449839763493),(1448,138554573168797),(1452,1657386792662171752),(1457,70729171052474814881349786),(1460,130855172759715),(1461,1153058409375244457),(1462,139104060407869),(1465,22817841244),(1468,1585318752055468057),(1473,8855247872040303894580),(1475,454896551471783977),(1476,193521630560348),(1477,1387139475112755225),(1479,94569275646117),(1481,468429892758306852),(1483,140754199945369),(1494,9335137999664885350570),(1495,1116998272919437369),(1497,1071984268488851614),(1503,140203907596481),(1507,3481969),(1508,117572721930475793989894150),(1509,139101912670395),(1512,195720653922405),(1514,1148547113166815407),(1515,186923755470868),(1516,1148554806459539631),(1521,37782289463146641447387161),(1522,109413085233310),(1524,68723839246361),(1527,9372062987717371166783),(1528,468429892758183977),(1530,1153061708514156719),(1535,1148554810352271576),(1536,9371950397727291424942),(1542,131957302050973),(1543,104465886896278),(1547,3121521),(1552,15168397490),(1554,1058450378654703779),(1555,208915598770267),(1559,8670825501939333480623),(1567,136904969674921),(1569,11806208975238779543577),(1576,195719848173609),(1591,864793395117137981),(1592,4683310314941290263280778253763009823467683844),(1593,14020390289414376366172),(1599,1080961229026295973),(1600,1117012562744901725),(1603,140754468831325),(1606,180327491108871),(1610,21103076649220553042591711637287256068),(1613,8375650571313321672852),(1617,855785096552530095),(1619,855785096552530073),(1620,869299193969524889),(1625,999917878626410649),(1629,195719848075300),(1633,16643981381),(1634,2695449),(1636,1769965783800217604),(1637,140754199969945),(1639,140204444229801),(1640,13577312605488242532429),(1641,12101532530699741241369),(1642,1153061708312879279),(1649,9150512907099087233144),(1652,22817841243),(1660,140204712665263),(1663,17181958379),(1670,9445818463006825767088),(1671,1139540462862434485),(1673,1387141124380196893),(1677,106115422937241),(1679,1878035133500973082),(1680,1252030385236402197),(1681,8191300225265311137942),(1682,104465887043753),(1691,10920940896787183771655),(1693,1148549308901286047),(1695,12101532525202183102489),(1697,1558297154224087069),(1701,11806488200064876847129),(1708,292768064599400473),(1712,633898146676441610717519790248),(1713,136903694680233),(1716,96718751334932021290401817),(1720,1116998264529788969),(1721,1896074823731028004),(1725,13134590746069744132137),(1734,131407411396759),(1736,140204444229785),(1738,17114456254),(1740,28253659227),(1746,186923084062745),(1750,1445724206037213237),(1758,2048694218993678615765227875123204),(1763,423388946870214681),(1770,9408974497960619925628),(1773,136903694655657),(1774,14020606465495427686492),(1775,7969853728537095381128),(1777,1139547610493231288),(1783,77380144857966264442167465),(1790,1076488967493869762),(1795,3726535069304460058665),(1803,1661887643107762212),(1824,1080962877890953328),(1827,1080992566315171904),(1830,1441187618913452049),(1846,136904768299161),(1849,113261980008599),(1852,864790095777169472),(1855,136905372475561),(1857,30226023524740091458338844),(1859,1387141674136010777),(1867,1044959372189941918)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2467496 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (q (w 0x10c49680fd02e1 0x245400d892900e6 0x22cc0388909009e 0x134024804b00a6) (w 0x13e035806900ce 0xfca029c38f1c99 0x1c6044808b0abe 0x1ce14d83af0ac9)) (q (w 0x241203cc07900c9 0x6c494804f199e 0x2a3c48e40859262 0x36b4029408f924a) (w 0x2414178833d1212 0x14e00d8929009e 0x1584029886b011d 0x24c400d89290df6))) (q (q (w 0x1c2029c085122a 0x1ba4480890905e2 0x24b43968a8116d6 0x180c49886fb00a6) (w 0x13c482801b1252 0xcc436c890c80a7 0x13c482801b1252 0x331407d407180a6)) (q (w 0x119c2f680c11126 0x12c30d8e831202 0x19c026808b0092 0x2494044806b00d2) (w 0x241400d89290086 0x14cc4804085809e 0x358c48a80850612 0x13c48286031bc6)))) (q (q (q (w 0x21600d892900e2 0xbf444982bb0831 0x243448084670bda 0xf24434861b1d06) (w 0x21448480c71222 0x24940388de3122a 0x22c024804b0086 0x1ac0348067009a)) (q (w 0x6c4948603011a 0x126029804f120a 0x240401f8be91211 0x24a402789050a66) (w 0x24b402987110036 0x15b4010403f8816 0x24241e782f3071e 0xfc25f8a6d121a))) (q (q (w 0x6c49486030116 0x124496804f120a 0x39fc047402180a6 0x6c4948021122a) (w 0x124496804f120a 0xfe11f83808043 0x41c34d880d0bf9 0x28342998aeb098e)) (q (w 0x8fc5f289170146 0x3bc05e83e71086 0x74c2d986930bbe 0x1a4c61f8ccf0bc2) (w 0x25f2024c6030b66 0x131c2fe404b95a6 0x12e0258984809b 0x13e4d580431359))))) (q (q (q (q (w 0x4a4090849b00c9 0x582029c225043a 0x23d2033c3fd15fe 0x8941dd40698036) (w 0xcbc138406b913a 0x21636c88d880e3 0x2a3c4744089897e 0x17d40f6408b91f2)) (q (w 0x23643d784bf11a2 0x158458486d910da 0x2364748033005e 0x1a042d980cf00a9) (w 0x15c43d6800b00ba 0x17fc019802f03da 0x235404688e50a02 0x1cfc47088e904ba))) (q (q (w 0x23a42fa873311fa 0xcc04488d08067 0x22c478873311fa 0x2fa446a403391f2) (w 0x23c439f825d11c2 0x14cc46688f9151e 0x23a2019c8e90066 0x162c02188f102c6)) (q (w 0x226019872d11fa 0x2362042c1970109 0x3e446882fd0152 0x32343fd877d01da) (w 0xbc01888cd0306 0x17b4280873b11c2 0x23c4474808911ca 0x23f404280330086)))) (q (q (q (w 0x1eb2019c0330e5a 0x17d469b81b11006 0x235446b88d105ea 0x65c2998b9711b2) (w 0x2392042c03311d2 0x23b467f82770fd2 0x8b455c88f117a2 0x121446a87f30672)) (q (w 0x23442fa84670b4e 0xcc474802f006a 0xcc54b8085119a 0x119c06080f68113) (w 0x43405488d50196 0x23a4017803106c6 0x22404288cd0066 0x1fec3be80ec8067))) (q (q (w 0x23442fa8467090a 0x233404488e10066 0xc401a88e9010a 0xa5a017c069005e) (w 0xa5c016843b0492 0xf941b84031875e 0x16d42db80e48067 0xebc398811a806b)) (q (w 0x1384253406981de 0x29645c940858c5e 0x2c37a40899372 0x2360108b308117) (w 0x1dba047c02113f1 0x843a940a38042 0xbc0108770817b 0x8401787748197)))))) (q (q (q (q (q (w 0xbc0108778819f 0xbc01089e281a3 0x3de01789f681cb 0x3252002c02f0009) (w 0x332207ec021005e 0x8409e41058042 0xbc0108bc8820f 0xbc0108ad0821b)) (q (w 0xbc0108c708237 0xbc0108dbc8243 0x8401784d0827b 0x5c601089f482af) (w 0x2ce010802f0165 0x61e010802f046d 0xbe017802102f5 0x232010c02102b5))) (q (q (w 0x3dc04640cf819e 0x56e0bb862881ef 0x2d8a03ec07d137d 0x1984266417787ee) (w 0x5dc007417b88da 0x15c03e41778546 0xea4485800e80fb 0xffc0d5418b8f0a)) (q (w 0x48c16f8092834f 0x254c2fd899e8353 0x13e43ab8b588357 0x16cc34a862e8367) (w 0x2640fe81688383 0x10c19380730e76 0x3b469080fa8133 0x196a076c1830626)))) (q (q (q (w 0x26aa07dc5fb0c66 0x266207ac9a701ea 0x21b407a8e7f1612 0x13ac4d780f5901a) (w 0x5a64d380c117ae 0x3d44d7803b009d 0x29bc40f81691332 0x3044d386db17ae)) (q (w 0x26643ae88bc81eb 0x1bc445f41698182 0x9f44d541c7934e 0x71e07a8969038e) (w 0x269c226816d1331 0x71c4d786db009e 0x24fa07ac0f512d2 0x6207ac0f50c36))) (q (q (w 0x26ba0e3c72d0db2 0x269c31886450e0e 0x74626380f4839b 0x2920e9c8a10031) (w 0x74c434849510a2 0x74e3018e6d008a 0x1240e680570c49 0x15744d381d30e5a)) (q (w 0x744027804301ea 0x65c49f40f58db6 0x3d44aa89a70b4e 0x119c38c41cd92d2) (w 0x3d44aa89a703a3 0x2646f141d3927e 0x1b6c02781d31332 0x227c01b404f864e))))) (q (q (q (q (w 0xde00c81cd009e 0xc9c1168051155d 0x131c07a816912d2 0xdc4d78197127e) (w 0xcb41c88702809f 0x112201bc037009e 0xebc0188a63029e 0xc6021873b0672)) (q (w 0xde00c80371141 0x1d541f181c30ccd 0x17d44d3404f865a 0x26ba0a7c0f512aa) (w 0x520b4c04304ba 0x2200ac0370e66 0x2618381b10ada 0x20bc26d85ff1ac1))) (q (q (w 0x1ef4004805517ea 0x26bc01b87330d06 0x544cc89a70086 0x3d44aa816912d2) (w 0x243a485708013 0x5a44b480151332 0x25544d38043135e 0x1aa004c14f01ea)) (q (w 0x2404340158b76 0x21e270819e80d7 0x3820b4c03100d1 0x24fc6f1897b10ba) (w 0xac474382f105ea 0x20d43c481b10e5a 0x25a44aa89a91af6 0xdc03589af02d2)))) (q (q (q (w 0x269c00489ab01ea 0x1c24606844881c3 0x1cb400480e106ee 0x4c401b806b135e) (w 0x213420e40e1806e 0x26ba0b4cd730fc2 0xd7c01b806b031e 0x53c00489ab01c2)) (q (w 0x1ae0ac800981ea 0x9d4076878701a1 0x30c07b40d18082 0x89c1eb40e18176) (w 0x3d624a81fe81db 0x17602e884b16b1 0x1744a6815f12cd 0x3de2f5882080bb))) (q (q (w 0x2ac0b082c70621 0x18c433584730b66 0x2d0c37984811382 0x28245e387cd17a2) (w 0x26e40bf8a59101e 0x3dc2d48587032e 0x271c15081e10bf6 0x7da07bc0ef098e)) (q (w 0x1244dc89c100ae 0x3de4e380f712be 0xa41f080871ba9 0x2704239800d0d26) (w 0x28243e68bd110b2 0x131c4dc817f101e 0x3bc07b89a30e6a 0x1244af400d938e))))))) (q (q (q (q (q (q (w 0x1f345e88cd31382 0x5fc52c880f1412 0x252415080ef098e 0x271c00689b90bda) (w 0xa63998a84801b 0x2b9c2cf851b0471 0x1a2456580291442 0x34043c7330bfe)) (q (w 0x3de1328200801b 0x53e26388c71711 0x5664c2800d104d 0x53a086c10d0119) (w 0x53e4e384c7114e 0x273c21b849f04ed 0x56414d8405001a 0x5cc0a68a9282bf))) (q (q (w 0x30fc076829f0e8a 0x79c211849f0b66 0x17c07a81d70c06 0x111202fc1d90662) (w 0x56402f815f032e 0x131c044405f801a 0x2264dc85f500be 0x26e420285f9162d)) (q (w 0xb2405a815914b2 0x6945a7829b064e 0x26e40f085f50112 0x21a44af408982b2) (w 0x562076c1590112 0x3b40c881970152 0x226044895f02b2 0x5644dc8405029d)))) (q (q (q (w 0x292006c00d00be 0x34222849f054a 0x65c0448159008a 0x35c02b400d82b2) (w 0x4a41b7405f8cd6 0x7641cf804e8113 0x2963d08942809f 0x24dc4b5855f02d9)) (q (w 0x71c1b140d792de 0x2f8c0068d5901ae 0x3402182fd0786 0x3b61e182fd17c6) (w 0x1438482170c25 0x256400c80a30e5a 0x1b6422d84630172 0x14342878a890de6))) (q (q (w 0xdf44068839178e 0x207c411837706f6 0x157c01d88af1042 0x1635180570786) (w 0x25e201dc19b094d 0x3772051c9631612 0x1be40ec8c6f0436 0x260410d80a28173)) (q (w 0x642b6803d0db2 0x1d845b9880d10da 0x2e201ec0190ada 0x15b401e80370f2a) (w 0x27a01ec0190ec2 0x21fc40688251712 0x62051c56d10f6 0x66c31540b986ce))))) (q (q (q (q (w 0x1b0412f84b903be 0x18c473f86810676 0x1cfc2ff86f50116 0x3d42cc886c81eb) (w 0x6401e856d0172 0x6440548197007b 0x2aa402a40b9807a 0x64404585b30fea)) (q (w 0x17f207ac03d0ada 0x45401e81970ada 0x2e407a886d101a 0x15d404640b98032) (w 0x1e743cc80cb0422 0xd5c09c809d023e 0x219c3e8871706aa 0x2d40cc83770dee))) (q (q (w 0x163c2c5856d0a1e 0x9dc0ec80550b22 0x21b4406875910d2 0x162c01b82770116) (w 0x2e443480190ada 0x6cc0414037807a 0x9dc02b8a870016 0x23601e88690ada)) (q (w 0x20c35280b5036d 0xf0420f871b0332 0x1c143a285a913de 0x240288ac90146) (w 0x21a40cb8037011a 0xa6c00c86f10ada 0xde01e80b9064e 0x2fc2028ca690e35)))) (q (q (q (w 0x101401b40838bea 0x65c054408d807a 0x16cc3fa409d892a 0x1a2a051cc730116) (w 0x21b405cc80d0bfa 0xdc27d81910146 0xf40cb808d0ada 0x267c547899a806f)) (q (w 0x2c245c187ec807b 0x912046cc270df2 0x10a442140a38342 0x32e3498a0702c2) (w 0x11ec42182e50a61 0x4560d380f58852 0x8fc0dd81a70d3a 0xed4298411f97b2))) (q (q (w 0x303c69d8843004a 0x1a7c0c481a7001e 0x45439540258d3a 0x45601b8025804a) (w 0x454066c0cd047d 0x2c5ac4115806e 0x15c543805c8273 0x15467f8b970016)) (q (w 0x2a0401b878b01ba 0x2ffa02ec0371b22 0xdc02e85ff0a66 0x305c2f4813880bb) (w 0x255a09cc0570116 0x5365ac86450de6 0xddc318829d02b5 0x298437a8ddd011a)))))) (q (q (q (q (q (w 0x29c088408d8ada 0x96c31484a1044a 0x540d140a78b66 0x42c01f88430026) (w 0x3c0538b51031a 0x2d02009c0ef0072 0x24cc00980550122 0x21b4439880d0dfa)) (q (w 0x377c09c85b3011a 0x1b8436f803d008e 0x242b686f10c06 0x1c7c39a811501de) (w 0x17439980dd0e42 0x11ec4234013806e 0xc4403a80d50336 0x16cc5ea85df0bc2))) (q (q (w 0x2a1c0058234802b 0x22c60b814c8073 0x5402b8a87007a 0x1c7c39a81150ada) (w 0x17439980dd0e42 0x4c7368013006e 0x3bc01c80088027 0x39b43518057006e)) (q (w 0x8fc49380848073 0x1a4c2d9816107ce 0xdc00980ef0072 0x2342c38b3e8073) (w 0xf434985b302c2 0xe430186e10272 0x242b6805d0e6a 0x1a8c009803701de)))) (q (q (q (w 0xe401480dc8073 0x82a009c013006e 0x2a1c01e8055036a 0x66c29784610016) (w 0x1a4c34e871d0ed2 0x178c2c081470cd6 0x21c10f80ef0bbe 0x1bb41a386f1006e)) (q (w 0x2d62014c1150026 0x524437809f178e 0xe60058a870116 0x242b685b300ae) (w 0x1bc4009803701de 0xfc01486e6807f 0xe2014c037010e 0xe602b86f10ada))) (q (q (w 0x4c04380ef0012 0x66c421405d806e 0x1a4c2538a070bc2 0x1bb41a3814700ba) (w 0x4c043803f01de 0x11e423d8037022a 0x33fc01c40298052 0x4c04380ef0012)) (q (w 0x540b0405d806e 0xfc01485df0a36 0xdc3498115010e 0x9e40c185d8802b) (w 0x5340a8813b02ae 0x2f1c41286fd0a1a 0x21bc4388873101a 0xf4025808d10da))))) (q (q (q (q (w 0x1bc410f856d150e 0x72404640298c12 0x54370803d0052 0x3bc00487110d26) (w 0x4540098087007e 0x21c01c805d006e 0xdc00980ef0012 0x46a00ac0371242)) (q (w 0x13b42d886b10302 0x1844256848b099a 0x133c03b813b169a 0x2f1c41e882504da) (w 0x35c25982e311f6 0x14c44378871016a 0x1d64287804d0e56 0x8fc01e808b013e))) (q (q (w 0x75402b86610292 0x1794043802b0d9e 0x15b466783e70bbe 0x3bc00486f10afa) (w 0xdc024800b022a 0x5430183b70026 0x1d4407680a48053 0x24cc2a6886d00aa)) (q (w 0x52401e808b013e 0x242b686f10256 0x2c009811501de 0x14c401a86890092) (w 0x5430183b7047e 0xa434f869d001e 0x119c27a4009806e 0x1bc40a4803d0a1a)))) (q (q (q (w 0x1cd43af40358ada 0x3c2598009006a 0xa4344869d0d3e 0x2c3018013076e) (w 0x2601b80150092 0x9b40498b4d0495 0x22e405a80f30a3e 0x143c19e8ddb0372)) (q (w 0x21c0a4803502f6 0x11e401584ab199e 0x2c022800908f6 0x15b400a86030092) (w 0xdc07786f10afa 0x8fc05640098026 0x1702009cbf515ce 0x326a00ac4670bea))) (q (q (w 0xa62db85b5018a 0x13cc2d281710829 0xfac27281a68057 0xd65288689150a) (w 0x1384315835d0e11 0x3c3478653142a 0x285201bc3fd07f6 0x203449940399a1a)) (q (w 0x26045c4803d9042 0x201c4be403f8086 0x12e0ec89770d7e 0xa044b1803f0976) (w 0x25e40218981129e 0xbc4077804a807f 0x253c140833f12c6 0x26140218981068a)))))))) (q (q (q (q (q (q (q (w 0x12e1a189790012 0x12c4c3859b007d 0xd141a182f1067e 0x1ce401fc009130a) (w 0xaca026c009130a 0x25dc1bc81690c62 0xbc40d885ef009a 0x253c140833f12c6)) (q (w 0x25e40218981068a 0xfc396804b0686 0xfe4be8009130a 0x253c4b189031c0d) (w 0x25c4bb80af04ee 0x1cec4bc897d03b2 0x16a2025c009130a 0x12c25d859b007a))) (q (q (w 0x261c021898109f2 0x332c00489850e5a 0x1afc6ac403d807e 0xb5425d81d912ee) (w 0x25f406084f908ce 0xf449c81830816 0x9c1ef80a0807f 0x157425d8097187e)) (q (w 0x258c19e80f302da 0x25f401e8939007e 0x9e3888009130a 0x261401384eb12f1) (w 0x244c240278012 0x9c4c0803f8086 0x25fc0fb897c804f 0x12404380571302)))) (q (q (q (w 0x261a013c027130e 0x17740e8897f031e 0x24e42d389628097 0x136013894f007a) (w 0x26144bf81330061 0x24e402680090bba 0x2604013894f007a 0x2612018c03f12fa)) (q (w 0x26044be80090096 0x24e40188979007e 0x9e013894f007a 0x222c6f781670751) (w 0x1aa018c2930866 0x5941d1403d81de 0xa6c1d5843101e2 0x193c047403f8642))) (q (q (w 0x1361f286188097 0x3c24b8a4d00f1 0x14e111821d00a6 0x9bc0ba84e9001d) (w 0x1d60a280fe80bb 0x76c112884f016d 0xa6c2d983691086 0x210c112886280ef)) (q (w 0xc8414d82e680f3 0x8fc3488cd4810b 0x1e8a043c737177e 0x2a4c09180e91b1a) (w 0x75c42783ab1646 0x2a84495408d8b66 0x8fa048c73119f2 0xdc39340a199f2))))) (q (q (q (q (w 0x31201bc6830e5e 0x76c46f88431496 0x6a409489f2814b 0x329c1778c0f0202) (w 0x32cc29884790282 0xbba053c0e30546 0x16d413480e71a46 0xa8c3fa8a070b6e)) (q (w 0x2be2dd84fc815b 0x264a05bc0191399 0xe2c06740d580aa 0x46c179841b04f2) (w 0x13e39d804e81db 0x1f1a078c5471281 0x10c035885f0abe 0x3c42c58009001a))) (q (q (w 0x2740cb80d710be 0x13c063806b1c8e 0x24006804300ae 0x281c0ec87390032) (w 0x13e06382a30322 0x1fe040807f02ed 0x13c040c0090019 0x31e36c8026809f)) (q (w 0x62027c019009e 0x71c01340f1818e 0x3dc188837081ff 0x16c22381f28203) (w 0x13a085c5b30446 0x13e004800d0e72 0x446122831312b5 0x1022014c6cf0051)))) (q (q (q (w 0x13e4359876b0c66 0x1fa208aca8716b2 0x46e13b806b19fe 0x29a457b81631335) (w 0x162c2af8b89103a 0x1ac08d872d0032 0x204027805504ee 0x2a402480f08253)) (q (w 0x126094833d01e6 0xd8c07980a901fd 0x3ce04080a9867a 0x162c38d88490229) (w 0x1cb472380190792 0x1ac021804f00aa 0x1c443f44115812e 0x25040fb89428253))) (q (q (w 0x1ac0278055000a 0x47c0138e47012e 0x3cc08a8129016e 0x1b6c024809700d6) (w 0x3fa002c0810086 0x2040028b97032e 0x3441e1802a800b 0x9d405184ef01ca)) (q (w 0x1bf440f8cd302f2 0x204c53787cd0efa 0x267c0278055101e 0xae1228041116e) (w 0x27a020c277012d 0x104035855f0056 0x267c543811112b6 0x20402189b508ce)))))) (q (q (q (q (q (w 0x1406e80a90057 0x26a002c0810086 0x11ec45c8c210076 0x16cc02f83e70bc2) (w 0xee335804300ae 0x9c42b823d0c5d 0x14f436c80b50916 0x207c40687d70a1e)) (q (w 0x162c2af8b891042 0x1b84020806b0032 0x180c015811b0dbe 0x19ac02180570b66) (w 0x1cb404080050076 0x10c02b802b0236 0x204002803b0c06 0x9e0218080800b))) (q (q (w 0x92015c7bf0329 0x1bcc49a4025819a 0xac408884d0182 0xe0c059402b86f2) (w 0x16345e387cd0d66 0x13e440881ad0b12 0x30400887c7101e 0x24f428b89530356)) (q (w 0x15436d80010056 0x143918027009e 0x16405b40018abe 0x43e3866b0b16) (w 0x2400686db0abe 0x9c0cb809d1c82 0x3a45414001800a 0x7fc1c984791d2e)))) (q (q (q (w 0x403580970b66 0x140c88009001a 0xae0a180968003 0x157c40883791cf1) (w 0x304000802b00d6 0x2743918009001a 0x1540028191032e 0x381c49a4001809e)) (q (w 0x1c8c000893d1282 0x1540028197013a 0x3bc05b4001809e 0x24dc06b81d100d6) (w 0x44b3894d12d6 0x9c00286db1c82 0x6078809d032e 0x14027872d01b1))) (q (q (w 0x1604080ef004e 0x1467f872d0101 0x28404840018002 0xae70b8b58800b) (w 0x208201dc9210001 0x162c2af8b890172 0x4cc035889f0212 0x401d80190102)) (q (w 0x2640784027804e 0x4004800d040a 0x4c4034403b804e 0x2400680430076) (w 0x31a004c001004e 0x46c88019032e 0x86443240018012 0x423440098742))))) (q (q (q (q (w 0x18a40298626801b 0x9e0fa80888033 0xbfc4c1817d1341 0x12f4532403b8002) (w 0x298c00380418e4e 0xdc34184210e12 0x2eb2021c6530e5e 0xe459785b915d2)) (q (w 0x5541dc82470482 0x194c01b868301de 0x10e397876d0086 0x10c1d880410395) (w 0x1cbc329876d0fce 0x268201bc683006e 0x106000801b010e 0x10e11f8721185d))) (q (q (w 0x16cc3c2810b1765 0x3bc50680130d76 0x1e1400740498d06 0x28a2027c5b30216) (w 0x1aec223833b0872 0x3bc32b804919fe 0x32043ca8a9c8093 0x6c4e589b71326)) (q (w 0x401b804101de 0x67415f80aa806f 0x283411f8be5009e 0x3bc01b80af00b6) (w 0x35201bc0490d06 0xddc363837f00ee 0x401b86dd0816 0x1040e286f88083)))) (q (q (q (w 0x44e580010ada 0x12600086068083 0x251a027c001136d 0x44b840538002) (w 0x15e000853480ab 0x271202cc0011395 0x44c1405b8002 0x1a600089be80bf)) (q (w 0x2682040c0010e8d 0x445d40898002 0x25e000895c8123 0x35c204cc0010695) (w 0x4232409b8002 0x27e00089e0813b 0x1b72050c00110c1 0x436b40a38002))) (q (q (w 0x2ae0008bee8153 0x279a059c00119c5 0x44e840b98002 0x3460008266818f) (w 0x2bb206bc0011985 0x401040d98002 0x37600084b48043 0x2eba03dc00100f5)) (q (w 0x39c17740018002 0x1b3c2db81dd0b6a 0x1aa4367831681df 0x156c03540f18c02) (w 0x1e8c02e853081e7 0xbb4367812308f2 0x1c442181d70006 0xea4078405d81c6))))))) (q (q (q (q (q (q (w 0x3fe17c804e80e3 0x172084c01b0121 0x16cc427405d865e 0x4462da87a28217) (w 0x4f208ac06311cd 0x7c07040238046 0x32e06680ca803f 0xe2070c63b13b9)) (q (w 0xcd401840398e5e 0x46e35d814a8063 0x1aa08fc50100d5 0x127403541298996) (w 0x4c6252806a8257 0x1aa099c59300d5 0x165c03541398946 0x5062bc806a827b))) (q (q (w 0x1aa0a1c54900d5 0x4b403541458a9e 0x49e093806a825b 0x1aa0a3c57b00d5) (w 0x1554035412f825e 0x52e2a9806a8293 0x15fa035c55900d5 0x1cbc01a414d8a6e)) (q (w 0x660578018806b 0x982018c6010061 0x1ba0a7c0b104d6 0x3092037c5b703b6) (w 0x1e642180790ef6 0x32e04e829b0195 0x3a005c00b0019 0x36543958a110452)))) (q (q (q (w 0xc0144155819a 0x16d414d832501b6 0x32c00540038b6e 0x16c319804e8017) (w 0x223c00d802980d2 0xa5206dc00b0196 0xd43978039005a 0xfbc0d383ff0052)) (q (w 0x2c06d801b0c62 0x3d2005c09d0196 0xb60d3869d019a 0x80c27688a70b51) (w 0xf42af872f047e 0x1cbc31887270e4a 0xa4344872f0cfe 0x46407240358172))) (q (q (w 0x33a01cc543011e 0x182c2a08119022e 0xe2065c6770cf2 0x19e430580cb0ac6) (w 0xe63eb858b0cee 0x28404d80f1012d 0x5da050c05505e2 0x3bc2da8133025e)) (q (w 0x2b63fa80ad0b6e 0x16d400180e701b9 0x47c36982e10197 0x50438340cd8b0e) (w 0x472067c73d0506 0x16fc68940db8e7a 0x30c40687bf0a26 0x6c403d809681e3))))) (q (q (q (q (w 0x20c04b407b834a 0x46602980f580ba 0x4763e18a7d1642 0x25a0acc0510f75) (w 0x236c0adc05300ba 0x24a0afc0891ab2 0x48c17581db1086 0x2d400f80e3087a)) (q (w 0x3a1c15b82f100a6 0x5640af807b0562 0x17d42e2401f816e 0x2ec3e78023063e) (w 0xac474382b7017a 0x57c205807b1a26 0x27c3ea87510f7e 0xd34048801f021e))) (q (q (w 0xa4c0b7401f859e 0x2bd45c5809705e2 0x157408e80f500a6 0x22439e807b0e1a) (w 0x18c400f837706f2 0x1834051863f0c7a 0xc340f4401f842e 0x16f404b81cf050e)) (q (w 0x144406787a50f72 0x1ec453e855f020a 0x3a1c3e087c3023a 0x24431880530182) (w 0x224167863f0c66 0x321c07a40238792 0x28c318807b0046 0x1cf41a78217042a)))) (q (q (q (w 0x2dc00f83c90112 0x1c1c0a081ca803f 0x2ee39e80238e12 0x33e1e480bd8112) (w 0x157c07888191a85 0x36940c383b281e3 0x157c07a805301e2 0x18c41ed83dd019e)) (q (w 0x1442078c63f0122 0x47602980c101ae 0x1ec02e8cbb012d 0x1eec03dc15f023a) (w 0x2dc028882b1012 0x56605180b701e2 0x1c3404b855d0105 0xde4044873d01b6))) (q (q (w 0x1eec3e8835506ee 0x157407a41618cd6 0x2bd41bb80530e1a 0x32ea0b1c7d106aa) (w 0x25c0d881631056 0x5840af873d01b6 0x564335863101e2 0x7e05180b7003e)) (q (w 0xc8454589ed0109 0xf2469282610112 0x220a042c29b0782 0x18c0df8b8f0162) (w 0xc43868153029a 0xebc03984d50046 0x300405240318e7a 0x9840a780b101c6)))))) (q (q (q (q (q (w 0x3a052c29b064a 0x14206dc13d0266 0x2de440f881d0072 0x2d409a40398abe) (w 0x1c6c306850f06b2 0x207440687d314d2 0x1465bc8821103e 0x24c3ef810f1a3d)) (q (w 0x1c3c1bb82c11ad2 0x77417580510aba 0x16d407380dd01b6 0xe408f86d305c2) (w 0x25c05280530626 0xa6c1a680910c62 0xe604480b7010a 0x6bc1cd811101cd))) (q (q (w 0x18040eb842b01d2 0xe4028cd25159a 0x28c00f80550062 0x2e40148035069a) (w 0x18c4034863d0c7e 0x28c14d80cc803f 0x3ca01cc0b70b16 0xd6430b810f0916)) (q (w 0xa4405088108127 0x1942548dfd09b2 0x3cc0108141087a 0x27c08781130292) (w 0x23c09b80c30706 0x85410b80e5020a 0x47c1a680690122 0xe0c086402180aa)))) (q (q (q (w 0x20ec01083550126 0x47c03480910faa 0x1ec051402180aa 0x843a8880d0f7e) (w 0x163c01c8055019e 0x7c2c3858b0b22 0x2e431f863d0c62 0x1a401a80b70052)) (q (w 0x37406987d8803f 0x314404b402180a6 0x1ee3a880a300ba 0x304184816b1715) (w 0x1efc03d8053017a 0x28a03dc631101a 0x7e4010408f81ea 0x14c5bc85871642))) (q (q (w 0xfd40564093811e 0x28c08f80a701b6 0x77404c82e6813f 0x26615185cb07ea) (w 0x27c0298b6d1885 0x2ec04480930aba 0x15403d87e11042 0x7c06a80350c62)) (q (w 0x1ee014811f0172 0x31416180db01b9 0x19409781150012 0x1b4c0a381410b6a) (w 0x47c1c3829d05c2 0x2b405d80aa8013 0x2403d83c1023e 0x35401a80290c62))))) (q (q (q (q (w 0xba004c0b9003e 0x2214044871b07a2 0x28c305848f021e 0x1e5c40f853d0a7e) (w 0x33a44048a6f14d2 0x162c06a863f0122 0xd4004855f016e 0x2605c801f00d2)) (q (w 0x202200fc14100c9 0x51c00f4029881e 0x26004804e803f 0x3cc0a484bd08b9) (w 0xb60168154805f 0x34fa01ac0870145 0x39cc174407b8bea 0xa428640879946))) (q (q (w 0x1aa014c569022e 0x4ac0a54093824e 0x29e09c86268143 0x162056c13100d5) (w 0x4002805b151e 0x2e6051801b01fe 0x605c80350001 0x2e6313812b00c9)) (q (w 0x29e2d98695014d 0x2ee09885b90c4d 0x49c05d88ef025d 0xb614d802c8177) (w 0x1a1205ec28f0381 0x1ac05dc0bb025a 0x11f42e0406b8256 0xc240ad40c188fe)))) (q (q (q (w 0x8fc14584c4818b 0x2944344860102ba 0x226405c40cd8e5e 0x1de1d280768173) (w 0x2b636880ad0245 0x2fc42182250f05 0xa741d280770a9a 0xd6c04b40778b66)) (q (w 0x2fe06a805506f2 0x226405c80631a1d 0x16c0fb804e80c7 0x6c05cc06900fa) (w 0x1c55640cf812a 0x1e53181470282 0x51c0a08bcb1559 0x2b3402440e5824a))) (q (q (w 0x76c5b485e10a4a 0x17c57185b31086 0x6c04a866b0db2 0x1efc09040e9819e) (w 0x20407280d502be 0x16c0448091019e 0x371c08c40f18036 0x17c07880f38abe)) (q (w 0x6c04480950db2 0x16c04a86730e2a 0x6c02a87130036 0x26c06240f1812a) (w 0x3c402a80890002 0x31600d804f01d2 0x22457b807701a9 0x20406780070b16))))))))) (q (q (q (q (q (q (w 0x21ea03bc01b012a 0x20400380771b32 0x31400d804f019e 0x14c02e80be800f) (w 0x39402a80d51ab2 0x35203bc58b0152 0x33c04083c901ca 0x6c04a858b0112)) (q (w 0x224040809500ee 0x1c067801b009e 0x35407980e480ef 0x1dc38d8af70156) (w 0x13c0448081012a 0x1c02a80cf018a 0x57c05140778036 0x22404a80d50792))) (q (q (w 0x33c04080e500aa 0x1efc00d8007009e 0x13c674807710f6 0x1dc43d880d0036) (w 0x1de0a080a0800f 0xb8414d80cb0da5 0x1b4c07780da8103 0x25608f829b0102)) (q (w 0x28602e8015012d 0x20cc23987f91a7d 0x15c00a85f50a5a 0x14c53f809701ae) (w 0x16d400182e301ce 0xb843698133027a 0x13c04080950536 0x28408e4057823e)))) (q (q (q (w 0x2060278ab914de 0x35405980ef0131 0x846a5813301b6 0x15408f808900a6) (w 0x25c57c80d48043 0x1f7c010805d013e 0x15c02a80810f1e 0x2405b80890152)) (q (w 0x8600d804f000e 0x157c04480d707a5 0x2940ed891280af 0x14c001805d0162) (w 0x15e05b858b00ae 0x2066e3808f00a5 0x224051805700aa 0x157c05b858b009e))) (q (q (w 0x24a010c01b0042 0x3c0328139028e 0xdcc09483f7043a 0xa8c5e581a306de) (w 0x15cc094406584c6 0x1940a0812b00d6 0x18a032c6530176 0x343c03080770d9a)) (q (w 0x2b8c31381450286 0x28c32986810b66 0x25a030c0070042 0x1ae2118063970e) (w 0x1de04d8423012d 0x19406a837900d5 0x28c030805500ee 0x1c00d8089009e))))) (q (q (q (q (w 0x15c05140078042 0x202010c0070036 0x15405b858b0abe 0x8400d8089009e) (w 0x1d40d14007800e 0x281c08588430326 0x1e2010c29d074a 0x3c50380211132)) (q (w 0x3ac0f18043161e 0x3e1d2829d00ce 0x866748a7917a1 0x1c01e804f00b6) (w 0x25a021c01b00d2 0x2402180cd027e 0x6c0278007007a 0x191c24587728087))) (q (q (w 0x16c4239801d033e 0x1f3440f88590912 0x9fc4078a6f101a 0x35c06c8ce909f2) (w 0x16c01e855f009e 0x211a00ec1e1006e 0x1784369847b01ee 0x1242d982090bbe)) (q (w 0xdc0078693003a 0x6c00380890086 0x4e3978012801f 0x3e003802d001d) (w 0xf40278a6f19d1 0x860108068803b 0x20c27c827f0e81 0xb604880ed08ce)))) (q (q (q (w 0x334435a825702ad 0x182401684f70c8e 0x4ec02787110042 0x16c01e855f02a2) (w 0xe34408402180be 0x344010402d8186 0xf42af8089005a 0x207c425802500b6)) (q (w 0x7600e87df0fe6 0x354066837900c5 0x224007809d0026 0x74003801b009e) (w 0x1c00d800f013a 0x4c01280008027 0x932000c007001e 0xf8c16c400780de))) (q (q (w 0x2f4126400f8002 0x4e2d983bd0c5a 0xeac01f8ca318fd 0x76190829b0026) (w 0x4e00983ab01bd 0x72010c3ab010d 0x76190829b0026 0x96000808d0145)) (q (w 0xb600d85a700a5 0x32a405a81030159 0x47c53e81bd0a22 0x32ec2ae855f1066) (w 0x35c02480470106 0xb419580e31a36 0x13c0d880010b66 0x154051801b012e)))))) (q (q (q (q (q (w 0x2e4012c0250036 0x2bc2016c01b016e 0xde194805d008a 0x197c41b801f157d) (w 0x14000401f8046 0x2406c802a8047 0x1cc046807d034a 0x8c01680a3016e)) (q (w 0x6c027800100b6 0xd430080368057 0xae01580010526 0x7e000873d003d) (w 0xac018811b000d 0x419080730536 0xc34008801e800f 0x15401580970362))) (q (q (w 0x6c029804f0036 0x3d42af801e8023 0xd4008801b00aa 0x1c00d804f0002) (w 0x3ea003c001006a 0x2dc012806900fa 0x1c02d802b012e 0x1400d804f00aa)) (q (w 0x8c01c40058002 0x1c6a008c01b000a 0x2dc004807d157a 0x8c0518073034a) (w 0x6c02780050002 0x74003802b150e 0x2dc04283af0022 0x1cc1de800f01aa)))) (q (q (q (w 0x28c14d802b0002 0x6c00380050046 0xa4c3008af28003 0x1b2426d8724800b) (w 0x1a2439b8293098a 0xfb411840078c02 0x1402281d700e2 0x17d45c9400f8652)) (q (w 0x15400780970362 0x28c00080590ada 0x3e00d80d7009e 0x3c0418007012d) (w 0x1642b68055009e 0x1432003c0010036 0x2c24436880d01ae 0x22402c80550ada))) (q (q (w 0x1e00380010036 0x13c0038a8f00b5 0x1e000801b00b2 0x32007c6510095) (w 0x4020400d8002 0x2f9402680268003 0x4042f3810b0222 0xba008c5b30cce)) (q (w 0x5e096807f002e 0x4600882230065 0x8200ec2af000d 0x1c190829b014e) (w 0x1c14d8020803f 0x8e02880068043 0x1a012c399000d 0xa6c0034027859a))))) (q (q (q (q (w 0xb606480068057 0x1a017c3ad000d 0xc2c00340318642 0x2e00e800a8067) (w 0x42001c003000d 0x16cc0128019015e 0xb40178026800f 0x1a400f86550026)) (q (w 0xaf404b85f501c2 0xc4015804f0006 0xe006801b01ae 0x1a400f86311195) (w 0x1404b85f501c2 0x15b406b8003008a 0x28c00d800d009e 0x2840514003807a))) (q (q (w 0x21b43a88009009e 0x401e856d0116 0x3400d80030112 0xcc00b818a800b) (w 0x694178803b0046 0x25c05a80f90bd2 0x2f5c06080e10b8e 0x37406980d7002a)) (q (w 0x60c5bc85b10b0e 0x209408f800500a6 0x21c43a8880d0f22 0x1a4004808b10da) (w 0x22402780010ada 0x3400d803d0006 0x614221807a8007 0x16ac3cf806d0926)))) (q (q (q (w 0x1ff441f871b0a7a 0x1f3440f800f01fa 0xa40838a690f2e 0x20244078a6f101a) (w 0x133c06a8ce90b16 0x159c3518021000e 0x18c4018840b0006 0x13c32786510c76)) (q (w 0x25c00580b70d02 0x42400480d70846 0x13a002c01b001a 0x6c406800319d2) (w 0xc2b386f510da 0x22002c00d000a 0x6c00280890002 0x309c3b28ce8800b))) (q (q (w 0xc0028007801a 0x1601a801b009e 0x40048007009d 0x6c00180050112) (w 0x2a3c0274001818e 0x680010036 0x0 0x0)) (w 0x0 0x0 0x0 0x0)))))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H2_R1_H1_R1_H3_R1_H3_R1_H2_R1_H2_R1.H2 := by
  intro z inj adj a b c d e len hb hc hd sh he
  have ord : Good z := ⟨inj,adj⟩
  have witness := physicalSet len ord sh hb hc hd he
  have cut := (bridgeSet z a b c d e len ord sh hb hc hd he).2
  have m := witness.model cut
  let f := assign z
  dsimp only
  have Z1 := (m.pinC 0 0 (by decide))
  have Z2 := (m.pinC 0 1 (by decide))
  have Z5 := (m.upC 0 0 [1, 8] (by decide))
  have Z6 := (m.upC 0 0 [1, 16] (by decide))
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z258 := (m.upC 5 0 [1, 13] (by decide))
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
  have Z402 := (m.upC 8 1 [9, 0, 24] (by decide))
  have Z403 := (m.upC 8 1 [9, 0, 40] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z408 := (m.upC 8 1 [10, 0, 24] (by decide))
  have Z409 := (m.upC 8 1 [10, 0, 40] (by decide))
  have Z411 := (m.upC 8 1 [12, 0, 24] (by decide))
  have Z412 := (m.upC 8 1 [12, 0, 40] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z471 := (m.lowC 9 1 [8, 11, 1, 25, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z473 := (m.lowC 9 1 [11, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z498 := (m.lowC 10 0 [11, 8, 2, 26, 42] (by decide))
  have Z500 := (m.lowC 10 0 [8, 14, 2, 26, 42] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z504 := (m.upC 10 1 [11, 8, 42] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z507 := (m.upC 10 1 [11, 14, 42] (by decide))
  have Z510 := (m.upC 10 1 [11, 26, 42] (by decide))
  have Z513 := (m.upC 10 1 [8, 14, 42] (by decide))
  have Z516 := (m.upC 10 1 [8, 26, 42] (by decide))
  have Z519 := (m.upC 10 1 [14, 26, 42] (by decide))
  have Z521 := (m.lowC 10 1 [11, 8, 14, 2, 26] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z533 := (m.upC 11 0 [10, 15, 27] (by decide))
  have Z544 := (m.upC 11 0 [15, 3, 27] (by decide))
  have Z549 := (m.lowC 11 0 [10, 9, 15, 3, 43] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z563 := (m.upC 11 1 [10, 27, 43] (by decide))
  have Z569 := (m.upC 11 1 [9, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z578 := (m.lowC 11 1 [10, 15, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z580 := (m.sepC 12 (by decide))
  have Z584 := (m.upC 12 0 [13, 14, 44] (by decide))
  have Z586 := (m.upC 12 0 [13, 8, 28] (by decide))
  have Z587 := (m.upC 12 0 [13, 8, 44] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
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
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z688 := (m.upC 14 0 [15, 12, 6] (by decide))
  have Z691 := (m.upC 14 0 [15, 10, 6] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z697 := (m.upC 14 0 [12, 10, 6] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z771 := (m.upC 15 1 [14, 11, 31] (by decide))
  have Z777 := (m.upC 15 1 [13, 11, 31] (by decide))
  have Z787 := (m.lowC 15 1 [14, 13, 11, 7, 47] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z826 := (m.upC 16 1 [17, 24, 0] (by decide))
  have Z828 := (m.upC 16 1 [17, 0, 48] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z832 := (m.upC 16 1 [18, 24, 0] (by decide))
  have Z835 := (m.upC 16 1 [20, 24, 0] (by decide))
  have Z837 := (m.upC 16 1 [20, 0, 48] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z849 := (m.upC 17 0 [16, 19, 49] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z868 := (m.lowC 17 0 [16, 19, 21, 1, 49] (by decide))
  have Z872 := (m.upC 17 1 [16, 19, 21] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z876 := (m.upC 17 1 [16, 21, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z897 := (m.lowC 17 1 [19, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z922 := (m.lowC 18 0 [19, 16, 26, 2, 50] (by decide))
  have Z923 := (m.lowC 18 0 [19, 22, 26, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z937 := (m.upC 18 1 [16, 22, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z960 := (m.upC 19 0 [18, 27, 51] (by decide))
  have Z963 := (m.upC 19 0 [17, 23, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z982 := (m.upC 19 1 [18, 23, 27] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z986 := (m.upC 19 1 [18, 27, 51] (by decide))
  have Z987 := (m.upC 19 1 [18, 3, 51] (by decide))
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
  have Z1006 := (m.upC 20 0 [21, 22, 28] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1032 := (m.upC 20 1 [21, 22, 28] (by decide))
  have Z1035 := (m.upC 20 1 [21, 16, 28] (by decide))
  have Z1039 := (m.upC 20 1 [21, 28, 52] (by decide))
  have Z1041 := (m.upC 20 1 [22, 16, 28] (by decide))
  have Z1043 := (m.upC 20 1 [22, 16, 52] (by decide))
  have Z1045 := (m.upC 20 1 [22, 28, 52] (by decide))
  have Z1048 := (m.upC 20 1 [16, 28, 52] (by decide))
  have Z1051 := (m.lowC 20 1 [21, 22, 16, 28, 4] (by decide))
  have Z1053 := (m.lowC 20 1 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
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
  have Z1110 := (m.sepC 22 (by decide))
  have Z1113 := (m.upC 22 0 [23, 20, 6] (by decide))
  have Z1116 := (m.upC 22 0 [23, 18, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1127 := (m.upC 22 0 [18, 30, 6] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1176 := (m.upC 23 0 [21, 19, 55] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1194 := (m.upC 23 1 [22, 19, 31] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1198 := (m.upC 23 1 [22, 31, 55] (by decide))
  have Z1200 := (m.upC 23 1 [21, 19, 31] (by decide))
  have Z1204 := (m.upC 23 1 [21, 31, 55] (by decide))
  have Z1207 := (m.upC 23 1 [19, 31, 55] (by decide))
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
  have Z1263 := (m.lowC 24 1 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1294 := (m.lowC 25 0 [24, 29, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1296 := (m.upC 25 1 [24, 27, 29] (by decide))
  have Z1301 := (m.upC 25 1 [24, 29, 9] (by decide))
  have Z1303 := (m.upC 25 1 [24, 17, 9] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1316 := (m.lowC 25 1 [24, 27, 29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1332 := (m.upC 26 0 [27, 10, 58] (by decide))
  have Z1339 := (m.upC 26 0 [30, 18, 10] (by decide))
  have Z1342 := (m.upC 26 0 [18, 10, 58] (by decide))
  have Z1343 := (m.lowC 26 0 [27, 24, 30, 18, 10] (by decide))
  have Z1349 := (m.upC 26 1 [27, 24, 30] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1356 := (m.upC 26 1 [27, 18, 10] (by decide))
  have Z1360 := (m.upC 26 1 [24, 30, 10] (by decide))
  have Z1362 := (m.upC 26 1 [24, 18, 10] (by decide))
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
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1395 := (m.upC 27 0 [19, 11, 59] (by decide))
  have Z1398 := (m.lowC 27 0 [26, 25, 31, 11, 59] (by decide))
  have Z1399 := (m.lowC 27 0 [26, 25, 19, 11, 59] (by decide))
  have Z1400 := (m.lowC 27 0 [26, 31, 19, 11, 59] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1410 := (m.upC 27 1 [26, 19, 59] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
  have Z1412 := (m.upC 27 1 [25, 31, 19] (by decide))
  have Z1413 := (m.upC 27 1 [25, 31, 11] (by decide))
  have Z1414 := (m.upC 27 1 [25, 31, 59] (by decide))
  have Z1415 := (m.upC 27 1 [25, 19, 11] (by decide))
  have Z1416 := (m.upC 27 1 [25, 19, 59] (by decide))
  have Z1417 := (m.upC 27 1 [25, 11, 59] (by decide))
  have Z1419 := (m.upC 27 1 [31, 19, 59] (by decide))
  have Z1420 := (m.upC 27 1 [31, 11, 59] (by decide))
  have Z1421 := (m.upC 27 1 [19, 11, 59] (by decide))
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1449 := (m.lowC 28 0 [29, 30, 24, 20, 12] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1455 := (m.upC 28 1 [29, 30, 24] (by decide))
  have Z1456 := (m.upC 28 1 [29, 30, 20] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1460 := (m.upC 28 1 [29, 24, 12] (by decide))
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
  have Z1532 := (m.lowC 29 1 [28, 25, 21, 13, 61] (by decide))
  have Z1533 := (m.lowC 29 1 [31, 25, 21, 13, 61] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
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
  have Z1559 := (m.lowC 30 0 [31, 26, 22, 14, 62] (by decide))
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
  have Z1604 := (m.upC 31 0 [27, 23, 15] (by decide))
  have Z1608 := (m.lowC 31 0 [30, 29, 27, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1611 := (m.lowC 31 0 [30, 29, 23, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1622 := (m.upC 31 1 [30, 23, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
  have Z1626 := (m.upC 31 1 [29, 27, 63] (by decide))
  have Z1629 := (m.upC 31 1 [29, 15, 63] (by decide))
  have Z1633 := (m.upC 31 1 [23, 15, 63] (by decide))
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
  have Z1694 := (m.upC 33 0 [32, 35, 37] (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1696 := (m.upC 33 0 [32, 35, 49] (by decide))
  have Z1698 := (m.upC 33 0 [32, 37, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1704 := (m.upC 33 0 [35, 37, 41] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1772 := (m.lowC 34 0 [32, 38, 42, 50, 2] (by decide))
  have Z1784 := (m.upC 34 1 [32, 38, 50] (by decide))
  have Z1786 := (m.upC 34 1 [32, 42, 50] (by decide))
  have Z1789 := (m.upC 34 1 [38, 42, 50] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1818 := (m.upC 35 0 [39, 51, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1821 := (m.lowC 35 0 [34, 33, 39, 43, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1971 := (m.upC 38 0 [36, 34, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1988 := (m.upC 38 1 [39, 36, 6] (by decide))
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
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2062 := (m.lowC 39 1 [38, 35, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2102 := (m.upC 40 1 [42, 44, 56] (by decide))
  have Z2104 := (m.upC 40 1 [42, 32, 56] (by decide))
  have Z2106 := (m.upC 40 1 [42, 56, 8] (by decide))
  have Z2107 := (m.upC 40 1 [44, 32, 56] (by decide))
  have Z2109 := (m.upC 40 1 [44, 56, 8] (by decide))
  have Z2135 := (m.upC 41 0 [45, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2170 := (m.sepC 42 (by decide))
  have Z2197 := (m.upC 42 1 [43, 40, 46] (by decide))
  have Z2198 := (m.upC 42 1 [43, 40, 34] (by decide))
  have Z2201 := (m.upC 42 1 [43, 46, 34] (by decide))
  have Z2203 := (m.upC 42 1 [43, 46, 10] (by decide))
  have Z2205 := (m.upC 42 1 [43, 34, 10] (by decide))
  have Z2207 := (m.upC 42 1 [40, 46, 34] (by decide))
  have Z2209 := (m.upC 42 1 [40, 46, 10] (by decide))
  have Z2211 := (m.upC 42 1 [40, 34, 10] (by decide))
  have Z2214 := (m.upC 42 1 [46, 34, 10] (by decide))
  have Z2217 := (m.lowC 42 1 [43, 40, 46, 34, 58] (by decide))
  have Z2219 := (m.lowC 42 1 [43, 40, 46, 58, 10] (by decide))
  have Z2220 := (m.lowC 42 1 [43, 40, 34, 58, 10] (by decide))
  have Z2221 := (m.lowC 42 1 [43, 46, 34, 58, 10] (by decide))
  have Z2222 := (m.lowC 42 1 [40, 46, 34, 58, 10] (by decide))
  have Z2234 := (m.upC 43 0 [41, 47, 35] (by decide))
  have Z2259 := (m.upC 43 1 [42, 59, 11] (by decide))
  have Z2275 := (m.lowC 43 1 [41, 47, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2280 := (m.upC 44 0 [45, 46, 12] (by decide))
  have Z2285 := (m.upC 44 0 [45, 36, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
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
  have Z2363 := (m.upC 45 1 [44, 37, 61] (by decide))
  have Z2365 := (m.upC 45 1 [44, 61, 13] (by decide))
  have Z2376 := (m.lowC 45 1 [44, 47, 41, 37, 61] (by decide))
  have Z2377 := (m.lowC 45 1 [44, 47, 41, 37, 13] (by decide))
  have Z2378 := (m.lowC 45 1 [44, 47, 41, 61, 13] (by decide))
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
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
  have Z2422 := (m.upC 46 1 [44, 38, 62] (by decide))
  have Z2424 := (m.upC 46 1 [44, 62, 14] (by decide))
  have Z2425 := (m.upC 46 1 [42, 38, 62] (by decide))
  have Z2427 := (m.upC 46 1 [42, 62, 14] (by decide))
  have Z2432 := (m.lowC 46 1 [47, 44, 38, 62, 14] (by decide))
  have Z2437 := (m.upC 47 0 [46, 45, 39] (by decide))
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2450 := (m.upC 47 0 [45, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2525 := (m.upC 48 1 [50, 52, 56] (by decide))
  have Z2528 := (m.upC 48 1 [50, 56, 32] (by decide))
  have Z2529 := (m.upC 48 1 [50, 56, 16] (by decide))
  have Z2531 := (m.upC 48 1 [52, 56, 32] (by decide))
  have Z2532 := (m.upC 48 1 [52, 56, 16] (by decide))
  have Z2553 := (m.upC 49 0 [51, 53, 33] (by decide))
  have Z2560 := (m.upC 49 0 [53, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2566 := (m.lowC 49 0 [48, 53, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2621 := (m.upC 50 1 [51, 48, 54] (by decide))
  have Z2623 := (m.upC 50 1 [51, 48, 34] (by decide))
  have Z2624 := (m.upC 50 1 [51, 48, 18] (by decide))
  have Z2626 := (m.upC 50 1 [51, 54, 34] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2630 := (m.upC 50 1 [51, 34, 18] (by decide))
  have Z2632 := (m.upC 50 1 [48, 54, 34] (by decide))
  have Z2633 := (m.upC 50 1 [48, 54, 18] (by decide))
  have Z2636 := (m.upC 50 1 [48, 34, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2645 := (m.lowC 50 1 [51, 54, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2647 := (m.sepC 51 (by decide))
  have Z2658 := (m.upC 51 0 [49, 55, 59] (by decide))
  have Z2659 := (m.upC 51 0 [49, 55, 35] (by decide))
  have Z2660 := (m.upC 51 0 [49, 55, 19] (by decide))
  have Z2661 := (m.upC 51 0 [49, 59, 35] (by decide))
  have Z2662 := (m.upC 51 0 [49, 59, 19] (by decide))
  have Z2663 := (m.upC 51 0 [49, 35, 19] (by decide))
  have Z2664 := (m.upC 51 0 [55, 59, 35] (by decide))
  have Z2665 := (m.upC 51 0 [55, 59, 19] (by decide))
  have Z2666 := (m.upC 51 0 [55, 35, 19] (by decide))
  have Z2667 := (m.upC 51 0 [59, 35, 19] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2699 := (m.lowC 51 1 [49, 55, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2716 := (m.upC 52 0 [54, 36, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2724 := (m.lowC 52 0 [53, 54, 60, 36, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2727 := (m.upC 52 1 [53, 54, 48] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2730 := (m.upC 52 1 [53, 54, 20] (by decide))
  have Z2732 := (m.upC 52 1 [53, 48, 36] (by decide))
  have Z2733 := (m.upC 52 1 [53, 48, 20] (by decide))
  have Z2739 := (m.upC 52 1 [54, 48, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
  have Z2756 := (m.upC 53 0 [52, 55, 37] (by decide))
  have Z2757 := (m.upC 53 0 [52, 55, 21] (by decide))
  have Z2758 := (m.upC 53 0 [52, 49, 61] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2761 := (m.upC 53 0 [52, 61, 37] (by decide))
  have Z2762 := (m.upC 53 0 [52, 61, 21] (by decide))
  have Z2764 := (m.upC 53 0 [55, 49, 61] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2767 := (m.upC 53 0 [55, 61, 37] (by decide))
  have Z2768 := (m.upC 53 0 [55, 61, 21] (by decide))
  have Z2770 := (m.upC 53 0 [49, 61, 37] (by decide))
  have Z2771 := (m.upC 53 0 [49, 61, 21] (by decide))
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
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2831 := (m.lowC 54 0 [55, 50, 62, 38, 22] (by decide))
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
  have Z2856 := (m.lowC 54 1 [55, 52, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2903 := (m.upC 55 1 [51, 63, 23] (by decide))
  have Z2906 := (m.lowC 55 1 [54, 53, 51, 63, 39] (by decide))
  have Z2907 := (m.lowC 55 1 [54, 53, 51, 63, 23] (by decide))
  have Z2908 := (m.lowC 55 1 [54, 53, 51, 39, 23] (by decide))
  have Z2909 := (m.lowC 55 1 [54, 53, 63, 39, 23] (by decide))
  have Z2910 := (m.lowC 55 1 [54, 51, 63, 39, 23] (by decide))
  have Z2911 := (m.lowC 55 1 [53, 51, 63, 39, 23] (by decide))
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
  have Z3052 := (m.sepC 59 (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3095 := (m.upC 59 1 [63, 51, 43] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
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
  have Z3182 := (m.lowC 61 0 [60, 63, 53, 45, 29] (by decide))
  have Z3183 := (m.lowC 61 0 [60, 57, 53, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3205 := (m.lowC 61 1 [60, 63, 57, 53, 45] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3207 := (m.lowC 61 1 [60, 63, 57, 45, 29] (by decide))
  have Z3208 := (m.lowC 61 1 [60, 63, 53, 45, 29] (by decide))
  have Z3209 := (m.lowC 61 1 [60, 57, 53, 45, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3228 := (m.upC 62 0 [58, 54, 46] (by decide))
  have Z3229 := (m.upC 62 0 [58, 54, 30] (by decide))
  have Z3230 := (m.upC 62 0 [58, 46, 30] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3258 := (m.lowC 62 1 [63, 60, 58, 54, 46] (by decide))
  have Z3259 := (m.lowC 62 1 [63, 60, 58, 54, 30] (by decide))
  have Z3260 := (m.lowC 62 1 [63, 60, 58, 46, 30] (by decide))
  have Z3263 := (m.lowC 62 1 [60, 58, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3295 := (m.upC 63 1 [62, 59, 55] (by decide))
  have Z3297 := (m.upC 63 1 [62, 59, 31] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3303 := (m.upC 63 1 [61, 59, 31] (by decide))
  have Z3305 := (m.upC 63 1 [61, 55, 31] (by decide))
  have Z3308 := (m.upC 63 1 [59, 55, 31] (by decide))
  have Z3311 := (m.lowC 63 1 [62, 61, 59, 55, 47] (by decide))
  have Z3313 := (m.lowC 63 1 [62, 61, 59, 47, 31] (by decide))
  have Z3314 := (m.lowC 63 1 [62, 61, 55, 47, 31] (by decide))
  have Z3315 := (m.lowC 63 1 [62, 59, 55, 47, 31] (by decide))
  have Z3316 := (m.lowC 63 1 [61, 59, 55, 47, 31] (by decide))
  have Z3317 := (m.bitC 0 0 (by decide))
  have Z3318 := (m.conC 0 (by decide))
  have Z3319 := (m.bitC 0 1 (by decide))
  have Z3320 := (m.conC 1 (by decide))
  have Z3321 := (m.bitC 0 2 (by decide))
  have Z3322 := (m.conC 2 (by decide))
  have Z3324 := (m.conC 3 (by decide))
  have Z3328 := (m.conC 5 (by decide))
  have Z3331 := (m.conC 7 (by decide))
  have Z3333 := (m.conC 8 (by decide))
  have Z3335 := (m.conC 9 (by decide))
  have Z3337 := (m.conC 10 (by decide))
  have Z3339 := (m.conC 11 (by decide))
  have Z3341 := (m.conC 6 (by decide))
  have Z3352 := (m.bitC 3 1 (by decide))
  have Z3353 := (m.bitC 3 2 (by decide))
  have Z3372 := (m.bitC 5 0 (by decide))
  have Z3373 := (m.bitC 5 1 (by decide))
  have Z3375 := (m.bitC 5 2 (by decide))
  have Z3376 := (m.bitC 5 3 (by decide))
  have Z3380 := (m.bitC 5 5 (by decide))
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3403 := (m.bitC 8 1 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3430 := (m.bitC 10 5 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3498 := (m.bitC 18 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3503 := (m.bitC 18 3 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3515 := (m.bitC 19 5 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3585 := (m.bitC 27 3 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3609 := (m.bitC 30 2 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3617 := (m.bitC 31 3 (by decide))
  have Z3618 := (m.bitC 31 4 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3660 := (m.bitC 35 5 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3672 := (m.bitC 37 1 (by decide))
  have Z3674 := (m.bitC 37 2 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3715 := (m.bitC 41 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3758 := (m.bitC 47 0 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3761 := (m.bitC 47 3 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3764 := (m.bitC 47 5 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3783 := (m.bitC 49 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3805 := (m.bitC 52 2 (by decide))
  have Z3806 := (m.bitC 52 3 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3820 := (m.bitC 54 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3826 := (m.bitC 55 0 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
  have Z3854 := (m.conC 2 (by decide))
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
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
  have Z3900 := (m.pairC 1 0 7 1 (by decide))
  have Z3901 := (m.pairC 1 1 7 0 (by decide))
  have Z3902 := (m.pairC 1 1 7 1 (by decide))
  have Z3903 := (m.pairC 1 0 11 0 (by decide))
  have Z3904 := (m.pairC 1 1 11 0 (by decide))
  have Z3905 := (m.pairC 1 0 19 0 (by decide))
  have Z3906 := (m.pairC 1 1 19 0 (by decide))
  have Z3907 := (m.pairC 1 0 25 0 (by decide))
  have Z3908 := (m.pairC 1 1 25 0 (by decide))
  have Z3909 := (m.pairC 1 0 26 0 (by decide))
  have Z3910 := (m.pairC 1 1 26 0 (by decide))
  have Z3911 := (m.pairC 1 0 28 0 (by decide))
  have Z3912 := (m.pairC 1 1 28 0 (by decide))
  have Z3913 := (m.pairC 1 0 31 0 (by decide))
  have Z3914 := (m.pairC 1 1 31 0 (by decide))
  have Z3921 := (m.pairC 1 0 44 0 (by decide))
  have Z3922 := (m.pairC 1 1 44 0 (by decide))
  have Z3925 := (m.pairC 1 0 49 0 (by decide))
  have Z3926 := (m.pairC 1 1 49 0 (by decide))
  have Z3929 := (m.pairC 1 0 52 0 (by decide))
  have Z3930 := (m.pairC 1 1 52 0 (by decide))
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3935 := (m.pairC 1 0 61 0 (by decide))
  have Z3936 := (m.pairC 1 1 61 0 (by decide))
  have Z3937 := (m.pairC 1 0 62 0 (by decide))
  have Z3938 := (m.pairC 1 1 62 0 (by decide))
  have Z3940 := (m.pairC 2 0 7 1 (by decide))
  have Z3941 := (m.pairC 2 1 7 0 (by decide))
  have Z3942 := (m.pairC 2 1 7 1 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
  have Z3951 := (m.pairC 2 0 28 0 (by decide))
  have Z3952 := (m.pairC 2 1 28 0 (by decide))
  have Z3953 := (m.pairC 2 0 31 0 (by decide))
  have Z3954 := (m.pairC 2 1 31 0 (by decide))
  have Z3961 := (m.pairC 2 0 44 0 (by decide))
  have Z3962 := (m.pairC 2 1 44 0 (by decide))
  have Z3965 := (m.pairC 2 0 49 0 (by decide))
  have Z3966 := (m.pairC 2 1 49 0 (by decide))
  have Z3969 := (m.pairC 2 0 52 0 (by decide))
  have Z3970 := (m.pairC 2 1 52 0 (by decide))
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3975 := (m.pairC 2 0 61 0 (by decide))
  have Z3976 := (m.pairC 2 1 61 0 (by decide))
  have Z3977 := (m.pairC 2 0 62 0 (by decide))
  have Z3978 := (m.pairC 2 1 62 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3982 := (m.pairC 7 1 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3989 := (m.pairC 7 0 31 0 (by decide))
  have Z3990 := (m.pairC 7 1 31 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z4001 := (m.pairC 7 0 49 0 (by decide))
  have Z4002 := (m.pairC 7 1 49 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4006 := (m.pairC 7 1 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4008 := (m.pairC 7 1 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4010 := (m.pairC 7 1 59 0 (by decide))
  have Z4011 := (m.pairC 7 0 61 0 (by decide))
  have Z4012 := (m.pairC 7 1 61 0 (by decide))
  have Z4013 := (m.pairC 7 0 62 0 (by decide))
  have Z4014 := (m.pairC 7 1 62 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4025 := (m.pairC 11 0 49 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4041 := (m.pairC 19 0 49 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4056 := (m.pairC 25 0 49 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4070 := (m.pairC 26 0 49 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4083 := (m.pairC 28 0 49 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4095 := (m.pairC 31 0 49 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4133 := (m.pairC 44 0 49 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4148 := (m.pairC 49 0 52 0 (by decide))
  have Z4149 := (m.pairC 49 0 55 0 (by decide))
  have Z4150 := (m.pairC 49 0 59 0 (by decide))
  have Z4151 := (m.pairC 49 0 61 0 (by decide))
  have Z4152 := (m.pairC 49 0 62 0 (by decide))
  have Z4158 := (m.pairC 52 0 55 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4160 := (m.pairC 52 0 61 0 (by decide))
  have Z4161 := (m.pairC 52 0 62 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  have Z4163 := (m.pairC 55 0 61 0 (by decide))
  have Z4164 := (m.pairC 55 0 62 0 (by decide))
  have Z4165 := (m.pairC 59 0 61 0 (by decide))
  have Z4166 := (m.pairC 59 0 62 0 (by decide))
  have Z4167 := (m.pairC 61 0 62 0 (by decide))
  intro h36 h42 h48 h58 h59 h64 h100 h106 h107 h112 h114 h115 h122 h125
  have u36 := posOk (f:=f) (i:=36) ((cell (p:=z) (x:=35) (s:=0) (by decide) (by decide)).mpr h36)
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
  have u43 := (R u107 Z2170 107)
  have u44 := (R u48 (R u42 (R u36 Z2234 36) 42) 48)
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
  have good : Claims4 f s2467496 := ⟨⟨⟨⟨⟨⟨(R u1 Z5 1),Z3670,(R u1 Z5 1),(R u1 Z5 1)⟩,Z995,Z1579,(R u115 Z2680 115)⟩,⟨⟨(R u71 Z312 71),Z3886,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1181,(R (R u36 Z1820 36) u44 44),(R u115 Z2833 115)⟩,⟨⟨Z569,Z3979,Z569,Z569⟩,Z1383,(R u121 (R u107 Z2102 107) 121),Z3198⟩,⟨⟨(R u48 Z755 48),Z4073,(R u48 Z755 48),(R u48 Z755 48)⟩,Z1486,(R (R Z2378 u106 106) u112 112),Z3403⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),Z3760,(R u6 (R u1 Z41 1) 6),(R u6 (R u1 Z41 1) 6)⟩,Z1043,Z1618,Z2733⟩,⟨⟨(R u65 Z396 65),Z3910,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u121 Z1252 121),Z1890,Z2856⟩,⟨⟨Z609,Z4005,Z609,Z609⟩,Z1402,(R u107 Z2207 107),Z3247⟩,⟨⟨(R u65 Z837 65),Z4099,(R u65 Z837 65),(R u65 Z837 65)⟩,Z1512,(R Z2432 u112 112),Z3491⟩⟩,⟨⟨⟨(R u36 Z161 36),Z3820,(R u36 Z161 36),(R u36 Z161 36)⟩,(R u70 Z1091 70),(R u1 Z1647 1),Z2761⟩,⟨⟨(R u42 Z437 42),Z3936,(R u42 Z437 42),(R u42 Z437 42)⟩,Z1307,(R u70 Z1944 70),Z2906⟩,⟨⟨(R u6 Z653 6),(R Z4025 u114 114),(R u6 Z653 6),(R u6 Z653 6)⟩,Z1419,(R Z2300 u61 61),(R Z3311 u112 112)⟩,⟨⟨(R Z895 u114 114),Z4160,(R Z895 u114 114),(R Z895 u114 114)⟩,Z1534,(R (R Z2562 u49 49) u58 58),Z3568⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3864,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u71 Z1144 71),(R u42 Z1701 42),(R Z2800 u114 114)⟩,⟨⟨(R u107 Z507 107),Z3953,(R u107 Z507 107),(R u107 Z507 107)⟩,Z1360,(R u71 Z1999 71),Z3096⟩,⟨⟨(R u7 Z706 7),Z4047,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1460,(R u48 Z2332 48),Z3337⟩,⟨Z951,Z1560,(R (R u115 Z2642 115) u123 123),Z3616⟩⟩⟩,⟨⟨⟨⟨(R u65 Z22 65),Z3707,(R u65 Z22 65),(R u65 Z22 65)⟩,Z1001,Z1586,Z2700⟩,⟨⟨(R u7 (R u6 Z316 6) 7),Z3898,(R u7 (R u6 Z316 6) 7),(R u7 (R u6 Z316 6) 7)⟩,Z1194,(R (R u36 Z1825 36) u44 44),(R u115 Z2837 115)⟩,⟨⟨Z577,Z3983,Z577,Z577⟩,Z1387,(R u121 Z2109 121),(R (R Z3206 u122 122) u125 125)⟩,⟨⟨Z777,Z4077,Z777,Z777⟩,Z1491,(R u48 Z2384 48),Z3427⟩⟩,⟨⟨⟨(R u70 (R u65 Z67 65) 70),Z3764,(R u70 (R u65 Z67 65) 70),(R u70 (R u65 Z67 65) 70)⟩,(R Z1053 u69 69),Z1624,(R Z2748 u125 125)⟩,⟨⟨(R u65 Z405 65),Z3914,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u121 Z1260 121),(R Z1901 u69 69),Z2875⟩,⟨⟨Z618,Z4009,Z618,Z618⟩,Z1406,(R (R u107 Z2217 107) u123 123),(R (R Z3260 u123 123) u125 125)⟩,⟨⟨Z849,Z4135,Z849,Z849⟩,Z1517,(R (R u48 (R Z2456 u44 44) 48) u64 64),Z3503⟩⟩,⟨⟨⟨(R u6 Z255 6),Z3826,(R u6 Z255 6),(R u6 Z255 6)⟩,(R u70 Z1099 70),(R u65 Z1676 65),Z2766⟩,⟨⟨Z459,Z3941,Z459,Z459⟩,(R Z1319 u122 122),(R u70 Z1950 70),Z2910⟩,⟨⟨(R u70 Z668 70),Z4030,(R u70 Z668 70),(R u70 Z668 70)⟩,Z1426,Z2307,(R Z3316 u112 112)⟩,⟨⟨Z919,Z4164,Z919,Z919⟩,Z1538,(R Z2567 u58 58),Z3574⟩⟩,⟨⟨⟨(R u7 Z286 7),Z3874,(R u7 Z286 7),(R u7 Z286 7)⟩,(R u71 Z1152 71),(R u42 Z1710 42),(R Z2805 u114 114)⟩,⟨⟨(R u107 Z519 107),(R Z3965 u114 114),(R u107 Z519 107),(R u107 Z519 107)⟩,(R Z1371 u123 123),(R u71 Z2004 71),(R (R Z3100 u122 122) u123 123)⟩,⟨⟨(R u71 Z721 71),Z4054,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1468,(R u42 Z2336 42),Z3353⟩,⟨Z973,Z1564,Z2647,Z3620⟩⟩⟩,⟨⟨⟨⟨(R u65 Z27 65),Z3713,(R u65 Z27 65),(R u65 Z27 65)⟩,Z1006,Z1608,(R (R Z2721 u49 49) u61 61)⟩,⟨⟨(R u71 (R u70 Z342 70) 71),Z3902,(R u71 (R u70 Z342 70) 71),(R u71 (R u70 Z342 70) 71)⟩,Z1204,Z1869,Z2841⟩,⟨⟨Z584,Z3987,Z584,Z584⟩,Z1391,(R (R (R u42 (R Z2141 u41 41) 42) u44 44) u58 58),Z3211⟩,⟨⟨(R u1 Z795 1),Z4086,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1496,(R u48 Z2392 48),Z3434⟩⟩,⟨⟨⟨(R u7 (R u1 Z99 1) 7),Z3780,(R u7 (R u1 Z99 1) 7),(R u7 (R u1 Z99 1) 7)⟩,(R u6 Z1069 6),Z1634,Z2753⟩,⟨⟨(R u65 Z412 65),(R Z3926 u114 114),(R u65 Z412 65),(R u65 Z412 65)⟩,(R (R Z1291 u25 25) u58 58),(R u6 Z1921 6),(R Z2883 u64 64)⟩,⟨⟨(R Z627 u69 69),Z4013,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1410,(R (R u107 Z2222 107) u123 123),Z3294⟩,⟨⟨Z860,Z4139,Z860,Z860⟩,Z1522,(R (R u48 (R Z2461 u44 44) 48) u64 64),Z3512⟩⟩,⟨⟨⟨(R u6 (R Z264 u5 5) 6),Z3830,(R u6 (R Z264 u5 5) 6),(R u6 (R Z264 u5 5) 6)⟩,Z1110,(R u65 Z1684 65),Z2771⟩,⟨⟨(R Z473 u106 106),Z3945,(R Z473 u106 106),(R Z473 u106 106)⟩,(R u59 Z1332 59),(R u7 Z1967 7),(R u121 Z2944 121)⟩,⟨⟨(R u70 Z676 70),Z4034,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1431,Z2317,Z3320⟩,⟨Z926,Z1543,(R u115 Z2626 115),Z3589⟩⟩,⟨⟨⟨(R u7 (R Z298 u5 5) 7),Z3878,(R u7 (R Z298 u5 5) 7),(R u7 (R Z298 u5 5) 7)⟩,Z1158,(R (R (R Z1745 u100 100) u106 106) u114 114),Z2810⟩,⟨⟨Z544,Z3971,Z544,Z544⟩,Z1375,(R u48 Z2019 48),Z3158⟩,⟨⟨(R u71 Z729 71),Z4060,(R u71 Z729 71),(R u71 Z729 71)⟩,(R Z1478 u125 125),(R u48 Z2343 48),Z3376⟩,⟨Z977,Z1569,(R u36 Z2661 36),Z3652⟩⟩⟩,⟨⟨⟨⟨(R (R u65 Z34 65) u69 69),Z3737,(R (R u65 Z34 65) u69 69),(R (R u65 Z34 65) u69 69)⟩,Z1032,(R Z1612 u64 64),Z2727⟩,⟨⟨Z368,Z3906,Z368,Z368⟩,Z1213,Z1883,Z2846⟩,⟨⟨Z596,Z3997,Z596,Z596⟩,Z1395,(R u107 Z2198 107),Z3231⟩,⟨⟨(R u65 Z828 65),Z4093,(R u65 Z828 65),(R u65 Z828 65)⟩,Z1508,Z2422,Z3441⟩⟩,⟨⟨⟨(R u71 (R u65 Z125 65) 71),Z3803,(R u71 (R u65 Z125 65) 71),(R u71 (R u65 Z125 65) 71)⟩,(R u6 Z1076 6),Z1638,Z2757⟩,⟨⟨(R u42 Z425 42),Z3932,(R u42 Z425 42),(R u42 Z425 42)⟩,(R Z1295 u58 58),(R u70 Z1935 70),Z2890⟩,⟨⟨(R u6 Z638 6),Z4017,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1414,Z2280,Z3301⟩,⟨⟨Z873,(R Z4151 u114 114),Z873,Z873⟩,Z1528,(R u121 Z2531 121),Z3546⟩⟩,⟨⟨⟨(R u70 Z274 70),Z3860,(R u70 Z274 70),(R u70 Z274 70)⟩,(R u7 Z1127 7),(R u36 Z1694 36),Z2787⟩,⟨⟨(R Z500 u43 43),Z3949,(R Z500 u43 43),(R Z500 u43 43)⟩,Z1349,(R u71 Z1988 71),(R u59 (R u57 Z3012 57) 59)⟩,⟨⟨(R u7 Z691 7),Z4043,(R u7 Z691 7),(R u7 Z691 7)⟩,(R (R Z1454 u25 25) u61 61),(R Z2327 u125 125),Z3328⟩,⟨(R u115 Z937 115),Z1547,(R u115 Z2633 115),Z3609⟩⟩,⟨⟨⟨(R u71 Z308 71),Z3882,(R u71 Z308 71),(R u71 Z308 71)⟩,Z1172,(R u115 (R u107 Z1786 107) 115),Z2821⟩,⟨⟨(R Z552 u44 44),Z3975,(R Z552 u44 44),(R Z552 u44 44)⟩,Z1379,(R u48 (R u36 Z2028 36) 48),(R (R (R Z3181 u58 58) u61 61) u64 64)⟩,⟨⟨(R u48 Z746 48),Z4064,(R u48 Z746 48),(R u48 Z746 48)⟩,Z1482,Z2363,Z3385⟩,⟨Z986,Z1573,Z2665,Z3658⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z6 1),Z3672,(R u1 Z6 1),(R u1 Z6 1)⟩,Z998,Z1581,(R u115 Z2682 115)⟩,⟨⟨(R u71 Z313 71),Z3895,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1184,(R (R u36 Z1821 36) u44 44),Z2834⟩,⟨⟨Z574,Z3980,Z574,Z574⟩,Z1384,(R u121 (R u107 Z2104 107) 121),Z3200⟩,⟨⟨(R u48 Z758 48),Z4074,(R u48 Z758 48),(R u48 Z758 48)⟩,Z1487,(R Z2380 u106 106),Z3422⟩⟩,⟨⟨⟨(R u6 (R u1 Z42 1) 6),Z3761,(R u6 (R u1 Z42 1) 6),(R u6 (R u1 Z42 1) 6)⟩,Z1045,Z1620,Z2739⟩,⟨⟨(R u65 Z399 65),Z3911,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u121 Z1255 121),Z1892,Z2859⟩,⟨⟨Z612,Z4006,Z612,Z612⟩,Z1403,(R u107 Z2209 107),Z3257⟩,⟨⟨Z840,Z4100,Z840,Z840⟩,Z1513,(R u48 Z2437 48),Z3498⟩⟩,⟨⟨⟨Z162,Z3823,Z162,Z162⟩,(R u70 Z1093 70),(R u1 Z1653 1),Z2762⟩,⟨⟨(R u42 Z440 42),Z3937,(R u42 Z440 42),(R u42 Z440 42)⟩,Z1316,(R u70 Z1946 70),Z2907⟩,⟨⟨(R u70 Z661 70),Z4027,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1420,(R (R Z2302 u41 41) u61 61),(R Z3313 u112 112)⟩,⟨⟨(R Z896 u114 114),Z4161,(R Z896 u114 114),(R Z896 u114 114)⟩,Z1535,(R (R Z2563 u49 49) u58 58),Z3569⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3866,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u71 Z1146 71),(R u42 (R u36 Z1704 36) 42),(R Z2801 u114 114)⟩,⟨⟨(R u107 Z510 107),Z3954,(R u107 Z510 107),(R u107 Z510 107)⟩,Z1362,(R u71 Z2000 71),Z3097⟩,⟨⟨(R u71 Z714 71),Z4048,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1462,(R u48 Z2333 48),Z3339⟩,⟨Z952,Z1561,(R (R u115 Z2644 115) u123 123),Z3617⟩⟩⟩,⟨⟨⟨⟨(R u65 Z23 65),Z3708,(R u65 Z23 65),(R u65 Z23 65)⟩,Z1002,Z1587,Z2703⟩,⟨⟨(R u7 (R u6 Z317 6) 7),Z3899,(R u7 (R u6 Z317 6) 7),(R u7 (R u6 Z317 6) 7)⟩,Z1196,Z1852,(R u115 Z2838 115)⟩,⟨⟨Z578,Z3984,Z578,Z578⟩,Z1388,(R u42 Z2135 42),(R (R Z3207 u122 122) u125 125)⟩,⟨⟨(R Z787 u112 112),Z4081,(R Z787 u112 112),(R Z787 u112 112)⟩,Z1492,(R u48 Z2385 48),Z3430⟩⟩,⟨⟨⟨(R u70 (R u65 Z68 65) 70),Z3775,(R u70 (R u65 Z68 65) 70),(R u70 (R u65 Z68 65) 70)⟩,(R Z1054 u69 69),Z1626,(R Z2750 u125 125)⟩,⟨⟨(R u65 Z408 65),Z3921,(R u65 Z408 65),(R u65 Z408 65)⟩,(R u121 Z1261 121),(R Z1904 u69 69),(R Z2880 u64 64)⟩,⟨⟨Z619,Z4010,Z619,Z619⟩,Z1407,(R (R u107 Z2219 107) u123 123),(R (R Z3263 u123 123) u125 125)⟩,⟨⟨Z854,Z4136,Z854,Z854⟩,Z1518,(R (R u48 (R Z2458 u44 44) 48) u64 64),Z3505⟩⟩,⟨⟨⟨(R u6 Z256 6),Z3827,(R u6 Z256 6),(R u6 Z256 6)⟩,(R u70 Z1100 70),(R u65 Z1679 65),Z2767⟩,⟨⟨(R Z469 u106 106),Z3942,(R Z469 u106 106),(R Z469 u106 106)⟩,(R Z1320 u122 122),(R u70 Z1951 70),Z2911⟩,⟨⟨(R u70 Z670 70),Z4031,(R u70 Z670 70),(R u70 Z670 70)⟩,Z1427,Z2309,Z3317⟩,⟨⟨(R Z922 u51 51),Z4165,(R Z922 u51 51),(R Z922 u51 51)⟩,Z1539,(R u115 Z2621 115),Z3575⟩⟩,⟨⟨⟨(R u7 Z287 7),Z3875,(R u7 Z287 7),(R u7 Z287 7)⟩,(R u71 Z1153 71),(R (R Z1742 u100 100) u114 114),Z2806⟩,⟨⟨Z521,(R Z3966 u114 114),Z521,Z521⟩,(R Z1372 u123 123),Z2005,(R (R Z3101 u122 122) u123 123)⟩,⟨⟨(R u71 Z723 71),(R Z4056 u114 114),(R u71 Z723 71),(R u71 Z723 71)⟩,Z1471,(R u48 (R u42 Z2340 42) 48),Z3372⟩,⟨Z974,Z1565,Z2658,Z3644⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3715,(R u65 Z31 65),(R u65 Z31 65)⟩,Z1013,(R Z1609 u64 64),(R (R Z2722 u49 49) u61 61)⟩,⟨⟨(R u71 (R u70 Z343 70) 71),Z3903,(R u71 (R u70 Z343 70) 71),(R u71 (R u70 Z343 70) 71)⟩,Z1207,(R Z1875 u5 5),(R u115 Z2843 115)⟩,⟨⟨Z586,Z3988,Z586,Z586⟩,Z1392,(R (R u42 (R Z2142 u41 41) 42) u58 58),(R u59 Z3228 59)⟩,⟨⟨(R u65 Z821 65),Z4087,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1497,(R u107 Z2419 107),Z3436⟩⟩,⟨⟨⟨(R u7 (R u1 Z100 1) 7),Z3782,(R u7 (R u1 Z100 1) 7),(R u7 (R u1 Z100 1) 7)⟩,(R u6 Z1071 6),Z1635,Z2754⟩,⟨⟨Z417,Z3929,Z417,Z417⟩,(R (R Z1292 u25 25) u58 58),(R u6 Z1924 6),(R Z2884 u64 64)⟩,⟨⟨(R Z628 u69 69),Z4014,(R Z628 u69 69),(R Z628 u69 69)⟩,Z1411,(R u107 Z2259 107),Z3295⟩,⟨⟨Z863,(R Z4148 u114 114),Z863,Z863⟩,Z1523,(R u121 (R u115 Z2525 115) 121),Z3514⟩⟩,⟨⟨⟨(R u70 Z271 70),Z3832,(R u70 Z271 70),(R u70 Z271 70)⟩,(R u7 Z1113 7),(R u65 Z1685 65),Z2781⟩,⟨⟨Z474,Z3946,Z474,Z474⟩,Z1339,(R u7 Z1971 7),(R (R (R (R u121 Z2945 121) u122 122) u123 123) u125 125)⟩,⟨⟨(R u70 Z677 70),Z4035,(R u70 Z677 70),(R u70 Z677 70)⟩,(R Z1449 u25 25),(R Z2323 u125 125),Z3321⟩,⟨(R u115 Z928 115),Z1544,(R u115 Z2627 115),Z3591⟩⟩,⟨⟨⟨(R u71 Z301 71),Z3879,(R u71 Z301 71),(R u71 Z301 71)⟩,Z1163,Z1746,Z2814⟩,⟨⟨(R Z549 u44 44),Z3972,(R Z549 u44 44),(R Z549 u44 44)⟩,Z1376,(R u48 (R u36 Z2022 36) 48),Z3178⟩,⟨⟨(R u71 Z730 71),Z4061,(R u71 Z730 71),(R u71 Z730 71)⟩,(R Z1479 u125 125),(R u48 Z2345 48),Z3380⟩,⟨Z981,Z1570,Z2662,Z3653⟩⟩⟩,⟨⟨⟨⟨Z35,Z3756,Z35,Z35⟩,Z1035,(R Z1613 u64 64),Z2729⟩,⟨⟨(R u1 Z370 1),Z3907,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u121 Z1246 121),Z1884,Z2847⟩,⟨⟨Z599,Z3998,Z599,Z599⟩,Z1398,(R u107 Z2201 107),(R (R Z3235 u61 61) u64 64)⟩,⟨⟨(R u65 Z830 65),(R Z4095 u114 114),(R u65 Z830 65),(R u65 Z830 65)⟩,Z1509,Z2424,Z3443⟩⟩,⟨⟨⟨(R u71 (R u65 Z126 65) 71),Z3805,(R u71 (R u65 Z126 65) 71),(R u71 (R u65 Z126 65) 71)⟩,(R u6 Z1077 6),Z1639,Z2758⟩,⟨⟨(R u42 Z431 42),Z3933,(R u42 Z431 42),(R u42 Z431 42)⟩,Z1296,(R u70 Z1938 70),Z2896⟩,⟨⟨(R u6 Z641 6),Z4018,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1415,Z2285,Z3303⟩,⟨⟨Z876,(R Z4152 u114 114),Z876,Z876⟩,Z1531,(R u121 Z2532 121),Z3563⟩⟩,⟨⟨⟨(R u70 Z275 70),Z3861,(R u70 Z275 70),(R u70 Z275 70)⟩,(R u7 Z1130 7),(R u42 (R u36 Z1695 36) 42),Z2788⟩,⟨⟨Z503,Z3950,Z503,Z503⟩,Z1353,(R u71 Z1993 71),Z3052⟩,⟨⟨(R u7 Z695 7),Z4044,(R u7 Z695 7),(R u7 Z695 7)⟩,Z1455,(R Z2328 u125 125),Z3331⟩,⟨(R u115 Z939 115),Z1549,(R u115 Z2636 115),Z3611⟩⟩,⟨⟨⟨(R u71 Z309 71),Z3883,(R u71 Z309 71),(R u71 Z309 71)⟩,Z1174,(R u115 (R u107 Z1789 107) 115),(R Z2829 u51 51)⟩,⟨⟨(R Z553 u44 44),Z3976,(R Z553 u44 44),(R Z553 u44 44)⟩,Z1380,(R (R Z2059 u100 100) u112 112),(R (R Z3182 u61 61) u64 64)⟩,⟨⟨(R u48 Z749 48),Z4068,(R u48 Z749 48),(R u48 Z749 48)⟩,Z1483,Z2365,Z3386⟩,⟨Z987,Z1575,(R u36 Z2666 36),Z3660⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z3674,(R (R u1 Z18 1) u5 5),(R (R u1 Z18 1) u5 5)⟩,Z999,Z1584,Z2691⟩,⟨⟨(R u71 (R Z314 u69 69) 71),Z3896,(R u71 (R Z314 u69 69) 71),(R u71 (R Z314 u69 69) 71)⟩,Z1186,(R (R u36 Z1823 36) u44 44),Z2835⟩,⟨⟨Z575,Z3981,Z575,Z575⟩,Z1385,(R u121 (R u107 Z2106 107) 121),Z3204⟩,⟨⟨Z760,Z4075,Z760,Z760⟩,Z1488,(R (R Z2381 u106 106) u112 112),Z3424⟩⟩,⟨⟨⟨(R u70 (R u65 Z62 65) 70),Z3762,(R u70 (R u65 Z62 65) 70),(R u70 (R u65 Z62 65) 70)⟩,Z1048,Z1622,Z2742⟩,⟨⟨(R u65 Z402 65),Z3912,(R u65 Z402 65),(R u65 Z402 65)⟩,(R u121 Z1257 121),Z1895,Z2862⟩,⟨⟨Z613,Z4007,Z613,Z613⟩,Z1404,(R u107 Z2211 107),(R (R Z3258 u123 123) u125 125)⟩,⟨⟨Z845,Z4101,Z845,Z845⟩,Z1514,(R u48 Z2444 48),Z3500⟩⟩,⟨⟨⟨(R Z189 u100 100),Z3824,(R Z189 u100 100),(R Z189 u100 100)⟩,(R u70 Z1095 70),(R u65 Z1670 65),Z2764⟩,⟨⟨Z450,Z3938,Z450,Z450⟩,(R Z1317 u122 122),(R u70 Z1947 70),Z2908⟩,⟨⟨(R u70 Z664 70),Z4028,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1421,Z2304,(R Z3314 u112 112)⟩,⟨⟨(R Z897 u114 114),Z4162,(R Z897 u114 114),(R Z897 u114 114)⟩,Z1536,(R (R Z2565 u49 49) u58 58),Z3570⟩⟩,⟨⟨⟨(R u70 (R Z280 u69 69) 70),Z3868,(R u70 (R Z280 u69 69) 70),(R u70 (R Z280 u69 69) 70)⟩,(R u71 Z1148 71),(R u36 Z1705 36),(R Z2802 u114 114)⟩,⟨⟨(R u107 Z513 107),Z3961,(R u107 Z513 107),(R u107 Z513 107)⟩,Z1365,(R u71 Z2002 71),Z3098⟩,⟨⟨(R u71 Z717 71),Z4049,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1465,(R u42 Z2334 42),Z3341⟩,⟨Z960,Z1562,(R (R u115 Z2645 115) u123 123),Z3618⟩⟩⟩,⟨⟨⟨⟨(R u65 Z25 65),Z3710,(R u65 Z25 65),(R u65 Z25 65)⟩,Z1003,Z1589,Z2704⟩,⟨⟨(R u7 (R u6 Z318 6) 7),Z3900,(R u7 (R u6 Z318 6) 7),(R u7 (R u6 Z318 6) 7)⟩,Z1198,Z1860,(R u115 Z2839 115)⟩,⟨⟨Z579,Z3985,Z579,Z579⟩,Z1389,(R (R (R u42 (R Z2138 u41 41) 42) u44 44) u58 58),(R Z3208 u125 125)⟩,⟨⟨(R Z789 u112 112),(R Z4083 u114 114),(R Z789 u112 112),(R Z789 u112 112)⟩,Z1493,(R u48 Z2386 48),Z3432⟩⟩,⟨⟨⟨Z88,Z3776,Z88,Z88⟩,(R u6 Z1060 6),Z1629,(R Z2751 u125 125)⟩,⟨⟨(R u65 Z409 65),Z3922,(R u65 Z409 65),(R u65 Z409 65)⟩,Z1263,Z1905,(R Z2881 u64 64)⟩,⟨⟨Z622,Z4011,Z622,Z622⟩,Z1408,(R (R u107 Z2220 107) u123 123),Z3291⟩,⟨⟨Z856,Z4137,Z856,Z856⟩,Z1519,(R (R u48 Z2459 48) u64 64),Z3509⟩⟩,⟨⟨⟨(R u6 Z257 6),Z3828,(R u6 Z257 6),(R u6 Z257 6)⟩,(R u70 Z1102 70),(R u65 Z1681 65),Z2768⟩,⟨⟨(R Z471 u106 106),Z3943,(R Z471 u106 106),(R Z471 u106 106)⟩,(R Z1321 u122 122),Z1952,(R u121 Z2942 121)⟩,⟨⟨(R u70 Z673 70),Z4032,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1428,Z2311,Z3318⟩,⟨⟨(R Z923 u51 51),Z4166,(R Z923 u51 51),(R Z923 u51 51)⟩,Z1540,(R u115 Z2623 115),Z3581⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3876,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u71 Z1155 71),(R (R (R Z1743 u100 100) u106 106) u114 114),Z2808⟩,⟨⟨Z527,Z3969,Z527,Z527⟩,(R Z1373 u123 123),Z2011,(R (R Z3102 u122 122) u123 123)⟩,⟨⟨(R u71 Z726 71),Z4058,(R u71 Z726 71),(R u71 Z726 71)⟩,(R Z1476 u125 125),(R u48 (R u42 Z2341 42) 48),Z3373⟩,⟨Z975,Z1566,(R u36 Z2659 36),Z3645⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3733,(R u65 Z32 65),(R u65 Z32 65)⟩,Z1019,(R Z1610 u64 64),(R Z2724 u61 61)⟩,⟨⟨(R u71 (R u70 Z344 70) 71),Z3904,(R u71 (R u70 Z344 70) 71),(R u71 (R u70 Z344 70) 71)⟩,Z1210,Z1880,(R u115 Z2844 115)⟩,⟨⟨Z587,Z3989,Z587,Z587⟩,Z1393,(R (R (R u42 Z2143 42) u44 44) u58 58),(R u59 Z3229 59)⟩,⟨⟨(R u65 Z824 65),Z4088,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1499,(R u107 Z2420 107),Z3437⟩⟩,⟨⟨⟨(R u7 (R u1 Z101 1) 7),Z3783,(R u7 (R u1 Z101 1) 7),(R u7 (R u1 Z101 1) 7)⟩,(R u6 Z1073 6),Z1636,Z2755⟩,⟨⟨Z421,Z3930,Z421,Z421⟩,(R (R Z1293 u25 25) u58 58),(R u6 Z1925 6),(R Z2885 u64 64)⟩,⟨⟨(R Z630 u69 69),Z4015,(R Z630 u69 69),(R Z630 u69 69)⟩,Z1412,(R (R (R Z2275 u100 100) u106 106) u112 112),Z3297⟩,⟨⟨Z868,(R Z4149 u114 114),Z868,Z868⟩,Z1525,(R u121 (R u115 Z2528 115) 121),Z3515⟩⟩,⟨⟨⟨(R u70 Z272 70),Z3854,(R u70 Z272 70),(R u70 Z272 70)⟩,(R u7 Z1116 7),Z1687,Z2782⟩,⟨⟨Z477,Z3947,Z477,Z477⟩,(R u59 Z1342 59),(R u7 Z1976 7),(R u59 (R u57 Z3000 57) 59)⟩,⟨⟨(R u70 Z679 70),Z4039,(R u70 Z679 70),(R u70 Z679 70)⟩,(R (R Z1450 u25 25) u61 61),(R Z2325 u125 125),Z3322⟩,⟨(R u115 Z931 115),Z1545,(R u115 Z2630 115),Z3593⟩⟩,⟨⟨⟨(R u71 Z302 71),Z3880,(R u71 Z302 71),(R u71 Z302 71)⟩,Z1168,(R (R Z1772 u43 43) u51 51),Z2815⟩,⟨⟨(R Z550 u44 44),Z3973,(R Z550 u44 44),(R Z550 u44 44)⟩,Z1377,(R u36 Z2023 36),(R (R (R Z3179 u58 58) u61 61) u64 64)⟩,⟨⟨(R u71 Z732 71),Z4062,(R u71 Z732 71),(R u71 Z732 71)⟩,(R Z1480 u125 125),(R u42 Z2346 42),Z3382⟩,⟨Z982,Z1571,(R u36 Z2663 36),Z3654⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z3758,(R u6 (R u1 Z36 1) 6),(R u6 (R u1 Z36 1) 6)⟩,Z1039,Z1614,Z2730⟩,⟨⟨(R u1 Z373 1),Z3908,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u121 Z1249 121),Z1886,(R u115 Z2849 115)⟩,⟨⟨(R Z601 u5 5),(R Z4001 u114 114),(R Z601 u5 5),(R Z601 u5 5)⟩,Z1399,(R u107 Z2203 107),Z3245⟩,⟨⟨(R u65 Z832 65),Z4097,(R u65 Z832 65),(R u65 Z832 65)⟩,Z1510,(R u107 Z2425 107),Z3446⟩⟩,⟨⟨⟨(R u71 (R u65 Z127 65) 71),Z3806,(R u71 (R u65 Z127 65) 71),(R u71 (R u65 Z127 65) 71)⟩,(R u70 Z1086 70),Z1640,Z2759⟩,⟨⟨Z433,Z3934,Z433,Z433⟩,Z1301,(R u70 Z1940 70),Z2898⟩,⟨⟨(R u6 Z647 6),Z4019,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1416,(R (R Z2297 u41 41) u61 61),Z3305⟩,⟨⟨Z882,Z4158,Z882,Z882⟩,Z1532,Z2553,Z3564⟩⟩,⟨⟨⟨(R u70 Z276 70),Z3862,(R u70 Z276 70),(R u70 Z276 70)⟩,(R u71 Z1139 71),(R u36 Z1696 36),Z2793⟩,⟨⟨(R u107 Z504 107),Z3951,(R u107 Z504 107),(R u107 Z504 107)⟩,Z1354,(R u71 Z1994 71),(R (R (R Z3078 u44 44) u58 58) u64 64)⟩,⟨⟨(R u7 Z697 7),Z4045,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1456,Z2329,Z3333⟩,⟨(R u115 Z942 115),Z1550,(R u115 Z2639 115),Z3613⟩⟩,⟨⟨⟨(R u71 Z310 71),Z3884,(R u71 Z310 71),(R u71 Z310 71)⟩,Z1176,(R u36 Z1812 36),(R Z2831 u51 51)⟩,⟨⟨Z557,Z3977,Z557,Z557⟩,Z1381,(R (R Z2062 u100 100) u112 112),(R (R Z3183 u58 58) u61 61)⟩,⟨⟨Z751,(R Z4070 u114 114),Z751,Z751⟩,Z1484,(R (R Z2376 u106 106) u112 112),Z3388⟩,⟨Z990,Z1576,(R u36 Z2667 36),Z3661⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u65 Z21 65),Z3675,(R u65 Z21 65),(R u65 Z21 65)⟩,Z1000,Z1585,(R (R Z2699 u100 100) u114 114)⟩,⟨⟨Z315,Z3897,Z315,Z315⟩,Z1187,(R (R u36 Z1824 36) u44 44),Z2836⟩,⟨⟨Z576,Z3982,Z576,Z576⟩,Z1386,(R u121 Z2107 121),(R (R Z3205 u122 122) u125 125)⟩,⟨⟨Z771,Z4076,Z771,Z771⟩,Z1490,Z2382,Z3425⟩⟩,⟨⟨⟨(R u70 (R u65 Z66 65) 70),Z3763,(R u70 (R u65 Z66 65) 70),(R u70 (R u65 Z66 65) 70)⟩,(R Z1051 u69 69),Z1623,(R Z2747 u125 125)⟩,⟨⟨(R u65 Z403 65),Z3913,(R u65 Z403 65),(R u65 Z403 65)⟩,(R u121 Z1258 121),(R Z1900 u69 69),Z2869⟩,⟨⟨Z616,Z4008,Z616,Z616⟩,Z1405,(R u107 Z2214 107),(R (R Z3259 u123 123) u125 125)⟩,⟨⟨Z847,(R Z4133 u114 114),Z847,Z847⟩,Z1516,(R u48 Z2450 48),Z3501⟩⟩,⟨⟨⟨(R Z190 u100 100),Z3825,(R Z190 u100 100),(R Z190 u100 100)⟩,(R u70 Z1097 70),(R u65 Z1673 65),Z2765⟩,⟨⟨Z453,Z3940,Z453,Z453⟩,(R Z1318 u122 122),(R u70 Z1949 70),Z2909⟩,⟨⟨(R u70 Z667 70),Z4029,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1422,Z2306,(R Z3315 u112 112)⟩,⟨⟨Z898,Z4163,Z898,Z898⟩,Z1537,(R (R Z2566 u49 49) u58 58),Z3572⟩⟩,⟨⟨⟨(R u7 Z285 7),Z3873,(R u7 Z285 7),(R u7 Z285 7)⟩,(R u71 Z1150 71),(R u42 (R u36 Z1707 36) 42),(R Z2804 u114 114)⟩,⟨⟨(R u107 Z516 107),Z3962,(R u107 Z516 107),(R u107 Z516 107)⟩,(R Z1370 u123 123),(R u71 Z2003 71),(R (R Z3099 u122 122) u123 123)⟩,⟨⟨(R u71 Z720 71),Z4050,(R u71 Z720 71),(R u71 Z720 71)⟩,Z1466,(R u42 Z2335 42),Z3352⟩,⟨Z963,Z1563,(R (R u115 Z2646 115) u123 123),Z3619⟩⟩⟩,⟨⟨⟨⟨(R u65 Z26 65),Z3712,(R u65 Z26 65),(R u65 Z26 65)⟩,Z1004,Z1604,Z2716⟩,⟨⟨(R u7 (R u6 Z319 6) 7),Z3901,(R u7 (R u6 Z319 6) 7),(R u7 (R u6 Z319 6) 7)⟩,Z1200,Z1866,Z2840⟩,⟨⟨Z580,Z3986,Z580,Z580⟩,Z1390,(R (R (R u42 (R Z2140 u41 41) 42) u44 44) u58 58),(R (R Z3209 u122 122) u125 125)⟩,⟨⟨Z792,Z4085,Z792,Z792⟩,Z1494,(R u48 Z2390 48),Z3433⟩⟩,⟨⟨⟨(R u7 (R u1 Z89 1) 7),Z3778,(R u7 (R u1 Z89 1) 7),(R u7 (R u1 Z89 1) 7)⟩,(R u6 Z1067 6),Z1633,(R Z2752 u125 125)⟩,⟨⟨(R u65 Z411 65),(R Z3925 u114 114),(R u65 Z411 65),(R u65 Z411 65)⟩,Z1269,(R u6 Z1920 6),Z2882⟩,⟨⟨Z625,Z4012,Z625,Z625⟩,Z1409,(R (R u107 Z2221 107) u123 123),Z3292⟩,⟨⟨Z858,Z4138,Z858,Z858⟩,Z1520,(R (R u48 (R Z2460 u44 44) 48) u64 64),Z3510⟩⟩,⟨⟨⟨(R u6 Z258 6),Z3829,(R u6 Z258 6),(R u6 Z258 6)⟩,(R u70 Z1103 70),(R u65 Z1682 65),Z2770⟩,⟨⟨(R Z472 u106 106),Z3944,(R Z472 u106 106),(R Z472 u106 106)⟩,Z1322,Z1958,(R u121 Z2943 121)⟩,⟨⟨(R u70 Z674 70),Z4033,(R u70 Z674 70),(R u70 Z674 70)⟩,Z1430,Z2313,Z3319⟩,⟨⟨(R Z924 u51 51),Z4167,(R Z924 u51 51),(R Z924 u51 51)⟩,Z1541,(R u115 Z2624 115),Z3585⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3877,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u71 Z1156 71),(R (R Z1744 u106 106) u114 114),Z2809⟩,⟨⟨Z533,Z3970,Z533,Z533⟩,(R Z1374 u123 123),(R u48 (R u36 Z2016 36) 48),(R Z3103 u123 123)⟩,⟨⟨(R u71 Z727 71),Z4059,(R u71 Z727 71),(R u71 Z727 71)⟩,(R Z1477 u125 125),(R u48 (R u42 Z2342 42) 48),Z3375⟩,⟨Z976,Z1567,Z2660,Z3651⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3735,(R u65 Z33 65),(R u65 Z33 65)⟩,Z1022,(R Z1611 u64 64),(R (R Z2726 u49 49) u61 61)⟩,⟨⟨(R u71 (R u70 Z345 70) 71),Z3905,(R u71 (R u70 Z345 70) 71),(R u71 (R u70 Z345 70) 71)⟩,Z1212,Z1881,(R u115 Z2845 115)⟩,⟨⟨Z590,Z3990,Z590,Z590⟩,Z1394,(R u107 Z2197 107),(R u59 Z3230 59)⟩,⟨⟨(R u65 Z826 65),Z4089,(R u65 Z826 65),(R u65 Z826 65)⟩,Z1500,(R u107 Z2421 107),Z3439⟩⟩,⟨⟨⟨(R u71 (R u65 Z115 65) 71),Z3801,(R u71 (R u65 Z115 65) 71),(R u71 (R u65 Z115 65) 71)⟩,(R u6 Z1074 6),Z1637,Z2756⟩,⟨⟨Z424,Z3931,Z424,Z424⟩,(R (R Z1294 u25 25) u58 58),Z1926,Z2889⟩,⟨⟨Z633,Z4016,Z633,Z633⟩,Z1413,Z2276,Z3299⟩,⟨⟨Z872,(R Z4150 u114 114),Z872,Z872⟩,Z1526,(R u121 (R u115 Z2529 115) 121),Z3545⟩⟩,⟨⟨⟨(R u70 Z273 70),Z3859,(R u70 Z273 70),(R u70 Z273 70)⟩,(R u7 Z1120 7),Z1693,Z2783⟩,⟨⟨(R Z498 u43 43),Z3948,(R Z498 u43 43),(R Z498 u43 43)⟩,(R Z1343 u25 25),(R u7 Z1978 7),(R u59 (R u57 Z3003 57) 59)⟩,⟨⟨(R u7 Z688 7),(R Z4041 u114 114),(R u7 Z688 7),(R u7 Z688 7)⟩,(R (R Z1451 u25 25) u61 61),(R Z2326 u125 125),Z3324⟩,⟨(R u115 Z933 115),Z1546,(R u115 Z2632 115),Z3596⟩⟩,⟨⟨⟨(R u71 Z303 71),Z3881,(R u71 Z303 71),(R u71 Z303 71)⟩,Z1170,(R u115 Z1784 115),Z2820⟩,⟨⟨(R Z551 u44 44),Z3974,(R Z551 u44 44),(R Z551 u44 44)⟩,Z1378,(R u48 Z2025 48),(R (R (R Z3180 u58 58) u61 61) u64 64)⟩,⟨⟨Z739,Z4063,Z739,Z739⟩,Z1481,(R u42 Z2348 42),Z3384⟩,⟨Z984,Z1572,(R u36 Z2664 36),Z3656⟩⟩⟩,⟨⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z3759,(R u6 (R u1 Z40 1) 6),(R u6 (R u1 Z40 1) 6)⟩,Z1041,Z1617,Z2732⟩,⟨⟨(R (R Z391 u25 25) u41 41),Z3909,(R (R Z391 u25 25) u41 41),(R (R Z391 u25 25) u41 41)⟩,(R u121 Z1251 121),Z1889,(R u115 Z2850 115)⟩,⟨⟨(R Z602 u5 5),(R Z4002 u114 114),(R Z602 u5 5),(R Z602 u5 5)⟩,Z1400,(R u107 Z2205 107),Z3246⟩,⟨⟨(R u65 Z835 65),Z4098,(R u65 Z835 65),(R u65 Z835 65)⟩,Z1511,(R u107 Z2427 107),Z3470⟩⟩,⟨⟨⟨Z141,Z3818,Z141,Z141⟩,(R u70 Z1089 70),(R u1 Z1644 1),Z2760⟩,⟨⟨(R u42 Z434 42),Z3935,(R u42 Z434 42),(R u42 Z434 42)⟩,Z1303,(R u70 Z1941 70),Z2903⟩,⟨⟨(R u6 Z650 6),Z4023,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1417,(R (R Z2299 u41 41) u61 61),Z3308⟩,⟨⟨(R Z894 u114 114),Z4159,(R Z894 u114 114),(R Z894 u114 114)⟩,Z1533,Z2560,Z3566⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3863,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u71 Z1142 71),(R u42 Z1698 42),Z2794⟩,⟨⟨Z506,Z3952,Z506,Z506⟩,Z1356,(R u71 Z1997 71),Z3095⟩,⟨⟨(R u7 Z704 7),Z4046,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1457,(R u48 (R u42 Z2330 42) 48),Z3335⟩,⟨Z945,Z1559,(R (R u115 Z2641 115) u123 123),Z3615⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3885,(R u71 Z311 71),(R u71 Z311 71)⟩,Z1178,(R u36 Z1818 36),(R Z2832 u51 51)⟩,⟨⟨Z563,Z3978,Z563,Z563⟩,Z1382,(R (R Z2063 u100 100) u112 112),(R (R Z3184 u58 58) u64 64)⟩,⟨⟨(R u48 Z752 48),Z4072,(R u48 Z752 48),(R u48 Z752 48)⟩,Z1485,(R (R Z2377 u106 106) u112 112),Z3390⟩,⟨Z992,Z1578,(R u115 Z2678 115),Z3663⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
