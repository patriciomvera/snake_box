import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1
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
private def s2082954 : Store4 := (node (node (node (node (node (lf 286725) (lf 1515577) (lf 7584194637) (lf 13422362641)) (node (lf 10134659219) (lf 13356277955) (lf 3350935) (lf 126458065109076)) (node (lf 14966579351) (lf 53331750395977) (lf 3408201) (lf 14966579351)) (node (lf 10994736874783114616866) (lf 14832804045) (lf 3416479) (lf 10994736874783114616866))) (node (node (lf 565253) (lf 8120639529) (lf 1974385) (lf 10201284632)) (node (lf 1677910035) (lf 6912811079) (lf 3490067) (lf 1677910035)) (node (lf 11208532131) (lf 6107586579) (lf 3490135) (lf 11208532131)) (node (lf 7449485359) (lf 1585320401457348640) (lf 14227767301) (lf 7449485359))) (node (node (lf 7379382255801213173892) (lf 11584834534455803985946) (lf 679987) (lf 100067638165556)) (node (lf 7969822190145161576596) (lf 128107132035269) (lf 3375401) (lf 7969822190145161576596)) (node (lf 56628540153895) (lf 188022797254726) (lf 3506533) (lf 56628540153895)) (node (lf 1080961229026328720) (lf 195720318058532) (lf 11274616839) (lf 1080961229026328720))) (node (node (lf 1695879) (lf 516155) (lf 901214) (lf 136351656640566)) (node (lf 12684861595) (lf 8707854109071898132676) (lf 3408183) (lf 12684861595)) (node (lf 10920724719606218129416) (lf 12765570287955625001034) (lf 3359091) (lf 10920724719606218129416)) (node (lf 101716973625493) (lf 128108608430249) (lf 15436144742) (lf 101716973625493)))) (node (node (node (lf 1335429) (lf 3825655849) (lf 1957999) (lf 15033171985)) (node (lf 46732801122323) (lf 5704818755) (lf 3514795) (lf 15435874394)) (node (lf 2214846489) (lf 101553901350691461298487312) (lf 3195211) (lf 2214846489)) (node (lf 3288703013) (lf 6510338139) (lf 10200743941) (lf 3288703013))) (node (node (lf 1613957) (lf 101717107974297) (lf 13577312605488510795824) (lf 131951596797976)) (node (lf 100615582834835) (lf 127007083520195) (lf 3375385) (lf 100615582834835)) (node (lf 3557072931) (lf 1531274456545771540) (lf 3440987) (lf 3557072931)) (node (lf 12819243183) (lf 9445746397716005191888) (lf 15033171973) (lf 12819243183))) (node (node (lf 630801) (lf 4094124085) (lf 25233924152) (lf 12080332852)) (node (lf 50031738740763) (lf 8560262142083443753096) (lf 3506473) (lf 50031738740763)) (node (lf 127005875314855) (lf 123709622493385) (lf 3506535) (lf 127005875314855)) (node (lf 3557187603) (lf 1612345298024710182) (lf 12214255623) (lf 3557187603))) (node (node (lf 927837191354318982) (lf 4228341815) (lf 7382745150) (lf 15033172026)) (node (lf 14832345237) (lf 7449731147) (lf 3522871) (lf 14832345237)) (node (lf 128104984289447) (lf 1810525) (lf 3506547) (lf 128104984289447)) (node (lf 103366241058964) (lf 136904835670185) (lf 16107233392) (lf 103366241058964)))) (node (node (node (lf 1597575) (lf 66524279136281) (lf 7449960551) (lf 16107044881)) (node (lf 99516071190675) (lf 112713432342723) (lf 3195149) (lf 126458870415456)) (node (lf 6509830173) (lf 696403) (lf 3375445) (lf 6509830173)) (node (lf 90673421238059478307651620) (lf 6376087583) (lf 12080021509) (lf 90673421238059478307651620))) (node (node (lf 581639) (lf 136901614297241) (lf 9445818464107210014928) (lf 11274764328)) (node (lf 10330428900450345598996) (lf 40136939708425) (lf 3490073) (lf 10330428900450345598996)) (node (lf 3557138469) (lf 119311307415701) (lf 3408225) (lf 3557138469)) (node (lf 16040583343) (lf 843875) (lf 868357) (lf 16040583343))) (node (node (lf 1679533) (lf 4094074925) (lf 140754200363224) (lf 136351522422836)) (node (lf 1286173) (lf 12175328519692063694914) (lf 3277107) (lf 1286173)) (node (lf 8486285992611741450374) (lf 136903762026649) (lf 3285391) (lf 8486285992611741450374)) (node (lf 92484965266054652776169490) (lf 1071984270166769830) (lf 13422878792) (lf 92484965266054652776169490))) (node (node (lf 663569) (lf 4228259873) (lf 17248952545) (lf 16643981370)) (node (lf 4228112407) (lf 14966989007) (lf 3522875) (lf 4228112407)) (node (lf 8560118009301034123428) (lf 51133398294605) (lf 3408249) (lf 8560118009301034123428)) (node (lf 11437233557518980268054) (lf 61030211084331) (lf 10201735192) (lf 11437233557518980268054)))) (node (node (node (lf 873787397950718084) (lf 31339638497305) (lf 110620845065368920025317422) (lf 100065759117336)) (node (lf 117110136316053) (lf 918844288368394372) (lf 3244303) (lf 136354877866086)) (node (lf 725166411895472272) (lf 745555) (lf 3490133) (lf 725166411895472272)) (node (lf 15906250925) (lf 778271) (lf 475141) (lf 15906250925))) (node (node (lf 1630343) (lf 136901614182553) (lf 9445818464106941382832) (lf 123156577386536)) (node (lf 119307817394327) (lf 1477224663142154248) (lf 3178785) (lf 119307817394327)) (node (lf 774711505958748292) (lf 118761551593620) (lf 3375461) (lf 774711505958748292)) (node (lf 7583703081) (lf 7181492323) (lf 16643981317) (lf 7583703081))) (node (node (lf 647185) (lf 103915929829532) (lf 1153058409375531192) (lf 12214550582)) (node (lf 2214830101) (lf 5436448837) (lf 3473717) (lf 2214830101)) (node (lf 10920724719606218145828) (lf 136903761928345) (lf 3441009) (lf 10920724719606218145828)) (node (lf 11363446580124630417428) (lf 132506789404873) (lf 1106010) (lf 11363446580124630417428))) (node (node (lf 1812111379) (lf 1441185969377509408) (lf 3195139) (lf 126457259802696)) (node (lf 12819112095) (lf 16040845519) (lf 3547567) (lf 12819112095)) (node (lf 8560118009301034107016) (lf 15101305045) (lf 3506553) (lf 8560118009301034107016)) (node (lf 104465954168982) (lf 1941613) (lf 12214255633) (lf 104465954168982))))) (node (node (node (node (lf 548883) (lf 3825655861) (lf 7584194605) (lf 14227767313)) (node (lf 84672462880915) (lf 111063963566275) (lf 3416479) (lf 14227947604)) (node (lf 14966841503) (lf 62127843418185) (lf 3424585) (lf 14966841503)) (node (lf 11678351531) (lf 14832803997) (lf 3383707) (lf 11678351531))) (node (node (lf 1122437) (lf 8120639513) (lf 62129856946225) (lf 123155503644696)) (node (lf 2080579607) (lf 6912794691) (lf 3178773) (lf 2080579607)) (node (lf 93469629776035) (lf 1744981) (lf 3539287) (lf 93469629776035)) (node (lf 7449468971) (lf 1585320401457250336) (lf 14228168788) (lf 7449468971))) (node (node (lf 7379454313395251101828) (lf 11584825526706189451290) (lf 203416228479026) (lf 12080070708)) (node (lf 7969822186296669536392) (lf 128107668906181) (lf 3408169) (lf 7969822186296669536392)) (node (lf 88859811120685952352403462) (lf 188022797254678) (lf 3408231) (lf 88859811120685952352403462)) (node (lf 3691421747) (lf 1892455) (lf 11275395112) (lf 3691421747))) (node (node (lf 1433759) (lf 516151) (lf 901182) (lf 13422362682)) (node (lf 10805813397) (lf 5436465223) (lf 3424567) (lf 10805813397)) (node (lf 97318121824421) (lf 12765570287955625000986) (lf 3391859) (lf 97318121824421)) (node (lf 103366442524836) (lf 136905372803273) (lf 868359) (lf 103366442524836)))) (node (node (node (lf 1597573) (lf 3825655833) (lf 7584211051) (lf 15033573472)) (node (lf 46732801155093) (lf 5167980613) (lf 3547567) (lf 868442)) (node (lf 6509830175) (lf 132506252353743) (lf 3457357) (lf 6509830175)) (node (lf 7315267629) (lf 794719) (lf 10201636888) (lf 7315267629))) (node (node (lf 73735) (lf 136901614297269) (lf 1657386792661942320) (lf 136349643374616)) (node (lf 100615985488019) (lf 127007486189767) (lf 3408153) (lf 100615985488019)) (node (lf 29140078370853) (lf 1531270608053633044) (lf 3539291) (lf 29140078370853)) (node (lf 16040468655) (lf 8302034753247350751392) (lf 15033475168) (lf 16040468655))) (node (node (lf 630829) (lf 4094124077) (lf 25233924152) (lf 123157382692916)) (node (lf 50031738707987) (lf 1663051) (lf 3195179) (lf 50031738707987)) (node (lf 127005875298467) (lf 136904298930389) (lf 3539303) (lf 127005875298467)) (node (lf 3959873587) (lf 131407277777063) (lf 12214919222) (lf 3959873587))) (node (node (lf 139273) (lf 4228341807) (lf 7382745150) (lf 15435874362)) (node (lf 4228128799) (lf 7449731143) (lf 3359035) (lf 4228128799)) (node (lf 128104984289445) (lf 53332555817045) (lf 3539315) (lf 128104984289445)) (node (lf 1499191) (lf 1117024664621465800) (lf 16643981319) (lf 1499191)))) (node (node (node (lf 1335443) (lf 3825639465) (lf 7449960527) (lf 16643981329)) (node (lf 117110136283283) (lf 117111478853827) (lf 3244301) (lf 15033253984)) (node (lf 6509830169) (lf 6107603027) (lf 3391829) (lf 6509830169)) (node (lf 12684992683) (lf 6376087631) (lf 12080685108) (lf 12684992683))) (node (node (lf 1122439) (lf 101716973658265) (lf 9445818464107210014896) (lf 109962437656616)) (node (lf 10330428896601853558792) (lf 1477224663142154308) (lf 3522841) (lf 10330428896601853558792)) (node (lf 88253503491431971867082756) (lf 121510330671253) (lf 3440993) (lf 88253503491431971867082756)) (node (lf 1450033) (lf 876643) (lf 1089642) (lf 1450033))) (node (node (lf 918828892453732484) (lf 4094074909) (lf 140754200363192) (lf 12214288438)) (node (lf 1946378261) (lf 13826097355) (lf 3375413) (lf 1946378261)) (node (lf 1384489) (lf 136904298930377) (lf 3309935) (lf 1384489)) (node (lf 1482805) (lf 127558852591782) (lf 14227767303) (lf 1482805))) (node (node (lf 1187977) (lf 4094042145) (lf 141303956250849) (lf 116561655005256)) (node (lf 86441664369572614550798358) (lf 16040730831) (lf 3408193) (lf 86441664369572614550798358)) (node (lf 8560081976655523119240) (lf 51133398294557) (lf 3424633) (lf 8560081976655523119240)) (node (lf 11437260579666835849238) (lf 61030076801067) (lf 11274616849) (lf 11437260579666835849238)))) (node (node (node (lf 73733) (lf 66524279119913) (lf 132507192058063) (lf 10201022488)) (node (lf 117110136348821) (lf 1630279) (lf 3260687) (lf 16643981418)) (node (lf 1008894837821505680) (lf 680003) (lf 3359063) (lf 1008894837821505680)) (node (lf 12684992677) (lf 14966964382) (lf 1089594) (lf 12684992677))) (node (node (lf 40134926082057) (lf 1116994424494424216) (lf 9445818463007429755056) (lf 126455112319016)) (node (lf 119309428072601) (lf 1477224663142137864) (lf 3178789) (lf 119309428072601)) (node (lf 1368103) (lf 120960574849172) (lf 3391845) (lf 1368103)) (node (lf 91882494582086001678942224) (lf 195720318304324) (lf 16644087928) (lf 91882494582086001678942224))) (node (node (lf 9961593105864873607174) (lf 1564735) (lf 1941693) (lf 123157516910646)) (node (lf 6241394717) (lf 7315497029) (lf 3506485) (lf 6241394717)) (node (lf 10920688686960707141640) (lf 1008925627771322520) (lf 3457393) (lf 10920688686960707141640)) (node (lf 11363464596172608667668) (lf 132506789404841) (lf 15033171975) (lf 11363464596172608667668))) (node (node (lf 3422740499) (lf 1441184869865881632) (lf 3219847) (lf 13422641224)) (node (lf 14966595743) (lf 1712209) (lf 3490115) (lf 14966595743)) (node (lf 58827831877675) (lf 123709890928797) (lf 3539321) (lf 58827831877675)) (node (lf 101167352037526) (lf 7584194667) (lf 12215001142) (lf 101167352037526))))) (node (node (node (node (lf 9518817198302440767492) (lf 31339772813353) (lf 16175177933) (lf 737297)) (node (lf 1220629) (lf 1613893) (lf 3449251) (lf 136353669906516)) (node (lf 8191210140627843104918) (lf 62128917192777) (lf 3457353) (lf 8191210140627843104918)) (node (lf 1417261) (lf 1826911) (lf 57349) (lf 1417261))) (node (node (lf 1220741) (lf 66524279021593) (lf 62129856716849) (lf 126454038577176)) (node (lf 3691192343) (lf 6912860231) (lf 3227925) (lf 3691192343)) (node (lf 1351717) (lf 46734814781461) (lf 3359067) (lf 1351717)) (node (lf 7449600047) (lf 123710025179345) (lf 737285) (lf 7449600047))) (node (node (lf 237585) (lf 11584834533905444192282) (lf 2039929) (lf 109963242962996)) (node (lf 7969822190145161560200) (lf 8560226109437932765320) (lf 3424553) (lf 7969822190145161560200)) (node (lf 100616656707747) (lf 188021991850006) (lf 3424615) (lf 100616656707747)) (node (lf 3959857203) (lf 1612349146651181126) (lf 12080021511) (lf 3959857203))) (node (node (lf 1695903) (lf 516143) (lf 770110) (lf 14227767354)) (node (lf 12684894365) (lf 6376005711) (lf 3473719) (lf 12684894365)) (node (lf 92919941079177) (lf 12765570287955624935450) (lf 3424627) (lf 92919941079177)) (node (lf 103366442524820) (lf 136905372803241) (lf 1106026) (lf 103366442524820)))) (node (node (node (lf 1204359) (lf 8120639543) (lf 7584211047) (lf 15435874321)) (node (lf 46732801187861) (lf 5704851525) (lf 3383707) (lf 16107044954)) (node (lf 2214830105) (lf 132506252353741) (lf 3178833) (lf 2214830105)) (node (lf 4094009381) (lf 6510338127) (lf 11274616837) (lf 4094009381))) (node (node (lf 188423) (lf 101717107875993) (lf 1657386792527724592) (lf 98967321215016)) (node (lf 711652314142883974) (lf 927851487757353094) (lf 3424537) (lf 711652314142883974)) (node (lf 3020234789) (lf 12544200348022960848916) (lf 3195229) (lf 3020234789)) (node (lf 12819226791) (lf 9445746397716005126304) (lf 15435874309) (lf 12819226791))) (node (node (lf 9887797121271134814212) (lf 4094124061) (lf 25233924152) (lf 126455917625396)) (node (lf 10404224882845128286226) (lf 58829979623499) (lf 3457325) (lf 10404224882845128286226)) (node (lf 127005875364007) (lf 123709622493337) (lf 3359083) (lf 127005875364007)) (node (lf 3959840803) (lf 130857454854342) (lf 1105978) (lf 3959840803))) (node (node (lf 270353) (lf 12819218590) (lf 17249018097) (lf 868410)) (node (lf 6375612447) (lf 7449862223) (lf 3391803) (lf 6375612447)) (node (lf 128105521225897) (lf 53332555817037) (lf 3252619) (lf 128105521225897)) (node (lf 11437260579666835947558) (lf 1117020816129196200) (lf 16644104312) (lf 11437260579666835947558)))) (node (node (node (lf 1597587) (lf 3825639449) (lf 7449960495) (lf 92369177608216)) (node (lf 99516339658901) (lf 117111747289283) (lf 3162383) (lf 136354475212896)) (node (lf 87046200935750735069642768) (lf 5704933443) (lf 3424597) (lf 87046200935750735069642768)) (node (lf 11879686309) (lf 6376087583) (lf 12214255621) (lf 11879686309))) (node (node (lf 1237127) (lf 136901614280873) (lf 8892402629997261095088) (lf 116559507521576)) (node (lf 10330428900450345598984) (lf 12101424440460528091144) (lf 3195163) (lf 10330428900450345598984)) (node (lf 99517145063587) (lf 120960776315076) (lf 3490145) (lf 99517145063587)) (node (lf 3288719401) (lf 811075) (lf 16107044869) (lf 3288719401))) (node (node (lf 253969) (lf 12685058221) (lf 140754200232120) (lf 109963377180726)) (node (lf 4093878299) (lf 13826089154) (lf 3391797) (lf 4093878299)) (node (lf 22542605918217) (lf 123709622395033) (lf 3342703) (lf 22542605918217)) (node (lf 11363464596172608782372) (lf 130857387475110) (lf 14228185172) (lf 11363464596172608782372))) (node (node (lf 1319057) (lf 1441185969646010416) (lf 3162371) (lf 13422510152)) (node (lf 10805829787) (lf 16040714443) (lf 3440961) (lf 10805829787)) (node (lf 8560118005452542083208) (lf 12839366271999406669852) (lf 3449251) (lf 8560118005452542083208)) (node (lf 105015777091751) (lf 13355938164705535475786) (lf 12080021521) (lf 105015777091751)))) (node (node (node (lf 172037) (lf 66524279119897) (lf 132507192058031) (lf 109961363914776)) (node (lf 7822122132367603810436) (lf 4899528771) (lf 3293455) (lf 136355548954736)) (node (lf 1335331) (lf 679955) (lf 3408215) (lf 1335331)) (node (lf 15906218149) (lf 1843297) (lf 13422362629) (lf 15906218149))) (node (node (lf 110512261243017) (lf 11584834534455804051498) (lf 811091) (lf 11275157544)) (node (lf 6789122479188201341064) (lf 128107132035271) (lf 3211559) (lf 6789122479188201341064)) (node (lf 56627600613411) (lf 6376022087) (lf 3424613) (lf 56627600613411)) (node (lf 132503030849705) (lf 195720318304292) (lf 10200743943) (lf 132503030849705))) (node (node (lf 1302663) (lf 4228341815) (lf 140753327849660) (lf 126456051843126)) (node (lf 4093878293) (lf 100344827939109294114947140) (lf 3522869) (lf 4093878293)) (node (lf 10920724715757726105608) (lf 1117015867454455960) (lf 3482023) (lf 10920724715757726105608)) (node (lf 103916265447589) (lf 136904835915977) (lf 15033491552) (lf 103916265447589))) (node (node (lf 3422773267) (lf 5033746499) (lf 3227907) (lf 136352864600136)) (node (lf 12819095707) (lf 53331750412361) (lf 3227975) (lf 12819095707)) (node (lf 58827831894059) (lf 15101305037) (lf 3187075) (lf 58827831894059)) (node (lf 855785096552431766) (lf 7315742797) (lf 475153) (lf 855785096552431766))))) (node (node (node (node (lf 1204357) (lf 31339772813337) (lf 16175177901) (lf 1187930)) (node (lf 29138736029715) (lf 46734143692867) (lf 3482023) (lf 15033172058)) (node (lf 1318945) (lf 101553901283135817486237712) (lf 3490121) (lf 1318945)) (node (lf 3288703019) (lf 6510338139) (lf 139269) (lf 3288703019))) (node (node (lf 1351813) (lf 101717107974313) (lf 13577312605488510795824) (lf 10201415704)) (node (lf 84022336846697872777953286) (lf 98531217785703672605851654) (lf 3277079) (lf 84022336846697872777953286)) (node (lf 29139809902627) (lf 1531274456545771588) (lf 3391835) (lf 29139809902627)) (node (lf 11879702695) (lf 123709890961617) (lf 1089626) (lf 11879702695))) (node (node (lf 368657) (lf 1548349) (lf 3080313) (lf 116560312827956)) (node (lf 50031738724379) (lf 8560262142083443769480) (lf 3457321) (lf 50031738724379)) (node (lf 100617059377319) (lf 188022797156374) (lf 3457383) (lf 100617059377319)) (node (lf 3557187619) (lf 1612349146651181094) (lf 12080701492) (lf 3557187619))) (node (node (lf 1695919) (lf 516127) (lf 7382745150) (lf 737338)) (node (lf 12684861589) (lf 7449747535) (lf 3506487) (lf 12684861589)) (node (lf 128104447402149) (lf 12765570287405265141786) (lf 3473779) (lf 128104447402149)) (node (lf 101167217803412) (lf 132506789159081) (lf 16107044871) (lf 101167217803412)))) (node (node (node (lf 1335431) (lf 31339772715033) (lf 7584210991) (lf 868369)) (node (lf 83417800140907063963435012) (lf 5704884293) (lf 3178765) (lf 16643981402)) (node (lf 53328528777241) (lf 132506252353737) (lf 3342673) (lf 53328528777241)) (node (lf 7315365933) (lf 778331) (lf 11275378728) (lf 7315365933))) (node (node (lf 319495) (lf 136901614297257) (lf 132507192107217) (lf 100066832859176)) (node (lf 819742003734659206) (lf 1646665) (lf 3473689) (lf 819742003734659206)) (node (lf 3557105701) (lf 1531274456545656852) (lf 3318163) (lf 3557105701)) (node (lf 16040452263) (lf 9445746396616225063072) (lf 15436128358) (lf 16040452263))) (node (node (lf 1679517) (lf 33539064504365) (lf 141303956054201) (lf 12080463924)) (node (lf 10404368998033204142098) (lf 58829979607107) (lf 3178801) (lf 10404368998033204142098)) (node (lf 6715398561535624495238) (lf 136903762026697) (lf 3391851) (lf 6715398561535624495238)) (node (lf 3959840787) (lf 130857454854310) (lf 13422362631) (lf 3959840787))) (node (node (lf 401425) (lf 4228358193) (lf 17249018081) (lf 16107044922)) (node (lf 4228112411) (lf 14027448519) (lf 3440955) (lf 4228112411)) (node (lf 6789194545579406164104) (lf 53332555816989) (lf 3375481) (lf 6789194545579406164104)) (node (lf 11437260579666835947542) (lf 61030211084363) (lf 10200743953) (lf 11437260579666835947542)))) (node (node (node (lf 1597603) (lf 8120639541) (lf 7449927727) (lf 98966247473176)) (node (lf 117108525703317) (lf 117111747322053) (lf 3211535) (lf 15435907174)) (node (lf 123705863954589) (lf 5704933395) (lf 3473749) (lf 123705863954589)) (node (lf 12685025453) (lf 778319) (lf 12214902838) (lf 12685025453))) (node (node (lf 1368199) (lf 136901614280857) (lf 9445818464107209818288) (lf 11275026472)) (node (lf 10330428900450345582600) (lf 1477220814650114056) (lf 3522847) (lf 10330428900450345582600)) (node (lf 99517413531813) (lf 120960776315028) (lf 3514795) (lf 99517413531813)) (node (lf 3288703017) (lf 811043) (lf 16107217008) (lf 3288703017))) (node (node (lf 385041) (lf 12685058205) (lf 136904768684216) (lf 116560447045686)) (node (lf 6241361947) (lf 1679437) (lf 3424565) (lf 6241361947)) (node (lf 89462576903014139050622984) (lf 136904298930329) (lf 3408241) (lf 89462576903014139050622984)) (node (lf 11363464596172608782356) (lf 136905372803303) (lf 737287) (lf 11363464596172608782356))) (node (node (lf 1450129) (lf 1441185969646010400) (lf 3187075) (lf 123158724870216)) (node (lf 10805829783) (lf 16040714439) (lf 3522881) (lf 10805829783)) (node (lf 8560118009301034123400) (lf 123709890928845) (lf 3473785) (lf 8560118009301034123400)) (node (lf 104465954168998) (lf 13355938164705535475754) (lf 12080783412) (lf 104465954168998)))) (node (node (node (lf 303109) (lf 3825541145) (lf 131407076245678) (lf 116558433779736)) (node (lf 1237015) (lf 56630151028807) (lf 3326223) (lf 1237015)) (node (lf 6644129827) (lf 6107586627) (lf 3473751) (lf 6644129827)) (node (lf 4228259887) (lf 1585320401457348688) (lf 13422862408) (lf 4228259887))) (node (node (lf 6198790635083801870468) (lf 11584834534455804051482) (lf 811059) (lf 136350717116456)) (node (lf 7969714099905612644488) (lf 119310502125705) (lf 3227943) (lf 7969714099905612644488)) (node (lf 56628003282983) (lf 6375923735) (lf 3457381) (lf 56628003282983)) (node (lf 797232803100295312) (lf 195719646969892) (lf 10201653272) (lf 797232803100295312))) (node (node (lf 1433735) (lf 4228341791) (lf 7449862207) (lf 12214681654)) (node (lf 6241624093) (lf 14027432139) (lf 3359031) (lf 6241624093)) (node (lf 10920724719606218145800) (lf 52232909905947) (lf 3539313) (lf 10920724719606218145800)) (node (lf 103916265447573) (lf 136904835915945) (lf 15435874311) (lf 103916265447573))) (node (node (lf 82814444134824463330082835) (lf 97322144410151951708749891) (lf 3260675) (lf 14227816532)) (node (lf 12819095703) (lf 62128917192783) (lf 3375433) (lf 12819095703)) (node (lf 58827831861283) (lf 15101304989) (lf 3219847) (lf 58827831861283)) (node (lf 104465886920854) (lf 7315742765) (lf 1187898) (lf 104465886920854))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (w 0x1a7e10682170c81 0x11242b085830add 0x125c02d46a18886 0x11e42bf84968d47) (w 0x118a352c00500b6 0x15f428646a784d2 0x160c26f46a9892a 0x11d42be848e89bf)) (q (w 0x12355c005009a 0x11ec248447588ea 0x125e24b8491809a 0x7ba356c14103d9) (w 0x121c29f46af814a 0x151a359c3bb0d63 0x1ade27286b58aba 0x1ae629d85810ae1))) (q (q (w 0x153235dc1b100d1 0xbdc35d454d8b06 0x11e41da800485ef 0xc4c22143b588f6) (w 0x1aee14683be88f7 0x1af615b82e30575 0x1af235fc22b03f5 0x13f235ec0210036)) (q (w 0x15dc22644fd8ada 0x122428346c1890e 0xefa362c2b70d87 0x1b0426346c78a76) (w 0x7c00e81d88d83 0xbac23046c9838a 0x15bc22646cb8682 0x13ae24684ea8d9b)))) (q (q (q (w 0x50c24c856d097d 0x161c000858500b6 0x12fe2ae85768003 0x15622c2c3b1077d) (w 0x118a2c3c5730aea 0x11cc2da86cf881a 0x1b4e35884d88da3 0xec40ec86d5877e)) (q (w 0x1b6611a84568daf 0x136a36dc5810a25 0x1b7e28c86dd8a6e 0x145e29f855d0a2d) (w 0x120c36346e18656 0x1b8e24485188d8f 0x1372372c22703f5 0x10241e744dd8916))) (q (q (w 0x12fe25f84c68dcf 0x7c00d86c102b9 0xe2423246e98b1a 0x1bb624185428dd7) (w 0x1632363c6c70985 0x89c37446ef82ba 0x134c2c185608dd3 0x121c26346f18886)) (q (w 0x11941c785a48de7 0x1bde11581f88deb 0x16b237cc3110655 0xadc2c682a10292) (w 0x130c280815d0df7 0xc4419585130906 0xd2c1a985a10b3a 0x6c35f822b08aa))))) (q (q (q (q (w 0x1bf6010801f003a 0x1bfe0ec81c50b31 0x1be6010801d0df1 0x1632380c38f08c9) (w 0x11920abc22f02ae 0x15fc25a47038716 0x11941768462896b 0x12142b984488e0b)) (q (w 0x15d427a470789ea 0x12142b947098ae6 0x1c3614b83348e17 0x15e4258c5370961) (w 0x101c029470f816e 0x1c4e2c0853a8e23 0x112a38ac58109a9 0x1bba38bc4890af2))) (q (q (w 0x1bbe00f801b07d2 0x1152173c2e708c1 0xf5c22847198456 0x1c7624285328e37) (w 0x2dc0ed87150955 0x1c7e00f801d0036 0x582390c1490dc9 0x16b40dc83b10d8e)) (q (w 0xf8c1ee858d0b6a 0x6c22a8451045e 0x1bf2363c021003e 0x167237ec6bf0276) (w 0x114c377815d0df6 0x6c35f822b0276 0xf3a377c021003e 0x10341e346fb8292)))) (q (q (q (w 0xec41e447238762 0x16b42ce82a10e4b 0x1c9e09d814907d2 0x1522394c3b10789) (w 0x167439382a10d8a 0x52422985ad07d2 0x87c2c8858d0d7e 0x804010801b042a)) (q (w 0x1c4620287108d8b 0x1c9e010801f0b09 0x111c2b884830a76 0x1b8435d472b8b5a) (w 0x13162ba84c48e5b 0x14c628985810a61 0x5740f181670b19 0x4ec22b8277048e))) (q (q (w 0x1bdc35f822b04b6 0x55a397c01f0036 0xbfc20681f90002 0x118412d826504de) (w 0x16d41c584650746 0x1cbc2c8871f08da 0x14cc27a8595003e 0x121c26384ad090a)) (q (w 0x6c00e80b7095e 0x96c38141578226 0x55c22781f904df 0x11bc2d441578b2a) (w 0xa84000415782ae 0xadc0ae8161036a 0x8bc2ce858d0d7a 0x8400f84550d8e)))))) (q (q (q (q (q (w 0x121c28284c70b2a 0x6c00e80b7095e 0x16b429f87268003 0x16d426c83d7090e) (w 0x7413981b903b6 0xcbc2d04273803e 0xbec1d7836906f2 0x122428985070576)) (q (w 0x58426184c90906 0x8bc2ce858d04e6 0x6c22a84510d8e 0x1644010801f003a) (w 0x44c2d481070e32 0x1662000c5950002 0x1bbc2c8871f0492 0x12bc24384c70a0a))) (q (q (w 0x9ce00e801b016e 0x146424484db0dfd 0x168437e85910df2 0x9cc08985a90696) (w 0x55c000801f003a 0x27c05285950146 0x55e10a85908003 0x16b413786d10b51)) (q (w 0x96c10f858d0292 0x1b140ab86f70d7e 0x2942ca809f0002 0x16c240849e8003) (w 0x7e409d86e882af 0xb94173426f83fe 0xb960a4872a84e7 0x1644137825b0de9)))) (q (q (q (w 0x16e40528595013e 0x120c26a86ff0002 0x7c00e844b0ae2 0x1b92137c0010b72) (w 0x8742c6859105ca 0x2942ca826f044a 0x604f80010b72 0x119210ec5830a35)) (q (w 0xb961c5826f84c6 0x118a173c23708a9 0x1b6c2b842ff84c6 0x121c2bb8446865f) (w 0x1024231444f8a0a 0x121e2ae85048903 0x112a244c6b9088d 0xec05b449f842e))) (q (q (w 0x131e20e8438895f 0x119a26ac37f00a5 0x14bc2a9446784c2 0x127602d8419093a) (w 0x75a282c517064d 0xa841a045078116 0x11d623b84748a27 0xeea23bc6e10775)) (q (w 0x22c1944517851a 0x123c026451b8622 0x14be0a481fe891f 0xd1229fc411078d) (w 0x62413a4553814a 0x125c02d418d831a 0x164613181ec892f 0x11e22cac11304f5))))) (q (q (q (q (w 0x96c0ff44798afe 0xecc1fd83ba8b3b 0x16d604281e68b43 0x1af61eb846d08a5) (w 0xecc1fe828f0775 0x1b1e0a083c88d8b 0x7ba368c47108b9 0xeea374c0a504ba)) (q (w 0x78a377c3fd0516 0x96c23146f58456 0x9740e586ae8def 0x1bf610f80b68df3) (w 0x1216242853d0779 0x1b82245c48b09ed 0x1baa27bc517051a 0xecc1de451784c2))) (q (q (w 0x120c29d83bc8dff 0x1182241c44b0ae2 0x984231453b8816 0x1c9e18886a08e3f) (w 0xca2244c4890779 0x8d422943298622 0x1cbe10e84d28e57 0xc9a398c311064d)) (q (w 0x1cbc0eb4733851a 0x1c5e38b85208e5f 0x2941a147358686 0x1ce60dc815e8e6f) (w 0x158a2b9c71d0ae5 0x110a38ec51d0b02 0x139a246c48d0ac2 0x8fa2b0c5210a6e)))) (q (q (q (w 0x984232473b8492 0x1aea2ffc5ff0e7b 0x1b4e09781d50da6 0x138a2a2c5750a89) (w 0x103423044e38aea 0x1bb637685628e7f 0x111a3a0c141078d 0xa1419c45738ae6)) (q (w 0x4bc0ea4339810a 0x1d1604c80c48e87 0x118229ac5370a69 0x102421b47478822) (w 0x15742a383c48e93 0xa842a3c3410a3e 0x126624c805a8e97 0x17fe303838f0bfd))) (q (q (w 0x1cdc131856103dd 0x1bfa0f7c0a50416 0xa84394474d87f6 0x146436e81d68e53) (w 0x111c19783268a33 0x156e2ae855a865f 0x13a236ec6b50a3d 0x15d428144e989f2)) (q (w 0x12b62ba84ac8a07 0x145229ec5750a79 0x6e421645158aea 0x1d460e281d48e9f) (w 0x29c24d8551094d 0x1c741a040a780b6 0x1acc2b3449b8886 0x12562be8494894f))))))) (q (q (q (q (q (q (w 0xa8422186ed0789 0xec41d98696878b 0xa34253847a8afb 0x7140e1865288f7) (w 0x1a5e1898732894f 0x1caa2b1c5630885 0x9740f646b387ca 0x272376c2090396)) (q (w 0x1c760f381e301ce 0x14a1bec37d09a9 0x11921c1c3830702 0x5240fb44d58732) (w 0x1d5618c867e8ea7 0x16a3abc38908c1 0x187a354c3070d52 0x11e40024759814a))) (q (q (w 0x7c42b0834688f3 0x1d6e0e180a5040e 0x1d761c783190681 0x153a02dc49500b5) (w 0x15d426b44958b02 0x153e01e82c689af 0xbce21982f30875 0xa62013c0270271)) (q (w 0xdc0a840298052 0x46e03a811a8273 0x2ba0a8c0770381 0xdc0a740af806a) (w 0x2b601a80ac829f 0x1020e0c03905ed 0xcc01f40418066 0x1d603a8118807f)))) (q (q (q (w 0x27203bc077037d 0xcc0214025804a 0x27601c82ac8087 0xc1a047c01d011d) (w 0x1c4184411980e2 0xa6601882a6837f 0x4ca0a1c02f0285 0x1b408a401f803e)) (q (w 0x4ce03781ba822b 0x120ddc3b308f5 0x11fc00242a788fa 0x136249804c800b) (w 0x3ca03fc4a100fd 0x13340c840f3896e 0x74626881d08323 0xb7213fc4fb04fd))) (q (q (w 0x159c22142ad8a16 0xbde2b2844285bb 0x110a183c5690885 0x15740c843098ad6) (w 0xab62ae82ac8323 0x1fa221c5370a41 0x14dc13f407f8a6e 0x11ee27c84b284ff)) (q (w 0x3ca23ec4f909e1 0x160c29240f389f2 0x124e2c084ec88ff 0x158a250c5810a4d) (w 0x15d417b44b38b02 0x12de2bf84ca85ef 0x14b2265c57f0a11 0x15b425244cd8afe))))) (q (q (q (q (w 0xa9e2b682a6894b 0x62002c5510009 0x18400c4035806a 0xce019801880c3) (w 0x6201bc0370031 0x17400c40398072 0x17e02f801880bb 0x62268c5d90031)) (q (w 0x170c00c44ed8b9a 0x13e62f0801889e3 0x6227dc5bf0031 0x174400c45098b8e) (w 0x14862f280188a17 0x62292c5ed0031 0x172c00c45278bba 0x14de2ea80188a5b))) (q (q (w 0x1a200cc5e90031 0x3c034400d801a 0x460088068801f 0xfa020c0230081) (w 0x8c021403f8046 0x8e01180328087 0x13b2019c5a709a1 0x163c27840698b36)) (q (w 0x13b62d784f889a3 0x1422278c58b09f5 0x167c28544f98b26 0x14262d9852089f7) (w 0x149a285c5bb0a49 0x165c29645218b56 0x149e2d185368a4b 0x1d0a00cc5b70031)))) (q (q (q (w 0x115a296c1c50426 0x66c013453787ba 0x24c2a8c1e703ca 0xe401b83d48abb) (w 0x1576009855c8ac7 0x1192021c0730085 0xecc1dd407384d2 0x1cf413786528acb)) (q (w 0x14fe1dc853e8acf 0x7b22b4c3d90799 0xe3c343456b8396 0x924296456d8716) (w 0x88410b862c8a5b 0x15fe25a86a28aeb 0x14b22c0c56d0e79 0x160e0e2830909ba))) (q (q (w 0x3320c8c3ff0321 0x71425940cd8afe 0x3400780328aff 0xe8a2c5c6070022) (w 0xae22c7c07100da 0x32c3554305860a 0x165e04f81f88b27 0x11522cfc2610e05)) (q (w 0x169e1a885a38462 0x92c0db817b0321 0xff4248412d825a 0x14fa0c8c3bd0d46) (w 0x4ac0ea453f8282 0x6e413a412b849e 0xdb4180839e83ab 0x1a92180c48f049f)))))) (q (q (q (q (q (w 0x76209ec13f027a 0x1c4c38a83bf0672 0x18342ef84968673 0xa9e19082a686db) (w 0xc86189836b0e65 0xc5618a831708e9 0x76421e8325077d 0x4ae0e2812a862f)) (q (w 0x6461d984150321 0x33a192c03b0575 0x12dc0c0824300f2 0x3401b4243896a) (w 0x9cc1cf40378022 0x16ae1d9869a84e7 0x16be035806f02c1 0xed22d9c28d0655))) (q (q (w 0xe3413943b5876e 0xe36175834084e7 0x1b4a2dbc3970d95 0x1ad416e45bb8762) (w 0x6c00080b28b7f 0x104434c401b803a 0x142e007850a8167 0x33a268c00f09a1)) (q (w 0x67c0af40cf896a 0x4400784f8833f 0x9da25ac5f7001a 0x12dc0c044f98226) (w 0xac18285ce8303 0x5341ea43058062 0x14de1ac8536896f 0xc122e1c3110681)))) (q (q (q (w 0x171e1a3851f090e 0x172e14e831b0681 0x75227cc26109f1 0x102c23141d58492) (w 0x17461bc83368b9b 0xecc24645d58692 0x177609785ae8bb3 0x118a2f0c28d0b41)) (q (w 0x10aa135c26b081e 0xcaa207c07100de 0x4bc3a645e58dbe 0x17b61d986d28bd3) (w 0x60229ec53d0bd1 0x123435183f3023e 0x9d41af81a3036e 0x13cc11e823f08c6))) (q (q (w 0x14b4269871509d6 0x7143468393072a 0x92413086110bce 0x102c121411f8426) (w 0x118c09380d30d46 0x75c095823f04d6 0x13cc26b84930ea2 0x92410981d509ea)) (q (w 0xe3c2eb860504c2 0x47c0e28399072e 0x85428340d38e7a 0x1cf41c78636823f) (w 0xc4439a40d381a6 0x4ae1898362824f 0x18020c0c39308c1 0x68e038806b0576))))) (q (q (q (q (w 0x75626d86e30b65 0x90e00780110069 0x9ae04381c903ad 0x12ca1cbc22b03ed) (w 0x14821f9c3b7038e 0x135e305800f001a 0x155a07dc0fb00e9 0x12cc27044eb8e26)) (q (w 0xb1e18782c689e7 0xc4404585190655 0x95412b80528a0f 0xa8c15286a484af) (w 0x2d413881f28547 0x1bcc23d84e902be 0xec2a9851f0a46 0x9c60a080a50542))) (q (q (w 0xd14152c6dd0791 0x146604c81e488f7 0x159a290c1310dfd 0xa2435545578716) (w 0x14c41d045b3851e 0x1cda28dc1130a36 0x14c6188808b0e5e 0x562283c28d0a0d)) (q (w 0x8e422a41598372 0x76421e85e48bd3 0x1796097828d0d76 0xfe40d982fb0e91) (w 0xeec0af82bb078e 0x1c4c37984870d6a 0x5042b584e109ca 0x10740a742bb8762)))) (q (q (q (w 0x120a1e3c3cd07a6 0xc643504483825e 0x37c06e83288bef 0x36c06c832881bb) (w 0x15ba06dc0dd04ee 0xecc35040dd891a 0xca627481f081bf 0x181e15083b10935)) (q (w 0x115a305c41300b5 0x3dc057460d87be 0x11a62048468815f 0xd12171c2e3037d) (w 0x6b409c45618ac2 0x4e403180ac835b 0x1a860d481508273 0x3ae07580ed08c9))) (q (q (w 0x5243a986a102dd 0xd16188834482df 0x1aae18c83870685 0xd0a058c1130161) (w 0x6cc21a46cb871e 0x1044231443585f6 0x179421f86ba8da7 0xc6436545e5825e)) (q (w 0x32412f80f28d97 0x97e04f81fe81e7 0xe1e18c83870681 0x4c6128813103b5) (w 0x1792128c35308a1 0x1bea2f2c28d0dc2 0xe3c29d46dd87b6 0xc9417182b68a77)))))))) (q (q (q (q (q (q (q (w 0xe3c39e42e38076 0x240038033064b 0x1792003c59b0016 0x2e18880098116) (w 0x762128c3e304a1 0xd0a0e3c129038e 0x9a2cdc0a30732 0x17960f281e9046a)) (q (w 0x1024206856309d9 0x1b861c784608dbf 0x54236fc0070dbd 0x3742234151832e) (w 0x1bee38b834081bb 0x1c42029c00700a5 0x1c38e46ff800e 0xdf6003837c8e23))) (q (q (w 0x158a1c1c0070705 0x1c01c4563800e 0x18600380608073 0x17201ac0070069) (w 0x1c02f405d800e 0xde003803680bf 0x95a121c0070485 0x3fc0564007800e)) (q (w 0x70c10181ec84af 0x4400684f083db 0x1682278c5f1001e 0x1a8a2d0c4490d72) (w 0x118c38280eb0342 0x34008852481d7 0xea22f8c5fb001e 0x3322fdc30f0692)))) (q (q (q (w 0xd9c1b080ef01ae 0x3bc0d286a8819b 0x4ac2328273073e 0x128429a828f051a) (w 0x15c42bc8757065e 0xa9a06bc389088e 0xf7c36c40ef863e 0xd041758298851f)) (q (w 0x7e214cc38b08c2 0x114a0d6c1fb035a 0xcda153c3e5045e 0x140e842eb8132) (w 0x74610e8512800b 0xefa18fc3110e95 0x9d2197c4470d72 0x204388418b8316))) (q (q (w 0xfec244436783ce 0x7e1db801e8d53 0x16da357c2630d5d 0xbb41c645b7843a) (w 0x135613384d4871b 0x3c623280f10685 0x123a1a1c38904dd 0x88422444038806)) (q (w 0x1b6609080268d73 0x50a38bc26708c9 0xecc3544143897a 0xca6194854a897b) (w 0x8ce04c823303cd 0x1c441b380130359 0x1aa609083d28a97 0x58601d821f02c1))))) (q (q (q (q (w 0x1a6201bc00f006d 0x7fa388c63f0292 0x3c2b1471d8202 0x158e2ff800d0022) (w 0x3c006801109d9 0x16b41b644ed8bfe 0x81e103853086db 0x4f2241c21b0905)) (q (w 0xc4151413d805e 0x9c610482708547 0x81a290c3ff0a41 0x82c35742078386) (w 0xde2ff80368a63 0x3fc0e046af835e 0x22c10a80b08383 0x17fc00682428163))) (q (q (w 0x44c10580b48487 0x80c109862e8e5f 0x190c0e586408e67 0x694174849c8e6b) (w 0x11fc232846106c2 0x40408181f885d3 0x1d0e0d881f68e6f 0x1d261fc82fb0861)) (q (w 0xaca3a6c3e70875 0x193a3a8c3030516 0x38c03a475f8822 0xc4c20680d68ec3) (w 0x1a206bc75706d6 0x17fc007800d0022 0x8ac04085508eaf 0x14a040c0130d7e)))) (q (q (q (w 0xdee2ff837706f6 0xcdc19d83490051 0xa7c17e82b88aa3 0xf4c0e083ce853f) (w 0x13420e0c5ff03f6 0x142a17ec5ff0022 0x14a268c5ff0022 0x17fc02040538bfe)) (q (w 0xfe2ff803e8083 0xdf2285c5ff0dfd 0x17fc1c1437d8bfe 0x462ff80108707) (w 0x3a006c5ff0019 0x17fc003400f8bfe 0x62e0c7818a800f 0x63e23187050939))) (q (q (w 0x8f224ec38f0e95 0xec437845ff887e 0x64c0c146f18a5a 0xebc07d83a88307) (w 0x64e111862681f7 0x1bfe111820d0c31 0xfa41a7822f08ad 0x182e20a860a8ec7)) (q (w 0x1d961a6837b066d 0x1d2177c2ef0139 0x89c3a9407581ca 0x6cc17d84388ecf) (w 0x1bcc243815f0572 0x10c40cc80768ed3 0x6a421b41998872 0x10e606385928353)))))) (q (q (q (q (q (w 0xa0a2c9c1cf0919 0xa4614882c505be 0x576097821302b9 0xc4415986c3060d) (w 0xecc19742b38542 0xb7e1c58694858b 0x9b2059c0b30d35 0x1992032c06700ca)) (q (w 0x5c01443078622 0xcbe37f84488053 0x1b0e10b82030cc1 0x19323b5c2810139) (w 0x1b242cc475f8ebe 0x1cee0e2873a8d93 0x6a200dc01b0b11 0x20c02e41a98362))) (q (q (w 0x79a07ec0ff01fa 0x29430d45898452 0x1dbe11381e68edb 0x19b23b8c0ff0485) (w 0x984335477384c2 0xb0c16083a88eeb 0x157405780c28583 0x1dcc38140af818a)) (q (w 0x129c39a40c58d26 0x1cd613186528587 0x19823bbc1cb03dd 0x163c30447798396) (w 0x1dee0e5849a8b1f 0x19a23bec22703c5 0x1dd23bfc2610716 0x1dd623287730822)))) (q (q (q (w 0x198a175c34d05d5 0x504376478184c2 0x4bc36a852c8ddb 0x14b432646d58762) (w 0x1d0432047838c76 0xec15a47858c5a 0x1a6c35c863c856b 0x1e1e03b84368d73)) (q (w 0x81e32f82070c4d 0xbc617882f9086d 0x7923bac77508c1 0x2c3134789844e) (w 0x19ec31e864f0d06 0x193e39e86688017 0x18cc33c86ed0ca9 0x10442a3478b8cc6))) (q (q (w 0xcec04c835c8a8f 0x34268478d866a 0x70c35b859089a3 0x125a3c7c1410a7e) (w 0xb640df4791821a 0x67a0dfc2b70572 0x143c0df413f827e 0x2a401a419f82ae)) (q (w 0x88411186148153 0xb6600682fc837f 0xbf6036806f04f1 0x190a08cc119073d) (w 0x1d1c33d439f8e7a 0x19a40e2864a8a1f 0x92410b82748e8f 0x1c5418b84b28f27))))) (q (q (q (q (w 0x4426b43178e26 0x1e56188865689af 0x11d23cbc1c50919 0x185a18ac3150b26) (w 0xc1c2894593842e 0x1b1a183c66b0cc6 0x1df23ccc6ed0d6e 0x44c313479b826e)) (q (w 0x1044341479d8d26 0x1e86208867a8f3f 0xec134820f0575 0x214092872c8577) (w 0x1cb614681e503c6 0x1aea15dc28d0575 0x1e8e097848d0a72 0x150a2d1c3570b45))) (q (q (w 0xd4405745438672 0x16d2057c099046e 0x65c0f445b5824a 0x10243a44195832a) (w 0xa3439482b30776 0xc441d882dd0d62 0x12cc27085308567 0x13cc37642dd8396)) (q (w 0x16fc15946b18396 0x16fe10c80088567 0x18ec31286790622 0x82c37447298c9a) (w 0x8ac22947498396 0xc441d882b28f4b 0xd5c11b84588567 0x14fe35b853e88b3)))) (q (q (q (w 0x75c3cbc79709a5 0x187c3a486568f4f 0x1b4037827a8e93 0x1e3e109878e8f53) (w 0x642075c06f01d5 0xc3c2a741918826 0x14b430a454f86aa 0x1eae12481c5023e)) (q (w 0x1eaa3d6c00f0a4d 0x3c27d47978f2e 0x1eb227dc00d0022 0x19aa3d5c00d0022) (w 0x128c04747ad8e7a 0x43e08783a08947 0x10ec21881ab00ed 0x178c30784968f5f))) (q (q (w 0xaec27644978b62 0x13ec2f882d909e2 0xf122d8c7ab0eae 0x1e8433c45e38622) (w 0x115c15f81768eaf 0xa341d9847682ef 0x6ac0d383ce857f 0x11de27585e08357)) (q (w 0x14da0bbc23502ed 0x11bc22844eb846e 0x29419486c68bc3 0x2961508141041e) (w 0x83e052844104e1 0x83a194c3510bd1 0x4bc2a1420f8762 0x150e1d881c30d8e))))))) (q (q (q (q (q (q (w 0x19422f4c2a90505 0x186a34fc6c30d3e 0x1c9a2cac6690b2a 0xb405346c38766) (w 0x126e1d9849a814f 0x19f23d0c24b0921 0xb41a247ab851a 0xffc24443458062)) (q (w 0x15843a441898312 0x158633286570eb2 0x1422279c3b309e5 0x1426008800d001e) (w 0x1a12105c20b0c55 0x11c42fd47498f56 0x1d4c0a481c08bf7 0xa4615482908eb3))) (q (q (w 0x51609a814502e9 0x9d413b81b50f21 0xcae2da832a8553 0x100a087c36f021d) (w 0x3d408d44018802 0xcc407e40f581ca 0x46e0d584c681fb 0x6620d5c3110ea9)) (q (w 0x98c32c43318836 0x198c15f866c8807 0x7ba263c31108ce 0x187c33281cb0356) (w 0x2141c284c70cae 0xdfc08b81e9075a 0x10bc2858405000e 0xd4c3d2845907f2)))) (q (q (q (w 0xf5c23984510696 0x3a422e41178812 0x1eba012c1df004a 0x95400380e9861a) (w 0x19d2012c02503d2 0xafe33f868b057e 0xdfe2b5876d03e5 0x92217c2610e69)) (q (w 0xf4c20d86af022e 0x1cac22c8013079a 0x11cc22984510696 0x1cac3d283c707ae) (w 0xcc208bc3d708e6 0x27604e82ef00ce 0x1cac2288353078e 0x1aa41eb84730f4a))) (q (q (w 0xd4c395809d022e 0x2761eb847308a2 0x67421d83a708b9 0x7740f08027032a) (w 0x1cac00b845308a2 0x45e04e83d708e6 0x195430c828d0569 0x121c274837f0c5e)) (q (w 0x170a0cac51f0a46 0xbec08d41e1871e 0xf3c09d814f032a 0xe3c0f0846b0812) (w 0x21415f83c70536 0xfe4203845b0bca 0x10bc0d580250ac2 0x5c1e3829b022e))))) (q (q (q (q (w 0xd2c100809d002a 0x1cac228845306a6 0xf5c23984590f4a 0x18641728622802b) (w 0x196c3bb8668804b 0x962b680250aae 0x26c19d80290bc9 0x1174203850b080a)) (q (w 0x1cf4329402988da 0x45e2b68566813b 0x14920a7c24d0f41 0xf8c163419583fe) (w 0x9b40ff41e186a6 0x13b215ac243006e 0x13c42dd83570e36 0x3429385bf0492))) (q (q (w 0x72c1048011001e 0x16c215fc2b50be2 0xafc25a801508b2 0xb6415782b500d2) (w 0x4400685270626 0xd0c26b42bf801e 0xcc15a85f1057e 0xafe008800f001a)) (q (w 0x3401c803707a5 0xaca163c00f0022 0x13b415a85f10386 0x3c0068527058e) (w 0x1acc25a42b38022 0xca159c2bf0566 0xacc23984d70686 0x4400682b50be2)))) (q (q (q (w 0x1ac40344033801e 0xad42f883e505b2 0x162c18984ed0762 0x34293803307ae) (w 0x7b2019c00f0022 0x12d40a086c70d6e 0x98c19482e705b2 0x13b415082b50be2)) (q (w 0xec401983510e36 0xcc1a8871b09da 0x11cc17284d68067 0xce15a85f10066) (w 0xc641c7877700d1 0x44007800d0b16 0xcc27882b50be2 0xad417285f08067))) (q (q (w 0xcc27d81e109ae 0x4400680390046 0xe3c39f4023801e 0x7860e286f08067) (w 0x21c135807f09b5 0x71418c80cb0142 0x21e36f82fe80ff 0x149436f86f703fd)) (q (w 0x641218037010e 0x3c00680110046 0x21e2e685088047 0xdc1ed848107a1) (w 0x3c008800d0072 0x6604380188073 0x44007800d0072 0x1b4c284408784c6)))))) (q (q (q (q (q (w 0x21c135c4ed03db 0xe4135408784c6 0xe413080688073 0x64008800f001a) (w 0x1674007800d0022 0xdc00680870a4a 0x661218011001e 0xe612d82630329)) (q (w 0x10fc137833f0791 0x50413181f30b22 0x15bc26f85770d6a 0x6416c8221089a) (w 0x67a00cc02309a2 0x16740f640238076 0x90c01b80190a4a 0x66008800f001a))) (q (q (w 0x158a01cc03908c5 0x6427680390812 0xdc00780110486 0x8bc32f400d801a) (w 0xe3c2a3400f8c7a 0x4415086548023 0x11441a9834b0f2a 0xec4189849c8033)) (q (w 0xde32a865d0822 0x174422a81df0051 0xdc32b834b06f2 0xec432f801907c6) (w 0x66237865d0cb2 0xcd404282850dad 0xa609783790ba2 0x119201bc3190789)))) (q (q (q (w 0x174201cc461034a 0x21e04c8069869a 0x14a08dc11b0331 0xcdc14b81958136) (w 0x17641034199866a 0x22c12481d709a6 0x195c30c8653042a 0x15a20cfc1ab094e)) (q (w 0x106c00641ed8556 0x17c00641f3883a 0xf4202ec05d00c2 0x9b435081b102ee) (w 0x5241b380ff026e 0x13ac1f487210ece 0x3dc0ff405f8d7a 0x11bc2d1406181f2))) (q (q (w 0x72412985b282ef 0x4c40ec81c703b6 0x89c0e087668263 0x76611387588383) (w 0xe3c23541db87b6 0x90e11481e4840f 0x1ebc22e830d000d 0x90a129c47106fa)) (q (w 0x12b405b4095812a 0x9ae1c786488487 0x1afa136c3790da1 0x6b212bc39704ae) (w 0x165c35541398272 0x9be2428558835b 0x190414bc38f0eed 0xaae30b86490c86))))) (q (q (q (q (w 0xd2159c38f0d11 0x16fc30d40358156 0x172055c1c50cca 0x98433340838106) (w 0x18d4283862c856b 0x71431642bf8c2a 0xdac28d42c78c62 0x199433486670c36)) (q (w 0xb662c0856d0c86 0xb62172c2a7022d 0x9216cc46d04a2 0x9440d582d90456) (w 0xf12012c46d08a6 0x187431281cb0822 0x19aa128c61b0c4e 0xb743188663041e))) (q (q (w 0x1acc00c857d04a2 0xd6c229822b002a 0x6ac012846d08a2 0x18c40048662802b) (w 0xc7a004c6430cca 0x147a107c7290ebe 0x4ec14d83410ed2 0x11a416cc3cf079a)) (q (w 0xecc2df826b041e 0x24130803b0016 0x80401281ab002a 0x191a107c46d08a6) (w 0x6ac004820f0b06 0x54012800b0766 0x83e23684530402 0x18b41638249057d)))) (q (q (q (w 0x6ac00a8009041e 0x11b42298201004a 0x19cc1d98796841f 0x24005820f0c8a) (w 0x80401281ab002a 0x1ba2004c46d08a6 0xecc3d1420f89e6 0x187c30a861d0156)) (q (w 0x80400580090c2e 0x6ac012846d08a6 0xe3c2b34009802a 0x199a012c6210017) (w 0x2ae3458659041e 0x2ac1c781ef033d 0xb0c15580250356 0x114c1008009054e))) (q (q (w 0x2600a81ab08da 0x19fc32c82bb0d11 0x19d431b86210cce 0xd5c1188116802b) (w 0x11b422884530012 0x118420482d88013 0x186c331803b0eea 0x199a012c5810c62)) (q (w 0x15b401285810632 0xd2c1a784530402 0x11b4228800906a2 0x1144004834b05ca) (w 0x78433c400988da 0x9632286630c66 0x195433c878f0cf5 0x1612055c6450c66))))))))) (q (q (q (q (q (q (q (q (w 0x1b1c097815d0562 0x138438983b10282 0x45e27286b50de6 0x98c23584110c79) (w 0x241f28117033f 0x18bc2968652841f 0xf5c1f180ab041e 0x138438a800907ca)) (q (w 0x2ac3af87848157 0xf5c1f284e50d6a 0x190a055c3b10012 0xf9431686410dda) (w 0x1ab40cf420f8012 0x70c00483e504c6 0x27400483e50e66 0xf5c3d680ab041e))) (q (q (w 0x294344409d8012 0x19d431b86210cb2 0x296220843d0632 0x292055c6d30cbd) (w 0x241f183d707ca 0xcf41028542814b 0x18dc32486590d12 0xd440578319013a)) (q (w 0xf9402183d7014a 0x4f2052c00907c6 0x2d40ae829f0146 0x130c2808113027b) (w 0xa419c86870956 0x1814344812f0076 0x18dc2d286490c42 0xc6418d831d0cea)))) (q (q (q (w 0xf5c1f284550402 0x110421e800907c6 0xa623680a50b4e 0x1bcc24384b10279) (w 0xec08984d909b6 0x1a2434382130a5a 0x192431086050cce 0xc7433a86370b4a)) (q (w 0xa41a583190636 0x241f183d707ca 0xa623680a50b4e 0x1c641a5856d0ee9) (w 0x29400483d70052 0x45c2c8402988da 0xa40d540a58412 0x70c0a080a48053))) (q (q (w 0x18dc32c86890c92 0xf9404e80a5871e 0xb1a08bc00907ae 0x1c9415b86bb02aa) (w 0xa8414683b10c0e 0x1ad4243851d0e26 0xe3c3d685130a3e 0x241eb802907ca)) (q (w 0x14e42b681d0827b 0x4bc31085850b46 0x1a24324828d0b7e 0xf94236813d0c6e) (w 0x45c014800907ae 0x87428b8306822f 0xc8c1b586970a22 0xa840088692827b))))) (q (q (q (q (w 0x15b409e86910762 0x11b41ab82e6827b 0xf8c1eb813d02ab 0x67e08b80290012) (w 0x95436c808104ad 0x8ac2a5857d0e5a 0xa400483d707ca 0x9c433540818646)) (q (w 0x6412882dd0c62 0xf941eb802907c6 0x20409e857d0012 0xa400483e307ae) (w 0x5200cc19f022e 0xc8c1f1846d0102 0x5600483d707ca 0x554040c7030d0d))) (q (q (w 0x45c00c82b5002a 0x1e043ab8206802b 0xf8c00a867507ae 0x145c33140158012) (w 0x45e05c81fc8033 0x1dea09ec2b30139 0x18dc31882a1071e 0x1524221855282ab)) (q (w 0x944150857d0d8e 0xf942be81550afa 0x241eb802907c6 0x18cc29f867a82ab) (w 0xf8c1f281550f16 0x10bc055800907ae 0x72c15981ee8157 0x2ac32e86250cd6)))) (q (q (q (w 0x2ae014800907ae 0xf9402180af0279 0xf5c34080ab07c6 0x199209ec0150012) (w 0x195c1d882a10f32 0xf8c1f286730c6a 0x4f609e80150012 0x2bc04e83d70149)) (q (w 0xf941f180430156 0x2bc012813d0012 0x10c1eb80ab027a 0xa400483e307ca) (w 0xd2c2b6850e813b 0x19e433980250e32 0xf8c1eb83e508da 0x27400a80290012))) (q (q (w 0xa841528512804b 0x44c12184f4814b 0x1a4401d821f09f2 0x214052863b0c4a) (w 0x48437a81e7048e 0x15b42be813b0272 0x1c642ae834b04ae 0x241eb83e50456)) (q (w 0x11b404e85a70052 0x1d7c0f0800e814b 0x11542be874b0022 0x7ac1c785810696) (w 0x294150846d013a 0x241eb8029004a 0xed40da8142801f 0x1fc0ae8161076e)))))) (q (q (q (q (q (w 0x9240e286f30612 0x4bc10c84d909ba 0x18943c1864d0076 0x3c2d685df0c76) (w 0xa400483d707ca 0x11b404e85a703d6 0x1922007c025014a 0x3c31b868903c2)) (q (w 0x241eb83e5014a 0x1272007c0250052 0x19fc34083b10f3e 0xa400483d7001e) (w 0x19b2007c025002a 0x19ac1d882a10022 0xf5c012800f0cce 0x1832004c0290012))) (q (q (w 0xe2c32d400f845e 0x561a884568023 0x16da012c0990b11 0xc4437d40298622) (w 0x4e00980ac80ff 0x172048c09100b9 0xde42fd405d8126 0x17e3b1805e8127)) (q (w 0xc5a04ec21f0551 0x16a052c43d0882 0x1cc2055c2ed0342 0xfca056c5410dc6) (w 0x1782052c129014a 0x4861ee80af86a6 0x1ce2009c0ff0025 0x1b843334129843e)))) (q (q (q (w 0x24337866d0816 0x4f61ca87168273 0x107a078c39901e1 0x7b20a1c43305e6) (w 0x5241e841558836 0xc3c3a6416187b6 0x6ae1148518833f 0xa0404880a90185)) (q (w 0xc3c1aa854f0592 0xda01ec03d028a 0x6c43b84037838a 0x16c30581808123) (w 0xa342b240c3827a 0x3ce05180f2828b 0x1c4c36d832b077d 0x1a34205868a8303))) (q (q (w 0x74639e81388363 0x6dc061810f0601 0xe3c0e8410f8712 0x14cc08741b18362) (w 0x561188014821f 0x28605180a10d49 0x28e186837701f5 0x2d6089821f0169)) (q (w 0x12320e8c6f7072d 0x161c21641e1839a 0xd5402141ed888e 0x114a060c0bd0182) (w 0xdec38641ef88de 0x1c243d441fd80a6 0x1772102c2470892 0x184c10d82078d82))))) (q (q (q (q (w 0xa3422781a28413 0x12fc2d741a38c02 0xd5c2f7420f8892 0x866100821f08ae) (w 0x86e110820503d1 0xbf2118c2470f51 0x78c11485f904c6 0x122c05b85ef0462)) (q (w 0x111c2bc857b0962 0x86c042806b00da 0x1c3c2f7421b8442 0x11dc21542438896) (w 0x180430186110362 0x8dc29b80990d7a 0x15424b806f00e2 0x1640248057008a))) (q (q (w 0x94610d8613008e 0x1c412bc3fb0851 0x12b437e426b80de 0x214035806d0ab2) (w 0x9aa128c2510bde 0x15424b84210362 0x1640248057008a 0x24308426b808e)) (q (w 0x184c128826b04e3 0x1bd42fc42518436 0x122c17e823104ba 0x17f4135821f0abe) (w 0x86c30980090c22 0x9440f382370bde 0x156210dc21b0c26 0x15424b826b0a7a)))) (q (q (q (w 0x1640248057008a 0x184410d85f5008e 0x86c2fa82090012 0x156421582708413) (w 0x86e03780710a06 0x180429b821f0bdd 0xa6c204821b0572 0x1ac03883d3079e)) (q (w 0x1ac0ad813b0402 0x56e104812500de 0x14d42c783890c09 0x864304815b0992) (w 0xfec137842682b7 0x56c1eb86110362 0x824092806f00e2 0x11402a84970766))) (q (q (w 0x11c02c804900ae 0x18440d8825682b7 0x16bc26285590012 0x15424b806f00e2) (w 0x1640248057008a 0x824092815b008e 0x494110820e82b7 0x56e0ad86130412)) (q (w 0x17f2104c2930669 0x17e40e885f501a6 0xec439187410276 0x103c2ac854502a6) (w 0xdb40048611081a 0x164022804902b6 0x34e02a8057008e 0x54e06982070c25))))))) (q (q (q (q (q (q (w 0x7a411480850485 0x16bc092806d03c6 0x184c0af81410bf2 0xdb4037806b01a6) (w 0x164022804902b6 0x81402a8057008e 0x34c30981530bea 0x88406986130d82)) (q (w 0xe8a069c0d30c26 0x1d920a0c38b0ae6 0x54e04c8233026e 0x183a0adc1a30c05) (w 0x57e30881ed07f6 0x17cc0378071007a 0xf9c0af41a381a6 0x17cc03780710346))) (q (q (w 0x17cc0a9815b01a6 0x85c2fa415b81a6 0x17ba0afc20102b6 0x17e20afc15f0446) (w 0x5020afc15f041a 0x1c6304806d00e2 0x794102814182be 0x15e425880b7010a)) (q (w 0x504035806d089a 0x17bc06985f3044e 0x1ac0ad807080d7 0x1ae06985f3044e) (w 0x122c3d482490bf9 0x17d40a0844b0af6 0x1c1c17e406b80d6 0x1ac2fc82630282)))) (q (q (q (w 0x13d4271853080d7 0x17e413181c304f2 0x8e411785f50bde 0x1bc0368201046a) (w 0x34c2f9806b0c26 0x18242cf85fc80db 0x184c1ef806d03de 0x1b606985f300d6)) (q (w 0x124036803306d9 0x15c0238059008a 0x184c004861100aa 0x1a3a019c60500d6) (w 0x192a022c68d0012 0xec423d40478716 0xc64017802d0062 0x5742e040498bae))) (q (q (w 0xb4018834680ab 0x3c02a40578716 0x13fc10e834480ab 0xac018828d056e) (w 0x242f340598ba6 0x1ac157830480d7 0xb41a3851f090e 0x1ce42e0406d8062)) (q (w 0x176c1a5800f042a 0xac3ad85c900da 0x16402485df005e 0xd1c28f86f300d6) (w 0x1702007c031005a 0xac1a5828f0252 0x16402485df005e 0xc142ed405980d6))))) (q (q (q (q (w 0x121c00785c500b2 0xc41a3851f0de6 0x3e03582af005a 0x3e007838f0bad) (w 0x5dc21787010bad 0x171a007c00f0b7a 0xc400785db0716 0x3e03582af005a)) (q (w 0x173c02481210bbd 0x2d42ed4059801e 0x542e085bd00b2 0xf74015802d0ec6) (w 0x1242ef800f0b9e 0xd6402a40158952 0xac01680b10b7a 0x173c02485df005e))) (q (q (w 0x174c25484c1001e 0x17c2e04015802a 0x13ac11585bd016a 0xb42ed80150b8a) (w 0x177c00785cf0056 0xf7405784a90092 0x1242ef800f0b9e 0xac016872e802b)) (q (w 0x139c22180568057 0x17140e1820303e2 0x176c01585bd09d6 0xb400a85c900b2) (w 0x173c02485df005e 0x15a007c4a9001e 0x1642ed800f043a 0x8743ae85d6801f)))) (q (q (q (w 0x17ac01884470ade 0x1fc332400f801e 0x1de433840158ce2 0xdec1a481988057) (w 0xdec0ca8550805b 0xc618c8296805f 0x4e0fd801303ed 0x123a002c00f0009)) (q (w 0xcc24840498066 0x136019804c80ab 0x15e007803302ad 0x166019800f00b5) (w 0x16e00780330931 0x17e00780330d45 0x11e2035c00f08e9 0x3c1da406d801e))) (q (q (w 0xcc007819080df 0x1fe01982a280e3 0x3ba057c00f01d5 0xcc06640b1801e) (w 0x3c06b40b5801e 0xcc17440b78066 0xcc30540cd801e 0xcc21c40d3801e)) (q (w 0x3c0c740d7801e 0x3c18a40eb8066 0x29e01980a681df 0x8e00780330045) (w 0x27600780330139 0x48600780330b65 0x4a6019800f0261 0x53a098c0330801)))))) (q (q (q (q (q (w 0x3c05541418066 0x3c08740ab8066 0xcc061410f8066 0xcc05040c3801e) (w 0x164024400f801e 0x1ae03580488067 0x5e0ce8017004d 0x172050c5170c61)) (q (w 0x17419b411d823a 0x55e27e805a829f 0x1d8407c80f703f1 0x5762e6868a82b7) (w 0x11622282b5008a 0xf20afc2b502b9 0x2a40fd403d87ce 0x2340354177845a))) (q (q (w 0xe402f40898112 0x6c438f408d827a 0x1aa004c0090272 0x1ae16782cd02f6) (w 0x12341fa83f7039a 0x35c002417b8a9a 0x35e23f812a800b 0xd82074c05101d1)) (q (w 0x1be2095c2cd06e2 0x63e31086670422 0x33a0c8c73d0ccd 0x1cec06c80af00f2) (w 0xad41cc827504ee 0x75c2bd848b0926 0x71412485710e2a 0x11434782170cce)))) (q (q (q (w 0x127c34740798322 0x18da03cc079008a 0x884111862102a6 0x1a3a067c0450d1e) (w 0x1b3426f8045031e 0x105c09f846281b3 0x8e01d82a10046 0x64201dc31d0965)) (q (w 0x4bc324413f870a 0x53e104814e831f 0x24c346840302b9 0x19220aec67f027e) (w 0xf840a480790382 0x1b9c38f86668323 0x5640a7818e832b 0x15dc379813b0296))) (q (q (w 0x11434782210892 0xf5415e83aa8277 0x1c7c13c8409020e 0x4ec0ca8667056a) (w 0x11240dc857b0916 0xde40c886370442 0x4fc022868f0d1a 0x24c0ae867f0692)) (q (w 0x19fa09dc67f027e 0x1b3a09fc13f0126 0x1a2409f868d056a 0x21c06c413b8276) (w 0x83433f80790c92 0x1d1206cc0450d1e 0xd3411481530086 0x9dc083810d0c42))))) (q (q (q (q (w 0x33c130813b049a 0x196403c86490cfe 0xecc37740d981b2 0x8c0db80eb00aa) (w 0x1bcc2b887130372 0x11243828577090e 0xab414e82d08047 0x1094211875106ea)) (q (w 0x12c14581330b42 0x6842248577090e 0x61c2ff83bc8097 0x12c024818d0316) (w 0x12e426781150046 0x68402c84cb099a 0x9dc13a80ed015e 0x122c2b884930e26))) (q (q (w 0x1c1439e871f0af6 0x1a2a011c2610892 0x1a2a025c71f01a6 0x15613683f90aca) (w 0xeec1e0874f003d 0x15434681310606 0x12c25d80490516 0x8c123824b09aa)) (q (w 0x1c4c2ad848b01b2 0x11242b885770af6 0x169403c8649019e 0x114347867f073a) (w 0x7e333813b0cea 0x199c34581cb0d85 0x114347801f041a 0x4b436280488047)))) (q (q (q (w 0x104434486dd0c6e 0x169402c86670d16 0x135423184090e0a 0x122c06d87130aee) (w 0x112c2b886db0af6 0x1a3c34680230cb2 0x1a2a025c01f008a 0xad4231804b082a)) (q (w 0xecc0c085708097 0xc44345828d088e 0x1924310803d0cea 0x88410b82230c6e) (w 0x1964347801f0402 0x12c022868d0046 0x1a9a00fc08102be 0x98400f402381a6))) (q (q (w 0x72401d401f8cce 0x1b9c230403b80fe 0x11609c8670807b 0x7a025c0c90481) (w 0xb3400240558626 0x1552002c07d059e 0x82c330405780ae 0x12203cc0090dfe)) (q (w 0x241f6407d818e 0x20600483ea80ff 0x18aa067c0090d31 0x2432840d98012) (w 0x3ae004868481b7 0x19f2076c00906b9 0x2434e41078012 0x4b60048660822b)))))))) (q (q (q (q (q (q (q (w 0x16e2098c0090d35 0x2434a41338012 0x4ee004863e8273 0x1c4209fc0090475) (w 0x2435c414f8012 0x566004878c82a7 0x1d220aec0090f55 0x242d5415f8012)) (q (w 0x5600480148303 0xb7a015c0090055 0x2434f41878012 0x2600480b28317) (w 0x88c1d1843504f5 0x85c1cf40b38226 0x4c2023c217008e 0x84090418d8326))) (q (q (w 0x6000800e8243 0x12ba007c01d0111 0xc4c095401d844a 0x4ae1a481fc8113) (w 0x3ca051c04f0145 0x8409440f38722 0x43e0da810e8043 0x1e9a079c10901e5)) (q (w 0xfec08a4109838a 0x145c09c41158262 0x12c0694129808a 0x4a400f404b87e2) (w 0x32406380328273 0x104c20a83ef06ca 0x4440858032831f 0x35e06b85108067)))) (q (q (q (w 0x42201ac03503fd 0x91c06d818b0632 0x28c0034109808a 0xcdc04281090132) (w 0x362084c37908e2 0x4b4084834d0062 0x454022801f04da 0xc609c83f90302)) (q (w 0x124235839300b1 0x32406383f102fa 0x166277823f047a 0x122084c3f10d4d) (w 0x8f406a80c90046 0xff40998109048a 0xc4c184847d07fe 0x4c40c0801f04d2))) (q (q (w 0x11401880eb025a 0xbe421840238056 0xbd4170402b8616 0xde409c40318582) (w 0x35613080448193 0xd841f7810988d6 0x23a085c2f70a52 0x17c252832d01e6)) (q (w 0x9340a0804d0242 0x12c03e404d8622 0x145423e804d0482 0x104c0c785290a56) (w 0x73423583f1082a 0x11413081c5039e 0xff41ff838f0216 0x4c40998181003e))))) (q (q (q (q (w 0x324075831106d2 0x13601c80c28097 0x42202fc1e101dd 0xf6c03b407d871e) (w 0x106c21b8431032e 0x45a047c0670616 0xeb41d480750176 0x6a40a680758736)) (q (w 0x23c011807700c6 0x4e4238804b08ba 0x3e429740bb87f2 0x14ba064c3ad01ee) (w 0x3406481030202 0x23c01180bb037a 0x4e4238804b08ba 0x40c38e40bb87f2))) (q (q (w 0x7cc1e58061075a 0x8c05d84370876 0xfe4025813908e2 0x2fc1d2810480c3) (w 0x52409f800d0086 0x10e0ff81f9029a 0x7d406085bf01b1 0x36c1e1814f0292)) (q (w 0x41c2f6813a8177 0x47a05fc20101b6 0x8b406c808b03aa 0x2ec0fd80bf0117) (w 0x71418781070086 0x22c083404381b6 0x24436e408b838a 0x22e06d808b0ea6)))) (q (q (q (w 0x22c09d82130bd9 0x11406d81c50086 0x1c07080e501ce 0xc3c186810700a6) (w 0x4c4011824700c2 0x4e4238845d011e 0x102021c3f90096 0xf6c0b88173045a)) (q (w 0x160c09d814f033e 0x65c02280db0302 0xf0c021819b04aa 0x4e4238845d0046) (w 0x10e02a804b07f2 0xff402ac2f700b1 0x9640e281850302 0x1a404c809701b6))) (q (q (w 0x98409882470266 0x11c422e8319008a 0x10c075801f0096 0x15202cc13907f2) (w 0x4cc0c083fd07fe 0x15606d81c50262 0xc640228261048e 0x7c025847108ba)) (q (w 0x94a030c13907f2 0x4c01340698eb2 0x77403483db0db2 0x1cdc1cd401384aa) (w 0x9e0f3815b075a 0xf2c09180fd0069 0x18c0c18077086e 0x7cc25b403587b6)))))) (q (q (q (q (q (w 0xd40744069801a 0xa543b58069044e 0x4c01381df0676 0x954016830d0146) (w 0x3ac02c8061000e 0x11c422e808f0086 0x8c025813907f2 0x24c3a58106805b)) (q (w 0xee41cd8319071e 0xb40048131019e 0x1d201ac139003e 0x6a4031845d034e) (w 0x1d2021c471061e 0x6a40218437035e 0x18c238845d061e 0x11436a80da8087))) (q (q (w 0x4ec03f80e9000e 0x178a02cc471019e 0x3ac1dc8045038a 0xfe4021810701b6) (w 0xc340d481f680c3 0x51c2388007044e 0x10c0af805900c2 0x33c0988063006a)) (q (w 0xfe4025847108ba 0xb401181390012 0x65c1f38076806b 0x10e18784370862) (w 0x36c0228037003d 0x41c00481310772 0x117401a841f0086 0xfe409c84710096)))) (q (q (q (w 0x7da01bc02d019e 0x5b40b486e501fe 0xc3421b843100ee 0x107c01b800704aa) (w 0x8c0168035001a 0x12c09c847108ba 0x2e40ad400d87f2 0xd63b783ad0752)) (q (w 0xc2c0b481630056 0x59c01a402b844e 0x7e4015814305e2 0xc2c033822703ee) (w 0xbc401884368057 0xac074807700fe 0x1174003825500ca 0xae185806708e2))) (q (q (w 0x114130831900a9 0x11c422e8247003e 0x12c016800d0056 0x361fc81390046) (w 0xdcc06380d7064d 0x3600681148047 0x3c414c838d02ad 0xb618c86e10072)) (q (w 0x3ac0af80ad0289 0xc60068131020e 0x119a01ac2930bd1 0x104403e4037871e) (w 0xc3c0184043803e 0xda025c37906d2 0x7c23884310812 0x12c022837d080e))))) (q (q (q (q (w 0x57c2828144806f 0x33c01b83d9020e 0xde407583130086 0xde0068369003e) (w 0x4cc1fa806b07ed 0x8340084043801a 0x21c2178465030e 0x354380401180f2)) (q (w 0x5e202ac01f0097 0x1fa02cc0410102 0x186218843702d6 0x18420f81af0e85) (w 0x11c422e80130056 0x9c047802a8027 0x1014095845d0026 0x8040278051061a))) (q (q (w 0xde417584710022 0x117404d850a8027 0x11c4009800703ca 0x6fa009c3790402) (w 0x78c04d8053026e 0x80400381ab03ca 0x18a2013c0550022 0x4940c68223097a)) (q (w 0x4410081ab03c6 0x632015c01300aa 0x4c3148125097a 0x51c0a8405380aa) (w 0x104040805902ea 0x104015801302de 0x4402a81bf0256 0x9c02780510402)))) (q (q (q (w 0x4c11180528027 0x18c2009c08700aa 0x4c11086390b3e 0x5940bb402b80aa) (w 0x2a404180f5017a 0xac09a833b052a 0x80401280990356 0x9c1c080130022)) (q (w 0x4e192861a8023 0x154008801f0446 0x7a43c480168023 0x142c202809b005e) (w 0x2c200bc26d080e 0x124c122805b02fe 0xe541c9835f082a 0x1cc17f80dd0ae2))) (q (q (w 0x196c1d981cb065e 0x155c2d486930cd2 0x7a012c01f085e 0x1c0400f40278016) (w 0x1dcc29d866e8057 0xbe1c787010e7a 0x5e013801f002e 0x18c430d81130039)) (q (w 0x1df400ec2610cd2 0xb142bc81250962 0x31438087810896 0xcdc0428159050a) (w 0x4400b81ab01da 0x10600f802700aa 0x1c02027c2c50d25 0x47200ec677003a))))))) (q (q (q (q (q (q (w 0x37c16580050506 0x1e741b083630536 0xe241d08319070e 0x12840f581d3003a) (w 0x14d42b7821d0ae2 0x11342bc84b10036 0xda4042801100aa 0x9c3cd8185003e)) (q (w 0x1602083790706 0x1c1404e824d00e1 0x1224130871f05b6 0x19a402783b3027a) (w 0x7634986230c72 0xe412780330741 0x1bac1c482730f02 0x1c4c00e85790a6a))) (q (q (w 0x4942bd848b0ae2 0xda4002801d83d2 0x12c400d8185003e 0x9c3cd844d0af2) (w 0x1041bc80550706 0xccc00e40058022 0x15e4258801b000a 0x44013879b089a)) (q (w 0x7c1bc836900aa 0x160208383030a 0x7c00281ab0015 0x2e017801e800b) (w 0x7616a829105a5 0x1740a5856d0079 0x76401f801d006a 0x1c0200ec3d902aa)))) (q (q (q (w 0x7401ac7750efe 0x9c002800b003e 0x15a40174017802e 0x10243ae80350536) (w 0x112c2b7821d0dc2 0x5c2ea80550022 0x9a002c01f000a 0x10da002c0050356)) (q (w 0x122c13a81b30902 0x1014186832f0af6 0x154008800b08e2 0x142178007048e) (w 0x5c0128054802f 0x1c8425b8786802f 0x27c14d87750812 0x1b2c3ae838f0dc2))) (q (q (w 0xc34225856f043a 0x2c238801f080a 0x1c12a80550022 0x12200ec017000a) (w 0x2ac08683b30312 0x1bac23284630c46 0x9d413b879d027a 0x15ec258848b0036)) (q (w 0x43c05040258af2 0x1d9c334861b0b2a 0xd43c0877304c2 0xb5c123802504b6) (w 0x6c2bd848b0e16 0x1c22585790962 0x7c008801d00aa 0x2ca00bc005002e))))) (q (q (q (q (w 0x117c1ec8669080a 0xd4130802f0812 0x14d424580130dc2 0x112c2bc857b0e02) (w 0x5c12380550022 0x7c00e8005000e 0x19a200bc087000b 0x96c0d6801b84c2)) (q (w 0x874114801f0e02 0x5c013844b0ade 0x160088055000a 0x3ec1d780e3066d) (w 0x88c2c94011861e 0xe7c0e38000802f 0x16dc3c085cb0072 0x4c380838f0d96))) (q (q (w 0x8742b887150632 0x7c00b844b0ade 0x141bc833b010a 0x761c7839e8027) (w 0x1dd2012c2c70bed 0xb1409780250dba 0x11843b984090766 0x9c00e838f08ca)) (q (w 0x7c012c0050016 0x1400b8013050a 0xd24008401380aa 0x1dd2008c47106f2) (w 0x440094017871e 0xa1401240118016 0x7c1bc834d066a 0x1400e82170022)))) (q (q (q (w 0x4600f804b003e 0x15fa009c2cf00d9 0x32c1af80af00de 0x122c11f879304ee) (w 0x11242b8857b0926 0x19a4325801b0492 0x11c1c485a90e8e 0xcc1b783a0804b)) (q (w 0x13429084130092 0x1664336803908c2 0x14d428b839f049e 0x112c2b885790e26) (w 0x7c02380250c9e 0x193c00c80050022 0x14008801f004a 0x6400881288033))) (q (q (w 0xec401d4019803e 0xc13e80b4804b 0xfcc00980b48007 0x9401640138942) (w 0xc641c683f30006 0x128439e813d070e 0x1b2400d81a508be 0x7c00e87010dc2)) (q (w 0x15c42b78715043a 0x11c00c82af0896 0x4409c80050022 0x102414d81608007) (w 0xb3c14e827e800b 0x15c20c4011850e 0xa4009808c8033 0x112c0e485710ade)))))) (q (q (q (q (w 0xc4c2c68727071e 0x82009c3b304ca 0x2941df8289001e 0xffc1fe87130e2a) (w 0x4bc22484830ae2 0x1182007c3b30026 0xe3c2b785b70032 0x99c189800f02a6)) (q (w 0xc94332400f84ca 0x1e0414682e28027 0x15a4053850d0d8a 0x104c0698713090e) (w 0x15dc03d829b0812 0x5409384610ae2 0xe3c110844d01be 0x98413382650c62))) (q (q (w 0x10841ce802b0ee6 0x76c009831303d6 0x2c013801f0006 0x4e0018012802b) (w 0x49a00cc2170039 0x1c0412d838f04be 0x190a00cc1490032 0x15d43808261001e)) (q (w 0xf0c21080130032 0x2c0138015003e 0x160a007c01f002e 0x102408d40138766) (w 0x41c021830f07b2 0x12cc0a281cd039e 0x561898713092a 0x574018837105c5)))) (q (q (q (w 0x10242868569020e 0x166c235829b01a6 0x54280851d0eba 0x116c068809501b2) (w 0x11c4210839d0a16 0xc4c1308131001a 0x4ec0c0800301d6 0x128a00ac38f03b6)) (q (w 0x1054365805f0002 0x5ec10e80110826 0x7340e785390a82 0x6ec0a284f70046) (w 0x3a41ec810702ba 0xe3c00a845d000e 0xdc006813308e2 0x7c18980450262))) (w 0x76c0c0800301d6 0x3c005802701b6 0x3 0x0)))))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(0,15503990836),(1,213),(2,8892371075658582712391),(4,15436021871),(5,240),(7,1843321),(9,481930244065239081),(15,90),(19,182),(28,770095),(34,983098),(42,120),(68,12765628835850292469837),(91,544992186270965845),(97,213862192996398),(102,8376912496917237589239450678476830),(117,14228062292),(140,7140240110045289805723028951760968),(152,983146),(157,11275272232),(158,745503),(400,1531277205727518793),(589,481936842678648882),(592,3416411),(666,3514721),(694,1835103),(807,15033172062),(877,3416405),(911,901179),(926,770107)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 5 (evenMask 217) (s2082954,get4 s2082954 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 5 s2082954 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (w 0x126c23580050275 0xe3c0e282610026 0x3ac189800b004e 0x7c000800f0006) (w 0x600780450262 0x11400080090e3d 0x162b68001801e 0x1992003c0010c9d)) (q (w 0x462004c0030e7a 0x15c436d836b0642 0x22400385790a6a 0x30c209850d0012) (w 0x15c4250800b0842 0x332003c03908c2 0x1a4c189836b016e 0x108400180070d06))) (q (w 0x409e80050016 0x154223856f003e 0x0 0x0) (w 0x0 0x0 0x0 0x0)))
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : (runProg 5 (evenMask 217) (bank0,get4 bank0 0) prog1).2 = 0 := by rfl

theorem endpointIff (z : Q7.Orbit123444.Path) (x : Nat) (hx : x<64) :
    assign z (endpoint x) = true ↔ x=(z 0).2.val ∨ x=(z 51).2.val := by
  rw [atEnd hx]
  exact ⟨Or.imp Eq.symm Eq.symm, Or.imp Eq.symm Eq.symm⟩
theorem R {f : Assignment} {x y : Nat} (a : Valid f x) (b : Valid f y) (i : Nat) :
    Valid f ((x ^^^ pos i) ||| (y ^^^ neg i)) := resolve f x y i a b
set_option maxHeartbeats 64000000 in
set_option maxRecDepth 25000 in
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H2_R1_H4_R1_H1_R1.H3 := by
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
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
  have Z190 := (m.lowC 3 1 [2, 1, 7, 19, 35] (by decide))
  have Z247 := (m.pinC 5 0 (by decide))
  have Z248 := (m.pinC 5 1 (by decide))
  have Z255 := (m.upC 5 0 [7, 13] (by decide))
  have Z256 := (m.upC 5 0 [7, 21] (by decide))
  have Z257 := (m.upC 5 0 [7, 37] (by decide))
  have Z263 := (m.upC 5 0 [21, 37] (by decide))
  have Z264 := (m.lowC 5 0 [4, 7, 1, 13, 21, 37] (by decide))
  have Z278 := (m.upC 5 1 [13, 37] (by decide))
  have Z279 := (m.upC 5 1 [21, 37] (by decide))
  have Z280 := (m.lowC 5 1 [4, 7, 1, 13, 21, 37] (by decide))
  have Z281 := (m.pinC 6 0 (by decide))
  have Z282 := (m.pinC 6 1 (by decide))
  have Z285 := (m.upC 6 0 [7, 14] (by decide))
  have Z286 := (m.upC 6 0 [7, 22] (by decide))
  have Z287 := (m.upC 6 0 [7, 38] (by decide))
  have Z298 := (m.lowC 6 0 [7, 4, 2, 14, 22, 38] (by decide))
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
  have Z373 := (m.upC 8 0 [9, 12, 0] (by decide))
  have Z382 := (m.upC 8 0 [10, 0, 24] (by decide))
  have Z385 := (m.upC 8 0 [12, 0, 24] (by decide))
  have Z391 := (m.lowC 8 0 [9, 10, 12, 24, 40] (by decide))
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z460 := (m.upC 9 1 [11, 13, 41] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z478 := (m.upC 10 0 [11, 8, 42] (by decide))
  have Z481 := (m.upC 10 0 [11, 14, 42] (by decide))
  have Z484 := (m.upC 10 0 [11, 26, 42] (by decide))
  have Z495 := (m.lowC 10 0 [11, 8, 14, 2, 26] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z551 := (m.lowC 11 0 [10, 9, 3, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z572 := (m.upC 11 1 [15, 27, 43] (by decide))
  have Z574 := (m.lowC 11 1 [10, 9, 15, 3, 27] (by decide))
  have Z575 := (m.lowC 11 1 [10, 9, 15, 3, 43] (by decide))
  have Z576 := (m.lowC 11 1 [10, 9, 15, 27, 43] (by decide))
  have Z577 := (m.lowC 11 1 [10, 9, 3, 27, 43] (by decide))
  have Z579 := (m.lowC 11 1 [9, 15, 3, 27, 43] (by decide))
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z642 := (m.upC 13 0 [12, 5, 45] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z648 := (m.upC 13 0 [15, 5, 45] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
  have Z653 := (m.upC 13 0 [5, 29, 45] (by decide))
  have Z667 := (m.upC 13 1 [12, 5, 29] (by decide))
  have Z670 := (m.upC 13 1 [15, 9, 5] (by decide))
  have Z673 := (m.upC 13 1 [15, 5, 29] (by decide))
  have Z676 := (m.upC 13 1 [9, 5, 29] (by decide))
  have Z677 := (m.upC 13 1 [9, 5, 45] (by decide))
  have Z694 := (m.upC 14 0 [15, 6, 30] (by decide))
  have Z695 := (m.upC 14 0 [15, 6, 46] (by decide))
  have Z700 := (m.upC 14 0 [12, 6, 30] (by decide))
  have Z703 := (m.upC 14 0 [10, 6, 30] (by decide))
  have Z709 := (m.lowC 14 0 [15, 12, 10, 30, 46] (by decide))
  have Z714 := (m.upC 14 1 [15, 12, 6] (by decide))
  have Z717 := (m.upC 14 1 [15, 10, 6] (by decide))
  have Z720 := (m.upC 14 1 [15, 6, 30] (by decide))
  have Z721 := (m.upC 14 1 [15, 6, 46] (by decide))
  have Z726 := (m.upC 14 1 [12, 6, 30] (by decide))
  have Z729 := (m.upC 14 1 [10, 6, 30] (by decide))
  have Z730 := (m.upC 14 1 [10, 6, 46] (by decide))
  have Z732 := (m.upC 14 1 [6, 30, 46] (by decide))
  have Z735 := (m.lowC 14 1 [15, 12, 10, 30, 46] (by decide))
  have Z739 := (m.sepC 15 (by decide))
  have Z745 := (m.upC 15 0 [14, 11, 31] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z751 := (m.upC 15 0 [13, 11, 31] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z761 := (m.lowC 15 0 [14, 13, 11, 7, 47] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
  have Z786 := (m.lowC 15 1 [14, 13, 11, 7, 31] (by decide))
  have Z789 := (m.lowC 15 1 [14, 13, 7, 31, 47] (by decide))
  have Z792 := (m.sepC 16 (by decide))
  have Z811 := (m.upC 16 0 [20, 0, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
  have Z854 := (m.upC 17 0 [16, 25, 49] (by decide))
  have Z856 := (m.upC 17 0 [19, 21, 25] (by decide))
  have Z858 := (m.upC 17 0 [19, 21, 49] (by decide))
  have Z860 := (m.upC 17 0 [19, 25, 49] (by decide))
  have Z863 := (m.upC 17 0 [21, 25, 49] (by decide))
  have Z866 := (m.lowC 17 0 [16, 19, 21, 25, 1] (by decide))
  have Z873 := (m.upC 17 1 [16, 19, 25] (by decide))
  have Z882 := (m.upC 17 1 [19, 21, 25] (by decide))
  have Z894 := (m.lowC 17 1 [16, 19, 21, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z933 := (m.upC 18 1 [19, 26, 50] (by decide))
  have Z939 := (m.upC 18 1 [16, 26, 50] (by decide))
  have Z942 := (m.upC 18 1 [22, 26, 50] (by decide))
  have Z945 := (m.lowC 18 1 [19, 16, 22, 26, 2] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z954 := (m.upC 19 0 [18, 17, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z974 := (m.lowC 19 0 [18, 17, 23, 3, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z984 := (m.upC 19 1 [18, 23, 51] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z995 := (m.upC 19 1 [23, 27, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
  have Z1000 := (m.lowC 19 1 [18, 17, 23, 3, 51] (by decide))
  have Z1001 := (m.lowC 19 1 [18, 17, 27, 3, 51] (by decide))
  have Z1002 := (m.lowC 19 1 [18, 23, 27, 3, 51] (by decide))
  have Z1003 := (m.lowC 19 1 [17, 23, 27, 3, 51] (by decide))
  have Z1013 := (m.upC 20 0 [21, 28, 52] (by decide))
  have Z1019 := (m.upC 20 0 [22, 28, 52] (by decide))
  have Z1022 := (m.upC 20 0 [16, 28, 52] (by decide))
  have Z1027 := (m.lowC 20 0 [21, 22, 16, 4, 52] (by decide))
  have Z1054 := (m.lowC 20 1 [21, 22, 28, 4, 52] (by decide))
  have Z1057 := (m.sepC 21 (by decide))
  have Z1060 := (m.upC 21 0 [20, 23, 5] (by decide))
  have Z1069 := (m.upC 21 0 [23, 17, 5] (by decide))
  have Z1073 := (m.upC 21 0 [23, 5, 53] (by decide))
  have Z1074 := (m.upC 21 0 [17, 29, 5] (by decide))
  have Z1077 := (m.upC 21 0 [29, 5, 53] (by decide))
  have Z1079 := (m.lowC 21 0 [20, 23, 17, 29, 53] (by decide))
  have Z1091 := (m.upC 21 1 [20, 29, 5] (by decide))
  have Z1095 := (m.upC 21 1 [23, 17, 5] (by decide))
  have Z1097 := (m.upC 21 1 [23, 29, 5] (by decide))
  have Z1099 := (m.upC 21 1 [23, 5, 53] (by decide))
  have Z1100 := (m.upC 21 1 [17, 29, 5] (by decide))
  have Z1102 := (m.upC 21 1 [17, 5, 53] (by decide))
  have Z1118 := (m.upC 22 0 [23, 30, 6] (by decide))
  have Z1120 := (m.upC 22 0 [23, 6, 54] (by decide))
  have Z1126 := (m.upC 22 0 [20, 6, 54] (by decide))
  have Z1130 := (m.upC 22 0 [30, 6, 54] (by decide))
  have Z1142 := (m.upC 22 1 [23, 18, 6] (by decide))
  have Z1144 := (m.upC 22 1 [23, 30, 6] (by decide))
  have Z1146 := (m.upC 22 1 [23, 6, 54] (by decide))
  have Z1153 := (m.upC 22 1 [18, 30, 6] (by decide))
  have Z1155 := (m.upC 22 1 [18, 6, 54] (by decide))
  have Z1156 := (m.upC 22 1 [30, 6, 54] (by decide))
  have Z1163 := (m.sepC 23 (by decide))
  have Z1168 := (m.upC 23 0 [22, 19, 31] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1196 := (m.upC 23 1 [22, 19, 55] (by decide))
  have Z1210 := (m.lowC 23 1 [22, 21, 19, 31, 7] (by decide))
  have Z1213 := (m.lowC 23 1 [22, 21, 31, 7, 55] (by decide))
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1306 := (m.upC 25 1 [27, 29, 17] (by decide))
  have Z1307 := (m.upC 25 1 [27, 29, 9] (by decide))
  have Z1309 := (m.upC 25 1 [27, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1353 := (m.upC 26 1 [27, 30, 18] (by decide))
  have Z1370 := (m.lowC 26 1 [27, 24, 30, 18, 58] (by decide))
  have Z1371 := (m.lowC 26 1 [27, 24, 30, 10, 58] (by decide))
  have Z1372 := (m.lowC 26 1 [27, 24, 18, 10, 58] (by decide))
  have Z1373 := (m.lowC 26 1 [27, 30, 18, 10, 58] (by decide))
  have Z1374 := (m.lowC 26 1 [24, 30, 18, 10, 58] (by decide))
  have Z1375 := (m.sepC 27 (by decide))
  have Z1376 := (m.upC 27 0 [26, 25, 31] (by decide))
  have Z1377 := (m.upC 27 0 [26, 25, 19] (by decide))
  have Z1378 := (m.upC 27 0 [26, 25, 11] (by decide))
  have Z1380 := (m.upC 27 0 [26, 31, 19] (by decide))
  have Z1381 := (m.upC 27 0 [26, 31, 11] (by decide))
  have Z1382 := (m.upC 27 0 [26, 31, 59] (by decide))
  have Z1383 := (m.upC 27 0 [26, 19, 11] (by decide))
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
  have Z1427 := (m.lowC 27 1 [25, 31, 19, 11, 59] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1481 := (m.sepC 29 (by decide))
  have Z1482 := (m.upC 29 0 [28, 31, 25] (by decide))
  have Z1483 := (m.upC 29 0 [28, 31, 21] (by decide))
  have Z1484 := (m.upC 29 0 [28, 31, 13] (by decide))
  have Z1486 := (m.upC 29 0 [28, 25, 21] (by decide))
  have Z1492 := (m.upC 29 0 [31, 25, 21] (by decide))
  have Z1493 := (m.upC 29 0 [31, 25, 13] (by decide))
  have Z1525 := (m.upC 29 1 [25, 21, 61] (by decide))
  have Z1526 := (m.upC 29 1 [25, 13, 61] (by decide))
  have Z1528 := (m.lowC 29 1 [28, 31, 25, 21, 13] (by decide))
  have Z1534 := (m.sepC 30 (by decide))
  have Z1535 := (m.upC 30 0 [31, 28, 26] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1541 := (m.upC 30 0 [31, 26, 62] (by decide))
  have Z1543 := (m.upC 30 0 [31, 22, 62] (by decide))
  have Z1544 := (m.upC 30 0 [31, 14, 62] (by decide))
  have Z1547 := (m.upC 30 0 [28, 26, 62] (by decide))
  have Z1549 := (m.upC 30 0 [28, 22, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1589 := (m.upC 31 0 [30, 29, 23] (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1601 := (m.upC 31 0 [29, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1661 := (m.lowC 32 0 [33, 34, 36, 40, 48] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1687 := (m.lowC 32 1 [33, 34, 36, 40, 48] (by decide))
  have Z1693 := (m.sepC 33 (by decide))
  have Z1695 := (m.upC 33 0 [32, 35, 41] (by decide))
  have Z1701 := (m.upC 33 0 [32, 41, 49] (by decide))
  have Z1705 := (m.upC 33 0 [35, 37, 49] (by decide))
  have Z1707 := (m.upC 33 0 [35, 41, 49] (by decide))
  have Z1710 := (m.upC 33 0 [37, 41, 49] (by decide))
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1748 := (m.upC 34 0 [35, 32, 42] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1754 := (m.upC 34 0 [35, 42, 50] (by decide))
  have Z1760 := (m.upC 34 0 [32, 42, 50] (by decide))
  have Z1763 := (m.upC 34 0 [38, 42, 50] (by decide))
  have Z1769 := (m.lowC 34 0 [35, 32, 38, 50, 2] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1794 := (m.lowC 34 1 [35, 32, 38, 42, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1803 := (m.upC 35 0 [34, 33, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1822 := (m.lowC 35 0 [34, 33, 39, 51, 3] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1848 := (m.lowC 35 1 [34, 33, 39, 51, 3] (by decide))
  have Z1850 := (m.lowC 35 1 [34, 39, 43, 51, 3] (by decide))
  have Z1851 := (m.lowC 35 1 [33, 39, 43, 51, 3] (by decide))
  have Z1852 := (m.sepC 36 (by decide))
  have Z1860 := (m.upC 36 0 [37, 44, 52] (by decide))
  have Z1869 := (m.upC 36 0 [32, 44, 52] (by decide))
  have Z1878 := (m.lowC 36 0 [38, 32, 44, 52, 4] (by decide))
  have Z1902 := (m.lowC 36 1 [37, 38, 44, 52, 4] (by decide))
  have Z1904 := (m.lowC 36 1 [38, 32, 44, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
  have Z1926 := (m.lowC 37 0 [36, 39, 33, 45, 53] (by decide))
  have Z1935 := (m.upC 37 1 [36, 39, 5] (by decide))
  have Z1952 := (m.lowC 37 1 [36, 39, 33, 45, 53] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
  have Z1978 := (m.upC 38 0 [46, 54, 6] (by decide))
  have Z1991 := (m.upC 38 1 [39, 34, 6] (by decide))
  have Z1993 := (m.upC 38 1 [39, 46, 6] (by decide))
  have Z1994 := (m.upC 38 1 [39, 54, 6] (by decide))
  have Z2000 := (m.upC 38 1 [36, 54, 6] (by decide))
  have Z2003 := (m.upC 38 1 [34, 54, 6] (by decide))
  have Z2004 := (m.upC 38 1 [46, 54, 6] (by decide))
  have Z2011 := (m.sepC 39 (by decide))
  have Z2016 := (m.upC 39 0 [38, 35, 47] (by decide))
  have Z2019 := (m.upC 39 0 [38, 47, 55] (by decide))
  have Z2022 := (m.upC 39 0 [37, 35, 47] (by decide))
  have Z2023 := (m.upC 39 0 [37, 35, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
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
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2164 := (m.lowC 41 1 [40, 43, 45, 33, 57] (by decide))
  have Z2166 := (m.lowC 41 1 [40, 43, 45, 57, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
  have Z2168 := (m.lowC 41 1 [40, 45, 33, 57, 9] (by decide))
  have Z2181 := (m.upC 42 0 [40, 46, 34] (by decide))
  have Z2188 := (m.upC 42 0 [46, 34, 10] (by decide))
  have Z2191 := (m.lowC 42 0 [43, 40, 46, 34, 58] (by decide))
  have Z2193 := (m.lowC 42 0 [43, 40, 46, 58, 10] (by decide))
  have Z2194 := (m.lowC 42 0 [43, 40, 34, 58, 10] (by decide))
  have Z2195 := (m.lowC 42 0 [43, 46, 34, 58, 10] (by decide))
  have Z2260 := (m.upC 43 1 [41, 47, 35] (by decide))
  have Z2261 := (m.upC 43 1 [41, 47, 59] (by decide))
  have Z2262 := (m.upC 43 1 [41, 47, 11] (by decide))
  have Z2263 := (m.upC 43 1 [41, 35, 59] (by decide))
  have Z2265 := (m.upC 43 1 [41, 59, 11] (by decide))
  have Z2266 := (m.upC 43 1 [47, 35, 59] (by decide))
  have Z2267 := (m.upC 43 1 [47, 35, 11] (by decide))
  have Z2268 := (m.upC 43 1 [47, 59, 11] (by decide))
  have Z2269 := (m.upC 43 1 [35, 59, 11] (by decide))
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2274 := (m.lowC 43 1 [42, 47, 35, 59, 11] (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2302 := (m.lowC 44 0 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
  have Z2330 := (m.upC 45 0 [44, 47, 41] (by decide))
  have Z2331 := (m.upC 45 0 [44, 47, 37] (by decide))
  have Z2333 := (m.upC 45 0 [44, 47, 13] (by decide))
  have Z2334 := (m.upC 45 0 [44, 41, 37] (by decide))
  have Z2336 := (m.upC 45 0 [44, 41, 13] (by decide))
  have Z2352 := (m.lowC 45 0 [44, 47, 41, 61, 13] (by decide))
  have Z2366 := (m.upC 45 1 [47, 41, 37] (by decide))
  have Z2367 := (m.upC 45 1 [47, 41, 61] (by decide))
  have Z2368 := (m.upC 45 1 [47, 41, 13] (by decide))
  have Z2369 := (m.upC 45 1 [47, 37, 61] (by decide))
  have Z2371 := (m.upC 45 1 [47, 61, 13] (by decide))
  have Z2372 := (m.upC 45 1 [41, 37, 61] (by decide))
  have Z2374 := (m.upC 45 1 [41, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2383 := (m.upC 46 0 [47, 44, 42] (by decide))
  have Z2385 := (m.upC 46 0 [47, 44, 62] (by decide))
  have Z2388 := (m.upC 46 0 [47, 42, 62] (by decide))
  have Z2390 := (m.upC 46 0 [47, 38, 62] (by decide))
  have Z2394 := (m.upC 46 0 [44, 42, 62] (by decide))
  have Z2395 := (m.upC 46 0 [44, 42, 14] (by decide))
  have Z2396 := (m.upC 46 0 [44, 38, 62] (by decide))
  have Z2398 := (m.upC 46 0 [44, 62, 14] (by decide))
  have Z2399 := (m.upC 46 0 [42, 38, 62] (by decide))
  have Z2401 := (m.upC 46 0 [42, 62, 14] (by decide))
  have Z2434 := (m.lowC 46 1 [44, 42, 38, 62, 14] (by decide))
  have Z2435 := (m.sepC 47 (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2482 := (m.lowC 47 1 [46, 45, 43, 39, 63] (by decide))
  have Z2483 := (m.lowC 47 1 [46, 45, 43, 39, 15] (by decide))
  have Z2485 := (m.lowC 47 1 [46, 45, 39, 63, 15] (by decide))
  have Z2487 := (m.lowC 47 1 [45, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2627 := (m.upC 50 1 [51, 54, 18] (by decide))
  have Z2641 := (m.lowC 50 1 [51, 48, 54, 58, 34] (by decide))
  have Z2642 := (m.lowC 50 1 [51, 48, 54, 58, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2644 := (m.lowC 50 1 [51, 48, 58, 34, 18] (by decide))
  have Z2646 := (m.lowC 50 1 [48, 54, 58, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2682 := (m.upC 51 1 [50, 59, 19] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2703 := (m.upC 52 0 [53, 54, 36] (by decide))
  have Z2704 := (m.upC 52 0 [53, 54, 20] (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2759 := (m.upC 53 0 [52, 49, 37] (by decide))
  have Z2760 := (m.upC 53 0 [52, 49, 21] (by decide))
  have Z2765 := (m.upC 53 0 [55, 49, 37] (by decide))
  have Z2766 := (m.upC 53 0 [55, 49, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2838 := (m.upC 54 1 [55, 50, 38] (by decide))
  have Z2839 := (m.upC 54 1 [55, 50, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2863 := (m.upC 55 0 [54, 53, 23] (by decide))
  have Z2869 := (m.upC 55 0 [54, 39, 23] (by decide))
  have Z2882 := (m.lowC 55 0 [54, 53, 51, 39, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2888 := (m.upC 55 1 [54, 53, 39] (by decide))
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
  have Z2931 := (m.upC 56 1 [57, 60] (by decide))
  have Z2935 := (m.upC 56 1 [58, 60] (by decide))
  have Z2939 := (m.upC 56 1 [60, 48] (by decide))
  have Z2940 := (m.upC 56 1 [60, 40] (by decide))
  have Z2941 := (m.upC 56 1 [60, 24] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3073 := (m.lowC 59 0 [58, 57, 63, 51, 43] (by decide))
  have Z3074 := (m.lowC 59 0 [58, 57, 63, 51, 27] (by decide))
  have Z3075 := (m.lowC 59 0 [58, 57, 63, 43, 27] (by decide))
  have Z3078 := (m.lowC 59 0 [57, 63, 51, 43, 27] (by decide))
  have Z3097 := (m.upC 59 1 [63, 43, 27] (by decide))
  have Z3099 := (m.lowC 59 1 [58, 57, 63, 51, 43] (by decide))
  have Z3100 := (m.lowC 59 1 [58, 57, 63, 51, 27] (by decide))
  have Z3101 := (m.lowC 59 1 [58, 57, 63, 43, 27] (by decide))
  have Z3102 := (m.lowC 59 1 [58, 57, 51, 43, 27] (by decide))
  have Z3103 := (m.lowC 59 1 [58, 63, 51, 43, 27] (by decide))
  have Z3132 := (m.upC 60 1 [61, 62, 56] (by decide))
  have Z3136 := (m.upC 60 1 [61, 56, 52] (by decide))
  have Z3137 := (m.upC 60 1 [61, 56, 44] (by decide))
  have Z3138 := (m.upC 60 1 [61, 56, 28] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3193 := (m.upC 61 1 [60, 53, 29] (by decide))
  have Z3210 := (m.lowC 61 1 [63, 57, 53, 45, 29] (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3235 := (m.lowC 62 0 [63, 60, 54, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3301 := (m.upC 63 1 [61, 59, 55] (by decide))
  have Z3302 := (m.upC 63 1 [61, 59, 47] (by decide))
  have Z3304 := (m.upC 63 1 [61, 55, 47] (by decide))
  have Z3307 := (m.upC 63 1 [59, 55, 47] (by decide))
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
  have Z3382 := (m.bitC 6 0 (by decide))
  have Z3384 := (m.bitC 6 1 (by decide))
  have Z3385 := (m.bitC 6 2 (by decide))
  have Z3386 := (m.bitC 6 3 (by decide))
  have Z3388 := (m.bitC 6 4 (by decide))
  have Z3390 := (m.bitC 6 5 (by decide))
  have Z3408 := (m.bitC 8 4 (by decide))
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3427 := (m.bitC 10 3 (by decide))
  have Z3432 := (m.bitC 11 0 (by decide))
  have Z3433 := (m.bitC 11 1 (by decide))
  have Z3434 := (m.bitC 11 2 (by decide))
  have Z3436 := (m.bitC 11 3 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3439 := (m.bitC 11 5 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3467 := (m.bitC 14 5 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3508 := (m.bitC 19 0 (by decide))
  have Z3509 := (m.bitC 19 1 (by decide))
  have Z3510 := (m.bitC 19 2 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3514 := (m.bitC 19 4 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3531 := (m.bitC 21 3 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3559 := (m.bitC 24 3 (by decide))
  have Z3563 := (m.bitC 25 0 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3566 := (m.bitC 25 2 (by decide))
  have Z3568 := (m.bitC 25 3 (by decide))
  have Z3569 := (m.bitC 25 4 (by decide))
  have Z3570 := (m.bitC 25 5 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3574 := (m.bitC 26 1 (by decide))
  have Z3575 := (m.bitC 26 2 (by decide))
  have Z3577 := (m.bitC 26 3 (by decide))
  have Z3578 := (m.bitC 26 4 (by decide))
  have Z3579 := (m.bitC 26 5 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3591 := (m.bitC 28 1 (by decide))
  have Z3593 := (m.bitC 28 2 (by decide))
  have Z3596 := (m.bitC 28 5 (by decide))
  have Z3615 := (m.bitC 31 1 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3619 := (m.bitC 31 5 (by decide))
  have Z3620 := (m.conC 11 (by decide))
  have Z3629 := (m.bitC 32 4 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3652 := (m.bitC 35 0 (by decide))
  have Z3653 := (m.bitC 35 1 (by decide))
  have Z3654 := (m.bitC 35 2 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3658 := (m.bitC 35 4 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3675 := (m.bitC 37 3 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3707 := (m.bitC 41 0 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3710 := (m.bitC 41 2 (by decide))
  have Z3712 := (m.bitC 41 3 (by decide))
  have Z3713 := (m.bitC 41 4 (by decide))
  have Z3716 := (m.bitC 42 0 (by decide))
  have Z3718 := (m.bitC 42 1 (by decide))
  have Z3721 := (m.bitC 42 3 (by decide))
  have Z3722 := (m.bitC 42 4 (by decide))
  have Z3724 := (m.bitC 42 5 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3735 := (m.bitC 44 1 (by decide))
  have Z3737 := (m.bitC 44 2 (by decide))
  have Z3741 := (m.bitC 44 5 (by decide))
  have Z3743 := (m.bitC 45 1 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3759 := (m.bitC 47 1 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3762 := (m.bitC 47 4 (by decide))
  have Z3763 := (m.conC 10 (by decide))
  have Z3775 := (m.bitC 49 0 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3778 := (m.bitC 49 2 (by decide))
  have Z3780 := (m.bitC 49 3 (by decide))
  have Z3782 := (m.bitC 49 4 (by decide))
  have Z3786 := (m.bitC 50 1 (by decide))
  have Z3787 := (m.bitC 50 2 (by decide))
  have Z3789 := (m.bitC 50 3 (by decide))
  have Z3791 := (m.bitC 50 4 (by decide))
  have Z3792 := (m.bitC 50 5 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3803 := (m.bitC 52 1 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3827 := (m.bitC 55 1 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3829 := (m.bitC 55 3 (by decide))
  have Z3830 := (m.conC 9 (by decide))
  have Z3832 := (m.bitC 55 5 (by decide))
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
  have Z3875 := (m.conC 7 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3895 := (m.pairC 1 0 2 0 (by decide))
  have Z3899 := (m.pairC 1 0 7 0 (by decide))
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
  have Z3931 := (m.pairC 1 0 55 0 (by decide))
  have Z3932 := (m.pairC 1 1 55 0 (by decide))
  have Z3933 := (m.pairC 1 0 59 0 (by decide))
  have Z3934 := (m.pairC 1 1 59 0 (by decide))
  have Z3943 := (m.pairC 2 0 11 0 (by decide))
  have Z3944 := (m.pairC 2 1 11 0 (by decide))
  have Z3945 := (m.pairC 2 0 19 0 (by decide))
  have Z3946 := (m.pairC 2 1 19 0 (by decide))
  have Z3947 := (m.pairC 2 0 25 0 (by decide))
  have Z3948 := (m.pairC 2 1 25 0 (by decide))
  have Z3949 := (m.pairC 2 0 26 0 (by decide))
  have Z3950 := (m.pairC 2 1 26 0 (by decide))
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
  have Z3971 := (m.pairC 2 0 55 0 (by decide))
  have Z3972 := (m.pairC 2 1 55 0 (by decide))
  have Z3973 := (m.pairC 2 0 59 0 (by decide))
  have Z3974 := (m.pairC 2 1 59 0 (by decide))
  have Z3979 := (m.pairC 7 0 11 0 (by decide))
  have Z3980 := (m.pairC 7 1 11 0 (by decide))
  have Z3981 := (m.pairC 7 0 19 0 (by decide))
  have Z3983 := (m.pairC 7 0 25 0 (by decide))
  have Z3984 := (m.pairC 7 1 25 0 (by decide))
  have Z3985 := (m.pairC 7 0 26 0 (by decide))
  have Z3986 := (m.pairC 7 1 26 0 (by decide))
  have Z3987 := (m.pairC 7 0 28 0 (by decide))
  have Z3988 := (m.pairC 7 1 28 0 (by decide))
  have Z3991 := (m.pairC 7 0 35 0 (by decide))
  have Z3993 := (m.pairC 7 0 41 0 (by decide))
  have Z3997 := (m.pairC 7 0 44 0 (by decide))
  have Z3998 := (m.pairC 7 1 44 0 (by decide))
  have Z3999 := (m.pairC 7 0 47 0 (by decide))
  have Z4000 := (m.pairC 7 1 47 0 (by decide))
  have Z4003 := (m.pairC 7 0 50 0 (by decide))
  have Z4005 := (m.pairC 7 0 52 0 (by decide))
  have Z4007 := (m.pairC 7 0 55 0 (by decide))
  have Z4009 := (m.pairC 7 0 59 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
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
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4081 := (m.pairC 28 0 44 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4104 := (m.pairC 35 0 44 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4159 := (m.pairC 52 0 59 0 (by decide))
  have Z4162 := (m.pairC 55 0 59 0 (by decide))
  intro h32 h43 h44 h50 h52 h58 h59 h61 h63 h64 h107 h114 h125 h126 h191
  have u32 := posOk (f:=f) (i:=32) ((cell (p:=z) (x:=31) (s:=0) (by decide) (by decide)).mpr h32)
  have u43 := posOk (f:=f) (i:=43) ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mpr h43)
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u63 := posOk (f:=f) (i:=63) ((cell (p:=z) (x:=62) (s:=0) (by decide) (by decide)).mpr h63)
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u125 := posOk (f:=f) (i:=125) ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mpr h125)
  have u126 := posOk (f:=f) (i:=126) ((cell (p:=z) (x:=61) (s:=1) (by decide) (by decide)).mpr h126)
  have u191 := negOk (f:=f) (i:=191) (fun eq => h191 ((endpointIff z 62 (by decide)).mp eq))
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u96 := (R u32 Z1587 32)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u125 (R u121 Z2931 121) 125)
  have u123 := (R u125 (R u121 Z2935 121) 125)
  have u113 := (R u125 (R u121 Z2939 121) 125)
  have u105 := (R u125 (R u121 Z2940 121) 125)
  have u89 := (R u125 (R u121 Z2941 121) 125)
  have u127 := (R u126 (R u125 (R u121 Z3132 121) 125) 126)
  have u117 := (R u126 (R u125 (R u121 Z3136 121) 125) 126)
  have u109 := (R u126 (R u125 (R u121 Z3137 121) 125) 126)
  have u93 := (R u126 (R u125 (R u121 Z3138 121) 125) 126)
  have u62 := (R u126 Z3158 126)
  have u5 := Z3893
  have u69 := Z3894
  have good : Claims4 f s2082954 := ⟨⟨⟨⟨⟨(R u1 Z6 1),Z1375,(R u50 Z2765 50),Z3991⟩,⟨(R u65 Z396 65),(R u65 Z1670 65),Z3328,Z4117⟩,⟨(R u71 Z730 71),Z2022,Z3653,(R u71 Z730 71)⟩,⟨(R Z1027 u5 5),(R u126 Z2372 126),Z3875,(R Z1027 u5 5)⟩⟩,⟨⟨(R u6 (R u1 Z42 1) 6),(R u32 Z1393 32),Z2859,(R Z4023 u109 109)⟩,⟨(R u43 Z478 43),(R u43 Z1754 43),Z3408,(R u43 Z478 43)⟩,⟨(R u65 Z821 65),(R u57 Z2083 57),Z3722,(R u65 Z821 65)⟩,⟨(R u7 Z1120 7),(R (R Z2458 u44 44) u64 64),Z3917,(R u7 Z1120 7)⟩⟩,⟨⟨Z189,(R Z1452 u61 61),(R u57 Z2928 57),Z4048⟩,⟨Z576,Z1837,Z3508,Z576⟩,⟨Z907,(R (R (R u43 Z2191 43) u44 44) u59 59),Z3782,Z907⟩,⟨(R Z1213 u96 96),(R (R (R u50 Z2567 50) u52 52) u58 58),Z3945,(R Z1213 u96 96)⟩⟩,⟨⟨(R u71 Z310 71),(R u63 (R u32 Z1538 32) 63),(R (R (R u63 (R (R Z3232 u59 59) u61 61) 63) u64 64) u191 191),Z4074⟩,⟨(R u70 Z667 70),Z1952,Z3574,(R u70 Z667 70)⟩,⟨(R Z977 u52 52),(R Z2297 u61 61),Z3833,(R Z977 u52 52)⟩,⟨Z1309,Z2683,Z3968,Z1309⟩⟩⟩,⟨⟨⟨(R u65 Z22 65),(R u32 Z1380 32),Z2806,Z3999⟩,⟨Z431,(R u50 Z1701 50),Z3337,(R Z4134 u109 109)⟩,⟨(R u32 Z745 32),Z2035,Z3663,(R u32 Z745 32)⟩,⟨(R u6 Z1069 6),(R u63 Z2385 63),Z3903,(R u6 Z1069 6)⟩⟩,⟨⟨(R u70 (R u65 Z68 65) 70),Z1404,(R Z2883 u64 64),Z4028⟩,⟨Z503,Z1775,Z3432,Z503⟩,⟨(R u50 Z854 50),(R (R Z2140 u44 44) u58 58),Z3737,(R u50 Z854 50)⟩,⟨(R u71 Z1144 71),Z2482,Z3923,(R u71 Z1144 71)⟩⟩,⟨⟨(R u6 Z257 6),(R u32 Z1482 32),(R (R (R (R Z3074 u52 52) u58 58) u59 59) u64 64),(R Z4054 u109 109)⟩,⟨Z596,Z1851,Z3514,Z596⟩,⟨Z933,Z2260,Z3791,Z933⟩,⟨(R u57 Z1226 57),(R (R Z2618 u52 52) u59 59),Z3949,(R u57 Z1226 57)⟩⟩,⟨⟨(R u71 (R Z314 u69 69) 71),(R u63 Z1547 63),(R (R (R u63 (R Z3236 u59 59) 63) u64 64) u191 191),(R Z4082 u93 93)⟩,⟨(R u70 Z677 70),(R u7 Z1974 7),Z3579,(R u70 Z677 70)⟩,⟨Z984,Z2329,Z3840,Z984⟩,⟨(R (R Z1320 u89 89) u122 122),Z2693,Z3972,(R (R Z1320 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z27 65),Z1385,(R u63 Z2817 63),Z4007⟩,⟨Z450,Z1720,Z3373,Z4141⟩,⟨(R u32 Z755 32),(R u57 (R u43 Z2067 43) 57),Z3707,(R u32 Z755 32)⟩,⟨Z1079,(R u43 Z2395 43),Z3907,Z1079⟩⟩,⟨⟨(R u7 (R u1 Z101 1) 7),Z1411,Z2906,(R Z4034 u93 93)⟩,⟨(R Z550 u44 44),Z1803,Z3437,(R Z550 u44 44)⟩,⟨(R u50 Z863 50),Z2158,Z3759,(R u50 Z863 50)⟩,⟨(R u71 Z1156 71),(R u57 (R u50 Z2490 50) 57),(R Z3929 u117 117),(R u71 Z1156 71)⟩⟩,⟨⟨(R u70 Z279 70),(R u32 Z1492 32),(R (R Z3099 u122 122) u123 123),Z4060⟩,⟨Z633,(R Z1878 u5 5),Z3559,Z633⟩,⟨Z947,Z2265,Z3823,Z947⟩,⟨Z1237,(R Z2643 u113 113),Z3956,Z1237⟩⟩,⟨⟨(R u7 (R u6 Z319 6) 7),(R u32 Z1595 32),(R u126 Z3304 126),(R Z4087 u93 93)⟩,⟨(R u7 Z703 7),(R u71 Z1993 71),Z3596,(R u7 Z703 7)⟩,⟨Z999,Z2334,Z3859,Z999⟩,⟨(R Z1346 u59 59),Z2704,Z3980,(R Z1346 u59 59)⟩⟩⟩,⟨⟨⟨(R (R u65 Z34 65) u69 69),Z1389,Z2829,Z4017⟩,⟨Z463,(R Z1742 u114 114),Z3385,Z4155⟩,⟨(R Z786 u96 96),(R u57 (R u43 Z2076 43) 57),Z3713,(R Z786 u96 96)⟩,⟨(R u70 Z1099 70),(R u63 (R u43 Z2401 43) 63),(R Z3911 u93 93),(R u70 Z1099 70)⟩⟩,⟨⟨(R u71 (R u65 Z127 65) 71),Z1421,Z2910,Z4040⟩,⟨Z560,(R (R Z1824 u44 44) u52 52),Z3469,Z560⟩,⟨(R Z894 u114 114),(R (R Z2167 u105 105) u122 122),Z3775,(R Z894 u114 114)⟩,⟨(R u32 Z1181 32),(R u57 Z2499 57),Z3933,(R u32 Z1181 32)⟩⟩,⟨⟨(R u7 Z287 7),(R (R Z1528 u93 93) u96 96),(R Z3103 u123 123),(R Z4068 u109 109)⟩,⟨(R u6 Z644 6),(R u6 Z1918 6),Z3568,(R u6 Z644 6)⟩,⟨(R Z973 u52 52),Z2269,Z3828,(R Z973 u52 52)⟩,⟨(R Z1293 u58 58),Z2679,(R Z3962 u109 109),(R Z1293 u58 58)⟩⟩,⟨⟨(R u1 Z373 1),(R (R u32 Z1612 32) u64 64),Z3319,Z4107⟩,⟨(R u71 Z720 71),(R u71 Z2004 71),Z3620,(R u71 Z720 71)⟩,⟨Z1003,(R u126 Z2367 126),Z3863,Z1003⟩,⟨(R (R Z1371 u89 89) u123 123),Z2753,Z3985,(R (R Z1371 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u1 Z16 1),(R u32 Z1376 32),(R u50 Z2766 50),Z3993⟩,⟨(R (R Z417 u89 89) u105 105),(R (R Z1687 u105 105) u113 113),Z3331,(R Z4118 u117 117)⟩,⟨(R u71 Z732 71),Z2023,Z3654,(R u71 Z732 71)⟩,⟨(R (R (R Z1054 u69 69) u93 93) u117 117),(R u126 Z2374 126),Z3881,(R (R (R Z1054 u69 69) u93 93) u117 117)⟩⟩,⟨⟨(R u70 (R u65 Z62 65) 70),(R u32 Z1394 32),Z2863,Z4024⟩,⟨(R u43 Z481 43),(R u43 Z1760 43),Z3412,(R u43 Z481 43)⟩,⟨(R (R Z840 u89 89) u113 113),Z2117,Z3724,(R (R Z840 u89 89) u113 113)⟩,⟨(R u7 Z1126 7),(R (R Z2460 u44 44) u64 64),Z3918,(R u7 Z1126 7)⟩⟩,⟨⟨Z190,(R Z1453 u61 61),(R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61),(R Z4049 u93 93)⟩,⟨Z577,Z1839,Z3509,Z577⟩,⟨Z924,(R (R (R u43 Z2193 43) u44 44) u59 59),Z3786,Z924⟩,⟨(R u57 Z1220 57),Z2594,Z3946,(R u57 Z1220 57)⟩⟩,⟨⟨(R u71 Z311 71),(R u63 (R u32 Z1541 32) 63),(R (R (R u63 (R (R Z3233 u59 59) u61 61) 63) u64 64) u191 191),(R Z4078 u93 93)⟩,⟨(R u70 Z670 70),(R u7 Z1965 7),Z3575,(R u70 Z670 70)⟩,⟨Z978,(R Z2299 u61 61),Z3835,Z978⟩,⟨(R (R Z1317 u89 89) u122 122),Z2690,(R Z3969 u117 117),(R (R Z1317 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z23 65),(R u32 Z1381 32),(R u63 Z2808 63),Z4000⟩,⟨Z437,(R u50 Z1705 50),Z3339,(R (R Z4135 u109 109) u117 117)⟩,⟨(R u32 Z749 32),Z2045,Z3675,(R u32 Z749 32)⟩,⟨(R u6 Z1073 6),(R u63 (R u43 Z2388 43) 63),Z3904,(R u6 Z1073 6)⟩⟩,⟨⟨(R u7 (R u1 Z89 1) 7),Z1405,(R (R Z2884 u52 52) u64 64),Z4029⟩,⟨Z512,Z1778,Z3433,Z512⟩,⟨Z856,(R (R Z2141 u44 44) u58 58),Z3741,Z856⟩,⟨(R u71 Z1146 71),Z2483,Z3924,(R u71 Z1146 71)⟩⟩,⟨⟨(R u6 Z263 6),(R u32 Z1483 32),(R (R (R (R Z3075 u44 44) u58 58) u59 59) u64 64),Z4055⟩,⟨Z599,Z1852,Z3519,Z599⟩,⟨Z939,Z2261,Z3792,Z939⟩,⟨(R u57 Z1229 57),Z2627,Z3950,(R u57 Z1229 57)⟩⟩,⟨⟨(R u7 (R u6 Z316 6) 7),(R u63 Z1549 63),(R (R u63 (R (R Z3237 u59 59) u61 61) 63) u191 191),(R Z4084 u93 93)⟩,⟨(R u7 Z694 7),(R u7 Z1977 7),Z3589,(R u7 Z694 7)⟩,⟨Z990,Z2330,Z3841,Z990⟩,⟨Z1322,(R Z2694 u114 114),Z3973,Z1322⟩⟩⟩,⟨⟨⟨(R u65 Z31 65),(R u32 Z1386 32),(R u63 Z2820 63),Z4009⟩,⟨Z457,Z1721,Z3375,(R Z4142 u117 117)⟩,⟨(R u32 Z758 32),(R u57 Z2070 57),Z3708,(R u32 Z758 32)⟩,⟨(R u70 Z1091 70),(R u63 Z2396 63),Z3908,(R u70 Z1091 70)⟩⟩,⟨⟨(R u71 (R u65 Z115 65) 71),Z1415,Z2907,Z4036⟩,⟨(R Z551 u44 44),(R (R Z1820 u44 44) u52 52),Z3439,(R Z551 u44 44)⟩,⟨Z866,Z2161,Z3760,Z866⟩,⟨Z1163,(R u57 (R u50 Z2493 50) 57),(R Z3930 u117 117),Z1163⟩⟩,⟨⟨(R u70 (R Z280 u69 69) 70),(R u32 Z1493 32),(R (R Z3100 u122 122) u123 123),(R Z4063 u93 93)⟩,⟨(R u6 Z638 6),(R (R (R Z1902 u69 69) u109 109) u117 117),Z3563,(R u6 Z638 6)⟩,⟨Z951,Z2266,Z3824,Z951⟩,⟨Z1269,(R (R Z2644 u113 113) u123 123),Z3957,Z1269⟩⟩,⟨⟨(R u71 (R u70 Z342 70) 71),(R u32 Z1601 32),Z3307,Z4102⟩,⟨Z709,(R u71 Z1994 71),Z3615,Z709⟩,⟨Z1000,Z2336,Z3860,Z1000⟩,⟨(R Z1347 u59 59),Z2713,Z3981,(R Z1347 u59 59)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z36 1) 6),Z1390,Z2838,(R Z4018 u93 93)⟩,⟨Z466,Z1746,Z3386,(R Z4159 u117 117)⟩,⟨(R Z789 u96 96),(R u57 (R u43 Z2078 43) 57),Z3716,(R Z789 u96 96)⟩,⟨(R u70 Z1100 70),(R (R (R Z2434 u107 107) u109 109) u127 127),(R Z3912 u93 93),(R u70 Z1100 70)⟩⟩,⟨⟨Z161,(R Z1427 u96 96),Z2911,Z4042⟩,⟨Z572,(R (R Z1825 u44 44) u52 52),Z3488,Z572⟩,⟨Z898,(R (R Z2168 u105 105) u122 122),Z3776,Z898⟩,⟨Z1186,(R (R (R u50 Z2562 50) u52 52) u58 58),Z3934,Z1186⟩⟩,⟨⟨(R u7 (R Z298 u5 5) 7),Z1534,(R u126 (R u125 Z3193 125) 126),Z4069⟩,⟨(R u6 Z648 6),(R u6 Z1924 6),Z3569,(R u6 Z648 6)⟩,⟨(R Z974 u52 52),(R Z2271 u107 107),Z3829,(R Z974 u52 52)⟩,⟨(R Z1295 u58 58),Z2680,Z3963,(R Z1295 u58 58)⟩⟩,⟨⟨(R u1 Z382 1),(R (R u32 Z1613 32) u64 64),Z3320,(R Z4108 u117 117)⟩,⟨(R u71 Z721 71),Z2011,Z3629,(R u71 Z721 71)⟩,⟨Z1013,Z2368,Z3864,Z1013⟩,⟨(R (R Z1372 u89 89) u123 123),(R u50 Z2754 50),Z3986,(R (R Z1372 u89 89) u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R (R u1 Z18 1) u5 5),Z1377,(R u126 Z2793 126),(R Z3997 u109 109)⟩,⟨Z421,Z1693,Z3333,Z4120⟩,⟨Z735,Z2028,Z3656,Z735⟩,⟨Z1057,Z2382,Z3895,Z1057⟩⟩,⟨⟨(R u70 (R u65 Z66 65) 70),Z1395,Z2869,Z4026⟩,⟨(R u43 Z484 43),(R u43 Z1763 43),Z3415,(R u43 Z484 43)⟩,⟨Z845,Z2126,Z3733,Z845⟩,⟨(R u7 Z1130 7),Z2466,(R Z3921 u109 109),(R u7 Z1130 7)⟩⟩,⟨⟨(R u6 Z255 6),(R Z1454 u61 61),Z3052,Z4051⟩,⟨Z579,Z1848,Z3510,Z579⟩,⟨Z926,(R (R (R u43 Z2194 43) u44 44) u59 59),Z3787,Z926⟩,⟨(R u57 Z1223 57),(R (R Z2615 u52 52) u59 59),Z3947,(R u57 Z1223 57)⟩⟩,⟨⟨(R u71 Z312 71),(R u63 (R u32 Z1543 32) 63),(R (R (R u63 (R (R Z3234 u59 59) u61 61) 63) u64 64) u191 191),(R Z4079 u93 93)⟩,⟨(R u70 Z673 70),(R u7 Z1967 7),Z3577,(R u70 Z673 70)⟩,⟨Z980,(R Z2300 u61 61),Z3837,Z980⟩,⟨(R (R Z1318 u89 89) u122 122),Z2691,(R Z3970 u117 117),(R (R Z1318 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z25 65),(R u32 Z1382 32),(R u63 Z2811 63),Z4003⟩,⟨Z440,(R u50 Z1707 50),Z3341,(R Z4136 u109 109)⟩,⟨(R u32 Z751 32),Z2051,Z3689,(R u32 Z751 32)⟩,⟨(R u6 Z1074 6),(R u63 Z2390 63),Z3905,(R u6 Z1074 6)⟩⟩,⟨⟨(R u7 (R u1 Z99 1) 7),Z1409,(R (R Z2885 u52 52) u64 64),Z4032⟩,⟨(R Z522 u107 107),(R Z1794 u107 107),Z3434,(R Z522 u107 107)⟩,⟨(R u50 Z858 50),(R Z2142 u58 58),Z3743,(R u50 Z858 50)⟩,⟨(R u71 Z1153 71),Z2485,Z3927,(R u71 Z1153 71)⟩⟩,⟨⟨(R u6 (R Z264 u5 5) 6),(R u32 Z1484 32),(R (R (R (R Z3078 u44 44) u52 52) u58 58) u64 64),Z4057⟩,⟨(R Z601 u5 5),Z1860,Z3531,(R Z601 u5 5)⟩,⟨Z942,Z2262,Z3801,Z942⟩,⟨(R u57 Z1234 57),(R (R Z2641 u113 113) u123 123),(R Z3952 u93 93),(R u57 Z1234 57)⟩⟩,⟨⟨(R u7 (R u6 Z317 6) 7),(R (R (R Z1584 u93 93) u96 96) u127 127),(R u126 Z3301 126),(R (R Z4085 u93 93) u117 117)⟩,⟨(R u7 Z695 7),(R u7 Z1978 7),Z3591,(R u7 Z695 7)⟩,⟨Z995,Z2331,Z3854,Z995⟩,⟨(R Z1344 u59 59),(R Z2697 u114 114),Z3974,(R Z1344 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z32 65),(R u32 Z1387 32),(R u63 Z2821 63),Z4015⟩,⟨Z459,Z1724,Z3382,Z4144⟩,⟨Z761,(R u57 Z2072 57),Z3710,Z761⟩,⟨(R u70 Z1095 70),(R u63 Z2398 63),Z3909,(R u70 Z1095 70)⟩⟩,⟨⟨(R u71 (R u65 Z125 65) 71),Z1416,Z2908,Z4037⟩,⟨(R Z552 u44 44),(R Z1822 u52 52),Z3443,(R Z552 u44 44)⟩,⟨Z873,(R (R Z2164 u105 105) u122 122),Z3762,Z873⟩,⟨(R u32 Z1168 32),(R u57 (R u50 Z2496 50) 57),Z3931,(R u32 Z1168 32)⟩⟩,⟨⟨(R u7 Z285 7),(R u126 Z1525 126),(R (R Z3101 u122 122) u123 123),Z4065⟩,⟨(R u6 Z641 6),(R (R (R Z1904 u69 69) u109 109) u117 117),Z3564,(R u6 Z641 6)⟩,⟨Z954,Z2267,Z3825,Z954⟩,⟨(R Z1291 u58 58),(R (R Z2646 u113 113) u123 123),Z3958,(R Z1291 u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z343 70) 71),(R (R u32 Z1609 32) u64 64),Z3317,(R Z4104 u109 109)⟩,⟨(R u71 Z714 71),(R u71 Z2000 71),Z3616,(R u71 Z714 71)⟩,⟨Z1001,(R Z2352 u62 62),Z3861,Z1001⟩,⟨Z1353,(R Z2721 u61 61),Z3983,Z1353⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z40 1) 6),Z1391,Z2839,Z4020⟩,⟨Z469,(R u43 Z1748 43),Z3388,Z4162⟩,⟨Z792,(R u57 (R u43 Z2080 43) 57),Z3718,Z792⟩,⟨(R u70 Z1102 70),Z2435,Z3915,(R u70 Z1102 70)⟩⟩,⟨⟨Z187,(R Z1450 u61 61),(R u57 Z2926 57),(R Z4043 u117 117)⟩,⟨Z574,Z1831,Z3500,Z574⟩,⟨Z902,(R u43 Z2181 43),Z3778,Z902⟩,⟨Z1196,(R (R (R u50 Z2563 50) u52 52) u58 58),Z3943,Z1196⟩⟩,⟨⟨(R u71 Z308 71),(R u32 Z1535 32),(R u126 (R Z3210 u122 122) 126),Z4071⟩,⟨(R u6 Z650 6),Z1926,Z3570,(R u6 Z650 6)⟩,⟨(R Z975 u52 52),(R Z2274 u107 107),Z3830,(R Z975 u52 52)⟩,⟨Z1306,Z2681,Z3964,Z1306⟩⟩,⟨⟨(R u1 Z385 1),(R u1 Z1653 1),Z3321,Z4110⟩,⟨(R u71 Z726 71),Z2016,Z3645,(R u71 Z726 71)⟩,⟨Z1019,(R u126 Z2369 126),Z3866,Z1019⟩,⟨(R Z1373 u123 123),(R u50 Z2759 50),(R Z3987 u93 93),(R Z1373 u123 123)⟩⟩⟩⟩,⟨⟨⟨⟨(R u65 Z21 65),Z1378,(R u126 Z2794 126),(R Z3998 u109 109)⟩,⟨Z424,Z1695,Z3335,(R Z4132 u109 109)⟩,⟨Z739,Z2034,Z3658,Z739⟩,⟨(R u6 Z1060 6),(R u43 Z2383 43),Z3899,(R u6 Z1060 6)⟩⟩,⟨⟨(R u70 (R u65 Z67 65) 70),Z1403,(R Z2882 u52 52),(R Z4027 u117 117)⟩,⟨Z495,Z1769,Z3427,Z495⟩,⟨Z847,(R (R Z2138 u44 44) u58 58),Z3735,Z847⟩,⟨(R u71 Z1142 71),Z2472,(R Z3922 u109 109),(R u71 Z1142 71)⟩⟩,⟨⟨(R u6 Z256 6),Z1481,(R (R (R (R (R Z3073 u44 44) u52 52) u58 58) u59 59) u64 64),Z4052⟩,⟨Z590,Z1850,Z3512,Z590⟩,⟨Z929,(R (R (R u43 Z2195 43) u44 44) u59 59),Z3789,Z929⟩,⟨(R u57 Z1225 57),(R (R Z2616 u52 52) u59 59),Z3948,(R u57 Z1225 57)⟩⟩,⟨⟨(R u71 Z313 71),(R u63 (R u32 Z1544 32) 63),(R (R (R u63 (R Z3235 u61 61) 63) u64 64) u191 191),(R (R Z4081 u93 93) u109 109)⟩,⟨(R u70 Z676 70),(R u7 Z1968 7),Z3578,(R u70 Z676 70)⟩,⟨Z981,(R Z2302 u61 61),Z3839,Z981⟩,⟨(R (R Z1319 u89 89) u122 122),Z2692,Z3971,(R (R Z1319 u89 89) u122 122)⟩⟩⟩,⟨⟨⟨(R u65 Z26 65),Z1383,(R u63 Z2815 63),(R Z4005 u117 117)⟩,⟨Z442,(R u50 Z1710 50),Z3372,(R Z4137 u109 109)⟩,⟨Z752,Z2054,Z3696,Z752⟩,⟨(R u6 Z1077 6),(R u63 (R u43 Z2394 43) 63),Z3906,(R u6 Z1077 6)⟩⟩,⟨⟨(R u7 (R u1 Z100 1) 7),Z1410,Z2888,Z4033⟩,⟨(R Z526 u107 107),Z1799,Z3436,(R Z526 u107 107)⟩,⟨(R u50 Z860 50),(R (R Z2143 u44 44) u58 58),Z3756,(R u50 Z860 50)⟩,⟨(R u71 Z1155 71),Z2487,Z3928,(R u71 Z1155 71)⟩⟩,⟨⟨(R u70 Z278 70),Z1486,Z3097,(R Z4058 u117 117)⟩,⟨(R Z602 u5 5),Z1869,Z3545,(R Z602 u5 5)⟩,⟨Z945,Z2263,Z3803,Z945⟩,⟨(R u57 Z1235 57),(R (R Z2642 u113 113) u123 123),Z3955,(R u57 Z1235 57)⟩⟩,⟨⟨(R u7 (R u6 Z318 6) 7),(R u32 Z1589 32),(R u126 Z3302 126),(R Z4086 u93 93)⟩,⟨(R u7 Z700 7),(R u71 Z1991 71),Z3593,(R u7 Z700 7)⟩,⟨Z998,Z2333,Z3858,Z998⟩,⟨(R Z1345 u59 59),Z2703,Z3979,(R Z1345 u59 59)⟩⟩⟩,⟨⟨⟨(R u65 Z33 65),(R u32 Z1388 32),(R u63 Z2824 63),Z4016⟩,⟨Z460,Z1730,Z3384,(R Z4153 u117 117)⟩,⟨Z769,(R u57 Z2074 57),Z3712,Z769⟩,⟨(R u70 Z1097 70),(R u63 (R u43 Z2399 43) 63),Z3910,(R u70 Z1097 70)⟩⟩,⟨⟨(R u71 (R u65 Z126 65) 71),Z1417,Z2909,(R Z4039 u109 109)⟩,⟨(R Z553 u44 44),(R (R Z1823 u44 44) u52 52),Z3467,(R Z553 u44 44)⟩,⟨Z882,(R (R Z2166 u105 105) u122 122),Z3763,Z882⟩,⟨(R u32 Z1174 32),(R u57 (R u50 Z2497 50) 57),Z3932,(R u32 Z1174 32)⟩⟩,⟨⟨(R u7 Z286 7),(R u126 Z1526 126),(R (R Z3102 u122 122) u123 123),Z4066⟩,⟨(R u6 Z642 6),Z1905,Z3566,(R u6 Z642 6)⟩,⟨Z972,Z2268,Z3827,Z972⟩,⟨(R Z1292 u58 58),Z2678,(R Z3961 u109 109),(R Z1292 u58 58)⟩⟩,⟨⟨(R u71 (R u70 Z344 70) 71),(R (R u32 Z1610 32) u64 64),Z3318,Z4105⟩,⟨(R u71 Z717 71),(R u71 Z2003 71),Z3619,(R u71 Z717 71)⟩,⟨Z1002,Z2366,Z3862,Z1002⟩,⟨(R (R Z1370 u89 89) u123 123),(R Z2722 u61 61),Z3984,(R (R Z1370 u89 89) u123 123)⟩⟩⟩,⟨⟨⟨(R u6 (R u1 Z41 1) 6),(R u32 Z1392 32),(R (R Z2858 u117 117) u127 127),Z4021⟩,⟨Z474,Z1752,Z3390,Z474⟩,⟨(R u1 Z811 1),(R u57 Z2081 57),Z3721,(R u1 Z811 1)⟩,⟨(R u7 Z1118 7),(R (R Z2456 u44 44) u64 64),Z3916,(R u7 Z1118 7)⟩⟩,⟨⟨Z188,(R Z1451 u61 61),(R u57 Z2927 57),Z4045⟩,⟨Z575,Z1834,Z3501,Z575⟩,⟨Z905,(R u43 Z2188 43),Z3780,Z905⟩,⟨(R Z1210 u96 96),(R (R (R u50 Z2565 50) u52 52) u58 58),Z3944,(R Z1210 u96 96)⟩⟩,⟨⟨(R u71 Z309 71),(R u32 Z1537 32),(R u63 Z3231 63),(R Z4072 u117 117)⟩,⟨(R u6 Z653 6),(R u70 Z1935 70),Z3572,(R u6 Z653 6)⟩,⟨(R Z976 u52 52),Z2289,Z3832,(R Z976 u52 52)⟩,⟨Z1307,Z2682,Z3967,Z1307⟩⟩,⟨⟨Z391,Z1661,Z3323,(R Z4114 u109 109)⟩,⟨(R u71 Z729 71),Z2019,Z3652,(R u71 Z729 71)⟩,⟨Z1022,(R u126 Z2371 126),Z3868,Z1022⟩,⟨(R (R Z1374 u89 89) u123 123),(R u50 Z2760 50),(R Z3988 u93 93),(R (R Z1374 u89 89) u123 123)⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=5) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  exact refute (finish_target 5 217 checked0 prog1 ready1)
