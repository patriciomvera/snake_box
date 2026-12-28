import OMAReductions.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1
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
private def s2440891 : Store4 := (node (node (node (node (node (node (lf 286739) (lf 3227941) (lf 286739) (lf 286739)) (lf 102816082649251) (lf 9371810785588751483038) (lf 15101206689)) (node (node (lf 954848893111279762) (lf 119856968712216) (lf 954848893111279762) (lf 954848893111279762)) (lf 106114751783085) (lf 1646665) (lf 7584194637)) (node (node (lf 12684894365) (lf 119859653066816) (lf 12684894365) (lf 12684894365)) (lf 66524279136281) (lf 7449862223) (lf 132507192107185)) (node (lf 10773132750418941878306) (lf 68723839311925) (lf 51683154083914) (lf 140203773386943))) (node (node (node (lf 13423149193) (lf 3178809) (lf 13423149193) (lf 13423149193)) (lf 4094009381) (lf 106115557171377) (lf 7248560164)) (node (node (lf 252219172996694036) (lf 123156577386536) (lf 252219172996694036) (lf 252219172996694036)) (lf 3959873587) (lf 128106595131529) (lf 1135039063399170220)) (node (node (lf 10805829783) (lf 139651399532616) (lf 10805829783) (lf 10805829783)) (lf 106115288719529) (lf 62128917192777) (lf 9445818464107209818288)) (node (lf 10846928735012546469922) (lf 106115557138605) (lf 16980336797) (lf 141303956250817))) (node (node (node (lf 1204243) (lf 3342663) (lf 1204243) (lf 1204243)) (lf 3288719399) (lf 13356277955) (lf 136904835915977)) (node (node (lf 7969822186296669536392) (lf 128654940913716) (lf 7969822186296669536392) (lf 7969822186296669536392)) (lf 270246767524872212) (lf 129207314784459) (lf 69826438291535)) (node (node (lf 10625612834976808796184) (lf 2064508) (lf 10625612834976808796184) (lf 10625612834976808796184)) (lf 9150449853405433594024) (lf 5704933443) (lf 17249018073)) (node (lf 252227970163589156) (lf 35738356244511) (lf 53332690034719) (lf 3350935))) (node (node (node (lf 46732801122323) (lf 3342701) (lf 46732801122323) (lf 46732801122323)) (lf 12819226791) (lf 117111747322053) (lf 131407411765419)) (node (node (lf 120409073868947) (lf 138550679928886) (lf 120409073868947) (lf 120409073868947)) (lf 12416639143) (lf 15906480331) (lf 140203773485263)) (node (node (lf 3422855203) (lf 131956831289446) (lf 3422855203) (lf 3422855203)) (lf 104466222637210) (lf 118761551593620) (lf 140754468831420)) (node (lf 8560118005452542083208) (lf 106115691405471) (lf 1144037465621381278) (lf 3178773)))) (node (node (node (node (lf 1335443) (lf 3309863) (lf 1335443) (lf 1335443)) (lf 837765199746654370) (lf 35738356162593) (lf 876643)) (node (node (lf 30238650343447) (lf 131951596797976) (lf 30238650343447) (lf 30238650343447)) (lf 132504104607919) (lf 43985364631620) (lf 8389501005)) (node (node (lf 1548445) (lf 131954281152576) (lf 1548445) (lf 1548445)) (lf 31339638497305) (lf 13893198023) (lf 141303419363537)) (node (lf 99517413531813) (lf 68723570810909) (lf 14967070923) (lf 141304359002337))) (node (node (node (lf 147339658756124) (lf 3277117) (lf 147339658756124) (lf 147339658756124)) (lf 11611234469) (lf 7121298999747529801888) (lf 56631493189671)) (node (node (lf 119307280507029) (lf 136350717116456) (lf 119307280507029) (lf 119307280507029)) (lf 3959840787) (lf 8560226109437932765320) (lf 62129856929871)) (node (node (lf 12819095707) (lf 126458065109076) (lf 12819095707) (lf 12819095707)) (lf 136901614297241) (lf 114912858317001) (lf 811059)) (node (lf 100616656707747) (lf 139101174472861) (lf 16980385997) (lf 9482770506747171569856))) (node (node (node (lf 5570207763) (lf 3293515) (lf 5570207763) (lf 5570207763)) (lf 4228243499) (lf 1613893) (lf 132506789159081)) (node (node (lf 50031738724379) (lf 139650057355316) (lf 50031738724379) (lf 50031738724379)) (lf 101167217803412) (lf 129207314768067) (lf 132507192090855)) (node (node (lf 123705863954585) (lf 128657491050586) (lf 123705863954585) (lf 123705863954585)) (lf 1531963) (lf 12470404363979179180050) (lf 16711884985)) (node (lf 97318121824421) (lf 69823350956079) (lf 69825364451359) (lf 3178765))) (node (node (node (lf 46732801187861) (lf 3342703) (lf 46732801187861) (lf 46732801187861)) (lf 1450033) (lf 116561924391109) (lf 129758144315562)) (node (node (lf 1286173) (lf 116560715481146) (lf 1286173) (lf 1286173)) (lf 12282290327) (lf 1679557) (lf 8855513644349823500462)) (node (node (lf 11208532131) (lf 131957099724906) (lf 11208532131) (lf 11208532131)) (lf 1548349) (lf 136903762026697) (lf 8523726910)) (node (lf 58827831877675) (lf 140200686117039) (lf 6510329936) (lf 3162391)))) (node (node (node (node (lf 1122313) (lf 3260715) (lf 1122313) (lf 1122313)) (lf 1417261) (lf 292766964886405152) (lf 6913024067)) (node (node (lf 100615985504407) (lf 98967321215016) (lf 100615985504407) (lf 100615985504407)) (lf 132504104607913) (lf 114912455614661) (lf 132507057873101)) (node (node (lf 4228128799) (lf 116561655005256) (lf 4228128799) (lf 4228128799)) (lf 66524816023593) (lf 16040714439) (lf 141303419347153)) (node (lf 1368103) (lf 106115557187757) (lf 15101288661) (lf 141304358772929))) (node (node (node (lf 13691617436) (lf 3350935) (lf 13691617436) (lf 13691617436)) (lf 12685025453) (lf 9445602264933327044768) (lf 16040927463)) (node (node (lf 119307817394325) (lf 102266661453876) (lf 119307817394325) (lf 119307817394325)) (lf 33538661834789) (lf 1663051) (lf 62129856897071)) (node (node (lf 14966841503) (lf 138552693194836) (lf 14966841503) (lf 14966841503)) (lf 101716973658265) (lf 123709085556937) (lf 2040039)) (node (lf 100617059360931) (lf 9298023808194401697964) (lf 1135030266031145164) (lf 3162371))) (node (node (node (lf 10134659219) (lf 3342673) (lf 10134659219) (lf 10134659219)) (lf 7449600047) (lf 46734412161093) (lf 1117020816129196200)) (node (node (lf 10404368998033204142098) (lf 116560447045686) (lf 10404368998033204142098) (lf 10404368998033204142098)) (lf 34638307680295) (lf 5167996997) (lf 140203907735783)) (node (node (lf 123708011454621) (lf 139652607492186) (lf 123708011454621) (lf 123708011454621)) (lf 279256166205636650) (lf 5704925204) (lf 2072701)) (node (lf 101716168335497) (lf 69823216705591) (lf 123710025195679) (lf 3293453))) (node (node (node (lf 99516071190675) (lf 92369177608216) (lf 99516071190675) (lf 99516071190675)) (lf 35737416605737) (lf 56630151012419) (lf 68727060930667)) (node (node (lf 2214830101) (lf 128655343566906) (lf 2214830101) (lf 2214830101)) (lf 31339772813353) (lf 5436465227) (lf 62129856946257)) (node (node (lf 1351717) (lf 136355548954736) (lf 1351717) (lf 1351717)) (lf 68723839311931) (lf 123709622395033) (lf 17249067247)) (node (lf 10994736874783114616866) (lf 140200551866551) (lf 6510215200) (lf 3195163)))) (node (node (node (node (lf 145140367032329) (lf 3244337) (lf 145140367032329) (lf 145140367032329)) (lf 7315234859) (lf 141300197744829) (lf 7315677253)) (node (node (lf 100066162573463) (lf 109962437656616) (lf 100066162573463) (lf 100066162573463)) (lf 3691421747) (lf 119311039013061) (lf 139104396091597)) (node (node (lf 6375596059) (lf 128656283091016) (lf 6375596059) (lf 6375596059)) (lf 106115288719541) (lf 53331750412361) (lf 132506789224625)) (node (lf 56628540153895) (lf 103916399665309) (lf 14698586317) (lf 141304224686305))) (node (node (node (lf 1433759) (lf 3342661) (lf 1433759) (lf 1433759)) (lf 15906349229) (lf 5033730115) (lf 1071984270166769830)) (node (node (lf 119309428072601) (lf 1474612) (lf 119309428072601) (lf 119309428072601)) (lf 33538661720085) (lf 12175256455500821782594) (lf 61030076833871)) (node (node (lf 53330676293663) (lf 1884262) (lf 53330676293663) (lf 53330676293663)) (lf 136902151184553) (lf 1008921229322191048) (lf 1892535)) (node (lf 1384489) (lf 9298023808193998979228) (lf 1135030265628426396) (lf 3227907))) (node (node (node (lf 1220629) (lf 3178861) (lf 1220629) (lf 1220629)) (lf 16040468655) (lf 11953868503918762827842) (lf 495455339820105770)) (node (node (lf 120409073885339) (lf 126456051843126) (lf 120409073885339) (lf 120409073885339)) (lf 279253966913847318) (lf 7315497029) (lf 140203907735727)) (node (node (lf 1008911880453079196) (lf 136354475212896) (lf 1008911880453079196) (lf 1008911880453079196)) (lf 279255615845777434) (lf 14564368581) (lf 8389492796)) (node (lf 128105521160329) (lf 69823216672799) (lf 140202699612319) (lf 3244303))) (node (node (node (lf 99516339658901) (lf 105563317338136) (lf 99516339658901) (lf 99516339658901)) (lf 11216124826914795126824) (lf 127007486189767) (lf 7315742765)) (node (node (lf 10537361557) (lf 139650460008506) (lf 10537361557) (lf 10537361557)) (lf 35737953558553) (lf 6375989323) (lf 508967238280806448)) (node (node (lf 29140078370853) (lf 139654620758136) (lf 29140078370853) (lf 29140078370853)) (lf 68723570860077) (lf 1117015867454554264) (lf 141304358887615)) (node (lf 129204361732267) (lf 140200551833759) (lf 123710025113761) (lf 3211553))))) (node (node (node (node (node (lf 548883) (lf 3309861) (lf 548883) (lf 548883)) (lf 129204361715875) (lf 9371810785588483047582) (lf 123709622460577)) (node (node (lf 954862087519248530) (lf 123155503644696) (lf 954862087519248530) (lf 954862087519248530)) (lf 132503030849709) (lf 44535120453701) (lf 7584194605)) (node (node (lf 1319069) (lf 123158187999296) (lf 1319069) (lf 1319069)) (lf 35737953542185) (lf 14027448523) (lf 141303419363561)) (node (lf 95119098552483) (lf 68723839311917) (lf 51683154083866) (lf 1153061708313116862))) (node (node (node (lf 368669) (lf 3211577) (lf 368669) (lf 368669)) (lf 7315234853) (lf 106115557105825) (lf 6577225764)) (node (node (lf 252219172996694024) (lf 126455112319016) (lf 252219172996694024) (lf 252219172996694024)) (lf 3691405347) (lf 119311039013001) (lf 1957999)) (node (node (lf 12819112095) (lf 1736788) (lf 12819112095) (lf 12819112095)) (lf 106115288719513) (lf 12396644407632502292552) (lf 9445818464106941382832)) (node (lf 10847144907794660253730) (lf 106115557138589) (lf 15101239501) (lf 141303956119745))) (node (node (node (lf 1543675923) (lf 3162443) (lf 1543675923) (lf 1543675923)) (lf 4228259887) (lf 13624713411) (lf 128108608430249)) (node (node (lf 7969822190145161576584) (lf 131953475846196) (lf 7969822190145161576584) (lf 7969822190145161576584)) (lf 103915996881045) (lf 120410416439491) (lf 69826438291503)) (node (node (lf 106113677910173) (lf 2080894) (lf 106113677910173) (lf 106113677910173)) (lf 9150449853405433594008) (lf 5704933395) (lf 17249018041)) (node (lf 252224121671548936) (lf 69823350956091) (lf 69825498701903) (lf 3178761))) (node (node (node (lf 29139004497941) (lf 3162479) (lf 29139004497941) (lf 29139004497941)) (lf 16040452263) (lf 112163609419970) (lf 130857723322570)) (node (node (lf 837756402579759250) (lf 139650191573046) (lf 837756402579759250) (lf 837756402579759250)) (lf 105015642742935) (lf 14027432133) (lf 140203773485231)) (node (node (lf 2886000675) (lf 136354877866086) (lf 2886000675) (lf 2886000675)) (lf 855787295844155546) (lf 123709622493385) (lf 2089087)) (node (lf 8560118009301034123400) (lf 140200686117051) (lf 1144036915530023070) (lf 3195157)))) (node (node (node (node (lf 1597587) (lf 3162411) (lf 1597587) (lf 1597587)) (lf 1053937981860438178) (lf 292768064666533936) (lf 811075)) (node (node (lf 1252017190694215698) (lf 136349643374616) (lf 1252017190694215698) (lf 1252017190694215698)) (lf 106114751766697) (lf 40136872591368) (lf 8389500973)) (node (node (lf 1302559) (lf 136352327729216) (lf 1302559) (lf 1302559)) (lf 66524279119913) (lf 14966972619) (lf 141303419347177)) (node (lf 94569275629730) (lf 95507501207548606221221916) (lf 14967070875) (lf 141304359002305))) (node (node (node (lf 1417373) (lf 3309885) (lf 1417373) (lf 1417373)) (lf 12684992683) (lf 9445602264933595545776) (lf 60480052543558)) (node (node (lf 101715631349911) (lf 138549740404776) (lf 101715631349911) (lf 101715631349911)) (lf 92484965266054652776169490) (lf 8560262138234951729288) (lf 62129856929839)) (node (node (lf 14966579355) (lf 128657088397396) (lf 14966579355) (lf 14966579355)) (lf 106115288703145) (lf 132505178595533) (lf 679987)) (node (lf 127004935774371) (lf 139100905971885) (lf 16980385949) (lf 9482770506746634698944))) (node (node (node (lf 1812127763) (lf 3342667) (lf 1812127763) (lf 1812127763)) (lf 7449468971) (lf 4899512387) (lf 136904835670185)) (node (node (lf 50031738740763) (lf 102266795671606) (lf 50031738740763) (lf 50031738740763)) (lf 103366241058964) (lf 981897982156300482) (lf 140203907735787)) (node (node (lf 123708011454623) (lf 131956025983066) (lf 123708011454623) (lf 123708011454623)) (lf 34638710399019) (lf 1744981) (lf 141303956185273)) (node (lf 101716168335525) (lf 69823350956063) (lf 12913153249393756454942) (lf 3195149))) (node (node (node (lf 10182836931263069331474) (lf 3252619) (lf 10182836931263069331474) (lf 10182836931263069331474)) (lf 35737416622121) (lf 1630279) (lf 130857655943338)) (node (node (lf 2214830107) (lf 1523770) (lf 2214830107) (lf 2214830107)) (lf 855785096552431766) (lf 15906480325) (lf 9372026984762097385646)) (node (node (lf 11476967587) (lf 136355146301546) (lf 11476967587) (lf 11476967587)) (lf 35738222026805) (lf 119311307448473) (lf 8523595838)) (node (lf 58827831894059) (lf 140200686117023) (lf 6510329888) (lf 3211543)))) (node (node (node (node (lf 40134926082057) (lf 3309867) (lf 40134926082057) (lf 40134926082057)) (lf 3288703019) (lf 106115691421881) (lf 6913024035)) (node (node (lf 100615985488019) (lf 100066832859176) (lf 100615985488019) (lf 100615985488019)) (lf 864788446912544936) (lf 128106595147973) (lf 132507057873069)) (node (node (lf 6375612447) (lf 1638472) (lf 6375612447) (lf 6375612447)) (lf 66524816023577) (lf 16040845519) (lf 132507057660081)) (node (lf 30239321546787) (lf 106115557187741) (lf 15101288653) (lf 141304224751857))) (node (node (node (lf 385055) (lf 3178821) (lf 385055) (lf 385055)) (lf 15906250925) (lf 9445602263833815416992) (lf 16040911015)) (node (node (lf 101715094446217) (lf 105565196386356) (lf 101715094446217) (lf 101715094446217)) (lf 33538661834773) (lf 58829979623499) (lf 69826572574799)) (node (node (lf 8191210140627843104918) (lf 139652204838996) (lf 8191210140627843104918) (lf 8191210140627843104918)) (lf 136901614280873) (lf 132505178579145) (lf 2039991)) (node (lf 1035923583082487970) (lf 9298023808194401697948) (lf 1008926177527169180) (lf 3187075))) (node (node (node (lf 10403094675) (lf 3277139) (lf 10403094675) (lf 10403094675)) (lf 11879702699) (lf 5167980613) (lf 1925227)) (node (node (lf 102815008792731) (lf 1490998) (lf 102815008792731) (lf 102815008792731)) (lf 279253966913945638) (lf 7315497035) (lf 132507192058063)) (node (node (lf 123708011454617) (lf 126458870415456) (lf 123708011454617) (lf 123708011454617)) (lf 279256166205636634) (lf 46734747664404) (lf 1024108)) (node (lf 128104984289445) (lf 69823216705583) (lf 140202833862863) (lf 3326221))) (node (node (node (lf 117108257235091) (lf 98966247473176) (lf 117108257235091) (lf 117108257235091)) (lf 62126769446957) (lf 1468216364308684866) (lf 62129722712109)) (node (node (lf 4093911069) (lf 131953878499386) (lf 4093911069) (lf 4093911069)) (lf 31339772813337) (lf 5436465223) (lf 62129722499121)) (node (node (lf 29139809902627) (lf 138554572243056) (lf 29139809902627) (lf 29139809902627)) (lf 33539064504365) (lf 136904298930329) (lf 17249067231)) (node (lf 10994736881380318609451) (lf 140200551866543) (lf 15101321425) (lf 3244315)))) (node (node (node (node (lf 110512261243017) (lf 3309873) (lf 110512261243017) (lf 110512261243017)) (lf 3288703013) (lf 106115691389105) (lf 7315677221)) (node (node (lf 100066162565266) (lf 116559507521576) (lf 100066162565266) (lf 100066162565266)) (lf 3959857203) (lf 128107132035269) (lf 139104396091565)) (node (node (lf 6375596055) (lf 131954818023496) (lf 6375596055) (lf 6375596055)) (lf 101717107974313) (lf 62128917192783) (lf 9445818464107210014928)) (node (lf 56628003266595) (lf 139100906021045) (lf 16980336853) (lf 141304224686273))) (node (node (node (lf 1695903) (lf 3162439) (lf 1695903) (lf 1695903)) (lf 8707709976289488486564) (lf 5570601027) (lf 136905372803303)) (node (node (lf 6789122479188201341064) (lf 119858847760436) (lf 6789122479188201341064) (lf 6789122479188201341064)) (lf 270246767524986916) (lf 12175328513094859710530) (lf 61030076833839)) (node (node (lf 53328528777241) (lf 1917034) (lf 53328528777241) (lf 53328528777241)) (lf 136902151184537) (lf 1080987069898670284) (lf 139654621610166)) (node (lf 26940786663461) (lf 1564735) (lf 1826911) (lf 3260675))) (node (node (node (lf 29138736029715) (lf 3195245) (lf 29138736029715) (lf 29138736029715)) (lf 11745452199) (lf 112713432342723) (lf 495454789460115498)) (node (node (lf 102815008776339) (lf 128655075131446) (lf 102815008776339) (lf 102815008776339)) (lf 279253416822489110) (lf 14027432139) (lf 140203773485287)) (node (node (lf 1008911880453062808) (lf 138553498501216) (lf 1008911880453062808) (lf 1008911880453062808)) (lf 105016045559963) (lf 14564368533) (lf 17249050861)) (node (lf 6789194545579406164104) (lf 96111964126363120197550110) (lf 1144037465621479630) (lf 3260687))) (node (node (node (lf 117110136316053) (lf 109961363914776) (lf 117110136316053) (lf 117110136316053)) (lf 11216124835161333678124) (lf 126457260597442) (lf 68726792478797)) (node (node (lf 12684861595) (lf 109964048269376) (lf 12684861595) (lf 12684861595)) (lf 66524816023607) (lf 7449731147) (lf 62129789599792)) (node (node (lf 3020234789) (lf 139654889193596) (lf 3020234789) (lf 3020234789)) (lf 68723570860061) (lf 1117012018828214424) (lf 141304358756543)) (node (lf 102815948431523) (lf 7084410014100092207262) (lf 141302345490593) (lf 3277089))))) (node (node (node (node (node (lf 548899) (lf 3211559) (lf 548899) (lf 548899)) (lf 129205167055019) (lf 9371806279240076607646) (lf 9445746397715736690848)) (node (node (lf 1237015) (lf 126454038577176) (lf 1237015) (lf 1237015)) (lf 106114751783081) (lf 44535120453641) (lf 68727060930637)) (node (node (lf 12684861589) (lf 126456722931776) (lf 12684861589) (lf 12684861589)) (lf 35737953542169) (lf 14966989007) (lf 132507192074449)) (node (lf 99517145063587) (lf 68723839311901) (lf 51683154018330) (lf 141304359002361))) (node (node (node (lf 630813) (lf 3309881) (lf 630813) (lf 630813)) (lf 7315365933) (lf 141300197728433) (lf 7248314404)) (node (node (lf 252219172996677640) (lf 128654135607336) (lf 252219172996677640) (lf 252219172996677640)) (lf 3691405331) (lf 8560262142083443769540) (lf 62129856929895)) (node (node (lf 14966595743) (lf 119860995244116) (lf 14966595743) (lf 14966595743)) (lf 136902151184567) (lf 12396716465226540220488) (lf 9445818463007429755056)) (node (lf 10847144912193109418018) (lf 139101174472885) (lf 16980386005) (lf 141303419248833))) (node (node (node (lf 1812111379) (lf 3195211) (lf 1812111379) (lf 1812111379)) (lf 7449485359) (lf 13624729795) (lf 136905372803273)) (node (node (lf 7969822190145161560200) (lf 136351522422836) (lf 7969822190145161560200) (lf 7969822190145161560200)) (lf 103366442524836) (lf 129206509461699) (lf 110620845065368920025317422)) (node (node (lf 123705863954589) (lf 123159932829786) (lf 123705863954589) (lf 123705863954589)) (lf 9150418326558640242840) (lf 6107586627) (lf 16712016089)) (node (lf 252227970163589128) (lf 35738356211759) (lf 69825498701855) (lf 3211529))) (node (node (node (lf 46731190542357) (lf 3285391) (lf 46731190542357) (lf 46731190542357)) (lf 16040583343) (lf 116561655931074) (lf 130857723322538)) (node (node (lf 981871590655615122) (lf 105565599039546) (lf 981871590655615122) (lf 981871590655615122)) (lf 12819292327) (lf 1712333) (lf 9372026984762366017742)) (node (node (lf 3422871587) (lf 138553901154406) (lf 3422871587) (lf 3422871587)) (lf 103366643761306) (lf 136904298930389) (lf 69826438225983)) (node (lf 8560118009301034107016) (lf 106115691372719) (lf 1843297) (lf 3227925)))) (node (node (node (node (lf 1597603) (lf 3195179) (lf 1597603) (lf 1597603)) (lf 1053944579064430763) (lf 292768064666533920) (lf 811043)) (node (node (lf 87421443301523) (lf 138548666662936) (lf 87421443301523) (lf 87421443301523)) (lf 132503030833321) (lf 43985364631560) (lf 110016824881924623630434348)) (node (node (lf 2214846491) (lf 138551351017536) (lf 2214846491) (lf 2214846491)) (lf 66524279119897) (lf 16040714443) (lf 132507057856721)) (node (lf 98967322140834) (lf 95509714830349899919622172) (lf 14698504347) (lf 141304358904033))) (node (node (node (lf 1679517) (lf 3277119) (lf 1679517) (lf 1679517)) (lf 15906218155) (lf 9445602264933595545760) (lf 60480052543526)) (node (node (lf 119307817394327) (lf 139649252048936) (lf 119307817394327) (lf 119307817394327)) (lf 1482805) (lf 8560262142083443769480) (lf 69826572574823)) (node (node (lf 12819095703) (lf 131955623329876) (lf 12819095703) (lf 12819095703)) (lf 106115288703129) (lf 132505178595529) (lf 6577340466)) (node (lf 100617059377319) (lf 139100905971869) (lf 16980287693) (lf 9482770504547611443392))) (node (node (node (lf 5570224147) (lf 3178833) (lf 5570224147) (lf 5570224147)) (lf 4228243495) (lf 46734412128323) (lf 1117024664621465800)) (node (node (lf 50031738707987) (lf 105565330604086) (lf 50031738707987) (lf 50031738707987)) (lf 846777897163456660) (lf 1053955576194228418) (lf 132507192090831)) (node (node (lf 106113677893785) (lf 136354072559706) (lf 106113677893785) (lf 106113677893785)) (lf 34638710399003) (lf 46734814781461) (lf 136904835801273)) (node (lf 92919941079177) (lf 34638576148527) (lf 123710025195727) (lf 3244301))) (node (node (node (lf 10182981046451145187346) (lf 3187075) (lf 10182981046451145187346) (lf 10182981046451145187346)) (lf 62125695688745) (lf 56629748359235) (lf 1941613)) (node (node (lf 1946378261) (lf 123157785346106) (lf 1946378261) (lf 1946378261)) (lf 1515577) (lf 1941709) (lf 9372022478413690945710)) (node (node (lf 11476983971) (lf 138554169589866) (lf 11476983971) (lf 11476983971)) (lf 35738222026797) (lf 136903762026649) (lf 69826371108926)) (node (lf 58827831861283) (lf 105015911309487) (lf 53332622835744) (lf 3227927)))) (node (node (node (node (lf 145138219417609) (lf 3178801) (lf 145138219417609) (lf 145138219417609)) (lf 3020251173) (lf 106115691421873) (lf 7181459523)) (node (node (lf 86871620378770) (lf 102265856147496) (lf 86871620378770) (lf 86871620378770)) (lf 1080961229026328744) (lf 128107132035271) (lf 139104127639757)) (node (node (lf 2080595991) (lf 123158724870216) (lf 2080595991) (lf 2080595991)) (lf 66524279021593) (lf 8781650092566125297862) (lf 141303419314385)) (node (lf 56627600613411) (lf 139101174472891) (lf 16980386011) (lf 141304224751841))) (node (node (node (lf 647199) (lf 3195205) (lf 647199) (lf 647199)) (lf 12684992677) (lf 1597507) (lf 131407143297191)) (node (node (lf 119309428007061) (lf 109963242962996) (lf 119309428007061) (lf 119309428007061)) (lf 29140480991253) (lf 58829979639883) (lf 69826572574767)) (node (node (lf 1318945) (lf 1785946) (lf 1318945) (lf 1318945)) (lf 136901614280857) (lf 132506252353741) (lf 2089191)) (node (lf 1035927981531660455) (lf 9298023808194401632412) (lf 1135030266031145116) (lf 3195139))) (node (node (node (lf 10403111059) (lf 3277151) (lf 10403111059) (lf 10403111059)) (lf 11879702695) (lf 5704851525) (lf 61030076801067)) (node (node (lf 120407194837147) (lf 119858981978166) (lf 120407194837147) (lf 120407194837147)) (lf 279253966913945622) (lf 5436448837) (lf 132507192058031)) (node (node (lf 864779649745649816) (lf 128657893703776) (lf 864779649745649816) (lf 864779649745649816)) (lf 279256166205571098) (lf 46734747664404) (lf 8389492796)) (node (lf 128105521160357) (lf 69823216705567) (lf 140202833862815) (lf 3162383))) (node (node (node (lf 99516339626131) (lf 100065759117336) (lf 99516339626131) (lf 99516339626131)) (lf 62126769446953) (lf 113812943986883) (lf 8389501035)) (node (node (lf 4093878293) (lf 136351925076026) (lf 4093878293) (lf 4093878293)) (lf 66524279136309) (lf 6376005711) (lf 62129789829200)) (node (node (lf 2751766563) (lf 139654083887216) (lf 2751766563) (lf 2751766563)) (lf 33539064504349) (lf 136903761928345) (lf 17249067199)) (node (lf 96218878664867) (lf 140200551866527) (lf 17248821471) (lf 3277083)))) (node (node (node (node (lf 11275534473) (lf 3162419) (lf 11275534473) (lf 11275534473)) (lf 4094042157) (lf 141300197744825) (lf 6644342821)) (node (node (lf 1253401) (lf 1376296) (lf 1253401) (lf 1253401)) (lf 3557187619) (lf 114912455598217) (lf 1080994218401956012)) (node (node (lf 6375858207) (lf 136352864600136) (lf 6375858207) (lf 6375858207)) (lf 101717107974297) (lf 53331750395977) (lf 9445818464107210014896)) (node (lf 56628540137507) (lf 139100906021037) (lf 14698586269) (lf 141304224555201))) (node (node (node (lf 1695919) (lf 3211591) (lf 1695919) (lf 1695919)) (lf 1433647) (lf 5033746499) (lf 132506789404873)) (node (node (lf 7969714099905612644488) (lf 123157382692916) (lf 7969714099905612644488) (lf 7969714099905612644488)) (lf 270246767524986900) (lf 129206509478091) (lf 69826438324303)) (node (node (lf 53330676293661) (lf 1966192) (lf 53330676293661) (lf 53330676293661)) (lf 136901614182553) (lf 1080987069898653896) (lf 2039929)) (node (lf 31338833158153) (lf 35738356244535) (lf 53332690034767) (lf 3293443))) (node (node (node (lf 46730922074131) (lf 3244397) (lf 46730922074131) (lf 46730922074131)) (lf 12819226795) (lf 117111478853827) (lf 131407546245323)) (node (node (lf 120407194820755) (lf 131953610063926) (lf 120407194820755) (lf 120407194820755)) (lf 105015777091735) (lf 13758980293) (lf 131407411994831)) (node (node (lf 2617548835) (lf 139653010145376) (lf 2617548835) (lf 2617548835)) (lf 105015911211163) (lf 119311307415701) (lf 17249050813)) (node (lf 8560118009301034123428) (lf 106115691405495) (lf 1008928926708908190) (lf 3293455))) (node (node (node (lf 117110136348821) (lf 116558433779736) (lf 117110136348821) (lf 117110136348821)) (lf 11216124835161333661736) (lf 126457663258823) (lf 68726792478765)) (node (node (lf 1286299) (lf 116561118134336) (lf 1286299) (lf 1286299)) (lf 31339772715033) (lf 6375989319) (lf 62129655382064)) (node (lf 3557105701) (lf 35738221977645) (lf 1794139) (lf 17114718399)) (node (lf 129204227498147) (lf 9371810785588751548590) (lf 15101272273) (lf 3293473))))) (node (node (node (node (node (lf 141841429446674) (lf 3227943) (lf 141841429446674) (lf 141841429446674)) (lf 129205167022243) (lf 1581121) (lf 843875)) (node (node (lf 30238247673875) (lf 128653061865496) (lf 30238247673875) (lf 30238247673875)) (lf 132503030849705) (lf 44535120437257) (lf 68727060930605)) (node (node (lf 1286293) (lf 128655746220096) (lf 1286293) (lf 1286293)) (lf 66524816023605) (lf 16040730831) (lf 132507192074417)) (node (lf 99517413499043) (lf 68723570810925) (lf 50033282596890) (lf 141304359002353))) (node (node (node (lf 630829) (lf 3178813) (lf 630829) (lf 630829)) (lf 11879686315) (lf 141300197728417) (lf 1892455)) (node (node (lf 88520954929301) (lf 131952670539816) (lf 88520954929301) (lf 88520954929301)) (lf 3959840803) (lf 7969930299079227113608) (lf 69826572574827)) (node (node (lf 10671579287) (lf 123159530176596) (lf 10671579287) (lf 10671579287)) (lf 101717107875993) (lf 12396716473473078771788) (lf 811091)) (node (lf 96218610196643) (lf 139101174472877) (lf 15101239453) (lf 9482770506747171700960))) (node (node (node (lf 3422724115) (lf 3244363) (lf 3422724115) (lf 3422724115)) (lf 3154468903) (lf 111063963566275) (lf 136905372803241)) (node (node (lf 1269787) (lf 138550545711156) (lf 1269787) (lf 1269787)) (lf 103366442524820) (lf 129207314800843) (lf 110621361578709332567638062)) (node (node (lf 106113677910169) (lf 126458467762266) (lf 106113677910169) (lf 106113677910169)) (lf 9150449853405433495704) (lf 6107586579) (lf 16712016057)) (node (lf 252227970163572744) (lf 69823350956087) (lf 69825364451407) (lf 3227913))) (node (node (node (lf 46732801155093) (lf 3309935) (lf 46732801155093) (lf 46732801155093)) (lf 8781505959783715651750) (lf 116561924366530) (lf 1071986469458493610)) (node (node (lf 981886983818403986) (lf 109963645616186) (lf 981886983818403986) (lf 981886983818403986)) (lf 12819292311) (lf 15906513101) (lf 9372026984762366017710)) (node (node (lf 3615787041520735256611) (lf 139653412798566) (lf 3615787041520735256611) (lf 3615787041520735256611)) (lf 104466155389082) (lf 123709622493337) (lf 8523726942)) (node (lf 1400875) (lf 106115691372703) (lf 53332689952801) (lf 3277077)))) (node (node (node (node (lf 13020446866) (lf 3244331) (lf 13020446866) (lf 13020446866)) (lf 1053944579064422562) (lf 292768064398032928) (lf 7181492323)) (node (node (lf 100615582834835) (lf 139648178307096) (lf 100615582834835) (lf 100615582834835)) (lf 132504104607917) (lf 43985364615176) (lf 139104396091627)) (node (node (lf 2214846487) (lf 139650862661696) (lf 2214846487) (lf 2214846487)) (lf 35737953443865) (lf 14966972615) (lf 132507057856689)) (node (lf 98967590576290) (lf 106115557187765) (lf 122060489179290) (lf 141304358904001))) (node (node (node (lf 1679533) (lf 3309887) (lf 1679533) (lf 1679533)) (lf 11879686309) (lf 9445602264933595480224) (lf 56631426072614)) (node (node (lf 101715631349909) (lf 100067638165556) (lf 101715631349909) (lf 101715631349909)) (lf 31339638579221) (lf 8560262142083443753096) (lf 62129856897103)) (node (node (lf 14966579351) (lf 136353669906516) (lf 14966579351) (lf 14966579351)) (lf 136902151184565) (lf 132506252353743) (lf 2089209)) (node (lf 127005338443943) (lf 7084401006900703232156) (lf 16980287645) (lf 9482761497348356702400))) (node (node (node (lf 3422773267) (lf 3244369) (lf 3422773267) (lf 3422773267)) (lf 7449468967) (lf 5704818755) (lf 1117024664621465768)) (node (node (lf 10404224882845128286226) (lf 109963377180726) (lf 10404224882845128286226) (lf 10404224882845128286226)) (lf 1499191) (lf 1679437) (lf 132507192090799)) (node (node (lf 123705863938201) (lf 138553095848026) (lf 123705863938201) (lf 123705863938201)) (lf 34638576115755) (lf 5704925252) (lf 1153058409375531192)) (node (lf 128104447402149) (lf 34638576148511) (lf 140202833862875) (lf 3260685))) (node (node (node (lf 10182981059645553156114) (lf 3219847) (lf 10182981059645553156114) (lf 10182981059645553156114)) (lf 62126769446959) (lf 56630151028807) (lf 7584194667)) (node (node (lf 4093878299) (lf 126456320278586) (lf 4093878299) (lf 4093878299)) (lf 35737953558581) (lf 1695823) (lf 1974385)) (node (node (lf 93469629776035) (lf 139653681234026) (lf 93469629776035) (lf 93469629776035)) (lf 35738222026781) (lf 136904298930377) (lf 69826371108926)) (node (lf 10994520702001000833058) (lf 105015911309471) (lf 53332622835744) (lf 3162395)))) (node (node (node (node (lf 145140366901257) (lf 3211569) (lf 145140366901257) (lf 145140366901257)) (lf 4094009387) (lf 106115691421857) (lf 7181459491)) (node (node (lf 100065759912082) (lf 105564391079976) (lf 100065759912082) (lf 100065759912082)) (lf 1080969475564880044) (lf 119310502125705) (lf 139104127639725)) (node (node (lf 4228112411) (lf 126457259802696) (lf 4228112411) (lf 4228112411)) (lf 94298575369917379513745432) (lf 1712209) (lf 141303419314353)) (node (lf 56628003282983) (lf 103916399665325) (lf 15101288605) (lf 141304224751809))) (node (node (node (lf 148439304618014) (lf 3227973) (lf 148439304618014) (lf 148439304618014)) (lf 15906218149) (lf 4765294659) (lf 15503777959)) (node (node (lf 101715631349897) (lf 116560312827956) (lf 101715631349897) (lf 101715631349897)) (lf 33538930286629) (lf 58829979607107) (lf 69826438324327)) (node (node (lf 53328528793625) (lf 1835104) (lf 53328528793625) (lf 53328528793625)) (lf 106115288604825) (lf 132506252353737) (lf 2089143)) (node (lf 1035927981531652258) (lf 9298010295745849426076) (lf 1135026967093543068) (lf 3219847))) (node (node (node (lf 84672462880915) (lf 3318163) (lf 84672462880915) (lf 84672462880915)) (lf 12819243183) (lf 5704884293) (lf 495455339820105802)) (node (node (lf 102814874558611) (lf 123157516910646) (lf 102814874558611) (lf 102814874558611)) (lf 252231819058266134) (lf 7315529805) (lf 140203907735759)) (node (node (lf 1008894837821505688) (lf 131956428636256) (lf 1008894837821505688) (lf 1008894837821505688)) (lf 270248416591036442) (lf 5704810516) (lf 1024060)) (node (lf 101716705222793) (lf 69823216672815) (lf 140202699612367) (lf 3211535))) (node (node (node (lf 117110136283283) (lf 102264782405656) (lf 117110136283283) (lf 117110136283283)) (lf 11215908654132681343016) (lf 127007083520195) (lf 7315742797)) (node (node (lf 10805813403) (lf 138550948364346) (lf 10805813403) (lf 10805813403)) (lf 35737953558569) (lf 7449747535) (lf 62129789829168)) (node (node (lf 3557072931) (lf 138555109113976) (lf 3557072931) (lf 3557072931)) (lf 68723570860085) (lf 1008925627771322520) (lf 141304358887647)) (node (lf 102816082665643) (lf 140200551833775) (lf 123710025179345) (lf 3178785)))) (node (node (node (node (lf 13423018121) (lf 3195187) (lf 13423018121) (lf 13423018121)) (lf 7315267629) (lf 141300197744801) (lf 7248560196)) (node (node (lf 18143619751945) (lf 119858042454056) (lf 18143619751945) (lf 18143619751945)) (lf 3557187603) (lf 128107668906181) (lf 1135037413930401964)) (node (node (lf 10805829787) (lf 138551887888456) (lf 10805829787) (lf 10805829787)) (lf 136901614297269) (lf 62128917192781) (lf 8892402629997261095088)) (node (lf 56628540203047) (lf 139100906021021) (lf 16980336845) (lf 141303956250849))) (node (node (node (lf 13825851550) (lf 3227975) (lf 13825851550) (lf 13825851550)) (lf 3288719403) (lf 5570617411) (lf 132506789404841)) (node (node (lf 7969822190145161576596) (lf 126455917625396) (lf 7969822190145161576596) (lf 7969822190145161576596)) (lf 252230719546621972) (lf 129206375243971) (lf 69826438324271)) (node (node (lf 53330676293657) (lf 2031736) (lf 53330676293657) (lf 53330676293657)) (lf 7084382990303170461848) (lf 6107603027) (lf 17249018089)) (node (lf 2066251531580122365960) (lf 35738356244527) (lf 69825498701915) (lf 3326211))) (node (node (node (lf 46731190509587) (lf 3309933) (lf 46731190509587) (lf 46731190509587)) (lf 16040452267) (lf 117111747289283) (lf 130307900137643)) (node (node (lf 120409073901723) (lf 136351656640566) (lf 120409073901723) (lf 120409073901723)) (lf 12819308727) (lf 1679563) (lf 131407411994799)) (node (node (lf 2885984291) (lf 128658296356966) (lf 2885984291) (lf 2885984291)) (lf 104466222637226) (lf 14295802005) (lf 16980484285)) (node (lf 8560081976655523119240) (lf 106115691405487) (lf 1144037465621479582) (lf 3326223))) (node (node (node (lf 810733705035423890) (lf 1245208) (lf 810733705035423890) (lf 810733705035423890)) (lf 97318524526761) (lf 126457663250626) (lf 8389533805)) (node (node (lf 10805813397) (lf 1572928) (lf 10805813397) (lf 10805813397)) (lf 66524279136297) (lf 7449731143) (lf 132507192107241)) (node (lf 3557138469) (lf 35738221977629) (lf 52232909905947) (lf 17114587327)) (node (lf 129205167038635) (lf 9371810785588751548574) (lf 15101272225) (lf 3178789))))))
set_option maxRecDepth 65536 in
private def prog0 : Prog := (q (q (q (q (q (q (q (q (q (q (w 0x25f617a82fb1165 0x25f44668307115d 0x260617682c512ff 0x15824c1c3071199) (w 0x110c331498580f6 0x26263eb8036930f 0xdc3da886f0fad 0x6740cf898b800e)) (q (w 0x263e1c08754931b 0xf443b449918cfe 0x26561c783609327 0x1a5634b86950061) (w 0x265e3ea886d1099 0x1f224ccc1710c41 0x266e01487b110da 0x267e034899d800e))) (q (q (w 0x1a4d0c4c90cd1 0x1ecc03087b18f62 0x2696352862c9347 0xa44d3c7b70f95) (w 0x5ba4d5c7d71353 0x138401849ad84c2 0x26be332866b0472 0x266a4d8c59f0061)) (q (w 0x1a4cdc00702fe 0x1dc43b049b38f6a 0x26de0cc82d2936b 0x22f24dcc0590aa1) (w 0xc24ddc88300ce 0x196a270c4e1045a 0x99401f49bd8c12 0x182433a8656937f)))) (q (q (q (w 0x270e369803e9383 0x2716304866f0cb1 0x26fa4e3c2070cd5 0x21b441949bf8a22) (w 0x8fc0f748439086 0x1ed430580069393 0x14fc39649cb8f6e 0x273e1d08030939b)) (q (w 0x188a4e8c6070c41 0x13a401849d388aa 0xa6417882be93ab 0xa6c1bb82ba93af) (w 0x1fd4432881093b3 0x276e1d287609023 0x183c39649dd8f16 0x20fe435883e93bf))) (q (q (w 0x188a403c86b100d 0x11bc31549e18c0e 0x2796356876893c7 0x10ca4f3c3a70061) (w 0x16fc3b549e98522 0x27b61f1899493d7 0x1d5a4f7c5bb0ed5 0x14bc39049f186e2)) (q (w 0xe6c1b049f38dae 0x27de148843093eb 0x1fc24fcc39506c1 0x3443eb87f190de) (w 0x14043b449fb806e 0x4c420149fd8ed6 0x1fbe43687ee93ff 0x1d9a500c69b0061))))) (q (q (q (q (w 0x98401f4a0389ee 0x281e1f88360940b 0x282630386ad0c59 0x18aa505c6070c5d) (w 0x283e3568a0d8c0e 0x1c92500c6991401 0x170c3b64a118d32 0x285636087669427)) (q (w 0x1d4a50bc521091d 0x3842c74a198cfe 0x287629085ee9437 0x1f0601b87c10fbd) (w 0x1f7e19582910851 0x27a250fc38f0589 0xcac4fb49e98656 0x280e27a8a029443))) (q (q (w 0xdc4511c67f0ea9 0x1f6c432882c944b 0x1daa416c03707b6 0xf1c3b44a27878e) (w 0x28ae35187669453 0x28b639282590e35 0x2802517c2910855 0x1b544e14a318206)) (q (w 0x270e39389d28dab 0x1812519c3a5058d 0x54c0614a358ae2 0x14b43914a37866e) (w 0x16844d84a398dae 0x1d8451dc3a71363 0x28fe34d89b0947b 0x13a42334a41947a)))) (q (q (q (w 0xc42d5869e9487 0xea44f34a4589da 0x1d842d78a008753 0x291e2d683a893cf) (w 0xec2524c79b13ce 0x119a1d8c3b30056 0xafa1d9c44309ba 0x292e033817d0612)) (q (w 0x1b143ee885710cd 0x115430f4a4d806e 0x29463388752949f 0x1d5a529c0670579) (w 0x19d43a94a558702 0x1ec63d987b094af 0x19c2a847b3853e 0x1f263e4802894b3))) (q (q (w 0x274252dc66f149d 0xdac15d4a5d8cda 0xb2a52fc3070536 0x18c15e4a618ab6) (w 0x299635b8a2894c7 0x196c32c84d30971 0x29a614c82d494cf 0xda535c5210de9)) (q (w 0x29b609e89ab9356 0x1ede3db844f1365 0x187a3dac86f0f69 0x29be30489b38cde) (w 0x1cb2538c3c705a5 0x19d43aa4a738542 0x29de02c82c894eb 0x182433b84570c3d)))))) (q (q (q (q (q (w 0x15042a1899c94f3 0x29f6154872c94f7 0x187a53fc3bd05a9 0x1ec1654a8188a6) (w 0x2a1618c84329507 0xb52543c6b70c59 0x115450b4a898542 0x2a2e35b862a942f)) (q (w 0x1d82546c6090c41 0xf0c4f54a8f8f0e 0x2a4e266858e9523 0x274a54ac6a70ecd) (w 0x1a8c3154a978c12 0x2a6e351871e9533 0x296a54ec4550a9d 0x4fc2f54a5b8c12))) (q (q (w 0x2a860be82be953f 0xb02551c17d13c1 0xda43ab4aa582fa 0x2aa614c872c954f) (w 0x18b2555c36b06a5 0xaea556c607033a 0x14842f44aaf82fa 0x2ace0cc862c9563)) (q (w 0x19c15f4ab58c0e 0x2ae63568766956f 0x274255dc66d0c3d 0x11242b04abd82fa) (w 0xd0403d8346957f 0x2b0e03b82ca9583 0x2a6255fc059157d 0x19b43b04a9988d6)))) (q (q (q (w 0x2b1e14c82ba958b 0x2b26352860f0c55 0x1d4a565c3770ead 0x2a9c2174acd8cda) (w 0x2c0708a92959f 0x2b460b886229527 0x1d9a569c3d10ed5 0x1a8c3904ad58d6e)) (q (w 0x185e30b872c95af 0x2a323ecc7d9006d 0xf0c3b44ad98cde 0x2b7629f8a9c95b7) (w 0x1da256fc7890c09 0x181c3964ae18d46 0x2b9609f85f095c7 0xeec3b44ae78a42))) (q (q (w 0x2bae22a848895d3 0xcdc2144aed8a42 0x2bc6351866495df 0x275a579c0f30bd5) (w 0x9d437e4af582fa 0x2be6341862095ef 0x218a57dc29b0575 0x110c266486390da)) (q (w 0x1f5643687d4899b 0x257a57ec29b0e59 0x24fa57fc6070c12 0xa644654b018e5e) (w 0x1b643914b038536 0xef41694b05850e 0x293a584c2a1160f 0x139c29c4b0b8c0e))))) (q (q (q (q (w 0x23c41b88906961b 0xb140828080961f 0x16ac0184b118592 0x16b40184b138b52) (w 0xfbc4df4b158b5e 0x2bce5798756937f 0xff61ff803907f9 0xffe016802b0d39)) (q (w 0x1da458bc3c31199 0xf441a94b199326 0x21b441d4b1b8542 0xd7c07d89ae9077) (w 0x181c3164b1d86ce 0x1e9429b8722963f 0x2c8e1b487549643 0x1bdc0b8826903b5))) (q (q (w 0x2c9e0f389c4964b 0x2ca60a580df0265 0x2cae08f80f702ad 0xd7a596ca191261) (w 0x16fc3b34b2f840e 0x14944cb80369663 0x2cce114835e932f 0x63a59ac01b0175)) (q (w 0x15d43a74b3782d6 0xe543b04b398c96 0x20d643788349677 0xd7a59ec36906bd) (w 0x21ac41b4b3f840a 0xa44d38816906f 0x1ed63da8006934f 0x139e38e84e70e45)))) (q (q (q (w 0x1d525a0c6030e49 0x1c9c30f46718ce2 0xa442b87d09687 0x2d161c487568fa3) (w 0x18e03183890579 0xf641c4c5c50ed5 0x94412782d2968f 0x2d2e09a85f09693)) (q (w 0x82a5a6c7351251 0x12f43314b4f845a 0x1f5401b4b518062 0x2d4e0ff835e8fab) (w 0x16ac5aac6950ec1 0x1a44349803096af 0x2d6e0ff803096b3 0xfa518ca310ec1))) (q (q (w 0x2d7e3678b5d8d9a 0xa25b0c12b06c1 0x1f2c3a9867d0cf6 0x1af401b87d710de) (w 0x3dc216467b968a 0x19f600d80c481ef 0x14523e5c1ff0cd1 0x6c25647d7898e)) (q (w 0x131c36e866296c7 0x1c74283872496cb 0x144c282872296cf 0x2dae263866296d3) (w 0x10ca5b6c68f0ec1 0x2dc61ca8b6f9462 0x1da25b9c4c70cd1 0x6c0614b758d4e))))))) (q (q (q (q (q (q (w 0x2dc63cd8b7096ef 0x4242dc802f0771 0x4fc182840c96f3 0xa5e113829696f7) (w 0x2df60c281890415 0x2722266c4dd0999 0xcbc50f42138426 0x2cee3cb8b3a9393)) (q (w 0x2ce259bc229166d 0x1e6c5204b39867a 0x2dfe30489cc9483 0x1a3dcc7b9000d) (w 0x1ef400347bb8f76 0x1e3df80068f7b 0xa23dfc7cf0051 0x1f4c01447cd8f9a))) (q (q (w 0x1f3e3ed80368053 0xaaa01bc7dd006d 0x207c15547d3903a 0x152642985488557) (w 0x202a3edc86d0fd1 0x21b43e947dd90da 0x1f8e43787e28fa7 0x21123f4c86f1019)) (q (w 0x21bc42d480b90de 0xaae43782aa901b 0x1f923e3c86b0f8d 0x21ac3f647e590d6) (w 0x200643588008fdb 0x1eea3dcc86b0f71 0x21943df47bb90ca 0x1f3e43287ce8f7f)))) (q (q (q (w 0x21223fec8570ff9 0x215c3de481d90ae 0xde42b80368f7b 0xa2003c831000d) (w 0x94c14b40299062 0x207e1ee89f8852f 0x26da418c17b13a1 0x211615083bd05ee)) (q (w 0x212609f830f0821 0x214e331822d0cd5 0x102a42bc4c9088d 0x2aba42dc3bd05ee) (w 0x62a432c29b0606 0x21ae16482c7046a 0x214c018486d80ee 0x2762437c5890b3a))) (q (q (w 0x214c35049d982fa 0x2443649f98cc6 0x2e06113866490db 0x1582437c59910dd) (w 0x27644574b83820e 0xc3c17b8874970b 0x224c17c8870970f 0x64c16b4b87970e)) (q (w 0x2e2e097809a9713 0x2525c6c45d094d 0x1c2c3314095825e 0xec2ed4b8f8e06) (w 0xe42f045db8bbe 0x2e4628986eb0bbf 0x2e4e33f867512d1 0x232a5cac6090c3d))))) (q (q (q (q (w 0x187a5cbc8e5144e 0x2e6e57f8b998cea 0x195a5cecb9512dd 0x2a5446d4b9f8d4a) (w 0x25ba5d0cad311ba 0x2c5a5cecb9d0cea 0x233258bc76b15a6 0x2e5a5d1c3c307a2)) (q (w 0x183c5434b97962e 0x2e96287847e950f 0x142c33588530411 0x2d64331450b807a) (w 0x81c5ac8664974f 0x23d456989789753 0x4940ab4bab91be 0xc5400981c6975b))) (q (q (w 0x2ec633a88da975f 0x2ece18082ff10e1 0x2ecc449831510e9 0x1f41d182c69767) (w 0x126424f871e976b 0x147c28d89aa976f 0x4ec5ddc1371773 0x25c444585eb0bd2)) (q (w 0x81c58e4bbd92b2 0x141428784ac977f 0x2f0e0fc86669783 0x24d25e2c2a105a5) (w 0x2f1e4a189370b7e 0x234a5e4c36b10c9 0xbd44494bcb95a6 0xc2c4574bcd9122)))) (q (q (q (w 0x23fa5e6cbcd05fe 0x2f463b58bcf8786 0x2f4e44b830b1165 0x2f4c18883071121) (w 0x4d42f5893697a7 0x5f415d8369085a 0x2f4445c889d0536 0x227418588b897ab)) (q (w 0x2bea5eac8eb17aa 0x4d42168bd786d2 0x3ac2c14bd98bd6 0x280c3e787fb0282) (w 0x2f6e29f85e90bd6 0xf541e98bd90612 0x2f665e4817d0ed6 0x242a5eec7f70281))) (q (q (w 0x23d44628bc917b2 0x24bc4ac88a9129a 0x2f6c4404bd597aa 0x19c5504bd99106) (w 0xa6c44e892317b2 0x1dac1ea83d31172 0x101c5ea82ed0646 0x250c5e38bd11796)) (q (w 0x1b6c49c4bd591d6 0x1cb430386091276 0xa6c3c189350a7e 0x2f5449188eb1172) (w 0x2f5630389388db7 0x181c4944bd98e5a 0x153a5f0c72d17bf 0x1ec43e48be388ae)))))) (q (q (q (q (q (w 0x1834034806106e6 0x1cb415f8afb0c16 0x1ccc46a4be58536 0x2fa6398893897cf) (w 0x14fc14d872d0c0e 0x1fb43ec4beb926a 0x2fbe39988d097db 0x20c25f5cbeb1245)) (q (w 0x2fac45c4bf18cf2 0x250a36dc6db11d6 0x2f925f5cbc70ed6 0x22e4185817d0a7e) (w 0x248c49f889d126a 0xeec5f588eb0e5e 0xea43b046db8db6 0x16bc2d68bf38d2a))) (q (q (w 0x2fde304872c97eb 0x26725fcc7e50f99 0x1ccc1fe4bfb819a 0x1b43dd87e697fb) (w 0x300639988d297ff 0x300e5e3894315a6 0x2402602cbf512d5 0xf4c4d54c079792)) (q (w 0x19dc4d44c0987aa 0x1af4605c6211312 0xdcc1ea83d30c12 0x1dac3b3893b06ea) (w 0xa6c47f8bf50576 0x22e4185817d1792 0x2f1c49f8943113a 0xd2436d8c031282)))) (q (q (q (w 0x2fd448c46db8bb6 0x30361e882d49807 0x1d3a607c2f1136d 0xc0c2054c118676) (w 0x2a544964c1384ea 0x9d437d4c159256 0x1514065898a982f 0x6645434c198a8e)) (q (w 0x30760bc82ba9837 0x9d42054c1f86e6 0x308e09a842e9843 0x17a2612c51d0bd1) (w 0x6544c54c278a2e 0x5042f84c29832e 0x30b62a2872c9857 0x2afc15f46158c2a))) (q (q (w 0x30be0be8abf8c46 0x2182618c3c30ed5 0x1364619c68d0052 0x2afc3938582986b) (w 0x30e609a85ea986f 0x22ca61dc5470f71 0x150c3d84c3d9862 0x14fc52c4c3f8a82)) (q (w 0x310e35689929883 0x3116393854d0c45 0xa6c60f4c47857e 0x264a624c30b183f) (w 0x16845f94c4b8d4e 0x1f943ec4bf38b3e 0x114075826b00da 0xd4c2058b7b081a))))) (q (q (q (q (w 0x92c4fd4c4d857a 0x31462cd8922989f 0x2502629c73311c1 0x2bea628c6db18a2) (w 0x5f43124c5582fa 0x31661b48c5498af 0xa6c1e1836b1899 0x182435f8c0a989b)) (q (w 0x182433b86589817 0x1a0428f86f498b7 0x317e009848e98bb 0xaf2630c0130389) (w 0xa6c1ba8c6380d2 0x319e5f988a498cb 0x31a61b581390819 0x290445386a718cd))) (q (q (w 0x31ae0fe866498cf 0x2c62636c17d1139 0xc9443a4c6f8e66 0x8cc4d84c718676) (w 0xda40338c710856 0x31c614d8afb057e 0x28f2639c6091275 0x264c1dd8c6f18e2)) (q (w 0x2422636cc6d0ed2 0x7c2637c9070d4e 0x2412408c0d11022 0x2f5c3b04c718d5a) (w 0x280434a8c6e97af 0x2af4398890498eb 0x22743b583c30cda 0x31de44e817d17ae)))) (q (q (q (w 0x280420582751279 0x2f5c2d08c7506d6 0x31b40be8c770eca 0x1ccc5d04bd7913a) (w 0x24f4353893a98eb 0x28f42d08a410d2a 0x23325ebcc6d17ae 0x1ccc46d4c6d8e66)) (q (w 0x168431086090d2a 0xbc40be8a3d0cda 0xbc41818c6d113a 0x313a5ebc89d17ae) (w 0xaf41a9835100c2 0x1dac2e285c318ca 0x225c1e1836b0ed2 0x17a2636c29b0afa))) (q (q (w 0x1fdc3ea8c779406 0xd4c627835098f3 0x2d245f6808a989f 0xaf40308bed85aa) (w 0x11342a74c7b8536 0x1842a8444d8a82 0x311c5f24c7d8a86 0x31fe14d817d17cb)) (q (w 0x31f43dc4c6d98da 0x1f543ec87c9089a 0x17142e183d31903 0x320e63287670ed2) (w 0x1f543e484570aad 0x30fc22b87c8990b 0x313a643c5510aae 0xa6c63e8c870572)))))))) (q (q (q (q (q (q (q (w 0x320a627c17718ca 0x2f940bf817718ce 0x93c0e04be58536 0x270c2a74c67848a) (w 0x18244b549c388aa 0x5c13d81be9907 0xd6428e851f02c6 0x1fc40a080d10be2)) (q (w 0x1f0c3fb88150f92 0x319c64087d51312 0x1da43b585c50b86 0x19c0308c1f18ca) (w 0x17aa0dfc29b057e 0x2f9263ccc790282 0x154a5f2cc6d18fe 0x1ce44b14c6d88aa))) (q (q (w 0x2f5c185893e990f 0x238a5ebc89d17ca 0xef44714be58e66 0x2f244874c89921e) (w 0x2dee1b58b7a9917 0x314436d8bd71285 0x31460be8a5e97af 0x1dac629c3d118a5)) (q (w 0x323e0b68208991b 0xc24033829b057d 0x150c3da4c9182fa 0xf0c5bd4c938a82) (w 0x2f5e5eb8940992b 0x325e4ab86a712a9 0x2fcc3368a8d12a9 0x255264cc17d147a)))) (q (q (q (w 0x2f244814c9b8d6e 0x2f5c4ad88a11932 0x18344e546db8db6 0x188c15387b69397) (w 0x1ed23dbc9cb0e5a 0x19402e87c9089a 0x11346498550889b 0x153a226c7d51312)) (q (w 0x17c3da4bd79926 0x153c22b844f0f92 0x1f544c48c930aa2 0x230435388c29933) (w 0x230c35688be993b 0x328630488c0993f 0x22e2651cbb90bd1 0x170c63b46db8db6))) (q (q (w 0x32960bb8c9298ef 0x7c2653c06101a1 0xc2c62a46558caa 0x1b6e56586da9953) (w 0x262450181410bdd 0x1fd406847f98ff2 0x26242e187f89957 0xf4c1ea8c1f1352)) (q (w 0x130429c47f98786 0x1ccc39888d8995b 0x32c62b6887e995f 0x26a4659cc771311) (w 0x2fe65fc806c996b 0x34265bc9d91159 0x24b208ac1150096 0x31265cc9290d5a))))) (q (q (q (q (w 0x3c45ee4cbb8206 0x2f7663b85eb0faa 0x14e265ec13f0819 0x1a2c3aa4cbf89b6) (w 0x26aa661c3791983 0x17a463b837909ae 0xf4c1ea87570ea6 0x331e5798cc58ed6)) (q (w 0x303236dc6db1171 0x1a2c4184c0d8542 0xf541e989889993 0x1d5410c83509997) (w 0x1fdc615421986f2 0x1f5449e8ccd9772 0x17144a088ff0f36 0x333e1e183d30b86))) (q (q (w 0x9c49f830b0ff1 0xc2c6324ccf999e 0x333c669c93f19a3 0xc2c0be81be999f) (w 0x33562be893f037f 0x9ac2be8c7d13f5 0xdac181840b06a6 0x170c2e2829b19aa)) (q (w 0x248c36d8ccf19a6 0xf546688c7893f7 0x333e3b583c307a6 0x1a541ab81e70cc9) (w 0x504074837501d6 0x321a075c29b0bd6 0x242c3cd89710d5a 0xf0c6678977190f)))) (q (q (q (w 0x3aa669c7670ed6 0x305435987d50fee 0x24c447e879b125a 0xf4c1e186a319a6) (w 0x27ec3b5876707aa 0x1ce445140eb8db6 0x225c3cd88a70d5a 0x3ae075889c93f7)) (q (w 0x312415f81730899 0x113603383090536 0x3056033829b1541 0x298a669cc5d0f91) (w 0x334a531c29b06ea 0x17141e987650faa 0x58c0e14cd38b86 0xd4c1ac82b903e2))) (q (q (w 0xa6c02d809f01a2 0x1fa42f88aa10612 0x1ad44c48bb90fe2 0x298c66987690d4e) (w 0x313447e879b125a 0x3244498892f1892 0x17142be829b0612 0x9dc37c4cd38b86)) (q (w 0x2ee44d4881509b2 0xf4c3b28ccb0faa 0x1da237cc5c30b8a 0x1e6c45386f9189e) (w 0xafc1b58373112e 0x19c2ab8c65057a 0x22ac454889b061a 0xa6c2e285c319a6)))))) (q (q (q (q (q (w 0x31dc22646f98afa 0x313e0b982be889b 0x1e6c60f809d1779 0xf5422689771216) (w 0xc243b583c307a6 0x24b45318ca2889b 0x24bc47e8c490f36 0xc242268bbd9262)) (q (w 0x1dac1e183d307aa 0x17a41b98bb8889b 0x1e6c4538c65057a 0x226c44b830d00ce) (w 0xf0c22688ab1152 0x1be43b583d507a6 0x3ae14d86db01d6 0x23743fb851f1855))) (q (q (w 0x23843cd87d50ff2 0xf441e983c31746 0x1be618585c30b8a 0x1be40dfcc51037d) (w 0x1f5466646f999a2 0x242c3cd89710d6a 0x31ec1b5837506e6 0x237c1e882f11326)) (q (w 0x17142be86f912ee 0x10c55046f98b86 0xf444c98bed05aa 0x1be449788d10616) (w 0x1be62e185c50536 0x1a9c06881f106b1 0x262449687f10fd2 0x2d243cd80870326)))) (q (q (q (w 0x23f453182d5178a 0x31241e88993189a 0x3244498892f11a2 0x15f414d86f90612) (w 0x324a37cc5c30b8a 0x29644c482bf02ba 0x2fb45e28b4900ce 0x2f341e8899318fa)) (q (w 0x1be4454889b1126 0x1be614d85c50b86 0x224c468844d199d 0x3ac37c8ad31756) (w 0x17ba075c6db0692 0x17c2226c1411772 0x1e6c0a0894b1772 0xf0c3e789010ff6))) (q (q (w 0x312466881bf07a6 0x253c492894d1922 0x16fc2e285c3113e 0x333c5ed894c837f) (w 0x1dac1e183d307aa 0x2f741ba82bc8df3 0x1fec1e1829b089a 0xf543b386b30f9e)) (q (w 0x1136624876b07a6 0x23f4185879b125a 0xf0c37c8931125e 0x32445de46f98ed6) (w 0xf4c1ea86f90612 0x2f6a37cc76b0786 0x227c44d853f14b2 0xf541e983c30df2))))) (q (q (q (q (w 0x1b6c07581bf0ed6 0x1f3c42a85ca81d7 0x235c39c8952837f 0x240c3cd89570d5a) (w 0x2b4c3b587670786 0x3ae07589368b97 0x2f1c37cc59b1281 0x6645e247f781d6)) (q (w 0x23ec3cd891a8ff3 0x227e2cd8bc690ab 0x1bd437d821f04ed 0x166c4a649018a42) (w 0x1e6c49e4bbd8b7e 0x2f6e3b583c311fe 0x2f761e983d51945 0x1132615c4b10cc5))) (q (q (w 0x5f40e1444d8616 0x31245ee876a989b 0x2f765ed830b14c6 0x1fee0a087cf0ff5) (w 0x113436d87f717b5 0x11363fb86db17ba 0x1b6c22689fb1125 0x1d9c3b583c315a6)) (q (w 0x160a226c9410fee 0x321c5d549fb8192 0x1d9c1e1844d12ee 0x1b6c1a487f70ed6) (w 0x172e2e586da889b 0x172c5e3859b12b5 0x2b2c075844d12b6 0x1136185889c81d7)))) (q (q (q (w 0x118a2e5c22b0cc9 0x2e8a3fbc4410926 0x19bc4834bab8e66 0x2f761b58c1297b7) (w 0x2f72609c75b0cc5 0x24f447f8bdd8786 0x31ee5e4890898a3 0x25043cb879318a1)) (q (w 0x3ae44e80eb0db6 0x2762628c73311b9 0xddc5114c878612 0x32465d5876a9447) (w 0x1162075cacb01d5 0x30dc4a84ca3906e 0x71a61bc17d0b36 0x4dc04f8bb904da))) (q (q (w 0x5f415f85eb0bd2 0x31244ae829b14c6 0x22b44bc830b12ea 0x18345ff413781d6) (w 0x30dc55f80cd0c16 0x254455889210ad6 0x315415f83750b36 0xa6c09b888f02fa)) (q (w 0x25d44bd854b12ba 0x3ac4bc88ad0616 0x4de075897b113e 0x3152136c13d0bd5) (w 0x1e6c487889f86d6 0xc2c4bd86db026e 0x4de07588ad12f2 0x1bd261bc53f0a9d))))))) (q (q (q (q (q (q (w 0x17c2666c51f09b2 0x24ca667c5e90226 0x25e4185813718fe 0x1f3209bc0eb115a) (w 0x1e5c6454c7f8f8e 0x1b6c4bd8137115a 0xddc654413781d6 0x32dc1788be48db7)) (q (w 0x22b409b86db12f2 0x1374231413781d6 0x65431644dd8886 0x4dc45c4be58c26) (w 0xc3c09f840e826f 0xde43438754861f 0x322e1bd87568d0f 0x1f24342c6850ea5))) (q (q (w 0x33463438cb79916 0x272a669c6b50ed1 0x1e744a04cd580b6 0xc2c44f890899af) (w 0x2f2447e489f92e2 0x23fc1b58c2099b3 0x242a44fc89f179e 0x227c5e7c30b0606)) (q (w 0x308609b8cd7113f 0x315a228c4510a9d 0x1f2266bc4570d02 0x307c63282bf1346) (w 0xa442849a38536 0x70c120827a99b7 0x205c00b8cdd838e 0x311403087b70f8a)))) (q (q (q (w 0x24b40be82bf00ce 0x120414d8c490b4a 0x25c44b9830b080e 0x2d5456c892a99bf) (w 0x31541b485a50b56 0x2c4a670c30b02fa 0x33965aa8ce3874e 0x1cb4305860d1345)) (q (w 0x5f466b82bf188a 0xa6c09b8ce11347 0x25aa670c9410616 0x24bc29f8ce517ee) (w 0x16ac2ca894d0b4a 0x4dc66f8ce112ee 0x227e44f8c210536 0x5f42d289c31259))) (q (q (w 0x24ea610c9731236 0x5f44e14cdf952a 0x54c191842c99c3 0x33a61e98cd299cf) (w 0x268e14d89a31221 0x33862d28ce11245 0x268a675c5951249 0x268e18585a519c2)) (q (w 0x26a2670c66f0de9 0x307e60f8c6519ae 0x307c4c48ccb19a5 0x4dc4d1893e983f) (w 0x227c09b8c211282 0x268e2d58ce4913f 0x2272610c84d0a45 0x1ab44af489f913e))))) (q (q (q (q (w 0x268a66bc767152a 0x5f456c4ce58f46 0x32346728c7499db 0x243263ac89f026e) (w 0x32425eec97317ba 0x1da263ac89f18ea 0x1cc44b08c8d8d6e 0x25a439988dd07a2)) (q (w 0x236a648c7a31346 0x24ea672c9a319da 0x264c35387a31346 0x32443d1873319ca) (w 0x307c66c4c919282 0x301c2e385c90b4a 0x301c1788c00980f 0x32445ee8c7b0b2a))) (q (q (w 0x227e44f813718ea 0x22725eec26f0815 0x1b6c4b8489f913e 0x314236dc89f1446) (w 0x1b6c51189d905e2 0x288c45346db913e 0x57c10a81f0980f 0x1b6c6034c1f86a2)) (q (w 0x16444a7489f913e 0x9ec0e04c078b4a 0x33ac4984c51834a 0x13ec2c24c07980e) (w 0x161263ac767069a 0x59c61486c50966 0x151c2a287b502e6 0x1f0443485830e4e)))) (q (q (q (w 0x301c63a8ccb1812 0xf4c1ea86ef0536 0xd2c1a6837306ea 0x1e6467341738ece) (w 0x24c443e88d111fa 0x21a61478720869b 0x243444687a519cd 0x5cc62a4c0791c2)) (q (w 0x5ce185889f026e 0x171c66589cb157d 0x2afe14d8591129e 0x272c31084d90c45) (w 0x31d62e38ccb1812 0x1694603805b157d 0xa6c1b4817d057e 0xc2c1e183d10776))) (q (q (w 0x249255fc30b18aa 0xafc02d859518ea 0xdd41b9834d02fa 0xf441dd829b06d2) (w 0x3154498830b0786 0x4dc1858173157e 0x29244854173913e 0x227c0b98977125e)) (q (w 0x14fc2c141738786 0x18343038c50869b 0x1edc3968805102e 0x5f415f8061188a) (w 0xdcc3dbc30b0536 0xf0c1e983d10dde 0x3162402c30b18aa 0x4241db48178616)))))) (q (q (q (q (q (w 0x54c19184310462 0x339c525888a876f 0x242c67188df0f32 0x4dc0b9880512ee) (w 0xf441dd889f0536 0xa3c58941738786 0x1e641dd85ff085e 0x17fc4f388fc8bff)) (q (w 0x31243db87990786 0xf0c1e983d10dde 0x1d9a2ffc941127e 0xc2462a47b78b8e) (w 0x25aa402c5671116 0x29044d1894d16fe 0x242c402892f0f32 0xda41e1829b102e))) (q (q (w 0x4dc0b985ff1282 0x16945f74173913e 0x201629f89de8bff 0x29044d18be711b6) (w 0xf4414d873311b2 0x17fc5d5879f0e62 0x4dc0b98c5307a2 0x54c4454173913e)) (q (w 0x17fe176830b085a 0x315240bcc8702e5 0xddc1dd88170bfe 0x227c09b87a502e6) (w 0x17fc5e78c548bff 0x222a2ffc17306ee 0x171c50a494d9952 0x205c1db894c9497)))) (q (q (q (w 0xf441dd8ca911be 0x17fc1d887a506ee 0x4dc1a481730ea2 0x183c4d24173913e) (w 0x17fe5da89ce876f 0xb5e16a824d05ad 0x205e27e811d1311 0x28224a6c32d143d)) (q (w 0x120c30f49a5849a 0x1ab4303867f0dea 0x2afe4d488168907 0x187c27e843708e5) (w 0x181c33f87c11082 0x120c3b489a5023a 0x18ac356876709fa 0x1cb2241c6070d5a))) (q (q (w 0x33024d2c60d053a 0x5dc4cd4387870e 0x2eae26884589337 0xaea5e7c3f106bd) (w 0x2fbe3108be78e52 0xd841b2825d169d 0x91c0b181ee980f 0xd841158366988b)) (q (w 0xd9c11583b898a3 0x2af44564c5386c2 0x3166220847e98ab 0x275263ac5370959) (w 0x27563b083ab075a 0x31ee1d583ad0061 0x1a7a648c645095d 0xb1a654c02d0056))))) (q (q (q (q (w 0x5fc5464cc180f6 0x1a2c1c1875899b3 0x338e09281588eb3 0x2672672c12907f5) (w 0x198a673c457089e 0x4840ac4ceb8d1e 0x216a677c0c50182 0x1c9c2a9485b84ea)) (q (w 0x182c30687b099e3 0x33d63ff818099e7 0x5f43104cf7987e 0x33ee0be8a8c99f3) (w 0x33f639686190a9d 0x1cb467fc61d0aa5 0x340e67e87529a03 0x1da2682c2050cc9))) (q (q (w 0xaea683c3d71692 0xbaa684c17f06fa 0x17c2685c1ad07ca 0xddc3aa4d0d8a42) (w 0x9bc5a486f69a1f 0x1acc2e187669a23 0x103c079840a9a27 0x284e3598a129a2b)) (q (w 0x294a68bc53f0aa1 0xf541c44a53861a 0xf061e08c688713 0xd7a634c38f06bd) (w 0x20a41c54d19872a 0x10e425c438b8f7e 0xb2420982ca9a37 0x347634487528827)))) (q (q (q (w 0x20a2517c79b145d 0xd82414c38d0f7e 0x1dac2c183bb018e 0x22416a4d1f8b7e) (w 0x114067408987b2 0xb5408d876a9a43 0x1af43ea4d2387b2 0x349e64989889a4b)) (q (w 0x1d3a57ac06715e9 0x205a694c7a10c8a 0x27f40df4d2b8f6a 0x48404d4d2d8ed6) (w 0x318e1bf8c628243 0x34be10283f306cd 0x18aa698c2650805 0x31fc00a4d3389fa))) (q (q (w 0x34d6102836698ff 0x34de1bf813d0819 0xaec69cc21b0815 0xdf460e4d3b86fa) (w 0x34f6227854e983b 0x104269fc39b0595 0x33c452746f38de6 0x13d42924cf188aa)) (q (w 0x13cc2934d418be2 0xa942a1872c89e7 0x934120840a8a4f 0x351614f872c9a87) (w 0x351e08881130ed5 0x198a6a4c5130cc5 0x1e0a6a5c4c70d9a 0xf2c4d54d4d8a22))))))))) (q (q (q (q (q (q (q (q (w 0x112c30586229a9f 0x2a8439489d29aa3 0x1c5c3d34d5382fa 0x1daa6aac42d0852) (w 0xe143ab4d578b92 0x2d2e28b8b4a9ab3 0x356e1be817f0581 0x1d3a36fc6df1a09)) (q (w 0x15bc6944d5d8c8e 0x35860338d529abf 0x358e0bb829d057d 0x5ec6b2c1751339) (w 0x268e3ce89a29acf 0x18b2050c1130141 0x26a26b4c19718ce 0x30a44c481c1043e))) (q (q (w 0x27444188d649ad7 0x35946b48d6a9acb 0x266a6b2c6071ace 0x68a4cdc457089e) (w 0x41c1634d6b82c6 0x62a6b7c3ad1adb 0x35c616382cb0666 0xbd45634d73820e)) (q (w 0x35de07e80e49aeb 0x10ba6bcc10302ad 0x1a6c3b04d7b81fe 0x35fe11b82c49afb) (w 0x1d8434ec4ed0d3a 0x360e11482ca9b03 0x32f26c2c2290411 0x15ac05e4d878626)))) (q (q (q (w 0x362e13989aa9b13 0x24e46c6c7f911d5 0xa6417782d29b1f 0x364e14c8ae29b23) (w 0x365603b807d01c9 0x262230dc61b17cd 0x1da44fe8d47048a 0x146407989aa97cf)) (q (w 0x146661285e90bd6 0x1d826cbc6891501 0x2c4c5008d99873a 0x9444cb4d9b8b56) (w 0x1dac63b85e9022e 0x153c22b8455069a 0x1cb208bc5bf1662 0x151461d4997854e))) (q (q (w 0x13b408480309877 0xccc19a801c9b3b 0x42411580309b3f 0x334a6d0c36106ce) (w 0x26b458e4cd38486 0xc232ec65d046e 0xe6401849ad8472 0x36961628da3872e)) (q (w 0xb2416281051359 0x369e1038668935b 0x41c232800b0101 0x23e460d88f088cb) (w 0x19bc32b4da99196 0x36b61cd835e9b57 0xb1a6d7c2910e39 0x20240d04db18632))))) (q (q (q (q (w 0x11143314db3806e 0x31642574db588fe 0x1ca415f4db7895a 0x14404d4db98c46) (w 0x1db26ddc0c50186 0x313a6dec3d70d6a 0x336c2924c4f853a 0x37060f981669b7f)) (q (w 0x102a6e1c0e106c9 0x1a9c56d4dc5843e 0x13d428086f49b8f 0x372e36187689b93) (w 0x2f9c2064dcd8792 0x1ad41eb876897cf 0x362e1378d8a9b9f 0x76a6e8c66d1645))) (q (q (w 0x16fc5134dd3836e 0x375e34187c89bab 0x17146ecc3cb0ed5 0x377610e82789bb7) (w 0x12b26efc4d70be1 0x153a6f0cc9118b2 0x181c30f4b439686 0x37961968cc09bc7)) (q (w 0x379e28d86b30de9 0x1b0c3b4824d163d 0x18340ae86209bd3 0x1ffc41d84729bd7) (w 0x104412182789bdb 0x19fc55e4411881a 0x15ac03d867c9bdf 0xef45444df18662)))) (q (q (q (w 0x37ce10386649513 0x37d62ab80590599 0x274c22a8df782e2 0x11c6238862a9bf3) (w 0x30426fdc16b0315 0xf1c6c84dfd8f42 0x380619882c89bff 0x170c50a4e0380f6)) (q (w 0x29b609c8a6c9c0b 0x2b1a703c0590aad 0xf445e24ac785de 0x382e03980569c13) (w 0x323a6c2c16b1b09 0x1cbc4a14c8f84b6 0x2eae21c8baa9c1b 0x2a2a685c3211a15))) (q (q (w 0x144c2854a8b8c1e 0xc0e1818c1c8a17 0x3aa60ec6091b55 0xab444f40eb8ec6) (w 0x1b6e3b186da913f 0x16d20b9c1b902e5 0x1b9a2d8c5b1005a 0xc22dac6e5007a)) (q (w 0x19e466c46e581f2 0x33663298b9a8dcf 0x227a075c2ad01d5 0x6e436d489f8ec6) (w 0x5ce15681728db7 0x78a6d5c263007d 0x6c0f24e0f8036 0x12b427184669c23)))))) (q (q (q (q (q (w 0x16e2709c47f0956 0xecc2c780fd09d2 0x140c26d853a9c2b 0x15040bb899e9c2f) (w 0x386e52a89089c33 0x23ca70ec05501c5 0xac2dc4e1f8cfe 0x163c07e80e29c43)) (q (w 0x389609683fa9c47 0x22525c2cb851125 0xa844574e2782fa 0x15bc2524e299162) (w 0x11045214e2b8c8a 0x7464884ad1c5b 0x15bc694833b0672 0x2e62717c6450a6e))) (q (q (w 0x13ec5264b998c12 0x1dac3b3858104a2 0xc432e800e89f7 0x132426080d901c2) (w 0x38c62878a048cbb 0x1962719c1ab03c1 0x19b45854e3583ce 0x13e02780ce9c6f)) (q (w 0x17e40a88b590e41 0x38e611382928bf3 0x52c01f4e3b8e3a 0xf4415082da9c7b) (w 0x140e2818cbe9c7f 0x7265fc33d0cf9 0x37866f081d783ae 0x15a613cc270e45)))) (q (q (q (w 0xa3c2194e41825a 0x39161f4803e9c87 0x64458f4e4787d6 0x392e14187209c93) (w 0x1c92726c1e70475 0x4646904e4f8c92 0x15e2690c5870b02 0x54c3024e518036)) (q (w 0x6640ce81809ca7 0x395e1508bf69cab 0x383a72cc7a51b5d 0x1adc4604e0f8c92) (w 0x397606c83649cb7 0x38724f7c3bb13dd 0x1ab408b4e1d824e 0x82a08bcb310a7e))) (q (q (w 0x357272fc00d098a 0x2fca6aec3390f42 0x31ec5aa4e618f2e 0x39962cf85a11cc7) (w 0x198a733c25d0411 0x97c1044e698efa 0x1db2735c6690cc6 0x169c0184e6d878e)) (q (w 0xbc0c74e6f8b46 0x39ce0be86229ce3 0x19925b0c13116c1 0xcb41634e758d2a) (w 0x8dc1664e7780f2 0x4241da4e798472 0x330416485ff046a 0x25d41e389089cf7))))) (q (q (q (q (w 0x39fe11b82ca9cfb 0x63a740cc7b0ec2 0x1ec73d4e83846a 0x16640184e7b863a) (w 0x1a3c3334e858b3a 0x1b4c23c86389d0f 0x89415d4e898c7a 0x2632745c17f13a2)) (q (w 0x35da746c5410a86 0x35de1b2835f0252 0x34e2747c2250715 0x8946e24d398442) (w 0x1da44fe8a4c9b8b 0x3a4e18888fe9d23 0x1e646cd4e95913a 0xb1456082ca9b37))) (q (q (w 0x3a5e1ce8b149583 0x3a661cf839d0061 0x3a6e1c983910061 0x3a761b2812901c9) (w 0xfa74fc3c306a1 0x19b43aa42038406 0x32de3ea8cb69d43 0x1a1c3b589fd0b92)) (q (w 0x1a1c65b4ea399d2 0x1acc3db4cb787aa 0x33a47518cb71d4b 0x3a8e34c8c7a996f) (w 0x24ea753c1850589 0x1ab449c4ea98cde 0x2d62756c93d1d57 0xe946c04eaf8b4e)))) (q (q (q (w 0xdec1bc899c9b03 0xd641aa82a70552 0x836115820c86ab 0x1d841bcc5ad18f5) (w 0x3a8e4f38ea31d63 0x3ace18983011199 0x3acc43c82fb10e9 0x2d4e1ce8b529d6b)) (q (w 0x8ea4e7c3a3139d 0xb1a75bc7170e16 0x1afc6924eb980f2 0xa2c08180309a4b) (w 0x3aee19c842b085a 0x8cc01880fd06c1 0x8b41af4ebd89da 0x10bc08180311d7f))) (q (q (w 0x3af627687971d7a 0x24f2760c18b0599 0x3b163108ec38cde 0x70a763c22f0529) (w 0x62a764c3150026 0x3b2e58880810056 0x122e24584f3091d 0x23fa279c1070101)) (q (w 0x38d41af4ecd86e2 0x3b3e2648e6a9c6b 0xa4a400c8010f99 0x3b46391871b0466) (w 0xd82769c2570e41 0x20fc3e64ed587ba 0x3b6614281da9daf 0x1fe2b08b8300fd))))))) (q (q (q (q (q (q (w 0x3a8a5c1c0df007d 0xecc2544edb8f0e 0x3260648bfa9dbb 0x2fee09e813f18fd) (w 0x28d263fc1890599 0x6147194a358a6e 0xc44e78eb89c67 0x12a426d84469dbf)) (q (w 0x14fc49a4ee188b6 0x35f2772c54f1dc7 0xc8c0ab4d7d8756 0xf7406f842b085e) (w 0xe9c2d08595103e 0x38642a74ee79362 0x38664e98c7d0aae 0x78a774c45514f2))) (q (q (w 0x2622775c2910c7e 0x394a1e6c3cd079e 0x15404d43cf8f4a 0x9842014055824e) (w 0x39766d18e5c824f 0x3bb6332869116b2 0xc4777c4c1174d 0x130427686629de3)) (q (w 0x3bd61cf80309de7 0x3bde4618a6f1181 0x3be64b98a6f12d9 0x24ea77dc299136d) (w 0x188a77ec93d14de 0xcc40404eff8c12 0x188a780c2c50596 0x25b2781c17115fe)))) (q (q (q (w 0x335c5ce4f0595b2 0x25cc4d9896c9e0f 0x259c6f788c89367 0x120c49c4def915a) (w 0x3c2e35b876c9e13 0x25944558aa3118d 0x3c3619982c49547 0x3a9a783cf071279)) (q (w 0x3c1c4a04f0f8666 0x5bc172873a9e0f 0xa4c3d4872085cb 0x232473988ac9e23) (w 0x2e765ce897a9ce7 0x3c4e4b58c8d12c5 0x3c564838a551181 0x32344b24f1799b2))) (q (q (w 0x33e278bcf1712da 0x106c3904f198cea 0x27bc5ce4f1b883a 0x23040be88a493df) (w 0x2bfc78ec62319b2 0x3c863b58b9c9e3f 0x3c8e4b78cd912f5 0x2aca792c3190589)) (q (w 0x3ca63528f278c1e 0x3cae495860f1251 0x6d2796c60f0c59 0x187a797c16f0e6e) (w 0x23da798cef91726 0x3e40714f33826e 0x3cde24188f29e6b 0x3ccc09b88f911de))))) (q (q (q (q (w 0x225478c88f09e73 0x25e2075c0eb11ee 0x1e9439049799e26 0x3c6652b896e9e27) (w 0x3cee132825d0cc9 0x25ba79ecead0ed1 0xbb41624f3f9dfe 0x25bc53789749e83)) (q (w 0x25ca7a2c76b1e87 0x3d1e5c9896d0cde 0xfa7a4c5bb1e41 0x3c827a5c3f307ea) (w 0x11a27a6c3bb0892 0x22aa7a7c49b09c6 0x231c4868f519792 0x2e4c3aa4f5391ee))) (q (q (w 0x3cd60298f349eab 0x1c827a2c3bb1e89 0x29bc4794f578f36 0x3d6e09b8f5991e2) (w 0x260a7aec4491e91 0xbbc485498392fa 0x39ca4c1c98311be 0x14e2739c96f0c12)) (q (w 0xb1a7afc49b09c6 0x2e4c6874f618662 0x2e4e77b8f591df2 0x25b4687c6b712c9) (w 0x22c433a8cfa9ec7 0x4dc47888f7112a 0x3d961b48f5499f7 0x22fa7b3c03d0bc1)))) (q (q (q (w 0xc647ad4e5b9cb6 0x3da679e8b9c9eb7 0x3d32713ce271161 0x3c1a7b5c3f10b76) (w 0xc4398873f10d2 0x3c289850508be 0x3db62dd84490bc2 0x24127b7c03d07f5)) (q (w 0x2aaa7b8c907191a 0x273c1654aab8536 0x234c6c7889c9ee7 0x22ac36d88c69eeb) (w 0x232236dc8f712f6 0x36a444a4c9d993a 0x227c4754da991de 0x306c4554f779172))) (q (q (w 0x3de64b688e112ca 0x17fe18c85ff0589 0x198a7bdc9cf1585 0x37bc4ba4f7d84ca) (w 0x3dfe6d182ca9bdf 0x38a7c0c6310dd5 0x163a7c1c0fd0252 0x3e160058f830efe)) (q (w 0x3d1c7c3caff0c3d 0x3e2e7c1858e9f13 0xecc5218f8d8016 0x3e467a387529f1f) (w 0x11247c28f491f1d 0x3e1652183b30776 0x3d9e2ca81311ecd 0x3d147abc28f1ead)))))) (q (q (q (q (q (w 0x3d9c01f84010a26 0x1dfc09885bb1362 0x2c7c18f850b1e 0x11241d98f4f1486) (w 0x3d1c3aa89b29e8b 0x2e4c0c4823b06d2 0x1cbc3908aff0c9e 0x97412b87750e6a)) (q (w 0x3a142cd844904ca 0x163a4d9cf450936 0x2e4e01d8129099a 0x361c4464f67807e) (w 0x361e3ab895b121a 0x361c4b58cd912ed 0x3e0e39b83fa9b0f 0x3e163c786d710d1))) (q (q (w 0x3cc47c9c73515fd 0x26cc7b38f831f0a 0x13a422484630936 0x3d145c98e850b36) (w 0x2c2218f8a9367 0x10124d9c77f1366 0x1ce47b44f67807a 0xeec1f287a90e42)) (q (w 0x3ada7c1c25704ca 0x21a420c8f8595a2 0x18f477e44199e62 0xff420c8aff1f2b) (w 0x106612e82651f06 0x163c071886d1e71 0x191432586410e8e 0x166c22484630832)))) (q (q (q (w 0x13a42ce89b31d0a 0xf47af84cd0072 0x21a220ccf450b22 0x3e3420c4f838f42) (w 0x33ea20cc03d099a 0x8bc118828d0596 0x118a7cbcae10e42 0x3e3627484dd1f1a)) (q (w 0x2e741dd87a91f2d 0x13a44e78db09f33 0x3e6e5c984049b63 0x19247cc8cfb1b62) (w 0x164420c8e850abe 0x126c4d984490b36 0x10026d8cf451f1a 0x3d6c1634f999726))) (q (q (w 0x4dc7cc89cf1f36 0x36c47b48f590c86 0x16441dd84491f1a 0x3d144d9859b0abe) (w 0x23da20cc41909d2 0x2e6e09b88f11736 0xcbc6d8c9cf058d 0x192c3208b9b17fa)) (q (w 0x13a422484191f1a 0x3d142cd855f0b22 0x99476944199366 0x3b4e20087a917fb) (w 0x3d667a387531df1 0x26cc7a2859b1e99 0x101220cc4190b76 0xfdc01f49b39e76))))) (q (q (q (q (w 0x27c448543f987f2 0x25943fc88aa9e8b 0x242a7a6c8f711c2 0x3a7adcbd3170e) (w 0x3e660948f6980ae 0x3da27cdc78f10d1 0x39a479d858d1c4a 0xdc44594e2598d6)) (q (w 0x1df47124f9d86ee 0xfa712c7371d0a 0x1b8401f4f9f8fae 0xfac1f48f9f1f43) (w 0x126c27487f71c4a 0x3e347c7845d0abe 0x4b47cc4e258832 0x3b4c1f2803e9f33))) (q (q (w 0x3e8e3eb8c6b1f32 0x61c7d2c13711d5 0x3b4c7cc81fd05ca 0x3b4e1f3803e85cb) (w 0x3e8c36786cd05ca 0x191431e86490e76 0xb96742859b0b22 0xfa7cfcf3b1f3d)) (q (w 0x3e8e0fe8b7396e6 0x2cac219822b0cd1 0xa2c1908e1d0182 0x2d94263864f0b1e) (w 0x3e7c1328401007e 0x3e046354f9f8f4e 0x3e0601d80391f32 0x3e667c087331f3d)))) (q (q (q (w 0x3e647428f811365 0x3a1422e8e2505ca 0x16442ce855f0b36 0x127c250849b1f1e) (w 0x106427487f71f1a 0x34285803e85cb 0xfe41fd49b39486 0x1dec3c085d710d2)) (q (w 0x142c2f043f98262 0xfe60988fa307f2 0x3ce23bdc78110dd 0xb741718f7b03b6) (w 0x199c02b8d85044e 0x10040078b650a26 0xfe43bd85e1080a 0x13a423184a10936))) (q (q (w 0x166c2af85910b16 0x4c44d98e851f46 0x106417285891efa 0xfe6289803e85bb) (w 0x16247be82dd130e 0xb7620c82e50262 0x394a172c31d0591 0xc6c16444018f22)) (q (w 0x1dee01d8f668833 0x1e0608381090595 0xb2c162831d0101 0x24cc44f88b69367) (w 0x27c447f4b6591d2 0x394e2cb80309c4b 0x3e2a7b3c13711f1 0x26da7bec00b0992)))))))) (q (q (q (q (q (q (q (w 0x27c447e4f8185fe 0x23d456588c49f17 0x198c28986ea9f1b 0x131c3754f8f8b12) (w 0x3cec0ff86650cd2 0x3e7e36586649f33 0x2a8c78f8fa783fe 0x193a7d4c63d0c92)) (q (w 0x3e843324fab8e6a 0x3eac3218f8903fe 0x3e861fa83f31f52 0x199c7d4c4c7007d) (w 0x2a8c78f81ff0d96 0x1f5a7d6c63d0c92 0x3e823ebc5d70dc2 0x1546c44fa19efe))) (q (q (w 0x3eb41638365068e 0x1f5c01f4fad8c92 0x3eac3218f891f5f 0x3e8411a82291f5a) (w 0x1fdc23184a10936 0x166c2af84e90892 0x5641f883f31d0a 0xb741f1859d07ea)) (q (w 0x3a1f8ca430b22 0x3eae1b28fa181c2 0x368c7bf8229030e 0x2e727d8ce851f5b) (w 0x7fc5b94f179e2e 0x1cec1dd83ef1e2e 0x11243d48bfd1f62 0x166c2af859105ba)))) (q (q (q (w 0x126c1f88a431d0a 0x2dce27484630c7a 0x2dcc78bc3dd0e75 0xb7427484630c7a) (w 0x3d7c5fe4b7387e2 0x18c43324fb1807a 0x11243278f5903fe 0x290c742859b16e6)) (q (w 0x4c45c94b7385ba 0x3ece32484629727 0x166c7428f991f11 0xb7422484630c86) (w 0xfc42748b731f66 0x1b5c28a43f19486 0xfcc1fa803f0bae 0x3cec5ae898696e7))) (q (q (w 0x2dcc224813113de 0xfc422184411e9e 0x145401f49ef85ba 0x8ec5fe870716bb) (w 0x26847818eb79d6e 0x37c1ae835b0062 0x27bc70a858f0b2e 0x110c2208f4f0892)) (q (w 0x11a431e82dd07e2 0x3c0c11d49ef89d2 0x39ca781c25d04ae 0x16ec04082c70ed6) (w 0xb7c17385150186 0xfc1dd87610e06 0x100c00583ef02b2 0x29041ce8b731e06))))) (q (q (q (q (w 0x110422184491726 0x128424f8f4f07e2 0x13a423486490c7a 0xb744d885a10b2a) (w 0x27bc4d887cb13de 0x27be1f8844305ba 0xd6c568cad10475 0x39ce2c78aff06ba)) (q (w 0xfc38c85050e6a 0x100a282c3f316e6 0x221a5b9c7a91f62 0x3bfc452891918be) (w 0x8ec0b8818d1bca 0x163c28a835d0a2e 0xa3c01f86d31eba 0x1ce45b983df0722))) (q (q (w 0x141400683bb0c7e 0x1644742845d1726 0xb741f884430882 0x317e4f7859b0892) (w 0x14145b98f6b1ce5 0x11042c8859b1726 0xa3422482dd0886 0xfc422e8c5f0ca2)) (q (w 0x317c78b89ef1d0a 0xb742248b930a0a 0x27bc74284410886 0x27bc74287cb07e2) (w 0x14161f8844305ba 0x14144f7c4491df9 0x163c09883f88a0b 0x19a479d898706ba)))) (q (q (q (w 0xfc428283f98886 0x1c6475b43f185ba 0x163c1ae835b0476 0x97412b823a86b7) (w 0x1416322846286bb 0x118c2cd86411f11 0xfc4282844908ce 0xfd47d74b7389d2)) (q (w 0x126c3208f9907e6 0x1fdc23384631d0a 0x13a41f8850505ba 0x3d242c74b7396e6) (w 0xeec4d8803101b2 0xe7439f876098bf 0x3ade2e685149ce7 0x1cbc62f8e731f11))) (q (q (w 0x112423486450c82 0xfe422183f109d2 0x3ec262fc2dd16e6 0x3db41ad4f038e7e) (w 0x166c2ce800d0016 0x1cbc2c88f030806 0xfe45c984430882 0xb741f88b730e66)) (q (w 0xb1a1adcc5f1d0a 0xd6c0c68f17865e 0x1cbc78184030722 0xfe45c9800d0c8e) (w 0x1ccc742855f0b22 0xb741f88b7318be 0x3d1c3988f8686b7 0x112462f859b06b6)))))) (q (q (q (q (q (w 0xb745b983f907e2 0x258435b896885bb 0x1ab4353895e86b7 0x295c587435b86b6) (w 0x1dcc39043f18eae 0x2dce274846287f3 0x243417f83bd1e99 0x23dc4bb88ab11c2)) (q (w 0x317e39a83f11727 0x10ba781c5911485 0x3d264e78de51656 0x47c2188d890689) (w 0x163c02a8f49007e 0x1b5c38384cd0abe 0x38543c184610db2 0xd163c786490942))) (q (q (w 0x13362eb85d9007d 0x1b647a4c2890e41 0x317c3c78345099a 0x3c0c39b864905ba) (w 0x290a1a2cb730936 0xd161a28c5f8b36 0x25e27aec17d118d 0x25e647a88df07a2)) (q (w 0x3dae47883c3120d 0x3db647b83c31219 0x157c7428f9707e2 0xd143d48449173a) (w 0x3c0c5b98e150936 0x236c5d88b949f0f 0x3e5e5cc88f09763 0x25b447086b71325)))) (q (q (q (w 0x3dd27d7c8f712ca 0x36a47bc8bb107a2 0x157c1634da99766 0x118467d89cf0632) (w 0x25e27d8cb731c2a 0x48406049799b52 0xcb4090c0c510da 0x157c5ce8cfb12f2)) (q (w 0x127c2248e151f62 0x19247818b730942 0xd147c38b730c7a 0x2ec41e88f968943) (w 0x23dc1e888e092f3 0x36a679089791763 0x336449d4f87973a 0x3ec63b38f631f2f))) (q (q (w 0x25e67d789790ed5 0x25f64be8983115d 0x3dac35b8cd912c9 0x3ebe3b587671307) (w 0x19424bcc9791739 0x3ec27dacf870e72 0x11245ce8fb50c7e 0xc6467d4fb58b76)) (q (w 0x3ee62248b9c9f6f 0x1d9c72d83191305 0x157c16449839e42 0x3c04a82eb02d2) (w 0x260a04accfb10da 0x33ea075caff01d6 0x3ee407580951cf6 0x16ec2248a4308c2))))) (q (q (q (q (w 0x3ed431e864912f2 0x16ec1a282dd0892 0x1d9c4a140958942 0x256781809481d7) (w 0x23421a2cd0f0ecd 0x317c04a44a187a2 0x25e65818e28812b 0x3a4c1c3bd11c1)) (q (w 0x27644594b0398d6 0x2e1416a83bd112e 0x389c4f088ee93b3 0x25e45e689d9170b) (w 0x237c1de890a93b3 0x27647ad8f7511ea 0x3c02b8085011a 0x8a411582cb007e))) (q (q (w 0x2e3c332858d03f2 0x3ecc2af84490f06 0x1b2c5218e8518d6 0x126c3eb82dd0e6a) (w 0x25427487f708c6 0x3ecc39b8b9310de 0x13a439a86cb1486 0x118c24d8f9b012a)) (q (w 0x1b2c2748a431d0a 0x2473549d9812a 0x19443648662979b 0x4dc5c24d0f89ba) (w 0x3745818030970b 0x2e0439040d581aa 0x38a63d48b5f1607 0x19a273dc7a91605)))) (q (q (q (w 0x4bc02b4f2183fa 0x3c8400780dd0b1e 0xb2417081b49eb7 0xd1a0dac18702de) (w 0x15c4358093011a 0x19845c281b5001e 0xe473d8f5b0b1a 0x3ecc24d863d1c52)) (q (w 0x157c7428f0308c6 0x25422484e91486 0x80c332409393b2 0x80e1e889b6836b) (w 0x3c7bd82290cc9 0x1cea170cb8518d6 0xb84381842b0632 0xa3c31e8b85139e))) (q (q (w 0x3a1478184631f66 0x276404984e91486 0x24e04a82dd0892 0x25647283c71195) (w 0xb861d7822b1ce9 0x3e1a049cc5f0125 0xb2a231c5bb0e72 0x24c4f749d98456)) (q (w 0x38a61ad8766970b 0xb1273dc48311b9 0x387c3124f5b8312 0x1b6e36d81371c4e) (w 0x18c4332822b1b05 0x3a1439a864f0db6 0x11243278a430abe 0x2dca36dcb850126))))))) (q (q (q (q (q (q (w 0x288c45f4d838c86 0x3a511c8ef12c2 0x7e43324f7b81ba 0x2b2c4614f9b8dc6) (w 0x3ed64a08a1911e6 0x238444683bd1979 0x1d5c47b890d12b6 0x3dcc1b482ed0662)) (q (w 0x32f60c482cb0592 0x5627dcc0390dd5 0x3eee6c480c1066e 0x3ef647b8b1912f5) (w 0x3ed40c484191979 0x3854230855f1d0a 0x24c36d8d830c9a 0x3efe3718bc2997b))) (q (q (w 0x17647428589007e 0x124c24d87d71486 0x1b6c6c1864d197a 0x2362249c093170a) (w 0x178224dc8ef15a6 0x32f42498b9116d6 0x24c5c286db1b06 0x2dac01c8f8e96d7)) (q (w 0x1b6c6c18cbd0926 0x19a2049cb850126 0x24a249c66304be 0xcac16440939e06) (w 0x236c53788dc8db7 0x2e161a3886a96d7 0x250a65ec051001d 0x24a58bc8eb162e)))) (q (q (q (w 0xa8446f409398be 0x200640081809b07 0x10ac21783371655 0x4160828d7a9f83) (w 0x234c47f83bd1ee9 0x3ec07b4d7b91d6 0x3ee365878281ef 0x23aa7e1cf9b0061)) (q (w 0x9240f84fc59596 0x1bd20f8c35706a6 0x76a7e3c6fb043e 0xb127e4c01f0686) (w 0x31c4484431b8636 0x3f2e1e188ea98e3 0x80a6a4c4c71a91 0x8ea101c2a105fe))) (q (q (w 0x3f360fc82818502 0x3f3e47f8adb11d5 0x24127e8ca9511e5 0x23e27e9c8ef0786) (w 0x227c4604c899912 0x227c4614fd591e2 0x3f44478489f91e6 0xcac1624ba19742)) (q (w 0xb2a7ebc9cf1fa3 0x3f4a210c2c90842 0x3dae3b58f6b0d6e 0x24e27ecc75712d9) (w 0x3f6e3b3893b0d6e 0x3f7647383c311f5 0x22ca38cc7190861 0x27c44844fdf95b6))))) (q (q (q (q (w 0x29544724fe191e6 0x3f8e3ab8f9d1162 0x2027f2c6ad15b5 0x3f9e16582c5066a) (w 0x238a7f4c72f0125 0x259c456890f108a 0x1d1c1644feb91f2 0x3fb411a82c69fdb)) (q (w 0x1ab455a47478e8e 0x3fc63a38e849fdf 0x3ce40498a430abe 0x24c3258fe91e06) (w 0x2504784893c9e73 0x3ce679c8b729e13 0x14122efc03d0bbd 0x3ce60498f3909d2))) (q (q (w 0x227c44a8ced1161 0x3ce244fc1371faa 0x24e62f80930e62 0x317e33184930dd5) (w 0x234a79cc6cb1de1 0x24e444e893b1836 0x3fa66f489aa9fab 0x3fce16580b50589)) (q (w 0x2e664a08b991275 0x3dfa7fac38f1bc9 0x3a14599cda31666 0xb7452184e90abe) (w 0x81c1b34ff78126 0x24141e388d89ff3 0x39f673e88dc9ff7 0x99a7aecf5d1155)))) (q (q (q (w 0xa644ef41cf839e 0x3ffe67688929ffb 0x400629086a70de9 0x229446d817d1ae9) (w 0x3d72801c96b1182 0x2e5677f8b950cea 0x343e31e863f1a1d 0x401646d83c7120d)) (q (w 0x250a803c29914a5 0x1e3c7a450099fb6 0x3d743114f498db2 0x24ea78ecaff1e3a) (w 0x3e5c4a0500b8cea 0xa140d382669f2f 0x403e0fb835ea01b 0xd7a808c22706bd))) (q (q (w 0x2e54801501384a6 0x7dc0e7823aa02b 0x405e0d68266839f 0xfe2140c1f70501) (w 0x5f444d43f98506 0x19bc8005019916e 0x3dae7b58766a003 0xa4421483211f0d)) (q (w 0x3edc6d44f878ca2 0x35547c3863f173a 0x11247d78f229b53 0x3f62231c4630b76) (w 0x250a66cccd9161e 0x16ec7d84f6b9ed6 0x118a7c3c449173a 0x3a6c1af44638892)))))) (q (q (q (q (q (w 0x1ccc7ea8f229f5f 0x3ec62248f069e47 0x23044958d61110d 0x3ec27dbc919114a) (w 0x94c2154fb18e62 0x120c73e4fd986be 0xe3c1978fd8a037 0x17342e8803e9fb3)) (q (w 0x407e040886aa03b 0xb742c58da10125 0x7ec1b3502189d2 0x40962c58da0a047) (w 0x3aa813cb8f0ec1 0x1a8c01f85d90b76 0x16244c38d490926 0xb746d040eba042))) (q (q (w 0x2eb2814c58b09d2 0x33ec4e78da91bca 0x11247c384630c7e 0x2232231c45d0b76) (w 0xfc44ad890d153e 0x3d7c36c83f899f7 0xb7423185d7099a 0x1644742859d09d2)) (q (w 0x3ac2cd90292042 0x118e52b88c087f3 0x11242cd83f91eb1 0x1d9c5ce43f981d6) (w 0x1c8435185cf0b76 0x407407584490506 0x165c01885f30bea 0x3ac2248efd09d2)))) (q (q (q (w 0x11a431e8fda8beb 0xd8466c4da99286 0x3d24234863d1282 0x175c2ec8f5f007e) (w 0x16ec16e84491b52 0x16e408480eb0b16 0x17d627483f90bea 0x24ea66cc1110a31)) (q (w 0x25046d4c93d14a2 0x11242fa8f589f0f 0x29047b545f581d6 0x16ec234863d18a2) (w 0xfc36c8e4a9ed7 0x175c2ec87871ebe 0x392e2fa85951362 0x162c27482dd1ed5))) (q (q (w 0x17d44d883f901d6 0x3ac4f743f99c96 0x3f3c7b340eb87f2 0x1784092842f1fda) (w 0x1c1c0ff822b0452 0x26846a48b8f0d46 0x14142c482dd130e 0x1644742855f0c8e)) (q (w 0x3ac274864508d2 0x36843a38b9a824b 0x162c16e8449024a 0x3a142af86470c76) (w 0x191423485910b36 0x3ac39780eb09d2 0x124c3208f06824b 0x11242c8901d08d2))))) (q (q (q (q (w 0x3ac2c485bb09d2 0x7fc04943f9824a 0x17862c489870cce 0x25042faca571275) (w 0x4945c885e113df 0x10a22f0c3f91d0a 0x17825c8c42f0e96 0x3ec22f0c0eb0e62)) (q (w 0x178423486411f1e 0x16ec27483f90bbe 0x28f21fcc12501d6 0x227c7b345e18f2e) (w 0x227c39f89d4913f 0x19047c78c511737 0x166c2ef84690c96 0xb741fc89b10b2a))) (q (q (w 0x494075858b09d2 0xd8a075c0eb0e5e 0x3ca447141259d36 0xd8e4b388ad12de) (w 0x8ea1fcc64508d1 0x31422efc28f1d36 0x3a1433486418b1a 0x3840fd800e9a93)) (q (w 0x24c74d836106be 0x392e74284e905ba 0x26845c7822b1f81 0x163c32889ef051e) (w 0xb74725844308ba 0x166c2c88e8501d6 0x3a140ff8d489c97 0x3fdc7d98f1d1a93)))) (q (q (q (w 0x13a416e84490126 0x3f3c4bd4f078b36 0xdc447c4f299fc6 0x3f3c7afc8ff0eae) (w 0x8a479484191f7a 0x261c4d087cb0d46 0x117432889ef0886 0x3a142af8e4b1e0e)) (q (w 0x7dc5ae4e4b8b36 0x35266a48f8896bb 0x392c326845d0126 0x392e2cd82dd0892) (w 0x3a143e5858d1b41 0xd7c1b490149e0f 0x16343e5800f03f6 0x3fdc7d98da101c2))) (q (q (w 0x166c74284490126 0x392c16e873709d2 0x1e0c38a85149e53 0x29d449d4f678dae) (w 0x1b640e783691282 0x166c3e580df007e 0x1174328828d0b1e 0x3ca42218f671d0a)) (q (w 0x3ac72584e90fee 0x1b2c4c34f6b85ba 0x3ec63ab89409f1f 0x1e3c2178fb386d2) (w 0x2b427dec651051a 0xa342248fbd0762 0x23da1d8caff0ca2 0x361c1f8890d1306)))))))))) (q (q (q (q (q (w 0x1b6c70082cb06d2 0x3e3c10783b10312 0x3dac0718039023e 0x110c22e858f0ca2) (w 0x1cdc794800b001a 0x167407582dd0892 0x166c2c88e850abe 0x3c1c7c443b19c96)) (q (w 0xec4326845d0126 0x166c27482dd0892 0xb2c7f18f328763 0x8a401f811f1722) (w 0x1f2c36687070456 0xb744c389a10926 0x16442cd8e850abe 0x163c27486470a0a))) (q (q (w 0xec432284dd01d6 0x191c2cd84491e46 0x8c413344dd8762 0xb742248d488a0b) (w 0x3e2236dc4dd0b36 0x163c071803b18be 0x1b6c049800b0886 0x13742cd859d0892)) (q (w 0xec61d8872f01d6 0x23fa221c52f1d6d 0x66446844dd94aa 0x368c7f346db9136) (w 0x250471288ea9307 0x24ec79388d295a3 0x3fca5c8c89d1272 0x29944654d4998f6)))) (q (q (q (w 0x23c447c88ef11ca 0x2e8e5d18c889b0f 0xd7c11489b30e75 0xb742248f1d1b46) (w 0x165c01887cb0016 0xecc23380eb1c2a 0xec427484690c92 0xecc22487cb1f12)) (q (w 0x3ac70a85970062 0x2b42725c4e90762 0x3ade57f8f310f4a 0x181475b8b8f18bd) (w 0x392c071803b023e 0x11a424f8f4f0892 0x165c1d9858f0016 0xec423380eb1c2a))) (q (q (w 0x1b643c14e4b89d2 0x3e247b3878d007e 0x163c22480df0f96 0x392c2cb80310766) (w 0xec40758e150fee 0x2b4275bc2dd09d2 0x38c08f86050f22 0x163c2cb8e4b1d6e)) (q (w 0x3d3c1d980eb1c2a 0x119c0058469093e 0x3e22725c3b109d2 0x38542cb80310f96) (w 0xfe41d980eb0892 0x3ade1d884e91c96 0x2e7417583f11ef1 0x6cc302874b0f46))))) (q (q (q (w 0xec01c811f18be 0x163c2cb8e1d01c6 0x3ac16e84491c2a 0x2c24f8f4f0766) (w 0x192c1fc8467001a 0xec427484691c96 0x47e725872f1d6e 0x1d843818b5d06bd)) (q (w 0xe747a787f705ba 0x47c2c780df1362 0xec41d984e901d6 0xfc13f81ce8367) (w 0x6cc32785b50a2a 0xb741ce87cb01be 0x163c4d88f4f0fee 0xecc27480eb023e))) (q (q (w 0x31ec7c241b38762 0x2bfc1078fa513aa 0x1924233800d0892 0x8ac81341cf88d2) (w 0x16544d881cf1342 0x16840d980e30072 0x3ac08f858f0016 0xec41d984e908ce)) (w 0x39f 0x0 0x0 0x0)))))
set_option maxRecDepth 65536 in
private def delta0 : List (Nat × Nat) := [(3,224854557343762),(20,224855228514332),(27,222656339492894),(39,10404224894390134603803),(42,12215083159),(49,4611938249146934468633),(63,7969952814327376576658),(68,4685725226541284319257),(73,8707912661913830965434),(74,7084387493899240202298),(80,3505133592628055687188),(100,27505866598602031528951835),(106,589330793994154389098380648603),(117,1062977620131143877),(123,9445602264933326889115),(125,9445881516151193452734),(130,9445602264932790018197),(138,1270064574820999191),(139,572013784035188821),(143,9298221990770214920389),(144,4381527892462799515929387417632904),(146,7527140881267734954138),(147,9371810785588482990238),(155,1144037462735388731),(185,76775939702581303783628841),(217,628948502065701954620208226491),(218,8781713157804248031390),(223,3542202753600092225566),(231,628948502250182907806191673541),(235,101716705083529),(248,737844302162181460226912567322),(257,4686017986905946644521),(262,1053946229137195179),(265,1342104578082299938),(268,562984042241605677),(310,53332622712861),(320,71333744647255119222907044),(331,131954281685163),(341,118779101842672837326028818),(363,252231819058339862),(366,1062977619862528191),(368,626469599635503999223128817820),(370,824258248618221716),(385,292763116193030185),(391,3578961118363514118169),(397,846777347407683748),(418,9298194910891219968094),(422,51683154108442),(426,37781736065328029788094490),(429,1080992568865448047),(430,8707723493685574607012),(433,76775423657683429792661617),(444,139102516650165),(451,8389042221),(452,69825498406943),(453,22971952030670855738851356),(468,139101912703165),(472,8707912667962621468869),(473,14228742341),(475,62129588461606),(480,3578961116714783645727),(486,1765453939111059511),(487,72846082666532455566549145),(504,128655746875517),(508,9187564044324886380741),(510,1144019871287689398),(511,131957302050973),(512,77077323035183657678020761),(520,752701396206807393104721936416),(521,869299743591006356),(524,824258248953856148),(528,869294245764432020),(545,72846562295390820097409222),(550,92367097372725),(552,46734747738185),(561,128654941069364),(562,954873085387014293),(568,495452590436900931),(577,69827377897575),(581,101553901350688712183808008),(585,129758144315567),(589,8486340043501166444638),(592,7822239212209657339963),(614,140202699612334),(622,12885925941),(624,130305752391836),(627,9445818464106941358256),(633,116558434312338),(637,314470623812604961912840142878),(641,123159329726664),(642,71938096881094993976311974),(645,1058468521871622306),(652,29319919442336925872390174),(659,53881774465043),(676,14757800629119163580434),(728,138553499271380),(741,1071986469458387117),(749,139653010940122),(751,596758433086051435240213528740),(752,1139547610761879745),(762,1917053),(764,5192893617573520432040601749684385),(767,7859231815839407055012),(778,58829979541554),(779,58829375422499),(781,490946789235949621),(800,986399931576574125),(810,90069069184355891866329122),(814,586854611093760847591421329563),(824,68727060914236),(829,38388006958741289752182814),(830,65289410679062857581273236),(834,8389533773),(835,68727060521005),(842,139104127639708),(846,8855504637147750006965),(874,132507192058014),(877,7822239234750920949799),(879,1062978720179380399),(882,112161730027669),(883,7181082669),(889,34156176159148650839605280),(892,14698586236),(908,633898146491870578942523408544),(931,1121524412468011156),(940,8389140525),(957,1144028117624897718),(960,12148048029),(984,213859441066002),(985,1751936542488027170),(986,216058464321554),(987,69826371084367),(988,218257487577106),(989,220456510832658),(990,222655534088210),(991,220457182003228),(992,224855362748446),(995,3252489),(996,213310356422684),(997,1062978718233223341),(998,217708402933788),(999,220457316237342),(1000,222656205258780),(1001,117570176023058208151322642),(1002,213860246470686),(1003,9408897943914786971846),(1004,217708537167902),(1005,3186967),(1006,3186987),(1007,72844901930781155104465056),(1009,3219733),(1010,3252501),(1012,3219755),(1014,3252503),(1015,3186971),(1016,3219739),(1019,128106796474565),(1020,3800308534800416170025),(1021,23576414872910430543773720),(1022,3318049),(1024,22971509232241996432949276),(1026,481941791085076530),(1027,3252519),(1029,3219787),(1030,3219821),(1032,17614096474918247351157474233877225490),(1035,1765463285496799278),(1038,3318091),(1039,1139516821147672730),(1044,37479504601416623416770588),(1046,23576414949485369715179550),(1048,59380540481577),(1050,3219781),(1051,3252549),(1053,3187015),(1055,3252551),(1057,2711877),(1058,463906499706937385),(1060,3578961117264002490393),(1065,130857655943341),(1066,9482765974551113826368),(1067,1058466322244468931),(1069,4169256927623446454313),(1073,3187055),(1074,292766965087772713),(1076,77380144857966262831554733),(1077,828761848514101396),(1078,959367887847751827),(1079,1071985918897512661),(1103,76775645036649803769348264),(1152,752701700098635905929279029288),(1190,869297544567750809),(1212,102266796671027),(1214,9150449851756031451193),(1215,864791196093849657),(1216,7084396501100978446393),(1217,616558220159672806966648078482),(1218,972894630655205529),(1219,1071986469458452675),(1220,215509513912350),(1221,2877989338365145890834),(1222,31132717844420014532444178),(1223,68726725025845),(1224,68727060570165),(1225,69826370822199),(1226,869299194237984922),(1227,53881573171235),(1228,11073847394),(1229,3136257270044453732370),(1230,2804202360970796040210),(1231,210472778704296257388619669522),(1232,1062978719374139562),(1233,139103993340097),(1234,5503361059),(1235,167680623869980),(1236,216059135492124),(1237,2878034374362090684444),(1238,1067465274222354596),(1239,1071985916615409820),(1240,16980336812),(1241,64080005239605309669081234),(1242,1148557009241342140),(1243,3800308533151081578537),(1244,9999917138),(1245,8264952076524132671509),(1246,60480320782378),(1247,1076469725167837367),(1248,68726859587658),(1249,5704851492),(1250,62129789820970),(1251,1071985917487964323),(1252,1121502422638174372),(1253,26374594578),(1254,53882177364018),(1255,112163139592373),(1256,7248601124),(1257,53881774612516),(1259,247727119315271700),(1260,815246651786821780),(1261,1153060608667033781),(1262,1148557009039663285),(1263,58830784970802),(1264,6912770084),(1265,495452590436900937),(1266,69826572509246),(1267,1153060609002741948),(1268,77380144655277889508679840),(1269,69825498669118),(1270,1148524020402397338),(1271,2064618),(1272,8389140539),(1273,77380661380311126722076848),(1274,1139515171880214682),(1275,77380144655278989221634208),(1276,9298240007917838893258),(1277,423388398255300637),(1278,8523472958),(1279,9371950397727291392174),(1280,139104396091548),(1281,8523489359),(1282,113262516822174),(1283,1148521271623344282),(1284,69826572509222),(1285,6912786470),(1286,7382818886),(1287,69826572509254),(1288,77380587593332631719747760),(1289,572019281593229374),(1290,69825901346895),(1291,508960089911664648),(1292,1024113),(1293,999919527357014163),(1294,508960090515644448),(1295,869297544769216676),(1296,77380144655278989020307616),(1297,8855473085561541992550),(1298,68727060570171),(1299,69825297129527),(1300,69826370871351),(1301,16040058974),(1302,9445818463007429755055),(1303,76473450290568017609162921),(1304,1153060609002537121),(1305,1139516820946329748),(1306,77380144799411770624311449),(1307,68010047216050380687458440),(1308,77380661380308926490812592),(1309,139102919336125),(1310,1153060608667246785),(1311,139104396091611),(1312,139104395944129),(1313,14228693186),(1314,130307833209004),(1315,139102516682941),(1316,139104395894977),(1317,69825901322319),(1318,33854018603831621241389086),(1319,59380205264969),(1320,8389533803),(1321,4464494904794943995929),(1322,8389140533),(1323,1024107),(1324,46734747541529),(1325,62129588314185),(1326,15905644580),(1327,544971292999589924),(1328,977398229745705124),(1329,265743167897444377),(1330,572015983460884535),(1331,817073675336435017756311044138),(1332,279253966913970198),(1333,508967238280945737),(1334,29319329160039565072105505),(1335,7584178244),(1336,4685765759488022167590),(1337,53881573171255),(1338,8389484604),(1339,101167217803285),(1340,7181344845),(1341,3136320333084090449948),(1342,53881573171219),(1343,2398342472750273544214),(1344,59380205199433),(1345,959370086870974617),(1346,77378373745326066475860128),(1347,69826169856038),(1348,292766415130648598),(1349,69826169856070),(1350,7248633892),(1351,1148557009375559868),(1352,572010485097439291),(1353,70730351788226115544768659),(1354,69826572542046),(1355,58829576937508),(1356,131404995027042),(1357,8892393620597372223599),(1358,5704925257),(1359,53332622712857),(1360,252230719546662932),(1361,9298194940031231033412),(1362,270246767524913172),(1363,1548413),(1364,53881573138485),(1365,292768064599400474),(1366,60480052191267),(1367,270246767524986921),(1368,62128917299273),(1369,495452590436704297),(1370,60480052191273),(1371,3136198723250170396697),(1372,69826572509278),(1373,15905603652),(1374,59380540547113),(1375,28714792440736857998065692),(1376,614082641869839596455638401188),(1377,959370086870974611),(1378,140754468438125),(1379,292766964819337252),(1380,62129588461638),(1381,8389091381),(1382,1941629),(1383,9445602264932790042749),(1384,16913006778),(1385,69825297080375),(1386,69826169856094),(1387,9445818463005818880111),(1388,7584178212),(1389,69826370871355),(1390,6107603017),(1391,77078356066365883366899872),(1392,16040058942),(1393,6912884786),(1394,53331683188761),(1395,508960089106292761),(1396,12818833518),(1397,46734613487686),(1398,508960089911664710),(1399,58337681405927365620793497),(1400,129758144053359),(1401,68725987065885),(1402,382836208453361689),(1403,508966136890007593),(1404,62128984006692),(1405,270248416993779748),(1406,53881573171253),(1407,15705358435),(1408,2089080),(1409,77380144857966264643616941),(1410,77380661380308926557708457),(1411,2398342472750273544230),(1412,292766415130648614),(1413,59380540809289),(1414,1067476271016558792),(1415,8633941019887496151101),(1416,7822248249101095469202),(1417,16980385964),(1418,16980287660),(1419,1144019870952112222),(1420,864791192536989755),(1421,571990141984759834),(1422,1071985916682657962),(1423,7382818854),(1424,72846562326919315621159088),(1425,12684599404),(1426,455613017697830243396192403493),(1427,94015828377707),(1428,557140121141952939102823506070),(1429,123156108107928),(1430,138552693104724),(1431,1058450378654703779),(1432,69826371133531),(1433,7527127368819182772372),(1434,60755311598650549368701076),(1435,12080996517),(1436,1153058407294771353),(1437,1139547610761666747),(1438,104466155388989),(1439,1058450378654703791),(1440,633898146602654643770208157857),(1441,7248453700),(1442,8389042205),(1443,69825498374175),(1444,499930348655099951),(1445,14027071585),(1446,140201960456276),(1447,1067481766225600674),(1448,8781713157804315213980),(1449,1139539911093215405),(1450,1153060608599883932),(1451,1153060608600187068),(1452,132507057873052),(1453,1058458075168858268),(1455,132507192090782),(1456,122608164495519),(1457,70125667467947571359850649),(1458,76775644937549720843518036),(1459,9445818463007429746864),(1460,9445818460807802511536),(1461,1080992565643739190),(1462,1153060609002922172),(1463,77380587593311189900656816),(1464,9335137974922652352688),(1465,13423386818),(1466,69826572542014),(1467,65289410679062857581273238),(1468,9298167936027264000180),(1469,3578961118364252413977),(1470,8633891473697612832933),(1471,58829979689010),(1472,1071986469458288813),(1473,986401580642582683),(1474,614076294640320205283031974036),(1475,819747501359243321),(1476,2066283061725517602838),(1477,122607761547410),(1478,65289853509024612403929224),(1479,1157557611157856458),(1480,1053968768857079918),(1481,623996741687014832859635843196),(1482,1135006073419030596),(1483,864793395251372126),(1484,16913350724),(1485,345768926677954450706649585095264098009256),(1486,1144052859521712196),(1487,4169450608248899780682),(1488,8855491099960185708638),(1489,9371810782839703068731),(1490,126458804101314),(1491,1085498367852232860),(1492,8892402629444485013660),(1493,1459212463790161989),(1494,1008928922883293336),(1495,4464440855001540362265),(1496,9297996782744386895935),(1497,819747501359702073),(1498,959372835851509917),(1499,72846562344929316084162736),(1500,34155733437280435375947804),(1501,279803768318201326599965736985),(1502,76473708635022402909904991),(1503,1071985916682657955),(1504,8560293671679284551816),(1505,8781713157803979694253),(1506,279255616248537126),(1507,139653010899039),(1508,35738087759913),(1509,100064081723451),(1510,8707921659766498492563),(1511,1148521271623344298),(1512,105561639862331),(1513,864790095776915513),(1514,1884259),(1515,216059739668514),(1516,15435710514),(1517,1053947873505157184),(1518,4169256928723025199151),(1519,126458065084500),(1520,1035944468165574706),(1521,5704925261),(1522,60480052076579),(1523,118479416087996446013849649),(1524,2039910),(1525,139653010899006),(1526,2251540603391880423469506143387666),(1527,486421748863377444),(1528,58830784667689),(1529,1153060608600137921),(1530,1153060608600088769),(1531,7181320242),(1532,25390246315180194898550802),(1533,29319255323512129057988617),(1534,9445818463005819003055),(1535,25389877335262724433813522),(1536,2039862),(1537,77380587467214248959885384),(1538,77380587624847382743548010),(1539,8744810636617775857818),(1540,38386272807148185243189276),(1541,314470321617935432520426569756),(1542,571989592027619350),(1543,3800308532601191546921),(1544,9445854489604351598745),(1545,1157564208428966090),(1546,3136212235698521317401),(1547,508967236401635369),(1548,27506124907062259125338139),(1549,572015983460802601),(1550,62129789821002),(1551,737844302235972945069583220773),(1552,14315105791298295660616),(1553,9445602264933595480097),(1554,53332622811209),(1555,77380144857964061660029022),(1556,31132717844412317951049746),(1557,130857723322443),(1558,53882177216562),(1559,65289853013548929068187689),(1560,69825297129531),(1561,37480832969676653955743772),(1562,37480832969676653485981724),(1563,6107603012),(1564,10805321822),(1565,218259165700130),(1566,7084360442062691590196),(1567,213860716535842),(1568,50033483751449),(1569,572019281995718711),(1570,1342104577746755623),(1571,3136320322089578283044),(1572,544967994061987881),(1573,572019282264154167),(1574,252230718942658568),(1575,252230718942634004),(1576,104466155413658),(1577,76169411041232688092774554),(1578,9371702663458331615285),(1579,59378191736873),(1580,126457663250629),(1581,60480320806954),(1582,62129789739085),(1583,76775645045663053291045066),(1584,2693476862731758125081),(1585,3136239257296285614109),(1586,382838407678042141),(1587,499930348118155300),(1588,869299194237984938),(1589,1071986469458256035),(1590,46734747705364),(1591,8855491103255029473344),(1592,8855473088856519991360),(1593,1917027),(1594,72846340934460285912662152),(1595,8523620431),(1596,314466089897888386106192527384),(1597,139101912670389),(1598,5704687635),(1599,6936804533563641110676),(1600,210473382687559193589367160860),(1601,136355146301539),(1602,25692551566076142780907540),(1603,562982392571437081),(1604,9371810782839703584831),(1605,8389091357),(1606,69826169856062),(1607,102266125508775),(1608,75264524574546076341141640),(1609,216059739791394),(1610,4685909879624168808473),(1611,8855491120847215517792),(1612,3136297798593279180830),(1613,8634085102639039438944),(1614,9372026982009962094644),(1615,8855473082259450224692),(1616,128654940856372),(1617,14647093138680357363778),(1618,1769961388371255333),(1619,698225386124081004004965048341),(1620,138554371817629),(1621,14757800599428658323474),(1622,71032657030107717078442184),(1623,16710942774),(1624,136903762026520),(1625,1765480879427534878),(1626,38386973783413639350566940),(1627,572025879736836155),(1628,8855473099851636269140),(1629,7969822188495894118536),(1630,106663500767381),(1631,75263602169766953224446100),(1632,959370087072440473),(1633,8389091373),(1634,4686035998008270086172),(1635,572025878663118907),(1636,68726389317673),(1637,1765480878152605755),(1638,508967237542584389),(1639,6510215199),(1640,213313645322299),(1641,69826572066863),(1642,1769969082939154453),(1643,1053968765165641822),(1644,240188780071633112192346587169),(1645,185272809914396),(1646,752701396169895883961522225160),(1647,128651384201310),(1648,62129789821008),(1649,1008928924963709084),(1650,7084410014100092207259),(1651,3136257265096450080786),(1652,69826572148783),(1653,1139543212849717450),(1654,62129588052009),(1655,554662426678488025538321612936),(1656,59379332751380),(1657,26106159122),(1658,14314907612571175788578),(1659,25692736060538478311809058),(1660,59380205002793),(1661,76170960720860016207396958),(1662,59929088639026),(1663,445903097857089556),(1664,382851051658977300),(1665,68725181661234),(1666,1071986469458370735),(1667,571987942693027887),(1668,292764765661839405),(1669,869295345141883030),(1670,62128917127200),(1671,74962293209729257149620421),(1672,34156139193597961244655663),(1673,69826572460111),(1674,292768064398032925),(1675,6107602964),(1676,1139516821349032106),(1677,12175256455500821782597),(1678,1024077),(1679,6936818014670608359506),(1680,85232627959588627222331413),(1681,571987942693027871),(1682,1751970081485447198),(1683,3136320334183736295454),(1684,9187564034978299257016),(1685,28714607950778122765615122),(1686,4685905389768638054430),(1687,1148547110146531482),(1688,9372022455321329320094),(1689,495452590437032015),(1690,1058450378587496602),(1691,3578961118364051087389),(1692,292768064398008357),(1693,2398355983549021437997),(1694,5704925251),(1695,1139513522209980564),(1696,101553901355202757373001760),(1697,292766964886396967),(1698,53881573122067),(1699,8523096095),(1700,9335029894578506596505),(1701,1085497268340744399),(1702,9445881505703953752254),(1703,314460346836166942910618894364),(1704,4899495972),(1705,3136275286093304504340),(1706,42208100647479886865194521586801508512),(1707,69825095778335),(1708,8389140509),(1709,292764765661798420),(1710,1121528812863496361),(1711,9187564039926101582008),(1712,3136275286093304504345),(1713,30789882634260),(1714,2089281330794276368109256260681746),(1715,2804202359321729925138),(1716,3800470662737129971748),(1717,10847144907794861588519),(1718,103366442524829),(1719,139100570427549),(1720,9187325324954648723604),(1721,9187325324954648723613),(1722,544968543952085028),(1723,981888085410529426),(1724,123156108132504),(1725,8486367067301645451320),(1726,1153060609002479789),(1727,1067456478129332397),(1728,77380587588830130597200053),(1729,1116992771199557683),(1730,102266259726501),(1731,76775423657688928559218746),(1732,64382716206256697879199880),(1733,34155032438498081972142108),(1734,6862652700270191370281),(1735,8486339977525703663657),(1736,292768064330965030),(1737,56630352207925),(1738,8043739782374401204373),(1739,68726054035529),(1740,1153060608666984621),(1741,139104395993275),(1742,15906349228),(1743,136901614280841),(1744,112162938249370),(1745,112162871140533),(1746,918837140670292132),(1747,1062978718233223331),(1748,16108044413),(1749,131405465313438),(1750,1139515171880214698),(1751,77380144857966264442167465),(1752,918840439205175444),(1753,23576045938032805247467550),(1754,8781713157805858996423),(1755,70126184012814281074090120),(1756,306275564543836180),(1757,65288783480752204265234568),(1758,572019281391706159),(1759,33852911673072115048087580),(1760,49515893021059882311932294552961187875),(1761,986391685037899923),(1762,490928097672495149),(1763,572019282264203323),(1764,62129655504975),(1765,69825901084719),(1766,69825901109295),(1767,69826572116015),(1768,15906349181),(1769,4665409825786960047547858786992264),(1770,572010485097439287),(1771,1747458785142210588),(1772,69825297129503),(1773,69825498456095),(1774,11216124833512066236456),(1775,59929893904416),(1776,338961285152716275955120182048623160598680),(1777,7248601156),(1778,959372836119945369),(1779,572019282331574351),(1780,8523669551),(1781,7248076835),(1782,1319597576605458498),(1783,76775645018611214795653245),(1784,7859218298442515480729),(1785,1071986469458370723),(1786,6936804533563036442692),(1787,6936804533557734703141),(1788,6936804533558607257673),(1789,94569476980901),(1790,9187564043775398912153),(1791,571992890495377446),(1792,815244452293714068),(1793,959366237774971033),(1794,69825901371471),(1795,9999917124),(1796,571989592027619366),(1797,959351393294139539),(1798,2039934),(1799,72845197051658138817970329),(1800,70125113957525223174865049),(1801,574473699432992604957456220296),(1802,9298167941526634266821),(1803,131956429430987),(1804,29621818869364653822484524),(1805,1080969472074711093),(1807,1080966173539803194),(1808,1135030265628426413),(1809,8191340768108593004690),(1810,12885925947),(1811,837768498012176421),(1812,1080992568865448030),(1813,75264524615078472987492548),(1814,14228709573),(1815,9187564039926839845057),(1816,1004412131129745566),(1817,70126220762172394527023240),(1818,57430913249700211296395362),(1819,130299040800841),(1820,864788446912536744),(1821,5192893617573557357036902855041192),(1822,1013423178809458849),(1823,571989591960371222),(1824,860274950338150547),(1825,77380144655277889710039200),(1826,1148531167630712990),(1827,140201558548671),(1828,11208081511),(1830,8707709976289488437291),(1831,77380144848943669944123561),(1832,74961665934849711573115017),(1833,123709756637356),(1834,88255385108873683681992741),(1835,58829375496247),(1836,72846562344937564031951017),(1837,8634112153374935605300),(1838,8080592741425252483229),(1839,7637866384454172639403),(1840,1139547610694770881),(1841,9445872505651323117724),(1842,1153060608600137909),(1843,860289794953273506),(1844,1148547663123792063),(1845,8707921659766498492578),(1846,572017632124346423),(1847,15101239468),(1848,112712022794402),(1849,9335174027362258346157),(1850,1139541563380416668),(1851,869298094323507353),(1852,1067454278904684692),(1853,8855256880340144021558),(1854,9372026958920352137279),(1855,1067456477927940244),(1856,9445872488607349317780),(1857,103915929772194),(1858,14698586284),(1859,9335137999664885350570),(1860,1085494517682479270),(1861,463901551501918253),(1862,31132976175410885589000222),(1863,32946032777861764011687964),(1864,38387527320874626991898654),(1865,105561236906025),(1866,105564391546937),(1867,139102516650171),(1868,139101912670395),(1869,112163139592379),(1870,65893504672012992762839186),(1871,4685765761687313858602),(1872,15905824828),(1873,1153060609002741941),(1874,69826572410959),(1875,846777897163497635),(1876,15704399981),(1877,126452360945775),(1878,131956831412335),(1879,1085497818096607445),(1880,1153060608667197621),(1881,864791192133902361),(1882,864791194214801465),(1884,846777897163399321),(1885,77380439852725414145786025),(1886,76473745636633229967982779),(1887,1067457577909444781),(1888,56826302738952798155849876),(1889,16107020395),(1890,131948576784420),(1891,1080961229026295973),(1892,4464440851153048338457),(1893,524942193923181557990164701330),(1894,105561505374267),(1895,71335294313373298058428578),(1896,633898146676441610717519790248),(1897,927847638929694894),(1898,869298094726373530),(1899,179775251775516),(1900,58337459986447837458366600),(1901,1148557009375371445),(1902,70125519893996081396629640),(1903,7527140877968797434009),(1904,8560212598639050645640),(1905,14630428755),(1906,14630428740),(1907,77380587494231998031388848),(1908,3948044631271469916204),(1909,72846303896839356083912840),(1910,72846562340426815028764842),(1911,8892402629446632841372),(1912,8892402629446632571036),(1913,130857656082637),(1914,1139522868595876012),(1915,1080992565509521460),(1916,1135039063197188164),(1917,3800308533151081603113),(1918,16108044356),(1919,7181205540),(1920,64080005230591513344573586),(1921,123709756580034),(1922,1135035757280239652),(1924,138554573111423),(1925,572015983461122110),(1926,1121499673456353444),(1927,1121499673456353443),(1928,2832537686050201964323873003097296572324872360),(1929,72846562344933714600403120),(1930,1053947878001582186),(1931,1121502422705283220),(1932,139653681234045),(1933,72846562344924367744917689),(1935,8634112153377687183428),(1936,1062978718233108643),(1938,869298094457921700),(1941,1053968770869780564),(1942,60480321019942),(1943,77077507286426321207722147),(1945,76776087713450685401202812),(1946,102265185853589),(1947,8855274894738653503546),(1948,9408924974309382127772),(1949,129758144225455),(1950,131956831412286),(1951,1144042956668829732),(1952,103366241058873),(1953,1144046262451945540),(1954,1116998269093740603),(1955,138554573144173),(1956,9408924974858399916207),(1957,140201558532283),(1958,623991299897468042646137585720),(1960,9297915686061095739445),(1961,9298023806544731504764),(1962,131957099831356),(1963,76473450493255290950525101),(1964,138554573144132),(1965,846777897163530409),(1966,1135006073419169829),(1967,1144019870951653501),(1968,846776247090618516),(1969,9298212981914779746415),(1970,131957100355709),(1972,873787398487720084),(1974,9298023806541174374463),(1975,7637816842660053696670),(1976,8634112159972004986942),(1977,918840439003709588),(1978,8486340043503917580344),(1979,1080966177231274111),(1981,986394981894971547),(1982,8670969634170376544442),(1983,918837140468826260),(1984,4464575970687882510377),(1985,75264524673640661775818925),(1987,16913400042),(1989,954868682508107835),(1990,1116994974249885816),(1991,9408924974860211888323),(1992,138554573144189),(1993,17114677347),(1994,1053970421413126212),(1995,138554170458180),(1996,5152326321881675633140641840980141),(1997,1148547663123570861),(1998,864790092890742843),(1999,1148550411970240682),(2000,986394983572717723),(2001,71335294313361752313847966),(2002,1144037463138140328),(2003,9408924974860211806381),(2004,1058466322579832990),(2005,8080547705979137245346),(2006,66196215769284165007417492),(2007,918840439607877802),(2008,2064444),(2009,2064573),(2010,138554572751028),(2011,579420018833505913784975048760),(2012,9372026984762097385631),(2013,304928894237698004548296326711805285138568),(2015,9408902456310104449197),(2016,633893007081312119729128022171),(2017,9408902456310238666908),(2018,12483272757),(2019,62129789599789),(2020,41210124826677110246101892497390469272),(2021,102263104741439),(2022,71335294196275858717909156),(2023,105565599555694),(2024,869298094323605668),(2025,8486367067297953923135),(2026,1053968768857079935),(2027,918840439003750564),(2028,77380439803184168775884975),(2029,128658296528990),(2030,7379562422875380580415),(2031,7084360442063765332020),(2032,1080969476168458352),(2033,105565599989885),(2034,572019281995767867),(2035,75263454537274165730443410),(2036,38387195153366215794343964),(2037,76775275912596254239293566),(2039,572019281995685929),(2040,9187528007831352942740),(2041,977384485380456601),(2042,959372836052836505),(2044,1058450378587398298),(2045,8486367065098930667583),(2046,481941790480850997),(2047,6715371509697263091765),(2048,572019282264465481),(2049,74962034712087604405026876),(2050,8633941017688607113279),(2051,4464494904795078238233),(2052,139653682085982),(2053,15704498285),(2054,71938207566063035659657379),(2055,855787295844196525),(2056,855787295844212909),(2057,855787295844212911),(2059,71938096854073946102120617),(2060,954862088324022309),(2061,628946082590519506663264542783),(2062,123710025195694),(2063,524942193923181557990433161362),(2065,855786745148760218),(2066,1004423127118627003)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready0 : fits4 (runProg 6 (evenMask 217) (s2440891,get4 s2440891 0) prog0).1 delta0 = true := by rfl
set_option maxRecDepth 65536 in
private def bank0 : Store4 := carry4 6 s2440891 delta0
set_option maxRecDepth 65536 in
private def prog1 : Prog := (q (q (q (q (q (q (q (q (q (w 0xec0e78c5f1df9 0x2c22481b301c6 0x3ac08f858f0b42 0xec41d984e908ce) (w 0x1e0c3518b908367 0x3e3c3c386490e6e 0x26d20e7c46908ce 0x3bf44c389a10456)) (q (w 0xb7422481b3039e 0x119c075811f1362 0x26c20d9c3b109d2 0x73e0d9811f1ce6) (w 0x38c01d8c5f1735 0x16542d0800b039e 0x192c1fc83b30b1e 0xec4274846908ce))) (q (q (w 0x1cbc08f81b301d6 0x1f2c7c8411f8366 0x38544a085970062 0x3ac1d984690c7a) (w 0x25b20d9c4e9023e 0x25520e7cb951e2a 0x10bc09a85f1172a 0x1b4c28a85170e2a)) (q (w 0x3a6c1478281007e 0x2dcc006818d039e 0x1124687863d0c7e 0xb74742855f1666) (w 0x47c27487f70b22 0x6cc075858f01be 0x3ac3e58f5881d7 0x19040d98e850892)))) (q (q (q (w 0x3ae16e81b31d0a 0x261a0c6c4491731 0x24c0c681b38c62 0x3e52075c11f01d6) (w 0x11241d984690f96 0x166c4d8811f09d2 0x6cc77e418d81d6 0x18f40c680930892)) (q (w 0x3ac2cd84e908d2 0x37c2c74093823e 0x1cc404940eb807e 0xcbc4354093823e) (w 0x6ce11a83b8831b 0x238446383111df5 0x25944558977121a 0x83e52a896c839f))) (q (q (w 0x83c6468a5512c9 0x83e7b887691cb6 0x26ca140c8690061 0xbc71042dd8f02) (w 0xfe66288e848763 0x24ea24fc6c30fa9 0x18c63b385b58d6e 0x1d5c2f5821119b1)) (q (w 0x164c72946419d0a 0x1c5679d8b3e8e07 0x3b7a3a5c6cf1a09 0x137c2dc47f7865a) (w 0x163c74287030212 0x261e0708c5106c2 0x1c82295c52b0e41 0xe4475f49d58dae))))) (q (q (q (q (w 0x2dce1ad876896bb 0x1d9c73e86ad1ff5 0x197c1b24b958ed6 0x2e6e74d8ed49733) (w 0x317e185831510e5 0x3a66cc0fd0b1d 0x15ac4c24d05811e 0x343e58c8d86930b)) (q (w 0x361e479899311b9 0x23f270ecfdf1161 0x21c2710c8e915b6 0x3c52725c3110626) (w 0x12e44de4e5394ae 0x1fa44058437188a 0x39ce40b86230cee 0xf243738cf909fa))) (q (q (w 0x2a1c5458f5d0692 0x22ac1a28f63118e 0x25944b68f6d121a 0x2bfc2be820f1ca6) (w 0xd161ee835e841f 0x14dc73ec8690e05 0x5cc4164eb78f4a 0x3bee64684fd023a)) (q (w 0x10dc783c83508b1 0x1d9c3158769102e 0x66477d8a8a9e3b 0x231c3b38b1f032e) (w 0x25944b688ab1ec6 0x83e10784070bea 0x5cc67c817d1ce5 0x5ce373824d09fa)))) (q (q (q (w 0x20240348d630341 0xdc1e38a790f92 0x5cc44b889b0faa 0x93408e84fd0dce) (w 0x196c33c8c4482e7 0xaac00184b90cae 0x202c649872d0557 0x2f941e18a790fd2)) (q (w 0x22cc45b88171836 0x2bfc2be81731122 0x1d9c54584fd17a6 0x2a1c646824d0d6e) (w 0x2aa20b9c20f0b36 0x20bc6b183db1926 0xdc4c48c6500d2 0x323408e824d157e))) (q (q (w 0x13f454386e714f2 0x29040b9465b9516 0xa746314173841e 0x254a55fc9ab1932) (w 0x2afc2e18e738b2a 0x1d9c3b4811d0792 0x17147394efb920a 0x2afe35e86bf157e)) (q (w 0x302c034837f0581 0x1af455f876b0796 0xc2c0be89051df6 0x24a452088bf1146) (w 0x33e433c86770b36 0x2bfc0b988a3117e 0x324c6a24173841e 0x13f408e88171852)))))) (q (q (q (q (q (w 0x18ac31687670ed2 0x188c2278d6917ca 0x1032160c17d0616 0x1f543e88d4706fe) (w 0x3714346885910be 0x3a2c14f8d64957f 0x1f5442c868d0046 0xf2c55f4c0b8616)) (q (w 0x35a416086c11816 0x188c2278cf909b2 0xafa55fc17d0616 0x1f440348c4f0f66) (w 0xc2c346885910be 0x1ecc10889b08f67 0x166c26c892b089e 0x229467c817d0c46))) (q (q (w 0x83c3a881731182 0x28d20b9caff0dde 0x1ece3d2820f82a6 0xaae40587e90555) (w 0xd3c614843d1379 0x10fc23948598552 0x7bc62d443f89fa 0x1cb2155c2ab004e)) (q (w 0x20fc1ed843f10b2 0x65c01b87d9105e 0x216608e84fd0332 0x2b6c21f82ab0e59) (w 0x1f6442c87e9107e 0x6640cb86b7102e 0x323408e84fd032a 0x12042be8a871516)))) (q (q (q (w 0xaae56a82ad15fe 0x1cb242cca571155 0x20fc0d0843f02ca 0x47401b87d91012) (w 0x323453284fd0792 0x217e35b8b1f1516 0x1d9c42c8a41112e 0x194424086b70556)) (q (w 0x346a0b9c17315fe 0x8a416e42ab89f2 0x27d407089b10b36 0x3fec7e9839b1b5a) (w 0x17c216eca410776 0x5cc49c4859827a 0xb6408d8c9882e7 0x115c344861e85b3))) (q (q (w 0x654239862e9817 0xa8c16c4c29800a 0x326216cc9b70332 0x212400b4c4f8b8a) (w 0x87c11287c7038e 0x313c3ec883102f6 0x170c3b283c917ca 0x20c262dc3110b8a)) (q (w 0x5cc49d4d699b8a 0x39ce6ac8d4e82e7 0x2bcc6628e8f0ead 0x8a46fd4efb8ea6) (w 0x149409e85ec9e47 0x2aec08f45ed9352 0x351c2f7411f8892 0x214642889890a4a))))) (q (q (q (q (w 0x1c0a793c0291352 0x3ade75b8f298d26 0x39f2798c83f1851 0x1a8c52a88fd0f4a) (w 0x3474311866d1e3a 0x120445b901919f2 0x39f66f485370c0e 0x47431584fd037d)) (q (w 0x3d3e3038de90eca 0x30a461f8d450f71 0x1f243e6844f107a 0x5f45a286231352) (w 0x35163038c0b1992 0x3d3c4fe84811172 0x39f673e857d0bca 0x2afc3518eb71219))) (q (q (w 0x39f446389310582 0xb0630386530dde 0x1cb43e980470aa1 0xdc441e8c29187e) (w 0x356420689a90f92 0x23fc66486070902 0x3a4c75b8cc905b2 0x1a8c0df8d471d6e)) (q (w 0x15f47a7876913fa 0x248c68e8de90bca 0x62c37282ca85b3 0xd7c597836103fe) (w 0x1b961dd8f6d1b46 0x1f4e0cb86c3163d 0xb0415682d91281 0x26a2160c65102e6)))) (q (q (q (w 0x17144c482d99ab2 0x3cc43ec4c298b86 0x181c2e185c5189e 0x39f624089370fa6) (w 0x3cc2f84e939992 0x26a442685250eae 0x170c2e289890faa 0x120474989271e63)) (q (w 0x25046648d1d0fa6 0x14942f84e938dde 0x1942079c84d01e6 0x103a160c2c11d26) (w 0x206c4c482790226 0x3d3c3e889a913fa 0x37a468e8d590eb2 0xb06160889c8227))) (q (q (w 0xfc1dd814b159d 0x1c1c36686cf0ed2 0x2b3e3d28eb70d46 0x1da4121824d0381) (w 0xb0449c424398ce 0x3a4e5a989b08583 0x3d9e1dd83c311da 0x39f27b5ca411205)) (q (w 0x316c7b34e7d8b2a 0x154262dc8311b8a 0x150c3e1801700ba 0x170c2e28d650faa) (w 0x71c2278c5b1ed6 0x20c40bd821f13c2 0x120473e8023004e 0x103a10fc7d30b2a))))))) (q (q (q (q (q (q (w 0x18ac31787650376 0x274409e8459086e 0x20d434689a91bc6 0x181c2e18989101a) (w 0x378a21bc5c50fa6 0x4fc6ef85f109aa 0xf0c74988e8906b 0x290447e4c5b8776)) (q (w 0x87e10f89229acb 0x39f61888a4111fd 0x9e468a421f843e 0x26243ea89a9102a) (w 0x32127bcc7690d86 0x94000883500d6 0x26243f18f79189e 0x22727c2c5c50b86))) (q (q (w 0x2f8c4d4421f843e 0x5c3e187c5187e 0x34541878175038a 0x1da41358c67049e) (w 0x3f4a0e2c5c51d22 0xd92135c3bb1d26 0xe746a587151706 0xc3e34789b103fe)) (q (w 0x714748817b18cd 0x194c203826b15b6 0x290448241c58b8a 0x39f418788ef038a) (w 0x87c451892912a6 0x120437782c10b2a 0x39ca0e2c1730ca2 0x2afc463421f9a3a)))) (q (q (q (w 0x1dac10f82c18dca 0x1f4c3038653142a 0x164c3778abf880e 0x33241608d6898cf) (w 0x164c32986ef18ce 0x3a633c4070c0e 0x7fc0708d159342 0x2d640188c6b18a2)) (q (w 0xf2c4c489a901d2 0x28543b586a30776 0x23a468e8cc90ece 0x1f4c2c98c671262) (w 0x3645ad4c679862 0x39f61b08e7386be 0x3adc47f4e939b46 0x3ada7c4c7670d46))) (q (q (w 0x319c7c44f8f9456 0x319e0b98651038a 0x1dac55f8cc90581 0xb0620386070ca6) (w 0x2afe4e78e731329 0x3e22140cb590501 0x5cc3288c670622 0x94c3334c67838a)) (q (w 0x13042998f110e42 0xb04351802f0d22 0x101c3d486ef0ece 0x1f5442685ec8583) (w 0x28543b583cb1312 0x24c449387591a3a 0x120437787d30582 0x319c0e281730ca2))))) (q (q (q (q (w 0x34746a28efa8583 0x1d9c360890d1206 0x39ce6458c088bdb 0x22f455f8f1191da) (w 0x34746648d451df6 0x5cc4a0876b0776 0xb042f687670d82 0x194424081c518ce)) (q (w 0xb040168eee8583 0x7143b386a302e6 0x17b674d8b3e8583 0x351650a8c090ed5) (w 0x33243e98a151e4d 0x249c777cd1d15e6 0x120437782c11262 0xb0663381c50ca2))) (q (q (w 0x1b0c3ac821f0ed5 0x225a633c7670d82 0x3c9a633cc671f1e 0x1d4c6f48a150d16) (w 0x319c4508af31a3a 0x120437782c11156 0xb060e281730ca2 0x5c64c8175038d)) (q (w 0x17ac54f82110812 0x1f543e183111362 0x39f45a98ef498cf 0xf2c6338f669933) (w 0x319e3b58a150902 0x149422b84d70c3d 0x17a46a387d5109a 0x1bbc7b58ef58bd6)))) (q (q (q (w 0x319a7b3ca150c0e 0x3d9a633c7670d86 0x120463387670d86 0x1dac1dd8c9898cf) (w 0xd927b3cc3111d2 0x3d9c6b24f6b8b1a 0x30d2633c59f18ce 0xaec18189e106fe)) (q (w 0xc0e3038cf90622 0x3bd261ac59518cd 0x181c3b38a150d86 0x165461a889b1142) (w 0x194416084810dde 0x39f2160c1c502e6 0x23bc3b583bb154e 0x9447934c359862))) (q (q (w 0x31dc3448c678d16 0x2bcc3a987670ed6 0x30d44828acf12a6 0x2b3e4b284810dde) (w 0x1d9c3b58c7718cd 0x164c4a98af30ea6 0x1bbc4b28acf099e 0x32644774acf8902)) (q (w 0x1dac1dd82dd026e 0xb04567859f0b2a 0x7160b98651038a 0x3a14160c1ff0cc9) (w 0x5cc0e287690d46 0x27840be88bc959f 0x332468e8f1d1852 0x1d9473e8da31282)))))) (q (q (q (q (q (w 0x152c2408acf0776 0x19440b981c50b22 0x23b2567c7d30c0e 0x30d668e89f11852) (w 0x256c4468835086d 0x261418887d3186a 0x10de2a586530902 0x4dc7998a551161)) (q (w 0x10de1888d69086e 0x2b3c21b87651f9d 0x5cc0e285910dde 0x3cc221bc0930ca2) (w 0x24344818cc91a3a 0x164424086ef086e 0x10de3e98651038a 0x26243ea80f31351))) (q (q (w 0x34743ab89370b8a 0x8444a089fd0902 0xf6a079c7d31d0a 0x47401b882f1ce6) (w 0x25046648d1d09fa 0x3cc3b2862b1566 0x1bbc3e98437080e 0x181c32881c50b22)) (q (w 0x1d646f48c2881e7 0x3cc44e43db9a3a 0x10de3498e8481e7 0x24e40b981c501e6) (w 0x2cf2079c1c50b32 0x20be742875703fe 0x30c44768a9f10ed 0x2b3c73988e4959f)))) (q (q (q (w 0x1b947498d1d1992 0x261450a876b0776 0x347466482d88dcb 0x356c424806c85b3) (w 0x1a341b4802304e2 0xc0c26c829f1cfa 0x231c7ae8cf913c2 0x203416c895b11ee)) (q (w 0x194c1e589890fc6 0x8e3b583bb0c0e 0x2d1468e83871e4d 0x8c48188b3121a) (w 0x2f4c3b386c10d86 0x152c24086e5026e 0x1b65a289aa8047 0x21c44c28a551121))) (q (q (w 0x22ac4508897153e 0x61c68a40238046 0x17fc018886d0452 0x302446b80e90632) (w 0xeec55f88ed15a6 0x28545798f2684e3 0x33241388cc91a3a 0x9c63b58a151a3a)) (q (w 0x2ec418c8c391aa9 0xeec55f827112b6 0x12044e787d30ed6 0x39f2138c0930046) (w 0xc0e47682d99d36 0x71a2ffc59905b1 0x3bbc79946e5802e 0x1dac1dd83030bfe))))) (q (q (q (q (w 0x1bbc2cc80230902 0x24c2c88271026e 0x5cc0e2859901e6 0x3a12011c6ef0ca2) (w 0x37a450a8f270422 0x22842408af31a3a 0x3cc2c880231156 0x8e3778651038a)) (q (w 0xeec7498cc511dd 0x25944a98af30ed6 0x1dac1dd882e84e3 0x9c409b88ef0607) (w 0x16642c8802312ca 0x10dc0798173038a 0x7142cd8173038a 0x26a407485b88047))) (q (q (w 0x3a4c57486c31312 0x5ce6d38fa081e7 0xf7c0e2c3e1007d 0x17fe6a5803e84e3) (w 0x20be4c48c8b1351 0x17a2011c023127d 0x295448548498a4a 0x26a4361885090db)) (q (w 0x214650a87670052 0x3eaa4f0c6750cb1 0x62411d4abf9342 0x2b3e1cb828d03fe) (w 0x60c0074b3d8e06 0x30d611d8bb19b86 0x135c2474c67954e 0x1f0c3e48c99802a)))) (q (q (q (w 0x30fc5a18c6314a6 0x5dc2a783690e56 0x274c22a8c35060e 0x247c498890d118e) (w 0x345663382110372 0x345261ace9b1869 0x392268ac1ff1342 0x60c635816f0d46)) (q (w 0x268461a8d149aab 0x181c2c981ff051a 0x8c3248b3d0e06 0x7fc4d08c66986b) (w 0x30d43818965051a 0x39740184c358046 0x3456260866898cf 0x286c0074d5b98ce))) (q (q (w 0x3bc26b2c4c11437 0x1d2c0754d69805a 0xd92724c4c91a96 0x16e272ec0d90212) (w 0xfa68ace5d1a2a 0x3c720c9871c82 0x41c06c858f098e 0x39746b285b89cbb)) (q (w 0x392468a8207040a 0x22fa61acc350b76 0x3fa268ac2b90596 0x397668e8d65968a) (w 0xfbc03981b71f91 0x1c845fe8b5f1c82 0x8d426387a90a72 0x261c6e1858f0722)))))))) (q (q (q (q (q (q (q (w 0xbc724800f01c2 0x3a14567828d03fe 0x3a140ff8d550b76 0xda45d885de80e7) (w 0xbc52a8757120a 0x2b3c0398965117e 0x30d42c88e8503fe 0x16ec72480230c92)) (q (w 0x177e2608da680e7 0x259448f8b0b1261 0x1a4c7428acd1763 0x8c32480730cda) (w 0x6fc7a789fc80e7 0x3e2c4744c359bd2 0x1e940a589e89aab 0x23bc4f889049b4f))) (q (q (w 0x42c6d38c351ddf 0x4640df4c35807e 0x1d9428086c306b2 0x33dc0ae815f163e) (w 0x11544e9854f0e56 0x247c49888f70c0e 0x352c61a4ef192ca 0xa34553823b03f2)) (q (w 0x17941568ef10312 0x6e432480730422 0x214a61ac57d0046 0x54c2194f1d8992) (w 0x2d7c7894f27866e 0x6fa300c14b0c02 0x101408589391bd2 0x75419089fd1f9a)))) (q (q (q (w 0x179421784330776 0x3f8c3d2875706d2 0x3f8c1468601051a 0x542474f318afa) (w 0x1a340338c989e67 0x2d0c42e87c30aae 0x150c2a087b9187e 0x11544e9854f02ee)) (q (w 0x247c49888c70c0e 0x30d4798885d92ca 0x8c32481b90dde 0x30d610880730ca6) (w 0x32660c181fd0475 0x3d3e5538f31801e 0x3bba61acc350761 0x11ac7e086a3141a))) (q (q (w 0x111c5c7858f174e 0x2a9c7a784c91efa 0x1644146802b0126 0x2e3e0c48aa71586) (w 0x35964588d6511dd 0x3d3e4768acb1179 0x2b2c1bd8fe9117d 0x3d3c2e185c51aca)) (q (w 0xdee3ab87530d12 0x16441088023171e 0x2e3e2dd8073186a 0x13242238a99174d) (w 0x2e3e5c789409533 0x30d63d2860113d1 0x6d26b2c7a513d1 0x3d47474f678d9e))))) (q (q (q (q (w 0xf6e22a83db0aae 0x6143c081851e01 0x1d5c0118369001e 0x3b3e0068ece9f13) (w 0x41c3c081d5058d 0x2f34260803103ab 0x3b3c7c4875706d2 0x2f360118073171e)) (q (w 0x3d9e6a58f67007d 0x1d5c3a9822506f5 0x1cc5c78bcd0e06 0x15f42f28ef086f7) (w 0x259430389d30446 0x32aa5e6c931123e 0xd641a887cf01de 0x57c58f87650d86))) (q (q (w 0x1cac2a18cf702ba 0x170c2e2854f1957 0x23dc2be8bcd12b6 0x274c5d8822308aa) (w 0x24c448f89650c0e 0x2f34156885c979b 0x181c4e98bb10446 0xdec4b2891f1262)) (q (w 0x19240dc86ef1d0a 0x2e3c03986530046 0x3a143a98bb080e7 0x1a4c33680230c92) (w 0xbb4089407380e6 0x16407a82cd1d1e 0x24ac34484550aae 0x1d4c3ab895f1232)))) (q (q (q (w 0x155a089c2ad14ae 0x23044e984550572 0x295c3ab89191256 0xdee0c48f008573) (w 0x9340ae8bd7102d 0xcac22a8df4971f 0x2a9c1f889191256 0x295c4954bcd94ae)) (q (w 0x13f45eb8cca9beb 0x2a1c5458c8d02ba 0x24c447b89d308aa 0x3bc64b2896d123e) (w 0xda44e981710225 0x15f452b87571232 0x2552089c5e50692 0xf6c3ab4f8994ae))) (q (q (w 0x295c3a9895f1232 0xd2415681131f12 0x44e15c8df51816 0x32344e98455171d) (w 0x247c4988a871516 0x1bbc089896512da 0x2bfc01186490372 0x5c45e6411380e6)) (q (w 0x37d457f891913a6 0x3bc457f82b914ae 0x2bfc01186490226 0x46c050411380e6) (w 0x221c68e89fd1ef2 0x295c4af9005120e 0x3f5c02c807b05da 0x62418d8f7f1b4a)))))) (q (q (q (q (q (w 0xbc10881b9072e 0x170c2e2806c8143 0x34746f485911f12 0x284108895f1182) (w 0x1b67428a570dde 0x3e242e185c5105d 0x23c468e8de90b22 0x295c4788cc312be)) (q (w 0xe5c7ad406d80da 0x1cc03680228143 0x854310406d8226 0x6841e88c450cf2) (w 0x202c4038a6702c6 0x11b408e87d90fd2 0x323412684fd102e 0x3d8c089ca871516))) (q (q (w 0x1b44b2896d123e 0x8c32481b90afa 0x242a036c07315fe 0x1ce55389f1186a) (w 0x3cc26081730b1d 0x2cf44ac85c30b8a 0x3cc2079c5bb1c92 0x1da20b9c1ff1b86)) (q (w 0x322c73987c9093e 0x2b3a15cc5c30b8a 0x1a2c07943db8d26 0x258c3038c0b1616) (w 0x1b448e892f12ee 0x258c71b80230c92 0x24bc0118649123a 0x1a453d40f380da)))) (q (q (q (w 0x21b224fc5570a9e 0x3862417c1730722 0x181c1c3886d88aa 0x3cc46286071816) (w 0x8c324891d12c6 0x3ce036892f12ee 0x8c146807311e9 0x1b407989770762)) (q (w 0x2c2c34582b880e7 0x1c0a567c6071816 0x23d4567895900e6 0x24744bb892f01e6) (w 0x1b401189630c92 0x258c56789591e52 0x25dc0118649123a 0x1b407988f5125e))) (q (q (w 0x1b44bb80f31f1a 0x3ce1ed8e8480e7 0x16444ac8d1d0571 0x23d44bb89630422) (w 0x1b4011807301e6 0x20ba15cc0731d0a 0x3a14349828d1c92 0x3e3446289770b76)) (q (w 0x25dc01180730572 0x295c4b5407380da 0x1b6036897700e6 0x3a4a039cef51229) (w 0x1dac35183bb1ad2 0x1b401183db0ece 0xe843d2842a8573 0x302c77d482f8656))))) (q (q (q (q (w 0x2476488891513e2 0xcac3d289cf0855 0x23ec1dd8acf8522 0x24742c98c310ed6) (w 0x1b4011864911ce 0x247630382b9055a 0x2392417c28d105d 0x34747394b3d843e)) (q (w 0x1b0c1dd882f167a 0x84450a87670ed6 0x1a2c6048b3c905f 0x2cf63038d1d149e) (w 0x2cf44748c3111f9 0x1dac36183bb159e 0xc40748a150ece 0x1b40118593105e))) (q (q (w 0x3c42417c91d0572 0x293c345821f1df6 0x2cf63b58d1d0c0e 0x2cf44748cc31ce5) (w 0x20bc68e8de90ed6 0xab4036891d142a 0x164c567482f8572 0x254c28c8756923b)) (q (w 0x9447e983d5123a 0x330c3b3876b0776 0x1924417891711de 0xf5615c806d0046) (w 0x20344ad8c250d19 0xeec7b68ccb123a 0x28544e982230ed6 0x24c45d888f70c0e)))) (q (q (q (w 0xae41ea8965123e 0x1b401186490dde 0xb6447d42b98ca6 0x22d41dd8387043e) (w 0x1cb415a855287ab 0x2d140bb87c9187e 0x14bc1028e3c905f 0x1e94789835f085e)) (q (w 0x20bc45982911d36 0x293c111866d043e 0x3474303845513a6 0xf5435189230776) (w 0x37a450a87670ed6 0x24421eac6490b26 0x3bec45e407380e6 0x293c111821f105e))) (q (q (w 0x3474303845513a6 0x1cc491876b142a 0x1bbc1ea8de9142a 0x2172039c6070c92) (w 0x24c446389d302fe 0x181c039821f923e 0x194c32481b90dde 0x365c393845080e7)) (q (w 0x13fc27b8aea87ab 0xf543e488630d8a 0x2d143b3876b04a2 0x24a44b288bf070e) (w 0x2d146a24451922e 0x239c45a8d1d1986 0x20bc73988b08d8b 0x3474527876b0d16))))))) (q (q (q (q (q (q (w 0x181c50a845513a6 0x23a456588b6905f 0x181c10f86c5105e 0x1144039865308a2) (w 0x19240dc86ef0572 0x1ce329806d0046 0xe1c5a288511229 0x3cc45a85911a3a)) (q (w 0x245c039806d0dde 0x3ce0118649123e 0x3f7448e8cc71229 0x1924473876b0776) (w 0x22d456588e6843f 0x192448f80f3043e 0x1ca079c06d0046 0x1b4181421f8b22))) (q (q (w 0x167454c42b980e6 0x3c07083f88607 0x1dac35183bb177e 0x181c08f83030ece) (w 0x1cc03682b912ca 0xae661e88b0823f 0x84468e86411e21 0x19044a943039d0a)) (q (w 0xc0c4a0445192ca 0x1d9c3b58251142a 0x1d9c3b5825108a2 0x3cc039806d043e) (w 0x8843aa4073823e 0x3f6a079c68b0c42 0x5ca036c06d00e6 0x39244d8839d051a)))) (q (q (q (w 0xbec7c240738d1e 0x62418d8855119e 0x1bbc1568c7b1afa 0x1b0c3b282110372) (w 0x188c26c868c823f 0x324c505815d1bd6 0x22d414d872d087e 0x26244208861023e)) (q (w 0x1d4437786c30f82 0x8442e285c30c0e 0xea41908a2e823f 0xeec7ee88cf043f) (w 0x26c408f87691326 0x10fa08fc8e70b3e 0x2442181c7c11082 0x1cc3298915023e))) (q (q (w 0xda4726411f8b76 0x5c4395835306b2 0x11544e981190a9e 0x11464768927037e) (w 0x5dc247809f00d5 0x324c012851d1bbe 0x153c2ab868d0a86 0x181c22a89d3149e)) (q (w 0x3de441a887c813f 0xb1447e82ed0662 0x1bbc63d81891482 0x26c4108859f0372) (w 0x122428e868c8c83 0x1524225846d0c3e 0x190445b829b0e5a 0x27c474800f0082))))) (q (q (q (q (w 0x1f044c487e710c2 0x1d44377857d0f9e 0x17144d882110c0e 0x14043618c6b08a2) (w 0x194c2be86a30eca 0x26c414686070d1e 0x23f410f88d08083 0xeec4748c5b1326)) (q (w 0x153c0ae8d26843f 0x13f410f845513a6 0x18ac58f811d049a 0x168454c80410ed2) (w 0x16ec30380730b3e 0x3452020c595023e 0x1cac02c835106d2 0x92c0b8854f0aae))) (q (q (w 0x47e32987651d22 0x332c45f817717ad 0x274c08f876905ba 0x115418788ef0dde) (w 0x153a08fc5c50b86 0x16544a9811f0e4e 0x10448b892908aa 0xa6c45e40418b36)) (q (w 0xa6c45c411f91da 0x24c020421f91d6 0x102a020c6490d1e 0x8a125c36b060e) (w 0x188a020c06d0082 0x24fa187c72d194a 0x9b46a740418082 0x114647688e5184a)))) (q (q (q (w 0x27e3f1880d013d 0x30c4665890311fa 0x1b0c5208fdd08a2 0x1bbc3b3876b142a) (w 0x26c410886530ea2 0x9aa039c0730b2a 0x1dac28b86a31eae 0x1cc4a985e90ece)) (q (w 0x166c34789b10b2a 0x10403680230c92 0x1d9c351885280e7 0x1b403989b10b12) (w 0x10fc69e40418082 0x9343e0884108e6 0x2a2c54385c30b8a 0x246448a8911191a))) (q (q (w 0x14743e28f3280e7 0x23044368067061e 0x9ae22a855712aa 0x9ac089c6b70225) (w 0x5c402c872b1a7e 0x11544e985570a9e 0x1146089892a861f 0x3dfa187c073061e)) (q (w 0x5c445f846d80b2 0x11544e9886d0aae 0x245c4af892914f2 0x5c423688c08a3b) (w 0x11544e9886d0aae 0x24644aa892b184a 0x2bfc28e830f15aa 0x17141568caa861f)))))) (q (q (q (q (q (w 0x2554478826b0b86 0x274c2a781130e56 0x1ce039845108aa 0x3dc41768a7111b1) (w 0xb3420c815d1482 0x1643958c7b05ba 0x153c0b888bf19ee 0x11544e9886d0aae)) (q (w 0x245c4af892914f2 0x27c66541138372 0x24644aa892b11e2 0x1cc56a876b142a) (w 0x6e4377857d0226 0x166c108830f0ea2 0x15f42cf89b10b2a 0x1b40208aff0372))) (q (q (w 0x76a011c0230c92 0x202020c32b0312 0x311c396406d8012 0x2d643678bc280e7) (w 0x5440208030813f 0x24746b28da7140a 0x17e2089c2910b26 0x26ba0aec2890d9e)) (q (w 0x9741b0426b8456 0xc3e0ff836485bb 0x356a228c39d1361 0xb12236c18b02d6) (w 0x1a442ef451d9332 0x30fc53e87b08a93 0x282c27f84728bbf 0x250a2fcc19517ca)))) (q (q (q (w 0x150c03540238046 0x24f424189408c83 0x24b424189308d1b 0x1f8e0c487028d8b) (w 0x21dc43c8fe51111 0x3fc08082c6901b 0x258450c89648203 0x9340b28db2905f)) (q (w 0x3b62428c7690e5a 0x28644b04855834e 0x19fc3a9896490bb 0x3d6c018486192c2) (w 0x247615a862290db 0x25d253ec0231e11 0x29f4575c97b1432 0x214c7424a7d8046))) (q (q (w 0x2e3e42f8ad4967b 0x24244b4885f0ecd 0x36b242fc35b12c2 0x2dcc6878bb18776) (w 0x6243b0831b045a 0xd6c2cf89b118f6 0x8c3d6864f1cca 0x2f0e53e859514fa)) (q (w 0xcac1d28f5b1361 0x2f0c011864f179b 0x2b6c47a4bc394fa 0x284e5098c4e97af) (w 0x26c42d0823516a9 0x8c53e85950f5a 0xdac14d8e9e97cb 0x327c73a88ef03ce))))) (q (q (q (q (w 0x30d63518c710d5a 0x39d4334850d0dd5 0x1bae34b829704fe 0x2ab4736819f1425) (w 0x23a44658b1f078e 0x2c6447788ed11ca 0x1eb42d08b549427 0x30f60118a7d0b2a)) (q (w 0x5dc6498be70495 0xf0c14d80730e5a 0x24b44798607060e 0x2f9e4b089091186) (w 0x6445044c35986a 0x241456d88ee988f 0x76c5f38c35188e 0x30d45094c478036))) (q (q (w 0x8c45f38c47064e 0x2f9461e8369073a 0x26c42d085950422 0x8c326864f0b36) (w 0x232a509cbc314fa 0x2f9658c88e51452 0x230c5f3836b11e5 0x168434a4be79212)) (q (w 0x11443568bd6986b 0x258c4b8890b187a 0x114653e80231426 0x1542509cb8f1275) (w 0x12045094bd78e56 0x19342288aff11fe 0x24e4011864f0372 0x284e011893c88a3)))) (q (q (q (w 0x234c1dd808f05d5 0x370c47589931e7a 0x76c59b89a1001e 0x26c434b828b1932) (w 0x2c944e84c3d866e 0x64461e4b258d5a 0x2f0c51d86ad1412 0x193453e84510036)) (q (w 0x28ee50980230c9e 0x28240c88ea91649 0x193422883370036 0x28ec50980230c9e) (w 0x284e593823a88a3 0xea41458ad902e2 0x24e251dc59f1362 0x5b40db445188a2))) (q (q (w 0xa2c215416d84b6 0x1d82592c9b10eb6 0x23ca61ec59f1d32 0x266c11d8a6303fe) (w 0x1cac039855702e2 0x24b4186806714b2 0x370a623c8c31112 0x31f46234c4f83fe)) (q (w 0x3a623c8c3125a 0xa2c0b94c5b989e 0x264c181885082e7 0x22f445885c519d2) (w 0x141c331430389fa 0x23aa428ce170a76 0x31c649b88ff192a 0x283c63883030571))))))))) (q (q (q (q (q (q (q (q (w 0x2f9c40686ad1412 0x16542cd87ad187a 0x26840b942b98c0e 0x3194642417383fe) (w 0x1714033830d19d2 0xc0c49b887f11d6 0x248c0b9876709fa 0x311c3568a09141e)) (q (w 0x84415c83a90516 0x166c2cf89b10b2a 0x1934240864f0372 0x11445e18a7d0046) (w 0x266c2ab41738c0e 0x1cc15e854306ea 0xc34033829b0e5a 0x230c444892d11e6))) (q (q (w 0xc0e18187668573 0x1f2400c813b0149 0x324c61f84570f8a 0x19c52c8d630aae) (w 0x1654494821112a6 0x2214186859b1362 0x5cc5e18019917e 0x19342408a7d08a2)) (q (w 0x5ce011864f0372 0x5c43d6828b1425 0x230c4608ad90ec2 0x21e45c788868f8b) (w 0x335c41e843e901b 0x19c52c8d631926 0x2e3c4954a13861a 0x283c4068a1311fa)))) (q (q (q (w 0x196c3b3480d90be 0x196e4448969061a 0x37ac22782471a55 0x271456a8c8d18fa) (w 0x284c443866f14de 0x196c123ca0f1412 0x196e40684071246 0xd6c0dc8e990f8a)) (q (w 0x283c1818a088f8b 0x332c26a8f068607 0x279437a8de70876 0x19bc14d8a6f13be) (w 0x91c493892b11d2 0x6e43e282b90606 0x318c4cd424786b6 0x31f4537872b120a))) (q (q (w 0xc3452c8a3b15b2 0x22fc442895f1252 0x26c42ca824712c2 0x1204327859b0b3e) (w 0x11445e18a7d0c9a 0x8c0b9835b15fe 0x334c405881682e7 0x38a46468d131a36)) (q (w 0x29e460e86f7141e 0x22f446088b71686 0x6e432d835b1186 0x1a5c57f801906b6) (w 0x15f42cd89b10b2a 0x11440b9866d0372 0x19342408a7d1786 0x1a5200cc0230c9e))))) (q (q (q (q (w 0x6449f40238b56 0x27444cd861e8033 0x1cac63141738c0e 0x296463e899b048f) (w 0xae61828b4313a2 0x346c181c81d1035 0x1146340849e8877 0x250a24fc0611335)) (q (w 0x333c4c440198032 0x1bda32dc6b10de2 0x1f163588b1f0482 0x23ac1a88ecd1281) (w 0xb2c02c85510e56 0x1c0c11581ff0452 0x20360f383bb0b2a 0x20340ff8d551261))) (q (q (w 0x1e0c2ca86650e06 0x20363c686cb0b9e 0x194416281d90225 0xf8c4e78eb71b0a) (w 0x352c79d8665101a 0x1e342c987831e52 0x44e00c86cb0b9e 0x1e02406c3b11e71)) (q (w 0x37ec165485f8316 0x203408381090cca 0x44c00c83b10d96 0x15e42534a138c92) (w 0x75608481d49477 0x645098651101a 0x1e1c73241138226 0x44e00c8113101b)))) (q (q (q (w 0x1e0a509c9f111d5 0xd1a53ec3eb0bb2 0x37ec4d682cb00f2 0xe6406c8c67140e) (w 0xe66348869316b2 0x203439b87531725 0x64089866d0732 0x7560ea8b588733)) (q (w 0xe624d6c0791ec1 0x3a4a0eac11303aa 0x1d4c7a6439987c6 0x10bc54282ed0776) (w 0x20341d181030866 0x3fc16343998732 0xe64406c32b13d2 0x2d6434881d50746))) (q (q (w 0x44c336870b0e1e 0x8a456041138032 0x1b2c2e587370cca 0x10ba0eac0190226) (w 0x55c29683999c8a 0x29f44e7828f10d2 0x3a1401581d50f1e 0x19442cc8591130a)) (q (w 0x24c08980190d96 0x172e03b800e83ab 0x31ac33182cb0992 0xc4365826b0312) (w 0x2e3e0178f38940f 0x3a12503c019140e 0x7545038bc38056 0x44e08984370226)))))) (q (q (q (q (q (w 0x2c0a0eacfa70031 0xec4365878d0a6e 0x2c0e00c8651140f 0x1b2c73a822b151d) (w 0x645818be78056 0x3d2c26f8e7c9607 0x2de43658d4b0cc6 0x44c58180190e06)) (q (w 0x2e4a581cb031362 0x311e39b8b939fc6 0x2f4e5e987371af5 0x2c0e0898b030032) (w 0x3ce426083931cf9 0x1b2c1f181d50cc6 0x17a47a74c718032 0x16ec2e785171282))) (q (q (w 0x399c10487831e92 0x1b2c53e8f670cca 0x31c45208a070f1e 0x44c00c86511606) (w 0x2c0e4c3800e940f 0x13343658bbf1c92 0x1dd45bc835f040a 0xfd42ff4c718f1a)) (q (w 0x1d2c01f4c9587e6 0x32543c185d70bb2 0x44c00c86cb18e2 0x2f9e5f389b08e97) (w 0x198a3a5c0190e96 0x1e0c2eb85cf195a 0x1e3c14883e30e42 0x192400c86cb0e96)))) (q (q (q (w 0x1e1c568474b940e 0x1d2c5684c718032 0x1e0a3a5c01917ce 0x1e3c2e789f31c8e) (w 0x352c65649f38d96 0x325636587831cd2 0x14e25c7c02d171d 0x27cc64acc950bae)) (q (w 0x1e3c1488721171e 0x1b2c50386490e96 0x754742474b8032 0x1e1c62341d58e96) (w 0x44c32481d50032 0x640fc8f9e93e7 0x3f22503c74b1d0a 0x1cdc02b81b7011a))) (q (q (w 0x44c0ea8fe2988f 0x35402c8c46993f 0x2a6415e8171001e 0xdac183829b14be) (w 0x243447b88c70c0e 0x281c2ff8c9f12ca 0x1674742859918d6 0x1c5c3a580930d96)) (q (w 0x44c00c86510f0e 0x2e4a2ffc1d513e6 0x89c3908c950c92 0x1cdc33285911d0a) (w 0x1b2c3a581130b36 0x75400c85ff171e 0x29f4722878283ab 0xa0464a852d10de))))) (q (q (q (q (w 0x2e3c36585910b3a 0x7543a580190f1e 0x22c44c788e483ab 0xa047ce87548503) (w 0x1a3c33681131282 0x2efc007428183aa 0x10dc0ea45ff87e6 0x163c5bc8b98886f)) (q (w 0xd841f9803e8e2f 0x1c5c2ec85d716f2 0x3643478113086e 0x640ea828116b2) (w 0x44e0ea86930e06 0xfa407e8fa90b1d 0xe62140ca7d0f06 0x10c21ccc1030212))) (q (q (w 0x175c1cc4437866e 0x44c00c8a7d0502 0x754385870f16b2 0x2502089c0190d96) (w 0xfec3c141d587e2 0xa0601d803d0dae 0x24ec45c8ee91225 0x26c41088d7d1246)) (q (w 0x2b442cd811315fe 0x35f45e9439998e2 0x646388ad11362 0x25021ccc3990c92) (w 0x44c4f743fb94ae 0x241c1c090028227 0xfe62c583f88e17 0x26c434d839d151d)))) (q (q (q (w 0xe6408980190e2f 0x1d2e6be89b08733 0x44e1cc8a410225 0x24fa1cccb591a95) (w 0x1a3c5f341138226 0x27ce2638b3c90df 0x281e2638cd90731 0x2a664d8869b1b31)) (q (w 0xfcc4d8858b18a1 0x2de617f88d2967b 0x2e667ba8b8f913a 0x23a436d8bc511a1) (w 0x2f4e26f858e8db7 0x1e0a581c3f51605 0x25ca5f3c6d907d2 0x1d4c4a04c479e0a))) (q (q (w 0x3256145842898e3 0x24f264fc08d1c15 0x32ae0898ca59432 0x2502656c32b1b61) (w 0xc0c13b4cab9956 0x48c09680c28607 0x26bc11583b4998f 0x332e26389f8876b)) (q (w 0x214a667c3eb007d 0x183c5cf4cd7898e 0x33660638358973f 0x343e2c78f211ef5) (w 0x1ba601d80390dd1 0x14442868447001d 0x34ae0c4831a9a2b 0x35167cd8cd7007d))))))) (q (q (q (q (q (q (w 0xb1403881d91475 0x36d442b800f0596 0x31ac6a2803b0a76 0x1d6c3ae81890126) (w 0x399400c89b10b3e 0xd441348e4c83b3 0x297c1b5824b02e2 0x28ee47f88b90536)) (q (w 0x23fa6a2c7370031 0x352e47588d3077a 0x168434b826b1475 0x35144758d4b1362) (w 0x44c32681d91956 0x2fca0ecccab0b36 0x640ec8a3b8f16 0x296443a41d99956))) (q (q (w 0x7626a7c8d1115e 0x20426aac0190ee2 0x102c206823f021a 0x11407688ff021b) (w 0x22e415d82bd02be 0x23ac6a5835306a2 0xda439b897912fa 0x194c2be8d5516aa)) (q (w 0x26c410885a10032 0x79c66c423f9956 0xb2c4dc88d09023 0x399266cc72b0542) (w 0x32ac11f8d558ee2 0x6451d801903b2 0x193c65585951956 0x38c2c741d98226)))) (q (q (q (w 0x8fe01d800b0986 0x19bc63e8c6302e5 0x23c445888e50987 0x356e47788f311d2) (w 0xaf457e854d1245 0x22e46b4c36b15fe 0x3bf447f89791ab6 0x6439b8d5b92fa)) (q (w 0x32ac2cd811303b2 0x36643c58a3c9b33 0x3dba51eccab0032 0x35a447f4d998076) (w 0x25f677e897d1172 0x31f42a6899b057d 0x22e457e892318ca 0xbd4469454d95fe))) (q (q (w 0x22fc5cf88c29ad3 0x163c2588d691182 0x76c0db800901c6 0xbb42198d790036) (w 0x25f453e83e90a9a 0x3bf439b897911d6 0x1d6c11b82330f06 0x168451e866d0ebe)) (q (w 0x32ac00c859b1362 0x764089864d0c9e 0x2b640ce8cf68963 0x248c469893905a6) (w 0x24f466c8d4b0e5a 0xab457f88eb1276 0x6e40ec854d9e82 0x62418d82110b36))))) (q (q (q (q (w 0x193c65589b10756 0x360218dc4b10226 0x24f2326c78b0656 0x30744bec9390d4a) (w 0xbec46d4a3d927a 0x193418d4cd9920e 0x76465580190962 0x242218dc1130c9e)) (q (w 0x6242a644b195b2 0x26c41088d5b0756 0x193c0dc8cab0b36 0x15366a2811303b2) (w 0x13c40f5843b04ed 0x196437b86f509a2 0x2bfc49d893d0cae 0x1a8c2be88eb158a))) (q (q (w 0x26c477e83a70422 0x15343c584070372 0x76465580190636 0x1cb20ecc1130c9e) (w 0x16540ec41eb92f2 0x127a0ecc93f1956 0x1ba453e431b80d2 0x24ac35b89328877)) (q (w 0x246435b8920893f 0x16d62da89428a9b 0x226448c8c1b119d 0x128625088e88c9b) (w 0x3c7a374c5b51721 0xbf43fc4ac588aa 0x4fc05247f987a2 0x18ac36089aa9957)))) (q (q (q (w 0x351423789aa9a8b 0xe2444e86070fa6 0x24dc6cb8c8b1986 0x191448986470c0e) (w 0x3a4d5c1d911d6 0x4b42164d4582d2 0x54c2b980c31b76 0x234c3fc887e9a97)) (q (w 0x1ccc6a58d5b913a 0x1e7c010832f139e 0x23c2cb80829ad3 0x54c2b980c3018a) (w 0xc9432286470042 0x21fc64388b89b4f 0x321e3238da7113a 0x18146dd812d0e31))) (q (q (w 0xcec0a985730186 0x1e7c32286470042 0x191c6438d5b0e33 0x19142c986471ad2) (w 0x234a643c8eb03b2 0x321c44e88ff108a 0x76432389ab0e66 0x219445c49ab91d6)) (q (w 0x3fc2432c89d11fe 0x4dc3998d5b00f6 0x26ac2c8872f0c8e 0x4824d5c8eb03b2) (w 0x48603d83350ada 0x1cbc4a189ab1281 0x363a4d5c93903b2 0x29da643c88505fa)))))) (q (q (q (q (q (w 0x3cdc47c4a7782e2 0x363e39981d89ad3 0x24cc49084551739 0x8bc11882ca9b4f) (w 0x24cc22a89209b63 0xd6c352896e9243 0x26ac34689429b67 0x27424d5c1d90e5e)) (q (w 0x13b43504db59eba 0x37d601d8fb89bcf 0x2cdc0fc82971ba5 0x25cc356897a852f) (w 0x374e7bb8942966f 0x382e49e84831285 0x1d2a4d5c9ab1271 0x3f944564e198f26))) (q (q (w 0x1ab455a88d29c6f 0x38de47f8e371fd6 0x23e444a8fef1195 0x24f43998e379c6e) (w 0x7644d58e191cc2 0x25d41ad8d869c8b 0x1e5c1978d809b0f 0x361c71b8e4d9c32)) (q (w 0x26ac70c8e451b1e 0x386449e4d8783b2 0x23ac3568b189c6f 0x38dc4d54e459286) (w 0x3cf44b34e3783b2 0x23bc4b388d907a2 0x7644d58e191b0e 0x2f347224d879b1e)))) (q (q (q (w 0x363c71b8d871272 0x23ba5e6cfa51356 0x29ac49b4d87826e 0x2fcc3368db31226) (w 0x38de37785e10f2e 0x2fcc336835b14d5 0x39a637785e10f2e 0x24f471bce371c89)) (q (w 0x2f3432586471272 0x2f366c789ab03b2 0x10cc3bd81231409 0x26ac2ca8bcc9b1f) (w 0x31ec11b87609357 0x26aa5e6c59f1362 0x23020ecc1d90e5e 0x2c2c45a49ab8cde))) (q (q (w 0x21fa722c8bf116e 0x23ac49b88ff16f6 0x37ec7d98fe696f7 0x137c73586690012) (w 0x15dc76f802d0d22 0x35b26fdc32f0762 0x11fc2544d6d8746 0x16e41cc8ecf0a66)) (q (w 0x15d400e8d6d16b2 0xcbc3a78e151bf6 0x37ee7d281d90762 0x1c9270ac377155d) (w 0x2d642dc8e6d89ca 0x42408184329ce7 0xa4419c8e731d3f 0x6326fdc1d91bf6))))) (q (q (q (q (w 0xec79a80e30012 0x1c6c39282590dda 0x13b426f84e50b1e 0x7646fd8d6d0b72) (w 0x38c3748d8681c7 0x39b2071cdfb0e66 0x3a7c2dc418d89da 0x38c14886e9831a)) (q (w 0xce47d240e383b2 0x38e56880e3065e 0x38e07187a115a1 0x361e39589b9058d) (w 0x37ee02980f90101 0x382e4a080e31c15 0x1cbc70580e3105d 0x20be52a88cc81c7))) (q (q (w 0x98439186030861 0x7940b481b704c6 0x2272301c29103c6 0x250a3fcc8d30ff2) (w 0x7c301872f1ab6 0x1e7c3a785730ade 0x321a6adc1d901c6 0x228c46c896707a2)) (q (w 0x15bc00f86031ab6 0x1e7c3a7872f0ae6 0x2d02643c0e303b2 0x3a0c0c78433046e) (w 0xa440f181e502d2 0x38943998c869683 0xc261848d60990f 0x22e2643cc8711d5)))) (q (q (q (w 0x250c3fc8a550666 0x1fe643f88ff0e5e 0x1c9439186930dd9 0xec01c8de11ab7) (w 0x1814081870302aa 0x3c0a6b0c79f0a6e 0x2dc64884ad0882 0x37863cf8537146a)) (q (w 0x1fe419a833d10c9 0x24e464388ff06e2 0x245a3fcc73311d6 0x22fc45188850612) (w 0x22e470a889c9c17 0x21dc18488e69c2b 0x25e470a88b1112a 0x38bc19783390676))) (q (q (w 0xbb449187f9064a 0x3832071c0e3190e 0x3042071c0e30d1a 0x24e2192c7a30ae6) (w 0x1b1449940e381c6 0x1d3c6f08d608d8b 0x25023fcc79f0ade 0x3d744eb40e381c6)) (q (w 0x19a24ebc8e11156 0x1d3a249c4931b0a 0xcd43a74c11867a 0x15cc6084c878ae6) (w 0x32fe2ba8cbe9823 0x250a5bdcb7b1171 0x37863518d618ed2 0x26c4500828d0e3a)))))))) (q (q (q (q (q (q (w 0x38643c981370b42 0x29040ec88eb1746 0x165439980e30e5e 0x2e8c5bd4e1581c6) (w 0x19bc5354b7b91d6 0x2dee3978b7a9c4b 0xce45928d8f03b9 0x8cc11b859f0752)) (q (w 0x2c966e989b10bc2 0x385407181d916f6 0x2c641b14b7b8e5e 0x24e4475893d1b66) (w 0x2f3463d8f0d1c9a 0x167c70a872f16f6 0x38dc477436381c6 0x250c1ad8b19127a))) (q (q (w 0x227e592889f1672 0xcd45e68d490e9d 0x1cbc0ec8363113e 0x1ccc071859f1c2a) (w 0x2c621b1c0e30b2a 0x250c39988eb06b6 0x38c70a872f0f2e 0x2bfc396436386c6)) (q (w 0x12bc1d98668913f 0x1bac64c8851052e 0x16844d8875d0eb6 0x6c59c8e610b3e) (w 0xa5e19e85750e66 0x1ccc4758ba31e79 0x38343978e611c2a 0x3cb2071c0e306c6)))) (q (q (q (w 0x262219ec6bb033e 0x350c31643638d5e 0x66c31646bb8d62 0x4e42f5419b8d62) (w 0x1abc23887b08dd7 0x5dc3408c810f92 0x18435d8e8b02e6 0xa6c1b582bd00d2)) (q (w 0x11c652f83070782 0x367235dc3371c21 0x157c2324b198472 0x2c962688d1a88cb) (w 0x28ca5bdc03d1cbd 0x13441554bcd8632 0x13463c78be68557 0x38aa5d1c3491745))) (q (q (w 0xa2c0204be78a6e 0x17fe37185fe8083 0x2cca04fc02b013d 0xf7c7ec4b33805e) (w 0x281e2eb8a069933 0x66a0aec5fb02b9 0xbc740419b8c26 0x197632f865c8bf7)) (q (w 0xc923afc75f1d79 0x268468747198e32 0x346e2b58fba9a1f 0x2d026a1c0e11c81) (w 0x35f45894b418f4a 0x14fc2c347998f32 0x363e1d18e769a93 0x346a3afc75f1675))))) (q (q (q (q (w 0x1afc33d4d1b8036 0x1a0c0bf89d08cf7 0x1a603485509b3b 0x36ce5f18d9d1352) (w 0x24fa508c5331421 0x38b42574dd381c6 0x14dc5b14e11895a 0x191c38e4b638ae2)) (q (w 0x38ae63e81729c2b 0x2c5a432c36b10c9 0x374c2dd872f0e66 0xaf40bb8bfe962f) (w 0x38925ffc2ef158e 0x3f144a04e258d4a 0x15d46944e2d9482 0x35a447b4e378676))) (q (q (w 0x250c55c893c9ad3 0x16ec58b8e2d0e5e 0x1c7258bc9391ba6 0x3852586c723161a) (w 0x14dc5164dd3850e 0x250a516c79f0c8a 0x2d046ae4bd197a2 0xf940824b418672)) (q (w 0x23c01f80830512 0x846dd80c50186 0xcec2b98e370c8e 0x30e3d1832502a6) (w 0x3163a78733067d 0x41619c864b0e9d 0x12e270acb17127d 0x361a25ccc1d14f2)))) (q (q (q (w 0x235a716c72d154e 0x39064ae8903144e 0x250a726ce611c99 0x38c39785bb1796) (w 0x1aa5e5c8eb0e66 0x1d2a72fc13f027a 0x2f2c49f474b8f0e 0x26c43ad8fbe9797)) (q (w 0x9540db4e6d8b12 0x2f4212ac1e503c2 0x2f4607185cf0b76 0x14dc3a78d9f1b6d) (w 0x39ce322879f0ade 0x36ea5e8cbd111d5 0x164c4e74e778ae6 0x18c4144815d0866))) (q (q (w 0x17442dd8943007e 0x17342e7832f0f46 0x126c4b3463181c6 0x173c2dd86310937) (w 0x2382318c0e30e66 0x39344a18ad31cf6 0x173c2dd86310936 0xaea24dc0e30e66)) (q (w 0x1a8c5df46318636 0x39ee3b587670776 0x3a0645c84dd1281 0x2a62741ca551209) (w 0x1cf45e58e810f26 0x243c4c889749533 0x26443468e829323 0x17fc264866a9323)))))) (q (q (q (q (q (w 0x3aa2ffc6e3040a 0x17645818e9f8992 0x3ade06f8ff90072 0x17fe2ff80e11a5d) (w 0x2502697c3f51d6d 0x264654c872f1322 0x230c241872f1191 0x2a644c888bf118e)) (q (w 0x264613786f68907 0x26a214bc64b052d 0x102437d4eb790b2 0x2ae44a144098eda) (w 0x103a75ec93d1272 0xa5c1e4887f060a 0x19bc341893b1772 0x362c37d86f70bce))) (q (q (w 0x24f449c86ad18ba 0x24dc4a185c30b8a 0x6c2ba8e10852f 0x1bcc15c45e78c96) (w 0x145c2f3887f060a 0xa5c09e837f0be2 0x244c75e893d1272 0x2ad46004297926e)) (q (w 0x248c2418297113a 0x24e439789430d5a 0x17ba14bca99127a 0x21646c542b98812) (w 0x1bec15c85c50b86 0xa5c2908a6b0d02 0x24dc4a1893d0d5a 0xa5e54c872f1272)))) (q (q (q (w 0x23fa09dc13b0bd5 0xd9a14bc8b9052e 0x5e40e342b981b2 0x5e3e187c9002e) (w 0x2d4a0bcc1891361 0x5e40c582371f32 0x5e43a182c482f3 0xc20bcc39b1cca)) (q (w 0x3e6423643059de6 0xd9406c86951fce 0x241cd8dad1e1e 0x1b144944409840e) (w 0x62c11a8dc288db 0x34bc01f44839e46 0x3bb2362c5ff0bcf 0x15a379c6cf040a))) (q (q (w 0x368a42cc071011a 0xfc06f83650a92 0x81c3798eed0d9a 0x2a6615287b88a93) (w 0x38640bc8e190811 0x289c3618c2882f3 0x1a2434583c70ed2 0x234c49c89370ea6)) (q (w 0x2f2c0bc89410e66 0x250c47f82970e7a 0x183c18f851c82f3 0x234a18fc66f0736) (w 0x386449e831f14ca 0x23fc39e8bcb052e 0x24e40bc893b1286 0x1cbc0bc893b07f6))))) (q (q (w 0x191c19c86e882f3 0xa5e52087a10522 0x37e218fc299195d 0x2df479143fb8c0e) (w 0x1476791835e8813 0x2ce421983e11af1 0x306c44e83391d76 0x244c1198ee711a6)) (q (w 0x39a449d859f1362 0x1e5c73085e1072a 0x1cf45e5893d0d1a 0x250c49b893902f2) (w 0xbc3 0x0 0x0 0x0)))))))
set_option maxRecDepth 65536 in
private def delta1 : List (Nat × Nat) := [(3,224854557343762),(11,7869763114865550529410070061744152),(12,1144050660432199899),(17,139104127639777),(20,224855228514332),(27,222656339492894),(32,7121258459103539544200),(39,10404224894390134603803),(42,12215083159),(49,4611938249146934468633),(52,46734747541533),(54,954852741670437013),(57,3615944675205281366052),(63,7969952814327376576658),(68,4685725226541284319257),(73,129758010237125),(74,7084387493899240202298),(79,1085496716369977517),(80,842274297536159913),(97,5050916746418101189513149066494105),(98,633900564306647844700418277528),(100,27505866598602031528951835),(106,589330793994154389098380648603),(113,9187514498682141180090),(117,8191340770308690239662),(121,8389410861),(123,9445602264933326889115),(125,9445881516151193452734),(128,101167217778845),(130,9445854480807251943593),(134,1182062007975449688065839053446145451065827346),(137,1117025214377279707),(138,1270064574820999191),(139,572013784035188821),(143,1008908583192756275),(144,75263491403740715653734536),(146,7527140881267734954138),(147,9371810785588482990238),(155,1144037462735388731),(157,53332622417945),(174,72846451614928575923609761),(182,126456052408487),(185,3984960637415683489810),(188,9187514499781652807872),(198,1153054011328929968),(205,62129319567395),(217,9298023808193998921884),(218,8781713157804248031390),(223,3542202753600092225566),(226,927847638929727662),(231,5111781307900025492770638806351934),(234,138554170147002),(235,101716705083529),(236,1049465171914481850),(245,837769598329438290),(248,737844302162181460226912567322),(257,4686017986905946644521),(262,1053946229137195179),(263,77380144799411770624581785),(265,1342104578082299938),(268,562984042241605677),(271,12483723315),(287,8191340770857976283292),(289,571987942156083236),(291,3136320327037581959197),(293,4464404833902310891568),(298,574473698252265855907775398024),(309,1071985916615434396),(310,53332622712861),(312,113262651236539),(320,633902378027445689815859151030),(331,75264524610580921412231337),(341,1486240109874995269),(348,986392784549527709),(352,1071986469458370733),(363,252231819058339862),(364,8670956115125022998715),(366,846779546028302490),(368,626469599635503999223128817820),(370,824258248618221716),(385,12212032834112997130280),(386,1071985918628692124),(388,382846104058011673),(391,1058449279075852442),(397,382843905034723349),(399,136896043196467),(402,1121523865665151129),(414,58830784749615),(418,869298094726373546),(422,51683154108442),(426,37781736065328029788094490),(429,1080992568865448047),(430,8707723493685574607012),(433,14462756321575989264414),(444,139102516650165),(445,64080005230593712703373458),(451,8389042221),(452,69825498406943),(453,22971952030670855738851356),(460,1085496717511090332),(468,139101912703165),(472,138553499222189),(473,14228742341),(474,76171108344352201986490524),(475,62129588461606),(480,3578961116714783645727),(486,1765453939111059511),(487,72846082666532455566549145),(490,68725181620297),(493,8892389092256921264297),(504,128655746875517),(508,1004423127722606779),(509,6936804533558942801993),(510,1144019871287689398),(511,131957302050973),(512,77077323035183657678020761),(516,1053941830285353125),(520,752701396206807393104721936416),(521,869299743591006356),(524,824258248953856148),(528,869294245764432020),(539,77378373754329416634466457),(541,633902377990606257510164209823),(543,1468225710895726663),(545,72846562295390820097409222),(550,92367097372725),(552,34156176177164698146668578),(561,128654941069364),(562,109964384469141),(566,9372081028507381694548),(568,2454451367624186471050790390161461),(577,8080516169785152913555),(581,101553901350688712183808008),(585,1062978718233215141),(589,5050889511737495192585731386548283),(591,9371999948312939389012),(592,7822257256847622438975),(600,1080969470866358308),(604,817074582141520725567565578306),(609,279806791444582754348006023218),(614,140202699612334),(616,1148550411030372527),(622,12885925941),(624,130305752391836),(627,9445818464106941358256),(633,116558434312338),(637,314470623812604961912840142878),(641,123159329726664),(642,71938096881094993976311974),(645,1058468521871622306),(652,29319919442336925872390174),(654,855787295844139173),(659,53881774465043),(661,77380144857966262764544176),(676,8892389109849510027427),(678,9371999941715869622344),(728,138553499271380),(730,139653681111143),(741,959373385405841557),(749,139653010940122),(751,14352008288843187314722),(752,76775977105068029390840020),(755,77078319217912082282799278),(758,8670888555083097137327),(762,1917053),(764,12027741046407094935587),(765,1153060604975882388),(767,1148547112294113455),(768,72846488553453819128053921),(769,348489191426502555652509748026813879492744),(778,58829979541554),(779,58829375422499),(781,490946789235949621),(792,25692219587739809405616149),(800,83419017873729301931819029),(806,70729539964832790222790728),(810,90069069184355891866329122),(813,118478899786353806414717006),(814,71637525768281353465749659),(824,68727060914236),(829,4686036005705723846686),(830,65289410679062857581273236),(834,8389533773),(835,68727060521005),(838,138554572267623),(842,139104127639708),(846,8855504637147750006965),(861,70125113998057619821199513),(866,9408974513905283481787),(874,132507192058014),(877,524942798422984821012014022712),(879,1062978720179380399),(882,79791760677940109869613080),(883,7181082669),(885,53332622712863),(889,8892389109849510027439),(892,14698586236),(897,15101288620),(901,5030616995679154590192902064652341),(906,1062978717293699247),(907,1148557009375420603),(908,75264524615086169031884953),(931,1121524412468011156),(933,1148557009375420597),(940,8389140525),(943,1139547607875961019),(957,1144028117624897718),(960,12148048029),(972,139104395993269),(984,213859441066002),(985,8892344075503443386521),(986,216058464321554),(987,69826371084367),(988,218257487577106),(989,220456510832658),(990,222655534088210),(991,220457182003228),(992,224855362748446),(994,62129655570479),(995,3252489),(996,213310356422684),(997,1062978718233223341),(998,217708402933788),(999,220457316237342),(1000,222656205258780),(1001,69825900961833),(1002,213860246470686),(1003,9408897943914786971846),(1004,217708537167902),(1005,3186967),(1006,3186987),(1007,72844901930781155104465056),(1009,1013430324829692069),(1010,3252501),(1012,3219755),(1014,3252503),(1015,3186971),(1016,3219739),(1019,918840439003775129),(1020,42208039782919613350238083906023268544),(1021,23576414872910430543773720),(1022,3318049),(1024,22971509232241996432949276),(1026,481941791085076530),(1027,3252519),(1029,3219787),(1030,77380144655277889508679837),(1032,770200752592740402),(1035,1765463285496799278),(1038,3318091),(1039,1139516821147672730),(1044,37479504601416623416770588),(1046,23576414949485369715179550),(1047,864791192402313269),(1048,59380540481577),(1050,463924093101023257),(1051,3252549),(1053,3187015),(1055,3252551),(1057,2711877),(1058,463906499706937385),(1060,101553901355202207751438408),(1064,8855500134100294574284),(1065,130857655943341),(1066,58337459986447837324140680),(1067,1058466322244468931),(1068,815238954064486547),(1069,4169256927623446454313),(1070,131956831395942),(1071,815246101829664925),(1072,1135039062928760934),(1073,3187055),(1074,7084360464600733802549),(1076,77380144857966262831554733),(1077,828761848514101396),(1078,7527118359970660556956),(1079,1148557009375551707),(1103,128658296160306),(1152,752701700098635905929279029288),(1166,441390150434840597),(1168,1144030867007455301),(1190,869297544567750809),(1212,102266796671027),(1214,131956831281259),(1215,864791196093849657),(1216,7084396501100978446393),(1217,616558220159672806966648078482),(1218,959377234703327385),(1219,9298158932676165722259),(1220,215509513912350),(1221,2877989338365145890834),(1222,31132717844420014532444178),(1223,68726725025845),(1224,508967238280683567),(1225,69826370822199),(1226,869299194237984922),(1227,53881573171235),(1228,11073847394),(1229,3136257270044453732370),(1230,2804202360970796040210),(1231,210472778704296257388619669522),(1232,1062978719374139562),(1233,139103993340097),(1234,5503361059),(1235,167680623869980),(1236,216059135492124),(1237,1053941276435390516),(1238,846776247090651289),(1239,1071985916615409820),(1240,16980336812),(1241,64080005239605309669081234),(1242,1148557009241342140),(1243,3800308533151081578537),(1244,9999917138),(1245,8264952076524132671509),(1246,60480320782378),(1247,1076469725167837367),(1248,68726859587658),(1249,5704851492),(1250,62129789820970),(1251,1071985917487964323),(1252,1121502422638174372),(1253,26374594578),(1254,53882177364018),(1255,112163139592373),(1256,7248601124),(1257,53881774612516),(1258,77380661380311125581226160),(1259,76169042061304768508633108),(1260,815246651786821780),(1261,1153060608667033781),(1262,1148557009039663285),(1263,58830784970802),(1264,563010433742290986),(1265,495452590436900937),(1266,69826572509246),(1267,1153060609002741948),(1268,77380144655277889508679840),(1269,69825498669118),(1270,1148524020402397338),(1271,2064618),(1272,8389140539),(1273,1071985918629028047),(1274,1139515171880214682),(1275,77380144655278989221634208),(1276,9298240007917838893258),(1277,423388398255300637),(1278,8523472958),(1279,9371950397727291392174),(1280,139104396091548),(1281,8523489359),(1282,113262516822174),(1283,1148550411903000783),(1284,69826572509222),(1285,6912786470),(1286,7382818886),(1287,69826572509254),(1288,77380587593332631518388400),(1289,12483272769),(1290,69825901346895),(1291,508960089911664648),(1292,1024113),(1293,8191340768109130113186),(1294,508960090515644448),(1295,869297544769216676),(1296,77380144655278989020307616),(1297,8855473085561541992550),(1298,68727060570171),(1299,69825297129527),(1300,69826370871351),(1301,16040058974),(1302,9187564045975026213039),(1303,76473450290568017609162921),(1304,1153060609002537121),(1305,1139516820946329748),(1306,77380144799411770624311449),(1307,68010047216050380687458440),(1308,77380661380308926490812592),(1309,1148557008972767425),(1310,131956831248458),(1311,139104396091611),(1312,139104395944129),(1313,14228693186),(1314,130307833209004),(1315,139102516682941),(1316,139104395894977),(1317,69825901322319),(1318,33854018603831621241389086),(1319,59380205264969),(1320,8389533803),(1321,4464494904794943995929),(1322,8389140533),(1323,1024107),(1324,46734747541529),(1325,62129588314185),(1326,15905644580),(1327,544971292999589924),(1328,977398229745705124),(1329,265743167897444377),(1331,817073675336435017756311044138),(1332,279253966913970198),(1333,508967238280945737),(1334,29319329160039565072105505),(1335,7584178244),(1336,4685765759488022167590),(1337,53881573171255),(1338,8389484604),(1339,101167216762901),(1340,7181344845),(1341,3136320333084090449948),(1342,9445881514500852031647),(1343,2398342472750273544214),(1344,59380205199433),(1345,959370086870974617),(1346,77378373745326066475860128),(1347,69826169856038),(1348,292766415130648598),(1349,69826169856070),(1350,7248633892),(1351,1148557009375559868),(1352,572010485097439291),(1353,70730351788226115544768659),(1354,69826572542046),(1355,58829576937508),(1356,1787965339641208866),(1357,8892393620597372223599),(1358,5704925257),(1359,53332622712857),(1360,252230719546662932),(1361,9298194940031231033412),(1362,270246767524913172),(1363,1548413),(1364,53881573138485),(1365,292768064599400474),(1366,60480052191267),(1367,270246767524986921),(1368,62128917299273),(1369,495452590436704297),(1370,60480052191273),(1371,3136198723250170396697),(1372,69826572509278),(1373,15905603652),(1374,59380540547113),(1375,71335294313369449834823842),(1376,614082641869839596455638401188),(1377,959370086870974611),(1378,70730646760470013406781513),(1379,292766964819337252),(1380,62129588461638),(1381,8389091381),(1382,1941629),(1383,72846082585455016682102953),(1384,16913006778),(1385,69825297080375),(1386,69826169856094),(1387,9445818463005818880111),(1388,7584178212),(1389,69826370871355),(1390,6107603017),(1391,77078356066365883366899872),(1392,16040058942),(1393,6912884786),(1394,53331683188761),(1395,508960089106292761),(1396,12818833518),(1397,139654890127486),(1398,508960089911664710),(1399,58337681405927365620793497),(1400,129758144053359),(1401,68725987065885),(1402,382836208453361689),(1403,508966136890007593),(1404,62128984006692),(1405,270248416993779748),(1406,53881573171253),(1407,15705358435),(1408,2089080),(1409,631425590553520425547173478559),(1410,77380661380308926557708457),(1411,2398342472750273544230),(1412,292766415130648614),(1413,59380540809289),(1414,633898146676441619514552549552),(1415,8633941019887496151101),(1416,7822248249101095469202),(1417,16980385964),(1418,16980287660),(1419,75264118759689451629117493),(1420,1941693),(1421,571990141984759834),(1422,1071985916682657962),(1423,7382818854),(1424,72846562326919315621159088),(1425,12684599404),(1426,1486237360290619461),(1427,94015828377707),(1428,557140121141952939102823506070),(1429,123156108107928),(1430,138552693104724),(1431,1058450378654703779),(1432,69826371133531),(1433,855786745685713044),(1434,60755311598650549368701076),(1435,9372081028500267327591),(1436,1153058407294771353),(1437,1139547610761666747),(1438,9408979010907840929967),(1439,1058450378654703791),(1440,616566985905053824539883282568),(1441,7248453700),(1442,8389042205),(1443,69825498374175),(1444,499930348655099951),(1445,14027071585),(1446,140201960456276),(1447,1067481766225600674),(1448,8781713157804315213980),(1449,1139539911093215405),(1450,1153060608599883932),(1451,1153060608600187068),(1452,132507057873052),(1453,1058458075168858268),(1454,1067459227311104173),(1455,132507192090782),(1456,122608164495519),(1457,72846340934452039373889689),(1458,76775644937549720843518036),(1459,9445818463007429746864),(1460,9445818460807802511536),(1461,1080992565643739190),(1462,1153060609002922172),(1463,77380587593311189900656816),(1464,9335137974922652352688),(1465,1080992568865447998),(1466,69826572542014),(1467,65289410679062857581273238),(1468,100063678767145),(1469,932356736383549611),(1471,58829979689010),(1472,1071986469458288813),(1473,986401580642582683),(1474,614076294640320205283031974036),(1475,819747501359243321),(1476,2066283061725517602838),(1477,122607761547410),(1478,65289853509024612403929224),(1479,100066833408057),(1480,1053968768857079918),(1481,623996741687014832859635941544),(1482,76775645018617812804952158),(1483,864793395251372126),(1484,8486340043503918063678),(1485,918840439406518426),(1486,1144052859521712196),(1487,508966138702258250),(1488,8855491099960185708638),(1489,1144019870682701883),(1490,126458804101314),(1491,1085498367852232860),(1492,8892402629444485013660),(1493,1459212463790161989),(1494,1008928922883293336),(1495,4464440855001540362265),(1496,1139513522210029631),(1497,819747501359702073),(1498,959372835851509917),(1499,72846562344929316084162736),(1501,279803768318201326599965736985),(1502,76473708635022402909904991),(1503,1071985916682657955),(1504,8560293671679284551816),(1505,14698586269),(1506,279255616248537126),(1507,139653010899039),(1508,35738087759913),(1509,1035948325047058552),(1510,1139516820879220884),(1511,1148521271623344298),(1512,75264118786714899429458106),(1513,122060489203866),(1514,1884259),(1515,5704671252),(1516,15435710514),(1517,1053947873505157184),(1518,4169256928723025199151),(1519,126458065084500),(1520,1035944468165574706),(1521,5704925261),(1522,864793395251372142),(1523,9187564039926101622980),(1524,2039910),(1525,139653010899006),(1526,2251540603391880423469506143387666),(1527,486421748863377444),(1528,58830784667689),(1529,1153060608600137921),(1530,1153060608600088769),(1531,7181320242),(1532,25390246315180194898550802),(1533,29319255323512129057988617),(1534,9445818463005819003055),(1535,13958232755725798699512176204006490130),(1536,2039862),(1537,77380587467214248959885384),(1538,77380587624847382743548010),(1539,8744810636617775857818),(1540,38386272807148185243189276),(1541,68726054101069),(1542,571989592027619350),(1543,3800308532601191546921),(1544,9445854489604955381913),(1545,1157564208428966090),(1546,3136212235698521317401),(1547,508967236401635369),(1548,27506124907062259125338139),(1550,62129789821002),(1551,737844302235972945069583220773),(1552,14315105791298295660616),(1553,9445602264933595480097),(1554,53332622811209),(1555,77380144857964061660029022),(1556,314474552489445781036144640044),(1557,130857723322443),(1558,53882177216562),(1559,65289853013548929068187689),(1560,69825297129531),(1561,37480832969676653955743772),(1562,139104127639771),(1563,6107603012),(1564,10805321822),(1565,218259165700130),(1566,1153060608667246779),(1567,213860716535842),(1568,50033483751449),(1569,572019281995718711),(1570,1342104577746755623),(1571,1135039063197188132),(1572,544967994061987881),(1573,572019282264154167),(1574,252230718942658568),(1575,8670956106328527184019),(1576,104466155413658),(1577,76169411041232688092774554),(1578,9371702663458331615285),(1579,59378191736873),(1580,126457663250629),(1581,71032472450065443151257762),(1582,62129789739085),(1583,810731503931039785),(1584,2693476862731758125081),(1585,3136239257296285614109),(1586,382838407678042141),(1587,8080592741425252499626),(1588,869299194237984938),(1589,1071986469458256035),(1590,46734747705364),(1591,8855491103255029473344),(1592,2064492),(1593,1917027),(1594,72846340934460285912662152),(1595,8523620431),(1596,314466089897888386106192527384),(1597,139101912670389),(1598,5704687635),(1599,6936804533563641110676),(1600,210473382687559193589367160860),(1601,136355146301539),(1602,25692551566076142780907540),(1603,9445854489604955480217),(1604,9371810782839703584831),(1605,8389091357),(1606,69826169856062),(1607,102266125508775),(1608,75264524574546076341141640),(1609,216059739791394),(1610,58337681405931763935813792),(1611,8855491120847215517792),(1612,9445854468161928601775),(1613,8634085102639039438944),(1614,9372026982009962094644),(1615,959354142140342419),(1616,128654940856372),(1617,14647093138680357363778),(1618,1966205),(1619,698225386124081004004965048341),(1620,138554371817629),(1621,3578961115063435558920),(1622,918840439003750548),(1623,16710942774),(1624,136903762026520),(1625,1765480879427534878),(1626,38386973783413639350566940),(1627,572025879736836155),(1628,8855473099851636269140),(1629,7969822188495894118536),(1630,106663500767381),(1631,9187383865151929393300),(1632,959370087072440473),(1633,8389091373),(1634,4686035998008270086172),(1635,7969853728537095381128),(1636,68726389317673),(1637,76171182144862937220243660),(1638,508967237542584389),(1639,1148531167630713006),(1640,213313645322299),(1641,69826572066863),(1642,1769969082939154453),(1643,1071985918628978861),(1644,8633941017688204460089),(1645,185272809914396),(1646,752701396169895883961522225160),(1647,128651384201310),(1648,62129789821008),(1649,1008928924963709084),(1650,7084410014100092207259),(1651,3136257265096450080786),(1652,69826572148783),(1653,1139543212849717450),(1654,62129588052009),(1655,554662426678488025538321612936),(1656,59379332751380),(1657,26106159122),(1658,14314907612571175788578),(1659,25692736060538478311809058),(1660,59380205002793),(1661,76170960720860016207396958),(1662,59929088639026),(1663,445903097857089556),(1664,382851051658977300),(1665,68725181661234),(1666,873798943896707223),(1667,571987942693027887),(1668,292764765661839405),(1669,869295345141883030),(1670,62128917127200),(1671,584378731125942617324121309343),(1672,34156139193597961244655663),(1673,69826572460111),(1674,1076474123549687954),(1675,6107602964),(1676,1139516821349032106),(1677,4543787174429467893747834472808596),(1678,1024077),(1679,6936818014670608359506),(1680,85232627959588627222331413),(1681,571987942693027871),(1682,1751970081485447198),(1683,3136320334183736295454),(1684,9187564034978299257016),(1685,846777347407716521),(1686,4685905389768638054430),(1687,77078319217912082282799263),(1688,9372022455321329320094),(1689,495452590437032015),(1690,1058450378587496602),(1691,3578961118364051087389),(1692,292768064398008357),(1693,2398355983549021437997),(1694,5704925251),(1695,1139513522209980564),(1696,101553901355202757373001760),(1697,623988883263422019092392083603),(1698,106663836426386),(1699,8523096095),(1700,50033483923482),(1701,5192913420683590391220636287705224),(1702,9445881505703953752254),(1703,7822239241351279034422),(1704,4899495972),(1705,3136275286093304504340),(1706,9408979019705007956149),(1707,69825095778335),(1708,8389140509),(1709,42540448193913860576739585414705561773),(1710,1121528812863496361),(1711,9187564039926101582008),(1712,17046552638),(1713,30789882634260),(1714,72846082535912671397879968),(1715,2804202359321729925138),(1716,9372081028504428011578),(1717,10847144907794861588519),(1718,106115221594269),(1719,139100570427549),(1720,9187325324954648723604),(1721,9187325324954648723613),(1722,544968543952085028),(1723,981888085410529426),(1724,123156108132504),(1725,8486367067301645451320),(1726,1153060609002479789),(1727,1067456478129332397),(1728,77380587588830130597200053),(1729,1116992771199557683),(1730,102266259726501),(1731,846777897162809395),(1732,64382716206256697879199880),(1733,34155032438498081972142108),(1734,6862652700270191370281),(1735,106115020071065),(1736,292768064330965030),(1737,56630352207925),(1738,8043739782374401204373),(1739,68726054035529),(1740,932350688801276086),(1741,139104395993275),(1742,62129319616557),(1743,136901614280841),(1744,112162938249370),(1745,112162871140533),(1746,918837140670292132),(1747,9372081025207638753406),(1748,16108044413),(1749,131405465313438),(1750,1139515171880214698),(1751,77380144857966264442167465),(1752,99517682000020),(1753,14499649805324154191925),(1754,9297969753449839820903),(1755,70126184012814281074090120),(1756,306275564543836180),(1757,65288783480752204265234568),(1758,572019281391706159),(1759,33852911673072115048087580),(1760,49515893021059882311932294552961187875),(1761,986391685037899923),(1762,490928097672495149),(1763,572019282264203323),(1764,62129655504975),(1765,69825901084719),(1766,69825901109295),(1767,69826572116015),(1768,15906349181),(1769,77380440019383342457020585),(1770,572010485097439287),(1771,1747458785142210588),(1772,69825297129503),(1773,69825498456095),(1774,11216124833512066236456),(1775,59929893904416),(1776,17047609406),(1777,7248601156),(1778,959372836119945369),(1779,138554573168812),(1780,8523669551),(1781,7248076835),(1782,1319597576605458498),(1783,76775645018611214795653245),(1784,7859218298442515480729),(1785,1071986469458370723),(1786,1144046262788341919),(1787,6936804533557734703141),(1788,6936804533558607257673),(1789,116558635663509),(1790,9187564043775398912153),(1791,571992890495377446),(1792,815244452293714068),(1793,959366237774971033),(1794,69825901371471),(1795,9999917124),(1796,571989592027619366),(1797,69520614136210963471056981),(1798,2039934),(1799,72845197051658138817970329),(1801,574473699432992604957456220296),(1802,8486488678785503658037),(1803,131956429430987),(1805,1080969472074711093),(1806,7084387492799728959540),(1807,1080966173539803194),(1808,7822284280644410130516),(1809,8191340768108593004690),(1810,508965588677959753),(1811,837768498012176421),(1812,1080992568865448030),(1813,486445390309531676),(1814,6789217039383723155538),(1815,9187564039926839845057),(1816,1004412131129745566),(1817,70126220762172394527023240),(1818,57430913249700211296395362),(1819,1121528811856863385),(1820,864788446912536744),(1821,5192893617573557357036902855041192),(1822,1013423178809458849),(1823,571989591960371222),(1824,9371954901326314078302),(1825,77380144655277889710039200),(1826,8486457146990639546420),(1827,140201558548671),(1828,72846488553452171605598395),(1829,756688308402659385),(1830,1139547609620816053),(1831,77380144848943669944123561),(1832,74961665934849711573115017),(1833,128655746826365),(1834,88255385108873683681992741),(1835,58829375496247),(1836,72846562344937564031951017),(1837,8634112153374935605300),(1838,38388006922696549814599710),(1839,83419460514522278003908626),(1841,9445872505651323117724),(1842,1153060608600137909),(1843,860289794953273506),(1845,8707921659766498492578),(1846,77682892889257429654266031),(1847,15101239468),(1848,112712022794402),(1849,75264524637605817308750005),(1850,1139541563380416668),(1851,616562148430694262019672187016),(1852,1067454278904684692),(1853,1058448727709048926),(1854,8670956115124821655739),(1855,1067456477927940244),(1856,16913006772),(1857,1035933475800924213),(1858,14698586284),(1859,9335137999664885350570),(1860,1085494517682479270),(1861,463901551501918253),(1862,31132976175410885589000222),(1863,32946032777861764011687964),(1864,38387527320874626991898654),(1865,8670956115124821647541),(1866,105564391546937),(1867,139102516650171),(1868,139101912670395),(1869,112163139592379),(1870,65893504672012992762839186),(1871,71032583243129772234465454),(1872,15905824828),(1873,1153060609002741941),(1874,69826572410959),(1875,846777897163497635),(1876,15704399981),(1877,126452360945775),(1878,131956831412335),(1879,1085497818096607445),(1880,1153060608667197621),(1881,864791192133902361),(1882,864791194214801465),(1883,14499577735085128425516),(1884,846777897163399321),(1885,77380439852725414145786025),(1887,1067457577909444781),(1888,56826302738952798155849876),(1889,16107020395),(1890,131948576784420),(1891,1080961229026295973),(1892,4464440851153048338457),(1893,524942193923181557990164701330),(1896,633898146676441610717519790248),(1897,927847638929694894),(1898,869298094726373530),(1899,179775251775516),(1901,1148557009375371445),(1902,70125519893996081396629640),(1904,8560212598639050645640),(1905,14630428755),(1906,14630428740),(1909,72846303896839356083912840),(1911,1035933479894753382),(1915,1080992565509521460),(1916,1135039063197188164),(1918,16108044356),(1919,7181205540),(1920,64080005230591513344573586),(1924,138554573111423),(1925,572015983461122110),(1929,72846562344933714600403120),(1930,1053947878001582186),(1931,1121502422705283220),(1932,139653681234045),(1933,72846562344924367744917689),(1934,1071985918628880557),(1936,1062978718233108643),(1937,11476992165),(1938,869298094457921700),(1939,77379554359467530467483801),(1940,1085497818096607451),(1941,1053968770869780564),(1942,60480321019942),(1943,77077507286426321207722147),(1945,9740241199025571037208),(1950,131956831412286),(1951,1144042956668829732),(1953,1144046262451945540),(1954,1116998269093740603),(1955,138554573144173),(1956,9408924974858399916207),(1957,140201558532283),(1959,1008908583192993888),(1960,9297915686061095739445),(1961,9298023806544731504764),(1962,131957099831356),(1964,138554573144132),(1965,846777897163530409),(1966,1135006073419169829),(1967,1144019870951653501),(1968,846776247090618516),(1969,9298212981914779746415),(1970,131957100355709),(1972,873787398487720084),(1973,986399931442356394),(1977,918840439003709588),(1978,8486340043503917580344),(1982,8670969634170376544442),(1983,918837140468826260),(1984,4464575970687882510377),(1985,75264524673640661775818925),(1987,16913400042),(1992,138554573144189),(1993,17114677347),(1995,138554170458180),(1996,5152326321881675633140641840980141),(1997,1148547663123570861),(2000,986394983572717723),(2001,71335294313361752313847966),(2002,1144037463138140328),(2006,66196215769284165007417492),(2007,918840439607877802),(2008,2064444),(2009,2064573),(2010,138554572751028),(2011,579420018833505913784975048760),(2016,633893007081312119729128022171),(2017,9408902456310238666908),(2019,62129789599789),(2021,102263104741439),(2023,105565599555694),(2024,869298094323605668),(2025,8486367067297953923135),(2026,1053968768857079935),(2027,918840439003750564),(2029,128658296528990),(2032,1080969476168458352),(2035,75263454537274165730443410),(2036,38387195153366215794343964),(2037,76775275912596254239293566),(2041,977384485380456601),(2042,959372836052836505),(2044,1058450378587398298),(2045,8486367065098930667583),(2046,481941790480850997),(2047,6715371509697263091765),(2048,572019282264465481),(2049,74962034712087604405026876),(2051,4464494904795078238233),(2052,139653682085982),(2053,15704498285),(2054,71938207566063035659657379),(2055,855787295844196525),(2056,855787295844212909),(2057,855787295844212911),(2059,71938096854073946102120617),(2060,954862088324022309),(2061,628946082590519506663264542783),(2062,123710025195694),(2063,524942193923181557990433161362),(2065,855786745148760218),(2066,1004423127118627003)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready1 : fits4 (runProg 6 (evenMask 217) (bank0,get4 bank0 0) prog1).1 delta1 = true := by rfl
set_option maxRecDepth 65536 in
private def bank1 : Store4 := carry4 6 s2440891 delta1
set_option maxRecDepth 65536 in
private def prog2 : Prog := (q (q (q (q (q (q (q (q (q (w 0x22740be82f100e5 0x1ccc4698299052e 0x178449c86071246 0x1a4c4d046e982f2) (w 0x120c0078f230316 0xa5e4e48549052e 0x2c2c6fd8e371225 0x24ec204867506ca)) (q (w 0xcbc64c82c7052e 0x1ba445c89c9071e 0x17843d08a411282 0x248c0bc873d1796) (w 0x30f20bcc72f1272 0x13ac2344297986a 0xee611c83b88813 0x120e46d866f11b9))) (q (q (w 0x230a2f0c2ef14d1 0xbdc44846e99356 0x178445b42ef85de 0x33dc39642f791fa) (w 0x19bc4e289d103d2 0x12ac271853a9357 0x3c547b14a65895a 0x77a534c769191a)) (q (w 0x78a5bec19102e2 0x11545514bb9850e 0x2aba551c931123e 0x2ad44674aaf8532) (w 0x153648b854d1132 0x1c9438d82590525 0xb7616e836484b3 0xa1c60dc1ad03c5)))) (q (q (q (w 0x127e24f8928986b 0x30f601c803b1d3d 0x37c4c38ff9001d 0x2c641b24cf7987a) (w 0x3e44708cf9903fe 0x164c3818da11282 0x38660bc859501be 0x11f2730cd470819)) (q (w 0x11a44fc88571a2a 0x11a600784c90b26 0x19a268ad01b1ff5 0x39f46d08b190b1a) (w 0x384432e89f89cd3 0x39a469884031f32 0x19762c9870303fe 0x19746d38d1516e5))) (q (q (w 0x165470c87331282 0x2cbc234465d82f2 0x332a234c703189e 0xf7c01f83bb1bc2) (w 0x164c74d846907c2 0x11a632e81790b2a 0x3d1c3468a4f122d 0x11b42348da715fe)) (q (w 0x352a234c1790b2a 0x39da236c7a30676 0x250a32ec33b02a6 0x35a4477468d9e12) (w 0x22e424d8e4d13f3 0x1cf42348b1717a2 0x95c391446982f2 0x4cc0a28c52965f))))) (q (q (q (q (w 0x1ccc6cd8987012e 0x37c3cf86471822 0x2dce52a88b8828b 0x1a8c629c7691c19) (w 0x1c0c1468ccb8e3a 0x5141dd879f0c8e 0x11a4794817908d2 0xee41b2414582f2)) (q (w 0x1c0c146871d045a 0x191c6cd879f0b2e 0xec0a286ed01be 0xd7a0a2c46902f2) (w 0xa345b3822d0772 0x100c01f85970e06 0x191c3998d9b028a 0x5160bc84690f3e))) (q (q (w 0x1c0c2fe828d1ab5 0x1f8c5884d158076 0x1d3c68a8403130e 0x1ccc6cd81450666) (w 0x11a43cf86471822 0x3640d9414582f2 0x36ac1b3835f03be 0x2c4601c803d04be)) (q (w 0x36401883b9201d 0x2c446e984e71b42 0x7c6cd82870c8e 0x5e43cf86471822) (w 0x1c0a588c469028a 0x374c0ef8d15846e 0x1ccc5888d31024e 0x1e7c3238c11003e)))) (q (q (q (w 0x514143803902f2 0x1f8c0f2412788d2 0x51414381270666 0x1e7c3238c11003e) (w 0x3a02093c17908d2 0x51623481791b36 0x78c2fb82630e45 0xa1c0a283330e9e)) (q (w 0x49c2e685d1007e 0x1e7c3238c11003e 0x3682093c46902f2 0x3b44273852f1706) (w 0xec67b86ec8bef 0x1c0c58c8ebe8fc7 0x17dc3f1803f16ce 0x89c118835e8bef))) (q (q (w 0x17de2fb8b118526 0x313c5ac82311995 0x165c38180831526 0x52409680bd0b26) (w 0x17dc1dd84030076 0x366c3cf85730e66 0x49c010846902f2 0x22ac184888c8293)) (q (w 0x2e0e498891f118e 0x1bb4330823106c9 0x1c0c2fe8ed11ab6 0x100c01d80df0b1e) (w 0x52406287330bee 0x11a40bc8d9b0f3e 0x8dc7f340c5824e 0x368c749869f1952)))))) (q (q (q (q (q (w 0x2cca0a4c4e70e3a 0x1b3465487030102 0x5243f1803f16ce 0x49c6cd89871622) (w 0x11a43cf80c5190e 0x8b4381408182f2 0x14d46d183651c76 0x368c62741499da2)) (q (w 0x152400785930e06 0x37c0a486ed187a 0x1ccc04084030076 0x11a40bc879f018a) (w 0x164c6d04081824e 0x5260bc80c581be 0x3401f847b0885 0xd7c221cb4f09c2))) (q (q (w 0x1c847948ca90772 0xfa270c1790f3e 0x13860bc84e10a5e 0x22b41c082ef155d) (w 0xbbe48788e31192 0x49c0a48b1109c1 0x5260bc84691b36 0x1b342a68ac51245)) (q (w 0x1f8c3998aa3007e 0x366c093901d0292 0x382a0a4c17908d2 0x3ca42a689231616) (w 0x181439085730cda 0x382a270c1790f3e 0x248c04180bd14d2 0x1c0c2fe82c11526)))) (q (q (q (w 0x8429a870d0b2e 0x48c096803b0776 0x2a8c17781490806 0x366c80e80810e66) (w 0x20e093846902f2 0x1c0c118822706c9 0x37c091808309c2 0x49c80e87330806)) (q (w 0x20e0a4817908d2 0x100c09187450c09 0x52404187050e66 0x11a480e80810f3e) (w 0x316c149408382f2 0x3ca46d187211c92 0x407a0a4c5490b26 0x1d345498983030e))) (q (q (w 0x164c2cb87030ae6 0xec06281230c0a 0x8dc4c142c18f3e 0x164c2cb870305df) (w 0x100c4c38b110e42 0x366c3cf81490582 0x7fc5498fe68293 0xd942cb87031e46)) (q (w 0x14bc01f8da301be 0x407404081490a6a 0x11a409380830e66 0x313c381414982f2) (w 0x164c42b8da3001e 0xec23e86ed0a92 0x260a160c6ff0126 0x164c2cb8da30a3a))))) (q (q (q (q (w 0x5241608403130e 0x407404080830e66 0x49c23481791b36 0x1c8458c835e8103) (w 0x1e7c38181f70506 0x199415c8b588107 0x81458e4149840a 0x3847918fe68573)) (q (w 0xb061b0835f01b2 0xb046d185350105 0xac177408382f2 0x1c746d18c671b86) (w 0x34547f342c189ce 0x32a412e8b191b86 0x1e7c04186f317fa 0x366c0408145024e))) (q (q (w 0x248a177c46902f2 0x5c457f854d13a6 0x1c346d18c6706ba 0xb0437982ef0a6a) (w 0x204041825704ba 0x1e7c09381450e66 0x368a041c17908d2 0x97c132835f0b26)) (q (w 0x5e404081450106 0xce43018d5c8103 0x304400f40838f3e 0x49e3cf86471682) (w 0x1c8c0a2c28f0e05 0x164c16c42c18a5e 0x1c642e8865c85b3 0x14bc7c1870285df)))) (q (q (q (w 0x1386326891686bb 0x32a422185931f5d 0x25c594803f06ba 0xb64177901d130e) (w 0x20409380210e66 0xb6623481791b36 0x10ac1768e351f6d 0x5145b3866d1632)) (q (w 0xfc3668aff0d46 0x84177901d0fc6 0x2043cf81270e66 0x11a40bc8d9b05b2) (w 0x79c57f89e0828b 0x10ac1768fb706be 0x51438385931d36 0x40743f1803f0d9a))) (q (q (w 0x843998aa305de 0x1e7c16c86a3024e 0x11a40bc8d9b0102 0xb6656284e0828b) (w 0x250a177c1e704cd 0x2e0c0a482d985b2 0x30c6cd87331246 0x5e4093803d0072)) (q (w 0x5262348081028a 0x248c0a486cf05b1 0x30c0938b830e66 0x2040a2803d0072) (w 0x30e23481791b36 0xb643668f2906b9 0x49c551803f1246 0x30c1f083dd07be))))))) (q (q (q (q (q (q (w 0x20423481791b36 0x10b40a98dfa8187 0x82093c38f132a 0x516192846d0c8e) (w 0xd9479186470105 0xf740a2801f1bf6 0xe3c19782c7024e 0x1e7c04080c31392)) (q (w 0x23aa040c17908d2 0x2c5c5e888b90936 0x2060bc873d0102 0x20e4b38c551191) (w 0x1a32061cdb512c9 0xb1a093c1790b2a 0x183c32c41459bf6 0x1fe42c990248293))) (q (q (w 0x5e404081270c8a 0x34c4597840285b3 0x14dc16c87f90ba2 0x49c322879f0e66) (w 0x37ba093c1790102 0x1a32061c0c31e12 0x3d1a16cc1270ebe 0x1c0c061866d1f32)) (q (w 0x2042b7810505b2 0x5e409387a30b2a 0x54c6fd83648187 0x3b1c21982c71e46) (w 0x27241c7832f1932 0x2042b781050186 0x38bc0bc81270f46 0x30e0bc8081024e)))) (q (q (q (w 0x3934739849b13f1 0x38c5e888b90b9a 0x1cf404080c3162e 0x1424252408182f2) (w 0x1e7c3238c108187 0x206397808081c7 0x4ca082cc9712b9 0x3072093c09702b6)) (q (w 0x2f4c54942d98d4e 0xd760fd8364864b 0x1992192c0e10649 0x202221c1ff0d26) (w 0xf1c47044698e62 0x3f411f446d921a 0x3b2c435423f8b1e 0x138619980a08937))) (q (q (w 0x9fe0fc827f04cd 0x2992284c6e113e5 0xfe44c3451d98b2 0x49a2a4c59b00fe) (w 0x15a093c3f501be 0x38458180990ab6 0x8a41b2454d8016 0x25da2b9cf7f072e)) (q (w 0x2bba2cbc96b0cea 0x295c38545f7828e 0xfe61f983f88bfb 0x23844638f5d1ae9) (w 0x118a301d00314ea 0xfc47a944638bfa 0x10a40e5823a8bfb 0x33e445541cb8516))))) (q (q (q (q (w 0x27c44b2423b918e 0x3d2c1af464d920a 0x1c7a100c03f0402 0x197614681e5046e) (w 0x2a6a34fc59b13dd 0x6240f246f38a2e 0x19b463846ff851a 0x19c6338893c8e0b)) (q (w 0x199c385c2270e3d 0x7e433686668e1b 0x1b8c74285890ea6 0x1a7c38cc59b1282) (w 0x1d362ec85d7007e 0x31c23afc78b17e9 0x3a147cd866d0b36 0x27cc7a547e38d3e))) (q (q (w 0x1d342cd87af0f06 0x179a3d7c72f0d3e 0x166c3f187af0dc2 0xe4473e47af8d3e) (w 0x3a1401787af07c6 0x193447743918d3e 0x11ec29e87d68c9b 0x1cd4263823f0b32)) (q (w 0xfa23dc74d0d3e 0x217437c453d8a12 0x1abc3ea474d8e6a 0x334433f86f50f8a) (w 0x24f447589370a42 0x1f5e50c891a8f5f 0xfc085874d0f5e 0xe443f1847b0df2)))) (q (q (q (w 0x11ee2218e848723 0x2d6401f8f9b0d3d 0xe4434f859d1d0a 0x1be634f8391140e) (w 0x2d6429c870b0cc9 0xec2ce8e850b32 0x1cd439781130df2 0xe4634f83910d96)) (q (w 0x199c03b8d8513b1 0xf4263823f001e 0x16441c8423f98d6 0xfa437187828723) (w 0x1bdc10d8e548ccf 0x233210dc6a5076e 0x1a7e46b88751956 0x193e327801d0951))) (q (q (w 0x256a37cc477088d 0x13542f4470b8bd2 0x8066d1820089ab 0x1d365d588431649) (w 0x1ebe1fa80df18a1 0xe442b580090a99 0x1f8e1f9900e8a9b 0x3e1a3fcc33716ed)) (q (w 0xfc38c88438b36 0x129238cc5d70bb2 0x2c7c326485d88fe 0x179e28485e68c9b) (w 0x260e01d84c71c45 0x166c4c3c5090d89 0x3ed44ecc8431393 0x26bc53049e18b36)))))) (q (q (q (q (q (w 0x11fc0c381fd094a 0x3a142ce8f1d001e 0x27e6506896493e7 0x21864fc8a0d10c1) (w 0x7f416481d102dd 0x12a4327800f0312 0x11ac43049f990ae 0x12942ad89f890c3)) (q (w 0x14ec4f986a310c2 0x1cbc4ec81d91306 0x1cd42cd85991d0a 0x27844c288430e32) (w 0x14246a148618722 0x2c6473f49d98bfe 0x6247d98ac293e7 0x14ec23f864e93f3))) (q (q (w 0x14ec370823e8a77 0x1dc4ec89f313f2 0x27844c288610016 0x3a142cc859b0e6a) (w 0x210c1c8872f0e32 0x193e7cd8e848a77 0x218611c82371585 0x8e411b855f0595)) (q (w 0x1b8c00781b50d42 0x11842cd85090072 0x6d6421839108ba 0x3cbc2ae81d10a39) (w 0x26bc16282cb02de 0x76401581fd030e 0xfc697800f1d0a 0x11742cd85090e6a)))) (q (q (q (w 0x1c640da88430722 0x210a0e8c53b13c2 0x14ec4f081b50a7a 0x6447eb864c8a7b) (w 0x7f40c3816f1e5e 0x14f4697800f1d0a 0x166c0da81d10d46 0x118422e88430a12)) (q (w 0xe4429d873513c2 0x74643086a0836b 0x6d4421859b0c9e 0xe4429d846113c2) (w 0x1b8411f8e848a13 0x27e400e423f807e 0x3a1442c85590a3a 0x142411f803b01ba))) (q (q (w 0x166c4c381d903a2 0x278438c8735036a 0x210c1c8853b08c2 0xa1c80b40dd8b22) (w 0x19d43aa8964836b 0x746505895f12ca 0x8fe193801b1869 0xc9e2cd83f903a9)) (q (w 0x2eb405c80af0ac1 0x1c7458c842b085e 0x44c193878f07d2 0x167474282830e6a) (w 0xfc06e86d90e5e 0xd0205cc5d90bae 0x2e2c05f8d890036 0x6c413343278ad6))))) (q (q (q (q (w 0xfcc81141b187ee 0x69c0c181dc87ef 0xd0c2fe82830c92 0x8ea0c1cce3064e) (w 0x2af44b141a78ea6 0x69a11dc8c51152 0x44c57f871d0cda 0x1cd43c783e9201a)) (q (w 0x7d40d883f70306 0x3a142c5855f0506 0x166c36c800f0b3a 0x2e422e872f01ba) (w 0x17642eb803f0722 0x145c1f8870a8307 0xfa41d0842e834f 0xa0c1fc8cfb0f1e))) (q (q (w 0x16ec06e859b1d0a 0x17641c8898502ae 0x55e26681831786 0x2e2c24e8d8919f5) (w 0x6c4049871f19c6 0x61c0fa89f31ee6 0x157c2ce8e850506 0x166c36c800f0402)) (q (w 0x17642eb85bb01ba 0x55c230845d0306 0x17642eb803f0722 0x55e31e81128127) (w 0x60e0d7801b03bd 0x18e411b84910e3d 0x17f414181af0306 0x1dcc55d871c8307)))) (q (q (q (w 0x1cbc0ab818315fe 0x2e41c884490db2 0xfc1fc8e850506 0x3742cd85d70bb2) (w 0xfe42dd859b19f6 0x60e2eb85d9007e 0x10ac02b80ab1759 0xfa438e8b19085e)) (q (w 0x157c14181830f1e 0x55c2ce8e850b16 0xfc36c872f0722 0x3742eb85d90126) (w 0x69c38f40578172 0x3a141fc828313e6 0xfc36c85bb02ae 0x166c1c885d70bb2))) (q (q (w 0x15c03b872f01ba 0x1e3c38e40ab8126 0x3a14055828313e6 0xfc36c805700ee) (w 0x55c2eb85d90126 0x15e397839101ba 0x742049c5970475 0x180c00d84ab08d6)) (q (w 0x165c4c7890a8157 0x15ac05588c512ee 0x242c572888a8157 0x128c0f2860312b2) (w 0x145c05583430a92 0xda458c81b30e3e 0x7dc13381910fc6 0x166c39a83f30e6e)))))))) (q (q (q (q (q (q (q (w 0x1b64397839102ae 0xa0c2ce805709a2 0x752055c0dd1d0a 0x2ac26880b98b36) (w 0x30a055c0dd00ae 0x275c46340c38a5a 0x26c05f418388c6 0x6c0c1834100b2)) (q (w 0x56401f852d095e 0xfd46d041598ad6 0x166c0ac418381be 0x55c05587370b3a) (w 0x56606e83910e5e 0xc9407080c30b1d 0x30c0c181588187 0x3740ab856b0b32))) (q (q (w 0x38602b872f0722 0xee41168f6b0a29 0xa3432e871f092e 0xeec0e741598a5a) (w 0x180c1b4846306be 0x11d400781fb0126 0x24e00e84a908f2 0x14b4049815900fd)) (q (w 0x3a142ce8157007e 0x1534061407f8686 0x24e06e859b0722 0x2ac2cd818300fd) (w 0x1cdc04980e10b32 0xe4406e815700ae 0x49c01f407f8e5e 0x1cdc049807f0dae)))) (q (q (q (w 0x3740ab80e10b3a 0x2ac02b872f0722 0x3a143d7803e80ff 0x1e3c1f187830dae) (w 0x2ac02b80dd00fe 0xfa049c0b900ff 0x29f4742828f1472 0x30e06e878f0722)) (q (w 0xda43928b4b085d 0x1d4c3ab8f4f0cda 0xfc1f581571282 0x30c36b8e85051e) (w 0x2ac03f80930f1e 0xe4406e81570b36 0x1cd47cb407f8e5e 0x1fe03f84490b36))) (q (q (w 0x7414687050e3d 0x1c7a049c55b095e 0x24c7bf89f3045e 0x368c3f1803f0a5a) (w 0x1ebc3f1803f0dae 0x3740ab859b1b46 0x26142cc8e850e5e 0x166c0ea839100fe)) (q (w 0x157c7d680b88127 0x16641c8809308ba 0x2e42049c07f1d0a 0x1b441f5842b0656) (w 0x28e4061803f0d46 0x55c742828f0742 0x134403f872f0722 0x374049878f0e6e))))) (q (q (q (q (w 0x2bc215405780ae 0x2d647e1407f885e 0x2ae147871c8127 0x15c2cc859d0125) (w 0x131c386409381ba 0x16745ac803f0a5a 0x55c04986cb1d0a 0x15c397839101ba)) (q (w 0xd0c0ee8b928173 0x6dc6c28227193e 0x35439a87370cca 0x166c4e480b9001e) (w 0x1cbc1c881570b32 0x2d646358f1d0126 0x37402b86cb0b3a 0x166c2f340b99d0a))) (q (q (w 0x2b0a061c0570126 0x3c1da86651b0a 0x24c2cd80b90186 0x16745ac8c6b1e3a) (w 0x3a1406e80570d96 0x24c3c780aa8127 0x55c2ce8e8516b2 0x15c36583910e5e)) (q (w 0x228202bc59101ba 0x24e4aa88bd19da 0x1bdc32c826905dd 0x11cc1398ed68157) (w 0x19bc227851b0dee 0x9b45648ce118ba 0x25f447f8efd1c4a 0x248c49b893b127a)))) (q (q (q (w 0x1cd402b85bb1272 0x30e39a80808173 0x23a445b8bc91135 0x389c54b40d591fa) (w 0x22e206ec8f111ce 0x374070c8ff10ca 0x27ba06ac05701aa 0xa1c06a40dd967a)) (q (w 0x1b642eb8787161a 0x37405c87350226 0x4e428c40d59d02 0x25043ab85eb0706) (w 0x16ec49b88ff1226 0x2e406a874b047a 0x239457e88b281ab 0x36441438b7c824f))) (q (q (w 0x21fc44e801b14be 0xdac1de8a531f02 0x1cdc45c88d312f2 0x23ac47f89390e96) (w 0x2f2c56880571246 0x1cd408980d501ba 0x2e639780b900ae 0x1d542f783691845)) (q (w 0x146c18184b881ab 0x1bdc0a481bb042a 0x19bc56c8ce1089e 0x24f44be83b71dfa) (w 0x2e4203823d0afa 0x24ec49b87351272 0x35206ec0571246 0x1c74391866d0a2e)))))) (q (q (q (q (q (w 0xa24089894101ab 0x37452086d90f1e 0x2e41f485bb126e 0x2e602b80c30e6a) (w 0x18aa061c0571245 0x34ec64086070d5e 0xa841de82fb0782 0x22e47368e6481bb)) (q (w 0x9b40ce80dd02af 0x23fc17d83bd178a 0x24f44698939126e 0x2e42ff8bcb11d6) (w 0x37602b85bb047a 0x2f14314847102ad 0x24dc46982fb077a 0x17fc5e588eb1272))) (q (q (w 0x37449e80570172 0x1cd4061873711fe 0x17fc56880b910de 0x28644a040dd8172) (w 0x3520acc93d02af 0x24f43c782890226 0x16ec49b89411432 0x37451d83e90dc6)) (q (w 0xfc39780b90e6a 0x1b9205cc5d90bae 0xdb44d440d584ea 0x26a41b6840a81bb) (w 0x1e1c3c141839b16 0x1f8c4d841a78db2 0x6ce70b8edc8363 0x1c720ddcc130f05)))) (q (q (q (w 0x1e1c0d38257147e 0x73e1cd81b0834f 0x69e36c8113034d 0x24e20d8c3950361) (w 0xa6426141d18e6a 0x23fc49e88d303ab 0x7442ff893b1172 0x25fc0618735034e)) (q (w 0x1cdc05c81cf0362 0x12e20d8c5ff13de 0x25f451e8ce109e2 0x15043dc8847127a) (w 0xa8455685270e5a 0x183c4be857d11a6 0x24e449d80571246 0x77e3078470839f))) (q (q (w 0x23ac39a8737039d 0xef448141cf8362 0x69a0fac8ed11ae 0x9fc4d841a78e6a) (w 0x168473a42018dc6 0x129211dc25d0dc6 0xecc70b81b31ca2 0x227411d820084cf)) (q (w 0xa8416981911f02 0x234c49c82fb077a 0x23ac51d88ff0e6e 0x6c40d381cf0e6a) (w 0x73e0ac81a78172 0x69c0e784d115a1 0x1cbc58080b90362 0x5c402c8d3e834f))))) (q (q (q (q (w 0x1aa467041b18aa6 0x23c41de88da839f 0x8ee0cf8b1e8403 0x37c1fa859f1b41) (w 0x9cc33986f684eb 0x9d613a803e84ff 0x15c49182fb03a9 0x86a0eac8ff1272)) (q (w 0x2b6452d844f1bda 0x2b243778efd0cde 0x9d427781d50437 0x69c49188d31272) (w 0x26aa0eac73500ae 0xef43078f81155a 0x25f449c81df0542 0x24dc47588d311fe))) (q (q (w 0x1cd402b81d51246 0x29ea0eac93b0dde 0x2bf469d819d14f2 0x1c5c47583bd160e) (w 0x183c45c829918c6 0x23fc49c874b05f6 0x15c49188d3127a 0x24fc49d81d50e6a)) (q (w 0x77e114820a83ab 0x26c20eac73703a9 0xf8c1ca876116ba 0x149c4cd42758f16) (w 0x86c56c82f518ca 0x24ec49c8efd11d6 0xfc277892311a6 0x1e2c0d386ef0876)))) (q (q (q (w 0x9d45e58aff0e6e 0x86e39a805703aa 0x75410d8a411279 0xdcc068835683ab) (w 0x1ee43e487f303d2 0xbd445c40d18f62 0x5a40db41e991a6 0x27ba13ac6bb0437)) (q (w 0x1cd45e541d583aa 0x26c43ba8b528507 0xc12143c1d5052e 0x131c2c783b101b2) (w 0x15c14386c50dc2 0x343a143c1d50172 0x26c42c786971022 0x3a342a7428d8992))) (q (q (w 0xa5e576845508de 0x99c45c8d550375 0x11fc14b891308e2 0xef45838f75051a) (w 0x248c51d88ff05f6 0x76447582a10216 0x24f439a89390c0e 0xfc469805710de)) (q (w 0x7541438937034e 0x99c2c7428d8172 0xbec58382971226 0x3df45cc88ff08fe) (w 0xa341dd83eb19ca 0x24dc39a81d91272 0x75405c886f127a 0xfc08580571246))))))) (q (q (q (q (q (q (w 0x23ac46982a1034e 0x3662146c737050e 0x28ec26381bb0e6e 0x754143828d0dc2) (w 0x1e3c07d41bb8172 0x8ee358823a81f7 0x2b4405c80fb02b1 0x333c0ea82870376)) (q (w 0x6ec14381a715a2 0x260c00482088377 0x8262638cd70cd6 0x2e40dd828d8dc2) (w 0x2e614381d5034e 0xa0a0d3c6310a9d 0x2e602b82870172 0x6ee4798a1911ed))) (q (q (w 0x24b20eac2f711a1 0x1e047f342839432 0x2e639780b8850f 0x2aa14bc147086d) (w 0x25cc352860f1e8e 0xedc0c8896512da 0xfcc4b6896512e6 0x2e43c687890e6a)) (q (w 0x1f8c0fb85048157 0x7de1f980b90e06 0x7dc12d8f6506bd 0x2ac05c878d07e6) (w 0x1e243c88ad10ee2 0x165405c40ab8172 0x3d5212dc94103ef 0x97c1af83690db2)))) (q (q (q (w 0x2e42e783f30f06 0x96a177c0ab04b6 0x1c7217bc93b14a2 0x295c12d43039d42) (w 0x2c3c12b8302860b 0x25a436c84d10f06 0x1cd40ec82f7060a 0xbbc05c85cf0156)) (q (w 0xfd406240ab84b6 0x294449e40c58172 0x24ec12d80b90f1a 0x225c18a887885df) (w 0x1c8c119870285ef 0x44c29786d70e36 0xfc49e81138172 0xbbc5288735018a))) (q (q (w 0x31649d80ab04b6 0x96c062840707e1 0x21fc1b490068607 0x288414b842f1172) (w 0xfac02b89230522 0xa5e01f80b90296 0x1a8c14b8ab31139 0x23fc307843b14fa)) (q (w 0x1cd401f893911a6 0xbbc05583030e6e 0x1b5c16040ab9276 0xdc40898670852f) (w 0x314475825b11fe 0x44e17780ab0e6a 0x44c14b8da904b5 0xbbc055873503b2))))) (q (q (q (q (w 0x24ec06280b90b9e 0x289446540ab927e 0x12c08640c5919a 0x35641a8835302c6) (w 0xef43438b0714fe 0x44e17d88eb06e2 0x23fc08982a111d5 0x3163298941018a)) (q (w 0x1e443c486c50afa 0x3f844b941138172 0x1e3405586c50226 0x1cdc05c87890f22) (w 0x163c78e8fa08227 0x2e42e789c70e06 0xa3214bc4c70dc2 0x2e401e82970b9e))) (q (q (w 0x1b12089c0ab0226 0xb06475828d83ee 0x3143338a7d007d 0x15f414681f70e6e) (w 0x4ca177c0b90b9e 0x3cbc4d08cbd1bf6 0x89c1198421065a 0x10bc216828b045e)) (q (w 0x199c39a8057139e 0x2e42e787030296 0xc163778a228607 0x1fbc3ee8ca703e1) (w 0x2ab41bb82bd168a 0x234c0f488b919a2 0x42c35186530afa 0x844181830512f2)))) (q (q (q (w 0x1df4061803f0e06 0x164c33382c105de 0xa342be825b018a 0x2e42e787350e6e) (w 0x30e055811303ee 0x3163498b810e39 0x76449e86cb0e06 0x2e42e78735051a)) (q (w 0x30e05581130186 0xf437082970411 0x2e42e780c30227 0x1b1405540c38156) (w 0x82617c888a83e3 0x25dc0f88a2511e9 0x1e443c489711216 0x96e06180b90f1a))) (q (q (w 0x7c447a8f4512ed 0xfa146c0c303ee 0x164c72386670606 0x7dc0f88e15118a) (w 0x2ac12d873500ae 0xa3406180b90b9e 0x2e42e780ab0226 0x2e844b740578e5e)) (q (w 0x2e627886568157 0x250a061ce5711f1 0x24f402b85bb19be 0x44408782d48227) (w 0x1ddc3bc8132821f 0x1f411b80308223 0x31ea0f8c2c71b4a 0x1e5c3b041f78b52)))))) (q (q (q (q (q (w 0x144c302425b874a 0x16c15f428d8a0e 0x3b8202dc30d053e 0x51c59a429788ee) (w 0x11247ac42c1811a 0x13ac7358f8685df 0x14a42b884a904ce 0xfc59c8df10cfa)) (q (w 0xa4414284250846 0xe841c78a330036 0xbe619b82c1058e 0x17744d784d11f0d) (w 0x6dc02b803d04c6 0x19f417485710e76 0x28cc00d8cbf0176 0xe841c78c8f0746))) (q (q (w 0x26a181c337058e 0x139c532847f0016 0xba40db803d04c6 0xfc29484ac860b) (w 0x2b418281af0c6e 0xf440dd40ad8036 0x16ec2248b6b0ed6 0x99c29485150952)) (q (w 0x250c01f89af09ce 0x1ce40d786330c6e 0xe841c78c8f0e6a 0xe8c68d8a331672) (w 0x51c1638427015a 0xb240c281c902a6 0x99e00d8337195a 0x13ac73587251eb1)))) (q (q (q (w 0x311a182c4490766 0x14444d784e71f22 0xfc29483050952 0x17743c14305991e) (w 0x6b4131873b00ae 0x346c1338305007a 0x105c2138b39015a 0x28cc00d8153028e)) (q (w 0xe8c1d0838f195a 0x7240c28171058e 0x6da056c3370592 0xb240c283030072) (w 0x6c19b80bb05d2 0x12a42758bb6835b 0xfc21885290f4e 0x3b8400782c1080a))) (q (q (w 0x1cd40d786330c6e 0x19f41748571035a 0x7240568cbf0176 0xe3c6568a330036) (w 0xcdc1648185058e 0x12a436e82ee815b 0x6b623c85290c72 0xfc0468297001d)) (q (w 0x6146568a33035a 0x2ec14282910592 0x6c05681e30846 0x16c20d6c337058e) (w 0x15c4048873b00ae 0xbe45d28d4c84cf 0xfc39b809b0016 0x37c433e81ad04ce))))) (q (q (q (q (w 0x61420a84251672 0xa145198cad0592 0x2b40f184230176 0xa5e00d8337058e) (w 0x23c00784751dc1 0x99c01f82970e76 0x37c405d867d035a 0xa1421284231672)) (q (w 0x32b40c280ad03c6 0x6c1638a330592 0x6a40f040ad866e 0x6b604d81a9830a) (w 0xc20f0cad91279 0x138c133c9cf18fe 0x19f425684ab029a 0x10a214bc3370036))) (q (q (w 0xe414281e3140a 0xb8c0db42c1807a 0xb8e16081e30852 0x3eca174c3371465) (w 0x1e3c4f442ef874a 0xcdc17782c685f3 0x14a425440a98152 0x78a182c4790607)) (q (w 0xc2192c1af050a 0x138c193c9cf192a 0x11dc03c84ad0956 0x4b40a3800f0cfa) (w 0x6c71980a9011a 0x26a046c643066e 0x11e414b80710e72 0x190c192808d007e)))) (q (q (q (w 0x23605483370036 0x273c018828b05c5 0x306a14bccbd08b6 0x11d401f809b050a) (w 0x6b465e82970956 0x6c0388079014e 0x2b404680a9066e 0x6242728030835b)) (q (w 0x6c01d8db704aa 0x19f403c808d0122 0x2a419b81ad028e 0xa5c0068e12852f) (w 0x6b401d81471be2 0x6b604680a90036 0xa5e0c283a51e01 0xb8e4ab8a1912b5))) (q (q (w 0x15421a0c00d1485 0xd5e49183439dc6 0xd041bbc4e5094d 0xdda1a0c12d064e) (w 0xd0465e837788b6 0xd0a1a0c12d064e 0x27d42d841d983b2 0x3ae49181d901d6)) (q (w 0x3ac58984010d19 0xd0424a847f088a 0x16403c8327005e 0x4b40a3812f0cfa) (w 0xcdc00d803b0072 0x154324808d0152 0x15c00c40eb835a 0x29c519815883b3))))))))) (q (q (q (q (q (q (q (q (w 0xcdc00d80eb1b76 0x3ae0d686490152 0x1ec2b084e91959 0x3ae05480eb064f) (w 0x562054c0a9064d 0x3ac0d68649179a 0xd0639b868c864f 0x26cc0e982e70851)) (q (w 0x2341a042e7874a 0x1e405382e70c92 0x3ac04780a9064e 0xc2046c337035a) (w 0x53433e40418082 0x16ca047c33700f2 0xdec01840a789da 0xa5c00783a506ee))) (q (q (w 0x304038807b011e 0x2a600d8337011a 0x1fc3c587970e75 0x342c1428477074a) (w 0x3c0a38475007e 0x1c403d808f052e 0x1fe400d83370182 0x784055407f811a)) (q (w 0x2f1c0ed8b5502e2 0xfa4502841f07be 0xa141d28a3700fe 0x51c23a803f1a16) (w 0x23c14b800f0ff2 0xcdc060807100f6 0x95203fc08d0036 0x5e44d880190312)))) (q (q (q (w 0x984517401980ae 0x342c00c807f1c1e 0x11dc23a803f050a 0x1fe40a38a370152) (w 0x23c14b800f074a 0x234060807100f6 0xfa00cc01b066e 0x56203fc18510aa)) (q (w 0x11d400740a98c92 0x78c35d84ad02d2 0xcdc00d82910a5a 0x30403880a902b2) (w 0x64046801b066e 0x62414586ba8157 0xc4299815881d7 0x342c6db82550312))) (q (q (w 0x1fc0078477007e 0x23c00c80ab028e 0x6c19b80c100e2 0x64054808d0ff2) (w 0x138c37f8030835b 0x2a46db84ab14ca 0x190c192803e83b7 0x1fe40a3801b066e)) (q (w 0x6b40ed80ab011a 0x28dc04780190156 0x6604683370036 0x12a4047c45b001d) (w 0x3a055c01b0a66 0x15d400d81d91dc2 0x15ac058826706ae 0x6c19b807f0032))))) (q (q (q (q (w 0x1bfc055803080ff 0xd5a055c3370036 0x1aea0d6c0190ad6 0x2ec14282c10586) (w 0xfc046801b066e 0x15d403f81ad03b2 0x15c346407f8032 0x12a20edc357035b)) (q (w 0x76c299871f09d6 0xd5a0f0c1e31b56 0xa140f0825583b2 0x1fc038803f04ce) (w 0x15ac2ba83370036 0x9d40f1407f8032 0x76a0f0c3370036 0xf9c2fb42618522))) (q (q (w 0x1aec0f082c304cf 0x15ac2ba825504c2 0x51c05d80390032 0x9d6046801b066e) (w 0xcdc03c814d1669 0x95405642e7811a 0xc9e00c856b0aea 0xb0c05587a71509)) (q (w 0x78435d81690e6e 0x6c12a826103c6 0x15ac2b88575066e 0xb9c13a807f007a) (w 0x6419380b100e2 0x72413381b680ff 0x644505893882d3 0x11ac0ed82911c1e)))) (q (q (q (w 0x642b5833700fe 0xfc23a830280ff 0x2a405641b788b6 0x6da03fc07f00b2) (w 0x2c46a282c102d2 0x1fc1d2801900e2 0x61419b801b03c6 0xb9c35d81890062)) (q (w 0x2a603f83371466 0x5a63c583eb0859 0x1cec0edc3e705d5 0x6dc7f981c902d2) (w 0x1c40588297001e 0xa2c142803105d2 0x23419b801b0152 0xb9c00c856b0aea))) (q (q (w 0xd5a054c07f074a 0x12fc33140b180b2 0x28cc0ec80b082d3 0x15d403f80a9066e) (w 0x3aa03fc0190ad6 0x1be2054c07f0c86 0x190c2b585710366 0x3c00c801b00fe)) (q (w 0xcdc00d86431c66 0x11dc007401980fe 0x190c719808f0032 0xc403f83370036) (w 0x2b200cc2e70152 0x1fc321801900e2 0x1b4c275871e8033 0x3512047c533060a)))))) (q (q (q (q (q (w 0x2ec03880ab08ee 0x1aec047803f028e 0xc400c82911dd6 0x190c1928e330152) (w 0x6c04682e700fe 0x6ac0c74019866e 0xa4419b8eeb0d76 0x16e203fc01b0032)) (q (w 0x331c3cd87a50ad6 0x8a411a81cb0866 0x39c403f802b046e 0x1aec0d5803f028e) (w 0xc9400c82911dd6 0x154a03fc01b066e 0x2c64758408d94ee 0x1d841ce8b12811f))) (q (q (w 0x2ae14c89cc8153 0x2ac2056c6811bad 0x2a7c47f40b18b7e 0x247a05dc87f126e) (w 0x2f1447540eb88aa 0x32245d18094831f 0x6ce7718922812b 0x6de1dd835f0129)) (q (w 0x7264a180570365 0x126a0e5ca2711a5 0x253a028c86b00a2 0x3720ecc97b0b7e) (w 0x1ab459840dd86de 0x12ea12ac8d911c6 0x35241a6826189f2 0x340a001c003008a)))) (q (q (q (w 0x33cc3964267808e 0x1f9c133806b0566 0x3d426c87c90f7e 0x1d5c3a9854f044a) (w 0xcac050406b8a7e 0x12d435c86568143 0x1ec2a8893284cf 0x40c0aa427580b2)) (q (w 0x36dc01d8bc10c0a 0x3ac61b894e82ab 0xa2e08485b6850b 0x2db20f2c21b03c9) (w 0x7fc73a421b8f36 0x191463a42978056 0x192459042b38ade 0x192425642c18522))) (q (q (w 0x8c05442e78a6e 0x2a629f8ae28047 0xba63c481f70ec1 0xaec07a82251051) (w 0x19bc48c4303857e 0xc9679182c4860b 0x250a193ce9d1b59 0xe6c19343418f0a)) (q (w 0xb742018360864f 0x28ac331435781ca 0xe41058695097e 0x1ccc1a08bc706ae) (w 0xc43ca87970f0a 0xc9c0b5800f0452 0xb14660846900f2 0xe6c19a82c700e2))))) (q (q (q (q (w 0xd5e27687608683 0xc9c11480310682 0xb1c234807900e2 0xe6c19a8cc1058a) (w 0x41c0b58d708683 0x8b458a8031050e 0xe6c3b084ed1aee 0xdde0158d72850f)) (q (w 0xc460380530bf5 0x13b4004837716aa 0x11a21bdc39b0ec2 0xdec14383918b36) (w 0xd045e380ba850f 0xe443c287970f2a 0xf42014287850e 0x1ec3a38e6e8683))) (q (q (w 0x1e8c3a7437b990e 0xcdc4fb43b1865e 0xcb41d2842c8767 0x1d9c128876a876f) (w 0xaec07a8bf88773 0xfc60bb80011ac6 0xb9e2b8801b05cd 0x23ac1f9c2a111a5)) (q (w 0xfe6113829487ef 0x227448983091245 0x2f1c5cb430990fe 0x7940f144018ec6) (w 0x191c2b68733003e 0x3a6c1f0842e83c7 0x1c7c26d866283cb 0x26b220bc6c90d22)))) (q (q (q (w 0x24d220fc02d18f6 0x250c475893d196e 0x273c43644219282 0x772211c32b176a) (w 0x108a213c63f0522 0xc04471443789da 0x13b4018443b911e 0x28cc1628075046e)) (q (w 0xb1c21b84f288b7 0xcac22d83a50656 0xe9434e4437874a 0x2034500445b8656) (w 0x1a52231c3a50f36 0x10dc231845b083e 0x399c12e81c4883f 0x9761f0835e838b))) (q (q (w 0x107c7e882371bcd 0x10de11b818a883f 0x116e44786a7110d 0x118e23b845d0949) (w 0x1da2235c6111859 0xd921e9c6c307a6 0x2e5c7f54471840e 0x2d7407e80308923)) (q (w 0x1674040449586c2 0xeec1f18bea892f 0x2cec27683951d76 0x126e23485b10f2e) (w 0x22e21ffc3ff0ec1 0xa1c0d9887f14b2 0x128e49184690b62 0x244c253c4551dc9))))))) (q (q (q (q (q (q (w 0x248c23484a31672 0x12a65e38e408947 0x12d647f8a271285 0x128c3c28bc70936) (w 0x95225cc4690b62 0x12e446e88d50e62 0x1e143c9849b0952 0x1ccc23485b10946)) (q (w 0xd7c094840284ab 0xfb469a412986ca 0x1994286866888d3 0xd0601d83408937) (w 0x28c052804300dd 0x143c097803e80df 0x2962ea803e8147 0xa52097c32f1ad9))) (q (q (w 0x128e216843304ae 0x29219ac3351d71 0x1d400740a58ba6 0x12a62df8a9480eb) (w 0x12e603c831d058d 0x2d52261c0791975 0x4be3cb83a5025e 0x1d821d6c3ad07fd)) (q (w 0x2eec2f440a7814e 0x59431743ff8bd6 0x390a0b2c6130e5a 0xa521d3cb13074e) (w 0x133621490112026 0x12562768b190929 0x109638f84250e35 0x134614483e90861)))) (q (q (q (w 0x136e0a987a50865 0x207401b85c90555 0xaae27c81ef1026 0xd9402980f9064d) (w 0x29ca07cc39b1a7e 0x138e47488d11e56 0x5e6398859b02f1 0x5e45e3876f1c19)) (q (w 0x1a8c399872f012a 0x2f620bcc7930e3a 0x5e42d285950366 0xea474c823112f2) (w 0x1d84084803118f6 0x5e639987310f26 0x42412c8255075d 0xebe4bc8ae28463))) (q (q (w 0x2cec39889390e66 0x8c63c981b30462 0x167c2d48bc70edd 0x96c14380950d46) (w 0x8c470687330e5e 0x167c2d684e50e36 0x1d840bc802f0b52 0x36840f541798f26)) (q (w 0xcfc05e809b025a 0x153c271409b95fe 0x2f621781c506ca 0x2f404d82550801) (w 0x343a783771c1a 0x1264296849d0016 0x2c6422484091486 0x1ccc083810301fa))))) (q (q (q (q (w 0x26e0d98a450e62 0x24ea05ec333058d 0x24e41e881c59e16 0x383405e8d4f11d6) (w 0x3c2a118c2551672 0x24e449d894307a2 0x124212dcd4f11d6 0x252212dc25b1c6e)) (q (w 0x236c48389551baa 0x254c6ea8946850f 0xa1c35b8905195e 0x2f1c39987310ede) (w 0xc7c45f42878e5e 0xa1c041431f8e62 0xb741dd803f07c2 0x1ccc398825b06c2))) (q (q (w 0x20e0d9872f178e 0x743a4847f0955 0xddc19a82c7001a 0x1e4c29682310106) (w 0x41c07e8b190cda 0x2f1c39887331402 0x6cc3478a450e5e 0x5e434d8b151362)) (q (w 0x24e458589128463 0x254143433f9246 0xcec1a08da10803 0x1cbc3998e0d0612) (w 0x250a204c7311c8a 0xd046d084018802 0x1ccc39784090866 0x26c118833e8813)))) (q (q (q (w 0x280434c866d0f26 0x2c544d8868f0e62 0x23aa04dc1790d36 0x1dbc469823187a2) (w 0x11fe5e382551c1a 0x10bc0db82871285 0x1024376826504be 0x6de39887330e5e)) (q (w 0x343a484670949 0xd941a0820b0866 0x96c01e851106c2 0x19b423f81b70106) (w 0x40c07e8b190d32 0x2f1c39987311402 0x6cc3478a450e5e 0x5e434d8b151362))) (q (q (w 0x1e4c04d87230d46 0x1d242338c908107 0x2f419f800d003a 0x20c1bb8335058e) (w 0x1a6433687310136 0x41c34d8b151632 0x221a041c1791402 0x26e52c888116fe)) (q (w 0x26c4608b7f1175 0x23e414d88c88137 0x239c58588e8817b 0x26c80c41b791de) (w 0x226a04dcaff0c42 0x10ba105c929157a 0x82c45b425b87d6 0xc7c0e289428417)))))) (q (q (q (q (q (w 0x1cb44bc83610776 0x71657f8bc70366 0xa4c01e8db7067d 0xb1c6cf832f0e92) (w 0x19b43988733038a 0x280408380fd1632 0x26c458a80830e26 0x5e4347869b148a)) (q (w 0x1ccc12a8400838b 0x1a3c52281c50522 0x5e434d8b151362 0x23ba041c72f0106) (w 0x1bb20bcc8b11b26 0x22e20e2c03b0072 0x3a5c4f342558612 0x202143c79304bf))) (q (q (w 0xa4e041863b0b36 0x22b2070c0e111d5 0x232447c890f1792 0x244c14984a68613) (w 0x248c18fc0830c8a 0x20c32380e0866b 0x26a070c335050e 0x1a3c3878b710676)) (q (w 0x18ec3238b3b0cda 0x3dd204dc2930106 0xcee04186470c76 0xbc444c8b0b1145) (w 0x250c10583d10676 0x1cbc070809b036e 0x191c31d86450532 0xa6467e41b78106)))) (q (q (q (w 0x226c60789288417 0x24ca105c2990416 0xf440bc433b8942 0x5e4571896682f3) (w 0x191c10581b682f3 0x1cbc070809b02f2 0x2924041863b0532 0x2114475409b81c2)) (q (w 0x23fc469889d1272 0x18ec32382871492 0x2a1c49d40e18106 0x1ccc07041799272) (w 0x1cb4070c2930366 0x23620dbc60712f2 0x18ec0db88bf0136 0x22da04dc0e10106))) (q (q (w 0xa1c49488d11b26 0x384041863b0136 0x3a8c19a4083863e 0x20e39980830f26) (w 0x26e4aa866f12ad 0x38637086e3007d 0x24dc49d90011279 0x48c6bc41b79226)) (q (w 0x2322105c4330856 0x6b2143c8b3078e 0x2c320d6c3910e62 0xa442b481e3007a) (w 0x191c19c8d5d0f42 0x254c64d895c8527 0xcd603d8cee863f 0x84c2e0854713f5))))) (q (q (q (q (w 0x1f743ea87b10052 0xd0a109c8331072 0x24b44a5897300d6 0xd0e1f1842c867f) (w 0x3a5c1bbc5af16a9 0x4be0978d808803 0x10260cc82f11899 0xa6430382f1185d)) (q (w 0xb9603d82e485e3 0x2c5223fc0210241 0x1ec1968eb11cf2 0x95e12b8ec68923) (w 0x12661eb8b490ed9 0x10ac08182330061 0xe543b084ed085a 0x1dc1148326893b))) (q (q (w 0x1de0838b150b36 0xc9e4bd8b370ed1 0x95e21982570859 0x2332250c3c711fd) (w 0x2e1c43c889705fa 0xa1e14388ae894f 0x392236c46d12f5 0x2c04b40098012)) (q (w 0x39600580e4812f 0x3a005c00b01cd 0x1c4007405380a6 0x36e06d800e80e3) (w 0x99a007c0d7001d 0x1d8c5ca40d78c1e 0x4be041812e81cf 0x1ca133c8090345)))) (q (q (q (w 0xafa039c7270e56 0x345a255c29f00c2 0x3d42ab406b80d6 0x17146a385ea89c7) (w 0x13be1e4876889cf 0x5fc5f744f18d6a 0x3fa2279c68306fa 0x1a6c52244f99a3a)) (q (w 0x14dc32487250d1e 0xd425d45058522 0x160c2c08003019e 0x9ac5ab40038a7e) (w 0xd636585ab1626 0x9ae0bb80731349 0x37f2047c08f06ed 0x1e941d943778ada))) (q (q (w 0xac43aa43b382a6 0x141e2e48dd88563 0x36bc38f87a50a05 0x278a284c63f0522) (w 0xa6469145198d82 0x19c00a451d85ea 0x1f2426b8557091e 0x5fc0bb8c3f0f86)) (q (w 0x1c9c3118a4f02fa 0x1b04699452988aa 0x5fc3124533942a 0x196a29dc7c9015a) (w 0x14f635786f11d6e 0x17a42f584d714d9 0x96e0a5825a8a93 0x153631e852d0e35)))))))) (q (q (q (q (q (q (w 0xc22acc0a50f05 0x10b42158151051e 0x3b4a2aec7a5139e 0x6cc54e43e587ca) (w 0x15d680589408adb 0x14ae4e784150a55 0x109a2c5c4e50a71 0xa8c30b4427830a)) (q (w 0x16a63c789d48b2f 0xd822d8c17d0485 0x16a22e7c3e101be 0x21a473745d58a5e) (w 0xa4429b8e4e8baf 0x191c23f45d98f4a 0x33021bbc73306ee 0xf2c730447f863a))) (q (q (w 0x18bc127862a8bbb 0x1c468280c0849f 0x15c45b184af0882 0x30600d81a90a6e) (w 0x5520d4c3310669 0x15943a741d783ae 0xef46c643358f3e 0xd8e35883628883)) (q (w 0x141c3ea8d250f6d 0xe9412b82c48bcf 0x17de03a8f6884af 0x19922fdc44f0c45) (w 0x4144c945fd8d92 0x82a2ffc8d712ba 0x180e58a8b190466 0x1c92046c08d0c45)))) (q (q (q (w 0x14dc3cf8a2d1622 0x7439881548c1f 0x14dc3cf86450ade 0xf42888ed0803b) (w 0x89c334415598b2 0x132c6ad86ed0e02 0x178a288ced1051a 0x1814288803d0072)) (q (w 0xacc05b85911cde 0x1cbc22e846102aa 0x742b7874f0a6e 0x5563cf86450e62) (w 0x5542b080b31921 0x19143cf874f0a6e 0x1db2059c01d0ade 0x1a446d04155812a))) (q (q (w 0x1a8c37681550c1e 0xe4098812b1da2 0x1cc40408e0d0bc6 0x16ec05983290e5e) (w 0x324405b86050a1e 0x15bc322874f003a 0x2de5f3879f0a6e 0x3b4418486a302a9)) (q (w 0x16ec2f1803916c2 0x2da41a08b108257 0x4ac006850b007a 0xac12c84671952) (w 0xa2c2db814f0c0a 0x20c39787310102 0x741948c870a6e 0x15bc322879f0e9e))))) (q (q (q (q (w 0x96200ec0b70166 0x2dc00e802f09d6 0x76322879f0a6e 0xd7c1f783ed007d) (w 0x19a428684ca8167 0x52c0f240b78cca 0xcbc3cb812e8257 0x53e398868c825f)) (q (w 0x3405b412f825e 0x1f1c06a838c816f 0x3563e887cd1056 0x2be410e8cf3002d) (w 0x3560be830b01aa 0x1fd43dc84391a41 0x2d0a0aac7bf0f9a 0x146c0e741e588a2))) (q (q (w 0x9660e48bf6839f 0x1baa145c60d132d 0x16f42f442b38b82 0x381c16543098a36) (w 0xbfc456432998f6 0x1a4673445191c6 0x155222ecc7d0a9e 0x26a426984d91a42)) (q (w 0xbc01585b689d7 0x24cc035897a8057 0x10c458c8bfc8a17 0xa243d2815309b6) (w 0x144631f8dae8a1f 0x3d2228dc67f1279 0x134405245f38be6 0xe1434487d089a3)))) (q (q (q (w 0x287a307c7570ea6 0x1f2c38146118656 0xcb426d46138992 0x18a66a085ea8c2f) (w 0x198a13bccd304ed 0xe94792462f89be 0x380c0c48e6e8c63 0x13b456b87688c67)) (q (w 0xe9451882f88c6f 0x3c01842f98f1e 0xe5424a8760801f 0xa4419b8e0e892b) (w 0xfc58c825a8c77 0xb042ec82910dae 0x96e3248537160a 0x234a2ecc6a50de9))) (q (q (w 0x19246d7464d9326 0x198c26f83a88c9f 0xec05981288cb7 0x12fc018465d8072) (w 0x81c0ff80db01a6 0x1a544da86628ccf 0xd7c1b080d30cce 0x1d5c47b40d387ea)) (q (w 0x1fc429f84ea8cd7 0x10e452b84ba89d7 0x3d407785550b0e 0x262440584eb004a) (w 0x1d4c3ab82250a7e 0x2a62275c5c70b92 0x75c39145558546 0x11842b041d78e9e)))))) (q (q (q (q (q (w 0x1ec6f289cf08c3 0x6444e46718ad6 0x1e741d382568ce7 0x19f60a98019065a) (w 0x178a015c02b0945 0x10b4052877b0262 0x54c3d283cf0a1e 0x8cc25143cf8ae2)) (q (w 0x134410742338866 0x39ba107c79102a6 0x1a1e6f284d18742 0x28ca339cb790ce5) (w 0x14dc287469780b2 0xd7c12984288a1f 0x1a76475869987be 0xda41c78e1f0ea9))) (q (q (w 0x234c4a18ad30d3a 0xfc28781530b76 0x1a7619685cd0ba2 0x23dc1c783df167d) (w 0x44c4d1897b15a6 0x174401f850f0d3a 0x234c19685bb0b9a 0xd6407781148227)) (q (w 0x348c696411586a2 0xa842e8c3d10b9b 0x1a6411e857d11d6 0x17944a1832d139e) (w 0x234c33981530b26 0x341c1e88d2c847b 0x23ac2be82a11286 0x273c08585cf0d33)))) (q (q (q (w 0x3e8c3098a1a8d3b 0x1d4c336900b098e 0xd92309c703007e 0xb3405f8f2300aa) (w 0x1a74309894080ab 0x234c2f285930b2a 0x8f6089823d0ce6 0x2bac309c3f71a45)) (q (w 0x234c339823d0d32 0x44c2ca87b30bca 0x16dc03c80548227 0xcb40ac8537079e) (w 0x379408981530032 0x1cea02ac571139e 0xf8401f85130a9a 0x13b439e838f085a))) (q (q (w 0x14c40a985710c0a 0xcb4287867d00aa 0x1c1c0988430847b 0x18f4804866316be) (w 0x18142dd84df09da 0x15429881530ae2 0x1c21f0c32d0cfa 0x71423b863502de)) (q (w 0x39aa0e2c2c3041a 0x7143648ba5001a 0xa3405185e3017e 0xbc1f08425094a) (w 0x15c40a984e90c0a 0xf3c28784df09da 0x19f402a8531047a 0x1082051c32d0226))))) (q (q (w 0xcb405184a3071e 0xbc08981530032 0xd32051c67d00aa 0x3a3c6e780ef09d6) (w 0x248c3ab8935127a 0x101c4a189410ea6 0xab42d184210692 0x154267811311a6)) (w 0x15605187a50cfa 0x0 0x0 0x0))))))
set_option maxRecDepth 65536 in
private def delta2 : List (Nat × Nat) := [(1,449219581772658368276835742474102397698069),(3,224854557343762),(4,981874339568910491),(5,981891933634003099),(7,7527145383217088184475),(11,7869763114865550529410070061744152),(12,905329640121639065),(14,9187564039926101573800),(17,1153060608600187067),(20,224855228514332),(21,42540407626614541290308975225271025824),(26,9445881522748665979105),(27,222656339492894),(32,61662338058802992224895112),(39,10404224894390134603803),(40,64079857656638373778096279),(41,106663500800149),(42,628941549450786914966860669049),(43,2089179),(45,544964694386090003),(49,4611938249146934468633),(52,46734747541533),(53,68725584338968),(54,954852741670437013),(55,683368291194011359987143745544),(56,873797844385079445),(57,382851601817575460),(58,873797844385112213),(59,9335011870834148286613),(63,596757225156414555084433989785),(64,136904634491092),(65,16980582641),(68,4685725226541284319257),(70,6789217024539443740740),(71,1153060608600088757),(73,8634085131779922862176),(74,1144019870952112191),(75,107214598766743),(77,1080992568462647392),(79,1085496716369977517),(80,869297544567824553),(82,140202833862830),(83,77380587516763741741351068),(84,56630956433458),(85,441402796966076469),(86,213312839983132),(88,572019281593327689),(89,927844889882189994),(91,8707921668563799457955),(92,4058770143806306787407),(93,123158188458078),(94,1144016572014116915),(96,4888635186667774761822311968743577),(97,9371783728251557003319),(98,9445818464107142906029),(100,27505866598602031528951835),(104,145655808398740798462218541612771349594130),(105,9408979017502830321823),(106,1382810917751375450865148953837598659557130258),(107,486447590541058127),(109,873801142920011931),(110,1769956439361036347),(112,140203773485214),(113,1121528813467279513),(114,981891931754954907),(115,8855473088860211109982),(117,1135017065582338117),(121,8389410861),(123,9445602264933326889115),(124,9335034388832285180068),(125,9408924974309583626430),(128,101167217778845),(130,9372026982012914884704),(134,1182062007975449688065839053446145451065827346),(135,252231819058225183),(136,77682892826165798889537686),(138,85232590976020240381853719),(139,572013784035188821),(143,1008908583192756275),(144,75263491403740715653734536),(146,7527140881267734954138),(147,7084387492797782573120),(148,76773873942032803559751850),(149,77379554409009875885883551),(151,1144051210657472693),(155,1144037462735388731),(157,53332622417945),(162,7822266265150013268120),(164,495455339820146730),(167,139654890201328),(170,15121631797828659573042212750714118162),(171,2064497),(172,2064624),(174,72846451614928575923609761),(178,56630352330787),(180,1071986469458518211),(182,126456052408487),(185,3984960637415683489810),(188,128658296528934),(193,65300617398360823012605413912740085788),(198,1153054011328929968),(199,837703619309920294),(205,62129319567395),(211,25692699203085725853958165),(212,4543794605697329718690700487499912),(214,16712073435),(216,76471457988107129974194213),(217,14631469139),(218,72846562137745039782396073),(219,1080992568463392895),(221,138554572750906),(223,3542202753600092225566),(228,14228111443),(229,100064081723457),(231,62129588412495),(232,2089062),(234,64080152809053744592830486),(235,2854834346697194177806140993848093232904798360),(236,9372081016405639307359),(237,7121271975399778410646),(239,1053937981793280162),(240,4706088541220902511881684694409369),(241,41377109999037996752905982617736036521),(242,4169347004013637632034),(244,100067638714425),(245,837769598329438290),(248,71636714043979869497786549),(250,8265006138417130242111),(251,139103321956533),(256,8633913996089433268287),(257,4686017986905946644521),(260,9150269673678358126647),(261,77379517465979383585308824),(263,77077913344496567921868953),(265,442383195732561310157802239821346146443298),(268,562984042241605677),(269,1139543212648046780),(271,12483723315),(280,102263104725047),(281,633897844407917567531686363296),(285,62129319632943),(287,72846340826355751168843929),(289,571987942156083236),(291,3136320327037581959197),(293,4464404833902310891568),(295,56631426072623),(298,954873084246294680),(299,633901773527511777319536885920),(300,116556689137714),(301,77380661380305077797396649),(302,869298094726267039),(303,1153060609002741947),(304,12175328522440708546626),(307,14905428604010761609250),(309,46733002711075),(310,53332622712861),(312,113262651236539),(314,9371761225099646058578),(315,91883048272648485057429544),(319,508967238213574701),(320,633902378027445689815859151030),(321,131955623436372),(322,1135026966287581269),(323,9371810780640545595444),(325,5503410211),(326,9445809449759787311264),(329,616566986126437288467179774121),(331,1139541563380555949),(341,2576101250941131395784070798860322),(344,563009330606399525),(345,53332421386271),(348,1071985916682657967),(352,8892402623947866644649),(363,252231819058339862),(364,69826572542026),(366,103366643802266),(368,626469599635503999223128817820),(369,138554573062240),(370,959367338091905177),(371,8892344063958369771673),(372,1148557009039925429),(375,12953559221),(376,7969952763191696465961),(379,7084306412612870471737),(380,9408979020801700700329),(385,2515288684753323362628344580816932),(386,1053952271551668296),(388,62128917274703),(391,1058449279075852442),(397,382843905034723349),(399,9371999958216127406176),(402,846777897163514024),(403,9372081028500267262014),(404,9334971335137825562692),(410,9187564043776003055800),(413,9371900854832250650687),(414,58830784749615),(415,9298239996921178357784),(416,1144028117692047542),(417,77380661164111953778901152),(418,869298094726373546),(422,51683154108442),(426,37781736065328029788094490),(427,140754468577468),(429,1080992568865448047),(430,846779545894019226),(433,1765473183786131486),(443,75264524561030878875525273),(444,139102516650165),(445,9445854485755859476633),(451,8389042221),(452,69825498406943),(453,22971952030670855738851356),(456,16980582619),(460,1085496717511090332),(467,77380587593328782422245536),(468,139101912703165),(470,9445872508402115453085),(471,837769598329479250),(472,9187523507530461880501),(473,8892344059559786389657),(474,76171108344352201986490524),(475,77380587377136758049472665),(476,8523595823),(480,3578961116714783645727),(486,1765453939111059511),(489,69825901060143),(490,68725181620297),(493,8892389092256921264297),(498,113262651236535),(504,207996898256790618663836475416),(505,12214296627),(507,12483739699),(508,1080961229026320552),(509,6936804533558942801993),(510,1144019871287689398),(511,34155733495827230531747865),(512,1153060608600088763),(516,463901001746030600),(520,752701396206807393104721936416),(521,869299743591006356),(523,8892389116999288594608),(524,824258248953856148),(527,8855504614607761612969),(529,959378883769442473),(531,596756921522908011636685324451),(539,130303403532450),(541,9371765728147974070329),(543,1468225710895726663),(544,56218850934125855922118697),(545,1085498367852109997),(550,92367097372725),(552,9371765736944067092537),(557,9371999915327724838936),(558,382851051860361250),(560,972894631259349140),(561,70126220906305177406480579),(562,109964384469141),(564,1058448729051619482),(565,56630956286002),(566,9372081002115880681535),(568,1058449279075770522),(573,8892402629446632906939),(575,959370087005331609),(577,1080992565644075062),(581,101553901350688712183808008),(584,9445872493555957014681),(585,1062978718233215141),(586,1153060605781328059),(587,136904634491037),(588,4685896363877215911983),(589,129758144356522),(590,9445872482560639459512),(591,9371999958215322099796),(592,105561639608375),(595,864791195288797241),(596,572019282264465499),(597,382836758209134611),(600,1080969470866358308),(602,139650862399543),(604,846777347407585433),(609,7969822201690302128264),(614,594269556538388465365521072288),(616,1013427027100278965),(618,53332622811205),(621,72846082535912671599263897),(622,12885925941),(624,1121499123700572329),(625,46733808082973),(627,8523620383),(631,69826370871343),(632,69826572197935),(633,508942495779299373),(636,38388006922696549210505244),(637,314470623812604961912840142878),(641,123159329726664),(642,77380587593328782959190185),(643,69825095802911),(644,596759038729724008855957414057),(645,9372081013107238592536),(648,77380144857966264375058601),(652,572013784102199369),(653,16107151469),(654,572023676820955167),(659,53881774465043),(660,382851602958426140),(661,5192893617573557244447463067590837),(665,69825901379663),(669,14315182349742510612508),(670,279808000591844380248516337708),(676,32946807676230194952519724),(682,218257487749171),(684,9445881514501254660270),(686,72846082585455016682127541),(694,119860995203145),(697,7527113854721228750996),(698,16913350765),(709,123159329751240),(715,58829375463459),(724,77077913394040013053239472),(728,571987942558785577),(730,139653681111143),(741,959373385405841557),(742,314465787518850528159203737646),(743,986394433884217503),(744,314465787518837017360321626158),(746,77077913394049358902075568),(747,633898146676459634463287673025),(748,508966138702258256),(749,139653010940122),(750,571992890830946335),(751,14352008288843187314722),(752,292768064330965014),(755,14352138905328686735406),(758,8670888555083097137327),(761,77077913394049359975817391),(762,1917053),(763,7158151941202839290006),(764,12027741046407094935587),(765,53881774563364),(766,1085497268340842666),(767,76775645036649803500224571),(768,72846488553453819128053921),(769,633901773416970940409452101784),(775,222659493765164),(776,869297544567791780),(777,6863008520374881542175),(778,58829979541554),(779,72846082535912671397937305),(781,490946789235949621),(788,12396716474022498992160),(791,130857723322573),(792,1139516820879220900),(793,1013427026294808729),(795,77380144722841229432184894),(797,8892235973167320187033),(800,83419017873729301931819029),(806,100064081854523),(807,77380144857966262361792681),(810,90069069184355891866329122),(813,9335124487766491537597),(814,9371810783939551117471),(819,8670884048183659585691),(821,138550947840058),(824,959377234502000793),(825,60755643698602216168300601),(829,4686036005705723846686),(830,9335065921727063564441),(834,8389533773),(835,1013427027100213401),(838,139654890127590),(842,139104127639708),(843,1139516820946329621),(847,554655172754491286118780272648),(874,132507192058014),(877,524942798422984821012014022712),(879,1062978720179380399),(883,7181082669),(884,1080992565509857332),(889,8892393620595224207441),(895,72846340749793457857699976),(897,15101288620),(906,1062978717293699247),(934,3320792278522405650501),(940,8389140525),(943,1148557008972718273),(957,1144028117624897718),(960,12148048029),(972,139104395993269),(984,213859441066002),(985,8892344075503443386521),(986,216058464321554),(988,218257487577106),(989,220456510832658),(990,222655534088210),(991,220457182003228),(992,224855362748446),(994,62129655570479),(995,3252489),(996,213310356422684),(997,1062978718233223341),(998,217708402933788),(999,220457316237342),(1000,222656205258780),(1001,69825900961833),(1002,213860246470686),(1003,131954818129992),(1004,217708537167902),(1005,3186967),(1006,3186987),(1007,72844901930781155104465056),(1009,1148521271623278765),(1010,3252501),(1012,3219755),(1014,3252503),(1015,3186971),(1016,3219739),(1019,918840439003775129),(1021,23576414872910430543773720),(1022,3318049),(1024,22971509232241996432949276),(1026,481941791085076530),(1027,3252519),(1029,3219787),(1035,1765463285496799278),(1039,1139516821147672730),(1046,23576414949485369715179550),(1047,864791192402313269),(1048,59380540481577),(1050,463924093101023257),(1051,3252549),(1053,3187015),(1055,3252551),(1058,463906499706937385),(1060,101553901355202207751438408),(1064,8855500134100294574284),(1065,130857655943341),(1067,1058466322244468931),(1069,4169256927623446454313),(1070,574473699432974590558946754754),(1071,815246101829664925),(1073,3187055),(1078,7527118359970660556956),(1103,128658296160306),(1152,752701700098635905929279029288),(1166,441390150434840597),(1168,1144030867007455301),(1190,869297544567750809),(1212,102266796671027),(1214,131956831281259),(1216,7084396501100978446393),(1220,215509513912350),(1221,2877989338365145890834),(1222,31132717844420014532444178),(1224,508967238280683567),(1225,69826370822199),(1226,869299194237984922),(1227,53881573171235),(1228,11073847394),(1229,3136257270044453732370),(1230,2804202360970796040210),(1231,210472778704296257388619669522),(1232,1062978719374139562),(1233,139103993340097),(1234,5503361059),(1235,167680623869980),(1236,216059135492124),(1240,16980336812),(1243,3800308533151081578537),(1244,9999917138),(1245,8264952076524132671509),(1246,60480320782378),(1247,1076469725167837367),(1248,68726859587658),(1249,5704851492),(1250,62129789820970),(1253,26374594578),(1254,53882177364018),(1255,112163139592373),(1256,7248601124),(1257,53881774612516),(1261,1153060608667033781),(1262,1148557009039663285),(1263,58830784970802),(1265,495452590436900937),(1266,69826572509246),(1267,1153060609002741948),(1268,77380144655277889508679840),(1269,69825498669118),(1270,1148524020402397338),(1271,2064618),(1272,8389140539),(1273,130304276013204),(1274,1139515171880214682),(1278,8523472958),(1279,9371950397727291392174),(1280,139104396091548),(1281,8523489359),(1282,113262516822174),(1284,69826572509222),(1285,6912786470),(1287,69826572509254),(1288,77380587593332631518388400),(1289,12483272769),(1291,508960089911664648),(1292,1024113),(1294,508960090515644448),(1295,869297544769216676),(1300,69826370871351),(1303,76473450290568017609162921),(1305,1139516820946329748),(1306,77380144799411770624311449),(1312,139104395944129),(1314,130307833209004),(1315,139102516682941),(1316,139104395894977),(1317,69825901322319),(1318,33854018603831621241389086),(1321,4464494904794943995929),(1322,8389140533),(1323,1024107),(1324,46734747541529),(1325,62129588314185),(1326,15905644580),(1327,544971292999589924),(1329,265743167897444377),(1331,817073675336435017756311044138),(1333,508967238280945737),(1334,29319329160039565072105505),(1335,7584178244),(1336,4685765759488022167590),(1337,53881573171255),(1340,7181344845),(1344,59380205199433),(1345,959370086870974617),(1348,292766415130648598),(1349,69826169856070),(1350,7248633892),(1351,1148557009375559868),(1352,572010485097439291),(1354,69826572542046),(1358,5704925257),(1359,53332622712857),(1360,252230719546662932),(1362,270246767524913172),(1363,1548413),(1364,53881573138485),(1365,292768064599400474),(1366,60480052191267),(1368,62128917299273),(1370,60480052191273),(1371,3136198723250170396697),(1372,69826572509278),(1375,71335294313369449834823842),(1376,614082641869839596455638401188),(1379,292766964819337252),(1381,8389091381),(1382,1941629),(1383,72846082585455016682102953),(1384,16913006778),(1385,69825297080375),(1386,69826169856094),(1388,7584178212),(1389,69826370871355),(1390,6107603017),(1391,77078356066365883366899872),(1392,16040058942),(1393,6912884786),(1395,508960089106292761),(1396,12818833518),(1397,139654890127486),(1400,129758144053359),(1401,68725987065885),(1402,382836208453361689),(1403,508966136890007593),(1404,62128984006692),(1405,270248416993779748),(1406,53881573171253),(1407,15705358435),(1408,2089080),(1412,292766415130648614),(1417,16980385964),(1418,16980287660),(1420,1941693),(1421,571990141984759834),(1423,7382818854),(1425,12684599404),(1426,1486237360290619461),(1427,94015828377707),(1429,123156108107928),(1430,138552693104724),(1432,69826371133531),(1433,855786745685713044),(1434,60755311598650549368701076),(1441,7248453700),(1442,8389042205),(1443,69825498374175),(1446,140201960456276),(1447,1067481766225600674),(1448,8781713157804315213980),(1449,1139539911093215405),(1450,1153060608599883932),(1452,132507057873052),(1453,1058458075168858268),(1455,132507192090782),(1458,76775644937549720843518036),(1463,77380587593311189900656816),(1464,9335137974922652352688),(1465,12080619585),(1466,69826572542014),(1469,932356736383549611),(1474,614076294640320205283031974036),(1476,2066283061725517602838),(1478,65289853509024612403929224),(1479,100066833408057),(1480,1053968768857079918),(1483,864793395251372126),(1485,918840439406518426),(1486,1144052859521712196),(1487,508966138702258250),(1488,8855491099960185708638),(1491,1085498367852232860),(1492,8892402629444485013660),(1493,1459212463790161989),(1495,4464440855001540362265),(1496,1139513522210029631),(1497,819747501359702073),(1500,72846340749790159054356616),(1502,76473708635022402909904991),(1503,1071985916682657955),(1506,279255616248537126),(1507,139653010899039),(1510,1139516820879220884),(1511,1148521271623344298),(1514,1884259),(1515,5704671252),(1516,15435710514),(1517,1053947873505157184),(1518,4169256928723025199151),(1519,126458065084500),(1520,1035944468165574706),(1521,5704925261),(1522,864793395251372142),(1524,2039910),(1526,2251540603391880423469506143387666),(1528,58830784667689),(1529,1153060608600137921),(1530,1153060608600088769),(1531,7181320242),(1533,29319255323512129057988617),(1534,9445818463005819003055),(1535,13958232755725798699512176204006490130),(1536,2039862),(1537,77380587467214248959885384),(1538,77380587624847382743548010),(1539,8744810636617775857818),(1540,38386272807148185243189276),(1541,68726054101069),(1542,571989592027619350),(1546,3136212235698521317401),(1547,508967236401635369),(1548,27506124907062259125338139),(1550,62129789821002),(1551,737844302235972945069583220773),(1552,14315105791298295660616),(1554,53332622811209),(1555,77380144857964061660029022),(1556,314474552489445781036144640044),(1557,130857723322443),(1560,69825297129531),(1561,37480832969676653955743772),(1563,6107603012),(1564,10805321822),(1565,218259165700130),(1567,213860716535842),(1568,50033483751449),(1569,572019281995718711),(1570,1342104577746755623),(1572,544967994061987881),(1573,572019282264154167),(1577,16711008318),(1579,59378191736873),(1582,62129789739085),(1583,810731503931039785),(1584,2693476862731758125081),(1585,3136239257296285614109),(1586,382838407678042141),(1588,869299194237984938),(1590,46734747705364),(1591,8855491103255029473344),(1592,2064492),(1593,1917027),(1595,8523620431),(1596,314466089897888386106192527384),(1597,139101912670389),(1598,5704687635),(1599,6936804533563641110676),(1600,210473382687559193589367160860),(1601,136355146301539),(1602,25692551566076142780907540),(1605,8389091357),(1606,69826169856062),(1607,102266125508775),(1609,216059739791394),(1614,9372026982009962094644),(1616,128654940856372),(1617,14647093138680357363778),(1618,1966205),(1622,918840439003750548),(1624,136903762026520),(1625,1765480879427534878),(1626,38386973783413639350566940),(1627,572025879736836155),(1628,8855473099851636269140),(1630,106663500767381),(1632,959370087072440473),(1633,8389091373),(1634,4686035998008270086172),(1636,68726389317673),(1638,508967237542584389),(1641,69826572066863),(1642,1769969082939154453),(1643,1071985918628978861),(1644,8633941017688204460089),(1645,185272809914396),(1646,752701396169895883961522225160),(1647,128651384201310),(1651,3136257265096450080786),(1652,69826572148783),(1653,1139543212849717450),(1654,62129588052009),(1656,59379332751380),(1657,26106159122),(1658,14314907612571175788578),(1660,59380205002793),(1662,59929088639026),(1663,445903097857089556),(1664,382851051658977300),(1665,68725181661234),(1667,571987942693027887),(1668,292764765661839405),(1670,62128917127200),(1672,34156139193597961244655663),(1673,69826572460111),(1675,6107602964),(1676,1139516821349032106),(1678,1024077),(1679,6936818014670608359506),(1680,85232627959588627222331413),(1681,571987942693027871),(1682,1751970081485447198),(1683,3136320334183736295454),(1684,9187564034978299257016),(1685,846777347407716521),(1686,4685905389768638054430),(1691,3578961118364051087389),(1692,292768064398008357),(1694,5704925251),(1695,1139513522209980564),(1699,8523096095),(1704,4899495972),(1705,3136275286093304504340),(1707,69825095778335),(1708,8389140509),(1710,1121528812863496361),(1711,9187564039926101582008),(1712,17046552638),(1713,30789882634260),(1714,72846082535912671397879968),(1715,2804202359321729925138),(1717,10847144907794861588519),(1718,106115221594269),(1719,139100570427549),(1722,544968543952085028),(1725,8486367067301645451320),(1726,1153060609002479789),(1727,1067456478129332397),(1729,1116992771199557683),(1731,846777897162809395),(1733,34155032438498081972142108),(1735,106115020071065),(1737,56630352207925),(1738,8043739782374401204373),(1739,68726054035529),(1741,139104395993275),(1742,62129319616557),(1745,112162871140533),(1746,918837140670292132),(1749,131405465313438),(1750,1139515171880214698),(1752,99517682000020),(1753,14499649805324154191925),(1756,306275564543836180),(1758,572019281391706159),(1759,33852911673072115048087580),(1760,49515893021059882311932294552961187875),(1762,490928097672495149),(1763,572019282264203323),(1764,62129655504975),(1765,69825901084719),(1766,69825901109295),(1767,69826572116015),(1768,15906349181),(1773,69825498456095),(1774,11216124833512066236456),(1775,59929893904416),(1777,7248601156),(1778,959372836119945369),(1780,8523669551),(1781,7248076835),(1785,1071986469458370723),(1786,1144046262788341919),(1787,6936804533557734703141),(1788,6936804533558607257673),(1789,116558635663509),(1791,571992890495377446),(1792,815244452293714068),(1794,69825901371471),(1796,571989592027619366),(1805,1080969472074711093),(1806,7084387492799728959540),(1808,7822284280644410130516),(1811,837768498012176421),(1812,1080992568865448030),(1813,486445390309531676),(1814,6789217039383723155538),(1816,1004412131129745566),(1819,1121528811856863385),(1820,864788446912536744),(1822,1013423178809458849),(1823,571989591960371222),(1826,8486457146990639546420),(1827,140201558548671),(1829,756688308402659385),(1833,128655746826365),(1835,58829375496247),(1836,72846562344937564031951017),(1837,8634112153374935605300),(1838,38388006922696549814599710),(1839,83419460514522278003908626),(1841,9445872505651323117724),(1845,8707921659766498492578),(1847,15101239468),(1850,1139541563380416668),(1853,1058448727709048926),(1854,8670956115124821655739),(1856,16913006772),(1857,1035933475800924213),(1858,14698586284),(1859,9335137999664885350570),(1860,1085494517682479270),(1861,463901551501918253),(1862,31132976175410885589000222),(1863,32946032777861764011687964),(1864,38387527320874626991898654),(1866,105564391546937),(1868,139101912670395),(1869,112163139592379),(1874,69826572410959),(1875,846777897163497635),(1876,15704399981),(1877,126452360945775),(1878,131956831412335),(1879,1085497818096607445),(1881,864791192133902361),(1882,864791194214801465),(1888,56826302738952798155849876),(1889,16107020395),(1890,131948576784420),(1892,4464440851153048338457),(1898,869298094726373530),(1901,1148557009375371445),(1909,72846303896839356083912840),(1911,1035933479894753382),(1915,1080992565509521460),(1916,1135039063197188164),(1918,16108044356),(1919,7181205540),(1929,72846562344933714600403120),(1931,1121502422705283220),(1932,139653681234045),(1933,72846562344924367744917689),(1936,1062978718233108643),(1937,11476992165),(1938,869298094457921700),(1939,77379554359467530467483801),(1942,60480321019942),(1945,9740241199025571037208),(1950,131956831412286),(1951,1144042956668829732),(1953,1144046262451945540),(1956,9408924974858399916207),(1957,140201558532283),(1960,9297915686061095739445),(1965,846777897163530409),(1966,1135006073419169829),(1967,1144019870951653501),(1968,846776247090618516),(1972,873787398487720084),(1977,918840439003709588),(1978,8486340043503917580344),(1983,918837140468826260),(1984,4464575970687882510377),(1993,17114677347),(2000,986394983572717723),(2002,1144037463138140328),(2008,2064444),(2009,2064573),(2016,633893007081312119729128022171),(2019,62129789599789),(2021,102263104741439),(2023,105565599555694),(2025,8486367067297953923135),(2026,1053968768857079935),(2029,128658296528990),(2042,959372836052836505),(2045,8486367065098930667583),(2046,481941790480850997),(2047,6715371509697263091765),(2053,15704498285),(2057,855787295844212911),(2060,954862088324022309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready2 : fits4 (runProg 6 (evenMask 217) (bank1,get4 bank1 0) prog2).1 delta2 = true := by rfl
set_option maxRecDepth 65536 in
private def bank2 : Store4 := carry4 6 s2440891 delta2
set_option maxRecDepth 65536 in
private def prog3 : Prog := (q (q (q (q (q (q (q (q (q (w 0x15ac03d84610fed 0xda41c7866a8147 0x1dac1dd842b017f 0x1cf43d38aeb15a6) (w 0x44e56988ea81df 0x24920e2cbc71286 0x2ec2106c5511a3e 0x28cc13a876b1e46)) (q (w 0x6cc07781c5129a 0x404a077cbc7065a 0x3bc1c7829507be 0x234c00c80a3038a) (w 0x83417140a380aa 0xb3407c805904ea 0x7140778227045e 0x37941d0832d0366))) (q (q (w 0x234c00c80a30742 0x2bcc63c40a380aa 0x1ac4a240ef8772 0x250407781c5924e) (w 0x3be5e3876b07b2 0x12741db8c3911d9 0xcb4569876b0776 0x1e6c6c780a6841b)) (q (w 0x3bc3cd820c845f 0x3be5e3809d080e 0x3bc4a8822f0a15 0x274051867105de) (w 0x248a051c05511a6 0x3be19686970aa2 0x212c1af81e714cd 0x1f041dd88eb0a82)))) (q (q (q (w 0x1a9c5ba8c4b1246 0x24f46918d071a26 0x15f4393872b126e 0xe94469894301de) (w 0x19cc0518a4100aa 0x61c55f40ef9276 0x452106c94d03fe 0x1f3c33287f503ce)) (q (w 0x264c60689fd0d46 0x348c68388eb07a2 0xe942be832d1b0e 0x1d6c4d8820d1246) (w 0x250c1d280ef17e6 0x3be33988d30146 0x150c649808b1711 0x1fb444e89411a06))) (q (q (w 0x348c63b87d91312 0x361c106c9371a0e 0x248c10682a1017e 0xcb404e894301de) (w 0x15446986730032 0x3a141d08de480ab 0xd0a02ac0a300aa 0x15c01540a3871e)) (q (w 0x54c3c8820f1f66 0xae3388019065a 0x6cc4a08d031245 0x1a1474740bf8542) (w 0x15443ab875301ea 0xab420389411246 0xfe2077c0570366 0x2fc077420d84a6))))) (q (q (q (q (w 0x3b0205fc057067e 0xa3c072800900e2 0x28c07b842b028e 0xcb41c789ed07c6) (w 0x712051c78f00ae 0x1e0c2dd89410bd6 0x51c144803f0dae 0x1e3c216842b026a)) (q (w 0x27402b8fb106d2 0x6447448f7481df 0xfac01f88eb178a 0x28c07783bb07d2) (w 0xcb404e802b017e 0x234c02a86710032 0x534119402b8ce6 0x1e2c11780a70ec2))) (q (q (w 0x19c401583a50cfa 0x64196805500ae 0xd6410b86548057 0x12c409872d1636) (w 0x14045f68037009a 0xf446068d071a46 0x12e150899315a6 0x20202acd8311e9)) (q (w 0x38dc00e40a78b22 0x110c737401d81c6 0x1b3c2b481e2817f 0xa4c6ae83390522) (w 0x3be1c889ee81c7 0x3de398847b0101 0x89c390873f0e3d 0x1a4c42986650a06)))) (q (q (q (w 0x6b439880811d0a 0x3a14040413581de 0x264c475414d8e62 0x1a8c600872f1286) (w 0x2ba41b34191826a 0x250c330819101be 0x4d45af86a30e5e 0x7720c8c1ad01de)) (q (w 0x71632387250e86 0xb2c23288570b95 0x71401081370242 0x124c0b6822b044e) (w 0x1f2c3348f2111d6 0xbc34985390322 0x4d4366847d029a 0x1cbc39981ad01de))) (q (q (w 0x1a32010c7310102 0x842b4832f1a52 0x1cbc1c887310102 0x1cbc071868c8243) (w 0xe44398808101de 0x3a145708cd6826b 0xf7c01f83bb1286 0x23ac74d85cf1cfa)) (q (w 0x4843978135026e 0x3bc39880810b32 0x4d61c88e810243 0x1c244d0855f10b9) (w 0x6241da822b0592 0xe645ac84e11eb6 0x1d3c3d584971d0a 0x484397864b0666)))))) (q (q (q (q (q (w 0x15a407781350b36 0x8639880810042 0x27c435180f711d5 0x250449c889d156a) (w 0x3bc2cd868d0042 0x23fc3978c010102 0x1cc405387310242 0x1cc42d2868c8043)) (q (w 0x2dcc4a040818e5e 0x3574178889c814f 0x22e47408c0101df 0x2042b280f78106) (w 0x23aa090c7311272 0x3f5435180bf0882 0x1cbc4a188ff156a 0x4841bd84a71802))) (q (q (w 0x1cc404087330f3e 0xccc19a40bf913a 0x48444e81358c8e 0xbf40e1414d8102) (w 0x1e7c1bd887f0026 0x5c4600814d0332 0x2fc19784d1058a 0x5b60408121026a)) (q (w 0x2f146ca836511d5 0x10ac21983bb0246 0x21ec17e81c104d2 0xb140b88f2302da) (w 0x5340cc84d11e2e 0x2fc1d8832f0c8a 0xdec01085651802 0x20409081350f3e)))) (q (q (q (w 0x2b8a040c7311272 0x248a05fc2990366 0x8404089130ada 0x187c11188008243) (w 0x75a09ac45513a6 0x1e7c3228537003a 0x358435186ad127a 0x15bc39789430e62)) (q (w 0x250c2508be90242 0x53a00ecc010e5e 0x248a090c32f1abe 0xda41fd414d8102) (w 0x7419789130eae 0x5344a087311272 0x486397801d0242 0x2fa40108081017d))) (q (q (w 0x2fe09088b91802 0x4bc60082991171 0x2fc041801d0e5e 0x2fc4d18aff0e5a) (w 0x1cc404081b3003a 0x1254475401d8042 0x1cbc4a183bb07a2 0x314a040c7971802)) (q (w 0x1cbc4a187311d5a 0x21fa040c0810106 0x20407340bf95ce 0x2f1c4a187330e62) (w 0x20c3978021003a 0x20e79186648103 0x2274134819918c1 0x1d142bb80e3184e))))) (q (q (q (q (w 0x2ac449e82f30e82 0x1d9c3518ad51276 0x1cc449c887f1226 0x7449b8c01178e) (w 0x39e39789430042 0x357444e80130811 0x244c558893d01ce 0x21fc3988939178e)) (q (w 0x8400e89371802 0x3dc34640e78e5e 0x39c62089230ad2 0x1cc449c8935055a) (w 0x21fc040872f0042 0xda4192866481cf 0x1a8c3a987570cda 0x22740cc876702f2))) (q (q (w 0x24e45e38c011aba 0x250c00e80210e62 0xcbc04089410e5e 0x1d9a07bc0e71172) (w 0x38c1628f2315e2 0x1d5c336900b06d2 0x1cc45e385770ea6 0x1cbc4a1801d0042)) (q (w 0x22e419780811282 0x38b2071c0f701ce 0x15a40d9892317aa 0x8439880f701c6) (w 0x22e419780811282 0x1cbc0a740e381ce 0x3ba071c0e30102 0x1cc449c8c011962)))) (q (q (q (w 0x248a073c0e3013a 0x39c45c40ef80d6 0x24d471b80ef06ee 0x27404089410042) (w 0x204398868d01c6 0x12d460040818e5e 0x1cbc0408021178e 0xf8c24a401d803a)) (q (w 0x1c416340218f16 0x20611a8187063a 0xc0a071c6b11321 0x61430840e78cee) (w 0x1ab466986f681ef 0x4be09c8d8a8243 0x308209cca470ec1 0x2ef44ac414d8faa))) (q (q (w 0x2c54147820a829f 0x5e61988c7e82db 0x5e20c8c1850831 0x66603d8b150eba) (w 0x2d52098c1311c61 0x1acc4c441ad83ee 0x14d4095803e8367 0x1562095cf130a5e)) (q (w 0x192406041c38572 0x1bdc1098baa8183 0x1a945cf814918ba 0x1e00388388293) (w 0x71623c852d0959 0x6c19884c30351 0x6a61858aa08037 0x2c542cd81fd016d))))))) (q (q (q (q (q (q (w 0x166c49a40b78b5a 0x107403b8a3283af 0x2c540ff8b5301f2 0x237207ccbf50b36) (w 0x255a0eec90905f6 0x1ef413341e38cfe 0x84e030899e841f 0x244a10bc7e91311)) (q (w 0x76455840bf817e 0x116431141d992b6 0x7660ec8972844f 0x8ae28383b91311) (w 0x56a06dc0db06c1 0x3b406740ff81fe 0x38e439040cf808a 0x10c16a422f8cca))) (q (q (w 0x141c52587d48087 0x371469c89d08467 0x94e1488f26847b 0x1572133c79b13b5) (w 0xc6429a852f07ca 0x52c2ea803e84d3 0x2947378605051e 0x9d629b85631e92)) (q (w 0xb5a149c0371035 0x2c642d442958532 0xfa41f5803f082a 0xb0e00e89628573) (w 0xf7421687a50999 0xb260a9831d071e 0x10216ac7ed0115 0x27a40918151140a)))) (q (q (q (w 0x14d43d28acf139e 0xf1416940418a5e 0x392c17b419f833e 0xb8e402892e85af) (w 0x3a3a177c7f1019d 0x1d4c3ab8cc509ae 0x522178caf30bd2 0x5265cf80d7096e)) (q (w 0xbce14884170845 0xbde2738c771059 0x36aa17ec6c90e3d 0x19a43328df50a1a) (w 0x18742aa872c8617 0x3d41c54325889e 0xcce14884da865f 0xade31082b70ea9))) (q (q (w 0x13e200dc56b0035 0x3d8219ac6070a66 0xce603d875706d2 0x268c4ed82371489) (w 0x5445ac42378f3a 0xcac215433f8256 0x2dec00743438522 0x7fc333803f097a)) (q (w 0xd66331800f840a 0x341a1b3c00f06c1 0xeec5ba43778532 0x27d46fd8d3e86f7) (w 0x24742a9438b863a 0x381466184f88723 0xe8664583890733 0x62a1d8c3a50435))))) (q (q (q (q (w 0xe3c16582c70656 0xede1eb8dca876b 0xd9e331836706bd 0x274c0bf817703c9) (w 0x4520f2c4550c0e 0x19ec3b341159ad6 0xf3e14f87b8878b 0xe7c1efc4df174d)) (q (w 0x1b2c3478a8f1d32 0xd7c0ff8b14873f 0x97e3c3825e87c3 0x3d821f4c4d508b1) (w 0x113c2ef43eb80f6 0x33fa046c08d0516 0x45f643f98e4e 0x64fe82a10096))) (q (q (w 0x12e63d84b910d9 0x1d4a021c0470085 0x1453343fb9bbe 0x17620d0c1a102c6) (w 0x3c8c5e744098a42 0xaec07a80ac882b 0x10660be8cf90352 0x3422210c6ab1321)) (q (w 0x14340594425860e 0x1c5433486650252 0x12dc259899c8167 0x1106525822a885b) (w 0x3da20f8cda303e1 0x2ab40a444618132 0x7be10b81ee88cb 0x4ba0b5c16b03bd)))) (q (q (q (w 0x444070412f827a 0x77e02b89348223 0x2b0210bc3051235 0x339a182c01d07d6) (w 0x11ee2a7855100ca 0x6d610283ed0369 0x19920e1c78d0385 0x33e4460435986b2)) (q (w 0xfb657f8659114a 0x2f6223ec01d127d 0x2c642f944938392 0x3ec0ae8289085e) (w 0x3ee3c686cb0ab2 0xae473782530af5 0x2d6434981510c0a 0x1dfc12d82910baa))) (q (q (w 0x3ec723852f0f1a 0x25e4249415d803a 0x2d6420d8d6d1cde 0x194438d8723018a) (w 0x1e341f187370ec6 0x1cd4723852f0d96 0xae600e815d01f6 0xb1c0b88a5d1e35)) (q (w 0x154402c83af0826 0x104e1dd8bb30db6 0x15600e805515c5 0x104c29583a316b1) (w 0x1d8c0e48055075e 0x57429783e30e6e 0x24e472382b90f66 0x3ec365877f0e6a)))))) (q (q (q (q (q (w 0x3abc13a40558f1a 0x1563c682b900aa 0x1b2c02b83df0b6d 0x754035828481f7) (w 0x19240e98e01013a 0x1c6c11780850132 0x131432f8f690e42 0xf401d8057126a)) (q (w 0x4241b28471020e 0x110c73780fb01fa 0x1cdc1408d9b0d96 0x14bc2e9878d00aa) (w 0x364c41788e0807b 0x217a042c6271c8a 0x41c2bd80851ec2 0x1182042c01d0212))) (q (q (w 0x19b40428a3508ea 0x11c401e86630a2a 0x40c07e81090c0a 0x39bc0e480fb020e) (w 0x366c297803b0ec6 0x1e342e982810886 0xee36580550e6e 0x3ad446f82091215)) (q (w 0xd4568403d803a 0x1541dd803b1e96 0xd201dc1d10f1a 0x70c56840358f1a) (w 0x1b2c02a80350076 0x234c1508bd8806b 0x22a01dc7350e6e 0xb6c5e280330602)))) (q (q (q (w 0x282c27f83cd0d8e 0x218c3d8819d155a 0x8943e489a90fb6 0x1d4c64587570d12) (w 0x151446989411272 0x1bbc01d872b0a8e 0x15c49a87630ca6 0xce47587350e6e)) (q (w 0x1cb401dc29911a5 0xda43368366810b 0x2efc4a087570ea6 0x23fc01986cb07c6) (w 0x1d843178c7a8067 0x26634787870d96 0xe7c365810905c1 0x1a3c547865b0132))) (q (q (w 0xcc58040998d96 0x26463840338132 0x1ec467a40fb8cda 0x1cb423589b70a8e) (w 0x4260388b34820f 0x2ffa0aecf5111ed 0x2064208813d027e 0xa646ba81771876)) (q (w 0x1b1a0e1c5470a7e 0x6745568a0b09fe 0x746396819f1876 0x20e23f80830609) (w 0x172c5c284150595 0xda40418a131be6 0x250400e84070eae 0x1bc242824e8107))))) (q (q (q (q (w 0x17c43f287d51b7e 0xe141c187cd0f92 0x1d5c41a85c10b7a 0x21fc189813f153e) (w 0x152c4a0893717aa 0x24e4377847d055a 0xd404c80330e6a 0xfaa01ac057126a)) (q (w 0x1b2c04180351f66 0xd604c803301f6 0xd404c80a70065 0xbec2aa81d0806b) (w 0x1cdc43387cd11a6 0xe0c3a9860f0d12 0x194c3038757070a 0x24e402b89350ec6))) (q (q (w 0xd421a847d1282 0x1cd404c80330dde 0x161c08c804e806b 0x1fbc615804f8b02) (w 0x1a2430387c90e5a 0xe144f887530392 0x250449c87570706 0xd402b89350ec6)) (q (w 0x26401980fb0e6a 0x7432840338d96 0x15e00e873a806b 0x1ea2037c01d125d) (w 0x743d34083803a 0x29e00e89708133 0x25aa07dc01d11bd 0x742bc41d1803a)))) (q (q (q (w 0x75600e87ac83a7 0x2562104c01d1215 0x74454424f803a 0xa0600e834684eb) (w 0x2b02142c01d1809 0x7464142b9803a 0xb8600e8b8485b7 0xb8a0a7c01d029d)) (q (w 0x32b40c5401d803a 0x1d601880751ee6 0x24d2171c7031269 0xc1c47f43058b1e) (w 0x7421b3c8b9068f 0x7a423e439f99b2 0xe8e019894283d3 0x3a0eec1dd014d))) (q (q (w 0x192411f400f840e 0xebe3c58490847f 0xd5a1efc79d0a09 0x1e3c12d4357874a) (w 0x71631e81c484b7 0x15ca025c31d0095 0x190c03f4411805e 0xe9e3ce83a680ff)) (q (w 0x1972060c31d0181 0x8e46bf425d84ba 0xc1e18384f28473 0xbca18ec75b0c05) (w 0xf434f42f38c92 0x7662be81d88827 0xaf217ac2f506ed 0x142fc41a7834e)))))))) (q (q (q (q (q (q (q (w 0x34614d80d086ef 0x24d220ac4e50c6d 0x132449a441b8982 0x11862638934886b) (w 0x24d223ac5911269 0x165449a44858b26 0x124e2cf89348923 0x24d206fc0df1269)) (q (w 0x163449a40d981b2 0x12762d08934892f 0x24d2250c59d1269 0x162449a44a38b32) (w 0x129e7d08934894b 0x132a259c57d0bb5 0x15f407244b58afa 0x262be800881cb))) (q (q (w 0x16ca005c57d0015 0x1e2c1ab44bd8afa 0x4e63c5813886af 0xc721accdf306b1) (w 0x1cac027431d8b4a 0xfc614e83f0809f 0x223213bc27704f9 0x9f618688eb1596)) (q (w 0x14842f78c25025d 0x33345fd85f08983 0x3f1c60b848d0912 0x333479944898a42) (w 0x1f1c2f8812f027e 0x11bc26085c10fb2 0x305c37d826f0912 0x34e4083412f8a42)))) (q (q (q (w 0x3432083c2d3033a 0x1a040568459027a 0x20cc08389d10c46 0x11ac169819d0f62) (w 0x41e39685470a7e 0x21043da819b0f81 0x1f120cdc473107a 0x20ec02f87c1015a)) (q (w 0xacc239819b1082 0x17e68b854f089e 0x642137cbdb1211 0x30ec3e6419180da) (w 0x5dc0ce816688b3 0x3ea237c60903da 0x124c1d4447395a6 0x10f454544898ec2))) (q (q (w 0x202c30489bd14ce 0x27f44c4443d9312 0x5aa260cddb091b 0x1c20b5c36505ba) (w 0xc2261c0e50012 0x16fc17844c78926 0x132e6fd816a8993 0x7ba266c49d098d)) (q (w 0x79c63441ef8492 0x133e06f83608493 0x1b52029c0e500a5 0x265c2ef44d18296) (w 0x135e6cd88ea89ab 0xd82270cd170921 0xc3443f44e584e2 0x1f140a444e988fa))))) (q (q (q (q (w 0x2b646f1817702fe 0x784369807e8293 0x18ec324829104c6 0x13f42e2819a80ff) (w 0x1cb455c85410a86 0x9da0f0c6ad0c56 0x1bec7e38cd30526 0x2ac42e285c30eca)) (q (w 0x198a131c521080e 0x2b8c161427788c2 0x13ae2508b588527 0x13ce3b386f30bd1) (w 0xc203fc07f0c9d 0x198c22184ff8836 0x13fe27f86628a0b 0x1d9a13bc6dd04ed))) (q (q (w 0x142e6e78b470366 0x36a0d9c6b50365 0x106c138803f1d36 0x37cc3318461086a) (w 0x125c09240db8dbe 0x126c0ff87cb04e2 0x10142c58bfc824b 0x198a202c79b0ef6)) (q (w 0xb5471f449b886a 0x198a16ac98d0fb2 0x2ea425345098a12 0xfa253c0d90936) (w 0x9dc36f8271099e 0xd644ca44cf871e 0x143620d866886b3 0x10ca287cea70b95)))) (q (q (q (w 0x273c14786930c02 0x75a219c48505c6 0xd4c475451393d6 0xe946f2421f843e) (w 0x14b6137861e8a57 0x278a298c5c11311 0x2fda29cc6070d5e 0xbec46940bd817a)) (q (w 0x5e22a6c47d11fe 0x62416b41798756 0xb1c162807d0062 0x15341768c7b08fe) (w 0x21fa1d5c5ad08fa 0x3a1a2acc8ff0626 0x1dc170455d96be 0x1d7458a83db0572))) (q (q (w 0x1de34780b7011e 0x24da2afcb271b59 0x15a679f856593d6 0x234c49e83c716e9) (w 0x2d3c12e456d9276 0x3460380e50072 0x24f46e388ea801b 0x250a01cc8ff1276)) (q (w 0x15c604a856f8aca 0x24dc05d85bf1285 0xb8205dc5a503ae 0x282a2b9c2cb0312) (w 0x61c2b94577931a 0xeec2b745738596 0x1ec23f85711666 0x2c540eb85a50176)))))) (q (q (q (q (q (w 0x24dc05f88fe8adf 0x15bc76d85a5127a 0x5c4762893a817f 0x35ea2bccf7f1f26) (w 0x16b41d585790e6a 0x1ec58a817908fe 0x15e62b78edb017e 0x39d426281f9007d)) (q (w 0x4ca262cb5f174e 0x1dc04b83fd0016 0x23c0ea84c502b6 0x75c2598b150b5e) (w 0x12d42ae40778b4a 0x104412e834101ca 0x11fc2b88b5303fe 0x16940ea80bb00f6))) (q (q (w 0x23c2d685af03ae 0x161a208cb150af2 0x38414b44c58e56 0x10442bc80d381a6) (w 0x11fc39a8d7b162a 0x2c5405f807b02f2 0x23fa05fc3ab0822 0x3f2c47f40e18ada)) (q (w 0x97400441798aca 0x24da0fdc1fb06ba 0xd763b382978b7e 0x15a41dd8dad0129) (w 0x5c40eb85610892 0x16941f58a831e46 0x2ec03d847f0ad6 0x1a94232407b817e)))) (q (q (q (w 0x187c49e893901c6 0x24dc47f893b1d86 0x152c469873515fe 0x3b6c0ef80bf0902) (w 0x1ec2d28b150422 0x172a03dc07b0e6e 0x23c3ad80b700ee 0xef4083407780f6)) (q (w 0x104c47f82a101c7 0x198c2228b8d0022 0x24e447581110c0e 0x2c04b8937127a) (w 0x3b6c428873501a6 0x1642ad85cb00ee 0x75c05f83ab055a 0x16bc0ad85ad162a))) (q (q (w 0x23c3ad80b70b4a 0x181c071400b80f6 0x2c5400585728023 0x2c39b80ba8017) (w 0x1cd40698d7a8017 0x11fc1f5856f162a 0x2e1d5807b0016 0x2a03bc1611001)) (q (w 0x395c4aa400b86f2 0x1cb203dc8ed11ae 0x25e150808f9f26 0x24e205bc1ef1389) (w 0x15fc10f40bb93ca 0x31cc1b583c315fa 0x23fa05fc8ff11d6 0xd743b280d38396))))) (q (q (q (q (w 0x41e2d280e38aca 0x37e25380df16bd 0x1594088c3bb07c1 0x2c541ce85a502b7) (w 0x1d741f0416183ae 0x72e200876b0776 0x16d40f7c7391271 0x16941ae810702c2)) (q (w 0x4443b5410783ae 0x41e08389428223 0x1694083817903ad 0x58639a81079286) (w 0x59a0bcc5a5126d 0x151c61d898d02ee 0x7cc14c846b0e5a 0x1cdc3f487d911a6))) (q (q (w 0x4bc1b1897d0d62 0xc1c39a8bd51272 0x5e42e085bd1226 0xd2445c81df127a) (w 0x59e005810704be 0xa6429c819f14d9 0x24e46128a1d060e 0x1cdc489893d11a6)) (q (w 0x59c49b88b902c2 0x1694083825f06ce 0x2a020b3c8ff0016 0x1cdc0f441798d02) (w 0x59e0b3847c83e7 0x34442a381771315 0x3aa43968ad90c2a 0x87e14c8c731276)))) (q (q (q (w 0x15da1b1c73711a5 0x11ac39685470336 0x3aa40a4419b8532 0x66c1b143799276) (w 0x77c39a893917aa 0x24dc2e085bd0902 0x97c45c81df127a 0x16940058167020e)) (q (w 0x151c0bb800682cf 0x1cb456c861507d2 0x24f4639893b1dfa 0xc2428f8a6c800f) (w 0xa640cf85eb0bd2 0x77c1b1819f860e 0x1cd449c825f127a 0xd9c0b3893711fe))) (q (q (w 0x41c00588b90b4a 0x52448b416788fa 0x17042de819a8293 0x97e53685f08337) (w 0x234c0e783c1043d 0x24dc475893d1276 0x6e40e1421f91fe 0x35ec49b88d306d2)) (q (w 0x1bbc3c3854513ce 0x77c57f821f0e5a 0x16941b3842502c2 0x41c45c816712f2) (w 0xef460f41c38016 0x24e4469880f0476 0x297c5ec81771876 0xcc49e88eb06d6))))))) (q (q (q (q (q (q (w 0x22e40ef81c30ca6 0x2c4bc8161020e 0x14e412f400b82ce 0x23fa0b0c52102f2) (w 0x1ac40b0400b8016 0x2a097c607025e 0x2f72005c1070e6e 0x2c040834161877e)) (q (w 0xa741e7400b8016 0x24f4204893a820f 0x37ec60341679272 0x47405b417980da) (w 0x2a545ba86a71b92 0x18844e98216816f 0xb141bd838a823b 0x18241cd862102e2))) (q (q (w 0x85e0bb80b68387 0x124210fc62102fe 0x1a5427f436395ba 0x234c17d861286f7) (w 0x148c6c586fc8717 0xeae29f8be2873b 0x15421cec0ad0739 0x3740c1840d01e2)) (q (w 0x34b206ec53f0756 0x2c49141838bca 0xefc1b18912877f 0xeec5a98b1286c7) (w 0xf3e17d8b088783 0xe6c58981ff0165 0xf8639c856c8167 0x1da21cec84d0739)))) (q (q (q (w 0x1c40bc43e998de 0x12444f981fb001a 0x157a006c39b1626 0x241c48483e90776) (w 0x7ee4a183e118de 0x70e51481c311a5 0x34fc162833102f1 0x24ec75481c287c3)) (q (w 0x2c1ad88ff127a 0xf820e1c1fb1286 0x87c45c41fb8736 0x250c49d893d18e6) (w 0x269437380b6843f 0x87e1a4821e87c3 0x87c1f4cea91279 0x9ac05b41c38386))) (q (q (w 0xfae3058212843f 0x29bc50184570299 0x70c01c414d8dea 0x2bdc13981808803) (w 0x1aa405c44098dfa 0x1ffc42684090a46 0x3d0c53c844f0bbe 0x182456c8bf7054e)) (q (w 0x25d40e488f90cde 0x1004487896f1266 0x12042f2800b055a 0x2f205cc1c306c6) (w 0x2e401c896f0392 0x189201cc1c30016 0x14fc1ce84570362 0x1ad435985070faa))))) (q (q (q (q (w 0x2cc336869501d2 0x12441b184810bca 0x2ce49e83bf0072 0x1ce40d18dff11a5) (w 0x17ec3da40b98372 0x22740be84ab1396 0x22e41a389a50172 0x141c0d980371012)) (q (w 0x1acc35684910a7e 0xefc35689390d6a 0x1da2059c93d0166 0x23fc05980390782) (w 0x1ce40f4403988fa 0x2e639c838a8167 0x2e40d980dd0305 0x23ac1e186b50d66))) (q (q (w 0x2f639c88d28173 0x24f449180b905f6 0x23fc75680390016 0x250c23e80391f9e) (w 0x103c6ee840c8073 0x3a629f8e568173 0xe20d8c7990071 0x2fc45c41c39b36)) (q (w 0x6c40e18b970922 0x182449540bf9286 0x8be31f822e86c7 0xf0636484431625) (w 0x102c457836b1195 0xe2c52682451a0e 0x27f447f897903d2 0x2541d1838b97ca)))) (q (q (q (w 0x194c37786270782 0x2fe01c80bf0f32 0x24e41e0c53f1b25 0x124445c892311a6) (w 0x2fc01c87990016 0x10066838e90817f 0x2fc23e440b8a0e 0x1ee2208c739017f)) (q (w 0x1cb43ec82a91a7a 0x27f43b486090d7e 0x104e29f85070516 0x84a032c06519b5) (w 0x13842a78211089e 0x14fc03444459626 0x119637387c88893 0x179c235c4490756))) (q (q (w 0x129c69284ee894f 0x23ba235c50708d6 0x3882209cfd30826 0x104c4af44a7893e) (w 0x1adc2358e1c8827 0x230414d88f088d7 0x2bfc396841308d6 0x2c0d884a70a7e)) (q (w 0x6c60e184910822 0x23f429f8799024d 0x2bfc24881c30362 0x49e01c800b0822) (w 0x1b9c311844919cd 0x18245fb829d053e 0xe420d8c17d0a7e 0x250a0e1c29f19ce)))))) (q (q (q (q (q (w 0x3b40864127824e 0xaf40bb80490afe 0x2bf411e8aab06a2 0xa6c1b58a5f1862) (w 0x2f7c6cd88e90786 0x23f432987391252 0x2c3cc88b7068e 0x1da4122824a8093)) (q (w 0x3f4c47788bf1d22 0x26941d58444821b 0x91629f87991162 0xa6c1b58c1f14bd) (w 0x9141e188b90497 0x373452589890fd2 0x1bbc2488507021a 0x366c02487990ca6))) (q (q (w 0xe405f81270822 0xe623e894311fe 0x12639c80e11285 0x255205fc39b0ec1) (w 0x324c03440e1843e 0x344c13589891902 0x43618384f11bb6 0x49e46084a91179)) (q (w 0x2fda122cb2505b1 0xd3c0f689891926 0x27141c48ce90ed2 0x241c48488e5039e) (w 0x2da0f6c90318de 0x24e41f4862d1bd6 0xd6c56d8aff04fe 0x250c024893d1276)))) (q (q (q (w 0x9161228a6e84ff 0xd240b182150555 0x307425881210c5a 0x14b40f68e29138a) (w 0x241c484826f120a 0xd6c005827f11fa 0x12457f80391286 0x48601c89368093)) (q (w 0x58e24e84931cc5 0x8aa086c10d1171 0x16fc68b834d05de 0x7b60b18ddb1522) (w 0x7b41b386b3021a 0xe40ea89430d66 0x4841df893d0092 0x58c1b3810c83db))) (q (q (w 0xe40ea89431662 0x4841df893d0092 0x1a2024c8ff03da 0xa6c416410d848e) (w 0x1da40f082d1049a 0x282430385c50b86 0x12423e41d583ca 0x7b66be84cc8093)) (q (w 0x188210ac7390a99 0x138a115c6791a72 0x29b4292840d08aa 0x29e411587c904be) (w 0x23fc02486ef109a 0x34943b2800b1246 0x8ae2e185c50d7e 0x8ac3b483c70179))))) (q (q (q (q (w 0x68205ec8ff042a 0x202c4048c4517e2 0x205c01b843d0fd2 0x3cb46468dcd15b6) (w 0x24e435b8a290c56 0x23fc49d8c73017a 0xde09085c50b86 0x1cb205eca7908c9)) (q (w 0xa5c01b42159926 0x5ec31040378072 0xdc39c80d282f7 0x212201bc0371fb6) (w 0x33c1a640d395ba 0xdc4a140cf8aa2 0x182433c817a806f 0x30fc4e9837682f7))) (q (q (w 0x15043e48d671076 0xad477f422b8a86 0x1cb414f8ce70aa6 0x1b9c304826b187e) (w 0x205405c40bd817a 0x14fc0674247827e 0x141c126c7f1019f 0x4ca12fc5bf0882)) (q (w 0xfc0388cbd01fe 0x8a40fc83fd0596 0x125c1bd850503fa 0x106c63d849d094a) (w 0x9dc675849b0cca 0xdc34780390d92 0x124c5ad40ff8092 0x37c1cd8365093a)))) (q (q (q (w 0x1f5412341338d1e 0xf4c1c485010002 0x23a47108ad3108a 0x234449483c705f6) (w 0x17320fcc92711fa 0x254c17d82a1076e 0x1002114c8d711da 0xbec1508ad30b8a)) (q (w 0x1552123c8d911de 0x29c2137c72b1a7a 0x1f64137872d1d1a 0xedc3b585c30b8a) (w 0x9de46582fb0c0e 0xaa41538d3d0f69 0x4fc000427f8e56 0xbec7c08279081e))) (q (q (w 0x170c6e687d5102a 0x115c53642798b8a 0x6e40c480b90652 0x5d44e942b58422) (w 0x260415a42cb86ee 0x324c16588930312 0x1274018821104f2 0x2054396849318f6)) (q (w 0x17143e088410faa 0x3734260827f0b86 0x91c13b8be50c0e 0x7e404a82290ca6) (w 0x1bbc07f80370266 0x2e5c01c800b0092 0x9e602480370266 0x3a3416a8eb31c11))))))))) (q (q (q (q (q (q (q (q (w 0x170c2e285410a86 0xa841db876b0e5a 0x233447289050c0e 0x7e404a82791206) (w 0xe400580ff0266 0x3fe01b80490dde 0x1b24099c49d0a09 0x9e601b80490d1e)) (q (w 0x189c13c80950715 0x12401b86530dde 0x1474696427981fe 0x254c45e83c71b9a) (w 0x20d45f6427f91ae 0x1da4260804d1352 0xa642f08d370e5a 0xf1c6e6823d1c0a))) (q (q (w 0x23444948bdf116e 0x1a8c09942b59bb6 0x41a099c68f0ed2 0x3204396817f0bf6) (w 0x434303826b1926 0xa1c70287d91312 0xad40998ffb0792 0x3fc1b3827f1bb6)) (q (w 0x12413c800b0072 0x349c396410d806e 0xf643038e0504d6 0x241414c813307ae) (w 0x23f448188cd1166 0xd9c01b8049021a 0x9e4005803901fe 0x22bc74682d2821b)))) (q (q (q (w 0x1fa4303824b0e5a 0x91c361898904ee 0x25e45f28ddb13fa 0x3a32099c3670452) (w 0xb4c57e83891c0a 0x22cc47289050c0e 0x7e40998903119a 0x9e4086809512f2)) (q (w 0xe400580ff06ce 0xdc32980490dde 0xdc1d18048812b 0x4f41b7840c81ff) (w 0x25604a80fe821b 0xd940ff849d0061 0x1a3c06f84931d32 0x4ce0f7809481ff))) (q (q (w 0x1f245f188350c81 0x4f63ea87e1190a 0x127424980310422 0xe2408683d313fa) (w 0x7be15680ff11d6 0x225443b84930095 0x20416b41f981fe 0x1d7401882c50312)) (q (w 0x1a8c24d849d0926 0x58c024868f15b6 0xc4c0fc82ed006e 0xdc04a81ef0622) (w 0x4cc1df81210092 0x376c6e68c80812b 0x8f469b826b13fa 0x8f409e41ef9162))))) (q (q (q (q (w 0x27f426087e90496 0x7bc1c483d3021a 0x484099809506ce 0xdc07f8653077e) (w 0x3fc47540958092 0x12401b80950786 0x25623e88ff1286 0x14fc08b84e709f5)) (q (w 0x139c12f84fa81ff 0x16fc61885bf0a7e 0x1bbc00589230242 0x25401b86530092) (w 0x3fe2df80fe821b 0x2c08688fd1206 0xdc32986ef0072 0xde4a180950092))) (q (q (w 0x2bc57b851715bd 0xb1444d8179016a 0x19b41cd81fb1a7e 0xdc3cc892d05d2) (w 0x2c4a01cc00b11fa 0xe6c01c80a50fc6 0xa8412c4039806e 0x5c401c88eb0093)) (q (w 0x24ac49688d115b2 0x1e241d687630016 0x14a01cc0370f32 0x36b41b283f50012) (w 0xe6c589822d13e6 0x2372004c2e903be 0x1022029c9691cae 0x13543ff884d0a46)))) (q (q (q (w 0x256145860915b2 0x10c688811b1315 0x236c10082a11512 0x113c0298dc9012a) (w 0x1544145854f0756 0x260204ac53f153a 0xe7c56c817103ee 0x1794156809503ba)) (q (w 0x2447582e90cda 0xe43cc8789075a 0x1bda04ac03703be 0x9cc1ce86fd09ee) (w 0x33406580c90f62 0xeac1a6844f01da 0x1544029828b0a9e 0x179404a853f153a))) (q (q (w 0x2447582e90cda 0xe43cc8789075a 0x2332029c03703be 0x23ac02989071cae) (w 0x1e643c483ad0012 0xdc0ef80390a7e 0xd4c066820e8073 0x14e150816110b6)) (q (w 0xe601b87370071 0xe404ac5ab0359 0x397a01cc0370f12 0x213c3dd86290fce) (w 0xeac2a7826f089e 0x2962cb85270e5a 0x14fc3048d17153a 0x2424496896911ba)))))) (q (q (q (q (q (w 0x26e469f40af92ae 0xefc29f8ad902e2 0xdc0ef82ad015e 0x1f6205ac0390016) (w 0x2394064c4210566 0x1ec46581cf064a 0x2b643378a6f016a 0xab405783bf0a7e)) (q (w 0x2c01b81df0072 0x9bc67e8d10816b 0x12ec42588470f82 0x113c0b580c70b0e) (w 0x1642a783091a7e 0x23c468b82b30736 0x241c4aa88db073e 0xefc1d5853f016a))) (q (q (w 0x77c01c82ad015e 0x32205ac00b006e 0xa8415488cd0f72 0x113c184866f17ee) (w 0x2622063c53f0a9e 0x32606e8cfd1a22 0xe7c10082b30542 0xc24063890711b6)) (q (w 0x2d41a4828b00f6 0xab405783bf0a7e 0x2c01c803703be 0x1e0407e816a80f7) (w 0x2be1cd80bf1402 0x23b446580a50aa1 0x29629f8a9d0c12 0x14fc30483f30e59)))) (q (q (q (w 0x77c37780a503be 0x29cc47240a5806e 0xefc29f80a5119a 0xdc0ef8609055a) (w 0x14fc04b40a58072 0x29449588db11e2 0x1e1c05781df0016 0xda03dc03700f6)) (q (w 0x1ee03d80a58e6e 0x24da05ac735006d 0x2f5431040c78072 0x17c29e862a8197) (w 0x24e449e83090d06 0xeac54e80cb0c32 0x5c405a853f0a9e 0x31c2a880591a7e))) (q (q (w 0x1ec01981df0a7e 0x17e47f83bf006e 0xbec15080111699 0x24b447e88d111d2) (w 0xcc15681df124e 0xdbc1b687c88023 0xf3c021805319e6 0x115c22786070c1a)) (q (w 0xa842a785510e5a 0x235c47681f505f6 0x322021c53f12ae 0xc2447583f7077a) (w 0xbec29f82b3127a 0xdc0ef80330086 0x2c00888ff11a6 0x17c01c803700f6))))) (q (q (q (q (w 0x14c2008c47d014a 0xeb400440398b7a 0x24a2004c7890f32 0x10e49588d11ffa) (w 0xa7c241817311b1 0x10c224872d0532 0x7aa02fcaff0087 0x2c0e4805f1b36)) (q (w 0xdc45c81df0ec6 0x17e05a8aff0022 0x2c22011c7890045 0x23bc1b583bd00a6) (w 0x182c303890511b2 0x72449e872d0c1a 0x17c019802312f2 0xd1c0ef87630016))) (q (q (w 0x2d400880371172 0x2b1a011c0370e6e 0xa4a029c17f06fa 0x22e407d82990e6a) (w 0x8c037853f0022 0x1cdc01b81df0016 0x2bfc0424023806e 0x4445c80b50392)) (q (w 0x17e01b800b0ec6 0x182c10983f9057d 0x1ca41d58425134a 0x2374183845c80f7) (w 0x269403d872d0532 0x4bc0cd819e80f7 0x2f7c494892d00a6 0x14e49388fd11a2)))) (q (q (q (w 0xc0a03dc53f00f5 0x181c715831b15fa 0x241468b854f0532 0x14fc1d5807b119a) (w 0x77c39a80530892 0x17c01983671172 0x8c01b800b0ea2 0x1cb2011c0a50022)) (q (w 0x112405e40538386 0x1f740ce8dc080bf 0xdac0568ce71336 0x38ac6ce8c7d0a9e) (w 0x8ec303801d034e 0x1bc29f829918c6 0x1cdc16180fb03d2 0x8c10480b5014e))) (q (q (w 0x2c0ef80111172 0xa6400e407b806e 0x2c39b82c301f6 0x2d400888b903be) (w 0xdc03d803303a2 0x22c14a400b8046 0x17aa008c7eb1312 0x234a00ec5c1021e)) (q (w 0x3405f40239896 0x16ac00589a30f3a 0xde11b8630801b 0x8e47580231275) (w 0x124471407b927a 0x34475807b12de 0xdc00589a30b4a 0x33a42e8400d8016))))))) (q (q (q (q (q (q (w 0x1841fc84aa806f 0x1cb44c489cb1246 0x12645c82990a3a 0x12203dc53f1245) (w 0x12603d8ea51b9e 0x24f2042c9a30015 0x3446981e90092 0x364a185a50922)) (q (w 0x32024c66f07c1 0x296c0a6400d8e72 0x373c49d83e907b2 0x24f449180bb11a6) (w 0x342d285e506b6 0x5c41f480ca8117 0x22c006800b0c62 0x2d61ee8494814b))) (q (q (w 0x2c57e804911e2 0x12403d84908093 0x22e457f800b0f3a 0x169404580a5127a) (w 0x2c4d18943001a 0x24ac19d8b74801b 0xaf4110838c8093 0x101c3a880610956)) (q (w 0x14fc061408b8016 0x14ec0308cf2814b 0x95a030c45518da 0x227205dc32d02a6) (w 0x28458a40bd98be 0x23b205fc00b0143 0x16fc0eb40c38bfe 0x2fc063cba10186)))) (q (q (q (w 0x30944d440bf801a 0x31dc2df89890276 0x147437382f503ae 0x230c444891b12ae) (w 0x32600688dd12d2 0x2cc404d821715b1 0x2c448c40cb8d4e 0x49c10880cb12aa)) (q (w 0x341a481d7162a 0x3405f80c9018e 0xe540ad81d68163 0x234a05fc00d0016) (w 0x15943b280c78226 0x32e0eb80c986ba 0x2c6058800d017e 0x4143b2803b000d))) (q (q (w 0x152c1ae85651172 0x2fc0eb800d0902 0x1e00580a10162 0x75c003800d0191) (w 0xc40ff8124800f 0x2c24e84930d2a 0x235c01b88ec8077 0x3d6c1bd403792ae)) (q (w 0x2c19583a5093a 0x23ac32686a30143 0x287c2658a328163 0x2ada05fc00b074a) (w 0x22f44dd82991a02 0x3360f488d71106 0x33c3b387f10365 0x3342df84e701fe))))) (q (q (q (q (w 0x248c01d80cf8a7e 0x194c003800d0692 0x249c29f80cc81bb 0x23bc35681d4819b) (w 0x2c20388f31162 0x63c13581a281f7 0x22e446987651246 0x1ab43ec8807018e)) (q (w 0x33a432683891a26 0x32401b893d11d6 0x7a40dc80dd12f2 0x38201bc007001a) (w 0x255404d88bd0dce 0x8841ff40c992ae 0x12645298ab70276 0x236c44388c10532))) (q (q (w 0x321206ec1e9152a 0x4ec3b382210d7a 0x19c5298089156e 0x230c44482990932) (w 0x7a406e88dd12d2 0x19bc373821e81c3 0xbd46b18d26821b 0x182414c80670e5a)) (q (w 0x23744b488c31112 0x43449d410f83d2 0x17142e1810f1172 0xd2449180c901c2) (w 0xdc003800d03d2 0x126024892c8193 0x170c0248023021d 0x3245d080c30b8a)))) (q (q (q (w 0xde0068007006e 0x26541dd85650075 0x1c05f8a331bf6 0x2c01b832b001a) (w 0x452024c0c7000f 0x382460682a107a2 0xa5c05840bf9886 0x1240038037001a)) (q (w 0xdc0038022806f 0x272c20c4007927a 0xa6402d80238faa 0x21f480c850b07b2) (w 0x33446888b71136 0x3a941dc876b019e 0x37ec1da40379766 0x126005899516a6))) (q (q (w 0x12406780371259 0xd2473d876b0776 0x1c00681cb0ca6 0x22f457a88a0806f) (w 0x12646b89271106 0x348c68980230a15 0x21f480c829900b6 0x8e6de88b71136)) (q (w 0x36e43948af919cd 0x4ec0d48d6300b6 0x21d4449806702fa 0x16e5d988d1115e) (w 0x21fc44e8af51171 0x2ecc024805b0046 0x8e00681cb000e 0x2d4c1b2841d0289)))))) (q (q (q (q (q (w 0x1274249803103fe 0x126005839502c6 0x24b44618af51111 0x12401188dd114e) (w 0x8e00381cb006e 0x8c006829703ad 0x227457a887e806f 0x1c01b88b91246)) (q (w 0x19c5eb81a880b7 0x234445788751126 0x16e003803700b6 0xdc02d82970091) (w 0x1062011c00d0046 0x116c45281a919aa 0x2a5428582990faa 0x16fc0938ea51662))) (q (q (w 0x144c0eb83d907ae 0x8c5d9800d0126 0x2bd44434037800e 0xaaa024c10d114a) (w 0x188432c817b02ea 0x22446508dcf0cae 0x327437488c11dee 0xdc49180dd0092)) (q (w 0x8c04983491766 0x22ba01bc007001a 0xdc024c8db1ffe 0xde49e80070046) (w 0x344c2df8a6b0e99 0x1a9c16c8a6f0cde 0x16e45088a5152a 0x1a9c1dd82491389)))) (q (q (q (w 0x8c005893b16ea 0x144a011c93d006e 0x3401189370462 0x2d1c126850a806f) (w 0x272c0c982148163 0x6cc4918087113a 0xa841e883890002 0x23ac3268e09181a)) (q (w 0x340118037126e 0x24f446980071766 0x8e0068936800f 0xe540eb85bf0221) (w 0x16fc05840378016 0x21c01b8922810f 0x234c01d83490046 0x315c2438016806f))) (q (q (w 0x2b401381c70dfa 0x3d4413838d043a 0x5f40d487d51aea 0x101c3a882990a3a) (w 0x272a00bcdcf0016 0x324c034872d0116 0xbda013c29904d6 0xee2df89eb0772)) (q (w 0x2714546815f016d 0x41404d88bd0dce 0x16fc66f408b92aa 0x914460409b8116) (w 0x2624413884b004e 0x373c5a387d50f82 0x75c49180b19a26 0x341a4808b0136))))) (q (q (q (q (w 0x236c08688ae8117 0x26c0eb89230116 0xdc1a4800d03d2 0x26e3938c6c8117) (w 0x16456c8919023a 0x3fd451981711246 0xcdc045802b129a 0x22e01b80070016)) (q (w 0x3a94676801711b5 0x16c0eb81e9024e 0x236a00bc3490a96 0x7a4093808700be) (w 0x16c058804880b7 0x7a404980171246 0x26c4e940178692 0x16456c89191256))) (q (q (w 0x25347fa8a3302e2 0x22c00b802b065a 0x1c04e800d0016 0x32c00bc93d006e) (w 0x44c94037801a 0x23b4691800187a2 0x21c19d404991ae 0x1662df89eb15a6)) (q (w 0x2fc458802711d1 0x1f6441387f1100e 0x373c69187d51312 0xdc02c81b91a26) (w 0x1c04e89790092 0x9e006801703d2 0x1a4396806101a9 0x35d403984ab17c6)))) (q (q (q (w 0x389c5b288951162 0x25e43a88027026e 0x1c04e801703d2 0x2bea013c037001a) (w 0x9ac640837302fe 0x319467483891a26 0x9c46588af11a2 0x7a44bc8049006e)) (q (w 0x34003809d002e 0x23b41508048804f 0x6645fa403791ae 0x2b7405040498016) (w 0x12449389930d46 0x245401b82ff1142 0x27400688d711da 0x1c013802b002e))) (q (q (w 0x14ac00540378016 0x23a450b88e68093 0x201c05f801500b7 0x1f543ec87f10f86) (w 0x344c5a38dcf1312 0x2a740ba8c9280bf 0x23a447380619386 0x373c02f89890002)) (q (w 0x344c04e8059168e 0x2b2000c00b0056 0x2d0c2ab85f101e2 0xe2422a85210faa) (w 0x232c46888cf19d2 0x5c0248d130002 0x2c00380270056 0x28444e4001806e)))))))) (q (q (q (q (q (q (w 0x5402d89930d46 0x2d1c6e787d50f86 0x404e805905fe 0x1c01580491a26) (w 0xdc00b80270016 0x540de89c280b3 0x14843ea848f0f86 0x233c674838908aa)) (q (w 0x344c02c88cb11a2 0x27401b80010092 0x1c013802b002e 0x9c01581b70016) (w 0x24f4003800d0016 0x1e7558b308003 0x207c5a980d9098d 0x145200ac00b07ba))) (q (q (w 0x244c28b893908f2 0x351c01f8a1d0bde 0x1ab43b5882d0216 0x3c35186b50d66) (w 0x2cc42df84b3040a 0xf7440f80151a32 0xb3c00584070692 0x1ce400381d6801f)) (q (w 0x2ae200ac0010046 0x23a439c88ef01f6 0x340008023001e 0x10fc57e400f802a) (w 0x2f7c3b38a0f1202 0x1f5440a8cb91252 0x33a41c487d9107e 0x78200bc8b71a26)))) (q (q (q (w 0x2f5445c829b03ca 0x6e420380171272 0x5400781370e72 0x4006800b0046) (w 0x79c4e2893a801f 0x400583dd1a32 0x1ce4475800f06b6 0x68450440158002)) (q (w 0x24e4403884b1276 0xe2468987d90f82 0xd6c57f8b3119d2 0x5409b81b90e72) (w 0x3c00082cf001a 0x1c266400f8046 0xe9469587390046 0x560058001001e))) (q (q (w 0x10dc028830b05d5 0x127403640179e46 0xeec00381d7002e 0x5439c80231e7a) (w 0x3c18c8631179a 0xd72003c0010016 0x124c03881690d46 0x2f34006804b030a)) (q (w 0x425c86950c62 0x10d200ac00b074a 0x62c0178669097a 0x1fda00bcf2300e2) (w 0x5c0c3866909be 0x11fc34a80151e46 0x2f341d2800d0972 0x1c000800b0c62))))) (q (q (q (q (w 0x2b6449d4007801e 0x3c318800702e2 0x250c49e80010016 0x300a003c7350003) (w 0x59c2a5800b0292 0x4e433688b90f16 0x40ef800b0ebe 0x12041bc8938801b)) (q (w 0x22e40ef8937001a 0x2c3af80070a96 0x254a006c5a50002 0x77c46b89270782) (w 0x42007c0011172 0x310400e89391b66 0x2f84469830918fa 0x1d8c0e4802112f2))) (q (q (w 0x7a400588b903be 0x10a007c001001e 0x22e40ef87630392 0x4007808515fe) (w 0x1cb2006c00d000e 0x1d8c3af800f8392 0x10b2008c0010016 0xe42c2835306ea)) (q (w 0xcf43da8c19079a 0x11bc74580d70a8e 0x181c14c872d0c2a 0x4e4010866d11e6) (w 0x444b4800b03be 0xa6400389610c0e 0x7a400088b911ba 0x24b2008c00d12ae)))) (q (q (q (w 0x181c0088015939a 0x237414c800712c2 0x40ef800d1172 0x258430380150b4a) (w 0x3446e8299000e 0x1cdc00088b903be 0xebc18e40078002 0x35b2006c00b13ba)) (q (w 0x4600580070656 0xcac00882390061 0x4003835713ba 0x25f45c840118016) (w 0x3418c87351276 0x2c00080070ebe 0x26643c0400d8022 0x19b439a8bd90e52))) (q (q (w 0x12f43b181c913ba 0x41ab81df001a 0x21d2006c0070016 0xaa415388d108f6) (w 0x72405d872d0542 0x2bfc31888eb0422 0x25400485a51626 0x440068735046e)) (q (w 0x43b1878b000e 0x2a5405340018016 0x1b2434785108013 0x10ba006c00b0f36) (w 0x1a6c266401184e2 0xf9c21840158912 0xcdc1d340178296 0x235a00ec00b02a6)))))) (q (q (q (q (w 0x3fc45e89530782 0x254c08f80a88047 0x423e40279662 0xe60008b00806f) (w 0x10e01b8a490015 0x10c5988027124d 0x21439c800b0762 0xf745174027806e)) (q (w 0x1260058321072a 0x1c84327850319d5 0x1a3c00582910f36 0x9c244404b810a) (w 0x1e6c347804b0d46 0x9e01b80490016 0x56005879b0029 0x12e005879b16dd))) (q (q (w 0x1e6c025818d0751 0xd7400a404b8016 0x18fc0254051806e 0x12e00583210522) (w 0x14418f8117093d 0x9c00a804b0ec6 0x27aa028c0370086 0x28441d48a2f0776)) (q (w 0x24a454e89170c92 0x5403d805112a6 0x2c19082910f36 0x14601b804b0086) (w 0x2bf445c83a51bf1 0x12419088eb1226 0x54491807b15fe 0x12c005805107be)))) (q (q (w 0x9e0218027006e 0x284403f83a90415 0x2c148879b0c92 0x12600a80368087) (w 0x1bbc02480231245 0x341d88653004e 0x268c00580371492 0x10c202400d8016)) (q (w 0x40c5b881231402 0xe9419589e90686 0x8e00582910f36 0x10e46d8ad311e1) (w 0x234c6398aa91171 0x8c0248a4900f6 0x9c3b180370016 0x49801a)))))))
set_option maxRecDepth 65536 in
private def delta3 : List (Nat × Nat) := [(0,16980508793),(1,449219581772658368276835742474102397698069),(3,139104328515705),(4,1080933737611223134),(5,2072768),(6,139103992881279),(7,116556689063986),(8,77378853383192730242777248),(10,16980516954),(11,77379554359465331914047647),(12,905329640121639065),(13,67707705116723724418359449),(14,1139543211976761497),(16,140204712665275),(17,76776124683520917340856489),(19,139100503220351),(20,224855228514332),(21,7416460412427028340857),(25,17114734827),(26,128108541313192),(27,2072816),(28,17114833136),(29,4685909893918155554870),(30,105565331324985),(32,72846082607973014214877320),(33,8633913996090842890334),(36,139103254683775),(39,10404373525824100786204),(41,29621818896375254859661340),(42,1148550411903049921),(43,17047535798),(48,216059739709481),(49,4611938249146934468633),(50,12433488353432959131669),(53,68725584338968),(54,954852741670437013),(55,14228062292),(57,382851601817575460),(58,7527145386516227129506),(59,22971509263769393049149468),(61,14227824723),(64,7158160958848528326809),(65,1157564759124213952),(68,4685725226541284319257),(70,117574825174547226683916347),(71,140203436687410),(75,1148546553343336503),(76,1157564759124345056),(79,1085496716369977517),(81,77077913200373682459181209),(82,76773652301836755575414839),(83,16107110512),(85,441402796966076469),(87,9445872508951871316149),(89,15503622201),(90,1153060605781303479),(92,752701396206816400304110895136),(94,810740302104961081),(96,72846082571938719637774489),(98,9445818464107142906029),(104,17780250048674413874782528021603778578),(105,831929559901816493047213047884),(108,102814874558554),(109,71939794188746145781997658),(111,8892393622245230207066),(113,1008911881862111323),(114,878288799226093659),(115,2515288694122498464641720684789796),(116,481935193612443703),(117,1135017065582338117),(119,116556621897752),(121,8389410861),(123,869297544567791779),(124,9335110964320407085237),(127,4685977456161118183509),(128,101167217778845),(131,218257487732787),(132,4077244706686494667585091468992662),(148,76773873942032803559751850),(149,5192893617573557325512256091717806),(152,122608902725799),(154,242661940177835235316827701276),(167,9335061424720076275807),(170,15121631797828659573042212750714118162),(171,2064497),(172,2064624),(174,9297996775047603691573),(178,56630352330787),(180,1071986469458518211),(182,5192923329040751763448861061218456),(189,7181017129),(193,8301606839804158656542),(198,1153054011328929968),(200,64079820763150776181948568),(216,481935193612394537),(218,72846562340409222574235817),(221,138554572750906),(223,3542202753600092225566),(226,8892371093803075444872),(228,14228111443),(232,15704457322),(233,123159866671256),(235,16980287578),(236,76776087785529166401331273),(237,7121271975399778410646),(239,2089050),(241,1080987064260730976),(244,12215287865),(246,1153060609002479706),(248,8744716069821694279861),(249,17114234937),(257,4686017986905946644521),(262,131953275003048),(265,25692477869176789232009237),(268,562984042241605677),(269,1139543212648046780),(275,97926607328967565196673060),(277,255045269911689228128090398748),(279,42540184515162581979711451554041561262),(281,14352138903129663479854),(287,8892235967670164725913),(289,571987942156083236),(295,15033368672),(297,77380144799395826833367193),(298,954873084246294680),(301,9408924968810616201385),(302,1144017671995867295),(304,12175328522440708546626),(305,58335356778360669011959848),(307,1139543212715155637),(308,8892344068356080853173),(309,46733002711075),(310,53332622712861),(312,113262651236539),(314,11275272232),(318,9297996766251309277237),(320,864792845495894168),(321,131955623436372),(322,9445872493555956514922),(325,5503410211),(326,9445809449759787311264),(341,2576101250941131395784070798860322),(344,563009330606399525),(347,563009333626347573),(348,64382384290980105672786084),(352,8892402623947866644649),(356,68009198638809090744451225),(365,15704457315),(366,103366643802266),(368,58035154771588933066358932),(369,15100903514),(370,959367338091905177),(371,8892344063958369771673),(376,4686035998008270127156),(377,596758131850810791253706711209),(378,572023676820955183),(379,38386973729379790610677806),(380,9408979020801700700329),(382,72846488553457669969150128),(385,2515288684753323362628344580816932),(386,122059347935322),(391,1058449279075852442),(403,9372081028500267262014),(407,22971952030670855738851349),(409,72846082535912671599206553),(410,4686036001303449288732),(412,959366237774880893),(413,9371900854832250650687),(415,42540184515162279379141498246058590369),(416,1144028117692047542),(418,869298094726373546),(419,105561236906037),(422,51683154108442),(426,37781736065328029788094490),(428,71939794188725254859743413),(430,123153826037851),(433,128657088340052),(435,105565196853305),(451,8389042221),(452,69825498406943),(460,38388006922706995577602076),(464,572025879065796667),(465,16175161470),(467,9335137992515241050272),(469,6107603021),(472,1139543212648046773),(473,8892344059559786389657),(474,7121285485099551572116),(476,8523595823),(482,4686036003505828175902),(489,69825901060143),(490,68725181620297),(493,8892389092256921264297),(498,113262651236535),(501,29924050324257314389114901),(502,70730646760470012400336938),(504,25390246369237135664635928),(507,12483739699),(509,68725986926624),(512,2576143350272859703855555109339166),(517,21103766325435267763936399976200331314),(522,9445818445961240764478),(523,8892389116999288594608),(525,129206375243866),(527,8855504614607761612969),(529,959378883769442473),(531,596756921522908011636685324451),(537,633898146565729612830996865114),(538,129206240960602),(541,9371765728147974070329),(545,1085498367852109997),(550,92367097372725),(552,9371765736944067092537),(556,3357681261968605069340),(560,129206509461594),(561,70126220906305177406480579),(564,1058448729051619482),(566,9372081002115880681535),(568,1058449279075770522),(569,819724959223627835),(570,15101239386),(573,3136315811891605872658),(574,120),(575,959370087005331609),(578,15101173850),(581,101553901350688712183808008),(582,1765480877078724638),(592,14295474266),(593,14295867482),(602,927853687049044059),(606,1008922878455021659),(609,54709723211336026663592027),(610,50032745537562),(612,4686035998008068800564),(615,71335294367415394142429274),(616,8892407130847639511201),(619,139104395993146),(621,72846082535912671599263897),(622,12885925941),(626,927847638728401050),(627,8523620383),(628,10201014325),(629,1085497818096509018),(631,69826370871343),(633,72846488539916077781229662),(636,38388006922696549210505244),(637,314470623812604961912840142878),(641,123159329726664),(642,72846562344939210748952666),(643,69825095802911),(644,596759038729742038647629684905),(646,1062978718434410586),(647,64382458077957500022628501),(648,77380144857966264375058601),(652,572013784102199369),(653,16107151469),(654,572023676820955167),(660,382851602958426140),(665,69825901379663),(676,32946807676230194952519724),(678,12886392889),(684,105563317805113),(690,123153825882174),(698,16913350765),(715,58829375463459),(728,571987942558785577),(741,959373385405841557),(747,633898146676459634463287673025),(750,571992890830946335),(755,14352138905328686735406),(758,8670888555083097137327),(762,1917053),(763,7158151941202839290006),(766,1085497268340842666),(775,222659493765164),(778,58829979541554),(779,72846082535912671397937305),(781,490946789235949621),(793,1013427026294808729),(797,8892235973167320187033),(835,1013427027100213401),(838,139654890127590),(879,1062978720179380399),(883,7181082669),(895,72846340749793457857699976),(940,8389140525),(957,1144028117624897718),(972,139104395993269),(985,8892344075503443386521),(988,218257487577106),(991,220457182003228),(996,213310356422684),(998,217708402933788),(1000,222656205258780),(1001,69825900961833),(1002,213860246470686),(1003,131954818129992),(1007,72844901930781155104465056),(1019,918840439003775129),(1021,23576414872910430543773720),(1022,3318049),(1048,59380540481577),(1050,463924093101023257),(1051,3252549),(1103,128658296160306),(1168,1144030867007455301),(1212,102266796671027),(1220,215509513912350),(1221,2877989338365145890834),(1226,869299194237984922),(1233,139103993340097),(1234,5503361059),(1235,167680623869980),(1236,216059135492124),(1247,1076469725167837367),(1248,68726859587658),(1249,5704851492),(1255,112163139592373),(1256,7248601124),(1257,53881774612516),(1263,58830784970802),(1268,77380144655277889508679840),(1269,69825498669118),(1270,1148524020402397338),(1271,2064618),(1273,130304276013204),(1278,8523472958),(1279,9371950397727291392174),(1292,1024113),(1316,139104395894977),(1318,33854018603831621241389086),(1322,8389140533),(1323,1024107),(1324,46734747541529),(1329,265743167897444377),(1340,7181344845),(1358,5704925257),(1359,53332622712857),(1362,270246767524913172),(1363,1548413),(1381,8389091381),(1382,1941629),(1383,72846082585455016682102953),(1385,69825297080375),(1390,6107603017),(1397,139654890127486),(1406,53881573171253),(1407,15705358435),(1420,1941693),(1423,7382818854),(1425,12684599404),(1429,123156108107928),(1430,138552693104724),(1432,69826371133531),(1442,8389042205),(1443,69825498374175),(1448,8781713157804315213980),(1452,132507057873052),(1455,132507192090782),(1479,100066833408057),(1485,918840439406518426),(1486,1144052859521712196),(1491,1085498367852232860),(1495,4464440855001540362265),(1497,819747501359702073),(1500,72846340749790159054356616),(1515,5704671252),(1519,126458065084500),(1521,5704925261),(1531,7181320242),(1540,38386272807148185243189276),(1541,68726054101069),(1542,571989592027619350),(1546,3136212235698521317401),(1556,314474552489445781036144640044),(1560,69825297129531),(1561,37480832969676653955743772),(1563,6107603012),(1565,218259165700130),(1567,213860716535842),(1572,544967994061987881),(1588,869299194237984938),(1593,1917027),(1595,8523620431),(1605,8389091357),(1607,102266125508775),(1617,14647093138680357363778),(1618,1966205),(1625,1765480879427534878),(1626,38386973783413639350566940),(1627,572025879736836155),(1632,959370087072440473),(1633,8389091373),(1636,68726389317673),(1646,752701396169895883961522225160),(1654,62129588052009),(1656,59379332751380),(1660,59380205002793),(1665,68725181661234),(1667,571987942693027887),(1673,69826572460111),(1675,6107602964),(1678,1024077),(1680,85232627959588627222331413),(1681,571987942693027871),(1682,1751970081485447198),(1685,846777347407716521),(1699,8523096095),(1704,4899495972),(1705,3136275286093304504340),(1707,69825095778335),(1708,8389140509),(1714,72846082535912671397879968),(1719,139100570427549),(1739,68726054035529),(1741,139104395993275),(1745,112162871140533),(1746,918837140670292132),(1752,99517682000020),(1756,306275564543836180),(1759,33852911673072115048087580),(1762,490928097672495149),(1766,69825901109295),(1767,69826572116015),(1768,15906349181),(1773,69825498456095),(1777,7248601156),(1778,959372836119945369),(1780,8523669551),(1785,1071986469458370723),(1787,6936804533557734703141),(1794,69825901371471),(1805,1080969472074711093),(1813,486445390309531676),(1822,1013423178809458849),(1833,128655746826365),(1836,72846562344937564031951017),(1837,8634112153374935605300),(1838,38388006922696549814599710),(1845,8707921659766498492578),(1847,15101239468),(1856,16913006772),(1857,1035933475800924213),(1866,105564391546937),(1869,112163139592379),(1879,1085497818096607445),(1892,4464440851153048338457),(1898,869298094726373530),(1909,72846303896839356083912840),(1911,1035933479894753382),(1916,1135039063197188164),(1929,72846562344933714600403120),(1932,139653681234045),(1937,11476992165),(1938,869298094457921700),(1965,846777897163530409),(1966,1135006073419169829),(1967,1144019870951653501),(2002,1144037463138140328),(2016,633893007081312119729128022171),(2042,959372836052836505),(2053,15704498285),(2060,954862088324022309)]
set_option maxRecDepth 65536 in
set_option maxHeartbeats 400000000 in
private theorem ready3 : fits4 (runProg 6 (evenMask 217) (bank2,get4 bank2 0) prog3).1 delta3 = true := by rfl
set_option maxRecDepth 65536 in
private def bank3 : Store4 := carry4 6 s2440891 delta3
set_option maxRecDepth 65536 in
private def prog4 : Prog := (q (q (q (q (q (q (q (q (w 0x29e4135854101a1 0x1340058a491246 0x12c524807a8097 0x1cb45318c0d0112) (w 0x23ac63988b910fe 0x344bc88d31276 0x2c00e879903d2 0x366c01380370092)) (q (w 0x250a006c0370092 0x23a00ec00d0e6e 0xbe4011402792f2 0x31cc05540238016) (w 0x77c52480331246 0x8c4a188d31172 0x340058037003a 0xa640e4889e8047))) (q (q (w 0x22e402a8a490e6a 0x743cc894311a6 0xdc005800d0046 0x7667681d0801b) (w 0x1cdc011c00d1f49 0x2c01b879b016a 0x4c40d8cdc8093 0x37940b6404b8fa2)) (q (w 0x13600583a50f36 0x99c6b784ed0979 0x134005879b03da 0x2c01b80490632) (w 0x11425b898a806f 0xd342c084e70b2e 0x27ac29f8d1705ee 0x16fc3b386bd0772)))) (q (q (q (w 0x40640738cf88093 0x226c46883630532 0x101c3a88049116e 0x1360f4800d0016) (w 0x1bbc02680ff1255 0xd241ca821b000e 0x1c01b800b0046 0x9a011c943126e)) (q (w 0x1ec01180210066 0x8600380370016 0x8e44e817d00e5 0x292400380210029) (w 0x29a010c00b000e 0x8423e402799da 0x292401382848043 0x349442680d2804f))) (q (q (w 0x2cc45f184e70d7a 0x236c46885bf0a7e 0x1e6c057404d91ae 0x23b2028c00b0762) (w 0x156493895501d2 0x2b4c02180490675 0x13402a85bf13d6 0x24cc052896e8087)) (q (w 0x1bbc203804311c6 0x402883b1002a 0x10e00580370042 0x724469809711d5) (w 0xec402880430ec6 0xdc01080010016 0x2924000404388fa 0x10a024c0430016))))) (q (q (q (q (w 0x16fc004800b1492 0x1240e8824f1286 0x2c52480388013 0xe400481d68073) (w 0xdc23940098086 0x44a180f911d6 0xe400580091492 0x250c0a780210086)) (q (w 0x10c01c8a490002 0x41c40c40098016 0x112c120827b0606 0x18847648baf08a6) (w 0x6c40be86231222 0x182400584070ea2 0x6c4439402182f6 0x114c025403790fa))) (q (q (w 0x84311891114c6 0x2c203817d0362 0x154a010c17b0c12 0x1154009848b00ca) (w 0x22dc45a853f14f2 0x3405e817b0042 0x185465187cc8027 0x23a433b829b14c6)) (q (w 0x5f40d886230c42 0x11ea010c17b0c12 0x14fc5fb828b0552 0x5ec01088b71162) (w 0x242f280130902 0x366c00680bd0dde 0x221a009c0370012 0x24ac46088f1182a)))) (q (q (q (w 0x2f40048d9b0026 0x29644384013801a 0x224444d853f001a 0xe9a009c00d0026) (w 0x54c45780218646 0x8446840378016 0x2c0a980370362 0x236a01bc0130012)) (q (w 0x4c0a980370042 0x224a01bc0090016 0x4c0a980370042 0x4e004800d0016) (w 0xb3c4bc807b17ed 0x31241f582be8043 0x14fc1358afd0756 0x24ac46088f102fa))) (q (q (w 0xb3c0f489790042 0x860048d9b0026 0x224444d86090155 0x340098021114a) (w 0x2bf426b4013802a 0x1bc45c853f0012 0x268c00982db002a 0x9d2009c00b0012)) (q (w 0x4053800d003a 0x244d180131172 0x292400340138016 0x22e2003c0130016) (w 0x4c0038275004e 0x2c004879d001a 0x243cc8000800f 0x1ee2000c47d000e)))))) (q (q (q (q (q (w 0x2502003c7cd1aa2 0x2e2fa80098002 0x1b2431e80c505c5 0x33c4489400d8f4a) (w 0x3412a85110cda 0x3a043d286c91a2e 0x22e4005887f00ce 0x42009c9230002)) (q (w 0xe0447f40118726 0x3426e40158eaa 0x2c009809d00d6 0x224a006c0091172) (w 0x84a00ec2f50b62 0x244c0be8d531aa2 0x8c1358be3113a 0x37442884021870e))) (q (q (w 0x13743d2802104a6 0x2cc00586c90026 0x248c00680091172 0x378c1118076801b) (w 0x8cc3e440138c46 0x30fc02940219ab2 0xe1c5a28c0b0f92 0x1c9c3948d028047)) (q (w 0x13a4013c26b0046 0x8a01bc8b90012 0xe613589390c0e 0xeca021c26b0045) (w 0x1ecc173863b0262 0x22024c347089a 0xdc024800d0072 0x14a448940379172)))) (q (q (q (w 0x181c5a28023134a 0x22e401b80091272 0x2d6406f400d801a 0x34491402381b2) (w 0x9c004400d88fa 0xde49180279172 0x13e201cc2af17ad 0x139c715868b1c0a)) (q (w 0x1ce449b8939168a 0xdc00688b903d2 0xe4303800e801b 0x1ce4004800d12ce) (w 0x1cdc01b81e91172 0x36491803703d2 0x3434680b3004d 0x9e39a800f8002))) (q (q (w 0x258430380431171 0x3401380091432 0x7a439b800e804f 0x4596400f804e) (w 0x3c0068027925a 0x3e000868c801b 0xde053800102ad 0x100201cc289007d)) (q (w 0x42021c3d11a46 0x1c8c018852f02a2 0x2ebc1134011882e 0x69400283f10c1a) (w 0x5f4121827b0382 0x30ec2e384fa8093 0x70428e81931312 0x26a433a817d0092))))) (q (q (q (q (w 0x9ec3e688371012 0x2d1434487d11036 0x7444e804b8d16 0x152c20387390012) (w 0x7645c8627001a 0x1f2469284ef0bcd 0x262a026c5071866 0x160c21c83c90b8e)) (q (w 0x1cac14e84c5081a 0x188c02380ed01e2 0xdfc30d8aa50576 0x1ee2023c507009a) (w 0x34842c387f3008a 0x36e4393860d0c16 0x9426c84d30c46 0x371439c846c804b))) (q (q (w 0x940238001121a 0x3d74486815d0692 0x400e88b91156 0x12417a804a804b) (w 0x1f4440d8809112e 0x1a245a287cd106e 0x943138a550d16 0x22e4006854b003a)) (q (w 0x743a98008803b 0x1b2472c401d9286 0x9631f866d2016 0x23ac36484430021) (w 0x18fc14887a51276 0x465658a57127a 0x24dc3a9866d09e5 0x441ae85650eca)))) (q (q (q (w 0x32ca022c2910c7e 0x23741dc89a90a3a 0x255c39c85bf1a3a 0x2d1400e8011008a) (w 0x4600488b9070e 0x137200ec5030cc5 0x4600488b90022 0x25ec4ba83a31e31)) (q (w 0x23aa008c0010022 0x19b480586c901b6 0x2449e8acb0ea6 0x25ca022c0111172) (w 0x402c00a40479c36 0x1b242508504802b 0x2b2c475801509d6 0x7600e871a802b))) (q (q (w 0x22e400680150011 0x22e402380450022 0x2450c8001008a 0x14dc2eb40118e6a) (w 0xd2c15540159d5e 0x20c43aa89c10ed2 0xfb40cb81951bc6 0x224472d8b1f0ece)) (q (w 0x4446488bf1182 0x295c4524045a016 0x11e8058aff19f2 0x1160048011008a) (w 0x1d4a00ac7a50029 0x5f412184750096 0x101c377854b1146 0x1c7429780388093))))))) (q (q (q (q (q (q (w 0xe63d28b5f0e36 0x12e1c3810b1cb9 0x5401a8acd0071 0x181c299804b16be) (w 0x4400684dd0092 0x2402288b90d1a 0x243a00ac0010022 0x544a1403594aa)) (q (w 0x94c2d18e9a802b 0x277c03184588073 0xe63d28038808b 0x1b9c6cb82b10089) (w 0x24e2022c9d102ee 0x30246ab40498022 0x181c2998d1d09f2 0x136645804b9986))) (q (q (w 0xc840da833f0861 0xa443d288eb11a6 0x4ac29a85ec80a3 0xeec02840539e26) (w 0x172428e8b5f0ed6 0x22e45a284f90216 0x181c0798533009a 0x54004800d08ea)) (q (w 0x2e4a180490016 0x240088e83117d 0x8447f40158016 0x181c6f48d1d01e6) (w 0x1466ac83348043 0xf2c6ac89a70171 0x181c07980511a8e 0x11d202acde91a3a)))) (q (q (q (w 0xd446440218042 0x2c00a8021006b 0x440078009001a 0x5601980468017) (w 0x23ac022803910fd 0x77c565893b1226 0xcc80589390c0e 0x22e4004801504b6)) (q (w 0x56005800d0022 0x5400480331ca5 0x2e0048ca50016 0xc1200ac4610609) (w 0x101c17b40218b76 0xcd42e28b470ed6 0x2b2c6f48937168a 0x250c005860701e6))) (q (q (w 0xe600480491172 0xcd449b8ddb11fd 0x250430380f3168a 0x376c02840458002) (w 0x231c45e88b301e6 0x1160008607008a 0x2c022803512f5 0x2592005c0010072)) (q (w 0x2c45f80011d06 0x27ba005c0110072 0x564000800b0066 0xcc2fa400b8002) (w 0x128c0118b9a8023 0xe63d28052806b 0x16e2022c0011155 0x448f40478002))))) (q (q (q (q (w 0x146000897a8093 0x2592029c00112b5 0x44b940598002 0x17e000893080b7) (w 0x2382031c0011119 0x404140658002 0x1a6000809880cf 0x3be2037c0011739)) (q (w 0x40dd40718002 0x1de00080ea80e7 0x15d203fc001064d 0x457540838002) (w 0x21e0008158810b 0x9f2044c00103b1 0x140c11740018002 0x1b2436f8663003a))) (q (q (w 0x22e005847c803b 0xc2047c44316a1 0x1392049c4a10946 0x256011830508c2) (w 0x31dc52683c505e1 0x16fc3b383b909ce 0x2660d78bb8812f 0x26e64583890669)) (q (w 0x23ac01a803b126d 0xd65658407059e 0xd48058aff056d 0x7a400689430012) (w 0x11f445c808b06ce 0xa3458c8f12806b 0xf94297800d0ace 0x7a41d9825302a6)))) (q (q (q (w 0x363d282910116 0x221c3368b5f0071 0x452b82b707ba 0x1e942268291002e) (w 0x181c186806305da 0x11341a3800d03d2 0xd1c00688850116 0xd4045830d089a)) (q (w 0x22a000c47d1172 0x22c059800103e6 0x3639b800f0003 0x3600681e90015) (w 0x2a01ac1ff05c5 0xa005c00d0166 0x2c01b400d84c2 0x2e15680018002))) (q (q (w 0x108a01bc04b12b9 0x235a01cc0010946 0x330c04d88a10406 0x239461485488077) (w 0x1c82025c75311da 0x5c336900b16be 0x413487a50632 0x22e69181be802f)) (q (w 0x2c3ab832f1a2d 0x402c19584328143 0x22a052c0010f4a 0xa845698d0713fa) (w 0x11d449b408b87a2 0x13430380f30136 0x1f24115808c814f 0x43038d1d01e6)))))) (q (q (q (q (q (w 0xa444918c8b113a 0x24dc3a98319002e 0x430380f30136 0x250c47580a7001e) (w 0x234a046c0571272 0x234004408b8116 0xf0c2ee8182811b 0x26c47f893706e2)) (q (w 0x37a407988eb009a 0x250c49c808d0c0e 0x2c264408d8012 0x236008808c814f) (w 0x22054c06b10f9 0x1ac496408d811a 0x23604680868157 0x26a424640ad8e72))) (q (q (w 0x347464583d11a0e 0x234c1fb8cc30712 0x3592057c943126e 0x2c600082c109a2) (w 0x6140b781fd1cdd 0xbf2059c0010356 0x172c7378db113e6 0x18f42b184630166)) (q (w 0x78a059c0010a6e 0x2160428753014e 0x1d2039c0af00e5 0x22c4a140af8312) (w 0x32dc475408b91d6 0x1cc2f2808a816b 0x22e05a894280e7 0x1422021c2a10085)))) (q (q (q (w 0x10c46940b58d92 0x250c046862711d6 0x77c3298739016f 0x237205cc08d0dde) (w 0x1ce403940438086 0x1ce0ef80b9011a 0x1cd43778653016d 0x23ca05bc0ad011a)) (q (w 0x23431389750086 0x1cc32980ad0116 0x10e0468735016e 0x25c6ed8c771499) (w 0x15941ae893704a2 0x10e02185f480e7 0x155a045c4230001 0x2360058757065e))) (q (q (w 0x254a021c0430011 0xc544414037806e 0xe6444240979142 0x2362056c3891916) (w 0xe2405683010732 0xc0444140b79916 0x2de21d80b711ae 0x5041fd8cc31351)) (q (w 0x1ff447583891916 0x27418b8823104a 0x6e416784070086 0x8417840b98016) (w 0x101c005804701fa 0x40403680748043 0xf9416384291a56 0x273c010843508c2))))) (q (q (q (q (w 0x64473540478002 0xb401786910836 0x2e401c85f5008e 0x4148804305da) (w 0x20a01cc9371286 0x3c8c3aa866d0a1a 0x11fc1728369139e 0x2043fb40478002)) (q (w 0x273c0108435058a 0x2440ed40218002 0x2e9c2868b5f191e 0xb401786910836) (w 0x10c17685f50042 0x8649b8039008e 0x2b418a83a11145 0x10c010809711d6))) (q (q (w 0xda010c9430072 0x250a016c8ed1916 0x101c010802d014e 0xa841e882188043) (w 0x20841fd8317196a 0xf4c1c487d50ff6 0x10c04e88eb1916 0x2c49c8e05080e)) (q (w 0x21dc18088ca805b 0x24da017c043016e 0x6e40178943005a 0xec475402d8042) (w 0xb402184511272 0x2943a940218042 0xc54447402d8042 0xeec20a402f915a)))) (q (q (q (w 0x1d4a01bc431139e 0x841488039802e 0x1dec1328e3c8077 0x44e78acf1aca) (w 0x221418088d8808f 0x27434380ee80db 0x4016802100eb 0x13602688ea8103)) (q (w 0xb4040843b00da 0xb8a016c0430076 0x8401c803b851e 0xec01b84da8073) (w 0xe45d9845102a6 0x843d2804305da 0x1d401bc001005a 0x24e2010c0010042))) (q (q (w 0x10c0178037009a 0x860048021005a 0x14cc025809b126d 0x181c34586891bd2) (w 0x847778f5f0ea6 0xbe553847e805b 0x10a016c02d0011 0x431980378ab2)) (q (w 0xd5201cc021005a 0x140af876b0232 0x146419a81351812 0x274c1ea8cc31916) (w 0x2c47288fd0c0e 0x4c1a9404b91f6 0x60c6ac84550232 0xdc461889131246)))))))) (q (q (q (q (q (q (q (w 0x181c68e88eb0786 0x250c025800b1b9a 0x274060893901de 0xe40dc802d0042) (w 0x2401080370002 0x4e01080431d2a 0x84009854d0085 0x249a010c7390027)) (q (w 0xde035802d814e 0xe600081ab084d 0x12e032830100c5 0x13600082f30be9) (w 0x17f2031c5f70001 0x12ba036c4ad0e22 0x11dc33284670e22 0xc40a189e900da))) (q (q (w 0x1bfc0e28c8f007e 0x105c4e78eeb0132 0xc600082910c7e 0x44e780af0589) (w 0xa4431f84170072 0x18e40e682c48073 0x273c018803908ee 0x4148863f082e)) (q (w 0x842fa804a8063 0x1b2401840398086 0x12c02681d30072 0x8402182ed0056) (w 0x2d2018c0010026 0x242fa87530cda 0x273a018c0130062 0xa4431f8333031a)))) (q (q (q (w 0x2c201cc0010f4a 0x11a012c0251646 0x104391872509da 0xe40258025003e) (w 0x18fc14880310f4a 0x84009804305da 0x2e3c02140138002 0x842a680130042)) (q (w 0x1fc02c40138086 0x440098086803f 0x2aa009c0870012 0x16ec04a40219432) (w 0x26544a183bb0ed6 0x4009838f0046 0x248c2fa806b004b 0xf8c3c78fc08063))) (q (q (w 0x4148838f13da 0xe401880088073 0xcb41c7809d0666 0xc600080131fea) (w 0x9403580371265 0xea01bc4070bea 0x27401b861701de 0xc40518ff5071e)) (q (w 0xc600480010026 0xd2434484550119 0x1d5c3a982250026 0xe3c20f84ce806f) (w 0xc400740398002 0xec04280388077 0xc400984070bea 0xe3c7ad82e28077))))) (q (q (q (q (w 0xec020c001065a 0x3fd404e80210026 0xee00080310026 0x27401d802103bd) (w 0x40098ff50062 0x98c01c801e8043 0x16c0dc80530112 0x14400980190092)) (q (w 0x30dc020401f8002 0x1dc0188071003e 0x3fd449180190042 0x77a00fc0010026) (w 0x84024801f15ba 0x4c7fa80191246 0x8341a240198002 0xcb41c783dd0856))) (q (q (w 0x101c01b401f8002 0xac010c0270fae 0x4c7fa8069003e 0x9e00080310032) (w 0xb240158ff50041 0xc400c8013004e 0x51c26140218002 0x834166842900f2)) (q (w 0x27b41f18c691e46 0x4196838f03be 0x373c0308988804f 0x1946898049168e) (w 0x14c034801f0056 0x3fd402f805b008a 0x64013802100a2 0x7e00080130062)))) (q (q (q (w 0x12403b8df71385 0xe3c00f82c90056 0x9c010805f065a 0x4c7fa80310032) (w 0x16ec00a40198002 0xeec1f7876b007e 0x56009802306c2 0x8fc4a18aa70bea)) (q (w 0x4b421a8108803f 0x27fc2018123060a 0xcc455382dd06c2 0x4c0118019003e) (w 0x1a44286401f8002 0x8610384711b46 0x40098023003e 0x18c282401f8bea))) (q (q (w 0x368a013c4350cbe 0x30a4136402b8946 0x376c6f484f90063 0x24a43ac8d1d0a32) (w 0x23f4488892717be 0x11a45538014806f 0x17d400ac0130046 0x330201dc9430073)) (q (w 0x419880130056 0x4b435180268057 0x27fc2018769060a 0xd9416e83610776) (w 0x9e0098023154e 0x8600080230041 0x17d401fc013004e 0x24841d1806e8083)))))) (q (q (q (q (q (w 0x7c01d802b0082 0x3ba00fc0090032 0x6400d802b813a 0x200dc001003e) (w 0xce4000402f805e 0x19b400e80368077 0x4c3a985f500d6 0xec00c8067013a)) (q (w 0x24ca00dc01b003e 0x1d5c03583691982 0x7c198809d0036 0x18cc491401b8002) (w 0x6c04e806b0002 0xcd200dc009003e 0x1f4c6648d1d0062 0x226c49389291bb6))) (q (q (w 0xe4020401d91fa 0x1ac00e401f8032 0xbc39c8019013a 0x7400c80e2803b) (w 0x6e4a1801b003e 0xda4011803506c9 0x7600987570bea 0x12141718da3061d)) (q (w 0x6c00985f50046 0x8d4737401f8002 0xbe00082e508fe 0xaa018c5070669) (w 0xae00f801b005e 0xd0404f80e50969 0xd7c094825d06ca 0x168c2fa839703fe)))) (q (q (q (w 0x40098e6f0b4e 0x64015801f0036 0x274077801c8033 0x4400480190036) (w 0xcac00040198012 0x761c780008037 0x60200fc3970001 0xb14000400b8016)) (q (w 0xbe03e80008057 0x201ac7df0001 0x368c00040379b4a 0xee15c80008073) (w 0x2021c3db0001 0x172c000404583e2 0x1267928000808f 0x2025c2e10001))) (q (q (w 0xed4000404d81ee 0x14e287800080a3 0x146a000c3590001 0x6600487530032) (w 0x16600980430125 0x3b5400b8b2b0069 0x5a42238057137e 0x144029845f097e)) (q (w 0x6c148804d0116 0x10c3368019003a 0x250a00bd00b0026 0x5c49c88ff00aa) (w 0x5c2ac401b8372 0x15200bc0190036 0x5c49e401b8626 0x5c019893c802f))))) (q (q (q (q (w 0x5e3a9867f2016 0x153c11284d90141 0x14fc00983490eae 0x9400740358ea6) (w 0x5c4918407006a 0x12ec02740438bea 0x24cc00d8928809b 0x6e00c887d11fa)) (q (w 0x132027c0151285 0x212c3fa800309fa 0x1efc00281651a06 0x17426c81550052) (w 0x35641c1854f0ea6 0x345c3ab89390152 0x4c1a488ff00f6 0x9c4a140038032))) (q (q (w 0x6c0018021009e 0x194c0dc80130dde 0x17d40078043002e 0xc01982828007) (w 0x10e40064005802e 0x1efc42587f51a42 0x345c3a984d90052 0x1d5c2a783850706)) (q (w 0x14fc0098349006a 0x77c3298005001b 0x122001c5f50006 0x15c00e83451e46) (w 0xaa002c0030026 0xd84791803b05be 0x128c011803906ca 0xe140188942802f)))) (q (q (q (w 0x23fc3a98757044a 0x1400180171272 0x1a4402240058026 0x3401689328037) (w 0x5600a8040803b 0x17c454e84f51b7d 0x4fc41a8d590456 0x243c3ac8607153e)) (q (w 0x22b44b3888f12ba 0x1437780151266 0xc3a001c0030032 0xa00ac2e3003e) (w 0x4c0118015004a 0x3600689228007 0x3c32980050006 0xe65280110bea))) (q (q (w 0x9c4028802f011d 0x2b3422180011be6 0x17d400980030d92 0x101c00e80248003) (w 0xb8a002c6530002 0x1b242218005001a 0xc00080130ca6 0x16400b40018bea)) (q (w 0x2c00340058026 0x1ca415182a51b2e 0x183c6ac840b1006 0x234c4898759078e) (w 0xf403980b311fe 0x640dc87390746 0xc32986ef0c4e 0xda002c001000a))))))) (q (q (w 0x12c0c58047097e 0xa0400986631be6 0x1ce4140801b0032 0x110c0008019000a) (w 0x1600980030d92 0xc1d18739007d 0x143298001001a 0xa000cca50bea)) (w 0x11f400480010e6a 0x0 0x0 0x0))))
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
theorem OMA.solution : OMA.R_SnakeInBox_snake_small_dimensions_R1_H2_R1_H2_R2_H1_R1_H3_R1_H2_R1_H2_R1_H4_R1_H2_R1_H2_R1_H3_R1_H2_R1_H4_R1_H4_R1_H1_R1_H1_R1_H2_R1_H1_R1_H1_R1_H4_R1_H2_R1.H1 := by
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
  have Z16 := (m.upC 0 0 [8, 32] (by decide))
  have Z17 := (m.upC 0 0 [16, 32] (by decide))
  have Z18 := (m.lowC 0 0 [1, 2, 4, 8, 16, 32] (by decide))
  have Z31 := (m.upC 0 1 [8, 16] (by decide))
  have Z32 := (m.upC 0 1 [8, 32] (by decide))
  have Z33 := (m.upC 0 1 [16, 32] (by decide))
  have Z34 := (m.lowC 0 1 [1, 2, 4, 8, 16, 32] (by decide))
  have Z141 := (m.sepC 3 (by decide))
  have Z161 := (m.upC 3 0 [11, 19, 35] (by decide))
  have Z162 := (m.lowC 3 0 [2, 1, 7, 11, 19] (by decide))
  have Z163 := (m.lowC 3 0 [2, 1, 7, 11, 35] (by decide))
  have Z164 := (m.lowC 3 0 [2, 1, 7, 19, 35] (by decide))
  have Z187 := (m.upC 3 1 [11, 19, 35] (by decide))
  have Z188 := (m.lowC 3 1 [2, 1, 7, 11, 19] (by decide))
  have Z189 := (m.lowC 3 1 [2, 1, 7, 11, 35] (by decide))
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
  have Z296 := (m.upC 6 0 [14, 38] (by decide))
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
  have Z396 := (m.upC 8 1 [9, 10, 0] (by decide))
  have Z399 := (m.upC 8 1 [9, 12, 0] (by decide))
  have Z405 := (m.upC 8 1 [10, 12, 0] (by decide))
  have Z417 := (m.lowC 8 1 [9, 10, 12, 24, 40] (by decide))
  have Z421 := (m.sepC 9 (by decide))
  have Z424 := (m.upC 9 0 [8, 11, 25] (by decide))
  have Z425 := (m.upC 9 0 [8, 11, 41] (by decide))
  have Z428 := (m.upC 9 0 [8, 13, 41] (by decide))
  have Z431 := (m.upC 9 0 [8, 25, 41] (by decide))
  have Z433 := (m.upC 9 0 [11, 13, 25] (by decide))
  have Z434 := (m.upC 9 0 [11, 13, 41] (by decide))
  have Z437 := (m.upC 9 0 [11, 25, 41] (by decide))
  have Z440 := (m.upC 9 0 [13, 25, 41] (by decide))
  have Z442 := (m.lowC 9 0 [8, 11, 13, 1, 25] (by decide))
  have Z443 := (m.lowC 9 0 [8, 11, 13, 1, 41] (by decide))
  have Z446 := (m.lowC 9 0 [8, 13, 1, 25, 41] (by decide))
  have Z450 := (m.upC 9 1 [8, 11, 25] (by decide))
  have Z451 := (m.upC 9 1 [8, 11, 41] (by decide))
  have Z453 := (m.upC 9 1 [8, 13, 25] (by decide))
  have Z457 := (m.upC 9 1 [8, 25, 41] (by decide))
  have Z459 := (m.upC 9 1 [11, 13, 25] (by decide))
  have Z463 := (m.upC 9 1 [11, 25, 41] (by decide))
  have Z466 := (m.upC 9 1 [13, 25, 41] (by decide))
  have Z468 := (m.lowC 9 1 [8, 11, 13, 1, 25] (by decide))
  have Z469 := (m.lowC 9 1 [8, 11, 13, 1, 41] (by decide))
  have Z472 := (m.lowC 9 1 [8, 13, 1, 25, 41] (by decide))
  have Z474 := (m.sepC 10 (by decide))
  have Z477 := (m.upC 10 0 [11, 8, 26] (by decide))
  have Z480 := (m.upC 10 0 [11, 14, 26] (by decide))
  have Z496 := (m.lowC 10 0 [11, 8, 14, 2, 42] (by decide))
  have Z501 := (m.upC 10 1 [11, 8, 14] (by decide))
  have Z503 := (m.upC 10 1 [11, 8, 26] (by decide))
  have Z506 := (m.upC 10 1 [11, 14, 26] (by decide))
  have Z512 := (m.upC 10 1 [8, 14, 26] (by decide))
  have Z522 := (m.lowC 10 1 [11, 8, 14, 2, 42] (by decide))
  have Z524 := (m.lowC 10 1 [11, 8, 2, 26, 42] (by decide))
  have Z525 := (m.lowC 10 1 [11, 14, 2, 26, 42] (by decide))
  have Z526 := (m.lowC 10 1 [8, 14, 2, 26, 42] (by decide))
  have Z527 := (m.sepC 11 (by decide))
  have Z538 := (m.upC 11 0 [9, 15, 3] (by decide))
  have Z550 := (m.lowC 11 0 [10, 9, 15, 27, 43] (by decide))
  have Z552 := (m.lowC 11 0 [10, 15, 3, 27, 43] (by decide))
  have Z553 := (m.lowC 11 0 [9, 15, 3, 27, 43] (by decide))
  have Z554 := (m.upC 11 1 [10, 9, 15] (by decide))
  have Z557 := (m.upC 11 1 [10, 9, 43] (by decide))
  have Z559 := (m.upC 11 1 [10, 15, 27] (by decide))
  have Z560 := (m.upC 11 1 [10, 15, 43] (by decide))
  have Z565 := (m.upC 11 1 [9, 15, 27] (by decide))
  have Z566 := (m.upC 11 1 [9, 15, 43] (by decide))
  have Z567 := (m.upC 11 1 [9, 3, 27] (by decide))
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
  have Z590 := (m.upC 12 0 [13, 28, 44] (by decide))
  have Z596 := (m.upC 12 0 [14, 28, 44] (by decide))
  have Z599 := (m.upC 12 0 [8, 28, 44] (by decide))
  have Z601 := (m.lowC 12 0 [13, 14, 8, 4, 28] (by decide))
  have Z602 := (m.lowC 12 0 [13, 14, 8, 4, 44] (by decide))
  have Z609 := (m.upC 12 1 [13, 14, 28] (by decide))
  have Z610 := (m.upC 12 1 [13, 14, 44] (by decide))
  have Z612 := (m.upC 12 1 [13, 8, 28] (by decide))
  have Z616 := (m.upC 12 1 [13, 28, 44] (by decide))
  have Z618 := (m.upC 12 1 [14, 8, 28] (by decide))
  have Z619 := (m.upC 12 1 [14, 8, 44] (by decide))
  have Z622 := (m.upC 12 1 [14, 28, 44] (by decide))
  have Z625 := (m.upC 12 1 [8, 28, 44] (by decide))
  have Z627 := (m.lowC 12 1 [13, 14, 8, 4, 28] (by decide))
  have Z628 := (m.lowC 12 1 [13, 14, 8, 4, 44] (by decide))
  have Z631 := (m.lowC 12 1 [13, 8, 4, 28, 44] (by decide))
  have Z633 := (m.sepC 13 (by decide))
  have Z635 := (m.upC 13 0 [12, 15, 5] (by decide))
  have Z638 := (m.upC 13 0 [12, 9, 5] (by decide))
  have Z641 := (m.upC 13 0 [12, 5, 29] (by decide))
  have Z644 := (m.upC 13 0 [15, 9, 5] (by decide))
  have Z647 := (m.upC 13 0 [15, 5, 29] (by decide))
  have Z650 := (m.upC 13 0 [9, 5, 29] (by decide))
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
  have Z746 := (m.upC 15 0 [14, 11, 47] (by decide))
  have Z749 := (m.upC 15 0 [14, 31, 47] (by decide))
  have Z752 := (m.upC 15 0 [13, 11, 47] (by decide))
  have Z755 := (m.upC 15 0 [13, 31, 47] (by decide))
  have Z758 := (m.upC 15 0 [11, 31, 47] (by decide))
  have Z760 := (m.lowC 15 0 [14, 13, 11, 7, 31] (by decide))
  have Z768 := (m.upC 15 1 [14, 13, 31] (by decide))
  have Z769 := (m.upC 15 1 [14, 13, 47] (by decide))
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
  have Z791 := (m.lowC 15 1 [13, 11, 7, 31, 47] (by decide))
  have Z795 := (m.upC 16 0 [17, 18, 0] (by decide))
  have Z798 := (m.upC 16 0 [17, 20, 0] (by decide))
  have Z800 := (m.upC 16 0 [17, 24, 0] (by decide))
  have Z804 := (m.upC 16 0 [18, 20, 0] (by decide))
  have Z806 := (m.upC 16 0 [18, 24, 0] (by decide))
  have Z814 := (m.lowC 16 0 [17, 18, 20, 24, 48] (by decide))
  have Z821 := (m.upC 16 1 [17, 18, 0] (by decide))
  have Z824 := (m.upC 16 1 [17, 20, 0] (by decide))
  have Z830 := (m.upC 16 1 [18, 20, 0] (by decide))
  have Z840 := (m.lowC 16 1 [17, 18, 20, 24, 48] (by decide))
  have Z845 := (m.sepC 17 (by decide))
  have Z847 := (m.upC 17 0 [16, 19, 25] (by decide))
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
  have Z895 := (m.lowC 17 1 [16, 19, 25, 1, 49] (by decide))
  have Z896 := (m.lowC 17 1 [16, 21, 25, 1, 49] (by decide))
  have Z898 := (m.sepC 18 (by decide))
  have Z900 := (m.upC 18 0 [19, 16, 26] (by decide))
  have Z902 := (m.upC 18 0 [19, 16, 50] (by decide))
  have Z905 := (m.upC 18 0 [19, 22, 50] (by decide))
  have Z907 := (m.upC 18 0 [19, 26, 50] (by decide))
  have Z911 := (m.upC 18 0 [16, 22, 50] (by decide))
  have Z913 := (m.upC 18 0 [16, 26, 50] (by decide))
  have Z916 := (m.upC 18 0 [22, 26, 50] (by decide))
  have Z919 := (m.lowC 18 0 [19, 16, 22, 26, 2] (by decide))
  have Z921 := (m.lowC 18 0 [19, 16, 22, 2, 50] (by decide))
  have Z924 := (m.lowC 18 0 [16, 22, 26, 2, 50] (by decide))
  have Z925 := (m.upC 18 1 [19, 16, 22] (by decide))
  have Z926 := (m.upC 18 1 [19, 16, 26] (by decide))
  have Z928 := (m.upC 18 1 [19, 16, 50] (by decide))
  have Z929 := (m.upC 18 1 [19, 22, 26] (by decide))
  have Z931 := (m.upC 18 1 [19, 22, 50] (by decide))
  have Z935 := (m.upC 18 1 [16, 22, 26] (by decide))
  have Z947 := (m.lowC 18 1 [19, 16, 22, 2, 50] (by decide))
  have Z949 := (m.lowC 18 1 [19, 22, 26, 2, 50] (by decide))
  have Z950 := (m.lowC 18 1 [16, 22, 26, 2, 50] (by decide))
  have Z951 := (m.sepC 19 (by decide))
  have Z952 := (m.upC 19 0 [18, 17, 23] (by decide))
  have Z965 := (m.upC 19 0 [17, 27, 3] (by decide))
  have Z972 := (m.lowC 19 0 [18, 17, 23, 27, 3] (by decide))
  have Z973 := (m.lowC 19 0 [18, 17, 23, 27, 51] (by decide))
  have Z975 := (m.lowC 19 0 [18, 17, 27, 3, 51] (by decide))
  have Z976 := (m.lowC 19 0 [18, 23, 27, 3, 51] (by decide))
  have Z977 := (m.lowC 19 0 [17, 23, 27, 3, 51] (by decide))
  have Z978 := (m.upC 19 1 [18, 17, 23] (by decide))
  have Z979 := (m.upC 19 1 [18, 17, 27] (by decide))
  have Z980 := (m.upC 19 1 [18, 17, 3] (by decide))
  have Z981 := (m.upC 19 1 [18, 17, 51] (by decide))
  have Z985 := (m.upC 19 1 [18, 27, 3] (by decide))
  have Z990 := (m.upC 19 1 [17, 23, 51] (by decide))
  have Z992 := (m.upC 19 1 [17, 27, 51] (by decide))
  have Z994 := (m.upC 19 1 [23, 27, 3] (by decide))
  have Z997 := (m.upC 19 1 [27, 3, 51] (by decide))
  have Z998 := (m.lowC 19 1 [18, 17, 23, 27, 3] (by decide))
  have Z999 := (m.lowC 19 1 [18, 17, 23, 27, 51] (by decide))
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
  have Z1056 := (m.lowC 20 1 [22, 16, 28, 4, 52] (by decide))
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
  have Z1170 := (m.upC 23 0 [22, 19, 55] (by decide))
  have Z1172 := (m.upC 23 0 [22, 31, 55] (by decide))
  have Z1174 := (m.upC 23 0 [21, 19, 31] (by decide))
  have Z1178 := (m.upC 23 0 [21, 31, 55] (by decide))
  have Z1181 := (m.upC 23 0 [19, 31, 55] (by decide))
  have Z1184 := (m.lowC 23 0 [22, 21, 19, 31, 7] (by decide))
  have Z1186 := (m.lowC 23 0 [22, 21, 19, 7, 55] (by decide))
  have Z1187 := (m.lowC 23 0 [22, 21, 31, 7, 55] (by decide))
  have Z1189 := (m.lowC 23 0 [21, 19, 31, 7, 55] (by decide))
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
  have Z1220 := (m.upC 24 0 [25, 26, 56] (by decide))
  have Z1223 := (m.upC 24 0 [25, 28, 56] (by decide))
  have Z1225 := (m.upC 24 0 [25, 16, 56] (by decide))
  have Z1226 := (m.upC 24 0 [25, 8, 56] (by decide))
  have Z1229 := (m.upC 24 0 [26, 28, 56] (by decide))
  have Z1231 := (m.upC 24 0 [26, 16, 56] (by decide))
  have Z1232 := (m.upC 24 0 [26, 8, 56] (by decide))
  have Z1234 := (m.upC 24 0 [28, 16, 56] (by decide))
  have Z1235 := (m.upC 24 0 [28, 8, 56] (by decide))
  have Z1237 := (m.lowC 24 0 [25, 26, 28, 16, 8] (by decide))
  have Z1269 := (m.sepC 25 (by decide))
  have Z1272 := (m.upC 25 0 [24, 27, 9] (by decide))
  have Z1274 := (m.upC 25 0 [24, 29, 17] (by decide))
  have Z1275 := (m.upC 25 0 [24, 29, 9] (by decide))
  have Z1277 := (m.upC 25 0 [24, 17, 9] (by decide))
  have Z1280 := (m.upC 25 0 [27, 29, 17] (by decide))
  have Z1286 := (m.upC 25 0 [29, 17, 9] (by decide))
  have Z1291 := (m.lowC 25 0 [24, 27, 29, 17, 57] (by decide))
  have Z1292 := (m.lowC 25 0 [24, 27, 29, 9, 57] (by decide))
  have Z1293 := (m.lowC 25 0 [24, 27, 17, 9, 57] (by decide))
  have Z1295 := (m.lowC 25 0 [27, 29, 17, 9, 57] (by decide))
  have Z1312 := (m.upC 25 1 [29, 17, 9] (by decide))
  have Z1317 := (m.lowC 25 1 [24, 27, 29, 17, 57] (by decide))
  have Z1318 := (m.lowC 25 1 [24, 27, 29, 9, 57] (by decide))
  have Z1319 := (m.lowC 25 1 [24, 27, 17, 9, 57] (by decide))
  have Z1320 := (m.lowC 25 1 [24, 29, 17, 9, 57] (by decide))
  have Z1321 := (m.lowC 25 1 [27, 29, 17, 9, 57] (by decide))
  have Z1322 := (m.sepC 26 (by decide))
  have Z1333 := (m.upC 26 0 [24, 30, 18] (by decide))
  have Z1344 := (m.lowC 26 0 [27, 24, 30, 18, 58] (by decide))
  have Z1345 := (m.lowC 26 0 [27, 24, 30, 10, 58] (by decide))
  have Z1346 := (m.lowC 26 0 [27, 24, 18, 10, 58] (by decide))
  have Z1347 := (m.lowC 26 0 [27, 30, 18, 10, 58] (by decide))
  have Z1348 := (m.lowC 26 0 [24, 30, 18, 10, 58] (by decide))
  have Z1354 := (m.upC 26 1 [27, 30, 10] (by decide))
  have Z1355 := (m.upC 26 1 [27, 30, 58] (by decide))
  have Z1357 := (m.upC 26 1 [27, 18, 58] (by decide))
  have Z1365 := (m.upC 26 1 [30, 18, 10] (by decide))
  have Z1366 := (m.upC 26 1 [30, 18, 58] (by decide))
  have Z1367 := (m.upC 26 1 [30, 10, 58] (by decide))
  have Z1368 := (m.upC 26 1 [18, 10, 58] (by decide))
  have Z1369 := (m.lowC 26 1 [27, 24, 30, 18, 10] (by decide))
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
  have Z1396 := (m.lowC 27 0 [26, 25, 31, 19, 11] (by decide))
  have Z1402 := (m.upC 27 1 [26, 25, 31] (by decide))
  have Z1403 := (m.upC 27 1 [26, 25, 19] (by decide))
  have Z1404 := (m.upC 27 1 [26, 25, 11] (by decide))
  have Z1405 := (m.upC 27 1 [26, 25, 59] (by decide))
  have Z1406 := (m.upC 27 1 [26, 31, 19] (by decide))
  have Z1407 := (m.upC 27 1 [26, 31, 11] (by decide))
  have Z1408 := (m.upC 27 1 [26, 31, 59] (by decide))
  have Z1409 := (m.upC 27 1 [26, 19, 11] (by decide))
  have Z1411 := (m.upC 27 1 [26, 11, 59] (by decide))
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
  have Z1422 := (m.lowC 27 1 [26, 25, 31, 19, 11] (by decide))
  have Z1423 := (m.lowC 27 1 [26, 25, 31, 19, 59] (by decide))
  have Z1424 := (m.lowC 27 1 [26, 25, 31, 11, 59] (by decide))
  have Z1425 := (m.lowC 27 1 [26, 25, 19, 11, 59] (by decide))
  have Z1426 := (m.lowC 27 1 [26, 31, 19, 11, 59] (by decide))
  have Z1428 := (m.sepC 28 (by decide))
  have Z1430 := (m.upC 28 0 [29, 30, 20] (by decide))
  have Z1431 := (m.upC 28 0 [29, 30, 12] (by decide))
  have Z1439 := (m.upC 28 0 [30, 24, 20] (by decide))
  have Z1450 := (m.lowC 28 0 [29, 30, 24, 20, 60] (by decide))
  have Z1451 := (m.lowC 28 0 [29, 30, 24, 12, 60] (by decide))
  have Z1452 := (m.lowC 28 0 [29, 30, 20, 12, 60] (by decide))
  have Z1453 := (m.lowC 28 0 [29, 24, 20, 12, 60] (by decide))
  have Z1454 := (m.lowC 28 0 [30, 24, 20, 12, 60] (by decide))
  have Z1457 := (m.upC 28 1 [29, 30, 12] (by decide))
  have Z1468 := (m.upC 28 1 [30, 20, 12] (by decide))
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
  have Z1505 := (m.lowC 29 0 [28, 31, 21, 13, 61] (by decide))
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
  have Z1536 := (m.upC 30 0 [31, 28, 22] (by decide))
  have Z1537 := (m.upC 30 0 [31, 28, 14] (by decide))
  have Z1538 := (m.upC 30 0 [31, 28, 62] (by decide))
  have Z1539 := (m.upC 30 0 [31, 26, 22] (by decide))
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
  have Z1555 := (m.lowC 30 0 [31, 28, 26, 22, 14] (by decide))
  have Z1561 := (m.upC 30 1 [31, 28, 26] (by decide))
  have Z1562 := (m.upC 30 1 [31, 28, 22] (by decide))
  have Z1563 := (m.upC 30 1 [31, 28, 14] (by decide))
  have Z1564 := (m.upC 30 1 [31, 28, 62] (by decide))
  have Z1565 := (m.upC 30 1 [31, 26, 22] (by decide))
  have Z1566 := (m.upC 30 1 [31, 26, 14] (by decide))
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
  have Z1582 := (m.lowC 30 1 [31, 28, 26, 22, 62] (by decide))
  have Z1583 := (m.lowC 30 1 [31, 28, 26, 14, 62] (by decide))
  have Z1584 := (m.lowC 30 1 [31, 28, 22, 14, 62] (by decide))
  have Z1585 := (m.lowC 30 1 [31, 26, 22, 14, 62] (by decide))
  have Z1586 := (m.lowC 30 1 [28, 26, 22, 14, 62] (by decide))
  have Z1587 := (m.sepC 31 (by decide))
  have Z1595 := (m.upC 31 0 [30, 23, 15] (by decide))
  have Z1609 := (m.lowC 31 0 [30, 29, 27, 23, 63] (by decide))
  have Z1610 := (m.lowC 31 0 [30, 29, 27, 15, 63] (by decide))
  have Z1612 := (m.lowC 31 0 [30, 27, 23, 15, 63] (by decide))
  have Z1613 := (m.lowC 31 0 [29, 27, 23, 15, 63] (by decide))
  have Z1614 := (m.upC 31 1 [30, 29, 27] (by decide))
  have Z1615 := (m.upC 31 1 [30, 29, 23] (by decide))
  have Z1616 := (m.upC 31 1 [30, 29, 15] (by decide))
  have Z1617 := (m.upC 31 1 [30, 29, 63] (by decide))
  have Z1618 := (m.upC 31 1 [30, 27, 23] (by decide))
  have Z1620 := (m.upC 31 1 [30, 27, 63] (by decide))
  have Z1623 := (m.upC 31 1 [30, 15, 63] (by decide))
  have Z1624 := (m.upC 31 1 [29, 27, 23] (by decide))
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
  have Z1649 := (m.upC 32 0 [33, 40, 0] (by decide))
  have Z1653 := (m.upC 32 0 [34, 36, 0] (by decide))
  have Z1655 := (m.upC 32 0 [34, 40, 0] (by decide))
  have Z1670 := (m.upC 32 1 [33, 34, 0] (by decide))
  have Z1673 := (m.upC 32 1 [33, 36, 0] (by decide))
  have Z1679 := (m.upC 32 1 [34, 36, 0] (by decide))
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
  have Z1720 := (m.upC 33 1 [32, 35, 37] (by decide))
  have Z1721 := (m.upC 33 1 [32, 35, 41] (by decide))
  have Z1724 := (m.upC 33 1 [32, 37, 41] (by decide))
  have Z1730 := (m.upC 33 1 [35, 37, 41] (by decide))
  have Z1742 := (m.lowC 33 1 [32, 35, 37, 49, 1] (by decide))
  have Z1743 := (m.lowC 33 1 [32, 35, 41, 49, 1] (by decide))
  have Z1744 := (m.lowC 33 1 [32, 37, 41, 49, 1] (by decide))
  have Z1745 := (m.lowC 33 1 [35, 37, 41, 49, 1] (by decide))
  have Z1746 := (m.sepC 34 (by decide))
  have Z1749 := (m.upC 34 0 [35, 32, 50] (by decide))
  have Z1752 := (m.upC 34 0 [35, 38, 50] (by decide))
  have Z1758 := (m.upC 34 0 [32, 38, 50] (by decide))
  have Z1768 := (m.lowC 34 0 [35, 32, 38, 42, 2] (by decide))
  have Z1773 := (m.upC 34 1 [35, 32, 38] (by decide))
  have Z1775 := (m.upC 34 1 [35, 32, 50] (by decide))
  have Z1778 := (m.upC 34 1 [35, 38, 50] (by decide))
  have Z1796 := (m.lowC 34 1 [35, 32, 42, 50, 2] (by decide))
  have Z1797 := (m.lowC 34 1 [35, 38, 42, 50, 2] (by decide))
  have Z1798 := (m.lowC 34 1 [32, 38, 42, 50, 2] (by decide))
  have Z1799 := (m.sepC 35 (by decide))
  have Z1800 := (m.upC 35 0 [34, 33, 39] (by decide))
  have Z1806 := (m.upC 35 0 [34, 39, 3] (by decide))
  have Z1812 := (m.upC 35 0 [33, 39, 3] (by decide))
  have Z1820 := (m.lowC 35 0 [34, 33, 39, 43, 51] (by decide))
  have Z1823 := (m.lowC 35 0 [34, 33, 43, 51, 3] (by decide))
  have Z1824 := (m.lowC 35 0 [34, 39, 43, 51, 3] (by decide))
  have Z1825 := (m.lowC 35 0 [33, 39, 43, 51, 3] (by decide))
  have Z1826 := (m.upC 35 1 [34, 33, 39] (by decide))
  have Z1828 := (m.upC 35 1 [34, 33, 51] (by decide))
  have Z1831 := (m.upC 35 1 [34, 39, 51] (by decide))
  have Z1834 := (m.upC 35 1 [34, 43, 3] (by decide))
  have Z1836 := (m.upC 35 1 [33, 39, 43] (by decide))
  have Z1837 := (m.upC 35 1 [33, 39, 51] (by decide))
  have Z1838 := (m.upC 35 1 [33, 39, 3] (by decide))
  have Z1839 := (m.upC 35 1 [33, 43, 51] (by decide))
  have Z1841 := (m.upC 35 1 [33, 51, 3] (by decide))
  have Z1843 := (m.upC 35 1 [39, 43, 3] (by decide))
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
  have Z1881 := (m.upC 36 1 [37, 38, 52] (by decide))
  have Z1884 := (m.upC 36 1 [37, 32, 52] (by decide))
  have Z1886 := (m.upC 36 1 [37, 44, 52] (by decide))
  have Z1889 := (m.upC 36 1 [38, 32, 44] (by decide))
  have Z1890 := (m.upC 36 1 [38, 32, 52] (by decide))
  have Z1892 := (m.upC 36 1 [38, 44, 52] (by decide))
  have Z1895 := (m.upC 36 1 [32, 44, 52] (by decide))
  have Z1900 := (m.lowC 36 1 [37, 38, 32, 44, 4] (by decide))
  have Z1901 := (m.lowC 36 1 [37, 38, 32, 52, 4] (by decide))
  have Z1905 := (m.sepC 37 (by decide))
  have Z1912 := (m.upC 37 0 [36, 33, 5] (by decide))
  have Z1915 := (m.upC 37 0 [36, 53, 5] (by decide))
  have Z1918 := (m.upC 37 0 [39, 33, 5] (by decide))
  have Z1921 := (m.upC 37 0 [39, 53, 5] (by decide))
  have Z1924 := (m.upC 37 0 [33, 53, 5] (by decide))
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
  have Z1958 := (m.sepC 38 (by decide))
  have Z1962 := (m.upC 38 0 [39, 36, 6] (by decide))
  have Z1965 := (m.upC 38 0 [39, 34, 6] (by decide))
  have Z1967 := (m.upC 38 0 [39, 46, 6] (by decide))
  have Z1968 := (m.upC 38 0 [39, 54, 6] (by decide))
  have Z1973 := (m.upC 38 0 [36, 46, 6] (by decide))
  have Z1974 := (m.upC 38 0 [36, 54, 6] (by decide))
  have Z1976 := (m.upC 38 0 [34, 46, 6] (by decide))
  have Z1977 := (m.upC 38 0 [34, 54, 6] (by decide))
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
  have Z2025 := (m.upC 39 0 [37, 47, 55] (by decide))
  have Z2028 := (m.upC 39 0 [35, 47, 55] (by decide))
  have Z2033 := (m.lowC 39 0 [38, 37, 35, 47, 7] (by decide))
  have Z2034 := (m.lowC 39 0 [38, 37, 35, 55, 7] (by decide))
  have Z2035 := (m.lowC 39 0 [38, 37, 47, 55, 7] (by decide))
  have Z2038 := (m.upC 39 1 [38, 37, 35] (by decide))
  have Z2040 := (m.upC 39 1 [38, 37, 55] (by decide))
  have Z2043 := (m.upC 39 1 [38, 35, 55] (by decide))
  have Z2045 := (m.upC 39 1 [38, 47, 55] (by decide))
  have Z2048 := (m.upC 39 1 [37, 35, 47] (by decide))
  have Z2049 := (m.upC 39 1 [37, 35, 55] (by decide))
  have Z2051 := (m.upC 39 1 [37, 47, 55] (by decide))
  have Z2054 := (m.upC 39 1 [35, 47, 55] (by decide))
  have Z2059 := (m.lowC 39 1 [38, 37, 35, 47, 7] (by decide))
  have Z2061 := (m.lowC 39 1 [38, 37, 47, 55, 7] (by decide))
  have Z2063 := (m.lowC 39 1 [37, 35, 47, 55, 7] (by decide))
  have Z2070 := (m.upC 40 0 [41, 44, 56] (by decide))
  have Z2072 := (m.upC 40 0 [41, 32, 56] (by decide))
  have Z2074 := (m.upC 40 0 [41, 56, 8] (by decide))
  have Z2081 := (m.upC 40 0 [44, 32, 56] (by decide))
  have Z2083 := (m.upC 40 0 [44, 56, 8] (by decide))
  have Z2086 := (m.lowC 40 0 [41, 42, 44, 32, 8] (by decide))
  have Z2117 := (m.sepC 41 (by decide))
  have Z2126 := (m.upC 41 0 [40, 33, 9] (by decide))
  have Z2138 := (m.lowC 41 0 [40, 43, 45, 33, 57] (by decide))
  have Z2140 := (m.lowC 41 0 [40, 43, 45, 57, 9] (by decide))
  have Z2141 := (m.lowC 41 0 [40, 43, 33, 57, 9] (by decide))
  have Z2142 := (m.lowC 41 0 [40, 45, 33, 57, 9] (by decide))
  have Z2143 := (m.lowC 41 0 [43, 45, 33, 57, 9] (by decide))
  have Z2154 := (m.upC 41 1 [43, 45, 33] (by decide))
  have Z2156 := (m.upC 41 1 [43, 45, 9] (by decide))
  have Z2158 := (m.upC 41 1 [43, 33, 9] (by decide))
  have Z2161 := (m.upC 41 1 [45, 33, 9] (by decide))
  have Z2167 := (m.lowC 41 1 [40, 43, 33, 57, 9] (by decide))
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
  have Z2271 := (m.lowC 43 1 [42, 41, 47, 35, 11] (by decide))
  have Z2272 := (m.lowC 43 1 [42, 41, 47, 59, 11] (by decide))
  have Z2273 := (m.lowC 43 1 [42, 41, 35, 59, 11] (by decide))
  have Z2276 := (m.sepC 44 (by decide))
  have Z2289 := (m.upC 44 0 [46, 40, 12] (by decide))
  have Z2297 := (m.lowC 44 0 [45, 46, 40, 36, 60] (by decide))
  have Z2299 := (m.lowC 44 0 [45, 46, 40, 60, 12] (by decide))
  have Z2300 := (m.lowC 44 0 [45, 46, 36, 60, 12] (by decide))
  have Z2301 := (m.lowC 44 0 [45, 40, 36, 60, 12] (by decide))
  have Z2304 := (m.upC 44 1 [45, 46, 36] (by decide))
  have Z2306 := (m.upC 44 1 [45, 46, 12] (by decide))
  have Z2311 := (m.upC 44 1 [45, 36, 12] (by decide))
  have Z2328 := (m.lowC 44 1 [46, 40, 36, 60, 12] (by decide))
  have Z2329 := (m.sepC 45 (by decide))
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
  have Z2380 := (m.lowC 45 1 [44, 41, 37, 61, 13] (by decide))
  have Z2381 := (m.lowC 45 1 [47, 41, 37, 61, 13] (by decide))
  have Z2382 := (m.sepC 46 (by decide))
  have Z2384 := (m.upC 46 0 [47, 44, 38] (by decide))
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
  have Z2444 := (m.upC 47 0 [46, 39, 15] (by decide))
  have Z2456 := (m.lowC 47 0 [46, 45, 43, 39, 63] (by decide))
  have Z2458 := (m.lowC 47 0 [46, 45, 43, 63, 15] (by decide))
  have Z2459 := (m.lowC 47 0 [46, 45, 39, 63, 15] (by decide))
  have Z2460 := (m.lowC 47 0 [46, 43, 39, 63, 15] (by decide))
  have Z2461 := (m.lowC 47 0 [45, 43, 39, 63, 15] (by decide))
  have Z2463 := (m.upC 47 1 [46, 45, 39] (by decide))
  have Z2464 := (m.upC 47 1 [46, 45, 63] (by decide))
  have Z2466 := (m.upC 47 1 [46, 43, 39] (by decide))
  have Z2470 := (m.upC 47 1 [46, 39, 15] (by decide))
  have Z2471 := (m.upC 47 1 [46, 63, 15] (by decide))
  have Z2472 := (m.upC 47 1 [45, 43, 39] (by decide))
  have Z2474 := (m.upC 47 1 [45, 43, 15] (by decide))
  have Z2476 := (m.upC 47 1 [45, 39, 15] (by decide))
  have Z2479 := (m.upC 47 1 [43, 39, 15] (by decide))
  have Z2486 := (m.lowC 47 1 [46, 43, 39, 63, 15] (by decide))
  have Z2490 := (m.upC 48 0 [49, 50, 56] (by decide))
  have Z2493 := (m.upC 48 0 [49, 52, 56] (by decide))
  have Z2496 := (m.upC 48 0 [49, 56, 32] (by decide))
  have Z2497 := (m.upC 48 0 [49, 56, 16] (by decide))
  have Z2499 := (m.upC 48 0 [50, 52, 56] (by decide))
  have Z2502 := (m.upC 48 0 [50, 56, 32] (by decide))
  have Z2503 := (m.upC 48 0 [50, 56, 16] (by decide))
  have Z2505 := (m.upC 48 0 [52, 56, 32] (by decide))
  have Z2506 := (m.upC 48 0 [52, 56, 16] (by decide))
  have Z2547 := (m.upC 49 0 [48, 53, 33] (by decide))
  have Z2548 := (m.upC 49 0 [48, 53, 17] (by decide))
  have Z2551 := (m.upC 49 0 [48, 33, 17] (by decide))
  have Z2562 := (m.lowC 49 0 [48, 51, 53, 57, 33] (by decide))
  have Z2563 := (m.lowC 49 0 [48, 51, 53, 57, 17] (by decide))
  have Z2565 := (m.lowC 49 0 [48, 51, 57, 33, 17] (by decide))
  have Z2567 := (m.lowC 49 0 [51, 53, 57, 33, 17] (by decide))
  have Z2594 := (m.sepC 50 (by decide))
  have Z2610 := (m.upC 50 0 [48, 34, 18] (by decide))
  have Z2615 := (m.lowC 50 0 [51, 48, 54, 58, 34] (by decide))
  have Z2616 := (m.lowC 50 0 [51, 48, 54, 58, 18] (by decide))
  have Z2618 := (m.lowC 50 0 [51, 48, 58, 34, 18] (by decide))
  have Z2625 := (m.upC 50 1 [51, 54, 58] (by decide))
  have Z2638 := (m.upC 50 1 [54, 58, 18] (by decide))
  have Z2639 := (m.upC 50 1 [54, 34, 18] (by decide))
  have Z2640 := (m.upC 50 1 [58, 34, 18] (by decide))
  have Z2643 := (m.lowC 50 1 [51, 48, 54, 34, 18] (by decide))
  have Z2678 := (m.upC 51 1 [50, 55, 59] (by decide))
  have Z2679 := (m.upC 51 1 [50, 55, 35] (by decide))
  have Z2680 := (m.upC 51 1 [50, 55, 19] (by decide))
  have Z2681 := (m.upC 51 1 [50, 59, 35] (by decide))
  have Z2683 := (m.upC 51 1 [50, 35, 19] (by decide))
  have Z2690 := (m.upC 51 1 [55, 59, 35] (by decide))
  have Z2691 := (m.upC 51 1 [55, 59, 19] (by decide))
  have Z2692 := (m.upC 51 1 [55, 35, 19] (by decide))
  have Z2693 := (m.upC 51 1 [59, 35, 19] (by decide))
  have Z2694 := (m.lowC 51 1 [50, 49, 55, 59, 35] (by decide))
  have Z2695 := (m.lowC 51 1 [50, 49, 55, 59, 19] (by decide))
  have Z2697 := (m.lowC 51 1 [50, 49, 59, 35, 19] (by decide))
  have Z2700 := (m.sepC 52 (by decide))
  have Z2713 := (m.upC 52 0 [54, 48, 20] (by decide))
  have Z2721 := (m.lowC 52 0 [53, 54, 48, 60, 36] (by decide))
  have Z2722 := (m.lowC 52 0 [53, 54, 48, 60, 20] (by decide))
  have Z2726 := (m.lowC 52 0 [54, 48, 60, 36, 20] (by decide))
  have Z2729 := (m.upC 52 1 [53, 54, 36] (by decide))
  have Z2736 := (m.upC 52 1 [53, 36, 20] (by decide))
  have Z2742 := (m.upC 52 1 [54, 36, 20] (by decide))
  have Z2747 := (m.lowC 52 1 [53, 54, 48, 60, 36] (by decide))
  have Z2748 := (m.lowC 52 1 [53, 54, 48, 60, 20] (by decide))
  have Z2750 := (m.lowC 52 1 [53, 54, 60, 36, 20] (by decide))
  have Z2751 := (m.lowC 52 1 [53, 48, 60, 36, 20] (by decide))
  have Z2752 := (m.lowC 52 1 [54, 48, 60, 36, 20] (by decide))
  have Z2753 := (m.sepC 53 (by decide))
  have Z2754 := (m.upC 53 0 [52, 55, 49] (by decide))
  have Z2755 := (m.upC 53 0 [52, 55, 61] (by decide))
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
  have Z2777 := (m.lowC 53 0 [52, 55, 61, 37, 21] (by decide))
  have Z2781 := (m.upC 53 1 [52, 55, 61] (by decide))
  have Z2782 := (m.upC 53 1 [52, 55, 37] (by decide))
  have Z2783 := (m.upC 53 1 [52, 55, 21] (by decide))
  have Z2787 := (m.upC 53 1 [52, 61, 37] (by decide))
  have Z2788 := (m.upC 53 1 [52, 61, 21] (by decide))
  have Z2793 := (m.upC 53 1 [55, 61, 37] (by decide))
  have Z2794 := (m.upC 53 1 [55, 61, 21] (by decide))
  have Z2802 := (m.lowC 53 1 [52, 55, 49, 37, 21] (by decide))
  have Z2804 := (m.lowC 53 1 [52, 49, 61, 37, 21] (by decide))
  have Z2805 := (m.lowC 53 1 [55, 49, 61, 37, 21] (by decide))
  have Z2806 := (m.sepC 54 (by decide))
  have Z2807 := (m.upC 54 0 [55, 52, 50] (by decide))
  have Z2808 := (m.upC 54 0 [55, 52, 62] (by decide))
  have Z2809 := (m.upC 54 0 [55, 52, 38] (by decide))
  have Z2810 := (m.upC 54 0 [55, 52, 22] (by decide))
  have Z2811 := (m.upC 54 0 [55, 50, 62] (by decide))
  have Z2812 := (m.upC 54 0 [55, 50, 38] (by decide))
  have Z2813 := (m.upC 54 0 [55, 50, 22] (by decide))
  have Z2814 := (m.upC 54 0 [55, 62, 38] (by decide))
  have Z2815 := (m.upC 54 0 [55, 62, 22] (by decide))
  have Z2817 := (m.upC 54 0 [52, 50, 62] (by decide))
  have Z2818 := (m.upC 54 0 [52, 50, 38] (by decide))
  have Z2819 := (m.upC 54 0 [52, 50, 22] (by decide))
  have Z2820 := (m.upC 54 0 [52, 62, 38] (by decide))
  have Z2821 := (m.upC 54 0 [52, 62, 22] (by decide))
  have Z2823 := (m.upC 54 0 [50, 62, 38] (by decide))
  have Z2824 := (m.upC 54 0 [50, 62, 22] (by decide))
  have Z2829 := (m.lowC 54 0 [55, 52, 50, 38, 22] (by decide))
  have Z2830 := (m.lowC 54 0 [55, 52, 62, 38, 22] (by decide))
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
  have Z2853 := (m.lowC 54 1 [55, 52, 50, 62, 38] (by decide))
  have Z2854 := (m.lowC 54 1 [55, 52, 50, 62, 22] (by decide))
  have Z2855 := (m.lowC 54 1 [55, 52, 50, 38, 22] (by decide))
  have Z2857 := (m.lowC 54 1 [55, 50, 62, 38, 22] (by decide))
  have Z2858 := (m.lowC 54 1 [52, 50, 62, 38, 22] (by decide))
  have Z2859 := (m.sepC 55 (by decide))
  have Z2862 := (m.upC 55 0 [54, 53, 39] (by decide))
  have Z2875 := (m.upC 55 0 [53, 39, 23] (by decide))
  have Z2880 := (m.lowC 55 0 [54, 53, 51, 63, 39] (by decide))
  have Z2881 := (m.lowC 55 0 [54, 53, 51, 63, 23] (by decide))
  have Z2883 := (m.lowC 55 0 [54, 53, 63, 39, 23] (by decide))
  have Z2884 := (m.lowC 55 0 [54, 51, 63, 39, 23] (by decide))
  have Z2885 := (m.lowC 55 0 [53, 51, 63, 39, 23] (by decide))
  have Z2886 := (m.upC 55 1 [54, 53, 51] (by decide))
  have Z2889 := (m.upC 55 1 [54, 53, 23] (by decide))
  have Z2890 := (m.upC 55 1 [54, 51, 63] (by decide))
  have Z2891 := (m.upC 55 1 [54, 51, 39] (by decide))
  have Z2892 := (m.upC 55 1 [54, 51, 23] (by decide))
  have Z2893 := (m.upC 55 1 [54, 63, 39] (by decide))
  have Z2896 := (m.upC 55 1 [53, 51, 63] (by decide))
  have Z2897 := (m.upC 55 1 [53, 51, 39] (by decide))
  have Z2898 := (m.upC 55 1 [53, 51, 23] (by decide))
  have Z2899 := (m.upC 55 1 [53, 63, 39] (by decide))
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
  have Z2926 := (m.upC 56 0 [48, 40] (by decide))
  have Z2927 := (m.upC 56 0 [48, 24] (by decide))
  have Z2928 := (m.upC 56 0 [40, 24] (by decide))
  have Z2929 := (m.lowC 56 0 [57, 58, 60, 48, 40, 24] (by decide))
  have Z2930 := (m.upC 56 1 [57, 58] (by decide))
  have Z2936 := (m.upC 56 1 [58, 48] (by decide))
  have Z2937 := (m.upC 56 1 [58, 40] (by decide))
  have Z2938 := (m.upC 56 1 [58, 24] (by decide))
  have Z3026 := (m.upC 58 1 [59, 56, 62] (by decide))
  have Z3027 := (m.upC 58 1 [59, 56, 50] (by decide))
  have Z3029 := (m.upC 58 1 [59, 56, 26] (by decide))
  have Z3036 := (m.upC 58 1 [56, 62, 50] (by decide))
  have Z3038 := (m.upC 58 1 [56, 62, 26] (by decide))
  have Z3040 := (m.upC 58 1 [56, 50, 26] (by decide))
  have Z3050 := (m.lowC 58 1 [59, 62, 50, 42, 26] (by decide))
  have Z3052 := (m.sepC 59 (by decide))
  have Z3083 := (m.upC 59 1 [58, 63, 51] (by decide))
  have Z3084 := (m.upC 59 1 [58, 63, 43] (by decide))
  have Z3085 := (m.upC 59 1 [58, 63, 27] (by decide))
  have Z3086 := (m.upC 59 1 [58, 51, 43] (by decide))
  have Z3087 := (m.upC 59 1 [58, 51, 27] (by decide))
  have Z3088 := (m.upC 59 1 [58, 43, 27] (by decide))
  have Z3096 := (m.upC 59 1 [63, 51, 27] (by decide))
  have Z3098 := (m.upC 59 1 [51, 43, 27] (by decide))
  have Z3104 := (m.lowC 59 1 [57, 63, 51, 43, 27] (by decide))
  have Z3158 := (m.sepC 61 (by decide))
  have Z3179 := (m.lowC 61 0 [60, 63, 57, 53, 45] (by decide))
  have Z3180 := (m.lowC 61 0 [60, 63, 57, 53, 29] (by decide))
  have Z3181 := (m.lowC 61 0 [60, 63, 57, 45, 29] (by decide))
  have Z3184 := (m.lowC 61 0 [63, 57, 53, 45, 29] (by decide))
  have Z3198 := (m.upC 61 1 [63, 53, 45] (by decide))
  have Z3200 := (m.upC 61 1 [63, 45, 29] (by decide))
  have Z3204 := (m.upC 61 1 [53, 45, 29] (by decide))
  have Z3206 := (m.lowC 61 1 [60, 63, 57, 53, 29] (by decide))
  have Z3211 := (m.sepC 62 (by decide))
  have Z3231 := (m.upC 62 0 [54, 46, 30] (by decide))
  have Z3232 := (m.lowC 62 0 [63, 60, 58, 54, 46] (by decide))
  have Z3233 := (m.lowC 62 0 [63, 60, 58, 54, 30] (by decide))
  have Z3234 := (m.lowC 62 0 [63, 60, 58, 46, 30] (by decide))
  have Z3236 := (m.lowC 62 0 [63, 58, 54, 46, 30] (by decide))
  have Z3237 := (m.lowC 62 0 [60, 58, 54, 46, 30] (by decide))
  have Z3242 := (m.upC 62 1 [63, 58, 54] (by decide))
  have Z3243 := (m.upC 62 1 [63, 58, 46] (by decide))
  have Z3244 := (m.upC 62 1 [63, 58, 30] (by decide))
  have Z3245 := (m.upC 62 1 [63, 54, 46] (by decide))
  have Z3246 := (m.upC 62 1 [63, 54, 30] (by decide))
  have Z3247 := (m.upC 62 1 [63, 46, 30] (by decide))
  have Z3255 := (m.upC 62 1 [58, 54, 30] (by decide))
  have Z3256 := (m.upC 62 1 [58, 46, 30] (by decide))
  have Z3257 := (m.upC 62 1 [54, 46, 30] (by decide))
  have Z3261 := (m.lowC 62 1 [63, 60, 54, 46, 30] (by decide))
  have Z3291 := (m.upC 63 1 [62, 61, 59] (by decide))
  have Z3292 := (m.upC 63 1 [62, 61, 55] (by decide))
  have Z3293 := (m.upC 63 1 [62, 61, 47] (by decide))
  have Z3294 := (m.upC 63 1 [62, 61, 31] (by decide))
  have Z3298 := (m.upC 63 1 [62, 55, 47] (by decide))
  have Z3299 := (m.upC 63 1 [62, 55, 31] (by decide))
  have Z3300 := (m.upC 63 1 [62, 47, 31] (by decide))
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
  have Z3323 := (m.bitC 0 3 (by decide))
  have Z3325 := (m.bitC 0 4 (by decide))
  have Z3327 := (m.bitC 0 5 (by decide))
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
  have Z3412 := (m.bitC 9 0 (by decide))
  have Z3413 := (m.bitC 9 1 (by decide))
  have Z3415 := (m.bitC 9 2 (by decide))
  have Z3417 := (m.bitC 9 3 (by decide))
  have Z3422 := (m.bitC 10 0 (by decide))
  have Z3424 := (m.bitC 10 1 (by decide))
  have Z3425 := (m.bitC 10 2 (by decide))
  have Z3437 := (m.bitC 11 4 (by decide))
  have Z3441 := (m.bitC 12 0 (by decide))
  have Z3443 := (m.bitC 12 1 (by decide))
  have Z3445 := (m.bitC 12 2 (by decide))
  have Z3446 := (m.bitC 12 3 (by decide))
  have Z3469 := (m.bitC 15 0 (by decide))
  have Z3470 := (m.bitC 15 1 (by decide))
  have Z3472 := (m.bitC 15 3 (by decide))
  have Z3473 := (m.bitC 15 4 (by decide))
  have Z3477 := (m.bitC 16 0 (by decide))
  have Z3488 := (m.bitC 17 0 (by decide))
  have Z3491 := (m.bitC 17 2 (by decide))
  have Z3495 := (m.bitC 17 4 (by decide))
  have Z3500 := (m.bitC 18 1 (by decide))
  have Z3501 := (m.bitC 18 2 (by decide))
  have Z3505 := (m.bitC 18 4 (by decide))
  have Z3512 := (m.bitC 19 3 (by decide))
  have Z3517 := (m.bitC 20 0 (by decide))
  have Z3519 := (m.bitC 20 1 (by decide))
  have Z3521 := (m.bitC 20 2 (by decide))
  have Z3522 := (m.bitC 20 3 (by decide))
  have Z3524 := (m.bitC 20 4 (by decide))
  have Z3545 := (m.bitC 23 0 (by decide))
  have Z3546 := (m.bitC 23 1 (by decide))
  have Z3547 := (m.bitC 23 2 (by decide))
  have Z3550 := (m.bitC 23 4 (by decide))
  have Z3553 := (m.bitC 24 0 (by decide))
  have Z3555 := (m.bitC 24 1 (by decide))
  have Z3564 := (m.bitC 25 1 (by decide))
  have Z3572 := (m.bitC 26 0 (by decide))
  have Z3581 := (m.bitC 27 0 (by decide))
  have Z3582 := (m.bitC 27 1 (by decide))
  have Z3586 := (m.bitC 27 4 (by decide))
  have Z3589 := (m.bitC 28 0 (by decide))
  have Z3598 := (m.bitC 29 0 (by decide))
  have Z3602 := (m.bitC 29 3 (by decide))
  have Z3603 := (m.bitC 29 4 (by decide))
  have Z3610 := (m.bitC 30 3 (by decide))
  have Z3611 := (m.bitC 30 4 (by decide))
  have Z3613 := (m.conC 5 (by decide))
  have Z3616 := (m.bitC 31 2 (by decide))
  have Z3632 := (m.bitC 33 0 (by decide))
  have Z3633 := (m.bitC 33 1 (by decide))
  have Z3635 := (m.bitC 33 2 (by decide))
  have Z3641 := (m.bitC 33 5 (by decide))
  have Z3642 := (m.bitC 34 0 (by decide))
  have Z3644 := (m.bitC 34 1 (by decide))
  have Z3645 := (m.bitC 34 2 (by decide))
  have Z3651 := (m.bitC 34 5 (by decide))
  have Z3656 := (m.bitC 35 3 (by decide))
  have Z3661 := (m.bitC 36 0 (by decide))
  have Z3663 := (m.bitC 36 1 (by decide))
  have Z3665 := (m.bitC 36 2 (by decide))
  have Z3668 := (m.bitC 36 4 (by decide))
  have Z3670 := (m.bitC 36 5 (by decide))
  have Z3689 := (m.bitC 39 0 (by decide))
  have Z3691 := (m.bitC 39 2 (by decide))
  have Z3696 := (m.bitC 39 5 (by decide))
  have Z3703 := (m.bitC 40 3 (by decide))
  have Z3708 := (m.bitC 41 1 (by decide))
  have Z3733 := (m.bitC 44 0 (by decide))
  have Z3754 := (m.bitC 46 3 (by decide))
  have Z3756 := (m.conC 4 (by decide))
  have Z3760 := (m.bitC 47 2 (by decide))
  have Z3776 := (m.bitC 49 1 (by decide))
  have Z3784 := (m.bitC 50 0 (by decide))
  have Z3801 := (m.bitC 52 0 (by decide))
  have Z3810 := (m.bitC 53 0 (by decide))
  have Z3811 := (m.bitC 53 1 (by decide))
  have Z3813 := (m.bitC 53 2 (by decide))
  have Z3816 := (m.bitC 53 4 (by decide))
  have Z3817 := (m.bitC 53 5 (by decide))
  have Z3818 := (m.bitC 54 0 (by decide))
  have Z3823 := (m.conC 3 (by decide))
  have Z3824 := (m.bitC 54 4 (by decide))
  have Z3825 := (m.bitC 54 5 (by decide))
  have Z3828 := (m.bitC 55 2 (by decide))
  have Z3833 := (m.bitC 56 0 (by decide))
  have Z3854 := (m.conC 2 (by decide))
  have Z3858 := (m.bitC 59 0 (by decide))
  have Z3859 := (m.bitC 59 1 (by decide))
  have Z3860 := (m.bitC 59 2 (by decide))
  have Z3861 := (m.conC 8 (by decide))
  have Z3862 := (m.bitC 59 3 (by decide))
  have Z3863 := (m.bitC 59 4 (by decide))
  have Z3866 := (m.conC 0 (by decide))
  have Z3868 := (m.conC 1 (by decide))
  have Z3875 := (m.conC 7 (by decide))
  have Z3876 := (m.bitC 61 2 (by decide))
  have Z3881 := (m.conC 6 (by decide))
  have Z3883 := (m.bitC 62 2 (by decide))
  have Z3893 := (m.unitC 4 0 (by decide))
  have Z3894 := (m.unitC 4 1 (by decide))
  have Z3919 := (m.pairC 1 0 42 0 (by decide))
  have Z3920 := (m.pairC 1 1 42 0 (by decide))
  have Z3959 := (m.pairC 2 0 42 0 (by decide))
  have Z3960 := (m.pairC 2 1 42 0 (by decide))
  have Z3995 := (m.pairC 7 0 42 0 (by decide))
  have Z3996 := (m.pairC 7 1 42 0 (by decide))
  have Z4015 := (m.pairC 11 0 19 0 (by decide))
  have Z4016 := (m.pairC 11 0 25 0 (by decide))
  have Z4017 := (m.pairC 11 0 26 0 (by decide))
  have Z4018 := (m.pairC 11 0 28 0 (by decide))
  have Z4019 := (m.pairC 11 0 31 0 (by decide))
  have Z4020 := (m.pairC 11 0 35 0 (by decide))
  have Z4021 := (m.pairC 11 0 41 0 (by decide))
  have Z4022 := (m.pairC 11 0 42 0 (by decide))
  have Z4023 := (m.pairC 11 0 44 0 (by decide))
  have Z4024 := (m.pairC 11 0 47 0 (by decide))
  have Z4026 := (m.pairC 11 0 50 0 (by decide))
  have Z4027 := (m.pairC 11 0 52 0 (by decide))
  have Z4028 := (m.pairC 11 0 55 0 (by decide))
  have Z4029 := (m.pairC 11 0 59 0 (by decide))
  have Z4030 := (m.pairC 11 0 61 0 (by decide))
  have Z4031 := (m.pairC 11 0 62 0 (by decide))
  have Z4032 := (m.pairC 19 0 25 0 (by decide))
  have Z4033 := (m.pairC 19 0 26 0 (by decide))
  have Z4034 := (m.pairC 19 0 28 0 (by decide))
  have Z4035 := (m.pairC 19 0 31 0 (by decide))
  have Z4036 := (m.pairC 19 0 35 0 (by decide))
  have Z4037 := (m.pairC 19 0 41 0 (by decide))
  have Z4038 := (m.pairC 19 0 42 0 (by decide))
  have Z4039 := (m.pairC 19 0 44 0 (by decide))
  have Z4040 := (m.pairC 19 0 47 0 (by decide))
  have Z4042 := (m.pairC 19 0 50 0 (by decide))
  have Z4043 := (m.pairC 19 0 52 0 (by decide))
  have Z4044 := (m.pairC 19 0 55 0 (by decide))
  have Z4045 := (m.pairC 19 0 59 0 (by decide))
  have Z4046 := (m.pairC 19 0 61 0 (by decide))
  have Z4047 := (m.pairC 19 0 62 0 (by decide))
  have Z4048 := (m.pairC 25 0 26 0 (by decide))
  have Z4049 := (m.pairC 25 0 28 0 (by decide))
  have Z4050 := (m.pairC 25 0 31 0 (by decide))
  have Z4051 := (m.pairC 25 0 35 0 (by decide))
  have Z4052 := (m.pairC 25 0 41 0 (by decide))
  have Z4053 := (m.pairC 25 0 42 0 (by decide))
  have Z4054 := (m.pairC 25 0 44 0 (by decide))
  have Z4055 := (m.pairC 25 0 47 0 (by decide))
  have Z4057 := (m.pairC 25 0 50 0 (by decide))
  have Z4058 := (m.pairC 25 0 52 0 (by decide))
  have Z4059 := (m.pairC 25 0 55 0 (by decide))
  have Z4060 := (m.pairC 25 0 59 0 (by decide))
  have Z4061 := (m.pairC 25 0 61 0 (by decide))
  have Z4062 := (m.pairC 25 0 62 0 (by decide))
  have Z4063 := (m.pairC 26 0 28 0 (by decide))
  have Z4064 := (m.pairC 26 0 31 0 (by decide))
  have Z4065 := (m.pairC 26 0 35 0 (by decide))
  have Z4066 := (m.pairC 26 0 41 0 (by decide))
  have Z4067 := (m.pairC 26 0 42 0 (by decide))
  have Z4068 := (m.pairC 26 0 44 0 (by decide))
  have Z4069 := (m.pairC 26 0 47 0 (by decide))
  have Z4071 := (m.pairC 26 0 50 0 (by decide))
  have Z4072 := (m.pairC 26 0 52 0 (by decide))
  have Z4073 := (m.pairC 26 0 55 0 (by decide))
  have Z4074 := (m.pairC 26 0 59 0 (by decide))
  have Z4075 := (m.pairC 26 0 61 0 (by decide))
  have Z4076 := (m.pairC 26 0 62 0 (by decide))
  have Z4077 := (m.pairC 28 0 31 0 (by decide))
  have Z4078 := (m.pairC 28 0 35 0 (by decide))
  have Z4079 := (m.pairC 28 0 41 0 (by decide))
  have Z4080 := (m.pairC 28 0 42 0 (by decide))
  have Z4082 := (m.pairC 28 0 47 0 (by decide))
  have Z4084 := (m.pairC 28 0 50 0 (by decide))
  have Z4085 := (m.pairC 28 0 52 0 (by decide))
  have Z4086 := (m.pairC 28 0 55 0 (by decide))
  have Z4087 := (m.pairC 28 0 59 0 (by decide))
  have Z4088 := (m.pairC 28 0 61 0 (by decide))
  have Z4089 := (m.pairC 28 0 62 0 (by decide))
  have Z4090 := (m.pairC 31 0 35 0 (by decide))
  have Z4091 := (m.pairC 31 0 41 0 (by decide))
  have Z4092 := (m.pairC 31 0 42 0 (by decide))
  have Z4093 := (m.pairC 31 0 44 0 (by decide))
  have Z4094 := (m.pairC 31 0 47 0 (by decide))
  have Z4096 := (m.pairC 31 0 50 0 (by decide))
  have Z4097 := (m.pairC 31 0 52 0 (by decide))
  have Z4098 := (m.pairC 31 0 55 0 (by decide))
  have Z4099 := (m.pairC 31 0 59 0 (by decide))
  have Z4100 := (m.pairC 31 0 61 0 (by decide))
  have Z4101 := (m.pairC 31 0 62 0 (by decide))
  have Z4102 := (m.pairC 35 0 41 0 (by decide))
  have Z4103 := (m.pairC 35 0 42 0 (by decide))
  have Z4105 := (m.pairC 35 0 47 0 (by decide))
  have Z4107 := (m.pairC 35 0 50 0 (by decide))
  have Z4108 := (m.pairC 35 0 52 0 (by decide))
  have Z4109 := (m.pairC 35 0 55 0 (by decide))
  have Z4110 := (m.pairC 35 0 59 0 (by decide))
  have Z4111 := (m.pairC 35 0 61 0 (by decide))
  have Z4112 := (m.pairC 35 0 62 0 (by decide))
  have Z4113 := (m.pairC 41 0 42 0 (by decide))
  have Z4114 := (m.pairC 41 0 44 0 (by decide))
  have Z4115 := (m.pairC 41 0 47 0 (by decide))
  have Z4117 := (m.pairC 41 0 50 0 (by decide))
  have Z4118 := (m.pairC 41 0 52 0 (by decide))
  have Z4119 := (m.pairC 41 0 55 0 (by decide))
  have Z4120 := (m.pairC 41 0 59 0 (by decide))
  have Z4121 := (m.pairC 41 0 61 0 (by decide))
  have Z4122 := (m.pairC 41 0 62 0 (by decide))
  have Z4123 := (m.pairC 42 0 44 0 (by decide))
  have Z4124 := (m.pairC 42 0 47 0 (by decide))
  have Z4126 := (m.pairC 42 0 50 0 (by decide))
  have Z4127 := (m.pairC 42 0 52 0 (by decide))
  have Z4128 := (m.pairC 42 0 55 0 (by decide))
  have Z4129 := (m.pairC 42 0 59 0 (by decide))
  have Z4130 := (m.pairC 42 0 61 0 (by decide))
  have Z4131 := (m.pairC 42 0 62 0 (by decide))
  have Z4132 := (m.pairC 44 0 47 0 (by decide))
  have Z4134 := (m.pairC 44 0 50 0 (by decide))
  have Z4135 := (m.pairC 44 0 52 0 (by decide))
  have Z4136 := (m.pairC 44 0 55 0 (by decide))
  have Z4137 := (m.pairC 44 0 59 0 (by decide))
  have Z4138 := (m.pairC 44 0 61 0 (by decide))
  have Z4139 := (m.pairC 44 0 62 0 (by decide))
  have Z4141 := (m.pairC 47 0 50 0 (by decide))
  have Z4142 := (m.pairC 47 0 52 0 (by decide))
  have Z4143 := (m.pairC 47 0 55 0 (by decide))
  have Z4144 := (m.pairC 47 0 59 0 (by decide))
  have Z4145 := (m.pairC 47 0 61 0 (by decide))
  have Z4146 := (m.pairC 47 0 62 0 (by decide))
  have Z4153 := (m.pairC 50 0 52 0 (by decide))
  have Z4154 := (m.pairC 50 0 55 0 (by decide))
  have Z4155 := (m.pairC 50 0 59 0 (by decide))
  have Z4156 := (m.pairC 50 0 61 0 (by decide))
  have Z4157 := (m.pairC 50 0 62 0 (by decide))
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
  intro h43 h44 h50 h52 h58 h59 h61 h64 h107 h110 h114 h123 h125 h188
  have u43 := negOk (f:=f) (i:=43) (fun eq => h43 ((cell (p:=z) (x:=42) (s:=0) (by decide) (by decide)).mp eq))
  have u44 := negOk (f:=f) (i:=44) (fun eq => h44 ((cell (p:=z) (x:=43) (s:=0) (by decide) (by decide)).mp eq))
  have u50 := posOk (f:=f) (i:=50) ((cell (p:=z) (x:=49) (s:=0) (by decide) (by decide)).mpr h50)
  have u52 := negOk (f:=f) (i:=52) (fun eq => h52 ((cell (p:=z) (x:=51) (s:=0) (by decide) (by decide)).mp eq))
  have u58 := negOk (f:=f) (i:=58) (fun eq => h58 ((cell (p:=z) (x:=57) (s:=0) (by decide) (by decide)).mp eq))
  have u59 := negOk (f:=f) (i:=59) (fun eq => h59 ((cell (p:=z) (x:=58) (s:=0) (by decide) (by decide)).mp eq))
  have u61 := negOk (f:=f) (i:=61) (fun eq => h61 ((cell (p:=z) (x:=60) (s:=0) (by decide) (by decide)).mp eq))
  have u64 := negOk (f:=f) (i:=64) (fun eq => h64 ((cell (p:=z) (x:=63) (s:=0) (by decide) (by decide)).mp eq))
  have u107 := negOk (f:=f) (i:=107) (fun eq => h107 ((cell (p:=z) (x:=42) (s:=1) (by decide) (by decide)).mp eq))
  have u110 := posOk (f:=f) (i:=110) ((cell (p:=z) (x:=45) (s:=1) (by decide) (by decide)).mpr h110)
  have u114 := negOk (f:=f) (i:=114) (fun eq => h114 ((cell (p:=z) (x:=49) (s:=1) (by decide) (by decide)).mp eq))
  have u123 := posOk (f:=f) (i:=123) ((cell (p:=z) (x:=58) (s:=1) (by decide) (by decide)).mpr h123)
  have u125 := negOk (f:=f) (i:=125) (fun eq => h125 ((cell (p:=z) (x:=60) (s:=1) (by decide) (by decide)).mp eq))
  have u188 := posOk (f:=f) (i:=188) ((endpointIff z 59 (by decide)).mpr h188)
  have u1 := Z1
  have u65 := Z2
  have u6 := Z247
  have u70 := Z248
  have u7 := Z281
  have u71 := Z282
  have u46 := (R u110 Z2329 110)
  have u57 := Z2912
  have u121 := Z2913
  have u122 := (R u123 (R u121 Z2930 121) 123)
  have u113 := (R u123 (R u121 Z2936 121) 123)
  have u105 := (R u123 (R u121 Z2937 121) 123)
  have u89 := (R u123 (R u121 Z2938 121) 123)
  have u206 := (R u188 Z3858 188)
  have u208 := (R u188 Z3859 188)
  have u209 := (R u188 Z3860 188)
  have u210 := (R u209 Z3861 209)
  have u212 := (R u188 Z3862 188)
  have u214 := (R u188 Z3863 188)
  have u207 := (R u208 Z3875 208)
  have u190 := (R Z3876 u210 210)
  have u205 := (R u206 Z3881 206)
  have u191 := (R Z3883 u210 210)
  have u5 := Z3893
  have u69 := Z3894
  have u2 := (R (R Z3919 u43 43) u107 107)
  have u66 := (R (R Z3920 u43 43) u107 107)
  have u3 := (R (R Z3959 u43 43) u107 107)
  have u67 := (R (R Z3960 u43 43) u107 107)
  have u8 := (R (R Z3995 u43 43) u107 107)
  have u72 := (R (R Z3996 u43 43) u107 107)
  have u211 := (R u212 Z3335 212)
  have u213 := (R u214 Z3337 214)
  have u140 := (R Z3437 u213 213)
  have u145 := (R Z3477 u205 205)
  have u148 := (R Z3512 u211 211)
  have u154 := (R Z3564 u207 207)
  have u155 := (R Z3572 u205 205)
  have u157 := (R Z3589 u205 205)
  have u160 := (R Z3616 u210 210)
  have u164 := (R Z3656 u211 211)
  have u170 := (R Z3708 u207 207)
  have u173 := (R Z3733 u205 205)
  have u176 := (R Z3760 u210 210)
  have u178 := (R Z3776 u207 207)
  have u179 := (R Z3784 u205 205)
  have u181 := (R Z3801 u205 205)
  have u184 := (R Z3828 u210 210)
  have u185 := (R Z3833 u205 205)
  have good : Claims4 f s2440891 := ⟨⟨⟨⟨⟨⟨(R u1 Z15 1),Z3491,(R u1 Z15 1),(R u1 Z15 1)⟩,Z1041,Z1584,(R u110 Z2476 110)⟩,⟨⟨(R Z469 u66 66),Z4023,(R Z469 u66 66),(R Z469 u66 66)⟩,Z1191,Z1799,(R u50 Z2765 50)⟩,⟨⟨(R u70 Z673 70),Z4093,(R u70 Z673 70),(R u70 Z673 70)⟩,Z1385,(R u7 Z1978 7),Z2889⟩,⟨(R Z866 u2 2),Z1494,(R (R (R Z2297 u46 46) u61 61) u173 173),Z3257⟩⟩,⟨⟨⟨(R (R (R Z190 u66 66) u67 67) u72 72),Z3581,(R (R (R Z190 u66 66) u67 67) u72 72),(R (R (R Z190 u66 66) u67 67) u72 72)⟩,(R u6 Z1074 6),Z1624,(R (R (R (R u50 Z2563 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z550 u44 44) u140 140),Z4040,(R (R Z550 u44 44) u140 140),(R (R Z550 u44 44) u140 140)⟩,(R u57 Z1229 57),Z1841,(R Z2805 u114 114)⟩,⟨⟨(R u71 Z717 71),Z4112,(R u71 Z717 71),(R u71 Z717 71)⟩,Z1406,Z2028,Z2909⟩,⟨(R Z919 u3 3),Z1518,(R u110 Z2365 110),Z3308⟩⟩,⟨⟨⟨Z368,Z3651,Z368,Z368⟩,(R u7 Z1116 7),(R u65 Z1670 65),Z2681⟩,⟨⟨Z577,Z4058,Z577,Z577⟩,(R (R Z1295 u58 58) u154 154),Z1886,Z2823⟩,⟨⟨(R Z760 u8 8),(R (R Z4130 u43 43) u107 107),(R Z760 u8 8),(R Z760 u8 8)⟩,Z1423,(R u57 Z2072 57),(R u123 Z3084 123)⟩,⟨(R (R Z973 u52 52) u148 148),Z1537,Z2386,Z3328⟩⟩,⟨⟨⟨Z431,Z3817,Z431,Z431⟩,(R u71 Z1153 71),Z1730,Z2742⟩,⟨⟨Z625,Z4075,Z625,Z625⟩,(R u123 Z1357 123),(R u70 Z1941 70),Z2846⟩,⟨⟨(R u1 Z800 1),Z4154,(R u1 Z800 1),(R u1 Z800 1)⟩,(R (R Z1477 u89 89) u125 125),(R (R Z2167 u105 105) u122 122),(R (R Z3206 u122 122) u125 125)⟩,⟨Z1001,Z1563,(R Z2433 u107 107),Z3412⟩⟩⟩,⟨⟨⟨⟨(R u65 Z31 65),Z3505,(R u65 Z31 65),(R u65 Z31 65)⟩,(R Z1051 u69 69),Z1595,(R u57 (R u50 Z2493 50) 57)⟩,⟨⟨Z480,Z4028,Z480,Z480⟩,Z1198,(R (R (R Z1820 u44 44) u52 52) u164 164),(R u50 Z2770 50)⟩,⟨⟨(R u110 (R u70 Z679 70) 110),Z4098,(R u110 (R u70 Z679 70) 110),(R u110 (R u70 Z679 70) 110)⟩,Z1389,(R u71 Z1997 71),Z2893⟩,⟨Z882,Z1500,(R u110 Z2304 110),Z3293⟩⟩,⟨⟨⟨(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),Z3602,(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8),(R (R u6 (R (R Z264 u2 2) u5 5) 6) u8 8)⟩,(R u70 Z1089 70),Z1634,Z2610⟩,⟨⟨Z557,Z4045,Z557,Z557⟩,(R u57 Z1235 57),Z1848,Z2809⟩,⟨⟨(R u71 Z726 71),Z4117,(R u71 Z726 71),(R u71 Z726 71)⟩,Z1411,Z2038,(R u57 Z2927 57)⟩,⟨Z926,Z1523,(R u110 Z2369 110),Z3313⟩⟩,⟨⟨⟨(R u1 Z377 1),Z3668,(R u1 Z377 1),(R u1 Z377 1)⟩,(R u7 Z1124 7),Z1693,Z2692⟩,⟨⟨Z590,Z4062,Z590,Z590⟩,(R (R Z1319 u89 89) u122 122),Z1895,Z2833⟩,⟨⟨Z772,Z4135,Z772,Z772⟩,Z1428,(R Z2086 u43 43),(R u123 Z3088 123)⟩,⟨Z978,Z1543,Z2398,Z3372⟩⟩,⟨⟨⟨Z440,Z3825,Z440,Z440⟩,Z1163,(R (R Z1745 u66 66) u114 114),(R (R Z2751 u113 113) u125 125)⟩,⟨⟨Z633,Z4079,Z633,Z633⟩,(R u123 Z1368 123),(R u110 (R u70 Z1949 70) 110),Z2855⟩,⟨⟨(R u65 Z821 65),Z4158,(R u65 Z821 65),(R u65 Z821 65)⟩,Z1481,Z2263,(R (R (R (R Z3233 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z1013,Z1569,(R (R (R (R Z2456 u44 44) u46 46) u64 64) u176 176),Z3422⟩⟩⟩,⟨⟨⟨⟨Z141,Z3522,Z141,Z141⟩,Z1057,(R (R Z1613 u64 64) u160 160),(R u57 Z2502 57)⟩,⟨⟨Z506,Z4032,Z506,Z506⟩,Z1207,Z1826,Z2782⟩,⟨⟨(R u7 Z694 7),Z4102,(R u7 Z694 7),(R u7 Z694 7)⟩,Z1393,(R u71 Z2003 71),Z2899⟩,⟨Z898,Z1509,(R u110 Z2356 110),Z3300⟩⟩,⟨⟨⟨(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),Z3613,(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72),(R (R u70 (R (R Z280 u66 66) u69 69) 70) u72 72)⟩,(R u70 Z1097 70),Z1638,(R u123 Z2625 123)⟩,⟨⟨Z566,Z4049,Z566,Z566⟩,Z1274,Z1852,Z2813⟩,⟨⟨(R u71 Z732 71),Z4121,(R u71 Z732 71),(R u71 Z732 71)⟩,Z1415,Z2048,(R u123 (R u121 Z3027 121) 123)⟩,⟨Z935,Z1529,(R u110 Z2376 110),Z3317⟩⟩,⟨⟨⟨(R u65 Z396 65),Z3696,(R u65 Z396 65),(R u65 Z396 65)⟩,(R u7 Z1130 7),Z1704,(R Z2697 u114 114)⟩,⟨⟨(R Z602 u5 5),Z4066,(R Z602 u5 5),(R Z602 u5 5)⟩,Z1333,(R u6 Z1912 6),Z2837⟩,⟨⟨Z781,Z4139,Z781,Z781⟩,(R (R Z1450 u61 61) u157 157),(R (R (R (R Z2140 u44 44) u46 46) u58 58) u170 170),Z3158⟩,⟨Z985,Z1547,Z2412,Z3378⟩⟩,⟨⟨⟨Z450,Z4015,Z450,Z450⟩,Z1174,Z1758,Z2755⟩,⟨⟨(R u6 Z644 6),Z4085,(R u6 Z644 6),(R u6 Z644 6)⟩,Z1377,(R u7 Z1962 7),Z2862⟩,⟨⟨Z845,Z4162,Z845,Z845⟩,Z1485,Z2267,(R u123 Z3242 123)⟩,⟨(R Z1027 u5 5),Z1573,(R (R (R (R Z2461 u44 44) u46 46) u64 64) u176 176),Z3443⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z164 u2 2) u3 3) u8 8),Z3547,(R (R (R Z164 u2 2) u3 3) u8 8),(R (R (R Z164 u2 2) u3 3) u8 8)⟩,(R u6 Z1067 6),Z1617,(R u50 Z2547 50)⟩,⟨⟨(R (R Z525 u67 67) u107 107),Z4036,(R (R Z525 u67 67) u107 107),(R (R Z525 u67 67) u107 107)⟩,(R u57 Z1220 57),Z1836,Z2793⟩,⟨⟨(R u7 Z701 7),Z4108,(R u7 Z701 7),(R u7 Z701 7)⟩,Z1402,Z2016,Z2904⟩,⟨Z907,Z1513,(R u110 Z2360 110),Z3304⟩⟩,⟨⟨⟨(R u71 Z311 71),Z3641,(R u71 Z311 71),(R u71 Z311 71)⟩,(R u70 Z1103 70),(R u1 Z1647 1),(R Z2643 u113 113)⟩,⟨⟨Z572,(R (R Z4053 u43 43) u107 107),Z572,Z572⟩,Z1286,(R Z1874 u5 5),Z2818⟩,⟨⟨Z749,(R (R Z4126 u43 43) u107 107),Z749,Z749⟩,Z1419,(R Z2059 u72 72),(R u123 (R u121 Z3040 121) 123)⟩,⟨Z951,Z1533,(R u110 Z2381 110),Z3321⟩⟩,⟨⟨⟨Z421,Z3810,Z421,Z421⟩,(R u71 Z1146 71),(R Z1715 u2 2),(R (R Z2722 u61 61) u181 181)⟩,⟨⟨Z616,Z4071,Z616,Z616⟩,(R (R Z1347 u59 59) u155 155),(R u6 Z1924 6),Z2841⟩,⟨⟨(R Z789 u72 72),Z4144,(R Z789 u72 72),(R Z789 u72 72)⟩,(R (R Z1454 u61 61) u157 157),(R u110 Z2154 110),(R (R (R (R Z3184 u46 46) u58 58) u64 64) u190 190)⟩,⟨Z997,Z1553,Z2424,Z3385⟩⟩,⟨⟨⟨Z459,Z4019,Z459,Z459⟩,(R Z1186 u8 8),Z1778,(R u50 Z2760 50)⟩,⟨⟨(R u70 Z664 70),Z4089,(R u70 Z664 70),(R u70 Z664 70)⟩,Z1381,(R u7 Z1973 7),(R (R Z2883 u64 64) u184 184)⟩,⟨⟨Z856,Z4166,Z856,Z856⟩,Z1490,(R Z2272 u107 107),Z3246⟩,⟨Z1034,Z1579,Z2470,Z3470⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z16 1),Z3495,(R u1 Z16 1),(R u1 Z16 1)⟩,Z1043,Z1585,Z2479⟩,⟨⟨(R Z472 u66 66),Z4024,(R Z472 u66 66),(R Z472 u66 66)⟩,Z1193,Z1800,(R u50 Z2766 50)⟩,⟨⟨(R u110 (R u70 Z674 70) 110),Z4094,(R u110 (R u70 Z674 70) 110),(R u110 (R u70 Z674 70) 110)⟩,Z1386,(R u71 Z1988 71),Z2890⟩,⟨Z872,Z1496,(R (R (R Z2299 u46 46) u61 61) u173 173),(R Z3261 u125 125)⟩⟩,⟨⟨⟨(R u6 Z261 6),Z3582,(R u6 Z261 6),(R u6 Z261 6)⟩,(R u6 Z1076 6),Z1627,(R (R (R (R u50 Z2565 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z552 u44 44) u140 140),Z4042,(R (R Z552 u44 44) u140 140),(R (R Z552 u44 44) u140 140)⟩,(R u57 Z1231 57),Z1843,Z2806⟩,⟨⟨(R u71 Z720 71),(R (R Z4113 u43 43) u107 107),(R u71 Z720 71),(R u71 Z720 71)⟩,Z1407,(R Z2033 u8 8),Z2910⟩,⟨(R Z921 u3 3),Z1519,(R u110 Z2366 110),Z3309⟩⟩,⟨⟨⟨(R u1 Z370 1),Z3661,(R u1 Z370 1),(R u1 Z370 1)⟩,(R u7 Z1118 7),(R u65 Z1673 65),Z2683⟩,⟨⟨Z578,Z4059,Z578,Z578⟩,Z1312,Z1889,Z2824⟩,⟨⟨Z768,(R (R Z4131 u43 43) u107 107),Z768,Z768⟩,Z1424,(R u57 Z2074 57),(R u123 Z3085 123)⟩,⟨(R (R Z975 u52 52) u148 148),Z1538,Z2390,Z3351⟩⟩,⟨⟨⟨Z433,Z3818,Z433,Z433⟩,(R u71 Z1155 71),(R (R Z1742 u66 66) u114 114),(R (R Z2747 u113 113) u125 125)⟩,⟨⟨(R Z627 u69 69),Z4076,(R Z627 u69 69),(R Z627 u69 69)⟩,Z1365,(R u70 Z1944 70),Z2847⟩,⟨⟨(R u1 Z804 1),Z4155,(R u1 Z804 1),(R u1 Z804 1)⟩,(R Z1478 u125 125),Z2260,Z3211⟩,⟨Z1002,Z1564,(R Z2434 u107 107),Z3413⟩⟩⟩,⟨⟨⟨⟨(R u65 Z32 65),Z3517,(R u65 Z32 65),(R u65 Z32 65)⟩,(R Z1053 u69 69),(R (R Z1609 u64 64) u160 160),(R u57 (R u50 Z2496 50) 57)⟩,⟨⟨(R (R Z496 u3 3) u43 43),Z4029,(R (R Z496 u3 3) u43 43),(R (R Z496 u3 3) u43 43)⟩,Z1200,(R (R (R Z1823 u44 44) u52 52) u164 164),(R u50 Z2771 50)⟩,⟨⟨Z686,Z4099,Z686,Z686⟩,Z1390,(R u71 Z1999 71),Z2896⟩,⟨(R (R Z894 u66 66) u114 114),Z1502,(R u110 Z2306 110),Z3294⟩⟩,⟨⟨⟨(R u70 Z277 70),Z3603,(R u70 Z277 70),(R u70 Z277 70)⟩,(R u70 Z1091 70),Z1635,(R (R (R Z2615 u52 52) u59 59) u179 179)⟩,⟨⟨Z559,Z4046,Z559,Z559⟩,Z1237,Z1849,Z2810⟩,⟨⟨(R u71 Z727 71),Z4118,(R u71 Z727 71),(R u71 Z727 71)⟩,Z1412,Z2040,(R u57 Z2928 57)⟩,⟨Z928,Z1525,(R u110 Z2371 110),Z3314⟩⟩,⟨⟨⟨(R u1 Z379 1),Z3670,(R u1 Z379 1),(R u1 Z379 1)⟩,(R u7 Z1126 7),(R u50 Z1696 50),Z2693⟩,⟨⟨Z596,Z4063,Z596,Z596⟩,(R (R Z1320 u89 89) u122 122),(R Z1900 u69 69),Z2834⟩,⟨⟨Z775,Z4136,Z775,Z775⟩,Z1430,Z2117,Z3096⟩,⟨Z979,Z1544,(R Z2404 u43 43),Z3373⟩⟩,⟨⟨⟨(R Z442 u2 2),Z3854,(R Z442 u2 2),(R Z442 u2 2)⟩,Z1168,Z1746,(R (R Z2752 u113 113) u125 125)⟩,⟨⟨(R u6 Z635 6),(R (R Z4080 u43 43) u107 107),(R u6 Z635 6),(R u6 Z635 6)⟩,(R Z1369 u89 89),(R u70 Z1950 70),Z2857⟩,⟨⟨(R u65 Z824 65),Z4159,(R u65 Z824 65),(R u65 Z824 65)⟩,Z1482,Z2264,(R (R (R (R Z3234 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z1019,Z1570,(R (R (R (R Z2458 u44 44) u46 46) u64 64) u176 176),Z3424⟩⟩⟩,⟨⟨⟨⟨Z161,Z3524,Z161,Z161⟩,(R u6 Z1060 6),Z1614,(R u57 Z2503 57)⟩,⟨⟨Z512,Z4033,Z512,Z512⟩,(R Z1210 u72 72),Z1828,Z2783⟩,⟨⟨(R u7 Z695 7),(R (R Z4103 u43 43) u107 107),(R u7 Z695 7),(R u7 Z695 7)⟩,Z1394,(R u71 Z2004 71),Z2901⟩,⟨Z900,Z1510,(R u110 Z2357 110),Z3301⟩⟩,⟨⟨⟨(R u7 Z295 7),Z3632,(R u7 Z295 7),(R u7 Z295 7)⟩,(R u70 Z1099 70),Z1639,(R u123 Z2638 123)⟩,⟨⟨Z567,Z4050,Z567,Z567⟩,Z1275,Z1860,Z2814⟩,⟨⟨Z735,Z4122,Z735,Z735⟩,Z1416,Z2049,(R u123 (R u121 Z3029 121) 123)⟩,⟨(R Z947 u67 67),Z1530,(R u110 Z2377 110),Z3318⟩⟩,⟨⟨⟨(R u65 Z399 65),Z3703,(R u65 Z399 65),(R u65 Z399 65)⟩,(R u71 Z1139 71),(R u50 Z1705 50),Z2700⟩,⟨⟨Z609,(R (R Z4067 u43 43) u107 107),Z609,Z609⟩,(R (R Z1344 u59 59) u155 155),(R u6 Z1915 6),Z2838⟩,⟨⟨Z784,Z4141,Z784,Z784⟩,(R (R Z1451 u61 61) u157 157),(R (R (R Z2141 u44 44) u58 58) u170 170),(R (R (R (R (R Z3179 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨Z990,Z1549,Z2416,Z3380⟩⟩,⟨⟨⟨Z451,Z4016,Z451,Z451⟩,Z1178,(R (R Z1768 u3 3) u43 43),Z2757⟩,⟨⟨(R u6 Z647 6),Z4086,(R u6 Z647 6),(R u6 Z647 6)⟩,Z1378,(R u7 Z1965 7),Z2875⟩,⟨⟨Z847,Z4163,Z847,Z847⟩,Z1486,Z2268,(R u123 Z3243 123)⟩,⟨(R Z1028 u5 5),Z1575,(R u110 Z2463 110),Z3445⟩⟩⟩,⟨⟨⟨⟨Z187,Z3550,Z187,Z187⟩,(R u6 Z1069 6),Z1618,(R u50 Z2548 50)⟩,⟨⟨(R (R Z526 u67 67) u107 107),Z4037,(R (R Z526 u67 67) u107 107),(R (R Z526 u67 67) u107 107)⟩,(R u57 Z1223 57),Z1837,Z2794⟩,⟨⟨(R u7 Z704 7),Z4109,(R u7 Z704 7),(R u7 Z704 7)⟩,Z1403,Z2019,Z2906⟩,⟨Z911,Z1514,(R u110 Z2361 110),Z3305⟩⟩,⟨⟨⟨(R u71 Z312 71),Z3642,(R u71 Z312 71),(R u71 Z312 71)⟩,Z1105,(R u1 Z1649 1),Z2678⟩,⟨⟨Z574,Z4054,Z574,Z574⟩,(R (R Z1291 u58 58) u154 154),(R Z1875 u5 5),Z2819⟩,⟨⟨Z752,(R (R Z4127 u43 43) u107 107),Z752,Z752⟩,Z1420,(R Z2061 u72 72),(R u123 (R Z3050 u107 107) 123)⟩,⟨Z952,Z1534,Z2382,Z3323⟩⟩,⟨⟨⟨Z424,Z3811,Z424,Z424⟩,(R u71 Z1148 71),Z1720,(R (R Z2726 u61 61) u181 181)⟩,⟨⟨Z618,Z4072,Z618,Z618⟩,(R (R Z1348 u59 59) u155 155),(R u70 Z1935 70),Z2843⟩,⟨⟨(R Z791 u72 72),Z4145,(R Z791 u72 72),(R Z791 u72 72)⟩,Z1457,(R u110 Z2156 110),(R u110 Z3198 110)⟩,⟨Z998,Z1555,(R Z2429 u107 107),Z3386⟩⟩,⟨⟨⟨Z463,Z4020,Z463,Z463⟩,(R Z1187 u8 8),(R (R Z1796 u67 67) u107 107),Z2761⟩,⟨⟨(R u70 Z667 70),Z4090,(R u70 Z667 70),(R u70 Z667 70)⟩,Z1382,(R u7 Z1974 7),(R (R (R Z2884 u52 52) u64 64) u184 184)⟩,⟨⟨(R u50 Z858 50),Z4167,(R u50 Z858 50),(R u50 Z858 50)⟩,Z1491,(R Z2273 u107 107),Z3247⟩,⟨Z1035,Z1581,Z2471,Z3472⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R u1 Z17 1),Z3500,(R u1 Z17 1),(R u1 Z17 1)⟩,Z1045,Z1586,Z2486⟩,⟨⟨Z474,Z4026,Z474,Z474⟩,Z1194,Z1806,Z2767⟩,⟨⟨(R u70 Z676 70),Z4096,(R u70 Z676 70),(R u70 Z676 70)⟩,Z1387,(R u71 Z1993 71),Z2891⟩,⟨Z873,Z1497,(R (R (R Z2300 u46 46) u61 61) u173 173),Z3291⟩⟩,⟨⟨⟨(R u6 Z262 6),Z3586,(R u6 Z262 6),(R u6 Z262 6)⟩,(R u6 Z1077 6),Z1628,(R (R (R (R u50 Z2567 50) u52 52) u58 58) u178 178)⟩,⟨⟨(R (R Z553 u44 44) u140 140),Z4043,(R (R Z553 u44 44) u140 140),(R (R Z553 u44 44) u140 140)⟩,(R u57 Z1232 57),Z1846,Z2807⟩,⟨⟨(R u71 Z721 71),Z4114,(R u71 Z721 71),(R u71 Z721 71)⟩,Z1408,(R Z2034 u8 8),Z2911⟩,⟨(R Z924 u3 3),Z1520,(R u110 Z2367 110),Z3310⟩⟩,⟨⟨⟨(R u1 Z373 1),Z3663,(R u1 Z373 1),(R u1 Z373 1)⟩,(R u7 Z1120 7),(R u65 Z1679 65),Z2690⟩,⟨⟨Z579,Z4060,Z579,Z579⟩,(R (R Z1317 u89 89) u122 122),Z1890,Z2829⟩,⟨⟨Z769,Z4132,Z769,Z769⟩,Z1425,(R u57 Z2081 57),(R u123 Z3086 123)⟩,⟨(R (R Z976 u52 52) u148 148),Z1539,Z2392,Z3352⟩⟩,⟨⟨⟨Z434,Z3823,Z434,Z434⟩,(R u71 Z1156 71),(R (R Z1743 u66 66) u114 114),(R (R Z2748 u113 113) u125 125)⟩,⟨⟨(R Z628 u69 69),Z4077,(R Z628 u69 69),(R Z628 u69 69)⟩,(R u123 Z1366 123),(R u110 (R u70 Z1946 70) 110),Z2853⟩,⟨⟨(R u1 Z806 1),Z4156,(R u1 Z806 1),(R u1 Z806 1)⟩,(R (R Z1479 u89 89) u125 125),Z2261,Z3231⟩,⟨Z1003,Z1565,Z2435,Z3415⟩⟩⟩,⟨⟨⟨⟨(R u65 Z33 65),Z3519,(R u65 Z33 65),(R u65 Z33 65)⟩,(R Z1054 u69 69),(R (R Z1610 u64 64) u160 160),(R u57 (R u50 Z2497 50) 57)⟩,⟨⟨Z501,Z4030,Z501,Z501⟩,Z1202,(R (R (R Z1824 u44 44) u52 52) u164 164),Z2777⟩,⟨⟨(R u7 Z688 7),Z4100,(R u7 Z688 7),(R u7 Z688 7)⟩,Z1391,(R u71 Z2000 71),Z2897⟩,⟨(R (R Z895 u66 66) u114 114),Z1505,(R u110 Z2311 110),Z3298⟩⟩,⟨⟨⟨(R u70 Z278 70),Z3610,(R u70 Z278 70),(R u70 Z278 70)⟩,(R u70 Z1093 70),Z1636,(R (R (R Z2616 u52 52) u59 59) u179 179)⟩,⟨⟨Z560,Z4047,Z560,Z560⟩,Z1269,Z1850,Z2811⟩,⟨⟨(R u71 Z729 71),Z4119,(R u71 Z729 71),(R u71 Z729 71)⟩,Z1413,Z2043,(R (R (R (R (R u57 Z2929 57) u58 58) u59 59) u61 61) u185 185)⟩,⟨Z929,Z1526,(R u110 Z2372 110),Z3315⟩⟩,⟨⟨⟨(R u1 Z383 1),Z3689,(R u1 Z383 1),(R u1 Z383 1)⟩,(R u7 Z1127 7),Z1698,(R Z2694 u114 114)⟩,⟨⟨Z599,Z4064,Z599,Z599⟩,(R Z1321 u122 122),(R Z1901 u69 69),Z2835⟩,⟨⟨Z777,Z4137,Z777,Z777⟩,Z1431,Z2126,Z3098⟩,⟨Z980,Z1545,Z2410,Z3375⟩⟩,⟨⟨⟨(R Z443 u2 2),Z3866,(R Z443 u2 2),(R Z443 u2 2)⟩,Z1170,Z1749,Z2753⟩,⟨⟨(R u6 Z638 6),Z4082,(R u6 Z638 6),(R u6 Z638 6)⟩,Z1375,(R u110 (R u70 Z1951 70) 110),Z2858⟩,⟨⟨(R u65 Z830 65),Z4160,(R u65 Z830 65),(R u65 Z830 65)⟩,Z1483,Z2265,(R (R (R Z3236 u59 59) u64 64) u191 191)⟩,⟨Z1022,Z1571,(R (R (R Z2459 u46 46) u64 64) u176 176),Z3425⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z162 u2 2) u3 3) u8 8),Z3545,(R (R (R Z162 u2 2) u3 3) u8 8),(R (R (R Z162 u2 2) u3 3) u8 8)⟩,(R u6 Z1063 6),Z1615,(R u57 Z2505 57)⟩,⟨⟨(R (R Z522 u67 67) u107 107),Z4034,(R (R Z522 u67 67) u107 107),(R (R Z522 u67 67) u107 107)⟩,(R Z1212 u72 72),Z1831,Z2787⟩,⟨⟨(R u7 Z697 7),Z4105,(R u7 Z697 7),(R u7 Z697 7)⟩,Z1395,Z2005,Z2902⟩,⟨Z902,Z1511,(R u110 Z2358 110),Z3302⟩⟩,⟨⟨⟨(R u7 Z296 7),Z3633,(R u7 Z296 7),(R u7 Z296 7)⟩,(R u70 Z1100 70),Z1640,Z2639⟩,⟨⟨Z569,Z4051,Z569,Z569⟩,Z1277,Z1866,Z2815⟩,⟨⟨Z739,(R (R Z4123 u43 43) u107 107),Z739,Z739⟩,Z1417,Z2051,(R u123 (R u121 Z3036 121) 123)⟩,⟨(R Z949 u67 67),Z1531,(R u110 Z2378 110),Z3319⟩⟩,⟨⟨⟨(R u65 Z405 65),Z3754,(R u65 Z405 65),(R u65 Z405 65)⟩,(R u71 Z1142 71),(R u50 Z1707 50),Z2713⟩,⟨⟨Z610,Z4068,Z610,Z610⟩,(R (R Z1345 u59 59) u155 155),(R u6 Z1918 6),Z2839⟩,⟨⟨(R Z786 u72 72),Z4142,(R Z786 u72 72),(R Z786 u72 72)⟩,(R (R Z1452 u61 61) u157 157),(R (R (R Z2142 u46 46) u58 58) u170 170),(R (R (R (R Z3180 u58 58) u61 61) u64 64) u190 190)⟩,⟨Z992,Z1550,Z2418,Z3382⟩⟩,⟨⟨⟨Z453,Z4017,Z453,Z453⟩,Z1181,Z1773,(R u50 Z2758 50)⟩,⟨⟨(R u6 Z650 6),Z4087,(R u6 Z650 6),(R u6 Z650 6)⟩,Z1379,(R u7 Z1967 7),(R (R (R Z2880 u52 52) u64 64) u184 184)⟩,⟨⟨(R u50 Z849 50),Z4164,(R u50 Z849 50),(R u50 Z849 50)⟩,Z1487,Z2269,(R u123 Z3244 123)⟩,⟨Z1031,Z1576,(R u110 Z2464 110),Z3446⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z188 u66 66) u67 67) u72 72),Z3553,(R (R (R Z188 u66 66) u67 67) u72 72),(R (R (R Z188 u66 66) u67 67) u72 72)⟩,(R u6 Z1071 6),Z1620,(R u50 Z2551 50)⟩,⟨⟨Z527,(R (R Z4038 u43 43) u107 107),Z527,Z527⟩,(R u57 Z1225 57),Z1838,(R Z2802 u114 114)⟩,⟨⟨(R u7 Z706 7),Z4110,(R u7 Z706 7),(R u7 Z706 7)⟩,Z1404,Z2022,Z2907⟩,⟨Z913,Z1516,(R u110 Z2362 110),Z3306⟩⟩,⟨⟨⟨(R u71 Z313 71),Z3644,(R u71 Z313 71),(R u71 Z313 71)⟩,Z1110,(R u1 Z1653 1),Z2679⟩,⟨⟨Z575,Z4055,Z575,Z575⟩,(R (R Z1292 u58 58) u154 154),Z1881,Z2820⟩,⟨⟨Z755,(R (R Z4128 u43 43) u107 107),Z755,Z755⟩,Z1421,(R Z2063 u72 72),Z3052⟩,⟨Z965,Z1535,Z2384,Z3325⟩⟩,⟨⟨⟨Z425,Z3813,Z425,Z425⟩,(R u71 Z1150 71),Z1721,Z2729⟩,⟨⟨Z619,Z4073,Z619,Z619⟩,Z1354,(R u70 Z1938 70),Z2844⟩,⟨⟨(R u1 Z795 1),Z4146,(R u1 Z795 1),(R u1 Z795 1)⟩,Z1468,Z2158,(R u110 Z3200 110)⟩,⟨Z999,Z1561,(R Z2430 u107 107),Z3388⟩⟩,⟨⟨⟨Z466,Z4021,Z466,Z466⟩,(R Z1189 u8 8),(R (R Z1797 u67 67) u107 107),Z2762⟩,⟨⟨(R u110 (R u70 Z668 70) 110),Z4091,(R u110 (R u70 Z668 70) 110),(R u110 (R u70 Z668 70) 110)⟩,Z1383,(R u7 Z1976 7),(R (R (R Z2885 u52 52) u64 64) u184 184)⟩,⟨(R u50 Z860 50),Z1492,Z2276,(R u123 Z3255 123)⟩,⟨Z1037,Z1582,(R u110 Z2472 110),Z3473⟩⟩⟩⟩,⟨⟨⟨⟨⟨(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),Z3501,(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5),(R (R (R (R u1 Z18 1) u2 2) u3 3) u5 5)⟩,Z1048,Z1587,(R u57 (R u50 Z2490 50) 57)⟩,⟨⟨Z477,Z4027,Z477,Z477⟩,Z1196,Z1812,Z2768⟩,⟨⟨(R u110 (R u70 Z677 70) 110),Z4097,(R u110 (R u70 Z677 70) 110),(R u110 (R u70 Z677 70) 110)⟩,Z1388,(R u71 Z1994 71),Z2892⟩,⟨Z876,Z1499,(R (R (R Z2301 u46 46) u61 61) u173 173),Z3292⟩⟩,⟨⟨⟨(R u6 Z263 6),Z3598,(R u6 Z263 6),(R u6 Z263 6)⟩,(R u70 Z1086 70),Z1629,Z2594⟩,⟨⟨Z554,Z4044,Z554,Z554⟩,(R u57 Z1234 57),Z1847,Z2808⟩,⟨⟨(R u71 Z723 71),Z4115,(R u71 Z723 71),(R u71 Z723 71)⟩,Z1409,(R Z2035 u8 8),(R u57 Z2926 57)⟩,⟨Z925,Z1522,(R u110 Z2368 110),Z3311⟩⟩,⟨⟨⟨(R u1 Z376 1),Z3665,(R u1 Z376 1),(R u1 Z376 1)⟩,(R u7 Z1122 7),(R (R Z1687 u105 105) u113 113),Z2691⟩,⟨⟨Z580,Z4061,Z580,Z580⟩,(R (R Z1318 u89 89) u122 122),Z1892,Z2830⟩,⟨⟨Z771,Z4134,Z771,Z771⟩,Z1426,(R u57 Z2083 57),(R u123 Z3087 123)⟩,⟨(R (R Z977 u52 52) u148 148),Z1541,Z2396,Z3353⟩⟩,⟨⟨⟨Z437,Z3824,Z437,Z437⟩,Z1158,(R (R Z1744 u66 66) u114 114),(R Z2750 u125 125)⟩,⟨⟨(R Z631 u69 69),Z4078,(R Z631 u69 69),(R Z631 u69 69)⟩,(R u123 Z1367 123),(R u70 Z1947 70),Z2854⟩,⟨⟨(R Z814 u145 145),Z4157,(R Z814 u145 145),(R Z814 u145 145)⟩,(R (R Z1480 u89 89) u125 125),Z2262,(R (R (R (R Z3232 u59 59) u61 61) u64 64) u191 191)⟩,⟨Z1004,Z1566,Z2444,Z3417⟩⟩⟩,⟨⟨⟨⟨(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),Z3521,(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69),(R (R (R (R u65 Z34 65) u66 66) u67 67) u69 69)⟩,(R Z1056 u69 69),(R (R Z1612 u64 64) u160 160),(R u57 Z2499 57)⟩,⟨⟨Z503,Z4031,Z503,Z503⟩,Z1204,(R (R (R Z1825 u44 44) u52 52) u164 164),Z2781⟩,⟨⟨(R u7 Z691 7),Z4101,(R u7 Z691 7),(R u7 Z691 7)⟩,Z1392,(R u71 Z2002 71),Z2898⟩,⟨(R (R Z896 u66 66) u114 114),Z1508,(R (R Z2328 u105 105) u125 125),Z3299⟩⟩,⟨⟨⟨(R u70 Z279 70),Z3611,(R u70 Z279 70),(R u70 Z279 70)⟩,(R u70 Z1095 70),Z1637,(R (R (R Z2618 u52 52) u59 59) u179 179)⟩,⟨⟨Z565,Z4048,Z565,Z565⟩,Z1272,Z1851,Z2812⟩,⟨⟨(R u71 Z730 71),Z4120,(R u71 Z730 71),(R u71 Z730 71)⟩,Z1414,Z2045,(R u123 (R u121 Z3026 121) 123)⟩,⟨Z931,Z1528,(R u110 Z2374 110),Z3316⟩⟩,⟨⟨⟨(R u1 Z385 1),Z3691,(R u1 Z385 1),(R u1 Z385 1)⟩,(R u7 Z1129 7),(R u50 Z1701 50),(R Z2695 u114 114)⟩,⟨⟨(R Z601 u5 5),Z4065,(R Z601 u5 5),(R Z601 u5 5)⟩,Z1322,Z1905,Z2836⟩,⟨⟨Z778,Z4138,Z778,Z778⟩,Z1439,(R (R (R (R Z2138 u44 44) u46 46) u58 58) u170 170),(R Z3104 u122 122)⟩,⟨Z981,Z1546,Z2411,Z3376⟩⟩,⟨⟨⟨(R Z446 u2 2),Z3868,(R Z446 u2 2),(R Z446 u2 2)⟩,Z1172,Z1752,(R u50 Z2754 50)⟩,⟨⟨(R u6 Z641 6),Z4084,(R u6 Z641 6),(R u6 Z641 6)⟩,Z1376,Z1958,Z2859⟩,⟨⟨(R (R Z840 u89 89) u113 113),Z4161,(R (R Z840 u89 89) u113 113),(R (R Z840 u89 89) u113 113)⟩,Z1484,Z2266,(R (R (R Z3237 u59 59) u61 61) u191 191)⟩,⟨(R Z1025 u5 5),Z1572,(R (R (R Z2460 u44 44) u64 64) u176 176),Z3441⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z163 u2 2) u3 3) u8 8),Z3546,(R (R (R Z163 u2 2) u3 3) u8 8),(R (R (R Z163 u2 2) u3 3) u8 8)⟩,(R u6 Z1065 6),Z1616,(R u57 Z2506 57)⟩,⟨⟨(R (R Z524 u67 67) u107 107),Z4035,(R (R Z524 u67 67) u107 107),(R (R Z524 u67 67) u107 107)⟩,(R Z1213 u72 72),Z1834,Z2788⟩,⟨⟨(R u7 Z700 7),Z4107,(R u7 Z700 7),(R u7 Z700 7)⟩,Z1396,Z2011,Z2903⟩,⟨Z905,Z1512,(R u110 Z2359 110),Z3303⟩⟩,⟨⟨⟨(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),Z3635,(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8),(R (R u7 (R (R Z298 u3 3) u5 5) 7) u8 8)⟩,(R u70 Z1102 70),(R u1 Z1644 1),(R u123 Z2640 123)⟩,⟨⟨Z570,Z4052,Z570,Z570⟩,Z1280,Z1869,Z2817⟩,⟨⟨Z746,(R (R Z4124 u43 43) u107 107),Z746,Z746⟩,Z1418,Z2054,(R u123 (R u121 Z3038 121) 123)⟩,⟨(R Z950 u67 67),Z1532,(R u110 Z2380 110),Z3320⟩⟩,⟨⟨⟨(R (R Z417 u89 89) u105 105),Z3756,(R (R Z417 u89 89) u105 105),(R (R Z417 u89 89) u105 105)⟩,(R u71 Z1144 71),(R u50 Z1710 50),(R (R Z2721 u61 61) u181 181)⟩,⟨⟨Z612,Z4069,Z612,Z612⟩,(R (R Z1346 u59 59) u155 155),(R u6 Z1921 6),Z2840⟩,⟨⟨(R Z787 u72 72),Z4143,(R Z787 u72 72),(R Z787 u72 72)⟩,(R (R Z1453 u61 61) u157 157),(R (R (R (R Z2143 u44 44) u46 46) u58 58) u170 170),(R (R (R (R (R Z3181 u46 46) u58 58) u61 61) u64 64) u190 190)⟩,⟨Z994,Z1552,Z2422,Z3384⟩⟩,⟨⟨⟨Z457,Z4018,Z457,Z457⟩,(R Z1184 u8 8),Z1775,(R u50 Z2759 50)⟩,⟨⟨(R u70 Z661 70),Z4088,(R u70 Z661 70),(R u70 Z661 70)⟩,Z1380,(R u7 Z1968 7),(R (R (R Z2881 u52 52) u64 64) u184 184)⟩,⟨⟨(R u50 Z854 50),Z4165,(R u50 Z854 50),(R u50 Z854 50)⟩,Z1488,(R Z2271 u107 107),Z3245⟩,⟨Z1032,Z1578,Z2466,Z3469⟩⟩⟩,⟨⟨⟨⟨(R (R (R Z189 u66 66) u67 67) u72 72),Z3555,(R (R (R Z189 u66 66) u67 67) u72 72),(R (R (R Z189 u66 66) u67 67) u72 72)⟩,(R u6 Z1073 6),Z1623,(R (R (R (R u50 Z2562 50) u52 52) u58 58) u178 178)⟩,⟨⟨Z538,Z4039,Z538,Z538⟩,(R u57 Z1226 57),Z1839,(R Z2804 u114 114)⟩,⟨⟨(R u71 Z714 71),Z4111,(R u71 Z714 71),(R u71 Z714 71)⟩,Z1405,Z2025,Z2908⟩,⟨Z916,Z1517,(R u110 Z2363 110),Z3307⟩⟩,⟨⟨⟨(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),Z3645,(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72),(R (R u71 (R (R Z314 u67 67) u69 69) 71) u72 72)⟩,(R u7 Z1113 7),(R u1 Z1655 1),Z2680⟩,⟨⟨Z576,Z4057,Z576,Z576⟩,(R (R Z1293 u58 58) u154 154),Z1884,Z2821⟩,⟨⟨Z758,(R (R Z4129 u43 43) u107 107),Z758,Z758⟩,Z1422,(R u57 Z2070 57),(R u123 Z3083 123)⟩,⟨(R Z972 u148 148),Z1536,Z2385,Z3327⟩⟩,⟨⟨⟨Z428,Z3816,Z428,Z428⟩,(R u71 Z1152 71),Z1724,Z2736⟩,⟨⟨Z622,Z4074,Z622,Z622⟩,(R u123 Z1355 123),(R u110 (R u70 Z1940 70) 110),Z2845⟩,⟨⟨(R u1 Z798 1),Z4153,(R u1 Z798 1),(R u1 Z798 1)⟩,(R (R Z1476 u89 89) u125 125),(R u110 Z2161 110),(R u110 Z3204 110)⟩,⟨Z1000,Z1562,(R Z2431 u107 107),Z3390⟩⟩,⟨⟨⟨(R Z468 u66 66),(R (R Z4022 u43 43) u107 107),(R Z468 u66 66),(R Z468 u66 66)⟩,Z1190,(R (R Z1798 u67 67) u107 107),(R u50 Z2764 50)⟩,⟨⟨(R u70 Z670 70),(R (R Z4092 u43 43) u107 107),(R u70 Z670 70),(R u70 Z670 70)⟩,Z1384,(R u7 Z1977 7),Z2886⟩,⟨(R u50 Z863 50),Z1493,Z2289,(R u123 Z3256 123)⟩,⟨Z1039,Z1583,(R u110 Z2474 110),Z3488⟩⟩⟩⟩⟩
  have baseGood := init4 good
  have checked0 : Good4 f bank0 := spliceBase (depth:=6) (n:=217) (p:=prog0) (a:=delta0) baseGood baseGood ready0
  have checked1 : Good4 f bank1 := spliceBase (depth:=6) (n:=217) (p:=prog1) (a:=delta1) baseGood checked0 ready1
  have checked2 : Good4 f bank2 := spliceBase (depth:=6) (n:=217) (p:=prog2) (a:=delta2) baseGood checked1 ready2
  have checked3 : Good4 f bank3 := spliceBase (depth:=6) (n:=217) (p:=prog3) (a:=delta3) baseGood checked2 ready3
  exact refute (finish_target 6 217 checked3 prog4 ready4)
